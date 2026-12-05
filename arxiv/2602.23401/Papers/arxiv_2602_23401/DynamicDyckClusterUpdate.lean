module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Grammar-Constrained (CFL) Reachability: Subcubic Preprocessing, Indexing Trade-offs, and
   Structured Decoding Semantics", arXiv:2602.23401, https://arxiv.org/abs/2602.23401. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23401.DynamicDyckClusterOps

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Papers.arxiv_2602_23401.DynamicDyckStatic

/-!
# Recompute-Component and Full Update for Regime 1 `ClusterForest N`

Implements and proves the exact correctness and worst-case `O(N · α(6 * N))` step bounds of
`ClusterForest.recomputeComp` and `ClusterForest.update` on `ClusterForest N`:

- **`ClusterForest.recomputeComp`**: contracts the `≤ 20 * B` active clusters via
  `ufSpanningForest` and reconstructs exact `comp : Fin N → Fin N` in `O(N · α(6 * N))` steps.
- **`ClusterForest.update` & `ClusterForest.update_spec`**: executes arbitrary `ConnOp N`
  insertions and deletions for `cf.stepCount < clusterHorizon N` in worst-case
  `≤ clusterUpdateCap N` (`O(N · α(6 * N))`) steps.
-/

namespace Papers.arxiv_2602_23401

public section

/-- Recompute exact `comp : Fin N → Fin N` via `UnionFind` on the `≤ 20 * B` active-cluster
supergraph (`O(N · α(6 * N))` steps). -/
def ClusterForest.recomputeComp {N : ℕ} (cf : ClusterForest N) : (Fin N → Fin N) × ℕ :=
  let C := clusterCap N
  let pairEdges : List (Fin C × Fin C) :=
    (List.finRange C).flatMap fun c₁ ↦
      (List.finRange C).filterMap fun c₂ ↦
        if c₁.1 < c₂.1 ∧ 0 < cf.pairCount c₁.1 c₂.1 then some (c₁, c₂) else none
  let deltaClusterEdges : List (Fin C × Fin C) :=
    cf.deltaEdges.filterMap fun e ↦
      match cf.clusterOf (origVert e.1), cf.clusterOf (origVert e.2) with
      | some c₁, some c₂ =>
        if h : c₁ < C ∧ c₂ < C then some (⟨c₁, h.1⟩, ⟨c₂, h.2⟩) else none
      | _, _ => none
  let superEdges := pairEdges ++ deltaClusterEdges
  let (_, ufComp, ufSteps) := ufSpanningForest id superEdges
  let repAct : Fin C → Option (Fin N) :=
    (List.finRange N).foldl (fun acc x ↦
      match cf.clusterOf (origVert x) with
      | some c =>
        if h : c < C then
          let r := ufComp ⟨c, h⟩
          fun q ↦ if q = r then some x else acc q
        else acc
      | none => acc) (fun _ ↦ none)
  let repDorm : Fin (N + 2 * cf.m₀) → Option (Fin N) :=
    (List.finRange N).foldl (fun acc x ↦
      match cf.clusterOf (origVert x) with
      | some _ => acc
      | none =>
        let r := cf.baseComp (origVert x)
        fun q ↦ if q = r then some x else acc q) (fun _ ↦ none)
  let comp' : Fin N → Fin N := fun x ↦
    match cf.clusterOf (origVert x) with
    | some c =>
      if h : c < C then (repAct (ufComp ⟨c, h⟩)).getD x else x
    | none => (repDorm (cf.baseComp (origVert x))).getD x
  (comp', C * C + cf.deltaEdges.length + ufSteps + 3 * N)

/-- Execute one single-edge `ConnOp N` update on `ClusterForest N` (`O(N · α(6 * N))` worst-case
steps whenever `cf.stepCount < clusterHorizon N`). -/
def ClusterForest.update {N : ℕ} (cf : ClusterForest N) (op : ConnOp N) :
    ClusterForest N × ℕ :=
  match op with
  | .insert u v =>
    let e := canonEdge u v
    if cf.adj e.1 e.2 then
      ({ cf with stepCount := cf.stepCount + 1 }, 1)
    else
      let p1 := cf.promote (origVert e.1)
      let cf1 := p1.1
      let p2 := cf1.promote (origVert e.2)
      let cf2 := p2.1
      let cf3 : ClusterForest N :=
        { cf2 with
          adj := applyConnOp cf.adj (.insert u v)
          deltaEdges := e :: cf2.deltaEdges
          stepCount := cf.stepCount + 1 }
      let rc := cf3.recomputeComp
      ({ cf3 with comp := rc.1 }, p1.2 + p2.2 + rc.2 + 1)
  | .delete u v =>
    let e := canonEdge u v
    if !cf.adj e.1 e.2 then
      ({ cf with stepCount := cf.stepCount + 1 }, 1)
    else if e ∈ cf.deltaEdges then
      let cf1 : ClusterForest N :=
        { cf with
          adj := applyConnOp cf.adj (.delete u v)
          deltaEdges := cf.deltaEdges.filter (· ≠ e)
          stepCount := cf.stepCount + 1 }
      let rc := cf1.recomputeComp
      ({ cf1 with comp := rc.1 }, cf.deltaEdges.length + rc.2 + 1)
    else
      match cf.origIdx e.1 e.2 with
      | none => ({ cf with stepCount := cf.stepCount + 1 }, 1)
      | some i =>
        let d₁ := leftDart (N := N) i
        let d₂ := rightDart (N := N) i
        let p1 := cf.promote d₁
        let cf1 := p1.1
        let cf2 : ClusterForest N :=
          { cf with
            adj := applyConnOp cf.adj (.delete u v)
            origAlive := fun j ↦ if j = i then false else cf.origAlive j
            numClusters := cf1.numClusters
            clusterOf := cf1.clusterOf
            clusterVerts := cf1.clusterVerts
            clusterEdges := cf1.clusterEdges
            dormantVerts := cf1.dormantVerts
            dormantEdges := cf1.dormantEdges
            stepCount := cf.stepCount + 1 }
        let p3 : ClusterForest N × ℕ :=
          match cf2.clusterOf d₁, cf2.clusterOf d₂ with
          | some c₁, some c₂ =>
            if c₁ ≠ c₂ then
              ({ cf2 with
                  pairCount := fun a b ↦
                    if (a = c₁ ∧ b = c₂) ∨ (a = c₂ ∧ b = c₁) then cf2.pairCount a b - 1
                    else cf2.pairCount a b }, 1)
            else
              cf2.splitCluster c₁ d₁
          | _, _ => (cf2, 1)
        let rc := p3.1.recomputeComp
        ({ p3.1 with comp := rc.1 }, p1.2 + p3.2 + rc.2 + 1)

/-- Worst-case per-update step cap of `ClusterForest.update` (`O(N · α(6 * N))`). -/
@[expose] def clusterUpdateCap (N : ℕ) : ℕ :=
  2000 * N * (5 * Nat.inverseAckermann (6 * N) + 50)

/-- Exact formula for `clusterUpdateCap N`. -/
theorem clusterUpdateCap_eq_mul (N : ℕ) :
    clusterUpdateCap N = 2000 * N * (5 * Nat.inverseAckermann (6 * N) + 50) :=
  rfl


/-! ### 3. Specification of `ClusterForest.recomputeComp` -/

private theorem numBlocks_le_two_mul {N : ℕ} (hN : 0 < N) : numBlocks N ≤ 2 * N := by
  have hsq := numBlocks_sq_le N hN
  by_cases h1 : numBlocks N ≤ 1
  · omega
  · have h2 : 2 * numBlocks N ≤ numBlocks N * numBlocks N :=
      Nat.mul_le_mul_right (numBlocks N) (by omega)
    omega

private theorem inverseAckermann_clusterCap_le {N : ℕ} (hN : 0 < N) :
    Nat.inverseAckermann (clusterCap N) ≤ Nat.inverseAckermann (6 * N) + 9 := by
  have hB := numBlocks_le_two_mul hN
  have hle : clusterCap N ≤ 7 * (6 * N) := by rw [clusterCap_eq_mul]; omega
  have h1 := Nat.inverseAckermann_mono hle
  have h2 := inverseAckermann_mul_le 7 (6 * N)
  have h7 : Nat.inverseAckermann 7 ≤ 2 := by
    rw [Nat.inverseAckermann_le_iff (by omega)]
    have hlog : Nat.log 2 7 ≤ 2 :=
      Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) (by decide : 7 < 2 ^ 3))
    have ha : Nat.ackermann 2 1 = 7 := by
      rw [Nat.ackermann_succ, Function.iterate_succ_apply', Function.iterate_one,
        Nat.ackermann_one, Nat.ackermann_one]
    omega
  omega

private theorem recomputeComp_spec {N : ℕ} (hN : 0 < N) {cf : ClusterForest N}
    (h : ClusterForest.CoreInv cf) (hcap : cf.numClusters ≤ clusterCap N)
    (hdel_le : cf.deltaEdges.length ≤ clusterHorizon N) :
    let res := cf.recomputeComp
    (∀ x y : Fin N, res.1 x = res.1 y ↔ AdjConn cf.adj x y) ∧
    res.2 ≤ 1620 * N * (5 * Nat.inverseAckermann (6 * N) + 48) := by
  unfold ClusterForest.recomputeComp
  dsimp only
  set C := clusterCap N
  set pairEdges : List (Fin C × Fin C) :=
    (List.finRange C).flatMap fun c₁ ↦
      (List.finRange C).filterMap fun c₂ ↦
        if c₁.1 < c₂.1 ∧ 0 < cf.pairCount c₁.1 c₂.1 then some (c₁, c₂) else none
  set deltaClusterEdges : List (Fin C × Fin C) :=
    cf.deltaEdges.filterMap fun e ↦
      match cf.clusterOf (origVert e.1), cf.clusterOf (origVert e.2) with
      | some c₁, some c₂ =>
        if hc : c₁ < C ∧ c₂ < C then some (⟨c₁, hc.1⟩, ⟨c₂, hc.2⟩) else none
      | _, _ => none
  set superEdges := pairEdges ++ deltaClusterEdges
  obtain ⟨-, -, huf_eqv, -, huf_steps⟩ := ufSpanningForest_spec id superEdges
  set ufComp := (ufSpanningForest id superEdges).2.1
  -- Characterize `repAct` and `repDorm`
  have hrepAct : ∀ (xs : List (Fin N)) (acc : Fin C → Option (Fin N)),
      (∀ q z, acc q = some z → ∃ c, ∃ hc : c < C,
        cf.clusterOf (origVert z) = some c ∧ ufComp ⟨c, hc⟩ = q) →
      let res := xs.foldl (fun a x ↦
        match cf.clusterOf (origVert x) with
        | some c => if hc : c < C then fun q ↦ if q = ufComp ⟨c, hc⟩ then some x else a q else a
        | none => a) acc
      (∀ q z, res q = some z → ∃ c, ∃ hc : c < C,
        cf.clusterOf (origVert z) = some c ∧ ufComp ⟨c, hc⟩ = q) ∧
      (∀ x ∈ xs, ∀ c, (hc : c < C) → cf.clusterOf (origVert x) = some c →
        ∃ z, res (ufComp ⟨c, hc⟩) = some z) := by
    intro xs
    induction xs with
    | nil => intro acc h0; exact ⟨h0, fun _ hm ↦ by cases hm⟩
    | cons x xs ih =>
      intro acc h0
      rw [List.foldl_cons]
      have hkeep : ∀ (l : List (Fin N)) (a : Fin C → Option (Fin N)) (q : Fin C),
          (∃ z, a q = some z) →
          ∃ z, (l.foldl (fun f t ↦
            match cf.clusterOf (origVert t) with
            | some c => if hc : c < C then fun p ↦ if p = ufComp ⟨c, hc⟩ then some t else f p else f
            | none => f) a) q = some z := by
        intro l
        induction l with
        | nil => intro _ _ hz; exact hz
        | cons t ts iht =>
          intro a q ⟨z, hz⟩
          rw [List.foldl_cons]
          refine iht _ q ?_
          cases cf.clusterOf (origVert t) with
          | none => exact ⟨z, hz⟩
          | some c =>
            dsimp only
            by_cases hc : c < C
            · simp only [hc, ↓reduceDIte]
              by_cases hq : q = ufComp ⟨c, hc⟩
              · exact ⟨t, by simp [hq]⟩
              · exact ⟨z, by simp [hq, hz]⟩
            · simp only [hc, ↓reduceDIte]; exact ⟨z, hz⟩
      cases hcx : cf.clusterOf (origVert x) with
      | none =>
        obtain ⟨r1, r2⟩ := ih acc h0
        refine ⟨r1, fun y hy c hc hcy ↦ ?_⟩
        rcases List.mem_cons.mp hy with rfl | htl
        · rw [hcx] at hcy; cases hcy
        · exact r2 y htl c hc hcy
      | some cx =>
        by_cases hcxlt : cx < C
        · simp only [hcxlt, ↓reduceDIte]
          let acc1 : Fin C → Option (Fin N) :=
            fun q ↦ if q = ufComp ⟨cx, hcxlt⟩ then some x else acc q
          have h1 : ∀ q z, acc1 q = some z → ∃ c, ∃ hc : c < C,
              cf.clusterOf (origVert z) = some c ∧ ufComp ⟨c, hc⟩ = q := by
            intro q z hz; dsimp only [acc1] at hz
            split_ifs at hz with hq
            · obtain rfl := Option.some.inj hz; exact ⟨cx, hcxlt, hcx, hq.symm⟩
            · exact h0 q z hz
          obtain ⟨r1, r2⟩ := ih acc1 h1
          refine ⟨r1, fun y hy c hc hcy ↦ ?_⟩
          rcases List.mem_cons.mp hy with rfl | htl
          · obtain rfl := Option.some.inj (hcy.symm.trans hcx)
            exact hkeep xs acc1 (ufComp ⟨c, hc⟩) ⟨y, by simp [acc1]⟩
          · exact r2 y htl c hc hcy
        · simp only [hcxlt, ↓reduceDIte]
          obtain ⟨r1, r2⟩ := ih acc h0
          refine ⟨r1, fun y hy c hc hcy ↦ ?_⟩
          rcases List.mem_cons.mp hy with rfl | htl
          · obtain rfl := Option.some.inj (hcy.symm.trans hcx); exact absurd hc hcxlt
          · exact r2 y htl c hc hcy
  have hrepDorm : ∀ (xs : List (Fin N)) (acc : Fin (N + 2 * cf.m₀) → Option (Fin N)),
      (∀ q z, acc q = some z → cf.clusterOf (origVert z) = none ∧ cf.baseComp (origVert z) = q) →
      let res := xs.foldl (fun a x ↦
        match cf.clusterOf (origVert x) with
        | some _ => a
        | none => fun q ↦ if q = cf.baseComp (origVert x) then some x else a q) acc
      (∀ q z, res q = some z → cf.clusterOf (origVert z) = none ∧ cf.baseComp (origVert z) = q) ∧
      (∀ x ∈ xs, cf.clusterOf (origVert x) = none →
        ∃ z, res (cf.baseComp (origVert x)) = some z) := by
    intro xs
    induction xs with
    | nil => intro acc h0; exact ⟨h0, fun _ hm ↦ by cases hm⟩
    | cons x xs ih =>
      intro acc h0
      rw [List.foldl_cons]
      have hkeep : ∀ (l : List (Fin N)) (a : Fin (N + 2 * cf.m₀) → Option (Fin N))
          (q : Fin (N + 2 * cf.m₀)), (∃ z, a q = some z) →
          ∃ z, (l.foldl (fun f t ↦
            match cf.clusterOf (origVert t) with
            | some _ => f
            | none => fun p ↦ if p = cf.baseComp (origVert t) then some t else f p) a) q =
            some z := by
        intro l
        induction l with
        | nil => intro _ _ hz; exact hz
        | cons t ts iht =>
          intro a q ⟨z, hz⟩
          rw [List.foldl_cons]
          refine iht _ q ?_
          cases cf.clusterOf (origVert t) with
          | some _ => exact ⟨z, hz⟩
          | none =>
            dsimp only
            by_cases hq : q = cf.baseComp (origVert t)
            · exact ⟨t, by simp [hq]⟩
            · exact ⟨z, by simp [hq, hz]⟩
      cases hcx : cf.clusterOf (origVert x) with
      | some _ =>
        obtain ⟨r1, r2⟩ := ih acc h0
        refine ⟨r1, fun y hy hny ↦ ?_⟩
        rcases List.mem_cons.mp hy with rfl | htl
        · rw [hcx] at hny; cases hny
        · exact r2 y htl hny
      | none =>
        let acc1 : Fin (N + 2 * cf.m₀) → Option (Fin N) :=
          fun q ↦ if q = cf.baseComp (origVert x) then some x else acc q
        have h1 : ∀ q z, acc1 q = some z →
            cf.clusterOf (origVert z) = none ∧ cf.baseComp (origVert z) = q := by
          intro q z hz; dsimp only [acc1] at hz
          split_ifs at hz with hq
          · obtain rfl := Option.some.inj hz; exact ⟨hcx, hq.symm⟩
          · exact h0 q z hz
        obtain ⟨r1, r2⟩ := ih acc1 h1
        refine ⟨r1, fun y hy hny ↦ ?_⟩
        rcases List.mem_cons.mp hy with rfl | htl
        · exact hkeep xs acc1 (cf.baseComp (origVert y)) ⟨y, by simp [acc1]⟩
        · exact r2 y htl hny
  obtain ⟨hAct1, hAct2⟩ := hrepAct (List.finRange N) (fun _ ↦ none) (fun _ _ h0 ↦ by cases h0)
  obtain ⟨hDorm1, hDorm2⟩ := hrepDorm (List.finRange N) (fun _ ↦ none) (fun _ _ h0 ↦ by cases h0)
  -- Define dart relation `R*` and prove `R*` connectivity ↔ supergraph / baseComp connectivity!
  let Rstar : Fin (N + 2 * cf.m₀) → Fin (N + 2 * cf.m₀) → Prop := fun a b ↦
    b ∈ dartLiveAdj cf.chainNbrs cf.origAlive a ∨
    ∃ e ∈ cf.deltaEdges, (a = origVert e.1 ∧ b = origVert e.2) ∨
      (a = origVert e.2 ∧ b = origVert e.1)
  have hRstar_iso : ∀ a b, Rstar a b →
      (cf.clusterOf a = none ↔ cf.clusterOf b = none) ∧
      (cf.clusterOf a = none → cf.baseComp a = cf.baseComp b) := by
    intro a b hab
    rcases hab with hlive | ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact h.dormant_iso a b hlive
    · obtain ⟨h1, h2⟩ := h.delta_active e he
      exact ⟨by simp [h1, h2], fun hn ↦ absurd hn h1⟩
    · obtain ⟨h1, h2⟩ := h.delta_active e he
      exact ⟨by simp [h1, h2], fun hn ↦ absurd hn h2⟩
  have hRstar_eqv_none : ∀ u v, Relation.EqvGen Rstar u v →
      (cf.clusterOf u = none ↔ cf.clusterOf v = none) ∧
      (cf.clusterOf u = none → cf.baseComp u = cf.baseComp v) := by
    intro u v huv
    induction huv with
    | rel a b hab => exact hRstar_iso a b hab
    | refl _ => exact ⟨Iff.rfl, fun _ ↦ rfl⟩
    | symm a b _ ih => exact ⟨ih.1.symm, fun hb ↦ (ih.2 (ih.1.mpr hb)).symm⟩
    | trans a b d _ _ ih1 ih2 =>
      exact ⟨ih1.1.trans ih2.1, fun ha ↦ (ih1.2 ha).trans (ih2.2 (ih1.1.mp ha))⟩
  have hsuper_rel : ∀ a b : Fin C, (a, b) ∈ superEdges →
      (∃ u v, cf.clusterOf u = some a.1 ∧ cf.clusterOf v = some b.1 ∧ Rstar u v) := by
    intro a b hab
    rcases List.mem_append.mp hab with hp | hd
    · simp only [pairEdges, List.mem_flatMap, List.mem_filterMap] at hp
      rcases hp with ⟨c₁, _, c₂, _, hif⟩
      split_ifs at hif with hcond
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
        have hne : c₁.1 ≠ c₂.1 := by omega
        have hpos : 0 < refPairCount cf.chainNbrs cf.origAlive cf.clusterOf c₁.1 c₂.1 := by
          rw [← h.pairCount_eq c₁.1 c₂.1 hne]; exact hcond.2
        obtain ⟨u, v, hu, hv, huv⟩ := (refPairCount_pos_iff _ _ _ _ _).mp hpos
        exact ⟨u, v, hu, hv, Or.inl huv⟩
    · simp only [deltaClusterEdges, List.mem_filterMap] at hd
      rcases hd with ⟨e, he, hopt⟩
      cases h1 : cf.clusterOf (origVert e.1) with
      | none => simp [h1] at hopt
      | some c₁ =>
        cases h2 : cf.clusterOf (origVert e.2) with
        | none => simp [h1, h2] at hopt
        | some c₂ =>
          simp only [h1, h2] at hopt
          split_ifs at hopt with hc
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hopt)
            exact ⟨origVert e.1, origVert e.2, h1, h2, Or.inr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩⟩
  have hact_eqv : ∀ u v c₁ c₂ (h1 : c₁ < C) (h2 : c₂ < C),
      cf.clusterOf u = some c₁ → cf.clusterOf v = some c₂ →
      (ufComp ⟨c₁, h1⟩ = ufComp ⟨c₂, h2⟩ ↔ Relation.EqvGen Rstar u v) := by
    intro u v c₁ c₂ h1 h2 hcu hcv
    rw [huf_eqv]
    have hrel_id : ∀ a b : Fin C, (∃ e ∈ superEdges, a = e.1 ∧ b = e.2) ↔ (a, b) ∈ superEdges :=
      fun a b ↦ ⟨fun ⟨⟨p, q⟩, he, hp, hq⟩ ↦ hp ▸ hq ▸ he, fun he ↦ ⟨(a, b), he, rfl, rfl⟩⟩
    simp_rw [id, hrel_id]
    constructor
    · intro heqv
      have hlift : ∀ a b : Fin C, Relation.EqvGen (fun p q ↦ (p, q) ∈ superEdges) a b →
          ∀ p q, cf.clusterOf p = some a.1 → cf.clusterOf q = some b.1 →
          Relation.EqvGen Rstar p q := by
        intro a b hab
        induction hab with
        | rel a b hab =>
          intro p q hp hq
          obtain ⟨u', v', hu', hv', huv'⟩ := hsuper_rel a b hab
          have hpu : Relation.EqvGen Rstar p u' :=
            (h.ce_conn a.1 p u' ((h.cv_iff _ _).mpr hp) ((h.cv_iff _ _).mpr hu')).mono
              fun r s hrs ↦ Or.inl (h.ce_valid a.1 (r, s) hrs).1
          have hvq : Relation.EqvGen Rstar v' q :=
            (h.ce_conn b.1 v' q ((h.cv_iff _ _).mpr hv') ((h.cv_iff _ _).mpr hq)).mono
              fun r s hrs ↦ Or.inl (h.ce_valid b.1 (r, s) hrs).1
          exact .trans _ _ _ hpu (.trans _ _ _ (.rel u' v' huv') hvq)
        | refl a =>
          intro p q hp hq
          exact (h.ce_conn a.1 p q ((h.cv_iff _ _).mpr hp) ((h.cv_iff _ _).mpr hq)).mono
            fun r s hrs ↦ Or.inl (h.ce_valid a.1 (r, s) hrs).1
        | symm a b _ ih => intro p q hp hq; exact .symm _ _ (ih q p hq hp)
        | trans a b d hab hbd ih1 ih2 =>
          -- If cluster `b.1` is empty, `hab` must have `a = b`, contradicting `hp`.
          intro p q hp hq
          by_cases hne : ∃ w, cf.clusterOf w = some b.1
          · obtain ⟨w, hw⟩ := hne
            exact .trans _ _ _ (ih1 p w hp hw) (ih2 w q hw hq)
          · exfalso
            have hmem_nonempty : ∀ x y : Fin C,
                Relation.EqvGen (fun r s ↦ (r, s) ∈ superEdges) x y →
                (∃ w, cf.clusterOf w = some x.1) → ∃ w, cf.clusterOf w = some y.1 := by
              intro x y hxy hx
              induction hxy with
              | rel r s hrs =>
                obtain ⟨_, w, _, hw, _⟩ := hsuper_rel r s hrs; exact ⟨w, hw⟩
              | refl _ => exact hx
              | symm r s hrs _ =>
                -- symmetric: extract from `hsuper_rel` on `r` if needed!
                have : ∀ p' q', Relation.EqvGen (fun r s ↦ (r, s) ∈ superEdges) p' q' →
                    ((∃ w, cf.clusterOf w = some p'.1) ↔ (∃ w, cf.clusterOf w = some q'.1)) := by
                  intro p' q' hpq
                  induction hpq with
                  | rel r' s' h' =>
                    obtain ⟨u', v', hu', hv', _⟩ := hsuper_rel r' s' h'
                    exact ⟨fun _ ↦ ⟨v', hv'⟩, fun _ ↦ ⟨u', hu'⟩⟩
                  | refl _ => exact Iff.rfl
                  | symm _ _ _ i => exact i.symm
                  | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
                exact (this r s hrs).mpr hx
              | trans _ _ _ _ _ i1 i2 => exact i2 (i1 hx)
            exact hne (hmem_nonempty a b hab ⟨p, hp⟩)
      exact hlift ⟨c₁, h1⟩ ⟨c₂, h2⟩ heqv u v hcu hcv
    · intro heqv
      have hdown : ∀ p q, Relation.EqvGen Rstar p q →
          ∀ cp cq (hp : cp < C) (hq : cq < C),
          cf.clusterOf p = some cp → cf.clusterOf q = some cq →
          Relation.EqvGen (fun a b ↦ (a, b) ∈ superEdges) ⟨cp, hp⟩ ⟨cq, hq⟩ := by
        intro p q hpq
        induction hpq with
        | rel a b hab =>
          intro ca cb ha hb hca hcb
          by_cases heq : ca = cb
          · subst heq; exact .refl _
          · rcases hab with hlive | ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · have hpos : 0 < refPairCount cf.chainNbrs cf.origAlive cf.clusterOf ca cb :=
                (refPairCount_pos_iff _ _ _ _ _).mpr ⟨a, b, hca, hcb, hlive⟩
              by_cases hlt : ca < cb
              · have hpc_pos : 0 < cf.pairCount ca cb := by
                  rw [h.pairCount_eq ca cb heq]; exact hpos
                refine .rel (⟨ca, ha⟩ : Fin C) (⟨cb, hb⟩ : Fin C) (List.mem_append_left _ ?_)
                simp only [pairEdges, List.mem_flatMap, List.mem_filterMap]
                exact ⟨⟨ca, ha⟩, List.mem_finRange _, ⟨cb, hb⟩, List.mem_finRange _,
                  by simp [hlt, hpc_pos]⟩
              · have hgt : cb < ca := by omega
                have hpos' : 0 < refPairCount cf.chainNbrs cf.origAlive cf.clusterOf cb ca := by
                  rw [h.chain_eq, refPairCount_symm, ← h.chain_eq]; exact hpos
                have hpc_pos : 0 < cf.pairCount cb ca := by
                  rw [h.pairCount_eq cb ca (Ne.symm heq)]; exact hpos'
                refine .symm _ _ (.rel (⟨cb, hb⟩ : Fin C) (⟨ca, ha⟩ : Fin C)
                  (List.mem_append_left _ ?_))
                simp only [pairEdges, List.mem_flatMap, List.mem_filterMap]
                exact ⟨⟨cb, hb⟩, List.mem_finRange _, ⟨ca, ha⟩, List.mem_finRange _,
                  by simp [hgt, hpc_pos]⟩
            · refine .rel (⟨ca, ha⟩ : Fin C) (⟨cb, hb⟩ : Fin C) (List.mem_append_right _ ?_)
              simp only [deltaClusterEdges, List.mem_filterMap]
              exact ⟨e, he, by simp [hca, hcb, ha, hb]⟩
            · refine .symm _ _ (.rel (⟨cb, hb⟩ : Fin C) (⟨ca, ha⟩ : Fin C)
                (List.mem_append_right _ ?_))
              simp only [deltaClusterEdges, List.mem_filterMap]
              exact ⟨e, he, by simp [hca, hcb, ha, hb]⟩
        | refl a =>
          intro c1 c2 h1 h2 hc1 hc2
          obtain rfl := Option.some.inj (hc1.symm.trans hc2); exact .refl _
        | symm a b _ ih => intro ca cb ha hb hca hcb; exact .symm _ _ (ih cb ca hb ha hcb hca)
        | trans a b d hab _ ih1 ih2 =>
          intro ca cd ha hd hca hcd
          have hb_ne : cf.clusterOf b ≠ none := fun hbn ↦ by
            have := (hRstar_eqv_none a b hab).1.mpr hbn; rw [hca] at this; cases this
          cases hcb : cf.clusterOf b with
          | none => exact absurd hcb hb_ne
          | some cb =>
            have hcb_lt : cb < C := lt_of_lt_of_le (h.clusterOf_lt b cb hcb) hcap
            exact .trans _ _ _ (ih1 ca cb ha hcb_lt hca hcb) (ih2 cb cd hcb_lt hd hcb hcd)
      exact hdown u v heqv c₁ c₂ h1 h2 hcu hcv
  have hcomp_iff : ∀ x y : Fin N,
      (match cf.clusterOf (origVert x) with
        | some c => if hc : c < C then
            (((List.finRange N).foldl (fun (acc : Fin C → Option (Fin N)) z ↦
              match cf.clusterOf (origVert z) with
              | some c' => if hc' : c' < C then
                  fun q ↦ if q = ufComp ⟨c', hc'⟩ then some z else acc q
                else acc
              | none => acc) (fun _ ↦ none)) (ufComp ⟨c, hc⟩)).getD x else x
        | none => (((List.finRange N).foldl (fun (acc : Fin (N + 2 * cf.m₀) → Option (Fin N)) z ↦
            match cf.clusterOf (origVert z) with
            | some _ => acc
            | none => fun q ↦ if q = cf.baseComp (origVert z) then some z else acc q)
            (fun _ ↦ none)) (cf.baseComp (origVert x))).getD x) =
      (match cf.clusterOf (origVert y) with
        | some c => if hc : c < C then
            (((List.finRange N).foldl (fun (acc : Fin C → Option (Fin N)) z ↦
              match cf.clusterOf (origVert z) with
              | some c' => if hc' : c' < C then
                  fun q ↦ if q = ufComp ⟨c', hc'⟩ then some z else acc q
                else acc
              | none => acc) (fun _ ↦ none)) (ufComp ⟨c, hc⟩)).getD y else y
        | none => (((List.finRange N).foldl (fun (acc : Fin (N + 2 * cf.m₀) → Option (Fin N)) z ↦
            match cf.clusterOf (origVert z) with
            | some _ => acc
            | none => fun q ↦ if q = cf.baseComp (origVert z) then some z else acc q)
            (fun _ ↦ none)) (cf.baseComp (origVert y))).getD y) ↔
      AdjConn cf.adj x y := by
    intro x y
    rw [adjConn_iff]
    have hdart : Relation.EqvGen Rstar (origVert x) (origVert y) ↔
        Relation.EqvGen (fun a b : Fin N ↦ a.1 ≤ b.1 ∧ cf.adj a b = true) x y := by
      have hconn := dartLiveAdj_conn_iff cf.edgeAt cf.origAlive cf.deltaEdges x y
      rw [← h.chain_eq] at hconn
      change Relation.EqvGen Rstar (origVert x) (origVert y) ↔ _
      rw [hconn]
      have hrel : ∀ p q : Fin N,
          ((∃ i : Fin cf.m₀, cf.origAlive i = true ∧ cf.edgeAt i = (p, q)) ∨
            (p, q) ∈ cf.deltaEdges) ↔
          (p.1 ≤ q.1 ∧ cf.adj p q = true) := by
        intro p q
        rw [h.adj_iff p q]
        constructor
        · intro hor
          refine ⟨?_, hor⟩
          rcases hor with ⟨i, _, hi⟩ | hd
          · have := h.edgeAt_can i; rw [hi] at this; exact this
          · exact h.delta_can (p, q) hd
        · exact fun hpq ↦ hpq.2
      simp_rw [hrel]
    rw [← hdart]
    cases hcx : cf.clusterOf (origVert x) with
    | some cx =>
      have hcx_lt : cx < C := lt_of_lt_of_le (h.clusterOf_lt _ cx hcx) hcap
      obtain ⟨zx, hzx⟩ := hAct2 x (List.mem_finRange x) cx hcx_lt hcx
      obtain ⟨czx, hczx_lt, hczx_co, hczx_uf⟩ := hAct1 _ zx hzx
      cases hcy : cf.clusterOf (origVert y) with
      | some cy =>
        have hcy_lt : cy < C := lt_of_lt_of_le (h.clusterOf_lt _ cy hcy) hcap
        obtain ⟨zy, hzy⟩ := hAct2 y (List.mem_finRange y) cy hcy_lt hcy
        obtain ⟨czy, hczy_lt, hczy_co, hczy_uf⟩ := hAct1 _ zy hzy
        simp only [hcx_lt, hcy_lt, ↓reduceDIte, hzx, hzy, Option.getD_some]
        rw [← hact_eqv (origVert x) (origVert y) cx cy hcx_lt hcy_lt hcx hcy]
        constructor
        · intro hxy; subst hxy
          obtain rfl := Option.some.inj (hczx_co.symm.trans hczy_co)
          exact hczx_uf.symm.trans hczy_uf
        · intro huf
          have heq : some zx = some zy := hzx.symm.trans (huf ▸ hzy)
          exact Option.some.inj heq
      | none =>
        obtain ⟨zy, hzy⟩ := hDorm2 y (List.mem_finRange y) hcy
        obtain ⟨hzy_none, _⟩ := hDorm1 _ zy hzy
        simp only [hcx_lt, ↓reduceDIte, hzx, hzy, Option.getD_some]
        constructor
        · intro hxy; subst hxy; rw [hczx_co] at hzy_none; cases hzy_none
        · intro heqv
          have := (hRstar_eqv_none _ _ heqv).1.mpr hcy; rw [hcx] at this; cases this
    | none =>
      obtain ⟨zx, hzx⟩ := hDorm2 x (List.mem_finRange x) hcx
      obtain ⟨hzx_none, hzx_bc⟩ := hDorm1 _ zx hzx
      cases hcy : cf.clusterOf (origVert y) with
      | some cy =>
        have hcy_lt : cy < C := lt_of_lt_of_le (h.clusterOf_lt _ cy hcy) hcap
        obtain ⟨zy, hzy⟩ := hAct2 y (List.mem_finRange y) cy hcy_lt hcy
        obtain ⟨_, _, hczy_co, _⟩ := hAct1 _ zy hzy
        simp only [hcy_lt, ↓reduceDIte, hzx, hzy, Option.getD_some]
        constructor
        · intro hxy; subst hxy; rw [hczy_co] at hzx_none; cases hzx_none
        · intro heqv
          have := (hRstar_eqv_none _ _ heqv).1.mp hcx; rw [hcy] at this; cases this
      | none =>
        obtain ⟨zy, hzy⟩ := hDorm2 y (List.mem_finRange y) hcy
        obtain ⟨_, hzy_bc⟩ := hDorm1 _ zy hzy
        simp only [hzx, hzy, Option.getD_some]
        constructor
        · intro hxy
          have hbc : cf.baseComp (origVert x) = cf.baseComp (origVert y) :=
            hzx_bc.symm.trans (hxy ▸ hzy_bc)
          have hux : origVert x ∈ cf.dormantVerts (cf.baseComp (origVert x)) :=
            (h.dv_iff _ _).mpr ⟨hcx, rfl⟩
          have huy : origVert y ∈ cf.dormantVerts (cf.baseComp (origVert x)) :=
            (h.dv_iff _ _).mpr ⟨hcy, hbc.symm⟩
          exact (h.de_conn _ _ _ hux huy).mono fun a b hab ↦ Or.inl (h.de_valid _ (a, b) hab).1
        · intro heqv
          have hbc := (hRstar_eqv_none _ _ heqv).2 hcx
          have heq : some zx = some zy := hzx.symm.trans (hbc ▸ hzy)
          exact Option.some.inj heq
  refine ⟨hcomp_iff, ?_⟩
  -- Step bound: `C*C + deltaEdges.length + ufSteps + 3*N ≤ 1620 * N * (5 * α(6 * N) + 48)`
  have hB_sq := numBlocks_sq_le N hN
  have hB_le := numBlocks_le_two_mul hN
  have hCC : C * C ≤ 1600 * N := by
    have : C * C = 400 * (numBlocks N * numBlocks N) := by
      dsimp only [C]; rw [clusterCap_eq_mul]; ring
    omega
  have hC_le : C ≤ 40 * N := by dsimp only [C]; rw [clusterCap_eq_mul]; omega
  have hdel_N : cf.deltaEdges.length ≤ 10 * N := by
    rw [clusterHorizon_eq_mul_add] at hdel_le; omega
  have hsum_le : ∀ (l : List ℕ) (k : ℕ), (∀ x ∈ l, x ≤ k) → l.sum ≤ l.length * k := by
    intro l k
    induction l with
    | nil => intro _; simp
    | cons a as ih =>
      intro hmem
      rw [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have ha : a ≤ k := hmem a (List.mem_cons_self ..)
      have has : as.sum ≤ as.length * k := ih fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)
      omega
  have hpair_len : pairEdges.length ≤ C * C := by
    calc pairEdges.length
        = ((List.finRange C).map fun c₁ ↦ ((List.finRange C).filterMap fun c₂ ↦
            if c₁.1 < c₂.1 ∧ 0 < cf.pairCount c₁.1 c₂.1 then some (c₁, c₂) else none).length).sum :=
          List.length_flatMap
      _ ≤ (List.finRange C).length * C := by
          have := hsum_le
            ((List.finRange C).map fun c₁ ↦ ((List.finRange C).filterMap fun c₂ ↦
              if c₁.1 < c₂.1 ∧ 0 < cf.pairCount c₁.1 c₂.1 then some (c₁, c₂) else none).length) C
            (fun x hx ↦ by
              rcases List.mem_map.mp hx with ⟨c₁, _, rfl⟩
              exact le_trans (List.length_filterMap_le _ _) (by rw [List.length_finRange]))
          simpa [List.length_map] using this
      _ = C * C := by rw [List.length_finRange]
  have hsuper_len : superEdges.length ≤ 1610 * N := by
    have hdce : deltaClusterEdges.length ≤ cf.deltaEdges.length := List.length_filterMap_le _ _
    have : superEdges.length = pairEdges.length + deltaClusterEdges.length := List.length_append
    omega
  have hα : Nat.inverseAckermann C ≤ Nat.inverseAckermann (6 * N) + 9 :=
    inverseAckermann_clusterCap_le hN
  have hmul : superEdges.length * (5 * Nat.inverseAckermann C + 2) ≤
      1610 * N * (5 * Nat.inverseAckermann (6 * N) + 47) :=
    Nat.mul_le_mul hsuper_len (by omega)
  have hexp : 1620 * N * (5 * Nat.inverseAckermann (6 * N) + 48) =
      1610 * N * (5 * Nat.inverseAckermann (6 * N) + 47) +
      10 * N * (5 * Nat.inverseAckermann (6 * N) + 47) + 1620 * N := by ring
  have h10 : 10 * N * (5 * Nat.inverseAckermann (6 * N) + 47) ≥ 470 * N := by
    have : 47 ≤ 5 * Nat.inverseAckermann (6 * N) + 47 := by omega
    calc 470 * N = 10 * N * 47 := by ring
      _ ≤ 10 * N * (5 * Nat.inverseAckermann (6 * N) + 47) := Nat.mul_le_mul_left _ this
  change C * C + cf.deltaEdges.length + (ufSpanningForest id superEdges).2.2 + 3 * N ≤ _
  omega

/-! ### 4. Main update theorem: `ClusterForest.update_spec` -/

private theorem valid_with_comp {N : ℕ} {cf : ClusterForest N} (hc : cf.CoreInv)
    (hdel : cf.deltaEdges.length ≤ cf.stepCount)
    (hnum : cf.numClusters < 2 * numBlocks N + 3 * cf.stepCount)
    {comp' : Fin N → Fin N} (hcomp : ∀ x y : Fin N, comp' x = comp' y ↔ AdjConn cf.adj x y) :
    { cf with comp := comp' }.Valid :=
  ClusterForest.valid_of_coreInv
    ⟨hc.z_pos, hc.z_le, hc.chain_eq, hc.edgeAt_can, hc.edgeAt_inj, hc.origIdx_spec, hc.adj_iff,
     hc.delta_disj, hc.delta_can, hc.delta_active, hc.clusterOf_lt, hc.cv_iff, hc.cv_nd, hc.cv_len,
     hc.ce_valid, hc.ce_len, hc.ce_conn, hc.dv_iff, hc.dv_nd, hc.dv_len, hc.de_valid, hc.de_len,
     hc.de_conn, hc.dormant_iso, hc.pairCount_eq⟩ hdel hnum hcomp

private theorem valid_with_stepCount_succ {N : ℕ} {cf : ClusterForest N} (hv : cf.Valid) :
    { cf with stepCount := cf.stepCount + 1 }.Valid :=
  ClusterForest.valid_of_coreInv
    ⟨hv.z_pos, hv.z_le, hv.chain_eq, hv.edgeAt_can, hv.edgeAt_inj, hv.origIdx_spec, hv.adj_iff,
     hv.delta_disj, hv.delta_can, hv.delta_active, hv.clusterOf_lt, hv.cv_iff, hv.cv_nd, hv.cv_len,
     hv.ce_valid, hv.ce_len, hv.ce_conn, hv.dv_iff, hv.dv_nd, hv.dv_len, hv.de_valid, hv.de_len,
     hv.de_conn, hv.dormant_iso, hv.pairCount_eq⟩
    (Nat.le_succ_of_le hv.delta_len)
    (by dsimp only; have := hv.numClusters_bound; omega) hv.comp_ok

private theorem ite_apply_pos {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : p)
    (P : α → Prop) (h : P a) : P (if p then a else b) := by
  simp only [hp, ↓reduceIte]; exact h

private theorem ite_apply_neg {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : ¬p)
    (P : α → Prop) (h : P b) : P (if p then a else b) := by
  simp only [hp, ↓reduceIte]; exact h

/-- **Complete specification of `ClusterForest.update`**: for `N ≥ 1`, any valid
`ClusterForest N` with `cf.stepCount < clusterHorizon N`, and any single-edge update `op`,
`cf.update op` produces a valid `ClusterForest N` with `adj = applyConnOp cf.adj op` and
`stepCount = cf.stepCount + 1` in strictly `≤ clusterUpdateCap N` (`O(N · α(6 * N))`) worst-case
steps. -/
theorem ClusterForest.update_spec {N : ℕ} (hN : 0 < N) {cf : ClusterForest N}
    (hv : cf.Valid) (hstep : cf.stepCount < clusterHorizon N) (op : ConnOp N) :
    let res := cf.update op
    res.1.adj = applyConnOp cf.adj op ∧
    res.1.stepCount = cf.stepCount + 1 ∧
    res.1.Valid ∧
    res.2 ≤ clusterUpdateCap N := by
  have hcore := ClusterForest.coreInv_of_valid hv
  have hB1 : 1 ≤ numBlocks N := numBlocks_pos N
  have hcap_next : cf.numClusters + 3 ≤ clusterCap N := by
    have := hv.numClusters_bound
    rw [clusterHorizon_eq_mul_add] at hstep
    rw [clusterCap_eq_mul]
    omega
  have hstep_cap : 1 ≤ clusterUpdateCap N := by
    unfold clusterUpdateCap
    have : 1 ≤ 5 * Nat.inverseAckermann (6 * N) + 50 := by omega
    calc 1 ≤ 2000 * N := by omega
      _ = 2000 * N * 1 := by ring
      _ ≤ 2000 * N * (5 * Nat.inverseAckermann (6 * N) + 50) := Nat.mul_le_mul_left _ this
  unfold ClusterForest.update
  cases op with
  | insert u v =>
    dsimp only
    set e := canonEdge u v
    by_cases hadj : cf.adj e.1 e.2 = true
    · simp only [hadj, ↓reduceIte]
      have hadj_eq : cf.adj = applyConnOp cf.adj (.insert u v) := by
        funext x y; rw [applyConnOp_insert]
        split_ifs with hxy
        · rw [hxy.1, hxy.2, hadj]
        · rfl
      exact ⟨hadj_eq, trivial, valid_with_stepCount_succ hv, hstep_cap⟩
    · simp only [hadj, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hc1, hm1, hz1, ha1, hd1, hs1, hnum1, hkeep1, hact1, hst1⟩ :=
        ClusterForest.promote_spec hcore (origVert e.1)
      let cf1 := (cf.promote (origVert e.1)).1
      obtain ⟨hc2, hm2, hz2, ha2, hd2, hs2, hnum2, hkeep2, hact2, hst2⟩ :=
        ClusterForest.promote_spec hc1 (origVert e.2)
      let cf2 := (cf1.promote (origVert e.2)).1
      have hact1' : cf2.clusterOf (origVert e.1) ≠ none :=
        (hkeep2 (origVert e.1) hact1).symm ▸ hact1
      let cf3 : ClusterForest N :=
        { cf2 with
          adj := applyConnOp cf.adj (.insert u v)
          deltaEdges := e :: cf2.deltaEdges
          stepCount := cf.stepCount + 1 }
      have hcore3 : ClusterForest.CoreInv cf3 := by
        refine ⟨hc2.z_pos, hc2.z_le, hc2.chain_eq, hc2.edgeAt_can, hc2.edgeAt_inj, hc2.origIdx_spec,
          ?_, ?_, ?_, ?_, hc2.clusterOf_lt, hc2.cv_iff, hc2.cv_nd, hc2.cv_len, hc2.ce_valid,
          hc2.ce_len, hc2.ce_conn, hc2.dv_iff, hc2.dv_nd, hc2.dv_len, hc2.de_valid, hc2.de_len,
          hc2.de_conn, hc2.dormant_iso, hc2.pairCount_eq⟩
        · intro x y
          change (if x = e.1 ∧ y = e.2 then true else cf.adj x y) = true ↔ _
          dsimp only [cf3]
          by_cases hxy : x = e.1 ∧ y = e.2
          · simp [hxy]
          · simp only [hxy, ↓reduceIte, ← ha1, ← ha2, hc2.adj_iff x y, List.mem_cons]
            constructor
            · rintro (h | h); · exact Or.inl h
              · exact Or.inr (Or.inr h)
            · rintro (h | (heq | h))
              · exact Or.inl h
              · exact absurd ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩ hxy
              · exact Or.inr h
        · intro i hal hm
          rcases List.mem_cons.mp hm with heq | htl
          · apply hadj
            rw [← ha1, ← ha2, hc2.adj_iff e.1 e.2]
            exact Or.inl ⟨i, hal, heq⟩
          · exact hc2.delta_disj i hal htl
        · intro f hf
          rcases List.mem_cons.mp hf with rfl | htl
          · exact canonEdge_le u v
          · exact hc2.delta_can f htl
        · intro f hf
          rcases List.mem_cons.mp hf with rfl | htl
          · exact ⟨hact1', hact2⟩
          · exact hc2.delta_active f htl
      have hdel3 : cf3.deltaEdges.length ≤ cf3.stepCount := by
        change (e :: cf2.deltaEdges).length ≤ cf.stepCount + 1
        rw [List.length_cons, hd2, hd1]; have := hv.delta_len; omega
      have hnum3 : cf3.numClusters < 2 * numBlocks N + 3 * cf3.stepCount := by
        change cf2.numClusters < 2 * numBlocks N + 3 * (cf.stepCount + 1)
        have h1 : cf1.numClusters ≤ cf.numClusters + 1 := hnum1
        have h2 : cf2.numClusters ≤ cf1.numClusters + 1 := hnum2
        have := hv.numClusters_bound; omega
      have hcap3 : cf3.numClusters ≤ clusterCap N := by
        change cf2.numClusters ≤ clusterCap N
        have h1 : cf1.numClusters ≤ cf.numClusters + 1 := hnum1
        have h2 : cf2.numClusters ≤ cf1.numClusters + 1 := hnum2
        omega
      have hdel3_hor : cf3.deltaEdges.length ≤ clusterHorizon N := by
        have h1 := hdel3; change cf3.deltaEdges.length ≤ cf.stepCount + 1 at h1; omega
      obtain ⟨hcomp3, hst3⟩ := recomputeComp_spec hN hcore3 hcap3 hdel3_hor
      refine ⟨trivial, trivial, valid_with_comp hcore3 hdel3 hnum3 hcomp3, ?_⟩
      have hz_bd := hv.z_le
      have hcalc : clusterUpdateCap N =
          1620 * N * (5 * Nat.inverseAckermann (6 * N) + 48) +
          380 * N * (5 * Nat.inverseAckermann (6 * N) + 48) + 4000 * N := by
        unfold clusterUpdateCap; ring
      have h2z_eq : 2 * (3 * N * (5 * Nat.inverseAckermann (6 * N) + 6)) =
          6 * N * (5 * Nat.inverseAckermann (6 * N) + 6) := by ring
      have h2z : 6 * N * (5 * Nat.inverseAckermann (6 * N) + 6) ≤
          380 * N * (5 * Nat.inverseAckermann (6 * N) + 48) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hs1' : (cf.promote (origVert e.1)).2 ≤ cf.z := hst1
      have hs2' : (cf1.promote (origVert e.2)).2 ≤ cf1.z := hst2
      have hs3' : cf3.recomputeComp.2 ≤ 1620 * N * (5 * Nat.inverseAckermann (6 * N) + 48) := hst3
      have hz1' : cf1.z = cf.z := hz1
      change (cf.promote (origVert e.1)).2 + (cf1.promote (origVert e.2)).2 +
        cf3.recomputeComp.2 + 1 ≤ _
      omega
  | delete u v =>
    dsimp only
    set e := canonEdge u v
    by_cases hadj : cf.adj e.1 e.2 = false
    · simp only [hadj, Bool.not_false, ↓reduceIte]
      have hadj_eq : cf.adj = applyConnOp cf.adj (.delete u v) := by
        funext x y; rw [applyConnOp_delete]
        split_ifs with hxy
        · rw [hxy.1, hxy.2, hadj]
        · rfl
      exact ⟨hadj_eq, trivial, valid_with_stepCount_succ hv, hstep_cap⟩
    · have hadj_true : cf.adj e.1 e.2 = true := by
        cases h : cf.adj e.1 e.2 <;> simp [h] at hadj ⊢
      simp only [hadj_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hmem_del : e ∈ cf.deltaEdges
      · simp only [hmem_del, ↓reduceIte]
        let cf1 : ClusterForest N :=
          { cf with
            adj := applyConnOp cf.adj (.delete u v)
            deltaEdges := cf.deltaEdges.filter (· ≠ e)
            stepCount := cf.stepCount + 1 }
        have hcore1 : ClusterForest.CoreInv cf1 := by
          refine ⟨hcore.z_pos, hcore.z_le, hcore.chain_eq, hcore.edgeAt_can, hcore.edgeAt_inj,
            hcore.origIdx_spec, ?_, ?_, ?_, ?_, hcore.clusterOf_lt, hcore.cv_iff, hcore.cv_nd,
            hcore.cv_len, hcore.ce_valid, hcore.ce_len, hcore.ce_conn, hcore.dv_iff, hcore.dv_nd,
            hcore.dv_len, hcore.de_valid, hcore.de_len, hcore.de_conn, hcore.dormant_iso,
            hcore.pairCount_eq⟩
          · intro x y
            change (if x = e.1 ∧ y = e.2 then false else cf.adj x y) = true ↔ _
            by_cases hxy : x = e.1 ∧ y = e.2
            · simp only [hxy, and_self, ↓reduceIte, Bool.false_eq_true, false_iff, not_or,
                not_exists, not_and]
              refine ⟨fun i hal hei ↦ hcore.delta_disj i hal (hei ▸ hmem_del),
                fun hm ↦ by dsimp only [cf1] at hm; simp at hm⟩
            · have hne : (x, y) ≠ e := fun hm ↦ hxy ⟨congrArg Prod.fst hm, congrArg Prod.snd hm⟩
              dsimp only [cf1]
              simp [hxy, hcore.adj_iff x y, hne]
          · intro i hal hm
            exact hcore.delta_disj i hal (List.mem_filter.mp hm).1
          · intro f hf; exact hcore.delta_can f (List.mem_filter.mp hf).1
          · intro f hf; exact hcore.delta_active f (List.mem_filter.mp hf).1
        have hdel1 : cf1.deltaEdges.length ≤ cf1.stepCount := by
          change (cf.deltaEdges.filter (· ≠ e)).length ≤ cf.stepCount + 1
          have := List.length_filter_le (· ≠ e) cf.deltaEdges
          have := hv.delta_len; omega
        have hnum1 : cf1.numClusters < 2 * numBlocks N + 3 * cf1.stepCount := by
          change cf.numClusters < 2 * numBlocks N + 3 * (cf.stepCount + 1)
          have := hv.numClusters_bound; omega
        have hcap1 : cf1.numClusters ≤ clusterCap N := by
          change cf.numClusters ≤ clusterCap N; omega
        have hdel1_hor : cf1.deltaEdges.length ≤ clusterHorizon N := by
          have h1 := hdel1; change cf1.deltaEdges.length ≤ cf.stepCount + 1 at h1; omega
        obtain ⟨hcomp1, hst1⟩ := recomputeComp_spec hN hcore1 hcap1 hdel1_hor
        refine ⟨trivial, trivial, valid_with_comp hcore1 hdel1 hnum1 hcomp1, ?_⟩
        have hdel_N : cf.deltaEdges.length ≤ 10 * N := by
          have := hv.delta_len; have := numBlocks_le_two_mul hN
          rw [clusterHorizon_eq_mul_add] at hstep; omega
        have hcalc : clusterUpdateCap N =
            1620 * N * (5 * Nat.inverseAckermann (6 * N) + 48) +
            380 * N * (5 * Nat.inverseAckermann (6 * N) + 48) + 4000 * N := by
          unfold clusterUpdateCap; ring
        change cf.deltaEdges.length + cf1.recomputeComp.2 + 1 ≤ _
        omega
      · simp only [hmem_del, ↓reduceIte]
        have hex_orig : ∃ i : Fin cf.m₀, cf.origAlive i = true ∧ cf.edgeAt i = e := by
          rcases (hcore.adj_iff e.1 e.2).mp hadj_true with ⟨i, hal, hei⟩ | hd
          · exact ⟨i, hal, hei⟩
          · exact absurd hd hmem_del
        rcases hex_orig with ⟨i, hal_i, hei⟩
        have hoidx_i : cf.origIdx e.1 e.2 = some i := (hcore.origIdx_spec e.1 e.2 i).mpr hei
        rw [hoidx_i]
        dsimp only
        let d₁ := leftDart (N := N) i
        let d₂ := rightDart (N := N) i
        obtain ⟨hc1, hm1, hz1, ha1, hd1, hs1, hnum1, hkeep1, hact1, hst1⟩ :=
          ClusterForest.promote_spec hcore d₁
        let cf1 := (cf.promote d₁).1
        have hd₂_live1 : d₂ ∈ dartLiveAdj cf.chainNbrs cf.origAlive d₁ := by
          dsimp only [d₁, d₂]
          rw [dartLiveAdj_leftDart]
          simp [hal_i]
        have hact2 : cf1.clusterOf d₂ ≠ none := fun h2n ↦ by
          have := (hc1.dormant_iso d₁ d₂ hd₂_live1).1.mpr h2n; exact hact1 this
        cases hcd₁ : cf1.clusterOf d₁ with
        | none => exact absurd hcd₁ hact1
        | some c₁ =>
          cases hcd₂ : cf1.clusterOf d₂ with
          | none => exact absurd hcd₂ hact2
          | some c₂ =>
            let cf2 : ClusterForest N :=
              { cf with
                adj := applyConnOp cf.adj (.delete u v)
                origAlive := fun j ↦ if j = i then false else cf.origAlive j
                numClusters := cf1.numClusters
                clusterOf := cf1.clusterOf
                clusterVerts := cf1.clusterVerts
                clusterEdges := cf1.clusterEdges
                dormantVerts := cf1.dormantVerts
                dormantEdges := cf1.dormantEdges
                stepCount := cf.stepCount + 1 }
            have hlive_diff : ∀ a b,
                b ∈ dartLiveAdj cf.chainNbrs cf.origAlive a →
                b ∈ dartLiveAdj cf2.chainNbrs cf2.origAlive a ∨
                  (a = d₁ ∧ b = d₂) ∨ (a = d₂ ∧ b = d₁) := by
              intro a b hab
              rw [mem_dartLiveAdj_iff] at hab
              rcases hab with ⟨j, hidx, hal_j, rfl⟩ | hch
              · by_cases hj : j = i
                · subst j
                  rcases eq_left_or_right_of_dartEdgeIdx hidx with rfl | rfl
                  · exact Or.inr (Or.inl ⟨rfl, dartPartner_leftDart i⟩)
                  · exact Or.inr (Or.inr ⟨rfl, dartPartner_rightDart i⟩)
                · left
                  rw [mem_dartLiveAdj_iff]
                  exact Or.inl ⟨j, hidx, by simp [cf2, hj, hal_j], rfl⟩
              · left
                rw [mem_dartLiveAdj_iff]
                exact Or.inr hch
            have hlive_sub : ∀ a b,
                b ∈ dartLiveAdj cf2.chainNbrs cf2.origAlive a →
                b ∈ dartLiveAdj cf.chainNbrs cf.origAlive a := by
              intro a b hab
              rw [mem_dartLiveAdj_iff] at hab ⊢
              rcases hab with ⟨j, hidx, hal_j, rfl⟩ | hch
              · left
                by_cases hj : j = i
                · subst j; simp [cf2] at hal_j
                · exact ⟨j, hidx, by simpa [cf2, hj] using hal_j, rfl⟩
              · exact Or.inr hch
            have hadj2 : ∀ x y : Fin N, cf2.adj x y = true ↔
                (∃ j : Fin cf2.m₀, cf2.origAlive j = true ∧ cf2.edgeAt j = (x, y)) ∨
                (x, y) ∈ cf2.deltaEdges := by
              intro x y
              change (if x = e.1 ∧ y = e.2 then false else cf.adj x y) = true ↔ _
              by_cases hxy : x = e.1 ∧ y = e.2
              · simp only [hxy, and_self, ↓reduceIte, Bool.false_eq_true, false_iff, not_or,
                  not_exists, not_and]
                refine ⟨fun j hal hej ↦ ?_, fun hm ↦ hmem_del hm⟩
                have hji : j = i := hcore.edgeAt_inj (hej.trans hei.symm)
                subst j; simp [cf2] at hal
              · simp only [hxy, ↓reduceIte, hcore.adj_iff x y]
                refine or_congr_left ⟨fun ⟨j, hal, hej⟩ ↦ ?_, fun ⟨j, hal, hej⟩ ↦ ?_⟩
                · have hne : j ≠ i := fun h ↦ by
                    subst j; rw [hei] at hej
                    exact hxy ⟨congrArg Prod.fst hej.symm, congrArg Prod.snd hej.symm⟩
                  exact ⟨j, by simp [cf2, hne, hal], hej⟩
                · by_cases hji : j = i
                  · subst j; simp [cf2] at hal
                  · exact ⟨j, by simpa [cf2, hji] using hal, hej⟩
            have hdisj2 : ∀ j : Fin cf2.m₀,
                cf2.origAlive j = true → cf2.edgeAt j ∉ cf2.deltaEdges := by
              intro j hal
              by_cases hji : j = i
              · subst j; simp [cf2] at hal
              · exact hcore.delta_disj j (by simpa [cf2, hji] using hal)
            have hiso2 : ∀ a b, b ∈ dartLiveAdj cf2.chainNbrs cf2.origAlive a →
                (cf2.clusterOf a = none ↔ cf2.clusterOf b = none) ∧
                (cf2.clusterOf a = none → cf2.baseComp a = cf2.baseComp b) :=
              fun a b hab ↦ hc1.dormant_iso a b (hlive_sub a b hab)
            have hde2 : ∀ r f, f ∈ cf2.dormantEdges r →
                f.2 ∈ dartLiveAdj cf2.chainNbrs cf2.origAlive f.1 ∧
                cf2.clusterOf f.1 = none ∧ cf2.baseComp f.1 = r ∧
                cf2.clusterOf f.2 = none ∧ cf2.baseComp f.2 = r := by
              intro r f hf
              obtain ⟨hlive, h1, h2, h3, h4⟩ := hc1.de_valid r f hf
              rcases hlive_diff f.1 f.2 hlive with hok | ⟨hf1, _⟩ | ⟨hf1, _⟩
              · exact ⟨hok, h1, h2, h3, h4⟩
              · rw [hf1, hcd₁] at h1; cases h1
              · rw [hf1, hcd₂] at h1; cases h1
            have hpc_diff : ∀ x y, x ≠ y →
                refPairCount cf.chainNbrs cf.origAlive cf2.clusterOf x y =
                refPairCount cf2.chainNbrs cf2.origAlive cf2.clusterOf x y +
                  (if (x = c₁ ∧ y = c₂) ∨ (x = c₂ ∧ y = c₁) then 1 else 0) := by
              intro x y hxy
              rw [refPairCount_eq_sum, refPairCount_eq_sum]
              have hpt : ∀ a : Fin (N + 2 * cf.m₀),
                  (if cf2.clusterOf a = some x then
                    (dartLiveAdj cf.chainNbrs cf.origAlive a).countP
                      fun b ↦ decide (cf2.clusterOf b = some y)
                   else 0) =
                  (if cf2.clusterOf a = some x then
                    (dartLiveAdj cf2.chainNbrs cf2.origAlive a).countP
                      fun b ↦ decide (cf2.clusterOf b = some y)
                   else 0) +
                  (if a = d₁ ∧ x = c₁ ∧ y = c₂ then 1 else 0) +
                  (if a = d₂ ∧ x = c₂ ∧ y = c₁ then 1 else 0) := by
                intro a
                have hd12 : d₁ ≠ d₂ := leftDart_ne_rightDart i
                have hcd₁2 : cf2.clusterOf d₁ = some c₁ := hcd₁
                have hcd₂2 : cf2.clusterOf d₂ = some c₂ := hcd₂
                by_cases ha1 : a = d₁
                · subst ha1
                  dsimp only [d₁, d₂]
                  rw [dartLiveAdj_leftDart, dartLiveAdj_leftDart]
                  have hfalse2 : cf2.origAlive i = false := by simp [cf2]
                  have hd12' : leftDart (N := N) i ≠ rightDart i := hd12
                  simp only [hal_i, hfalse2, Bool.false_eq_true, ↓reduceIte, List.countP_append,
                    List.countP_cons, List.countP_nil, Nat.zero_add,
                    show cf2.clusterOf (leftDart i) = some c₁ from hcd₁2,
                    show cf2.clusterOf (rightDart i) = some c₂ from hcd₂2,
                    Option.some.injEq, hd12', false_and]
                  by_cases hx : c₁ = x
                  · subst hx; by_cases hy : c₂ = y
                    · subst hy
                      simp only [↓reduceIte, decide_true, and_self, Nat.add_zero]
                      exact Nat.add_comm 1 _
                    · simp only [hy, Ne.symm hy, decide_false, Bool.false_eq_true, ↓reduceIte,
                        and_false, Nat.add_zero]
                      exact Nat.zero_add _
                  · simp only [hx, Ne.symm hx, ↓reduceIte, false_and, and_false, Nat.add_zero]
                · by_cases ha2 : a = d₂
                  · subst ha2
                    dsimp only [d₁, d₂]
                    rw [dartLiveAdj_rightDart, dartLiveAdj_rightDart]
                    have hfalse2 : cf2.origAlive i = false := by simp [cf2]
                    have hd21' : rightDart (N := N) i ≠ leftDart i := hd12.symm
                    simp only [hal_i, hfalse2, Bool.false_eq_true, ↓reduceIte, List.countP_append,
                      List.countP_cons, List.countP_nil, Nat.zero_add,
                      show cf2.clusterOf (leftDart i) = some c₁ from hcd₁2,
                      show cf2.clusterOf (rightDart i) = some c₂ from hcd₂2,
                      Option.some.injEq, hd21', false_and]
                    by_cases hx : c₂ = x
                    · subst hx; by_cases hy : c₁ = y
                      · subst hy
                        simp only [↓reduceIte, decide_true, and_self, Nat.add_zero]
                        exact Nat.add_comm 1 _
                      · simp only [hy, Ne.symm hy, decide_false, Bool.false_eq_true, ↓reduceIte,
                          and_false, Nat.add_zero]
                        exact Nat.zero_add _
                    · simp only [hx, Ne.symm hx, ↓reduceIte, false_and, and_false, Nat.add_zero]
                  · have hsame : dartLiveAdj cf.chainNbrs cf.origAlive a =
                        dartLiveAdj cf2.chainNbrs cf2.origAlive a := by
                      refine dartLiveAdj_congr_alive cf.chainNbrs fun j hidx ↦ ?_
                      have hji : j ≠ i := fun hj ↦ by
                        subst j
                        rcases eq_left_or_right_of_dartEdgeIdx hidx with h | h
                        · exact ha1 h
                        · exact ha2 h
                      simp [cf2, hji]
                    rw [hsame]
                    have hi1 : (if a = d₁ ∧ x = c₁ ∧ y = c₂ then 1 else 0) = 0 :=
                      ite_eq_right_iff.mpr fun h ↦ absurd h.1 ha1
                    have hi2 : (if a = d₂ ∧ x = c₂ ∧ y = c₁ then 1 else 0) = 0 :=
                      ite_eq_right_iff.mpr fun h ↦ absurd h.1 ha2
                    rw [hi1, hi2, Nat.add_zero]
              rw [Finset.sum_congr rfl (fun a _ ↦ hpt a), Finset.sum_add_distrib,
                Finset.sum_add_distrib]
              have hs1 : (Finset.univ.sum fun a : Fin (N + 2 * cf.m₀) ↦
                  if a = d₁ ∧ x = c₁ ∧ y = c₂ then (1 : ℕ) else 0) =
                  if x = c₁ ∧ y = c₂ then 1 else 0 := by
                by_cases h1 : x = c₁ ∧ y = c₂
                · simp [h1]
                · simp [h1]
              have hs2 : (Finset.univ.sum fun a : Fin (N + 2 * cf.m₀) ↦
                  if a = d₂ ∧ x = c₂ ∧ y = c₁ then (1 : ℕ) else 0) =
                  if x = c₂ ∧ y = c₁ then 1 else 0 := by
                by_cases h2 : x = c₂ ∧ y = c₁
                · simp [h2]
                · simp [h2]
              rw [hs1, hs2]
              by_cases h1 : x = c₁ ∧ y = c₂ <;> by_cases h2 : x = c₂ ∧ y = c₁
              · exact absurd (h1.1.trans h2.2.symm) hxy
              · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
                  ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl h1) h), Nat.add_zero]
              · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
                  ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
                  ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr h2) h), Nat.add_zero]
              · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
                  ite_eq_right_iff.mpr (fun h ↦ False.elim (h.elim h1 h2)), Nat.add_zero]
            have hcd₁2 : cf2.clusterOf d₁ = some c₁ := hcd₁
            have hcd₂2 : cf2.clusterOf d₂ = some c₂ := hcd₂
            dsimp only
            by_cases hcne : c₁ ≠ c₂
            · refine ite_apply_pos hcne (fun p3 : ClusterForest N × ℕ ↦
                { p3.1 with comp := p3.1.recomputeComp.1 }.adj =
                  applyConnOp cf.adj (.delete u v) ∧
                { p3.1 with comp := p3.1.recomputeComp.1 }.stepCount = cf.stepCount + 1 ∧
                { p3.1 with comp := p3.1.recomputeComp.1 }.Valid ∧
                (cf.promote d₁).2 + p3.2 + p3.1.recomputeComp.2 + 1 ≤ clusterUpdateCap N) ?_
              dsimp only
              let cf3 : ClusterForest N :=
                { cf2 with
                  pairCount := fun a b ↦
                    if (a = c₁ ∧ b = c₂) ∨ (a = c₂ ∧ b = c₁) then cf2.pairCount a b - 1
                    else cf2.pairCount a b }
              have hcore3 : ClusterForest.CoreInv cf3 := by
                refine ⟨hc1.z_pos, hc1.z_le, hc1.chain_eq, hc1.edgeAt_can, hc1.edgeAt_inj,
                  hc1.origIdx_spec, hadj2, hdisj2, hc1.delta_can, hc1.delta_active,
                  hc1.clusterOf_lt, hc1.cv_iff, hc1.cv_nd, hc1.cv_len, ?_, hc1.ce_len,
                  hc1.ce_conn, hc1.dv_iff, hc1.dv_nd, hc1.dv_len, hde2, hc1.de_len, hc1.de_conn,
                  hiso2, ?_⟩
                · intro a f hf
                  obtain ⟨hlive, h1, h2⟩ := hc1.ce_valid a f hf
                  rcases hlive_diff f.1 f.2 hlive with hok | ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩
                  · exact ⟨hok, h1, h2⟩
                  · exfalso; rw [hf1, hcd₁] at h1; rw [hf2, hcd₂] at h2
                    exact hcne (Option.some.inj (h1.trans h2.symm))
                  · exfalso; rw [hf1, hcd₂] at h1; rw [hf2, hcd₁] at h2
                    exact hcne (Option.some.inj (h2.trans h1.symm))
                · intro x y hxy
                  change (if (x = c₁ ∧ y = c₂) ∨ (x = c₂ ∧ y = c₁) then cf.pairCount x y - 1
                    else cf.pairCount x y) =
                    refPairCount cf2.chainNbrs cf2.origAlive cf2.clusterOf x y
                  rw [show cf.pairCount x y =
                      refPairCount cf.chainNbrs cf.origAlive cf2.clusterOf x y
                    from hc1.pairCount_eq x y hxy, hpc_diff x y hxy]
                  split_ifs <;> omega
              have hdel3 : cf3.deltaEdges.length ≤ cf3.stepCount := by
                change cf.deltaEdges.length ≤ cf.stepCount + 1
                have := hv.delta_len; omega
              have hnum3 : cf3.numClusters < 2 * numBlocks N + 3 * cf3.stepCount := by
                change cf1.numClusters < 2 * numBlocks N + 3 * (cf.stepCount + 1)
                have h10 : cf1.numClusters ≤ cf.numClusters + 1 := hnum1
                have := hv.numClusters_bound; omega
              have hcap3 : cf3.numClusters ≤ clusterCap N := by
                change cf1.numClusters ≤ clusterCap N
                have h10 : cf1.numClusters ≤ cf.numClusters + 1 := hnum1
                omega
              have hdel3_hor : cf3.deltaEdges.length ≤ clusterHorizon N := by
                have h1 := hdel3; change cf3.deltaEdges.length ≤ cf.stepCount + 1 at h1; omega
              obtain ⟨hcomp3, hst3⟩ := recomputeComp_spec hN hcore3 hcap3 hdel3_hor
              refine ⟨rfl, rfl, valid_with_comp hcore3 hdel3 hnum3 hcomp3, ?_⟩
              have hz_bd := hv.z_le
              have hcalc : clusterUpdateCap N =
                  1620 * N * (5 * Nat.inverseAckermann (6 * N) + 48) +
                  380 * N * (5 * Nat.inverseAckermann (6 * N) + 48) + 4000 * N := by
                unfold clusterUpdateCap; ring
              have hz_le' : 3 * N * (5 * Nat.inverseAckermann (6 * N) + 6) ≤
                  380 * N * (5 * Nat.inverseAckermann (6 * N) + 48) :=
                Nat.mul_le_mul (by omega) (by omega)
              have hs3' : cf3.recomputeComp.2 ≤
                  1620 * N * (5 * Nat.inverseAckermann (6 * N) + 48) := hst3
              change (cf.promote d₁).2 + 1 + cf3.recomputeComp.2 + 1 ≤ _
              omega
            · refine ite_apply_neg hcne (fun p3 : ClusterForest N × ℕ ↦
                { p3.1 with comp := p3.1.recomputeComp.1 }.adj =
                  applyConnOp cf.adj (.delete u v) ∧
                { p3.1 with comp := p3.1.recomputeComp.1 }.stepCount = cf.stepCount + 1 ∧
                { p3.1 with comp := p3.1.recomputeComp.1 }.Valid ∧
                (cf.promote d₁).2 + p3.2 + p3.1.recomputeComp.2 + 1 ≤ clusterUpdateCap N) ?_
              dsimp only
              have hceq : c₁ = c₂ := Classical.byContradiction hcne
              subst hceq
              have hpc2 : ∀ x y, x ≠ y →
                  cf2.pairCount x y =
                    refPairCount cf2.chainNbrs cf2.origAlive cf2.clusterOf x y := by
                intro x y hxy
                change cf.pairCount x y = _
                rw [show cf.pairCount x y = refPairCount cf.chainNbrs cf.origAlive cf2.clusterOf x y
                  from hc1.pairCount_eq x y hxy, hpc_diff x y hxy]
                have hnot : ¬((x = c₁ ∧ y = c₁) ∨ (x = c₁ ∧ y = c₁)) := fun h ↦
                  h.elim (fun h1 ↦ hxy (h1.1.trans h1.2.symm)) (fun h1 ↦ hxy (h1.1.trans h1.2.symm))
                simp only [hnot, ↓reduceIte, Nat.add_zero]
              obtain ⟨hcore3, ha3, hd3, hs3, hnum3, hst2⟩ :=
                ClusterForest.splitCluster_spec (cf := cf2)
                  hc1.z_pos hc1.z_le hc1.chain_eq hc1.edgeAt_can hc1.edgeAt_inj hc1.origIdx_spec
                  hadj2 hdisj2 hc1.delta_can hc1.delta_active hc1.clusterOf_lt hc1.cv_iff hc1.cv_nd
                  hc1.cv_len
                  (fun a ha f hf ↦ by
                    obtain ⟨hlive, h1, h2⟩ := hc1.ce_valid a f hf
                    rcases hlive_diff f.1 f.2 hlive with hok | ⟨hf1, _⟩ | ⟨hf1, _⟩
                    · exact ⟨hok, h1, h2⟩
                    · rw [hf1, hcd₁] at h1; exact absurd (Option.some.inj h1).symm ha
                    · rw [hf1, hcd₂] at h1; exact absurd (Option.some.inj h1).symm ha)
                  (fun f hf ↦ let ⟨hlive, h1, h2⟩ := hc1.ce_valid c₁ f hf
                    ⟨hlive_diff f.1 f.2 hlive, h1, h2⟩)
                  hc1.ce_len hc1.ce_conn hc1.dv_iff hc1.dv_nd hc1.dv_len hde2 hc1.de_len hc1.de_conn
                  hiso2 hpc2 hcd₁2 hcd₂2
              let cf3 := (cf2.splitCluster c₁ d₁).1
              have hdel3 : cf3.deltaEdges.length ≤ cf3.stepCount := by
                rw [hd3, hs3]; change cf.deltaEdges.length ≤ cf.stepCount + 1
                have := hv.delta_len; omega
              have hnum3' : cf3.numClusters < 2 * numBlocks N + 3 * cf3.stepCount := by
                rw [hs3]; change cf3.numClusters < 2 * numBlocks N + 3 * (cf.stepCount + 1)
                have h32 : cf3.numClusters ≤ cf2.numClusters + 1 := hnum3
                have h21 : cf2.numClusters = cf1.numClusters := rfl
                have h10 : cf1.numClusters ≤ cf.numClusters + 1 := hnum1
                have := hv.numClusters_bound; omega
              have hcap3 : cf3.numClusters ≤ clusterCap N := by
                have h32 : cf3.numClusters ≤ cf2.numClusters + 1 := hnum3
                have h21 : cf2.numClusters = cf1.numClusters := rfl
                have h10 : cf1.numClusters ≤ cf.numClusters + 1 := hnum1
                omega
              have hdel3_hor : cf3.deltaEdges.length ≤ clusterHorizon N := by
                have h1 := hdel3; rw [hs3] at h1
                change cf3.deltaEdges.length ≤ cf.stepCount + 1 at h1; omega
              obtain ⟨hcomp3, hst3⟩ := recomputeComp_spec hN hcore3 hcap3 hdel3_hor
              refine ⟨ha3, hs3, valid_with_comp hcore3 hdel3 hnum3' hcomp3, ?_⟩
              have hz_bd := hv.z_le
              have hcalc : clusterUpdateCap N =
                  1620 * N * (5 * Nat.inverseAckermann (6 * N) + 48) +
                  380 * N * (5 * Nat.inverseAckermann (6 * N) + 48) + 4000 * N := by
                unfold clusterUpdateCap; ring
              have h61z : 61 * (3 * N * (5 * Nat.inverseAckermann (6 * N) + 6)) ≤
                  380 * N * (5 * Nat.inverseAckermann (6 * N) + 48) := by
                have : 61 * (3 * N * (5 * Nat.inverseAckermann (6 * N) + 6)) =
                    183 * N * (5 * Nat.inverseAckermann (6 * N) + 6) := by ring
                rw [this]
                exact Nat.mul_le_mul (by omega) (by omega)
              have hs1' : (cf.promote d₁).2 ≤ cf.z := hst1
              have hs2' : (cf2.splitCluster c₁ d₁).2 ≤ 60 * cf.z + 1 := hst2
              have hs3' : cf3.recomputeComp.2 ≤
                  1620 * N * (5 * Nat.inverseAckermann (6 * N) + 48) := hst3
              change (cf.promote d₁).2 + (cf2.splitCluster c₁ d₁).2 + cf3.recomputeComp.2 + 1 ≤ _
              omega

end

end Papers.arxiv_2602_23401
