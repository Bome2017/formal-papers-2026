module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grittin Nuntasombat, Nattawut Phetmak,
   Jittat Fakcharoenphol, "Robust Bichromatic Classification in 3D Using Planes and Slices",
   arXiv:2607.19754, https://arxiv.org/abs/2607.19754, DOI:
   https://doi.org/10.1109/ECTI-CON64996.2025.11100624. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19754.Defs
public import Papers.arxiv_2607_19754.PlaneTightening
public import Papers.arxiv_2607_19754.UpperEnvelopePlanar
public import Papers.arxiv_2607_19754.HalfplaneCandidates
public import Papers.arxiv_2607_19754.IntervalSweep1D
public import Papers.arxiv_2607_19754.ConvexChain2D

/-!
# 2D Convex Polygons, Vertical-Line Sweeps, and Chain Refinement for Section 5.1

This module implements `solveSliceRedT` and proves **Theorem 5.1** (`main.tex:883-885`): given
finite nodup point sets `R, B ⊆ ℝ³` (`n = |R| + |B|`), an optimal slice classifier minimizing
`k_R` subject to `k_B = 0` can be computed in `O(n³ log n)` Real-RAM ticks without any
general-position assumptions.

## Algorithm overview

For each coordinate axis direction `k : Fin 6` (`axisTransform k`), Lemma 3.5 reduces non-vertical
feasible slices to dual slopes `(x, y) ∈ ℝ²` with vertical segment `[L(B*)(x, y), U(B*)(x, y)]`.
A red point `r ∈ R` is correctly classified (`r ∉ interior W`) iff `(x, y) ∈ P_r^+ ∪ P_r^-`, where
`P_r^+ = { ∀ b ∈ B, b*(x, y) ≤ r*(x, y) }` and `P_r^- = { ∀ b ∈ B, r*(x, y) ≤ b*(x, y) }` are
closed 2D convex polygons represented by `Poly2D` (an `x`-interval plus lower and upper `PLChain`s
built in `O(|B| log |B|)`).

By `polyhedron_2d_dichotomy`, an optimal slope `(x*, y*)` lies either at `x = 0`, on one of the
`≤ 4|R|` vertical boundary lines `x = P_r^±.xRange.{lo, hi}`, or on one of the `≤ 4|R|`
piecewise-linear chains `y = P_r^±.{lower, upper}(x)`. Sweeping each vertical line takes `O(n²)`;
sweeping each chain refines it against every `P_r^±` via `zipSegmentedT`, coalesces each red
point's intervals into strictly disjoint intervals, and runs `maxOverlapSweepT` in `O(n² log n)`,
giving `O(n³ log n)` ticks overall.
-/

namespace Papers.arxiv_2607_19754

open Cslib.Algorithms.Lean

private theorem length_flatMap_le {α β : Type} (xs : List α) (f : α → List β) (K : ℕ)
    (hK : ∀ x, (f x).length ≤ K) : (xs.flatMap f).length ≤ xs.length * K := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := hK x; omega

/-! ## Half-Open Refinement Property for Continuous `PLChain`s -/

/-- If a continuous valid `PLChain` equals a constant affine piece `mc` on the half-open interval
`[I.lo, I.hi)` (with `I.lo < I.hi`), then `ch.evalAt x = mc.1 * x + mc.2` on the entire closed
interval `I` (including `x = I.hi`). -/
private theorem plChain_evalAt_eq_of_halfOpen {ch : PLChain} (hch : ch.ContinuousValid)
    {I : ClosedInterval} {mc : ℝ × ℝ}
    (hlt : ∀ a b, I.lo = some a → I.hi = some b → a < b)
    (hhalf : ∀ x : ℝ, (∀ a, I.lo = some a → a ≤ x) →
      (∀ b, I.hi = some b → x < b) → ch.eval x = mc)
    {x : ℝ} (hx : I.mem x) :
    ch.evalAt x = mc.1 * x + mc.2 := by
  classical
  cases hhi : I.hi with
  | none =>
    have heq := hhalf x hx.1 (fun _ hb ↦ by rw [hhi] at hb; cases hb)
    rw [PLChain.evalAt_eq, heq]
  | some b =>
    have hxb : x ≤ b := hx.2 b hhi
    rcases lt_or_eq_of_le hxb with hlt_x | hxb_eq
    · have heq := hhalf x hx.1 (fun b' hb' ↦ by rw [hhi] at hb'; cases hb'; exact hlt_x)
      rw [PLChain.evalAt_eq, heq]
    · subst x
      -- `x = b`: pick `y < b` strictly above `I.lo` and all breakpoints of `ch` below `b`.
      let leftBps : Finset ℝ :=
        (ch.rest.map Prod.fst).toFinset.filter (· < b) ∪
          (match I.lo with | some a => {a} | none => ∅)
      let y : ℝ := if h : leftBps.Nonempty then (leftBps.max' h + b) / 2 else b - 1
      have hy_lt : y < b := by
        dsimp only [y]
        split_ifs with h
        · have hmem := Finset.max'_mem leftBps h
          rcases Finset.mem_union.mp hmem with h1 | h2
          · have := (Finset.mem_filter.mp h1).2; linarith
          · cases hlo : I.lo with
            | none => simp [hlo] at h2
            | some a =>
              simp only [hlo, Finset.mem_singleton] at h2
              have hab := hlt a b hlo hhi; linarith
        · linarith
      have hy_lo : ∀ a, I.lo = some a → a ≤ y := by
        intro a ha
        have ha_mem : a ∈ leftBps := Finset.mem_union_right _ (by simp [ha])
        have hne : leftBps.Nonempty := ⟨a, ha_mem⟩
        have hle := Finset.le_max' leftBps a ha_mem
        have hab := hlt a b ha hhi
        simp only [y, hne, ↓reduceDIte]
        have hmax_lt : leftBps.max' hne < b := by
          have hm := Finset.max'_mem leftBps hne
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact (Finset.mem_filter.mp h1).2
          · simp only [ha, Finset.mem_singleton] at h2; rw [h2]; exact hab
        linarith
      have hy_above_bp : ∀ p ∈ ch.rest, p.1 < b → p.1 < y := by
        intro p hp hpb
        have hp_mem : p.1 ∈ leftBps := Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩), hpb⟩)
        have hne : leftBps.Nonempty := ⟨p.1, hp_mem⟩
        have hle := Finset.le_max' leftBps p.1 hp_mem
        simp only [y, hne, ↓reduceDIte]; linarith
      -- Find the interval `seg ∈ ch.toIntervals` containing `y`.
      rcases (ch.toIntervals_spec hch.1).2.2 y with ⟨seg, hseg, hy_seg, hev_seg⟩
      have hseg_eq_mc : seg.2 = mc := by
        rw [hev_seg]
        exact hhalf y hy_lo (fun b' hb' ↦ by rw [hhi] at hb'; cases hb'; exact hy_lt)
      -- Show `seg.1.mem b` (since `seg.1.hi` is a breakpoint of `ch`, so cannot lie in `[y, b)`).
      have hseg_b : seg.1.mem b := by
        refine ⟨fun a ha ↦ (hy_seg.1 a ha).trans hy_lt.le, fun c hc ↦ ?_⟩
        by_contra hgt; push Not at hgt
        have hcb : c < b := hgt
        -- Every finite `seg.1.hi = some c` for `seg ∈ ch.toIntervals` is a breakpoint in `ch.rest`!
        have hc_bp : ∃ p ∈ ch.rest, p.1 = c := Segmented.toIntervals_hi_mem_rest ch hseg hc
        rcases hc_bp with ⟨p, hp, rfl⟩
        have hpy := hy_above_bp p hp hcb
        have hyp := hy_seg.2 p.1 hc
        linarith
      rw [ch.evalAt_eq_on_interval hch hseg hseg_b, hseg_eq_mc]

/-! ## Linear Two-Pointer Merge of `LeLo`-Sorted Closed Intervals -/

private noncomputable def leLoBool (a b : Option ℝ) : Bool := by
  classical
  exact match a, b with
  | none, _ => true
  | some _, none => false
  | some x, some y => decide (x ≤ y)

private theorem leLoBool_eq_true_iff (a b : Option ℝ) : leLoBool a b = true ↔ LeLo a b := by
  classical
  unfold leLoBool
  cases a <;> cases b <;> simp [leLo_none_left, not_leLo_some_none, leLo_some_some]

/-- Merge two lists of closed intervals sorted by `LeLo` in linear `TimeM ℕ` ticks. -/
public noncomputable def mergeLeLoT :
    List ClosedInterval → List ClosedInterval → TimeM ℕ (List ClosedInterval)
  | [], ys => stepT (ys.length + 1) ys
  | xs, [] => stepT (xs.length + 1) xs
  | x :: xs, y :: ys =>
    if leLoBool x.lo y.lo then do
      TimeM.tick 1
      let rest ← mergeLeLoT xs (y :: ys)
      pure (x :: rest)
    else do
      TimeM.tick 1
      let rest ← mergeLeLoT (x :: xs) ys
      pure (y :: rest)
termination_by xs ys => xs.length + ys.length

public theorem mergeLeLoT_spec :
    ∀ (xs ys : List ClosedInterval),
      xs.Pairwise (fun I J ↦ LeLo I.lo J.lo) →
      ys.Pairwise (fun I J ↦ LeLo I.lo J.lo) →
      let res := (mergeLeLoT xs ys).ret
      res.length = xs.length + ys.length ∧
      (mergeLeLoT xs ys).time ≤ 2 * (xs.length + ys.length) + 1 ∧
      res.Pairwise (fun I J ↦ LeLo I.lo J.lo) ∧
      (∀ I, I ∈ res ↔ I ∈ xs ∨ I ∈ ys) := by
  intro xs ys
  induction hn : xs.length + ys.length using Nat.strong_induction_on generalizing xs ys with
  | ind m ih =>
    intro hxs hys
    cases xs with
    | nil =>
      simp only [List.length_nil, zero_add] at hn
      simp only [mergeLeLoT, ret_stepT, time_stepT, List.not_mem_nil, false_or]
      exact ⟨by omega, by omega, hys, fun _ ↦ trivial⟩
    | cons x xs =>
      cases ys with
      | nil =>
        simp only [List.length_nil, add_zero] at hn
        simp only [mergeLeLoT, ret_stepT, time_stepT, List.not_mem_nil, or_false]
        exact ⟨by omega, by omega, hxs, fun _ ↦ trivial⟩
      | cons y ys =>
        rcases List.pairwise_cons.mp hxs with ⟨hx_le, hxs_pw⟩
        rcases List.pairwise_cons.mp hys with ⟨hy_le, hys_pw⟩
        rw [mergeLeLoT]
        simp only [List.length_cons] at hn
        split_ifs with hxy
        · have hle_xy : LeLo x.lo y.lo := (leLoBool_eq_true_iff _ _).mp hxy
          have hrec := ih (xs.length + (ys.length + 1)) (by omega)
            xs (y :: ys) (by simp) hxs_pw hys
          simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
            TimeM.time_tick, TimeM.time_pure, add_zero, List.length_cons] at hrec ⊢
          refine ⟨by omega, by omega, ?_, ?_⟩
          · rw [List.pairwise_cons]
            refine ⟨fun I hI ↦ ?_, hrec.2.2.1⟩
            rcases (hrec.2.2.2 I).mp hI with h1 | h2
            · exact hx_le I h1
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · exact hle_xy
              · exact leLo_trans hle_xy (hy_le I h2')
          · intro I; simp only [List.mem_cons, hrec.2.2.2 I]; tauto
        · have hle_yx : LeLo y.lo x.lo := by
            have hnot : ¬ LeLo x.lo y.lo := fun h ↦ hxy ((leLoBool_eq_true_iff _ _).mpr h)
            exact (leLo_total x.lo y.lo).resolve_left hnot
          have hrec := ih ((xs.length + 1) + ys.length) (by omega)
            (x :: xs) ys (by simp) hxs hys_pw
          simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
            TimeM.time_tick, TimeM.time_pure, add_zero, List.length_cons] at hrec ⊢
          refine ⟨by omega, by omega, ?_, ?_⟩
          · rw [List.pairwise_cons]
            refine ⟨fun I hI ↦ ?_, hrec.2.2.1⟩
            rcases (hrec.2.2.2 I).mp hI with h1 | h2
            · rcases List.mem_cons.mp h1 with rfl | h1'
              · exact hle_yx
              · exact leLo_trans hle_yx (hx_le I h1')
            · exact hy_le I h2
          · intro I; simp only [List.mem_cons, hrec.2.2.2 I]; tauto

/-! ## 2D Convex Polygon Representation `Poly2D` -/

/-- A closed 2D convex polygon `{ (x, y) | x ∈ xRange ∧ lower(x) ≤ y ≤ upper(x) }` (empty if
`xOk = false`). -/
public structure Poly2D where
  /-- Whether the vertical (`y`-free) constraints are consistent. -/
  xOk : Bool
  /-- Feasible `x`-interval from vertical constraints. -/
  xRange : ClosedInterval
  /-- Optional convex lower boundary chain `lower.evalAt x ≤ y`. -/
  lower : Option PLChain
  /-- Optional concave upper boundary chain `y ≤ upper.evalAt x`. -/
  upper : Option PLChain

/-- Membership `(x, y) ∈ P`. -/
@[expose] public def Poly2D.mem (P : Poly2D) (x y : ℝ) : Prop :=
  P.xOk = true ∧ P.xRange.mem x ∧
    (∀ ch, P.lower = some ch → ch.evalAt x ≤ y) ∧
    (∀ ch, P.upper = some ch → y ≤ ch.evalAt x)

/-- Well-formedness and piece-count bound `≤ k` for `Poly2D`. -/
@[expose] public def Poly2D.Valid (k : ℕ) (P : Poly2D) : Prop :=
  (∀ ch, P.lower = some ch → ch.ContinuousValid ∧ ch.rest.length + 1 ≤ k) ∧
  (∀ ch, P.upper = some ch → ch.ContinuousValid ∧ ch.rest.length + 1 ≤ k)

/-- Build a `Poly2D` representing `{ (x, y) | ∀ (a, b, c) ∈ hs, a * x + b * y ≤ c }` in
`O(|hs| log |hs|)` Real-RAM ticks. -/
public noncomputable def buildPoly2DT (hs : List (ℝ × ℝ × ℝ)) : TimeM ℕ Poly2D := by
  classical
  exact do
    let part ← foldlT
      (fun (st : Bool × ClosedInterval × List (ℝ × ℝ) × List (ℝ × ℝ)) (h : ℝ × ℝ × ℝ) ↦
        let a := h.1; let b := h.2.1; let c := h.2.2
        if 0 < b then
          stepT 1 (st.1, st.2.1, st.2.2.1, (-a / b, c / b) :: st.2.2.2)
        else if b < 0 then
          stepT 1 (st.1, st.2.1, (-a / b, c / b) :: st.2.2.1, st.2.2.2)
        else
          match solveLinIneq1D a (-c) with
          | none => stepT 1 (false, st.2.1, st.2.2.1, st.2.2.2)
          | some I =>
            match interClosedOpt st.2.1 I with
            | none => stepT 1 (false, st.2.1, st.2.2.1, st.2.2.2)
            | some J => stepT 1 (st.1, J, st.2.2.1, st.2.2.2))
      (true, ⟨none, none⟩, [], []) hs
    let loOpt ← buildUpperEnv2DT part.2.2.1
    let hiOpt ← buildLowerEnv2DT part.2.2.2
    TimeM.tick 1
    pure ⟨part.1, part.2.1, loOpt, hiOpt⟩

public theorem buildPoly2DT_spec (hs : List (ℝ × ℝ × ℝ)) :
    let P := (buildPoly2DT hs).ret
    P.Valid hs.length ∧
    (∀ x y : ℝ, P.mem x y ↔ ∀ h ∈ hs, h.1 * x + h.2.1 * y ≤ h.2.2) ∧
    (∀ x : ℝ, (P.xOk = true ∧ P.xRange.mem x) ↔ ∀ h ∈ hs, h.2.1 = 0 → h.1 * x ≤ h.2.2) ∧
    (buildPoly2DT hs).time ≤ 2 * hs.length * Nat.clog 2 hs.length + 24 * hs.length + 30 := by
  classical
  let step : (Bool × ClosedInterval × List (ℝ × ℝ) × List (ℝ × ℝ)) → (ℝ × ℝ × ℝ) →
      (Bool × ClosedInterval × List (ℝ × ℝ) × List (ℝ × ℝ)) := fun st h ↦
    let a := h.1; let b := h.2.1; let c := h.2.2
    if 0 < b then (st.1, st.2.1, st.2.2.1, (-a / b, c / b) :: st.2.2.2)
    else if b < 0 then (st.1, st.2.1, (-a / b, c / b) :: st.2.2.1, st.2.2.2)
    else
      match solveLinIneq1D a (-c) with
      | none => (false, st.2.1, st.2.2.1, st.2.2.2)
      | some I =>
        match interClosedOpt st.2.1 I with
        | none => (false, st.2.1, st.2.2.1, st.2.2.2)
        | some J => (st.1, J, st.2.2.1, st.2.2.2)
  have hfold : ∀ (xs : List (ℝ × ℝ × ℝ))
      (st : Bool × ClosedInterval × List (ℝ × ℝ) × List (ℝ × ℝ)),
      let res := xs.foldl step st
      res.2.2.1.length ≤ st.2.2.1.length + xs.length ∧
      res.2.2.2.length ≤ st.2.2.2.length + xs.length ∧
      (∀ x : ℝ, (res.1 = true ∧ res.2.1.mem x) ↔
        (st.1 = true ∧ st.2.1.mem x) ∧ ∀ h ∈ xs, h.2.1 = 0 → h.1 * x ≤ h.2.2) ∧
      (∀ mc, mc ∈ res.2.2.1 ↔ mc ∈ st.2.2.1 ∨
        ∃ h ∈ xs, h.2.1 < 0 ∧ mc = (-h.1 / h.2.1, h.2.2 / h.2.1)) ∧
      (∀ mc, mc ∈ res.2.2.2 ↔ mc ∈ st.2.2.2 ∨
        ∃ h ∈ xs, 0 < h.2.1 ∧ mc = (-h.1 / h.2.1, h.2.2 / h.2.1)) := by
    intro xs
    induction xs with
    | nil =>
      intro st; simp
    | cons h xs ih =>
      intro st
      simp only [List.foldl_cons, List.length_cons]
      have hrec := ih (step st h)
      have hstep_props :
          (step st h).2.2.1.length ≤ st.2.2.1.length + 1 ∧
          (step st h).2.2.2.length ≤ st.2.2.2.length + 1 ∧
          (∀ x : ℝ, ((step st h).1 = true ∧ (step st h).2.1.mem x) ↔
            (st.1 = true ∧ st.2.1.mem x) ∧ (h.2.1 = 0 → h.1 * x ≤ h.2.2)) ∧
          (∀ mc, mc ∈ (step st h).2.2.1 ↔
            mc ∈ st.2.2.1 ∨ (h.2.1 < 0 ∧ mc = (-h.1 / h.2.1, h.2.2 / h.2.1))) ∧
          (∀ mc, mc ∈ (step st h).2.2.2 ↔
            mc ∈ st.2.2.2 ∨ (0 < h.2.1 ∧ mc = (-h.1 / h.2.1, h.2.2 / h.2.1))) := by
        dsimp only [step]
        split_ifs with hb_pos hb_neg
        · refine ⟨Nat.le_succ _, by simp, fun x ↦ ?_, fun mc ↦ ?_, fun mc ↦ ?_⟩
          · have hne : h.2.1 ≠ 0 := hb_pos.ne'; simp [hne]
          · have hnot : ¬ h.2.1 < 0 := not_lt.mpr hb_pos.le; simp [hnot]
          · simp [hb_pos, or_comm]
        · refine ⟨by simp, Nat.le_succ _, fun x ↦ ?_, fun mc ↦ ?_, fun mc ↦ ?_⟩
          · have hne : h.2.1 ≠ 0 := hb_neg.ne; simp [hne]
          · simp [hb_neg, or_comm]
          · simp [hb_pos]
        · have hb0 : h.2.1 = 0 := le_antisymm (not_lt.mp hb_pos) (not_lt.mp hb_neg)
          cases hs1 : solveLinIneq1D h.1 (-h.2.2) with
          | none =>
            refine ⟨Nat.le_succ _, Nat.le_succ _, fun x ↦ ?_, fun mc ↦ by simp [hb_neg],
              fun mc ↦ by simp [hb_pos]⟩
            have hnot : ¬ (h.1 * x + -h.2.2 ≤ 0) := by
              rw [← solveLinIneq1D_spec, hs1]; simp
            have hnot' : ¬ (h.1 * x ≤ h.2.2) := fun hle ↦ hnot (by linarith)
            simp [hb0, hnot']
          | some I =>
            dsimp only
            cases hs2 : interClosedOpt st.2.1 I with
            | none =>
              dsimp only
              refine ⟨Nat.le_succ _, Nat.le_succ _, fun x ↦ ?_, fun mc ↦ by simp [hb_neg],
                fun mc ↦ by simp [hb_pos]⟩
              simp only [Bool.false_eq_true, false_and, false_iff, not_and]
              intro ⟨_, hxst⟩ hle
              have hxI : I.mem x := by
                have hspec := (solveLinIneq1D_spec h.1 (-h.2.2) x).mpr (by linarith [hle hb0])
                rw [hs1] at hspec; rcases hspec with ⟨I', hI', hm⟩; cases hI'; exact hm
              have hspec2 := (interClosedOpt_spec st.2.1 I x).mpr ⟨hxst, hxI⟩
              rw [hs2] at hspec2; simp at hspec2
            | some J =>
              dsimp only
              refine ⟨Nat.le_succ _, Nat.le_succ _, fun x ↦ ?_, fun mc ↦ by simp [hb_neg],
                fun mc ↦ by simp [hb_pos]⟩
              have hJ : J.mem x ↔ st.2.1.mem x ∧ I.mem x := by
                have hspec2 := interClosedOpt_spec st.2.1 I x
                rw [hs2] at hspec2; simpa using hspec2
              have hI : I.mem x ↔ h.1 * x ≤ h.2.2 := by
                have hspec1 := solveLinIneq1D_spec h.1 (-h.2.2) x
                rw [hs1] at hspec1
                constructor
                · intro hm; have := hspec1.mp ⟨I, rfl, hm⟩; linarith
                · intro hle; rcases hspec1.mpr (by linarith) with ⟨I', hI', hm⟩
                  cases hI'; exact hm
              simp only [hb0, true_implies, hJ, hI]; tauto
      refine ⟨by omega, by omega, fun x ↦ ?_, fun mc ↦ ?_, fun mc ↦ ?_⟩
      · rw [hrec.2.2.1 x, hstep_props.2.2.1 x]
        simp only [List.mem_cons, forall_eq_or_imp]; tauto
      · rw [hrec.2.2.2.1 mc, hstep_props.2.2.2.1 mc]
        simp only [List.mem_cons, exists_eq_or_imp]; tauto
      · rw [hrec.2.2.2.2 mc, hstep_props.2.2.2.2 mc]
        simp only [List.mem_cons, exists_eq_or_imp]; tauto
  have hpart := hfold hs (true, ⟨none, none⟩, [], [])
  set part := hs.foldl step (true, ⟨none, none⟩, [], [])
  have hpart_ret : (foldlT (fun (st : Bool × ClosedInterval × List (ℝ × ℝ) × List (ℝ × ℝ))
      (h : ℝ × ℝ × ℝ) ↦
        let a := h.1; let b := h.2.1; let c := h.2.2
        if 0 < b then stepT 1 (st.1, st.2.1, st.2.2.1, (-a / b, c / b) :: st.2.2.2)
        else if b < 0 then stepT 1 (st.1, st.2.1, (-a / b, c / b) :: st.2.2.1, st.2.2.2)
        else
          match solveLinIneq1D a (-c) with
          | none => stepT 1 (false, st.2.1, st.2.2.1, st.2.2.2)
          | some I =>
            match interClosedOpt st.2.1 I with
            | none => stepT 1 (false, st.2.1, st.2.2.1, st.2.2.2)
            | some J => stepT 1 (st.1, J, st.2.2.1, st.2.2.2))
      (true, ⟨none, none⟩, [], []) hs).ret = part := by
    rw [ret_foldlT]; congr 1; funext st h
    dsimp only [step]
    split_ifs
    · exact ret_stepT 1 _
    · exact ret_stepT 1 _
    · cases solveLinIneq1D h.1 (-h.2.2) with
      | none => exact ret_stepT 1 _
      | some I =>
        dsimp only
        cases interClosedOpt st.2.1 I with
        | none => exact ret_stepT 1 _
        | some J => exact ret_stepT 1 _
  have hlo := buildUpperEnv2DT_spec part.2.2.1
  have hhi := buildLowerEnv2DT_spec part.2.2.2
  have hlo_len : part.2.2.1.length ≤ hs.length := by simpa using hpart.1
  have hhi_len : part.2.2.2.length ≤ hs.length := by simpa using hpart.2.1
  have hret_eq : (buildPoly2DT hs).ret =
      ⟨part.1, part.2.1, (buildUpperEnv2DT part.2.2.1).ret,
        (buildLowerEnv2DT part.2.2.2).ret⟩ := by
    unfold buildPoly2DT
    simp only [TimeM.ret_bind, TimeM.ret_pure, hpart_ret]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hret_eq]
    refine ⟨fun ch hch ↦ ?_, fun ch hch ↦ ?_⟩
    · have hne : part.2.2.1 ≠ [] := fun h0 ↦ by rw [hlo.1 h0] at hch; cases hch
      rcases hlo.2.1 hne with ⟨ch', hch', hv, hlen, _⟩
      rw [hch'] at hch; cases hch; exact ⟨hv, hlen.trans hlo_len⟩
    · have hne : part.2.2.2 ≠ [] := fun h0 ↦ by rw [hhi.1 h0] at hch; cases hch
      rcases hhi.2.1 hne with ⟨ch', hch', hv, hlen, _⟩
      rw [hch'] at hch; cases hch; exact ⟨hv, hlen.trans hhi_len⟩
  · intro x y
    rw [hret_eq]
    unfold Poly2D.mem
    dsimp only
    have hx_iff : (part.1 = true ∧ part.2.1.mem x) ↔ ∀ h ∈ hs, h.2.1 = 0 → h.1 * x ≤ h.2.2 := by
      have h0 := hpart.2.2.1 x
      have htriv : (true = true ∧ (ClosedInterval.mk none none).mem x) :=
        ⟨rfl, by simp [ClosedInterval.mem_iff]⟩
      simpa [htriv] using h0
    have hlo_iff : (∀ ch, (buildUpperEnv2DT part.2.2.1).ret = some ch → ch.evalAt x ≤ y) ↔
        ∀ h ∈ hs, h.2.1 < 0 → h.1 * x + h.2.1 * y ≤ h.2.2 := by
      by_cases hnil : part.2.2.1 = []
      · rw [hlo.1 hnil]
        simp only [reduceCtorEq, false_imp_iff, implies_true, true_iff]
        intro h hh hb
        have hmem : (-h.1 / h.2.1, h.2.2 / h.2.1) ∈ part.2.2.1 :=
          (hpart.2.2.2.1 _).mpr (Or.inr ⟨h, hh, hb, rfl⟩)
        rw [hnil] at hmem; simp at hmem
      · rcases hlo.2.1 hnil with ⟨ch, hch, _, _, heval⟩
        rw [hch]
        simp only [Option.some.injEq, forall_eq']
        constructor
        · intro hle h hh hb
          have hmem : (-h.1 / h.2.1, h.2.2 / h.2.1) ∈ part.2.2.1 :=
            (hpart.2.2.2.1 _).mpr (Or.inr ⟨h, hh, hb, rfl⟩)
          have h1 := ((heval x).2 _ hmem).trans hle
          dsimp only at h1
          have h2 : (-h.1 * x + h.2.2) / h.2.1 ≤ y := by
            have : (-h.1 / h.2.1) * x + h.2.2 / h.2.1 = (-h.1 * x + h.2.2) / h.2.1 := by ring
            linarith
          have h3 := (div_le_iff_of_neg hb).mp h2
          linarith
        · intro hall
          rcases (heval x).1 with ⟨mc, hmc, hmc_eq⟩
          rw [hmc_eq]
          rcases (hpart.2.2.2.1 mc).mp hmc with hnil' | ⟨h, hh, hb, rfl⟩
          · simp at hnil'
          · have hle := hall h hh hb
            dsimp only
            have h1 : (-h.1 * x + h.2.2) / h.2.1 ≤ y :=
              (div_le_iff_of_neg hb).mpr (by linarith)
            have : (-h.1 / h.2.1) * x + h.2.2 / h.2.1 = (-h.1 * x + h.2.2) / h.2.1 := by ring
            linarith
    have hhi_iff : (∀ ch, (buildLowerEnv2DT part.2.2.2).ret = some ch → y ≤ ch.evalAt x) ↔
        ∀ h ∈ hs, 0 < h.2.1 → h.1 * x + h.2.1 * y ≤ h.2.2 := by
      by_cases hnil : part.2.2.2 = []
      · rw [hhi.1 hnil]
        simp only [reduceCtorEq, false_imp_iff, implies_true, true_iff]
        intro h hh hb
        have hmem : (-h.1 / h.2.1, h.2.2 / h.2.1) ∈ part.2.2.2 :=
          (hpart.2.2.2.2 _).mpr (Or.inr ⟨h, hh, hb, rfl⟩)
        rw [hnil] at hmem; simp at hmem
      · rcases hhi.2.1 hnil with ⟨ch, hch, _, _, heval⟩
        rw [hch]
        simp only [Option.some.injEq, forall_eq']
        constructor
        · intro hle h hh hb
          have hmem : (-h.1 / h.2.1, h.2.2 / h.2.1) ∈ part.2.2.2 :=
            (hpart.2.2.2.2 _).mpr (Or.inr ⟨h, hh, hb, rfl⟩)
          have h1 := hle.trans ((heval x).2 _ hmem)
          dsimp only at h1
          have h2 : y ≤ (-h.1 * x + h.2.2) / h.2.1 := by
            have : (-h.1 / h.2.1) * x + h.2.2 / h.2.1 = (-h.1 * x + h.2.2) / h.2.1 := by ring
            linarith
          have h3 := (le_div_iff₀ hb).mp h2
          linarith
        · intro hall
          rcases (heval x).1 with ⟨mc, hmc, hmc_eq⟩
          rw [hmc_eq]
          rcases (hpart.2.2.2.2 mc).mp hmc with hnil' | ⟨h, hh, hb, rfl⟩
          · simp at hnil'
          · have hle := hall h hh hb
            dsimp only
            have h1 : y ≤ (-h.1 * x + h.2.2) / h.2.1 :=
              (le_div_iff₀ hb).mpr (by linarith)
            have : (-h.1 / h.2.1) * x + h.2.2 / h.2.1 = (-h.1 * x + h.2.2) / h.2.1 := by ring
            linarith
    rw [← and_assoc, hx_iff, hlo_iff, hhi_iff]
    constructor
    · rintro ⟨h0, hneg, hpos⟩ h hh
      rcases lt_trichotomy h.2.1 0 with hb | hb | hb
      · exact hneg h hh hb
      · rw [hb, zero_mul, add_zero]; exact h0 h hh hb
      · exact hpos h hh hb
    · intro hall
      exact ⟨fun h hh hb ↦ by have := hall h hh; rw [hb, zero_mul, add_zero] at this; exact this,
        fun h hh _ ↦ hall h hh, fun h hh _ ↦ hall h hh⟩
  · intro x
    rw [hret_eq]
    have h0 := hpart.2.2.1 x
    have htriv : (true = true ∧ (ClosedInterval.mk none none).mem x) :=
      ⟨rfl, by simp [ClosedInterval.mem_iff]⟩
    simpa [htriv] using h0
  · unfold buildPoly2DT
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, hpart_ret]
    let fPart : Bool × ClosedInterval × List (ℝ × ℝ) × List (ℝ × ℝ) → ℝ × ℝ × ℝ →
        TimeM ℕ (Bool × ClosedInterval × List (ℝ × ℝ) × List (ℝ × ℝ)) := fun st h ↦
      let a := h.1; let b := h.2.1; let c := h.2.2
      if 0 < b then stepT 1 (st.1, st.2.1, st.2.2.1, (-a / b, c / b) :: st.2.2.2)
      else if b < 0 then stepT 1 (st.1, st.2.1, (-a / b, c / b) :: st.2.2.1, st.2.2.2)
      else
        match solveLinIneq1D a (-c) with
        | none => stepT 1 (false, st.2.1, st.2.2.1, st.2.2.2)
        | some I =>
          match interClosedOpt st.2.1 I with
          | none => stepT 1 (false, st.2.1, st.2.2.1, st.2.2.2)
          | some J => stepT 1 (st.1, J, st.2.2.1, st.2.2.2)
    have ht1 := time_foldlT_le fPart 1 (fun st h ↦ by
      dsimp only [fPart]
      split_ifs
      · simp [time_stepT]
      · simp [time_stepT]
      · cases solveLinIneq1D h.1 (-h.2.2) with
        | none => simp [time_stepT]
        | some I =>
          dsimp only
          cases interClosedOpt st.2.1 I with
          | none => simp [time_stepT]
          | some J => simp [time_stepT]) (true, ⟨none, none⟩, [], []) hs
    have ht2 := hlo.2.2
    have ht3 := hhi.2.2
    have hclog1 : part.2.2.1.length * Nat.clog 2 part.2.2.1.length ≤
        hs.length * Nat.clog 2 hs.length :=
      Nat.mul_le_mul hlo_len (Nat.clog_mono_right 2 hlo_len)
    have hclog2 : part.2.2.2.length * Nat.clog 2 part.2.2.2.length ≤
        hs.length * Nat.clog 2 hs.length :=
      Nat.mul_le_mul hhi_len (Nat.clog_mono_right 2 hhi_len)
    have h2k : (2 * hs.length) * Nat.clog 2 hs.length = 2 * (hs.length * Nat.clog 2 hs.length) := by
      ring
    change (foldlT fPart (true, ⟨none, none⟩, [], []) hs).time +
      ((buildUpperEnv2DT part.2.2.1).time + ((buildLowerEnv2DT part.2.2.2).time + 1)) ≤ _
    omega

/-- Boundary saturation lemma: if `(x, y) ∈ P` (built from `hs`) saturates ANY nontrivial
constraint `h ∈ hs` (`h.1 ≠ 0 ∨ h.2.1 ≠ 0`, `h.1 * x + h.2.1 * y = h.2.2`), then `(x, y)` lies
on either a vertical endpoint `P.xRange.{lo, hi}` or one of the chains `P.{lower, upper}`. -/
public theorem poly2D_boundary_of_tight {hs : List (ℝ × ℝ × ℝ)} {x y : ℝ}
    (hmem : (buildPoly2DT hs).ret.mem x y)
    {h : ℝ × ℝ × ℝ} (hh : h ∈ hs) (hnz : h.1 ≠ 0 ∨ h.2.1 ≠ 0)
    (htight : h.1 * x + h.2.1 * y = h.2.2) :
    let P := (buildPoly2DT hs).ret
    P.xRange.lo = some x ∨ P.xRange.hi = some x ∨
    (∃ ch, P.lower = some ch ∧ ch.evalAt x = y) ∨
    (∃ ch, P.upper = some ch ∧ ch.evalAt x = y) := by
  classical
  have hspec := buildPoly2DT_spec hs
  set P := (buildPoly2DT hs).ret
  rcases lt_trichotomy h.2.1 0 with hb_neg | hb_zero | hb_pos
  · -- `h.2.1 < 0`: `y` hits `P.lower`!
    have hlo_ne : ∃ ch, P.lower = some ch := by
      by_contra hno; push Not at hno
      have hnone : P.lower = none := Option.eq_none_iff_forall_ne_some.mpr hno
      have hmem_low : P.mem x (y - 1) := by
        refine ⟨hmem.1, hmem.2.1, (fun ch hc ↦ by rw [hnone] at hc; cases hc),
          fun ch hc ↦ le_trans (by linarith) (hmem.2.2.2 ch hc)⟩
      have hbad := (hspec.2.1 x (y - 1)).mp hmem_low h hh
      nlinarith
    rcases hlo_ne with ⟨ch, hch⟩
    right; right; left
    refine ⟨ch, hch, le_antisymm (hmem.2.2.1 ch hch) ?_⟩
    by_contra hlt; push Not at hlt
    have hmem_low : P.mem x (ch.evalAt x) := by
      refine ⟨hmem.1, hmem.2.1, (fun ch' hc' ↦ by rw [hch] at hc'; cases hc'; exact le_rfl),
        fun ch' hc' ↦ (hmem.2.2.1 ch hch).trans (hmem.2.2.2 ch' hc')⟩
    have hbad := (hspec.2.1 x (ch.evalAt x)).mp hmem_low h hh
    nlinarith
  · -- `h.2.1 = 0`, so `h.1 ≠ 0`: `x` hits `P.xRange.lo` (`h.1 < 0`) or `P.xRange.hi` (`0 < h.1`)!
    have ha_ne : h.1 ≠ 0 := hnz.resolve_right (not_not.mpr hb_zero)
    have hx_eq : h.1 * x = h.2.2 := by rw [hb_zero, zero_mul, add_zero] at htight; exact htight
    rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
    · left
      cases hlo : P.xRange.lo with
      | none =>
        have hmem_l : P.xRange.mem (x - 1) :=
          ⟨(fun a ha ↦ by rw [hlo] at ha; cases ha),
           fun b hb ↦ le_trans (by linarith) (hmem.2.1.2 b hb)⟩
        have hle := (hspec.2.2.1 (x - 1)).mp ⟨hmem.1, hmem_l⟩ h hh hb_zero
        nlinarith
      | some a =>
        have hax : a ≤ x := hmem.2.1.1 a hlo
        have hmem_a : P.xRange.mem a :=
          ⟨(fun a' ha' ↦ by rw [hlo] at ha'; cases ha'; exact le_rfl),
           fun b hb ↦ hax.trans (hmem.2.1.2 b hb)⟩
        have hle := (hspec.2.2.1 a).mp ⟨hmem.1, hmem_a⟩ h hh hb_zero
        have hxa : x ≤ a := by nlinarith
        rw [le_antisymm hax hxa]
    · right; left
      cases hhi : P.xRange.hi with
      | none =>
        have hmem_r : P.xRange.mem (x + 1) :=
          ⟨fun a ha ↦ (hmem.2.1.1 a ha).trans (by linarith),
           fun b hb ↦ by rw [hhi] at hb; cases hb⟩
        have hle := (hspec.2.2.1 (x + 1)).mp ⟨hmem.1, hmem_r⟩ h hh hb_zero
        nlinarith
      | some b =>
        have hxb : x ≤ b := hmem.2.1.2 b hhi
        have hmem_b : P.xRange.mem b :=
          ⟨fun a ha ↦ (hmem.2.1.1 a ha).trans hxb,
           fun b' hb' ↦ by rw [hhi] at hb'; cases hb'; exact le_rfl⟩
        have hle := (hspec.2.2.1 b).mp ⟨hmem.1, hmem_b⟩ h hh hb_zero
        have hbx : b ≤ x := by nlinarith
        rw [le_antisymm hbx hxb]
  · -- `0 < h.2.1`: `y` hits `P.upper`!
    have hhi_ne : ∃ ch, P.upper = some ch := by
      by_contra hno; push Not at hno
      have hnone : P.upper = none := Option.eq_none_iff_forall_ne_some.mpr hno
      have hmem_hi : P.mem x (y + 1) := by
        refine ⟨hmem.1, hmem.2.1,
          fun ch hc ↦ (hmem.2.2.1 ch hc).trans (by linarith),
          fun ch hc ↦ by rw [hnone] at hc; cases hc⟩
      have hbad := (hspec.2.1 x (y + 1)).mp hmem_hi h hh
      nlinarith
    rcases hhi_ne with ⟨ch, hch⟩
    right; right; right
    refine ⟨ch, hch, le_antisymm ?_ (hmem.2.2.2 ch hch)⟩
    by_contra hlt; push Not at hlt
    have hmem_hi : P.mem x (ch.evalAt x) := by
      refine ⟨hmem.1, hmem.2.1,
        fun ch' hc' ↦ (hmem.2.2.1 ch' hc').trans (hmem.2.2.2 ch hch),
        fun ch' hc' ↦ by rw [hch] at hc'; cases hc'; exact le_rfl⟩
    have hbad := (hspec.2.1 x (ch.evalAt x)).mp hmem_hi h hh
    nlinarith

/-! ## Sweeping a Vertical Line `x = x₀` in `O(n²)` and a `PLChain` in `O(n² log n)` -/

/-- Exact 1D `y`-interval `{ y | ∀ b ∈ B, sgn * (b*(x₀, y) - r*(x₀, y)) ≤ 0 }` for fixed `x₀`. -/
private noncomputable def vertPolyIntervalT (x₀ : ℝ) (r : Point3) (isPlus : Bool)
    (B : List Point3) : TimeM ℕ (Option ClosedInterval) := do
  let res ← foldlT (fun (st : Option ClosedInterval) (b : Point3) ↦
    match st with
    | none => stepT 1 none
    | some I =>
      let a := if isPlus then b 1 - r 1 else r 1 - b 1
      let c := if isPlus then (b 0 - r 0) * x₀ + (r 2 - b 2)
               else (r 0 - b 0) * x₀ + (b 2 - r 2)
      match solveLinIneq1D a c with
      | none => stepT 1 none
      | some J => stepT 1 (interClosedOpt I J)) (some ⟨none, none⟩) B
  pure res

private theorem vertPolyIntervalT_spec (x₀ : ℝ) (r : Point3) (isPlus : Bool) (B : List Point3) :
    (∀ I, (vertPolyIntervalT x₀ r isPlus B).ret = some I → I.nonemptyBool = true) ∧
    (∀ y : ℝ, (∃ I, (vertPolyIntervalT x₀ r isPlus B).ret = some I ∧ I.mem y) ↔
      ∀ b ∈ B, if isPlus then dualPlaneEval b x₀ y ≤ dualPlaneEval r x₀ y
               else dualPlaneEval r x₀ y ≤ dualPlaneEval b x₀ y) ∧
    (vertPolyIntervalT x₀ r isPlus B).time ≤ 2 * B.length + 2 := by
  classical
  let step : Option ClosedInterval → Point3 → Option ClosedInterval := fun st b ↦
    match st with
    | none => none
    | some I =>
      let a := if isPlus then b 1 - r 1 else r 1 - b 1
      let c := if isPlus then (b 0 - r 0) * x₀ + (r 2 - b 2)
               else (r 0 - b 0) * x₀ + (b 2 - r 2)
      match solveLinIneq1D a c with
      | none => none
      | some J => interClosedOpt I J
  have hfold : ∀ (bs : List Point3) (init : Option ClosedInterval),
      (∀ I, init = some I → I.nonemptyBool = true) →
      (∀ I, bs.foldl step init = some I → I.nonemptyBool = true) ∧
      (∀ y : ℝ, (∃ I, bs.foldl step init = some I ∧ I.mem y) ↔
        (∃ I, init = some I ∧ I.mem y) ∧
        ∀ b ∈ bs, if isPlus then dualPlaneEval b x₀ y ≤ dualPlaneEval r x₀ y
                  else dualPlaneEval r x₀ y ≤ dualPlaneEval b x₀ y) := by
    intro bs
    induction bs with
    | nil => intro init hne; exact ⟨hne, fun y ↦ by simp⟩
    | cons b bs ih =>
      intro init hne
      simp only [List.foldl_cons]
      have hst_ne : ∀ I, step init b = some I → I.nonemptyBool = true := by
        intro I hI; dsimp only [step] at hI
        cases init with
        | none => cases hI
        | some I0 =>
          dsimp only at hI
          cases hs : solveLinIneq1D _ _ with
          | none => rw [hs] at hI; cases hI
          | some J => rw [hs] at hI; exact interClosedOpt_nonempty hI
      have hrec := ih (step init b) hst_ne
      refine ⟨hrec.1, fun y ↦ ?_⟩
      rw [hrec.2 y]
      have hstep_mem : (∃ I, step init b = some I ∧ I.mem y) ↔
          (∃ I, init = some I ∧ I.mem y) ∧
          (if isPlus then dualPlaneEval b x₀ y ≤ dualPlaneEval r x₀ y
           else dualPlaneEval r x₀ y ≤ dualPlaneEval b x₀ y) := by
        dsimp only [step]
        cases init with
        | none => simp
        | some I0 =>
          dsimp only
          set a := if isPlus then b 1 - r 1 else r 1 - b 1
          set c := if isPlus then (b 0 - r 0) * x₀ + (r 2 - b 2)
                   else (r 0 - b 0) * x₀ + (b 2 - r 2)
          have hlin : a * y + c ≤ 0 ↔
              (if isPlus then dualPlaneEval b x₀ y ≤ dualPlaneEval r x₀ y
               else dualPlaneEval r x₀ y ≤ dualPlaneEval b x₀ y) := by
            cases isPlus <;> simp only [a, c, Bool.false_eq_true, ↓reduceIte, dualPlaneEval_eq] <;>
              constructor <;> intro h <;> linarith
          cases hs : solveLinIneq1D a c with
          | none =>
            have hnot : ¬ (a * y + c ≤ 0) := by rw [← solveLinIneq1D_spec, hs]; simp
            rw [hlin] at hnot; simp [hnot]
          | some J =>
            have hJ : J.mem y ↔ a * y + c ≤ 0 := by
              have := solveLinIneq1D_spec a c y; rw [hs] at this; simpa using this
            rw [interClosedOpt_spec, hJ, hlin]; simp
      rw [hstep_mem]; simp only [List.mem_cons, forall_eq_or_imp]; tauto
  have hret_eq : (vertPolyIntervalT x₀ r isPlus B).ret = B.foldl step (some ⟨none, none⟩) := by
    unfold vertPolyIntervalT
    simp only [ret_foldlT]
    congr 1; funext st b; dsimp only [step]
    cases st with
    | none => exact ret_stepT 1 _
    | some I =>
      dsimp only
      cases solveLinIneq1D _ _ with
      | none => exact ret_stepT 1 _
      | some J => exact ret_stepT 1 _
  have hmain := hfold B (some ⟨none, none⟩) (fun I hI ↦ by
    cases hI
    exact (ClosedInterval.nonemptyBool_eq_true_iff _).mpr ⟨0, by simp [ClosedInterval.mem_iff]⟩)
  refine ⟨by rw [hret_eq]; exact hmain.1, fun y ↦ ?_, ?_⟩
  · rw [hret_eq, hmain.2 y]
    have htriv : ∃ I, (some (ClosedInterval.mk none none) : Option ClosedInterval) = some I ∧
        I.mem y := ⟨⟨none, none⟩, rfl, by simp [ClosedInterval.mem_iff]⟩
    simp only [htriv, true_and]
  · unfold vertPolyIntervalT
    let fV : Option ClosedInterval → Point3 → TimeM ℕ (Option ClosedInterval) := fun st b ↦
      match st with
      | none => stepT 1 none
      | some I =>
        let a := if isPlus then b 1 - r 1 else r 1 - b 1
        let c := if isPlus then (b 0 - r 0) * x₀ + (r 2 - b 2)
                 else (r 0 - b 0) * x₀ + (b 2 - r 2)
        match solveLinIneq1D a c with
        | none => stepT 1 none
        | some J => stepT 1 (interClosedOpt I J)
    have ht := time_foldlT_le fV 1 (fun st b ↦ by
      dsimp only [fV]
      cases st with
      | none => simp [time_stepT]
      | some I =>
        dsimp only
        cases solveLinIneq1D _ _ with
        | none => simp [time_stepT]
        | some J => simp [time_stepT]) (some ⟨none, none⟩) B
    change (foldlT fV (some ⟨none, none⟩) B).time ≤ _
    omega

/-- Sweep a fixed vertical line `x = x₀`, returning `(y*, maxGoodRed)` in `O(n²)` ticks. -/
public noncomputable def sweepVerticalLineT (R B : List Point3) (x₀ : ℝ) :
    TimeM ℕ (ℝ × ℕ) := do
  let allIs ← flatMapT (fun r : Point3 ↦ do
    let iPos ← vertPolyIntervalT x₀ r true B
    let iNeg ← vertPolyIntervalT x₀ r false B
    let raw : List ClosedInterval := match iPos, iNeg with
      | none, none => []
      | some I, none => [I]
      | none, some J => [J]
      | some I, some J => if leLoBool I.lo J.lo then [I, J] else [J, I]
    coalesceIntervalsT raw) R
  maxOverlapSweepT allIs

public theorem sweepVerticalLineT_spec (R B : List Point3) (x₀ : ℝ) :
    let res := (sweepVerticalLineT R B x₀).ret
    res.2 ≤ R.countP (fun r ↦
      decide ((∀ b ∈ B, dualPlaneEval b x₀ res.1 ≤ dualPlaneEval r x₀ res.1) ∨
              (∀ b ∈ B, dualPlaneEval r x₀ res.1 ≤ dualPlaneEval b x₀ res.1))) ∧
    (∀ y : ℝ, R.countP (fun r ↦
      decide ((∀ b ∈ B, dualPlaneEval b x₀ y ≤ dualPlaneEval r x₀ y) ∨
              (∀ b ∈ B, dualPlaneEval r x₀ y ≤ dualPlaneEval b x₀ y))) ≤ res.2) ∧
    (sweepVerticalLineT R B x₀).time ≤
      4 * R.length * Nat.clog 2 (4 * R.length) + 4 * R.length * B.length + 45 * R.length + 12 := by
  classical
  let perR : Point3 → TimeM ℕ (List ClosedInterval) := fun r ↦ do
    let iPos ← vertPolyIntervalT x₀ r true B
    let iNeg ← vertPolyIntervalT x₀ r false B
    let raw : List ClosedInterval := match iPos, iNeg with
      | none, none => []
      | some I, none => [I]
      | none, some J => [J]
      | some I, some J => if leLoBool I.lo J.lo then [I, J] else [J, I]
    coalesceIntervalsT raw
  have hperR : ∀ r : Point3,
      let xs := (perR r).ret
      xs.length ≤ 2 ∧
      (∀ I ∈ xs, I.nonemptyBool = true) ∧
      xs.Pairwise StrictLeftOf ∧
      (∀ y : ℝ, (∃ I ∈ xs, I.mem y) ↔
        (∀ b ∈ B, dualPlaneEval b x₀ y ≤ dualPlaneEval r x₀ y) ∨
        (∀ b ∈ B, dualPlaneEval r x₀ y ≤ dualPlaneEval b x₀ y)) ∧
      (perR r).time ≤ 4 * B.length + 10 := by
    intro r
    have hP := vertPolyIntervalT_spec x₀ r true B
    have hN := vertPolyIntervalT_spec x₀ r false B
    set oP := (vertPolyIntervalT x₀ r true B).ret
    set oN := (vertPolyIntervalT x₀ r false B).ret
    let mkRaw : Option ClosedInterval → Option ClosedInterval → List ClosedInterval
      | none, none => []
      | some I, none => [I]
      | none, some J => [J]
      | some I, some J => if leLoBool I.lo J.lo then [I, J] else [J, I]
    let raw : List ClosedInterval := mkRaw oP oN
    have hraw_len : raw.length ≤ 2 := by
      suffices ∀ a b, (mkRaw a b).length ≤ 2 from this oP oN
      intro a b; cases a <;> cases b <;> dsimp only [mkRaw] <;> try simp
      split_ifs <;> simp
    have hraw_ne : ∀ I ∈ raw, I.nonemptyBool = true := by
      suffices ∀ a b, (∀ I, a = some I → I.nonemptyBool = true) →
          (∀ J, b = some J → J.nonemptyBool = true) →
          ∀ I ∈ mkRaw a b, I.nonemptyBool = true from this oP oN hP.1 hN.1
      intro a b ha hb I hI
      cases a with
      | none =>
        cases b with
        | none => simp [mkRaw] at hI
        | some J => simp only [mkRaw, List.mem_singleton] at hI; subst hI; exact hb I rfl
      | some K =>
        cases b with
        | none => simp only [mkRaw, List.mem_singleton] at hI; subst hI; exact ha I rfl
        | some J =>
          dsimp only [mkRaw] at hI
          split_ifs at hI <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hI <;>
            rcases hI with rfl | rfl
          · exact ha I rfl
          · exact hb I rfl
          · exact hb I rfl
          · exact ha I rfl
    have hraw_pw : raw.Pairwise (fun I J ↦ LeLo I.lo J.lo) := by
      suffices ∀ a b, (mkRaw a b).Pairwise (fun I J ↦ LeLo I.lo J.lo) from this oP oN
      intro a b; cases a <;> cases b <;> dsimp only [mkRaw] <;> try simp
      split_ifs with h
      · simp [(leLoBool_eq_true_iff _ _).mp h]
      · simp [(leLo_total _ _).resolve_left (fun hl ↦ h ((leLoBool_eq_true_iff _ _).mpr hl))]
    have hraw_mem : ∀ y : ℝ, (∃ I ∈ raw, I.mem y) ↔
        (∀ b ∈ B, dualPlaneEval b x₀ y ≤ dualPlaneEval r x₀ y) ∨
        (∀ b ∈ B, dualPlaneEval r x₀ y ≤ dualPlaneEval b x₀ y) := by
      intro y
      have h1 : (∀ b ∈ B, dualPlaneEval b x₀ y ≤ dualPlaneEval r x₀ y) ↔
          ∃ I, oP = some I ∧ I.mem y := by simpa [oP] using (hP.2.1 y).symm
      have h2 : (∀ b ∈ B, dualPlaneEval r x₀ y ≤ dualPlaneEval b x₀ y) ↔
          ∃ I, oN = some I ∧ I.mem y := by simpa [oN] using (hN.2.1 y).symm
      rw [h1, h2]
      suffices ∀ a b, (∃ I ∈ mkRaw a b, I.mem y) ↔
          (∃ I, a = some I ∧ I.mem y) ∨ (∃ I, b = some I ∧ I.mem y) from this oP oN
      intro a b; cases a <;> cases b <;> dsimp only [mkRaw] <;> simp
      split_ifs <;> simp [or_comm]
    have hcoal := coalesceIntervalsT_spec raw hraw_ne hraw_pw
    have hperR_ret : (perR r).ret = (coalesceIntervalsT raw).ret := by
      dsimp only [perR]; simp [raw, mkRaw, oP, oN]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hperR_ret]; exact hcoal.1.trans hraw_len
    · rw [hperR_ret]; exact hcoal.2.1
    · rw [hperR_ret]; exact hcoal.2.2.1
    · intro y; rw [hperR_ret, hcoal.2.2.2.1 y, hraw_mem y]
    · dsimp only [perR]
      simp only [TimeM.time_bind]
      have htc0 := hcoal.2.2.2.2
      have htc : (coalesceIntervalsT raw).time ≤ 6 := by omega
      have h1 := hP.2.2; have h2 := hN.2.2
      have hcoal_eq : (coalesceIntervalsT (match (vertPolyIntervalT x₀ r true B).ret,
          (vertPolyIntervalT x₀ r false B).ret with
        | none, none => []
        | some I, none => [I]
        | none, some J => [J]
        | some I, some J => if leLoBool I.lo J.lo then [I, J] else [J, I])).time =
        (coalesceIntervalsT raw).time := rfl
      rw [hcoal_eq]; omega
  set allIs := (flatMapT perR R).ret
  have hall_eq : allIs = R.flatMap (fun r ↦ (perR r).ret) := ret_flatMapT perR R
  have hall_len : allIs.length ≤ 2 * R.length := by
    rw [hall_eq]; have := length_flatMap_le R (fun r ↦ (perR r).ret) 2 (fun r ↦ (hperR r).1)
    linarith
  have hall_ne : ∀ I ∈ allIs, I.nonemptyBool = true := by
    intro I hI; rw [hall_eq, List.mem_flatMap] at hI
    rcases hI with ⟨r, _, hIr⟩; exact (hperR r).2.1 I hIr
  have hdepth_eq : ∀ y : ℝ, intervalDepth allIs y = R.countP (fun r ↦
      decide ((∀ b ∈ B, dualPlaneEval b x₀ y ≤ dualPlaneEval r x₀ y) ∨
              (∀ b ∈ B, dualPlaneEval r x₀ y ≤ dualPlaneEval b x₀ y))) := by
    intro y
    rw [hall_eq]
    have h_ind : ∀ xs : List Point3,
        intervalDepth (xs.flatMap (fun r ↦ (perR r).ret)) y =
        xs.countP (fun r ↦
          decide ((∀ b ∈ B, dualPlaneEval b x₀ y ≤ dualPlaneEval r x₀ y) ∨
                  (∀ b ∈ B, dualPlaneEval r x₀ y ≤ dualPlaneEval b x₀ y))) := by
      intro xs; induction xs with
      | nil => simp [intervalDepth_nil]
      | cons r rs ih =>
        simp only [List.flatMap_cons, intervalDepth_append, List.countP_cons, ih]
        by_cases hc : (∀ b ∈ B, dualPlaneEval b x₀ y ≤ dualPlaneEval r x₀ y) ∨
            (∀ b ∈ B, dualPlaneEval r x₀ y ≤ dualPlaneEval b x₀ y)
        · have h1 := intervalDepth_eq_one_of_pairwise_strictLeftOf (hperR r).2.2.1
            (((hperR r).2.2.2.1 y).mpr hc)
          simp [hc, h1]; omega
        · have h0 := intervalDepth_eq_zero_of_not_mem (fun h ↦ hc (((hperR r).2.2.2.1 y).mp h))
          simp [hc, h0]
    exact h_ind R
  have hsweep := maxOverlapSweepT_spec allIs hall_ne
  have hret_eq : (sweepVerticalLineT R B x₀).ret = (maxOverlapSweepT allIs).ret := by
    unfold sweepVerticalLineT; simp [allIs, perR]
  refine ⟨?_, ?_, ?_⟩
  · rw [hret_eq, ← hdepth_eq]; exact hsweep.1
  · intro y; rw [hret_eq, ← hdepth_eq]; exact hsweep.2.1 y
  · unfold sweepVerticalLineT
    simp only [TimeM.time_bind]
    have ht1 := time_flatMapT_le perR (4 * B.length + 10) 2
      (fun r ↦ (hperR r).2.2.2.2) (fun r ↦ (hperR r).1) R
    have ht2 := hsweep.2.2
    have h2len : 2 * allIs.length ≤ 4 * R.length := by omega
    have hclog : (2 * allIs.length) * Nat.clog 2 (2 * allIs.length) ≤
        (4 * R.length) * Nat.clog 2 (4 * R.length) :=
      Nat.mul_le_mul h2len (Nat.clog_mono_right 2 h2len)
    have h1 : 2 * allIs.length * Nat.clog 2 (2 * allIs.length) ≤
        4 * R.length * Nat.clog 2 (4 * R.length) := by simpa [Nat.mul_assoc] using hclog
    have hmul : R.length * (4 * B.length + 10 + 2 + 1) =
        4 * R.length * B.length + 13 * R.length := by ring
    rw [hmul] at ht1
    dsimp only [allIs, perR] at ht1 ht2 h1 hall_len ⊢
    omega

/-- Lift an optional `PLChain` into a `Segmented (Option (ℝ × ℝ))`. -/
private def optChainToSeg : Option PLChain → Segmented (Option (ℝ × ℝ))
  | none => ⟨none, []⟩
  | some ch => ⟨some ch.first, ch.rest.map (fun p ↦ (p.1, some p.2))⟩

private theorem optChainToSeg_props (o : Option PLChain) (k : ℕ)
    (ho : ∀ ch, o = some ch → ch.ContinuousValid ∧ ch.rest.length + 1 ≤ k) :
    (optChainToSeg o).Valid ∧
    (optChainToSeg o).rest.length ≤ k ∧
    (o = none → ∀ x : ℝ, (optChainToSeg o).eval x = none) ∧
    (∀ ch, o = some ch → ∀ x : ℝ, (optChainToSeg o).eval x = some (ch.eval x)) := by
  classical
  cases o with
  | none =>
    exact ⟨List.Pairwise.nil, Nat.zero_le _, fun _ _ ↦ rfl, fun _ h ↦ by cases h⟩
  | some ch =>
    rcases ho ch rfl with ⟨hch, hlen⟩
    refine ⟨?_, ?_, (fun h ↦ by cases h), fun ch' hch' x ↦ ?_⟩
    · exact Segmented.map_valid some hch.1
    · simp only [optChainToSeg, List.length_map]; omega
    · cases hch'
      exact Segmented.map_eval some ch x

/-- Compute the `LeLo`-sorted list of nonempty closed `x`-intervals where `(x, f.evalAt x) ∈ P`,
in `O(|f| + |B|)` ticks. -/
public noncomputable def chainVsPolyIntervalsT (f : PLChain) (P : Poly2D) :
    TimeM ℕ (List ClosedInterval) := do
  if !P.xOk then
    stepT 1 []
  else
    let z1 ← zipSegmentedT f (optChainToSeg P.lower)
    let z2 ← zipSegmentedT z1 (optChainToSeg P.upper)
    let segs := z2.toIntervals
    flatMapT (fun seg : ClosedInterval × (((ℝ × ℝ) × Option (ℝ × ℝ)) × Option (ℝ × ℝ)) ↦
      let I := seg.1
      let mf := seg.2.1.1.1; let cf := seg.2.1.1.2
      let o1 := interClosedOpt I P.xRange
      let o2 := match o1, seg.2.1.2 with
        | none, _ => none
        | some J, none => some J
        | some J, some mcL =>
          match solveLinIneq1D (mcL.1 - mf) (mcL.2 - cf) with
          | none => none
          | some K => interClosedOpt J K
      let o3 := match o2, seg.2.2 with
        | none, _ => none
        | some J, none => some J
        | some J, some mcU =>
          match solveLinIneq1D (mf - mcU.1) (cf - mcU.2) with
          | none => none
          | some K => interClosedOpt J K
      match o3 with
      | none => stepT 1 []
      | some J => stepT 1 [J]) segs

public theorem chainVsPolyIntervalsT_spec (f : PLChain) (P : Poly2D) (k : ℕ)
    (hf : f.ContinuousValid) (hflen : f.rest.length + 1 ≤ k) (hP : P.Valid k) :
    let res := (chainVsPolyIntervalsT f P).ret
    res.length ≤ 3 * k ∧
    (∀ I ∈ res, I.nonemptyBool = true) ∧
    res.Pairwise (fun I J ↦ LeLo I.lo J.lo) ∧
    (∀ x : ℝ, (∃ I ∈ res, I.mem x) ↔ P.mem x (f.evalAt x)) ∧
    (chainVsPolyIntervalsT f P).time ≤ 30 * k + 10 := by
  classical
  by_cases hxOk : P.xOk = false
  · unfold chainVsPolyIntervalsT
    simp only [hxOk, Bool.not_false, ↓reduceIte, ret_stepT, time_stepT, List.length_nil,
      Nat.zero_le, List.not_mem_nil, false_imp_iff, implies_true, false_and,
      exists_false, Poly2D.mem, Bool.false_eq_true, iff_self, true_and]
    exact ⟨List.Pairwise.nil, by omega⟩
  · have hxOkT : P.xOk = true := Bool.eq_true_of_not_eq_false hxOk
    have hsL := optChainToSeg_props P.lower k hP.1
    have hsU := optChainToSeg_props P.upper k hP.2
    have hz1 := zipSegmentedT_spec f (optChainToSeg P.lower) hf.1 hsL.1
    set z1 := (zipSegmentedT f (optChainToSeg P.lower)).ret
    have hz2 := zipSegmentedT_spec z1 (optChainToSeg P.upper) hz1.1 hsU.1
    set z2 := (zipSegmentedT z1 (optChainToSeg P.upper)).ret
    have hz2_len : z2.rest.length + 1 ≤ 3 * k := by omega
    let segFn : ClosedInterval × (((ℝ × ℝ) × Option (ℝ × ℝ)) × Option (ℝ × ℝ)) →
        Option ClosedInterval := fun seg ↦
      let I := seg.1
      let mf := seg.2.1.1.1; let cf := seg.2.1.1.2
      let o1 := interClosedOpt I P.xRange
      let o2 := match o1, seg.2.1.2 with
        | none, _ => none
        | some J, none => some J
        | some J, some mcL =>
          match solveLinIneq1D (mcL.1 - mf) (mcL.2 - cf) with
          | none => none
          | some K => interClosedOpt J K
      match o2, seg.2.2 with
      | none, _ => none
      | some J, none => some J
      | some J, some mcU =>
        match solveLinIneq1D (mf - mcU.1) (cf - mcU.2) with
        | none => none
        | some K => interClosedOpt J K
    have hsegFn_ne : ∀ seg J, segFn seg = some J → J.nonemptyBool = true ∧
        (∀ x, J.mem x → seg.1.mem x) := by
      intro seg J hJ
      dsimp only [segFn] at hJ
      cases h1 : interClosedOpt seg.1 P.xRange with
      | none => rw [h1] at hJ; cases hJ
      | some J1 =>
        rw [h1] at hJ
        have hJ1_sub : ∀ x, J1.mem x → seg.1.mem x := fun x hx ↦
          ((interClosedOpt_spec seg.1 P.xRange x).mp ⟨J1, h1, hx⟩).1
        have hJ1_ne : J1.nonemptyBool = true := interClosedOpt_nonempty h1
        have hstepU : ∀ J2 : ClosedInterval, J2.nonemptyBool = true →
            (∀ x, J2.mem x → seg.1.mem x) →
            (match (some J2 : Option ClosedInterval), seg.2.2 with
            | none, _ => none | some J0, none => some J0
            | some J0, some mcU =>
              match solveLinIneq1D (seg.2.1.1.1 - mcU.1) (seg.2.1.1.2 - mcU.2) with
              | none => none | some K => interClosedOpt J0 K) = some J →
            J.nonemptyBool = true ∧ ∀ x, J.mem x → seg.1.mem x := by
          intro J2 hne2 hsub2 hJu
          cases hU : seg.2.2 with
          | none => rw [hU] at hJu; cases hJu; exact ⟨hne2, hsub2⟩
          | some mcU =>
            rw [hU] at hJu; dsimp only at hJu
            cases hs : solveLinIneq1D (seg.2.1.1.1 - mcU.1) (seg.2.1.1.2 - mcU.2) with
            | none => rw [hs] at hJu; cases hJu
            | some K =>
              rw [hs] at hJu
              exact ⟨interClosedOpt_nonempty hJu, fun x hx ↦
                hsub2 x ((interClosedOpt_spec J2 K x).mp ⟨J, hJu, hx⟩).1⟩
        cases hL : seg.2.1.2 with
        | none => rw [hL] at hJ; exact hstepU J1 hJ1_ne hJ1_sub hJ
        | some mcL =>
          rw [hL] at hJ; dsimp only at hJ
          cases hs : solveLinIneq1D (mcL.1 - seg.2.1.1.1) (mcL.2 - seg.2.1.1.2) with
          | none => rw [hs] at hJ; cases hJ
          | some K =>
            rw [hs] at hJ; dsimp only at hJ
            cases hi : interClosedOpt J1 K with
            | none => rw [hi] at hJ; cases hJ
            | some J2 =>
              rw [hi] at hJ
              exact hstepU J2 (interClosedOpt_nonempty hi)
                (fun x hx ↦ hJ1_sub x ((interClosedOpt_spec J1 K x).mp ⟨J2, hi, hx⟩).1) hJ
    have hsegFn_mem : ∀ seg ∈ z2.toIntervals, ∀ x : ℝ,
        (∃ J, segFn seg = some J ∧ J.mem x) ↔ seg.1.mem x ∧ P.mem x (f.evalAt x) := by
      intro seg hseg x
      have hho := Segmented.toIntervals_halfOpen z2 hz2.1 seg hseg
      have hf_on : ∀ y, seg.1.mem y → f.evalAt y = seg.2.1.1.1 * y + seg.2.1.1.2 := by
        intro y hy
        exact plChain_evalAt_eq_of_halfOpen hf hho.1 (fun t ht1 ht2 ↦ by
          have hev := hho.2 t ht1 ht2
          rw [hz2.2.2.2 t, hz1.2.2.2 t] at hev
          exact congr_arg (fun v ↦ v.1.1) hev) hy
      have hex_ho : ∃ y0 : ℝ, (∀ a, seg.1.lo = some a → a ≤ y0) ∧
          (∀ b, seg.1.hi = some b → y0 < b) := by
        cases hlo : seg.1.lo with
        | none =>
          cases hhi : seg.1.hi with
          | none => exact ⟨0, by simp, by simp⟩
          | some b => exact ⟨b - 1, by simp, fun _ hb ↦ by cases hb; linarith⟩
        | some a =>
          cases hhi : seg.1.hi with
          | none => exact ⟨a, (fun _ ha ↦ by cases ha; exact le_rfl), by simp⟩
          | some b =>
            have hab := hho.1 a b hlo hhi
            exact ⟨a, (fun _ ha ↦ by cases ha; exact le_rfl),
              fun _ hb ↦ by cases hb; exact hab⟩
      have hL_on : ∀ chL, P.lower = some chL →
          ∃ mcL, seg.2.1.2 = some mcL ∧ ∀ y, seg.1.mem y → chL.evalAt y = mcL.1 * y + mcL.2 := by
        intro chL hchL
        rcases hex_ho with ⟨y0, hy0a, hy0b⟩
        have hev0 := hho.2 y0 hy0a hy0b
        rw [hz2.2.2.2 y0, hz1.2.2.2 y0] at hev0
        have hopt0 := hsL.2.2.2 chL hchL y0
        have hsegL : seg.2.1.2 = some (chL.eval y0) := by
          have := congr_arg (fun v ↦ v.1.2) hev0; rw [hopt0] at this; exact this.symm
        refine ⟨chL.eval y0, hsegL, fun y hy ↦ ?_⟩
        exact plChain_evalAt_eq_of_halfOpen (hP.1 chL hchL).1 hho.1 (fun t ht1 ht2 ↦ by
          have hevt := hho.2 t ht1 ht2
          rw [hz2.2.2.2 t, hz1.2.2.2 t] at hevt
          have hoptt := hsL.2.2.2 chL hchL t
          have := congr_arg (fun v ↦ v.1.2) hevt
          rw [hoptt, hsegL] at this; exact Option.some.inj this) hy
      have hL_none : P.lower = none → seg.2.1.2 = none := by
        intro hnone
        rcases hex_ho with ⟨y0, hy0a, hy0b⟩
        have hev0 := hho.2 y0 hy0a hy0b
        rw [hz2.2.2.2 y0, hz1.2.2.2 y0] at hev0
        have hopt0 := hsL.2.2.1 hnone y0
        have := congr_arg (fun v ↦ v.1.2) hev0; rw [hopt0] at this; exact this.symm
      have hU_on : ∀ chU, P.upper = some chU →
          ∃ mcU, seg.2.2 = some mcU ∧ ∀ y, seg.1.mem y → chU.evalAt y = mcU.1 * y + mcU.2 := by
        intro chU hchU
        rcases hex_ho with ⟨y0, hy0a, hy0b⟩
        have hev0 := hho.2 y0 hy0a hy0b
        rw [hz2.2.2.2 y0] at hev0
        have hopt0 := hsU.2.2.2 chU hchU y0
        have hsegU : seg.2.2 = some (chU.eval y0) := by
          have := congr_arg Prod.snd hev0; rw [hopt0] at this; exact this.symm
        refine ⟨chU.eval y0, hsegU, fun y hy ↦ ?_⟩
        exact plChain_evalAt_eq_of_halfOpen (hP.2 chU hchU).1 hho.1 (fun t ht1 ht2 ↦ by
          have hevt := hho.2 t ht1 ht2
          rw [hz2.2.2.2 t] at hevt
          have hoptt := hsU.2.2.2 chU hchU t
          have := congr_arg Prod.snd hevt
          rw [hoptt, hsegU] at this; exact Option.some.inj this) hy
      have hU_none : P.upper = none → seg.2.2 = none := by
        intro hnone
        rcases hex_ho with ⟨y0, hy0a, hy0b⟩
        have hev0 := hho.2 y0 hy0a hy0b
        rw [hz2.2.2.2 y0] at hev0
        have hopt0 := hsU.2.2.1 hnone y0
        have := congr_arg Prod.snd hev0; rw [hopt0] at this; exact this.symm
      -- Expand `segFn seg` step-by-step using `interClosedOpt_spec` and `solveLinIneq1D_spec`.
      have h1 : (∃ J1, interClosedOpt seg.1 P.xRange = some J1 ∧ J1.mem x) ↔
          seg.1.mem x ∧ P.xRange.mem x := interClosedOpt_spec seg.1 P.xRange x
      have hsegFn_iff : (∃ J, segFn seg = some J ∧ J.mem x) ↔
          seg.1.mem x ∧ P.xRange.mem x ∧
          (∀ mcL, seg.2.1.2 = some mcL →
            mcL.1 * x + mcL.2 ≤ seg.2.1.1.1 * x + seg.2.1.1.2) ∧
          (∀ mcU, seg.2.2 = some mcU →
            seg.2.1.1.1 * x + seg.2.1.1.2 ≤ mcU.1 * x + mcU.2) := by
        dsimp only [segFn]
        cases ho1 : interClosedOpt seg.1 P.xRange with
        | none =>
          rw [ho1] at h1; simp only [reduceCtorEq, false_and, exists_false, false_iff] at h1 ⊢
          rintro ⟨ha, hb, _⟩; exact h1 ⟨ha, hb⟩
        | some J1 =>
          rw [ho1] at h1
          have hJ1 : J1.mem x ↔ seg.1.mem x ∧ P.xRange.mem x := by simpa using h1
          let o2 : Option ClosedInterval :=
            match (some J1 : Option ClosedInterval), seg.2.1.2 with
            | none, _ => none
            | some J, none => some J
            | some J, some mcL =>
              match solveLinIneq1D (mcL.1 - seg.2.1.1.1) (mcL.2 - seg.2.1.1.2) with
              | none => none
              | some K => interClosedOpt J K
          have h2 : (∃ J2, o2 = some J2 ∧ J2.mem x) ↔
              J1.mem x ∧ (∀ mcL, seg.2.1.2 = some mcL →
                mcL.1 * x + mcL.2 ≤ seg.2.1.1.1 * x + seg.2.1.1.2) := by
            dsimp only [o2]
            cases hL : seg.2.1.2 with
            | none => simp
            | some mcL =>
              dsimp only
              cases hsL' : solveLinIneq1D (mcL.1 - seg.2.1.1.1) (mcL.2 - seg.2.1.1.2) with
              | none =>
                dsimp only
                have hnot := solveLinIneq1D_spec (mcL.1 - seg.2.1.1.1) (mcL.2 - seg.2.1.1.2) x
                rw [hsL'] at hnot
                simp only [reduceCtorEq, false_and, exists_false, false_iff] at hnot ⊢
                rintro ⟨_, hle⟩; exact hnot (by linarith [hle mcL rfl])
              | some K =>
                dsimp only
                have hK := solveLinIneq1D_spec (mcL.1 - seg.2.1.1.1) (mcL.2 - seg.2.1.1.2) x
                rw [hsL'] at hK
                rw [interClosedOpt_spec]
                have hK' : K.mem x ↔ mcL.1 * x + mcL.2 ≤ seg.2.1.1.1 * x + seg.2.1.1.2 := by
                  constructor
                  · intro hk; have := hK.mp ⟨K, rfl, hk⟩; linarith
                  · intro hle; rcases hK.mpr (by linarith) with ⟨K', hK', hm⟩; cases hK'; exact hm
                simp [hK']
          change (∃ J, (match o2, seg.2.2 with
              | none, _ => none
              | some J, none => some J
              | some J, some mcU =>
                match solveLinIneq1D (seg.2.1.1.1 - mcU.1) (seg.2.1.1.2 - mcU.2) with
                | none => none
                | some K => interClosedOpt J K) = some J ∧ J.mem x) ↔ _
          cases ho2 : o2 with
          | none =>
            rw [ho2] at h2; simp only [reduceCtorEq, false_and, exists_false, false_iff] at h2 ⊢
            rintro ⟨ha, hb, hc, _⟩; exact h2 ⟨hJ1.mpr ⟨ha, hb⟩, hc⟩
          | some J2 =>
            rw [ho2] at h2
            have hJ2 : J2.mem x ↔ seg.1.mem x ∧ P.xRange.mem x ∧
                (∀ mcL, seg.2.1.2 = some mcL →
                  mcL.1 * x + mcL.2 ≤ seg.2.1.1.1 * x + seg.2.1.1.2) := by
              rw [← and_assoc, ← hJ1]; simpa using h2
            cases hU : seg.2.2 with
            | none =>
              simp only [Option.some.injEq, exists_eq_left', reduceCtorEq, false_imp_iff,
                implies_true, and_true]
              exact hJ2
            | some mcU =>
              dsimp only
              cases hsU' : solveLinIneq1D (seg.2.1.1.1 - mcU.1) (seg.2.1.1.2 - mcU.2) with
              | none =>
                dsimp only
                have hnot := solveLinIneq1D_spec (seg.2.1.1.1 - mcU.1) (seg.2.1.1.2 - mcU.2) x
                rw [hsU'] at hnot
                simp only [reduceCtorEq, false_and, exists_false, false_iff] at hnot ⊢
                rintro ⟨_, _, _, hle⟩; exact hnot (by linarith [hle mcU rfl])
              | some K =>
                dsimp only
                have hK := solveLinIneq1D_spec (seg.2.1.1.1 - mcU.1) (seg.2.1.1.2 - mcU.2) x
                rw [hsU'] at hK
                rw [interClosedOpt_spec, hJ2]
                have hK' : K.mem x ↔ seg.2.1.1.1 * x + seg.2.1.1.2 ≤ mcU.1 * x + mcU.2 := by
                  constructor
                  · intro hk; have := hK.mp ⟨K, rfl, hk⟩; linarith
                  · intro hle; rcases hK.mpr (by linarith) with ⟨K', hK', hm⟩; cases hK'; exact hm
                simp only [hK', Option.some.injEq, forall_eq', and_assoc]
      rw [hsegFn_iff]
      unfold Poly2D.mem
      constructor
      · rintro ⟨hx1, hxR, hL, hU⟩
        refine ⟨hx1, hxOkT, hxR, fun chL hchL ↦ ?_, fun chU hchU ↦ ?_⟩
        · rcases hL_on chL hchL with ⟨mcL, hmcL, hchL_eq⟩
          rw [hchL_eq x hx1, hf_on x hx1]; exact hL mcL hmcL
        · rcases hU_on chU hchU with ⟨mcU, hmcU, hchU_eq⟩
          rw [hchU_eq x hx1, hf_on x hx1]; exact hU mcU hmcU
      · rintro ⟨hx1, _, hxR, hL, hU⟩
        refine ⟨hx1, hxR, fun mcL hmcL ↦ ?_, fun mcU hmcU ↦ ?_⟩
        · cases hPL : P.lower with
          | none => rw [hL_none hPL] at hmcL; cases hmcL
          | some chL =>
            rcases hL_on chL hPL with ⟨mcL', hmcL', hchL_eq⟩
            rw [hmcL'] at hmcL; cases hmcL
            rw [← hchL_eq x hx1, ← hf_on x hx1]; exact hL chL hPL
        · cases hPU : P.upper with
          | none => rw [hU_none hPU] at hmcU; cases hmcU
          | some chU =>
            rcases hU_on chU hPU with ⟨mcU', hmcU', hchU_eq⟩
            rw [hmcU'] at hmcU; cases hmcU
            rw [← hchU_eq x hx1, ← hf_on x hx1]; exact hU chU hPU
    have hret_eq : (chainVsPolyIntervalsT f P).ret =
        z2.toIntervals.flatMap (fun seg ↦ match segFn seg with | none => [] | some J => [J]) := by
      unfold chainVsPolyIntervalsT
      simp only [hxOkT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind,
        ret_flatMapT, z1, z2]
      congr 1; funext seg
      change (match segFn seg with | none => stepT 1 [] | some J => stepT 1 [J]).ret = _
      cases segFn seg with
      | none => exact ret_stepT 1 []
      | some J => exact ret_stepT 1 [J]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hret_eq]
      have hl1 := length_flatMap_le z2.toIntervals
        (fun seg ↦ match segFn seg with | none => [] | some J => [J]) 1
        (fun seg ↦ by cases segFn seg <;> simp)
      rw [z2.length_toIntervals] at hl1; omega
    · intro I hI; rw [hret_eq, List.mem_flatMap] at hI
      rcases hI with ⟨seg, _, hsegI⟩
      cases h : segFn seg with
      | none => rw [h] at hsegI; simp at hsegI
      | some J =>
        rw [h] at hsegI; simp only [List.mem_singleton] at hsegI; subst hsegI
        exact (hsegFn_ne seg I h).1
    · rw [hret_eq]
      have hpw_z2 : z2.toIntervals.Pairwise (fun u v ↦
          ∃ b a : ℝ, u.1.hi = some b ∧ v.1.lo = some a ∧ b ≤ a) :=
        Segmented.toIntervals_pairwise_hi_le_lo z2 hz2.1
      suffices hpw_gen :
          ∀ xs : List (ClosedInterval × (((ℝ × ℝ) × Option (ℝ × ℝ)) × Option (ℝ × ℝ))),
          xs.Pairwise (fun u v ↦ ∃ b a : ℝ, u.1.hi = some b ∧ v.1.lo = some a ∧ b ≤ a) →
          (xs.flatMap (fun seg ↦ match segFn seg with | none => [] | some J => [J])).Pairwise
            (fun I J ↦ LeLo I.lo J.lo) from hpw_gen z2.toIntervals hpw_z2
      intro xs; induction xs with
      | nil => intro _; simp
      | cons s xs ih =>
        intro hpw; rcases List.pairwise_cons.mp hpw with ⟨hs_le, hxs_pw⟩
        simp only [List.flatMap_cons]
        cases h1 : segFn s with
        | none => simpa using ih hxs_pw
        | some J1 =>
          simp only [List.singleton_append, List.pairwise_cons]
          refine ⟨fun J2 hJ2 ↦ ?_, ih hxs_pw⟩
          rcases List.mem_flatMap.mp hJ2 with ⟨s2, hs2, hJ2s⟩
          cases h2 : segFn s2 with
          | none => rw [h2] at hJ2s; simp at hJ2s
          | some J2' =>
            rw [h2] at hJ2s; simp only [List.mem_singleton] at hJ2s; subst hJ2s
            rcases hs_le s2 hs2 with ⟨b, c, hshi, hs2lo, hbc⟩
            rcases (ClosedInterval.nonemptyBool_eq_true_iff J1).mp (hsegFn_ne s J1 h1).1 with
              ⟨x1, hx1⟩
            rcases (ClosedInterval.nonemptyBool_eq_true_iff J2).mp (hsegFn_ne s2 J2 h2).1 with
              ⟨x2, hx2⟩
            have hs1_x1 : x1 ≤ b := ((hsegFn_ne s J1 h1).2 x1 hx1).2 b hshi
            cases hlo2 : J2.lo with
            | none =>
              exfalso
              have hy : J2.mem (min x2 (c - 1)) :=
                ⟨(fun _ ha ↦ by rw [hlo2] at ha; cases ha),
                 fun hi2 hhi2 ↦ (min_le_left _ _).trans (hx2.2 hi2 hhi2)⟩
              have hcy : c ≤ min x2 (c - 1) := ((hsegFn_ne s2 J2 h2).2 _ hy).1 c hs2lo
              have hle_c : min x2 (c - 1) ≤ c - 1 := min_le_right _ _
              linarith
            | some a2 =>
              have hca2 : c ≤ a2 := by
                have ha2_mem : J2.mem a2 :=
                  ⟨(fun a' ha' ↦ by rw [hlo2] at ha'; cases ha'; exact le_rfl),
                   fun hi2 hhi2 ↦ (hx2.1 a2 hlo2).trans (hx2.2 hi2 hhi2)⟩
                exact ((hsegFn_ne s2 J2 h2).2 a2 ha2_mem).1 c hs2lo
              cases hlo1 : J1.lo with
              | none => trivial
              | some a1 =>
                exact (hx1.1 a1 hlo1).trans (hs1_x1.trans (hbc.trans hca2))
    · intro x
      rw [hret_eq]
      constructor
      · rintro ⟨J, hJ, hxJ⟩
        rcases List.mem_flatMap.mp hJ with ⟨seg, hseg, hJseg⟩
        cases h : segFn seg with
        | none => rw [h] at hJseg; simp at hJseg
        | some J' =>
          rw [h] at hJseg; simp only [List.mem_singleton] at hJseg; subst hJseg
          exact ((hsegFn_mem seg hseg x).mp ⟨J, h, hxJ⟩).2
      · intro hPx
        rcases (z2.toIntervals_spec hz2.1).2.2 x with ⟨seg, hseg, hxseg, _⟩
        rcases (hsegFn_mem seg hseg x).mpr ⟨hxseg, hPx⟩ with ⟨J, hJ, hxJ⟩
        exact ⟨J, List.mem_flatMap.mpr
          ⟨seg, hseg, by rw [hJ]; exact List.mem_singleton_self _⟩, hxJ⟩
    · unfold chainVsPolyIntervalsT
      simp only [hxOkT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind]
      have ht1 := hz1.2.2.1
      have ht2 := hz2.2.2.1
      let fStep : ClosedInterval × (((ℝ × ℝ) × Option (ℝ × ℝ)) × Option (ℝ × ℝ)) →
          TimeM ℕ (List ClosedInterval) :=
        fun seg ↦ match segFn seg with | none => stepT 1 [] | some J => stepT 1 [J]
      have ht3 := time_flatMapT_le fStep 1 1
        (fun seg ↦ by dsimp only [fStep]; cases segFn seg <;> simp [time_stepT])
        (fun seg ↦ by dsimp only [fStep]; cases segFn seg <;> simp [ret_stepT]) z2.toIntervals
      rw [z2.length_toIntervals] at ht3
      have h1 : z1.rest.length ≤ 2 * k := by omega
      have h2 : z2.rest.length ≤ 3 * k := by omega
      change (zipSegmentedT f (optChainToSeg P.lower)).time +
        ((zipSegmentedT z1 (optChainToSeg P.upper)).time + (flatMapT fStep z2.toIntervals).time) ≤ _
      dsimp only [z1, z2] at ht1 ht2 ht3 h1 h2 ⊢
      omega

end Papers.arxiv_2607_19754
