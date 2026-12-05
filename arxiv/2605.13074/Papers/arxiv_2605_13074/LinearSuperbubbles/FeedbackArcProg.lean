module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.LinearSuperbubbles.FeedbackArcKahnSteps
public import Papers.arxiv_2605_13074.LinearSuperbubbles.FeedbackArcDPSteps
public import Papers.arxiv_2605_13074.LinearSuperbubbles.FeedbackArcSweepSteps
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Engine 3b Top-Level Word-RAM Program (`feedbackArcProg`)

Composes the 10 linear-time Word-RAM passes (`FeedbackArcCycleSteps`, `FeedbackArcKahnSteps`,
`FeedbackArcDPSteps`, and `buildCSRFromPairs`) into a single `O(n + m)` program `feedbackArcProg`
that decides `IsFeedbackArc M e` for every arc `e : Fin M.m` of a strongly connected directed
multigraph `M` with `0 < M.m`.

## Main definitions

* `Papers.«arxiv-2605.13074».feedbackArcScratchSize`: scratch allocation `12 * n + 4 * m + 1`.
* `Papers.«arxiv-2605.13074».feedbackArcProg`: `O(n + m)` Word-RAM size-1 feedback-arc finder.
* `Papers.«arxiv-2605.13074».feedbackArcSafe`: realization precondition for `feedbackArcProg`.

## Main results

* `Papers.«arxiv-2605.13074».feedbackArcProg_spec`: exact correctness, `ValidHistory`,
  `memoryCost ≤ 41 * M.n + 30 * M.m + 3`, and frame preservation.
* `Papers.«arxiv-2605.13074».feedbackArcProg_realizes`: zero-work `Basis.exact` realization.
* `Papers.«arxiv-2605.13074».memoryCost_feedbackArcProg_pos`: `1 ≤ memoryCost`.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-- Total scratch words allocated by `feedbackArcProg` on `(n, m)`. -/
@[expose] def feedbackArcScratchSize (n m : ℕ) : ℕ := 12 * n + 4 * m + 1

theorem feedbackArcScratchSize_eq (n m : ℕ) :
    feedbackArcScratchSize n m = 12 * n + 4 * m + 1 := rfl

/-- Linear-time `O(n + m)` Word-RAM program marking `isFbB[e] = 1 ↔ IsFeedbackArc M e` for all
arcs `e < m` of a strongly connected directed multigraph `M` with `0 < m`. -/
def feedbackArcProg : (ℕ × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | ((pairB, isFbB), (n, m)) => do
    let base ← Memory.allocDirty (12 * n + 4 * m + 1)
    let nextArcB := base
    let visitPosB := base + n
    let orbVertB := base + 2 * n
    let orbArcB := base + 3 * n
    let cycIdx1B := base + 4 * n
    let onCycArcB := base + 5 * n
    let offPairB := base + 5 * n + m
    let csrCntB := base + 5 * n + 3 * m
    let offOffB := base + 6 * n + 3 * m
    let offEdgeB := base + 7 * n + 3 * m + 1
    let inDegB := base + 7 * n + 4 * m + 1
    let topoB := base + 8 * n + 4 * m + 1
    let maxI1B := base + 9 * n + 4 * m + 1
    let maxJ1B := base + 10 * n + 4 * m + 1
    let minJB := base + 11 * n + 4 * m + 1
    let _ ← fillRange ((isFbB, 0), m)
    let _ ← buildNextArcProg ((pairB, nextArcB), m)
    let _ ← fillRange ((visitPosB, n + 1), n)
    let ((_, cycEnd), (_, cycStart)) ← walkOrbitProg
      (((pairB, nextArcB), (visitPosB, orbVertB, orbArcB)), n)
    let len := cycEnd - cycStart
    let _ ← fillRange ((cycIdx1B, 0), n)
    let _ ← fillRange ((onCycArcB, 0), m)
    let _ ← markCycleProg ((((orbVertB, orbArcB), (cycIdx1B, onCycArcB)), cycStart), len)
    let _ ← fillRange ((inDegB, 0), n)
    let (_, offM) ← emitOffPairsProg (((pairB, onCycArcB), (offPairB, inDegB)), m)
    let _ ← buildCSRFromPairs (((offPairB, csrCntB), (offOffB, offEdgeB)), (n, offM))
    let (_, qTail0) ← kahnInitProg ((inDegB, topoB), n)
    let (_, qTail) ← kahnProg (((offOffB, offEdgeB), (inDegB, topoB)), (n, qTail0))
    if qTail = n then
      let _ ← fillRange ((maxI1B, 0), n)
      let _ ← dpMaxI1Prog ((((offOffB, offEdgeB), (topoB, cycIdx1B)), maxI1B), n)
      let _ ← dpMaxMinJProg
        ((((offOffB, offEdgeB), (topoB, cycIdx1B)), ((maxJ1B, minJB), (n, len))), n)
      let (_, lastBad) ← findLastBadJProg (((orbVertB, maxI1B), cycStart), len)
      let _ ← sweepMarkFbProg
        ((((orbVertB, orbArcB), (maxJ1B, minJB)), ((isFbB, cycStart), lastBad)), len)
      pure ()
    else
      pure ()

theorem memoryCost_feedbackArcProg_pos (x : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (feedbackArcProg x) s := by
  rcases x with ⟨⟨pB, fbB⟩, ⟨n, m⟩⟩
  unfold feedbackArcProg
  rw [memoryCost_bind', memoryCost_allocDirty]; omega

private def feedbackArcTailBody (offOffB offEdgeB topoB cycIdx1B maxI1B orbVertB orbArcB
    maxJ1B minJB isFbB s0c n cycLen : ℕ) : Memory.Prog Unit := do
  let _ ← fillRange ((maxI1B, 0), n)
  let _ ← dpMaxI1Prog ((((offOffB, offEdgeB), (topoB, cycIdx1B)), maxI1B), n)
  let _ ← dpMaxMinJProg
    ((((offOffB, offEdgeB), (topoB, cycIdx1B)), ((maxJ1B, minJB), (n, cycLen))), n)
  let (_, lb) ← findLastBadJProg (((orbVertB, maxI1B), s0c), cycLen)
  let _ ← sweepMarkFbProg
    ((((orbVertB, orbArcB), (maxJ1B, minJB)), ((isFbB, s0c), lb)), cycLen)
  pure ()

private theorem feedbackArcProg_tail (M : MultiDigraph) (γ : SimpleArcCycle M)
    {w isFbB base s0c qTail : ℕ} (hfr : isFbB + M.m ≤ base)
    (hfit : Fits w (base + 12 * M.n + 5 * M.m + 4))
    (hcs : s0c + γ.len ≤ M.n) {s12 : Memory.State}
    (hfr12 : s12.frontier = base + 12 * M.n + 4 * M.m + 1)
    (hcsr12 : CSRAt (offGraph M γ).adj (base + 6 * M.n + 3 * M.m)
      (base + 7 * M.n + 3 * M.m + 1) s12.mem)
    (hci12 : ∀ v : Fin M.n, s12.mem (base + 4 * M.n + v.val) = cycIdx1 γ v)
    (hov12 : ∀ i : Fin γ.len, s12.mem (base + 2 * M.n + s0c + i.val) = (γ.verts i).val)
    (hoa12 : ∀ i : Fin γ.len, s12.mem (base + 3 * M.n + s0c + i.val) = (γ.arcs i).val)
    (hfb12_0 : ∀ e : Fin M.m, s12.mem (isFbB + e.val) = 0)
    (hkahn : (qTail = M.n ∧ ∃ topo : List (Fin M.n),
        IsTopoOrderOff M γ topo ∧ FinAt topo (base + 8 * M.n + 4 * M.m + 1) s12.mem) ∨
      (qTail < M.n ∧ ¬Relation.Acyclic (M.EdgeOff γ.arcSet))) :
    let orbVertB := base + 2 * M.n
    let orbArcB := base + 3 * M.n
    let cycIdx1B := base + 4 * M.n
    let offOffB := base + 6 * M.n + 3 * M.m
    let offEdgeB := base + 7 * M.n + 3 * M.m + 1
    let topoB := base + 8 * M.n + 4 * M.m + 1
    let maxI1B := base + 9 * M.n + 4 * M.m + 1
    let maxJ1B := base + 10 * M.n + 4 * M.m + 1
    let minJB := base + 11 * M.n + 4 * M.m + 1
    let s13 := (Memory.spec 0).clientState s12 (fillRange ((maxI1B, 0), M.n))
    let s14 := (Memory.spec 0).clientState s13
      (dpMaxI1Prog ((((offOffB, offEdgeB), (topoB, cycIdx1B)), maxI1B), M.n))
    let s15 := (Memory.spec 0).clientState s14
      (dpMaxMinJProg ((((offOffB, offEdgeB), (topoB, cycIdx1B)),
        ((maxJ1B, minJB), (M.n, γ.len))), M.n))
    let p16 := findLastBadJProg (((orbVertB, maxI1B), s0c), γ.len)
    let lastBad := ((Memory.spec 0).clientResult s15 p16).2
    let s16 := (Memory.spec 0).clientState s15 p16
    let tailProg : Memory.Prog Unit :=
      if qTail = M.n then
        feedbackArcTailBody offOffB offEdgeB topoB cycIdx1B maxI1B orbVertB orbArcB
          maxJ1B minJB isFbB s0c M.n γ.len
      else pure ()
    (qTail = M.n →
      iterationSafe dpMaxI1RowStep dpMaxI1RowSafe w
        (((offOffB, offEdgeB), (topoB, cycIdx1B)), maxI1B) M.n 0 s13 ∧
      iterationSafe dpMaxMinJRowStep dpMaxMinJRowSafe w
        (((offOffB, offEdgeB), (topoB, cycIdx1B)), ((maxJ1B, minJB), (M.n, γ.len))) M.n 0 s14 ∧
      iterationSafe findLastBadJStep findLastBadJSafe w
        ((orbVertB, maxI1B), s0c) γ.len (0, 0) s15 ∧
      iterationSafe sweepMarkFbStep sweepMarkFbSafe w
        (((orbVertB, orbArcB), (maxJ1B, minJB)), ((isFbB, s0c), lastBad)) γ.len ((0, 0), 0) s16) ∧
    (Memory.spec w).ValidHistory s12 ((Memory.spec w).clientHistory s12 tailProg) ∧
    memoryCost tailProg s12 ≤ 18 * M.n + 7 * M.m ∧
    ((Memory.spec 0).clientState s12 tailProg).frontier = s12.frontier ∧
    (∀ e : Fin M.m,
      ((Memory.spec 0).clientState s12 tailProg).mem (isFbB + e.val) = 1 ↔ IsFeedbackArc M e) ∧
    (∀ e : Fin M.m, ((Memory.spec 0).clientState s12 tailProg).mem (isFbB + e.val) ≤ 1) ∧
    (∀ a, a < base → (a < isFbB ∨ isFbB + M.m ≤ a) →
      ((Memory.spec 0).clientState s12 tailProg).mem a = s12.mem a) := by
  set orbVertB := base + 2 * M.n
  set orbArcB := base + 3 * M.n
  set cycIdx1B := base + 4 * M.n
  set offOffB := base + 6 * M.n + 3 * M.m
  set offEdgeB := base + 7 * M.n + 3 * M.m + 1
  set topoB := base + 8 * M.n + 4 * M.m + 1
  set maxI1B := base + 9 * M.n + 4 * M.m + 1
  set maxJ1B := base + 10 * M.n + 4 * M.m + 1
  set minJB := base + 11 * M.n + 4 * M.m + 1
  set s13 := (Memory.spec 0).clientState s12 (fillRange ((maxI1B, 0), M.n))
  set s14 := (Memory.spec 0).clientState s13
    (dpMaxI1Prog ((((offOffB, offEdgeB), (topoB, cycIdx1B)), maxI1B), M.n))
  set s15 := (Memory.spec 0).clientState s14
    (dpMaxMinJProg ((((offOffB, offEdgeB), (topoB, cycIdx1B)),
      ((maxJ1B, minJB), (M.n, γ.len))), M.n))
  set p16 := findLastBadJProg (((orbVertB, maxI1B), s0c), γ.len)
  set lastBad := ((Memory.spec 0).clientResult s15 p16).2
  set s16 := (Memory.spec 0).clientState s15 p16
  set tailProg : Memory.Prog Unit :=
    if qTail = M.n then
      feedbackArcTailBody offOffB offEdgeB topoB cycIdx1B maxI1B orbVertB orbArcB
        maxJ1B minJB isFbB s0c M.n γ.len
    else pure ()
  have hgn_off : (offGraph M γ).n = M.n := rfl
  have hoff_len_le : (offPairs M γ).length ≤ M.m := length_offPairs_le M γ
  have hm_off : csrOffset (offGraph M γ).adj M.n ≤ M.m := by
    change csrOffset (adjFromPairs M.n (offPairs M γ)) M.n ≤ M.m
    rw [csrOffset_adjFromPairs_full (offPairs M γ)]; exact hoff_len_le
  by_cases hqt : qTail = M.n
  · have htopo_ex : ∃ topo : List (Fin M.n), IsTopoOrderOff M γ topo ∧ FinAt topo topoB s12.mem :=
      hkahn.elim And.right (fun h => by omega)
    obtain ⟨topo, htopo, hfin12⟩ := htopo_ex
    have hf13 := fillRange_mem (base := maxI1B) (val := 0) (len := M.n) s12
    have hvh13 : (Memory.spec w).ValidHistory s12
        ((Memory.spec w).clientHistory s12 (fillRange ((maxI1B, 0), M.n))) :=
      validHistory_fillRange (by rw [hfr12]; omega) (fits_zero w)
    have hmc13 := memoryCost_fillRange maxI1B 0 M.n s12
    have hcsr13 : CSRAt (offGraph M γ).adj offOffB offEdgeB s13.mem :=
      csrAt_of_eqOn hcsr12 hm_off
        (fun a _ ha2 => hf13.2.2 a (Or.inl (by rw [hgn_off] at ha2; omega)))
        (fun a _ ha2 => hf13.2.2 a (Or.inl (by omega)))
    have hfin13 : FinAt topo topoB s13.mem := fun q hq => by
      rw [hf13.2.2 _ (Or.inl (by rw [htopo.length_eq] at hq; omega))]; exact hfin12 q hq
    have hci13 : ∀ v : Fin M.n, s13.mem (cycIdx1B + v.val) = cycIdx1 γ v := fun v => by
      rw [hf13.2.2 _ (Or.inl (by have := v.isLt; omega))]; exact hci12 v
    have h14 := dpMaxI1_spec M γ htopo (w := w) (offOffB := offOffB) (offEdgeB := offEdgeB)
      (topoB := topoB) (cycIdx1B := cycIdx1B) (maxI1B := maxI1B)
      (by omega) (by omega) (by omega) (by omega) (hfit.of_le (by omega))
      (by rw [hf13.1, hfr12]; omega) hcsr13 hfin13 hci13 (fun v => hf13.2.1 v.val v.isLt)
    have hcsr14 : CSRAt (offGraph M γ).adj offOffB offEdgeB s14.mem :=
      csrAt_of_eqOn hcsr13 hm_off
        (fun a _ ha2 => h14.2.2.2.2.2 a (Or.inl (by rw [hgn_off] at ha2; omega)))
        (fun a _ ha2 => h14.2.2.2.2.2 a (Or.inl (by omega)))
    have hfin14 : FinAt topo topoB s14.mem := fun q hq => by
      rw [h14.2.2.2.2.2 _ (Or.inl (by rw [htopo.length_eq] at hq; omega))]; exact hfin13 q hq
    have hci14 : ∀ v : Fin M.n, s14.mem (cycIdx1B + v.val) = cycIdx1 γ v := fun v => by
      rw [h14.2.2.2.2.2 _ (Or.inl (by have := v.isLt; omega))]; exact hci13 v
    have h15 := dpMaxMinJ_spec M γ htopo (w := w) (offOffB := offOffB) (offEdgeB := offEdgeB)
      (topoB := topoB) (cycIdx1B := cycIdx1B) (maxJ1B := maxJ1B) (minJB := minJB)
      (by omega) (by omega) (by omega) (by omega) (by omega) (hfit.of_le (by omega))
      (by rw [h14.2.2.2.1, hf13.1, hfr12]; omega) hcsr14 hfin14 hci14
    have hov15 : ∀ i : Fin γ.len, s15.mem (orbVertB + s0c + i.val) = (γ.verts i).val :=
      fun i => by
      rw [h15.2.2.2.2.2.2 _ (Or.inl (by have := i.isLt; omega)),
        h14.2.2.2.2.2 _ (Or.inl (by have := i.isLt; omega)),
        hf13.2.2 _ (Or.inl (by have := i.isLt; omega))]
      exact hov12 i
    have hoa15 : ∀ i : Fin γ.len, s15.mem (orbArcB + s0c + i.val) = (γ.arcs i).val :=
      fun i => by
      rw [h15.2.2.2.2.2.2 _ (Or.inl (by have := i.isLt; omega)),
        h14.2.2.2.2.2 _ (Or.inl (by have := i.isLt; omega)),
        hf13.2.2 _ (Or.inl (by have := i.isLt; omega))]
      exact hoa12 i
    have hmi15 : ∀ v : Fin M.n, s15.mem (maxI1B + v.val) = s14.mem (maxI1B + v.val) :=
      fun v => h15.2.2.2.2.2.2 _ (Or.inl (by have := v.isLt; omega))
    have h16 := findLastBadJ_spec M γ (w := w) (orbVertB := orbVertB) (maxI1B := maxI1B)
      (cycStart := s0c) hcs (hfit.of_le (by omega)) (hfit.of_le (by omega))
      (by rw [h15.2.2.2.1, h14.2.2.2.1, hf13.1, hfr12]; omega)
      (by rw [h15.2.2.2.1, h14.2.2.2.1, hf13.1, hfr12]; omega) hov15
    have hs16_eq : s16 = s15 := h16.2.2.2.1
    have hI16 : IsMaxI1Table M γ (fun v => s16.mem (maxI1B + v.val)) := by
      rw [hs16_eq]; simpa only [hmi15] using h14.2.2.2.2.1
    have hfb16_0 : ∀ e : Fin M.m, s16.mem (isFbB + e.val) = 0 := fun e => by
      rw [hs16_eq, h15.2.2.2.2.2.2 _ (Or.inl (by have := e.isLt; omega)),
        h14.2.2.2.2.2 _ (Or.inl (by have := e.isLt; omega)),
        hf13.2.2 _ (Or.inl (by have := e.isLt; omega))]
      exact hfb12_0 e
    have h17 := sweepMarkFb_spec M γ htopo.acyclic (w := w)
      (orbVertB := orbVertB) (orbArcB := orbArcB) (maxI1B := maxI1B)
      (maxJ1B := maxJ1B) (minJB := minJB) (isFbB := isFbB) (cycStart := s0c)
      (lastBad := lastBad) hcs (by omega) (by omega) (by omega) (by omega)
      (hfit.of_le (by omega))
      (by rw [hs16_eq, h15.2.2.2.1, h14.2.2.2.1, hf13.1, hfr12]; omega)
      (by rw [hs16_eq]; exact hov15) (by rw [hs16_eq]; exact hoa15)
      hI16 (by rw [hs16_eq]; exact h15.2.2.2.2.1) (by rw [hs16_eq]; exact h15.2.2.2.2.2.1)
      (by rw [hs16_eq]; exact ⟨h16.2.2.2.2.2.1, h16.2.2.2.2.2.2⟩) hfb16_0
    refine ⟨fun _ => ⟨h14.1, h15.1, h16.1, h17.1⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ite_eq_left hqt]; dsimp only [feedbackArcTailBody]
      exact validHistory_bind_step hvh13 (validHistory_bind_step h14.2.1
        (validHistory_bind_step h15.2.1 (validHistory_bind_step h16.2.1
          (validHistory_bind_step h17.2.1 (validHistory_pure _ _ _)))))
    · rw [ite_eq_left hqt]; dsimp only [feedbackArcTailBody]
      rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
        memoryCost_bind', memoryCost_pure]
      have hm14 := h14.2.2.1; have hm15 := h15.2.2.1
      have hm16 : memoryCost p16 s15 ≤ 2 * γ.len := h16.2.2.1
      have hm17 := h17.2.2.1
      change memoryCost (fillRange ((maxI1B, 0), M.n)) s12 +
        (memoryCost (dpMaxI1Prog ((((offOffB, offEdgeB), (topoB, cycIdx1B)), maxI1B), M.n)) s13 +
          (memoryCost (dpMaxMinJProg ((((offOffB, offEdgeB), (topoB, cycIdx1B)),
            ((maxJ1B, minJB), (M.n, γ.len))), M.n)) s14 +
            (memoryCost p16 s15 +
              (memoryCost (sweepMarkFbProg ((((orbVertB, orbArcB), (maxJ1B, minJB)),
                ((isFbB, s0c), lastBad)), γ.len)) s16 + 0)))) ≤ _
      omega
    · rw [ite_eq_left hqt]; dsimp only [feedbackArcTailBody]
      rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind,
        clientState_bind, clientState_pure, h17.2.2.2.1, hs16_eq, h15.2.2.2.1, h14.2.2.2.1,
        hf13.1]
    · intro e
      rw [ite_eq_left hqt]; dsimp only [feedbackArcTailBody]
      rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind,
        clientState_bind, clientState_pure]
      exact h17.2.2.2.2.1 e
    · intro e
      rw [ite_eq_left hqt]; dsimp only [feedbackArcTailBody]
      rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind,
        clientState_bind, clientState_pure]
      exact h17.2.2.2.2.2.1 e
    · intro a ha hnotfb
      rw [ite_eq_left hqt]; dsimp only [feedbackArcTailBody]
      rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind,
        clientState_bind, clientState_pure, h17.2.2.2.2.2.2 a hnotfb, hs16_eq,
        h15.2.2.2.2.2.2 a (Or.inl (by omega)), h14.2.2.2.2.2 a (Or.inl (by omega)),
        hf13.2.2 a (Or.inl (by omega))]
  · have hnot_acyc : ¬Relation.Acyclic (M.EdgeOff γ.arcSet) :=
      hkahn.elim (fun h => absurd h.1 hqt) And.right
    refine ⟨fun h => absurd h hqt, by rw [ite_eq_right hqt]; exact validHistory_pure _ _ _,
      by rw [ite_eq_right hqt, memoryCost_pure]; omega, by rw [ite_eq_right hqt, clientState_pure],
      fun e => by
        rw [ite_eq_right hqt, clientState_pure, hfb12_0 e]
        exact ⟨fun h => by omega,
          fun hfb => absurd (acyclic_off_of_isFeedbackArc γ hfb) hnot_acyc⟩,
      fun e => by rw [ite_eq_right hqt, clientState_pure, hfb12_0 e]; omega,
      fun _ _ _ => by rw [ite_eq_right hqt, clientState_pure]⟩

/-- Phase 2 helper (steps 8–12 + tail) taking opaque `s7 : Memory.State` to keep `isDefEq` fast. -/
private theorem feedbackArcProg_phase2 (M : MultiDigraph) (γ : SimpleArcCycle M)
    {w pairB isFbB base s0c : ℕ}
    (hdp : pairB + 2 * M.m ≤ isFbB) (hfr : isFbB + M.m ≤ base)
    (hfit : Fits w (base + 12 * M.n + 5 * M.m + 4))
    (hs0_le : s0c + γ.len ≤ M.n)
    {s7 : Memory.State} (hwf7 : Memory.WellFormed w s7)
    (hfr7 : s7.frontier = base + 12 * M.n + 4 * M.m + 1)
    (hpairs7 : MultiPairsAt M pairB s7.mem)
    (hov7 : ∀ i : Fin γ.len, s7.mem (base + 2 * M.n + s0c + i.val) = (γ.verts i).val)
    (hoa7 : ∀ i : Fin γ.len, s7.mem (base + 3 * M.n + s0c + i.val) = (γ.arcs i).val)
    (hci7 : ∀ v : Fin M.n, s7.mem (base + 4 * M.n + v.val) = cycIdx1 γ v)
    (hon7 : ∀ e : Fin M.m, s7.mem (base + 5 * M.n + e.val) = if e ∈ γ.arcSet then 1 else 0)
    (hfb7_0 : ∀ e : Fin M.m, s7.mem (isFbB + e.val) = 0) :
    let orbVertB := base + 2 * M.n
    let orbArcB := base + 3 * M.n
    let cycIdx1B := base + 4 * M.n
    let onCycArcB := base + 5 * M.n
    let offPairB := base + 5 * M.n + M.m
    let csrCntB := base + 5 * M.n + 3 * M.m
    let offOffB := base + 6 * M.n + 3 * M.m
    let offEdgeB := base + 7 * M.n + 3 * M.m + 1
    let inDegB := base + 7 * M.n + 4 * M.m + 1
    let topoB := base + 8 * M.n + 4 * M.m + 1
    let maxI1B := base + 9 * M.n + 4 * M.m + 1
    let maxJ1B := base + 10 * M.n + 4 * M.m + 1
    let minJB := base + 11 * M.n + 4 * M.m + 1
    let s8 := (Memory.spec 0).clientState s7 (fillRange ((inDegB, 0), M.n))
    let p9 := emitOffPairsProg (((pairB, onCycArcB), (offPairB, inDegB)), M.m)
    let offM := ((Memory.spec 0).clientResult s8 p9).2
    let s9 := (Memory.spec 0).clientState s8 p9
    let s10 := (Memory.spec 0).clientState s9
      (buildCSRFromPairs (((offPairB, csrCntB), (offOffB, offEdgeB)), (M.n, offM)))
    let p11 := kahnInitProg ((inDegB, topoB), M.n)
    let qTail0 := ((Memory.spec 0).clientResult s10 p11).2
    let s11 := (Memory.spec 0).clientState s10 p11
    let p12 := kahnProg (((offOffB, offEdgeB), (inDegB, topoB)), (M.n, qTail0))
    let qTail := ((Memory.spec 0).clientResult s11 p12).2
    let s12 := (Memory.spec 0).clientState s11 p12
    let s13 := (Memory.spec 0).clientState s12 (fillRange ((maxI1B, 0), M.n))
    let s14 := (Memory.spec 0).clientState s13
      (dpMaxI1Prog ((((offOffB, offEdgeB), (topoB, cycIdx1B)), maxI1B), M.n))
    let s15 := (Memory.spec 0).clientState s14
      (dpMaxMinJProg ((((offOffB, offEdgeB), (topoB, cycIdx1B)), ((maxJ1B, minJB), (M.n, γ.len))),
        M.n))
    let p16 := findLastBadJProg (((orbVertB, maxI1B), s0c), γ.len)
    let lastBad := ((Memory.spec 0).clientResult s15 p16).2
    let s16 := (Memory.spec 0).clientState s15 p16
    let phase2Prog : Memory.Prog Unit := do
      let _ ← fillRange ((inDegB, 0), M.n)
      let (_, offM') ← emitOffPairsProg (((pairB, onCycArcB), (offPairB, inDegB)), M.m)
      let _ ← buildCSRFromPairs (((offPairB, csrCntB), (offOffB, offEdgeB)), (M.n, offM'))
      let (_, qTail0') ← kahnInitProg ((inDegB, topoB), M.n)
      let (_, qTail') ← kahnProg (((offOffB, offEdgeB), (inDegB, topoB)), (M.n, qTail0'))
      if qTail' = M.n then
        feedbackArcTailBody offOffB offEdgeB topoB cycIdx1B maxI1B orbVertB orbArcB
          maxJ1B minJB isFbB s0c M.n γ.len
      else pure ()
    let t := (Memory.spec 0).clientState s7 phase2Prog
    iterationSafe emitOffPairsStep emitOffPairsSafe w
      ((pairB, onCycArcB), (offPairB, inDegB)) M.m (0, 0) s8 ∧
    (BuildCSRLayout offPairB csrCntB offOffB offEdgeB M.n offM ∧
      Fits w (offPairB + 2 * offM + 1) ∧ Fits w (csrCntB + M.n) ∧
      Fits w (offOffB + M.n + 1) ∧ Fits w (offEdgeB + offM) ∧
      ∃ edges : List (Fin M.n × Fin M.n), edges.length = offM ∧ PairsAt edges offPairB s9.mem) ∧
    iterationSafe kahnInitStep kahnInitSafe w (inDegB, topoB) M.n (0, 0) s10 ∧
    whileSafe (fun _ (p : ℕ × ℕ) => p.1 < p.2) kahnStep kahnSafe w
      ((offOffB, offEdgeB), (inDegB, topoB)) M.n (0, qTail0) s11 ∧
    (qTail = M.n →
      iterationSafe dpMaxI1RowStep dpMaxI1RowSafe w
        (((offOffB, offEdgeB), (topoB, cycIdx1B)), maxI1B) M.n 0 s13 ∧
      iterationSafe dpMaxMinJRowStep dpMaxMinJRowSafe w
        (((offOffB, offEdgeB), (topoB, cycIdx1B)), ((maxJ1B, minJB), (M.n, γ.len))) M.n 0 s14 ∧
      iterationSafe findLastBadJStep findLastBadJSafe w
        ((orbVertB, maxI1B), s0c) γ.len (0, 0) s15 ∧
      iterationSafe sweepMarkFbStep sweepMarkFbSafe w
        (((orbVertB, orbArcB), (maxJ1B, minJB)), ((isFbB, s0c), lastBad)) γ.len ((0, 0), 0) s16) ∧
    (Memory.spec w).ValidHistory s7 ((Memory.spec w).clientHistory s7 phase2Prog) ∧
    memoryCost phase2Prog s7 ≤ 29 * M.n + 26 * M.m + 1 ∧
    t.frontier = s7.frontier ∧
    (∀ e : Fin M.m, t.mem (isFbB + e.val) = 1 ↔ IsFeedbackArc M e) ∧
    (∀ e : Fin M.m, t.mem (isFbB + e.val) ≤ 1) ∧
    (∀ a, a < base → (a < isFbB ∨ isFbB + M.m ≤ a) → t.mem a = s7.mem a) := by
  set orbVertB := base + 2 * M.n
  set orbArcB := base + 3 * M.n
  set cycIdx1B := base + 4 * M.n
  set onCycArcB := base + 5 * M.n
  set offPairB := base + 5 * M.n + M.m
  set csrCntB := base + 5 * M.n + 3 * M.m
  set offOffB := base + 6 * M.n + 3 * M.m
  set offEdgeB := base + 7 * M.n + 3 * M.m + 1
  set inDegB := base + 7 * M.n + 4 * M.m + 1
  set topoB := base + 8 * M.n + 4 * M.m + 1
  set maxI1B := base + 9 * M.n + 4 * M.m + 1
  set maxJ1B := base + 10 * M.n + 4 * M.m + 1
  set minJB := base + 11 * M.n + 4 * M.m + 1
  set s8 := (Memory.spec 0).clientState s7 (fillRange ((inDegB, 0), M.n))
  have hf8 := fillRange_mem (base := inDegB) (val := 0) (len := M.n) s7
  have hvh8 : (Memory.spec w).ValidHistory s7
      ((Memory.spec w).clientHistory s7 (fillRange ((inDegB, 0), M.n))) :=
    validHistory_fillRange (by omega) (fits_zero w)
  have hmc8 := memoryCost_fillRange inDegB 0 M.n s7
  have hpairs8 : MultiPairsAt M pairB s8.mem := fun e => by
    rw [hf8.2.2 _ (Or.inl (by have := e.isLt; omega)),
      hf8.2.2 _ (Or.inl (by have := e.isLt; omega))]
    exact hpairs7 e
  have hon8 : ∀ e : Fin M.m, s8.mem (onCycArcB + e.val) = if e ∈ γ.arcSet then 1 else 0 :=
    fun e => by rw [hf8.2.2 _ (Or.inl (by have := e.isLt; omega))]; exact hon7 e
  set p9 := emitOffPairsProg (((pairB, onCycArcB), (offPairB, inDegB)), M.m)
  set offM := ((Memory.spec 0).clientResult s8 p9).2
  set s9 := (Memory.spec 0).clientState s8 p9
  have h9 := emitOffPairs_spec M γ (w := w) (pairB := pairB) (onCycArcB := onCycArcB)
    (offPairB := offPairB) (inDegB := inDegB)
    (by omega) (by omega) (by omega) (hfit.of_le (by omega))
    (by rw [hf8.1, hfr7]; omega) hpairs8 hon8 (fun v => hf8.2.1 v.val v.isLt)
  have hoffM_eq : offM = (offPairs M γ).length := congrArg Prod.snd h9.2.2.2.1
  have hoffM_le : (offPairs M γ).length ≤ M.m := length_offPairs_le M γ
  set s10 := (Memory.spec 0).clientState s9
    (buildCSRFromPairs (((offPairB, csrCntB), (offOffB, offEdgeB)), (M.n, offM)))
  have hwf9 : Memory.WellFormed w s9 :=
    wellFormed_clientState (wellFormed_clientState hwf7 hvh8) h9.2.1
  have hfr9 : s9.frontier = base + 12 * M.n + 4 * M.m + 1 := by
    rw [h9.2.2.2.2.1, hf8.1, hfr7]
  have hlay10 : BuildCSRLayout offPairB csrCntB offOffB offEdgeB M.n (offPairs M γ).length :=
    ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
     Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
  have h10_mem := buildCSRFromPairs_spec (offPairs M γ) hlay10 h9.2.2.2.2.2.1
  have h10_vh := validHistory_buildCSRFromPairs (w := w) (offPairs M γ) hwf9 hlay10
    h9.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
    (hfit.of_le (by omega)) (hfit.of_le (by omega))
  have h10_mc := memoryCost_buildCSRFromPairs offPairB csrCntB offOffB offEdgeB M.n
    (offPairs M γ).length s9
  rw [← hoffM_eq] at h10_mem h10_vh h10_mc
  have hm_off : csrOffset (offGraph M γ).adj M.n = (offPairs M γ).length :=
    csrOffset_adjFromPairs_full (offPairs M γ)
  have hid10 : ∀ v : Fin M.n, s10.mem (inDegB + v.val) =
      ((List.finRange M.n).map fun u =>
        (((offGraph M γ).adj u).filter (· == v)).length).sum := fun v => by
    rw [h10_mem.2.2 _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))]
    exact h9.2.2.2.2.2.2.1 v
  set p11 := kahnInitProg ((inDegB, topoB), M.n)
  set qTail0 := ((Memory.spec 0).clientResult s10 p11).2
  set s11 := (Memory.spec 0).clientState s10 p11
  have h11 := kahnInit_spec (n := M.n) (w := w) (inDegB := inDegB) (topoB := topoB)
    (by omega) (hfit.of_le (by omega)) (by rw [h10_mem.1, hfr9]; omega) (s := s10)
  set Q0 := (List.finRange M.n).filter (fun v => decide (s10.mem (inDegB + v.val) = 0))
  have hqt0_eq : qTail0 = Q0.length := congrArg Prod.snd h11.2.2.2.1
  have hgn_off : (offGraph M γ).n = M.n := rfl
  have hcsr11 : CSRAt (offGraph M γ).adj offOffB offEdgeB s11.mem :=
    csrAt_of_eqOn h10_mem.2.1 (le_of_eq hm_off)
      (fun a _ ha2 => h11.2.2.2.2.2.2.2.2.2 a (Or.inl (by rw [hgn_off] at ha2; omega)))
      (fun a _ ha2 => h11.2.2.2.2.2.2.2.2.2 a (Or.inl (by omega)))
  have hid11 : ∀ v : Fin M.n, s11.mem (inDegB + v.val) =
      ((List.finRange M.n).map fun u =>
        (((offGraph M γ).adj u).filter (· == v)).length).sum := fun v => by
    rw [h11.2.2.2.2.2.2.2.2.2 _ (Or.inl (by have := v.isLt; omega))]; exact hid10 v
  have hq0_11 : ∀ v : Fin M.n, v ∈ Q0 ↔ s11.mem (inDegB + v.val) = 0 := fun v => by
    rw [h11.2.2.2.2.2.2.2.2.2 _ (Or.inl (by have := v.isLt; omega))]
    exact h11.2.2.2.2.2.2.2.2.1 v
  set p12 := kahnProg (((offOffB, offEdgeB), (inDegB, topoB)), (M.n, qTail0))
  set qTail := ((Memory.spec 0).clientResult s11 p12).2
  set s12 := (Memory.spec 0).clientState s11 p12
  have h12 := kahn_spec M γ (w := w) (offOffB := offOffB) (offEdgeB := offEdgeB)
    (inDegB := inDegB) (topoB := topoB) (by omega) (by omega) (by omega)
    (hfit.of_le (by omega)) (by rw [h11.2.2.2.2.1, h10_mem.1, hfr9]; omega)
    hcsr11 (fun v => by rw [remInDeg_nil]; exact hid11 v) Q0
    h11.2.2.2.2.2.1 h11.2.2.2.2.2.2.2.1 hq0_11
  rw [← hqt0_eq] at h12
  have hfr12 : s12.frontier = base + 12 * M.n + 4 * M.m + 1 := by
    rw [h12.2.2.2.1, h11.2.2.2.2.1, h10_mem.1, hfr9]
  have hs12_pres : ∀ a, a < offPairB → s12.mem a = s7.mem a := fun a ha => by
    rw [h12.2.2.2.2.2.2 a (Or.inl (by omega)), h11.2.2.2.2.2.2.2.2.2 a (Or.inl (by omega)),
      h10_mem.2.2 a (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      h9.2.2.2.2.2.2.2 a (Or.inl (by omega)), hf8.2.2 a (Or.inl (by omega))]
  have hfb12_0 : ∀ e : Fin M.m, s12.mem (isFbB + e.val) = 0 := fun e => by
    rw [hs12_pres _ (by have := e.isLt; omega)]; exact hfb7_0 e
  have hcsr12 : CSRAt (offGraph M γ).adj offOffB offEdgeB s12.mem :=
    csrAt_of_eqOn hcsr11 (le_of_eq hm_off)
      (fun a _ ha2 => h12.2.2.2.2.2.2 a (Or.inl (by rw [hgn_off] at ha2; omega)))
      (fun a _ ha2 => h12.2.2.2.2.2.2 a (Or.inl (by omega)))
  have hci12 : ∀ v : Fin M.n, s12.mem (cycIdx1B + v.val) = cycIdx1 γ v := fun v => by
    rw [hs12_pres _ (by have := v.isLt; omega)]; exact hci7 v
  have hov12 : ∀ i : Fin γ.len, s12.mem (orbVertB + s0c + i.val) = (γ.verts i).val := fun i => by
    rw [hs12_pres _ (by have := i.isLt; omega)]; exact hov7 i
  have hoa12 : ∀ i : Fin γ.len, s12.mem (orbArcB + s0c + i.val) = (γ.arcs i).val := fun i => by
    rw [hs12_pres _ (by have := i.isLt; omega)]; exact hoa7 i
  have htail := feedbackArcProg_tail M γ (w := w) (isFbB := isFbB) (base := base)
    (s0c := s0c) (qTail := qTail) hfr hfit hs0_le hfr12 hcsr12 hci12 hov12 hoa12 hfb12_0
    h12.2.2.2.2.2.1
  have hoffM_le_m : offM ≤ M.m := hoffM_eq ▸ hoffM_le
  have h10_lay : BuildCSRLayout offPairB csrCntB offOffB offEdgeB M.n offM := by
    rw [hoffM_eq]; exact hlay10
  have h10_f1 : Fits w (offPairB + 2 * offM + 1) := hfit.of_le (by omega)
  have h10_f2 : Fits w (csrCntB + M.n) := hfit.of_le (by omega)
  have h10_f3 : Fits w (offOffB + M.n + 1) := hfit.of_le (by omega)
  have h10_f4 : Fits w (offEdgeB + offM) := hfit.of_le (by omega)
  have h10_ex : ∃ edges : List (Fin M.n × Fin M.n),
      edges.length = offM ∧ PairsAt edges offPairB s9.mem :=
    ⟨offPairs M γ, hoffM_eq.symm, h9.2.2.2.2.2.1⟩
  refine ⟨h9.1, ⟨h10_lay, h10_f1, h10_f2, h10_f3, h10_f4, h10_ex⟩,
    h11.1, h12.1, htail.1,
    validHistory_bind_step hvh8 (validHistory_bind_step h9.2.1 (validHistory_bind_step h10_vh
      (validHistory_bind_step h11.2.1 (validHistory_bind_step h12.2.1 htail.2.1)))),
    ?_,
    by rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind,
        clientState_bind, htail.2.2.2.1, hfr12, hfr7],
    fun e => by
      rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind, clientState_bind]
      exact htail.2.2.2.2.1 e,
    fun e => by
      rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind, clientState_bind]
      exact htail.2.2.2.2.2.1 e,
    fun a ha hnotfb => by
      rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind, clientState_bind,
        htail.2.2.2.2.2.2 a ha hnotfb]
      exact hs12_pres a (by omega)⟩
  rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind']
  have hm8 : memoryCost (fillRange ((inDegB, 0), M.n)) s7 ≤ M.n := hmc8
  have hm9 : memoryCost p9 s8 ≤ 7 * M.m := h9.2.2.1
  have hm10 : memoryCost (buildCSRFromPairs
      (((offPairB, csrCntB), (offOffB, offEdgeB)), (M.n, offM))) s9 ≤ 5 * M.n + 8 * M.m + 1 := by
    omega
  have hm11 : memoryCost p11 s10 ≤ 2 * M.n := h11.2.2.1
  have hm12 : memoryCost p12 s11 ≤ 3 * M.n + 4 * M.m := h12.2.2.1
  have hmt := htail.2.2.1
  have hsum : ∀ a1 a2 a3 a4 a5 a6 : ℕ, a1 ≤ M.n → a2 ≤ 7 * M.m → a3 ≤ 5 * M.n + 8 * M.m + 1 →
      a4 ≤ 2 * M.n → a5 ≤ 3 * M.n + 4 * M.m → a6 ≤ 18 * M.n + 7 * M.m →
      a1 + (a2 + (a3 + (a4 + (a5 + a6)))) ≤ 29 * M.n + 26 * M.m + 1 := by omega
  exact hsum _ _ _ _ _ _ hm8 hm9 hm10 hm11 hm12 hmt

private theorem feedbackArcProg_internal (M : MultiDigraph) (hm : 0 < M.m)
    (hsc : ∀ u v : Fin M.n, Relation.ReflTransGen M.EdgeAll u v)
    {w pairB isFbB : ℕ} (hdp : pairB + 2 * M.m ≤ isFbB)
    {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hfr : isFbB + M.m ≤ s.frontier)
    (hfit : Fits w (s.frontier + 12 * M.n + 5 * M.m + 4))
    (hpairs : MultiPairsAt M pairB s.mem) :
    let base := s.frontier
    let nextArcB := base
    let visitPosB := base + M.n
    let orbVertB := base + 2 * M.n
    let orbArcB := base + 3 * M.n
    let cycIdx1B := base + 4 * M.n
    let onCycArcB := base + 5 * M.n
    let offPairB := base + 5 * M.n + M.m
    let csrCntB := base + 5 * M.n + 3 * M.m
    let offOffB := base + 6 * M.n + 3 * M.m
    let offEdgeB := base + 7 * M.n + 3 * M.m + 1
    let inDegB := base + 7 * M.n + 4 * M.m + 1
    let topoB := base + 8 * M.n + 4 * M.m + 1
    let maxI1B := base + 9 * M.n + 4 * M.m + 1
    let maxJ1B := base + 10 * M.n + 4 * M.m + 1
    let minJB := base + 11 * M.n + 4 * M.m + 1
    let s0 : Memory.State := { mem := s.mem, frontier := s.frontier + (12 * M.n + 4 * M.m + 1) }
    let s1 := (Memory.spec 0).clientState s0 (fillRange ((isFbB, 0), M.m))
    let s2 := (Memory.spec 0).clientState s1 (buildNextArcProg ((pairB, nextArcB), M.m))
    let s3 := (Memory.spec 0).clientState s2 (fillRange ((visitPosB, M.n + 1), M.n))
    let p4 := walkOrbitProg (((pairB, nextArcB), (visitPosB, orbVertB, orbArcB)), M.n)
    let r4 := (Memory.spec 0).clientResult s3 p4
    let s4 := (Memory.spec 0).clientState s3 p4
    let len := r4.1.2 - r4.2.2
    let s5 := (Memory.spec 0).clientState s4 (fillRange ((cycIdx1B, 0), M.n))
    let s6 := (Memory.spec 0).clientState s5 (fillRange ((onCycArcB, 0), M.m))
    let s7 := (Memory.spec 0).clientState s6
      (markCycleProg ((((orbVertB, orbArcB), (cycIdx1B, onCycArcB)), r4.2.2), len))
    let s8 := (Memory.spec 0).clientState s7 (fillRange ((inDegB, 0), M.n))
    let p9 := emitOffPairsProg (((pairB, onCycArcB), (offPairB, inDegB)), M.m)
    let offM := ((Memory.spec 0).clientResult s8 p9).2
    let s9 := (Memory.spec 0).clientState s8 p9
    let s10 := (Memory.spec 0).clientState s9
      (buildCSRFromPairs (((offPairB, csrCntB), (offOffB, offEdgeB)), (M.n, offM)))
    let p11 := kahnInitProg ((inDegB, topoB), M.n)
    let qTail0 := ((Memory.spec 0).clientResult s10 p11).2
    let s11 := (Memory.spec 0).clientState s10 p11
    let p12 := kahnProg (((offOffB, offEdgeB), (inDegB, topoB)), (M.n, qTail0))
    let qTail := ((Memory.spec 0).clientResult s11 p12).2
    let s12 := (Memory.spec 0).clientState s11 p12
    let s13 := (Memory.spec 0).clientState s12 (fillRange ((maxI1B, 0), M.n))
    let s14 := (Memory.spec 0).clientState s13
      (dpMaxI1Prog ((((offOffB, offEdgeB), (topoB, cycIdx1B)), maxI1B), M.n))
    let s15 := (Memory.spec 0).clientState s14
      (dpMaxMinJProg ((((offOffB, offEdgeB), (topoB, cycIdx1B)), ((maxJ1B, minJB), (M.n, len))),
        M.n))
    let p16 := findLastBadJProg (((orbVertB, maxI1B), r4.2.2), len)
    let lastBad := ((Memory.spec 0).clientResult s15 p16).2
    let s16 := (Memory.spec 0).clientState s15 p16
    let prog := feedbackArcProg ((pairB, isFbB), (M.n, M.m))
    let t := (Memory.spec 0).clientState s prog
    iterationSafe buildNextArcStep buildNextArcSafe w (pairB, nextArcB) M.m 0 s1 ∧
    whileSafe (fun _ (st : (ℕ × ℕ) × (ℕ × ℕ)) => st.2.1 = 0) walkOrbitStep walkOrbitSafe w
      (((pairB, nextArcB), (visitPosB, orbVertB, orbArcB)), M.n) (M.n + 1) ((0, 0), (0, 0)) s3 ∧
    r4.2.2 ≤ r4.1.2 ∧
    iterationSafe markCycleStep markCycleSafe w
      (((orbVertB, orbArcB), (cycIdx1B, onCycArcB)), r4.2.2) len 0 s6 ∧
    iterationSafe emitOffPairsStep emitOffPairsSafe w
      ((pairB, onCycArcB), (offPairB, inDegB)) M.m (0, 0) s8 ∧
    (BuildCSRLayout offPairB csrCntB offOffB offEdgeB M.n offM ∧
      Fits w (offPairB + 2 * offM + 1) ∧ Fits w (csrCntB + M.n) ∧
      Fits w (offOffB + M.n + 1) ∧ Fits w (offEdgeB + offM) ∧
      ∃ edges : List (Fin M.n × Fin M.n), edges.length = offM ∧ PairsAt edges offPairB s9.mem) ∧
    iterationSafe kahnInitStep kahnInitSafe w (inDegB, topoB) M.n (0, 0) s10 ∧
    whileSafe (fun _ (p : ℕ × ℕ) => p.1 < p.2) kahnStep kahnSafe w
      ((offOffB, offEdgeB), (inDegB, topoB)) M.n (0, qTail0) s11 ∧
    (qTail = M.n →
      iterationSafe dpMaxI1RowStep dpMaxI1RowSafe w
        (((offOffB, offEdgeB), (topoB, cycIdx1B)), maxI1B) M.n 0 s13 ∧
      iterationSafe dpMaxMinJRowStep dpMaxMinJRowSafe w
        (((offOffB, offEdgeB), (topoB, cycIdx1B)), ((maxJ1B, minJB), (M.n, len))) M.n 0 s14 ∧
      iterationSafe findLastBadJStep findLastBadJSafe w
        ((orbVertB, maxI1B), r4.2.2) len (0, 0) s15 ∧
      iterationSafe sweepMarkFbStep sweepMarkFbSafe w
        (((orbVertB, orbArcB), (maxJ1B, minJB)), ((isFbB, r4.2.2), lastBad)) len ((0, 0), 0) s16) ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 41 * M.n + 30 * M.m + 3 ∧
    t.frontier = s.frontier + feedbackArcScratchSize M.n M.m ∧
    (∀ e : Fin M.m, t.mem (isFbB + e.val) = 1 ↔ IsFeedbackArc M e) ∧
    (∀ e : Fin M.m, t.mem (isFbB + e.val) ≤ 1) ∧
    (∀ a, a < s.frontier → (a < isFbB ∨ isFbB + M.m ≤ a) → t.mem a = s.mem a) := by
  have hn : 0 < M.n := Nat.zero_lt_of_lt (M.src ⟨0, hm⟩).isLt
  set base := s.frontier
  set nextArcB := base
  set visitPosB := base + M.n
  set orbVertB := base + 2 * M.n
  set orbArcB := base + 3 * M.n
  set cycIdx1B := base + 4 * M.n
  set onCycArcB := base + 5 * M.n
  set offPairB := base + 5 * M.n + M.m
  set csrCntB := base + 5 * M.n + 3 * M.m
  set offOffB := base + 6 * M.n + 3 * M.m
  set offEdgeB := base + 7 * M.n + 3 * M.m + 1
  set inDegB := base + 7 * M.n + 4 * M.m + 1
  set topoB := base + 8 * M.n + 4 * M.m + 1
  set maxI1B := base + 9 * M.n + 4 * M.m + 1
  set maxJ1B := base + 10 * M.n + 4 * M.m + 1
  set minJB := base + 11 * M.n + 4 * M.m + 1
  set s0 : Memory.State := { mem := s.mem, frontier := s.frontier + (12 * M.n + 4 * M.m + 1) }
  have hs0_eq : (Memory.spec 0).clientState s (Memory.allocDirty (12 * M.n + 4 * M.m + 1)) = s0 :=
    clientState_allocDirty 0 s _
  have hs0_fr : s0.frontier = base + 12 * M.n + 4 * M.m + 1 := by dsimp only [s0, base]; omega
  have hs0_mem : ∀ a, a < base → s0.mem a = s.mem a := fun _ _ => rfl
  have hvh0 : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (Memory.allocDirty (12 * M.n + 4 * M.m + 1))) :=
    validHistory_allocDirty (hfit.of_le (by omega))
  have hwf0 : Memory.WellFormed w s0 := hs0_eq ▸ wellFormed_clientState hwf hvh0
  set s1 := (Memory.spec 0).clientState s0 (fillRange ((isFbB, 0), M.m))
  have hf1 := fillRange_mem (base := isFbB) (val := 0) (len := M.m) s0
  have hvh1 : (Memory.spec w).ValidHistory s0
      ((Memory.spec w).clientHistory s0 (fillRange ((isFbB, 0), M.m))) :=
    validHistory_fillRange (by omega) (fits_zero w)
  have hmc1 := memoryCost_fillRange isFbB 0 M.m s0
  have hpairs1 : MultiPairsAt M pairB s1.mem := fun e => by
    rw [hf1.2.2 _ (Or.inl (by have := e.isLt; omega)),
      hf1.2.2 _ (Or.inl (by have := e.isLt; omega)),
      hs0_mem _ (by have := e.isLt; omega), hs0_mem _ (by have := e.isLt; omega)]
    exact hpairs e
  set s2 := (Memory.spec 0).clientState s1 (buildNextArcProg ((pairB, nextArcB), M.m))
  have h2 := buildNextArc_spec M hm hsc (w := w) (pairB := pairB) (nextArcB := nextArcB)
    (by omega) (hfit.of_le (by omega)) (by rw [hf1.1, hs0_fr]; omega) hpairs1
  obtain ⟨nextArc, hna_src, hna_mem2⟩ := h2.2.2.2.2.1
  set s3 := (Memory.spec 0).clientState s2 (fillRange ((visitPosB, M.n + 1), M.n))
  have hf3 := fillRange_mem (base := visitPosB) (val := M.n + 1) (len := M.n) s2
  have hvh3 : (Memory.spec w).ValidHistory s2
      ((Memory.spec w).clientHistory s2 (fillRange ((visitPosB, M.n + 1), M.n))) :=
    validHistory_fillRange (by rw [h2.2.2.2.1, hf1.1, hs0_fr]; omega) (hfit.of_le (by omega))
  have hmc3 := memoryCost_fillRange visitPosB (M.n + 1) M.n s2
  have hpairs3 : MultiPairsAt M pairB s3.mem := fun e => by
    rw [hf3.2.2 _ (Or.inl (by have := e.isLt; omega)),
      h2.2.2.2.2.2 _ (Or.inl (by have := e.isLt; omega)),
      hf3.2.2 _ (Or.inl (by have := e.isLt; omega)),
      h2.2.2.2.2.2 _ (Or.inl (by have := e.isLt; omega))]
    exact hpairs1 e
  have hna3 : ∀ v : Fin M.n, s3.mem (nextArcB + v.val) = (nextArc v).val := fun v => by
    rw [hf3.2.2 _ (Or.inl (by have := v.isLt; omega))]; exact hna_mem2 v
  set p4 := walkOrbitProg (((pairB, nextArcB), (visitPosB, orbVertB, orbArcB)), M.n)
  set r4 := (Memory.spec 0).clientResult s3 p4
  set s4 := (Memory.spec 0).clientState s3 p4
  have h4 := walkOrbit_spec M hn nextArc hna_src (w := w)
    (pairB := pairB) (nextArcB := nextArcB) (visitPosB := visitPosB)
    (orbVertB := orbVertB) (orbArcB := orbArcB)
    (by omega) (by omega) (by omega) (by omega) (hfit.of_le (by omega))
    (by rw [hf3.1, h2.2.2.2.1, hf1.1, hs0_fr]; omega) hpairs3 hna3
    (fun v => hf3.2.1 v.val v.isLt)
  obtain ⟨s0c, t0c, γ, hs0_lt, ht0_le, hγ_len, hr4_end, hr4_st, hov4, hoa4⟩ := h4.2.2.2.2.1
  have hlen_eq : r4.1.2 - r4.2.2 = γ.len := by rw [hr4_end, hr4_st, hγ_len]
  set s5 := (Memory.spec 0).clientState s4 (fillRange ((cycIdx1B, 0), M.n))
  have hf5 := fillRange_mem (base := cycIdx1B) (val := 0) (len := M.n) s4
  have hvh5 : (Memory.spec w).ValidHistory s4
      ((Memory.spec w).clientHistory s4 (fillRange ((cycIdx1B, 0), M.n))) :=
    validHistory_fillRange (by rw [h4.2.2.2.1, hf3.1, h2.2.2.2.1, hf1.1, hs0_fr]; omega)
      (fits_zero w)
  have hmc5 := memoryCost_fillRange cycIdx1B 0 M.n s4
  set s6 := (Memory.spec 0).clientState s5 (fillRange ((onCycArcB, 0), M.m))
  have hf6 := fillRange_mem (base := onCycArcB) (val := 0) (len := M.m) s5
  have hvh6 : (Memory.spec w).ValidHistory s5
      ((Memory.spec w).clientHistory s5 (fillRange ((onCycArcB, 0), M.m))) :=
    validHistory_fillRange (by rw [hf5.1, h4.2.2.2.1, hf3.1, h2.2.2.2.1, hf1.1, hs0_fr]; omega)
      (fits_zero w)
  have hmc6 := memoryCost_fillRange onCycArcB 0 M.m s5
  have hov6 : ∀ i : Fin γ.len, s6.mem (orbVertB + s0c + i.val) = (γ.verts i).val := fun i => by
    rw [hf6.2.2 _ (Or.inl (by have := i.isLt; omega)),
      hf5.2.2 _ (Or.inl (by have := i.isLt; omega))]; exact hov4 i
  have hoa6 : ∀ i : Fin γ.len, s6.mem (orbArcB + s0c + i.val) = (γ.arcs i).val := fun i => by
    rw [hf6.2.2 _ (Or.inl (by have := i.isLt; omega)),
      hf5.2.2 _ (Or.inl (by have := i.isLt; omega))]; exact hoa4 i
  have hci6 : ∀ v : Fin M.n, s6.mem (cycIdx1B + v.val) = 0 := fun v => by
    rw [hf6.2.2 _ (Or.inl (by have := v.isLt; omega))]; exact hf5.2.1 v.val v.isLt
  set s7 := (Memory.spec 0).clientState s6
    (markCycleProg ((((orbVertB, orbArcB), (cycIdx1B, onCycArcB)), r4.2.2), r4.1.2 - r4.2.2))
  have h7 := markCycle_spec M γ (w := w) (orbVertB := orbVertB) (orbArcB := orbArcB)
    (cycIdx1B := cycIdx1B) (onCycArcB := onCycArcB) (cycStart := s0c)
    (by omega) (by omega) (by omega) (by omega) (hfit.of_le (by omega))
    (by rw [hf6.1, hf5.1, h4.2.2.2.1, hf3.1, h2.2.2.2.1, hf1.1, hs0_fr]; omega)
    hov6 hoa6 hci6 (fun e => hf6.2.1 e.val e.isLt)
  rw [← hr4_st, ← hlen_eq] at h7
  have hwf7 : Memory.WellFormed w s7 :=
    wellFormed_clientState (wellFormed_clientState (wellFormed_clientState
      (wellFormed_clientState (wellFormed_clientState (wellFormed_clientState
        (wellFormed_clientState hwf0 hvh1) h2.2.1) hvh3) h4.2.1) hvh5) hvh6) h7.2.1
  have hfr7 : s7.frontier = base + 12 * M.n + 4 * M.m + 1 := by
    rw [h7.2.2.2.1, hf6.1, hf5.1, h4.2.2.2.1, hf3.1, h2.2.2.2.1, hf1.1, hs0_fr]
  have hs7_pres : ∀ a, a < base → (a < isFbB ∨ isFbB + M.m ≤ a) → s7.mem a = s.mem a :=
    fun a ha hnotfb => by
      rw [h7.2.2.2.2.2.2 a (Or.inl (by omega)), hf6.2.2 a (Or.inl (by omega)),
        hf5.2.2 a (Or.inl (by omega)), h4.2.2.2.2.2 a (Or.inl (by omega)),
        hf3.2.2 a (Or.inl (by omega)), h2.2.2.2.2.2 a (Or.inl (by omega)),
        hf1.2.2 a hnotfb, hs0_mem a ha]
  have hpairs7 : MultiPairsAt M pairB s7.mem := fun e => by
    rw [hs7_pres _ (by have := e.isLt; omega) (Or.inl (by have := e.isLt; omega)),
      hs7_pres _ (by have := e.isLt; omega) (Or.inl (by have := e.isLt; omega))]
    exact hpairs e
  have hov7 : ∀ i : Fin γ.len, s7.mem (orbVertB + s0c + i.val) = (γ.verts i).val := fun i => by
    rw [h7.2.2.2.2.2.2 _ (Or.inl (by have := i.isLt; omega))]; exact hov6 i
  have hoa7 : ∀ i : Fin γ.len, s7.mem (orbArcB + s0c + i.val) = (γ.arcs i).val := fun i => by
    rw [h7.2.2.2.2.2.2 _ (Or.inl (by have := i.isLt; omega))]; exact hoa6 i
  have hfb7_0 : ∀ e : Fin M.m, s7.mem (isFbB + e.val) = 0 := fun e => by
    have hlt : isFbB + e.val < base := by have := e.isLt; omega
    rw [h7.2.2.2.2.2.2 _ (Or.inl (by omega)), hf6.2.2 _ (Or.inl (by omega)),
      hf5.2.2 _ (Or.inl (by omega)), h4.2.2.2.2.2 _ (Or.inl (by omega)),
      hf3.2.2 _ (Or.inl (by omega)), h2.2.2.2.2.2 _ (Or.inl (by omega))]
    exact hf1.2.1 e.val e.isLt
  have hp2 := feedbackArcProg_phase2 M γ (w := w) (pairB := pairB) (isFbB := isFbB) (base := base)
    (s0c := s0c) hdp hfr hfit (by omega) hwf7 hfr7 hpairs7 hov7 hoa7 h7.2.2.2.2.1 h7.2.2.2.2.2.1
    hfb7_0
  set p2Prog : Memory.Prog Unit := do
    let _ ← fillRange ((inDegB, 0), M.n)
    let (_, offM') ← emitOffPairsProg (((pairB, onCycArcB), (offPairB, inDegB)), M.m)
    let _ ← buildCSRFromPairs (((offPairB, csrCntB), (offOffB, offEdgeB)), (M.n, offM'))
    let (_, qTail0') ← kahnInitProg ((inDegB, topoB), M.n)
    let (_, qTail') ← kahnProg (((offOffB, offEdgeB), (inDegB, topoB)), (M.n, qTail0'))
    if qTail' = M.n then
      feedbackArcTailBody offOffB offEdgeB topoB cycIdx1B maxI1B orbVertB orbArcB
        maxJ1B minJB isFbB r4.2.2 M.n (r4.1.2 - r4.2.2)
    else pure ()
  have hp2_rw : p2Prog = (do
      let _ ← fillRange ((inDegB, 0), M.n)
      let (_, offM') ← emitOffPairsProg (((pairB, onCycArcB), (offPairB, inDegB)), M.m)
      let _ ← buildCSRFromPairs (((offPairB, csrCntB), (offOffB, offEdgeB)), (M.n, offM'))
      let (_, qTail0') ← kahnInitProg ((inDegB, topoB), M.n)
      let (_, qTail') ← kahnProg (((offOffB, offEdgeB), (inDegB, topoB)), (M.n, qTail0'))
      if qTail' = M.n then
        feedbackArcTailBody offOffB offEdgeB topoB cycIdx1B maxI1B orbVertB orbArcB
          maxJ1B minJB isFbB s0c M.n γ.len
      else pure ()) := by dsimp only [p2Prog]; rw [hlen_eq, hr4_st]
  have hst_eq : (Memory.spec 0).clientState s (feedbackArcProg ((pairB, isFbB), (M.n, M.m))) =
      (Memory.spec 0).clientState s7 p2Prog := by
    unfold feedbackArcProg
    rw [clientState_bind, clientState_allocDirty]
    change (Memory.spec 0).clientState s0 _ = _
    rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_bind, clientState_bind]
    rfl
  refine ⟨h2.1, h4.1, by rw [hr4_end, hr4_st]; omega, h7.1,
    hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2.1,
    fun hqt => by
      have hq := hp2.2.2.2.2.1 hqt
      exact ⟨hq.1,
        (by rw [← hlen_eq] at hq; exact hq.2.1),
        (by rw [← hlen_eq, ← hr4_st] at hq; exact hq.2.2.1),
        (by rw [← hlen_eq, ← hr4_st] at hq; exact hq.2.2.2)⟩,
    ?_, ?_,
    by rw [hst_eq, hp2_rw, hp2.2.2.2.2.2.2.2.1, hfr7]; dsimp [feedbackArcScratchSize]; omega,
    fun e => by rw [hst_eq, hp2_rw]; exact hp2.2.2.2.2.2.2.2.2.1 e,
    fun e => by rw [hst_eq, hp2_rw]; exact hp2.2.2.2.2.2.2.2.2.2.1 e,
    fun a ha hnotfb => by
      rw [hst_eq, hp2_rw, hp2.2.2.2.2.2.2.2.2.2.2 a ha hnotfb]
      exact hs7_pres a ha hnotfb⟩
  · unfold feedbackArcProg
    refine validHistory_bind_step hvh0 ?_
    rw [clientResult_allocDirty, hs0_eq]
    refine validHistory_bind_step hvh1 (validHistory_bind_step h2.2.1
      (validHistory_bind_step hvh3 (validHistory_bind_step h4.2.1 (validHistory_bind_step hvh5
        (validHistory_bind_step hvh6 (validHistory_bind_step h7.2.1 ?_))))))
    change (Memory.spec w).ValidHistory s7 ((Memory.spec w).clientHistory s7 p2Prog)
    rw [hp2_rw]; exact hp2.2.2.2.2.2.1
  · unfold feedbackArcProg
    rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, hs0_eq]
    rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
      memoryCost_bind', memoryCost_bind', memoryCost_bind']
    have hm1 : memoryCost (fillRange ((isFbB, 0), M.m)) s0 ≤ M.m := hmc1
    have hm2 : memoryCost (buildNextArcProg ((pairB, nextArcB), M.m)) s1 ≤ 2 * M.m := h2.2.2.1
    have hm3 : memoryCost (fillRange ((visitPosB, M.n + 1), M.n)) s2 ≤ M.n := hmc3
    have hm4 : memoryCost p4 s3 ≤ 6 * M.n + 1 := h4.2.2.1
    have hm5 : memoryCost (fillRange ((cycIdx1B, 0), M.n)) s4 ≤ M.n := hmc5
    have hm6 : memoryCost (fillRange ((onCycArcB, 0), M.m)) s5 ≤ M.m := hmc6
    have hm7 : memoryCost (markCycleProg ((((orbVertB, orbArcB), (cycIdx1B, onCycArcB)),
        r4.2.2), r4.1.2 - r4.2.2)) s6 ≤ 4 * M.n := by
      have h7m := h7.2.2.1; exact le_trans h7m (by omega)
    have hmp2 : memoryCost p2Prog s7 ≤ 29 * M.n + 26 * M.m + 1 := by
      rw [hp2_rw]; exact hp2.2.2.2.2.2.2.1
    have hsum : ∀ a1 a2 a3 a4 a5 a6 a7 a8 : ℕ,
        a1 ≤ M.m → a2 ≤ 2 * M.m → a3 ≤ M.n → a4 ≤ 6 * M.n + 1 →
        a5 ≤ M.n → a6 ≤ M.m → a7 ≤ 4 * M.n → a8 ≤ 29 * M.n + 26 * M.m + 1 →
        1 + (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + a8))))))) ≤ 41 * M.n + 30 * M.m + 3 := by
      omega
    exact hsum _ _ _ _ _ _ _ _ hm1 hm2 hm3 hm4 hm5 hm6 hm7 hmp2

/-- Realization precondition for `feedbackArcProg`. -/
@[expose] def feedbackArcSafe (w : ℕ) (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let ((pairB, isFbB), (n, m)) := d
  0 < m ∧ pairB + 2 * m ≤ isFbB ∧ isFbB + m ≤ s.frontier ∧
  Memory.WellFormed w s ∧ Fits w (s.frontier + 12 * n + 5 * m + 4) ∧
  ∃ M : MultiDigraph, M.n = n ∧ M.m = m ∧
    (∀ u v : Fin M.n, Relation.ReflTransGen M.EdgeAll u v) ∧
    MultiPairsAt M pairB s.mem

/-- Zero-work `Basis.exact` realization certificate for `feedbackArcProg`. -/
theorem feedbackArcProg_realizes :
    Realizes .exact feedbackArcProg (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit)) feedbackArcSafe (fun _ _ => 0) := by
  unfold feedbackArcProg
  realize [fillRange_realizes, buildNextArcProg_realizes, walkOrbitProg_realizes,
    markCycleProg_realizes, emitOffPairsProg_realizes, buildCSRFromPairs_realizes,
    kahnInitProg_realizes, kahnProg_realizes, dpMaxI1Prog_realizes, dpMaxMinJProg_realizes,
    findLastBadJProg_realizes, sweepMarkFbProg_realizes]
  all_goals (
    rcases d with ⟨⟨pB, fbB⟩, ⟨n, m⟩⟩
    dsimp only [feedbackArcSafe] at h ⊢
    obtain ⟨hm, hdp, hfr, hwf, hfit, M, rfl, rfl, hsc, hpairs⟩ := h
    have hi := feedbackArcProg_internal M hm hsc hdp hwf hfr hfit hpairs
    first
    | exact hfit.of_le (by omega)
    | exact hi.1
    | exact hi.2.1
    | exact hi.2.2.1
    | exact hi.2.2.2.1
    | exact hi.2.2.2.2.1
    | exact hi.2.2.2.2.2.1.1
    | exact hi.2.2.2.2.2.1.2.1
    | exact hi.2.2.2.2.2.1.2.2.2.2.1
    | exact hi.2.2.2.2.2.1.2.2.2.2.2
    | exact hi.2.2.2.2.2.2.1
    | exact hi.2.2.2.2.2.2.2.1
    | (dsimp only at hc; exact (hi.2.2.2.2.2.2.2.2.1 hc).1)
    | (dsimp only at hc; exact (hi.2.2.2.2.2.2.2.2.1 hc).2.1)
    | (dsimp only at hc; exact (hi.2.2.2.2.2.2.2.2.1 hc).2.2.1)
    | (dsimp only at hc; exact (hi.2.2.2.2.2.2.2.2.1 hc).2.2.2))

/-- Public correctness, linear-time cost, allocation, and frame specification for
`feedbackArcProg`. -/
theorem feedbackArcProg_spec (M : MultiDigraph) (hm : 0 < M.m)
    (hsc : ∀ u v : Fin M.n, Relation.ReflTransGen M.EdgeAll u v)
    {w pairB isFbB : ℕ} (hdp : pairB + 2 * M.m ≤ isFbB)
    {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hfr : isFbB + M.m ≤ s.frontier)
    (hfit : Fits w (s.frontier + 12 * M.n + 5 * M.m + 4))
    (hpairs : MultiPairsAt M pairB s.mem) :
    let prog := feedbackArcProg ((pairB, isFbB), (M.n, M.m))
    let t := (Memory.spec 0).clientState s prog
    feedbackArcSafe w ((pairB, isFbB), (M.n, M.m)) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 41 * M.n + 30 * M.m + 3 ∧
    t.frontier = s.frontier + feedbackArcScratchSize M.n M.m ∧
    (∀ e : Fin M.m, t.mem (isFbB + e.val) = 1 ↔ IsFeedbackArc M e) ∧
    (∀ e : Fin M.m, t.mem (isFbB + e.val) ≤ 1) ∧
    (∀ a, a < s.frontier → (a < isFbB ∨ isFbB + M.m ≤ a) → t.mem a = s.mem a) := by
  have hi := feedbackArcProg_internal M hm hsc hdp hwf hfr hfit hpairs
  exact ⟨⟨hm, hdp, hfr, hwf, hfit, M, rfl, rfl, hsc, hpairs⟩,
    hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2.1,
    hi.2.2.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end Papers.arxiv_2605_13074
