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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.IsolatedSCCLoop
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Engine 3c Word-RAM Composed Phases (Phases 3–5): Quotient DFS, Buckets & Cactus Solver

Composes the modular Phase 3–5 stages of `isolatedSCCWitnessProg` (`lem:linear-superbubbles`,
`main.tex:704-707`):

* `Papers.«arxiv-2605.13074».isolatedQuotDFSProg`: extracts `Q_dir` and `edgeMapB`, builds its
  undirected incidence structure, and computes a certified `DFSTree` on `Q_dir`.
* `Papers.«arxiv-2605.13074».isolatedBuildBucketsProg`: labels all cactus cycles (`cycIdB`), builds
  all four per-3-ECC CSR buckets (`v*`, `int*`, `qOut*`, `qIn*`), and assigns local vertex IDs
  (`locIdB`).
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Phase 3a: Extract quotient digraph, build undirected incidence, run undirected DFS -/

/-- Extract `Q_dir` (`qPairB`, `edgeMapB`), build its undirected incidence lists, and run
`undirDfsProg`, returning `((qPairB, edgeMapB), (dfsBase, qM))`. -/
def isolatedQuotDFSProg : ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ))
  | ((hPairB, compOfB), (hM, numC)) => do
    let base ← Memory.allocDirty
      (numC + numC + numC + hM + hM + hM + hM + hM + hM + hM + 1)
    let qPairB := base
    let edgeMapB := qPairB + hM + hM
    let qDegB := edgeMapB + hM
    let qOffB := qDegB + numC
    let qCurB := qOffB + numC + 1
    let qIncNbrB := qCurB + numC
    let qIncEidB := qIncNbrB + hM + hM
    let (_, qM) ← emitQuotPairsProg (((hPairB, compOfB), (qPairB, edgeMapB)), hM)
    buildUndirIncProg ((((qPairB, qDegB), (qCurB, qOffB)), (qIncNbrB, qIncEidB)), (numC, qM))
    let dfsBase ← undirDfsProg ((qOffB, qIncNbrB, qIncEidB), (numC, qM))
    pure ((qPairB, edgeMapB), (dfsBase, qM))

private theorem reachWithout_empty_of_twoEdgeConn {U : MultiGraph} (hm : 0 < U.m)
    (h2 : U.IsTwoEdgeConnected) (u v : Fin U.n) : U.ReachWithout ∅ u v := by
  have h := h2 ⟨0, hm⟩ u v
  induction h with
  | refl => exact .refl
  | tail _ hab ih =>
    obtain ⟨e, _, hj⟩ := hab
    exact ih.tail ⟨e, by simp, hj⟩

/-- Realization precondition for `isolatedQuotDFSProg`. -/
@[expose] def isolatedQuotDFSSafe (w : ℕ) (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let ((hPairB, compOfB), (hM, numC)) := d
  ∃ (H_dir : MultiDigraph) (hnl : ∀ e, H_dir.src e ≠ H_dir.dst e)
    (comp : Fin H_dir.n → Fin numC),
    H_dir.m = hM ∧ H_dir.IsStronglyConnected ∧ 2 ≤ numC ∧ numC ≤ H_dir.m ∧
    (∀ x y : Fin H_dir.n, comp x = comp y ↔ (H_dir.toMultiGraph hnl).ThreeEdgeConn x y) ∧
    Function.Surjective comp ∧
    hPairB + 2 * H_dir.m ≤ s.frontier ∧ compOfB + H_dir.n ≤ s.frontier ∧
    Memory.WellFormed w s ∧ Fits w (s.frontier + 10 * numC + 8 * hM + 6) ∧
    MultiPairsAt H_dir hPairB s.mem ∧
    (∀ x : Fin H_dir.n, s.mem (compOfB + x.val) = (comp x).val)

private theorem isolatedQuotDFS_internal (H_dir : MultiDigraph)
    (hnl : ∀ e, H_dir.src e ≠ H_dir.dst e) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (hscH : H_dir.IsStronglyConnected)
    (h2num : 2 ≤ numC) (hle_m : numC ≤ H_dir.m)
    (heq : ∀ x y : Fin H_dir.n, comp x = comp y ↔ (H_dir.toMultiGraph hnl).ThreeEdgeConn x y)
    (hsurj : Function.Surjective comp)
    {w hPairB compOfB : ℕ} {s : Memory.State}
    (hfr_p : hPairB + 2 * H_dir.m ≤ s.frontier) (hfr_c : compOfB + H_dir.n ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hfit : Fits w (s.frontier + 10 * numC + 8 * H_dir.m + 6))
    (hpairs : MultiPairsAt H_dir hPairB s.mem)
    (hcomp : ∀ x : Fin H_dir.n, s.mem (compOfB + x.val) = (comp x).val) :
    let hM := H_dir.m
    let base := s.frontier
    let allocSz := numC + numC + numC + hM + hM + hM + hM + hM + hM + hM + 1
    let qPairB := base
    let edgeMapB := qPairB + hM + hM
    let qDegB := edgeMapB + hM
    let qOffB := qDegB + numC
    let qCurB := qOffB + numC + 1
    let qIncNbrB := qCurB + numC
    let qIncEidB := qIncNbrB + hM + hM
    let s0 : Memory.State := { mem := s.mem, frontier := s.frontier + allocSz }
    let p1 := emitQuotPairsProg (((hPairB, compOfB), (qPairB, edgeMapB)), hM)
    let qM := ((Memory.spec 0).clientResult s0 p1).2
    let s1 := (Memory.spec 0).clientState s0 p1
    let s2 := (Memory.spec 0).clientState s1
      (buildUndirIncProg ((((qPairB, qDegB), (qCurB, qOffB)), (qIncNbrB, qIncEidB)), (numC, qM)))
    let prog := isolatedQuotDFSProg ((hPairB, compOfB), (hM, numC))
    let res := (Memory.spec 0).clientResult s prog
    let t := (Memory.spec 0).clientState s prog
    let Q_dir := quotDigraphOf H_dir comp
    let hQ := isQuotientGraph_quotDigraphOf (hnl := hnl) comp heq hsurj
    iterationSafe emitQuotPairsStep emitQuotPairsSafe w
      ((hPairB, compOfB), (qPairB, edgeMapB)) hM (0, 0) s0 ∧
    buildUndirIncSafe w
      ((((qPairB, qDegB), (qCurB, qOffB)), (qIncNbrB, qIncEidB)), (numC, qM)) s1 ∧
    undirDfsProgSafe w ((qOffB, qIncNbrB, qIncEidB), (numC, qM)) s2 ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 21 * numC + 54 * H_dir.m + 9 ∧
    res = ((base, base + 2 * H_dir.m), (base + 3 * numC + 7 * H_dir.m + 1, Q_dir.m)) ∧
    t.frontier = base + 10 * numC + 7 * H_dir.m + Q_dir.m + 1 ∧
    MultiPairsAt Q_dir base t.mem ∧
    (∀ q : Fin Q_dir.m, t.mem (base + 2 * H_dir.m + q.val) = (quotEdgeMapOf H_dir comp q).val) ∧
    (∃ T : DFSTree (Q_dir.toMultiGraph hQ.no_loop),
      let dfsBase := base + 3 * numC + 7 * H_dir.m + 1
      T.root = ⟨0, by simp only [Q_dir, quotDigraphOf_n]; omega⟩ ∧
      (∀ v : Fin Q_dir.n, t.mem (dfsBase + 2 * numC + v.val) = T.tin v) ∧
      (∀ v : Fin Q_dir.n, t.mem (dfsBase + 4 * numC + v.val) = (T.parent v).val) ∧
      (∀ v : Fin Q_dir.n, v ≠ T.root → t.mem (dfsBase + 5 * numC + v.val) = (T.parentEdge v).val) ∧
      (∀ e : Fin Q_dir.m,
        (t.mem (dfsBase + 7 * numC + e.val) = 1 ↔ T.IsTreeEdge e) ∧
        t.mem (dfsBase + 7 * numC + e.val) ≤ 1)) ∧
    (∀ a < base, t.mem a = s.mem a) := by
  let hM := H_dir.m
  let base := s.frontier
  have hhM : hM = H_dir.m := rfl
  have hbase : base = s.frontier := rfl
  let allocSz := numC + numC + numC + hM + hM + hM + hM + hM + hM + hM + 1
  have halloc : allocSz = 3 * numC + 7 * hM + 1 := by dsimp [allocSz]; omega
  let qPairB := base
  let edgeMapB := qPairB + hM + hM
  let qDegB := edgeMapB + hM
  let qOffB := qDegB + numC
  let qCurB := qOffB + numC + 1
  let qIncNbrB := qCurB + numC
  let qIncEidB := qIncNbrB + hM + hM
  let Q_dir := quotDigraphOf H_dir comp
  let hQ := isQuotientGraph_quotDigraphOf (hnl := hnl) comp heq hsurj
  have hQ_n : Q_dir.n = numC := rfl
  have hQ_m_def : Q_dir.m = (quotDigraphOf H_dir comp).m := rfl
  have hQn : (Q_dir.toMultiGraph hQ.no_loop).n = numC := rfl
  have hQm : (Q_dir.toMultiGraph hQ.no_loop).m = Q_dir.m := rfl
  have hscQ : Q_dir.IsStronglyConnected := hQ.stronglyConnected hscH
  have h2Q : (Q_dir.toMultiGraph hQ.no_loop).IsTwoEdgeConnected :=
    isTwoEdgeConnected_toMultiGraph hQ.no_loop hscQ
  have hqM_le : Q_dir.m ≤ H_dir.m := quotEdgesOf_length_le H_dir comp
  have hqM_pos : 0 < Q_dir.m := by
    have := n_le_m_of_stronglyConnected h2num hscQ; omega
  have hhv0 : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (Memory.allocDirty allocSz)) :=
    validHistory_allocDirty (hfit.of_le (by omega))
  set s0 : Memory.State := { mem := s.mem, frontier := s.frontier + allocSz }
  have hs0_eq : (Memory.spec 0).clientState s (Memory.allocDirty allocSz) = s0 :=
    clientState_allocDirty 0 s _
  have hwf0 : Memory.WellFormed w s0 := hs0_eq ▸ wellFormed_clientState hwf hhv0
  have hs0_fr : s0.frontier = base + 3 * numC + 7 * hM + 1 := by dsimp only [s0, base]; omega
  -- Step 1: emitQuotPairsProg
  have h1 := emitQuotPairs_spec H_dir comp (w := w) (hPairB := hPairB) (compOfB := compOfB)
    (qPairB := qPairB) (edgeMapB := edgeMapB) (by omega) (by omega) (by omega)
    (hfit.of_le (by omega)) (s := s0) (by rw [hs0_fr]; omega) hpairs hcomp
  set p1 := emitQuotPairsProg (((hPairB, compOfB), (qPairB, edgeMapB)), hM)
  set qM := ((Memory.spec 0).clientResult s0 p1).2
  set s1 := (Memory.spec 0).clientState s0 p1
  have hqM_eq : qM = Q_dir.m := congrArg Prod.snd h1.2.2.2.1
  have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf0 h1.2.1
  have hs1_fr : s1.frontier = base + 3 * numC + 7 * hM + 1 := by rw [h1.2.2.2.2.1, hs0_fr]
  have hup1 : UndirPairsAt (Q_dir.toMultiGraph hQ.no_loop) qPairB s1.mem := h1.2.2.2.2.2.1
  -- Step 2: buildUndirIncProg
  have h2 := buildUndirIncProg_spec (Q_dir.toMultiGraph hQ.no_loop) (w := w)
    (pairB := qPairB) (degB := qDegB) (curB := qCurB) (incOffB := qOffB)
    (incNbrB := qIncNbrB) (incEidB := qIncEidB)
    (by omega) (by omega) (by omega) (by omega) (by omega) hwf1
    (by rw [hs1_fr]; omega) (hfit.of_le (by omega)) hup1
  set p2 := buildUndirIncProg
    ((((qPairB, qDegB), (qCurB, qOffB)), (qIncNbrB, qIncEidB)), (numC, qM))
  set s2 := (Memory.spec 0).clientState s1 p2
  have hp2_rw : p2 = buildUndirIncProg
      ((((qPairB, qDegB), (qCurB, qOffB)), (qIncNbrB, qIncEidB)),
        ((Q_dir.toMultiGraph hQ.no_loop).n, (Q_dir.toMultiGraph hQ.no_loop).m)) := by
    dsimp only [p2]; rw [hqM_eq]; rfl
  have hs2_fr : s2.frontier = base + 3 * numC + 7 * hM + 1 := by
    dsimp only [s2]; rw [hp2_rw, h2.2.2.2.1, hs1_fr]
  have hinc2 : UndirIncAt (Q_dir.toMultiGraph hQ.no_loop) qOffB qIncNbrB qIncEidB s2.mem := by
    dsimp only [s2]; rw [hp2_rw]; exact h2.2.2.2.2.1
  -- Step 3: undirDfsProg
  have hconnQ : ∀ u v : Fin Q_dir.n, (Q_dir.toMultiGraph hQ.no_loop).ReachWithout ∅ u v :=
    reachWithout_empty_of_twoEdgeConn hqM_pos h2Q
  have h3 := undirDfsProg_spec (Q_dir.toMultiGraph hQ.no_loop) (by omega)
    hqM_pos hconnQ (w := w) (incOffB := qOffB) (incNbrB := qIncNbrB) (incEidB := qIncEidB)
    (by rw [hs2_fr]; omega) (by rw [hs2_fr]; omega) (by rw [hs2_fr]; omega)
    (hfit.of_le (by rw [hs2_fr]; omega)) hinc2
  set p3 := undirDfsProg ((qOffB, qIncNbrB, qIncEidB), (numC, qM))
  have hp3_rw : p3 = undirDfsProg ((qOffB, qIncNbrB, qIncEidB),
      ((Q_dir.toMultiGraph hQ.no_loop).n, (Q_dir.toMultiGraph hQ.no_loop).m)) := by
    dsimp only [p3]; rw [hqM_eq]; rfl
  have hst_all : (Memory.spec 0).clientState s (isolatedQuotDFSProg ((hPairB, compOfB), (hM, numC)))
      = (Memory.spec 0).clientState s2 p3 := by
    unfold isolatedQuotDFSProg
    rw [clientState_bind, clientResult_allocDirty, hs0_eq, clientState_bind, clientState_bind,
      clientState_bind, clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s
      (isolatedQuotDFSProg ((hPairB, compOfB), (hM, numC))) =
      ((base, base + 2 * H_dir.m), (base + 3 * numC + 7 * H_dir.m + 1, Q_dir.m)) := by
    unfold isolatedQuotDFSProg
    rw [clientResult_bind, clientResult_allocDirty, hs0_eq, clientResult_bind, clientResult_bind,
      clientResult_bind, clientResult_pure]
    change ((qPairB, edgeMapB), ((Memory.spec 0).clientResult s2 p3, qM)) = _
    rw [hp3_rw, h3.2.2.2.1, hs2_fr, hqM_eq]
    exact Prod.ext (Prod.ext rfl (by dsimp [qPairB, edgeMapB]; omega)) rfl
  have hpres_s2 : ∀ a, a < qDegB → s2.mem a = s1.mem a := fun a ha => by
    dsimp only [s2]; rw [hp2_rw]; exact h2.2.2.2.2.2.2 a (Or.inl ha)
  have hpres_s3 : ∀ a, a < base + 3 * numC + 7 * hM + 1 →
      ((Memory.spec 0).clientState s2 p3).mem a = s2.mem a := fun a ha => by
    rw [hp3_rw]; exact h3.2.2.2.2.2.2 a (by rw [hs2_fr]; exact ha)
  obtain ⟨T, hT_root, hT_tin, _, hT_par, hT_pe, _, hT_it⟩ := h3.2.2.2.2.2.1
  have hqDeg_eq : qDegB = base + 3 * hM := by dsimp [qDegB, edgeMapB, qPairB]; omega
  refine ⟨h1.1,
    by change buildUndirIncSafe w
        ((((qPairB, qDegB), (qCurB, qOffB)), (qIncNbrB, qIncEidB)),
          ((Q_dir.toMultiGraph hQ.no_loop).n, qM)) s1
       rw [hqM_eq]; exact h2.1,
    by change undirDfsProgSafe w
        ((qOffB, qIncNbrB, qIncEidB), ((Q_dir.toMultiGraph hQ.no_loop).n, qM)) s2
       rw [hqM_eq]; exact h3.1,
    ?_, ?_, hres_all, by rw [hst_all, hp3_rw, h3.2.2.2.2.1, hs2_fr]; omega,
    fun q => by
      have hq := q.isLt
      rw [hst_all, hpres_s3 _ (by omega), hpres_s3 _ (by omega),
        hpres_s2 _ (by omega), hpres_s2 _ (by omega)]
      exact h1.2.2.2.2.2.1 q,
    fun q => by
      have hq := q.isLt
      have ha : base + 2 * H_dir.m + q.val = edgeMapB + q.val := by dsimp [edgeMapB, qPairB]; omega
      rw [hst_all, ha, hpres_s3 _ (by dsimp [edgeMapB, qPairB]; omega),
        hpres_s2 _ (by dsimp [edgeMapB, qPairB]; omega)]
      exact h1.2.2.2.2.2.2.1 q,
    ⟨T, hT_root,
      fun v => by rw [hst_all, hp3_rw]; simpa only [hs2_fr, hQ_n] using hT_tin v,
      fun v => by rw [hst_all, hp3_rw]; simpa only [hs2_fr, hQ_n] using hT_par v,
      fun v hv => by rw [hst_all, hp3_rw]; simpa only [hs2_fr, hQ_n] using hT_pe v hv,
      fun e => by rw [hst_all, hp3_rw]; simpa only [hs2_fr, hQ_n] using hT_it e⟩,
    fun a ha => by
      rw [hst_all, hpres_s3 a (by omega), hpres_s2 a (by omega),
        h1.2.2.2.2.2.2.2 a (Or.inl ha)]⟩
  · unfold isolatedQuotDFSProg
    refine validHistory_bind_step hhv0 ?_
    rw [clientResult_allocDirty, hs0_eq]
    refine validHistory_bind_step h1.2.1 ?_
    refine validHistory_bind_step ?_ ?_
    · change (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1 p2)
      rw [hp2_rw]; exact h2.2.1
    · refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
      change (Memory.spec w).ValidHistory s2 ((Memory.spec w).clientHistory s2 p3)
      rw [hp3_rw]; exact h3.2.1
  · unfold isolatedQuotDFSProg
    rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, hs0_eq,
      memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_pure]
    have mc1 : memoryCost p1 s0 ≤ 7 * H_dir.m := h1.2.2.1
    have mc2 : memoryCost p2 s1 ≤ 5 * numC + 16 * Q_dir.m + 1 := by rw [hp2_rw]; exact h2.2.2.1
    have mc3 : memoryCost p3 s2 ≤ 16 * numC + 31 * Q_dir.m + 7 := by rw [hp3_rw]; exact h3.2.2.1
    have hsum : ∀ a1 a2 a3 : ℕ, a1 ≤ 7 * H_dir.m → a2 ≤ 5 * numC + 16 * Q_dir.m + 1 →
        a3 ≤ 16 * numC + 31 * Q_dir.m + 7 →
        1 + (a1 + (a2 + (a3 + 0))) ≤ 21 * numC + 54 * H_dir.m + 9 := by omega
    exact hsum _ _ _ mc1 mc2 mc3

theorem isolatedQuotDFSProg_realizes :
    Realizes .exact isolatedQuotDFSProg (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ))) isolatedQuotDFSSafe (fun _ _ => 0) := by
  unfold isolatedQuotDFSProg
  realize [emitQuotPairsProg_realizes, buildUndirIncProg_realizes, undirDfsProg_realizes]
  all_goals (
    rcases d with ⟨⟨hB, cB⟩, ⟨hM, numC⟩⟩
    dsimp only [isolatedQuotDFSSafe] at h ⊢
    obtain ⟨H_dir, hnl, comp, rfl, hscH, h2n, hlem, heq, hsurj, hfp, hfc, hwf, hfit, hp, hc⟩ := h
    have hi :=
      isolatedQuotDFS_internal H_dir hnl comp hscH h2n hlem heq hsurj hfp hfc hwf hfit hp hc
    first | exact hfit.of_le (by omega) | exact hi.1 | exact hi.2.1 | exact hi.2.2.1)

theorem isolatedQuotDFSProg_spec (H_dir : MultiDigraph)
    (hnl : ∀ e, H_dir.src e ≠ H_dir.dst e) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (hscH : H_dir.IsStronglyConnected)
    (h2num : 2 ≤ numC) (hle_m : numC ≤ H_dir.m)
    (heq : ∀ x y : Fin H_dir.n, comp x = comp y ↔ (H_dir.toMultiGraph hnl).ThreeEdgeConn x y)
    (hsurj : Function.Surjective comp)
    {w hPairB compOfB : ℕ} {s : Memory.State}
    (hfr_p : hPairB + 2 * H_dir.m ≤ s.frontier) (hfr_c : compOfB + H_dir.n ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hfit : Fits w (s.frontier + 10 * numC + 8 * H_dir.m + 6))
    (hpairs : MultiPairsAt H_dir hPairB s.mem)
    (hcomp : ∀ x : Fin H_dir.n, s.mem (compOfB + x.val) = (comp x).val) :
    let base := s.frontier
    let prog := isolatedQuotDFSProg ((hPairB, compOfB), (H_dir.m, numC))
    let res := (Memory.spec 0).clientResult s prog
    let t := (Memory.spec 0).clientState s prog
    let Q_dir := quotDigraphOf H_dir comp
    let hQ := isQuotientGraph_quotDigraphOf (hnl := hnl) comp heq hsurj
    isolatedQuotDFSSafe w ((hPairB, compOfB), (H_dir.m, numC)) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 21 * numC + 54 * H_dir.m + 9 ∧
    res = ((base, base + 2 * H_dir.m), (base + 3 * numC + 7 * H_dir.m + 1, Q_dir.m)) ∧
    t.frontier = base + 10 * numC + 7 * H_dir.m + Q_dir.m + 1 ∧
    MultiPairsAt Q_dir base t.mem ∧
    (∀ q : Fin Q_dir.m, t.mem (base + 2 * H_dir.m + q.val) = (quotEdgeMapOf H_dir comp q).val) ∧
    (∃ T : DFSTree (Q_dir.toMultiGraph hQ.no_loop),
      let dfsBase := base + 3 * numC + 7 * H_dir.m + 1
      T.root = ⟨0, by simp only [Q_dir, quotDigraphOf_n]; omega⟩ ∧
      (∀ v : Fin Q_dir.n, t.mem (dfsBase + 2 * numC + v.val) = T.tin v) ∧
      (∀ v : Fin Q_dir.n, t.mem (dfsBase + 4 * numC + v.val) = (T.parent v).val) ∧
      (∀ v : Fin Q_dir.n, v ≠ T.root → t.mem (dfsBase + 5 * numC + v.val) = (T.parentEdge v).val) ∧
      (∀ e : Fin Q_dir.m,
        (t.mem (dfsBase + 7 * numC + e.val) = 1 ↔ T.IsTreeEdge e) ∧
        t.mem (dfsBase + 7 * numC + e.val) ≤ 1)) ∧
    (∀ a < base, t.mem a = s.mem a) := by
  have hi := isolatedQuotDFS_internal H_dir hnl comp hscH h2num hle_m heq hsurj hfr_p hfr_c hwf
    hfit hpairs hcomp
  exact ⟨⟨H_dir, hnl, comp, rfl, hscH, h2num, hle_m, heq, hsurj, hfr_p, hfr_c, hwf, hfit,
      hpairs, hcomp⟩,
    hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
    hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2⟩

/-! ### Phase 3b–4a: Label cactus cycles and build all four 3-ECC CSR buckets + `locIdB` -/

/-- Exact contiguous block size allocated by `isolatedBuildBucketsProg` (including the trailing
working arrays `tmpInB`, `locPairB`, `scCycB`, `locFbB`, `ptrB` used by Phase 4b–5). -/
@[expose] def isolatedBucketsSpace (hN hM numC qM : ℕ) : ℕ :=
  6 * hN + 12 * hM + 12 * qM + numC + 4

theorem isolatedBucketsSpace_eq (hN hM numC qM : ℕ) :
    isolatedBucketsSpace hN hM numC qM = 6 * hN + 12 * hM + 12 * qM + numC + 4 := rfl

/-- Label all cactus cycles (`cycIdB`), build vertex/internal/out-quotient/in-quotient CSR buckets,
and assign `locIdB`, returning `base2` (the start of the allocated block). -/
def isolatedBuildBucketsProg :
    ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) → Memory.Prog ℕ
  | (((hPairB, compOfB), (qPairB, dfsBase)), ((hN, hM), (numC, (qM, _unused)))) => do
    let base2 ← Memory.allocDirty
      (hN + hN + hN + hN + hN + hN +
       hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM +
       qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + numC + 4)
    let qTinB := dfsBase + numC + numC
    let qParB := qTinB + numC + numC
    let qParEdgeB := qParB + numC
    let qIsTreeB := qParEdgeB + numC + numC
    let cycIdB := base2
    let vBuckPairB := cycIdB + qM
    let vBuckCurB := vBuckPairB + hN + hN
    let vOffB := vBuckCurB + hN
    let vElemB := vOffB + hN + 1
    let locIdB := vElemB + hN
    let intBuckPairB := locIdB + hN
    let intBuckCurB := intBuckPairB + hM + hM
    let intOffB := intBuckCurB + hM
    let intElemB := intOffB + hM + 1
    let qOutBuckPairB := intElemB + hM
    let qOutBuckCurB := qOutBuckPairB + qM + qM
    let qOutOffB := qOutBuckCurB + hM
    let qOutElemB := qOutOffB + hM + 1
    let qInBuckPairB := qOutElemB + qM
    let qInBuckCurB := qInBuckPairB + qM + qM
    let qInOffB := qInBuckCurB + hM
    let qInElemB := qInOffB + hM + 1
    let _ ← labelCactusCycProg
      ((((qPairB, qTinB), (qParB, qParEdgeB)), ((qIsTreeB, cycIdB), numC)), qM)
    let _ ← emitVertBucketProg ((compOfB, vBuckPairB), hN)
    buildCSRFromPairs (((vBuckPairB, vBuckCurB), (vOffB, vElemB)), (hN, hN))
    let _ ← assignLocIdProg (((vOffB, vElemB), locIdB), numC)
    let (_, intM) ← emitIntBucketProg (((hPairB, compOfB), intBuckPairB), hM)
    buildCSRFromPairs (((intBuckPairB, intBuckCurB), (intOffB, intElemB)), (hM, intM))
    let _ ← emitQuotEpBucketProg (((qPairB, qOutBuckPairB), 0), qM)
    buildCSRFromPairs (((qOutBuckPairB, qOutBuckCurB), (qOutOffB, qOutElemB)), (hM, qM))
    let _ ← emitQuotEpBucketProg (((qPairB, qInBuckPairB), 1), qM)
    buildCSRFromPairs (((qInBuckPairB, qInBuckCurB), (qInOffB, qInElemB)), (hM, qM))
    pure base2

/-- Realization precondition for `isolatedBuildBucketsProg`. -/
@[expose] def isolatedBuildBucketsSafe (w : ℕ)
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))) (s : Memory.State) : Prop :=
  let (((hPairB, compOfB), (qPairB, dfsBase)), ((hN, hM), (numC, (qM, _)))) := d
  ∃ (H_dir : MultiDigraph) (hnl : ∀ e, H_dir.src e ≠ H_dir.dst e)
    (comp : Fin H_dir.n → Fin numC)
    (heq : ∀ x y : Fin H_dir.n, comp x = comp y ↔ (H_dir.toMultiGraph hnl).ThreeEdgeConn x y)
    (hsurj : Function.Surjective comp)
    (T : DFSTree ((quotDigraphOf H_dir comp).toMultiGraph
      (isQuotientGraph_quotDigraphOf (hnl := hnl) comp heq hsurj).no_loop)),
    H_dir.n = hN ∧ H_dir.m = hM ∧ (quotDigraphOf H_dir comp).m = qM ∧
    H_dir.IsStronglyConnected ∧ 2 ≤ numC ∧ numC ≤ hN ∧ numC ≤ hM ∧ qM ≤ hM ∧
    hPairB + 2 * hM ≤ s.frontier ∧ compOfB + hN ≤ s.frontier ∧
    qPairB + 2 * qM ≤ s.frontier ∧ dfsBase + 7 * numC + qM ≤ s.frontier ∧
    Memory.WellFormed w s ∧ Fits w (s.frontier + isolatedBucketsSpace hN hM numC qM + 6) ∧
    MultiPairsAt H_dir hPairB s.mem ∧
    (∀ x : Fin H_dir.n, s.mem (compOfB + x.val) = (comp x).val) ∧
    MultiPairsAt (quotDigraphOf H_dir comp) qPairB s.mem ∧
    (∀ v : Fin (quotDigraphOf H_dir comp).n, s.mem (dfsBase + 2 * numC + v.val) = T.tin v) ∧
    (∀ v : Fin (quotDigraphOf H_dir comp).n,
      s.mem (dfsBase + 4 * numC + v.val) = (T.parent v).val) ∧
    (∀ v : Fin (quotDigraphOf H_dir comp).n, v ≠ T.root →
      s.mem (dfsBase + 5 * numC + v.val) = (T.parentEdge v).val) ∧
    (∀ e : Fin (quotDigraphOf H_dir comp).m,
      (s.mem (dfsBase + 7 * numC + e.val) = 1 ↔ T.IsTreeEdge e) ∧
      s.mem (dfsBase + 7 * numC + e.val) ≤ 1)

/-- Flat bundle of intermediate safety obligations and final postconditions for
`isolatedBuildBucketsProg` (avoids deep tuple projection chains and speeds up `realize`). -/
private structure BuildBucketsResult (H_dir : MultiDigraph)
    (hnl : ∀ e, H_dir.src e ≠ H_dir.dst e) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (hscH : H_dir.IsStronglyConnected)
    (hle_n : numC ≤ H_dir.n) (hle_m : numC ≤ H_dir.m)
    (heq : ∀ x y : Fin H_dir.n, comp x = comp y ↔ (H_dir.toMultiGraph hnl).ThreeEdgeConn x y)
    (hsurj : Function.Surjective comp)
    (T : DFSTree ((quotDigraphOf H_dir comp).toMultiGraph
      (isQuotientGraph_quotDigraphOf (hnl := hnl) comp heq hsurj).no_loop))
    (w hPairB compOfB qPairB dfsBase unused : ℕ) (s : Memory.State) : Prop where
  h1_safe :
    let hN := H_dir.n; let hM := H_dir.m; let qM := (quotDigraphOf H_dir comp).m
    let base2 := s.frontier
    let allocSz := hN + hN + hN + hN + hN + hN +
      hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM +
      qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + numC + 4
    let qTinB := dfsBase + numC + numC
    let qParB := qTinB + numC + numC
    let qParEdgeB := qParB + numC
    let qIsTreeB := qParEdgeB + numC + numC
    let s0 : Memory.State := { mem := s.mem, frontier := s.frontier + allocSz }
    iterationSafe labelCactusStep labelCactusSafe w
      (((qPairB, qTinB), (qParB, qParEdgeB)), ((qIsTreeB, base2), numC)) qM 0 s0
  h2_safe :
    let hN := H_dir.n; let hM := H_dir.m; let qM := (quotDigraphOf H_dir comp).m
    let base2 := s.frontier
    let allocSz := hN + hN + hN + hN + hN + hN +
      hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM +
      qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + numC + 4
    let qTinB := dfsBase + numC + numC
    let qParB := qTinB + numC + numC
    let qParEdgeB := qParB + numC
    let qIsTreeB := qParEdgeB + numC + numC
    let s0 : Memory.State := { mem := s.mem, frontier := s.frontier + allocSz }
    let s1 := (Memory.spec 0).clientState s0
      (labelCactusCycProg ((((qPairB, qTinB), (qParB, qParEdgeB)), ((qIsTreeB, base2), numC)), qM))
    iterationSafe emitVertBucketStep emitVertBucketSafe w (compOfB, base2 + qM) hN 0 s1
  h3_safe :
    let hN := H_dir.n; let hM := H_dir.m; let qM := (quotDigraphOf H_dir comp).m
    let base2 := s.frontier
    let allocSz := hN + hN + hN + hN + hN + hN +
      hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM +
      qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + numC + 4
    let qTinB := dfsBase + numC + numC
    let qParB := qTinB + numC + numC
    let qParEdgeB := qParB + numC
    let qIsTreeB := qParEdgeB + numC + numC
    let vBuckPairB := base2 + qM
    let vBuckCurB := vBuckPairB + hN + hN
    let vOffB := vBuckCurB + hN
    let vElemB := vOffB + hN + 1
    let s0 : Memory.State := { mem := s.mem, frontier := s.frontier + allocSz }
    let s1 := (Memory.spec 0).clientState s0
      (labelCactusCycProg ((((qPairB, qTinB), (qParB, qParEdgeB)), ((qIsTreeB, base2), numC)), qM))
    let s2 := (Memory.spec 0).clientState s1 (emitVertBucketProg ((compOfB, vBuckPairB), hN))
    BuildCSRLayout vBuckPairB vBuckCurB vOffB vElemB hN hN ∧
      Fits w (vBuckPairB + 2 * hN + 1) ∧ Fits w (vBuckCurB + hN) ∧
      Fits w (vOffB + hN + 1) ∧ Fits w (vElemB + hN) ∧
      ∃ edges : List (Fin hN × Fin hN), edges.length = hN ∧ PairsAt edges vBuckPairB s2.mem
  h4_safe :
    let hN := H_dir.n; let hM := H_dir.m; let qM := (quotDigraphOf H_dir comp).m
    let base2 := s.frontier
    let allocSz := hN + hN + hN + hN + hN + hN +
      hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM +
      qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + numC + 4
    let qTinB := dfsBase + numC + numC
    let qParB := qTinB + numC + numC
    let qParEdgeB := qParB + numC
    let qIsTreeB := qParEdgeB + numC + numC
    let vBuckPairB := base2 + qM
    let vBuckCurB := vBuckPairB + hN + hN
    let vOffB := vBuckCurB + hN
    let vElemB := vOffB + hN + 1
    let locIdB := vElemB + hN
    let s0 : Memory.State := { mem := s.mem, frontier := s.frontier + allocSz }
    let s1 := (Memory.spec 0).clientState s0
      (labelCactusCycProg ((((qPairB, qTinB), (qParB, qParEdgeB)), ((qIsTreeB, base2), numC)), qM))
    let s2 := (Memory.spec 0).clientState s1 (emitVertBucketProg ((compOfB, vBuckPairB), hN))
    let s3 := (Memory.spec 0).clientState s2
      (buildCSRFromPairs (((vBuckPairB, vBuckCurB), (vOffB, vElemB)), (hN, hN)))
    iterationSafe assignLocIdRowStep assignLocIdRowSafe w ((vOffB, vElemB), locIdB) numC 0 s3
  h5_safe :
    let hN := H_dir.n; let hM := H_dir.m; let qM := (quotDigraphOf H_dir comp).m
    let base2 := s.frontier
    let allocSz := hN + hN + hN + hN + hN + hN +
      hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM +
      qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + numC + 4
    let qTinB := dfsBase + numC + numC
    let qParB := qTinB + numC + numC
    let qParEdgeB := qParB + numC
    let qIsTreeB := qParEdgeB + numC + numC
    let vBuckPairB := base2 + qM
    let vBuckCurB := vBuckPairB + hN + hN
    let vOffB := vBuckCurB + hN
    let vElemB := vOffB + hN + 1
    let locIdB := vElemB + hN
    let intBuckPairB := locIdB + hN
    let s0 : Memory.State := { mem := s.mem, frontier := s.frontier + allocSz }
    let s1 := (Memory.spec 0).clientState s0
      (labelCactusCycProg ((((qPairB, qTinB), (qParB, qParEdgeB)), ((qIsTreeB, base2), numC)), qM))
    let s2 := (Memory.spec 0).clientState s1 (emitVertBucketProg ((compOfB, vBuckPairB), hN))
    let s3 := (Memory.spec 0).clientState s2
      (buildCSRFromPairs (((vBuckPairB, vBuckCurB), (vOffB, vElemB)), (hN, hN)))
    let s4 := (Memory.spec 0).clientState s3 (assignLocIdProg (((vOffB, vElemB), locIdB), numC))
    iterationSafe emitIntBucketStep emitIntBucketSafe w
      ((hPairB, compOfB), intBuckPairB) hM (0, 0) s4
  h6_safe :
    let hN := H_dir.n; let hM := H_dir.m; let qM := (quotDigraphOf H_dir comp).m
    let base2 := s.frontier
    let allocSz := hN + hN + hN + hN + hN + hN +
      hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM +
      qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + numC + 4
    let qTinB := dfsBase + numC + numC
    let qParB := qTinB + numC + numC
    let qParEdgeB := qParB + numC
    let qIsTreeB := qParEdgeB + numC + numC
    let vBuckPairB := base2 + qM
    let vBuckCurB := vBuckPairB + hN + hN
    let vOffB := vBuckCurB + hN
    let vElemB := vOffB + hN + 1
    let locIdB := vElemB + hN
    let intBuckPairB := locIdB + hN
    let intBuckCurB := intBuckPairB + hM + hM
    let intOffB := intBuckCurB + hM
    let intElemB := intOffB + hM + 1
    let s0 : Memory.State := { mem := s.mem, frontier := s.frontier + allocSz }
    let s1 := (Memory.spec 0).clientState s0
      (labelCactusCycProg ((((qPairB, qTinB), (qParB, qParEdgeB)), ((qIsTreeB, base2), numC)), qM))
    let s2 := (Memory.spec 0).clientState s1 (emitVertBucketProg ((compOfB, vBuckPairB), hN))
    let s3 := (Memory.spec 0).clientState s2
      (buildCSRFromPairs (((vBuckPairB, vBuckCurB), (vOffB, vElemB)), (hN, hN)))
    let s4 := (Memory.spec 0).clientState s3 (assignLocIdProg (((vOffB, vElemB), locIdB), numC))
    let p5 := emitIntBucketProg (((hPairB, compOfB), intBuckPairB), hM)
    let intM := ((Memory.spec 0).clientResult s4 p5).2
    let s5 := (Memory.spec 0).clientState s4 p5
    BuildCSRLayout intBuckPairB intBuckCurB intOffB intElemB hM intM ∧
      Fits w (intBuckPairB + 2 * intM + 1) ∧ Fits w (intBuckCurB + hM) ∧
      Fits w (intOffB + hM + 1) ∧ Fits w (intElemB + intM) ∧
      ∃ edges : List (Fin hM × Fin hM), edges.length = intM ∧ PairsAt edges intBuckPairB s5.mem
  h7_safe :
    let hN := H_dir.n; let hM := H_dir.m; let qM := (quotDigraphOf H_dir comp).m
    let base2 := s.frontier
    let allocSz := hN + hN + hN + hN + hN + hN +
      hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM +
      qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + numC + 4
    let qTinB := dfsBase + numC + numC
    let qParB := qTinB + numC + numC
    let qParEdgeB := qParB + numC
    let qIsTreeB := qParEdgeB + numC + numC
    let vBuckPairB := base2 + qM
    let vBuckCurB := vBuckPairB + hN + hN
    let vOffB := vBuckCurB + hN
    let vElemB := vOffB + hN + 1
    let locIdB := vElemB + hN
    let intBuckPairB := locIdB + hN
    let intBuckCurB := intBuckPairB + hM + hM
    let intOffB := intBuckCurB + hM
    let intElemB := intOffB + hM + 1
    let qOutBuckPairB := intElemB + hM
    let s0 : Memory.State := { mem := s.mem, frontier := s.frontier + allocSz }
    let s1 := (Memory.spec 0).clientState s0
      (labelCactusCycProg ((((qPairB, qTinB), (qParB, qParEdgeB)), ((qIsTreeB, base2), numC)), qM))
    let s2 := (Memory.spec 0).clientState s1 (emitVertBucketProg ((compOfB, vBuckPairB), hN))
    let s3 := (Memory.spec 0).clientState s2
      (buildCSRFromPairs (((vBuckPairB, vBuckCurB), (vOffB, vElemB)), (hN, hN)))
    let s4 := (Memory.spec 0).clientState s3 (assignLocIdProg (((vOffB, vElemB), locIdB), numC))
    let p5 := emitIntBucketProg (((hPairB, compOfB), intBuckPairB), hM)
    let intM := ((Memory.spec 0).clientResult s4 p5).2
    let s5 := (Memory.spec 0).clientState s4 p5
    let s6 := (Memory.spec 0).clientState s5
      (buildCSRFromPairs (((intBuckPairB, intBuckCurB), (intOffB, intElemB)), (hM, intM)))
    iterationSafe emitQuotEpBucketStep emitQuotEpBucketSafe w ((qPairB, qOutBuckPairB), 0) qM 0 s6
  h8_safe :
    let hN := H_dir.n; let hM := H_dir.m; let qM := (quotDigraphOf H_dir comp).m
    let base2 := s.frontier
    let allocSz := hN + hN + hN + hN + hN + hN +
      hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM +
      qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + numC + 4
    let qTinB := dfsBase + numC + numC
    let qParB := qTinB + numC + numC
    let qParEdgeB := qParB + numC
    let qIsTreeB := qParEdgeB + numC + numC
    let vBuckPairB := base2 + qM
    let vBuckCurB := vBuckPairB + hN + hN
    let vOffB := vBuckCurB + hN
    let vElemB := vOffB + hN + 1
    let locIdB := vElemB + hN
    let intBuckPairB := locIdB + hN
    let intBuckCurB := intBuckPairB + hM + hM
    let intOffB := intBuckCurB + hM
    let intElemB := intOffB + hM + 1
    let qOutBuckPairB := intElemB + hM
    let qOutBuckCurB := qOutBuckPairB + qM + qM
    let qOutOffB := qOutBuckCurB + hM
    let qOutElemB := qOutOffB + hM + 1
    let s0 : Memory.State := { mem := s.mem, frontier := s.frontier + allocSz }
    let s1 := (Memory.spec 0).clientState s0
      (labelCactusCycProg ((((qPairB, qTinB), (qParB, qParEdgeB)), ((qIsTreeB, base2), numC)), qM))
    let s2 := (Memory.spec 0).clientState s1 (emitVertBucketProg ((compOfB, vBuckPairB), hN))
    let s3 := (Memory.spec 0).clientState s2
      (buildCSRFromPairs (((vBuckPairB, vBuckCurB), (vOffB, vElemB)), (hN, hN)))
    let s4 := (Memory.spec 0).clientState s3 (assignLocIdProg (((vOffB, vElemB), locIdB), numC))
    let p5 := emitIntBucketProg (((hPairB, compOfB), intBuckPairB), hM)
    let intM := ((Memory.spec 0).clientResult s4 p5).2
    let s5 := (Memory.spec 0).clientState s4 p5
    let s6 := (Memory.spec 0).clientState s5
      (buildCSRFromPairs (((intBuckPairB, intBuckCurB), (intOffB, intElemB)), (hM, intM)))
    let s7 := (Memory.spec 0).clientState s6
      (emitQuotEpBucketProg (((qPairB, qOutBuckPairB), 0), qM))
    BuildCSRLayout qOutBuckPairB qOutBuckCurB qOutOffB qOutElemB hM qM ∧
      Fits w (qOutBuckPairB + 2 * qM + 1) ∧ Fits w (qOutBuckCurB + hM) ∧
      Fits w (qOutOffB + hM + 1) ∧ Fits w (qOutElemB + qM) ∧
      ∃ edges : List (Fin hM × Fin hM), edges.length = qM ∧ PairsAt edges qOutBuckPairB s7.mem
  h9_safe :
    let hN := H_dir.n; let hM := H_dir.m; let qM := (quotDigraphOf H_dir comp).m
    let base2 := s.frontier
    let allocSz := hN + hN + hN + hN + hN + hN +
      hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM +
      qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + numC + 4
    let qTinB := dfsBase + numC + numC
    let qParB := qTinB + numC + numC
    let qParEdgeB := qParB + numC
    let qIsTreeB := qParEdgeB + numC + numC
    let vBuckPairB := base2 + qM
    let vBuckCurB := vBuckPairB + hN + hN
    let vOffB := vBuckCurB + hN
    let vElemB := vOffB + hN + 1
    let locIdB := vElemB + hN
    let intBuckPairB := locIdB + hN
    let intBuckCurB := intBuckPairB + hM + hM
    let intOffB := intBuckCurB + hM
    let intElemB := intOffB + hM + 1
    let qOutBuckPairB := intElemB + hM
    let qOutBuckCurB := qOutBuckPairB + qM + qM
    let qOutOffB := qOutBuckCurB + hM
    let qOutElemB := qOutOffB + hM + 1
    let qInBuckPairB := qOutElemB + qM
    let s0 : Memory.State := { mem := s.mem, frontier := s.frontier + allocSz }
    let s1 := (Memory.spec 0).clientState s0
      (labelCactusCycProg ((((qPairB, qTinB), (qParB, qParEdgeB)), ((qIsTreeB, base2), numC)), qM))
    let s2 := (Memory.spec 0).clientState s1 (emitVertBucketProg ((compOfB, vBuckPairB), hN))
    let s3 := (Memory.spec 0).clientState s2
      (buildCSRFromPairs (((vBuckPairB, vBuckCurB), (vOffB, vElemB)), (hN, hN)))
    let s4 := (Memory.spec 0).clientState s3 (assignLocIdProg (((vOffB, vElemB), locIdB), numC))
    let p5 := emitIntBucketProg (((hPairB, compOfB), intBuckPairB), hM)
    let intM := ((Memory.spec 0).clientResult s4 p5).2
    let s5 := (Memory.spec 0).clientState s4 p5
    let s6 := (Memory.spec 0).clientState s5
      (buildCSRFromPairs (((intBuckPairB, intBuckCurB), (intOffB, intElemB)), (hM, intM)))
    let s7 := (Memory.spec 0).clientState s6
      (emitQuotEpBucketProg (((qPairB, qOutBuckPairB), 0), qM))
    let s8 := (Memory.spec 0).clientState s7
      (buildCSRFromPairs (((qOutBuckPairB, qOutBuckCurB), (qOutOffB, qOutElemB)), (hM, qM)))
    iterationSafe emitQuotEpBucketStep emitQuotEpBucketSafe w ((qPairB, qInBuckPairB), 1) qM 0 s8
  h10_safe :
    let hN := H_dir.n; let hM := H_dir.m; let qM := (quotDigraphOf H_dir comp).m
    let base2 := s.frontier
    let allocSz := hN + hN + hN + hN + hN + hN +
      hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM +
      qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + numC + 4
    let qTinB := dfsBase + numC + numC
    let qParB := qTinB + numC + numC
    let qParEdgeB := qParB + numC
    let qIsTreeB := qParEdgeB + numC + numC
    let vBuckPairB := base2 + qM
    let vBuckCurB := vBuckPairB + hN + hN
    let vOffB := vBuckCurB + hN
    let vElemB := vOffB + hN + 1
    let locIdB := vElemB + hN
    let intBuckPairB := locIdB + hN
    let intBuckCurB := intBuckPairB + hM + hM
    let intOffB := intBuckCurB + hM
    let intElemB := intOffB + hM + 1
    let qOutBuckPairB := intElemB + hM
    let qOutBuckCurB := qOutBuckPairB + qM + qM
    let qOutOffB := qOutBuckCurB + hM
    let qOutElemB := qOutOffB + hM + 1
    let qInBuckPairB := qOutElemB + qM
    let qInBuckCurB := qInBuckPairB + qM + qM
    let qInOffB := qInBuckCurB + hM
    let qInElemB := qInOffB + hM + 1
    let s0 : Memory.State := { mem := s.mem, frontier := s.frontier + allocSz }
    let s1 := (Memory.spec 0).clientState s0
      (labelCactusCycProg ((((qPairB, qTinB), (qParB, qParEdgeB)), ((qIsTreeB, base2), numC)), qM))
    let s2 := (Memory.spec 0).clientState s1 (emitVertBucketProg ((compOfB, vBuckPairB), hN))
    let s3 := (Memory.spec 0).clientState s2
      (buildCSRFromPairs (((vBuckPairB, vBuckCurB), (vOffB, vElemB)), (hN, hN)))
    let s4 := (Memory.spec 0).clientState s3 (assignLocIdProg (((vOffB, vElemB), locIdB), numC))
    let p5 := emitIntBucketProg (((hPairB, compOfB), intBuckPairB), hM)
    let intM := ((Memory.spec 0).clientResult s4 p5).2
    let s5 := (Memory.spec 0).clientState s4 p5
    let s6 := (Memory.spec 0).clientState s5
      (buildCSRFromPairs (((intBuckPairB, intBuckCurB), (intOffB, intElemB)), (hM, intM)))
    let s7 := (Memory.spec 0).clientState s6
      (emitQuotEpBucketProg (((qPairB, qOutBuckPairB), 0), qM))
    let s8 := (Memory.spec 0).clientState s7
      (buildCSRFromPairs (((qOutBuckPairB, qOutBuckCurB), (qOutOffB, qOutElemB)), (hM, qM)))
    let s9 := (Memory.spec 0).clientState s8
      (emitQuotEpBucketProg (((qPairB, qInBuckPairB), 1), qM))
    BuildCSRLayout qInBuckPairB qInBuckCurB qInOffB qInElemB hM qM ∧
      Fits w (qInBuckPairB + 2 * qM + 1) ∧ Fits w (qInBuckCurB + hM) ∧
      Fits w (qInOffB + hM + 1) ∧ Fits w (qInElemB + qM) ∧
      ∃ edges : List (Fin hM × Fin hM), edges.length = qM ∧ PairsAt edges qInBuckPairB s9.mem
  hvh :
    let prog := isolatedBuildBucketsProg
      (((hPairB, compOfB), (qPairB, dfsBase)),
        ((H_dir.n, H_dir.m), (numC, ((quotDigraphOf H_dir comp).m, unused))))
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog)
  hmc :
    let hN := H_dir.n; let hM := H_dir.m; let qM := (quotDigraphOf H_dir comp).m
    let prog := isolatedBuildBucketsProg
      (((hPairB, compOfB), (qPairB, dfsBase)), ((hN, hM), (numC, (qM, unused))))
    memoryCost prog s ≤ 18 * hN + 29 * hM + 28 * qM + 5 * numC + 5
  hres :
    let hN := H_dir.n; let hM := H_dir.m; let qM := (quotDigraphOf H_dir comp).m
    let prog := isolatedBuildBucketsProg
      (((hPairB, compOfB), (qPairB, dfsBase)), ((hN, hM), (numC, (qM, unused))))
    (Memory.spec 0).clientResult s prog = s.frontier
  hfr :
    let hN := H_dir.n; let hM := H_dir.m; let qM := (quotDigraphOf H_dir comp).m
    let prog := isolatedBuildBucketsProg
      (((hPairB, compOfB), (qPairB, dfsBase)), ((hN, hM), (numC, (qM, unused))))
    ((Memory.spec 0).clientState s prog).frontier =
      s.frontier + isolatedBucketsSpace hN hM numC qM
  hcyc :
    let Q_dir := quotDigraphOf H_dir comp
    let hQ := isQuotientGraph_quotDigraphOf (hnl := hnl) comp heq hsurj
    let hN := H_dir.n; let hM := H_dir.m; let qM := Q_dir.m
    let prog := isolatedBuildBucketsProg
      (((hPairB, compOfB), (qPairB, dfsBase)), ((hN, hM), (numC, (qM, unused))))
    let t := (Memory.spec 0).clientState s prog
    ∀ q : Fin qM, t.mem (s.frontier + q.val) =
      (cactusCycId (isTwoEdgeConnected_toMultiGraph hQ.no_loop (hQ.stronglyConnected hscH))
        (hQ.threeEdgeConn_trivial hscH) T q).val
  hcsrV :
    let hN := H_dir.n; let hM := H_dir.m; let qM := (quotDigraphOf H_dir comp).m
    let vOffB := s.frontier + qM + 3 * hN
    let prog := isolatedBuildBucketsProg
      (((hPairB, compOfB), (qPairB, dfsBase)), ((hN, hM), (numC, (qM, unused))))
    CSRAt (adjFromPairs hN (vBuckPairs H_dir comp hle_n)) vOffB (vOffB + hN + 1)
      ((Memory.spec 0).clientState s prog).mem
  hloc :
    let hN := H_dir.n; let hM := H_dir.m; let qM := (quotDigraphOf H_dir comp).m
    let locIdB := s.frontier + qM + 3 * hN + hN + 1 + hN
    let prog := isolatedBuildBucketsProg
      (((hPairB, compOfB), (qPairB, dfsBase)), ((hN, hM), (numC, (qM, unused))))
    ∀ x : Fin hN, ((Memory.spec 0).clientState s prog).mem (locIdB + x.val) =
      (compVertsOf H_dir comp (comp x)).idxOf x
  hcsrI :
    let hN := H_dir.n; let hM := H_dir.m; let qM := (quotDigraphOf H_dir comp).m
    let intOffB := s.frontier + qM + 3 * hN + hN + 1 + hN + hN + 3 * hM
    let prog := isolatedBuildBucketsProg
      (((hPairB, compOfB), (qPairB, dfsBase)), ((hN, hM), (numC, (qM, unused))))
    CSRAt (adjFromPairs hM (intBuckPairs H_dir comp hle_m)) intOffB (intOffB + hM + 1)
      ((Memory.spec 0).clientState s prog).mem
  hcsrO :
    let Q_dir := quotDigraphOf H_dir comp
    let hN := H_dir.n; let hM := H_dir.m; let qM := Q_dir.m
    let qOutOffB :=
      s.frontier + qM + 3 * hN + hN + 1 + hN + hN + 3 * hM + hM + 1 + hM + 2 * qM + hM
    let prog := isolatedBuildBucketsProg
      (((hPairB, compOfB), (qPairB, dfsBase)), ((hN, hM), (numC, (qM, unused))))
    CSRAt (adjFromPairs hM (qOutBuckPairs Q_dir hle_m (quotEdgesOf_length_le H_dir comp)))
      qOutOffB (qOutOffB + hM + 1) ((Memory.spec 0).clientState s prog).mem
  hcsrIn :
    let Q_dir := quotDigraphOf H_dir comp
    let hN := H_dir.n; let hM := H_dir.m; let qM := Q_dir.m
    let qInOffB := s.frontier + qM + 3 * hN + hN + 1 + hN + hN + 3 * hM + hM + 1 + hM +
      2 * qM + hM + hM + 1 + qM + 2 * qM + hM
    let prog := isolatedBuildBucketsProg
      (((hPairB, compOfB), (qPairB, dfsBase)), ((hN, hM), (numC, (qM, unused))))
    CSRAt (adjFromPairs hM (qInBuckPairs Q_dir hle_m (quotEdgesOf_length_le H_dir comp)))
      qInOffB (qInOffB + hM + 1) ((Memory.spec 0).clientState s prog).mem
  hpres :
    let hN := H_dir.n; let hM := H_dir.m; let qM := (quotDigraphOf H_dir comp).m
    let prog := isolatedBuildBucketsProg
      (((hPairB, compOfB), (qPairB, dfsBase)), ((hN, hM), (numC, (qM, unused))))
    ∀ a < s.frontier, ((Memory.spec 0).clientState s prog).mem a = s.mem a

/-- Pure-`ℕ` offset identities between the expanded addition form in `isolatedBuildBucketsProg`
and the compact `*`-multiplied form in `isolatedBuildBucketsProg_spec`. -/
private theorem buckets_offsets_eq (b hN hM qM : ℕ) :
    (b + qM + hN + hN + hN = b + qM + 3 * hN) ∧
    (b + qM + hN + hN + hN + hN + 1 + hN + hN + hM + hM + hM =
      b + qM + 3 * hN + hN + 1 + hN + hN + 3 * hM) ∧
    (b + qM + hN + hN + hN + hN + 1 + hN + hN + hM + hM + hM + hM + 1 + hM + qM + qM + hM =
      b + qM + 3 * hN + hN + 1 + hN + hN + 3 * hM + hM + 1 + hM + 2 * qM + hM) ∧
    (b + qM + hN + hN + hN + hN + 1 + hN + hN + hM + hM + hM + hM + 1 + hM + qM + qM + hM +
      hM + 1 + qM + qM + qM + hM =
      b + qM + 3 * hN + hN + 1 + hN + hN + 3 * hM + hM + 1 + hM + 2 * qM + hM +
        hM + 1 + qM + 2 * qM + hM) := by
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Sequential `buildCSRFromPairs` helper bundling layout, spec, `ValidHistory`, `memoryCost`,
and `< pairB` preservation without repeated `omega` scans in large contexts. -/
private theorem buildCSR_seq_bundle {N M M' w pairB : ℕ} {s : Memory.State}
    (edges : List (Fin N × Fin N)) (hlen : edges.length = M') (hle : M' ≤ M)
    (hwf : Memory.WellFormed w s)
    (hfr : pairB + M + M + N + N + 1 + M' ≤ s.frontier)
    (hfit : Fits w (s.frontier + 6))
    (hpairs : PairsAt edges pairB s.mem) :
    let curB := pairB + M + M
    let offB := curB + N
    let elemB := offB + N + 1
    let prog := buildCSRFromPairs (((pairB, curB), (offB, elemB)), (N, M'))
    let t := (Memory.spec 0).clientState s prog
    BuildCSRLayout pairB curB offB elemB N M' ∧
    Fits w (pairB + 2 * M' + 1) ∧ Fits w (curB + N) ∧ Fits w (offB + N + 1) ∧
    Fits w (elemB + M') ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 5 * N + 8 * M' + 1 ∧
    t.frontier = s.frontier ∧
    CSRAt (adjFromPairs N edges) offB elemB t.mem ∧
    (∀ a < pairB, t.mem a = s.mem a) ∧
    (∀ a, elemB + M' ≤ a → t.mem a = s.mem a) := by
  have hlay : BuildCSRLayout pairB (pairB + M + M) (pairB + M + M + N)
      (pairB + M + M + N + N + 1) N M' :=
    ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
     Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
  have hlay' : BuildCSRLayout pairB (pairB + M + M) (pairB + M + M + N)
      (pairB + M + M + N + N + 1) N edges.length := by rw [hlen]; exact hlay
  have hmem := buildCSRFromPairs_spec edges hlay' hpairs
  have hvh := validHistory_buildCSRFromPairs (w := w) edges hwf hlay' hpairs
    (by omega) (by omega) (by omega) (by omega)
    (hfit.of_le (by omega)) (hfit.of_le (by omega))
  have hmc := memoryCost_buildCSRFromPairs pairB (pairB + M + M) (pairB + M + M + N)
    (pairB + M + M + N + N + 1) N M' s
  rw [hlen] at hmem hvh
  refine ⟨hlay, hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
    hfit.of_le (by omega), hvh, hmc, hmem.1, hmem.2.1,
    fun a ha => hmem.2.2 a (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
    fun a ha => hmem.2.2 a (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr ha)⟩

/-- Pure-`ℕ` segment boundary inequalities for `isolatedBuildBucketsProg`. -/
private theorem buckets_segment_le (base2 hN hM numC qM : ℕ) (hqM : qM ≤ hM) :
    let sp := base2 + isolatedBucketsSpace hN hM numC qM
    let vPair := base2 + qM
    let vElem := vPair + hN + hN + hN + hN + 1
    let locId := vElem + hN
    let iPair := locId + hN
    let iElem := iPair + hM + hM + hM + hM + 1
    let oPair := iElem + hM
    let oElem := oPair + qM + qM + hM + hM + 1
    let inPair := oElem + qM
    let inElem := inPair + qM + qM + hM + hM + 1
    vElem + hN ≤ sp ∧
    iElem + hM ≤ sp ∧
    oElem + qM ≤ sp ∧
    inElem + qM ≤ sp ∧
    base2 + qM ≤ vPair ∧
    vPair ≤ locId ∧
    vElem + hN ≤ iPair ∧
    locId + hN ≤ iPair ∧
    iPair ≤ oPair ∧
    iElem + hM ≤ oPair ∧
    oPair ≤ inPair ∧
    oElem + qM ≤ inPair := by
  dsimp only [isolatedBucketsSpace]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem buckets_cost_sum {hN hM qM numC a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℕ}
    (h1 : a1 ≤ 6 * qM + 3 * numC) (h2 : a2 ≤ 3 * hN) (h3 : a3 ≤ 5 * hN + 8 * hN + 1)
    (h4 : a4 ≤ 2 * numC + 2 * hN) (h5 : a5 ≤ 6 * hM) (h6 : a6 ≤ 5 * hM + 8 * hM + 1)
    (h7 : a7 ≤ 3 * qM) (h8 : a8 ≤ 5 * hM + 8 * qM + 1) (h9 : a9 ≤ 3 * qM)
    (h10 : a10 ≤ 5 * hM + 8 * qM + 1) :
    1 + (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + 0)))))))))) ≤
      18 * hN + 29 * hM + 28 * qM + 5 * numC + 5 := by omega

private theorem isolatedBuildBuckets_internal (H_dir : MultiDigraph)
    (hnl : ∀ e, H_dir.src e ≠ H_dir.dst e) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (hscH : H_dir.IsStronglyConnected)
    (h2num : 2 ≤ numC) (hle_n : numC ≤ H_dir.n) (hle_m : numC ≤ H_dir.m)
    (heq : ∀ x y : Fin H_dir.n, comp x = comp y ↔ (H_dir.toMultiGraph hnl).ThreeEdgeConn x y)
    (hsurj : Function.Surjective comp)
    (T : DFSTree ((quotDigraphOf H_dir comp).toMultiGraph
      (isQuotientGraph_quotDigraphOf (hnl := hnl) comp heq hsurj).no_loop))
    {w hPairB compOfB qPairB dfsBase unused : ℕ} {s : Memory.State}
    (hfr_p : hPairB + 2 * H_dir.m ≤ s.frontier) (hfr_c : compOfB + H_dir.n ≤ s.frontier)
    (hfr_qp : qPairB + 2 * (quotDigraphOf H_dir comp).m ≤ s.frontier)
    (hfr_dfs : dfsBase + 7 * numC + (quotDigraphOf H_dir comp).m ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hfit : Fits w (s.frontier + isolatedBucketsSpace H_dir.n H_dir.m numC
      (quotDigraphOf H_dir comp).m + 6))
    (hhp : MultiPairsAt H_dir hPairB s.mem)
    (hcomp : ∀ x : Fin H_dir.n, s.mem (compOfB + x.val) = (comp x).val)
    (hqp : MultiPairsAt (quotDigraphOf H_dir comp) qPairB s.mem)
    (htin : ∀ v : Fin (quotDigraphOf H_dir comp).n, s.mem (dfsBase + 2 * numC + v.val) = T.tin v)
    (hpar : ∀ v : Fin (quotDigraphOf H_dir comp).n,
      s.mem (dfsBase + 4 * numC + v.val) = (T.parent v).val)
    (hpe : ∀ v : Fin (quotDigraphOf H_dir comp).n, v ≠ T.root →
      s.mem (dfsBase + 5 * numC + v.val) = (T.parentEdge v).val)
    (hit : ∀ e : Fin (quotDigraphOf H_dir comp).m,
      (s.mem (dfsBase + 7 * numC + e.val) = 1 ↔ T.IsTreeEdge e) ∧
      s.mem (dfsBase + 7 * numC + e.val) ≤ 1) :
    BuildBucketsResult H_dir hnl comp hscH hle_n hle_m heq hsurj T
      w hPairB compOfB qPairB dfsBase unused s := by
  let Q_dir := quotDigraphOf H_dir comp
  let hQ := isQuotientGraph_quotDigraphOf (hnl := hnl) comp heq hsurj
  have hscQ : Q_dir.IsStronglyConnected := hQ.stronglyConnected hscH
  have h2Q : (Q_dir.toMultiGraph hQ.no_loop).IsTwoEdgeConnected :=
    isTwoEdgeConnected_toMultiGraph hQ.no_loop hscQ
  have htriv : ∀ x y, (Q_dir.toMultiGraph hQ.no_loop).ThreeEdgeConn x y → x = y :=
    hQ.threeEdgeConn_trivial hscH
  have hqM_le : Q_dir.m ≤ H_dir.m := quotEdgesOf_length_le H_dir comp
  let hN := H_dir.n; let hM := H_dir.m; let qM := Q_dir.m
  have hN_def : hN = H_dir.n := rfl
  have hM_def : hM = H_dir.m := rfl
  have hqM_def : qM = (quotDigraphOf H_dir comp).m := rfl
  have hQn : (Q_dir.toMultiGraph hQ.no_loop).n = numC := rfl
  have hQm : (Q_dir.toMultiGraph hQ.no_loop).m = qM := rfl
  change Fits w (s.frontier + isolatedBucketsSpace hN hM numC qM + 6) at hfit
  let base2 := s.frontier
  have hbase2_def : base2 = s.frontier := rfl
  let allocSz := hN + hN + hN + hN + hN + hN +
    hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM + hM +
    qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + qM + numC + 4
  have halloc : allocSz = isolatedBucketsSpace hN hM numC qM := by
    dsimp [allocSz, isolatedBucketsSpace]; omega
  set qTinB := dfsBase + numC + numC
  set qParB := qTinB + numC + numC
  set qParEdgeB := qParB + numC
  set qIsTreeB := qParEdgeB + numC + numC
  set cycIdB := base2
  set vBuckPairB := cycIdB + qM
  set vBuckCurB := vBuckPairB + hN + hN
  set vOffB := vBuckCurB + hN
  set vElemB := vOffB + hN + 1
  set locIdB := vElemB + hN
  set intBuckPairB := locIdB + hN
  set intBuckCurB := intBuckPairB + hM + hM
  set intOffB := intBuckCurB + hM
  set intElemB := intOffB + hM + 1
  set qOutBuckPairB := intElemB + hM
  set qOutBuckCurB := qOutBuckPairB + qM + qM
  set qOutOffB := qOutBuckCurB + hM
  set qOutElemB := qOutOffB + hM + 1
  set qInBuckPairB := qOutElemB + qM
  set qInBuckCurB := qInBuckPairB + qM + qM
  set qInOffB := qInBuckCurB + hM
  set qInElemB := qInOffB + hM + 1
  have hv0 : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (Memory.allocDirty allocSz)) :=
    validHistory_allocDirty (hfit.of_le (by dsimp [isolatedBucketsSpace]; omega))
  set s0 : Memory.State := { mem := s.mem, frontier := s.frontier + allocSz }
  have hs0_eq : (Memory.spec 0).clientState s (Memory.allocDirty allocSz) = s0 :=
    clientState_allocDirty 0 s _
  have hwf0 : Memory.WellFormed w s0 := hs0_eq ▸ wellFormed_clientState hwf hv0
  have hs0_fr : s0.frontier = base2 + isolatedBucketsSpace hN hM numC qM := by
    dsimp only [s0, base2]; rw [halloc]
  -- Step 1: labelCactusCycProg
  have htin0 : ∀ v : Fin Q_dir.n, s0.mem (qTinB + v.val) = T.tin v := fun v => by
    have : qTinB + v.val = dfsBase + 2 * numC + v.val := by dsimp [qTinB]; omega
    rw [this]; exact htin v
  have hpar0 : ∀ v : Fin Q_dir.n, s0.mem (qParB + v.val) = (T.parent v).val := fun v => by
    have : qParB + v.val = dfsBase + 4 * numC + v.val := by dsimp [qParB, qTinB]; omega
    rw [this]; exact hpar v
  have hpe0 : ∀ v : Fin Q_dir.n, v ≠ T.root →
      s0.mem (qParEdgeB + v.val) = (T.parentEdge v).val := fun v hv => by
    have : qParEdgeB + v.val = dfsBase + 5 * numC + v.val := by
      dsimp [qParEdgeB, qParB, qTinB]; omega
    rw [this]; exact hpe v hv
  have hit0 : ∀ e : Fin Q_dir.m, (s0.mem (qIsTreeB + e.val) = 1 ↔ T.IsTreeEdge e) ∧
      s0.mem (qIsTreeB + e.val) ≤ 1 := fun e => by
    have : qIsTreeB + e.val = dfsBase + 7 * numC + e.val := by
      dsimp [qIsTreeB, qParEdgeB, qParB, qTinB]; omega
    rw [this]; exact hit e
  have h1 := labelCactusCyc_spec h2Q htriv T (w := w) (qPairB := qPairB) (qTinB := qTinB)
    (qParB := qParB) (qParEdgeB := qParEdgeB) (qIsTreeB := qIsTreeB) (cycIdB := cycIdB)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (hfit.of_le (by dsimp [isolatedBucketsSpace]; omega)) (s := s0)
    (by rw [hs0_fr]; dsimp [isolatedBucketsSpace]; omega) hqp htin0 hpar0 hpe0 hit0
  set p1 := labelCactusCycProg
    ((((qPairB, qTinB), (qParB, qParEdgeB)), ((qIsTreeB, cycIdB), numC)), qM)
  set s1 := (Memory.spec 0).clientState s0 p1
  have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf0 h1.2.1
  have hs1_fr : s1.frontier = base2 + isolatedBucketsSpace hN hM numC qM := by
    change ((Memory.spec 0).clientState s0 (labelCactusCycProg
      ((((qPairB, qTinB), (qParB, qParEdgeB)),
        ((qIsTreeB, cycIdB), (Q_dir.toMultiGraph hQ.no_loop).n)),
        (Q_dir.toMultiGraph hQ.no_loop).m))).frontier = _
    rw [h1.2.2.2.1, hs0_fr]
  have hs1_lt : ∀ a < base2, s1.mem a = s.mem a := fun a ha => h1.2.2.2.2.2 a (Or.inl ha)
  -- Step 2: emitVertBucketProg
  have h2 := emitVertBucket_spec H_dir comp hle_n (w := w) (compOfB := compOfB)
    (vBuckPairB := vBuckPairB) (by omega) (hfit.of_le (by dsimp [isolatedBucketsSpace]; omega))
    (by rw [hs1_fr]; dsimp [isolatedBucketsSpace]; omega)
    (fun x => (hs1_lt _ (by have := x.isLt; omega)).trans (hcomp x))
  set s2 := (Memory.spec 0).clientState s1 (emitVertBucketProg ((compOfB, vBuckPairB), hN))
  have hwf2 : Memory.WellFormed w s2 := wellFormed_clientState hwf1 h2.2.1
  have hs2_fr : s2.frontier = base2 + isolatedBucketsSpace hN hM numC qM := by
    rw [h2.2.2.2.1, hs1_fr]
  -- Step 3: buildCSRFromPairs for vertex buckets
  have hseg := buckets_segment_le base2 hN hM numC qM hqM_le
  have hlenV : (vBuckPairs H_dir comp hle_n).length = hN := length_vBuckPairs H_dir comp hle_n
  have h3 := buildCSR_seq_bundle (M := hN) (vBuckPairs H_dir comp hle_n) hlenV le_rfl hwf2
    (by rw [hs2_fr]; exact hseg.1) (by rw [hs2_fr]; exact hfit) h2.2.2.2.2.1
  set s3 := (Memory.spec 0).clientState s2
    (buildCSRFromPairs (((vBuckPairB, vBuckCurB), (vOffB, vElemB)), (hN, hN)))
  have hwf3 : Memory.WellFormed w s3 := wellFormed_clientState hwf2 h3.2.2.2.2.2.1
  have hs3_fr : s3.frontier = base2 + isolatedBucketsSpace hN hM numC qM := by
    rw [h3.2.2.2.2.2.2.2.1, hs2_fr]
  -- Step 4: assignLocIdProg
  have hloc_le : locIdB + hN ≤ base2 + isolatedBucketsSpace hN hM numC qM :=
    le_trans hseg.2.2.2.2.2.2.2.1
      (le_trans (by change intBuckPairB ≤ intElemB + hM; omega) hseg.2.1)
  have h4 := assignLocId_spec H_dir comp hle_n (w := w) (vOffB := vOffB) (vElemB := vElemB)
    (locIdB := locIdB) (by omega) (by omega)
    (hfit.of_le (le_trans (Nat.add_le_add_right hloc_le 1) (by omega)))
    (by rw [hs3_fr]; exact hloc_le) h3.2.2.2.2.2.2.2.2.1
  set s4 := (Memory.spec 0).clientState s3 (assignLocIdProg (((vOffB, vElemB), locIdB), numC))
  have hwf4 : Memory.WellFormed w s4 := wellFormed_clientState hwf3 h4.2.1
  have hs4_fr : s4.frontier = base2 + isolatedBucketsSpace hN hM numC qM := by
    rw [h4.2.2.2.1, hs3_fr]
  have hs4_lt : ∀ a < base2, s4.mem a = s.mem a := fun a ha =>
    (h4.2.2.2.2.2 a (Or.inl (lt_of_lt_of_le ha (le_trans (Nat.le_add_right _ _)
      hseg.2.2.2.2.2.1)))).trans
      ((h3.2.2.2.2.2.2.2.2.2.1 a (lt_of_lt_of_le ha (Nat.le_add_right _ _))).trans
        ((h2.2.2.2.2.2 a (Or.inl (lt_of_lt_of_le ha (Nat.le_add_right _ _)))).trans
          (hs1_lt a ha)))
  -- Step 5: emitIntBucketProg
  have h5 := emitIntBucket_spec H_dir comp hle_m (w := w) (hPairB := hPairB) (compOfB := compOfB)
    (intPairB := intBuckPairB)
    (le_trans hfr_p (le_trans (Nat.le_add_right _ _) (le_trans hseg.2.2.2.2.2.1
      (le_trans (Nat.le_add_right _ _) hseg.2.2.2.2.2.2.2.1))))
    (le_trans hfr_c (le_trans (Nat.le_add_right _ _) (le_trans hseg.2.2.2.2.2.1
      (le_trans (Nat.le_add_right _ _) hseg.2.2.2.2.2.2.2.1))))
    (hfit.of_le (by
      have hle_i : intBuckPairB + 2 * hM ≤ base2 + isolatedBucketsSpace hN hM numC qM :=
        le_trans (by change intBuckPairB + 2 * hM ≤ intElemB + hM; omega) hseg.2.1
      have hle_n' : hN ≤ base2 + isolatedBucketsSpace hN hM numC qM := by
        have := hseg.1; omega
      have hle_m' : hM ≤ base2 + isolatedBucketsSpace hN hM numC qM := by
        have := hseg.2.1; omega
      omega))
    (by rw [hs4_fr]
        exact le_trans (by change intBuckPairB + 2 * hM ≤ intElemB + hM; omega) hseg.2.1)
    (fun e => by
      have he := e.isLt
      rw [hs4_lt _ (lt_of_lt_of_le (by omega) hfr_p), hs4_lt _ (lt_of_lt_of_le (by omega) hfr_p)]
      exact hhp e)
    (fun x => (hs4_lt _ (lt_of_lt_of_le (Nat.add_lt_add_left x.isLt _) hfr_c)).trans (hcomp x))
  set p5 := emitIntBucketProg (((hPairB, compOfB), intBuckPairB), hM)
  set intM := ((Memory.spec 0).clientResult s4 p5).2
  set s5 := (Memory.spec 0).clientState s4 p5
  have hintM_eq : intM = (intBuckPairs H_dir comp hle_m).length := congrArg Prod.snd h5.2.2.2.1
  have hintM_le : intM ≤ hM := hintM_eq ▸ length_intBuckPairs_le H_dir comp hle_m
  have hwf5 : Memory.WellFormed w s5 := wellFormed_clientState hwf4 h5.2.1
  have hs5_fr : s5.frontier = base2 + isolatedBucketsSpace hN hM numC qM := by
    rw [h5.2.2.2.2.1, hs4_fr]
  -- Step 6: buildCSRFromPairs for internal arcs
  have h6 := buildCSR_seq_bundle (M := hM) (intBuckPairs H_dir comp hle_m) hintM_eq.symm
    hintM_le hwf5 (by rw [hs5_fr]; exact le_trans (Nat.add_le_add_left hintM_le _) hseg.2.1)
    (by rw [hs5_fr]; exact hfit) h5.2.2.2.2.2.1
  set s6 := (Memory.spec 0).clientState s5
    (buildCSRFromPairs (((intBuckPairB, intBuckCurB), (intOffB, intElemB)), (hM, intM)))
  have hwf6 : Memory.WellFormed w s6 := wellFormed_clientState hwf5 h6.2.2.2.2.2.1
  have hs6_fr : s6.frontier = base2 + isolatedBucketsSpace hN hM numC qM := by
    rw [h6.2.2.2.2.2.2.2.1, hs5_fr]
  have hs6_lt_int : ∀ a < intBuckPairB, s6.mem a = s4.mem a := fun a ha =>
    (h6.2.2.2.2.2.2.2.2.2.1 a ha).trans (h5.2.2.2.2.2.2 a (Or.inl ha))
  -- Step 7: emitQuotEpBucketProg (0 = out)
  have hbase_le_i : base2 ≤ intBuckPairB :=
    le_trans (Nat.le_add_right _ _) (le_trans hseg.2.2.2.2.2.1
      (le_trans (Nat.le_add_right _ _) hseg.2.2.2.2.2.2.2.1))
  have h7 := emitQuotOutBucket_spec Q_dir hle_m hqM_le (w := w) (qPairB := qPairB)
    (outPairB := qOutBuckPairB)
    (le_trans hfr_qp (le_trans hbase_le_i hseg.2.2.2.2.2.2.2.2.1))
    (hfit.of_le (by
      have h1_le : qOutBuckPairB + 2 * qM ≤ base2 + isolatedBucketsSpace hN hM numC qM :=
        le_trans (by change qOutBuckPairB + 2 * qM ≤ qOutElemB + qM; omega) hseg.2.2.1
      omega))
    (by rw [hs6_fr]
        exact le_trans (by change qOutBuckPairB + 2 * qM ≤ qOutElemB + qM; omega) hseg.2.2.1)
    (fun q => by
      have hq := q.isLt
      have ha1 : qPairB + q.val + q.val < base2 := lt_of_lt_of_le (by omega) hfr_qp
      have ha2 : qPairB + q.val + q.val + 1 < base2 := lt_of_lt_of_le (by omega) hfr_qp
      rw [hs6_lt_int _ (lt_of_lt_of_le ha1 hbase_le_i), hs4_lt _ ha1,
        hs6_lt_int _ (lt_of_lt_of_le ha2 hbase_le_i), hs4_lt _ ha2]
      exact hqp q)
  set s7 := (Memory.spec 0).clientState s6 (emitQuotEpBucketProg (((qPairB, qOutBuckPairB), 0), qM))
  have hwf7 : Memory.WellFormed w s7 := wellFormed_clientState hwf6 h7.2.1
  have hs7_fr : s7.frontier = base2 + isolatedBucketsSpace hN hM numC qM := by
    rw [h7.2.2.2.1, hs6_fr]
  -- Step 8: buildCSRFromPairs for outgoing quotient arcs
  have hlenO : (qOutBuckPairs Q_dir hle_m hqM_le).length = qM :=
    length_qOutBuckPairs Q_dir hle_m hqM_le
  have h8 := buildCSR_seq_bundle (M := qM) (qOutBuckPairs Q_dir hle_m hqM_le) hlenO le_rfl hwf7
    (by rw [hs7_fr]; exact hseg.2.2.1) (by rw [hs7_fr]; exact hfit) h7.2.2.2.2.1
  set s8 := (Memory.spec 0).clientState s7
    (buildCSRFromPairs (((qOutBuckPairB, qOutBuckCurB), (qOutOffB, qOutElemB)), (hM, qM)))
  have hwf8 : Memory.WellFormed w s8 := wellFormed_clientState hwf7 h8.2.2.2.2.2.1
  have hs8_fr : s8.frontier = base2 + isolatedBucketsSpace hN hM numC qM := by
    rw [h8.2.2.2.2.2.2.2.1, hs7_fr]
  have hs8_lt_qo : ∀ a < qOutBuckPairB, s8.mem a = s6.mem a := fun a ha =>
    (h8.2.2.2.2.2.2.2.2.2.1 a ha).trans (h7.2.2.2.2.2 a (Or.inl ha))
  -- Step 9: emitQuotEpBucketProg (1 = in)
  have hbase_le_o : base2 ≤ qOutBuckPairB := le_trans hbase_le_i hseg.2.2.2.2.2.2.2.2.1
  have h9 := emitQuotInBucket_spec Q_dir hle_m hqM_le (w := w) (qPairB := qPairB)
    (outPairB := qInBuckPairB)
    (le_trans hfr_qp (le_trans hbase_le_o hseg.2.2.2.2.2.2.2.2.2.2.1))
    (hfit.of_le (by
      have h1_le : qInBuckPairB + 2 * qM ≤ base2 + isolatedBucketsSpace hN hM numC qM :=
        le_trans (by change qInBuckPairB + 2 * qM ≤ qInElemB + qM; omega) hseg.2.2.2.1
      omega))
    (by rw [hs8_fr]
        exact le_trans (by change qInBuckPairB + 2 * qM ≤ qInElemB + qM; omega) hseg.2.2.2.1)
    (fun q => by
      have hq := q.isLt
      have ha1 : qPairB + q.val + q.val < base2 := lt_of_lt_of_le (by omega) hfr_qp
      have ha2 : qPairB + q.val + q.val + 1 < base2 := lt_of_lt_of_le (by omega) hfr_qp
      rw [hs8_lt_qo _ (lt_of_lt_of_le ha1 hbase_le_o), hs6_lt_int _ (lt_of_lt_of_le ha1 hbase_le_i),
        hs4_lt _ ha1, hs8_lt_qo _ (lt_of_lt_of_le ha2 hbase_le_o),
        hs6_lt_int _ (lt_of_lt_of_le ha2 hbase_le_i), hs4_lt _ ha2]
      exact hqp q)
  set s9 := (Memory.spec 0).clientState s8 (emitQuotEpBucketProg (((qPairB, qInBuckPairB), 1), qM))
  have hwf9 : Memory.WellFormed w s9 := wellFormed_clientState hwf8 h9.2.1
  have hs9_fr : s9.frontier = base2 + isolatedBucketsSpace hN hM numC qM := by
    rw [h9.2.2.2.1, hs8_fr]
  -- Step 10: buildCSRFromPairs for incoming quotient arcs
  have hlenIn : (qInBuckPairs Q_dir hle_m hqM_le).length = qM :=
    length_qInBuckPairs Q_dir hle_m hqM_le
  have h10 := buildCSR_seq_bundle (M := qM) (qInBuckPairs Q_dir hle_m hqM_le) hlenIn le_rfl hwf9
    (by rw [hs9_fr]; exact hseg.2.2.2.1) (by rw [hs9_fr]; exact hfit) h9.2.2.2.2.1
  set s10 := (Memory.spec 0).clientState s9
    (buildCSRFromPairs (((qInBuckPairB, qInBuckCurB), (qInOffB, qInElemB)), (hM, qM)))
  have hs10_lt_qi : ∀ a < qInBuckPairB, s10.mem a = s8.mem a := fun a ha =>
    (h10.2.2.2.2.2.2.2.2.2.1 a ha).trans (h9.2.2.2.2.2 a (Or.inl ha))
  have hst_all : (Memory.spec 0).clientState s
      (isolatedBuildBucketsProg
        (((hPairB, compOfB), (qPairB, dfsBase)), ((hN, hM), (numC, (qM, unused))))) = s10 := by
    unfold isolatedBuildBucketsProg
    rw [clientState_bind, clientResult_allocDirty, hs0_eq,
      clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_bind, clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s
      (isolatedBuildBucketsProg
        (((hPairB, compOfB), (qPairB, dfsBase)), ((hN, hM), (numC, (qM, unused))))) = base2 := by
    unfold isolatedBuildBucketsProg
    rw [clientResult_bind, clientResult_allocDirty, hs0_eq,
      clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind,
      clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind,
      clientResult_bind, clientResult_bind, clientResult_pure]
  have ⟨ho1, ho2, ho3, ho4⟩ :=
    buckets_offsets_eq s.frontier H_dir.n H_dir.m (quotDigraphOf H_dir comp).m
  have hs10_lt_i : ∀ a < intBuckPairB, s10.mem a = s4.mem a := fun a ha =>
    (hs10_lt_qi a (lt_of_lt_of_le ha (le_trans hseg.2.2.2.2.2.2.2.2.1
      hseg.2.2.2.2.2.2.2.2.2.2.1))).trans
      ((hs8_lt_qo a (lt_of_lt_of_le ha hseg.2.2.2.2.2.2.2.2.1)).trans (hs6_lt_int a ha))
  have hs10_lt_o : ∀ a < qOutBuckPairB, s10.mem a = s6.mem a := fun a ha =>
    (hs10_lt_qi a (lt_of_lt_of_le ha hseg.2.2.2.2.2.2.2.2.2.2.1)).trans (hs8_lt_qo a ha)
  refine ⟨h1.1, h2.1,
    ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1,
      ⟨vBuckPairs H_dir comp hle_n, hlenV, h2.2.2.2.2.1⟩⟩,
    h4.1, h5.1,
    ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1,
      ⟨intBuckPairs H_dir comp hle_m, hintM_eq.symm, h5.2.2.2.2.2.1⟩⟩,
    h7.1,
    ⟨h8.1, h8.2.1, h8.2.2.1, h8.2.2.2.1, h8.2.2.2.2.1,
      ⟨qOutBuckPairs Q_dir hle_m hqM_le, hlenO, h7.2.2.2.2.1⟩⟩,
    h9.1,
    ⟨h10.1, h10.2.1, h10.2.2.1, h10.2.2.2.1, h10.2.2.2.2.1,
      ⟨qInBuckPairs Q_dir hle_m hqM_le, hlenIn, h9.2.2.2.2.1⟩⟩,
    ?_, ?_, hres_all, by dsimp only; rw [hst_all, h10.2.2.2.2.2.2.2.1, hs9_fr],
    fun q => by
      dsimp only
      have ha_v : cycIdB + q.val < vBuckPairB := Nat.add_lt_add_left q.isLt _
      have ha_l : cycIdB + q.val < locIdB := lt_of_lt_of_le ha_v hseg.2.2.2.2.2.1
      have ha_i : cycIdB + q.val < intBuckPairB :=
        lt_of_lt_of_le ha_l (le_trans (Nat.le_add_right _ _) hseg.2.2.2.2.2.2.2.1)
      rw [hst_all, hs10_lt_i _ ha_i, h4.2.2.2.2.2 _ (Or.inl ha_l),
        h3.2.2.2.2.2.2.2.2.2.1 _ ha_v, h2.2.2.2.2.2 _ (Or.inl ha_v)]
      exact h1.2.2.2.2.1 q,
    by dsimp only; rw [hst_all, ← ho1]
       refine csrAt_of_eqOn (m := hN) h3.2.2.2.2.2.2.2.2.1
         (le_of_eq (by rw [csrOffset_adjFromPairs_full, length_vBuckPairs]))
         (fun a _ ha2 => ?_) (fun a _ ha2 => ?_)
       · have ha_l : a < locIdB :=
           lt_of_le_of_lt ha2 (by change vOffB + hN < vOffB + hN + 1 + hN; omega)
         have ha_i := lt_of_lt_of_le ha_l (le_trans (Nat.le_add_right _ _) hseg.2.2.2.2.2.2.2.1)
         rw [hs10_lt_i a ha_i, h4.2.2.2.2.2 a (Or.inl ha_l)]
       · have ha_l : a < locIdB := ha2
         have ha_i := lt_of_lt_of_le ha_l (le_trans (Nat.le_add_right _ _) hseg.2.2.2.2.2.2.2.1)
         rw [hs10_lt_i a ha_i, h4.2.2.2.2.2 a (Or.inl ha_l)],
    fun x => by
      have ha_i : locIdB + x.val < intBuckPairB :=
        lt_of_lt_of_le (Nat.add_lt_add_left x.isLt _) hseg.2.2.2.2.2.2.2.1
      rw [hst_all, ← ho1, hs10_lt_i _ ha_i]
      exact h4.2.2.2.2.1 x,
    by dsimp only; rw [hst_all, ← ho2]
       exact csrAt_of_eqOn (m := hM) h6.2.2.2.2.2.2.2.2.1
         (by rw [csrOffset_adjFromPairs_full]; exact length_intBuckPairs_le H_dir comp hle_m)
         (fun a _ ha2 => hs10_lt_o a (lt_of_lt_of_le (Nat.lt_succ_of_le ha2)
           (le_trans (Nat.le_add_right _ _) hseg.2.2.2.2.2.2.2.2.2.1)))
         (fun a _ ha2 => hs10_lt_o a (lt_of_lt_of_le ha2 hseg.2.2.2.2.2.2.2.2.2.1)),
    by dsimp only; rw [hst_all, ← ho3]
       exact csrAt_of_eqOn (m := qM) h8.2.2.2.2.2.2.2.2.1
         (le_of_eq (by rw [csrOffset_adjFromPairs_full]; exact hlenO))
         (fun a _ ha2 => hs10_lt_qi a (lt_of_lt_of_le (Nat.lt_succ_of_le ha2)
           (le_trans (Nat.le_add_right _ _) hseg.2.2.2.2.2.2.2.2.2.2.2)))
         (fun a _ ha2 => hs10_lt_qi a (lt_of_lt_of_le ha2 hseg.2.2.2.2.2.2.2.2.2.2.2)),
    by dsimp only; rw [hst_all, ← ho4]; exact h10.2.2.2.2.2.2.2.2.1,
    fun a ha => by
      rw [hst_all, hs10_lt_i a (lt_of_lt_of_le ha hbase_le_i), hs4_lt a ha]⟩
  · dsimp only [isolatedBuildBucketsProg]
    refine validHistory_bind_step hv0 ?_
    rw [clientResult_allocDirty, hs0_eq]
    exact validHistory_bind_step h1.2.1 (validHistory_bind_step h2.2.1
      (validHistory_bind_step h3.2.2.2.2.2.1 (validHistory_bind_step h4.2.1
        (validHistory_bind_step h5.2.1 (validHistory_bind_step h6.2.2.2.2.2.1
          (validHistory_bind_step h7.2.1 (validHistory_bind_step h8.2.2.2.2.2.1
            (validHistory_bind_step h9.2.1
              (validHistory_bind_step h10.2.2.2.2.2.1 (validHistory_pure _ _ _))))))))))
  · dsimp only [isolatedBuildBucketsProg]
    rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, hs0_eq,
      memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
      memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
      memoryCost_bind', memoryCost_bind', memoryCost_pure]
    have mc1 : memoryCost p1 s0 ≤ 6 * qM + 3 * numC := h1.2.2.1
    have mc2 : memoryCost (emitVertBucketProg ((compOfB, vBuckPairB), hN)) s1 ≤ 3 * hN := h2.2.2.1
    have mc3 : memoryCost (buildCSRFromPairs (((vBuckPairB, vBuckCurB), (vOffB, vElemB)),
        (hN, hN))) s2 ≤ 5 * hN + 8 * hN + 1 := h3.2.2.2.2.2.2.1
    have mc4 : memoryCost (assignLocIdProg (((vOffB, vElemB), locIdB), numC)) s3 ≤
        2 * numC + 2 * hN := h4.2.2.1
    have mc5 : memoryCost p5 s4 ≤ 6 * hM := h5.2.2.1
    have mc6 : memoryCost (buildCSRFromPairs (((intBuckPairB, intBuckCurB), (intOffB, intElemB)),
        (hM, intM))) s5 ≤ 5 * hM + 8 * hM + 1 := le_trans h6.2.2.2.2.2.2.1 (by omega)
    have mc7 : memoryCost (emitQuotEpBucketProg (((qPairB, qOutBuckPairB), 0), qM)) s6 ≤ 3 * qM :=
      h7.2.2.1
    have mc8 : memoryCost (buildCSRFromPairs (((qOutBuckPairB, qOutBuckCurB),
        (qOutOffB, qOutElemB)), (hM, qM))) s7 ≤ 5 * hM + 8 * qM + 1 := h8.2.2.2.2.2.2.1
    have mc9 : memoryCost (emitQuotEpBucketProg (((qPairB, qInBuckPairB), 1), qM)) s8 ≤ 3 * qM :=
      h9.2.2.1
    have mc10 : memoryCost (buildCSRFromPairs (((qInBuckPairB, qInBuckCurB),
        (qInOffB, qInElemB)), (hM, qM))) s9 ≤ 5 * hM + 8 * qM + 1 := h10.2.2.2.2.2.2.1
    exact buckets_cost_sum mc1 mc2 mc3 mc4 mc5 mc6 mc7 mc8 mc9 mc10

theorem isolatedBuildBucketsProg_realizes :
    Realizes .exact isolatedBuildBucketsProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))))
      (WordEncoding.encode (α := ℕ)) isolatedBuildBucketsSafe (fun _ _ => 0) := by
  unfold isolatedBuildBucketsProg
  realize [labelCactusCycProg_realizes, emitVertBucketProg_realizes, buildCSRFromPairs_realizes,
    assignLocIdProg_realizes, emitIntBucketProg_realizes, emitQuotEpBucketProg_realizes]
  all_goals (
    rcases d with ⟨⟨⟨hB, cB⟩, ⟨qpB, dB⟩⟩, ⟨⟨hN, hM⟩, ⟨numC, ⟨qM, un⟩⟩⟩⟩
    dsimp only [isolatedBuildBucketsSafe] at h ⊢
    obtain ⟨H_dir, hnl, comp, heq, hsurj, T, rfl, rfl, rfl, hscH, h2n, hlen, hlem, _,
      hfp, hfc, hfqp, hfdf, hwf, hfit, hhp, hc, hqp, ht, hp, hpe, hit⟩ := h
    first
    | exact hfit.of_le (by dsimp [isolatedBucketsSpace]; omega)
    | (have hi := isolatedBuildBuckets_internal H_dir hnl comp hscH h2n hlen hlem heq hsurj T
         (unused := un) hfp hfc hfqp hfdf hwf hfit hhp hc hqp ht hp hpe hit
       first
       | exact hi.h1_safe | exact hi.h2_safe
       | exact hi.h3_safe.1 | exact hi.h3_safe.2.2.2.2.2
       | exact hi.h4_safe | exact hi.h5_safe
       | exact hi.h6_safe.1 | exact hi.h6_safe.2.1
       | exact hi.h6_safe.2.2.2.2.1 | exact hi.h6_safe.2.2.2.2.2
       | exact hi.h7_safe
       | exact hi.h8_safe.1 | exact hi.h8_safe.2.2.2.2.2
       | exact hi.h9_safe
       | exact hi.h10_safe.1 | exact hi.h10_safe.2.2.2.2.2))

theorem isolatedBuildBucketsProg_spec (H_dir : MultiDigraph)
    (hnl : ∀ e, H_dir.src e ≠ H_dir.dst e) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (hscH : H_dir.IsStronglyConnected)
    (h2num : 2 ≤ numC) (hle_n : numC ≤ H_dir.n) (hle_m : numC ≤ H_dir.m)
    (heq : ∀ x y : Fin H_dir.n, comp x = comp y ↔ (H_dir.toMultiGraph hnl).ThreeEdgeConn x y)
    (hsurj : Function.Surjective comp)
    (T : DFSTree ((quotDigraphOf H_dir comp).toMultiGraph
      (isQuotientGraph_quotDigraphOf (hnl := hnl) comp heq hsurj).no_loop))
    {w hPairB compOfB qPairB dfsBase : ℕ} {s : Memory.State}
    (hfr_p : hPairB + 2 * H_dir.m ≤ s.frontier) (hfr_c : compOfB + H_dir.n ≤ s.frontier)
    (hfr_qp : qPairB + 2 * (quotDigraphOf H_dir comp).m ≤ s.frontier)
    (hfr_dfs : dfsBase + 7 * numC + (quotDigraphOf H_dir comp).m ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hfit : Fits w (s.frontier + isolatedBucketsSpace H_dir.n H_dir.m numC
      (quotDigraphOf H_dir comp).m + 6))
    (hhp : MultiPairsAt H_dir hPairB s.mem)
    (hcomp : ∀ x : Fin H_dir.n, s.mem (compOfB + x.val) = (comp x).val)
    (hqp : MultiPairsAt (quotDigraphOf H_dir comp) qPairB s.mem)
    (htin : ∀ v : Fin (quotDigraphOf H_dir comp).n, s.mem (dfsBase + 2 * numC + v.val) = T.tin v)
    (hpar : ∀ v : Fin (quotDigraphOf H_dir comp).n,
      s.mem (dfsBase + 4 * numC + v.val) = (T.parent v).val)
    (hpe : ∀ v : Fin (quotDigraphOf H_dir comp).n, v ≠ T.root →
      s.mem (dfsBase + 5 * numC + v.val) = (T.parentEdge v).val)
    (hit : ∀ e : Fin (quotDigraphOf H_dir comp).m,
      (s.mem (dfsBase + 7 * numC + e.val) = 1 ↔ T.IsTreeEdge e) ∧
      s.mem (dfsBase + 7 * numC + e.val) ≤ 1) :
    let Q_dir := quotDigraphOf H_dir comp
    let hQ := isQuotientGraph_quotDigraphOf (hnl := hnl) comp heq hsurj
    let hN := H_dir.n; let hM := H_dir.m; let qM := Q_dir.m
    let base2 := s.frontier
    let cycIdB := base2
    let vOffB := cycIdB + qM + 3 * hN
    let vElemB := vOffB + hN + 1
    let locIdB := vElemB + hN
    let intOffB := locIdB + hN + 3 * hM
    let intElemB := intOffB + hM + 1
    let qOutOffB := intElemB + hM + 2 * qM + hM
    let qOutElemB := qOutOffB + hM + 1
    let qInOffB := qOutElemB + qM + 2 * qM + hM
    let qInElemB := qInOffB + hM + 1
    let prog := isolatedBuildBucketsProg
      (((hPairB, compOfB), (qPairB, dfsBase)), ((hN, hM), (numC, (qM, 0))))
    let t := (Memory.spec 0).clientState s prog
    isolatedBuildBucketsSafe w
      (((hPairB, compOfB), (qPairB, dfsBase)), ((hN, hM), (numC, (qM, 0)))) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 18 * hN + 29 * hM + 28 * qM + 5 * numC + 5 ∧
    (Memory.spec 0).clientResult s prog = base2 ∧
    t.frontier = base2 + isolatedBucketsSpace hN hM numC qM ∧
    (∀ q : Fin qM, t.mem (cycIdB + q.val) =
      (cactusCycId (isTwoEdgeConnected_toMultiGraph hQ.no_loop (hQ.stronglyConnected hscH))
        (hQ.threeEdgeConn_trivial hscH) T q).val) ∧
    CSRAt (adjFromPairs hN (vBuckPairs H_dir comp hle_n)) vOffB vElemB t.mem ∧
    (∀ x : Fin hN, t.mem (locIdB + x.val) = (compVertsOf H_dir comp (comp x)).idxOf x) ∧
    CSRAt (adjFromPairs hM (intBuckPairs H_dir comp hle_m)) intOffB intElemB t.mem ∧
    CSRAt (adjFromPairs hM (qOutBuckPairs Q_dir hle_m (quotEdgesOf_length_le H_dir comp)))
      qOutOffB qOutElemB t.mem ∧
    CSRAt (adjFromPairs hM (qInBuckPairs Q_dir hle_m (quotEdgesOf_length_le H_dir comp)))
      qInOffB qInElemB t.mem ∧
    (∀ a < base2, t.mem a = s.mem a) := by
  have hi := isolatedBuildBuckets_internal H_dir hnl comp hscH h2num hle_n hle_m heq hsurj T
    (unused := 0) hfr_p hfr_c hfr_qp hfr_dfs hwf hfit hhp hcomp hqp htin hpar hpe hit
  exact ⟨⟨H_dir, hnl, comp, heq, hsurj, T, rfl, rfl, rfl, hscH, h2num, hle_n, hle_m,
      quotEdgesOf_length_le H_dir comp, hfr_p, hfr_c, hfr_qp, hfr_dfs, hwf, hfit,
      hhp, hcomp, hqp, htin, hpar, hpe, hit⟩,
    hi.hvh, hi.hmc, hi.hres, hi.hfr, hi.hcyc, hi.hcsrV, hi.hloc, hi.hcsrI, hi.hcsrO, hi.hcsrIn,
    hi.hpres⟩


end Papers.arxiv_2605_13074
