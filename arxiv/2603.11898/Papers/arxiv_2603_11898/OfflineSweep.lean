module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Frank Staals, "On
   strictly output sensitive color frequency reporting", arXiv:2603.11898,
   https://arxiv.org/abs/2603.11898, DOI: https://doi.org/10.46298/dmtcs.17715. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11898.OfflineSweep2D
public import Papers.arxiv_2603_11898.TradeoffStructure

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6: Low-Space Offline Dominance Sweep (`lem:dominanceOfflineSweep`)

Formalizes Theorem `lem:dominanceOfflineSweep` (`main.tex:942-962`) of Glazenburg and Staals for
every dimension `d = m + 2 ≥ 2`, combining the `O(n + m_q)`-space 2D sweep (`OfflineSweep2D.lean`)
with the higher-dimensional `O_d(n (s log_s n)^{d - 2} + m_q)`-space sweep (`sweepHighDim`).

## Main definitions

* `highDimStackSpace`, `queryHighDimStack`, `HighDimStackValid`, `sweepHighDim`,
  `dominanceOfflineSweepHighDim`, `dominanceOfflineSweep`.
* `offlineSpaceConst`, `offlineBuildConst`, `offlineQ0Const`, `offlineQ1Const`.

## Main results

* `lemma_dominanceOfflineSweep_weighted` (`lem:dominanceOfflineSweep`, weighted/general-order).
* `lemma_dominanceOfflineSweep` (`lem:dominanceOfflineSweep`, unweighted `ℝ^d`, `d = m + 2 ≥ 2`).
-/

public section

namespace Papers.arxiv_2603_11898

/-! ### Part 2: Higher-Dimensional Offline Dominance Sweep (`d = m_dim + 3 ≥ 3`) -/

/-- Live space of an active stack of optional `(m_dim + 2)`-dimensional dominance structures. -/
@[expose] public def highDimStackSpace {m_dim φ : ℕ} {α W : Type*} :
    List (Option (DominanceDS m_dim φ α W)) → ℕ
  | [] => 0
  | none :: rest => 1 + highDimStackSpace rest
  | some ds :: rest => ds.size + 1 + highDimStackSpace rest

/-- Query an active stack of optional `(m_dim + 2)`-dimensional dominance structures at `qSub`
and accumulate all color weights into `acc`. -/
public def queryHighDimStack {m_dim φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (qSub : DominanceQuery (m_dim + 2) α) :
    List (Option (DominanceDS m_dim φ α W)) → ColorAcc φ W → Timed (ColorAcc φ W)
  | [], acc => ⟨acc, 1⟩
  | none :: rest, acc =>
    let r := queryHighDimStack qSub rest acc
    ⟨r.val, r.steps + 1⟩
  | some ds :: rest, acc =>
    let r1 := ds.query qSub
    let rAdd := acc.addList r1.val
    let rRec := queryHighDimStack qSub rest rAdd.val
    ⟨rRec.val, r1.steps + rAdd.steps + rRec.steps + 1⟩

/-- Validity invariant for an active stack of optional `(m_dim + 2)`-dimensional structures. -/
@[expose] public def HighDimStackValid {m_dim φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (s Nmax : ℕ) :
    List (Option (DominanceDS m_dim φ α W)) → List (PointSet (m_dim + 2) φ α W) → Prop
  | [], [] => True
  | none :: rest, [] :: restP => HighDimStackValid s Nmax rest restP
  | some ds :: rest, P :: restP =>
      1 ≤ P.length ∧ P.length ≤ Nmax ∧
      ds.size ≤ 36 * 6 ^ m_dim * (s * (Nat.clog s (max 1 Nmax) + 1)) ^ (m_dim + 1) * P.length ∧
      (∀ q : DominanceQuery (m_dim + 2) α,
        CorrectReport P q.contains (ds.query q).val ∧
        (ds.query q).steps ≤
          domQ0 s Nmax m_dim + domQ1 s Nmax m_dim * outputComplexity P q.contains) ∧
      HighDimStackValid s Nmax rest restP
  | _, _ => False

private theorem queryHighDimStack_spec {m_dim φ : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W] (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (s Nmax : ℕ) (qSub : DominanceQuery (m_dim + 2) α) :
    ∀ (st : List (Option (DominanceDS m_dim φ α W))) (ps : List (PointSet (m_dim + 2) φ α W)),
      HighDimStackValid s Nmax st ps →
      ∀ (acc : ColorAcc φ W), acc.Valid →
        let r := queryHighDimStack qSub st acc
        let k := outputComplexity ps.flatten qSub.contains
        r.val.Valid ∧
          (∀ c : Fin φ, r.val.totals c = acc.totals c + colorWeight ps.flatten qSub.contains c) ∧
          r.steps ≤ st.length * (domQ0 s Nmax m_dim + 2) +
            st.length * (domQ1 s Nmax m_dim + 1) * k + 1 := by
  intro st
  induction st with
  | nil =>
    intro ps hv acc hacc
    cases ps with
    | nil =>
      exact ⟨hacc, fun c ↦ by simp [queryHighDimStack, colorWeight_nil],
        by simp [queryHighDimStack]⟩
    | cons _ _ => exact False.elim hv
  | cons opt rest ih =>
    intro ps hv acc hacc
    cases ps with
    | nil => cases opt <;> exact False.elim hv
    | cons P restP =>
      cases opt with
      | none =>
        cases P with
        | cons _ _ => exact False.elim hv
        | nil =>
          obtain ⟨hv', htot', hst'⟩ := ih restP hv acc hacc
          refine ⟨hv', fun c ↦ by simpa [queryHighDimStack] using htot' c, ?_⟩
          simp only [queryHighDimStack, List.flatten_cons, List.nil_append, List.length_cons]
          have hm1 : (rest.length + 1) * (domQ0 s Nmax m_dim + 2) =
              rest.length * (domQ0 s Nmax m_dim + 2) + (domQ0 s Nmax m_dim + 2) := by ring
          have hm2 : (rest.length + 1) * (domQ1 s Nmax m_dim + 1) *
              outputComplexity restP.flatten qSub.contains =
              rest.length * (domQ1 s Nmax m_dim + 1) *
                outputComplexity restP.flatten qSub.contains +
              (domQ1 s Nmax m_dim + 1) * outputComplexity restP.flatten qSub.contains := by ring
          omega
      | some ds =>
        obtain ⟨_, _, _, hqds, hv_rest⟩ := hv
        obtain ⟨hcorr1, hst1⟩ := hqds qSub
        obtain ⟨hv1, htot1, hadd_st⟩ := ColorAcc.addList_spec hzero hacc (ds.query qSub).val
        obtain ⟨hv2, htot2, hst2⟩ := ih restP hv_rest _ hv1
        have hflat : (P :: restP).flatten = P ++ restP.flatten := rfl
        have hkP_le : outputComplexity P qSub.contains ≤
            outputComplexity (P :: restP).flatten qSub.contains := by
          apply outputComplexity_le_of_colorWeight_imp
          intro c hc h0; rw [hflat, colorWeight_append] at h0; exact hc (hzero _ _ h0).1
        have hkR_le : outputComplexity restP.flatten qSub.contains ≤
            outputComplexity (P :: restP).flatten qSub.contains := by
          apply outputComplexity_le_of_colorWeight_imp
          intro c hc h0; rw [hflat, colorWeight_append] at h0; exact hc (hzero _ _ h0).2
        refine ⟨hv2, fun c ↦ ?_, ?_⟩
        · simp only [queryHighDimStack]
          rw [htot2 c, htot1 c, hcorr1.sum_filter_eq c, hflat, colorWeight_append, add_assoc]
        · simp only [queryHighDimStack, List.length_cons]
          rw [hadd_st, hcorr1.length_eq]
          have hmP := Nat.mul_le_mul_left (domQ1 s Nmax m_dim) hkP_le
          have hmR := Nat.mul_le_mul_left (rest.length * (domQ1 s Nmax m_dim + 1)) hkR_le
          have hE1 : (rest.length + 1) * (domQ0 s Nmax m_dim + 2) =
              rest.length * (domQ0 s Nmax m_dim + 2) + (domQ0 s Nmax m_dim + 2) := by ring
          have hE2 : (rest.length + 1) * (domQ1 s Nmax m_dim + 1) *
              outputComplexity (P :: restP).flatten qSub.contains =
              rest.length * (domQ1 s Nmax m_dim + 1) *
                outputComplexity (P :: restP).flatten qSub.contains +
              domQ1 s Nmax m_dim * outputComplexity (P :: restP).flatten qSub.contains +
              outputComplexity (P :: restP).flatten qSub.contains := by ring
          omega

/-- Left-to-right streaming offline dominance sweep for `d = m_dim + 3 ≥ 3`, building an optional
`DominanceDS m_dim` (`none` when `prefAcc = []`) upon entering each strip and destroying it on
exit. -/
public def sweepHighDim {m_dim φ n' : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (s : ℕ) (origColor : Array (Fin φ))
    (buckets : Array (List (ℕ × DominanceQuery (m_dim + 3) α))) :
    SweepSkel α (ColoredPoint (m_dim + 3) n' α W) →
      List (Option (DominanceDS m_dim n' α W)) → PointSet (m_dim + 3) n' α W → ℕ →
      StreamRun (List (ℕ × List (Fin φ × W)))
  | .empty, _, _, curSpace => ⟨[], 1, curSpace⟩
  | .xLeaf lid _ pts, stack, _, curSpace =>
    let proj := pts.map ColoredPoint.dropHead
    let rDs := DominanceDS.buildTimed m_dim s proj
    let stack' := some rDs.val :: stack
    let leafSpace := curSpace + rDs.val.size + 1
    let b := buckets[lid]?.getD []
    let rAns := answerBucket origColor leafSpace
      (fun q acc ↦ queryHighDimStack q.dropHead stack' acc) b
    ⟨rAns.trace, pts.length + rDs.steps + rAns.steps + 2, rAns.peakSpace⟩
  | .level root, stack, _, curSpace =>
    let r := sweepHighDim s origColor buckets root stack [] curSpace
    ⟨r.trace, r.steps + 1, r.peakSpace⟩
  | .router _ l r, stack, prefAcc, curSpace =>
    let rL := sweepHighDim s origColor buckets l stack prefAcc curSpace
    let lPts := l.points
    let prefR := prefAcc ++ lPts
    let transSpace := curSpace + prefAcc.length + lPts.length + 1
    let rR := sweepHighDim s origColor buckets r stack prefR (curSpace + lPts.length)
    ⟨rL.trace ++ rR.trace,
      rL.steps + prefAcc.length + l.size + rR.steps + 2,
      max (max rL.peakSpace transSpace) rR.peakSpace⟩
  | .strip _ child, stack, prefAcc, curSpace =>
    match prefAcc with
    | [] =>
      let rCh := sweepHighDim s origColor buckets child (none :: stack) [] (curSpace + 1)
      ⟨rCh.trace, rCh.steps + 2, rCh.peakSpace⟩
    | p :: ps =>
      let proj := (p :: ps).map ColoredPoint.dropHead
      let rDs := DominanceDS.buildTimed m_dim s proj
      let rCh := sweepHighDim s origColor buckets child (some rDs.val :: stack) []
        (curSpace + rDs.val.size + 1)
      ⟨rCh.trace, (p :: ps).length + rDs.steps + rCh.steps + 2, rCh.peakSpace⟩

/-- Mutual correctness, peak-space, and step-bound theorem for `sweepHighDim` (`d = m_dim + 3`). -/
private theorem sweepHighDim_spec {m_dim φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (P : PointSet (m_dim + 3) φ α W) (cp : CompressedPointSet (m_dim + 3) φ α W)
    (hcomp : ∀ q : DominanceQuery (m_dim + 3) α,
      outputComplexity cp.points q.contains = outputComplexity P q.contains ∧
      ∀ out : List (Fin cp.numColors × W),
        CorrectReport cp.points q.contains out →
        CorrectReport P q.contains (decompressReport cp.origColor out).val ∧
        (decompressReport cp.origColor out).steps = outputComplexity P q.contains + 1)
    (rootSkel : SweepSkel α (ColoredPoint (m_dim + 3) cp.numColors α W))
    (hroot_perm : rootSkel.points.Perm cp.points)
    (buckets : Array (List (ℕ × DominanceQuery (m_dim + 3) α)))
    (numLeaves s maxDepth baseSpace : ℕ) (hs : 2 ≤ s)
    (hB_sz : buckets.size = numLeaves)
    (hB_rt : ∀ (lid : Fin numLeaves) (b : List (ℕ × DominanceQuery (m_dim + 3) α))
      (e : ℕ × DominanceQuery (m_dim + 3) α),
      buckets[lid.val]? = some b → e ∈ b →
        (routeSweepQuery rootSkel (e.2.corner 0)).val = some lid.val)
    (nd : SweepSkel α (ColoredPoint (m_dim + 3) cp.numColors α W)) :
    let N := cp.points.length
    let L := Nat.clog s (max 1 N) + 1
    let G := max 1 (Nat.clog 2 (max 1 N))
    let Ssub := 36 * 6 ^ m_dim * (s * L) ^ (m_dim + 1)
    let Bsub := 610 * 6 ^ m_dim * (s * L) ^ (m_dim + 1) * G + 10
    let Q0 := (maxDepth + 1) * (domQ0 s N m_dim + 2) + 5
    let Q1 := (maxDepth + 1) * (domQ1 s N m_dim + 1) + 3
    let maxPeak := baseSpace + (Ssub + 2) * N + maxDepth + 4
    -- Part 1: `ValidTree`
    (∀ {depth id0 id1 : ℕ}, depth ≤ maxDepth → id1 ≤ numLeaves →
      nd.ValidTree (fun p ↦ p.coord 0) s depth id0 id1 →
      ∀ (stack : List (Option (DominanceDS m_dim cp.numColors α W)))
        (stackPts : List (PointSet (m_dim + 2) cp.numColors α W))
        (ancPts rightPts : PointSet (m_dim + 3) cp.numColors α W)
        (activePref curSpace : ℕ),
        HighDimStackValid s N stack stackPts →
        stackPts.flatten.Perm (ancPts.map ColoredPoint.dropHead) →
        (ancPts ++ nd.points ++ rightPts).Perm rootSkel.points →
        (∀ p ∈ ancPts, ∀ u ∈ nd.points, p.coord 0 < u.coord 0) →
        (∀ qx lid, id0 ≤ lid → lid < id1 →
          (routeSweepQuery rootSkel qx).val = some lid →
          (routeSweepQuery nd qx).val = some lid ∧ ∀ p ∈ rightPts, qx < p.coord 0) →
        stack.length + depth ≤ maxDepth →
        highDimStackSpace stack ≤ Ssub * ancPts.length + stack.length →
        activePref ≤ ancPts.length →
        curSpace ≤ baseSpace + highDimStackSpace stack + activePref →
        let r := sweepHighDim s cp.origColor buckets nd stack [] curSpace
        let bs := sliceBuckets buckets id0 id1
        r.trace.map Prod.fst = bs.map Prod.fst ∧
          (∀ e ∈ bs, ∃ out, (e.1, out) ∈ r.trace ∧ CorrectReport P e.2.contains out) ∧
          r.peakSpace ≤ maxPeak ∧
          r.steps ≤ (depth * (4 * s) + 1) * Bsub * nd.points.length + 10 * nd.nodeCount +
            bs.length * Q0 + Q1 * (bs.map fun e ↦ outputComplexity P e.2.contains).sum) ∧
    -- Part 2: `ValidRouter`
    (∀ {depth rtH strips id0 id1 : ℕ}, depth + 1 ≤ maxDepth →
      id1 ≤ numLeaves →
      nd.ValidRouter (fun p ↦ p.coord 0) s depth rtH strips id0 id1 →
      ∀ (stack : List (Option (DominanceDS m_dim cp.numColors α W)))
        (stackPts : List (PointSet (m_dim + 2) cp.numColors α W))
        (ancPts prefAcc rightPts : PointSet (m_dim + 3) cp.numColors α W)
        (activePref curSpace M_lvl : ℕ),
        HighDimStackValid s N stack stackPts →
        stackPts.flatten.Perm (ancPts.map ColoredPoint.dropHead) →
        (ancPts ++ prefAcc ++ nd.points ++ rightPts).Perm rootSkel.points →
        (∀ p ∈ ancPts, ∀ u ∈ prefAcc ++ nd.points, p.coord 0 < u.coord 0) →
        (∀ p ∈ prefAcc, ∀ u ∈ nd.points, p.coord 0 < u.coord 0) →
        (∀ qx lid, id0 ≤ lid → lid < id1 →
          (routeSweepQuery rootSkel qx).val = some lid →
          (routeSweepQuery nd qx).val = some lid ∧ ∀ p ∈ rightPts, qx < p.coord 0) →
        prefAcc.length + nd.points.length ≤ M_lvl →
        stack.length + depth + 1 ≤ maxDepth →
        highDimStackSpace stack ≤ Ssub * ancPts.length + stack.length →
        activePref ≤ ancPts.length →
        curSpace ≤ baseSpace + highDimStackSpace stack + activePref + prefAcc.length →
        let r := sweepHighDim s cp.origColor buckets nd stack prefAcc curSpace
        let bs := sliceBuckets buckets id0 id1
        r.trace.map Prod.fst = bs.map Prod.fst ∧
          (∀ e ∈ bs, ∃ out, (e.1, out) ∈ r.trace ∧ CorrectReport P e.2.contains out) ∧
          r.peakSpace ≤ maxPeak ∧
          r.steps ≤ (2 * strips - 1) * Bsub * M_lvl +
            (depth * (4 * s) + 1) * Bsub * nd.points.length + 10 * nd.nodeCount +
            bs.length * Q0 + Q1 * (bs.map fun e ↦ outputComplexity P e.2.contains).sum) := by
  dsimp only
  set N := cp.points.length
  set L := Nat.clog s (max 1 N) + 1
  set G := max 1 (Nat.clog 2 (max 1 N))
  set Ssub := 36 * 6 ^ m_dim * (s * L) ^ (m_dim + 1)
  set Bsub := 610 * 6 ^ m_dim * (s * L) ^ (m_dim + 1) * G + 10
  set Q0 := (maxDepth + 1) * (domQ0 s N m_dim + 2) + 5
  set Q1 := (maxDepth + 1) * (domQ1 s N m_dim + 1) + 3
  set maxPeak := baseSpace + (Ssub + 2) * N + maxDepth + 4
  have hN_eq : rootSkel.points.length = N := hroot_perm.length_eq
  induction nd with
  | empty =>
    refine ⟨fun {depth id0 id1} _ _ hval stack stackPts ancPts rightPts activePref curSpace
        _ _ hperm _ _ hstLen hsp hactP hcur ↦ ?_, fun _ _ hval ↦ False.elim hval⟩
    have hval := hval.empty_eq; subst hval
    have hancN : ancPts.length ≤ N := by
      have hl := hperm.length_eq
      simp only [SweepSkel.points_empty, List.length_append, List.length_nil] at hl; omega
    have hmul : Ssub * ancPts.length ≤ Ssub * N := Nat.mul_le_mul_left Ssub hancN
    have hdist : (Ssub + 2) * N = Ssub * N + 2 * N := by ring
    refine ⟨by simp [sweepHighDim, sliceBuckets_self], fun _ h ↦ by simp [sliceBuckets_self] at h,
      by simp only [sweepHighDim, maxPeak]; omega,
      by simp only [sweepHighDim, SweepSkel.nodeCount_empty]; omega⟩
  | xLeaf lid x0 pts =>
    refine ⟨fun {depth id0 id1} hdepth hid1 hval stack stackPts ancPts rightPts activePref curSpace
        hstV hstP hperm hanc_lt hrt_in hstLen hsp hactP hcur ↦ ?_,
      fun _ _ hval ↦ False.elim hval⟩
    obtain ⟨rfl, rfl, hpts_ne, hpts_key⟩ := hval
    have hpts_pos : 1 ≤ pts.length := List.length_pos_of_ne_nil hpts_ne
    have htotN : ancPts.length + pts.length ≤ N := by
      have hl := hperm.length_eq
      simp only [SweepSkel.points_xLeaf, List.length_append] at hl; omega
    have hproj_len : (pts.map ColoredPoint.dropHead).length = pts.length := List.length_map _
    obtain ⟨hds_sz, hds_st, hds_q⟩ :=
      DominanceDS.buildTimed_spec m_dim hzero s hs N (pts.map ColoredPoint.dropHead) (by omega)
    rw [hproj_len, max_eq_right hpts_pos] at hds_sz hds_st
    set rDs := DominanceDS.buildTimed m_dim s (pts.map ColoredPoint.dropHead)
    set stack' := some rDs.val :: stack
    have hds_sz' : rDs.val.size ≤ Ssub * pts.length := hds_sz
    have hstV' : HighDimStackValid s N stack' (pts.map ColoredPoint.dropHead :: stackPts) :=
      ⟨by omega, by omega, by rw [hproj_len]; exact hds_sz, hds_q, hstV⟩
    have hleaf_pk : curSpace + rDs.val.size + 1 ≤ maxPeak := by
      have hmul : Ssub * ancPts.length + Ssub * pts.length ≤ Ssub * N := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left Ssub htotN
      have hdist : (Ssub + 2) * N = Ssub * N + 2 * N := by ring
      dsimp only [maxPeak]
      omega
    have hid_lt : lid < buckets.size := by omega
    have hb_eq : buckets[lid]?.getD [] = sliceBuckets buckets lid (lid + 1) := by
      rw [Array.getElem?_eq_getElem hid_lt, Option.getD_some, sliceBuckets_succ buckets lid hid_lt]
    have hsolve : ∀ e ∈ sliceBuckets buckets lid (lid + 1),
        let r := queryHighDimStack e.2.dropHead stack' (ColorAcc.empty cp.numColors W)
        r.val.Valid ∧
        (∀ c : Fin cp.numColors, r.val.totals c = colorWeight cp.points e.2.contains c) ∧
        r.steps ≤ (Q0 - 4) + (Q1 - 3) * outputComplexity cp.points e.2.contains := by
      intro e he
      have hgetB : buckets[lid]? = some buckets[lid] := Array.getElem?_eq_getElem hid_lt
      have he_b : e ∈ buckets[lid] := by rwa [sliceBuckets_succ buckets lid hid_lt] at he
      have hrt_e : (routeSweepQuery rootSkel (e.2.corner 0)).val = some lid :=
        hB_rt ⟨lid, by omega⟩ buckets[lid] e hgetB he_b
      obtain ⟨hrt_leaf, hright_gt⟩ := hrt_in (e.2.corner 0) lid le_rfl (by omega) hrt_e
      obtain ⟨hx0_le, _⟩ := routeSweepQuery_xLeaf hrt_leaf
      obtain ⟨hv_q, htot_q, hst_q⟩ := queryHighDimStack_spec hzero s N e.2.dropHead stack'
        (pts.map ColoredPoint.dropHead :: stackPts) hstV' (ColorAcc.empty cp.numColors W)
        (ColorAcc.valid_empty _ _)
      have hcw_all : ∀ c : Fin cp.numColors,
          colorWeight (pts.map ColoredPoint.dropHead :: stackPts).flatten e.2.dropHead.contains c =
            colorWeight cp.points e.2.contains c := by
        intro c
        have hfp : (pts.map ColoredPoint.dropHead :: stackPts).flatten.Perm
            ((pts ++ ancPts).map ColoredPoint.dropHead) := by
          rw [List.flatten_cons, List.map_append]; exact hstP.append_left _
        rw [colorWeight_perm hfp]
        have hle_pa : ∀ p ∈ pts ++ ancPts, p.coord 0 ≤ e.2.corner 0 := by
          intro p hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · have hp_eq : p.coord 0 = x0 := hpts_key p hp1
            rw [hp_eq]; exact hx0_le
          · obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hpts_ne
            have hu_eq : u.coord 0 = x0 := hpts_key u hu
            exact le_trans (le_of_lt (hanc_lt p hp2 u hu)) (by rw [hu_eq]; exact hx0_le)
        rw [colorWeight_map_dropHead (pts ++ ancPts) e.2 hle_pa c]
        have hright0 : colorWeight rightPts e.2.contains c = 0 := by
          apply colorWeight_eq_zero_of_forall_not
          intro p hp hqp
          exact not_lt_of_ge (hqp 0) (hright_gt p hp)
        have hperm_cp : (ancPts ++ pts ++ rightPts).Perm cp.points := hperm.trans hroot_perm
        rw [← colorWeight_perm hperm_cp, colorWeight_append, colorWeight_append, hright0, add_zero,
          colorWeight_append, add_comm]
      have hk_all : outputComplexity (pts.map ColoredPoint.dropHead :: stackPts).flatten
            e.2.dropHead.contains = outputComplexity cp.points e.2.contains :=
        outputComplexity_congr_colorWeight hcw_all
      refine ⟨hv_q, fun c ↦ by rw [htot_q c, hcw_all c]; simp, ?_⟩
      rw [hk_all] at hst_q
      have hlen' : stack'.length ≤ maxDepth + 1 := by simp only [stack', List.length_cons]; omega
      have hm1 := Nat.mul_le_mul_right (domQ0 s N m_dim + 2) hlen'
      have hm2 := Nat.mul_le_mul_right (outputComplexity cp.points e.2.contains)
        (Nat.mul_le_mul_right (domQ1 s N m_dim + 1) hlen')
      have hQ1_sub : Q1 - 3 = (maxDepth + 1) * (domQ1 s N m_dim + 1) := by dsimp only [Q1]; omega
      rw [hQ1_sub]
      dsimp only [Q0] at hst_q ⊢
      omega
    obtain ⟨hfst_a, hpk_a, hst_a, hcorr_a⟩ := answerBucket_spec P DominanceQuery.contains cp hcomp
      (curSpace + rDs.val.size + 1) (Q0 - 4) (Q1 - 3)
      (fun q acc ↦ queryHighDimStack q.dropHead stack' acc)
      (sliceBuckets buckets lid (lid + 1)) hsolve
    simp only [sweepHighDim, hb_eq]
    refine ⟨hfst_a, hcorr_a, by rw [hpk_a]; exact hleaf_pk, ?_⟩
    have hQ0_eq : Q0 - 4 + 4 = Q0 := Nat.sub_add_cancel (by dsimp only [Q0]; omega)
    have hQ1_eq : Q1 - 3 + 3 = Q1 := Nat.sub_add_cancel (by dsimp only [Q1]; omega)
    rw [hQ0_eq, hQ1_eq] at hst_a
    have hB_le : pts.length + rDs.steps ≤ Bsub * pts.length := by
      have hds_st' : rDs.steps ≤ 610 * 6 ^ m_dim * (s * L) ^ (m_dim + 1) * G * pts.length := hds_st
      have hdist : Bsub * pts.length =
          610 * 6 ^ m_dim * (s * L) ^ (m_dim + 1) * G * pts.length + 10 * pts.length := by
        dsimp only [Bsub]; ring
      omega
    have hB_dep : Bsub * pts.length ≤ (depth * (4 * s) + 1) * Bsub * pts.length := by
      have := Nat.le_mul_of_pos_left (Bsub * pts.length) (Nat.succ_pos (depth * (4 * s)))
      simpa [Nat.mul_assoc] using this
    simp only [SweepSkel.points_xLeaf, SweepSkel.nodeCount_xLeaf]
    change pts.length + rDs.steps +
      (answerBucket cp.origColor (curSpace + rDs.val.size + 1)
        (fun q acc ↦ queryHighDimStack q.dropHead stack' acc)
        (sliceBuckets buckets lid (lid + 1))).steps + 2 ≤ _
    omega
  | level root ih =>
    refine ⟨fun {depth id0 id1} hdepth hid1 hval stack stackPts ancPts rightPts activePref curSpace
        hstV hstP hperm hanc_lt hrt_in hstLen hsp hactP hcur ↦ ?_,
      fun _ _ hval ↦ False.elim hval⟩
    cases depth with
    | zero => exact False.elim hval
    | succ d =>
      obtain ⟨rtH, strips, hst2, hst2s, _, hrtVal⟩ := hval
      have hperm' : (ancPts ++ [] ++ root.points ++ rightPts).Perm rootSkel.points := by
        simpa using hperm
      obtain ⟨hfst, hcorr, hpk, hst⟩ := ih.2 hdepth hid1 hrtVal stack stackPts ancPts []
        rightPts activePref curSpace root.points.length hstV hstP hperm'
        (by simpa using hanc_lt) (fun _ h ↦ by cases h)
        (fun qx lid h1 h2 hr ↦
          let ⟨hlev, hrg⟩ := hrt_in qx lid h1 h2 hr
          ⟨routeSweepQuery_level.symm.trans hlev, hrg⟩)
        (by simp) (by omega) hsp hactP (by simpa using hcur)
      simp only [sweepHighDim, SweepSkel.points_level, SweepSkel.nodeCount_level]
      refine ⟨hfst, hcorr, hpk, ?_⟩
      have hcoeff : (2 * strips - 1) + (d * (4 * s) + 1) ≤ (d + 1) * (4 * s) + 1 := by
        have hmul : (d + 1) * (4 * s) = d * (4 * s) + 4 * s := by ring
        omega
      have hcomb : (2 * strips - 1) * Bsub * root.points.length +
            (d * (4 * s) + 1) * Bsub * root.points.length ≤
          ((d + 1) * (4 * s) + 1) * Bsub * root.points.length := by
        have hdist : (2 * strips - 1) * Bsub * root.points.length +
            (d * (4 * s) + 1) * Bsub * root.points.length =
            ((2 * strips - 1) + (d * (4 * s) + 1)) * (Bsub * root.points.length) := by ring
        have hmul := Nat.mul_le_mul_right (Bsub * root.points.length) hcoeff
        have hassoc : ((d + 1) * (4 * s) + 1) * (Bsub * root.points.length) =
            ((d + 1) * (4 * s) + 1) * Bsub * root.points.length := by ring
        omega
      omega
  | strip minX child ih =>
    refine ⟨fun _ _ hval ↦ False.elim hval,
      fun {depth rtH strips id0 id1} hdepth hid1 hval stack stackPts ancPts prefAcc rightPts
        activePref curSpace M_lvl hstV hstP hperm hanc_lt hpref_lt hrt_in hMlvl hstLen hsp
        hactP hcur ↦ ?_⟩
    obtain ⟨rfl, rfl, hchVal, _, _, _⟩ := hval
    have hrt_in' : ∀ qx lid, id0 ≤ lid → lid < id1 →
        (routeSweepQuery rootSkel qx).val = some lid →
        (routeSweepQuery child qx).val = some lid ∧ ∀ p ∈ rightPts, qx < p.coord 0 := by
      intro qx lid h1 h2 hr
      obtain ⟨hstr, hrg⟩ := hrt_in qx lid h1 h2 hr
      exact ⟨(routeSweepQuery_strip hstr).2, hrg⟩
    cases prefAcc with
    | nil =>
      have hperm' : (ancPts ++ child.points ++ rightPts).Perm rootSkel.points := by
        simpa using hperm
      obtain ⟨hfst, hcorr, hpk, hst⟩ := ih.1 (by omega) hid1 hchVal (none :: stack)
        ([] :: stackPts) ancPts rightPts activePref (curSpace + 1) hstV (by simpa using hstP)
        hperm' (by simpa using hanc_lt) hrt_in'
        (by simp only [List.length_cons]; omega)
        (by simp only [highDimStackSpace, List.length_cons]; omega) hactP
        (by simp only [highDimStackSpace, List.length_nil, add_zero] at hcur ⊢; omega)
      simp only [sweepHighDim, SweepSkel.points_strip, SweepSkel.nodeCount_strip]
      exact ⟨hfst, hcorr, hpk, by omega⟩
    | cons p ps =>
      have htotN : ancPts.length + (p :: ps).length + child.points.length ≤ N := by
        have hl := hperm.length_eq
        simp only [SweepSkel.points_strip, List.length_append] at hl; omega
      have hproj_len : ((p :: ps).map ColoredPoint.dropHead).length = (p :: ps).length :=
        List.length_map _
      have hpos : 1 ≤ (p :: ps).length := by simp
      obtain ⟨hds_sz, hds_st, hds_q⟩ :=
        DominanceDS.buildTimed_spec m_dim hzero s hs N ((p :: ps).map ColoredPoint.dropHead)
          (by omega)
      rw [hproj_len, max_eq_right hpos] at hds_sz hds_st
      set rDs := DominanceDS.buildTimed m_dim s ((p :: ps).map ColoredPoint.dropHead)
      have hds_sz' : rDs.val.size ≤ Ssub * (p :: ps).length := hds_sz
      have hstV' : HighDimStackValid s N (some rDs.val :: stack)
          ((p :: ps).map ColoredPoint.dropHead :: stackPts) :=
        ⟨by omega, by omega, by rw [hproj_len]; exact hds_sz, hds_q, hstV⟩
      have hstP' : ((p :: ps).map ColoredPoint.dropHead :: stackPts).flatten.Perm
          (((p :: ps) ++ ancPts).map ColoredPoint.dropHead) := by
        rw [List.flatten_cons, List.map_append]; exact hstP.append_left _
      have hperm' : (((p :: ps) ++ ancPts) ++ child.points ++ rightPts).Perm rootSkel.points := by
        have h1 : (((p :: ps) ++ ancPts) ++ child.points ++ rightPts).Perm
            (ancPts ++ (p :: ps) ++ child.points ++ rightPts) :=
          (List.perm_append_comm.append_right _).append_right _
        exact h1.trans (by simpa using hperm)
      have hanc_lt' : ∀ u ∈ (p :: ps) ++ ancPts, ∀ v ∈ child.points, u.coord 0 < v.coord 0 := by
        intro u hu v hv
        rcases List.mem_append.mp hu with h1 | h2
        · exact hpref_lt u h1 v hv
        · exact hanc_lt u h2 v (List.mem_append.mpr (Or.inr hv))
      have hsp' : highDimStackSpace (some rDs.val :: stack) ≤
          Ssub * ((p :: ps) ++ ancPts).length + (some rDs.val :: stack).length := by
        have h1 : highDimStackSpace (some rDs.val :: stack) =
            rDs.val.size + 1 + highDimStackSpace stack := rfl
        have h2 : Ssub * ((p :: ps) ++ ancPts).length =
            Ssub * (p :: ps).length + Ssub * ancPts.length := by
          rw [List.length_append, Nat.mul_add]
        have h3 : (some rDs.val :: stack).length = stack.length + 1 := rfl
        omega
      have hcur' : curSpace + rDs.val.size + 1 ≤
          baseSpace + highDimStackSpace (some rDs.val :: stack) + (activePref + (p :: ps).length) :=
        by simp only [highDimStackSpace]; omega
      obtain ⟨hfst, hcorr, hpk, hst⟩ := ih.1 (by omega) hid1 hchVal (some rDs.val :: stack)
        ((p :: ps).map ColoredPoint.dropHead :: stackPts) ((p :: ps) ++ ancPts) rightPts
        (activePref + (p :: ps).length) (curSpace + rDs.val.size + 1)
        hstV' hstP' hperm' hanc_lt' hrt_in' (by simp only [List.length_cons]; omega) hsp'
        (by simp only [List.length_append]; omega) hcur'
      simp only [sweepHighDim, SweepSkel.points_strip, SweepSkel.nodeCount_strip]
      refine ⟨hfst, hcorr, hpk, ?_⟩
      have hB_le : (p :: ps).length + rDs.steps ≤ Bsub * M_lvl := by
        have h1 : (p :: ps).length + rDs.steps ≤ Bsub * (p :: ps).length := by
          have hds_st' : rDs.steps ≤
              610 * 6 ^ m_dim * (s * L) ^ (m_dim + 1) * G * (p :: ps).length := hds_st
          have hdist : Bsub * (p :: ps).length =
              610 * 6 ^ m_dim * (s * L) ^ (m_dim + 1) * G * (p :: ps).length +
              10 * (p :: ps).length := by dsimp only [Bsub]; ring
          omega
        exact le_trans h1 (Nat.mul_le_mul_left Bsub (by omega))
      have hmul1 : (2 * 1 - 1) * Bsub * M_lvl = Bsub * M_lvl := by ring
      change (p :: ps).length + rDs.steps +
        (sweepHighDim s cp.origColor buckets child (some rDs.val :: stack) []
          (curSpace + rDs.val.size + 1)).steps + 2 ≤ _
      rw [hmul1]
      omega
  | router sp l r ihl ihr =>
    refine ⟨fun _ _ hval ↦ False.elim hval,
      fun {depth rtH strips id0 id1} hdepth hid1 hval stack stackPts ancPts prefAcc rightPts
        activePref curSpace M_lvl hstV hstP hperm hanc_lt hpref_lt hrt_in hMlvl hstLen hsp
        hactP hcur ↦ ?_⟩
    obtain ⟨hL, hR, sL, sR, idm, rfl, rfl, hvl, hvr, hL_lt, hR_ge, _⟩ := hval
    have hL_b := (sweepValid_bounds l).2 hvl
    have hR_b := (sweepValid_bounds r).2 hvr
    have htotN : ancPts.length + prefAcc.length + l.points.length + r.points.length ≤ N := by
      have hl := hperm.length_eq
      simp only [SweepSkel.points_router, List.length_append] at hl; omega
    have htrans_pk : curSpace + prefAcc.length + l.points.length + 1 ≤ maxPeak := by
      have hmul : Ssub * ancPts.length ≤ Ssub * N := Nat.mul_le_mul_left Ssub (by omega)
      have hdist : (Ssub + 2) * N = Ssub * N + 2 * N := by ring
      omega
    have hpermL : (ancPts ++ prefAcc ++ l.points ++ (r.points ++ rightPts)).Perm rootSkel.points :=
      by simpa [List.append_assoc] using hperm
    have hrtL : ∀ qx lid, id0 ≤ lid → lid < idm →
        (routeSweepQuery rootSkel qx).val = some lid →
        (routeSweepQuery l qx).val = some lid ∧ ∀ p ∈ r.points ++ rightPts, qx < p.coord 0 := by
      intro qx lid h1 h2 hr
      obtain ⟨hrt_nd, hrg⟩ := hrt_in qx lid h1 (lt_trans h2 hR_b.1) hr
      obtain ⟨hqx_lt, hrl⟩ := routeSweepQuery_router_left hvr h2 hrt_nd
      refine ⟨hrl, fun p hp ↦ ?_⟩
      rcases List.mem_append.mp hp with hpR | hpOut
      · exact lt_of_lt_of_le hqx_lt (hR_ge p hpR)
      · exact hrg p hpOut
    obtain ⟨hfstL, hcorrL, hpkL, hstL⟩ := ihl.2 hdepth (by omega) hvl stack stackPts ancPts prefAcc
      (r.points ++ rightPts) activePref curSpace M_lvl hstV hstP hpermL
      (fun p hp u hu ↦ hanc_lt p hp u (by
        rcases List.mem_append.mp hu with h1 | h2
        · exact List.mem_append.mpr (Or.inl h1)
        · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl h2)))))
      (fun p hp u hu ↦ hpref_lt p hp u (List.mem_append.mpr (Or.inl hu)))
      hrtL (by simp only [SweepSkel.points_router, List.length_append] at hMlvl; omega)
      hstLen hsp hactP hcur
    have hpermR : (ancPts ++ (prefAcc ++ l.points) ++ r.points ++ rightPts).Perm rootSkel.points :=
      by simpa [List.append_assoc] using hperm
    have hrtR : ∀ qx lid, idm ≤ lid → lid < id1 →
        (routeSweepQuery rootSkel qx).val = some lid →
        (routeSweepQuery r qx).val = some lid ∧ ∀ p ∈ rightPts, qx < p.coord 0 := by
      intro qx lid h1 h2 hr
      obtain ⟨hrt_nd, hrg⟩ := hrt_in qx lid (le_trans (le_of_lt hL_b.1) h1) h2 hr
      exact ⟨(routeSweepQuery_router_right hvl h1 hrt_nd).2, hrg⟩
    obtain ⟨hfstR, hcorrR, hpkR, hstR⟩ := ihr.2 hdepth hid1 hvr stack stackPts ancPts
      (prefAcc ++ l.points) rightPts activePref (curSpace + l.points.length) M_lvl hstV hstP hpermR
      (fun p hp u hu ↦ hanc_lt p hp u (by simpa [List.append_assoc] using hu))
      (fun p hp u hu ↦ by
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hpref_lt p hp1 u (List.mem_append.mpr (Or.inr hu))
        · exact lt_of_lt_of_le (hL_lt p hp2) (hR_ge u hu))
      hrtR (by simp only [SweepSkel.points_router, List.length_append] at hMlvl ⊢; omega)
      hstLen hsp hactP (by simp only [List.length_append]; omega)
    have hslice : sliceBuckets buckets id0 id1 =
        sliceBuckets buckets id0 idm ++ sliceBuckets buckets idm id1 :=
      sliceBuckets_append buckets (le_of_lt hL_b.1) (le_of_lt hR_b.1)
    simp only [sweepHighDim, hslice]
    refine ⟨by simp [hfstL, hfstR], ?_, max_le (max_le hpkL htrans_pk) hpkR, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with heL | heR
      · obtain ⟨out, hout, hcr⟩ := hcorrL e heL
        exact ⟨out, List.mem_append.mpr (Or.inl hout), hcr⟩
      · obtain ⟨out, hout, hcr⟩ := hcorrR e heR
        exact ⟨out, List.mem_append.mpr (Or.inr hout), hcr⟩
    · have hl_sz : l.size ≤ 6 * l.points.length := by
        have h1 := SweepSkel.size_eq_points_add_nodes l
        have h2 := hL_b.2.2.2.1; have h3 := hL_b.2.2.2.2; omega
      have hstri : (2 * sL - 1) + (2 * sR - 1) + 1 = 2 * (sL + sR) - 1 := by
        have := hL_b.2.1; have := hR_b.2.1; omega
      have hM_comb : (2 * sL - 1) * Bsub * M_lvl + (2 * sR - 1) * Bsub * M_lvl + Bsub * M_lvl =
          (2 * (sL + sR) - 1) * Bsub * M_lvl := by
        have h1 : (2 * sL - 1) * Bsub * M_lvl + (2 * sR - 1) * Bsub * M_lvl + Bsub * M_lvl =
            ((2 * sL - 1) + (2 * sR - 1) + 1) * (Bsub * M_lvl) := by ring
        rw [h1, hstri]; ring
      have hpref_l_le : prefAcc.length + l.size ≤ Bsub * M_lvl := by
        have h1 : prefAcc.length + l.size ≤ 7 * M_lvl := by
          simp only [SweepSkel.points_router, List.length_append] at hMlvl; omega
        have h2 : 7 * M_lvl ≤ Bsub * M_lvl :=
          Nat.mul_le_mul_right M_lvl (by dsimp only [Bsub]; omega)
        omega
      have hpts_comb : (depth * (4 * s) + 1) * Bsub * l.points.length +
            (depth * (4 * s) + 1) * Bsub * r.points.length =
          (depth * (4 * s) + 1) * Bsub * (l.points ++ r.points).length := by
        simp only [List.length_append]; ring
      have hq_comb : (sliceBuckets buckets id0 idm ++ sliceBuckets buckets idm id1).length * Q0 =
          (sliceBuckets buckets id0 idm).length * Q0 +
          (sliceBuckets buckets idm id1).length * Q0 := by
        simp only [List.length_append]; ring
      have hk_comb :
          Q1 * ((sliceBuckets buckets id0 idm ++ sliceBuckets buckets idm id1).map
            fun e ↦ outputComplexity P e.2.contains).sum =
          Q1 * ((sliceBuckets buckets id0 idm).map fun e ↦ outputComplexity P e.2.contains).sum +
          Q1 * ((sliceBuckets buckets idm id1).map
            fun e ↦ outputComplexity P e.2.contains).sum := by
        simp only [List.map_append, List.sum_append]; ring
      simp only [SweepSkel.points_router, SweepSkel.nodeCount_router]
      omega

/-- Complete `O_d(n (s log_s n)^{d - 2} + m)`-space streaming algorithm for `(m_dim + 3)`D
offline dominance queries. -/
public def dominanceOfflineSweepHighDim (m_dim : ℕ) {φ : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W] (s : ℕ) (P : PointSet (m_dim + 3) φ α W)
    (Qs : List (DominanceQuery (m_dim + 3) α)) :
    StreamRun (List (ℕ × List (Fin φ × W))) :=
  let rComp := compressColorsTimed P
  let cp := rComp.val
  let rSkel :=
    buildSweepSkelTimed (fun p : ColoredPoint (m_dim + 3) cp.numColors α W ↦ p.coord 0) s cp.points
  let skel := rSkel.val.1
  let numLeaves := rSkel.val.2
  let rDist := distributeQueriesTimed skel numLeaves
    (fun q : DominanceQuery (m_dim + 3) α ↦ q.corner 0) Qs
  let buckets := rDist.val.1
  let emptyQs := rDist.val.2
  let baseSpace :=
    (cp.points.length + cp.origColor.size + 1) + skel.size +
      (numLeaves + Qs.length + 1) + (3 * cp.numColors + 3)
  let rEmpty := streamEmptyQueries (φ := φ) (W := W) baseSpace emptyQs
  let rSweep := sweepHighDim (m_dim := m_dim) s cp.origColor buckets skel [] [] baseSpace
  ⟨rEmpty.trace ++ rSweep.trace,
    rComp.steps + rSkel.steps + rDist.steps + rEmpty.steps + rSweep.steps,
    max rEmpty.peakSpace rSweep.peakSpace⟩

/-- Unified streaming offline dominance algorithm for every dimension `d = m + 2 ≥ 2`. -/
public def dominanceOfflineSweep :
    (m : ℕ) → {φ : ℕ} → {α W : Type*} → [LinearOrder α] → [AddCommMonoid W] → [DecidableEq W] →
      ℕ → PointSet (m + 2) φ α W → List (DominanceQuery (m + 2) α) →
      StreamRun (List (ℕ × List (Fin φ × W)))
  | 0, _, _, _, _, _, _, s, P, Qs => dominanceOfflineSweep2D s P Qs
  | m_dim + 1, _, _, _, _, _, _, s, P, Qs => dominanceOfflineSweepHighDim m_dim s P Qs

/-! ### Real-Valued Asymptotic Bounds & Theorem `lem:dominanceOfflineSweep` -/

/-- Explicit dimension-dependent constants for Theorem `lem:dominanceOfflineSweep` (`d = m + 2`). -/
@[expose] public def offlineSpaceConst : ℕ → ℝ
  | 0 => 100
  | m_dim + 1 => 36 * 18 ^ m_dim * 3 + 100

/-- Explicit dimension-dependent preprocessing/sweep time constant for `d = m + 2`. -/
@[expose] public def offlineBuildConst : ℕ → ℝ
  | 0 => 5000
  | m_dim + 1 => 25000 * 18 ^ m_dim * 3

/-- Explicit dimension-dependent per-query overhead constant for `d = m + 2`. -/
@[expose] public def offlineQ0Const : ℕ → ℝ
  | 0 => 120
  | m_dim + 1 => 3 * domQ0Const m_dim + 60

/-- Explicit dimension-dependent per-output-color slope constant for `d = m + 2`. -/
@[expose] public def offlineQ1Const : ℕ → ℝ
  | 0 => 15
  | m_dim + 1 => 3 * domQ1Const m_dim + 15

private theorem dominanceOfflineSweep_2d_spec
    {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W] [DecidableEq W]
    (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (P : PointSet 2 φ α W) (Qs : List (DominanceQuery 2 α))
    (s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ P.length) :
    let run := dominanceOfflineSweep 0 s P Qs
    let n := P.length
    let K := totalOutputComplexity P DominanceQuery.contains Qs
    OfflineCorrect P DominanceQuery.contains Qs run.trace ∧
      (run.peakSpace : ℝ) ≤
        offlineSpaceConst 0 * (n : ℝ) * ((s : ℝ) * logBase s n) ^ 0 + (Qs.length : ℝ) ∧
      (run.steps : ℝ) ≤
        offlineBuildConst 0 * (n : ℝ) * logBase 2 n * ((s : ℝ) * logBase s n) ^ 1 +
        offlineQ0Const 0 * (Qs.length : ℝ) * logBase 2 n * (logBase s n) ^ 0 +
        offlineQ1Const 0 * (K : ℝ) * (logBase s n) ^ 1 := by
  have hn2 : 2 ≤ P.length := le_trans hs hsn
  have hmax_n : max 1 P.length = P.length := max_eq_right (by omega)
  have hclog2_ge1 : 1 ≤ Nat.clog 2 P.length := by
    have h1 := Nat.clog_mono_right 2 hn2
    have h2 : Nat.clog 2 2 = 1 := by decide
    omega
  have hmax_G : max 1 (Nat.clog 2 P.length) = Nat.clog 2 P.length := max_eq_right hclog2_ge1
  obtain ⟨hlog_s_ge1, hclog_s_le⟩ := nat_clog_le_two_mul_logBase hs hsn
  obtain ⟨hlog_2_ge1, hclog_2_le⟩ := nat_clog_le_two_mul_logBase (le_refl 2) hn2
  have hcast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  rw [hcast2] at hlog_2_ge1 hclog_2_le
  have hprod_le : (Nat.clog s P.length : ℝ) * (Nat.clog 2 s : ℝ) ≤ 4 * logBase 2 P.length := by
    simpa only [Nat.cast_mul] using clog_mul_clog_le_four_logBase_two hs hsn
  have hclog_s_le_2 : (Nat.clog s P.length : ℝ) ≤ (Nat.clog 2 P.length : ℝ) := by
    exact_mod_cast Nat.clog_anti_left (by decide) hs
  have hlog2_le_n := logBase_two_le_self (by omega : 1 ≤ P.length)
  have hL_le : ((Nat.clog s P.length + 1 : ℕ) : ℝ) ≤ 3 * logBase s P.length := by
    push_cast; linarith
  have hs_ge2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hsLog_ge2 : (2 : ℝ) ≤ (s : ℝ) * logBase s P.length := by
    have h1 := le_mul_of_one_le_right (Nat.cast_nonneg s) hlog_s_ge1; linarith
  dsimp only [dominanceOfflineSweep]; rw [dominanceOfflineSweep2D_eq_mk]; dsimp only
  obtain ⟨hcp_nc, hcp_orig, hcp_len, hcp_st, hcp_q⟩ := compressColorsTimed_spec P
  set cp := (compressColorsTimed P).val
  obtain ⟨hsk_val, hsk_perm, hsk_lf, hsk_sz, hsk_st⟩ :=
    buildSweepSkelTimed_spec (fun p : ColoredPoint 2 cp.numColors α W ↦ p.coord 0) s hs cp.points
  set skel := (buildSweepSkelTimed (fun p : ColoredPoint 2 cp.numColors α W ↦ p.coord 0) s
    cp.points).val.1
  set numLeaves := (buildSweepSkelTimed (fun p : ColoredPoint 2 cp.numColors α W ↦ p.coord 0) s
    cp.points).val.2
  obtain ⟨hB_sz, hB_cnt, hdist_st, hdist_perm, hE_gt, hB_rt⟩ :=
    distributeQueriesTimed_spec skel (fun q : DominanceQuery 2 α ↦ q.corner 0) hsk_val Qs
  set buckets := (distributeQueriesTimed skel numLeaves
    (fun q : DominanceQuery 2 α ↦ q.corner 0) Qs).val.1
  set emptyQs := (distributeQueriesTimed skel numLeaves
    (fun q : DominanceQuery 2 α ↦ q.corner 0) Qs).val.2
  set baseSpace := (cp.points.length + cp.origColor.size + 1) + skel.size +
    (numLeaves + Qs.length + 1) + (3 * cp.numColors + 3)
  have hE_zero : ∀ e ∈ emptyQs, ∀ c : Fin φ, colorWeight P e.2.contains c = 0 := by
    intro e he
    apply colorWeight_eq_zero_of_compress P cp e.2.contains
      (fun out hout ↦ ((hcp_q e.2.contains).2 out hout).1)
    intro c'
    rw [← colorWeight_perm hsk_perm]
    exact colorWeight_eq_zero_of_forall_not (inQ := e.2.contains)
      (fun p hp hqp ↦ not_lt_of_ge (hqp 0) (hE_gt e he p hp)) c'
  obtain ⟨hE_fst, hE_st, hE_pk, hE_corr⟩ :=
    streamEmptyQueries_spec P DominanceQuery.contains baseSpace emptyQs hE_zero
  set depth := Nat.clog s (max 1 cp.points.length)
  obtain ⟨hS_fst, hS_corr, hS_pk, hS_st⟩ :=
    (sweep2D_spec hzero P cp (fun q ↦ hcp_q q.contains) skel hsk_perm buckets numLeaves s depth
      baseSpace hB_sz hB_rt skel).1 le_rfl le_rfl hsk_val [] [] [] [] 0 baseSpace trivial
      (by simp) (by simp) (fun _ h ↦ by cases h)
      (fun qx lid _ _ hr ↦ ⟨hr, fun _ h ↦ by cases h⟩)
      (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
  rw [← hB_sz, sliceBuckets_all] at hS_fst hS_corr hS_st
  have hK_le : ((buckets.toList.flatten).map fun e ↦ outputComplexity P e.2.contains).sum ≤
      totalOutputComplexity P DominanceQuery.contains Qs := by
    have h1 : ((emptyQs ++ buckets.toList.flatten).map
        fun e ↦ outputComplexity P e.2.contains).sum =
        totalOutputComplexity P DominanceQuery.contains Qs := by
      rw [(hdist_perm.map _).sum_eq]
      exact (indexQueriesAux_props 0 Qs).2.2.2.2.2.2 (fun q ↦ outputComplexity P q.contains)
    rw [List.map_append, List.sum_append] at h1; omega
  have hB_len_le : buckets.toList.flatten.length ≤ Qs.length := by
    have h := hdist_perm.length_eq
    rw [List.length_append, (indexQueriesAux_props 0 Qs).1] at h; omega
  have hE_len_le : emptyQs.length ≤ Qs.length := by
    have h := hdist_perm.length_eq
    rw [List.length_append, (indexQueriesAux_props 0 Qs).1] at h; omega
  refine ⟨?_, ?_, ?_⟩
  · apply offlineCorrect_of_perm P DominanceQuery.contains Qs
      (emptyQs ++ buckets.toList.flatten) _ hdist_perm
      (by rw [List.map_append, List.map_append, hE_fst, hS_fst])
    intro e he
    rcases List.mem_append.mp he with he1 | he2
    · obtain ⟨out, hout, hcr⟩ := hE_corr e he1
      exact ⟨out, List.mem_append.mpr (Or.inl hout), hcr⟩
    · obtain ⟨out, hout, hcr⟩ := hS_corr e he2
      exact ⟨out, List.mem_append.mpr (Or.inr hout), hcr⟩
  · -- Peak working space `≤ 100 * n + m_q`!
    have hbase_le : baseSpace ≤ 12 * P.length + Qs.length + 6 := by
      dsimp only [baseSpace]; omega
    have hpk_nat : max (streamEmptyQueries (φ := φ) (W := W) baseSpace emptyQs).peakSpace
        (sweep2D cp.origColor buckets skel [] [] baseSpace).peakSpace ≤
        24 * P.length + Qs.length + 2 * (depth * (Nat.clog 2 s + 2) + 1) + 10 := by
      rw [hE_pk]
      exact max_le (by omega) (le_trans hS_pk (by omega))
    have hdep_eq : depth = Nat.clog s P.length := by dsimp only [depth]; rw [hcp_len, hmax_n]
    have hd_prod : ((depth * (Nat.clog 2 s + 2) : ℕ) : ℝ) ≤ 8 * logBase 2 P.length := by
      rw [hdep_eq]
      have hcast : ((Nat.clog s P.length * (Nat.clog 2 s + 2) : ℕ) : ℝ) =
          (Nat.clog s P.length : ℝ) * (Nat.clog 2 s : ℝ) + 2 * (Nat.clog s P.length : ℝ) := by
        push_cast; ring
      rw [hcast]; linarith
    have hpkR : ((max (streamEmptyQueries (φ := φ) (W := W) baseSpace emptyQs).peakSpace
        (sweep2D cp.origColor buckets skel [] [] baseSpace).peakSpace : ℕ) : ℝ) ≤
        24 * (P.length : ℝ) + (Qs.length : ℝ) +
          2 * (((depth * (Nat.clog 2 s + 2) : ℕ) : ℝ) + 1) + 10 := by
      have hcast : ((24 * P.length + Qs.length +
          2 * (depth * (Nat.clog 2 s + 2) + 1) + 10 : ℕ) : ℝ) =
          24 * (P.length : ℝ) + (Qs.length : ℝ) +
            2 * (((depth * (Nat.clog 2 s + 2) : ℕ) : ℝ) + 1) + 10 := by push_cast; ring
      rw [← hcast]; exact_mod_cast hpk_nat
    simp only [offlineSpaceConst, pow_zero, mul_one]
    have hn_R : (2 : ℝ) ≤ (P.length : ℝ) := by exact_mod_cast hn2
    linarith
  · -- Total runtime `≤ 5000 * n log n (s log_s n) + 120 * m_q log n + 15 * K log_s n`!
    have hdep_eq : depth = Nat.clog s P.length := by dsimp only [depth]; rw [hcp_len, hmax_n]
    have hG_eq : max 1 (Nat.clog 2 (max 1 cp.points.length)) = Nat.clog 2 P.length := by
      rw [hcp_len, hmax_n, hmax_G]
    have hnc_le : skel.nodeCount ≤ 5 * P.length + 1 := by
      have h1 := SweepSkel.size_eq_points_add_nodes skel
      rw [hsk_perm.length_eq, hcp_len] at h1; omega
    have hcl8 : (Nat.clog 2 (8 * cp.points.length + 1) : ℝ) ≤ 6 * logBase 2 P.length := by
      rw [hcp_len]
      have h1 : 8 * P.length + 1 ≤ 2 ^ (Nat.clog 2 P.length + 4) := by
        have hp := Nat.le_pow_clog (b := 2) (by decide) P.length
        have hpow : 2 ^ (Nat.clog 2 P.length + 4) = 16 * 2 ^ Nat.clog 2 P.length := by
          rw [pow_add]; norm_num; ring
        omega
      have hc := (Nat.clog_le_iff_le_pow (by decide)).mpr h1
      have hcR : (Nat.clog 2 (8 * P.length + 1) : ℝ) ≤ (Nat.clog 2 P.length : ℝ) + 4 := by
        exact_mod_cast hc
      linarith
    have hd_prod : ((depth * (Nat.clog 2 s + 2) : ℕ) : ℝ) ≤ 8 * logBase 2 P.length := by
      rw [hdep_eq]
      have hcast : ((Nat.clog s P.length * (Nat.clog 2 s + 2) : ℕ) : ℝ) =
          (Nat.clog s P.length : ℝ) * (Nat.clog 2 s : ℝ) + 2 * (Nat.clog s P.length : ℝ) := by
        push_cast; ring
      rw [hcast]; linarith
    have hd_prod4 : ((depth * (Nat.clog 2 s + 4) : ℕ) : ℝ) ≤ 12 * logBase 2 P.length := by
      rw [hdep_eq]
      have hcast : ((Nat.clog s P.length * (Nat.clog 2 s + 4) : ℕ) : ℝ) =
          (Nat.clog s P.length : ℝ) * (Nat.clog 2 s : ℝ) + 4 * (Nat.clog s P.length : ℝ) := by
        push_cast; ring
      rw [hcast]; linarith
    have hd_prod10 : (((depth + 1) * (Nat.clog 2 s + 10) : ℕ) : ℝ) ≤
        26 * (s : ℝ) * logBase s P.length * logBase 2 P.length := by
      rw [hdep_eq]
      have hclog2s_le : (Nat.clog 2 s : ℝ) ≤ (s : ℝ) := by
        have h1 : Nat.clog 2 s ≤ s := by
          have hle : s ≤ 2 ^ s := le_of_lt Nat.lt_two_pow_self
          exact (Nat.clog_le_iff_le_pow (by decide)).mpr hle
        exact_mod_cast h1
      have h1 : ((Nat.clog s P.length + 1 : ℕ) : ℝ) * ((Nat.clog 2 s + 10 : ℕ) : ℝ) ≤
          (3 * logBase s P.length) * (6 * (s : ℝ)) := by
        apply mul_le_mul hL_le (by push_cast; linarith) (by positivity) (by positivity)
      have hcast : (((Nat.clog s P.length + 1) * (Nat.clog 2 s + 10) : ℕ) : ℝ) =
          ((Nat.clog s P.length + 1 : ℕ) : ℝ) * ((Nat.clog 2 s + 10 : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hcast]
      have h2 : 18 * (s : ℝ) * logBase s P.length ≤
          26 * (s : ℝ) * logBase s P.length * logBase 2 P.length := by
        have ha := le_mul_of_one_le_right
          (show 0 ≤ 18 * (s : ℝ) * logBase s P.length by positivity) hlog_2_ge1
        have hb : 0 ≤ (s : ℝ) * logBase s P.length * logBase 2 P.length := by positivity
        linarith
      linarith
    -- Cast each step component to `ℝ` and sum:
    have htot_st_nat :
        (compressColorsTimed P).steps +
          (buildSweepSkelTimed (fun p : ColoredPoint 2 cp.numColors α W ↦ p.coord 0) s
            cp.points).steps +
          (distributeQueriesTimed skel numLeaves (fun q : DominanceQuery 2 α ↦ q.corner 0)
            Qs).steps +
          (streamEmptyQueries (φ := φ) (W := W) baseSpace emptyQs).steps +
          (sweep2D cp.origColor buckets skel [] [] baseSpace).steps ≤
        (4 * P.length * Nat.clog 2 P.length +
          (depth + 1) * (Nat.clog 2 s + 10) * P.length +
          (depth * (4 * s) + 1) * (42 * Nat.clog 2 P.length + 180) * P.length +
          313 * P.length + 76) +
        Qs.length * (depth * (Nat.clog 2 s + 4) +
          Nat.clog 2 (8 * cp.points.length + 1) + 7 * (depth * (Nat.clog 2 s + 2) + 1) + 12) +
        (2 * (depth + 1) + 3) * totalOutputComplexity P DominanceQuery.contains Qs := by
      rw [hG_eq, hsk_perm.length_eq, hcp_len] at hS_st
      rw [hcp_len] at hsk_st hsk_lf
      simp only [headCatSize_nil, zero_add] at hS_st
      have hmul_b : buckets.toList.flatten.length *
            (Nat.clog 2 (8 * P.length + 1) + 7 * (depth * (Nat.clog 2 s + 2) + 1) + 7) ≤
          Qs.length *
            (Nat.clog 2 (8 * P.length + 1) + 7 * (depth * (Nat.clog 2 s + 2) + 1) + 7) :=
        Nat.mul_le_mul_right _ hB_len_le
      have hmul_k := Nat.mul_le_mul_left (2 * (depth + 1) + 3) hK_le
      have hE_q : Qs.length * (depth * (Nat.clog 2 s + 4) + 4) +
            Qs.length * (Nat.clog 2 (8 * P.length + 1) +
              7 * (depth * (Nat.clog 2 s + 2) + 1) + 7) + Qs.length =
          Qs.length * (depth * (Nat.clog 2 s + 4) +
            Nat.clog 2 (8 * P.length + 1) +
            7 * (depth * (Nat.clog 2 s + 2) + 1) + 12) := by ring
      have hE_p : (depth + 1) * P.length * (Nat.clog 2 s + 10) =
          (depth + 1) * (Nat.clog 2 s + 10) * P.length := by ring
      have h22 : 2 * P.length * Nat.clog 2 P.length + 2 * P.length * Nat.clog 2 P.length =
          4 * P.length * Nat.clog 2 P.length := by ring
      rw [hcp_len]
      omega
    have htotR : (((compressColorsTimed P).steps +
          (buildSweepSkelTimed (fun p : ColoredPoint 2 cp.numColors α W ↦ p.coord 0) s
            cp.points).steps +
          (distributeQueriesTimed skel numLeaves (fun q : DominanceQuery 2 α ↦ q.corner 0)
            Qs).steps +
          (streamEmptyQueries (φ := φ) (W := W) baseSpace emptyQs).steps +
          (sweep2D cp.origColor buckets skel [] [] baseSpace).steps : ℕ) : ℝ) ≤
        (4 * (P.length : ℝ) * (Nat.clog 2 P.length : ℝ) +
          (((depth + 1) * (Nat.clog 2 s + 10) : ℕ) : ℝ) * (P.length : ℝ) +
          ((depth * (4 * s) + 1 : ℕ) : ℝ) * (42 * (Nat.clog 2 P.length : ℝ) + 180) *
            (P.length : ℝ) + 313 * (P.length : ℝ) + 76) +
        (Qs.length : ℝ) * (((depth * (Nat.clog 2 s + 4) : ℕ) : ℝ) +
          (Nat.clog 2 (8 * cp.points.length + 1) : ℝ) +
          7 * (((depth * (Nat.clog 2 s + 2) : ℕ) : ℝ) + 1) + 12) +
        (2 * ((depth + 1 : ℕ) : ℝ) + 3) *
          (totalOutputComplexity P DominanceQuery.contains Qs : ℝ) := by
      exact_mod_cast htot_st_nat
    have hterm_build :
        4 * (P.length : ℝ) * (Nat.clog 2 P.length : ℝ) +
          (((depth + 1) * (Nat.clog 2 s + 10) : ℕ) : ℝ) * (P.length : ℝ) +
          ((depth * (4 * s) + 1 : ℕ) : ℝ) * (42 * (Nat.clog 2 P.length : ℝ) + 180) *
            (P.length : ℝ) + 313 * (P.length : ℝ) + 76 ≤
        5000 * (P.length : ℝ) * logBase 2 P.length * ((s : ℝ) * logBase s P.length) := by
      have h1 : ((depth * (4 * s) + 1 : ℕ) : ℝ) ≤ 9 * ((s : ℝ) * logBase s P.length) := by
        rw [hdep_eq]; push_cast
        have hmul : (Nat.clog s P.length : ℝ) * (4 * (s : ℝ)) ≤
            (2 * logBase s P.length) * (4 * (s : ℝ)) :=
          mul_le_mul_of_nonneg_right hclog_s_le (by positivity)
        linarith
      have h2 : 42 * (Nat.clog 2 P.length : ℝ) + 180 ≤ 264 * logBase 2 P.length := by linarith
      have h3 : ((depth * (4 * s) + 1 : ℕ) : ℝ) * (42 * (Nat.clog 2 P.length : ℝ) + 180) ≤
          (9 * ((s : ℝ) * logBase s P.length)) * (264 * logBase 2 P.length) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have h4 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg P.length)
      have h5 := mul_le_mul_of_nonneg_right hd_prod10 (Nat.cast_nonneg P.length)
      have hn_R : (2 : ℝ) ≤ (P.length : ℝ) := by exact_mod_cast hn2
      have hbase_big : (P.length : ℝ) ≤
          (P.length : ℝ) * logBase 2 P.length * ((s : ℝ) * logBase s P.length) := by
        have h1 : (1 : ℝ) ≤ logBase 2 P.length * ((s : ℝ) * logBase s P.length) :=
          one_le_mul_of_one_le_of_one_le hlog_2_ge1 (by linarith)
        have h2 := le_mul_of_one_le_right (Nat.cast_nonneg P.length) h1
        linarith
      have h4clog : 4 * (P.length : ℝ) * (Nat.clog 2 P.length : ℝ) ≤
          8 * (P.length : ℝ) * logBase 2 P.length * ((s : ℝ) * logBase s P.length) := by
        have ha : 4 * (P.length : ℝ) * (Nat.clog 2 P.length : ℝ) ≤
            4 * (P.length : ℝ) * (2 * logBase 2 P.length) :=
          mul_le_mul_of_nonneg_left hclog_2_le (by positivity)
        have hb : 8 * (P.length : ℝ) * logBase 2 P.length ≤
            8 * (P.length : ℝ) * logBase 2 P.length * ((s : ℝ) * logBase s P.length) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
        linarith
      have h76_le : (76 : ℝ) ≤ 38 * (P.length : ℝ) := by linarith
      linarith
    have hterm_q0 :
        (Qs.length : ℝ) * (((depth * (Nat.clog 2 s + 4) : ℕ) : ℝ) +
          (Nat.clog 2 (8 * cp.points.length + 1) : ℝ) +
          7 * (((depth * (Nat.clog 2 s + 2) : ℕ) : ℝ) + 1) + 12) ≤
        120 * (Qs.length : ℝ) * logBase 2 P.length := by
      have h1 : ((depth * (Nat.clog 2 s + 4) : ℕ) : ℝ) +
          (Nat.clog 2 (8 * cp.points.length + 1) : ℝ) +
          7 * (((depth * (Nat.clog 2 s + 2) : ℕ) : ℝ) + 1) + 12 ≤ 120 * logBase 2 P.length := by
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg Qs.length)
      linarith
    have hterm_q1 :
        (2 * ((depth + 1 : ℕ) : ℝ) + 3) *
          (totalOutputComplexity P DominanceQuery.contains Qs : ℝ) ≤
        15 * (totalOutputComplexity P DominanceQuery.contains Qs : ℝ) * logBase s P.length := by
      rw [hdep_eq]
      have h1 : 2 * ((Nat.clog s P.length + 1 : ℕ) : ℝ) + 3 ≤ 15 * logBase s P.length := by
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1
        (Nat.cast_nonneg (totalOutputComplexity P DominanceQuery.contains Qs))
      linarith
    simp only [offlineBuildConst, offlineQ0Const, offlineQ1Const, pow_zero, pow_one, mul_one]
    linarith

private theorem dominanceOfflineSweep_highDim_spec
    (m_dim : ℕ) {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W] [DecidableEq W]
    (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (P : PointSet (m_dim + 3) φ α W) (Qs : List (DominanceQuery (m_dim + 3) α))
    (s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ P.length) :
    let run := dominanceOfflineSweep (m_dim + 1) s P Qs
    let n := P.length
    let K := totalOutputComplexity P DominanceQuery.contains Qs
    OfflineCorrect P DominanceQuery.contains Qs run.trace ∧
      (run.peakSpace : ℝ) ≤
        offlineSpaceConst (m_dim + 1) * (n : ℝ) * ((s : ℝ) * logBase s n) ^ (m_dim + 1) +
          (Qs.length : ℝ) ∧
      (run.steps : ℝ) ≤
        offlineBuildConst (m_dim + 1) * (n : ℝ) * logBase 2 n *
          ((s : ℝ) * logBase s n) ^ (m_dim + 2) +
        offlineQ0Const (m_dim + 1) * (Qs.length : ℝ) * logBase 2 n *
          (logBase s n) ^ (m_dim + 1) +
        offlineQ1Const (m_dim + 1) * (K : ℝ) * (logBase s n) ^ (m_dim + 2) := by
  have hn2 : 2 ≤ P.length := le_trans hs hsn
  have hmax_n : max 1 P.length = P.length := max_eq_right (by omega)
  have hclog2_ge1 : 1 ≤ Nat.clog 2 P.length := by
    have h1 := Nat.clog_mono_right 2 hn2
    have h2 : Nat.clog 2 2 = 1 := by decide
    omega
  have hmax_G : max 1 (Nat.clog 2 P.length) = Nat.clog 2 P.length := max_eq_right hclog2_ge1
  obtain ⟨hlog_s_ge1, hclog_s_le⟩ := nat_clog_le_two_mul_logBase hs hsn
  obtain ⟨hlog_2_ge1, hclog_2_le⟩ := nat_clog_le_two_mul_logBase (le_refl 2) hn2
  have hcast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  rw [hcast2] at hlog_2_ge1 hclog_2_le
  have hprod_le : (Nat.clog s P.length : ℝ) * (Nat.clog 2 s : ℝ) ≤ 4 * logBase 2 P.length := by
    simpa only [Nat.cast_mul] using clog_mul_clog_le_four_logBase_two hs hsn
  have hclog_s_le_2 : (Nat.clog s P.length : ℝ) ≤ (Nat.clog 2 P.length : ℝ) := by
    exact_mod_cast Nat.clog_anti_left (by decide) hs
  have hlog2_le_n := logBase_two_le_self (by omega : 1 ≤ P.length)
  have hL_le : ((Nat.clog s P.length + 1 : ℕ) : ℝ) ≤ 3 * logBase s P.length := by
    push_cast; linarith
  have hs_ge2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hsLog_ge2 : (2 : ℝ) ≤ (s : ℝ) * logBase s P.length := by
    have h1 := le_mul_of_one_le_right (Nat.cast_nonneg s) hlog_s_ge1; linarith
  have hlog_s_pow_ge1 : ∀ k : ℕ, (1 : ℝ) ≤ (logBase s P.length) ^ k :=
    fun k ↦ one_le_pow₀ hlog_s_ge1
  dsimp only [dominanceOfflineSweep, dominanceOfflineSweepHighDim]
  obtain ⟨hcp_nc, hcp_orig, hcp_len, hcp_st, hcp_q⟩ := compressColorsTimed_spec P
  set cp := (compressColorsTimed P).val
  obtain ⟨hsk_val, hsk_perm, hsk_lf, hsk_sz, hsk_st⟩ :=
    buildSweepSkelTimed_spec
      (fun p : ColoredPoint (m_dim + 3) cp.numColors α W ↦ p.coord 0) s hs cp.points
  set skel := (buildSweepSkelTimed
    (fun p : ColoredPoint (m_dim + 3) cp.numColors α W ↦ p.coord 0) s cp.points).val.1
  set numLeaves := (buildSweepSkelTimed
    (fun p : ColoredPoint (m_dim + 3) cp.numColors α W ↦ p.coord 0) s cp.points).val.2
  obtain ⟨hB_sz, hB_cnt, hdist_st, hdist_perm, hE_gt, hB_rt⟩ :=
    distributeQueriesTimed_spec skel (fun q : DominanceQuery (m_dim + 3) α ↦ q.corner 0)
      hsk_val Qs
  set buckets := (distributeQueriesTimed skel numLeaves
    (fun q : DominanceQuery (m_dim + 3) α ↦ q.corner 0) Qs).val.1
  set emptyQs := (distributeQueriesTimed skel numLeaves
    (fun q : DominanceQuery (m_dim + 3) α ↦ q.corner 0) Qs).val.2
  set baseSpace := (cp.points.length + cp.origColor.size + 1) + skel.size +
    (numLeaves + Qs.length + 1) + (3 * cp.numColors + 3)
  have hE_zero : ∀ e ∈ emptyQs, ∀ c : Fin φ, colorWeight P e.2.contains c = 0 := by
    intro e he
    apply colorWeight_eq_zero_of_compress P cp e.2.contains
      (fun out hout ↦ ((hcp_q e.2.contains).2 out hout).1)
    intro c'
    rw [← colorWeight_perm hsk_perm]
    exact colorWeight_eq_zero_of_forall_not (inQ := e.2.contains)
      (fun p hp hqp ↦ not_lt_of_ge (hqp 0) (hE_gt e he p hp)) c'
  obtain ⟨hE_fst, hE_st, hE_pk, hE_corr⟩ :=
    streamEmptyQueries_spec P DominanceQuery.contains baseSpace emptyQs hE_zero
  set depth := Nat.clog s (max 1 cp.points.length)
  obtain ⟨hS_fst, hS_corr, hS_pk, hS_st⟩ :=
    (sweepHighDim_spec hzero P cp (fun q ↦ hcp_q q.contains) skel hsk_perm buckets numLeaves s
      depth baseSpace hs hB_sz hB_rt skel).1 le_rfl le_rfl hsk_val [] [] [] [] 0 baseSpace
      trivial (by simp) (by simp) (fun _ h ↦ by cases h)
      (fun qx lid _ _ hr ↦ ⟨hr, fun _ h ↦ by cases h⟩)
      (by simp) (by simp [highDimStackSpace]) (by simp) (by simp [highDimStackSpace])
  rw [← hB_sz, sliceBuckets_all] at hS_fst hS_corr hS_st
  have hK_le : ((buckets.toList.flatten).map fun e ↦ outputComplexity P e.2.contains).sum ≤
      totalOutputComplexity P DominanceQuery.contains Qs := by
    have h1 : ((emptyQs ++ buckets.toList.flatten).map
        fun e ↦ outputComplexity P e.2.contains).sum =
        totalOutputComplexity P DominanceQuery.contains Qs := by
      rw [(hdist_perm.map _).sum_eq]
      exact (indexQueriesAux_props 0 Qs).2.2.2.2.2.2 (fun q ↦ outputComplexity P q.contains)
    rw [List.map_append, List.sum_append] at h1; omega
  have hB_len_le : buckets.toList.flatten.length ≤ Qs.length := by
    have h := hdist_perm.length_eq
    rw [List.length_append, (indexQueriesAux_props 0 Qs).1] at h; omega
  have hE_len_le : emptyQs.length ≤ Qs.length := by
    have h := hdist_perm.length_eq
    rw [List.length_append, (indexQueriesAux_props 0 Qs).1] at h; omega
  have hdep_eq : depth = Nat.clog s P.length := by dsimp only [depth]; rw [hcp_len, hmax_n]
  have hG_eq : max 1 (Nat.clog 2 (max 1 cp.points.length)) = Nat.clog 2 P.length := by
    rw [hcp_len, hmax_n, hmax_G]
  have hsL_pow : (((s * (Nat.clog s P.length + 1)) ^ (m_dim + 1) : ℕ) : ℝ) ≤
      (3 : ℝ) ^ (m_dim + 1) * ((s : ℝ) * logBase s P.length) ^ (m_dim + 1) := by
    have h1 : ((s * (Nat.clog s P.length + 1) : ℕ) : ℝ) ≤
        3 * ((s : ℝ) * logBase s P.length) := by
      have hcast : ((s * (Nat.clog s P.length + 1) : ℕ) : ℝ) =
          (s : ℝ) * ((Nat.clog s P.length + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      calc (s : ℝ) * ((Nat.clog s P.length + 1 : ℕ) : ℝ)
          ≤ (s : ℝ) * (3 * logBase s P.length) :=
            mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg s)
        _ = 3 * ((s : ℝ) * logBase s P.length) := by ring
    calc (((s * (Nat.clog s P.length + 1)) ^ (m_dim + 1) : ℕ) : ℝ)
        = ((s * (Nat.clog s P.length + 1) : ℕ) : ℝ) ^ (m_dim + 1) := by push_cast; rfl
      _ ≤ (3 * ((s : ℝ) * logBase s P.length)) ^ (m_dim + 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 (m_dim + 1)
      _ = (3 : ℝ) ^ (m_dim + 1) * ((s : ℝ) * logBase s P.length) ^ (m_dim + 1) := mul_pow ..
  have h18 : (18 : ℝ) ^ m_dim = 6 ^ m_dim * 3 ^ m_dim := by
    rw [show (18 : ℝ) = 6 * 3 by norm_num, mul_pow]
  have hsLog_pow_ge1 : (1 : ℝ) ≤ ((s : ℝ) * logBase s P.length) ^ (m_dim + 1) :=
    one_le_pow₀ (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · apply offlineCorrect_of_perm P DominanceQuery.contains Qs
      (emptyQs ++ buckets.toList.flatten) _ hdist_perm
      (by rw [List.map_append, List.map_append, hE_fst, hS_fst])
    intro e he
    rcases List.mem_append.mp he with he1 | he2
    · obtain ⟨out, hout, hcr⟩ := hE_corr e he1
      exact ⟨out, List.mem_append.mpr (Or.inl hout), hcr⟩
    · obtain ⟨out, hout, hcr⟩ := hS_corr e he2
      exact ⟨out, List.mem_append.mpr (Or.inr hout), hcr⟩
  · -- Peak working space `≤ offlineSpaceConst (m_dim + 1) * n * (s log_s n)^{m_dim + 1} + m_q`!
    have hbase_le : baseSpace ≤ 12 * P.length + Qs.length + 6 := by
      dsimp only [baseSpace]; omega
    rw [hcp_len, hmax_n] at hS_pk
    have hpk_nat : max (streamEmptyQueries (φ := φ) (W := W) baseSpace emptyQs).peakSpace
        (sweepHighDim s cp.origColor buckets skel [] [] baseSpace).peakSpace ≤
        (36 * 6 ^ m_dim * (s * (Nat.clog s P.length + 1)) ^ (m_dim + 1)) * P.length +
          14 * P.length + Qs.length + depth + 10 := by
      rw [hE_pk]
      have hdist : (36 * 6 ^ m_dim * (s * (Nat.clog s P.length + 1)) ^ (m_dim + 1) + 2) *
          P.length = 36 * 6 ^ m_dim * (s * (Nat.clog s P.length + 1)) ^ (m_dim + 1) * P.length +
          2 * P.length := by ring
      exact max_le (by omega) (le_trans hS_pk (by omega))
    have hpkR : ((max (streamEmptyQueries (φ := φ) (W := W) baseSpace emptyQs).peakSpace
        (sweepHighDim s cp.origColor buckets skel [] [] baseSpace).peakSpace : ℕ) : ℝ) ≤
        36 * (6 : ℝ) ^ m_dim * (((s * (Nat.clog s P.length + 1)) ^ (m_dim + 1) : ℕ) : ℝ) *
          (P.length : ℝ) + 14 * (P.length : ℝ) + (Qs.length : ℝ) + (depth : ℝ) + 10 := by
      have hcast : (((36 * 6 ^ m_dim * (s * (Nat.clog s P.length + 1)) ^ (m_dim + 1)) * P.length +
          14 * P.length + Qs.length + depth + 10 : ℕ) : ℝ) =
          36 * (6 : ℝ) ^ m_dim * (((s * (Nat.clog s P.length + 1)) ^ (m_dim + 1) : ℕ) : ℝ) *
            (P.length : ℝ) + 14 * (P.length : ℝ) + (Qs.length : ℝ) + (depth : ℝ) + 10 := by
        push_cast; ring
      rw [← hcast]; exact_mod_cast hpk_nat
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsL_pow (by positivity : (0 : ℝ) ≤ 36 * (6 : ℝ) ^ m_dim))
      (Nat.cast_nonneg P.length)
    have hE : 36 * (6 : ℝ) ^ m_dim *
        ((3 : ℝ) ^ (m_dim + 1) * ((s : ℝ) * logBase s P.length) ^ (m_dim + 1)) * (P.length : ℝ) =
        (36 * 18 ^ m_dim * 3 : ℝ) * (P.length : ℝ) * ((s : ℝ) * logBase s P.length) ^ (m_dim + 1)
        := by rw [h18, pow_succ (3 : ℝ) m_dim]; ring
    have hdep_le_n : (depth : ℝ) ≤ 2 * (P.length : ℝ) := by rw [hdep_eq]; linarith
    have hn_R : (2 : ℝ) ≤ (P.length : ℝ) := by exact_mod_cast hn2
    have hrest : 14 * (P.length : ℝ) + (depth : ℝ) + 10 ≤
        100 * (P.length : ℝ) * ((s : ℝ) * logBase s P.length) ^ (m_dim + 1) := by
      have h1 : 14 * (P.length : ℝ) + (depth : ℝ) + 10 ≤ 21 * (P.length : ℝ) := by linarith
      have h2 := le_mul_of_one_le_right
        (show 0 ≤ 21 * (P.length : ℝ) by positivity) hsLog_pow_ge1
      have h3 : 0 ≤ (P.length : ℝ) * ((s : ℝ) * logBase s P.length) ^ (m_dim + 1) := by
        positivity
      linarith
    simp only [offlineSpaceConst]
    linarith
  · -- Total runtime bound for `d = m_dim + 3`!
    obtain ⟨hq0_R, hq1_R⟩ := domQ0_domQ1_real_bounds hs hsn m_dim
    have hnc_le : skel.nodeCount ≤ 5 * P.length + 1 := by
      have h1 := SweepSkel.size_eq_points_add_nodes skel
      rw [hsk_perm.length_eq, hcp_len] at h1; omega
    rw [hsk_perm.length_eq, hcp_len, hmax_n, hmax_G] at hS_st
    rw [hcp_len] at hsk_st hsk_lf
    set Bsub := 610 * 6 ^ m_dim * (s * (Nat.clog s P.length + 1)) ^ (m_dim + 1) *
      Nat.clog 2 P.length + 10
    have htot_st_nat :
        (compressColorsTimed P).steps +
          (buildSweepSkelTimed
            (fun p : ColoredPoint (m_dim + 3) cp.numColors α W ↦ p.coord 0) s cp.points).steps +
          (distributeQueriesTimed skel numLeaves
            (fun q : DominanceQuery (m_dim + 3) α ↦ q.corner 0) Qs).steps +
          (streamEmptyQueries (φ := φ) (W := W) baseSpace emptyQs).steps +
          (sweepHighDim s cp.origColor buckets skel [] [] baseSpace).steps ≤
        (4 * P.length * Nat.clog 2 P.length +
          (depth + 1) * (Nat.clog 2 s + 10) * P.length +
          (depth * (4 * s) + 1) * Bsub * P.length + 63 * P.length + 26) +
        Qs.length * (depth * (Nat.clog 2 s + 4) + (depth + 1) * (domQ0 s P.length m_dim + 2) +
          10) +
        ((depth + 1) * (domQ1 s P.length m_dim + 1) + 3) *
          totalOutputComplexity P DominanceQuery.contains Qs := by
      have hmul_b := Nat.mul_le_mul_right ((depth + 1) * (domQ0 s P.length m_dim + 2) + 5)
        hB_len_le
      have hmul_k := Nat.mul_le_mul_left ((depth + 1) * (domQ1 s P.length m_dim + 1) + 3) hK_le
      have hE_q : Qs.length * (depth * (Nat.clog 2 s + 4) + 4) +
            Qs.length * ((depth + 1) * (domQ0 s P.length m_dim + 2) + 5) + Qs.length =
          Qs.length * (depth * (Nat.clog 2 s + 4) +
            (depth + 1) * (domQ0 s P.length m_dim + 2) + 10) := by ring
      have hE_p : (depth + 1) * P.length * (Nat.clog 2 s + 10) =
          (depth + 1) * (Nat.clog 2 s + 10) * P.length := by ring
      have h22 : 2 * P.length * Nat.clog 2 P.length + 2 * P.length * Nat.clog 2 P.length =
          4 * P.length * Nat.clog 2 P.length := by ring
      omega
    have htotR : (((compressColorsTimed P).steps +
          (buildSweepSkelTimed
            (fun p : ColoredPoint (m_dim + 3) cp.numColors α W ↦ p.coord 0) s cp.points).steps +
          (distributeQueriesTimed skel numLeaves
            (fun q : DominanceQuery (m_dim + 3) α ↦ q.corner 0) Qs).steps +
          (streamEmptyQueries (φ := φ) (W := W) baseSpace emptyQs).steps +
          (sweepHighDim s cp.origColor buckets skel [] [] baseSpace).steps : ℕ) : ℝ) ≤
        (4 * (P.length : ℝ) * (Nat.clog 2 P.length : ℝ) +
          (((depth + 1) * (Nat.clog 2 s + 10) : ℕ) : ℝ) * (P.length : ℝ) +
          ((depth * (4 * s) + 1 : ℕ) : ℝ) * (Bsub : ℝ) * (P.length : ℝ) +
          63 * (P.length : ℝ) + 26) +
        (Qs.length : ℝ) * (((depth * (Nat.clog 2 s + 4) : ℕ) : ℝ) +
          ((depth + 1 : ℕ) : ℝ) * ((domQ0 s P.length m_dim : ℝ) + 2) + 10) +
        (((depth + 1 : ℕ) : ℝ) * ((domQ1 s P.length m_dim : ℝ) + 1) + 3) *
          (totalOutputComplexity P DominanceQuery.contains Qs : ℝ) := by
      exact_mod_cast htot_st_nat
    -- Bound the three terms cleanly:
    have hBsub_R : (Bsub : ℝ) ≤
        1230 * (18 : ℝ) ^ m_dim * 3 * logBase 2 P.length *
          ((s : ℝ) * logBase s P.length) ^ (m_dim + 1) := by
      have hcast : (Bsub : ℝ) =
          610 * (6 : ℝ) ^ m_dim * (((s * (Nat.clog s P.length + 1)) ^ (m_dim + 1) : ℕ) : ℝ) *
            (Nat.clog 2 P.length : ℝ) + 10 := by dsimp only [Bsub]; push_cast; ring
      rw [hcast]
      have hprod : (((s * (Nat.clog s P.length + 1)) ^ (m_dim + 1) : ℕ) : ℝ) *
          (Nat.clog 2 P.length : ℝ) ≤
          ((3 : ℝ) ^ (m_dim + 1) * ((s : ℝ) * logBase s P.length) ^ (m_dim + 1)) *
            (2 * logBase 2 P.length) :=
        mul_le_mul hsL_pow hclog_2_le (Nat.cast_nonneg _) (by positivity)
      have hm := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 610 * (6 : ℝ) ^ m_dim)
      have hE : 610 * (6 : ℝ) ^ m_dim *
          (((3 : ℝ) ^ (m_dim + 1) * ((s : ℝ) * logBase s P.length) ^ (m_dim + 1)) *
            (2 * logBase 2 P.length)) =
          1220 * (18 : ℝ) ^ m_dim * 3 * logBase 2 P.length *
            ((s : ℝ) * logBase s P.length) ^ (m_dim + 1) := by
        rw [h18, pow_succ (3 : ℝ) m_dim]; ring
      have h10_le : (10 : ℝ) ≤ 10 * (18 : ℝ) ^ m_dim * 3 * logBase 2 P.length *
          ((s : ℝ) * logBase s P.length) ^ (m_dim + 1) := by
        have h18_ge1 : (1 : ℝ) ≤ (18 : ℝ) ^ m_dim := one_le_pow₀ (by norm_num)
        have hprod1 : (1 : ℝ) ≤ (18 : ℝ) ^ m_dim * logBase 2 P.length *
            ((s : ℝ) * logBase s P.length) ^ (m_dim + 1) :=
          one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le h18_ge1 hlog_2_ge1) hsLog_pow_ge1
        linarith
      linarith
    have hterm_build :
        4 * (P.length : ℝ) * (Nat.clog 2 P.length : ℝ) +
          (((depth + 1) * (Nat.clog 2 s + 10) : ℕ) : ℝ) * (P.length : ℝ) +
          ((depth * (4 * s) + 1 : ℕ) : ℝ) * (Bsub : ℝ) * (P.length : ℝ) +
          63 * (P.length : ℝ) + 26 ≤
        offlineBuildConst (m_dim + 1) * (P.length : ℝ) * logBase 2 P.length *
          ((s : ℝ) * logBase s P.length) ^ (m_dim + 2) := by
      have h1 : ((depth * (4 * s) + 1 : ℕ) : ℝ) ≤ 9 * ((s : ℝ) * logBase s P.length) := by
        rw [hdep_eq]; push_cast
        have hm : (Nat.clog s P.length : ℝ) * (4 * (s : ℝ)) ≤
            (2 * logBase s P.length) * (4 * (s : ℝ)) :=
          mul_le_mul_of_nonneg_right hclog_s_le (by positivity)
        linarith
      have h2 : ((depth * (4 * s) + 1 : ℕ) : ℝ) * (Bsub : ℝ) ≤
          (9 * ((s : ℝ) * logBase s P.length)) *
            (1230 * (18 : ℝ) ^ m_dim * 3 * logBase 2 P.length *
              ((s : ℝ) * logBase s P.length) ^ (m_dim + 1)) :=
        mul_le_mul h1 hBsub_R (by positivity) (by positivity)
      have h2E : (9 * ((s : ℝ) * logBase s P.length)) *
          (1230 * (18 : ℝ) ^ m_dim * 3 * logBase 2 P.length *
            ((s : ℝ) * logBase s P.length) ^ (m_dim + 1)) =
          11070 * (18 : ℝ) ^ m_dim * 3 * logBase 2 P.length *
            ((s : ℝ) * logBase s P.length) ^ (m_dim + 2) := by
        rw [pow_succ ((s : ℝ) * logBase s P.length) (m_dim + 1)]; ring
      have h3 := mul_le_mul_of_nonneg_right (h2E ▸ h2) (Nat.cast_nonneg P.length)
      have h18_ge1 : (1 : ℝ) ≤ (18 : ℝ) ^ m_dim := one_le_pow₀ (by norm_num)
      have hpow2_ge1 : (1 : ℝ) ≤ ((s : ℝ) * logBase s P.length) ^ (m_dim + 2) :=
        one_le_pow₀ (by linarith)
      have hd_prod10 : (((depth + 1) * (Nat.clog 2 s + 10) : ℕ) : ℝ) ≤
          26 * (s : ℝ) * logBase s P.length * logBase 2 P.length := by
        rw [hdep_eq]
        have hclog2s_le : (Nat.clog 2 s : ℝ) ≤ (s : ℝ) := by
          exact_mod_cast (Nat.clog_le_iff_le_pow (by decide)).mpr (le_of_lt Nat.lt_two_pow_self)
        have ha : ((Nat.clog s P.length + 1 : ℕ) : ℝ) * ((Nat.clog 2 s + 10 : ℕ) : ℝ) ≤
            (3 * logBase s P.length) * (6 * (s : ℝ)) :=
          mul_le_mul hL_le (by push_cast; linarith) (by positivity) (by positivity)
        have hcast : (((Nat.clog s P.length + 1) * (Nat.clog 2 s + 10) : ℕ) : ℝ) =
            ((Nat.clog s P.length + 1 : ℕ) : ℝ) * ((Nat.clog 2 s + 10 : ℕ) : ℝ) := by
          push_cast; rfl
        rw [hcast]
        have h1 : 18 * (s : ℝ) * logBase s P.length ≤
            18 * (s : ℝ) * logBase s P.length * logBase 2 P.length :=
          le_mul_of_one_le_right (by positivity) hlog_2_ge1
        have h2 : 0 ≤ (s : ℝ) * logBase s P.length * logBase 2 P.length := by positivity
        linarith
      have hpow_step : (s : ℝ) * logBase s P.length ≤
          ((s : ℝ) * logBase s P.length) ^ (m_dim + 2) := by
        rw [pow_succ']
        exact le_mul_of_one_le_right (by positivity) hsLog_pow_ge1
      have h4 : (((depth + 1) * (Nat.clog 2 s + 10) : ℕ) : ℝ) * (P.length : ℝ) ≤
          26 * (P.length : ℝ) * logBase 2 P.length *
            ((s : ℝ) * logBase s P.length) ^ (m_dim + 2) := by
        have ha : 26 * ((s : ℝ) * logBase s P.length) * logBase 2 P.length ≤
            26 * ((s : ℝ) * logBase s P.length) ^ (m_dim + 2) * logBase 2 P.length :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_step (by norm_num))
            (by positivity)
        have hb := mul_le_mul_of_nonneg_right
          (le_trans hd_prod10
            (show 26 * (s : ℝ) * logBase s P.length * logBase 2 P.length ≤
              26 * ((s : ℝ) * logBase s P.length) ^ (m_dim + 2) * logBase 2 P.length by linarith))
          (Nat.cast_nonneg P.length)
        linarith
      have hn_R : (2 : ℝ) ≤ (P.length : ℝ) := by exact_mod_cast hn2
      have hbase_big : (P.length : ℝ) * logBase 2 P.length ≤
          (P.length : ℝ) * logBase 2 P.length * ((s : ℝ) * logBase s P.length) ^ (m_dim + 2) :=
        le_mul_of_one_le_right (by positivity) hpow2_ge1
      have hbase_n : (P.length : ℝ) ≤
          (P.length : ℝ) * logBase 2 P.length * ((s : ℝ) * logBase s P.length) ^ (m_dim + 2) :=
        le_trans (le_mul_of_one_le_right (Nat.cast_nonneg P.length) hlog_2_ge1) hbase_big
      have h5 : 4 * (P.length : ℝ) * (Nat.clog 2 P.length : ℝ) + 63 * (P.length : ℝ) + 26 ≤
          100 * (P.length : ℝ) * logBase 2 P.length *
            ((s : ℝ) * logBase s P.length) ^ (m_dim + 2) := by
        have ha : 4 * (P.length : ℝ) * (Nat.clog 2 P.length : ℝ) ≤
            4 * (P.length : ℝ) * (2 * logBase 2 P.length) :=
          mul_le_mul_of_nonneg_left hclog_2_le (by positivity)
        have hb : (63 : ℝ) * (P.length : ℝ) + 26 ≤ 76 * (P.length : ℝ) := by linarith
        linarith
      have h18_big : (1 : ℝ) * ((P.length : ℝ) * logBase 2 P.length *
            ((s : ℝ) * logBase s P.length) ^ (m_dim + 2)) ≤
          (18 : ℝ) ^ m_dim * ((P.length : ℝ) * logBase 2 P.length *
            ((s : ℝ) * logBase s P.length) ^ (m_dim + 2)) :=
        mul_le_mul_of_nonneg_right h18_ge1 (by positivity)
      simp only [offlineBuildConst]
      linarith
    have hterm_q0 :
        (Qs.length : ℝ) * (((depth * (Nat.clog 2 s + 4) : ℕ) : ℝ) +
          ((depth + 1 : ℕ) : ℝ) * ((domQ0 s P.length m_dim : ℝ) + 2) + 10) ≤
        offlineQ0Const (m_dim + 1) * (Qs.length : ℝ) * logBase 2 P.length *
          (logBase s P.length) ^ (m_dim + 1) := by
      rw [hdep_eq]
      have hd4 : ((Nat.clog s P.length * (Nat.clog 2 s + 4) : ℕ) : ℝ) ≤
          12 * logBase 2 P.length := by
        have hcast : ((Nat.clog s P.length * (Nat.clog 2 s + 4) : ℕ) : ℝ) =
            (Nat.clog s P.length : ℝ) * (Nat.clog 2 s : ℝ) + 4 * (Nat.clog s P.length : ℝ) := by
          push_cast; ring
        rw [hcast]; linarith
      have h1 : (domQ0 s P.length m_dim : ℝ) + 2 ≤
          (domQ0Const m_dim + 2) * logBase 2 P.length * (logBase s P.length) ^ m_dim := by
        have h11 : (1 : ℝ) ≤ logBase 2 P.length * (logBase s P.length) ^ m_dim :=
          one_le_mul_of_one_le_of_one_le hlog_2_ge1 (hlog_s_pow_ge1 m_dim)
        linarith
      have h2 : ((Nat.clog s P.length + 1 : ℕ) : ℝ) * ((domQ0 s P.length m_dim : ℝ) + 2) ≤
          (3 * logBase s P.length) *
            ((domQ0Const m_dim + 2) * logBase 2 P.length * (logBase s P.length) ^ m_dim) :=
        mul_le_mul hL_le h1 (by positivity) (by positivity)
      have h2E : (3 * logBase s P.length) *
          ((domQ0Const m_dim + 2) * logBase 2 P.length * (logBase s P.length) ^ m_dim) =
          (3 * domQ0Const m_dim + 6) * logBase 2 P.length *
            (logBase s P.length) ^ (m_dim + 1) := by
        rw [pow_succ]; ring
      have h3 : 12 * logBase 2 P.length + 10 ≤
          54 * logBase 2 P.length * (logBase s P.length) ^ (m_dim + 1) := by
        have h11 := hlog_s_pow_ge1 (m_dim + 1)
        have ha := le_mul_of_one_le_right
          (show 0 ≤ 22 * logBase 2 P.length by positivity) h11
        have hb : 0 ≤ logBase 2 P.length * (logBase s P.length) ^ (m_dim + 1) := by positivity
        linarith
      have h4 : ((Nat.clog s P.length * (Nat.clog 2 s + 4) : ℕ) : ℝ) +
          ((Nat.clog s P.length + 1 : ℕ) : ℝ) * ((domQ0 s P.length m_dim : ℝ) + 2) + 10 ≤
          (3 * domQ0Const m_dim + 60) * logBase 2 P.length *
            (logBase s P.length) ^ (m_dim + 1) := by linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg Qs.length)
      simp only [offlineQ0Const]; linarith
    have hterm_q1 :
        (((depth + 1 : ℕ) : ℝ) * ((domQ1 s P.length m_dim : ℝ) + 1) + 3) *
          (totalOutputComplexity P DominanceQuery.contains Qs : ℝ) ≤
        offlineQ1Const (m_dim + 1) *
          (totalOutputComplexity P DominanceQuery.contains Qs : ℝ) *
          (logBase s P.length) ^ (m_dim + 2) := by
      rw [hdep_eq]
      have h1 : (domQ1 s P.length m_dim : ℝ) + 1 ≤
          (domQ1Const m_dim + 1) * (logBase s P.length) ^ (m_dim + 1) := by
        have := hlog_s_pow_ge1 (m_dim + 1); linarith
      have h2 : ((Nat.clog s P.length + 1 : ℕ) : ℝ) * ((domQ1 s P.length m_dim : ℝ) + 1) ≤
          (3 * logBase s P.length) *
            ((domQ1Const m_dim + 1) * (logBase s P.length) ^ (m_dim + 1)) :=
        mul_le_mul hL_le h1 (by positivity) (by positivity)
      have h2E : (3 * logBase s P.length) *
          ((domQ1Const m_dim + 1) * (logBase s P.length) ^ (m_dim + 1)) =
          (3 * domQ1Const m_dim + 3) * (logBase s P.length) ^ (m_dim + 2) := by
        rw [pow_succ]; ring
      have h3 : (3 : ℝ) ≤ 12 * (logBase s P.length) ^ (m_dim + 2) := by
        have := hlog_s_pow_ge1 (m_dim + 2); linarith
      have h4 : ((Nat.clog s P.length + 1 : ℕ) : ℝ) * ((domQ1 s P.length m_dim : ℝ) + 1) + 3 ≤
          (3 * domQ1Const m_dim + 15) * (logBase s P.length) ^ (m_dim + 2) := by linarith
      have h5 := mul_le_mul_of_nonneg_right h4
        (Nat.cast_nonneg (totalOutputComplexity P DominanceQuery.contains Qs))
      simp only [offlineQ1Const]; linarith
    linarith

/-- **Theorem `lem:dominanceOfflineSweep` (weighted/general-order version)** (`main.tex:942-962`):
For any dimension `d = m + 2 ≥ 2`, any set `P` of `n` colored weighted points in `α^d`
(zero-sum-free `W`), any list `Qs` of `m_q` dominance queries, and any parameter `2 ≤ s ≤ n`:
- Streamed answers satisfy `OfflineCorrect P DominanceQuery.contains Qs run.trace`,
- Peak working space: `O_d(n (s log_s n)^{d - 2} + m_q)` (`O(n + m_q)` for `d = 2`),
- Runtime: `O_d(n log n (s log_s n)^{d - 1} + m_q log n log_s^{d - 2} n + K log_s^{d - 1} n)`,
  where `K = totalOutputComplexity P DominanceQuery.contains Qs`. -/
public theorem lemma_dominanceOfflineSweep_weighted
    (m : ℕ) {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W] [DecidableEq W]
    (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (P : PointSet (m + 2) φ α W) (Qs : List (DominanceQuery (m + 2) α))
    (s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ P.length) :
    let run := dominanceOfflineSweep m s P Qs
    let n := P.length
    let K := totalOutputComplexity P DominanceQuery.contains Qs
    OfflineCorrect P DominanceQuery.contains Qs run.trace ∧
      (run.peakSpace : ℝ) ≤
        offlineSpaceConst m * (n : ℝ) * ((s : ℝ) * logBase s n) ^ m + (Qs.length : ℝ) ∧
      (run.steps : ℝ) ≤
        offlineBuildConst m * (n : ℝ) * logBase 2 n * ((s : ℝ) * logBase s n) ^ (m + 1) +
        offlineQ0Const m * (Qs.length : ℝ) * logBase 2 n * (logBase s n) ^ m +
        offlineQ1Const m * (K : ℝ) * (logBase s n) ^ (m + 1) := by
  cases m with
  | zero => exact dominanceOfflineSweep_2d_spec hzero P Qs s hs hsn
  | succ m_dim => exact dominanceOfflineSweep_highDim_spec m_dim hzero P Qs s hs hsn

/-- **Theorem `lem:dominanceOfflineSweep`** (`main.tex:942-952`, unweighted `ℝ^d` with
`d = m + 2 ≥ 2`): Given `n` colored points in `ℝ^d`, `m_q` dominance queries, and `2 ≤ s ≤ n`,
answers all queries in a streaming fashion in
`O_d(n log n (s log_s n)^{d - 1} + m_q log n log_s^{d - 2} n + K log_s^{d - 1} n)` time using
`O_d(n (s log_s n)^{d - 2} + m_q)` working space (`O(n + m_q)` linear space in 2D). -/
public theorem lemma_dominanceOfflineSweep
    (m : ℕ) {φ : ℕ} (P : PointSet (m + 2) φ ℝ ℕ) (Qs : List (DominanceQuery (m + 2) ℝ))
    (s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ P.length) :
    let run := dominanceOfflineSweep m s P Qs
    let n := P.length
    let K := totalOutputComplexity P DominanceQuery.contains Qs
    OfflineCorrect P DominanceQuery.contains Qs run.trace ∧
      (run.peakSpace : ℝ) ≤
        offlineSpaceConst m * (n : ℝ) * ((s : ℝ) * logBase s n) ^ m + (Qs.length : ℝ) ∧
      (run.steps : ℝ) ≤
        offlineBuildConst m * (n : ℝ) * logBase 2 n * ((s : ℝ) * logBase s n) ^ (m + 1) +
        offlineQ0Const m * (Qs.length : ℝ) * logBase 2 n * (logBase s n) ^ m +
        offlineQ1Const m * (K : ℝ) * (logBase s n) ^ (m + 1) :=
  lemma_dominanceOfflineSweep_weighted m (fun _ _ hab ↦ Nat.add_eq_zero_iff.mp hab) P Qs s hs hsn

end Papers.arxiv_2603_11898
