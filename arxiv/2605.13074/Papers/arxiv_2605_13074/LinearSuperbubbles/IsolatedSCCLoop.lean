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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.IsolatedSCCLocalSteps
public import Papers.arxiv_2605_13074.LinearSuperbubbles.FeedbackArcProg
import CslibFrontier.Computability.WordRAM.Realization.Absorb
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Engine 3c Word-RAM Loop (Phase 4b): Per-3-ECC Local Feedback Loop

Implements and certifies `localCactusLoopProg`, iterating over all 3-ECCs `i = 0 .. Q_dir.n - 1`,
building `localDigraphOf hQ hscH T i`, running `feedbackArcProg` + `findAnyOneProg`, and either
returning an early non-interior witness (`isNotInteriorWitness_of_no_shortcut_feedback`) or filling
`ptrB[i]` with a valid feedback-shortcut cycle pointer in `O(H.n + H.m)` total time and allocation.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Subprogram 11: Main per-3-ECC local feedback loop (`localCactusLoopProg`) -/

/-- Packed environment tuple for `localCactusLoopProg`. -/
abbrev LocalCactusEnv :=
  (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
  (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))))

/-- Process one 3-ECC `i`: build `L(K_i)`, run `feedbackArcProg`, record `ptrB[i]` or an early
non-interior witness `(found = 1, wit = vElemB[v0] / 2)`. -/
def localCactusStep : LocalCactusEnv × (ℕ × (ℕ × ℕ)) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (((((vOffB, vElemB), (intOffB, intElemB)), ((qOutOffB, qOutElemB), (qInOffB, qInElemB))),
      (((hPairB, locIdB), (cycIdB, edgeMapB)), ((locPairB, locFbB), (scCycB, (tmpInB, ptrB))))),
      (i, (found, wit))) =>
    if found = 0 then do
      let v0 ← Memory.read (vOffB + i)
      let v1 ← Memory.read (vOffB + i + 1)
      let ni := v1 - v0
      let int0 ← Memory.read (intOffB + i)
      let int1 ← Memory.read (intOffB + i + 1)
      let mInt := int1 - int0
      let qo0 ← Memory.read (qOutOffB + i)
      let qo1 ← Memory.read (qOutOffB + i + 1)
      let mSc := qo1 - qo0
      let qi0 ← Memory.read (qInOffB + i)
      let qi1 ← Memory.read (qInOffB + i + 1)
      let mIn := qi1 - qi0
      let _ ← copyIntArcsProg (((intElemB, hPairB), (locIdB, locPairB)), (int0, mInt))
      let _ ← markInCycProg (((qInElemB, cycIdB), tmpInB), (qi0, mIn))
      let _ ← emitScArcsProg
        ((((qOutElemB, cycIdB), (tmpInB, edgeMapB)), ((hPairB, locIdB), (locPairB, scCycB))),
          (qo0, (mInt, mSc)))
      let _ ← feedbackArcProg ((locPairB, locFbB), (ni, mInt + mSc))
      let (_, scIdx) ← findAnyOneProg (locFbB + mInt, mSc)
      if scIdx < mSc then do
        let b ← Memory.read (scCycB + scIdx)
        Memory.write (ptrB + i) b
        pure (i + 1, (0, 0))
      else do
        let x ← Memory.read (vElemB + v0)
        pure (i + 1, (1, x / 2))
    else do
      let _ ← Memory.read ptrB
      pure (i + 1, (found, wit))

/-- Realization precondition for `localCactusStep`. -/
@[expose] def localCactusSafe (w : ℕ) (d : LocalCactusEnv × (ℕ × (ℕ × ℕ)))
    (s : Memory.State) : Prop :=
  let (((((vOffB, vElemB), (intOffB, intElemB)), ((qOutOffB, qOutElemB), (qInOffB, qInElemB))),
      (((hPairB, locIdB), (cycIdB, edgeMapB)), ((locPairB, locFbB), (scCycB, (tmpInB, ptrB))))),
      (i, (found, _wit))) := d
  Fits w (i + 1) ∧
  (found ≠ 0 → Fits w ptrB) ∧
  (found = 0 →
    let v0 := s.mem (vOffB + i)
    let v1 := s.mem (vOffB + i + 1)
    let ni := v1 - v0
    let int0 := s.mem (intOffB + i)
    let int1 := s.mem (intOffB + i + 1)
    let mInt := int1 - int0
    let qo0 := s.mem (qOutOffB + i)
    let qo1 := s.mem (qOutOffB + i + 1)
    let mSc := qo1 - qo0
    let qi0 := s.mem (qInOffB + i)
    let qi1 := s.mem (qInOffB + i + 1)
    let mIn := qi1 - qi0
    let s1 := (Memory.spec 0).clientState s
      (copyIntArcsProg (((intElemB, hPairB), (locIdB, locPairB)), (int0, mInt)))
    let s2 := (Memory.spec 0).clientState s1
      (markInCycProg (((qInElemB, cycIdB), tmpInB), (qi0, mIn)))
    let s3 := (Memory.spec 0).clientState s2
      (emitScArcsProg
        ((((qOutElemB, cycIdB), (tmpInB, edgeMapB)), ((hPairB, locIdB), (locPairB, scCycB))),
          (qo0, (mInt, mSc))))
    let s4 := (Memory.spec 0).clientState s3
      (feedbackArcProg ((locPairB, locFbB), (ni, mInt + mSc)))
    let scIdx := ((Memory.spec 0).clientResult s4 (findAnyOneProg (locFbB + mInt, mSc))).2
    Fits w (vOffB + i + 1) ∧ Fits w (intOffB + i + 1) ∧
    Fits w (qOutOffB + i + 1) ∧ Fits w (qInOffB + i + 1) ∧
    v0 ≤ v1 ∧ int0 ≤ int1 ∧ qo0 ≤ qo1 ∧ qi0 ≤ qi1 ∧
    iterationSafe copyIntArcsStep copyIntArcsSafe w
      ((intElemB, hPairB), (locIdB, locPairB)) mInt (int0, 0) s ∧
    iterationSafe markInCycStep markInCycSafe w ((qInElemB, cycIdB), tmpInB) mIn qi0 s1 ∧
    iterationSafe emitScArcsStep emitScArcsSafe w
      (((qOutElemB, cycIdB), (tmpInB, edgeMapB)), ((hPairB, locIdB), (locPairB, scCycB)))
      mSc (qo0, (0, mInt)) s2 ∧
    Fits w (mInt + mSc) ∧
    feedbackArcSafe w ((locPairB, locFbB), (ni, mInt + mSc)) s3 ∧
    Fits w (locFbB + mInt) ∧
    iterationSafe findAnyOneStep findAnyOneSafe w (locFbB + mInt) mSc (0, mSc) s4 ∧
    (scIdx < mSc → Fits w (scCycB + scIdx) ∧ Fits w (ptrB + i)) ∧
    (¬scIdx < mSc → Fits w (vElemB + v0) ∧ Fits w 2))

theorem localCactusStep_realizes :
    Realizes .exact localCactusStep
      (WordEncoding.encode (α := LocalCactusEnv × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ))) localCactusSafe (fun _ _ => 0) := by
  unfold localCactusStep
  realize [copyIntArcsProg_realizes, markInCycProg_realizes, emitScArcsProg_realizes,
    feedbackArcProg_realizes, findAnyOneProg_realizes]
  all_goals (
    rcases d with ⟨⟨⟨⟨⟨vOB, vEB⟩, ⟨iOB, iEB⟩⟩, ⟨⟨qoOB, qoEB⟩, ⟨qiOB, qiEB⟩⟩⟩,
      ⟨⟨⟨hB, liB⟩, ⟨cB, emB⟩⟩, ⟨⟨lpB, lfB⟩, ⟨scB, ⟨tiB, pB⟩⟩⟩⟩⟩, ⟨i, ⟨fnd, wit⟩⟩⟩
    dsimp only [localCactusSafe] at *
    obtain ⟨hi1, _hne0, hf0⟩ := h
    first
    | exact hi1
    | (obtain ⟨h1, h2, h3, h4, hv, hint, hqo, hqi, hs1, hs2, hs3, hm, hfb, hlf, hs4, hlt, hge⟩ :=
         hf0 (by assumption)
       first
       | exact h1.of_le (by omega) | exact h2.of_le (by omega)
       | exact h3.of_le (by omega) | exact h4.of_le (by omega)
       | exact hv | exact hint | exact hqo | exact hqi
       | exact hs1 | exact hs2 | exact hs3 | exact hm | exact hfb | exact hlf | exact hs4
       | exact (hlt (by assumption)).1 | exact (hlt (by assumption)).2
       | exact (hge (by assumption)).1 | exact (hge (by assumption)).2
       | decide))

/-- Standalone loop wrapper running `localCactusStep` over `i = 0 .. numC - 1`. -/
@[expose] def localCactusLoopProg : LocalCactusEnv × ℕ → Memory.Prog (ℕ × (ℕ × ℕ))
  | (env, numC) => iterate localCactusStep env numC (0, (0, 0))

private theorem one_le_memoryCost_localCactusStep (x : LocalCactusEnv × (ℕ × (ℕ × ℕ)))
    (s : Memory.State) : 1 ≤ memoryCost (localCactusStep x) s := by
  rcases x with ⟨⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩,
    ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩⟩⟩, ⟨_, ⟨fnd, _⟩⟩⟩
  dsimp only [localCactusStep]
  split_ifs <;> (rw [memoryCost_bind', memoryCost_read]; omega)

theorem localCactusLoopProg_realizes :
    Realizes .exact localCactusLoopProg (WordEncoding.encode (α := LocalCactusEnv × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d s => iterationSafe localCactusStep localCactusSafe w d.1 d.2 (0, (0, 0)) s)
      (fun _ _ => 0) := by
  have hraw : Realizes .exact localCactusLoopProg (WordEncoding.encode (α := LocalCactusEnv × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d s => iterationSafe localCactusStep localCactusSafe w d.1 d.2 (0, (0, 0)) s)
      (fun d s => iterationWork localCactusStep (fun _ _ => 0) d.1 d.2 (0, (0, 0)) s) := by
    unfold localCactusLoopProg
    realize [localCactusStep_realizes]
    rcases d with ⟨env, numC⟩
    refine iterationSafe_map (step := localCactusStep) (safe := localCactusSafe) ?_ ?_ _ _ _ h
    · intro _; rfl
    · intro _ _ hx; exact hx
  exact hraw.mono_mul 1 fun d s => by
    have hle := iterationWork_zero_le localCactusStep one_le_memoryCost_localCactusStep
      d.1 d.2 (0, (0, 0)) s
    dsimp only [localCactusLoopProg]
    omega

/-- Unpacked flat memory-layout bounds for `localCactusLoopProg` (avoids nested `max` scans in
`omega`). -/
private structure LocalCactusMemLayout (hN hM qM : ℕ)
    (vOffB vElemB intOffB intElemB qOutOffB qOutElemB qInOffB qInElemB : ℕ)
    (hPairB locIdB cycIdB edgeMapB locPairB locFbB scCycB tmpInB ptrB : ℕ) : Prop where
  vOff : vOffB + hN + 1 ≤ tmpInB
  vElem : vElemB + hN ≤ tmpInB
  intOff : intOffB + hM + 1 ≤ tmpInB
  intElem : intElemB + hM ≤ tmpInB
  qOutOff : qOutOffB + hM + 1 ≤ tmpInB
  qOutElem : qOutElemB + qM ≤ tmpInB
  qInOff : qInOffB + hM + 1 ≤ tmpInB
  qInElem : qInElemB + qM ≤ tmpInB
  hPair : hPairB + 2 * hM ≤ tmpInB
  locId : locIdB + hN ≤ tmpInB
  cycId : cycIdB + qM ≤ tmpInB
  edgeMap : edgeMapB + qM ≤ tmpInB
  tmpLp : tmpInB + qM ≤ locPairB
  lpSc : locPairB + 2 * (hM + qM) ≤ scCycB
  scLf : scCycB + qM ≤ locFbB
  lfPtr : locFbB + (hM + qM) ≤ ptrB

private theorem localCactusMemLayout_of_max {hN hM qM : ℕ}
    {vOffB vElemB intOffB intElemB qOutOffB qOutElemB qInOffB qInElemB : ℕ}
    {hPairB locIdB cycIdB edgeMapB locPairB locFbB scCycB tmpInB ptrB : ℕ}
    (hd_ro_tmp : max (max (max (vOffB + hN + 1) (vElemB + hN))
        (max (intOffB + hM + 1) (intElemB + hM)))
      (max (max (qOutOffB + hM + 1) (qOutElemB + qM))
        (max (qInOffB + hM + 1) (qInElemB + qM))) ≤ tmpInB)
    (hd_aux_tmp : max (max (hPairB + 2 * hM) (locIdB + hN))
      (max (cycIdB + qM) (edgeMapB + qM)) ≤ tmpInB)
    (hd_tmp_lp : tmpInB + qM ≤ locPairB)
    (hd_lp_sc : locPairB + 2 * (hM + qM) ≤ scCycB)
    (hd_sc_lf : scCycB + qM ≤ locFbB)
    (hd_lf_ptr : locFbB + (hM + qM) ≤ ptrB) :
    LocalCactusMemLayout hN hM qM vOffB vElemB intOffB intElemB qOutOffB qOutElemB
      qInOffB qInElemB hPairB locIdB cycIdB edgeMapB locPairB locFbB scCycB tmpInB ptrB := by
  have ⟨r1, r2⟩ := max_le_iff.mp hd_ro_tmp
  have ⟨r11, r12⟩ := max_le_iff.mp r1
  have ⟨r21, r22⟩ := max_le_iff.mp r2
  have ⟨a1, a2⟩ := max_le_iff.mp hd_aux_tmp
  exact ⟨(max_le_iff.mp r11).1, (max_le_iff.mp r11).2,
    (max_le_iff.mp r12).1, (max_le_iff.mp r12).2,
    (max_le_iff.mp r21).1, (max_le_iff.mp r21).2,
    (max_le_iff.mp r22).1, (max_le_iff.mp r22).2,
    (max_le_iff.mp a1).1, (max_le_iff.mp a1).2,
    (max_le_iff.mp a2).1, (max_le_iff.mp a2).2,
    hd_tmp_lp, hd_lp_sc, hd_sc_lf, hd_lf_ptr⟩

/-- Single-iteration specification for `localCactusStep` when `found = 0` at 3-ECC `i`. -/
private theorem localCactusStep_spec_active {G : Graph} {C : List (Fin G.n)} (hC_nd : C.Nodup)
    {M : MultiDigraph} (hMn : M.n = C.length)
    (hM_adj : ∀ a b : Fin M.n,
      M.EdgeAll a b ↔ (toDigraph G).Adj (C[a.val]'(hMn ▸ a.isLt)) (C[b.val]'(hMn ▸ b.isLt)))
    (hscH : (splitDigraph M).IsStronglyConnected)
    {Q_dir : MultiDigraph} {comp : Fin (splitDigraph M).n → Fin Q_dir.n}
    {edgeMap : Fin Q_dir.m → Fin (splitDigraph M).m}
    (hQ : IsQuotientGraph (splitDigraph M) (splitDigraph_no_loop M) Q_dir comp edgeMap)
    (T : DFSTree (Q_dir.toMultiGraph hQ.no_loop)) (h2Q_n : 2 ≤ Q_dir.n)
    (hle_n : Q_dir.n ≤ (splitDigraph M).n) (hle_m : Q_dir.n ≤ (splitDigraph M).m)
    (hmQ_le : Q_dir.m ≤ (splitDigraph M).m) (i : Fin Q_dir.n)
    {w vOffB vElemB intOffB intElemB qOutOffB qOutElemB qInOffB qInElemB : ℕ}
    {hPairB locIdB cycIdB edgeMapB locPairB locFbB scCycB tmpInB ptrB : ℕ}
    (hlay : LocalCactusMemLayout (splitDigraph M).n (splitDigraph M).m Q_dir.m
      vOffB vElemB intOffB intElemB qOutOffB qOutElemB qInOffB qInElemB
      hPairB locIdB cycIdB edgeMapB locPairB locFbB scCycB tmpInB ptrB)
    {t : Memory.State} (hwf : Memory.WellFormed w t)
    (hfr : ptrB + Q_dir.n ≤ t.frontier)
    (hfit : Fits w (t.frontier +
      12 * (compVertsOf (splitDigraph M) comp i).length +
      5 * ((compIntEdgesOf (splitDigraph M) comp i).length + (compQOutOf Q_dir i).length) + 4))
    (hcsrV : CSRAt (adjFromPairs (splitDigraph M).n
      (vBuckPairs (splitDigraph M) comp hle_n)) vOffB vElemB t.mem)
    (hcsrI : CSRAt (adjFromPairs (splitDigraph M).m
      (intBuckPairs (splitDigraph M) comp hle_m)) intOffB intElemB t.mem)
    (hcsrO : CSRAt (adjFromPairs (splitDigraph M).m
      (qOutBuckPairs Q_dir hle_m hmQ_le)) qOutOffB qOutElemB t.mem)
    (hcsrIn : CSRAt (adjFromPairs (splitDigraph M).m
      (qInBuckPairs Q_dir hle_m hmQ_le)) qInOffB qInElemB t.mem)
    (hhp : MultiPairsAt (splitDigraph M) hPairB t.mem)
    (hloc : ∀ x : Fin (splitDigraph M).n,
      t.mem (locIdB + x.val) = (compVertsOf (splitDigraph M) comp (comp x)).idxOf x)
    (hcyc : ∀ q : Fin Q_dir.m,
      t.mem (cycIdB + q.val) =
        (cactusCycId (isTwoEdgeConnected_toMultiGraph hQ.no_loop (hQ.stronglyConnected hscH))
          (hQ.threeEdgeConn_trivial hscH) T q).val)
    (hem : ∀ q : Fin Q_dir.m, t.mem (edgeMapB + q.val) = (edgeMap q).val) :
    let H_dir := splitDigraph M
    let ni := (compVertsOf H_dir comp i).length
    let mInt := (compIntEdgesOf H_dir comp i).length
    let mSc := (compQOutOf Q_dir i).length
    let mIn := (compQInOf Q_dir i).length
    let env : LocalCactusEnv :=
      ((((vOffB, vElemB), (intOffB, intElemB)), ((qOutOffB, qOutElemB), (qInOffB, qInElemB))),
       (((hPairB, locIdB), (cycIdB, edgeMapB)), ((locPairB, locFbB), (scCycB, (tmpInB, ptrB)))))
    let prog := localCactusStep (env, (i.val, (0, 0)))
    let res := (Memory.spec 0).clientResult t prog
    let t' := (Memory.spec 0).clientState t prog
    localCactusSafe w (env, (i.val, (0, 0))) t ∧
    (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
    memoryCost prog t ≤ 41 * ni + 37 * mInt + 43 * mSc + 3 * mIn + 13 ∧
    t'.frontier = t.frontier + feedbackArcScratchSize ni (mInt + mSc) ∧
    res.1 = i.val + 1 ∧
    ((res.2.1 = 1 ∧ ∃ hwit : res.2.2 < C.length, IsNotInteriorWitness G C ⟨res.2.2, hwit⟩) ∨
     (res.2.1 = 0 ∧ res.2.2 = 0 ∧
      ∃ b : Fin Q_dir.m, t'.mem (ptrB + i.val) = b.val ∧
        ∃ a : Fin (localDigraphOf hQ hscH T i).m,
          (localDigraphSpec_of hQ hscH T i).arcKind a = Sum.inr b ∧
          IsFeedbackArc (localDigraphOf hQ hscH T i) a)) ∧
    (∀ a, a < tmpInB → t'.mem a = t.mem a) ∧
    (∀ a, ptrB ≤ a → a < ptrB + Q_dir.n → a ≠ ptrB + i.val → t'.mem a = t.mem a) := by
  let H_dir := splitDigraph M
  let hscQ := hQ.stronglyConnected hscH
  let h2Q := isTwoEdgeConnected_toMultiGraph hQ.no_loop hscQ
  let htriv := hQ.threeEdgeConn_trivial hscH
  let adjV := adjFromPairs H_dir.n (vBuckPairs H_dir comp hle_n)
  let adjI := adjFromPairs H_dir.m (intBuckPairs H_dir comp hle_m)
  let adjO := adjFromPairs H_dir.m (qOutBuckPairs Q_dir hle_m hmQ_le)
  let adjIn := adjFromPairs H_dir.m (qInBuckPairs Q_dir hle_m hmQ_le)
  let iH : Fin H_dir.n := ⟨i.val, lt_of_lt_of_le i.isLt hle_n⟩
  let iM : Fin H_dir.m := ⟨i.val, lt_of_lt_of_le i.isLt hle_m⟩
  set ni := (compVertsOf H_dir comp i).length
  set mInt := (compIntEdgesOf H_dir comp i).length
  set mSc := (compQOutOf Q_dir i).length
  set mIn := (compQInOf Q_dir i).length
  set L := localDigraphOf hQ hscH T i
  have hL_n : L.n = ni := rfl
  have hL_m : L.m = mInt + mSc := rfl
  have hpos := localDigraphOf_pos hQ hscH T h2Q_n i
  have hpos_n : 0 < ni := hpos.1
  have hpos_m : 0 < mInt + mSc := hpos.2.1
  have hpos_sc : 0 < mSc := hpos.2.2
  have hni_eq : ni = (compVertsOf (splitDigraph M) comp i).length := rfl
  have hmInt_eq : mInt = (compIntEdgesOf (splitDigraph M) comp i).length := rfl
  have hni_le : ni ≤ H_dir.n := by
    exact compVertsOf_length_le H_dir comp i
  have hmInt_le : mInt ≤ H_dir.m :=
    compIntEdgesOf_length_le H_dir comp i
  have hmSc_le : mSc ≤ Q_dir.m :=
    compQOutOf_length_le Q_dir i
  have hmIn_le : mIn ≤ Q_dir.m :=
    compQInOf_length_le Q_dir i
  have hHn : H_dir.n = (splitDigraph M).n := rfl
  have hHm : H_dir.m = (splitDigraph M).m := rfl
  have ⟨h_vOff, h_vElem, h_intOff, h_intElem, h_qOutOff, h_qOutElem, h_qInOff, h_qInElem,
    h_hPair, h_locId, h_cycId, h_edgeMap, hd_tmp_lp, hd_lp_sc, hd_sc_lf, hd_lf_ptr⟩ := hlay
  change Fits w (t.frontier + 12 * ni + 5 * (mInt + mSc) + 4) at hfit
  have hfit_base : Fits w (t.frontier + 1) := hfit.of_le (by omega)
  clear hlay
  -- Offset reads
  have hv0 : t.mem (vOffB + i.val) = csrOffset adjV i.val := hcsrV.1 i.val (by omega)
  have hv1 : t.mem (vOffB + i.val + 1) = csrOffset adjV (i.val + 1) :=
    hcsrV.1 (i.val + 1) (by omega)
  have hv_diff : csrOffset adjV (i.val + 1) - csrOffset adjV i.val = ni := by
    have h1 := csrOffset_succ adjV iH.isLt
    have h2 : (adjV iH).length = ni :=
      congrArg List.length (adjFromPairs_vBuckPairs H_dir comp hle_n i)
    dsimp only [iH] at h1 h2; omega
  have hv_le : csrOffset adjV i.val ≤ csrOffset adjV (i.val + 1) := csrOffset_mono adjV (by omega)
  have hv_lt : csrOffset adjV i.val < H_dir.n := by
    have h1 := csrOffset_succ adjV iH.isLt
    have h2 := csrOffset_mono adjV (by have := iH.isLt; omega : iH.val + 1 ≤ H_dir.n)
    rw [csrOffset_adjFromPairs_full, length_vBuckPairs] at h2
    have h3 : (adjV iH).length = ni :=
      congrArg List.length (adjFromPairs_vBuckPairs H_dir comp hle_n i)
    dsimp only [iH] at h1 h2 h3; omega
  have hi0 : t.mem (intOffB + i.val) = csrOffset adjI i.val := hcsrI.1 i.val (by omega)
  have hi1 : t.mem (intOffB + i.val + 1) = csrOffset adjI (i.val + 1) :=
    hcsrI.1 (i.val + 1) (by omega)
  have hi_diff : csrOffset adjI (i.val + 1) - csrOffset adjI i.val = mInt := by
    have h1 := csrOffset_succ adjI iM.isLt
    have h2 : (adjI iM).length = mInt :=
      congrArg List.length (adjFromPairs_intBuckPairs H_dir comp hle_m i)
    dsimp only [iM] at h1 h2; omega
  have hi_le : csrOffset adjI i.val ≤ csrOffset adjI (i.val + 1) := csrOffset_mono adjI (by omega)
  have ho0 : t.mem (qOutOffB + i.val) = csrOffset adjO i.val := hcsrO.1 i.val (by omega)
  have ho1 : t.mem (qOutOffB + i.val + 1) = csrOffset adjO (i.val + 1) :=
    hcsrO.1 (i.val + 1) (by omega)
  have ho_diff : csrOffset adjO (i.val + 1) - csrOffset adjO i.val = mSc := by
    have h1 := csrOffset_succ adjO iM.isLt
    have h2 : (adjO iM).length = mSc := by
      simpa only [List.length_map] using
        congrArg List.length (adjFromPairs_qOutBuckPairs Q_dir hle_m hmQ_le i)
    dsimp only [iM] at h1 h2; omega
  have ho_le : csrOffset adjO i.val ≤ csrOffset adjO (i.val + 1) := csrOffset_mono adjO (by omega)
  have hqi0 : t.mem (qInOffB + i.val) = csrOffset adjIn i.val := hcsrIn.1 i.val (by omega)
  have hqi1 : t.mem (qInOffB + i.val + 1) = csrOffset adjIn (i.val + 1) :=
    hcsrIn.1 (i.val + 1) (by omega)
  have hqi_diff : csrOffset adjIn (i.val + 1) - csrOffset adjIn i.val = mIn := by
    have h1 := csrOffset_succ adjIn iM.isLt
    have h2 : (adjIn iM).length = mIn := by
      simpa only [List.length_map] using
        congrArg List.length (adjFromPairs_qInBuckPairs Q_dir hle_m hmQ_le i)
    dsimp only [iM] at h1 h2; omega
  have hqi_le : csrOffset adjIn i.val ≤ csrOffset adjIn (i.val + 1) :=
    csrOffset_mono adjIn (by omega)
  -- Substep 1: copyIntArcsProg
  set p1 := copyIntArcsProg (((intElemB, hPairB), (locIdB, locPairB)), (csrOffset adjI i.val, mInt))
  set s1 := (Memory.spec 0).clientState t p1
  have h1 := copyIntArcs_spec hQ hscH T hle_m i (w := w) (intElemB := intElemB) (intOffB := intOffB)
    (hPairB := hPairB) (locIdB := locIdB) (locPairB := locPairB)
    (by omega) (by omega) (by omega) (hfit.of_le (by omega)) (by omega) hcsrI hhp hloc
  have hs1_pres_tmp : ∀ a, a < locPairB → s1.mem a = t.mem a := fun a ha =>
    h1.2.2.2.2.2 a (Or.inl ha)
  have hcsrIn1 : CSRAt adjIn qInOffB qInElemB s1.mem :=
    csrAt_of_eqOn (m := Q_dir.m) hcsrIn
      (le_of_eq (by rw [csrOffset_adjFromPairs_full, length_qInBuckPairs]))
      (fun a _ ha2 => hs1_pres_tmp a (lt_of_lt_of_le (Nat.lt_succ_of_le ha2)
        (le_trans h_qInOff (le_trans (Nat.le_add_right _ _) hd_tmp_lp))))
      (fun a _ ha2 => hs1_pres_tmp a (lt_of_lt_of_le ha2
        (le_trans h_qInElem (le_trans (Nat.le_add_right _ _) hd_tmp_lp))))
  have hcyc1 : ∀ q : Fin Q_dir.m, s1.mem (cycIdB + q.val) = (cactusCycId h2Q htriv T q).val :=
    fun q => (hs1_pres_tmp _ (by have := q.isLt; omega)).trans (hcyc q)
  -- Substep 2: markInCycProg
  set p2 := markInCycProg (((qInElemB, cycIdB), tmpInB), (csrOffset adjIn i.val, mIn))
  set s2 := (Memory.spec 0).clientState s1 p2
  have h2 := markInCyc_spec hscQ htriv T hle_m hmQ_le i (w := w) (qInOffB := qInOffB)
    (qInElemB := qInElemB) (cycIdB := cycIdB) (tmpInB := tmpInB)
    h_qInElem h_cycId (hfit.of_le (by omega)) (by rw [h1.2.2.2.1]; omega) hcsrIn1 hcyc1
  have hs2_pres_lt_tmp : ∀ a, a < tmpInB → s2.mem a = t.mem a := fun a ha =>
    (h2.2.2.2.2.2 a (Or.inl ha)).trans (hs1_pres_tmp a (by omega))
  have hcsrO2 : CSRAt adjO qOutOffB qOutElemB s2.mem :=
    csrAt_of_eqOn (m := Q_dir.m) hcsrO
      (le_of_eq (by rw [csrOffset_adjFromPairs_full, length_qOutBuckPairs]))
      (fun a _ ha2 => hs2_pres_lt_tmp a (lt_of_lt_of_le (Nat.lt_succ_of_le ha2) h_qOutOff))
      (fun a _ ha2 => hs2_pres_lt_tmp a (lt_of_lt_of_le ha2 h_qOutElem))
  have hcyc2 : ∀ q : Fin Q_dir.m, s2.mem (cycIdB + q.val) = (cactusCycId h2Q htriv T q).val :=
    fun q => (hs2_pres_lt_tmp _ (by have := q.isLt; omega)).trans (hcyc q)
  have hem2 : ∀ q : Fin Q_dir.m, s2.mem (edgeMapB + q.val) = (edgeMap q).val :=
    fun q => (hs2_pres_lt_tmp _ (by have := q.isLt; omega)).trans (hem q)
  have hhp2 : MultiPairsAt H_dir hPairB s2.mem := fun e => by
    rw [hs2_pres_lt_tmp _ (by have := e.isLt; omega), hs2_pres_lt_tmp _ (by have := e.isLt; omega)]
    exact hhp e
  have hloc2 : ∀ x : Fin H_dir.n,
      s2.mem (locIdB + x.val) = (compVertsOf H_dir comp (comp x)).idxOf x := fun x =>
    (hs2_pres_lt_tmp _ (by have := x.isLt; omega)).trans (hloc x)
  -- Substep 3: emitScArcsProg
  set p3 := emitScArcsProg
    ((((qOutElemB, cycIdB), (tmpInB, edgeMapB)), ((hPairB, locIdB), (locPairB, scCycB))),
      (csrOffset adjO i.val, (mInt, mSc)))
  set s3 := (Memory.spec 0).clientState s2 p3
  have h3 := emitScArcs_spec hQ hscH T hle_m hmQ_le i (w := w) (qOutOffB := qOutOffB)
    (qOutElemB := qOutElemB) (cycIdB := cycIdB) (tmpInB := tmpInB) (edgeMapB := edgeMapB)
    (hPairB := hPairB) (locIdB := locIdB) (locPairB := locPairB) (scCycB := scCycB)
    (by omega) (by omega) hd_tmp_lp (by omega) (by omega) (by omega) hd_lp_sc
    (hfit.of_le (by omega)) (by rw [h2.2.2.2.1, h1.2.2.2.1]; omega)
    hcsrO2 hcyc2 h2.2.2.2.2.1 hem2 hhp2 hloc2
  have hmp3 : MultiPairsAt L locPairB s3.mem := by
    intro a
    by_cases ha : a.val < mInt
    · have hpres1 : s3.mem (locPairB + a.val + a.val) = s1.mem (locPairB + a.val + a.val) :=
        (h3.2.2.2.2.2 _ (Or.inl (by omega)) (Or.inl (by omega))).trans
          (h2.2.2.2.2.2 _ (Or.inr (by omega)))
      have hpres2 : s3.mem (locPairB + a.val + a.val + 1) = s1.mem (locPairB + a.val + a.val + 1) :=
        (h3.2.2.2.2.2 _ (Or.inl (by omega)) (Or.inl (by omega))).trans
          (h2.2.2.2.2.2 _ (Or.inr (by omega)))
      rw [hpres1, hpres2]
      have ha_eq : (⟨a.val, by change a.val < mInt + mSc; omega⟩ : Fin L.m) = a := Fin.ext rfl
      simpa [ha_eq] using h1.2.2.2.2.1 a.val ha
    · have hr : a.val - mInt < mSc := by have := a.isLt; omega
      have h3r := h3.2.2.2.2.1 (a.val - mInt) hr
      have hadd : (compIntEdgesOf (splitDigraph M) comp i).length + (a.val - mInt) = a.val := by
        change mInt + (a.val - mInt) = a.val; omega
      simp only [hadd] at h3r
      exact ⟨h3r.1, h3r.2.1⟩
  -- Substep 4: feedbackArcProg
  have hwf3 : Memory.WellFormed w s3 :=
    wellFormed_clientState (wellFormed_clientState (wellFormed_clientState hwf h1.2.1) h2.2.1)
      h3.2.1
  have hfr3 : s3.frontier = t.frontier := by rw [h3.2.2.2.1, h2.2.2.2.1, h1.2.2.2.1]
  set p4 := feedbackArcProg ((locPairB, locFbB), (ni, mInt + mSc))
  set s4 := (Memory.spec 0).clientState s3 p4
  have h4 := feedbackArcProg_spec L hpos.2.1 (localDigraphSpec_of hQ hscH T i).stronglyConnected
    (w := w) (pairB := locPairB) (isFbB := locFbB) (by omega) hwf3 (by rw [hfr3]; omega)
    (by rw [hfr3]; exact hfit) hmp3
  have hfr4 : s4.frontier = t.frontier + feedbackArcScratchSize ni (mInt + mSc) := by
    change ((Memory.spec 0).clientState s3
      (feedbackArcProg ((locPairB, locFbB), (L.n, L.m)))).frontier = _
    rw [h4.2.2.2.1, hfr3]; rfl
  -- Substep 5: findAnyOneProg on locFbB + mInt of length mSc
  set p5 := findAnyOneProg (locFbB + mInt, mSc)
  set scIdx := ((Memory.spec 0).clientResult s4 p5).2
  have h5 := findAnyOne_spec (w := w) (arrB := locFbB + mInt) (len := mSc)
    (hfit.of_le (by omega)) (by rw [hfr4]; omega) (s := s4)
  -- Preservation from t to s4 on `< tmpInB`, `scCycB`, and `ptrB`
  have hs4_pres_lt_tmp : ∀ a, a < tmpInB → s4.mem a = t.mem a := fun a ha =>
    (h4.2.2.2.2.2.2 a (by rw [hfr3]; omega) (Or.inl (by omega))).trans
      ((h3.2.2.2.2.2 a (Or.inl (by omega)) (Or.inl (by omega))).trans (hs2_pres_lt_tmp a ha))
  have hs4_pres_sc : ∀ k < mSc, s4.mem (scCycB + k) = s3.mem (scCycB + k) := fun k hk =>
    h4.2.2.2.2.2.2 _ (by rw [hfr3]; omega) (Or.inl (by omega))
  have hs4_pres_ptr : ∀ a, ptrB ≤ a → a < ptrB + Q_dir.n → s4.mem a = t.mem a := fun a ha1 ha2 =>
    (h4.2.2.2.2.2.2 a (by rw [hfr3]; omega) (Or.inr (by omega))).trans
      ((h3.2.2.2.2.2 a (Or.inr (by omega)) (Or.inr (by omega))).trans
        ((h2.2.2.2.2.2 a (Or.inr (by omega))).trans (h1.2.2.2.2.2 a (Or.inr (by omega)))))
  -- Safety of `localCactusStep`
  have hsafe_step : localCactusSafe w
      (((((vOffB, vElemB), (intOffB, intElemB)), ((qOutOffB, qOutElemB), (qInOffB, qInElemB))),
        (((hPairB, locIdB), (cycIdB, edgeMapB)), ((locPairB, locFbB), (scCycB, (tmpInB, ptrB))))),
        (i.val, (0, 0))) t := by
    refine ⟨hfit.of_le (by omega), fun h => absurd rfl h, fun _ => ?_⟩
    dsimp only
    rw [hv0, hv1, hv_diff, hi0, hi1, hi_diff, ho0, ho1, ho_diff, hqi0, hqi1, hqi_diff]
    refine ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
      hfit.of_le (by omega), hv_le, hi_le, ho_le, hqi_le, h1.1, h2.1, h3.1,
      hfit.of_le (by omega), h4.1, hfit.of_le (by omega), h5.1,
      fun hlt => ⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩,
      fun _ => ⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩⟩
  -- Branch on `scIdx < mSc`
  set tailProg : Memory.Prog (ℕ × (ℕ × ℕ)) :=
    if scIdx < mSc then do
      let b ← Memory.read (scCycB + scIdx)
      Memory.write (ptrB + i.val) b
      pure (i.val + 1, (0, 0))
    else do
      let x ← Memory.read (vElemB + csrOffset adjV i.val)
      pure (i.val + 1, (1, x / 2))
  have htail :
      (Memory.spec w).ValidHistory s4 ((Memory.spec w).clientHistory s4 tailProg) ∧
      memoryCost tailProg s4 ≤ 2 ∧
      ((Memory.spec 0).clientState s4 tailProg).frontier = s4.frontier ∧
      ((Memory.spec 0).clientResult s4 tailProg).1 = i.val + 1 ∧
      ((((Memory.spec 0).clientResult s4 tailProg).2.1 = 1 ∧
          ∃ hwit : ((Memory.spec 0).clientResult s4 tailProg).2.2 < C.length,
            IsNotInteriorWitness G C ⟨((Memory.spec 0).clientResult s4 tailProg).2.2, hwit⟩) ∨
       (((Memory.spec 0).clientResult s4 tailProg).2.1 = 0 ∧
          ((Memory.spec 0).clientResult s4 tailProg).2.2 = 0 ∧
          ∃ b : Fin Q_dir.m, ((Memory.spec 0).clientState s4 tailProg).mem (ptrB + i.val) = b.val ∧
            ∃ a : Fin L.m, (localDigraphSpec_of hQ hscH T i).arcKind a = Sum.inr b ∧
              IsFeedbackArc L a)) ∧
      (∀ a, a < tmpInB → ((Memory.spec 0).clientState s4 tailProg).mem a = s4.mem a) ∧
      (∀ a, ptrB ≤ a → a < ptrB + Q_dir.n → a ≠ ptrB + i.val →
        ((Memory.spec 0).clientState s4 tailProg).mem a = s4.mem a) := by
    by_cases hsc : scIdx < mSc
    · set b := cactusCycId h2Q htriv T ((compQOutOf Q_dir i)[scIdx]'hsc)
      have hb_m : s4.mem (scCycB + scIdx) = b.val :=
        (hs4_pres_sc scIdx hsc).trans (h3.2.2.2.2.1 scIdx hsc).2.2
      have hfb_a : IsFeedbackArc L ⟨mInt + scIdx, by change mInt + scIdx < mInt + mSc; omega⟩ := by
        have h1_eq := h5.2.2.2.2.2.1 hsc
        have haddr : locFbB + mInt + scIdx = locFbB + (mInt + scIdx) := by omega
        rw [haddr] at h1_eq
        exact (h4.2.2.2.2.1 ⟨mInt + scIdx, by change mInt + scIdx < mInt + mSc; omega⟩).mp h1_eq
      have hkind_a : (localDigraphSpec_of hQ hscH T i).arcKind
          ⟨mInt + scIdx, by change mInt + scIdx < mInt + mSc; omega⟩ = Sum.inr b :=
        localDigraphSpec_of_arcKind_ge hQ hscH T i hsc
      have htp : tailProg = (do
          let b' ← Memory.read (scCycB + scIdx)
          Memory.write (ptrB + i.val) b'
          pure (i.val + 1, (0, 0))) := by dsimp only [tailProg]; exact ite_eq_left hsc
      rw [htp]
      refine ⟨validHistory_read_bind (by rw [hfr4]; omega) (by
          rw [hb_m]
          exact validHistory_write_bind (by rw [hfr4]; omega)
            (hfit.of_le (by have hb_lt : b.val < Q_dir.m := b.isLt; omega))
            (validHistory_pure _ _ _)),
        by rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hb_m,
            memoryCost_bind', memoryCost_write, memoryCost_pure],
        by rw [clientState_bind_read, hb_m, clientState_bind_write, clientState_pure],
        by rw [clientResult_bind_read, hb_m, clientResult_bind_write, clientResult_pure],
        Or.inr ⟨by rw [clientResult_bind_read, hb_m, clientResult_bind_write, clientResult_pure],
          by rw [clientResult_bind_read, hb_m, clientResult_bind_write, clientResult_pure],
          b, by rw [clientState_bind_read, hb_m, clientState_bind_write, clientState_pure]
                exact Function.update_self _ _ _,
          ⟨mInt + scIdx, by change mInt + scIdx < mInt + mSc; omega⟩, hkind_a, hfb_a⟩,
        fun a ha => by
          rw [clientState_bind_read, hb_m, clientState_bind_write, clientState_pure]
          exact Function.update_of_ne (by omega) _ _,
        fun a _ _ hne => by
          rw [clientState_bind_read, hb_m, clientState_bind_write, clientState_pure]
          exact Function.update_of_ne hne _ _⟩
    · have hle_sc : scIdx ≤ mSc := h5.2.2.2.2.1
      have hsc_eq : scIdx = mSc := by omega
      have hno_fb : ∀ (a : Fin L.m) (b : Fin Q_dir.m),
          (localDigraphSpec_of hQ hscH T i).arcKind a = Sum.inr b → ¬IsFeedbackArc L a := by
        intro a b ha hfb
        have hge : ¬a.val < mInt := by
          intro hlt
          rw [localDigraphSpec_of_arcKind_lt hQ hscH T i a hlt] at ha; cases ha
        have hr : a.val - mInt < mSc := by have := a.isLt; omega
        have h1 := h5.2.2.2.2.2.2 hsc_eq (a.val - mInt) hr
        have h2 := (h4.2.2.2.2.1 a).mpr hfb
        have haddr : locFbB + mInt + (a.val - mInt) = locFbB + a.val := by omega
        rw [haddr] at h1; exact h1 h2
      have h0_lt : 0 < (adjV iH).length := by
        have hlen := congrArg List.length (adjFromPairs_vBuckPairs H_dir comp hle_n i)
        have hpos1 : 0 < ni := hpos.1
        dsimp only [adjV, iH] at hlen ⊢; omega
      set x := (adjV iH)[0]'h0_lt
      have hx_comp : comp x = i :=
        (mem_compVertsOf_iff H_dir comp i x).mp (by
          have := adjFromPairs_vBuckPairs H_dir comp hle_n i
          exact this ▸ List.getElem_mem h0_lt)
      have hx_m : s4.mem (vElemB + csrOffset adjV i.val) = x.val := by
        rw [hs4_pres_lt_tmp _ (by omega)]
        simpa [Nat.add_zero] using hcsrV.2 iH 0 h0_lt
      have hwit_lt : x.val / 2 < C.length := by
        have := x.isLt; simp only [H_dir, splitDigraph_n] at this; omega
      have hwit : IsNotInteriorWitness G C ⟨x.val / 2, hwit_lt⟩ :=
        isNotInteriorWitness_of_no_shortcut_feedback hC_nd hMn hM_adj hscH hQ T
          (localDigraphSpec_of hQ hscH T i) hno_fb hx_comp
      have htp : tailProg = (do
          let x' ← Memory.read (vElemB + csrOffset adjV i.val)
          pure (i.val + 1, (1, x' / 2))) := by dsimp only [tailProg]; exact ite_eq_right hsc
      rw [htp]
      refine ⟨validHistory_read_bind (by rw [hfr4]; omega) (validHistory_pure _ _ _),
        by rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            memoryCost_pure]; omega,
        by rw [clientState_bind_read, clientState_pure],
        by rw [clientResult_bind_read, clientResult_pure],
        Or.inl ⟨by rw [clientResult_bind_read, clientResult_pure],
          by rw [clientResult_bind_read, hx_m, clientResult_pure]; exact ⟨hwit_lt, hwit⟩⟩,
        fun _ _ => by rw [clientState_bind_read, clientState_pure],
        fun _ _ _ _ => by rw [clientState_bind_read, clientState_pure]⟩
  -- Combine all 5 substeps + tail
  have hst_all : (Memory.spec 0).clientState t
      (localCactusStep (((((vOffB, vElemB), (intOffB, intElemB)),
        ((qOutOffB, qOutElemB), (qInOffB, qInElemB))),
        (((hPairB, locIdB), (cycIdB, edgeMapB)), ((locPairB, locFbB), (scCycB, (tmpInB, ptrB))))),
        (i.val, (0, 0)))) = (Memory.spec 0).clientState s4 tailProg := by
    dsimp only [localCactusStep]
    rw [ite_eq_left rfl, clientState_bind_read, hv0, clientState_bind_read, hv1, hv_diff,
      clientState_bind_read, hi0, clientState_bind_read, hi1, hi_diff,
      clientState_bind_read, ho0, clientState_bind_read, ho1, ho_diff,
      clientState_bind_read, hqi0, clientState_bind_read, hqi1, hqi_diff,
      clientState_bind, clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      h5.2.2.2.1]
  have hres_all : (Memory.spec 0).clientResult t
      (localCactusStep (((((vOffB, vElemB), (intOffB, intElemB)),
        ((qOutOffB, qOutElemB), (qInOffB, qInElemB))),
        (((hPairB, locIdB), (cycIdB, edgeMapB)), ((locPairB, locFbB), (scCycB, (tmpInB, ptrB))))),
        (i.val, (0, 0)))) = (Memory.spec 0).clientResult s4 tailProg := by
    dsimp only [localCactusStep]
    rw [ite_eq_left rfl, clientResult_bind_read, hv0, clientResult_bind_read, hv1, hv_diff,
      clientResult_bind_read, hi0, clientResult_bind_read, hi1, hi_diff,
      clientResult_bind_read, ho0, clientResult_bind_read, ho1, ho_diff,
      clientResult_bind_read, hqi0, clientResult_bind_read, hqi1, hqi_diff,
      clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind,
      clientResult_bind, h5.2.2.2.1]
  refine ⟨hsafe_step, ?_, ?_, by rw [hst_all, htail.2.2.1, hfr4],
    by rw [hres_all]; exact htail.2.2.2.1, by rw [hres_all, hst_all]; exact htail.2.2.2.2.1,
    fun a ha => by rw [hst_all, htail.2.2.2.2.2.1 a ha]; exact hs4_pres_lt_tmp a ha,
    fun a ha1 ha2 hne => by
      rw [hst_all, htail.2.2.2.2.2.2 a ha1 ha2 hne]; exact hs4_pres_ptr a ha1 ha2⟩
  · dsimp only [localCactusStep]
    rw [ite_eq_left rfl]
    refine validHistory_read_bind (by omega) ?_; rw [hv0]
    refine validHistory_read_bind (by omega) ?_; rw [hv1, hv_diff]
    refine validHistory_read_bind (by omega) ?_; rw [hi0]
    refine validHistory_read_bind (by omega) ?_; rw [hi1, hi_diff]
    refine validHistory_read_bind (by omega) ?_; rw [ho0]
    refine validHistory_read_bind (by omega) ?_; rw [ho1, ho_diff]
    refine validHistory_read_bind (by omega) ?_; rw [hqi0]
    refine validHistory_read_bind (by omega) ?_; rw [hqi1, hqi_diff]
    exact validHistory_bind_step h1.2.1 (validHistory_bind_step h2.2.1
      (validHistory_bind_step h3.2.1 (validHistory_bind_step h4.2.1
        (validHistory_bind_step h5.2.1 (by rw [h5.2.2.2.1]; exact htail.1)))))
  · dsimp only [localCactusStep]
    rw [ite_eq_left rfl,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv0,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv1, hv_diff,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hi0,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hi1, hi_diff,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, ho0,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, ho1, ho_diff,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hqi0,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hqi1, hqi_diff,
      memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
      h5.2.2.2.1]
    have hm1 : memoryCost p1 t ≤ 7 * mInt := h1.2.2.1
    have hm2 : memoryCost p2 s1 ≤ 3 * mIn := h2.2.2.1
    have hm3 : memoryCost p3 s2 ≤ 12 * mSc := h3.2.2.1
    have hm4 : memoryCost p4 s3 ≤ 41 * ni + 30 * (mInt + mSc) + 3 := h4.2.2.1
    have hm5 : memoryCost p5 s4 ≤ mSc := h5.2.2.1
    have hmt : memoryCost tailProg s4 ≤ 2 := htail.2.1
    have hsum : ∀ a1 a2 a3 a4 a5 a6 : ℕ,
        a1 ≤ 7 * mInt → a2 ≤ 3 * mIn → a3 ≤ 12 * mSc →
        a4 ≤ 41 * ni + 30 * (mInt + mSc) + 3 → a5 ≤ mSc → a6 ≤ 2 →
        1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
          (a1 + (a2 + (a3 + (a4 + (a5 + a6)))))))))))) ≤
          41 * ni + 37 * mInt + 43 * mSc + 3 * mIn + 13 := by omega
    exact hsum _ _ _ _ _ _ hm1 hm2 hm3 hm4 hm5 hmt

/-- Full specification of `localCactusLoopProg` over all `Q_dir.n` 3-ECCs: either finds an early
non-interior witness `(found = 1, wit)` or fills `ptrB[0 .. Q_dir.n - 1]` with valid feedback
shortcut cycle pointers, in `O(H.n + H.m)` Word-RAM time and bump allocation. -/
theorem localCactusLoop_spec {G : Graph} {C : List (Fin G.n)} (hC_nd : C.Nodup)
    {M : MultiDigraph} (hMn : M.n = C.length)
    (hM_adj : ∀ a b : Fin M.n,
      M.EdgeAll a b ↔ (toDigraph G).Adj (C[a.val]'(hMn ▸ a.isLt)) (C[b.val]'(hMn ▸ b.isLt)))
    (hscH : (splitDigraph M).IsStronglyConnected)
    {Q_dir : MultiDigraph} {comp : Fin (splitDigraph M).n → Fin Q_dir.n}
    {edgeMap : Fin Q_dir.m → Fin (splitDigraph M).m}
    (hQ : IsQuotientGraph (splitDigraph M) (splitDigraph_no_loop M) Q_dir comp edgeMap)
    (T : DFSTree (Q_dir.toMultiGraph hQ.no_loop)) (h2Q_n : 2 ≤ Q_dir.n)
    (hle_n : Q_dir.n ≤ (splitDigraph M).n) (hle_m : Q_dir.n ≤ (splitDigraph M).m)
    (hmQ_le : Q_dir.m ≤ (splitDigraph M).m)
    {w vOffB vElemB intOffB intElemB qOutOffB qOutElemB qInOffB qInElemB : ℕ}
    {hPairB locIdB cycIdB edgeMapB locPairB locFbB scCycB tmpInB ptrB : ℕ}
    (hd_ro_tmp : max (max (max (vOffB + (splitDigraph M).n + 1) (vElemB + (splitDigraph M).n))
        (max (intOffB + (splitDigraph M).m + 1) (intElemB + (splitDigraph M).m)))
      (max (max (qOutOffB + (splitDigraph M).m + 1) (qOutElemB + Q_dir.m))
        (max (qInOffB + (splitDigraph M).m + 1) (qInElemB + Q_dir.m))) ≤ tmpInB)
    (hd_aux_tmp : max (max (hPairB + 2 * (splitDigraph M).m) (locIdB + (splitDigraph M).n))
      (max (cycIdB + Q_dir.m) (edgeMapB + Q_dir.m)) ≤ tmpInB)
    (hd_tmp_lp : tmpInB + Q_dir.m ≤ locPairB)
    (hd_lp_sc : locPairB + 2 * ((splitDigraph M).m + Q_dir.m) ≤ scCycB)
    (hd_sc_lf : scCycB + Q_dir.m ≤ locFbB)
    (hd_lf_ptr : locFbB + ((splitDigraph M).m + Q_dir.m) ≤ ptrB)
    {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hfr : ptrB + Q_dir.n ≤ s.frontier)
    (hfit : Fits w (s.frontier + 12 * (splitDigraph M).n + 5 * (splitDigraph M).m +
      5 * Q_dir.m + Q_dir.n + 4))
    (hcsrV : CSRAt (adjFromPairs (splitDigraph M).n
      (vBuckPairs (splitDigraph M) comp hle_n)) vOffB vElemB s.mem)
    (hcsrI : CSRAt (adjFromPairs (splitDigraph M).m
      (intBuckPairs (splitDigraph M) comp hle_m)) intOffB intElemB s.mem)
    (hcsrO : CSRAt (adjFromPairs (splitDigraph M).m
      (qOutBuckPairs Q_dir hle_m hmQ_le)) qOutOffB qOutElemB s.mem)
    (hcsrIn : CSRAt (adjFromPairs (splitDigraph M).m
      (qInBuckPairs Q_dir hle_m hmQ_le)) qInOffB qInElemB s.mem)
    (hhp : MultiPairsAt (splitDigraph M) hPairB s.mem)
    (hloc : ∀ x : Fin (splitDigraph M).n,
      s.mem (locIdB + x.val) = (compVertsOf (splitDigraph M) comp (comp x)).idxOf x)
    (hcyc : ∀ q : Fin Q_dir.m,
      s.mem (cycIdB + q.val) =
        (cactusCycId (isTwoEdgeConnected_toMultiGraph hQ.no_loop (hQ.stronglyConnected hscH))
          (hQ.threeEdgeConn_trivial hscH) T q).val)
    (hem : ∀ q : Fin Q_dir.m, s.mem (edgeMapB + q.val) = (edgeMap q).val) :
    let H_dir := splitDigraph M
    let env : LocalCactusEnv :=
      ((((vOffB, vElemB), (intOffB, intElemB)), ((qOutOffB, qOutElemB), (qInOffB, qInElemB))),
       (((hPairB, locIdB), (cycIdB, edgeMapB)), ((locPairB, locFbB), (scCycB, (tmpInB, ptrB)))))
    let prog := localCactusLoopProg (env, Q_dir.n)
    let res := (Memory.spec 0).clientResult s prog
    let t := (Memory.spec 0).clientState s prog
    iterationSafe localCactusStep localCactusSafe w env Q_dir.n (0, (0, 0)) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 41 * H_dir.n + 37 * H_dir.m + 46 * Q_dir.m + 13 * Q_dir.n ∧
    s.frontier ≤ t.frontier ∧
    t.frontier ≤ s.frontier + 12 * H_dir.n + 4 * H_dir.m + 4 * Q_dir.m + Q_dir.n ∧
    ((res.2.1 = 1 ∧ ∃ hwit : res.2.2 < C.length, IsNotInteriorWitness G C ⟨res.2.2, hwit⟩) ∨
     (res.2.1 = 0 ∧
      ∃ ptr : Fin Q_dir.n → Fin Q_dir.m,
        (∀ i : Fin Q_dir.n, t.mem (ptrB + i.val) = (ptr i).val) ∧
        (∀ i : Fin Q_dir.n, ∃ a : Fin (localDigraphOf hQ hscH T i).m,
          (localDigraphSpec_of hQ hscH T i).arcKind a = Sum.inr (ptr i) ∧
          IsFeedbackArc (localDigraphOf hQ hscH T i) a))) ∧
    (∀ a, a < tmpInB → t.mem a = s.mem a) := by
  let H_dir := splitDigraph M
  let adjV := adjFromPairs H_dir.n (vBuckPairs H_dir comp hle_n)
  let adjI := adjFromPairs H_dir.m (intBuckPairs H_dir comp hle_m)
  let adjO := adjFromPairs H_dir.m (qOutBuckPairs Q_dir hle_m hmQ_le)
  let adjIn := adjFromPairs H_dir.m (qInBuckPairs Q_dir hle_m hmQ_le)
  let env : LocalCactusEnv :=
    ((((vOffB, vElemB), (intOffB, intElemB)), ((qOutOffB, qOutElemB), (qInOffB, qInElemB))),
     (((hPairB, locIdB), (cycIdB, edgeMapB)), ((locPairB, locFbB), (scCycB, (tmpInB, ptrB)))))
  have hlay : LocalCactusMemLayout H_dir.n H_dir.m Q_dir.m
      vOffB vElemB intOffB intElemB qOutOffB qOutElemB qInOffB qInElemB
      hPairB locIdB cycIdB edgeMapB locPairB locFbB scCycB tmpInB ptrB :=
    localCactusMemLayout_of_max hd_ro_tmp hd_aux_tmp hd_tmp_lp hd_lp_sc hd_sc_lf hd_lf_ptr
  have hfit' : Fits w (s.frontier + 12 * H_dir.n + 5 * H_dir.m + 5 * Q_dir.m + Q_dir.n + 4) := hfit
  clear hd_ro_tmp hd_aux_tmp hd_tmp_lp hd_lp_sc hd_sc_lf hd_lf_ptr hfit
  have htotV : csrOffset adjV Q_dir.n ≤ H_dir.n := by
    have h1 := csrOffset_mono adjV hle_n
    rw [csrOffset_adjFromPairs_full, length_vBuckPairs] at h1; exact h1
  have htotI : csrOffset adjI Q_dir.n ≤ H_dir.m := by
    have h1 := csrOffset_mono adjI hle_m
    rw [csrOffset_adjFromPairs_full] at h1
    exact le_trans h1 (length_intBuckPairs_le H_dir comp hle_m)
  have htotO : csrOffset adjO Q_dir.n ≤ Q_dir.m := by
    have h1 := csrOffset_mono adjO hle_m
    rw [csrOffset_adjFromPairs_full, length_qOutBuckPairs] at h1; exact h1
  have htotIn : csrOffset adjIn Q_dir.n ≤ Q_dir.m := by
    have h1 := csrOffset_mono adjIn hle_m
    rw [csrOffset_adjFromPairs_full, length_qInBuckPairs] at h1; exact h1
  have hgo : ∀ (rem i fnd wit : ℕ) (t : Memory.State), i + rem = Q_dir.n →
      Memory.WellFormed w t → s.frontier ≤ t.frontier →
      t.frontier ≤ s.frontier + 12 * csrOffset adjV i + 4 * csrOffset adjI i +
        4 * csrOffset adjO i + i →
      (∀ a, a < tmpInB → t.mem a = s.mem a) →
      ((fnd = 1 ∧ ∃ hwit : wit < C.length, IsNotInteriorWitness G C ⟨wit, hwit⟩) ∨
       (fnd = 0 ∧ ∀ j : Fin Q_dir.n, j.val < i →
         ∃ b : Fin Q_dir.m, t.mem (ptrB + j.val) = b.val ∧
           ∃ a : Fin (localDigraphOf hQ hscH T j).m,
             (localDigraphSpec_of hQ hscH T j).arcKind a = Sum.inr b ∧
             IsFeedbackArc (localDigraphOf hQ hscH T j) a)) →
      let prog := iterate localCactusStep env rem (i, (fnd, wit))
      let res := (Memory.spec 0).clientResult t prog
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe localCactusStep localCactusSafe w env rem (i, (fnd, wit)) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 41 * (H_dir.n - csrOffset adjV i) + 37 * (H_dir.m - csrOffset adjI i) +
        43 * (Q_dir.m - csrOffset adjO i) + 3 * (Q_dir.m - csrOffset adjIn i) + 13 * rem ∧
      s.frontier ≤ tEnd.frontier ∧
      tEnd.frontier ≤ s.frontier + 12 * H_dir.n + 4 * H_dir.m + 4 * Q_dir.m + Q_dir.n ∧
      ((res.2.1 = 1 ∧ ∃ hwit : res.2.2 < C.length, IsNotInteriorWitness G C ⟨res.2.2, hwit⟩) ∨
       (res.2.1 = 0 ∧ ∀ j : Fin Q_dir.n,
         ∃ b : Fin Q_dir.m, tEnd.mem (ptrB + j.val) = b.val ∧
           ∃ a : Fin (localDigraphOf hQ hscH T j).m,
             (localDigraphSpec_of hQ hscH T j).arcKind a = Sum.inr b ∧
             IsFeedbackArc (localDigraphOf hQ hscH T j) a)) ∧
      (∀ a, a < tmpInB → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro i fnd wit t hi _ hfr_lo hfr_hi hpres hinv
      have hV := csrOffset_mono adjV (by omega : i ≤ Q_dir.n)
      have hI := csrOffset_mono adjI (by omega : i ≤ Q_dir.n)
      have hO := csrOffset_mono adjO (by omega : i ≤ Q_dir.n)
      refine ⟨trivial, validHistory_pure _ _ _, by simp [iterate, memoryCost_pure],
        by unfold iterate; rw [clientState_pure]; exact hfr_lo,
        by unfold iterate; rw [clientState_pure]; exact le_trans hfr_hi (by omega),
        ?_, fun a ha => by unfold iterate; rw [clientState_pure]; exact hpres a ha⟩
      rcases hinv with ⟨hf1, hw⟩ | ⟨hf0, hptr⟩
      · exact Or.inl ⟨by unfold iterate; rw [clientResult_pure]; exact hf1,
          by unfold iterate; simp only [clientResult_pure]; exact hw⟩
      · exact Or.inr ⟨by unfold iterate; rw [clientResult_pure]; exact hf0, fun j => by
          unfold iterate; rw [clientState_pure]; exact hptr j (by have := j.isLt; omega)⟩
    | succ rem ih =>
      intro i fnd wit t hi hwf_t hfr_lo hfr_hi hpres hinv
      let iF : Fin Q_dir.n := ⟨i, by omega⟩
      let iH : Fin H_dir.n := ⟨i, lt_of_lt_of_le iF.isLt hle_n⟩
      let iM : Fin H_dir.m := ⟨i, lt_of_lt_of_le iF.isLt hle_m⟩
      have hsuccV : csrOffset adjV (i + 1) =
          csrOffset adjV i + (compVertsOf H_dir comp iF).length := by
        have h1 := csrOffset_succ adjV iH.isLt
        have h2 : (adjV iH).length = (compVertsOf H_dir comp iF).length :=
          congrArg List.length (adjFromPairs_vBuckPairs H_dir comp hle_n iF)
        dsimp only [iH] at h1 h2; omega
      have hsuccI : csrOffset adjI (i + 1) =
          csrOffset adjI i + (compIntEdgesOf H_dir comp iF).length := by
        have h1 := csrOffset_succ adjI iM.isLt
        have h2 : (adjI iM).length = (compIntEdgesOf H_dir comp iF).length :=
          congrArg List.length (adjFromPairs_intBuckPairs H_dir comp hle_m iF)
        dsimp only [iM] at h1 h2; omega
      have hsuccO : csrOffset adjO (i + 1) = csrOffset adjO i + (compQOutOf Q_dir iF).length := by
        have h1 := csrOffset_succ adjO iM.isLt
        have h2 : (adjO iM).length = (compQOutOf Q_dir iF).length := by
          simpa only [List.length_map] using
            congrArg List.length (adjFromPairs_qOutBuckPairs Q_dir hle_m hmQ_le iF)
        dsimp only [iM] at h1 h2; omega
      have hsuccIn : csrOffset adjIn (i + 1) = csrOffset adjIn i + (compQInOf Q_dir iF).length := by
        have h1 := csrOffset_succ adjIn iM.isLt
        have h2 : (adjIn iM).length = (compQInOf Q_dir iF).length := by
          simpa only [List.length_map] using
            congrArg List.length (adjFromPairs_qInBuckPairs Q_dir hle_m hmQ_le iF)
        dsimp only [iM] at h1 h2; omega
      have hleV1 : csrOffset adjV (i + 1) ≤ H_dir.n :=
        le_trans (csrOffset_mono adjV (by omega)) htotV
      have hleI1 : csrOffset adjI (i + 1) ≤ H_dir.m :=
        le_trans (csrOffset_mono adjI (by omega)) htotI
      have hleO1 : csrOffset adjO (i + 1) ≤ Q_dir.m :=
        le_trans (csrOffset_mono adjO (by omega)) htotO
      have hleIn1 : csrOffset adjIn (i + 1) ≤ Q_dir.m :=
        le_trans (csrOffset_mono adjIn (by omega)) htotIn
      rcases hinv with ⟨hf1, hw⟩ | ⟨hf0, hptr⟩
      · subst hf1
        have hne0 : (1 : ℕ) ≠ 0 := by omega
        have hsafe1 : localCactusSafe w (env, (i, (1, wit))) t :=
          ⟨hfit'.of_le (by omega), fun _ => hfit'.of_le (by omega), fun h => absurd h hne0⟩
        have hres1 : (Memory.spec 0).clientResult t (localCactusStep (env, (i, (1, wit)))) =
            (i + 1, (1, wit)) := by
          dsimp only [localCactusStep, env]
          rw [ite_eq_right hne0, clientResult_bind_read, clientResult_pure]
        have hst1 : (Memory.spec 0).clientState t (localCactusStep (env, (i, (1, wit)))) = t := by
          dsimp only [localCactusStep, env]
          rw [ite_eq_right hne0, clientState_bind_read, clientState_pure]
        have hvh1 : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (localCactusStep (env, (i, (1, wit))))) := by
          dsimp only [localCactusStep, env]; rw [ite_eq_right hne0]
          exact validHistory_read_bind (by omega) (validHistory_pure _ _ _)
        have hmc1 : memoryCost (localCactusStep (env, (i, (1, wit)))) t = 1 := by
          dsimp only [localCactusStep, env]
          rw [ite_eq_right hne0, memoryCost_bind', memoryCost_read, clientState_read,
            memoryCost_pure]
        have hih := ih (i + 1) 1 wit t (by omega) hwf_t hfr_lo (by omega) hpres (Or.inl ⟨rfl, hw⟩)
        refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
          validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hres1, hst1, hmc1]; have := hih.2.2.1; omega,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
          by unfold iterate
             have h1r : (Memory.spec 0).clientResult t
                 (localCactusStep (env, (i, (1, wit))) >>= iterate localCactusStep env rem) =
                 (Memory.spec 0).clientResult t
                   (iterate localCactusStep env rem (i + 1, (1, wit))) := by
               rw [clientResult_bind, hres1, hst1]
             have h1s : (Memory.spec 0).clientState t
                 (localCactusStep (env, (i, (1, wit))) >>= iterate localCactusStep env rem) =
                 (Memory.spec 0).clientState t
                   (iterate localCactusStep env rem (i + 1, (1, wit))) := by
               rw [clientState_bind, hres1, hst1]
             simp only [h1r, h1s]; exact hih.2.2.2.2.2.1,
          fun a ha => by unfold iterate; rw [clientState_bind, hres1, hst1]
                         exact hih.2.2.2.2.2.2 a ha⟩
      · subst hf0
        have hcsrV_t : CSRAt adjV vOffB vElemB t.mem :=
          csrAt_of_eqOn (m := H_dir.n) hcsrV
            (le_of_eq (by rw [csrOffset_adjFromPairs_full, length_vBuckPairs]))
            (fun a _ ha2 => hpres a (lt_of_lt_of_le (Nat.lt_succ_of_le ha2) hlay.vOff))
            (fun a _ ha2 => hpres a (lt_of_lt_of_le ha2 hlay.vElem))
        have hcsrI_t : CSRAt adjI intOffB intElemB t.mem :=
          csrAt_of_eqOn (m := H_dir.m) hcsrI
            (by rw [csrOffset_adjFromPairs_full]; exact length_intBuckPairs_le H_dir comp hle_m)
            (fun a _ ha2 => hpres a (lt_of_lt_of_le (Nat.lt_succ_of_le ha2) hlay.intOff))
            (fun a _ ha2 => hpres a (lt_of_lt_of_le ha2 hlay.intElem))
        have hcsrO_t : CSRAt adjO qOutOffB qOutElemB t.mem :=
          csrAt_of_eqOn (m := Q_dir.m) hcsrO
            (le_of_eq (by rw [csrOffset_adjFromPairs_full, length_qOutBuckPairs]))
            (fun a _ ha2 => hpres a (lt_of_lt_of_le (Nat.lt_succ_of_le ha2) hlay.qOutOff))
            (fun a _ ha2 => hpres a (lt_of_lt_of_le ha2 hlay.qOutElem))
        have hcsrIn_t : CSRAt adjIn qInOffB qInElemB t.mem :=
          csrAt_of_eqOn (m := Q_dir.m) hcsrIn
            (le_of_eq (by rw [csrOffset_adjFromPairs_full, length_qInBuckPairs]))
            (fun a _ ha2 => hpres a (lt_of_lt_of_le (Nat.lt_succ_of_le ha2) hlay.qInOff))
            (fun a _ ha2 => hpres a (lt_of_lt_of_le ha2 hlay.qInElem))
        have hhp_t : MultiPairsAt H_dir hPairB t.mem := fun e => by
          have he := e.isLt
          rw [hpres _ (lt_of_lt_of_le (by omega) hlay.hPair),
            hpres _ (lt_of_lt_of_le (by omega) hlay.hPair)]
          exact hhp e
        have hloc_t : ∀ x : Fin H_dir.n,
            t.mem (locIdB + x.val) = (compVertsOf H_dir comp (comp x)).idxOf x := fun x =>
          (hpres _ (lt_of_lt_of_le (Nat.add_lt_add_left x.isLt _) hlay.locId)).trans (hloc x)
        have hcyc_t : ∀ q : Fin Q_dir.m,
            t.mem (cycIdB + q.val) =
              (cactusCycId (isTwoEdgeConnected_toMultiGraph hQ.no_loop (hQ.stronglyConnected hscH))
                (hQ.threeEdgeConn_trivial hscH) T q).val := fun q =>
          (hpres _ (lt_of_lt_of_le (Nat.add_lt_add_left q.isLt _) hlay.cycId)).trans (hcyc q)
        have hem_t : ∀ q : Fin Q_dir.m, t.mem (edgeMapB + q.val) = (edgeMap q).val := fun q =>
          (hpres _ (lt_of_lt_of_le (Nat.add_lt_add_left q.isLt _) hlay.edgeMap)).trans (hem q)
        have hstep_fit : t.frontier + 12 * (compVertsOf H_dir comp iF).length +
            5 * ((compIntEdgesOf H_dir comp iF).length + (compQOutOf Q_dir iF).length) + 4 ≤
            s.frontier + 12 * H_dir.n + 5 * H_dir.m + 5 * Q_dir.m + Q_dir.n + 4 := by omega
        have hstep := localCactusStep_spec_active hC_nd hMn hM_adj hscH hQ T h2Q_n hle_n hle_m
          hmQ_le iF (w := w) (vOffB := vOffB) (vElemB := vElemB) (intOffB := intOffB)
          (intElemB := intElemB) (qOutOffB := qOutOffB) (qOutElemB := qOutElemB)
          (qInOffB := qInOffB) (qInElemB := qInElemB) (hPairB := hPairB) (locIdB := locIdB)
          (cycIdB := cycIdB) (edgeMapB := edgeMapB) (locPairB := locPairB) (locFbB := locFbB)
          (scCycB := scCycB) (tmpInB := tmpInB) (ptrB := ptrB)
          hlay hwf_t (le_trans hfr hfr_lo) (hfit'.of_le hstep_fit)
          hcsrV_t hcsrI_t hcsrO_t hcsrIn_t hhp_t hloc_t hcyc_t hem_t
        have hstep_eq : localCactusStep (env, (i, (0, wit))) =
            localCactusStep (env, (i, (0, 0))) := by
          dsimp only [localCactusStep, env]; rw [ite_eq_left rfl, ite_eq_left rfl]
        have hsafe_w : localCactusSafe w (env, (i, (0, wit))) t := hstep.1
        set res1 := (Memory.spec 0).clientResult t (localCactusStep (env, (i, (0, 0))))
        set t1 := (Memory.spec 0).clientState t (localCactusStep (env, (i, (0, 0))))
        have hV_eq : (compVertsOf H_dir comp iF).length =
            (compVertsOf (splitDigraph M) comp iF).length := rfl
        have hI_eq : (compIntEdgesOf H_dir comp iF).length =
            (compIntEdgesOf (splitDigraph M) comp iF).length := rfl
        have hwf1 : Memory.WellFormed w t1 := wellFormed_clientState hwf_t hstep.2.1
        have hfr1_lo : s.frontier ≤ t1.frontier := by rw [hstep.2.2.2.1]; omega
        have hfr1_hi : t1.frontier ≤ s.frontier + 12 * csrOffset adjV (i + 1) +
            4 * csrOffset adjI (i + 1) + 4 * csrOffset adjO (i + 1) + (i + 1) := by
          rw [hstep.2.2.2.1]; simp only [feedbackArcScratchSize_eq]; omega
        have hpres1 : ∀ a, a < tmpInB → t1.mem a = s.mem a := fun a ha =>
          (hstep.2.2.2.2.2.2.1 a ha).trans (hpres a ha)
        have hinv1 : (res1.2.1 = 1 ∧ ∃ hwit : res1.2.2 < C.length,
              IsNotInteriorWitness G C ⟨res1.2.2, hwit⟩) ∨
            (res1.2.1 = 0 ∧ ∀ j : Fin Q_dir.n, j.val < i + 1 →
              ∃ b : Fin Q_dir.m, t1.mem (ptrB + j.val) = b.val ∧
                ∃ a : Fin (localDigraphOf hQ hscH T j).m,
                  (localDigraphSpec_of hQ hscH T j).arcKind a = Sum.inr b ∧
                  IsFeedbackArc (localDigraphOf hQ hscH T j) a) := by
          rcases hstep.2.2.2.2.2.1 with h1 | ⟨hf0', _, b, hb_m, a, ha_k, ha_fb⟩
          · exact Or.inl h1
          · refine Or.inr ⟨hf0', fun j hj => ?_⟩
            by_cases hji : j.val = i
            · have hEq : j = iF := Fin.ext hji
              subst hEq; exact ⟨b, hb_m, a, ha_k, ha_fb⟩
            · obtain ⟨bj, hbj_m, aj, haj_k, haj_fb⟩ := hptr j (by omega)
              refine ⟨bj, ?_, aj, haj_k, haj_fb⟩
              rw [hstep.2.2.2.2.2.2.2 (ptrB + j.val) (by omega) (by have := j.isLt; omega)
                (by change ptrB + j.val ≠ ptrB + i; omega)]
              exact hbj_m
        have hres1_eq : (Memory.spec 0).clientResult t (localCactusStep (env, (i, (0, wit)))) =
            (i + 1, (res1.2.1, res1.2.2)) := by
          rw [hstep_eq]; exact Prod.ext hstep.2.2.2.2.1 (Prod.ext rfl rfl)
        have hst1_eq : (Memory.spec 0).clientState t (localCactusStep (env, (i, (0, wit)))) = t1 :=
          by rw [hstep_eq]
        have hih := ih (i + 1) res1.2.1 res1.2.2 t1 (by omega) hwf1 hfr1_lo hfr1_hi hpres1 hinv1
        refine ⟨⟨hsafe_w, by rw [hres1_eq, hst1_eq]; exact hih.1⟩,
          validHistory_bind_step (hstep_eq ▸ hstep.2.1) (by rw [hres1_eq, hst1_eq]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hres1_eq, hst1_eq, hstep_eq]
             have hm1 : memoryCost (localCactusStep (env, (i, (0, 0)))) t ≤
                 41 * (compVertsOf H_dir comp iF).length +
                 37 * (compIntEdgesOf H_dir comp iF).length +
                 43 * (compQOutOf Q_dir iF).length +
                 3 * (compQInOf Q_dir iF).length + 13 := hstep.2.2.1
             have hm2 := hih.2.2.1; omega,
          by unfold iterate; rw [clientState_bind, hres1_eq, hst1_eq]; exact hih.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1_eq, hst1_eq]; exact hih.2.2.2.2.1,
          by unfold iterate
             have h1r : (Memory.spec 0).clientResult t
                 (localCactusStep (env, (i, (0, wit))) >>= iterate localCactusStep env rem) =
                 (Memory.spec 0).clientResult t1
                   (iterate localCactusStep env rem (i + 1, (res1.2.1, res1.2.2))) := by
               rw [clientResult_bind, hres1_eq, hst1_eq]
             have h1s : (Memory.spec 0).clientState t
                 (localCactusStep (env, (i, (0, wit))) >>= iterate localCactusStep env rem) =
                 (Memory.spec 0).clientState t1
                   (iterate localCactusStep env rem (i + 1, (res1.2.1, res1.2.2))) := by
               rw [clientState_bind, hres1_eq, hst1_eq]
             simp only [h1r, h1s]; exact hih.2.2.2.2.2.1,
          fun a ha => by unfold iterate; rw [clientState_bind, hres1_eq, hst1_eq]
                         exact hih.2.2.2.2.2.2 a ha⟩
  have hres := hgo Q_dir.n 0 0 0 s (Nat.zero_add _) hwf le_rfl (by simp [csrOffset])
    (fun _ _ => rfl) (Or.inr ⟨rfl, fun _ hj => by omega⟩)
  refine ⟨by simpa [localCactusLoopProg] using hres.1,
    by simpa [localCactusLoopProg] using hres.2.1,
    by have hm := hres.2.2.1
       simp only [csrOffset, List.take_zero, List.map_nil, List.sum_nil, Nat.sub_zero] at hm
       have hHn : H_dir.n = (splitDigraph M).n := rfl
       have hHm : H_dir.m = (splitDigraph M).m := rfl
       simpa [localCactusLoopProg] using le_trans hm (by omega),
    by simpa [localCactusLoopProg] using hres.2.2.2.1,
    by simpa [localCactusLoopProg] using hres.2.2.2.2.1,
    ?_,
    fun a ha => by simpa [localCactusLoopProg] using hres.2.2.2.2.2.2 a ha⟩
  rcases hres.2.2.2.2.2.1 with h1 | ⟨hf0, hall⟩
  · exact Or.inl (by simpa [localCactusLoopProg] using h1)
  · refine Or.inr ⟨by simpa [localCactusLoopProg] using hf0, fun i => (hall i).choose,
      fun i => by simpa [localCactusLoopProg] using (hall i).choose_spec.1,
      fun i => (hall i).choose_spec.2⟩

end Papers.arxiv_2605_13074
