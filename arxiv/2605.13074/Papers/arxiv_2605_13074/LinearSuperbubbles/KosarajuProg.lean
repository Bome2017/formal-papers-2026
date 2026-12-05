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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.KosarajuPasses
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Engine 2 (Word-RAM): Kosaraju Pass 3 and Top-Level `kosarajuProg`

Completes the linear-time Kosaraju SCC Word-RAM program (`kosarajuProg`) over `Basis.exact` by
combining Passes 1–2 (`KosarajuPasses`) with Pass 3 (reverse CSR DFS peeling SCCs into
`kCompVertsB`, `kCompOffB`, and `kCompOfB`), while preserving the transpose CSR at
`(kRevOffB, kRevEdgeB)` for downstream `extIn` checks in `SungProg`.

## Main definitions

* `Papers.«arxiv-2605.13074».kosarajuProg`: 3-pass `O(n + m)` Kosaraju SCC `Memory.Prog`.

## Main results

* `Papers.«arxiv-2605.13074».kosarajuProg_spec`: exact functional specification, transpose CSR
  preservation, `ValidHistory`, memory framing, and `O(n + m)` memory cost.
* `Papers.«arxiv-2605.13074».kosarajuProg_realizes`: `Basis.exact` realization certificate.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Pass 3: Reverse DFS peeling SCCs and labeling `compOfB` / `compOffB` -/

private def labelCompStep : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((compVertsB, compOfB), cId), (j, jEnd)) => do
    let v ← Memory.read (compVertsB + j)
    Memory.write (compOfB + v) cId
    pure (j + 1, jEnd)

private def labelCompSafe (w : ℕ) (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let (((compVertsB, compOfB), _cId), (j, _jEnd)) := d
  Fits w (compVertsB + j) ∧ Fits w (compOfB + s.mem (compVertsB + j)) ∧ Fits w (j + 1)

private theorem labelCompStep_realizes :
    Realizes .exact labelCompStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) labelCompSafe (fun _ _ => 0) := by
  unfold labelCompStep
  realize
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private theorem memoryCost_labelCompStep (x : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (labelCompStep x) s = 2 := by
  rcases x with ⟨⟨⟨cvB, coB⟩, cId⟩, ⟨j, jEnd⟩⟩
  unfold labelCompStep
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]

private def kPeelStep :
    (((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ × ℕ) →
      Memory.Prog (ℕ × ℕ × ℕ)
  | (((((revOffB, revEdgeB), (visB, compVertsB, stkB)), ((ordB, compOfB, compOffB), (n, m))),
      (k, fc, numC))) => do
    let r ← Memory.read (ordB + k)
    let fc' ← dfsVisitProg (((revOffB, revEdgeB), (visB, compVertsB, stkB)), ((n, m), (r, fc)))
    if fc < fc' then
      Memory.write (compOffB + numC) fc
      let _ ← boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) labelCompStep
        ((compVertsB, compOfB), numC) (fc' - fc) (fc, fc')
      pure (k + 1, fc', numC + 1)
    else
      pure (k + 1, fc, numC)

private def kPeelSafe (w : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ × ℕ))
    (s : Memory.State) : Prop :=
  let ((((revOffB, revEdgeB), (visB, compVertsB, stkB)), ((ordB, compOfB, compOffB), (n, m))),
      (k, fc, numC)) := d
  let r := s.mem (ordB + k)
  DFSLayout revOffB revEdgeB visB compVertsB stkB n m ∧
  stkB + 3 * n ≤ ordB ∧ ordB + n ≤ compOfB ∧ compOfB + n ≤ compOffB ∧
  compOffB + n + 1 ≤ revOffB ∧
  k < n ∧ r < n ∧ numC ≤ fc ∧ Fits w 1 ∧
  Fits w (revOffB + n + 1) ∧ Fits w (revEdgeB + m) ∧ Fits w (stkB + 3 * n + m + 4) ∧
  revOffB + n + 1 ≤ s.frontier ∧ revEdgeB + m ≤ s.frontier ∧ stkB + 3 * n ≤ s.frontier ∧
  ∃ (revAdj : Fin n → List (Fin n)) (vis : Finset (Fin n)),
    csrOffset revAdj n ≤ m ∧ fc + (n - vis.card) ≤ n ∧
    CSRAt revAdj revOffB revEdgeB s.mem ∧ VisAt vis visB s.mem

private theorem kPeelStep_realizes :
    Realizes .exact kPeelStep
      (WordEncoding.encode
        (α := (((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ)) kPeelSafe (fun _ _ => 0) := by
  unfold kPeelStep
  have hpos : ∀ x s, 1 ≤ memoryCost (labelCompStep x) s := fun x s => by
    rw [memoryCost_labelCompStep]; omega
  realize [dfsVisitProg_realizes, labelCompStep_realizes, hpos]
  all_goals (
    rcases d with ⟨⟨⟨⟨roB, reB⟩, ⟨vB, cvB, sB⟩⟩, ⟨⟨oB, coB, cfB⟩, ⟨n, m⟩⟩⟩, ⟨k, fc, numC⟩⟩
    dsimp only [kPeelSafe] at h ⊢
    obtain ⟨hlay, hso, hoc, hcc, hcr, hkn, hrn, hnc, hf1, hfro, hfre, hfs, hfr1, hfr2, hfr3,
      revAdj, vis, hmc, hcons, hcsr, hvis⟩ := h
    first
    | exact hlay
    | exact hrn
    | exact hf1
    | exact hfro
    | exact hfre
    | exact hfs
    | exact hfr1
    | exact hfr2
    | exact hfr3
    | exact ⟨revAdj, vis, hmc, hcons, hcsr, hvis⟩
    | exact hfro.of_le (by omega)
    | ( set rF : Fin n := ⟨s.mem (oB + k), hrn⟩
        have hvs := dfsVisitProg_spec revAdj roB reB vB cvB sB hlay hmc hfro hfre hfs hf1
          rF fc vis hcons hfr1 hfr2 hfr3 hcsr hvis
        set sNew := visit revAdj n rF ⟨vis, []⟩
        set s1 := (Memory.spec 0).clientState s
          (dfsVisitProg (((roB, reB), (vB, cvB, sB)), ((n, m), (s.mem (oB + k), fc))))
        have hfc'_eq : (Memory.spec 0).clientResult s
            (dfsVisitProg (((roB, reB), (vB, cvB, sB)), ((n, m), (s.mem (oB + k), fc)))) =
            fc + sNew.finished.length := hvs.2.2.1
        have hlen_le : fc + sNew.finished.length ≤ n := by
          have hnd := (visit_nil_struct revAdj n rF vis).1
          have hdisj := (visit_nil_struct revAdj n rF vis).2.1
          have hvis_le : vis.card ≤ n := by simpa using Finset.card_le_univ vis
          have hsub : sNew.finished.toFinset ⊆ Finset.univ \ vis := fun x hx =>
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hdisj x (List.mem_toFinset.mp hx)⟩
          have hc1 := Finset.card_le_card hsub
          dsimp only [sNew] at hc1 ⊢
          rw [List.toFinset_card_of_nodup hnd, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin] at hc1
          omega
        intro _
        set s2 : Memory.State := ⟨Function.update s1.mem (cfB + numC) fc, s1.frontier⟩
        have hgo : ∀ (rem idx : ℕ) (t : Memory.State),
            idx + rem = sNew.finished.length →
            (∀ q (hq : q < sNew.finished.length), t.mem (cvB + (fc + q)) < n) →
            whileSafe (fun _ (p : ℕ × ℕ) => p.1 < p.2) labelCompStep labelCompSafe w
              ((cvB, coB), numC) rem (fc + idx, fc + sNew.finished.length) t := by
          intro rem
          induction rem with
          | zero => intro idx t hsum _; unfold whileSafe; dsimp only; omega
          | succ rem ih =>
            intro idx t hsum hlt_cv
            unfold whileSafe
            have hlt_p : fc + idx < fc + sNew.finished.length := by omega
            rw [ite_eq_left hlt_p]
            have hmem_lt : t.mem (cvB + (fc + idx)) < n := hlt_cv idx (by omega)
            have hstep_res : (Memory.spec 0).clientResult t
                (labelCompStep (((cvB, coB), numC), (fc + idx, fc + sNew.finished.length))) =
                (fc + idx + 1, fc + sNew.finished.length) := by
              unfold labelCompStep
              rw [clientResult_bind_read, clientResult_bind_write, clientResult_pure]
            have hstep_st : (Memory.spec 0).clientState t
                (labelCompStep (((cvB, coB), numC), (fc + idx, fc + sNew.finished.length))) =
                ⟨Function.update t.mem (coB + t.mem (cvB + (fc + idx))) numC, t.frontier⟩ := by
              unfold labelCompStep
              rw [clientState_bind_read, clientState_bind_write, clientState_pure]
            refine ⟨⟨hfro.of_le (by
                simp only [dfsLayout_iff] at hlay; obtain ⟨_, _, hlv, hlf⟩ := hlay; omega),
                hfro.of_le (by omega), hfro.of_le (by omega)⟩, ?_⟩
            rw [hstep_res, hstep_st]
            simpa [Nat.add_assoc] using ih (idx + 1) _ (by omega) (fun q hq => by
              dsimp only
              rw [Function.update_of_ne (by
                simp only [dfsLayout_iff] at hlay; obtain ⟨_, _, hlv, hlf⟩ := hlay; omega)]
              exact hlt_cv q hq)
        rw [hfc'_eq]
        have hsub_eq : fc + sNew.finished.length - fc = sNew.finished.length := by omega
        rw [hsub_eq]
        exact whileSafe_mono (s₁ := labelCompSafe)
          (s₂ := fun w x s => labelCompSafe w (((cvB, coB), numC), x.2.1, x.2.2) s)
          (fun _ _ hs => hs)
          (by
            simpa [Nat.add_zero] using hgo sNew.finished.length 0 s2 (Nat.zero_add _)
              (fun q hq => by
                dsimp only [s2]
                rw [Function.update_of_ne (by
                  simp only [dfsLayout_iff] at hlay; obtain ⟨_, _, hlv, hlf⟩ := hlay; omega)]
                have h1 := hvs.2.2.2.2.2.2.1 q (by rw [List.length_reverse]; exact hq)
                have heq : cvB + (fc + q) = cvB + fc + q := by omega
                rw [heq, h1]
                exact (sNew.finished.reverse[q]'(by
                  rw [List.length_reverse]; exact hq)).isLt))))

private def kPeelProg :
    (((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ))) → Memory.Prog (ℕ × ℕ × ℕ)
  | env => iterate kPeelStep env env.2.2.1 (0, 0, 0)

private theorem kPeelProg_realizes :
    Realizes .exact kPeelProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (fun w d s => iterationSafe kPeelStep kPeelSafe w d d.2.2.1 (0, 0, 0) s)
      (fun _ _ => 0) := by
  unfold kPeelProg
  realize [kPeelStep_realizes]
  exact h

/-! ### Top-level `kosarajuProg` and full specification -/

/-- Three-pass Kosaraju SCC Word-RAM program (`O(n + m)`). Input `(((offB, edgeB), (n, m)), base)`.
Returns `numC = (kosarajuComps G).length` and populates `kCompOfB`, `kCompOffB`, `kCompVertsB`,
`kRevOffB`, `kRevEdgeB`. -/
def kosarajuProg : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) → Memory.Prog ℕ
  | (((offB, edgeB), (n, m)), base) => do
    let visB := base
    let compVertsB := visB + n
    let stkB := compVertsB + n
    let ordB := stkB + n + n + n
    let compOfB := ordB + n
    let compOffB := compOfB + n
    let revOffB := compOffB + n + 1
    let revEdgeB := revOffB + n + 1
    let revPairB := revEdgeB + m
    let revCurB := revPairB + m + m
    -- Pass 1: Forward DFS across `0 .. n - 1` + reverse finish order into `ordB`.
    fillRange ((visB, 0), n)
    let _ ← kDfs1Prog (((offB, edgeB), (visB, compVertsB, stkB)), (n, m))
    let _ ← revCopyProg ((compVertsB, ordB), n)
    -- Pass 2: Build transpose CSR `(revOffB, revEdgeB)`.
    let _ ← emitRevRowsProg (((offB, edgeB), (revPairB, m)), n)
    buildCSRFromPairs (((revPairB, revCurB), (revOffB, revEdgeB)), (n, m))
    -- Pass 3: Reverse DFS along `ordB` peeling SCCs into `compVertsB`, `compOffB`, `compOfB`.
    fillRange ((visB, 0), n)
    let (_, _, numC) ← kPeelProg
      (((revOffB, revEdgeB), (visB, compVertsB, stkB)), ((ordB, compOfB, compOffB), (n, m)))
    Memory.write (compOffB + numC) n
    pure numC

private theorem labelComp_spec {w n compVertsB compOfB cId fc : ℕ} {l : List (Fin n)}
    (hdisj : compVertsB + n ≤ compOfB) (hflen : fc + l.length ≤ n) (hcId : cId ≤ n)
    (hfit : Fits w (compOfB + n)) {s : Memory.State} (hfr : compOfB + n ≤ s.frontier)
    (hcv : FinAt l (compVertsB + fc) s.mem) :
    let prog := boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) labelCompStep
      ((compVertsB, compOfB), cId) l.length (fc, fc + l.length)
    let t := (Memory.spec 0).clientState s prog
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 2 * l.length ∧
    t.frontier = s.frontier ∧
    (∀ v : Fin n, t.mem (compOfB + v.val) = if v ∈ l then cId else s.mem (compOfB + v.val)) ∧
    (∀ a, a < compOfB ∨ compOfB + n ≤ a → t.mem a = s.mem a) := by
  have hgo : ∀ (rem idx : ℕ) (t : Memory.State),
      idx + rem = l.length → t.frontier = s.frontier →
      (∀ v : Fin n, t.mem (compOfB + v.val) =
        if v ∈ l.take idx then cId else s.mem (compOfB + v.val)) →
      (∀ a, a < compOfB ∨ compOfB + n ≤ a → t.mem a = s.mem a) →
      let prog := boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) labelCompStep
        ((compVertsB, compOfB), cId) rem (fc + idx, fc + l.length)
      let tEnd := (Memory.spec 0).clientState t prog
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 2 * rem ∧
      tEnd.frontier = s.frontier ∧
      (∀ v : Fin n, tEnd.mem (compOfB + v.val) =
        if v ∈ l then cId else s.mem (compOfB + v.val)) ∧
      (∀ a, a < compOfB ∨ compOfB + n ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro idx t hsum hfr_t hco hout
      have hidx : idx = l.length := by omega
      subst hidx
      refine ⟨validHistory_pure _ _ _, by unfold boundedWhile; rw [memoryCost_pure],
        by unfold boundedWhile; rw [clientState_pure, hfr_t],
        fun v => by
          unfold boundedWhile; rw [clientState_pure]; simpa [List.take_length] using hco v,
        fun a ha => by unfold boundedWhile; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro idx t hsum hfr_t hco hout
      have hidx_lt : idx < l.length := by omega
      have hlt : fc + idx < fc + l.length := by omega
      have hcv_v : t.mem (compVertsB + (fc + idx)) = (l[idx]'hidx_lt).val := by
        rw [hout _ (Or.inl (by omega))]
        have := hcv idx hidx_lt; simpa [Nat.add_assoc] using this
      set t1 : Memory.State :=
        ⟨Function.update t.mem (compOfB + (l[idx]'hidx_lt).val) cId, t.frontier⟩
      have hstep_res : (Memory.spec 0).clientResult t
          (labelCompStep (((compVertsB, compOfB), cId), (fc + idx, fc + l.length))) =
          (fc + (idx + 1), fc + l.length) := by
        unfold labelCompStep
        rw [clientResult_bind_read, clientResult_bind_write, clientResult_pure]; simp; omega
      have hstep_st : (Memory.spec 0).clientState t
          (labelCompStep (((compVertsB, compOfB), cId), (fc + idx, fc + l.length))) = t1 := by
        unfold labelCompStep
        rw [clientState_bind_read, clientState_bind_write, clientState_pure, hcv_v]
      have hstep_vh : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t
            (labelCompStep (((compVertsB, compOfB), cId), (fc + idx, fc + l.length)))) := by
        unfold labelCompStep
        refine validHistory_read_bind (by omega)
          (validHistory_write_bind (by rw [hcv_v]; have := (l[idx]'hidx_lt).isLt; omega)
            (hfit.of_le (by omega)) (validHistory_pure _ _ _))
      have hih := ih (idx + 1) t1 (by omega) hfr_t (fun v => by
        dsimp only [t1]
        simp only [List.take_succ_eq_append_getElem hidx_lt, List.mem_append, List.mem_singleton]
        by_cases hv : v = l[idx]'hidx_lt
        · subst hv; rw [Function.update_self]; simp
        · rw [Function.update_of_ne (fun h => hv (Fin.ext (by omega))), hco v]
          simp [hv])
        (fun a ha => by
          dsimp only [t1]
          rw [Function.update_of_ne (by have := (l[idx]'hidx_lt).isLt; omega)]
          exact hout a ha)
      have hbw_eq : boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) labelCompStep
            ((compVertsB, compOfB), cId) (rem + 1) (fc + idx, fc + l.length) =
          (do
            let a' ← labelCompStep (((compVertsB, compOfB), cId), (fc + idx, fc + l.length))
            boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) labelCompStep
              ((compVertsB, compOfB), cId) rem a') := by
        conv_lhs => unfold boundedWhile; rw [ite_eq_left hlt]
      have hbw_st : (Memory.spec 0).clientState t
          (boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) labelCompStep
            ((compVertsB, compOfB), cId) (rem + 1) (fc + idx, fc + l.length)) =
          (Memory.spec 0).clientState t1
            (boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) labelCompStep
              ((compVertsB, compOfB), cId) rem (fc + (idx + 1), fc + l.length)) := by
        rw [hbw_eq, clientState_bind, hstep_res, hstep_st]
      refine ⟨?_, ?_, by rw [hbw_st]; exact hih.2.2.1,
        fun v => by rw [hbw_st]; exact hih.2.2.2.1 v,
        fun a ha => by rw [hbw_st]; exact hih.2.2.2.2 a ha⟩
      · rw [hbw_eq]
        exact validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hih.1)
      · rw [hbw_eq, memoryCost_bind', memoryCost_labelCompStep, hstep_res, hstep_st]
        have := hih.2.1; omega
  simpa [Nat.add_zero] using
    hgo l.length 0 s (Nat.zero_add _) rfl (fun v => by simp) (fun _ _ => rfl)

private theorem kPeel_spec (G : Graph) {w base : ℕ}
    (hfit1 : Fits w 1)
    (hfit : Fits w (base + kosarajuSpace G.n G.m + G.m + 4))
    {s : Memory.State} (hfr : base + kosarajuSpace G.n G.m ≤ s.frontier)
    (hcsr : CSRAt (transposeAdj G.adj (List.finRange G.n))
      (kRevOffB base G.n) (kRevEdgeB base G.n) s.mem)
    (hord : FinAt (topologicalSort G.adj (List.finRange G.n)) (kOrdB base G.n) s.mem)
    (hvis0 : VisAt (∅ : Finset (Fin G.n)) (kVisB base G.n) s.mem) :
    let revOffB := kRevOffB base G.n
    let revEdgeB := kRevEdgeB base G.n
    let visB := kVisB base G.n
    let compVertsB := kCompVertsB base G.n
    let stkB := kStkB base G.n
    let ordB := kOrdB base G.n
    let compOfB := kCompOfB base G.n
    let compOffB := kCompOffB base G.n
    let env := (((revOffB, revEdgeB), (visB, compVertsB, stkB)),
      ((ordB, compOfB, compOffB), (G.n, G.m)))
    let prog := iterate kPeelStep env G.n (0, 0, 0)
    let t := (Memory.spec 0).clientState s prog
    let comps := kosarajuComps G
    iterationSafe kPeelStep kPeelSafe w env G.n (0, 0, 0) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 32 * G.n + 12 * G.m ∧
    (Memory.spec 0).clientResult s prog = (G.n, G.n, comps.length) ∧
    t.frontier = s.frontier ∧
    (∀ v : Fin G.n, t.mem (compOfB + v.val) = indexComponents comps v) ∧
    (∀ c, c < comps.length → t.mem (compOffB + c) = compPrefixLen comps c) ∧
    FinAt comps.flatten compVertsB t.mem ∧
    (∀ a, a < base ∨ revOffB ≤ a → t.mem a = s.mem a) := by
  have hm_eq : G.m = csrOffset G.adj G.n := rfl
  set revOffB := kRevOffB base G.n
  set revEdgeB := kRevEdgeB base G.n
  set visB := kVisB base G.n
  set compVertsB := kCompVertsB base G.n
  set stkB := kStkB base G.n
  set ordB := kOrdB base G.n
  set compOfB := kCompOfB base G.n
  set compOffB := kCompOffB base G.n
  set env := (((revOffB, revEdgeB), (visB, compVertsB, stkB)),
    ((ordB, compOfB, compOffB), (G.n, G.m)))
  set revAdj := transposeAdj G.adj (List.finRange G.n)
  set ord := topologicalSort G.adj (List.finRange G.n)
  have hord_len : ord.length = G.n := length_topologicalSort_finRange G.adj
  have hrev_m : csrOffset revAdj G.n ≤ G.m := by
    dsimp only [revAdj]
    rw [← adjFromPairs_revPairs G, csrOffset_adjFromPairs_full, length_revPairs]
    exact le_of_eq hm_eq.symm
  have hlay : DFSLayout revOffB revEdgeB visB compVertsB stkB G.n G.m := by
    refine ⟨Or.inr ?_, Or.inr ?_, ?_, ?_⟩ <;>
      simp only [revOffB, revEdgeB, visB, compVertsB, stkB, kRevOffB_eq, kRevEdgeB_eq, kVisB_eq,
        kCompVertsB_eq, kStkB_eq] <;> omega
  have hfit_ro : Fits w (revOffB + G.n + 1) := hfit.of_le (by
    simp only [revOffB, kRevOffB_eq, kosarajuSpace_eq]; omega)
  have hfit_re : Fits w (revEdgeB + G.m) := hfit.of_le (by
    simp only [revEdgeB, kRevEdgeB_eq, kosarajuSpace_eq]; omega)
  have hfit_s : Fits w (stkB + 3 * G.n + G.m + 4) := hfit.of_le (by
    simp only [stkB, kStkB_eq, kosarajuSpace_eq]; omega)
  have hcond := isSCCCondensation_kosarajuComps G
  have hgo : ∀ (rem k : ℕ) (vis : Finset (Fin G.n)) (pref : List (List (Fin G.n)))
      (t : Memory.State),
      k + rem = G.n → t.frontier = s.frontier →
      (∀ u ∈ pref.flatten, u ∈ vis) → (∀ u ∈ vis, u ∈ pref.flatten) →
      pref.flatten.Nodup → (∀ c ∈ pref, c ≠ []) →
      pref ++ (peelSCCs revAdj G.n vis (ord.drop k)).map List.reverse = kosarajuComps G →
      CSRAt revAdj revOffB revEdgeB t.mem →
      VisAt vis visB t.mem →
      FinAt ord ordB t.mem →
      FinAt pref.flatten compVertsB t.mem →
      (∀ c, c < pref.length → t.mem (compOffB + c) = compPrefixLen pref c) →
      (∀ c (hc : c < pref.length) (v : Fin G.n), v ∈ pref[c] → t.mem (compOfB + v.val) = c) →
      (∀ a, a < base ∨ revOffB ≤ a → t.mem a = s.mem a) →
      let tailComps := (peelSCCs revAdj G.n vis (ord.drop k)).map List.reverse
      let prog := iterate kPeelStep env rem (k, pref.flatten.length, pref.length)
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe kPeelStep kPeelSafe w env rem (k, pref.flatten.length, pref.length) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 18 * rem + 14 * tailComps.flatten.length +
        12 * outDegreeSum revAdj tailComps.flatten ∧
      (Memory.spec 0).clientResult t prog =
        (G.n, (kosarajuComps G).flatten.length, (kosarajuComps G).length) ∧
      tEnd.frontier = s.frontier ∧
      (∀ v : Fin G.n, tEnd.mem (compOfB + v.val) = indexComponents (kosarajuComps G) v) ∧
      (∀ c, c < (kosarajuComps G).length →
        tEnd.mem (compOffB + c) = compPrefixLen (kosarajuComps G) c) ∧
      FinAt (kosarajuComps G).flatten compVertsB tEnd.mem ∧
      (∀ a, a < base ∨ revOffB ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro k vis pref t hsum hfr_t _ _ _ _ hcat _ _ _ hcv hoff hco hout
      have hkn : k = G.n := by omega
      subst hkn
      have hdrop : ord.drop G.n = [] := List.drop_of_length_le (by omega)
      rw [hdrop, peelSCCs, List.map_nil, List.append_nil] at hcat
      rw [← hcat]
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure]; omega,
        by unfold iterate; rw [clientResult_pure],
        by unfold iterate; rw [clientState_pure, hfr_t],
        fun v => by
          unfold iterate; rw [clientState_pure]
          have hidx : indexComponents pref v < pref.length := by
            rw [hcat]; exact hcond.indexComponents_lt v
          have hmem : v ∈ pref[indexComponents pref v]'hidx := by
            have hm := hcond.mem_getElem_indexComponents v
            simpa [hcat] using hm
          exact hco (indexComponents pref v) hidx v hmem,
        fun c hc => by unfold iterate; rw [clientState_pure]; exact hoff c hc,
        by unfold iterate; rw [clientState_pure]; exact hcv,
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro k vis pref t hsum hfr_t hvis1 hvis2 hnd_p hne_p hcat hcsr_t hvis_t hord_t hcv_t
        hoff_t hco_t hout_t
      have hk_lt : k < G.n := by omega
      set rF : Fin G.n := ord[k]'(by omega)
      have hdrop : ord.drop k = rF :: ord.drop (k + 1) := List.drop_eq_getElem_cons (by omega)
      set sNew := visit revAdj G.n rF ⟨vis, []⟩
      have hvis_card : vis.card = pref.flatten.length := by
        have hset : vis = pref.flatten.toFinset := by
          ext x; rw [List.mem_toFinset]; exact ⟨hvis2 x, hvis1 x⟩
        rw [hset, List.toFinset_card_of_nodup hnd_p]
      have hcard_le : vis.card ≤ G.n := by simpa using Finset.card_le_univ vis
      have hlen_le_flat : pref.length ≤ pref.flatten.length := by
        have hgo_l : ∀ l : List (List (Fin G.n)),
            (∀ c ∈ l, c ≠ []) → l.length ≤ l.flatten.length := by
          intro l; induction l with
          | nil => intro _; simp
          | cons a r ihl =>
            intro ha
            have ha1 : 1 ≤ a.length := List.length_pos_of_ne_nil (ha a List.mem_cons_self)
            have hr1 := ihl (fun c hc => ha c (List.mem_cons_of_mem _ hc))
            rw [List.length_cons, List.flatten_cons, List.length_append]; omega
        exact hgo_l pref hne_p
      have hnd_s := (visit_nil_struct revAdj G.n rF vis).1
      have hdisj_s := (visit_nil_struct revAdj G.n rF vis).2.1
      have htot_s : pref.flatten.length + sNew.finished.length ≤ G.n := by
        have hsub : sNew.finished.toFinset ⊆ Finset.univ \ vis := fun x hx =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hdisj_s x (List.mem_toFinset.mp hx)⟩
        have hc1 := Finset.card_le_card hsub
        dsimp only [sNew] at hc1 ⊢
        rw [List.toFinset_card_of_nodup hnd_s, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin] at hc1
        omega
      have hr_mem : t.mem (ordB + k) = rF.val := hord_t k (by omega)
      have hstep_safe : kPeelSafe w (env, (k, pref.flatten.length, pref.length)) t := by
        refine ⟨hlay, ?_, ?_, ?_, ?_, hk_lt, by rw [hr_mem]; exact rF.isLt, hlen_le_flat, hfit1,
          hfit_ro, hfit_re, hfit_s, ?_, ?_, ?_, revAdj, vis, hrev_m, by omega, hcsr_t, hvis_t⟩ <;>
          simp only [stkB, ordB, compOfB, compOffB, revOffB, revEdgeB, kStkB_eq, kOrdB_eq,
            kCompOfB_eq,
            kCompOffB_eq, kRevOffB_eq, kRevEdgeB_eq, kosarajuSpace_eq] at hfr ⊢ <;> omega
      have hvs := dfsVisitProg_spec revAdj revOffB revEdgeB visB compVertsB stkB
        hlay hrev_m hfit_ro hfit_re hfit_s hfit1 rF pref.flatten.length vis (by omega)
        (by simp only [revOffB, kRevOffB_eq, kosarajuSpace_eq] at hfr ⊢; omega)
        (by simp only [revEdgeB, kRevEdgeB_eq, kosarajuSpace_eq] at hfr ⊢; omega)
        (by simp only [stkB, kStkB_eq, kosarajuSpace_eq] at hfr ⊢; omega)
        hcsr_t hvis_t
      set t1 := (Memory.spec 0).clientState t
        (dfsVisitProg (((revOffB, revEdgeB), (visB, compVertsB, stkB)),
          ((G.n, G.m), (rF.val, pref.flatten.length))))
      have hord1 : FinAt ord ordB t1.mem := fun q hq => by
        rw [hvs.2.2.2.2.2.2.2 (ordB + q) (by
          dsimp only [sNew] at htot_s
          simp only [visB, compVertsB, stkB, ordB, kVisB_eq, kCompVertsB_eq, kStkB_eq,
            kOrdB_eq]; omega)]
        exact hord_t q hq
      have hout1 : ∀ a, a < base ∨ revOffB ≤ a → t1.mem a = s.mem a := fun a ha =>
        (hvs.2.2.2.2.2.2.2 a (by
          dsimp only [sNew] at htot_s
          simp only [visB, compVertsB, stkB, revOffB, kVisB_eq, kCompVertsB_eq, kStkB_eq,
            kRevOffB_eq] at ha ⊢
          rcases ha with h | h <;> omega)).trans (hout_t a ha)
      by_cases hemp : sNew.finished.isEmpty
      · have hnil : sNew.finished = [] := List.isEmpty_iff.mp hemp
        have hnot_lt : ¬(pref.flatten.length < pref.flatten.length + sNew.finished.length) := by
          simp [hnil]
        have hstep_res : (Memory.spec 0).clientResult t
            (kPeelStep (env, (k, pref.flatten.length, pref.length))) =
            (k + 1, pref.flatten.length, pref.length) := by
          unfold kPeelStep
          rw [clientResult_bind_read, hr_mem, clientResult_bind, hvs.2.2.1, ite_eq_right hnot_lt,
            clientResult_pure]
        have hstep_st : (Memory.spec 0).clientState t
            (kPeelStep (env, (k, pref.flatten.length, pref.length))) = t1 := by
          unfold kPeelStep
          rw [clientState_bind_read, hr_mem, clientState_bind, hvs.2.2.1, ite_eq_right hnot_lt,
            clientState_pure]
        have hstep_vh : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t
              (kPeelStep (env, (k, pref.flatten.length, pref.length)))) := by
          unfold kPeelStep
          refine validHistory_read_bind (by
            simp only [ordB, kOrdB_eq, kosarajuSpace_eq] at hfr ⊢; omega) ?_
          rw [hr_mem]
          refine validHistory_bind_step hvs.1 ?_
          rw [hvs.2.2.1, ite_eq_right hnot_lt]; exact validHistory_pure _ _ _
        have hstep_mc :
            memoryCost (kPeelStep (env, (k, pref.flatten.length, pref.length))) t ≤ 17 := by
          unfold kPeelStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hr_mem,
            memoryCost_bind', hvs.2.2.1, ite_eq_right hnot_lt, memoryCost_pure]
          have h1 : memoryCost (dfsVisitProg (((revOffB, revEdgeB), (visB, compVertsB, stkB)),
              ((G.n, G.m), (rF.val, pref.flatten.length)))) t ≤
              12 * sNew.finished.length + 12 * outDegreeSum revAdj sNew.finished + 16 := hvs.2.1
          rw [hnil] at h1
          simp only [List.length_nil, outDegreeSum, List.map_nil, List.sum_nil, Nat.mul_zero,
            Nat.add_zero] at h1
          omega
        have hvis_eq : sNew.visited = vis := by
          ext x
          rw [(visit_nil_struct revAdj G.n rF vis).2.2 x, hnil]; simp
        have hpeel_eq : peelSCCs revAdj G.n vis (ord.drop k) =
            peelSCCs revAdj G.n sNew.visited (ord.drop (k + 1)) := by
          rw [hdrop, peelSCCs]; simp [sNew, hemp]
        have hcv1 : FinAt pref.flatten compVertsB t1.mem := fun q hq => by
          rw [hvs.2.2.2.2.2.2.2 (compVertsB + q) (by
            dsimp only [sNew] at htot_s
            simp only [visB, compVertsB, stkB, kVisB_eq, kCompVertsB_eq, kStkB_eq]; omega)]
          exact hcv_t q hq
        have hoff1 : ∀ c, c < pref.length → t1.mem (compOffB + c) = compPrefixLen pref c :=
          fun c hc => by
            rw [hvs.2.2.2.2.2.2.2 (compOffB + c) (by
              dsimp only [sNew] at htot_s
              simp only [visB, compVertsB, stkB, compOffB, kVisB_eq, kCompVertsB_eq, kStkB_eq,
                kCompOffB_eq]
              omega)]
            exact hoff_t c hc
        have hco1 : ∀ c (hc : c < pref.length) (v : Fin G.n), v ∈ pref[c] →
            t1.mem (compOfB + v.val) = c := fun c hc v hv => by
          rw [hvs.2.2.2.2.2.2.2 (compOfB + v.val) (by
            dsimp only [sNew] at htot_s
            simp only [visB, compVertsB, stkB, compOfB, kVisB_eq, kCompVertsB_eq, kStkB_eq,
              kCompOfB_eq]
            omega)]
          exact hco_t c hc v hv
        have hih := ih (k + 1) sNew.visited pref t1 (by omega) (hvs.2.2.2.1.trans hfr_t)
          (by rwa [hvis_eq]) (by rwa [hvis_eq]) hnd_p hne_p (by rwa [← hpeel_eq])
          hvs.2.2.2.2.1 hvs.2.2.2.2.2.1 hord1 hcv1 hoff1 hco1 hout1
        refine ⟨⟨hstep_safe, by rw [hstep_res, hstep_st]; exact hih.1⟩,
          validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hih.2.1),
          ?_,
          by unfold iterate; rw [clientResult_bind, hstep_res, hstep_st]; exact hih.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]
             exact hih.2.2.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]
             exact hih.2.2.2.2.2.2.2.2⟩
        unfold iterate; rw [memoryCost_bind', hstep_res, hstep_st]
        have h2 := hih.2.2.1; rw [hpeel_eq]; omega
      · have hne_s : sNew.finished ≠ [] := fun h => hemp (List.isEmpty_iff.mpr h)
        have hpos_s : 0 < sNew.finished.length := List.length_pos_of_ne_nil hne_s
        have hlt_fc : pref.flatten.length < pref.flatten.length + sNew.finished.length := by omega
        set newC := sNew.finished.reverse
        have hlen_new : newC.length = sNew.finished.length := List.length_reverse
        have htot_le : pref.flatten.length + newC.length ≤ G.n := by omega
        set t2 : Memory.State := ⟨Function.update t1.mem (compOffB + pref.length)
          pref.flatten.length, t1.frontier⟩
        have hcv_new : FinAt newC (compVertsB + pref.flatten.length) t2.mem := fun q hq => by
          dsimp only [t2]
          rw [Function.update_of_ne (by
            simp only [compVertsB, compOffB, kCompVertsB_eq, kCompOffB_eq]; omega)]
          exact hvs.2.2.2.2.2.2.1 q hq
        have hlab := labelComp_spec (w := w) (n := G.n) (compVertsB := compVertsB)
          (compOfB := compOfB) (cId := pref.length) (fc := pref.flatten.length) (l := newC)
          (by simp only [compVertsB, compOfB, kCompVertsB_eq, kCompOfB_eq]; omega) htot_le
          (by omega)
          (hfit.of_le (by simp only [compOfB, kCompOfB_eq, kosarajuSpace_eq]; omega))
          (by rw [hvs.2.2.2.1, hfr_t]
              simp only [compOfB, kCompOfB_eq, kosarajuSpace_eq] at hfr ⊢; omega)
          hcv_new
        set bwLab := boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) labelCompStep
          ((compVertsB, compOfB), pref.length) (pref.flatten.length + sNew.finished.length -
            pref.flatten.length) (pref.flatten.length, pref.flatten.length + sNew.finished.length)
        have hbw_eq : bwLab = boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) labelCompStep
            ((compVertsB, compOfB), pref.length) newC.length
            (pref.flatten.length, pref.flatten.length + newC.length) := by
          dsimp only [bwLab]; rw [Nat.add_sub_cancel_left, hlen_new]
        set t3 := (Memory.spec 0).clientState t2 bwLab
        have ht3_eq : t3 = (Memory.spec 0).clientState t2
            (boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) labelCompStep
              ((compVertsB, compOfB), pref.length) newC.length
              (pref.flatten.length, pref.flatten.length + newC.length)) := by
          dsimp only [t3]; rw [hbw_eq]
        have hstep_res : (Memory.spec 0).clientResult t
            (kPeelStep (env, (k, pref.flatten.length, pref.length))) =
            (k + 1, (pref ++ [newC]).flatten.length, (pref ++ [newC]).length) := by
          unfold kPeelStep
          rw [clientResult_bind_read, hr_mem, clientResult_bind, hvs.2.2.1, ite_eq_left hlt_fc,
            clientResult_bind_write, clientResult_bind, clientResult_pure]
          simp only [List.flatten_append, List.flatten_singleton, List.length_append,
            List.length_singleton, hlen_new]
          rfl
        have hstep_st : (Memory.spec 0).clientState t
            (kPeelStep (env, (k, pref.flatten.length, pref.length))) = t3 := by
          unfold kPeelStep
          rw [clientState_bind_read, hr_mem, clientState_bind, hvs.2.2.1, ite_eq_left hlt_fc,
            clientState_bind_write, clientState_bind, clientState_pure]
        have hstep_vh : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t
              (kPeelStep (env, (k, pref.flatten.length, pref.length)))) := by
          unfold kPeelStep
          refine validHistory_read_bind (by
            simp only [ordB, kOrdB_eq, kosarajuSpace_eq] at hfr ⊢; omega) ?_
          rw [hr_mem]
          refine validHistory_bind_step hvs.1 ?_
          rw [hvs.2.2.1, ite_eq_left hlt_fc]
          refine validHistory_write_bind (by
            rw [hvs.2.2.2.1, hfr_t]
            simp only [compOffB, kCompOffB_eq, kosarajuSpace_eq] at hfr ⊢; omega)
            (hfit.of_le (by simp only [kosarajuSpace_eq]; omega)) ?_
          have hlab1 : (Memory.spec w).ValidHistory t2
              ((Memory.spec w).clientHistory t2 bwLab) := by
            rw [hbw_eq]; exact hlab.1
          exact validHistory_bind_step hlab1 (validHistory_pure _ _ _)
        have hstep_mc : memoryCost (kPeelStep (env, (k, pref.flatten.length, pref.length))) t ≤
            18 + 14 * newC.length + 12 * outDegreeSum revAdj newC := by
          unfold kPeelStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hr_mem,
            memoryCost_bind', hvs.2.2.1, ite_eq_left hlt_fc, memoryCost_bind', memoryCost_write,
            clientState_write, memoryCost_bind', memoryCost_pure]
          change 1 + (memoryCost (dfsVisitProg (((revOffB, revEdgeB), (visB, compVertsB, stkB)),
              ((G.n, G.m), (rF.val, pref.flatten.length)))) t +
            (1 + (memoryCost bwLab t2 + 0))) ≤ _
          have h1 : memoryCost (dfsVisitProg (((revOffB, revEdgeB), (visB, compVertsB, stkB)),
              ((G.n, G.m), (rF.val, pref.flatten.length)))) t ≤
              12 * sNew.finished.length + 12 * outDegreeSum revAdj sNew.finished + 16 := hvs.2.1
          have h2 : memoryCost bwLab t2 ≤ 2 * newC.length := by rw [hbw_eq]; exact hlab.2.1
          have hout_rev : outDegreeSum revAdj newC = outDegreeSum revAdj sNew.finished := by
            simp [newC, outDegreeSum, List.map_reverse]
          omega
        have hpeel_eq : (peelSCCs revAdj G.n vis (ord.drop k)).map List.reverse =
            newC :: (peelSCCs revAdj G.n sNew.visited (ord.drop (k + 1))).map List.reverse := by
          rw [hdrop, peelSCCs]; simp [sNew, hemp, newC]
        have hcat' : (pref ++ [newC]) ++
            (peelSCCs revAdj G.n sNew.visited (ord.drop (k + 1))).map List.reverse =
            kosarajuComps G := by
          rw [List.append_assoc, List.singleton_append, ← hpeel_eq]; exact hcat
        have hnd_p' : (pref ++ [newC]).flatten.Nodup := by
          rw [List.flatten_append, List.flatten_singleton, List.nodup_append]
          refine ⟨hnd_p, List.nodup_reverse.mpr hnd_s, fun x hx y hy hxy => ?_⟩
          subst hxy; exact hdisj_s x (List.mem_reverse.mp hy) (hvis1 x hx)
        have hcv3 : FinAt (pref ++ [newC]).flatten compVertsB t3.mem := by
          rw [List.flatten_append, List.flatten_singleton]
          refine finAt_append ?_ (fun q hq => by
            rw [ht3_eq, hlab.2.2.2.2 (compVertsB + pref.flatten.length + q)
              (Or.inl (by simp only [compVertsB, compOfB, kCompVertsB_eq, kCompOfB_eq]; omega))]
            exact hcv_new q hq)
          intro q hq
          rw [ht3_eq, hlab.2.2.2.2 (compVertsB + q)
            (Or.inl (by simp only [compVertsB, compOfB, kCompVertsB_eq, kCompOfB_eq]; omega))]
          have hkeep2 : t2.mem (compVertsB + q) = t1.mem (compVertsB + q) :=
            Function.update_of_ne (by
              simp only [compVertsB, compOffB, kCompVertsB_eq, kCompOffB_eq]; omega) _ _
          have hkeep3 := hvs.2.2.2.2.2.2.2 (compVertsB + q) (by
            dsimp only [sNew] at htot_s
            simp only [visB, compVertsB, stkB, kVisB_eq, kCompVertsB_eq, kStkB_eq]; omega)
          rw [hkeep2, hkeep3]; exact hcv_t q hq
        have hcsr3 : CSRAt revAdj revOffB revEdgeB t3.mem := csrAt_of_eqOn hvs.2.2.2.2.1 hrev_m
          (fun a ha1 _ => by
            rw [ht3_eq, hlab.2.2.2.2 a (Or.inr (by
              simp only [compOfB, revOffB, kCompOfB_eq, kRevOffB_eq] at ha1 ⊢; omega))]
            exact Function.update_of_ne (by
              simp only [compOffB, revOffB, kCompOffB_eq, kRevOffB_eq] at ha1 ⊢; omega) _ _)
          (fun a ha1 _ => by
            rw [ht3_eq, hlab.2.2.2.2 a (Or.inr (by
              simp only [compOfB, revEdgeB, kCompOfB_eq, kRevEdgeB_eq] at ha1 ⊢; omega))]
            exact Function.update_of_ne (by
              simp only [compOffB, revEdgeB, kCompOffB_eq, kRevEdgeB_eq] at ha1 ⊢; omega) _ _)
        have hvis3 : VisAt sNew.visited visB t3.mem := fun v => by
          rw [ht3_eq, hlab.2.2.2.2 (visB + v.val)
            (Or.inl (by simp only [visB, compOfB, kVisB_eq, kCompOfB_eq]; have := v.isLt; omega))]
          have h2 : t2.mem (visB + v.val) = t1.mem (visB + v.val) :=
            Function.update_of_ne (by
              simp only [visB, compOffB, kVisB_eq, kCompOffB_eq]; have := v.isLt; omega) _ _
          rw [h2]; exact hvs.2.2.2.2.2.1 v
        have hord3 : FinAt ord ordB t3.mem := fun q hq => by
          rw [ht3_eq, hlab.2.2.2.2 (ordB + q)
            (Or.inl (by simp only [ordB, compOfB, kOrdB_eq, kCompOfB_eq]; omega))]
          have h2 : t2.mem (ordB + q) = t1.mem (ordB + q) :=
            Function.update_of_ne (by
              simp only [ordB, compOffB, kOrdB_eq, kCompOffB_eq]; omega) _ _
          rw [h2]; exact hord1 q hq
        have hoff3 : ∀ c, c < (pref ++ [newC]).length →
            t3.mem (compOffB + c) = compPrefixLen (pref ++ [newC]) c := by
          intro c hc
          rw [List.length_append, List.length_singleton] at hc
          rw [ht3_eq, hlab.2.2.2.2 (compOffB + c)
            (Or.inr (by simp only [compOfB, compOffB, kCompOfB_eq, kCompOffB_eq]; omega))]
          dsimp only [t2]
          by_cases hcl : c < pref.length
          · rw [Function.update_of_ne (by omega)]
            have h2 := hvs.2.2.2.2.2.2.2 (compOffB + c) (by
              dsimp only [sNew] at htot_s
              simp only [visB, compVertsB, stkB, compOffB, kVisB_eq, kCompVertsB_eq, kStkB_eq,
                kCompOffB_eq]
              omega)
            rw [h2, hoff_t c hcl]
            simp [compPrefixLen_eq, List.take_append_of_le_length (le_of_lt hcl)]
          · have hceq : c = pref.length := by omega
            subst hceq; rw [Function.update_self]
            simp [compPrefixLen_eq, List.take_append_of_le_length le_rfl, List.length_flatten]
        have hco3 : ∀ c (hc : c < (pref ++ [newC]).length) (v : Fin G.n),
            v ∈ (pref ++ [newC])[c] → t3.mem (compOfB + v.val) = c := by
          intro c hc v hv
          rw [ht3_eq, hlab.2.2.2.1 v]
          rw [List.length_append, List.length_singleton] at hc
          by_cases hcl : c < pref.length
          · rw [List.getElem_append_left hcl] at hv
            have hnot_new : v ∉ newC := fun hm =>
              hdisj_s v (List.mem_reverse.mp hm)
                (hvis1 v (List.mem_flatten.mpr ⟨pref[c], List.getElem_mem hcl, hv⟩))
            rw [ite_eq_right hnot_new]
            have h2 : t2.mem (compOfB + v.val) = t1.mem (compOfB + v.val) :=
              Function.update_of_ne (by
                simp only [compOfB, compOffB, kCompOfB_eq, kCompOffB_eq]; have := v.isLt; omega) _ _
            have h3 := hvs.2.2.2.2.2.2.2 (compOfB + v.val) (by
              dsimp only [sNew] at htot_s
              simp only [visB, compVertsB, stkB, compOfB, kVisB_eq, kCompVertsB_eq, kStkB_eq,
              kCompOfB_eq]
              omega)
            rw [h2, h3]; exact hco_t c hcl v hv
          · have hceq : c = pref.length := by omega
            subst hceq
            have hv_new : v ∈ newC := by simpa using hv
            rw [ite_eq_left hv_new]
        have hout3 : ∀ a, a < base ∨ revOffB ≤ a → t3.mem a = s.mem a := fun a ha => by
          rw [ht3_eq, hlab.2.2.2.2 a (by
            simp only [compOfB, revOffB, kCompOfB_eq, kRevOffB_eq] at ha ⊢
            rcases ha with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
          have h2 : t2.mem a = t1.mem a := Function.update_of_ne (by
            simp only [compOffB, revOffB, kCompOffB_eq, kRevOffB_eq] at ha ⊢
            rcases ha with h | h <;> omega) _ _
          rw [h2]; exact hout1 a ha
        have hih := ih (k + 1) sNew.visited (pref ++ [newC]) t3 (by omega)
          (by rw [ht3_eq]; exact hlab.2.2.1.trans (hvs.2.2.2.1.trans hfr_t))
          (fun u hu => by
            rw [List.flatten_append, List.flatten_singleton, List.mem_append] at hu
            rw [(visit_nil_struct revAdj G.n rF vis).2.2 u]
            exact hu.imp (hvis1 u) List.mem_reverse.mp)
          (fun u hu => by
            rw [List.flatten_append, List.flatten_singleton, List.mem_append]
            rw [(visit_nil_struct revAdj G.n rF vis).2.2 u] at hu
            exact hu.imp (hvis2 u) List.mem_reverse.mpr)
          hnd_p'
          (fun c hc => by
            rcases List.mem_append.mp hc with h | h
            · exact hne_p c h
            · rw [List.mem_singleton.mp h]; exact List.reverse_ne_nil_iff.mpr hne_s)
          hcat' hcsr3 hvis3 hord3 hcv3 hoff3 hco3 hout3
        refine ⟨⟨hstep_safe, by rw [hstep_res, hstep_st]; exact hih.1⟩,
          validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hih.2.1),
          ?_,
          by unfold iterate; rw [clientResult_bind, hstep_res, hstep_st]; exact hih.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]
             exact hih.2.2.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]
             exact hih.2.2.2.2.2.2.2.2⟩
        unfold iterate; rw [memoryCost_bind', hstep_res, hstep_st]
        have h2 := hih.2.2.1
        conv_rhs => rw [hpeel_eq, List.flatten_cons, List.length_append, outDegreeSum_append]
        have hmc1 := hstep_mc
        omega
  have hres := hgo G.n 0 ∅ [] s (Nat.zero_add _) rfl (by simp) (by simp) List.nodup_nil
    (by simp) (by simp [kosarajuComps_eq, sccs, ord, revAdj]) hcsr hvis0 hord
    (fun _ hq => by simp at hq) (fun _ hc => by simp at hc) (fun _ hc => by simp at hc)
    (fun _ _ => rfl)
  have hflat_len : (kosarajuComps G).flatten.length = G.n := by
    simpa [Fintype.card_fin] using hcond.length_flatten_eq_card
  have hout_le : outDegreeSum revAdj (kosarajuComps G).flatten ≤ G.m :=
    le_trans (outDegreeSum_le_csrOffset revAdj hcond.nodup_flatten) hrev_m
  refine ⟨hres.1, hres.2.1, ?_, ?_, hres.2.2.2.2.1, hres.2.2.2.2.2.1, hres.2.2.2.2.2.2.1,
    hres.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2⟩
  · have hmc : memoryCost (iterate kPeelStep env G.n (0, 0, 0)) s ≤
        18 * G.n + 14 * ((peelSCCs revAdj G.n ∅ (ord.drop 0)).map List.reverse).flatten.length +
        12 * outDegreeSum revAdj ((peelSCCs revAdj G.n ∅ (ord.drop 0)).map List.reverse).flatten :=
      hres.2.2.1
    simp only [List.drop_zero] at hmc
    have hpeel0 : (peelSCCs revAdj G.n ∅ ord).map List.reverse = kosarajuComps G := by
      simp [kosarajuComps_eq, sccs, ord, revAdj]
    rw [hpeel0, hflat_len] at hmc
    dsimp only [env] at hmc
    omega
  · simpa [hflat_len] using hres.2.2.2.1

/-- Full functional, framing, and `O(n + m)` cost specification of `kosarajuProg`. -/
theorem kosarajuProg_spec (G : Graph) {w offB edgeB base : ℕ}
    (hdo : offB + G.n + 1 ≤ base) (hde : edgeB + G.m ≤ base)
    (hfit : Fits w (base + kosarajuSpace G.n G.m + G.m + 4))
    {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hfr : base + kosarajuSpace G.n G.m ≤ s.frontier)
    (hcsr : CSRAt G.adj offB edgeB s.mem) :
    let prog := kosarajuProg (((offB, edgeB), (G.n, G.m)), base)
    let t := (Memory.spec 0).clientState s prog
    let comps := kosarajuComps G
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 72 * G.n + 35 * G.m + 2 ∧
    (Memory.spec 0).clientResult s prog = comps.length ∧
    t.frontier = s.frontier ∧
    CSRAt (transposeAdj G.adj (List.finRange G.n))
      (kRevOffB base G.n) (kRevEdgeB base G.n) t.mem ∧
    (∀ v : Fin G.n, t.mem (kCompOfB base G.n + v.val) = indexComponents comps v) ∧
    (∀ c, c ≤ comps.length → t.mem (kCompOffB base G.n + c) = compPrefixLen comps c) ∧
    FinAt comps.flatten (kCompVertsB base G.n) t.mem ∧
    (∀ a, a < base ∨ base + kosarajuSpace G.n G.m ≤ a → t.mem a = s.mem a) := by
  have hm_eq : G.m = csrOffset G.adj G.n := rfl
  have hfit1 : Fits w 1 := hfit.of_le (by simp only [kosarajuSpace_eq]; omega)
  have h_eqs :
      base = kVisB base G.n ∧
      base + G.n = kCompVertsB base G.n ∧
      base + G.n + G.n = kStkB base G.n ∧
      base + G.n + G.n + G.n + G.n + G.n = kOrdB base G.n ∧
      base + G.n + G.n + G.n + G.n + G.n + G.n = kCompOfB base G.n ∧
      base + G.n + G.n + G.n + G.n + G.n + G.n + G.n = kCompOffB base G.n ∧
      base + G.n + G.n + G.n + G.n + G.n + G.n + G.n + G.n + 1 = kRevOffB base G.n ∧
      base + G.n + G.n + G.n + G.n + G.n + G.n + G.n + G.n + 1 + G.n + 1 = kRevEdgeB base G.n ∧
      base + G.n + G.n + G.n + G.n + G.n + G.n + G.n + G.n + 1 + G.n + 1 + G.m =
        kRevPairB base G.n G.m ∧
      base + G.n + G.n + G.n + G.n + G.n + G.n + G.n + G.n + 1 + G.n + 1 + G.m + G.m + G.m =
        kRevCurB base G.n G.m := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [kVisB_eq, kCompVertsB_eq, kStkB_eq, kOrdB_eq, kCompOfB_eq, kCompOffB_eq,
        kRevOffB_eq, kRevEdgeB_eq,
        kRevPairB_eq, kRevCurB_eq] <;> omega
  have hlay1 : DFSLayout offB edgeB (kVisB base G.n) (kCompVertsB base G.n)
      (kStkB base G.n) G.n G.m := by
    refine ⟨Or.inl ?_, Or.inl ?_, ?_, ?_⟩ <;>
      simp only [kVisB_eq, kCompVertsB_eq, kStkB_eq] <;> omega
  set s1 := (Memory.spec 0).clientState s (fillRange ((kVisB base G.n, 0), G.n))
  have hs1 := fillRange_mem (base := kVisB base G.n) (val := 0) (len := G.n) s
  have hv1 : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (fillRange ((kVisB base G.n, 0), G.n))) :=
    validHistory_fillRange (by simp [kVisB_eq, kosarajuSpace_eq] at hfr ⊢; omega) (fits_zero w)
  have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf hv1
  have hcsr1 : CSRAt G.adj offB edgeB s1.mem := csrAt_of_eqOn hcsr (le_of_eq hm_eq.symm)
    (fun a _ ha2 => hs1.2.2 a (Or.inl (by simp [kVisB_eq]; omega)))
    (fun a _ ha2 => hs1.2.2 a (Or.inl (by simp [kVisB_eq]; omega)))
  have h2 := kDfs1_spec G (w := w) hlay1 hfit1
    (hfit.of_le (by simp [kosarajuSpace_eq]; omega))
    (hfit.of_le (by simp [kosarajuSpace_eq]; omega))
    (hfit.of_le (by simp [kStkB_eq, kosarajuSpace_eq]; omega))
    (by rw [hs1.1]; simp [kosarajuSpace_eq] at hfr ⊢; omega)
    (by rw [hs1.1]; simp [kosarajuSpace_eq] at hfr ⊢; omega)
    (by rw [hs1.1]; simp [kStkB_eq, kosarajuSpace_eq] at hfr ⊢; omega)
    hcsr1 (visAt_iff.mpr fun v => by simpa using hs1.2.1 v.val v.isLt)
  set s2 := (Memory.spec 0).clientState s1
    (iterate kDfs1Step (((offB, edgeB), (kVisB base G.n, kCompVertsB base G.n, kStkB base G.n)),
      (G.n, G.m)) G.n (0, 0))
  have hwf2 : Memory.WellFormed w s2 := wellFormed_clientState hwf1 h2.2.1
  have h3 := revCopy_spec (w := w) (n := G.n) (srcB := kCompVertsB base G.n)
    (dstB := kOrdB base G.n) (l := topologicalSort G.adj (List.finRange G.n))
    (length_topologicalSort_finRange G.adj)
    (Or.inl (by simp [kCompVertsB_eq, kOrdB_eq]; omega)) hfit1
    (hfit.of_le (by simp [kCompVertsB_eq, kosarajuSpace_eq]; omega))
    (hfit.of_le (by simp [kOrdB_eq, kosarajuSpace_eq]; omega))
    (by rw [h2.2.2.2.2.1, hs1.1]; simp [kCompVertsB_eq, kosarajuSpace_eq] at hfr ⊢; omega)
    (by rw [h2.2.2.2.2.1, hs1.1]; simp [kOrdB_eq, kosarajuSpace_eq] at hfr ⊢; omega)
    h2.2.2.2.2.2.1
  set s3 := (Memory.spec 0).clientState s2
    (iterate revCopyStep ((kCompVertsB base G.n, kOrdB base G.n), G.n) G.n 0)
  have hwf3 : Memory.WellFormed w s3 := wellFormed_clientState hwf2 h3.2.1
  have hcsr3 : CSRAt G.adj offB edgeB s3.mem := csrAt_of_eqOn hcsr1 (le_of_eq hm_eq.symm)
    (fun a _ ha2 => (h3.2.2.2.2.2 a (Or.inl (by simp [kOrdB_eq]; omega))).trans
      (h2.2.2.2.2.2.2 a (Or.inl (by simp [kVisB_eq]; omega))))
    (fun a _ ha2 => (h3.2.2.2.2.2 a (Or.inl (by simp [kOrdB_eq]; omega))).trans
      (h2.2.2.2.2.2.2 a (Or.inl (by simp [kVisB_eq]; omega))))
  have h4 := emitRevRows_spec G (w := w) (offB := offB) (edgeB := edgeB)
    (revPairB := kRevPairB base G.n G.m)
    (by simp [kRevPairB_eq]; omega) (by simp [kRevPairB_eq]; omega) hfit1
    (hfit.of_le (by simp [kosarajuSpace_eq]; omega))
    (hfit.of_le (by simp [kosarajuSpace_eq]; omega))
    (hfit.of_le (by simp [kRevPairB_eq, kosarajuSpace_eq]; omega))
    (by rw [h3.2.2.2.1, h2.2.2.2.2.1, hs1.1]; simp [kRevPairB_eq, kosarajuSpace_eq] at hfr ⊢; omega)
    hcsr3
  set s4 := (Memory.spec 0).clientState s3
    (iterate emitRevRowStep ((offB, edgeB), (kRevPairB base G.n G.m, G.m)) G.n 0)
  have hwf4 : Memory.WellFormed w s4 := wellFormed_clientState hwf3 h4.2.1
  have hlay_csr : BuildCSRLayout (kRevPairB base G.n G.m) (kRevCurB base G.n G.m)
      (kRevOffB base G.n) (kRevEdgeB base G.n) G.n (revPairs G).length := by
    rw [length_revPairs, ← hm_eq]
    refine ⟨Or.inl ?_, Or.inr ?_, Or.inr ?_, Or.inr ?_, Or.inr ?_, Or.inl ?_⟩ <;>
      simp only [kRevPairB_eq, kRevCurB_eq, kRevOffB_eq, kRevEdgeB_eq] <;> omega
  have h5_spec := buildCSRFromPairs_spec (revPairs G) hlay_csr h4.2.2.2.2.1
  have h5_vh := validHistory_buildCSRFromPairs (w := w) (revPairs G) hwf4 hlay_csr h4.2.2.2.2.1
    (by rw [h4.2.2.2.1, h3.2.2.2.1, h2.2.2.2.2.1, hs1.1, length_revPairs, ← hm_eq]
        simp [kRevPairB_eq, kosarajuSpace_eq] at hfr ⊢; omega)
    (by rw [h4.2.2.2.1, h3.2.2.2.1, h2.2.2.2.2.1, hs1.1]
        simp [kRevCurB_eq, kosarajuSpace_eq] at hfr ⊢; omega)
    (by rw [h4.2.2.2.1, h3.2.2.2.1, h2.2.2.2.2.1, hs1.1]
        simp [kRevOffB_eq, kosarajuSpace_eq] at hfr ⊢; omega)
    (by rw [h4.2.2.2.1, h3.2.2.2.1, h2.2.2.2.2.1, hs1.1, length_revPairs, ← hm_eq]
        simp [kRevEdgeB_eq, kosarajuSpace_eq] at hfr ⊢; omega)
    (hfit.of_le (by simp [kosarajuSpace_eq]; omega))
    (hfit.of_le (by rw [length_revPairs, ← hm_eq]; simp [kosarajuSpace_eq]; omega))
  set s5 := (Memory.spec 0).clientState s4
    (buildCSRFromPairs (((kRevPairB base G.n G.m, kRevCurB base G.n G.m),
      (kRevOffB base G.n, kRevEdgeB base G.n)), (G.n, G.m)))
  have hs5_eq : s5 = (Memory.spec 0).clientState s4
      (buildCSRFromPairs (((kRevPairB base G.n G.m, kRevCurB base G.n G.m),
        (kRevOffB base G.n, kRevEdgeB base G.n)), (G.n, (revPairs G).length))) := by
    rw [length_revPairs, ← hm_eq]
  set s6 := (Memory.spec 0).clientState s5 (fillRange ((kVisB base G.n, 0), G.n))
  have hs6 := fillRange_mem (base := kVisB base G.n) (val := 0) (len := G.n) s5
  have hv6 : (Memory.spec w).ValidHistory s5
      ((Memory.spec w).clientHistory s5 (fillRange ((kVisB base G.n, 0), G.n))) :=
    validHistory_fillRange (by
      rw [hs5_eq, h5_spec.1, h4.2.2.2.1, h3.2.2.2.1, h2.2.2.2.2.1, hs1.1]
      simp [kVisB_eq, kosarajuSpace_eq] at hfr ⊢; omega) (fits_zero w)
  have hrev_csr6 : CSRAt (transposeAdj G.adj (List.finRange G.n))
      (kRevOffB base G.n) (kRevEdgeB base G.n) s6.mem := by
    have hrev_csr5 : CSRAt (transposeAdj G.adj (List.finRange G.n))
        (kRevOffB base G.n) (kRevEdgeB base G.n) s5.mem := by
      rw [← adjFromPairs_revPairs G, hs5_eq]; exact h5_spec.2.1
    have hm_rev : csrOffset (transposeAdj G.adj (List.finRange G.n)) G.n ≤ G.m := by
      rw [← adjFromPairs_revPairs G, csrOffset_adjFromPairs_full, length_revPairs]
      exact le_of_eq hm_eq.symm
    exact csrAt_of_eqOn hrev_csr5 hm_rev
      (fun a ha1 _ => hs6.2.2 a (Or.inr (by simp [kVisB_eq, kRevOffB_eq] at ha1 ⊢; omega)))
      (fun a ha1 _ => hs6.2.2 a (Or.inr (by simp [kVisB_eq, kRevEdgeB_eq] at ha1 ⊢; omega)))
  have hord6 : FinAt (topologicalSort G.adj (List.finRange G.n)) (kOrdB base G.n) s6.mem :=
    fun q hq => by
      have hlen_ord := length_topologicalSort_finRange G.adj
      have k1 := hs6.2.2 (kOrdB base G.n + q) (Or.inr (by simp [kVisB_eq, kOrdB_eq]; omega))
      have k2 : s5.mem (kOrdB base G.n + q) = s4.mem (kOrdB base G.n + q) := by
        rw [hs5_eq]
        exact h5_spec.2.2 _
          (Or.inl (by simp [kOrdB_eq, kRevCurB_eq]; omega))
          (Or.inl (by simp [kOrdB_eq, kRevOffB_eq]; omega))
          (Or.inl (by simp [kOrdB_eq, kRevEdgeB_eq]; omega))
      have k3 := h4.2.2.2.2.2 (kOrdB base G.n + q)
        (Or.inl (by simp [kOrdB_eq, kRevPairB_eq]; omega))
      rw [k1, k2, k3]; exact h3.2.2.2.2.1 q hq
  have h7 := kPeel_spec G (w := w) (base := base) hfit1 hfit
    (by rw [hs6.1, hs5_eq, h5_spec.1, h4.2.2.2.1, h3.2.2.2.1, h2.2.2.2.2.1, hs1.1]; exact hfr)
    hrev_csr6 hord6 (visAt_iff.mpr fun v => by simpa using hs6.2.1 v.val v.isLt)
  set s7 := (Memory.spec 0).clientState s6 (iterate kPeelStep
    (((kRevOffB base G.n, kRevEdgeB base G.n),
      (kVisB base G.n, kCompVertsB base G.n, kStkB base G.n)),
      ((kOrdB base G.n, kCompOfB base G.n, kCompOffB base G.n), (G.n, G.m))) G.n (0, 0, 0))
  have hcond := isSCCCondensation_kosarajuComps G
  have hlen_c : (kosarajuComps G).length ≤ G.n := by
    simpa [Fintype.card_fin] using hcond.length_le_card
  have hflat_len : (kosarajuComps G).flatten.length = G.n := by
    simpa [Fintype.card_fin] using hcond.length_flatten_eq_card
  have hpref_end : compPrefixLen (kosarajuComps G) (kosarajuComps G).length = G.n := by
    simp [compPrefixLen_eq, List.take_length, ← List.length_flatten, hflat_len]
  set s8 : Memory.State :=
    ⟨Function.update s7.mem (kCompOffB base G.n + (kosarajuComps G).length) G.n, s7.frontier⟩
  have hprog_eq : kosarajuProg (((offB, edgeB), (G.n, G.m)), base) = (do
      fillRange ((kVisB base G.n, 0), G.n)
      let _ ← iterate kDfs1Step
        (((offB, edgeB), (kVisB base G.n, kCompVertsB base G.n, kStkB base G.n)), (G.n, G.m))
        G.n (0, 0)
      let _ ← iterate revCopyStep ((kCompVertsB base G.n, kOrdB base G.n), G.n) G.n 0
      let _ ← iterate emitRevRowStep ((offB, edgeB), (kRevPairB base G.n G.m, G.m)) G.n 0
      buildCSRFromPairs
        (((kRevPairB base G.n G.m, kRevCurB base G.n G.m),
          (kRevOffB base G.n, kRevEdgeB base G.n)), (G.n, G.m))
      fillRange ((kVisB base G.n, 0), G.n)
      let (_, _, numC) ← iterate kPeelStep
        (((kRevOffB base G.n, kRevEdgeB base G.n),
          (kVisB base G.n, kCompVertsB base G.n, kStkB base G.n)),
          ((kOrdB base G.n, kCompOfB base G.n, kCompOffB base G.n), (G.n, G.m)))
        G.n (0, 0, 0)
      Memory.write (kCompOffB base G.n + numC) G.n
      pure numC) := by
    unfold kosarajuProg kPeelProg
    simp only [kDfs1Prog_eq_iterate, revCopyProg_eq_iterate, emitRevRowsProg_eq_iterate]
    rw [h_eqs.2.2.2.2.2.2.2.2.2, h_eqs.2.2.2.2.2.2.2.2.1, h_eqs.2.2.2.2.2.2.2.1,
      h_eqs.2.2.2.2.2.2.1, h_eqs.2.2.2.2.2.1, h_eqs.2.2.2.2.1, h_eqs.2.2.2.1,
      h_eqs.2.2.1, h_eqs.2.1]
    rfl
  have hres_all : (Memory.spec 0).clientResult s
      (kosarajuProg (((offB, edgeB), (G.n, G.m)), base)) = (kosarajuComps G).length := by
    rw [hprog_eq]
    rw [clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind,
      clientResult_bind, clientResult_bind, clientResult_bind, h7.2.2.2.1]
    dsimp only; rw [clientResult_bind_write, clientResult_pure]
  have hst_all : (Memory.spec 0).clientState s
      (kosarajuProg (((offB, edgeB), (G.n, G.m)), base)) = s8 := by
    rw [hprog_eq]
    rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_bind, clientState_bind, h7.2.2.2.1]
    dsimp only; rw [clientState_bind_write, clientState_pure]
  have hfr_s7 : s7.frontier = s.frontier :=
    h7.2.2.2.2.1.trans (hs6.1.trans ((congrArg Memory.State.frontier hs5_eq).trans
      (h5_spec.1.trans (h4.2.2.2.1.trans (h3.2.2.2.1.trans (h2.2.2.2.2.1.trans hs1.1))))))
  refine ⟨?_, ?_, hres_all, by rw [hst_all]; exact hfr_s7, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hprog_eq]
    refine validHistory_bind_step hv1 (validHistory_bind_step h2.2.1
      (validHistory_bind_step h3.2.1 (validHistory_bind_step h4.2.1
        (validHistory_bind_step (by
          have hlen_m : G.m = (revPairs G).length := hm_eq.trans (length_revPairs G).symm
          exact (congrArg (fun x => (Memory.spec w).ValidHistory s4
            ((Memory.spec w).clientHistory s4
              (buildCSRFromPairs (((kRevPairB base G.n G.m, kRevCurB base G.n G.m),
                (kRevOffB base G.n, kRevEdgeB base G.n)), (G.n, x))))) hlen_m).mpr h5_vh)
          (validHistory_bind_step hv6 (validHistory_bind_step h7.2.1 ?_))))))
    rw [h7.2.2.2.1]; dsimp only
    exact validHistory_write_bind (by
      rw [hfr_s7]; simp [kCompOffB_eq, kosarajuSpace_eq] at hfr ⊢; omega)
      (hfit.of_le (by simp [kosarajuSpace_eq]; omega)) (validHistory_pure _ _ _)
  · rw [hprog_eq]
    rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
      memoryCost_bind', memoryCost_bind', memoryCost_bind', h7.2.2.2.1]
    dsimp only
    rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
    change memoryCost (fillRange ((kVisB base G.n, 0), G.n)) s +
      (memoryCost (iterate kDfs1Step
          (((offB, edgeB), (kVisB base G.n, kCompVertsB base G.n, kStkB base G.n)), (G.n, G.m))
          G.n (0, 0)) s1 +
        (memoryCost (iterate revCopyStep ((kCompVertsB base G.n, kOrdB base G.n), G.n) G.n 0) s2 +
          (memoryCost (iterate emitRevRowStep
              ((offB, edgeB), (kRevPairB base G.n G.m, G.m)) G.n 0) s3 +
            (memoryCost (buildCSRFromPairs (((kRevPairB base G.n G.m, kRevCurB base G.n G.m),
                (kRevOffB base G.n, kRevEdgeB base G.n)), (G.n, G.m))) s4 +
              (memoryCost (fillRange ((kVisB base G.n, 0), G.n)) s5 +
                (memoryCost (iterate kPeelStep
                    (((kRevOffB base G.n, kRevEdgeB base G.n),
                      (kVisB base G.n, kCompVertsB base G.n, kStkB base G.n)),
                      ((kOrdB base G.n, kCompOfB base G.n, kCompOffB base G.n), (G.n, G.m)))
                    G.n (0, 0, 0)) s6 + (1 + 0))))))) ≤ 72 * G.n + 35 * G.m + 2
    have m1 := memoryCost_fillRange (kVisB base G.n) 0 G.n s
    have m2 := h2.2.2.1
    have m3 : memoryCost (iterate revCopyStep ((kCompVertsB base G.n, kOrdB base G.n), G.n) G.n 0)
        s2 ≤ 2 * G.n := h3.2.2.1
    have m4 := h4.2.2.1
    have m5 := memoryCost_buildCSRFromPairs (kRevPairB base G.n G.m) (kRevCurB base G.n G.m)
      (kRevOffB base G.n) (kRevEdgeB base G.n) G.n G.m s4
    have m6 := memoryCost_fillRange (kVisB base G.n) 0 G.n s5
    have m7 := h7.2.2.1
    omega
  · rw [hst_all]
    have hm_rev : csrOffset (transposeAdj G.adj (List.finRange G.n)) G.n ≤ G.m := by
      rw [← adjFromPairs_revPairs G, csrOffset_adjFromPairs_full, length_revPairs]
      exact le_of_eq hm_eq.symm
    exact csrAt_of_eqOn hrev_csr6 hm_rev
      (fun a ha1 _ => by
        dsimp only [s8]
        rw [Function.update_of_ne (by simp [kCompOffB_eq, kRevOffB_eq] at ha1 ⊢; omega)]
        exact h7.2.2.2.2.2.2.2.2 a (Or.inr ha1))
      (fun a ha1 _ => by
        dsimp only [s8]
        rw [Function.update_of_ne (by simp [kCompOffB_eq, kRevEdgeB_eq] at ha1 ⊢; omega)]
        exact h7.2.2.2.2.2.2.2.2 a (Or.inr (by simp [kRevOffB_eq, kRevEdgeB_eq] at ha1 ⊢; omega)))
  · intro v; rw [hst_all]; dsimp only [s8]
    rw [Function.update_of_ne (by simp [kCompOfB_eq, kCompOffB_eq]; have := v.isLt; omega)]
    exact h7.2.2.2.2.2.1 v
  · intro c hc; rw [hst_all]; dsimp only [s8]
    by_cases hlt : c < (kosarajuComps G).length
    · rw [Function.update_of_ne (by omega)]
      exact h7.2.2.2.2.2.2.1 c hlt
    · have hceq : c = (kosarajuComps G).length := by omega
      subst hceq; rw [Function.update_self, hpref_end]
  · intro q hq; rw [hst_all]; dsimp only [s8]
    rw [Function.update_of_ne (by simp [kCompVertsB_eq, kCompOffB_eq]; omega)]
    exact h7.2.2.2.2.2.2.2.1 q hq
  · intro a ha; rw [hst_all]; dsimp only [s8]
    rw [Function.update_of_ne (by
      simp only [kCompOffB_eq, kosarajuSpace_eq] at ha ⊢; rcases ha with h | h <;> omega)]
    have k7 := h7.2.2.2.2.2.2.2.2 a (by
      simp only [kRevOffB_eq, kosarajuSpace_eq] at ha ⊢
      rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
    have k6 := hs6.2.2 a (by
      simp only [kVisB_eq, kosarajuSpace_eq] at ha ⊢
      rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
    have k5 : s5.mem a = s4.mem a := by
      rw [hs5_eq]
      exact h5_spec.2.2 a
        (by simp only [kRevCurB_eq, kosarajuSpace_eq] at ha ⊢
            rcases ha with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
        (by simp only [kRevOffB_eq, kosarajuSpace_eq] at ha ⊢
            rcases ha with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
        (by rw [length_revPairs, ← hm_eq]; simp only [kRevEdgeB_eq, kosarajuSpace_eq] at ha ⊢
            rcases ha with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
    have k4 := h4.2.2.2.2.2 a (by
      simp only [kRevPairB_eq, kosarajuSpace_eq] at ha ⊢
      rcases ha with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
    have k3 := h3.2.2.2.2.2 a (by
      simp only [kOrdB_eq, kosarajuSpace_eq] at ha ⊢
      rcases ha with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
    have k2 := h2.2.2.2.2.2.2 a (by
      simp only [kVisB_eq, kStkB_eq, kosarajuSpace_eq] at ha ⊢
      rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
    have k1 := hs1.2.2 a (by
      simp only [kVisB_eq, kosarajuSpace_eq] at ha ⊢
      rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
    rw [k7, k6, k5, k4, k3, k2, k1]

/-- Exact-basis realization certificate for `kosarajuProg` with zero absorbed local work. -/
theorem kosarajuProg_realizes :
    Realizes .exact kosarajuProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let (((offB, edgeB), (n, m)), base) := d
        offB + n + 1 ≤ base ∧ edgeB + m ≤ base ∧
        Fits w (base + kosarajuSpace n m + m + 4) ∧
        base + kosarajuSpace n m ≤ s.frontier ∧
        ∃ G : Graph, G.n = n ∧ G.m = m ∧ CSRAt G.adj offB edgeB s.mem)
      (fun _ _ => 0) := by
  unfold kosarajuProg
  realize [fillRange_realizes, kDfs1Prog_realizes, revCopyProg_realizes, emitRevRowsProg_realizes,
    buildCSRFromPairs_realizes, kPeelProg_realizes]
  all_goals (
    rcases d with ⟨⟨⟨offB, edgeB⟩, ⟨n, m⟩⟩, base⟩
    simp only [kDfs1Prog_eq_iterate, revCopyProg_eq_iterate, emitRevRowsProg_eq_iterate,
      kPeelProg] at h ⊢
    obtain ⟨hdo, hde, hfit, hfr, G, hn, hm, hcsr⟩ := h
    subst hn; subst hm
    have hm_eq : G.m = csrOffset G.adj G.n := rfl
    have hfit1 : Fits w 1 := hfit.of_le (by simp only [kosarajuSpace_eq]; omega)
    have h_eqs :
        base + G.n = kCompVertsB base G.n ∧
        kCompVertsB base G.n + G.n = kStkB base G.n ∧
        kStkB base G.n + G.n + G.n + G.n = kOrdB base G.n ∧
        kOrdB base G.n + G.n = kCompOfB base G.n ∧
        kCompOfB base G.n + G.n = kCompOffB base G.n ∧
        kCompOffB base G.n + G.n + 1 = kRevOffB base G.n ∧
        kRevOffB base G.n + G.n + 1 = kRevEdgeB base G.n ∧
        kRevEdgeB base G.n + G.m = kRevPairB base G.n G.m ∧
        kRevPairB base G.n G.m + G.m + G.m = kRevCurB base G.n G.m := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [kCompVertsB_eq, kStkB_eq, kOrdB_eq, kCompOfB_eq, kCompOffB_eq, kRevOffB_eq,
          kRevEdgeB_eq,
          kRevPairB_eq, kRevCurB_eq] <;> omega
    have hfit_k : ∀ x, x ≤ base + kosarajuSpace G.n G.m + G.m + 4 → Fits w x :=
      fun _ hx => hfit.of_le hx
    first
    | exact hfit_k _ (by simp only [kosarajuSpace_eq]; omega)
    | ( simp only [h_eqs.1, h_eqs.2.1, h_eqs.2.2.1, h_eqs.2.2.2.1, h_eqs.2.2.2.2.1,
          h_eqs.2.2.2.2.2.1, h_eqs.2.2.2.2.2.2.1, h_eqs.2.2.2.2.2.2.2.1, h_eqs.2.2.2.2.2.2.2.2]
        have hlay_csr0 : BuildCSRLayout (kRevPairB base G.n G.m) (kRevCurB base G.n G.m)
            (kRevOffB base G.n) (kRevEdgeB base G.n) G.n G.m := by
          refine ⟨Or.inl ?_, Or.inr ?_, Or.inr ?_, Or.inr ?_, Or.inr ?_, Or.inl ?_⟩ <;>
            simp only [kRevPairB_eq, kRevCurB_eq, kRevOffB_eq, kRevEdgeB_eq] <;> omega
        first
        | exact hlay_csr0
        | ( set s1 := (Memory.spec 0).clientState s (fillRange ((kVisB base G.n, 0), G.n))
            have hs1 := fillRange_mem (base := kVisB base G.n) (val := 0) (len := G.n) s
            have hcsr1 : CSRAt G.adj offB edgeB s1.mem := csrAt_of_eqOn hcsr (le_of_eq hm_eq.symm)
              (fun a _ ha2 => hs1.2.2 a (Or.inl (by simp [kVisB_eq]; omega)))
              (fun a _ ha2 => hs1.2.2 a (Or.inl (by simp [kVisB_eq]; omega)))
            have hlay1 : DFSLayout offB edgeB (kVisB base G.n) (kCompVertsB base G.n)
                (kStkB base G.n) G.n G.m := by
              refine ⟨Or.inl ?_, Or.inl ?_, ?_, ?_⟩ <;>
                simp only [kVisB_eq, kCompVertsB_eq, kStkB_eq] <;> omega
            have h2 := kDfs1_spec G (w := w) hlay1 hfit1
              (hfit_k _ (by simp [kosarajuSpace_eq]; omega))
              (hfit_k _ (by simp [kosarajuSpace_eq]; omega))
              (hfit_k _ (by simp [kStkB_eq, kosarajuSpace_eq]; omega))
              (by rw [hs1.1]; simp [kosarajuSpace_eq] at hfr ⊢; omega)
              (by rw [hs1.1]; simp [kosarajuSpace_eq] at hfr ⊢; omega)
              (by rw [hs1.1]; simp [kStkB_eq, kosarajuSpace_eq] at hfr ⊢; omega)
              hcsr1 (visAt_iff.mpr fun v => by simpa using hs1.2.1 v.val v.isLt)
            first
            | exact h2.1
            | ( set s2 := (Memory.spec 0).clientState s1
                  (iterate kDfs1Step (((offB, edgeB),
                    (kVisB base G.n, kCompVertsB base G.n, kStkB base G.n)), (G.n, G.m)) G.n (0, 0))
                have h3 := revCopy_spec (w := w) (n := G.n) (srcB := kCompVertsB base G.n)
                  (dstB := kOrdB base G.n) (l := topologicalSort G.adj (List.finRange G.n))
                  (length_topologicalSort_finRange G.adj)
                  (Or.inl (by simp [kCompVertsB_eq, kOrdB_eq]; omega)) hfit1
                  (hfit_k _ (by simp [kCompVertsB_eq, kosarajuSpace_eq]; omega))
                  (hfit_k _ (by simp [kOrdB_eq, kosarajuSpace_eq]; omega))
                  (by rw [h2.2.2.2.2.1, hs1.1]
                      simp [kCompVertsB_eq, kosarajuSpace_eq] at hfr ⊢; omega)
                  (by rw [h2.2.2.2.2.1, hs1.1]; simp [kOrdB_eq, kosarajuSpace_eq] at hfr ⊢; omega)
                  h2.2.2.2.2.2.1
                first
                | exact h3.1
                | ( set s3 := (Memory.spec 0).clientState s2
                      (iterate revCopyStep ((kCompVertsB base G.n, kOrdB base G.n), G.n) G.n 0)
                    have hcsr3 : CSRAt G.adj offB edgeB s3.mem :=
                      csrAt_of_eqOn hcsr1 (le_of_eq hm_eq.symm)
                        (fun a _ ha2 => (h3.2.2.2.2.2 a (Or.inl (by simp [kOrdB_eq]; omega))).trans
                          (h2.2.2.2.2.2.2 a (Or.inl (by simp [kVisB_eq]; omega))))
                        (fun a _ ha2 => (h3.2.2.2.2.2 a (Or.inl (by simp [kOrdB_eq]; omega))).trans
                          (h2.2.2.2.2.2.2 a (Or.inl (by simp [kVisB_eq]; omega))))
                    have h4 := emitRevRows_spec G (w := w) (offB := offB) (edgeB := edgeB)
                      (revPairB := kRevPairB base G.n G.m)
                      (by simp [kRevPairB_eq]; omega) (by simp [kRevPairB_eq]; omega) hfit1
                      (hfit_k _ (by simp [kosarajuSpace_eq]; omega))
                      (hfit_k _ (by simp [kosarajuSpace_eq]; omega))
                      (hfit_k _ (by simp [kRevPairB_eq, kosarajuSpace_eq]; omega))
                      (by rw [h3.2.2.2.1, h2.2.2.2.2.1, hs1.1]
                          simp [kRevPairB_eq, kosarajuSpace_eq] at hfr ⊢; omega)
                      hcsr3
                    first
                    | exact h4.1
                    | exact ⟨revPairs G, hm_eq ▸ length_revPairs G, h4.2.2.2.2.1⟩
                    | ( set s4 := (Memory.spec 0).clientState s3
                          (iterate emitRevRowStep
                            ((offB, edgeB), (kRevPairB base G.n G.m, G.m)) G.n 0)
                        have hlay_csr : BuildCSRLayout (kRevPairB base G.n G.m)
                            (kRevCurB base G.n G.m) (kRevOffB base G.n) (kRevEdgeB base G.n)
                            G.n (revPairs G).length := by
                          rw [length_revPairs, ← hm_eq]; exact hlay_csr0
                        have h5 := buildCSRFromPairs_spec (revPairs G) hlay_csr h4.2.2.2.2.1
                        set s5 := (Memory.spec 0).clientState s4
                          (buildCSRFromPairs (((kRevPairB base G.n G.m, kRevCurB base G.n G.m),
                            (kRevOffB base G.n, kRevEdgeB base G.n)), (G.n, G.m)))
                        have hs5_eq : s5 = (Memory.spec 0).clientState s4
                            (buildCSRFromPairs (((kRevPairB base G.n G.m, kRevCurB base G.n G.m),
                              (kRevOffB base G.n, kRevEdgeB base G.n)),
                              (G.n, (revPairs G).length))) := by
                          rw [length_revPairs, ← hm_eq]
                        set s6 := (Memory.spec 0).clientState s5
                          (fillRange ((kVisB base G.n, 0), G.n))
                        have hs6 := fillRange_mem (base := kVisB base G.n)
                          (val := 0) (len := G.n) s5
                        have hrev_csr6 : CSRAt (transposeAdj G.adj (List.finRange G.n))
                            (kRevOffB base G.n) (kRevEdgeB base G.n) s6.mem := by
                          have hrev_csr5 : CSRAt (transposeAdj G.adj (List.finRange G.n))
                              (kRevOffB base G.n) (kRevEdgeB base G.n) s5.mem := by
                            rw [← adjFromPairs_revPairs G, hs5_eq]; exact h5.2.1
                          have hm_rev : csrOffset (transposeAdj G.adj (List.finRange G.n)) G.n ≤
                              G.m := by
                            rw [← adjFromPairs_revPairs G, csrOffset_adjFromPairs_full,
                              length_revPairs]
                            exact le_of_eq hm_eq.symm
                          exact csrAt_of_eqOn hrev_csr5 hm_rev
                            (fun a ha1 _ => hs6.2.2 a
                              (Or.inr (by simp [kVisB_eq, kRevOffB_eq] at ha1 ⊢; omega)))
                            (fun a ha1 _ => hs6.2.2 a
                              (Or.inr (by simp [kVisB_eq, kRevEdgeB_eq] at ha1 ⊢; omega)))
                        have hord6 : FinAt (topologicalSort G.adj (List.finRange G.n))
                            (kOrdB base G.n) s6.mem := fun q hq => by
                          have hlen_ord := length_topologicalSort_finRange G.adj
                          have k1 := hs6.2.2 (kOrdB base G.n + q)
                            (Or.inr (by simp [kVisB_eq, kOrdB_eq]; omega))
                          have k2 : s5.mem (kOrdB base G.n + q) = s4.mem (kOrdB base G.n + q) := by
                            rw [hs5_eq]
                            exact h5.2.2 _
                              (Or.inl (by simp [kOrdB_eq, kRevCurB_eq]; omega))
                              (Or.inl (by simp [kOrdB_eq, kRevOffB_eq]; omega))
                              (Or.inl (by simp [kOrdB_eq, kRevEdgeB_eq]; omega))
                          have k3 := h4.2.2.2.2.2 (kOrdB base G.n + q)
                            (Or.inl (by simp [kOrdB_eq, kRevPairB_eq]; omega))
                          rw [k1, k2, k3]; exact h3.2.2.2.2.1 q hq
                        have h7 := kPeel_spec G (w := w) (base := base) hfit1 hfit
                          (by rw [hs6.1, hs5_eq, h5.1, h4.2.2.2.1, h3.2.2.2.1, h2.2.2.2.2.1,
                                hs1.1]
                              exact hfr)
                          hrev_csr6 hord6
                            (visAt_iff.mpr fun v => by simpa using hs6.2.1 v.val v.isLt)
                        first
                        | exact h7.1
                        | ( simp only [s6, s5, s4, s3, s2, s1, kVisB_eq] at h7
                            rw [h7.2.2.2.1]; dsimp only
                            have hlen_c : (kosarajuComps G).length ≤ G.n := by
                              simpa [Fintype.card_fin] using
                                (isSCCCondensation_kosarajuComps G).length_le_card
                            exact hfit_k _ (by
                              simp only [kCompOffB_eq, kosarajuSpace_eq]; omega))))))))

end Papers.arxiv_2605_13074
