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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.IsolatedSCCBucketSteps
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Engine 3c Word-RAM Steps (Phase 4b): Local Shortcut Digraph Construction & Feedback Loop

Implements and certifies the per-3-ECC local shortcut construction and feedback-arc scan for
Phase 4b of Engine 3c (`lem:linear-superbubbles`, `main.tex:704-707`):

* `Papers.«arxiv-2605.13074».copyIntArcsProg`: copies internal arcs of 3-ECC `i` into
  `locPairB[0 .. 2*mInt - 1]` using `locIdB` (`O(mInt)`).
* `Papers.«arxiv-2605.13074».markInCycProg`: records `tmpInB[cycIdB[q]] := q` for incoming
  quotient arcs `q ∈ compQInOf Q_dir i` (`O(mIn)`, zero cleanup required).
* `Papers.«arxiv-2605.13074».emitScArcsProg`: pairs each outgoing quotient arc `q_out` at `i` with
  its unique incoming partner `tmpInB[cycIdB[q_out]]`, emitting shortcut arcs into
  `locPairB[2*mInt .. 2*(mInt + mSc) - 1]` and cycle IDs into `scCycB[0 .. mSc - 1]` (`O(mSc)`).
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Subprogram 8: Copy internal arcs of 3-ECC `i` (`copyIntArcsProg`) -/

/-- Copy one internal arc `e = intElemB[p]` to `locPairB[2*r .. 2*r+1]`. -/
def copyIntArcsStep : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((intElemB, hPairB), (locIdB, locPairB)), (p, r)) => do
    let e ← Memory.read (intElemB + p)
    let u ← Memory.read (hPairB + e + e)
    let v ← Memory.read (hPairB + e + e + 1)
    let lu ← Memory.read (locIdB + u)
    let lv ← Memory.read (locIdB + v)
    Memory.write (locPairB + r + r) lu
    Memory.write (locPairB + r + r + 1) lv
    pure (p + 1, r + 1)

/-- Realization precondition for `copyIntArcsStep`. -/
@[expose] def copyIntArcsSafe (w : ℕ) (d : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))
    (s : Memory.State) : Prop :=
  let (((intElemB, hPairB), (locIdB, locPairB)), (p, r)) := d
  let e := s.mem (intElemB + p)
  let u := s.mem (hPairB + e + e)
  let v := s.mem (hPairB + e + e + 1)
  Fits w (intElemB + p) ∧ Fits w (hPairB + 2 * e + 1) ∧ Fits w (locIdB + u) ∧
  Fits w (locIdB + v) ∧ Fits w (locPairB + 2 * r + 1) ∧ Fits w (p + 1) ∧ Fits w (r + 1)

theorem copyIntArcsStep_realizes :
    Realizes .exact copyIntArcsStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) copyIntArcsSafe (fun _ _ => 0) := by
  unfold copyIntArcsStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨ieB, hB⟩, ⟨liB, lpB⟩⟩, ⟨p, r⟩⟩
    dsimp only [copyIntArcsSafe] at h ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    first
    | exact h1 | exact h2.of_le (by omega) | exact h3 | exact h4
    | exact h5.of_le (by omega) | exact h6)

/-- Standalone loop wrapper for `copyIntArcsStep`. -/
@[expose] def copyIntArcsProg : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (env, (p0, len)) => iterate copyIntArcsStep env len (p0, 0)

theorem copyIntArcsProg_realizes :
    Realizes .exact copyIntArcsProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe copyIntArcsStep copyIntArcsSafe w d.1 d.2.2 (d.2.1, 0) s)
      (fun _ _ => 0) := by
  unfold copyIntArcsProg
  realize [copyIntArcsStep_realizes]
  rcases d with ⟨⟨⟨ieB, hB⟩, ⟨liB, lpB⟩⟩, ⟨p0, len⟩⟩
  refine iterationSafe_map (step := copyIntArcsStep) (safe := copyIntArcsSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

private theorem iterate_zero_state_cost {δ σ : Type} (step : δ × σ → Memory.Prog σ)
    (env : δ) (a : σ) (t : Memory.State) :
    memoryCost (iterate step env 0 a) t = 0 ∧
    (Memory.spec 0).clientState t (iterate step env 0 a) = t :=
  ⟨by simp [iterate, memoryCost_pure], by unfold iterate; exact clientState_pure _ _⟩

private theorem iterate_succ_local_combine {δ σ : Type} {step : δ × σ → Memory.Prog σ}
    {safe : ℕ → δ × σ → Memory.State → Prop} {w : ℕ} {env : δ} {rem : ℕ} {a a1 : σ}
    {t t1 : Memory.State} {c1 c2 : ℕ}
    (hsafe1 : safe w (env, a) t)
    (hvh1 : (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (step (env, a))))
    (hmc1 : memoryCost (step (env, a)) t ≤ c1)
    (hres1 : (Memory.spec 0).clientResult t (step (env, a)) = a1)
    (hst1 : (Memory.spec 0).clientState t (step (env, a)) = t1)
    (hih_safe : iterationSafe step safe w env rem a1 t1)
    (hih_vh : (Memory.spec w).ValidHistory t1
      ((Memory.spec w).clientHistory t1 (iterate step env rem a1)))
    (hih_mc : memoryCost (iterate step env rem a1) t1 ≤ c2) :
    iterationSafe step safe w env (rem + 1) a t ∧
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (iterate step env (rem + 1) a)) ∧
    memoryCost (iterate step env (rem + 1) a) t ≤ c1 + c2 ∧
    (Memory.spec 0).clientState t (iterate step env (rem + 1) a) =
      (Memory.spec 0).clientState t1 (iterate step env rem a1) :=
  ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih_safe⟩,
    validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih_vh),
    by unfold iterate; rw [memoryCost_bind', hres1, hst1]; omega,
    by change (Memory.spec 0).clientState t (step (env, a) >>= iterate step env rem) = _
       rw [clientState_bind, hres1, hst1]⟩

theorem copyIntArcs_spec {H_dir : MultiDigraph} {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e}
    {Q_dir : MultiDigraph} {comp : Fin H_dir.n → Fin Q_dir.n}
    {edgeMap : Fin Q_dir.m → Fin H_dir.m}
    (hQ : IsQuotientGraph H_dir hnl Q_dir comp edgeMap) (hscH : H_dir.IsStronglyConnected)
    (T : DFSTree (Q_dir.toMultiGraph hQ.no_loop)) (hle : Q_dir.n ≤ H_dir.m) (i : Fin Q_dir.n)
    {w intElemB intOffB hPairB locIdB locPairB : ℕ}
    (hd_ie : intElemB + H_dir.m ≤ locPairB)
    (hd_hp : hPairB + 2 * H_dir.m ≤ locPairB)
    (hd_li : locIdB + H_dir.n ≤ locPairB)
    (hfit : Fits w (max (locPairB + 2 * H_dir.m + 1) (max H_dir.n H_dir.m + 1)))
    {s : Memory.State} (hfr : locPairB + 2 * H_dir.m ≤ s.frontier)
    (hcsr : CSRAt (adjFromPairs H_dir.m (intBuckPairs H_dir comp hle)) intOffB intElemB s.mem)
    (hhp : MultiPairsAt H_dir hPairB s.mem)
    (hloc : ∀ x : Fin H_dir.n, s.mem (locIdB + x.val) = (compVertsOf H_dir comp (comp x)).idxOf x) :
    let adjI := adjFromPairs H_dir.m (intBuckPairs H_dir comp hle)
    let p0 := csrOffset adjI i.val
    let ints := compIntEdgesOf H_dir comp i
    let L := localDigraphOf hQ hscH T i
    let env := ((intElemB, hPairB), (locIdB, locPairB))
    let prog := copyIntArcsProg (env, (p0, ints.length))
    let t := (Memory.spec 0).clientState s prog
    iterationSafe copyIntArcsStep copyIntArcsSafe w env ints.length (p0, 0) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 7 * ints.length ∧
    t.frontier = s.frontier ∧
    (∀ r (hr : r < ints.length),
      t.mem (locPairB + r + r) =
        (L.src ⟨r, by change r < ints.length + (compQOutOf Q_dir i).length; omega⟩).val ∧
      t.mem (locPairB + r + r + 1) =
        (L.dst ⟨r, by change r < ints.length + (compQOutOf Q_dir i).length; omega⟩).val) ∧
    (∀ a, a < locPairB ∨ locPairB + 2 * ints.length ≤ a → t.mem a = s.mem a) := by
  let adjI := adjFromPairs H_dir.m (intBuckPairs H_dir comp hle)
  let iM : Fin H_dir.m := ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
  have hadj_eq : adjI iM = compIntEdgesOf H_dir comp i := adjFromPairs_intBuckPairs H_dir comp hle i
  set ints := compIntEdgesOf H_dir comp i
  let p0 := csrOffset adjI i.val
  let L := localDigraphOf hQ hscH T i
  let env := ((intElemB, hPairB), (locIdB, locPairB))
  have hp0_end : p0 + ints.length ≤ H_dir.m := by
    have h1 := csrOffset_succ adjI iM.isLt
    have h2 : csrOffset adjI (iM.val + 1) ≤ (intBuckPairs H_dir comp hle).length := by
      rw [← csrOffset_adjFromPairs_full (intBuckPairs H_dir comp hle)]
      exact csrOffset_mono adjI (Nat.succ_le_of_lt iM.isLt)
    have h3 := length_intBuckPairs_le H_dir comp hle
    have hlen : (adjI iM).length = ints.length := congrArg List.length hadj_eq
    dsimp only [p0, iM] at h1 h2 hlen ⊢; omega
  have hgo : ∀ (rem r : ℕ) (t : Memory.State) (hr : r + rem = ints.length),
      t.frontier = s.frontier →
      (∀ k (hk : k < r),
        t.mem (locPairB + k + k) =
          (L.src ⟨k, by change k < ints.length + (compQOutOf Q_dir i).length; omega⟩).val ∧
        t.mem (locPairB + k + k + 1) =
          (L.dst ⟨k, by change k < ints.length + (compQOutOf Q_dir i).length; omega⟩).val) →
      (∀ a, a < locPairB ∨ locPairB + 2 * ints.length ≤ a → t.mem a = s.mem a) →
      let prog := iterate copyIntArcsStep env rem (p0 + r, r)
      let t' := (Memory.spec 0).clientState t prog
      iterationSafe copyIntArcsStep copyIntArcsSafe w env rem (p0 + r, r) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 7 * rem ∧
      t'.frontier = s.frontier ∧
      (∀ k (hk : k < ints.length),
        t'.mem (locPairB + k + k) =
          (L.src ⟨k, by change k < ints.length + (compQOutOf Q_dir i).length; omega⟩).val ∧
        t'.mem (locPairB + k + k + 1) =
          (L.dst ⟨k, by change k < ints.length + (compQOutOf Q_dir i).length; omega⟩).val) ∧
      (∀ a, a < locPairB ∨ locPairB + 2 * ints.length ≤ a → t'.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro r t hr hfr_t hdone hout
      obtain ⟨hmc0, hst0⟩ := iterate_zero_state_cost copyIntArcsStep env (p0 + r, r) t
      exact ⟨trivial, validHistory_pure _ _ _, by omega, hst0.symm ▸ hfr_t,
        fun k hk => hst0.symm ▸ hdone k (by omega), fun a ha => hst0.symm ▸ hout a ha⟩
    | succ rem ih =>
      intro r t hr hfr_t hdone hout
      have hr_lt : r < ints.length := by omega
      have hr_adj : r < (adjI iM).length := by rw [hadj_eq]; exact hr_lt
      set e := ints[r]'hr_lt
      have he_eq : (adjI iM)[r]'hr_adj = e := by simp only [e, hadj_eq]
      have he_mem : comp (H_dir.src e) = i ∧ comp (H_dir.dst e) = i :=
        (mem_compIntEdgesOf_iff H_dir comp i e).mp (List.getElem_mem hr_lt)
      have he_m : t.mem (intElemB + (p0 + r)) = e.val := by
        rw [hout _ (Or.inl (by omega)), ← he_eq, ← Nat.add_assoc]; exact hcsr.2 iM r hr_adj
      have hu_m : t.mem (hPairB + e.val + e.val) = (H_dir.src e).val :=
        (hout _ (Or.inl (by have := e.isLt; omega))).trans (hhp e).1
      have hv_m : t.mem (hPairB + e.val + e.val + 1) = (H_dir.dst e).val :=
        (hout _ (Or.inl (by have := e.isLt; omega))).trans (hhp e).2
      have hlu_m : t.mem (locIdB + (H_dir.src e).val) =
          (compVertsOf H_dir comp i).idxOf (H_dir.src e) := by
        rw [hout _ (Or.inl (by have := (H_dir.src e).isLt; omega)), hloc, he_mem.1]
      have hlv_m : t.mem (locIdB + (H_dir.dst e).val) =
          (compVertsOf H_dir comp i).idxOf (H_dir.dst e) := by
        rw [hout _ (Or.inl (by have := (H_dir.dst e).isLt; omega)), hloc, he_mem.2]
      have hlu_eq : (compVertsOf H_dir comp i).idxOf (H_dir.src e) =
          (L.src ⟨r, by change r < ints.length + (compQOutOf Q_dir i).length; omega⟩).val :=
        (localDigraphOf_src_int hQ hscH T i hr_lt _).symm
      have hlv_eq : (compVertsOf H_dir comp i).idxOf (H_dir.dst e) =
          (L.dst ⟨r, by change r < ints.length + (compQOutOf Q_dir i).length; omega⟩).val :=
        (localDigraphOf_dst_int hQ hscH T i hr_lt _).symm
      have hlu_lt : (compVertsOf H_dir comp i).idxOf (H_dir.src e) < H_dir.n := by
        have h1 : (compVertsOf H_dir comp i).idxOf (H_dir.src e) <
            (compVertsOf H_dir comp i).length :=
          List.idxOf_lt_length_of_mem ((mem_compVertsOf_iff H_dir comp i _).mpr he_mem.1)
        have h2 := compVertsOf_length_le H_dir comp i
        omega
      have hlv_lt : (compVertsOf H_dir comp i).idxOf (H_dir.dst e) < H_dir.n := by
        have h1 : (compVertsOf H_dir comp i).idxOf (H_dir.dst e) <
            (compVertsOf H_dir comp i).length :=
          List.idxOf_lt_length_of_mem ((mem_compVertsOf_iff H_dir comp i _).mpr he_mem.2)
        have h2 := compVertsOf_length_le H_dir comp i
        omega
      have hsafe1 : copyIntArcsSafe w (env, (p0 + r, r)) t := by
        dsimp only [copyIntArcsSafe, env]; rw [he_m, hu_m, hv_m]
        have := e.isLt; have := (H_dir.src e).isLt; have := (H_dir.dst e).isLt
        exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega)⟩
      set m1 := Function.update
        (Function.update t.mem (locPairB + r + r) ((compVertsOf H_dir comp i).idxOf (H_dir.src e)))
        (locPairB + r + r + 1) ((compVertsOf H_dir comp i).idxOf (H_dir.dst e))
      set t1 : Memory.State := ⟨m1, t.frontier⟩
      have hres1 : (Memory.spec 0).clientResult t (copyIntArcsStep (env, (p0 + r, r))) =
          (p0 + (r + 1), r + 1) := by
        unfold copyIntArcsStep
        rw [clientResult_bind_read, he_m, clientResult_bind_read, hu_m,
          clientResult_bind_read, hv_m, clientResult_bind_read, hlu_m,
          clientResult_bind_read, hlv_m, clientResult_bind_write, clientResult_bind_write,
          clientResult_pure, Nat.add_assoc]
      have hst1 : (Memory.spec 0).clientState t (copyIntArcsStep (env, (p0 + r, r))) = t1 := by
        unfold copyIntArcsStep
        rw [clientState_bind_read, he_m, clientState_bind_read, hu_m,
          clientState_bind_read, hv_m, clientState_bind_read, hlu_m,
          clientState_bind_read, hlv_m, clientState_bind_write, clientState_bind_write,
          clientState_pure]
      have hvh1 : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (copyIntArcsStep (env, (p0 + r, r)))) := by
        unfold copyIntArcsStep
        have := e.isLt; have := (H_dir.src e).isLt; have := (H_dir.dst e).isLt
        refine validHistory_read_bind (by omega) ?_; rw [he_m]
        refine validHistory_read_bind (by omega) ?_; rw [hu_m]
        refine validHistory_read_bind (by omega) ?_; rw [hv_m]
        refine validHistory_read_bind (by omega) ?_; rw [hlu_m]
        refine validHistory_read_bind (by omega) ?_; rw [hlv_m]
        exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
          (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
            (validHistory_pure _ _ _))
      have hmc1 : memoryCost (copyIntArcsStep (env, (p0 + r, r))) t ≤ 7 := by
        unfold copyIntArcsStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, he_m,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_m,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_m,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hlu_m,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hlv_m,
          memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_bind', memoryCost_write, memoryCost_pure]
      have hdone1 : ∀ k (hk : k < r + 1),
          t1.mem (locPairB + k + k) =
            (L.src ⟨k, by change k < ints.length + (compQOutOf Q_dir i).length; omega⟩).val ∧
          t1.mem (locPairB + k + k + 1) =
            (L.dst ⟨k, by change k < ints.length + (compQOutOf Q_dir i).length; omega⟩).val := by
        intro k hk
        by_cases hkr : k = r
        · subst hkr; dsimp only [t1, m1]
          exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self, hlu_eq],
            by rw [Function.update_self, hlv_eq]⟩
        · dsimp only [t1, m1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hdone k (by omega)
      have hout1 : ∀ a, a < locPairB ∨ locPairB + 2 * ints.length ≤ a → t1.mem a = s.mem a :=
        fun a ha => by
          dsimp only [t1, m1]
          rw [Function.update_of_ne (by rcases ha with h | h <;> omega),
            Function.update_of_ne (by rcases ha with h | h <;> omega)]
          exact hout a ha
      have hih := ih (r + 1) t1 (by omega) hfr_t hdone1 hout1
      obtain ⟨hs, hvh, hmc, hst⟩ :=
        iterate_succ_local_combine hsafe1 hvh1 hmc1 hres1 hst1 hih.1 hih.2.1 hih.2.2.1
      exact ⟨hs, hvh, by omega, by rw [hst]; exact hih.2.2.2⟩
  simpa [copyIntArcsProg] using hgo ints.length 0 s (Nat.zero_add _) rfl (fun _ hk => by omega)
    (fun _ _ => rfl)

/-! ### Subprogram 9: Mark incoming quotient arcs by cycle ID (`markInCycProg`) -/

/-- Record `tmpInB[cycIdB[q]] := q` for `q = qInElemB[p]`. -/
def markInCycStep : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((qInElemB, cycIdB), tmpInB), p) => do
    let q ← Memory.read (qInElemB + p)
    let b ← Memory.read (cycIdB + q)
    Memory.write (tmpInB + b) q
    pure (p + 1)

/-- Realization precondition for `markInCycStep`. -/
@[expose] def markInCycSafe (w : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let (((qInElemB, cycIdB), tmpInB), p) := d
  let q := s.mem (qInElemB + p)
  let b := s.mem (cycIdB + q)
  Fits w (qInElemB + p) ∧ Fits w (cycIdB + q) ∧ Fits w (tmpInB + b) ∧ Fits w (p + 1)

theorem markInCycStep_realizes :
    Realizes .exact markInCycStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ)) markInCycSafe (fun _ _ => 0) := by
  unfold markInCycStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨qiB, cB⟩, tB⟩, p⟩
    dsimp only [markInCycSafe] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h
    first | exact h1 | exact h2 | exact h3 | exact h4)

/-- Standalone loop wrapper for `markInCycStep`. -/
@[expose] def markInCycProg : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) → Memory.Prog ℕ
  | (env, (p0, len)) => iterate markInCycStep env len p0

theorem markInCycProg_realizes :
    Realizes .exact markInCycProg (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe markInCycStep markInCycSafe w d.1 d.2.2 d.2.1 s)
      (fun _ _ => 0) := by
  unfold markInCycProg
  realize [markInCycStep_realizes]
  rcases d with ⟨⟨⟨qiB, cB⟩, tB⟩, ⟨p0, len⟩⟩
  refine iterationSafe_map (step := markInCycStep) (safe := markInCycSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

theorem markInCyc_spec {Q_dir : MultiDigraph} {hnl : ∀ e, Q_dir.src e ≠ Q_dir.dst e}
    (hscQ : Q_dir.IsStronglyConnected)
    (htriv : ∀ u v, (Q_dir.toMultiGraph hnl).ThreeEdgeConn u v → u = v)
    (T : DFSTree (Q_dir.toMultiGraph hnl)) {N : ℕ} (hn : Q_dir.n ≤ N) (hm : Q_dir.m ≤ N)
    (i : Fin Q_dir.n) {w qInOffB qInElemB cycIdB tmpInB : ℕ}
    (hd_qi : qInElemB + Q_dir.m ≤ tmpInB) (hd_c : cycIdB + Q_dir.m ≤ tmpInB)
    (hfit : Fits w (tmpInB + Q_dir.m + 1))
    {s : Memory.State} (hfr : tmpInB + Q_dir.m ≤ s.frontier)
    (hcsr : CSRAt (adjFromPairs N (qInBuckPairs Q_dir hn hm)) qInOffB qInElemB s.mem)
    (hcyc : ∀ q : Fin Q_dir.m,
      s.mem (cycIdB + q.val) = (cactusCycId (isTwoEdgeConnected_toMultiGraph hnl hscQ)
        htriv T q).val) :
    let h2Q := isTwoEdgeConnected_toMultiGraph hnl hscQ
    let adjIn := adjFromPairs N (qInBuckPairs Q_dir hn hm)
    let p0 := csrOffset adjIn i.val
    let qins := compQInOf Q_dir i
    let env := ((qInElemB, cycIdB), tmpInB)
    let prog := markInCycProg (env, (p0, qins.length))
    let t := (Memory.spec 0).clientState s prog
    iterationSafe markInCycStep markInCycSafe w env qins.length p0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 3 * qins.length ∧
    t.frontier = s.frontier ∧
    (∀ (qo : Fin Q_dir.m) (hso : Q_dir.src qo = i),
      t.mem (tmpInB + (cactusCycId h2Q htriv T qo).val) = (matchQIn hscQ htriv T qo hso).val) ∧
    (∀ a, a < tmpInB ∨ tmpInB + Q_dir.m ≤ a → t.mem a = s.mem a) := by
  let h2Q := isTwoEdgeConnected_toMultiGraph hnl hscQ
  let adjIn := adjFromPairs N (qInBuckPairs Q_dir hn hm)
  let iN : Fin N := ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
  have hadj_eq : adjIn iN = (compQInOf Q_dir i).map (fun q => ⟨q.val, lt_of_lt_of_le q.isLt hm⟩) :=
    adjFromPairs_qInBuckPairs Q_dir hn hm i
  set qins := compQInOf Q_dir i
  let p0 := csrOffset adjIn i.val
  let env := ((qInElemB, cycIdB), tmpInB)
  have hlen_adj : (adjIn iN).length = qins.length := by rw [hadj_eq, List.length_map]
  have hp0_end : p0 + qins.length ≤ Q_dir.m := by
    have h1 := csrOffset_succ adjIn iN.isLt
    have h2 : csrOffset adjIn (iN.val + 1) ≤ (qInBuckPairs Q_dir hn hm).length := by
      rw [← csrOffset_adjFromPairs_full (qInBuckPairs Q_dir hn hm)]
      exact csrOffset_mono adjIn (Nat.succ_le_of_lt iN.isLt)
    rw [length_qInBuckPairs] at h2
    dsimp only [p0, iN] at h1 h2 hlen_adj ⊢; omega
  -- Distinct incoming quotient arcs at `i` belong to distinct cactus cycles.
  have hcyc_inj : ∀ (q₁ q₂ : Fin Q_dir.m), Q_dir.dst q₁ = i → Q_dir.dst q₂ = i →
      cactusCycId h2Q htriv T q₁ = cactusCycId h2Q htriv T q₂ → q₁ = q₂ := by
    intro q₁ q₂ hd1 hd2 hceq
    let b := cactusCycId h2Q htriv T q₁
    have hb_nt : ¬T.IsTreeEdge b := cactusCycId_not_treeEdge h2Q htriv T q₁
    have hi_cyc : i ∈ cactusCycVerts h2Q htriv T b :=
      mem_cactusCycVerts_of_inc h2Q htriv T q₁ i (Or.inr hd1)
    obtain ⟨qo, qi, _, _, _, hso, hdi, huniq⟩ :=
      cactusCycVerts_unique_in_out hscQ htriv T hb_nt hi_cyc
    have h1 : q₁ = qi := (huniq q₁ rfl (Or.inr hd1)).resolve_left fun h =>
      hnl qo (hso.trans (h ▸ hd1).symm)
    have h2 : q₂ = qi := (huniq q₂ hceq.symm (Or.inr hd2)).resolve_left fun h =>
      hnl qo (hso.trans (h ▸ hd2).symm)
    exact h1.trans h2.symm
  have hgo : ∀ (rem r : ℕ) (t : Memory.State) (hr : r + rem = qins.length),
      t.frontier = s.frontier →
      (∀ k (hk : k < r),
        t.mem (tmpInB + (cactusCycId h2Q htriv T (qins[k]'(by omega))).val) =
          (qins[k]'(by omega)).val) →
      (∀ a, a < tmpInB ∨ tmpInB + Q_dir.m ≤ a → t.mem a = s.mem a) →
      let prog := iterate markInCycStep env rem (p0 + r)
      let t' := (Memory.spec 0).clientState t prog
      iterationSafe markInCycStep markInCycSafe w env rem (p0 + r) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 3 * rem ∧
      t'.frontier = s.frontier ∧
      (∀ k (hk : k < qins.length),
        t'.mem (tmpInB + (cactusCycId h2Q htriv T (qins[k]'hk)).val) = (qins[k]'hk).val) ∧
      (∀ a, a < tmpInB ∨ tmpInB + Q_dir.m ≤ a → t'.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro r t hr hfr_t hdone hout
      obtain ⟨hmc0, hst0⟩ := iterate_zero_state_cost markInCycStep env (p0 + r) t
      exact ⟨trivial, validHistory_pure _ _ _, by omega, hst0.symm ▸ hfr_t,
        fun k hk => hst0.symm ▸ hdone k (by omega), fun a ha => hst0.symm ▸ hout a ha⟩
    | succ rem ih =>
      intro r t hr hfr_t hdone hout
      have hr_lt : r < qins.length := by omega
      have hr_adj : r < (adjIn iN).length := by omega
      set q := qins[r]'hr_lt
      have hq_val : ((adjIn iN)[r]'hr_adj).val = q.val := by
        have hget : (adjIn iN)[r]'hr_adj =
            (qins.map (fun x => ⟨x.val, lt_of_lt_of_le x.isLt hm⟩))[r]'(by
              rw [← hadj_eq]; exact hr_adj) := by simp only [hadj_eq, qins]
        rw [hget, List.getElem_map]
      have hq_m : t.mem (qInElemB + (p0 + r)) = q.val := by
        rw [hout _ (Or.inl (by omega)), ← hq_val, ← Nat.add_assoc]; exact hcsr.2 iN r hr_adj
      set b := cactusCycId h2Q htriv T q
      have hb_lt : b.val < Q_dir.m := b.isLt
      have hb_m : t.mem (cycIdB + q.val) = b.val := by
        rw [hout _ (Or.inl (by have := q.isLt; omega))]; exact hcyc q
      have hsafe1 : markInCycSafe w (env, p0 + r) t := by
        dsimp only [markInCycSafe, env]; rw [hq_m, hb_m]
        have := q.isLt
        exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega)⟩
      set t1 : Memory.State := ⟨Function.update t.mem (tmpInB + b.val) q.val, t.frontier⟩
      have hres1 : (Memory.spec 0).clientResult t (markInCycStep (env, p0 + r)) = p0 + (r + 1) := by
        unfold markInCycStep
        rw [clientResult_bind_read, hq_m, clientResult_bind_read, hb_m, clientResult_bind_write,
          clientResult_pure]; omega
      have hst1 : (Memory.spec 0).clientState t (markInCycStep (env, p0 + r)) = t1 := by
        unfold markInCycStep
        rw [clientState_bind_read, hq_m, clientState_bind_read, hb_m, clientState_bind_write,
          clientState_pure]
      have hvh1 : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (markInCycStep (env, p0 + r))) := by
        unfold markInCycStep
        have := q.isLt
        refine validHistory_read_bind (by omega) ?_; rw [hq_m]
        refine validHistory_read_bind (by omega) ?_; rw [hb_m]
        exact validHistory_write_bind (by omega) (hfit.of_le (by omega)) (validHistory_pure _ _ _)
      have hmc1 : memoryCost (markInCycStep (env, p0 + r)) t ≤ 3 := by
        unfold markInCycStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hq_m,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hb_m,
          memoryCost_bind', memoryCost_write, memoryCost_pure]
      have hdone1 : ∀ k (hk : k < r + 1),
          t1.mem (tmpInB + (cactusCycId h2Q htriv T (qins[k]'(by omega))).val) =
            (qins[k]'(by omega)).val := by
        intro k hk
        by_cases hkr : k = r
        · subst hkr; dsimp only [t1]; exact Function.update_self _ _ _
        · have hqk_dst : Q_dir.dst (qins[k]'(by omega)) = i :=
            (mem_compQInOf_iff Q_dir i _).mp (List.getElem_mem (l := qins) (by omega))
          have hq_dst : Q_dir.dst q = i := (mem_compQInOf_iff Q_dir i q).mp (List.getElem_mem hr_lt)
          have hne_q : qins[k]'(by omega) ≠ q := fun h =>
            hkr (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (compQInOf_nodup Q_dir i))
              (a₁ := ⟨k, by change k < qins.length; omega⟩) (a₂ := ⟨r, hr_lt⟩) h))
          have hne_b : cactusCycId h2Q htriv T (qins[k]'(by omega)) ≠ b := fun h =>
            hne_q (hcyc_inj _ q hqk_dst hq_dst h)
          dsimp only [t1]
          rw [Function.update_of_ne (fun h => hne_b (Fin.ext (by omega)))]
          exact hdone k (by omega)
      have hout1 : ∀ a, a < tmpInB ∨ tmpInB + Q_dir.m ≤ a → t1.mem a = s.mem a := fun a ha => by
        dsimp only [t1]
        rw [Function.update_of_ne (by rcases ha with h | h <;> omega)]
        exact hout a ha
      have hih := ih (r + 1) t1 (by omega) hfr_t hdone1 hout1
      obtain ⟨hs, hvh, hmc, hst⟩ :=
        iterate_succ_local_combine hsafe1 hvh1 hmc1 hres1 hst1 hih.1 hih.2.1 hih.2.2.1
      exact ⟨hs, hvh, by omega, by rw [hst]; exact hih.2.2.2⟩
  have hres := hgo qins.length 0 s (Nat.zero_add _) rfl (fun _ hk => by omega) (fun _ _ => rfl)
  refine ⟨by simpa [markInCycProg] using hres.1, by simpa [markInCycProg] using hres.2.1,
    by simpa [markInCycProg] using hres.2.2.1, by simpa [markInCycProg] using hres.2.2.2.1,
    ?_, by simpa [markInCycProg] using hres.2.2.2.2.2⟩
  intro qo hso
  set qi := matchQIn hscQ htriv T qo hso
  have hm_qi := matchQIn_spec hscQ htriv T qo hso
  have hmem : qi ∈ qins := (mem_compQInOf_iff Q_dir i qi).mpr hm_qi.2.2.1
  obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hmem
  have h1 := hres.2.2.2.2.1 k hk
  rw [hke] at h1
  have hceq : cactusCycId h2Q htriv T qi = cactusCycId h2Q htriv T qo := hm_qi.2.1
  rw [hceq] at h1
  exact h1

/-! ### Subprogram 10: Emit shortcut arcs and cycle IDs (`emitScArcsProg`) -/

/-- Emit one shortcut arc for `q_out = qOutElemB[p]` into `locPairB[2*wIdx .. 2*wIdx+1]` and
record its cycle ID in `scCycB[r]`. -/
def emitScArcsStep :
    (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ)) →
      Memory.Prog (ℕ × (ℕ × ℕ))
  | (((((qOutElemB, cycIdB), (tmpInB, edgeMapB)), ((hPairB, locIdB), (locPairB, scCycB)))),
      (p, (r, wIdx))) => do
    let qo ← Memory.read (qOutElemB + p)
    let b ← Memory.read (cycIdB + qo)
    let qi ← Memory.read (tmpInB + b)
    let eo ← Memory.read (edgeMapB + qo)
    let ei ← Memory.read (edgeMapB + qi)
    let u ← Memory.read (hPairB + eo + eo)
    let v ← Memory.read (hPairB + ei + ei + 1)
    let lu ← Memory.read (locIdB + u)
    let lv ← Memory.read (locIdB + v)
    Memory.write (locPairB + wIdx + wIdx) lu
    Memory.write (locPairB + wIdx + wIdx + 1) lv
    Memory.write (scCycB + r) b
    pure (p + 1, (r + 1, wIdx + 1))

/-- Realization precondition for `emitScArcsStep`. -/
@[expose] def emitScArcsSafe (w : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ)))
    (s : Memory.State) : Prop :=
  let (((((qOutElemB, cycIdB), (tmpInB, edgeMapB)), ((hPairB, locIdB), (locPairB, scCycB)))),
      (p, (r, wIdx))) := d
  let qo := s.mem (qOutElemB + p)
  let b := s.mem (cycIdB + qo)
  let qi := s.mem (tmpInB + b)
  let eo := s.mem (edgeMapB + qo)
  let ei := s.mem (edgeMapB + qi)
  let u := s.mem (hPairB + eo + eo)
  let v := s.mem (hPairB + ei + ei + 1)
  Fits w (qOutElemB + p) ∧ Fits w (cycIdB + qo) ∧ Fits w (tmpInB + b) ∧
  Fits w (edgeMapB + qo) ∧ Fits w (edgeMapB + qi) ∧ Fits w (hPairB + 2 * eo) ∧
  Fits w (hPairB + 2 * ei + 1) ∧ Fits w (locIdB + u) ∧ Fits w (locIdB + v) ∧
  Fits w (locPairB + 2 * wIdx + 1) ∧ Fits w (scCycB + r) ∧
  Fits w (p + 1) ∧ Fits w (r + 1) ∧ Fits w (wIdx + 1)

theorem emitScArcsStep_realizes :
    Realizes .exact emitScArcsStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ))) emitScArcsSafe (fun _ _ => 0) := by
  unfold emitScArcsStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨⟨qoB, cB⟩, ⟨tiB, emB⟩⟩, ⟨⟨hB, liB⟩, ⟨lpB, scB⟩⟩⟩, ⟨p, ⟨r, wi⟩⟩⟩
    dsimp only [emitScArcsSafe] at h ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
    first
    | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
    | exact h6.of_le (by omega) | exact h7.of_le (by omega)
    | exact h8 | exact h9 | exact h10.of_le (by omega) | exact h11
    | exact h12 | exact h13)

/-- Standalone loop wrapper for `emitScArcsStep`. -/
@[expose] def emitScArcsProg :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) →
      Memory.Prog (ℕ × (ℕ × ℕ))
  | (env, (p0, (mInt, mSc))) => iterate emitScArcsStep env mSc (p0, (0, mInt))

theorem emitScArcsProg_realizes :
    Realizes .exact emitScArcsProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d s =>
        iterationSafe emitScArcsStep emitScArcsSafe w d.1 d.2.2.2 (d.2.1, (0, d.2.2.1)) s)
      (fun _ _ => 0) := by
  unfold emitScArcsProg
  realize [emitScArcsStep_realizes]
  rcases d with ⟨⟨⟨⟨qoB, cB⟩, ⟨tiB, emB⟩⟩, ⟨⟨hB, liB⟩, ⟨lpB, scB⟩⟩⟩, ⟨p0, ⟨mInt, mSc⟩⟩⟩
  refine iterationSafe_map (step := emitScArcsStep) (safe := emitScArcsSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

theorem emitScArcs_spec {H_dir : MultiDigraph} {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e}
    {Q_dir : MultiDigraph} {comp : Fin H_dir.n → Fin Q_dir.n}
    {edgeMap : Fin Q_dir.m → Fin H_dir.m}
    (hQ : IsQuotientGraph H_dir hnl Q_dir comp edgeMap) (hscH : H_dir.IsStronglyConnected)
    (T : DFSTree (Q_dir.toMultiGraph hQ.no_loop)) {N : ℕ} (hn : Q_dir.n ≤ N) (hm : Q_dir.m ≤ N)
    (i : Fin Q_dir.n)
    {w qOutOffB qOutElemB cycIdB tmpInB edgeMapB hPairB locIdB locPairB scCycB : ℕ}
    (hd_qo : qOutElemB + Q_dir.m ≤ locPairB) (hd_c : cycIdB + Q_dir.m ≤ locPairB)
    (hd_ti : tmpInB + Q_dir.m ≤ locPairB) (hd_em : edgeMapB + Q_dir.m ≤ locPairB)
    (hd_hp : hPairB + 2 * H_dir.m ≤ locPairB) (hd_li : locIdB + H_dir.n ≤ locPairB)
    (hd_sc : locPairB + 2 * (H_dir.m + Q_dir.m) ≤ scCycB)
    (hfit : Fits w (max (scCycB + Q_dir.m + 1) (max H_dir.n (H_dir.m + Q_dir.m) + 1)))
    {s : Memory.State} (hfr : scCycB + Q_dir.m ≤ s.frontier)
    (hcsr : CSRAt (adjFromPairs N (qOutBuckPairs Q_dir hn hm)) qOutOffB qOutElemB s.mem)
    (hcyc : ∀ q : Fin Q_dir.m,
      s.mem (cycIdB + q.val) =
        (cactusCycId (isTwoEdgeConnected_toMultiGraph hQ.no_loop (hQ.stronglyConnected hscH))
          (hQ.threeEdgeConn_trivial hscH) T q).val)
    (htmp : ∀ (qo : Fin Q_dir.m) (hso : Q_dir.src qo = i),
      s.mem (tmpInB +
        (cactusCycId (isTwoEdgeConnected_toMultiGraph hQ.no_loop (hQ.stronglyConnected hscH))
          (hQ.threeEdgeConn_trivial hscH) T qo).val) =
        (matchQIn (hQ.stronglyConnected hscH) (hQ.threeEdgeConn_trivial hscH) T qo hso).val)
    (hem : ∀ q : Fin Q_dir.m, s.mem (edgeMapB + q.val) = (edgeMap q).val)
    (hhp : MultiPairsAt H_dir hPairB s.mem)
    (hloc : ∀ x : Fin H_dir.n, s.mem (locIdB + x.val) = (compVertsOf H_dir comp (comp x)).idxOf x) :
    let hscQ := hQ.stronglyConnected hscH
    let h2Q := isTwoEdgeConnected_toMultiGraph hQ.no_loop hscQ
    let htriv := hQ.threeEdgeConn_trivial hscH
    let adjOut := adjFromPairs N (qOutBuckPairs Q_dir hn hm)
    let p0 := csrOffset adjOut i.val
    let ints := compIntEdgesOf H_dir comp i
    let qouts := compQOutOf Q_dir i
    let L := localDigraphOf hQ hscH T i
    let env := (((qOutElemB, cycIdB), (tmpInB, edgeMapB)), ((hPairB, locIdB), (locPairB, scCycB)))
    let prog := emitScArcsProg (env, (p0, (ints.length, qouts.length)))
    let t := (Memory.spec 0).clientState s prog
    iterationSafe emitScArcsStep emitScArcsSafe w env qouts.length (p0, (0, ints.length)) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 12 * qouts.length ∧
    t.frontier = s.frontier ∧
    (∀ r (hr : r < qouts.length),
      t.mem (locPairB + (ints.length + r) + (ints.length + r)) =
        (L.src ⟨ints.length + r, by
          change ints.length + r < ints.length + qouts.length; omega⟩).val ∧
      t.mem (locPairB + (ints.length + r) + (ints.length + r) + 1) =
        (L.dst ⟨ints.length + r, by
          change ints.length + r < ints.length + qouts.length; omega⟩).val ∧
      t.mem (scCycB + r) = (cactusCycId h2Q htriv T (qouts[r]'hr)).val) ∧
    (∀ a, (a < locPairB + 2 * ints.length ∨ locPairB + 2 * (ints.length + qouts.length) ≤ a) →
      (a < scCycB ∨ scCycB + qouts.length ≤ a) → t.mem a = s.mem a) := by
  let hscQ := hQ.stronglyConnected hscH
  let h2Q := isTwoEdgeConnected_toMultiGraph hQ.no_loop hscQ
  let htriv := hQ.threeEdgeConn_trivial hscH
  let adjOut := adjFromPairs N (qOutBuckPairs Q_dir hn hm)
  let iN : Fin N := ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
  have hadj_eq : adjOut iN =
      (compQOutOf Q_dir i).map (fun q => ⟨q.val, lt_of_lt_of_le q.isLt hm⟩) :=
    adjFromPairs_qOutBuckPairs Q_dir hn hm i
  set ints := compIntEdgesOf H_dir comp i
  set qouts := compQOutOf Q_dir i
  let p0 := csrOffset adjOut i.val
  let L := localDigraphOf hQ hscH T i
  let env := (((qOutElemB, cycIdB), (tmpInB, edgeMapB)), ((hPairB, locIdB), (locPairB, scCycB)))
  have hints_le : ints.length ≤ H_dir.m := by
    exact compIntEdgesOf_length_le H_dir comp i
  have hlen_adj : (adjOut iN).length = qouts.length := by rw [hadj_eq, List.length_map]
  have hp0_end : p0 + qouts.length ≤ Q_dir.m := by
    have h1 := csrOffset_succ adjOut iN.isLt
    have h2 : csrOffset adjOut (iN.val + 1) ≤ (qOutBuckPairs Q_dir hn hm).length := by
      rw [← csrOffset_adjFromPairs_full (qOutBuckPairs Q_dir hn hm)]
      exact csrOffset_mono adjOut (Nat.succ_le_of_lt iN.isLt)
    rw [length_qOutBuckPairs] at h2
    dsimp only [p0, iN] at h1 h2 hlen_adj ⊢; omega
  have hgo : ∀ (rem r : ℕ) (t : Memory.State) (hr : r + rem = qouts.length),
      t.frontier = s.frontier →
      (∀ k (hk : k < r),
        t.mem (locPairB + (ints.length + k) + (ints.length + k)) =
          (L.src ⟨ints.length + k, by
            change ints.length + k < ints.length + qouts.length; omega⟩).val ∧
        t.mem (locPairB + (ints.length + k) + (ints.length + k) + 1) =
          (L.dst ⟨ints.length + k, by
            change ints.length + k < ints.length + qouts.length; omega⟩).val ∧
        t.mem (scCycB + k) = (cactusCycId h2Q htriv T (qouts[k]'(by omega))).val) →
      (∀ a, (a < locPairB + 2 * ints.length ∨ locPairB + 2 * (ints.length + qouts.length) ≤ a) →
        (a < scCycB ∨ scCycB + qouts.length ≤ a) → t.mem a = s.mem a) →
      let prog := iterate emitScArcsStep env rem (p0 + r, (r, ints.length + r))
      let t' := (Memory.spec 0).clientState t prog
      iterationSafe emitScArcsStep emitScArcsSafe w env rem (p0 + r, (r, ints.length + r)) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 12 * rem ∧
      t'.frontier = s.frontier ∧
      (∀ k (hk : k < qouts.length),
        t'.mem (locPairB + (ints.length + k) + (ints.length + k)) =
          (L.src ⟨ints.length + k, by
            change ints.length + k < ints.length + qouts.length; omega⟩).val ∧
        t'.mem (locPairB + (ints.length + k) + (ints.length + k) + 1) =
          (L.dst ⟨ints.length + k, by
            change ints.length + k < ints.length + qouts.length; omega⟩).val ∧
        t'.mem (scCycB + k) = (cactusCycId h2Q htriv T (qouts[k]'hk)).val) ∧
      (∀ a, (a < locPairB + 2 * ints.length ∨ locPairB + 2 * (ints.length + qouts.length) ≤ a) →
        (a < scCycB ∨ scCycB + qouts.length ≤ a) → t'.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro r t hr hfr_t hdone hout
      obtain ⟨hmc0, hst0⟩ :=
        iterate_zero_state_cost emitScArcsStep env (p0 + r, (r, ints.length + r)) t
      exact ⟨trivial, validHistory_pure _ _ _, by omega, hst0.symm ▸ hfr_t,
        fun k hk => hst0.symm ▸ hdone k (by omega), fun a ha1 ha2 => hst0.symm ▸ hout a ha1 ha2⟩
    | succ rem ih =>
      intro r t hr hfr_t hdone hout
      have hr_lt : r < qouts.length := by omega
      have hr_adj : r < (adjOut iN).length := by omega
      set qo := qouts[r]'hr_lt
      have hso : Q_dir.src qo = i := (mem_compQOutOf_iff Q_dir i qo).mp (List.getElem_mem hr_lt)
      set b := cactusCycId h2Q htriv T qo
      have hb_lt : b.val < Q_dir.m := b.isLt
      set qi := matchQIn hscQ htriv T qo hso
      have hdi : Q_dir.dst qi = i := (matchQIn_spec hscQ htriv T qo hso).2.2.1
      set eo := edgeMap qo
      set ei := edgeMap qi
      have hcomp_u : comp (H_dir.src eo) = i := (hQ.src_eq qo).symm.trans hso
      have hcomp_v : comp (H_dir.dst ei) = i := (hQ.dst_eq qi).symm.trans hdi
      have hqo_val : ((adjOut iN)[r]'hr_adj).val = qo.val := by
        have hget : (adjOut iN)[r]'hr_adj =
            (qouts.map (fun x => ⟨x.val, lt_of_lt_of_le x.isLt hm⟩))[r]'(by
              rw [← hadj_eq]; exact hr_adj) := by simp only [hadj_eq, qouts]
        rw [hget, List.getElem_map]
      have hout_lt : ∀ a, a < locPairB → t.mem a = s.mem a := fun a ha =>
        hout a (Or.inl (by omega)) (Or.inl (by omega))
      have hqo_m : t.mem (qOutElemB + (p0 + r)) = qo.val := by
        rw [hout_lt _ (by omega), ← hqo_val, ← Nat.add_assoc]; exact hcsr.2 iN r hr_adj
      have hb_m : t.mem (cycIdB + qo.val) = b.val := by
        rw [hout_lt _ (by have := qo.isLt; omega)]; exact hcyc qo
      have hqi_m : t.mem (tmpInB + b.val) = qi.val := by
        rw [hout_lt _ (by omega)]; exact htmp qo hso
      have heo_m : t.mem (edgeMapB + qo.val) = eo.val := by
        rw [hout_lt _ (by have := qo.isLt; omega)]; exact hem qo
      have hei_m : t.mem (edgeMapB + qi.val) = ei.val := by
        rw [hout_lt _ (by have := qi.isLt; omega)]; exact hem qi
      have hu_m : t.mem (hPairB + eo.val + eo.val) = (H_dir.src eo).val :=
        (hout_lt _ (by have := eo.isLt; omega)).trans (hhp eo).1
      have hv_m : t.mem (hPairB + ei.val + ei.val + 1) = (H_dir.dst ei).val :=
        (hout_lt _ (by have := ei.isLt; omega)).trans (hhp ei).2
      have hlu_m : t.mem (locIdB + (H_dir.src eo).val) =
          (compVertsOf H_dir comp i).idxOf (H_dir.src eo) := by
        rw [hout_lt _ (by have := (H_dir.src eo).isLt; omega), hloc, hcomp_u]
      have hlv_m : t.mem (locIdB + (H_dir.dst ei).val) =
          (compVertsOf H_dir comp i).idxOf (H_dir.dst ei) := by
        rw [hout_lt _ (by have := (H_dir.dst ei).isLt; omega), hloc, hcomp_v]
      have hlu_eq : (compVertsOf H_dir comp i).idxOf (H_dir.src eo) =
          (L.src ⟨ints.length + r, by
            change ints.length + r < ints.length + qouts.length; omega⟩).val :=
        (localDigraphOf_src_sc hQ hscH T i hr_lt _).symm
      have hlv_eq : (compVertsOf H_dir comp i).idxOf (H_dir.dst ei) =
          (L.dst ⟨ints.length + r, by
            change ints.length + r < ints.length + qouts.length; omega⟩).val :=
        (localDigraphOf_dst_sc hQ hscH T i hr_lt _).symm
      have hlu_lt : (compVertsOf H_dir comp i).idxOf (H_dir.src eo) < H_dir.n := by
        have h1 : (compVertsOf H_dir comp i).idxOf (H_dir.src eo) <
            (compVertsOf H_dir comp i).length :=
          List.idxOf_lt_length_of_mem ((mem_compVertsOf_iff H_dir comp i _).mpr hcomp_u)
        have h2 := compVertsOf_length_le H_dir comp i
        omega
      have hlv_lt : (compVertsOf H_dir comp i).idxOf (H_dir.dst ei) < H_dir.n := by
        have h1 : (compVertsOf H_dir comp i).idxOf (H_dir.dst ei) <
            (compVertsOf H_dir comp i).length :=
          List.idxOf_lt_length_of_mem ((mem_compVertsOf_iff H_dir comp i _).mpr hcomp_v)
        have h2 := compVertsOf_length_le H_dir comp i
        omega
      have hsafe1 : emitScArcsSafe w (env, (p0 + r, (r, ints.length + r))) t := by
        dsimp only [emitScArcsSafe, env]
        rw [hqo_m, hb_m, hqi_m, heo_m, hei_m, hu_m, hv_m]
        have := qo.isLt; have := qi.isLt; have := eo.isLt; have := ei.isLt
        have := (H_dir.src eo).isLt; have := (H_dir.dst ei).isLt
        exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by omega)⟩
      set m1 := Function.update
        (Function.update
          (Function.update t.mem (locPairB + (ints.length + r) + (ints.length + r))
            ((compVertsOf H_dir comp i).idxOf (H_dir.src eo)))
          (locPairB + (ints.length + r) + (ints.length + r) + 1)
          ((compVertsOf H_dir comp i).idxOf (H_dir.dst ei)))
        (scCycB + r) b.val
      set t1 : Memory.State := ⟨m1, t.frontier⟩
      have hres1 : (Memory.spec 0).clientResult t
          (emitScArcsStep (env, (p0 + r, (r, ints.length + r)))) =
          (p0 + (r + 1), (r + 1, ints.length + (r + 1))) := by
        unfold emitScArcsStep
        rw [clientResult_bind_read, hqo_m, clientResult_bind_read, hb_m,
          clientResult_bind_read, hqi_m, clientResult_bind_read, heo_m,
          clientResult_bind_read, hei_m, clientResult_bind_read, hu_m,
          clientResult_bind_read, hv_m, clientResult_bind_read, hlu_m,
          clientResult_bind_read, hlv_m, clientResult_bind_write, clientResult_bind_write,
          clientResult_bind_write, clientResult_pure]
        simp only [Nat.add_assoc]
      have hst1 : (Memory.spec 0).clientState t
          (emitScArcsStep (env, (p0 + r, (r, ints.length + r)))) = t1 := by
        unfold emitScArcsStep
        rw [clientState_bind_read, hqo_m, clientState_bind_read, hb_m,
          clientState_bind_read, hqi_m, clientState_bind_read, heo_m,
          clientState_bind_read, hei_m, clientState_bind_read, hu_m,
          clientState_bind_read, hv_m, clientState_bind_read, hlu_m,
          clientState_bind_read, hlv_m, clientState_bind_write, clientState_bind_write,
          clientState_bind_write, clientState_pure]
      have hvh1 : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t
            (emitScArcsStep (env, (p0 + r, (r, ints.length + r))))) := by
        unfold emitScArcsStep
        have := qo.isLt; have := qi.isLt; have := eo.isLt; have := ei.isLt
        have := (H_dir.src eo).isLt; have := (H_dir.dst ei).isLt
        refine validHistory_read_bind (by omega) ?_; rw [hqo_m]
        refine validHistory_read_bind (by omega) ?_; rw [hb_m]
        refine validHistory_read_bind (by omega) ?_; rw [hqi_m]
        refine validHistory_read_bind (by omega) ?_; rw [heo_m]
        refine validHistory_read_bind (by omega) ?_; rw [hei_m]
        refine validHistory_read_bind (by omega) ?_; rw [hu_m]
        refine validHistory_read_bind (by omega) ?_; rw [hv_m]
        refine validHistory_read_bind (by omega) ?_; rw [hlu_m]
        refine validHistory_read_bind (by omega) ?_; rw [hlv_m]
        exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
          (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
            (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
              (validHistory_pure _ _ _)))
      have hmc1 : memoryCost (emitScArcsStep (env, (p0 + r, (r, ints.length + r)))) t ≤ 12 := by
        unfold emitScArcsStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hqo_m,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hb_m,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hqi_m,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, heo_m,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hei_m,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_m,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_m,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hlu_m,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hlv_m,
          memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_bind', memoryCost_write, memoryCost_pure]
      have hdone1 : ∀ k (hk : k < r + 1),
          t1.mem (locPairB + (ints.length + k) + (ints.length + k)) =
            (L.src ⟨ints.length + k, by
              change ints.length + k < ints.length + qouts.length; omega⟩).val ∧
          t1.mem (locPairB + (ints.length + k) + (ints.length + k) + 1) =
            (L.dst ⟨ints.length + k, by
              change ints.length + k < ints.length + qouts.length; omega⟩).val ∧
          t1.mem (scCycB + k) = (cactusCycId h2Q htriv T (qouts[k]'(by omega))).val := by
        intro k hk
        by_cases hkr : k = r
        · subst hkr; dsimp only [t1, m1]
          exact ⟨by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_self, hlu_eq],
            by rw [Function.update_of_ne (by omega), Function.update_self, hlv_eq],
            by rw [Function.update_self]⟩
        · dsimp only [t1, m1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
          exact hdone k (by omega)
      have hout1 : ∀ a,
          (a < locPairB + 2 * ints.length ∨ locPairB + 2 * (ints.length + qouts.length) ≤ a) →
          (a < scCycB ∨ scCycB + qouts.length ≤ a) → t1.mem a = s.mem a := fun a ha1 ha2 => by
        dsimp only [t1, m1]
        rw [Function.update_of_ne (by rcases ha2 with h | h <;> omega),
          Function.update_of_ne (by rcases ha1 with h | h <;> omega),
          Function.update_of_ne (by rcases ha1 with h | h <;> omega)]
        exact hout a ha1 ha2
      have hih := ih (r + 1) t1 (by omega) hfr_t hdone1 hout1
      obtain ⟨hs, hvh, hmc, hst⟩ :=
        iterate_succ_local_combine hsafe1 hvh1 hmc1 hres1 hst1 hih.1 hih.2.1 hih.2.2.1
      exact ⟨hs, hvh, by omega, by rw [hst]; exact hih.2.2.2⟩
  simpa [emitScArcsProg] using hgo qouts.length 0 s (Nat.zero_add _) rfl (fun _ hk => by omega)
    (fun _ _ _ => rfl)

end Papers.arxiv_2605_13074
