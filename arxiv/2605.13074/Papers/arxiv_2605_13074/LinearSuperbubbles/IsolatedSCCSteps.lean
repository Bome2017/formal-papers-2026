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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.IsolatedSCCSpec
public import Papers.arxiv_2605_13074.LinearSuperbubbles.ThreeECCProg
public import Papers.arxiv_2605_13074.LinearSuperbubbles.FeedbackArcProg
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Engine 3c Word-RAM Steps (Phases 1–3 & 5): Split Graph, Quotient Cactus, Cycle IDs, Sink Cycle

Implements and certifies the linear-time Word-RAM subprograms for Engine 3c
(`isolatedSCCWitnessProg`, `lem:linear-superbubbles`, `main.tex:704-707`):

* `Papers.«arxiv-2605.13074».findAnyOneProg`: `O(len)` scan for an index `i < len` with
  `arrB[i] = 1` (reused in both Phase 1 global feedback-arc detection and Phase 4 local shortcut
  feedback-arc detection).
* `Papers.«arxiv-2605.13074».emitSplitBlackProg`, `Papers.«arxiv-2605.13074».emitSplitGreyProg`:
  `O(k + mC)` emission of `splitDigraph M` / `splitGraph M` pairs.
* `Papers.«arxiv-2605.13074».emitQuotPairsProg`: `O(H.m)` extraction of the 3-ECC quotient
  directed multigraph `Q_dir` (`IsQuotientGraph`) and `edgeMapB`.
* `Papers.«arxiv-2605.13074».labelCactusCycProg`: `O(Q.n + Q.m)` DFS-tree cactus cycle labeling
  (`cycIdB[q] = (cactusCycId h2Q htriv T q).val`).
* `Papers.«arxiv-2605.13074».findSinkCycProg`: `O(Q.m)` selection of a sink cactus cycle `b*`
  maximizing `T.tin (T.hiEp b)` among `{b | ¬T.IsTreeEdge b ∧ ptr (T.hiEp b) = b}`.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Pure `MultiDigraph` and quotient cactus constructions -/

/-- Construct a `MultiDigraph` on `Fin k` directly from an explicit arc pair list. -/
@[expose] def multiDigraphOfPairs (k : ℕ) (pairs : List (Fin k × Fin k)) : MultiDigraph where
  n := k
  m := pairs.length
  src e := (pairs[e.val]'e.isLt).1
  dst e := (pairs[e.val]'e.isLt).2

theorem multiPairsAt_multiDigraphOfPairs_iff {k : ℕ} (pairs : List (Fin k × Fin k))
    (pairB : ℕ) (mem : ℕ → ℕ) :
    MultiPairsAt (multiDigraphOfPairs k pairs) pairB mem ↔ PairsAt pairs pairB mem := by
  constructor
  · intro h q hq; exact h ⟨q, hq⟩
  · intro h e; exact h e.val e.isLt

theorem edgeAll_multiDigraphOfPairs_iff {k : ℕ} (pairs : List (Fin k × Fin k)) (a b : Fin k) :
    (multiDigraphOfPairs k pairs).EdgeAll a b ↔ (a, b) ∈ pairs := by
  constructor
  · rintro ⟨e, hs, hd⟩
    have hEq : pairs[e.val]'e.isLt = (a, b) := Prod.ext hs hd
    exact hEq ▸ List.getElem_mem e.isLt
  · intro hmem
    obtain ⟨q, hq, hqe⟩ := List.getElem_of_mem hmem
    exact ⟨⟨q, hq⟩, congrArg Prod.fst hqe, congrArg Prod.snd hqe⟩

/-- Every strongly connected `MultiDigraph` with at least 2 vertices has at least `M.n` arcs. -/
theorem n_le_m_of_stronglyConnected {M : MultiDigraph} (hn : 2 ≤ M.n)
    (hsc : M.IsStronglyConnected) : M.n ≤ M.m := by
  classical
  have hout : ∀ v : Fin M.n, ∃ e : Fin M.m, M.src e = v := fun v => by
    let w : Fin M.n := if v.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne : v ≠ w := fun h => by
      have hv := congrArg Fin.val h; dsimp only [w] at hv; split_ifs at hv <;> simp at hv <;> omega
    have htr : Relation.TransGen M.EdgeAll v w :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp (hsc v w)).resolve_left hne.symm
    obtain ⟨c, ⟨e, hs, _⟩, _⟩ := Relation.TransGen.head'_iff.mp htr
    exact ⟨e, hs⟩
  choose f hf using hout
  have hinj : Function.Injective f := fun u v h => by rw [← hf u, ← hf v, h]
  simpa using Fintype.card_le_of_injective f hinj

/-- Trivial 1-vertex, 0-edge quotient graph when `splitGraph M` is a single 3-ECC. -/
theorem isQuotientGraph_trivial {H_dir : MultiDigraph} {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e}
    (hn : 0 < H_dir.n) (comp : Fin H_dir.n → Fin 1)
    (heq : ∀ x y : Fin H_dir.n, comp x = comp y ↔ (H_dir.toMultiGraph hnl).ThreeEdgeConn x y) :
    IsQuotientGraph H_dir hnl ⟨1, 0, Fin.elim0, Fin.elim0⟩ comp Fin.elim0 where
  comp_eq_iff := heq
  comp_surj := fun i => ⟨⟨0, hn⟩, Subsingleton.elim _ i⟩
  edgeMap_inj := fun a => Fin.elim0 a
  edgeMap_range := fun e => by
    have hs : comp (H_dir.src e) = comp (H_dir.dst e) := Subsingleton.elim _ _
    exact ⟨fun h => absurd hs h, fun ⟨q, _⟩ => Fin.elim0 q⟩
  src_eq := fun q => Fin.elim0 q
  dst_eq := fun q => Fin.elim0 q

/-- List of inter-component edges of `H_dir` under component map `comp`. -/
@[expose] def quotEdgesOf (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) : List (Fin H_dir.m) :=
  (List.finRange H_dir.m).filter fun e => decide (comp (H_dir.src e) ≠ comp (H_dir.dst e))

/-- Concrete 3-ECC quotient `MultiDigraph` built from `quotEdgesOf H_dir comp`. -/
@[expose] def quotDigraphOf (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) : MultiDigraph where
  n := numC
  m := (quotEdgesOf H_dir comp).length
  src q := comp (H_dir.src ((quotEdgesOf H_dir comp)[q.val]'q.isLt))
  dst q := comp (H_dir.dst ((quotEdgesOf H_dir comp)[q.val]'q.isLt))

theorem quotDigraphOf_n (H_dir : MultiDigraph) {numC : ℕ} (comp : Fin H_dir.n → Fin numC) :
    (quotDigraphOf H_dir comp).n = numC := rfl

/-- Edge map `Fin (quotDigraphOf H_dir comp).m → Fin H_dir.m`. -/
@[expose] def quotEdgeMapOf (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) (q : Fin (quotDigraphOf H_dir comp).m) : Fin H_dir.m :=
  (quotEdgesOf H_dir comp)[q.val]'q.isLt

theorem quotEdgesOf_nodup (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) : (quotEdgesOf H_dir comp).Nodup :=
  (List.nodup_finRange H_dir.m).filter _

theorem quotEdgesOf_length_le (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) : (quotEdgesOf H_dir comp).length ≤ H_dir.m := by
  calc (quotEdgesOf H_dir comp).length ≤ (List.finRange H_dir.m).length :=
        List.length_filter_le _ _
    _ = H_dir.m := List.length_finRange

theorem isQuotientGraph_quotDigraphOf {H_dir : MultiDigraph}
    {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e} {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC)
    (heq : ∀ x y : Fin H_dir.n, comp x = comp y ↔ (H_dir.toMultiGraph hnl).ThreeEdgeConn x y)
    (hsurj : Function.Surjective comp) :
    IsQuotientGraph H_dir hnl (quotDigraphOf H_dir comp) comp (quotEdgeMapOf H_dir comp) where
  comp_eq_iff := heq
  comp_surj := hsurj
  edgeMap_inj := fun _ _ h =>
    (List.nodup_iff_injective_getElem.mp (quotEdgesOf_nodup H_dir comp)) h
  edgeMap_range := fun e => by
    constructor
    · intro hne
      have hmem : e ∈ quotEdgesOf H_dir comp :=
        List.mem_filter.mpr ⟨List.mem_finRange e, decide_eq_true hne⟩
      obtain ⟨idx, hidx, he⟩ := List.getElem_of_mem hmem
      exact ⟨⟨idx, hidx⟩, he⟩
    · rintro ⟨q, rfl⟩
      have hmem : quotEdgeMapOf H_dir comp q ∈ quotEdgesOf H_dir comp := List.getElem_mem q.isLt
      have hf := (List.mem_filter.mp hmem).2
      simp only [decide_eq_true_eq] at hf
      exact hf
  src_eq := fun _ => rfl
  dst_eq := fun _ => rfl

/-! ### Subprogram 1: `findAnyOneProg` (`O(len)` scan for a `1` entry) -/

/-- Scan `arrB[i]` and record `i` whenever `arrB[i] = 1`. -/
def findAnyOneStep : ℕ × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (arrB, (i, ans)) => do
    let v ← Memory.read (arrB + i)
    if v = 1 then pure (i + 1, i) else pure (i + 1, ans)

/-- Realization precondition for `findAnyOneStep`. -/
@[expose] def findAnyOneSafe (w : ℕ) (d : ℕ × (ℕ × ℕ)) (_s : Memory.State) : Prop :=
  Fits w (d.1 + d.2.1) ∧ Fits w (d.2.1 + 1) ∧ Fits w 1

theorem findAnyOneStep_realizes :
    Realizes .exact findAnyOneStep (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) findAnyOneSafe (fun _ _ => 0) := by
  unfold findAnyOneStep
  realize
  all_goals (
    rcases d with ⟨aB, ⟨i, ans⟩⟩
    dsimp only [findAnyOneSafe] at h ⊢
    first | exact h.1 | exact h.2.1 | exact h.2.2)

/-- Standalone zero-work loop wrapper scanning `arrB[0 .. len - 1]` for any `1` entry. -/
@[expose] def findAnyOneProg : (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (arrB, len) => iterate findAnyOneStep arrB len (0, len)

theorem findAnyOneProg_realizes :
    Realizes .exact findAnyOneProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe findAnyOneStep findAnyOneSafe w d.1 d.2 (0, d.2) s)
      (fun _ _ => 0) := by
  unfold findAnyOneProg
  realize [findAnyOneStep_realizes]
  rcases d with ⟨aB, len⟩
  refine iterationSafe_map (step := findAnyOneStep) (safe := findAnyOneSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

theorem findAnyOne_spec {w arrB len : ℕ} (hfit : Fits w (arrB + len + 1))
    {s : Memory.State} (hfr : arrB + len ≤ s.frontier) :
    let prog := findAnyOneProg (arrB, len)
    let ans := ((Memory.spec 0).clientResult s prog).2
    iterationSafe findAnyOneStep findAnyOneSafe w arrB len (0, len) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ len ∧
    (Memory.spec 0).clientState s prog = s ∧
    ans ≤ len ∧
    (ans < len → s.mem (arrB + ans) = 1) ∧
    (ans = len → ∀ i < len, s.mem (arrB + i) ≠ 1) := by
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  have hgo : ∀ (rem i ans : ℕ), i + rem = len → ans ≤ len →
      (ans < len → s.mem (arrB + ans) = 1) →
      (ans = len → ∀ j < i, s.mem (arrB + j) ≠ 1) →
      let prog := iterate findAnyOneStep arrB rem (i, ans)
      let res := ((Memory.spec 0).clientResult s prog).2
      iterationSafe findAnyOneStep findAnyOneSafe w arrB rem (i, ans) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      memoryCost prog s ≤ rem ∧
      (Memory.spec 0).clientState s prog = s ∧
      res ≤ len ∧
      (res < len → s.mem (arrB + res) = 1) ∧
      (res = len → ∀ j < len, s.mem (arrB + j) ≠ 1) := by
    intro rem
    induction rem with
    | zero =>
      intro i ans hi hans hlt heq
      refine ⟨trivial, validHistory_pure _ _ _, by simp [iterate, memoryCost_pure],
        by unfold iterate; rw [clientState_pure], by simpa [iterate, clientResult_pure] using hans,
        by simpa [iterate, clientResult_pure] using hlt,
        by intro h j hj; simp only [iterate, clientResult_pure] at h; exact heq h j (by omega)⟩
    | succ rem ih =>
      intro i ans hi hans hlt heq
      have hsafe1 : findAnyOneSafe w (arrB, (i, ans)) s := by
        dsimp only [findAnyOneSafe]; exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hf1⟩
      have hvh1 : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (findAnyOneStep (arrB, (i, ans)))) := by
        unfold findAnyOneStep
        refine validHistory_read_bind (by omega) ?_
        split_ifs <;> exact validHistory_pure _ _ _
      have hmc1 : memoryCost (findAnyOneStep (arrB, (i, ans))) s ≤ 1 := by
        unfold findAnyOneStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
        split_ifs <;> rw [memoryCost_pure]
      have hst1 : (Memory.spec 0).clientState s (findAnyOneStep (arrB, (i, ans))) = s := by
        unfold findAnyOneStep
        rw [clientState_bind_read]; split_ifs <;> rw [clientState_pure]
      set ans' := if s.mem (arrB + i) = 1 then i else ans
      have hres1 : (Memory.spec 0).clientResult s (findAnyOneStep (arrB, (i, ans))) =
          (i + 1, ans') := by
        unfold findAnyOneStep
        rw [clientResult_bind_read]; dsimp only [ans']
        split_ifs <;> rw [clientResult_pure]
      have hans' : ans' ≤ len := by dsimp only [ans']; split_ifs <;> omega
      have hlt' : ans' < len → s.mem (arrB + ans') = 1 := by
        dsimp only [ans']; split_ifs with h1
        · intro _; exact h1
        · exact hlt
      have heq' : ans' = len → ∀ j < i + 1, s.mem (arrB + j) ≠ 1 := by
        dsimp only [ans']; split_ifs with h1
        · intro h; omega
        · intro h j hj
          by_cases hji : j = i
          · subst hji; exact h1
          · exact heq h j (by omega)
      have hih := ih (i + 1) ans' (by omega) hans' hlt' heq'
      refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
        validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
        by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.2.2.2⟩
  exact hgo len 0 len (Nat.zero_add _) le_rfl (fun h => by omega) (fun _ _ hj => by omega)

/-! ### Subprogram 2: Emit `splitDigraph M` pairs (`emitSplitBlackProg`, `emitSplitGreyProg`) -/

/-- Emit black arc `(2*v, 2*v + 1)` at `hPairB + 2*v`. -/
def emitSplitBlackStep : ℕ × ℕ → Memory.Prog ℕ
  | (hPairB, v) => do
    Memory.write (hPairB + v + v) (v + v)
    Memory.write (hPairB + v + v + 1) (v + v + 1)
    pure (v + 1)

/-- Realization precondition for `emitSplitBlackStep`. -/
@[expose] def emitSplitBlackSafe (w : ℕ) (d : ℕ × ℕ) (_s : Memory.State) : Prop :=
  Fits w (d.1 + 2 * d.2 + 1)

theorem emitSplitBlackStep_realizes :
    Realizes .exact emitSplitBlackStep (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ)) emitSplitBlackSafe (fun _ _ => 0) := by
  unfold emitSplitBlackStep
  realize
  all_goals (
    rcases d with ⟨hB, v⟩
    dsimp only [emitSplitBlackSafe] at h ⊢
    exact h.of_le (by omega))

/-- Iterated pass emitting black split-graph arcs from non-feedback edges. -/
@[expose] def emitSplitBlackProg : (ℕ × ℕ) → Memory.Prog ℕ
  | (hPairB, k) => iterate emitSplitBlackStep hPairB k 0

theorem emitSplitBlackProg_realizes :
    Realizes .exact emitSplitBlackProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe emitSplitBlackStep emitSplitBlackSafe w d.1 d.2 0 s)
      (fun _ _ => 0) := by
  unfold emitSplitBlackProg
  realize [emitSplitBlackStep_realizes]
  rcases d with ⟨hB, k⟩
  refine iterationSafe_map (step := emitSplitBlackStep) (safe := emitSplitBlackSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

theorem emitSplitBlack_spec {w hPairB k : ℕ} (hfit : Fits w (hPairB + 2 * k + 1))
    {s : Memory.State} (hfr : hPairB + 2 * k ≤ s.frontier) :
    let prog := emitSplitBlackProg (hPairB, k)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe emitSplitBlackStep emitSplitBlackSafe w hPairB k 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 2 * k ∧
    t.frontier = s.frontier ∧
    (∀ v < k, t.mem (hPairB + v + v) = 2 * v ∧ t.mem (hPairB + v + v + 1) = 2 * v + 1) ∧
    (∀ a, a < hPairB ∨ hPairB + 2 * k ≤ a → t.mem a = s.mem a) := by
  have hgo : ∀ (rem v : ℕ) (t : Memory.State), v + rem = k → t.frontier = s.frontier →
      (∀ u < v, t.mem (hPairB + u + u) = 2 * u ∧ t.mem (hPairB + u + u + 1) = 2 * u + 1) →
      (∀ a, a < hPairB ∨ hPairB + 2 * k ≤ a → t.mem a = s.mem a) →
      let prog := iterate emitSplitBlackStep hPairB rem v
      let t' := (Memory.spec 0).clientState t prog
      iterationSafe emitSplitBlackStep emitSplitBlackSafe w hPairB rem v t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 2 * rem ∧
      t'.frontier = s.frontier ∧
      (∀ u < k, t'.mem (hPairB + u + u) = 2 * u ∧ t'.mem (hPairB + u + u + 1) = 2 * u + 1) ∧
      (∀ a, a < hPairB ∨ hPairB + 2 * k ≤ a → t'.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro v t hv hfr_t hdone hout
      refine ⟨trivial, validHistory_pure _ _ _, by simp [iterate, memoryCost_pure],
        by unfold iterate; rw [clientState_pure]; exact hfr_t,
        fun u hu => by unfold iterate; rw [clientState_pure]; exact hdone u (by omega),
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro v t hv hfr_t hdone hout
      have hsafe1 : emitSplitBlackSafe w (hPairB, v) t := hfit.of_le (by omega)
      set m1 := Function.update (Function.update t.mem (hPairB + v + v) (v + v))
        (hPairB + v + v + 1) (v + v + 1)
      set t1 : Memory.State := ⟨m1, t.frontier⟩
      have hres1 : (Memory.spec 0).clientResult t (emitSplitBlackStep (hPairB, v)) = v + 1 := by
        unfold emitSplitBlackStep
        rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure]
      have hst1 : (Memory.spec 0).clientState t (emitSplitBlackStep (hPairB, v)) = t1 := by
        unfold emitSplitBlackStep
        rw [clientState_bind_write, clientState_bind_write, clientState_pure]
      have hvh1 : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (emitSplitBlackStep (hPairB, v))) := by
        unfold emitSplitBlackStep
        exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
          (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
            (validHistory_pure _ _ _))
      have hmc1 : memoryCost (emitSplitBlackStep (hPairB, v)) t ≤ 2 := by
        unfold emitSplitBlackStep
        rw [memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_bind', memoryCost_write, memoryCost_pure]
      have hdone1 : ∀ u < v + 1,
          t1.mem (hPairB + u + u) = 2 * u ∧ t1.mem (hPairB + u + u + 1) = 2 * u + 1 := by
        intro u hu
        by_cases huv : u = v
        · subst huv; dsimp only [t1, m1]
          exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self]; omega,
            by rw [Function.update_self]; omega⟩
        · dsimp only [t1, m1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hdone u (by omega)
      have hout1 : ∀ a, a < hPairB ∨ hPairB + 2 * k ≤ a → t1.mem a = s.mem a := fun a ha => by
        dsimp only [t1, m1]
        rw [Function.update_of_ne (by rcases ha with h | h <;> omega),
          Function.update_of_ne (by rcases ha with h | h <;> omega)]
        exact hout a ha
      have hih := ih (v + 1) t1 (by omega) hfr_t hdone1 hout1
      refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
        validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2⟩
  exact hgo k 0 s (Nat.zero_add _) rfl (fun _ hu => by omega) (fun _ _ => rfl)

/-- Emit grey arc `(2*u + 1, 2*v)` for arc `e` of `M` into `greyB + 2*e`. -/
def emitSplitGreyStep : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((indPairB, greyB), e) => do
    let u ← Memory.read (indPairB + e + e)
    let v ← Memory.read (indPairB + e + e + 1)
    Memory.write (greyB + e + e) (u + u + 1)
    Memory.write (greyB + e + e + 1) (v + v)
    pure (e + 1)

/-- Realization precondition for `emitSplitGreyStep`. -/
@[expose] def emitSplitGreySafe (w : ℕ) (d : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let ((indPairB, greyB), e) := d
  let u := s.mem (indPairB + e + e)
  let v := s.mem (indPairB + e + e + 1)
  Fits w (indPairB + 2 * e + 1) ∧ Fits w (greyB + 2 * e + 1) ∧
  Fits w (2 * u + 1) ∧ Fits w (2 * v) ∧ Fits w (e + 1)

theorem emitSplitGreyStep_realizes :
    Realizes .exact emitSplitGreyStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ)) emitSplitGreySafe (fun _ _ => 0) := by
  unfold emitSplitGreyStep
  realize
  all_goals (
    rcases d with ⟨⟨iB, gB⟩, e⟩
    dsimp only [emitSplitGreySafe] at h ⊢
    obtain ⟨h1, h2, h3, h4, _⟩ := h
    first
    | exact h1.of_le (by omega) | exact h2.of_le (by omega)
    | exact h3.of_le (by omega) | exact h4.of_le (by omega))

/-- Iterated pass emitting grey split-graph arcs from feedback edges. -/
@[expose] def emitSplitGreyProg : ((ℕ × ℕ) × ℕ) → Memory.Prog ℕ
  | (env, mC) => iterate emitSplitGreyStep env mC 0

theorem emitSplitGreyProg_realizes :
    Realizes .exact emitSplitGreyProg (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe emitSplitGreyStep emitSplitGreySafe w d.1 d.2 0 s)
      (fun _ _ => 0) := by
  unfold emitSplitGreyProg
  realize [emitSplitGreyStep_realizes]
  rcases d with ⟨env, mC⟩
  refine iterationSafe_map (step := emitSplitGreyStep) (safe := emitSplitGreySafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

theorem emitSplitGrey_spec (M : MultiDigraph) {w indPairB greyB : ℕ}
    (hd : indPairB + 2 * M.m ≤ greyB)
    (hfit : Fits w (max (greyB + 2 * M.m + 1) (2 * M.n + 1)))
    {s : Memory.State} (hfr : greyB + 2 * M.m ≤ s.frontier)
    (hpairs : MultiPairsAt M indPairB s.mem) :
    let prog := emitSplitGreyProg ((indPairB, greyB), M.m)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe emitSplitGreyStep emitSplitGreySafe w (indPairB, greyB) M.m 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 4 * M.m ∧
    t.frontier = s.frontier ∧
    (∀ e : Fin M.m, t.mem (greyB + e.val + e.val) = 2 * (M.src e).val + 1 ∧
      t.mem (greyB + e.val + e.val + 1) = 2 * (M.dst e).val) ∧
    (∀ a, a < greyB ∨ greyB + 2 * M.m ≤ a → t.mem a = s.mem a) := by
  have hgo : ∀ (rem e : ℕ) (t : Memory.State), e + rem = M.m → t.frontier = s.frontier →
      (∀ j : Fin M.m, j.val < e →
        t.mem (greyB + j.val + j.val) = 2 * (M.src j).val + 1 ∧
        t.mem (greyB + j.val + j.val + 1) = 2 * (M.dst j).val) →
      (∀ a, a < greyB ∨ greyB + 2 * M.m ≤ a → t.mem a = s.mem a) →
      let prog := iterate emitSplitGreyStep (indPairB, greyB) rem e
      let t' := (Memory.spec 0).clientState t prog
      iterationSafe emitSplitGreyStep emitSplitGreySafe w (indPairB, greyB) rem e t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 4 * rem ∧
      t'.frontier = s.frontier ∧
      (∀ j : Fin M.m, t'.mem (greyB + j.val + j.val) = 2 * (M.src j).val + 1 ∧
        t'.mem (greyB + j.val + j.val + 1) = 2 * (M.dst j).val) ∧
      (∀ a, a < greyB ∨ greyB + 2 * M.m ≤ a → t'.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro e t he hfr_t hdone hout
      refine ⟨trivial, validHistory_pure _ _ _, by simp [iterate, memoryCost_pure],
        by unfold iterate; rw [clientState_pure]; exact hfr_t,
        fun j => by unfold iterate; rw [clientState_pure]; exact hdone j (by have := j.isLt; omega),
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro e t he hfr_t hdone hout
      let eF : Fin M.m := ⟨e, by omega⟩
      have hu_m : t.mem (indPairB + e + e) = (M.src eF).val :=
        (hout _ (Or.inl (by omega))).trans (hpairs eF).1
      have hv_m : t.mem (indPairB + e + e + 1) = (M.dst eF).val :=
        (hout _ (Or.inl (by omega))).trans (hpairs eF).2
      have hsafe1 : emitSplitGreySafe w ((indPairB, greyB), e) t := by
        dsimp only [emitSplitGreySafe]; rw [hu_m, hv_m]
        have := (M.src eF).isLt; have := (M.dst eF).isLt
        exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by omega)⟩
      set m1 := Function.update (Function.update t.mem (greyB + e + e)
        ((M.src eF).val + (M.src eF).val + 1))
        (greyB + e + e + 1) ((M.dst eF).val + (M.dst eF).val)
      set t1 : Memory.State := ⟨m1, t.frontier⟩
      have hres1 : (Memory.spec 0).clientResult t
          (emitSplitGreyStep ((indPairB, greyB), e)) = e + 1 := by
        unfold emitSplitGreyStep
        rw [clientResult_bind_read, hu_m, clientResult_bind_read, hv_m,
          clientResult_bind_write, clientResult_bind_write, clientResult_pure]
      have hst1 : (Memory.spec 0).clientState t
          (emitSplitGreyStep ((indPairB, greyB), e)) = t1 := by
        unfold emitSplitGreyStep
        rw [clientState_bind_read, hu_m, clientState_bind_read, hv_m,
          clientState_bind_write, clientState_bind_write, clientState_pure]
      have hvh1 : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (emitSplitGreyStep ((indPairB, greyB), e))) := by
        unfold emitSplitGreyStep
        refine validHistory_read_bind (by omega) ?_; rw [hu_m]
        refine validHistory_read_bind (by omega) ?_; rw [hv_m]
        have := (M.src eF).isLt; have := (M.dst eF).isLt
        exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
          (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
            (validHistory_pure _ _ _))
      have hmc1 : memoryCost (emitSplitGreyStep ((indPairB, greyB), e)) t ≤ 4 := by
        unfold emitSplitGreyStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_m,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_m,
          memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_bind', memoryCost_write, memoryCost_pure]
      have hdone1 : ∀ j : Fin M.m, j.val < e + 1 →
          t1.mem (greyB + j.val + j.val) = 2 * (M.src j).val + 1 ∧
          t1.mem (greyB + j.val + j.val + 1) = 2 * (M.dst j).val := by
        intro j hj
        by_cases hje : j.val = e
        · have hjEq : j = eF := Fin.ext hje
          subst hjEq; dsimp only [t1, m1, eF]
          exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self]; omega,
            by rw [Function.update_self]; omega⟩
        · dsimp only [t1, m1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hdone j (by omega)
      have hout1 : ∀ a, a < greyB ∨ greyB + 2 * M.m ≤ a → t1.mem a = s.mem a := fun a ha => by
        dsimp only [t1, m1]
        rw [Function.update_of_ne (by rcases ha with h | h <;> omega),
          Function.update_of_ne (by rcases ha with h | h <;> omega)]
        exact hout a ha
      have hih := ih (e + 1) t1 (by omega) hfr_t hdone1 hout1
      refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
        validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2⟩
  exact hgo M.m 0 s (Nat.zero_add _) rfl (fun _ hj => by omega) (fun _ _ => rfl)

/-- Combine black and grey pair slices into `MultiPairsAt (splitDigraph M) hPairB mem`. -/
theorem multiPairsAt_splitDigraph {M : MultiDigraph} {hPairB : ℕ} {mem : ℕ → ℕ}
    (hbl : ∀ v < M.n, mem (hPairB + v + v) = 2 * v ∧ mem (hPairB + v + v + 1) = 2 * v + 1)
    (hgr : ∀ e : Fin M.m, mem (hPairB + 2 * M.n + e.val + e.val) = 2 * (M.src e).val + 1 ∧
      mem (hPairB + 2 * M.n + e.val + e.val + 1) = 2 * (M.dst e).val) :
    MultiPairsAt (splitDigraph M) hPairB mem := by
  intro e
  by_cases hlt : e.val < M.n
  · have hb := hbl e.val hlt
    simp only [splitDigraph_src, splitDigraph_dst, hlt, ↓reduceDIte]
    exact hb
  · let j : Fin M.m := ⟨e.val - M.n, by have := e.isLt; simp only [splitDigraph_m] at this; omega⟩
    have hg := hgr j
    have ha0 : hPairB + e.val + e.val = hPairB + 2 * M.n + j.val + j.val := by
      dsimp only [j]; omega
    simp only [splitDigraph_src, splitDigraph_dst, hlt, ↓reduceDIte]
    rw [ha0]; exact hg

/-! ### Subprogram 3: Emit 3-ECC quotient graph pairs and `edgeMapB` (`emitQuotPairsProg`) -/

/-- Scan edge `e` of `H_dir`: if `comp[u] ≠ comp[v]`, emit `(comp[u], comp[v])` to `qPairB` and
`e` to `edgeMapB`. -/
def emitQuotPairsStep : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((hPairB, compOfB), (qPairB, edgeMapB)), (e, qCnt)) => do
    let u ← Memory.read (hPairB + e + e)
    let v ← Memory.read (hPairB + e + e + 1)
    let cu ← Memory.read (compOfB + u)
    let cv ← Memory.read (compOfB + v)
    if cu = cv then pure (e + 1, qCnt)
    else do
      Memory.write (qPairB + qCnt + qCnt) cu
      Memory.write (qPairB + qCnt + qCnt + 1) cv
      Memory.write (edgeMapB + qCnt) e
      pure (e + 1, qCnt + 1)

/-- Realization precondition for `emitQuotPairsStep`. -/
@[expose] def emitQuotPairsSafe (w : ℕ) (d : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))
    (s : Memory.State) : Prop :=
  let (((hPairB, compOfB), (qPairB, edgeMapB)), (e, qCnt)) := d
  let u := s.mem (hPairB + e + e)
  let v := s.mem (hPairB + e + e + 1)
  Fits w (hPairB + 2 * e + 1) ∧ Fits w (compOfB + u) ∧ Fits w (compOfB + v) ∧
  Fits w (qPairB + 2 * qCnt + 1) ∧ Fits w (edgeMapB + qCnt) ∧
  Fits w (e + 1) ∧ Fits w (qCnt + 1)

theorem emitQuotPairsStep_realizes :
    Realizes .exact emitQuotPairsStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) emitQuotPairsSafe (fun _ _ => 0) := by
  unfold emitQuotPairsStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨hB, cB⟩, ⟨qB, eB⟩⟩, ⟨e, qC⟩⟩
    dsimp only [emitQuotPairsSafe] at h ⊢
    obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := h
    first
    | exact h1.of_le (by omega) | exact h2 | exact h3
    | exact h4.of_le (by omega) | exact h5)

/-- Iterated pass emitting inter-component quotient-digraph arc pairs. -/
@[expose] def emitQuotPairsProg : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) → Memory.Prog (ℕ × ℕ)
  | (env, hm) => iterate emitQuotPairsStep env hm (0, 0)

theorem emitQuotPairsProg_realizes :
    Realizes .exact emitQuotPairsProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe emitQuotPairsStep emitQuotPairsSafe w d.1 d.2 (0, 0) s)
      (fun _ _ => 0) := by
  unfold emitQuotPairsProg
  realize [emitQuotPairsStep_realizes]
  rcases d with ⟨env, hm⟩
  refine iterationSafe_map (step := emitQuotPairsStep) (safe := emitQuotPairsSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

theorem emitQuotPairs_spec (H_dir : MultiDigraph) {numC : ℕ}
    (comp : Fin H_dir.n → Fin numC) {w hPairB compOfB qPairB edgeMapB : ℕ}
    (hd1 : hPairB + 2 * H_dir.m ≤ qPairB) (hd2 : compOfB + H_dir.n ≤ qPairB)
    (hd3 : qPairB + 2 * H_dir.m ≤ edgeMapB)
    (hfit : Fits w (max (edgeMapB + H_dir.m + 1) numC))
    {s : Memory.State} (hfr : edgeMapB + H_dir.m ≤ s.frontier)
    (hpairs : MultiPairsAt H_dir hPairB s.mem)
    (hcomp : ∀ x : Fin H_dir.n, s.mem (compOfB + x.val) = (comp x).val) :
    let env := ((hPairB, compOfB), (qPairB, edgeMapB))
    let prog := emitQuotPairsProg (env, H_dir.m)
    let res := (Memory.spec 0).clientResult s prog
    let t := (Memory.spec 0).clientState s prog
    let Q := quotDigraphOf H_dir comp
    iterationSafe emitQuotPairsStep emitQuotPairsSafe w env H_dir.m (0, 0) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 7 * H_dir.m ∧
    res = (H_dir.m, Q.m) ∧
    t.frontier = s.frontier ∧
    MultiPairsAt Q qPairB t.mem ∧
    (∀ q : Fin Q.m, t.mem (edgeMapB + q.val) = (quotEdgeMapOf H_dir comp q).val) ∧
    (∀ a, a < qPairB ∨ edgeMapB + H_dir.m ≤ a → t.mem a = s.mem a) := by
  let env := ((hPairB, compOfB), (qPairB, edgeMapB))
  let pref (k : ℕ) : List (Fin H_dir.m) :=
    ((List.finRange H_dir.m).take k).filter fun e =>
      decide (comp (H_dir.src e) ≠ comp (H_dir.dst e))
  have hpref_len_le : ∀ k, (pref k).length ≤ k := fun k =>
    le_trans (List.length_filter_le _ _) (List.length_take_le _ _)
  have hgo : ∀ (rem e : ℕ) (t : Memory.State), e + rem = H_dir.m → t.frontier = s.frontier →
      (∀ q (hq : q < (pref e).length),
        t.mem (qPairB + q + q) = (comp (H_dir.src ((pref e)[q]'hq))).val ∧
        t.mem (qPairB + q + q + 1) = (comp (H_dir.dst ((pref e)[q]'hq))).val ∧
        t.mem (edgeMapB + q) = ((pref e)[q]'hq).val) →
      (∀ a, a < qPairB ∨ edgeMapB + H_dir.m ≤ a → t.mem a = s.mem a) →
      let prog := iterate emitQuotPairsStep env rem (e, (pref e).length)
      let res := (Memory.spec 0).clientResult t prog
      let t' := (Memory.spec 0).clientState t prog
      iterationSafe emitQuotPairsStep emitQuotPairsSafe w env rem (e, (pref e).length) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 7 * rem ∧
      res = (H_dir.m, (pref H_dir.m).length) ∧
      t'.frontier = s.frontier ∧
      (∀ q (hq : q < (pref H_dir.m).length),
        t'.mem (qPairB + q + q) = (comp (H_dir.src ((pref H_dir.m)[q]'hq))).val ∧
        t'.mem (qPairB + q + q + 1) = (comp (H_dir.dst ((pref H_dir.m)[q]'hq))).val ∧
        t'.mem (edgeMapB + q) = ((pref H_dir.m)[q]'hq).val) ∧
      (∀ a, a < qPairB ∨ edgeMapB + H_dir.m ≤ a → t'.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro e t he hfr_t hdone hout
      have he_eq : e = H_dir.m := by omega
      subst he_eq
      refine ⟨trivial, validHistory_pure _ _ _, by simp [iterate, memoryCost_pure],
        by simp [iterate, clientResult_pure],
        by unfold iterate; rw [clientState_pure]; exact hfr_t,
        fun q hq => by unfold iterate; rw [clientState_pure]; exact hdone q hq,
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro e t he hfr_t hdone hout
      let eF : Fin H_dir.m := ⟨e, by omega⟩
      have hq_le : (pref e).length ≤ e := hpref_len_le e
      have hu_m : t.mem (hPairB + e + e) = (H_dir.src eF).val :=
        (hout _ (Or.inl (by omega))).trans (hpairs eF).1
      have hv_m : t.mem (hPairB + e + e + 1) = (H_dir.dst eF).val :=
        (hout _ (Or.inl (by omega))).trans (hpairs eF).2
      have hcu_m : t.mem (compOfB + (H_dir.src eF).val) = (comp (H_dir.src eF)).val :=
        (hout _ (Or.inl (by have := (H_dir.src eF).isLt; omega))).trans (hcomp (H_dir.src eF))
      have hcv_m : t.mem (compOfB + (H_dir.dst eF).val) = (comp (H_dir.dst eF)).val :=
        (hout _ (Or.inl (by have := (H_dir.dst eF).isLt; omega))).trans (hcomp (H_dir.dst eF))
      have hsafe1 : emitQuotPairsSafe w (env, (e, (pref e).length)) t := by
        dsimp only [emitQuotPairsSafe, env]; rw [hu_m, hv_m]
        have := (H_dir.src eF).isLt; have := (H_dir.dst eF).isLt
        exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega)⟩
      have hpref_succ : pref (e + 1) =
          pref e ++ if comp (H_dir.src eF) ≠ comp (H_dir.dst eF) then [eF] else [] := by
        dsimp only [pref]
        have hlt : e < (List.finRange H_dir.m).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hlt, List.filter_append, List.getElem_finRange]
        have hce : (Fin.cast (by simp) ⟨e, hlt⟩ : Fin H_dir.m) = eF := Fin.ext rfl
        rw [hce]; simp only [List.filter_cons, List.filter_nil]
        by_cases hne : comp (H_dir.src eF) ≠ comp (H_dir.dst eF)
        · simp [hne]
        · simp [hne]
      by_cases hsame : comp (H_dir.src eF) = comp (H_dir.dst eF)
      · have hval_eq : (comp (H_dir.src eF)).val = (comp (H_dir.dst eF)).val :=
          congrArg Fin.val hsame
        have hpref_eq : pref (e + 1) = pref e := by
          rw [hpref_succ]; simp [hsame]
        have hres1 : (Memory.spec 0).clientResult t
            (emitQuotPairsStep (env, (e, (pref e).length))) = (e + 1, (pref (e + 1)).length) := by
          unfold emitQuotPairsStep
          rw [clientResult_bind_read, hu_m, clientResult_bind_read, hv_m,
            clientResult_bind_read, hcu_m, clientResult_bind_read, hcv_m,
            ite_eq_left hval_eq, clientResult_pure, hpref_eq]
        have hst1 : (Memory.spec 0).clientState t
            (emitQuotPairsStep (env, (e, (pref e).length))) = t := by
          unfold emitQuotPairsStep
          rw [clientState_bind_read, hu_m, clientState_bind_read, hv_m,
            clientState_bind_read, hcu_m, clientState_bind_read, hcv_m,
            ite_eq_left hval_eq, clientState_pure]
        have hvh1 : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (emitQuotPairsStep (env, (e, (pref e).length)))) := by
          unfold emitQuotPairsStep
          refine validHistory_read_bind (by omega) ?_; rw [hu_m]
          refine validHistory_read_bind (by omega) ?_; rw [hv_m]
          refine validHistory_read_bind (by have := (H_dir.src eF).isLt; omega) ?_; rw [hcu_m]
          refine validHistory_read_bind (by have := (H_dir.dst eF).isLt; omega) ?_; rw [hcv_m]
          rw [ite_eq_left hval_eq]; exact validHistory_pure _ _ _
        have hmc1 : memoryCost (emitQuotPairsStep (env, (e, (pref e).length))) t ≤ 7 := by
          unfold emitQuotPairsStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_m,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_m,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcu_m,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcv_m,
            ite_eq_left hval_eq, memoryCost_pure]; omega
        have hih := ih (e + 1) t (by omega) hfr_t (by simpa only [hpref_eq] using hdone) hout
        refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
          validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
          by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2⟩
      · have hval_ne : (comp (H_dir.src eF)).val ≠ (comp (H_dir.dst eF)).val :=
          fun h => hsame (Fin.ext h)
        have hpref_eq : pref (e + 1) = pref e ++ [eF] := by
          rw [hpref_succ]; simp [hsame]
        have hlen_s : (pref (e + 1)).length = (pref e).length + 1 := by
          rw [hpref_eq, List.length_append, List.length_singleton]
        set q0 := (pref e).length
        set m1 := Function.update
          (Function.update
            (Function.update t.mem (qPairB + q0 + q0) (comp (H_dir.src eF)).val)
            (qPairB + q0 + q0 + 1) (comp (H_dir.dst eF)).val)
          (edgeMapB + q0) e
        set t1 : Memory.State := ⟨m1, t.frontier⟩
        have hres1 : (Memory.spec 0).clientResult t
            (emitQuotPairsStep (env, (e, q0))) = (e + 1, (pref (e + 1)).length) := by
          unfold emitQuotPairsStep
          rw [clientResult_bind_read, hu_m, clientResult_bind_read, hv_m,
            clientResult_bind_read, hcu_m, clientResult_bind_read, hcv_m,
            ite_eq_right hval_ne, clientResult_bind_write, clientResult_bind_write,
            clientResult_bind_write, clientResult_pure, hlen_s]
        have hst1 : (Memory.spec 0).clientState t
            (emitQuotPairsStep (env, (e, q0))) = t1 := by
          unfold emitQuotPairsStep
          rw [clientState_bind_read, hu_m, clientState_bind_read, hv_m,
            clientState_bind_read, hcu_m, clientState_bind_read, hcv_m,
            ite_eq_right hval_ne, clientState_bind_write, clientState_bind_write,
            clientState_bind_write, clientState_pure]
        have hvh1 : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (emitQuotPairsStep (env, (e, q0)))) := by
          unfold emitQuotPairsStep
          refine validHistory_read_bind (by omega) ?_; rw [hu_m]
          refine validHistory_read_bind (by omega) ?_; rw [hv_m]
          refine validHistory_read_bind (by have := (H_dir.src eF).isLt; omega) ?_; rw [hcu_m]
          refine validHistory_read_bind (by have := (H_dir.dst eF).isLt; omega) ?_; rw [hcv_m]
          rw [ite_eq_right hval_ne]
          have := (comp (H_dir.src eF)).isLt; have := (comp (H_dir.dst eF)).isLt
          exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
            (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
              (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
                (validHistory_pure _ _ _)))
        have hmc1 : memoryCost (emitQuotPairsStep (env, (e, q0))) t ≤ 7 := by
          unfold emitQuotPairsStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_m,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_m,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcu_m,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcv_m,
            ite_eq_right hval_ne, memoryCost_bind', memoryCost_write, clientState_write,
            memoryCost_bind', memoryCost_write, clientState_write,
            memoryCost_bind', memoryCost_write, memoryCost_pure]
        have hdone1 : ∀ q (hq : q < (pref (e + 1)).length),
            t1.mem (qPairB + q + q) = (comp (H_dir.src ((pref (e + 1))[q]'hq))).val ∧
            t1.mem (qPairB + q + q + 1) = (comp (H_dir.dst ((pref (e + 1))[q]'hq))).val ∧
            t1.mem (edgeMapB + q) = ((pref (e + 1))[q]'hq).val := by
          intro q hq
          by_cases hql : q < q0
          · have hget : (pref (e + 1))[q]'hq = (pref e)[q]'hql := by
              simp only [hpref_eq, List.getElem_append_left hql]
            rw [hget]; dsimp only [t1, m1]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]
            exact hdone q hql
          · have hqq : q = q0 := by omega
            subst hqq
            have hget : (pref (e + 1))[q0]'hq = eF := by
              simp only [hpref_eq, q0, List.getElem_append_right le_rfl, Nat.sub_self,
                List.getElem_singleton]
            rw [hget]; dsimp only [t1, m1]
            exact ⟨by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_self],
              by rw [Function.update_of_ne (by omega), Function.update_self],
              by rw [Function.update_self]⟩
        have hout1 : ∀ a, a < qPairB ∨ edgeMapB + H_dir.m ≤ a → t1.mem a = s.mem a :=
          fun a ha => by
            dsimp only [t1, m1]
            rw [Function.update_of_ne (by rcases ha with h | h <;> omega),
              Function.update_of_ne (by rcases ha with h | h <;> omega),
              Function.update_of_ne (by rcases ha with h | h <;> omega)]
            exact hout a ha
        have hih := ih (e + 1) t1 (by omega) hfr_t hdone1 hout1
        refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
          validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
          by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2⟩
  have hfull : pref H_dir.m = quotEdgesOf H_dir comp := by
    dsimp only [pref, quotEdgesOf]; rw [List.take_of_length_le (by simp)]
  have h0 : (pref 0).length = 0 := by simp [pref]
  have hres := hgo H_dir.m 0 s (Nat.zero_add _) rfl (fun _ hq => by simp [pref] at hq)
    (fun _ _ => rfl)
  simp only [h0, hfull] at hres
  refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1,
    fun q => ⟨(hres.2.2.2.2.2.1 q.val q.isLt).1, (hres.2.2.2.2.2.1 q.val q.isLt).2.1⟩,
    fun q => (hres.2.2.2.2.2.1 q.val q.isLt).2.2, hres.2.2.2.2.2.2⟩


end Papers.arxiv_2605_13074
