module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis M. B. Varona, "A polynomial-time
   algorithm for recognizing high-bandwidth graphs", arXiv:2602.01755,
   https://arxiv.org/abs/2602.01755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.BoundedExec
public import CslibFrontier.Computability.WordRAM.ListOutput
public import Papers.arxiv_2602_01755.WordRAMCSR

import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Word-RAM `O(mn)`-Time, `O(n)`-Space Computation of `α(G)` and `γ(G)` (Proposition 3.4(ii))

Formalizes **Proposition 3.4(ii)** (`proposition:3.4`, `main.tex:337-338, 343-348`) of
Varona (*A polynomial-time algorithm for recognizing high-bandwidth graphs*, `arXiv:2602.01755`)
on the standard Word RAM (`Cslib.WordRAM`, `Basis.standard`), certifying **both** the `O(mn)`
instruction bound and the `O(n)` auxiliary-space bound simultaneously via frontier-bounded execution
(`Cslib.WordRAM.ExecBounded`).

## Main definitions

* `Papers.arxiv_2602_01755.alphaGammaCoreCode`: reusable stamp-based layer-by-layer BFS
  subroutine (`Code .standard 32`) computing `α(G)` and `γ(G)` into `rAlpha` and `rGamma`.
* `Papers.arxiv_2602_01755.alphaGammaCode`, `alphaGammaProgram`: standalone Word-RAM program
  returning `[α(G), γ(G)]` as a length-prefixed output list.

## Main results

* `Papers.arxiv_2602_01755.alphaGammaCoreCode_execBounded`: exact correctness, `O(mn + 1)` time,
  and `O(n)` auxiliary memory accesses for `alphaGammaCoreCode` (also reused by Algorithm 1).
* `Papers.arxiv_2602_01755.alphaGammaCode_execBounded`: `ExecBounded` certificate on input
  `g.encode` with address frontier `g.inputEnd + 2 * g.n + 3` (`O(n)` auxiliary words) and
  instruction count `≤ 210 * (g.m * g.n + 1)`.
* `Papers.arxiv_2602_01755.alphaGammaProgram_computesListInTime`: `ComputesListInTime`
  certification of Proposition 3.4(ii), plus `alphaGammaProgram_isRandFree` and
  `alphaGammaProgram_not_readsWidth`.
* `Papers.arxiv_2602_01755.witness_csr_pathGraph_five`: concrete non-degenerate CSR witness on
  `pathGraph 5`.
-/

public section

namespace Papers.arxiv_2602_01755

open Cslib.WordRAM AGReg

/-! ### Word-RAM Code for Stamp-Based Layer-by-Layer BFS -/

/-- Zero-fills `vis[0..n-1]` at `rVisBase`. -/
def zeroVisCode : Code .standard 32 := ram[
  rV ← #0;
  while rV < rN do [
    rAddr ← rVisBase + rV;
    *rAddr ← rZero;
    rV ← rV + rOne
  ]
]

/-- Scans CSR arcs `rE .. rEEnd - 1` of the currently popped vertex, stamping unvisited neighbors
with `rStamp` and appending them to `queue[rTail]`. -/
def scanArcsCode : Code .standard 32 := ram[
  while rE < rEEnd do [
    rAddr ← rArcBase + rE;
    rW ← *rAddr;
    rE ← rE + rOne;
    rAddr ← rVisBase + rW;
    rTmp ← *rAddr;
    if rTmp < rStamp then [
      *rAddr ← rStamp;
      rAddr ← rQBase + rTail;
      *rAddr ← rW;
      rTail ← rTail + rOne
    ] else [
      rTmp ← rZero
    ]
  ]
]

/-- Expands all vertices in the current BFS layer `queue[rHead .. rLvlEnd - 1]`. -/
def expandLayerCode : Code .standard 32 := ram[
  while rHead < rLvlEnd do [
    rAddr ← rQBase + rHead;
    rU ← *rAddr;
    rHead ← rHead + rOne;
    rAddr ← rOffBase + rU;
    rE ← *rAddr;
    rAddr ← rAddr + rOne;
    rEEnd ← *rAddr;
    ⟪scanArcsCode⟫
  ]
]

/-- Register-only layer update: when the newly discovered layer is nonempty (`rLvlEnd < rTail`),
advances `rDepth` and `rLvlEnd` and updates `rAlphaV` and `rGammaV`. -/
def updateLayerBoundsCode : Code .standard 32 := ram[
  if rLvlEnd < rTail then [
    rDepth ← rDepth + rOne;
    rLvlEnd ← rTail;
    rU ← rTail - rOne;
    rW ← rDepth + rDepth;
    rTmp ← rU + rW;
    rTmp ← rTmp - rOne;
    rTmp ← rTmp / rW;
    if rAlphaV < rTmp then [ rAlphaV ← rTmp ] else [ rTmp ← rZero ];
    rTmp ← rU + rDepth;
    rTmp ← rTmp - rOne;
    rTmp ← rTmp / rDepth;
    if rGammaV < rTmp then [ rGammaV ← rTmp ] else [ rTmp ← rZero ]
  ] else [
    rTmp ← rZero
  ]
]

/-- Register-only accumulation of `rAlphaV`, `rGammaV` into global `rAlpha`, `rGamma`, advancing
`rV`. -/
def bfsAccCode : Code .standard 32 := ram[
  if rAlpha < rAlphaV then [ rAlpha ← rAlphaV ] else [ rTmp ← rZero ];
  if rV = rZero then [ rGamma ← rGammaV ] else [
    if rGammaV < rGamma then [ rGamma ← rGammaV ] else [ rTmp ← rZero ]
  ];
  rV ← rV + rOne
]

/-- Initializes BFS state for source vertex `rV`. -/
def bfsInitCode : Code .standard 32 :=
  .seq (ram[ rStamp ← rV + rOne ])
    (.seq (ram[ rAddr ← rVisBase + rV ])
      (.seq (ram[ *rAddr ← rStamp ])
        (.seq (ram[ *rQBase ← rV ])
          (ram[
            rHead ← rZero; rTail ← rOne; rLvlEnd ← rOne;
            rDepth ← rZero; rAlphaV ← rZero; rGammaV ← rZero
          ]))))

/-- Runs one full stamp-based layer-by-layer BFS from source vertex `rV`. -/
def bfsFromVCode : Code .standard 32 :=
  .seq bfsInitCode
    (.seq (.loop (.lt rHead rTail) (ram[ ⟪expandLayerCode⟫; ⟪updateLayerBoundsCode⟫ ])) bfsAccCode)

/-- Reusable core Word-RAM subroutine computing `α(G)` into `rAlpha` and `γ(G)` into `rGamma`,
given `rZero=0`, `rOne=1`, `rN=n`, `rM=m`, `rOffBase`, `rArcBase`, `rVisBase`, `rQBase`.
Preserves registers `0..11` and `28..31` and leaves memory outside
`[rVisBase, rVisBase + n) ∪ [rQBase, rQBase + n)` unchanged. -/
def alphaGammaCoreCode : Code .standard 32 :=
  .seq (ram[ rAlpha ← #0; rGamma ← #0 ])
    (.branch (.eq rM rZero) (ram[ rTmp ← rZero ])
      (.seq zeroVisCode (.seq (ram[ rV ← #0 ]) (.loop (.lt rV rN) bfsFromVCode))))

/-- Setup block reading CSR dimensions and computing array base addresses. -/
def alphaGammaSetupCode : Code .standard 32 :=
  .seq (ram[ rZero ← #0; rOne ← #1; rTwo ← #2; rThree ← #3; rFour ← #4 ])
    (.seq (ram[ rN ← *rOne ])
      (.seq (ram[ rM ← *rTwo ])
        (ram[
          rOffBase ← rThree; rArcBase ← rFour + rN; rTmp ← rM + rM;
          rOutBase ← rArcBase + rTmp; rVisBase ← rOutBase + rThree; rQBase ← rVisBase + rN
        ])))

/-- Output writer storing `[2, α(G), γ(G)]` at `rOutBase`. -/
def alphaGammaWriteOutCode : Code .standard 32 := ram[
  *rOutBase ← rTwo; rAddr ← rOutBase + rOne; *rAddr ← rAlpha;
  rAddr ← rAddr + rOne; *rAddr ← rGamma
]

/-- Standalone Word-RAM code for Proposition 3.4(ii): reads CSR input `g.encode`, computes
`α(G)` and `γ(G)` via `alphaGammaCoreCode`, and writes `[2, α(G), γ(G)]` at
`rOutBase = inputEnd`. -/
def alphaGammaCode : Code .standard 32 :=
  .seq alphaGammaSetupCode (.seq alphaGammaCoreCode alphaGammaWriteOutCode)

/-- Standalone flat Word-RAM program (`Program .standard 32`) computing `[α(G), γ(G)]` for
Proposition 3.4(ii) (`main.tex:337-338, 343-348`). -/
def alphaGammaProgram : Program .standard 32 :=
  alphaGammaCode.program rOutBase

/-! ### Frontier-Bounded Execution Proofs (`ExecBounded`) -/

private structure CoreCtx (g : CSRGraph) (offBase arcBase visBase qBase : ℕ) (x : Data 32) :
    Prop where
  hZero : x.regs rZero = 0
  hOne : x.regs rOne = 1
  hN : x.regs rN = g.n
  hM : x.regs rM = g.m
  hOff : x.regs rOffBase = offBase
  hArc : x.regs rArcBase = arcBase
  hVis : x.regs rVisBase = visBase
  hQ : x.regs rQBase = qBase

private def AuxMemDisj (g : CSRGraph) (offBase arcBase visBase qBase L : ℕ) : Prop :=
  offBase + g.n + 1 ≤ L ∧
  arcBase + 2 * g.m ≤ L ∧
  visBase + g.n ≤ L ∧
  qBase + g.n ≤ L ∧
  (visBase + g.n ≤ qBase ∨ qBase + g.n ≤ visBase) ∧
  (offBase + g.n + 1 ≤ visBase ∨ visBase + g.n ≤ offBase) ∧
  (offBase + g.n + 1 ≤ qBase ∨ qBase + g.n ≤ offBase) ∧
  (arcBase + 2 * g.m ≤ visBase ∨ visBase + g.n ≤ arcBase) ∧
  (arcBase + 2 * g.m ≤ qBase ∨ qBase + g.n ≤ arcBase)

private def InAux (g : CSRGraph) (visBase qBase a : ℕ) : Prop :=
  (visBase ≤ a ∧ a < visBase + g.n) ∨ (qBase ≤ a ∧ a < qBase + g.n)

private lemma hasCSRMem_of_mem_eq {g : CSRGraph} {offBase arcBase visBase qBase L : ℕ}
    {mem mem' : ℕ → ℕ} (hd : AuxMemDisj g offBase arcBase visBase qBase L)
    (hcsr : g.HasCSRMem offBase arcBase mem)
    (hkeep : ∀ a, ¬ InAux g visBase qBase a → mem' a = mem a) :
    g.HasCSRMem offBase arcBase mem' := by
  refine ⟨fun i hi ↦ ?_, fun e he ↦ ?_⟩
  · rw [hkeep _ (by unfold InAux; rcases hd with ⟨_, _, _, _, _, h1, h2, _, _⟩; omega)]
    exact hcsr.off_eq i hi
  · rw [hkeep _ (by
      unfold InAux; rw [g.arcs_length] at he
      rcases hd with ⟨_, _, _, _, _, _, _, h3, h4⟩; omega)]
    exact hcsr.arc_eq e he

private lemma zeroVisCode_execBounded {w L offBase arcBase visBase qBase : ℕ} {g : CSRGraph}
    (x : Data 32) (hctx : CoreCtx g offBase arcBase visBase qBase x)
    (hd : AuxMemDisj g offBase arcBase visBase qBase L) (hfit : Fits w L) :
    ∃ y, ExecBounded w L zeroVisCode x y (5 * g.n + 3) ∧
      (∀ i : Fin 32, i ≠ rV ∧ i ≠ rAddr → y.regs i = x.regs i) ∧
      (∀ u : Fin g.n, y.mem (visBase + u.val) = 0) ∧
      (∀ a, ¬ (visBase ≤ a ∧ a < visBase + g.n) → y.mem a = x.mem a) := by
  have hvisL : visBase + g.n ≤ L := hd.2.2.1
  let xs : ℕ → Data 32 := fun i ↦
    ⟨((x.set rV i).set rAddr (if i = 0 then x.regs rAddr else visBase + (i - 1))).regs,
      fun a ↦ if visBase ≤ a ∧ a < visBase + i then 0 else x.mem a⟩
  have h0 : xs 0 = x.set rV 0 := by
    ext a
    · simp only [xs, ↓reduceIte, Data.set_regs]
      by_cases ha : a = rAddr
      · subst ha; rw [Function.update_self, Function.update_of_ne (by decide)]
      · rw [Function.update_of_ne ha]
    · simp [xs, Data.set_mem]
  have hstep : ∀ i < g.n,
      ExecBounded w L
        (ram[ rAddr ← rVisBase + rV; *rAddr ← rZero; rV ← rV + rOne ] : Code .standard 32)
        (xs i) (xs (i + 1)) 3 := by
    intro i hi
    have hV : (xs i).regs rV = i := by wram_simp [xs]
    have hVis : (xs i).regs rVisBase = visBase := by wram_simp [xs, hctx.hVis]
    have hZero : (xs i).regs rZero = 0 := by wram_simp [xs, hctx.hZero]
    have hOne : (xs i).regs rOne = 1 := by wram_simp [xs, hctx.hOne]
    have h1 := execBounded_add (w := w) (L := L) (d := rAddr) hVis hV (hfit.of_le (by omega))
    have h2 := execBounded_store (w := w) (L := L) (a := rAddr) (s := rZero)
      (x := (xs i).set rAddr (visBase + i)) (by wram_simp; rfl)
      (by wram_simp [hZero]; rfl) (by omega)
    have h3 := execBounded_add (w := w) (L := L) (d := rV) (i := rV) (j := rOne)
      (x := ((xs i).set rAddr (visBase + i)).write (visBase + i) 0)
      (by wram_simp [hV]; rfl) (by wram_simp [hOne]; rfl) (hfit.of_le (by omega))
    have heq : (((xs i).set rAddr (visBase + i)).write (visBase + i) 0).set rV (i + 1) =
        xs (i + 1) := by
      ext a
      · simp only [xs, Data.set_regs, Data.write_regs, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Nat.add_sub_cancel]
        by_cases haV : a = rV
        · subst haV; simp [Function.update_self]
        · by_cases haA : a = rAddr
          · subst haA; simp [Function.update_self]
          · simp [Function.update_of_ne haV, Function.update_of_ne haA]
      · simp only [xs, Data.set_mem, Data.write_mem]
        by_cases ha : a = visBase + i
        · subst ha; simp [Function.update_self]
        · rw [Function.update_of_ne ha]; split_ifs <;> omega
    exact (h1.seq (h2.seq (heq ▸ h3))).mono (by omega)
  have hloop : ExecBounded w L
      (.loop (.lt rV rN) ram[ rAddr ← rVisBase + rV; *rAddr ← rZero; rV ← rV + rOne ])
      (xs 0) (xs g.n) (g.n * (3 + 2) + 2) :=
    ExecBounded.loop xs g.n 3
      (fun i hi ↦ by simp only [Cond.holds_lt]; wram_simp [xs, hctx.hN]; exact hi)
      (by simp only [Cond.holds_lt]; wram_simp [xs, hctx.hN]) hstep
  have hinit : ExecBounded w L (.op (.const rV 0)) x (xs 0) 1 :=
    h0 ▸ execBounded_const (hfit.of_le (Nat.zero_le _))
  refine ⟨xs g.n, (hinit.seq hloop).mono (by omega), ?_, fun u ↦ by simp [xs, u.isLt],
    fun a ha ↦ by simp [xs, ha]⟩
  intro i ⟨hiV, hiA⟩
  simp [xs, Data.set_regs, Function.update_of_ne hiV, Function.update_of_ne hiA]

/-- Queue and stamp invariant maintained throughout BFS from source `v` with stamp `v.val + 1`. -/
private structure BFSStateInv (g : CSRGraph) (v : Fin g.n) (visBase qBase : ℕ)
    (q : List (Fin g.n)) (mem : ℕ → ℕ) : Prop where
  nodup : q.Nodup
  q_mem : ∀ i (hi : i < q.length), mem (qBase + i) = (q[i]'hi).val
  vis_eq : ∀ u : Fin g.n, u ∈ q → mem (visBase + u.val) = v.val + 1
  vis_lt : ∀ u : Fin g.n, u ∉ q → mem (visBase + u.val) < v.val + 1

private lemma scanArcsBody_execBounded {w L offBase arcBase visBase qBase : ℕ} {g : CSRGraph}
    {v u : Fin g.n} {q : List (Fin g.n)} {e : ℕ} (x : Data 32)
    (hctx : CoreCtx g offBase arcBase visBase qBase x)
    (hd : AuxMemDisj g offBase arcBase visBase qBase L)
    (hcsr : g.HasCSRMem offBase arcBase x.mem)
    (hinv : BFSStateInv g v visBase qBase q x.mem)
    (hStamp : x.regs rStamp = v.val + 1)
    (hE : x.regs rE = g.off u.val + e) (hTail : x.regs rTail = q.length)
    (he : e < (g.adj u).length) (hfit : Fits w L) :
    let nb : Fin g.n := (g.adj u)[e]'he
    let q' : List (Fin g.n) := if nb ∈ q then q else q ++ [nb]
    ∃ y, ExecBounded w L
        (ram[
          rAddr ← rArcBase + rE; rW ← *rAddr; rE ← rE + rOne;
          rAddr ← rVisBase + rW; rTmp ← *rAddr;
          if rTmp < rStamp then [
            *rAddr ← rStamp; rAddr ← rQBase + rTail; *rAddr ← rW; rTail ← rTail + rOne
          ] else [ rTmp ← rZero ]
        ] : Code .standard 32) x y 10 ∧
      (∀ i : Fin 32,
        i ≠ rAddr ∧ i ≠ rW ∧ i ≠ rE ∧ i ≠ rTmp ∧ i ≠ rTail → y.regs i = x.regs i) ∧
      y.regs rE = g.off u.val + (e + 1) ∧ y.regs rTail = q'.length ∧
      BFSStateInv g v visBase qBase q' y.mem ∧
      (∀ a, ¬ InAux g visBase qBase a → y.mem a = x.mem a) := by
  intro nb q'
  have hoff_succ := g.off_succ u
  have hoff_le := g.off_le (u.val + 1)
  have harc_idx : g.off u.val + e < 2 * g.m := by omega
  have harc_val : x.mem (arcBase + (g.off u.val + e)) = nb.val := by
    rw [hcsr.arc_eq (g.off u.val + e) (by rw [g.arcs_length]; exact harc_idx)]
    exact g.arcs_getElem_eq u e he
  have h1 := execBounded_add (w := w) (L := L) (d := rAddr) hctx.hArc hE
    (hfit.of_le (by rcases hd with ⟨_, hA, _⟩; omega))
  set x1 := x.set rAddr (arcBase + (g.off u.val + e))
  have h2 := execBounded_load (w := w) (L := L) (d := rW) (a := rAddr) (x := x1)
    (by wram_simp [x1]) harc_val (by rcases hd with ⟨_, hA, _⟩; omega)
  set x2 := x1.set rW nb.val
  have h3 := execBounded_add (w := w) (L := L) (d := rE) (i := rE) (j := rOne) (x := x2)
    (by wram_simp [x2, x1, hE]; rfl) (by wram_simp [x2, x1, hctx.hOne]; rfl)
    (hfit.of_le (by rcases hd with ⟨_, hA, _⟩; omega))
  set x3 := x2.set rE (g.off u.val + e + 1)
  have h4 := execBounded_add (w := w) (L := L) (d := rAddr) (i := rVisBase) (j := rW) (x := x3)
    (by wram_simp [x3, x2, x1, hctx.hVis]; rfl) (by wram_simp [x3, x2]; rfl)
    (hfit.of_le (by have := nb.isLt; rcases hd with ⟨_, _, hV, _⟩; omega))
  set x4 := x3.set rAddr (visBase + nb.val)
  have h5 := execBounded_load (w := w) (L := L) (d := rTmp) (a := rAddr) (x := x4)
    (by wram_simp [x4]) (rfl : x4.mem (visBase + nb.val) = x.mem (visBase + nb.val))
    (by have := nb.isLt; rcases hd with ⟨_, _, hV, _⟩; omega)
  set x5 := x4.set rTmp (x.mem (visBase + nb.val))
  have hx5_tmp : x5.regs rTmp = x.mem (visBase + nb.val) := by wram_simp [x5]
  have hx5_stamp : x5.regs rStamp = v.val + 1 := by wram_simp [x5, x4, x3, x2, x1, hStamp]
  have hx5_addr : x5.regs rAddr = visBase + nb.val := by wram_simp [x5, x4]
  have hx5_q : x5.regs rQBase = qBase := by wram_simp [x5, x4, x3, x2, x1, hctx.hQ]
  have hx5_tail : x5.regs rTail = q.length := by wram_simp [x5, x4, x3, x2, x1, hTail]
  have hx5_w : x5.regs rW = nb.val := by wram_simp [x5, x4, x3, x2]
  have hx5_one : x5.regs rOne = 1 := by wram_simp [x5, x4, x3, x2, x1, hctx.hOne]
  have hx5_zero : x5.regs rZero = 0 := by wram_simp [x5, x4, x3, x2, x1, hctx.hZero]
  have hx5_e : x5.regs rE = g.off u.val + e + 1 := by wram_simp [x5, x4, x3]
  by_cases hmem : nb ∈ q
  · have hq'_eq : q' = q := by simp [q', hmem]
    have hnotlt : ¬ Cond.Holds (.lt rTmp rStamp) x5 := by
      simp only [Cond.holds_lt, hx5_tmp, hx5_stamp, hinv.vis_eq nb hmem, Nat.lt_irrefl,
        not_false_eq_true]
    refine ⟨x5.set rTmp 0,
      (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq
        (ExecBounded.branch_neg hnotlt (execBounded_copy (d := rTmp) hx5_zero))))))).mono
        (by omega), ?_, by wram_simp [hx5_e]; omega,
      by wram_simp [hq'_eq, hx5_tail], by simpa [hq'_eq, x5, x4, x3, x2, x1] using hinv,
      fun _ _ ↦ rfl⟩
    intro i ⟨hiA, hiW, hiE, hiT, _⟩
    simp [x5, x4, x3, x2, x1, Data.set_regs, Function.update_of_ne hiT,
      Function.update_of_ne hiA, Function.update_of_ne hiE, Function.update_of_ne hiW]
  · have hq'_eq : q' = q ++ [nb] := by simp [q', hmem]
    have hq_lt_n : q.length < g.n := by
      have hcard := Finset.card_le_univ (insert nb q.toFinset)
      rw [Finset.card_insert_of_notMem (by simpa using hmem),
        List.toFinset_card_of_nodup hinv.nodup, Fintype.card_fin] at hcard
      omega
    have hlt : Cond.Holds (.lt rTmp rStamp) x5 := by
      simp only [Cond.holds_lt, hx5_tmp, hx5_stamp]; exact hinv.vis_lt nb hmem
    have hb1 := execBounded_store (w := w) (L := L) hx5_addr hx5_stamp
      (by have := nb.isLt; rcases hd with ⟨_, _, hV, _⟩; omega)
    set y1 := x5.write (visBase + nb.val) (v.val + 1)
    have hb2 := execBounded_add (w := w) (L := L) (d := rAddr) (i := rQBase) (j := rTail) (x := y1)
      (by wram_simp [y1, hx5_q]; rfl) (by wram_simp [y1, hx5_tail]; rfl)
      (hfit.of_le (by rcases hd with ⟨_, _, _, hQ, _⟩; omega))
    set y2 := y1.set rAddr (qBase + q.length)
    have hb3 := execBounded_store (w := w) (L := L) (a := rAddr) (s := rW) (x := y2)
      (by wram_simp [y2]; rfl) (by wram_simp [y2, y1, hx5_w]; rfl)
      (by rcases hd with ⟨_, _, _, hQ, _⟩; omega)
    set y3 := y2.write (qBase + q.length) nb.val
    have hb4 := execBounded_add (w := w) (L := L) (d := rTail) (i := rTail) (j := rOne) (x := y3)
      (by wram_simp [y3, y2, y1, hx5_tail]; rfl) (by wram_simp [y3, y2, y1, hx5_one]; rfl)
      (hfit.of_le (by rcases hd with ⟨_, _, _, hQ, _⟩; omega))
    set y4 := y3.set rTail (q.length + 1)
    refine ⟨y4,
      (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq
        (ExecBounded.branch_pos hlt (hb1.seq (hb2.seq (hb3.seq hb4))))))))).mono (by omega),
      ?_, by wram_simp [y4, y3, y2, y1, hx5_e]; omega, by wram_simp [hq'_eq, y4]; simp, ?_, ?_⟩
    · intro i ⟨hiA, hiW, hiE, hiT, hiTl⟩
      simp [y4, y3, y2, y1, x5, x4, x3, x2, x1, Data.set_regs, Data.write_regs,
        Function.update_of_ne hiTl, Function.update_of_ne hiA, Function.update_of_ne hiT,
        Function.update_of_ne hiE, Function.update_of_ne hiW]
    · have hvq_disj : visBase + g.n ≤ qBase ∨ qBase + g.n ≤ visBase := hd.2.2.2.2.1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hq'_eq, List.nodup_append]
        exact ⟨hinv.nodup, List.nodup_singleton nb, fun a ha b hb heq ↦ by
          simp only [List.mem_singleton] at hb; subst hb; subst heq; exact hmem ha⟩
      · intro i hi
        simp only [hq'_eq] at hi ⊢
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt_i : i < q.length
        · rw [List.getElem_append_left hlt_i]
          have hne1 : qBase + i ≠ qBase + q.length := by omega
          have hne2 : qBase + i ≠ visBase + nb.val := by have := nb.isLt; omega
          simp only [y4, y3, y2, y1, x5, x4, x3, x2, x1, Data.set_mem, Data.write_mem,
            Function.update_of_ne hne1, Function.update_of_ne hne2]
          exact hinv.q_mem i hlt_i
        · have hi_eq : i = q.length := by omega
          subst hi_eq
          simp [List.getElem_append_right le_rfl, y4, y3, Data.set_mem, Data.write_mem]
      · intro w₀ hw₀
        rw [hq'_eq, List.mem_append, List.mem_singleton] at hw₀
        have hne1 : visBase + w₀.val ≠ qBase + q.length := by have := w₀.isLt; omega
        simp only [y4, y3, y2, y1, x5, x4, x3, x2, x1, Data.set_mem, Data.write_mem,
          Function.update_of_ne hne1]
        rcases hw₀ with hw_old | rfl
        · by_cases hwnb : w₀ = nb
          · subst hwnb; simp [Function.update_self]
          · have hne2 : visBase + w₀.val ≠ visBase + nb.val := fun h ↦ hwnb (Fin.ext (by omega))
            rw [Function.update_of_ne hne2]; exact hinv.vis_eq w₀ hw_old
        · simp [Function.update_self]
      · intro w₀ hw₀
        rw [hq'_eq, List.mem_append, List.mem_singleton, not_or] at hw₀
        have hne1 : visBase + w₀.val ≠ qBase + q.length := by have := w₀.isLt; omega
        have hne2 : visBase + w₀.val ≠ visBase + nb.val := fun h ↦ hw₀.2 (Fin.ext (by omega))
        simp only [y4, y3, y2, y1, x5, x4, x3, x2, x1, Data.set_mem, Data.write_mem,
          Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact hinv.vis_lt w₀ hw₀.1
    · intro a ha
      have hne1 : a ≠ qBase + q.length := fun h ↦ ha (Or.inr ⟨by omega, by omega⟩)
      have hne2 : a ≠ visBase + nb.val := fun h ↦ ha (Or.inl ⟨by omega, by have := nb.isLt; omega⟩)
      simp [y4, y3, y2, y1, x5, x4, x3, x2, x1, Data.set_mem, Data.write_mem,
        Function.update_of_ne hne1, Function.update_of_ne hne2]

private lemma scanArcsCode_execBounded {w L offBase arcBase visBase qBase : ℕ} {g : CSRGraph}
    {v u : Fin g.n} {q : List (Fin g.n)} (x : Data 32)
    (hctx : CoreCtx g offBase arcBase visBase qBase x)
    (hd : AuxMemDisj g offBase arcBase visBase qBase L)
    (hcsr : g.HasCSRMem offBase arcBase x.mem)
    (hinv : BFSStateInv g v visBase qBase q x.mem)
    (hStamp : x.regs rStamp = v.val + 1)
    (hE : x.regs rE = g.off u.val) (hEEnd : x.regs rEEnd = g.off (u.val + 1))
    (hTail : x.regs rTail = q.length) (hfit : Fits w L) :
    let q' := appendNewNeighbors q (g.adj u)
    ∃ y, ExecBounded w L scanArcsCode x y (12 * (g.adj u).length + 2) ∧
      (∀ i : Fin 32,
        i ≠ rAddr ∧ i ≠ rW ∧ i ≠ rE ∧ i ≠ rTmp ∧ i ≠ rTail → y.regs i = x.regs i) ∧
      y.regs rTail = q'.length ∧ BFSStateInv g v visBase qBase q' y.mem ∧
      (∀ a, ¬ InAux g visBase qBase a → y.mem a = x.mem a) := by
  have hoff_succ := g.off_succ u
  suffices hgen : ∀ (rem e : ℕ) (_ : e + rem = (g.adj u).length)
      (q0 : List (Fin g.n)) (z : Data 32),
      CoreCtx g offBase arcBase visBase qBase z → g.HasCSRMem offBase arcBase z.mem →
      BFSStateInv g v visBase qBase q0 z.mem → z.regs rStamp = v.val + 1 →
      z.regs rE = g.off u.val + e → z.regs rEEnd = g.off (u.val + 1) →
      z.regs rTail = q0.length →
      ∃ y, ExecBounded w L scanArcsCode z y (12 * rem + 2) ∧
        (∀ i : Fin 32,
          i ≠ rAddr ∧ i ≠ rW ∧ i ≠ rE ∧ i ≠ rTmp ∧ i ≠ rTail → y.regs i = z.regs i) ∧
        y.regs rTail = (appendNewNeighbors q0 ((g.adj u).drop e)).length ∧
        BFSStateInv g v visBase qBase (appendNewNeighbors q0 ((g.adj u).drop e)) y.mem ∧
        (∀ a, ¬ InAux g visBase qBase a → y.mem a = z.mem a) by
    simpa [List.drop_zero] using hgen (g.adj u).length 0 (Nat.zero_add _) q x hctx hcsr hinv
      hStamp (by simpa using hE) hEEnd hTail
  intro rem
  induction rem with
  | zero =>
    intro e he_sum q0 z _ _ hinv0 _ hzE hzEEnd hzTail
    have hdrop : (g.adj u).drop e = [] := List.drop_eq_nil_of_le (by omega)
    have hnot : ¬ Cond.Holds (.lt rE rEEnd) z := by
      simp only [Cond.holds_lt, hzE, hzEEnd, hoff_succ]; omega
    exact ⟨z, ExecBounded.loop_exit hnot, fun _ _ ↦ rfl,
      by simpa [hdrop, appendNewNeighbors_nil] using hzTail,
      by simpa [hdrop, appendNewNeighbors_nil] using hinv0, fun _ _ ↦ rfl⟩
  | succ rem ih =>
    intro e he_sum q0 z hzctx hzcsr hzinv hzStamp hzE hzEEnd hzTail
    have he_lt : e < (g.adj u).length := by omega
    have hcond : Cond.Holds (.lt rE rEEnd) z := by
      simp only [Cond.holds_lt, hzE, hzEEnd, hoff_succ]; omega
    obtain ⟨z1, hbody, hz1reg, hz1E, hz1Tail, hz1inv, hz1keep⟩ :=
      scanArcsBody_execBounded z hzctx hd hzcsr hzinv hzStamp hzE hzTail he_lt hfit
    set nb := (g.adj u)[e]'he_lt
    set q1 := if nb ∈ q0 then q0 else q0 ++ [nb]
    have hz1ctx : CoreCtx g offBase arcBase visBase qBase z1 :=
      ⟨(hz1reg _ (by decide)).trans hzctx.hZero, (hz1reg _ (by decide)).trans hzctx.hOne,
       (hz1reg _ (by decide)).trans hzctx.hN, (hz1reg _ (by decide)).trans hzctx.hM,
       (hz1reg _ (by decide)).trans hzctx.hOff, (hz1reg _ (by decide)).trans hzctx.hArc,
       (hz1reg _ (by decide)).trans hzctx.hVis, (hz1reg _ (by decide)).trans hzctx.hQ⟩
    obtain ⟨y, hrest, hyreg, hyTail, hyinv, hykeep⟩ :=
      ih (e + 1) (by omega) q1 z1 hz1ctx (hasCSRMem_of_mem_eq hd hzcsr hz1keep) hz1inv
        ((hz1reg _ (by decide)).trans hzStamp) hz1E ((hz1reg _ (by decide)).trans hzEEnd) hz1Tail
    have happ_eq : appendNewNeighbors q0 ((g.adj u).drop e) =
        appendNewNeighbors q1 ((g.adj u).drop (e + 1)) := by
      rw [List.drop_eq_getElem_cons he_lt]; rfl
    exact ⟨y, (ExecBounded.loop_iter hcond hbody hrest).mono (by omega),
      fun i hi ↦ (hyreg i hi).trans (hz1reg i hi), by rwa [happ_eq], by rwa [happ_eq],
      fun a ha ↦ (hykeep a ha).trans (hz1keep a ha)⟩

private lemma expandLayerCode_execBounded {w L offBase arcBase visBase qBase : ℕ} {g : CSRGraph}
    {v : Fin g.n} {q : List (Fin g.n)} {head lvlEnd : ℕ} (x : Data 32)
    (hctx : CoreCtx g offBase arcBase visBase qBase x)
    (hd : AuxMemDisj g offBase arcBase visBase qBase L)
    (hcsr : g.HasCSRMem offBase arcBase x.mem)
    (hinv : BFSStateInv g v visBase qBase q x.mem)
    (hStamp : x.regs rStamp = v.val + 1) (hHead : x.regs rHead = head)
    (hLvlEnd : x.regs rLvlEnd = lvlEnd) (hTail : x.regs rTail = q.length)
    (hhl : head ≤ lvlEnd) (hlq : lvlEnd ≤ q.length) (hfit : Fits w L) :
    ∃ (q' : List (Fin g.n)) (y : Data 32),
      ExecBounded w L expandLayerCode x y
        (12 * (∑ i ∈ Finset.Ico head lvlEnd,
            if h : i < q.length then (g.adj (q[i]'h)).length else 0) +
          11 * (lvlEnd - head) + 2) ∧
      (∀ i : Fin 32,
        i ≠ rAddr ∧ i ≠ rU ∧ i ≠ rW ∧ i ≠ rE ∧ i ≠ rEEnd ∧ i ≠ rTmp ∧
        i ≠ rHead ∧ i ≠ rTail → y.regs i = x.regs i) ∧
      y.regs rHead = lvlEnd ∧ y.regs rTail = q'.length ∧ q <+: q' ∧
      (∀ w₀ : Fin g.n, w₀ ∈ q' ↔
        w₀ ∈ q ∨ ∃ (i : ℕ) (hi : i < q.length), head ≤ i ∧ i < lvlEnd ∧
          g.graph.Adj (q[i]'hi) w₀) ∧
      BFSStateInv g v visBase qBase q' y.mem ∧
      (∀ a, ¬ InAux g visBase qBase a → y.mem a = x.mem a) := by
  suffices hgen : ∀ (rem h0 : ℕ) (_ : h0 + rem = lvlEnd) (q0 : List (Fin g.n)) (z : Data 32),
      CoreCtx g offBase arcBase visBase qBase z → g.HasCSRMem offBase arcBase z.mem →
      BFSStateInv g v visBase qBase q0 z.mem → z.regs rStamp = v.val + 1 →
      z.regs rHead = h0 → z.regs rLvlEnd = lvlEnd → z.regs rTail = q0.length →
      lvlEnd ≤ q0.length →
      ∃ (q' : List (Fin g.n)) (y : Data 32),
        ExecBounded w L expandLayerCode z y
          (12 * (∑ i ∈ Finset.Ico h0 lvlEnd,
              if h : i < q0.length then (g.adj (q0[i]'h)).length else 0) +
            11 * rem + 2) ∧
        (∀ i : Fin 32,
          i ≠ rAddr ∧ i ≠ rU ∧ i ≠ rW ∧ i ≠ rE ∧ i ≠ rEEnd ∧ i ≠ rTmp ∧
          i ≠ rHead ∧ i ≠ rTail → y.regs i = z.regs i) ∧
        y.regs rHead = lvlEnd ∧ y.regs rTail = q'.length ∧ q0 <+: q' ∧
        (∀ w₀ : Fin g.n, w₀ ∈ q' ↔
          w₀ ∈ q0 ∨ ∃ (i : ℕ) (hi : i < q0.length), h0 ≤ i ∧ i < lvlEnd ∧
            g.graph.Adj (q0[i]'hi) w₀) ∧
        BFSStateInv g v visBase qBase q' y.mem ∧
        (∀ a, ¬ InAux g visBase qBase a → y.mem a = z.mem a) by
    exact hgen (lvlEnd - head) head (by omega) q x hctx hcsr hinv hStamp hHead hLvlEnd hTail hlq
  intro rem
  induction rem with
  | zero =>
    intro h0 hsum q0 z _ _ hzinv _ hzHead hzLvlEnd hzTail _
    have hh0 : h0 = lvlEnd := by omega
    subst hh0
    have hnot : ¬ Cond.Holds (.lt rHead rLvlEnd) z := by simp [Cond.holds_lt, hzHead, hzLvlEnd]
    refine ⟨q0, z, (ExecBounded.loop_exit hnot).mono (by simp), fun _ _ ↦ rfl, hzHead, hzTail,
      List.prefix_rfl, fun w₀ ↦ ⟨Or.inl, fun h ↦ by
        rcases h with h | ⟨i, _, h1, h2, _⟩
        · exact h
        · omega⟩, hzinv, fun _ _ ↦ rfl⟩
  | succ rem ih =>
    intro h0 hsum q0 z hzctx hzcsr hzinv hzStamp hzHead hzLvlEnd hzTail hlq0
    have hh0_lt : h0 < lvlEnd := by omega
    have hh0_q : h0 < q0.length := by omega
    have hq0_le_n : q0.length ≤ g.n := by
      have hcard := List.toFinset_card_of_nodup hzinv.nodup
      have hle := Finset.card_le_univ q0.toFinset
      rw [Fintype.card_fin] at hle; omega
    have hcond : Cond.Holds (.lt rHead rLvlEnd) z := by
      simp [Cond.holds_lt, hzHead, hzLvlEnd, hh0_lt]
    set u := q0[h0]'hh0_q
    have hs1 := execBounded_add (w := w) (L := L) (d := rAddr) hzctx.hQ hzHead
      (hfit.of_le (by rcases hd with ⟨_, _, _, hQ, _⟩; omega))
    set z1 := z.set rAddr (qBase + h0)
    have hs2 := execBounded_load (w := w) (L := L) (d := rU) (a := rAddr) (x := z1)
      (by wram_simp [z1]) (hzinv.q_mem h0 hh0_q) (by rcases hd with ⟨_, _, _, hQ, _⟩; omega)
    set z2 := z1.set rU u.val
    have hs3 := execBounded_add (w := w) (L := L) (d := rHead) (i := rHead) (j := rOne) (x := z2)
      (by wram_simp [z2, z1, hzHead]; rfl) (by wram_simp [z2, z1, hzctx.hOne]; rfl)
      (hfit.of_le (by rcases hd with ⟨_, _, _, hQ, _⟩; omega))
    set z3 := z2.set rHead (h0 + 1)
    have hs4 := execBounded_add (w := w) (L := L) (d := rAddr) (i := rOffBase) (j := rU) (x := z3)
      (by wram_simp [z3, z2, z1, hzctx.hOff]; rfl) (by wram_simp [z3, z2]; rfl)
      (hfit.of_le (by have := u.isLt; rcases hd with ⟨hO, _⟩; omega))
    set z4 := z3.set rAddr (offBase + u.val)
    have hs5 := execBounded_load (w := w) (L := L) (d := rE) (a := rAddr) (x := z4)
      (by wram_simp [z4]) (hzcsr.off_eq u.val (Nat.le_of_lt u.isLt))
      (by have := u.isLt; rcases hd with ⟨hO, _⟩; omega)
    set z5 := z4.set rE (g.off u.val)
    have hs6 := execBounded_add (w := w) (L := L) (d := rAddr) (i := rAddr) (j := rOne) (x := z5)
      (by wram_simp [z5, z4]; rfl) (by wram_simp [z5, z4, z3, z2, z1, hzctx.hOne]; rfl)
      (hfit.of_le (by have := u.isLt; rcases hd with ⟨hO, _⟩; omega))
    set z6 := z5.set rAddr (offBase + u.val + 1)
    have hs7 := execBounded_load (w := w) (L := L) (d := rEEnd) (a := rAddr) (x := z6)
      (by wram_simp [z6])
      (show z6.mem (offBase + u.val + 1) = g.off (u.val + 1) by
        rw [Nat.add_assoc]; exact hzcsr.off_eq (u.val + 1) u.isLt)
      (by have := u.isLt; rcases hd with ⟨hO, _⟩; omega)
    set z7 := z6.set rEEnd (g.off (u.val + 1))
    have hz7ctx : CoreCtx g offBase arcBase visBase qBase z7 :=
      ⟨by wram_simp [z7, z6, z5, z4, z3, z2, z1, hzctx.hZero],
       by wram_simp [z7, z6, z5, z4, z3, z2, z1, hzctx.hOne],
       by wram_simp [z7, z6, z5, z4, z3, z2, z1, hzctx.hN],
       by wram_simp [z7, z6, z5, z4, z3, z2, z1, hzctx.hM],
       by wram_simp [z7, z6, z5, z4, z3, z2, z1, hzctx.hOff],
       by wram_simp [z7, z6, z5, z4, z3, z2, z1, hzctx.hArc],
       by wram_simp [z7, z6, z5, z4, z3, z2, z1, hzctx.hVis],
       by wram_simp [z7, z6, z5, z4, z3, z2, z1, hzctx.hQ]⟩
    obtain ⟨z8, hscan, hz8reg, hz8Tail, hz8inv, hz8keep⟩ :=
      scanArcsCode_execBounded (v := v) (u := u) (q := q0) z7 hz7ctx hd hzcsr hzinv
        (by wram_simp [z7, z6, z5, z4, z3, z2, z1, hzStamp])
        (by wram_simp [z7, z6, z5]) (by wram_simp [z7])
        (by wram_simp [z7, z6, z5, z4, z3, z2, z1, hzTail]) hfit
    set q1 := appendNewNeighbors q0 (g.adj u)
    have hpref1 : q0 <+: q1 := appendNewNeighbors_prefix q0 (g.adj u)
    have hlen1 : q0.length ≤ q1.length := hpref1.length_le
    have hz8ctx : CoreCtx g offBase arcBase visBase qBase z8 :=
      ⟨(hz8reg _ (by decide)).trans hz7ctx.hZero, (hz8reg _ (by decide)).trans hz7ctx.hOne,
       (hz8reg _ (by decide)).trans hz7ctx.hN, (hz8reg _ (by decide)).trans hz7ctx.hM,
       (hz8reg _ (by decide)).trans hz7ctx.hOff, (hz8reg _ (by decide)).trans hz7ctx.hArc,
       (hz8reg _ (by decide)).trans hz7ctx.hVis, (hz8reg _ (by decide)).trans hz7ctx.hQ⟩
    obtain ⟨q', y, hrest, hyreg, hyHead, hyTail, hpref2, hmem2, hyinv, hykeep⟩ :=
      ih (h0 + 1) (by omega) q1 z8 hz8ctx (hasCSRMem_of_mem_eq hd hzcsr hz8keep) hz8inv
        ((hz8reg _ (by decide)).trans (by wram_simp [z7, z6, z5, z4, z3, z2, z1, hzStamp]))
        ((hz8reg _ (by decide)).trans (by wram_simp [z7, z6, z5, z4, z3]))
        ((hz8reg _ (by decide)).trans (by wram_simp [z7, z6, z5, z4, z3, z2, z1, hzLvlEnd]))
        hz8Tail (by omega)
    have hsum_split :
        (∑ i ∈ Finset.Ico h0 lvlEnd, if h : i < q0.length then (g.adj (q0[i]'h)).length else 0) =
        (g.adj u).length +
        (∑ i ∈ Finset.Ico (h0 + 1) lvlEnd,
          if h : i < q1.length then (g.adj (q1[i]'h)).length else 0) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot hh0_lt]
      simp only [hh0_q, ↓reduceDIte, u]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < q0.length := by have := (Finset.mem_Ico.mp hi).2; omega
      have hi_lt1 : i < q1.length := lt_of_lt_of_le hi_lt hlen1
      simp only [hi_lt, hi_lt1, ↓reduceDIte, List.IsPrefix.getElem hpref1 hi_lt]
    have hbody := hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hs7.seq hscan))))))
    refine ⟨q', y, (ExecBounded.loop_iter hcond hbody hrest).mono
      (by rw [hsum_split]; omega), ?_, hyHead, hyTail, hpref1.trans hpref2, ?_, hyinv,
      fun a ha ↦ (hykeep a ha).trans (hz8keep a ha)⟩
    · intro i ⟨hiA, hiU, hiW, hiE, hiEE, hiT, hiH, hiTl⟩
      rw [hyreg i ⟨hiA, hiU, hiW, hiE, hiEE, hiT, hiH, hiTl⟩,
        hz8reg i ⟨hiA, hiW, hiE, hiT, hiTl⟩]
      simp [z7, z6, z5, z4, z3, z2, z1, Data.set_regs,
        Function.update_of_ne hiEE, Function.update_of_ne hiA, Function.update_of_ne hiE,
        Function.update_of_ne hiH, Function.update_of_ne hiU]
    · intro w₀
      rw [hmem2 w₀]
      simp only [q1, mem_appendNewNeighbors_iff, g.mem_adj_iff]
      constructor
      · rintro ((hw0 | hadj) | ⟨i, hi1, hi_lo, hi_hi, hadj⟩)
        · exact Or.inl hw0
        · exact Or.inr ⟨h0, hh0_q, le_rfl, hh0_lt, hadj⟩
        · have hi0 : i < q0.length := by omega
          rw [← List.IsPrefix.getElem hpref1 hi0] at hadj
          exact Or.inr ⟨i, hi0, by omega, hi_hi, hadj⟩
      · rintro (hw0 | ⟨i, hi0, hi_lo, hi_hi, hadj⟩)
        · exact Or.inl (Or.inl hw0)
        · rcases eq_or_lt_of_le hi_lo with rfl | hgt
          · exact Or.inl (Or.inr hadj)
          · have hi1 : i < q1.length := lt_of_lt_of_le hi0 hlen1
            refine Or.inr ⟨i, hi1, by omega, hi_hi, ?_⟩
            rwa [← List.IsPrefix.getElem hpref1 hi0]

private lemma updateLayerBoundsCode_execBounded {w L : ℕ} {g : CSRGraph}
    {depth lvlEnd tail aV gV : ℕ} (x : Data 32)
    (hZero : x.regs rZero = 0) (hOne : x.regs rOne = 1)
    (hLvlEnd : x.regs rLvlEnd = lvlEnd) (hTail : x.regs rTail = tail)
    (hDepth : x.regs rDepth = depth) (hAV : x.regs rAlphaV = aV) (hGV : x.regs rGammaV = gV)
    (h1 : 1 ≤ lvlEnd) (_hle : lvlEnd ≤ tail) (htail_n : tail ≤ g.n) (hdepth_n : depth + 1 ≤ g.n)
    (hfit : Fits w (3 * g.n + 2)) :
    ∃ y, ExecBounded w L updateLayerBoundsCode x y 22 ∧
      (∀ i : Fin 32,
        i ≠ rDepth ∧ i ≠ rLvlEnd ∧ i ≠ rU ∧ i ≠ rW ∧ i ≠ rTmp ∧
        i ≠ rAlphaV ∧ i ≠ rGammaV → y.regs i = x.regs i) ∧
      y.mem = x.mem ∧
      (lvlEnd < tail →
        y.regs rDepth = depth + 1 ∧ y.regs rLvlEnd = tail ∧
        y.regs rAlphaV = max aV (natCeilDiv (tail - 1) (2 * (depth + 1))) ∧
        y.regs rGammaV = max gV (natCeilDiv (tail - 1) (depth + 1))) ∧
      (lvlEnd = tail →
        y.regs rDepth = depth ∧ y.regs rLvlEnd = lvlEnd ∧
        y.regs rAlphaV = aV ∧ y.regs rGammaV = gV) := by
  have hregOnly : IsRegOnlyCode updateLayerBoundsCode := by decide
  suffices h : ∃ y, ExecWithin w updateLayerBoundsCode x y 22 ∧
      (∀ i : Fin 32,
        i ≠ rDepth ∧ i ≠ rLvlEnd ∧ i ≠ rU ∧ i ≠ rW ∧ i ≠ rTmp ∧
        i ≠ rAlphaV ∧ i ≠ rGammaV → y.regs i = x.regs i) ∧
      y.mem = x.mem ∧
      (lvlEnd < tail →
        y.regs rDepth = depth + 1 ∧ y.regs rLvlEnd = tail ∧
        y.regs rAlphaV = max aV (natCeilDiv (tail - 1) (2 * (depth + 1))) ∧
        y.regs rGammaV = max gV (natCeilDiv (tail - 1) (depth + 1))) ∧
      (lvlEnd = tail →
        y.regs rDepth = depth ∧ y.regs rLvlEnd = lvlEnd ∧
        y.regs rAlphaV = aV ∧ y.regs rGammaV = gV) by
    rcases h with ⟨y, hy, rest⟩
    exact ⟨y, ExecBounded.of_execWithin_regOnly hregOnly hy, rest⟩
  refine WP.exists_execWithin ?_
  unfold updateLayerBoundsCode
  by_cases hlt : lvlEnd < tail
  · have hf1 : Fits w (depth + 1) := hfit.of_le (by omega)
    have hf2 : Fits w (tail - 1) := hfit.of_le (by omega)
    have hf3 : Fits w ((depth + 1) + (depth + 1)) := hfit.of_le (by omega)
    have hf4 : Fits w ((tail - 1) + ((depth + 1) + (depth + 1))) := hfit.of_le (by omega)
    have hf5 : Fits w (((tail - 1) + ((depth + 1) + (depth + 1))) - 1) := hfit.of_le (by omega)
    have hf6 : Fits w ((((tail - 1) + ((depth + 1) + (depth + 1))) - 1) /
        ((depth + 1) + (depth + 1))) :=
      hfit.of_le ((Nat.div_le_self _ _).trans (by omega))
    have hf7 : Fits w ((tail - 1) + (depth + 1)) := hfit.of_le (by omega)
    have hf8 : Fits w (((tail - 1) + (depth + 1)) - 1) := hfit.of_le (by omega)
    have hf9 : Fits w ((((tail - 1) + (depth + 1)) - 1) / (depth + 1)) :=
      hfit.of_le ((Nat.div_le_self _ _).trans (by omega))
    wram_exec [hZero, hOne, hLvlEnd, hTail, hDepth, hAV, hGV, hlt,
      hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9]
    all_goals
      refine ⟨fun i ⟨hD, hL, hU, hW, hT, hA, hG⟩ ↦ by wram_simp, rfl,
        fun _ ↦ ⟨by wram_simp, by wram_simp, ?_, ?_⟩, fun heq ↦ by omega⟩
    all_goals
      wram_simp
      rw [natCeilDiv_eq_add_sub_one_div (by omega)]
      have h2d : 2 * (depth + 1) = (depth + 1) + (depth + 1) := by omega
      try rw [h2d]
      omega
  · wram_exec [hZero, hOne, hLvlEnd, hTail, hDepth, hAV, hGV, hlt]
    refine ⟨fun i ⟨hD, hL, hU, hW, hT, hA, hG⟩ ↦ by wram_simp, rfl,
      fun hc ↦ absurd hc hlt, fun _ ↦ ⟨by wram_simp [hDepth], by wram_simp [hLvlEnd],
        by wram_simp [hAV], by wram_simp [hGV]⟩⟩

private lemma bfsAccCode_execBounded {w L : ℕ} {v a gA aV gV : ℕ} (x : Data 32)
    (hZero : x.regs rZero = 0) (hOne : x.regs rOne = 1)
    (hV : x.regs rV = v) (hA : x.regs rAlpha = a) (hG : x.regs rGamma = gA)
    (hAV : x.regs rAlphaV = aV) (hGV : x.regs rGammaV = gV) (hfit : Fits w (v + 1)) :
    ∃ y, ExecBounded w L bfsAccCode x y 10 ∧
      (∀ i : Fin 32, i ≠ rAlpha ∧ i ≠ rGamma ∧ i ≠ rV ∧ i ≠ rTmp → y.regs i = x.regs i) ∧
      y.mem = x.mem ∧ y.regs rAlpha = max a aV ∧
      y.regs rGamma = (if v = 0 then gV else min gA gV) ∧ y.regs rV = v + 1 := by
  have hregOnly : IsRegOnlyCode bfsAccCode := by decide
  suffices h : ∃ y, ExecWithin w bfsAccCode x y 10 ∧
      (∀ i : Fin 32, i ≠ rAlpha ∧ i ≠ rGamma ∧ i ≠ rV ∧ i ≠ rTmp → y.regs i = x.regs i) ∧
      y.mem = x.mem ∧ y.regs rAlpha = max a aV ∧
      y.regs rGamma = (if v = 0 then gV else min gA gV) ∧ y.regs rV = v + 1 by
    rcases h with ⟨y, hy, rest⟩
    exact ⟨y, ExecBounded.of_execWithin_regOnly hregOnly hy, rest⟩
  refine WP.exists_execWithin ?_
  unfold bfsAccCode
  wram_exec [hZero, hOne, hV, hA, hG, hAV, hGV, hfit]
  all_goals
    refine ⟨fun i ⟨h1, h2, h3, h4⟩ ↦ by wram_simp, rfl,
      by wram_simp; omega, by wram_simp; split_ifs; omega, by wram_simp⟩

/-- Layer-loop invariant inside `bfsFromVCode`. -/
private structure LayerLoopInv (g : CSRGraph) (v : Fin g.n) (visBase qBase d : ℕ)
    (q : List (Fin g.n)) (x : Data 32) : Prop where
  inv : BFSStateInv g v visBase qBase q x.mem
  mem_iff : ∀ u : Fin g.n, u ∈ q ↔ u ∈ g.bfsBall v d
  head_le : x.regs rHead ≤ q.length
  head_eq : ∀ i (hi : i < q.length), x.regs rHead ≤ i ↔ g.graph.dist v (q[i]'hi) = d
  lvl_eq : x.regs rLvlEnd = q.length
  tail_eq : x.regs rTail = q.length
  depth_eq : x.regs rDepth = d
  alphaV_eq : x.regs rAlphaV =
    (Finset.Icc 1 d).sup fun k ↦ natCeilDiv (kHopNeighborhood g.graph v k).card (2 * k)
  gammaV_eq : x.regs rGammaV =
    (Finset.Icc 1 d).sup fun k ↦ natCeilDiv (kHopNeighborhood g.graph v k).card k

private lemma sum_deg_layer_eq {g : CSRGraph} {v : Fin g.n} {visBase qBase d : ℕ}
    {q : List (Fin g.n)} {z : Data 32} (hlinv : LayerLoopInv g v visBase qBase d q z) :
    (∑ i ∈ Finset.Ico (z.regs rHead) q.length,
      if h : i < q.length then (g.adj (q[i]'h)).length else 0) =
    ∑ u ∈ (g.bfsBall v d).filter (fun u ↦ g.graph.dist v u = d), (g.adj u).length := by
  refine Finset.sum_nbij' (fun i ↦ if h : i < q.length then q[i]'h else v)
    (fun u ↦ q.idxOf u) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have hi1 := (Finset.mem_Ico.mp hi).1; have hi2 := (Finset.mem_Ico.mp hi).2
    simp only [hi2, ↓reduceDIte, Finset.mem_filter]
    exact ⟨(hlinv.mem_iff _).mp (List.getElem_mem hi2), (hlinv.head_eq i hi2).mp hi1⟩
  · intro u hu
    rw [Finset.mem_filter] at hu
    have huq : u ∈ q := (hlinv.mem_iff u).mpr hu.1
    have hidx_lt : q.idxOf u < q.length := List.idxOf_lt_length_iff.mpr huq
    have hget : q[q.idxOf u]'hidx_lt = u := List.getElem_idxOf hidx_lt
    exact Finset.mem_Ico.mpr ⟨(hlinv.head_eq _ hidx_lt).mpr (by rw [hget]; exact hu.2), hidx_lt⟩
  · intro i hi
    have hi2 := (Finset.mem_Ico.mp hi).2
    simp only [hi2, ↓reduceDIte]; exact hlinv.inv.nodup.idxOf_getElem i hi2
  · intro u hu
    have huq : u ∈ q := (hlinv.mem_iff u).mpr (Finset.mem_filter.mp hu).1
    have hidx_lt : q.idxOf u < q.length := List.idxOf_lt_length_iff.mpr huq
    simp only [hidx_lt, ↓reduceDIte]; exact List.getElem_idxOf hidx_lt
  · intro i hi
    have hi2 := (Finset.mem_Ico.mp hi).2; simp only [hi2, ↓reduceDIte]

private lemma head_lt_of_layerLoopInv {g : CSRGraph} {v : Fin g.n} {visBase qBase d : ℕ}
    {q : List (Fin g.n)} {z : Data 32} (hlinv : LayerLoopInv g v visBase qBase d q z)
    (hd : d ≤ eccentricity g.graph v) : z.regs rHead < q.length := by
  obtain ⟨w, hrw, hdw⟩ := g.exists_reachable_dist_eq v hd
  have hwq : w ∈ q := (hlinv.mem_iff w).mpr (g.mem_bfsBall.mpr ⟨hrw, le_of_eq hdw⟩)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwq
  have hle := (hlinv.head_eq i hi).mpr hdw
  omega

private lemma bfsFromVCode_execBounded {w L offBase arcBase visBase qBase : ℕ} {g : CSRGraph}
    {v : Fin g.n} {a gA : ℕ} (x : Data 32)
    (hctx : CoreCtx g offBase arcBase visBase qBase x)
    (hd : AuxMemDisj g offBase arcBase visBase qBase L)
    (hcsr : g.HasCSRMem offBase arcBase x.mem)
    (hvis_lt : ∀ u : Fin g.n, x.mem (visBase + u.val) < v.val + 1)
    (hV : x.regs rV = v.val) (hA : x.regs rAlpha = a) (hG : x.regs rGamma = gA)
    (hm : 1 ≤ g.m) (hfitL : Fits w L) (hfit3n : Fits w (3 * g.n + 2)) :
    ∃ y, ExecBounded w L bfsFromVCode x y (160 * g.m) ∧
      (∀ i : Fin 32, i.val < 12 ∨ 28 ≤ i.val → y.regs i = x.regs i) ∧
      y.regs rAlpha = max a (alphaVertex g.graph v) ∧
      y.regs rGamma =
        (if v.val = 0 then gammaVertex g.graph v else min gA (gammaVertex g.graph v)) ∧
      y.regs rV = v.val + 1 ∧
      (∀ u : Fin g.n, y.mem (visBase + u.val) < v.val + 2) ∧
      (∀ addr, ¬ InAux g visBase qBase addr → y.mem addr = x.mem addr) := by
  have hvq_disj : visBase + g.n ≤ qBase ∨ qBase + g.n ≤ visBase := hd.2.2.2.2.1
  have hs1 := execBounded_add (w := w) (L := L) (d := rStamp) hV hctx.hOne
    (hfit3n.of_le (by have := v.isLt; omega))
  set s1 := x.set rStamp (v.val + 1)
  have hs2 := execBounded_add (w := w) (L := L) (d := rAddr) (i := rVisBase) (j := rV) (x := s1)
    (by wram_simp [s1, hctx.hVis]; rfl) (by wram_simp [s1, hV]; rfl)
    (hfitL.of_le (by have := v.isLt; rcases hd with ⟨_, _, hV', _⟩; omega))
  set s2 := s1.set rAddr (visBase + v.val)
  have hs3 := execBounded_store (w := w) (L := L) (a := rAddr) (s := rStamp) (x := s2)
    (by wram_simp [s2]; rfl) (by wram_simp [s2, s1]; rfl)
    (by have := v.isLt; rcases hd with ⟨_, _, hV', _⟩; omega)
  set s3 := s2.write (visBase + v.val) (v.val + 1)
  have hs4 := execBounded_store (w := w) (L := L) (a := rQBase) (s := rV) (x := s3)
    (by wram_simp [s3, s2, s1, hctx.hQ]; rfl) (by wram_simp [s3, s2, s1, hV]; rfl)
    (by have := v.isLt; rcases hd with ⟨_, _, _, hQ', _⟩; omega)
  set s4 := s3.write qBase v.val
  set s5 :=
    ((((((s4.set rHead 0).set rTail 1).set rLvlEnd 1).set rDepth 0).set rAlphaV 0).set rGammaV 0)
  have hs5 : ExecBounded w L
      (ram[
        rHead ← rZero; rTail ← rOne; rLvlEnd ← rOne;
        rDepth ← rZero; rAlphaV ← rZero; rGammaV ← rZero
      ] : Code .standard 32) s4 s5 6 := by
    refine ExecBounded.of_execWithin_regOnly (by decide) (WP.execWithin ?_)
    have h0 : s4.regs rZero = 0 := by wram_simp [s4, s3, s2, s1, hctx.hZero]
    have h1 : s4.regs rOne = 1 := by wram_simp [s4, s3, s2, s1, hctx.hOne]
    wram_exec [h0, h1]; rfl
  have hsetup : ExecBounded w L bfsInitCode x s5 10 :=
    (hs1.seq (hs2.seq (hs3.seq (hs4.seq hs5)))).mono (by omega)
  have hs5_keep : ∀ addr, ¬ InAux g visBase qBase addr → s5.mem addr = x.mem addr := by
    intro addr hna
    have hne1 : addr ≠ qBase := fun h ↦ hna (Or.inr ⟨by omega, by have := v.isLt; omega⟩)
    have hne2 : addr ≠ visBase + v.val := fun h ↦ hna (Or.inl ⟨by omega, by have := v.isLt; omega⟩)
    simp [s5, s4, s3, s2, s1, Data.set_mem, Data.write_mem,
      Function.update_of_ne hne1, Function.update_of_ne hne2]
  have hs5_inv0 : LayerLoopInv g v visBase qBase 0 [v] s5 := by
    refine ⟨⟨List.nodup_singleton v, ?_, ?_, ?_⟩, fun u ↦ by simp [g.bfsBall_zero],
      by wram_simp [s5]; omega, ?_, by wram_simp [s5]; rfl, by wram_simp [s5]; rfl,
      by wram_simp [s5], by wram_simp [s5]; simp, by wram_simp [s5]; simp⟩
    · intro i hi; have hi0 : i = 0 := by simpa using hi
      subst hi0; simp [s5, s4, Data.set_mem, Data.write_mem]
    · intro u hu; simp only [List.mem_singleton] at hu; subst u
      have hne : visBase + v.val ≠ qBase := by have := v.isLt; omega
      simp [s5, s4, s3, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
    · intro u hu; simp only [List.mem_singleton] at hu
      have hne1 : visBase + u.val ≠ qBase := by have := u.isLt; omega
      have hne2 : visBase + u.val ≠ visBase + v.val := fun h ↦ hu (Fin.ext (by omega))
      simp only [s5, s4, s3, s2, s1, Data.set_mem, Data.write_mem,
        Function.update_of_ne hne1, Function.update_of_ne hne2]
      exact hvis_lt u
    · intro i hi; have hi0 : i = 0 := by simpa using hi
      subst hi0; wram_simp [s5]; simp
  set ecc := eccentricity g.graph v
  have hlayer_loop :
      ∀ (rem d : ℕ) (_ : d + rem = ecc) (q : List (Fin g.n)) (z : Data 32),
        CoreCtx g offBase arcBase visBase qBase z → g.HasCSRMem offBase arcBase z.mem →
        z.regs rStamp = v.val + 1 → LayerLoopInv g v visBase qBase d q z →
        (∀ i : Fin 32, i.val < 16 ∨ 28 ≤ i.val → z.regs i = s5.regs i) →
        (∀ addr, ¬ InAux g visBase qBase addr → z.mem addr = s5.mem addr) →
        ∃ y, ExecBounded w L
            (.loop (.lt rHead rTail) ram[ ⟪expandLayerCode⟫; ⟪updateLayerBoundsCode⟫ ]) z y
            (12 * (∑ u ∈ g.bfsBall v ecc \ g.bfsBall v d, (g.adj u).length) +
             12 * (∑ u ∈ (g.bfsBall v d).filter (fun u ↦ g.graph.dist v u = d), (g.adj u).length) +
             11 * ((g.bfsBall v ecc).card - z.regs rHead) + 26 * (rem + 1) + 2) ∧
          (∀ i : Fin 32, i.val < 16 ∨ 28 ≤ i.val → y.regs i = s5.regs i) ∧
          y.regs rAlphaV = alphaVertex g.graph v ∧ y.regs rGammaV = gammaVertex g.graph v ∧
          (∀ u : Fin g.n, y.mem (visBase + u.val) < v.val + 2) ∧
          (∀ addr, ¬ InAux g visBase qBase addr → y.mem addr = s5.mem addr) := by
    intro rem
    induction rem with
    | zero =>
      intro d hsum q z hzctx hzcsr hzStamp hlinv hzreg hzkeep
      have hd_eq : d = ecc := by omega
      subst hd_eq
      have hhead_lt := head_lt_of_layerLoopInv hlinv le_rfl
      have hcond : Cond.Holds (.lt rHead rTail) z := by
        simp only [Cond.holds_lt, hlinv.tail_eq]; exact hhead_lt
      obtain ⟨q', z1, hexp, hz1reg, hz1Head, hz1Tail, _, hmem', hz1inv, hz1keep⟩ :=
        expandLayerCode_execBounded (v := v) (q := q) (head := z.regs rHead) (lvlEnd := q.length)
          z hzctx hd hzcsr hlinv.inv hzStamp rfl hlinv.lvl_eq hlinv.tail_eq hlinv.head_le le_rfl
          hfitL
      have hq'_mem : ∀ u : Fin g.n, u ∈ q' ↔ u ∈ g.bfsBall v ecc := by
        intro u; rw [hmem' u, ← g.bfsBall_succ_eq_of_ge v le_rfl, g.bfsBall_succ_iff v u ecc]
        constructor
        · rintro (huq | ⟨i, hi, hlo, _, hadj⟩)
          · exact Or.inl ((hlinv.mem_iff u).mp huq)
          · exact Or.inr ⟨q[i]'hi, (hlinv.mem_iff _).mp (List.getElem_mem hi),
              (hlinv.head_eq i hi).mp hlo, hadj⟩
        · rintro (hu | ⟨x, hx, hdx, hadj⟩)
          · exact Or.inl ((hlinv.mem_iff u).mpr hu)
          · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hlinv.mem_iff x).mpr hx)
            exact Or.inr ⟨i, hi, (hlinv.head_eq i hi).mpr hdx, hi, hadj⟩
      have hq'_len : q'.length = q.length := by
        have h1 := List.toFinset_card_of_nodup hz1inv.nodup
        have h2 := List.toFinset_card_of_nodup hlinv.inv.nodup
        have hfs : q'.toFinset = q.toFinset := by ext u; simp [hq'_mem, hlinv.mem_iff]
        have h3 : q'.toFinset.card = q.toFinset.card := congrArg Finset.card hfs
        omega
      have hq_len_ball : q.length = (g.bfsBall v ecc).card := by
        have h2 := List.toFinset_card_of_nodup hlinv.inv.nodup
        have hfs : q.toFinset = g.bfsBall v ecc := by ext u; simp [hlinv.mem_iff]
        have h3 : q.toFinset.card = (g.bfsBall v ecc).card := congrArg Finset.card hfs
        omega
      have hpos_q : 1 ≤ q.length := by
        rw [hq_len_ball]
        exact Finset.card_pos.mpr ⟨v, g.mem_bfsBall.mpr ⟨SimpleGraph.Reachable.refl v, by simp⟩⟩
      have hq_le_n : q.length ≤ g.n := by
        rw [hq_len_ball]; exact (Finset.card_le_univ _).trans (by simp)
      obtain ⟨z2, hupd, hz2reg, hz2mem, _, hz2eq⟩ :=
        updateLayerBoundsCode_execBounded (g := g) (depth := ecc)
          (lvlEnd := q.length) (tail := q'.length) (aV := z.regs rAlphaV) (gV := z.regs rGammaV)
          z1 ((hz1reg _ (by decide)).trans hzctx.hZero) ((hz1reg _ (by decide)).trans hzctx.hOne)
          ((hz1reg _ (by decide)).trans hlinv.lvl_eq) hz1Tail
          ((hz1reg _ (by decide)).trans hlinv.depth_eq)
          ((hz1reg _ (by decide)).trans rfl) ((hz1reg _ (by decide)).trans rfl)
          hpos_q (by omega) (by omega) (g.eccentricity_lt_n v) hfit3n
      obtain ⟨_, _, hz2A, hz2G⟩ := hz2eq hq'_len.symm
      have hexit : ¬ Cond.Holds (.lt rHead rTail) z2 := by
        simp only [Cond.holds_lt, hz2reg rHead (by decide), hz2reg rTail (by decide),
          hz1Head, hz1Tail, hq'_len, Nat.lt_irrefl, not_false_eq_true]
      have hrun := ExecBounded.loop_iter hcond (hexp.seq hupd) (ExecBounded.loop_exit hexit)
      have haV_eq : z2.regs rAlphaV = alphaVertex g.graph v := by
        rw [hz2A, hlinv.alphaV_eq]
        refine le_antisymm
          (Finset.sup_le fun k hk ↦
            le_alphaVertex_of_mem (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)
          (alphaVertex_le_iff.mpr fun k hk1 hke ↦
            Finset.le_sup (f := fun j ↦ natCeilDiv (kHopNeighborhood g.graph v j).card (2 * j))
              (Finset.mem_Icc.mpr ⟨hk1, hke⟩))
      have hgV_eq : z2.regs rGammaV = gammaVertex g.graph v := by
        rw [hz2G, hlinv.gammaV_eq]
        refine le_antisymm
          (Finset.sup_le fun k hk ↦
            le_gammaVertex_of_mem (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)
          (gammaVertex_le_iff.mpr fun k hk1 hke ↦
            Finset.le_sup (f := fun j ↦ natCeilDiv (kHopNeighborhood g.graph v j).card j)
              (Finset.mem_Icc.mpr ⟨hk1, hke⟩))
      refine ⟨z2, hrun.mono (by rw [sum_deg_layer_eq hlinv, hq_len_ball]; simp), ?_,
        haV_eq, hgV_eq, ?_,
        fun addr hna ↦ by rw [hz2mem, hz1keep addr hna, hzkeep addr hna]⟩
      · intro i hi
        have h1 : i ≠ rDepth ∧ i ≠ rLvlEnd ∧ i ≠ rU ∧ i ≠ rW ∧ i ≠ rTmp ∧
            i ≠ rAlphaV ∧ i ≠ rGammaV := by
          rcases hi with h | h <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            intro heq <;> subst heq <;> simp at h
        have h2 : i ≠ rAddr ∧ i ≠ rU ∧ i ≠ rW ∧ i ≠ rE ∧ i ≠ rEEnd ∧ i ≠ rTmp ∧
            i ≠ rHead ∧ i ≠ rTail := by
          rcases hi with h | h <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            intro heq <;> subst heq <;> simp at h
        rw [hz2reg i h1, hz1reg i h2, hzreg i hi]
      · intro u; rw [hz2mem]
        by_cases hu : u ∈ q'
        · rw [hz1inv.vis_eq u hu]; omega
        · have := hz1inv.vis_lt u hu; omega
    | succ rem ih =>
      intro d hsum q z hzctx hzcsr hzStamp hlinv hzreg hzkeep
      have hd_lt : d < ecc := by omega
      have hhead_lt := head_lt_of_layerLoopInv hlinv (by omega)
      have hcond : Cond.Holds (.lt rHead rTail) z := by
        simp only [Cond.holds_lt, hlinv.tail_eq]; exact hhead_lt
      obtain ⟨q', z1, hexp, hz1reg, hz1Head, hz1Tail, hpref, hmem', hz1inv, hz1keep⟩ :=
        expandLayerCode_execBounded (v := v) (q := q) (head := z.regs rHead) (lvlEnd := q.length)
          z hzctx hd hzcsr hlinv.inv hzStamp rfl hlinv.lvl_eq hlinv.tail_eq hlinv.head_le le_rfl
          hfitL
      have hq'_mem : ∀ u : Fin g.n, u ∈ q' ↔ u ∈ g.bfsBall v (d + 1) := by
        intro u; rw [hmem' u, g.bfsBall_succ_iff v u d]
        constructor
        · rintro (huq | ⟨i, hi, hlo, _, hadj⟩)
          · exact Or.inl ((hlinv.mem_iff u).mp huq)
          · exact Or.inr ⟨q[i]'hi, (hlinv.mem_iff _).mp (List.getElem_mem hi),
              (hlinv.head_eq i hi).mp hlo, hadj⟩
        · rintro (hu | ⟨x, hx, hdx, hadj⟩)
          · exact Or.inl ((hlinv.mem_iff u).mpr hu)
          · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hlinv.mem_iff x).mpr hx)
            exact Or.inr ⟨i, hi, (hlinv.head_eq i hi).mpr hdx, hi, hadj⟩
      have hq_len_ball : q.length = (g.bfsBall v d).card := by
        have h2 := List.toFinset_card_of_nodup hlinv.inv.nodup
        have hfs : q.toFinset = g.bfsBall v d := by ext u; simp [hlinv.mem_iff]
        have h3 : q.toFinset.card = (g.bfsBall v d).card := congrArg Finset.card hfs
        omega
      have hq'_len_ball : q'.length = (g.bfsBall v (d + 1)).card := by
        have h1 := List.toFinset_card_of_nodup hz1inv.nodup
        have hfs : q'.toFinset = g.bfsBall v (d + 1) := by ext u; simp [hq'_mem]
        have h3 : q'.toFinset.card = (g.bfsBall v (d + 1)).card := congrArg Finset.card hfs
        omega
      have hstrict : q.length < q'.length := by
        rw [hq_len_ball, hq'_len_ball]; exact g.card_bfsBall_strictMono v hd_lt
      have hpos_q : 1 ≤ q.length := by
        rw [hq_len_ball]
        exact Finset.card_pos.mpr ⟨v, g.mem_bfsBall.mpr ⟨SimpleGraph.Reachable.refl v, by simp⟩⟩
      have hq'_le_n : q'.length ≤ g.n := by
        rw [hq'_len_ball]; exact (Finset.card_le_univ _).trans (by simp)
      have hd1_le_n : d + 1 ≤ g.n := by
        have := g.eccentricity_lt_n v; omega
      obtain ⟨z2, hupd, hz2reg, hz2mem, hz2lt, _⟩ :=
        updateLayerBoundsCode_execBounded (g := g) (depth := d)
          (lvlEnd := q.length) (tail := q'.length) (aV := z.regs rAlphaV) (gV := z.regs rGammaV)
          z1 ((hz1reg _ (by decide)).trans hzctx.hZero) ((hz1reg _ (by decide)).trans hzctx.hOne)
          ((hz1reg _ (by decide)).trans hlinv.lvl_eq) hz1Tail
          ((hz1reg _ (by decide)).trans hlinv.depth_eq)
          ((hz1reg _ (by decide)).trans rfl) ((hz1reg _ (by decide)).trans rfl)
          hpos_q (Nat.le_of_lt hstrict) hq'_le_n hd1_le_n hfit3n
      obtain ⟨hz2Depth, hz2Lvl, hz2AV, hz2GV⟩ := hz2lt hstrict
      have hz2ctx : CoreCtx g offBase arcBase visBase qBase z2 :=
        ⟨(hz2reg _ (by decide)).trans ((hz1reg _ (by decide)).trans hzctx.hZero),
         (hz2reg _ (by decide)).trans ((hz1reg _ (by decide)).trans hzctx.hOne),
         (hz2reg _ (by decide)).trans ((hz1reg _ (by decide)).trans hzctx.hN),
         (hz2reg _ (by decide)).trans ((hz1reg _ (by decide)).trans hzctx.hM),
         (hz2reg _ (by decide)).trans ((hz1reg _ (by decide)).trans hzctx.hOff),
         (hz2reg _ (by decide)).trans ((hz1reg _ (by decide)).trans hzctx.hArc),
         (hz2reg _ (by decide)).trans ((hz1reg _ (by decide)).trans hzctx.hVis),
         (hz2reg _ (by decide)).trans ((hz1reg _ (by decide)).trans hzctx.hQ)⟩
      have hz2Head : z2.regs rHead = q.length := (hz2reg _ (by decide)).trans hz1Head
      have hcnt : q'.length - 1 = (kHopNeighborhood g.graph v (d + 1)).card := by
        rw [hq'_len_ball, g.card_bfsBall_eq]; omega
      have hIcc_succ : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hlinv' : LayerLoopInv g v visBase qBase (d + 1) q' z2 := by
        refine ⟨hz2mem ▸ hz1inv, hq'_mem, by omega, ?_, hz2Lvl,
          (hz2reg _ (by decide)).trans hz1Tail, hz2Depth, ?_, ?_⟩
        · intro i hi; rw [hz2Head]
          constructor
          · intro hge
            have hnotin : q'[i]'hi ∉ q := by
              intro hmemq
              obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmemq
              have hj' : j < q'.length := lt_of_lt_of_le hj hpref.length_le
              have heq' : q'[j]'hj' = q'[i]'hi := by
                rw [← List.IsPrefix.getElem hpref hj, hjeq]
              have hij := (List.Nodup.getElem_inj_iff hz1inv.nodup).mp heq'
              omega
            have h1 := (hq'_mem (q'[i]'hi)).mp (List.getElem_mem hi)
            have h2 := mt (hlinv.mem_iff (q'[i]'hi)).mpr hnotin
            rw [g.mem_bfsBall] at h1 h2
            have hgt : d < g.graph.dist v (q'[i]'hi) := by
              by_contra hle; exact h2 ⟨h1.1, not_lt.mp hle⟩
            omega
          · intro hdist; by_contra hlt
            have hiq : i < q.length := not_le.mp hlt
            have hmemq : q'[i]'hi ∈ q := by
              rw [← List.IsPrefix.getElem hpref hiq]; exact List.getElem_mem hiq
            have hle := (g.mem_bfsBall.mp ((hlinv.mem_iff _).mp hmemq)).2; omega
        · rw [hz2AV, hlinv.alphaV_eq, hcnt, hIcc_succ, Finset.sup_insert, Nat.max_comm]
        · rw [hz2GV, hlinv.gammaV_eq, hcnt, hIcc_succ, Finset.sup_insert, Nat.max_comm]
      have hz2reg_s5 : ∀ i : Fin 32, i.val < 16 ∨ 28 ≤ i.val → z2.regs i = s5.regs i := by
        intro i hi
        have h1 : i ≠ rDepth ∧ i ≠ rLvlEnd ∧ i ≠ rU ∧ i ≠ rW ∧ i ≠ rTmp ∧
            i ≠ rAlphaV ∧ i ≠ rGammaV := by
          rcases hi with h | h <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            intro heq <;> subst heq <;> simp at h
        have h2 : i ≠ rAddr ∧ i ≠ rU ∧ i ≠ rW ∧ i ≠ rE ∧ i ≠ rEEnd ∧ i ≠ rTmp ∧
            i ≠ rHead ∧ i ≠ rTail := by
          rcases hi with h | h <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            intro heq <;> subst heq <;> simp at h
        rw [hz2reg i h1, hz1reg i h2, hzreg i hi]
      obtain ⟨y, hrest, hyreg, hyA, hyG, hyvis, hykeep⟩ :=
        ih (d + 1) (by omega) q' z2 hz2ctx
          (hasCSRMem_of_mem_eq hd hzcsr (fun a ha ↦ by rw [hz2mem, hz1keep a ha]))
          ((hz2reg _ (by decide)).trans ((hz1reg _ (by decide)).trans hzStamp)) hlinv' hz2reg_s5
          (fun addr hna ↦ by rw [hz2mem, hz1keep addr hna, hzkeep addr hna])
      have hdisj_deg :
          (∑ u ∈ g.bfsBall v ecc \ g.bfsBall v (d + 1), (g.adj u).length) +
          (∑ u ∈ (g.bfsBall v (d + 1)).filter (fun u ↦ g.graph.dist v u = d + 1),
            (g.adj u).length) =
          ∑ u ∈ g.bfsBall v ecc \ g.bfsBall v d, (g.adj u).length := by
        have hdisj : Disjoint (g.bfsBall v ecc \ g.bfsBall v (d + 1))
            ((g.bfsBall v (d + 1)).filter (fun u ↦ g.graph.dist v u = d + 1)) := by
          rw [Finset.disjoint_left]; intro u hu1 hu2
          exact (Finset.mem_sdiff.mp hu1).2 (Finset.mem_filter.mp hu2).1
        have hunion : (g.bfsBall v ecc \ g.bfsBall v (d + 1)) ∪
            ((g.bfsBall v (d + 1)).filter (fun u ↦ g.graph.dist v u = d + 1)) =
            g.bfsBall v ecc \ g.bfsBall v d := by
          ext u; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, g.mem_bfsBall]
          constructor
          · rintro (⟨⟨hr, hle⟩, hnot⟩ | ⟨⟨hr, hle⟩, heq⟩)
            · exact ⟨⟨hr, hle⟩, fun ⟨_, hd'⟩ ↦ hnot ⟨hr, by omega⟩⟩
            · exact ⟨⟨hr, by omega⟩, fun ⟨_, hd'⟩ ↦ by omega⟩
          · rintro ⟨⟨hr, hle⟩, hnot⟩
            have hgt : d < g.graph.dist v u := by
              by_contra hle'; exact hnot ⟨hr, not_lt.mp hle'⟩
            by_cases h1 : g.graph.dist v u = d + 1
            · exact Or.inr ⟨⟨hr, by omega⟩, h1⟩
            · exact Or.inl ⟨⟨hr, hle⟩, fun ⟨_, hle'⟩ ↦ by omega⟩
        rw [← Finset.sum_union hdisj, hunion]
      have hcard_le_ecc : q.length ≤ (g.bfsBall v ecc).card := by
        rw [hq_len_ball]
        exact Finset.card_le_card fun u hu ↦ by
          rw [g.mem_bfsBall] at hu ⊢; exact ⟨hu.1, by omega⟩
      have hhead_le_q : z.regs rHead ≤ q.length := hlinv.head_le
      exact ⟨y, (ExecBounded.loop_iter hcond (hexp.seq hupd) hrest).mono
        (by rw [sum_deg_layer_eq hlinv, hz2Head]; omega), hyreg, hyA, hyG, hyvis, hykeep⟩
  have hs5ctx : CoreCtx g offBase arcBase visBase qBase s5 :=
    ⟨by wram_simp [s5, s4, s3, s2, s1, hctx.hZero], by wram_simp [s5, s4, s3, s2, s1, hctx.hOne],
     by wram_simp [s5, s4, s3, s2, s1, hctx.hN], by wram_simp [s5, s4, s3, s2, s1, hctx.hM],
     by wram_simp [s5, s4, s3, s2, s1, hctx.hOff], by wram_simp [s5, s4, s3, s2, s1, hctx.hArc],
     by wram_simp [s5, s4, s3, s2, s1, hctx.hVis], by wram_simp [s5, s4, s3, s2, s1, hctx.hQ]⟩
  obtain ⟨y1, hloop, hy1reg, hy1A, hy1G, hy1vis, hy1keep⟩ :=
    hlayer_loop ecc 0 (Nat.zero_add ecc) [v] s5 hs5ctx (hasCSRMem_of_mem_eq hd hcsr hs5_keep)
      (by wram_simp [s5, s4, s3, s2, s1]) hs5_inv0 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  obtain ⟨y2, hacc, hy2reg, hy2mem, hy2A, hy2G, hy2V⟩ :=
    bfsAccCode_execBounded (v := v.val) (a := a) (gA := gA)
      (aV := alphaVertex g.graph v) (gV := gammaVertex g.graph v) y1
      ((hy1reg rZero (Or.inl (by decide))).trans hs5ctx.hZero)
      ((hy1reg rOne (Or.inl (by decide))).trans hs5ctx.hOne)
      ((hy1reg rV (Or.inl (by decide))).trans (by wram_simp [s5, s4, s3, s2, s1, hV]))
      ((hy1reg rAlpha (Or.inl (by decide))).trans (by wram_simp [s5, s4, s3, s2, s1, hA]))
      ((hy1reg rGamma (Or.inl (by decide))).trans (by wram_simp [s5, s4, s3, s2, s1, hG]))
      hy1A hy1G (hfit3n.of_le (by have := v.isLt; omega))
  have hdeg_total :
      (∑ u ∈ g.bfsBall v ecc \ g.bfsBall v 0, (g.adj u).length) +
      (∑ u ∈ (g.bfsBall v 0).filter (fun u ↦ g.graph.dist v u = 0), (g.adj u).length) ≤
      2 * g.m := by
    have hdisj : Disjoint (g.bfsBall v ecc \ g.bfsBall v 0)
        ((g.bfsBall v 0).filter (fun u ↦ g.graph.dist v u = 0)) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      exact (Finset.mem_sdiff.mp hu1).2 (Finset.mem_filter.mp hu2).1
    rw [← Finset.sum_union hdisj, ← g.sum_adj_length]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hcard_le := g.card_bfsBall_le_two_mul_m_add_one v ecc
  have hecc_le := g.eccentricity_le_two_mul_m v
  have hs5H : s5.regs rHead = 0 := by wram_simp [s5]
  refine ⟨y2, (hsetup.seq (hloop.seq hacc)).mono (by rw [hs5H, Nat.sub_zero]; omega), ?_,
    hy2A, hy2G, hy2V, by simpa [hy2mem] using hy1vis,
    fun addr hna ↦ by rw [hy2mem, hy1keep addr hna, hs5_keep addr hna]⟩
  intro i hi
  have hnot : i ≠ rAlpha ∧ i ≠ rGamma ∧ i ≠ rV ∧ i ≠ rTmp := by
    rcases hi with h | h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
  rw [hy2reg i hnot, hy1reg i (by omega)]
  have hnot_s5 : i ≠ rGammaV ∧ i ≠ rAlphaV ∧ i ≠ rDepth ∧ i ≠ rLvlEnd ∧ i ≠ rTail ∧
      i ≠ rHead ∧ i ≠ rAddr ∧ i ≠ rStamp := by
    rcases hi with h | h <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intro heq <;> subst heq <;> simp at h
  simp [s5, s4, s3, s2, s1, Data.set_regs, Data.write_regs,
    Function.update_of_ne hnot_s5.1, Function.update_of_ne hnot_s5.2.1,
    Function.update_of_ne hnot_s5.2.2.1, Function.update_of_ne hnot_s5.2.2.2.1,
    Function.update_of_ne hnot_s5.2.2.2.2.1, Function.update_of_ne hnot_s5.2.2.2.2.2.1,
    Function.update_of_ne hnot_s5.2.2.2.2.2.2.1, Function.update_of_ne hnot_s5.2.2.2.2.2.2.2]

/-- **Core Proposition 3.4(ii) Word-RAM theorem (`main.tex:337-338, 343-348`)**:
`alphaGammaCoreCode` computes `α(G)` into `rAlpha` and `γ(G)` into `rGamma` within
`180 * (g.m * g.n + 1)` standard-basis instructions, accessing only addresses `< L`, preserving
registers `0..11` and `28..31`, and leaving memory outside `[visBase, visBase + n) ∪
[qBase, qBase + n)` unchanged. -/
theorem alphaGammaCoreCode_execBounded {w L offBase arcBase visBase qBase : ℕ} {g : CSRGraph}
    (x : Data 32)
    (hZero : x.regs rZero = 0) (hOne : x.regs rOne = 1)
    (hN : x.regs rN = g.n) (hM : x.regs rM = g.m)
    (hOff : x.regs rOffBase = offBase) (hArc : x.regs rArcBase = arcBase)
    (hVis : x.regs rVisBase = visBase) (hQ : x.regs rQBase = qBase)
    (hcsr : g.HasCSRMem offBase arcBase x.mem)
    (hOffL : offBase + g.n + 1 ≤ L) (hArcL : arcBase + 2 * g.m ≤ L)
    (hVisL : visBase + g.n ≤ L) (hQL : qBase + g.n ≤ L)
    (hVQ : visBase + g.n ≤ qBase ∨ qBase + g.n ≤ visBase)
    (hOV : offBase + g.n + 1 ≤ visBase ∨ visBase + g.n ≤ offBase)
    (hOQ : offBase + g.n + 1 ≤ qBase ∨ qBase + g.n ≤ offBase)
    (hAV : arcBase + 2 * g.m ≤ visBase ∨ visBase + g.n ≤ arcBase)
    (hAQ : arcBase + 2 * g.m ≤ qBase ∨ qBase + g.n ≤ arcBase)
    (hfitL : Fits w L) (hfit3n : Fits w (3 * g.n + 2)) :
    ∃ y, ExecBounded w L alphaGammaCoreCode x y (180 * (g.m * g.n + 1)) ∧
      (∀ i : Fin 32, i.val < 12 ∨ 28 ≤ i.val → y.regs i = x.regs i) ∧
      y.regs rAlpha = alphaBound g.graph ∧ y.regs rGamma = gammaBound g.graph ∧
      (∀ addr, ¬ ((visBase ≤ addr ∧ addr < visBase + g.n) ∨
        (qBase ≤ addr ∧ addr < qBase + g.n)) → y.mem addr = x.mem addr) := by
  have hd : AuxMemDisj g offBase arcBase visBase qBase L :=
    ⟨hOffL, hArcL, hVisL, hQL, hVQ, hOV, hOQ, hAV, hAQ⟩
  have hinit : ExecBounded w L (ram[ rAlpha ← #0; rGamma ← #0 ] : Code .standard 32)
      x ((x.set rAlpha 0).set rGamma 0) 2 :=
    (execBounded_const (hfitL.of_le (Nat.zero_le _))).seq
      (execBounded_const (hfitL.of_le (Nat.zero_le _)))
  set x0 := (x.set rAlpha 0).set rGamma 0
  by_cases hm0 : g.m = 0
  · obtain ⟨ha0, hg0⟩ := g.eq_zero_of_m_zero hm0
    have hcond : Cond.Holds (.eq rM rZero) x0 := by
      simp only [Cond.holds_eq]; wram_simp [x0, hM, hZero, hm0]
    refine ⟨x0.set rTmp 0,
      (hinit.seq (ExecBounded.branch_pos hcond
        (execBounded_copy (w := w) (L := L) (d := rTmp) (s := rZero) (x := x0)
          (by wram_simp [x0, hZero])))).mono (by omega),
      ?_, by wram_simp [x0, ha0], by wram_simp [x0, hg0], fun _ _ ↦ rfl⟩
    intro i hi
    have hnot : i ≠ rTmp ∧ i ≠ rGamma ∧ i ≠ rAlpha := by
      rcases hi with h | h <;> refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
    simp [x0, Data.set_regs, Function.update_of_ne hnot.1,
      Function.update_of_ne hnot.2.1, Function.update_of_ne hnot.2.2]
  · have hm : 1 ≤ g.m := by omega
    have hn_pos : 0 < g.n := g.pos_n_of_m_pos (by omega)
    have hnot : ¬ Cond.Holds (.eq rM rZero) x0 := by
      simp only [Cond.holds_eq]; wram_simp [x0, hM, hZero]; exact hm0
    have hx0ctx : CoreCtx g offBase arcBase visBase qBase x0 :=
      ⟨by wram_simp [x0, hZero], by wram_simp [x0, hOne], by wram_simp [x0, hN],
       by wram_simp [x0, hM], by wram_simp [x0, hOff], by wram_simp [x0, hArc],
       by wram_simp [x0, hVis], by wram_simp [x0, hQ]⟩
    obtain ⟨x1, hzeroVis, hx1reg, hx1vis, hx1keep⟩ := zeroVisCode_execBounded x0 hx0ctx hd hfitL
    have hx2_exec := execBounded_const (w := w) (L := L) (d := rV) (x := x1)
      (hfitL.of_le (Nat.zero_le _))
    set x2 := x1.set rV 0
    have hx2_ctx : CoreCtx g offBase arcBase visBase qBase x2 :=
      ⟨by wram_simp [x2, hx1reg rZero (by decide), hx0ctx.hZero],
       by wram_simp [x2, hx1reg rOne (by decide), hx0ctx.hOne],
       by wram_simp [x2, hx1reg rN (by decide), hx0ctx.hN],
       by wram_simp [x2, hx1reg rM (by decide), hx0ctx.hM],
       by wram_simp [x2, hx1reg rOffBase (by decide), hx0ctx.hOff],
       by wram_simp [x2, hx1reg rArcBase (by decide), hx0ctx.hArc],
       by wram_simp [x2, hx1reg rVisBase (by decide), hx0ctx.hVis],
       by wram_simp [x2, hx1reg rQBase (by decide), hx0ctx.hQ]⟩
    have hx2_keep : ∀ addr, ¬ InAux g visBase qBase addr → x2.mem addr = x.mem addr :=
      fun addr hna ↦ hx1keep addr (fun h ↦ hna (Or.inl h))
    let alphaPrefix (t : ℕ) : ℕ :=
      ((Finset.univ : Finset (Fin g.n)).filter (fun u ↦ u.val < t)).sup (alphaVertex g.graph)
    let gammaPrefix (t : ℕ) : ℕ :=
      if h : 0 < t then
        ((Finset.univ : Finset (Fin g.n)).filter (fun u ↦ u.val < t)).inf'
          ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩ (gammaVertex g.graph)
      else 0
    have houter : ∀ (rem v : ℕ) (_ : v + rem = g.n) (z : Data 32),
        CoreCtx g offBase arcBase visBase qBase z → g.HasCSRMem offBase arcBase z.mem →
        z.regs rV = v → z.regs rAlpha = alphaPrefix v → z.regs rGamma = gammaPrefix v →
        (∀ u : Fin g.n, z.mem (visBase + u.val) < v + 1) →
        (∀ i : Fin 32, i.val < 12 ∨ 28 ≤ i.val → z.regs i = x.regs i) →
        (∀ addr, ¬ InAux g visBase qBase addr → z.mem addr = x.mem addr) →
        ∃ y, ExecBounded w L (.loop (.lt rV rN) bfsFromVCode) z y (rem * (160 * g.m + 2) + 2) ∧
          (∀ i : Fin 32, i.val < 12 ∨ 28 ≤ i.val → y.regs i = x.regs i) ∧
          y.regs rAlpha = alphaPrefix g.n ∧ y.regs rGamma = gammaPrefix g.n ∧
          (∀ addr, ¬ InAux g visBase qBase addr → y.mem addr = x.mem addr) := by
      intro rem
      induction rem with
      | zero =>
        intro v hsum z hzctx _ hzV hzA hzG _ hzreg hzkeep
        have hv : v = g.n := by omega
        subst hv
        have hnot_lt : ¬ Cond.Holds (.lt rV rN) z := by simp [Cond.holds_lt, hzV, hzctx.hN]
        exact ⟨z, (ExecBounded.loop_exit hnot_lt).mono (by omega), hzreg, hzA, hzG, hzkeep⟩
      | succ rem ih =>
        intro v hsum z hzctx hzcsr hzV hzA hzG hzvis hzreg hzkeep
        have hv_lt : v < g.n := by omega
        have hcond_v : Cond.Holds (.lt rV rN) z := by simp [Cond.holds_lt, hzV, hzctx.hN, hv_lt]
        let vf : Fin g.n := ⟨v, hv_lt⟩
        obtain ⟨z1, hbfs, hz1reg, hz1A, hz1G, hz1V, hz1vis, hz1keep⟩ :=
          bfsFromVCode_execBounded (v := vf) z hzctx hd hzcsr hzvis hzV hzA hzG hm hfitL hfit3n
        have hfilt_succ :
            (Finset.univ : Finset (Fin g.n)).filter (fun u ↦ u.val < v + 1) =
            insert vf ((Finset.univ : Finset (Fin g.n)).filter (fun u ↦ u.val < v)) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with hlt | heq
            · exact Or.inr hlt
            · exact Or.inl (Fin.ext heq)
          · rintro (rfl | hlt) <;> simp [vf]; omega
        have hA_succ : max (alphaPrefix v) (alphaVertex g.graph vf) = alphaPrefix (v + 1) := by
          simp only [alphaPrefix, hfilt_succ, Finset.sup_insert, Nat.max_comm]
        have hG_succ : (if v = 0 then gammaVertex g.graph vf
            else min (gammaPrefix v) (gammaVertex g.graph vf)) = gammaPrefix (v + 1) := by
          by_cases hv0 : v = 0
          · have hsing :
                (Finset.univ : Finset (Fin g.n)).filter (fun u ↦ u.val < 0 + 1) = {vf} := by
              ext u; simp [vf, Fin.ext_iff, hv0]
            simp only [hv0, ↓reduceIte, gammaPrefix, Nat.succ_pos, ↓reduceDIte]
            refine le_antisymm (Finset.le_inf' _ _ fun u hu ↦ ?_)
              (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ vf, by simp [vf, hv0]⟩))
            rw [hsing, Finset.mem_singleton] at hu
            rw [hu]
          · have hv_pos : 0 < v := by omega
            simp only [hv0, ↓reduceIte, gammaPrefix, hv_pos, Nat.succ_pos, ↓reduceDIte]
            have hne : ((Finset.univ : Finset (Fin g.n)).filter (fun u ↦ u.val < v)).Nonempty :=
              ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_pos⟩⟩
            refine le_antisymm (Finset.le_inf' _ _ fun u hu ↦ ?_) (le_min ?_ ?_)
            · rw [hfilt_succ, Finset.mem_insert] at hu
              rcases hu with rfl | hu'
              · exact min_le_right _ _
              · exact (min_le_left _ _).trans (Finset.inf'_le _ hu')
            · exact Finset.le_inf' _ _ fun u hu ↦
                Finset.inf'_le _ (by rw [hfilt_succ]; exact Finset.mem_insert_of_mem hu)
            · exact Finset.inf'_le _ (by rw [hfilt_succ]; exact Finset.mem_insert_self _ _)
        have hz1ctx : CoreCtx g offBase arcBase visBase qBase z1 :=
          ⟨(hz1reg _ (Or.inl (by decide))).trans hzctx.hZero,
           (hz1reg _ (Or.inl (by decide))).trans hzctx.hOne,
           (hz1reg _ (Or.inl (by decide))).trans hzctx.hN,
           (hz1reg _ (Or.inl (by decide))).trans hzctx.hM,
           (hz1reg _ (Or.inl (by decide))).trans hzctx.hOff,
           (hz1reg _ (Or.inl (by decide))).trans hzctx.hArc,
           (hz1reg _ (Or.inl (by decide))).trans hzctx.hVis,
           (hz1reg _ (Or.inl (by decide))).trans hzctx.hQ⟩
        obtain ⟨y, hrest, hyreg, hyA, hyG, hykeep⟩ :=
          ih (v + 1) (by omega) z1 hz1ctx (hasCSRMem_of_mem_eq hd hzcsr hz1keep) hz1V
            (hz1A.trans hA_succ) (hz1G.trans hG_succ) hz1vis
            (fun i hi ↦ (hz1reg i hi).trans (hzreg i hi))
            (fun addr hna ↦ (hz1keep addr hna).trans (hzkeep addr hna))
        exact ⟨y, (ExecBounded.loop_iter hcond_v hbfs hrest).mono (by ring_nf; omega),
          hyreg, hyA, hyG, hykeep⟩
    have hx2_reg : ∀ i : Fin 32, i.val < 12 ∨ 28 ≤ i.val → x2.regs i = x.regs i := by
      intro i hi
      have hnot : i ≠ rV ∧ i ≠ rAddr ∧ i ≠ rGamma ∧ i ≠ rAlpha := by
        rcases hi with h | h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
      simp [x2, Data.set_regs, Function.update_of_ne hnot.1, hx1reg i ⟨hnot.1, hnot.2.1⟩,
        x0, Function.update_of_ne hnot.2.2.1, Function.update_of_ne hnot.2.2.2]
    obtain ⟨y, hloop, hyreg, hyA, hyG, hykeep⟩ :=
      houter g.n 0 (Nat.zero_add g.n) x2 hx2_ctx (hasCSRMem_of_mem_eq hd hcsr hx2_keep)
        (by wram_simp [x2])
        (by wram_simp [x2, hx1reg rAlpha (by decide), x0]; simp [alphaPrefix])
        (by wram_simp [x2, hx1reg rGamma (by decide), x0]; simp [gammaPrefix])
        (fun u ↦ by simp [x2, hx1vis u]) hx2_reg hx2_keep
    have hA_eq : alphaPrefix g.n = alphaBound g.graph := by
      refine le_antisymm
        (Finset.sup_le fun u _ ↦ alphaVertex_le_alphaBound g.graph u)
        (alphaBound_le_iff.mpr fun u ↦ Finset.le_sup (f := alphaVertex g.graph)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ u, u.isLt⟩))
    have hG_eq : gammaPrefix g.n = gammaBound g.graph := by
      have : Nonempty (Fin g.n) := ⟨⟨0, hn_pos⟩⟩
      simp [gammaPrefix, hn_pos, gammaBound_eq_inf']
    refine ⟨y,
      (hinit.seq (ExecBounded.branch_neg hnot (hzeroVis.seq (hx2_exec.seq hloop)))).mono ?_,
      hyreg, hyA.trans hA_eq, hyG.trans hG_eq, hykeep⟩
    have hn_le_mn : g.n ≤ g.m * g.n := by
      calc g.n = 1 * g.n := (Nat.one_mul _).symm
        _ ≤ g.m * g.n := Nat.mul_le_mul_right g.n hm
    have hmul : g.n * (160 * g.m + 2) = 160 * (g.m * g.n) + 2 * g.n := by ring
    omega

/-- **Proposition 3.4(ii) Word-RAM frontier-bounded execution (`main.tex:337-338, 343-348`)**:
On any CSR graph `g` at any admissible word width `w` (`g.FitsWidth w`), `alphaGammaCode` halts
within `210 * (g.m * g.n + 1)` standard-basis instructions, accesses only memory addresses strictly
below `g.spaceBound = g.inputEnd + 2 * g.n + 3` (`O(n)` auxiliary words), and writes the output
list `[α(G), γ(G)]` at `y.regs rOutBase = g.inputEnd`. -/
theorem alphaGammaCode_execBounded {w : ℕ} (g : CSRGraph) (hw : g.FitsWidth w) :
    ∃ y, ExecBounded w g.spaceBound alphaGammaCode (.init g.encode) y (210 * (g.m * g.n + 1)) ∧
      outputList y.mem (y.regs rOutBase) = [alphaBound g.graph, gammaBound g.graph] ∧
      y.regs rOutBase = g.inputEnd ∧ Fits w (y.regs rOutBase + 2) := by
  obtain ⟨hie, hsb⟩ := g.layout_bounds
  have hfit3n : Fits w (3 * g.n + 2) := hw.of_le (by omega)
  set x0 : Data 32 := .init g.encode
  set x1 := ((((x0.set rZero 0).set rOne 1).set rTwo 2).set rThree 3).set rFour 4
  have hp1 : ExecBounded w g.spaceBound
      (ram[ rZero ← #0; rOne ← #1; rTwo ← #2; rThree ← #3; rFour ← #4 ] : Code .standard 32)
      x0 x1 5 := by
    refine ExecBounded.of_execWithin_regOnly (by decide) (WP.execWithin ?_)
    have h0 : Fits w 0 := hw.of_le (by omega)
    have h1 : Fits w 1 := hw.of_le (by omega)
    have h2 : Fits w 2 := hw.of_le (by omega)
    have h3 : Fits w 3 := hw.of_le (by omega)
    have h4 : Fits w 4 := hw.of_le (by omega)
    wram_exec [h0, h1, h2, h3, h4]; rfl
  have hp2 := execBounded_load (w := w) (L := g.spaceBound) (d := rN) (a := rOne) (x := x1)
    (by wram_simp [x1]) (show x1.mem 1 = g.n from g.init_mem_n (r := 32)) (by omega)
  set x2 := x1.set rN g.n
  have hp3 := execBounded_load (w := w) (L := g.spaceBound) (d := rM) (a := rTwo) (x := x2)
    (by wram_simp [x2, x1]) (show x2.mem 2 = g.m from g.init_mem_m (r := 32)) (by omega)
  set x3 := x2.set rM g.m
  set x4 :=
    ((((((x3.set rOffBase 3).set rArcBase (4 + g.n)).set rTmp (g.m + g.m)).set
      rOutBase (4 + g.n + (g.m + g.m))).set rVisBase (4 + g.n + (g.m + g.m) + 3)).set
      rQBase (4 + g.n + (g.m + g.m) + 3 + g.n))
  have hp4 : ExecBounded w g.spaceBound
      (ram[
        rOffBase ← rThree; rArcBase ← rFour + rN; rTmp ← rM + rM;
        rOutBase ← rArcBase + rTmp; rVisBase ← rOutBase + rThree; rQBase ← rVisBase + rN
      ] : Code .standard 32) x3 x4 6 := by
    refine ExecBounded.of_execWithin_regOnly (by decide) (WP.execWithin ?_)
    have h3 : x3.regs rThree = 3 := by wram_simp [x3, x2, x1]
    have h4 : x3.regs rFour = 4 := by wram_simp [x3, x2, x1]
    have hN : x3.regs rN = g.n := by wram_simp [x3, x2]
    have hM : x3.regs rM = g.m := by wram_simp [x3]
    have hf1 : Fits w (4 + g.n) := hw.of_le (by omega)
    have hf2 : Fits w (g.m + g.m) := hw.of_le (by omega)
    have hf3 : Fits w (4 + g.n + (g.m + g.m)) := hw.of_le (by omega)
    have hf4 : Fits w (4 + g.n + (g.m + g.m) + 3) := hw.of_le (by omega)
    have hf5 : Fits w (4 + g.n + (g.m + g.m) + 3 + g.n) := hw.of_le (by omega)
    wram_exec [h3, h4, hN, hM, hf1, hf2, hf3, hf4, hf5]; rfl
  have hpre : ExecBounded w g.spaceBound alphaGammaSetupCode x0 x4 13 :=
    (hp1.seq (hp2.seq (hp3.seq hp4))).mono (by omega)
  obtain ⟨x5, hcore, hx5reg, hx5A, hx5G, _⟩ :=
    alphaGammaCoreCode_execBounded (g := g) (w := w) (L := g.spaceBound)
      (offBase := 3) (arcBase := 4 + g.n)
      (visBase := 4 + g.n + (g.m + g.m) + 3)
      (qBase := 4 + g.n + (g.m + g.m) + 3 + g.n) x4
      (by wram_simp [x4, x3, x2, x1]) (by wram_simp [x4, x3, x2, x1])
      (by wram_simp [x4, x3, x2]) (by wram_simp [x4, x3])
      (by wram_simp [x4]) (by wram_simp [x4]) (by wram_simp [x4]) (by wram_simp [x4])
      (g.hasCSRMem_init (r := 32))
      (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) hw hfit3n
  have hx5_out : x5.regs rOutBase = g.inputEnd := by
    rw [hx5reg rOutBase (Or.inl (by decide))]; wram_simp [x4]; omega
  have hx5_two : x5.regs rTwo = 2 := by
    rw [hx5reg rTwo (Or.inl (by decide))]; wram_simp [x4, x3, x2, x1]
  have hx5_one : x5.regs rOne = 1 := by
    rw [hx5reg rOne (Or.inl (by decide))]; wram_simp [x4, x3, x2, x1]
  have ho1 := execBounded_store (w := w) (L := g.spaceBound) hx5_out hx5_two (by omega)
  set y1 := x5.write g.inputEnd 2
  have ho2 := execBounded_add (w := w) (L := g.spaceBound) (d := rAddr) (i := rOutBase)
    (j := rOne) (x := y1) (by wram_simp [y1, hx5_out]; rfl) (by wram_simp [y1, hx5_one]; rfl)
    (hw.of_le (by omega))
  set y2 := y1.set rAddr (g.inputEnd + 1)
  have ho3 := execBounded_store (w := w) (L := g.spaceBound) (a := rAddr) (s := rAlpha) (x := y2)
    (by wram_simp [y2]; rfl) (by wram_simp [y2, y1, hx5A]; rfl) (by omega)
  set y3 := y2.write (g.inputEnd + 1) (alphaBound g.graph)
  have ho4 := execBounded_add (w := w) (L := g.spaceBound) (d := rAddr) (i := rAddr) (j := rOne)
    (x := y3) (by wram_simp [y3, y2]; rfl) (by wram_simp [y3, y2, y1, hx5_one]; rfl)
    (hw.of_le (by omega))
  set y4 := y3.set rAddr (g.inputEnd + 1 + 1)
  have ho5 := execBounded_store (w := w) (L := g.spaceBound) (a := rAddr) (s := rGamma) (x := y4)
    (by wram_simp [y4]; rfl) (by wram_simp [y4, y3, y2, y1, hx5G]; rfl) (by omega)
  set y5 := y4.write (g.inputEnd + 1 + 1) (gammaBound g.graph)
  have hout_exec : ExecBounded w g.spaceBound alphaGammaWriteOutCode x5 y5 5 :=
    (ho1.seq (ho2.seq (ho3.seq (ho4.seq ho5)))).mono (by omega)
  have hy5_out : y5.regs rOutBase = g.inputEnd := by wram_simp [y5, y4, y3, y2, y1, hx5_out]
  have hout_list :
      outputList y5.mem (y5.regs rOutBase) = [alphaBound g.graph, gammaBound g.graph] := by
    rw [hy5_out, outputList_eq_iff]
    refine ⟨?_, ?_⟩
    · simp [y5, y4, y3, y2, y1, Data.write_mem, Data.set_mem,
        Function.update_of_ne (by omega : g.inputEnd ≠ g.inputEnd + 1 + 1)]
    · intro i
      fin_cases i
      · simp [Block.read, y5, y4, y3, y2, y1, Data.write_mem, Data.set_mem]
      · simp [Block.read, y5, y4, y3, y2, y1, Data.write_mem, Data.set_mem]
  refine ⟨y5, (hpre.seq (hcore.seq hout_exec)).mono (by omega), hout_list, hy5_out, ?_⟩
  rw [hy5_out]
  exact hw.of_le (by omega)

/-- **Proposition 3.4(ii) `ComputesListInTime` certification (`main.tex:337-338, 343-348`)**:
`alphaGammaProgram` computes `[α(G), γ(G)]` in at most `210 * (m * n + 1) + 1 = O(mn)`
standard Word-RAM instructions at every admissible word width `g.FitsWidth w`. -/
theorem alphaGammaProgram_computesListInTime :
    alphaGammaProgram.ComputesListInTime
      (fun _ (g : CSRGraph) ↦ g.encode) (fun g _ ↦ 210 * (g.m * g.n + 1) + 1)
      (fun g w ↦ g.FitsWidth w) (fun g ↦ [alphaBound g.graph, gammaBound g.graph]) :=
  Code.computesListInTime_program alphaGammaCode rOutBase fun g w hw _ ↦ by
    obtain ⟨y, he, hout, _, hfit⟩ := alphaGammaCode_execBounded g hw
    exact ⟨y, he.toExecWithin, hout, by simpa using hfit⟩

theorem alphaGammaCoreCode_isRandFree : alphaGammaCoreCode.IsRandFree := by decide

theorem alphaGammaCoreCode_not_readsWidth : ¬ alphaGammaCoreCode.ReadsWidth := by decide

/-- `alphaGammaProgram` is deterministic (uses no `rand` instructions). -/
theorem alphaGammaProgram_isRandFree : alphaGammaProgram.IsRandFree := by decide

/-- `alphaGammaProgram` does not read the machine word size `w`. -/
theorem alphaGammaProgram_not_readsWidth : ¬ alphaGammaProgram.ReadsWidth := by decide

/-- Joint-hypothesis witness for Proposition 3.4(ii) on `pathGraph 5` at word width `w = 6`:
`spaceBound = 30 < 2^6`, auxiliary space is `2 * 5 + 3 = 13` words, and `alphaGammaCode` outputs
`[α(P_5), γ(P_5)]`. -/
theorem witness_csr_pathGraph_five :
    pathGraphFiveCSR.FitsWidth 6 ∧
    pathGraphFiveCSR.spaceBound = pathGraphFiveCSR.inputEnd + 13 ∧
    ∃ y, ExecBounded 6 pathGraphFiveCSR.spaceBound alphaGammaCode
        (.init pathGraphFiveCSR.encode) y (210 * (pathGraphFiveCSR.m * pathGraphFiveCSR.n + 1)) ∧
      outputList y.mem (y.regs rOutBase) =
        [alphaBound (SimpleGraph.pathGraph 5), gammaBound (SimpleGraph.pathGraph 5)] := by
  have hw : pathGraphFiveCSR.FitsWidth 6 := by
    change pathGraphFiveCSR.spaceBound < 2 ^ 6
    decide
  obtain ⟨y, he, hout, _, _⟩ := alphaGammaCode_execBounded pathGraphFiveCSR hw
  exact ⟨hw, by decide, y, he, hout⟩

end Papers.arxiv_2602_01755
