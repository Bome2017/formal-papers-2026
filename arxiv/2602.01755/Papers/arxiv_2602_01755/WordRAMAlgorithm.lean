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
public import Papers.arxiv_2602_01755.WordRAMAlphaGamma
public import Papers.arxiv_2602_01755.WordRAMCheck

import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith

/-!
# Word-RAM Exact Algorithm 1: High-Bandwidth Recognition (`arXiv:2602.01755`)

Formalizes **Algorithm 1** (`algorithm:1`, `main.tex:397-466`) and its **Subsection 4.1** time and
space complexity bounds (`main.tex:468-483`) as an executable standard-basis Word-RAM program
(`Cslib.WordRAM.Code .standard 32`) on CSR-encoded graphs `HBInstance`:

* **Phase 1 (lines 1–3)**: invokes `alphaGammaCoreCode` (`Proposition 3.4(ii)`) in `O(mn)` time and
  `2n` auxiliary words (reusing `lBase` and `usedBase`) to compute `α(G)` and `γ(G)`; returns `[0]`
  immediately if `k < max(α(G), γ(G))`.
* **Phase 2 (lines 4–24)**: performs an iterative backtracking DFS over all injective left partial
  layouts `L : Fin (n - k - 1) ↪ Fin n` using `O(n)` stack/bookkeeping arrays (`lBase`, `usedBase`,
  `nextBase`), invoking `checkAndBuildCode` (`fillBMapCode`, linear-time `countingSortCode`, binary
  search via `Cslib.Algorithms.Lean.lowerBound`, and `buildLayoutCode`) at each leaf.
* **Exactness, Time, and Space**: halts in `≤ 400 * n ^ (n - k + 1)` standard instructions
  (`O(n ^ (n - k + 1))` time, polynomial `O(n ^ (c + 1))` whenever `n - k ≤ c` is fixed) with every
  memory access strictly below `inst.spaceBound = inst.inputEnd + 7 * n + 3` (`O(n)` auxiliary
  space), outputting `[0]` iff `k < β(G)` and `[1, π(0), ..., π(n - 1)]` for a verified
  bandwidth-`k` layout `π` iff `β(G) ≤ k`.

## Main definitions

* `Papers.arxiv_2602_01755.HBInstance`: CSR graph plus threshold `k` (`⌊(n - 1)/2⌋ ≤ k < n - 1`).
* `Papers.arxiv_2602_01755.highBandwidthCode`, `highBandwidthProgram`: deterministic,
  width-independent Word-RAM implementation of Algorithm 1.

## Main results

* `Papers.arxiv_2602_01755.highBandwidthCode_execBounded`: frontier-bounded (`7 * n + 3` auxiliary
  words) and time-bounded (`400 * n ^ (n - k + 1)` instructions) exactness certificate.
* `Papers.arxiv_2602_01755.highBandwidthProgram_executesList`: `Cslib.WordRAM.ExecutesList`
  soundness, completeness, and `O(n ^ (n - k + 1))` instruction-count theorem.
* `Papers.arxiv_2602_01755.highBandwidthProgram_isRandFree`,
  `Papers.arxiv_2602_01755.highBandwidthProgram_not_readsWidth`.
* `Papers.arxiv_2602_01755.witness_hb_pathGraph_five`,
  `Papers.arxiv_2602_01755.witness_hb_completeGraph_five`: concrete affirmative and negative
  Word-RAM witnesses.
-/

public section

namespace Papers.arxiv_2602_01755

open Cslib.WordRAM AGReg

/-! ### High-Bandwidth Recognition Input Encoding & Memory Layout -/

/-- Input instance for Algorithm 1 on a CSR-encoded simple graph: a `CSRGraph` `g` and integer
threshold `k` satisfying `⌊(n - 1)/2⌋ ≤ k < n - 1` (`main.tex:397-400`). -/
structure HBInstance where
  /-- Input simple graph in compressed sparse row (CSR) format. -/
  g : CSRGraph
  /-- Target bandwidth threshold `k`. -/
  k : ℕ
  hk_lo : (g.n - 1) / 2 ≤ k
  hk_hi : k + 1 < g.n

/-- Flat word-RAM encoding of an `HBInstance`:
`[n, m, k] ++ [off 0, ..., off n] ++ arcs`. -/
@[expose] def HBInstance.encode (inst : HBInstance) : List ℕ :=
  [inst.g.n, inst.g.m, inst.k] ++ (List.range (inst.g.n + 1)).map inst.g.off ++ inst.g.arcs

/-- First memory address past the encoded input (`5 + n + 2 * m`). -/
@[expose] def HBInstance.inputEnd (inst : HBInstance) : ℕ :=
  5 + inst.g.n + 2 * inst.g.m

/-- Strict upper bound on all memory addresses accessed by `highBandwidthCode`:
`inputEnd + (7 * n + 3)`, certifying `7 * n + 3 = O(n)` auxiliary words (`main.tex:479-483`). -/
@[expose] def HBInstance.spaceBound (inst : HBInstance) : ℕ :=
  inst.inputEnd + 7 * inst.g.n + 3

/-- Admissible word width `w`: every address and value fits in `w` bits (`spaceBound < 2 ^ w`). -/
@[expose] def HBInstance.FitsWidth (inst : HBInstance) (w : ℕ) : Prop :=
  Fits w inst.spaceBound

private abbrev HBInstance.lBase (inst : HBInstance) : ℕ := inst.inputEnd + inst.g.n + 2
private abbrev HBInstance.usedBase (inst : HBInstance) : ℕ := inst.inputEnd + 2 * inst.g.n + 2
private abbrev HBInstance.nextBase (inst : HBInstance) : ℕ := inst.inputEnd + 3 * inst.g.n + 2
private abbrev HBInstance.bMapBase (inst : HBInstance) : ℕ := inst.inputEnd + 4 * inst.g.n + 2

theorem HBInstance.encode_length (inst : HBInstance) :
    inst.encode.length = 4 + inst.g.n + 2 * inst.g.m := by
  simp only [HBInstance.encode, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_range, inst.g.arcs_length]
  omega

theorem HBInstance.init_mem_n {r : ℕ} (inst : HBInstance) :
    (Data.init inst.encode : Data r).mem 1 = inst.g.n := by
  simp [HBInstance.encode, Data.init_mem_succ]

theorem HBInstance.init_mem_m {r : ℕ} (inst : HBInstance) :
    (Data.init inst.encode : Data r).mem 2 = inst.g.m := by
  simp [HBInstance.encode, Data.init_mem_succ]

theorem HBInstance.init_mem_k {r : ℕ} (inst : HBInstance) :
    (Data.init inst.encode : Data r).mem 3 = inst.k := by
  simp [HBInstance.encode, Data.init_mem_succ]

theorem HBInstance.hasCSRMem_init {r : ℕ} (inst : HBInstance) :
    inst.g.HasCSRMem 4 (5 + inst.g.n) (Data.init inst.encode : Data r).mem := by
  refine ⟨fun i hi ↦ ?_, fun e he ↦ ?_⟩
  · have hidx : 4 + i = (i + 3) + 1 := by omega
    rw [hidx, Data.init_mem_succ, HBInstance.encode, List.append_assoc]
    have hlt1 : i < ((List.range (inst.g.n + 1)).map inst.g.off).length := by simp; omega
    simp only [List.cons_append, List.nil_append, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ, List.getElem?_append_left hlt1, List.getElem?_eq_getElem hlt1,
      Option.getD_some, List.getElem_map, List.getElem_range]
  · have hidx : 5 + inst.g.n + e = (inst.g.n + 4 + e) + 1 := by omega
    rw [hidx, Data.init_mem_succ, HBInstance.encode]
    have hlen1 : ([inst.g.n, inst.g.m, inst.k] ++
        (List.range (inst.g.n + 1)).map inst.g.off).length = inst.g.n + 4 := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen1,
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem he, Option.getD_some]

private lemma hb_layout_eq (inst : HBInstance) :
    inst.inputEnd = 5 + inst.g.n + 2 * inst.g.m ∧
    inst.lBase = inst.inputEnd + inst.g.n + 2 ∧
    inst.usedBase = inst.inputEnd + 2 * inst.g.n + 2 ∧
    inst.nextBase = inst.inputEnd + 3 * inst.g.n + 2 ∧
    inst.bMapBase = inst.inputEnd + 4 * inst.g.n + 2 ∧
    inst.spaceBound = inst.inputEnd + 7 * inst.g.n + 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem HBInstance.fitsWidth_inputFits {w : ℕ} (inst : HBInstance) (hw : inst.FitsWidth w) :
    InputFits w inst.encode := by
  have hbl := hb_layout_eq inst
  refine ⟨hw.of_le (by rw [inst.encode_length]; omega), fun x hx ↦ ?_⟩
  simp only [HBInstance.encode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hx
  rcases hx with ((rfl | rfl | rfl) | ⟨i, _, rfl⟩) | harc
  · exact hw.of_le (by omega)
  · exact hw.of_le (by omega)
  · have := inst.hk_hi; exact hw.of_le (by omega)
  · have := inst.g.off_le i; exact hw.of_le (by omega)
  · obtain ⟨e, he, rfl⟩ := List.getElem_of_mem harc
    have he_off : e < inst.g.off inst.g.n := by
      rw [inst.g.off_n, ← inst.g.arcs_length]; exact he
    suffices hfind : ∀ m ≤ inst.g.n, e < inst.g.off m →
        ∃ (u : Fin inst.g.n) (t : ℕ) (ht : t < (inst.g.adj u).length), e = inst.g.off u.val + t by
      obtain ⟨u, t, ht, rfl⟩ := hfind inst.g.n le_rfl he_off
      rw [inst.g.arcs_getElem_eq u t ht]
      have := ((inst.g.adj u)[t]'ht).isLt
      exact hw.of_le (by omega)
    intro m
    induction m with
    | zero => intro _ h; rw [inst.g.off_zero] at h; omega
    | succ m ih =>
      intro hm hlt
      by_cases hlt' : e < inst.g.off m
      · exact ih (by omega) hlt'
      · have hsucc := inst.g.off_succ ⟨m, by omega⟩
        change inst.g.off (m + 1) = inst.g.off m + (inst.g.adj ⟨m, by omega⟩).length at hsucc
        exact ⟨⟨m, by omega⟩, e - inst.g.off m, by omega, by dsimp only; omega⟩

private lemma csrGraph_two_mul_m_le_sq (g : CSRGraph) : 2 * g.m ≤ g.n * g.n := by
  have hpref : ∀ t ≤ g.n, g.off t ≤ t * g.n := by
    intro t
    induction t with
    | zero => intro _; rw [g.off_zero]; simp
    | succ t ih =>
      intro ht
      have hsucc := g.off_succ ⟨t, by omega⟩
      have hdeg := g.adj_length_le_n ⟨t, by omega⟩
      have hprev := ih (by omega)
      calc g.off (t + 1) = g.off t + (g.adj ⟨t, by omega⟩).length := hsucc
        _ ≤ t * g.n + g.n := Nat.add_le_add hprev hdeg
        _ = (t + 1) * g.n := by ring
  simpa [g.off_n] using hpref g.n le_rfl

private lemma hbInstance_checkMemLayout (inst : HBInstance) :
    CheckMemLayout inst.g inst.k 4 (5 + inst.g.n) inst.inputEnd inst.lBase inst.usedBase
      inst.bMapBase inst.spaceBound := by
  have hbl := hb_layout_eq inst
  exact ⟨inst.hk_lo, inst.hk_hi, by omega, by omega, by omega, by omega, by omega, by omega,
    ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-! ### Word-RAM Code for Algorithm 1 (`Code .standard 32`) -/

/-- Setup block: loads constants `0..4`, reads `n, m, k`, computes `d = n - k - 1` and all
CSR/auxiliary memory base pointers. -/
def hbSetupCode : Code .standard 32 :=
  .seq (ram[ rZero ← #0; rOne ← #1; rTwo ← #2; rThree ← #3; rFour ← #4 ])
    (.seq (ram[ rN ← *rOne ])
      (.seq (ram[ rM ← *rTwo ])
        (.seq (ram[ rK ← *rThree ])
          (ram[
            rD ← rN - rK; rD ← rD - rOne;
            rOffBase ← rFour;
            rArcBase ← rFour + rOne; rArcBase ← rArcBase + rN;
            rTmp ← rM + rM; rOutBase ← rArcBase + rTmp;
            rVisBase ← rOutBase + rN; rVisBase ← rVisBase + rTwo;
            rQBase ← rVisBase + rN;
            rAuxA ← rQBase + rN;
            rAuxB ← rAuxA + rN
          ]))))

/-- Writes the negative answer `[0]` (length-prefixed `[1, 0]`) at `rOutBase`. -/
def writeNoCode : Code .standard 32 :=
  .seq (ram[ *rOutBase ← rOne ])
    (.seq (ram[ rAddr ← rOutBase + rOne ]) (ram[ *rAddr ← rZero ]))

/-- DFS leaf handler (`depth = d`): invokes `checkAndBuildCode`; if `rV = 1` records `rGamma := 1`
and stops (`rAlpha := 0`), else restores `rDepth := d - 1` and unmarks `used[L[d - 1]] := 0`. -/
def dfsLeafCode : Code .standard 32 :=
  .seq checkAndBuildCode
    (.branch (.eq rV rOne)
      (ram[ rGamma ← rOne; rAlpha ← rZero ])
      (.seq (ram[ rGamma ← rZero; rAlpha ← rOne; rDepth ← rD - rOne; rAddr ← rVisBase + rDepth ])
        (.seq (ram[ rU ← *rAddr ])
          (.seq (ram[ rAddr ← rQBase + rU ]) (ram[ *rAddr ← rZero ])))))

/-- DFS candidate step (`depth < d`, `rU = v < n` after advancing `nextV[depth] := v + 1`):
if `used[v] = 0`, places `L[depth] := v`, marks `used[v] := 1`, descends to `depth + 1`, and
initializes `nextV[depth + 1] := 0` when `depth + 1 < d`. -/
def dfsDescendCode : Code .standard 32 :=
  .seq (ram[ rAddr ← rQBase + rU ])
    (.seq (ram[ rTmp ← *rAddr ])
      (.branch (.eq rTmp rZero)
        (.seq (ram[ rAddr ← rVisBase + rDepth ])
          (.seq (ram[ *rAddr ← rU ])
            (.seq (ram[ rAddr ← rQBase + rU ])
              (.seq (ram[ *rAddr ← rOne ])
                (.seq (ram[ rDepth ← rDepth + rOne ])
                  (.branch (.lt rDepth rD)
                    (.seq (ram[ rAddr ← rAuxA + rDepth ]) (ram[ *rAddr ← rZero ]))
                    (ram[ rTmp ← rZero ])))))))
        (ram[ rTmp ← rZero ])))

/-- DFS backtrack step (`depth < d`, `nextV[depth] = n`): exits if `depth = 0`, else decrements
`rDepth` and clears `used[L[rDepth]] := 0`. -/
def dfsBacktrackCode : Code .standard 32 :=
  .branch (.eq rDepth rZero)
    (ram[ rAlpha ← rZero ])
    (.seq (ram[ rDepth ← rDepth - rOne; rAddr ← rVisBase + rDepth ])
      (.seq (ram[ rU ← *rAddr ])
        (.seq (ram[ rAddr ← rQBase + rU ]) (ram[ *rAddr ← rZero ]))))

/-- DFS internal-node step (`depth < d`). -/
def dfsInternalCode : Code .standard 32 :=
  .seq (ram[ rAddr ← rAuxA + rDepth ])
    (.seq (ram[ rU ← *rAddr ])
      (.branch (.lt rU rN)
        (.seq (ram[ rW ← rU + rOne ])
          (.seq (ram[ *rAddr ← rW ]) dfsDescendCode))
        dfsBacktrackCode))

/-- Single iteration of the iterative backtracking DFS loop. -/
def dfsStepCode : Code .standard 32 :=
  .branch (.eq rDepth rD) dfsLeafCode dfsInternalCode

/-- Phase 2: zeroes `used[0..n-1]`, initializes `nextV[0] := 0`, runs the iterative DFS over all
left partial layouts, and writes `[0]` if no feasible layout was found. -/
def dfsPhaseCode : Code .standard 32 :=
  .seq (ram[
      rStamp ← #0;
      while rStamp < rN do [
        rAddr ← rQBase + rStamp; *rAddr ← rZero; rStamp ← rStamp + rOne
      ]
    ])
    (.seq (ram[ *rAuxA ← rZero ])
      (.seq (ram[ rDepth ← #0; rAlpha ← #1; rGamma ← #0 ])
        (.seq (.loop (.eq rAlpha rOne) dfsStepCode)
          (.branch (.eq rGamma rZero) writeNoCode (ram[ rTmp ← rZero ])))))

/-- Full Word-RAM implementation of **Algorithm 1** (`algorithm:1`, `main.tex:397-466`). -/
def highBandwidthCode : Code .standard 32 :=
  .seq hbSetupCode
    (.seq alphaGammaCoreCode
      (.branch (.lt rK rAlpha)
        writeNoCode
        (.branch (.lt rK rGamma) writeNoCode dfsPhaseCode)))

/-- Stand-alone standard Word-RAM program for Algorithm 1 returning `rOutBase`. -/
def highBandwidthProgram : Program .standard 32 :=
  highBandwidthCode.program rOutBase

/-! ### Prefix Helpers, Budgets, and CPS Subtree Induction -/

private def DFSCtx (inst : HBInstance) (x : Data 32) : Prop :=
  CheckRegs inst.g inst.k 4 (5 + inst.g.n) inst.inputEnd inst.lBase inst.usedBase
    inst.bMapBase x ∧ x.regs rAuxA = inst.nextBase

private lemma dfsCtx_of_pres {inst : HBInstance} {x y : Data 32} (hx : DFSCtx inst x)
    (hpres : ∀ i : Fin 32, i.val < 12 ∨ 28 ≤ i.val → y.regs i = x.regs i) :
    DFSCtx inst y :=
  ⟨checkRegs_of_pres hx.1 hpres, (hpres rAuxA (Or.inr (by decide))).trans hx.2⟩

private def FoundPost (inst : HBInstance) (y : Data 32) : Prop :=
  DFSCtx inst y ∧ y.regs rGamma = 1 ∧
    ∃ π : Layout (Fin inst.g.n), layoutBandwidth inst.g.graph π ≤ inst.k ∧
      outputList y.mem inst.inputEnd = 1 :: (List.finRange inst.g.n).map (fun v ↦ (π v).val)

private def prefixInit {n depth : ℕ} (p : Fin (depth + 1) ↪ Fin n) : Fin depth ↪ Fin n :=
  ⟨fun i ↦ p i.castSucc, fun _ _ h ↦ Fin.castSucc_inj.mp (p.injective h)⟩

private def prefixSnoc {n depth : ℕ} (p : Fin depth ↪ Fin n) (v : Fin n)
    (hv : v ∉ Set.range p) : Fin (depth + 1) ↪ Fin n :=
  ⟨Fin.snoc (fun i ↦ p i) v, by
    intro a b hab
    cases a using Fin.lastCases with
    | last =>
      cases b using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact False.elim (hv ⟨j, hab.symm⟩)
    | cast i =>
      cases b using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab
        exact False.elim (hv ⟨i, hab⟩)
      | cast j =>
        simp only [Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (p.injective hab)⟩

private lemma range_prefixInit_insert {n depth : ℕ} (p : Fin (depth + 1) ↪ Fin n) (u : Fin n) :
    u ∈ Set.range p ↔ u = p (Fin.last depth) ∨ u ∈ Set.range (prefixInit p) := by
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast j => exact Or.inr ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last depth, rfl⟩
    · exact ⟨j.castSucc, rfl⟩

private lemma last_not_mem_range_prefixInit {n depth : ℕ} (p : Fin (depth + 1) ↪ Fin n) :
    p (Fin.last depth) ∉ Set.range (prefixInit p) := by
  rintro ⟨j, hj⟩
  have h := p.injective hj
  exact Fin.castSucc_ne_last j h

private lemma prefixSnoc_last {n depth : ℕ} (p : Fin depth ↪ Fin n) (v : Fin n)
    (hv : v ∉ Set.range p) : prefixSnoc p v hv (Fin.last depth) = v := by
  change Fin.snoc (α := fun _ ↦ Fin n) (fun j ↦ p j) v (Fin.last depth) = v; simp

private lemma prefixSnoc_castSucc {n depth : ℕ} (p : Fin depth ↪ Fin n) (v : Fin n)
    (hv : v ∉ Set.range p) (j : Fin depth) : prefixSnoc p v hv j.castSucc = p j := by
  change Fin.snoc (α := fun _ ↦ Fin n) (fun j ↦ p j) v j.castSucc = p j; simp

private lemma prefixInit_prefixSnoc {n depth : ℕ} (p : Fin depth ↪ Fin n) (v : Fin n)
    (hv : v ∉ Set.range p) : prefixInit (prefixSnoc p v hv) = p := by
  ext i; exact congrArg Fin.val (prefixSnoc_castSucc p v hv i)

private lemma range_prefixSnoc {n depth : ℕ} (p : Fin depth ↪ Fin n) (v : Fin n)
    (hv : v ∉ Set.range p) (u : Fin n) :
    u ∈ Set.range (prefixSnoc p v hv) ↔ u = v ∨ u ∈ Set.range p := by
  rw [range_prefixInit_insert, prefixInit_prefixSnoc, prefixSnoc_last]

private def PrefixState (inst : HBInstance) (depth : ℕ) (p : Fin depth ↪ Fin inst.g.n)
    (nextArr : Fin depth → ℕ) (z : Data 32) : Prop :=
  DFSCtx inst z ∧ z.regs rAlpha = 1 ∧ z.regs rGamma = 0 ∧ z.regs rDepth = depth ∧
    inst.g.HasCSRMem 4 (5 + inst.g.n) z.mem ∧
    (∀ i : Fin depth, z.mem (inst.lBase + i.val) = (p i).val) ∧
    (∀ v : Fin inst.g.n, z.mem (inst.usedBase + v.val) = if v ∈ Set.range p then 1 else 0) ∧
    (∀ i : Fin depth, z.mem (inst.nextBase + i.val) = nextArr i)

private def BacktrackPost (inst : HBInstance) :
    (depth : ℕ) → (Fin depth ↪ Fin inst.g.n) → (Fin depth → ℕ) → Data 32 → Prop
  | 0, _, _, z => DFSCtx inst z ∧ z.regs rAlpha = 0 ∧ z.regs rGamma = 0
  | depth₀ + 1, p, nextArr, z =>
      PrefixState inst depth₀ (prefixInit p) (fun i ↦ nextArr i.castSucc) z ∧
        z.mem (inst.nextBase + depth₀) = nextArr (Fin.last depth₀)

private def HasFeasibleExt (inst : HBInstance) {depth : ℕ}
    (hdepth : depth ≤ inst.g.n - inst.k - 1) (p : Fin depth ↪ Fin inst.g.n) : Prop :=
  ∃ L : LeftPartialLayout (Fin inst.g.n) inst.k,
    (∀ i : Fin depth, L ⟨i.val, by have := i.isLt; simp; omega⟩ = p i) ∧
    (∀ j : Fin (Fintype.card (Fin inst.g.n) - inst.k - 1),
      inst.g.n - inst.k - j.val - 1 ≤ (candidateSet inst.g.graph inst.k L j).card)

private def HasFeasibleExtFrom (inst : HBInstance) {depth : ℕ}
    (hdepth : depth < inst.g.n - inst.k - 1) (p : Fin depth ↪ Fin inst.g.n) (startV : ℕ) : Prop :=
  ∃ L : LeftPartialLayout (Fin inst.g.n) inst.k,
    (∀ i : Fin depth, L ⟨i.val, by have := i.isLt; simp; omega⟩ = p i) ∧
    startV ≤ (L ⟨depth, by simp; omega⟩).val ∧
    (∀ j : Fin (Fintype.card (Fin inst.g.n) - inst.k - 1),
      inst.g.n - inst.k - j.val - 1 ≤ (candidateSet inst.g.graph inst.k L j).card)

private def subtreeBudget (n : ℕ) : ℕ → ℕ
  | 0 => 105 * n * n + 30
  | rem + 1 => 20 + n * (25 + subtreeBudget n rem)

private def innerBudget (n rem : ℕ) : ℕ → ℕ
  | 0 => 20
  | leftV + 1 => 25 + subtreeBudget n rem + innerBudget n rem leftV

private lemma innerBudget_eq (n rem leftV : ℕ) :
    innerBudget n rem leftV = 20 + leftV * (25 + subtreeBudget n rem) := by
  induction leftV with
  | zero => simp [innerBudget]
  | succ leftV ih => simp [innerBudget, ih]; ring

private lemma subtreeBudget_le (n : ℕ) (hn : 2 ≤ n) (rem : ℕ) :
    subtreeBudget n rem + 70 ≤ 150 * n ^ (rem + 2) := by
  induction rem with
  | zero =>
    simp only [subtreeBudget, Nat.zero_add, pow_two]
    have hnsq : 4 ≤ n * n := by nlinarith
    nlinarith
  | succ rem ih =>
    simp only [subtreeBudget]
    have hpow : n ^ (rem + 1 + 2) = n * n ^ (rem + 2) := by ring
    rw [hpow]
    have hmul : n * (subtreeBudget n rem + 70) ≤ n * (150 * n ^ (rem + 2)) :=
      Nat.mul_le_mul_left n ih
    nlinarith

private lemma writeNoCode_execBounded {w : ℕ} (inst : HBInstance) (x : Data 32)
    (hZero : x.regs rZero = 0) (hOne : x.regs rOne = 1) (hOut : x.regs rOutBase = inst.inputEnd)
    (hw : inst.FitsWidth w) :
    ∃ y, ExecBounded w inst.spaceBound writeNoCode x y 3 ∧
      y.regs rOutBase = inst.inputEnd ∧ outputList y.mem inst.inputEnd = [0] := by
  have houtL : inst.inputEnd + 2 ≤ inst.spaceBound := by
    unfold HBInstance.spaceBound; omega
  have h1 := execBounded_store (w := w) (L := inst.spaceBound) hOut hOne (by omega)
  set x1 := x.write inst.inputEnd 1
  have h2 := execBounded_add (w := w) (L := inst.spaceBound) (d := rAddr) (i := rOutBase)
    (j := rOne) (x := x1) (by wram_simp [x1, hOut]; rfl) (by wram_simp [x1, hOne]; rfl)
    (hw.of_le (by omega))
  set x2 := x1.set rAddr (inst.inputEnd + 1)
  have h3 := execBounded_store (w := w) (L := inst.spaceBound) (a := rAddr) (s := rZero) (x := x2)
    (by wram_simp [x2]; rfl) (by wram_simp [x2, x1, hZero]; rfl) (by omega)
  set x3 := x2.write (inst.inputEnd + 1) 0
  refine ⟨x3, h1.seq (h2.seq h3), by wram_simp [x3, x2, x1, hOut], ?_⟩
  rw [outputList_eq_iff]
  refine ⟨by simp [x3, x2, x1, Data.write_mem, Data.set_mem], fun i ↦ ?_⟩
  fin_cases i
  simp [Block.read, x3, Data.write_mem]

private lemma dfsBacktrack_execBounded {w depth : ℕ} {inst : HBInstance}
    {p : Fin depth ↪ Fin inst.g.n} {nextArr : Fin depth → ℕ}
    (hdepth : depth < inst.g.n - inst.k - 1)
    (z : Data 32) (hz : PrefixState inst depth p nextArr z) (hw : inst.FitsWidth w) :
    ∃ z1, ExecBounded w inst.spaceBound dfsBacktrackCode z z1 8 ∧
      BacktrackPost inst depth p nextArr z1 := by
  have hbl := hb_layout_eq inst
  rcases hz with ⟨hctx, hA, hG, hDep, hcsr, hLmem, hUsed, hNext⟩
  cases depth with
  | zero =>
    have hcond : Cond.Holds (.eq rDepth rZero) z := by
      simp only [Cond.holds_eq, hDep, hctx.1.hZero]
    have hcp := execBounded_copy (w := w) (L := inst.spaceBound) (d := rAlpha) (s := rZero)
      (x := z) hctx.1.hZero
    refine ⟨z.set rAlpha 0, (ExecBounded.branch_pos hcond hcp).mono (by omega),
      dfsCtx_of_pres hctx fun i hi ↦ ?_, by wram_simp, by wram_simp [hG]⟩
    have hne : i ≠ rAlpha := by rcases hi with h | h <;> intro heq <;> subst heq <;> simp at h
    simp [Data.set_regs, Function.update_of_ne hne]
  | succ depth₀ =>
    have hnot : ¬ Cond.Holds (.eq rDepth rZero) z := by
      simp only [Cond.holds_eq, hDep, hctx.1.hZero]; omega
    set z1 := (z.set rDepth depth₀).set rAddr (inst.lBase + depth₀)
    have hs1 : ExecBounded w inst.spaceBound
        (ram[ rDepth ← rDepth - rOne; rAddr ← rVisBase + rDepth ] : Code .standard 32) z z1 2 := by
      refine ExecBounded.of_execWithin_regOnly (by decide) (WP.execWithin ?_)
      have hf1 : Fits w depth₀ := hw.of_le (by omega)
      have hf2 : Fits w (inst.lBase + depth₀) := hw.of_le (by omega)
      wram_exec [hDep, hctx.1.hOne, hctx.1.hL, hf1, hf2]
      simp [z1]
    set u := p (Fin.last depth₀)
    have hs2 := execBounded_load (w := w) (L := inst.spaceBound) (d := rU) (a := rAddr) (x := z1)
      (by wram_simp [z1])
      (show z1.mem (inst.lBase + depth₀) = u.val from hLmem (Fin.last depth₀)) (by omega)
    set z2 := z1.set rU u.val
    have hs3 := execBounded_add (w := w) (L := inst.spaceBound) (d := rAddr) (i := rQBase)
      (j := rU) (x := z2) (by wram_simp [z2, z1, hctx.1.hUsed]; rfl) (by wram_simp [z2]; rfl)
      (hw.of_le (by have := u.isLt; omega))
    set z3 := z2.set rAddr (inst.usedBase + u.val)
    have hs4 := execBounded_store (w := w) (L := inst.spaceBound) (a := rAddr) (s := rZero)
      (x := z3) (by wram_simp [z3]; rfl) (by wram_simp [z3, z2, z1, hctx.1.hZero]; rfl)
      (by have := u.isLt; omega)
    set z4 := z3.write (inst.usedBase + u.val) 0
    have hpres : ∀ i : Fin 32, i.val < 14 ∨ 28 ≤ i.val → z4.regs i = z.regs i := by
      intro i hi
      have hnot' : i ≠ rAddr ∧ i ≠ rU ∧ i ≠ rDepth := by
        rcases hi with h | h <;> refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
      simp [z4, z3, z2, z1, Data.set_regs, Data.write_regs,
        Function.update_of_ne hnot'.1, Function.update_of_ne hnot'.2.1,
        Function.update_of_ne hnot'.2.2]
    have hmem_ne : ∀ a, a ≠ inst.usedBase + u.val → z4.mem a = z.mem a := fun a hne ↦ by
      simp [z4, z3, z2, z1, Data.write_mem, Data.set_mem, Function.update_of_ne hne]
    refine ⟨z4, (ExecBounded.branch_neg hnot (hs1.seq (hs2.seq (hs3.seq hs4)))).mono (by omega),
      ⟨dfsCtx_of_pres hctx fun i hi ↦ hpres i (by omega),
       (hpres rAlpha (Or.inl (by decide))).trans hA,
       (hpres rGamma (Or.inl (by decide))).trans hG,
       by wram_simp [z4, z3, z2, z1],
       ⟨fun i hi ↦ by rw [hmem_ne _ (by omega)]; exact hcsr.off_eq i hi,
        fun e he ↦ by
          rw [hmem_ne _ (by rw [inst.g.arcs_length] at he; omega)]
          exact hcsr.arc_eq e he⟩,
       fun i ↦ by rw [hmem_ne _ (by have := i.isLt; omega)]; exact hLmem i.castSucc,
       fun v ↦ ?_,
       fun i ↦ by rw [hmem_ne _ (by have := u.isLt; omega)]; exact hNext i.castSucc⟩,
      by rw [hmem_ne _ (by have := u.isLt; omega)]; exact hNext (Fin.last depth₀)⟩
    by_cases hvu : v = u
    · subst hvu
      have hnot_in : u ∉ Set.range (prefixInit p) := last_not_mem_range_prefixInit p
      simp only [z4, Data.write_mem, Function.update_self, hnot_in, ↓reduceIte]
    · have hne : inst.usedBase + v.val ≠ inst.usedBase + u.val := fun h ↦ hvu (Fin.ext (by omega))
      simp only [hmem_ne _ hne, hUsed v, range_prefixInit_insert p v,
        show v ≠ p (Fin.last depth₀) from hvu, false_or]

private lemma dfsLeaf_execBounded {w d0 : ℕ} {inst : HBInstance}
    (hd_eq : inst.g.n - inst.k - 1 = d0 + 1)
    {p : Fin (d0 + 1) ↪ Fin inst.g.n} {nextArr : Fin (d0 + 1) → ℕ}
    (z : Data 32) (hz : PrefixState inst (d0 + 1) p nextArr z) (hw : inst.FitsWidth w) :
    let L : LeftPartialLayout (Fin inst.g.n) inst.k :=
      ⟨fun i ↦ p (i.cast (by simp [hd_eq])), fun _ _ h ↦ Fin.ext (by
        simpa using congrArg Fin.val (p.injective h))⟩
    ∃ z1, ExecBounded w inst.spaceBound dfsLeafCode z z1 (105 * inst.g.n * inst.g.n + 15) ∧
      ((∀ j : Fin (Fintype.card (Fin inst.g.n) - inst.k - 1),
          inst.g.n - inst.k - j.val - 1 ≤ (candidateSet inst.g.graph inst.k L j).card) →
        z1.regs rAlpha = 0 ∧ FoundPost inst z1) ∧
      (¬ (∀ j : Fin (Fintype.card (Fin inst.g.n) - inst.k - 1),
          inst.g.n - inst.k - j.val - 1 ≤ (candidateSet inst.g.graph inst.k L j).card) →
        BacktrackPost inst (d0 + 1) p nextArr z1) := by
  intro L
  have hbl := hb_layout_eq inst
  rcases hz with ⟨hctx, _, _, _, hcsr, hLmem, hUsed, hNext⟩
  have hlay := hbInstance_checkMemLayout inst
  have hLmem' : ∀ i : Fin (Fintype.card (Fin inst.g.n) - inst.k - 1),
      z.mem (inst.lBase + i.val) = (L i).val := fun i ↦ hLmem (i.cast (by simp [hd_eq]))
  have hrange : Set.range L = Set.range p := by
    ext v; constructor
    · rintro ⟨i, rfl⟩; exact ⟨i.cast (by simp [hd_eq]), rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.cast (by simp [hd_eq]), by change p ((i.cast _).cast _) = p i; simp⟩
  have hUsed' : ∀ v : Fin inst.g.n,
      z.mem (inst.usedBase + v.val) = if v ∈ Set.range L then 1 else 0 := fun v ↦ by
    simp only [hrange]; exact hUsed v
  obtain ⟨z0, hchk, hz0r, _, hz0iff, hz0out, hz0k⟩ :=
    checkAndBuildCode_execBounded z hlay hctx.1.hZero hctx.1.hOne hctx.1.hTwo hctx.1.hN
      hctx.1.hOff hctx.1.hArc hctx.1.hOut hctx.1.hL hctx.1.hUsed hctx.1.hK hctx.1.hD hctx.1.hBMap
      hcsr hLmem' hUsed' hw
  have hz0ctx : DFSCtx inst z0 := dfsCtx_of_pres hctx hz0r
  have hz0keep_all : ∀ a, a < inst.inputEnd ∨
      (inst.lBase ≤ a ∧ a < inst.bMapBase) → z0.mem a = z.mem a := fun a ha ↦
    hz0k a (by rcases ha with h | h <;> omega)
  by_cases hV1 : z0.regs rV = 1
  · have hcond : Cond.Holds (.eq rV rOne) z0 := by simp only [Cond.holds_eq, hV1, hz0ctx.1.hOne]
    set z1 := (z0.set rGamma 1).set rAlpha 0
    have hbr : ExecBounded w inst.spaceBound
        (ram[ rGamma ← rOne; rAlpha ← rZero ] : Code .standard 32) z0 z1 2 := by
      refine ExecBounded.of_execWithin_regOnly (by decide) (WP.execWithin ?_)
      wram_exec [hz0ctx.1.hOne, hz0ctx.1.hZero]; rfl
    obtain ⟨π, hbw, hout⟩ := hz0out hV1
    have hz1_ctx : DFSCtx inst z1 := dfsCtx_of_pres hz0ctx fun i hi ↦ by
      have hne : i ≠ rAlpha ∧ i ≠ rGamma := by
        rcases hi with h | h <;> refine ⟨?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
      simp [z1, Data.set_regs, Function.update_of_ne hne.1, Function.update_of_ne hne.2]
    refine ⟨z1, (hchk.seq (ExecBounded.branch_pos hcond hbr)).mono (by omega),
      fun _ ↦ ⟨by wram_simp [z1], hz1_ctx, by wram_simp [z1], ⟨π, hbw, hout⟩⟩,
      fun hbad ↦ absurd (hz0iff.mp hV1) hbad⟩
  · clear hz0out
    have hnot : ¬ Cond.Holds (.eq rV rOne) z0 := by
      simp only [Cond.holds_eq, hz0ctx.1.hOne]; exact hV1
    set z1 := (((z0.set rGamma 0).set rAlpha 1).set rDepth d0).set rAddr (inst.lBase + d0)
    have hs1 : ExecBounded w inst.spaceBound
        (ram[ rGamma ← rZero; rAlpha ← rOne; rDepth ← rD - rOne; rAddr ← rVisBase + rDepth ] :
          Code .standard 32) z0 z1 4 := by
      refine ExecBounded.of_execWithin_regOnly (by decide) (WP.execWithin ?_)
      have hf1 : Fits w d0 := hw.of_le (by omega)
      have hf2 : Fits w (inst.lBase + d0) := hw.of_le (by omega)
      have hD0 : z0.regs rD = d0 + 1 := hz0ctx.1.hD.trans hd_eq
      wram_exec [hz0ctx.1.hZero, hz0ctx.1.hOne, hD0, hz0ctx.1.hL, hf1, hf2]
      simp [z1]
    set u := p (Fin.last d0)
    have hz0L : z0.mem (inst.lBase + d0) = u.val := by
      rw [hz0keep_all _ (Or.inr ⟨by omega, by omega⟩)]
      exact hLmem (Fin.last d0)
    have hs2 := execBounded_load (w := w) (L := inst.spaceBound) (d := rU) (a := rAddr) (x := z1)
      (by wram_simp [z1]) (show z1.mem (inst.lBase + d0) = u.val from hz0L) (by omega)
    set z2 := z1.set rU u.val
    have hs3 := execBounded_add (w := w) (L := inst.spaceBound) (d := rAddr) (i := rQBase)
      (j := rU) (x := z2) (by wram_simp [z2, z1, hz0ctx.1.hUsed]; rfl) (by wram_simp [z2]; rfl)
      (hw.of_le (by have := u.isLt; omega))
    set z3 := z2.set rAddr (inst.usedBase + u.val)
    have hs4 := execBounded_store (w := w) (L := inst.spaceBound) (a := rAddr) (s := rZero)
      (x := z3) (by wram_simp [z3]; rfl) (by wram_simp [z3, z2, z1, hz0ctx.1.hZero]; rfl)
      (by have := u.isLt; omega)
    set z4 := z3.write (inst.usedBase + u.val) 0
    have hpres : ∀ i : Fin 32, i.val < 12 ∨ 28 ≤ i.val → z4.regs i = z0.regs i := by
      intro i hi
      have hnot' : i ≠ rAddr ∧ i ≠ rU ∧ i ≠ rDepth ∧ i ≠ rAlpha ∧ i ≠ rGamma := by
        rcases hi with h | h <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;>
          simp at h
      simp [z4, z3, z2, z1, Data.set_regs, Data.write_regs,
        Function.update_of_ne hnot'.1, Function.update_of_ne hnot'.2.1,
        Function.update_of_ne hnot'.2.2.1, Function.update_of_ne hnot'.2.2.2.1,
        Function.update_of_ne hnot'.2.2.2.2]
    have hmem_z : ∀ a, a ≠ inst.usedBase + u.val →
        (a < inst.inputEnd ∨ (inst.lBase ≤ a ∧ a < inst.bMapBase)) → z4.mem a = z.mem a := by
      intro a hne ha
      simp only [z4, z3, z2, z1, Data.write_mem, Data.set_mem, Function.update_of_ne hne]
      exact hz0keep_all a ha
    refine ⟨z4, (hchk.seq (ExecBounded.branch_neg hnot
        (hs1.seq (hs2.seq (hs3.seq hs4))))).mono (by omega),
      fun hok ↦ absurd (hz0iff.mpr hok) hV1, fun _ ↦ ?_⟩
    refine ⟨⟨dfsCtx_of_pres hz0ctx hpres, by wram_simp [z4, z3, z2, z1],
      by wram_simp [z4, z3, z2, z1], by wram_simp [z4, z3, z2, z1],
      ⟨fun i hi ↦ by rw [hmem_z _ (by omega) (Or.inl (by omega))]; exact hcsr.off_eq i hi,
       fun e he ↦ by
         rw [hmem_z _ (by rw [inst.g.arcs_length] at he; omega)
           (Or.inl (by rw [inst.g.arcs_length] at he; omega))]
         exact hcsr.arc_eq e he⟩,
      fun i ↦ by
        rw [hmem_z _ (by have := i.isLt; omega) (Or.inr ⟨by omega, by have := i.isLt; omega⟩)]
        exact hLmem i.castSucc,
      fun v ↦ ?_,
      fun i ↦ by
        rw [hmem_z _ (by have := u.isLt; omega) (Or.inr ⟨by omega, by have := i.isLt; omega⟩)]
        exact hNext i.castSucc⟩,
      by rw [hmem_z _ (by have := u.isLt; omega) (Or.inr ⟨by omega, by omega⟩)]
         exact hNext (Fin.last d0)⟩
    by_cases hvu : v = u
    · subst hvu
      have hnot_in : u ∉ Set.range (prefixInit p) := last_not_mem_range_prefixInit p
      simp only [z4, Data.write_mem, Function.update_self, hnot_in, ↓reduceIte]
    · have hne : inst.usedBase + v.val ≠ inst.usedBase + u.val := fun h ↦ hvu (Fin.ext (by omega))
      simp only [hmem_z _ hne (Or.inr ⟨by omega, by have := v.isLt; omega⟩), hUsed v,
        range_prefixInit_insert p v, show v ≠ p (Fin.last d0) from hvu, false_or]

private lemma dfsSubtree_execBounded {w : ℕ} (inst : HBInstance) (hw : inst.FitsWidth w) :
    ∀ (rem depth : ℕ) (hsum : depth + rem = inst.g.n - inst.k - 1)
      (p : Fin depth ↪ Fin inst.g.n) (nextArr : Fin depth → ℕ)
      (z : Data 32) (Post : Data 32 → Prop) (T_cont : ℕ),
      PrefixState inst depth p nextArr z →
      (∀ _ : depth < inst.g.n - inst.k - 1, z.mem (inst.nextBase + depth) = 0) →
      (∀ z_ret, BacktrackPost inst depth p nextArr z_ret →
        ∃ y, ExecBounded w inst.spaceBound (.loop (.eq rAlpha rOne) dfsStepCode) z_ret y T_cont ∧
          Post y) →
      ∃ y, ExecBounded w inst.spaceBound (.loop (.eq rAlpha rOne) dfsStepCode) z y
          (subtreeBudget inst.g.n rem + T_cont) ∧
        (HasFeasibleExt inst (by omega) p → FoundPost inst y) ∧
        (¬ HasFeasibleExt inst (by omega) p → Post y) := by
  have hbl := hb_layout_eq inst
  intro rem
  induction rem with
  | zero =>
    intro depth hsum p nextArr z Post T_cont hz _ hcont
    cases depth with
    | zero => have := inst.hk_hi; omega
    | succ d0 =>
      have hd_eq : inst.g.n - inst.k - 1 = d0 + 1 := by omega
      have hloop_c : Cond.Holds (.eq rAlpha rOne) z := by
        simp only [Cond.holds_eq, hz.2.1, hz.1.1.hOne]
      have hbr_c : Cond.Holds (.eq rDepth rD) z := by
        simp only [Cond.holds_eq, hz.2.2.2.1, hz.1.1.hD, hd_eq]
      let L : LeftPartialLayout (Fin inst.g.n) inst.k :=
        ⟨fun i ↦ p (i.cast (by simp [hd_eq])), fun _ _ h ↦ Fin.ext (by
          simpa using congrArg Fin.val (p.injective h))⟩
      obtain ⟨z1, hleaf, hpos, hneg⟩ := dfsLeaf_execBounded hd_eq z hz hw
      have hstep : ExecBounded w inst.spaceBound dfsStepCode z z1
          (105 * inst.g.n * inst.g.n + 16) :=
        ExecBounded.branch_pos hbr_c hleaf
      have hfe_iff : HasFeasibleExt inst (by omega) p ↔
          ∀ j : Fin (Fintype.card (Fin inst.g.n) - inst.k - 1),
            inst.g.n - inst.k - j.val - 1 ≤ (candidateSet inst.g.graph inst.k L j).card := by
        constructor
        · rintro ⟨L', hL'p, hHall⟩
          have hEq : L' = L := by
            ext i
            change (L' i).val = (p (i.cast (by simp [hd_eq]))).val
            exact congrArg Fin.val (hL'p (i.cast (by simp [hd_eq])))
          rwa [← hEq]
        · intro hHall
          exact ⟨L, fun i ↦ by change p _ = p i; simp, hHall⟩
      by_cases hHall : ∀ j : Fin (Fintype.card (Fin inst.g.n) - inst.k - 1),
          inst.g.n - inst.k - j.val - 1 ≤ (candidateSet inst.g.graph inst.k L j).card
      · obtain ⟨hz1A, hfound⟩ := hpos hHall
        have hnot_loop : ¬ Cond.Holds (.eq rAlpha rOne) z1 := by
          simp only [Cond.holds_eq, hz1A, hfound.1.1.hOne]; omega
        have hfe : HasFeasibleExt inst (by omega) p := hfe_iff.mpr hHall
        exact ⟨z1, (ExecBounded.loop_iter hloop_c hstep (ExecBounded.loop_exit hnot_loop)).mono
          (by simp [subtreeBudget]; omega), fun _ ↦ hfound, fun h ↦ absurd hfe h⟩
      · obtain ⟨y, hrest, hpost⟩ := hcont z1 (hneg hHall)
        have hnot_fe : ¬ HasFeasibleExt inst (by omega) p := fun h ↦ hHall (hfe_iff.mp h)
        exact ⟨y, (ExecBounded.loop_iter hloop_c hstep hrest).mono
          (by simp [subtreeBudget]; omega), fun h ↦ absurd h hnot_fe, fun _ ↦ hpost⟩
  | succ rem ih_rem =>
    intro depth hsum p nextArr z Post T_cont hz hnext0 hcont
    have hdepth_lt : depth < inst.g.n - inst.k - 1 := by omega
    have hinner : ∀ (leftV startV : ℕ) (_ : startV + leftV = inst.g.n) (z0 : Data 32),
        PrefixState inst depth p nextArr z0 →
        z0.mem (inst.nextBase + depth) = startV →
        ∃ y, ExecBounded w inst.spaceBound (.loop (.eq rAlpha rOne) dfsStepCode) z0 y
            (innerBudget inst.g.n rem leftV + T_cont) ∧
          (HasFeasibleExtFrom inst hdepth_lt p startV → FoundPost inst y) ∧
          (¬ HasFeasibleExtFrom inst hdepth_lt p startV → Post y) := by
      intro leftV
      induction leftV with
      | zero =>
        intro startV hsv z0 hz0 hnv
        have hsv_eq : startV = inst.g.n := by omega
        subst hsv_eq
        have hloop_c : Cond.Holds (.eq rAlpha rOne) z0 := by
          simp only [Cond.holds_eq, hz0.2.1, hz0.1.1.hOne]
        have hbr_ne : ¬ Cond.Holds (.eq rDepth rD) z0 := by
          simp only [Cond.holds_eq, hz0.2.2.2.1, hz0.1.1.hD]; omega
        have hs1 := execBounded_add (w := w) (L := inst.spaceBound) (d := rAddr) hz0.1.2
          hz0.2.2.2.1 (hw.of_le (by omega))
        set a1 := z0.set rAddr (inst.nextBase + depth)
        have hs2 := execBounded_load (w := w) (L := inst.spaceBound) (d := rU) (a := rAddr)
          (x := a1) (by wram_simp [a1]) (show a1.mem (inst.nextBase + depth) = inst.g.n from hnv)
          (by omega)
        set a2 := a1.set rU inst.g.n
        have hnot_lt : ¬ Cond.Holds (.lt rU rN) a2 := by
          simp only [Cond.holds_lt]; wram_simp [a2, a1, hz0.1.1.hN]
        have ha2_ps : PrefixState inst depth p nextArr a2 :=
          ⟨dfsCtx_of_pres hz0.1 fun i hi ↦ by
             have hne : i ≠ rU ∧ i ≠ rAddr := by
               rcases hi with h | h <;> refine ⟨?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
             simp [a2, a1, Data.set_regs, Function.update_of_ne hne.1, Function.update_of_ne hne.2],
           by wram_simp [a2, a1, hz0.2.1], by wram_simp [a2, a1, hz0.2.2.1],
           by wram_simp [a2, a1, hz0.2.2.2.1], hz0.2.2.2.2.1, hz0.2.2.2.2.2.1,
           hz0.2.2.2.2.2.2.1, hz0.2.2.2.2.2.2.2⟩
        obtain ⟨z1, hbt, hbt_post⟩ := dfsBacktrack_execBounded hdepth_lt a2 ha2_ps hw
        have hstep : ExecBounded w inst.spaceBound dfsStepCode z0 z1 16 :=
          (ExecBounded.branch_neg hbr_ne
            (hs1.seq (hs2.seq (ExecBounded.branch_neg hnot_lt hbt)))).mono (by omega)
        obtain ⟨y, hrest, hpost⟩ := hcont z1 hbt_post
        have hnot_ext : ¬ HasFeasibleExtFrom inst hdepth_lt p inst.g.n := by
          rintro ⟨L, _, hge, _⟩
          have := (L ⟨depth, by simp; omega⟩).isLt; omega
        exact ⟨y, (ExecBounded.loop_iter hloop_c hstep hrest).mono
          (by simp [innerBudget]; omega), fun h ↦ absurd h hnot_ext, fun _ ↦ hpost⟩
      | succ leftV ih_v =>
        intro startV hsv z0 hz0 hnv
        have hsv_lt : startV < inst.g.n := by omega
        let v : Fin inst.g.n := ⟨startV, hsv_lt⟩
        have hloop_c : Cond.Holds (.eq rAlpha rOne) z0 := by
          simp only [Cond.holds_eq, hz0.2.1, hz0.1.1.hOne]
        have hbr_ne : ¬ Cond.Holds (.eq rDepth rD) z0 := by
          simp only [Cond.holds_eq, hz0.2.2.2.1, hz0.1.1.hD]; omega
        have hs1 := execBounded_add (w := w) (L := inst.spaceBound) (d := rAddr) hz0.1.2
          hz0.2.2.2.1 (hw.of_le (by omega))
        set a1 := z0.set rAddr (inst.nextBase + depth)
        have hs2 := execBounded_load (w := w) (L := inst.spaceBound) (d := rU) (a := rAddr)
          (x := a1) (by wram_simp [a1]) (show a1.mem (inst.nextBase + depth) = startV from hnv)
          (by omega)
        set a2 := a1.set rU startV
        have hlt_c : Cond.Holds (.lt rU rN) a2 := by
          simp only [Cond.holds_lt]; wram_simp [a2, a1, hz0.1.1.hN]; exact hsv_lt
        have hs3 := execBounded_add (w := w) (L := inst.spaceBound) (d := rW) (i := rU)
          (j := rOne) (x := a2) (by wram_simp [a2]; rfl)
          (by wram_simp [a2, a1, hz0.1.1.hOne]; rfl)
          (hw.of_le (by omega))
        set a3 := a2.set rW (startV + 1)
        have hs4 := execBounded_store (w := w) (L := inst.spaceBound) (a := rAddr) (s := rW)
          (x := a3) (by wram_simp [a3, a2, a1]; rfl) (by wram_simp [a3]; rfl)
          (by omega)
        set a4 := a3.write (inst.nextBase + depth) (startV + 1)
        have hs5 := execBounded_add (w := w) (L := inst.spaceBound) (d := rAddr) (i := rQBase)
          (j := rU) (x := a4) (by wram_simp [a4, a3, a2, a1, hz0.1.1.hUsed]; rfl)
          (by wram_simp [a4, a3, a2]; rfl)
          (hw.of_le (by
            omega))
        set a5 := a4.set rAddr (inst.usedBase + startV)
        have ha5_used : a5.mem (inst.usedBase + startV) = if v ∈ Set.range p then 1 else 0 := by
          have hne : inst.usedBase + startV ≠ inst.nextBase + depth := by
            omega
          simp only [a5, a4, a3, a2, a1, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
          exact hz0.2.2.2.2.2.2.1 v
        have hs6 := execBounded_load (w := w) (L := inst.spaceBound) (d := rTmp) (a := rAddr)
          (x := a5) (by wram_simp [a5]) ha5_used
          (by omega)
        set a6 := a5.set rTmp (if v ∈ Set.range p then 1 else 0)
        by_cases hv_mem : v ∈ Set.range p
        · have hnot0 : ¬ Cond.Holds (.eq rTmp rZero) a6 := by
            simp only [Cond.holds_eq]; wram_simp [a6, a5, a4, a3, a2, a1, hz0.1.1.hZero, hv_mem]
          have hs7 := execBounded_copy (w := w) (L := inst.spaceBound) (d := rTmp) (s := rZero)
            (x := a6) (by wram_simp [a6, a5, a4, a3, a2, a1, hz0.1.1.hZero]; rfl)
          set a7 := a6.set rTmp 0
          have hstep : ExecBounded w inst.spaceBound dfsStepCode z0 a7 20 :=
            (ExecBounded.branch_neg hbr_ne
              (hs1.seq (hs2.seq (ExecBounded.branch_pos hlt_c
                (hs3.seq (hs4.seq (hs5.seq (hs6.seq (ExecBounded.branch_neg hnot0 hs7))))))))).mono
                (by omega)
          have ha7_pres : ∀ i : Fin 32, i.val < 20 ∨ 28 ≤ i.val → a7.regs i = z0.regs i := by
            intro i hi
            have hnot' : i ≠ rTmp ∧ i ≠ rAddr ∧ i ≠ rW ∧ i ≠ rU := by
              rcases hi with h | h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;>
                simp at h
            simp [a7, a6, a5, a4, a3, a2, a1, Data.set_regs, Data.write_regs,
              Function.update_of_ne hnot'.1, Function.update_of_ne hnot'.2.1,
              Function.update_of_ne hnot'.2.2.1, Function.update_of_ne hnot'.2.2.2]
          have ha7_mem_ne : ∀ a, a ≠ inst.nextBase + depth → a7.mem a = z0.mem a := fun a hne ↦ by
            simp [a7, a6, a5, a4, a3, a2, a1, Data.set_mem, Data.write_mem,
              Function.update_of_ne hne]
          have ha7_ps : PrefixState inst depth p nextArr a7 :=
            ⟨dfsCtx_of_pres hz0.1 fun i hi ↦ ha7_pres i (by omega),
             (ha7_pres rAlpha (Or.inl (by decide))).trans hz0.2.1,
             (ha7_pres rGamma (Or.inl (by decide))).trans hz0.2.2.1,
             (ha7_pres rDepth (Or.inl (by decide))).trans hz0.2.2.2.1,
             ⟨fun i hi ↦ by
                rw [ha7_mem_ne _ (by omega)]
                exact hz0.2.2.2.2.1.off_eq i hi,
              fun e he ↦ by
                rw [ha7_mem_ne _ (by rw [inst.g.arcs_length] at he
                                     omega)]
                exact hz0.2.2.2.2.1.arc_eq e he⟩,
             fun i ↦ by
               rw [ha7_mem_ne _ (by have := i.isLt
                                    omega)]
               exact hz0.2.2.2.2.2.1 i,
             fun u ↦ by
               rw [ha7_mem_ne _ (by have := u.isLt
                                    omega)]
               exact hz0.2.2.2.2.2.2.1 u,
             fun i ↦ by
               rw [ha7_mem_ne _ (by have := i.isLt; omega)]
               exact hz0.2.2.2.2.2.2.2 i⟩
          obtain ⟨y, hrest, hy⟩ := ih_v (startV + 1) (by omega) a7 ha7_ps
            (by simp [a7, a6, a5, a4, Data.set_mem, Data.write_mem])
          have hfe_eq : HasFeasibleExtFrom inst hdepth_lt p startV ↔
              HasFeasibleExtFrom inst hdepth_lt p (startV + 1) := by
            constructor
            · rintro ⟨L, hLp, hge, hHall⟩
              refine ⟨L, hLp, ?_, hHall⟩
              rcases Nat.eq_or_lt_of_le hge with heq | hlt
              · rcases hv_mem with ⟨i, hi⟩
                have hLi : L ⟨i.val, by have := i.isLt; simp; omega⟩ =
                    L ⟨depth, by simp; omega⟩ := by
                  rw [hLp i, hi]; exact Fin.ext heq
                have hval := congrArg Fin.val (L.injective hLi)
                dsimp only at hval
                have := i.isLt; omega
              · omega
            · rintro ⟨L, hLp, hge, hHall⟩; exact ⟨L, hLp, by omega, hHall⟩
          exact ⟨y, (ExecBounded.loop_iter hloop_c hstep hrest).mono
            (by simp [innerBudget]; omega),
            fun h ↦ hy.1 (hfe_eq.mp h), fun h ↦ hy.2 (fun h' ↦ h (hfe_eq.mpr h'))⟩
        · have hce0 : Cond.Holds (.eq rTmp rZero) a6 := by
            simp only [Cond.holds_eq]; wram_simp [a6, a5, a4, a3, a2, a1, hz0.1.1.hZero, hv_mem]
          have hb1 := execBounded_add (w := w) (L := inst.spaceBound) (d := rAddr) (i := rVisBase)
            (j := rDepth) (x := a6) (by wram_simp [a6, a5, a4, a3, a2, a1, hz0.1.1.hL]; rfl)
            (by wram_simp [a6, a5, a4, a3, a2, a1, hz0.2.2.2.1]; rfl)
            (hw.of_le (by omega))
          set b1 := a6.set rAddr (inst.lBase + depth)
          have hb2 := execBounded_store (w := w) (L := inst.spaceBound) (a := rAddr) (s := rU)
            (x := b1) (by wram_simp [b1]; rfl) (by wram_simp [b1, a6, a5, a4, a3, a2]; rfl)
            (by omega)
          set b2 := b1.write (inst.lBase + depth) startV
          have hb3 := execBounded_add (w := w) (L := inst.spaceBound) (d := rAddr) (i := rQBase)
            (j := rU) (x := b2) (by wram_simp [b2, b1, a6, a5, a4, a3, a2, a1, hz0.1.1.hUsed]; rfl)
            (by wram_simp [b2, b1, a6, a5, a4, a3, a2]; rfl) (hw.of_le (by omega))
          set b3 := b2.set rAddr (inst.usedBase + startV)
          have hb4 := execBounded_store (w := w) (L := inst.spaceBound) (a := rAddr) (s := rOne)
            (x := b3) (by wram_simp [b3]; rfl)
            (by wram_simp [b3, b2, b1, a6, a5, a4, a3, a2, a1, hz0.1.1.hOne]; rfl) (by omega)
          set b4 := b3.write (inst.usedBase + startV) 1
          have hb5 := execBounded_add (w := w) (L := inst.spaceBound) (d := rDepth) (i := rDepth)
            (j := rOne) (x := b4)
            (by wram_simp [b4, b3, b2, b1, a6, a5, a4, a3, a2, a1, hz0.2.2.2.1]; rfl)
            (by wram_simp [b4, b3, b2, b1, a6, a5, a4, a3, a2, a1, hz0.1.1.hOne]; rfl)
            (hw.of_le (by omega))
          set b5 := b4.set rDepth (depth + 1)
          have hsub_br : ∃ b6, ExecBounded w inst.spaceBound
              (.branch (.lt rDepth rD)
                (.seq (ram[ rAddr ← rAuxA + rDepth ]) (ram[ *rAddr ← rZero ]))
                (ram[ rTmp ← rZero ])) b5 b6 3 ∧
              (∀ i : Fin 32, i ≠ rAddr ∧ i ≠ rTmp → b6.regs i = b5.regs i) ∧
              (∀ _ : depth + 1 < inst.g.n - inst.k - 1, b6.mem (inst.nextBase + (depth + 1)) = 0) ∧
              (∀ a, a ≠ inst.nextBase + (depth + 1) → b6.mem a = b5.mem a) := by
            by_cases hlt1 : depth + 1 < inst.g.n - inst.k - 1
            · have hcc : Cond.Holds (.lt rDepth rD) b5 := by
                simp only [Cond.holds_lt]
                wram_simp [b5, b4, b3, b2, b1, a6, a5, a4, a3, a2, a1, hz0.1.1.hD]; exact hlt1
              have hc1 := execBounded_add (w := w) (L := inst.spaceBound) (d := rAddr) (i := rAuxA)
                (j := rDepth) (x := b5)
                (by wram_simp [b5, b4, b3, b2, b1, a6, a5, a4, a3, a2, a1, hz0.1.2]; rfl)
                (by wram_simp [b5]; rfl) (hw.of_le (by omega))
              set c1 := b5.set rAddr (inst.nextBase + (depth + 1))
              have hc2 := execBounded_store (w := w) (L := inst.spaceBound) (a := rAddr)
                (s := rZero) (x := c1) (by wram_simp [c1]; rfl)
                (by wram_simp [c1, b5, b4, b3, b2, b1, a6, a5, a4, a3, a2, a1, hz0.1.1.hZero]; rfl)
                (by omega)
              refine ⟨c1.write (inst.nextBase + (depth + 1)) 0,
                ExecBounded.branch_pos hcc (hc1.seq hc2),
                fun i ⟨h1, _⟩ ↦ by simp [c1, Data.write_regs, Data.set_regs,
                  Function.update_of_ne h1],
                fun _ ↦ by simp [Data.write_mem],
                fun a hne ↦ by simp [c1, Data.write_mem, Data.set_mem, Function.update_of_ne hne]⟩
            · have hnc : ¬ Cond.Holds (.lt rDepth rD) b5 := by
                simp only [Cond.holds_lt]
                wram_simp [b5, b4, b3, b2, b1, a6, a5, a4, a3, a2, a1, hz0.1.1.hD]; exact hlt1
              have hc1 := execBounded_copy (w := w) (L := inst.spaceBound) (d := rTmp) (s := rZero)
                (x := b5) (by wram_simp [b5, b4, b3, b2, b1, a6, a5, a4, a3, a2, a1,
                  hz0.1.1.hZero]; rfl)
              refine ⟨b5.set rTmp 0, ExecBounded.branch_neg hnc hc1,
                fun i ⟨_, h2⟩ ↦ by simp [Data.set_regs, Function.update_of_ne h2],
                fun h ↦ absurd h hlt1, fun _ _ ↦ rfl⟩
          obtain ⟨b6, hb6e, hb6r, hb6next, hb6m⟩ := hsub_br
          have hstep : ExecBounded w inst.spaceBound dfsStepCode z0 b6 23 :=
            (ExecBounded.branch_neg hbr_ne
              (hs1.seq (hs2.seq (ExecBounded.branch_pos hlt_c
                (hs3.seq (hs4.seq (hs5.seq (hs6.seq (ExecBounded.branch_pos hce0
                  (hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq hb6e)))))))))))))).mono (by omega)
          let p' := prefixSnoc p v hv_mem
          let nextArr' : Fin (depth + 1) → ℕ := Fin.snoc nextArr (startV + 1)
          have hb6_pres : ∀ i : Fin 32, i.val < 14 ∨ 28 ≤ i.val → b6.regs i = z0.regs i := by
            intro i hi
            have hnot' : i ≠ rAddr ∧ i ≠ rTmp ∧ i ≠ rDepth ∧ i ≠ rW ∧ i ≠ rU := by
              rcases hi with h | h <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;>
                simp at h
            rw [hb6r i ⟨hnot'.1, hnot'.2.1⟩]
            simp [b5, b4, b3, b2, b1, a6, a5, a4, a3, a2, a1, Data.set_regs, Data.write_regs,
              Function.update_of_ne hnot'.1, Function.update_of_ne hnot'.2.1,
              Function.update_of_ne hnot'.2.2.1, Function.update_of_ne hnot'.2.2.2.1,
              Function.update_of_ne hnot'.2.2.2.2]
          have hb6_mem_ne : ∀ a, a ≠ inst.nextBase + (depth + 1) →
              a ≠ inst.usedBase + startV → a ≠ inst.lBase + depth →
              a ≠ inst.nextBase + depth → b6.mem a = z0.mem a := by
            intro a h0 h1 h2 h3
            rw [hb6m a h0]
            simp only [b5, b4, b3, b2, b1, a6, a5, a4, a3, a2, a1, Data.set_mem, Data.write_mem,
              Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
          have hb6_ps : PrefixState inst (depth + 1) p' nextArr' b6 := by
            refine ⟨dfsCtx_of_pres hz0.1 fun i hi ↦ hb6_pres i (by omega),
              (hb6_pres rAlpha (Or.inl (by decide))).trans hz0.2.1,
              (hb6_pres rGamma (Or.inl (by decide))).trans hz0.2.2.1,
              by rw [hb6r rDepth (by decide)]; wram_simp [b5],
              ⟨fun i hi ↦ ?_, fun e he ↦ ?_⟩, fun i ↦ ?_, fun u ↦ ?_, fun i ↦ ?_⟩
            · rw [hb6_mem_ne _ (by omega) (by omega) (by omega) (by omega)]
              exact hz0.2.2.2.2.1.off_eq i hi
            · rw [inst.g.arcs_length] at he
              rw [hb6_mem_ne _ (by omega) (by omega) (by omega) (by omega)]
              exact hz0.2.2.2.2.1.arc_eq e (by rw [inst.g.arcs_length]; exact he)
            · cases i using Fin.lastCases with
              | last =>
                have hne0 : inst.lBase + depth ≠ inst.nextBase + (depth + 1) := by omega
                have hne1 : inst.lBase + depth ≠ inst.usedBase + startV := by omega
                simp only [Fin.val_last]
                rw [hb6m _ hne0]
                simp only [b5, b4, b3, b2, Data.set_mem, Data.write_mem,
                  Function.update_of_ne hne1, Function.update_self, p', prefixSnoc_last]; rfl
              | cast j =>
                have hj := j.isLt
                simp only [Fin.val_castSucc]
                rw [hb6_mem_ne _ (by omega) (by omega) (by omega) (by omega)]
                simpa only [p', prefixSnoc_castSucc] using hz0.2.2.2.2.2.1 j
            · by_cases huv : u = v
              · subst huv
                have hne0 : inst.usedBase + v.val ≠ inst.nextBase + (depth + 1) := by
                  have := v.isLt; omega
                rw [hb6m _ hne0]
                simp only [p', range_prefixSnoc, true_or, ↓reduceIte]
                simp only [b5, b4, v, Data.set_mem, Data.write_mem, Function.update_self]
              · have hu := u.isLt
                have hne1 : inst.usedBase + u.val ≠ inst.usedBase + startV := fun h ↦
                  huv (Fin.ext (by dsimp only [v]; omega))
                rw [hb6_mem_ne _ (by omega) hne1 (by omega) (by omega)]
                simpa only [p', range_prefixSnoc, huv, false_or] using hz0.2.2.2.2.2.2.1 u
            · cases i using Fin.lastCases with
              | last =>
                have hne0 : inst.nextBase + depth ≠ inst.nextBase + (depth + 1) := by omega
                have hne1 : inst.nextBase + depth ≠ inst.usedBase + startV := by omega
                have hne2 : inst.nextBase + depth ≠ inst.lBase + depth := by omega
                simp only [Fin.val_last]
                rw [hb6m _ hne0]
                simp only [b5, b4, b3, b2, b1, a6, a5, a4, Data.set_mem, Data.write_mem,
                  Function.update_of_ne hne1, Function.update_of_ne hne2, Function.update_self,
                  nextArr', Fin.snoc_last]
              | cast j =>
                have hj := j.isLt
                simp only [Fin.val_castSucc]
                rw [hb6_mem_ne _ (by omega) (by omega) (by omega) (by omega)]
                simpa only [nextArr', Fin.snoc_castSucc] using hz0.2.2.2.2.2.2.2 j
          let Post' : Data 32 → Prop := fun y ↦
            (HasFeasibleExtFrom inst hdepth_lt p (startV + 1) → FoundPost inst y) ∧
            (¬ HasFeasibleExtFrom inst hdepth_lt p (startV + 1) → Post y)
          have hcont' : ∀ z_ret, BacktrackPost inst (depth + 1) p' nextArr' z_ret →
              ∃ y, ExecBounded w inst.spaceBound (.loop (.eq rAlpha rOne) dfsStepCode) z_ret y
                  (innerBudget inst.g.n rem leftV + T_cont) ∧ Post' y := by
            intro z_ret ⟨hzr_ps, hzr_nv⟩
            have hps_p : PrefixState inst depth p nextArr z_ret := by
              simpa only [p', prefixInit_prefixSnoc, nextArr', Fin.snoc_castSucc] using hzr_ps
            have hnv_s : z_ret.mem (inst.nextBase + depth) = startV + 1 := by
              simpa [nextArr'] using hzr_nv
            exact ih_v (startV + 1) (by omega) z_ret hps_p hnv_s
          obtain ⟨y, hsub, hy⟩ :=
            ih_rem (depth + 1) (by omega) p' nextArr' b6 Post'
              (innerBudget inst.g.n rem leftV + T_cont) hb6_ps hb6next hcont'
          have hfe_split : HasFeasibleExtFrom inst hdepth_lt p startV ↔
              HasFeasibleExt inst (by omega) p' ∨
                HasFeasibleExtFrom inst hdepth_lt p (startV + 1) := by
            constructor
            · rintro ⟨L, hLp, hge, hHall⟩
              rcases Nat.eq_or_lt_of_le hge with heq | hlt
              · refine Or.inl ⟨L, fun i ↦ ?_, hHall⟩
                cases i using Fin.lastCases with
                | last =>
                  rw [show p' (Fin.last depth) = v from prefixSnoc_last p v hv_mem]
                  exact Fin.ext heq.symm
                | cast j =>
                  rw [show p' j.castSucc = p j from prefixSnoc_castSucc p v hv_mem j]
                  exact hLp j
              · exact Or.inr ⟨L, hLp, by omega, hHall⟩
            · rintro (⟨L, hLp', hHall⟩ | ⟨L, hLp, hge, hHall⟩)
              · refine ⟨L, fun i ↦ ?_, ?_, hHall⟩
                · simpa only [Fin.val_castSucc, p', prefixSnoc_castSucc] using hLp' i.castSucc
                · have h1 := congrArg Fin.val (hLp' (Fin.last depth))
                  simp only [Fin.val_last, p', prefixSnoc_last, v] at h1; omega
              · exact ⟨L, hLp, by omega, hHall⟩
          refine ⟨y, (ExecBounded.loop_iter hloop_c hstep hsub).mono
            (by simp [innerBudget]; omega), fun h1 ↦ ?_, fun h1 ↦ ?_⟩
          · by_cases hp' : HasFeasibleExt inst (by omega) p'
            · exact hy.1 hp'
            · exact (hy.2 hp').1 ((hfe_split.mp h1).resolve_left hp')
          · have hnot' : ¬ HasFeasibleExt inst (by omega) p' :=
              fun h ↦ h1 (hfe_split.mpr (Or.inl h))
            exact (hy.2 hnot').2 (fun h ↦ h1 (hfe_split.mpr (Or.inr h)))
    obtain ⟨y, he, hy⟩ := hinner inst.g.n 0 (Nat.zero_add _) z hz (hnext0 hdepth_lt)
    have hfe0 : HasFeasibleExtFrom inst hdepth_lt p 0 ↔ HasFeasibleExt inst (by omega) p := by
      constructor
      · rintro ⟨L, hLp, _, hHall⟩; exact ⟨L, hLp, hHall⟩
      · rintro ⟨L, hLp, hHall⟩; exact ⟨L, hLp, Nat.zero_le _, hHall⟩
    refine ⟨y, he.mono ?_, fun h ↦ hy.1 (hfe0.mpr h), fun h ↦ hy.2 (fun h' ↦ h (hfe0.mp h'))⟩
    rw [innerBudget_eq]; simp [subtreeBudget]

/-! ### Top-Level Word-RAM Exactness, Time, and Space Theorems -/

/-- **Algorithm 1 Word-RAM frontier-bounded and time-bounded certification
(`algorithm:1`, `main.tex:397-483`)**:
On any `HBInstance` `inst` (`⌊(n - 1)/2⌋ ≤ k < n - 1`) at any admissible word width `w`
(`inst.FitsWidth w`), `highBandwidthCode` executes in at most `400 * n ^ (n - k + 1)` standard
instructions with every memory access strictly below `inst.spaceBound = inst.inputEnd + 7 * n + 3`
(`O(n)` auxiliary words), returning at `y.regs rOutBase = inst.inputEnd`:
* `[0]` when `k < graphBandwidth inst.g.graph`, and
* `1 :: (List.finRange n).map (fun v ↦ (π v).val)` for a verified bandwidth-`k` layout `π`
  when `graphBandwidth inst.g.graph ≤ k`. -/
theorem highBandwidthCode_execBounded {w : ℕ} (inst : HBInstance) (hw : inst.FitsWidth w) :
    ∃ y, ExecBounded w inst.spaceBound highBandwidthCode (.init inst.encode) y
        (400 * inst.g.n ^ (inst.g.n - inst.k + 1)) ∧
      y.regs rOutBase = inst.inputEnd ∧
      (inst.k < graphBandwidth inst.g.graph → outputList y.mem inst.inputEnd = [0]) ∧
      (graphBandwidth inst.g.graph ≤ inst.k →
        ∃ π : Layout (Fin inst.g.n), layoutBandwidth inst.g.graph π ≤ inst.k ∧
          outputList y.mem inst.inputEnd = 1 :: (List.finRange inst.g.n).map (fun v ↦ (π v).val)) ∧
      Fits w (y.regs rOutBase + (outputList y.mem (y.regs rOutBase)).length) := by
  have hbl := hb_layout_eq inst
  have hn2 : 2 ≤ inst.g.n := by have := inst.hk_hi; omega
  have hexp3 : 3 ≤ inst.g.n - inst.k + 1 := by have := inst.hk_hi; omega
  have hpow3 : inst.g.n ^ 3 ≤ inst.g.n ^ (inst.g.n - inst.k + 1) :=
    Nat.pow_le_pow_right (by omega) hexp3
  have hm_sq : 2 * inst.g.m ≤ inst.g.n * inst.g.n := csrGraph_two_mul_m_le_sq inst.g
  have hmn_cube : inst.g.m * inst.g.n + 1 ≤ inst.g.n ^ 3 := by
    have h1 : 2 * (inst.g.m * inst.g.n) ≤ inst.g.n ^ 3 := by
      calc 2 * (inst.g.m * inst.g.n) = (2 * inst.g.m) * inst.g.n := by ring
        _ ≤ (inst.g.n * inst.g.n) * inst.g.n := Nat.mul_le_mul_right _ hm_sq
        _ = inst.g.n ^ 3 := by ring
    have h8 : 8 ≤ inst.g.n ^ 3 := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ inst.g.n ^ 3 := Nat.pow_le_pow_left hn2 3
    omega
  have hn_cube : inst.g.n ≤ inst.g.n ^ 3 := by
    calc inst.g.n = inst.g.n ^ 1 := (pow_one _).symm
      _ ≤ inst.g.n ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  -- Setup
  set x0 : Data 32 := .init inst.encode
  set x1 := ((((x0.set rZero 0).set rOne 1).set rTwo 2).set rThree 3).set rFour 4
  have hp1 : ExecBounded w inst.spaceBound
      (ram[ rZero ← #0; rOne ← #1; rTwo ← #2; rThree ← #3; rFour ← #4 ] : Code .standard 32)
      x0 x1 5 := by
    refine ExecBounded.of_execWithin_regOnly (by decide) (WP.execWithin ?_)
    have h0 : Fits w 0 := hw.of_le (by omega)
    have h1 : Fits w 1 := hw.of_le (by omega)
    have h2 : Fits w 2 := hw.of_le (by omega)
    have h3 : Fits w 3 := hw.of_le (by omega)
    have h4 : Fits w 4 := hw.of_le (by omega)
    wram_exec [h0, h1, h2, h3, h4]; rfl
  have hp2 := execBounded_load (w := w) (L := inst.spaceBound) (d := rN) (a := rOne) (x := x1)
    (by wram_simp [x1]) (show x1.mem 1 = inst.g.n from inst.init_mem_n (r := 32))
    (by omega)
  set x2 := x1.set rN inst.g.n
  have hp3 := execBounded_load (w := w) (L := inst.spaceBound) (d := rM) (a := rTwo) (x := x2)
    (by wram_simp [x2, x1]) (show x2.mem 2 = inst.g.m from inst.init_mem_m (r := 32))
    (by omega)
  set x3 := x2.set rM inst.g.m
  have hp4 := execBounded_load (w := w) (L := inst.spaceBound) (d := rK) (a := rThree) (x := x3)
    (by wram_simp [x3, x2, x1]) (show x3.mem 3 = inst.k from inst.init_mem_k (r := 32))
    (by omega)
  set x4 := x3.set rK inst.k
  set x5 :=
    ((((((((((((x4.set rD (inst.g.n - inst.k)).set rD (inst.g.n - inst.k - 1)).set
      rOffBase 4).set rArcBase 5).set rArcBase (5 + inst.g.n)).set
      rTmp (inst.g.m + inst.g.m)).set rOutBase inst.inputEnd).set
      rVisBase (inst.inputEnd + inst.g.n)).set rVisBase inst.lBase).set
      rQBase inst.usedBase).set rAuxA inst.nextBase).set rAuxB inst.bMapBase)
  have hp5 : ExecBounded w inst.spaceBound
      (ram[
        rD ← rN - rK; rD ← rD - rOne;
        rOffBase ← rFour;
        rArcBase ← rFour + rOne; rArcBase ← rArcBase + rN;
        rTmp ← rM + rM; rOutBase ← rArcBase + rTmp;
        rVisBase ← rOutBase + rN; rVisBase ← rVisBase + rTwo;
        rQBase ← rVisBase + rN;
        rAuxA ← rQBase + rN;
        rAuxB ← rAuxA + rN
      ] : Code .standard 32) x4 x5 12 := by
    refine ExecBounded.of_execWithin_regOnly (by decide) (WP.execWithin ?_)
    have h1 : x4.regs rOne = 1 := by wram_simp [x4, x3, x2, x1]
    have h2 : x4.regs rTwo = 2 := by wram_simp [x4, x3, x2, x1]
    have h4 : x4.regs rFour = 4 := by wram_simp [x4, x3, x2, x1]
    have hN : x4.regs rN = inst.g.n := by wram_simp [x4, x3, x2]
    have hM : x4.regs rM = inst.g.m := by wram_simp [x4, x3]
    have hK : x4.regs rK = inst.k := by wram_simp [x4]
    have hf1 : Fits w (inst.g.n - inst.k) :=
      hw.of_le (by omega)
    have hf2 : Fits w (inst.g.n - inst.k - 1) :=
      hw.of_le (by omega)
    have hf3 : Fits w 5 := hw.of_le (by omega)
    have hf4 : Fits w (5 + inst.g.n) :=
      hw.of_le (by omega)
    have hf5 : Fits w (inst.g.m + inst.g.m) :=
      hw.of_le (by omega)
    have hf6 : Fits w (5 + inst.g.n + (inst.g.m + inst.g.m)) :=
      hw.of_le (by omega)
    have hf7 : Fits w (5 + inst.g.n + (inst.g.m + inst.g.m) + inst.g.n) :=
      hw.of_le (by omega)
    have hf8 : Fits w (5 + inst.g.n + (inst.g.m + inst.g.m) + inst.g.n + 2) :=
      hw.of_le (by omega)
    have hf9 : Fits w (5 + inst.g.n + (inst.g.m + inst.g.m) + inst.g.n + 2 + inst.g.n) :=
      hw.of_le (by omega)
    have hf10 : Fits w (5 + inst.g.n + (inst.g.m + inst.g.m) + inst.g.n + 2 + inst.g.n +
        inst.g.n) := hw.of_le (by omega)
    have hf11 : Fits w (5 + inst.g.n + (inst.g.m + inst.g.m) + inst.g.n + 2 + inst.g.n + inst.g.n +
        inst.g.n) := hw.of_le (by omega)
    wram_exec [h1, h2, h4, hN, hM, hK, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11]
    have e1 : 5 + inst.g.n + (inst.g.m + inst.g.m) = inst.inputEnd := by omega
    have e2 : inst.inputEnd + inst.g.n + 2 = inst.lBase := by omega
    have e3 : inst.lBase + inst.g.n = inst.usedBase := by omega
    have e4 : inst.usedBase + inst.g.n = inst.nextBase := by omega
    have e5 : inst.nextBase + inst.g.n = inst.bMapBase := by omega
    simp only [x5, e1, e2, e3, e4, e5]
  have hsetup : ExecBounded w inst.spaceBound hbSetupCode x0 x5 20 :=
    hp1.seq (hp2.seq (hp3.seq (hp4.seq hp5)))
  have hx5_ctx : DFSCtx inst x5 :=
    ⟨⟨by wram_simp [x5, x4, x3, x2, x1], by wram_simp [x5, x4, x3, x2, x1],
      by wram_simp [x5, x4, x3, x2, x1], by wram_simp [x5, x4, x3, x2],
      by wram_simp [x5], by wram_simp [x5], by wram_simp [x5], by wram_simp [x5],
      by wram_simp [x5], by wram_simp [x5, x4], by wram_simp [x5], by wram_simp [x5]⟩,
     by wram_simp [x5]⟩
  -- Phase 1: compute α(G) and γ(G) via `alphaGammaCoreCode`
  have hfit3n : Fits w (3 * inst.g.n + 2) := hw.of_le (by omega)
  obtain ⟨x6, hcore, hx6r, hx6A, hx6G, hx6k⟩ :=
    alphaGammaCoreCode_execBounded (g := inst.g) (w := w) (L := inst.spaceBound)
      (offBase := 4) (arcBase := 5 + inst.g.n) (visBase := inst.lBase) (qBase := inst.usedBase) x5
      hx5_ctx.1.hZero hx5_ctx.1.hOne hx5_ctx.1.hN (by wram_simp [x5, x4, x3])
      hx5_ctx.1.hOff hx5_ctx.1.hArc hx5_ctx.1.hL hx5_ctx.1.hUsed
      (inst.hasCSRMem_init (r := 32)) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) hw hfit3n
  have hx6_ctx : DFSCtx inst x6 := dfsCtx_of_pres hx5_ctx hx6r
  have hx6_csr : inst.g.HasCSRMem 4 (5 + inst.g.n) x6.mem :=
    ⟨fun i hi ↦ by
       rw [hx6k _ (by omega)]
       exact (inst.hasCSRMem_init (r := 32)).off_eq i hi,
     fun e he ↦ by
       rw [inst.g.arcs_length] at he
       rw [hx6k _ (by omega)]
       exact (inst.hasCSRMem_init (r := 32)).arc_eq e (by rw [inst.g.arcs_length]; exact he)⟩
  -- Early termination check: k < α(G) or k < γ(G)
  by_cases hltA : inst.k < alphaBound inst.g.graph
  · have hcondA : Cond.Holds (.lt rK rAlpha) x6 := by
      simp only [Cond.holds_lt, hx6_ctx.1.hK, hx6A]; exact hltA
    obtain ⟨y, hno, hyOut, hyList⟩ := writeNoCode_execBounded inst x6 hx6_ctx.1.hZero
      hx6_ctx.1.hOne hx6_ctx.1.hOut hw
    have hbw_gt : inst.k < graphBandwidth inst.g.graph :=
      lt_of_lt_of_le hltA (alphaBound_le_graphBandwidth inst.g.graph)
    refine ⟨y, (hsetup.seq (hcore.seq (ExecBounded.branch_pos hcondA hno))).mono (by nlinarith),
      hyOut, fun _ ↦ hyList, fun hle ↦ by omega, ?_⟩
    rw [hyOut, hyList]; exact hw.of_le (by simp; omega)
  · have hnotA : ¬ Cond.Holds (.lt rK rAlpha) x6 := by
      simp only [Cond.holds_lt, hx6_ctx.1.hK, hx6A]; exact hltA
    by_cases hltG : inst.k < gammaBound inst.g.graph
    · have hcondG : Cond.Holds (.lt rK rGamma) x6 := by
        simp only [Cond.holds_lt, hx6_ctx.1.hK, hx6G]; exact hltG
      obtain ⟨y, hno, hyOut, hyList⟩ := writeNoCode_execBounded inst x6 hx6_ctx.1.hZero
        hx6_ctx.1.hOne hx6_ctx.1.hOut hw
      have hbw_gt : inst.k < graphBandwidth inst.g.graph :=
        lt_of_lt_of_le hltG (gammaBound_le_graphBandwidth inst.g.graph)
      refine ⟨y, (hsetup.seq (hcore.seq (ExecBounded.branch_neg hnotA
          (ExecBounded.branch_pos hcondG hno)))).mono (by nlinarith),
        hyOut, fun _ ↦ hyList, fun hle ↦ by omega, ?_⟩
      rw [hyOut, hyList]; exact hw.of_le (by simp; omega)
    · have hnotG : ¬ Cond.Holds (.lt rK rGamma) x6 := by
        simp only [Cond.holds_lt, hx6_ctx.1.hK, hx6G]; exact hltG
      -- Phase 2: zero `used[0..n-1]`, set `nextV[0] := 0`, init DFS regs, run DFS loop
      obtain ⟨u1, hzero, hu1r, hu1mem, hu1k⟩ :=
        fillLoop_execBounded (rBase := rQBase) (rLen := rN) (rVal := rZero)
          (by decide) (by decide) (by decide) x6 hx6_ctx.1.hOne hx6_ctx.1.hUsed
          hx6_ctx.1.hN hx6_ctx.1.hZero
          (by omega) hw
      have hu1_ctx : DFSCtx inst u1 := dfsCtx_of_pres hx6_ctx fun i hi ↦
        hu1r i ⟨by rcases hi with h | h <;> intro heq <;> subst heq <;> simp at h,
                by rcases hi with h | h <;> intro heq <;> subst heq <;> simp at h⟩
      have hst0 := execBounded_store (w := w) (L := inst.spaceBound) hu1_ctx.2 hu1_ctx.1.hZero
        (by omega)
      set u2 := u1.write inst.nextBase 0
      set u3 := ((u2.set rDepth 0).set rAlpha 1).set rGamma 0
      have hu3e : ExecBounded w inst.spaceBound
          (ram[ rDepth ← #0; rAlpha ← #1; rGamma ← #0 ] : Code .standard 32) u2 u3 3 := by
        refine ExecBounded.of_execWithin_regOnly (by decide) (WP.execWithin ?_)
        have hf0 : Fits w 0 := hw.of_le (Nat.zero_le _)
        have hf1 : Fits w 1 := hw.of_le (by omega)
        wram_exec [hf0, hf1]; rfl
      let p0 : Fin 0 ↪ Fin inst.g.n := ⟨Fin.elim0, fun a ↦ a.elim0⟩
      let next0 : Fin 0 → ℕ := Fin.elim0
      have hu3_ps : PrefixState inst 0 p0 next0 u3 :=
        ⟨dfsCtx_of_pres hu1_ctx fun i hi ↦ by
           have hne : i ≠ rGamma ∧ i ≠ rAlpha ∧ i ≠ rDepth := by
             rcases hi with h | h <;> refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
           simp [u3, u2, Data.set_regs, Data.write_regs,
             Function.update_of_ne hne.1, Function.update_of_ne hne.2.1,
             Function.update_of_ne hne.2.2],
         by wram_simp [u3], by wram_simp [u3], by wram_simp [u3],
         ⟨fun i hi ↦ by
            have hne1 : 4 + i ≠ inst.nextBase := by
              omega
            simp only [u3, u2, Data.set_mem, Data.write_mem, Function.update_of_ne hne1]
            rw [hu1k _ (by omega)]
            exact hx6_csr.off_eq i hi,
          fun e he ↦ by
            rw [inst.g.arcs_length] at he
            have hne1 : 5 + inst.g.n + e ≠ inst.nextBase := by
              omega
            simp only [u3, u2, Data.set_mem, Data.write_mem, Function.update_of_ne hne1]
            rw [hu1k _ (by omega)]
            exact hx6_csr.arc_eq e (by rw [inst.g.arcs_length]; exact he)⟩,
         fun i ↦ i.elim0,
         fun v ↦ by
           have hne : inst.usedBase + v.val ≠ inst.nextBase := by
             have := v.isLt; omega
           have hnot0 : v ∉ Set.range p0 := by rintro ⟨i, _⟩; exact i.elim0
           simp only [u3, u2, Data.set_mem, Data.write_mem, Function.update_of_ne hne, hnot0,
             ↓reduceIte]
           exact hu1mem v.val v.isLt,
         fun i ↦ i.elim0⟩
      let FailPost : Data 32 → Prop := fun z ↦ DFSCtx inst z ∧ z.regs rGamma = 0
      obtain ⟨u4, hdfs, hu4_post⟩ :=
        dfsSubtree_execBounded inst hw (inst.g.n - inst.k - 1) 0 (Nat.zero_add _) p0 next0 u3
          FailPost 2 hu3_ps (fun _ ↦ by simp [u3, u2, Data.set_mem, Data.write_mem])
          (fun z_ret ⟨hzc, hzA, hzG⟩ ↦
            ⟨z_ret, ExecBounded.loop_exit (by simp only [Cond.holds_eq, hzA, hzc.1.hOne]; omega),
             hzc, hzG⟩)
      have hfe_iff_bw : HasFeasibleExt inst (Nat.zero_le _) p0 ↔
          graphBandwidth inst.g.graph ≤ inst.k := by
        rw [graphBandwidth_le_iff_exists_layout]
        constructor
        · rintro ⟨L, _, hHall⟩
          classical
          have hHall' : ∀ j : Fin (Fintype.card (Fin inst.g.n) - inst.k - 1),
              Fintype.card (Fin inst.g.n) - inst.k - j.val - 1 ≤
                (candidateSet inst.g.graph inst.k L j).card := by simpa using hHall
          let arr := countingSortArr inst.g inst.k L
          have harr := isBlockedArr_countingSortArr inst.g inst.hk_hi L
          exact ⟨layoutOfLeftAndBlockedArr
              (by rw [Fintype.card_fin]; have := inst.hk_hi; omega) L harr,
            layoutOfLeftAndBlockedArr_bandwidth_le
              (by simpa only [Fintype.card_fin] using inst.hk_lo)
              (by rw [Fintype.card_fin]; have := inst.hk_hi; omega) L harr hHall'⟩
        · rintro ⟨π, hπ⟩
          let L : LeftPartialLayout (Fin inst.g.n) inst.k :=
            ⟨fun i ↦ π.symm ⟨i.val, by have := i.isLt; simp only [Fintype.card_fin] at this; omega⟩,
             fun i₁ i₂ heq ↦ Fin.ext (by
               have := congrArg Fin.val (π.symm.injective heq); simpa using this)⟩
          let R : RightPartialLayout (Fin inst.g.n) inst.k :=
            ⟨fun p ↦ π.symm p.1, fun _ _ heq ↦ Subtype.ext (π.symm.injective heq)⟩
          have hind : Induces π L R := induces_iff.mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
          have hfeas : IsFeasiblePair inst.g.graph inst.k L R :=
            isFeasiblePair_iff_exists_layout.mpr ⟨π, hind, hπ⟩
          have hHall := (exists_feasible_rightPartialLayout_iff_hall
            (by simpa only [Fintype.card_fin] using inst.hk_lo) L).mp ⟨R, hfeas⟩
          exact ⟨L, fun i ↦ i.elim0, fun j ↦ by simpa only [Fintype.card_fin] using hHall j⟩
      have hsub_le : subtreeBudget inst.g.n (inst.g.n - inst.k - 1) ≤
          150 * inst.g.n ^ (inst.g.n - inst.k + 1) := by
        have h := subtreeBudget_le inst.g.n hn2 (inst.g.n - inst.k - 1)
        have heq : inst.g.n - inst.k - 1 + 2 = inst.g.n - inst.k + 1 := by
          have := inst.hk_hi; omega
        rw [heq] at h; omega
      by_cases hbw : graphBandwidth inst.g.graph ≤ inst.k
      · rcases hu4_post.1 (hfe_iff_bw.mpr hbw) with ⟨hu4_ctx, hu4G, π, hπbw, hπout⟩
        have hnot0 : ¬ Cond.Holds (.eq rGamma rZero) u4 := by
          simp only [Cond.holds_eq, hu4G, hu4_ctx.1.hZero]; omega
        have hcp := execBounded_copy (w := w) (L := inst.spaceBound) (d := rTmp) (s := rZero)
          (x := u4) hu4_ctx.1.hZero
        set y := u4.set rTmp 0
        have hphase2 : ExecBounded w inst.spaceBound dfsPhaseCode x6 y
            (5 * inst.g.n + subtreeBudget inst.g.n (inst.g.n - inst.k - 1) + 20) :=
          (hzero.seq (hst0.seq (hu3e.seq (hdfs.seq (ExecBounded.branch_neg hnot0 hcp))))).mono
            (by omega)
        have hyOut : y.regs rOutBase = inst.inputEnd := by wram_simp [y, hu4_ctx.1.hOut]
        refine ⟨y, (hsetup.seq (hcore.seq (ExecBounded.branch_neg hnotA
            (ExecBounded.branch_neg hnotG hphase2)))).mono (by nlinarith),
          hyOut, fun hlt ↦ by omega, fun _ ↦ ⟨π, hπbw, hπout⟩, ?_⟩
        rw [hyOut, show outputList y.mem inst.inputEnd =
            1 :: (List.finRange inst.g.n).map (fun v ↦ (π v).val) from hπout]
        exact hw.of_le (by
          simp only [List.length_cons, List.length_map, List.length_finRange]
          omega)
      · rcases hu4_post.2 (fun h ↦ hbw (hfe_iff_bw.mp h)) with ⟨hu4_ctx, hu4G⟩
        have hcond0 : Cond.Holds (.eq rGamma rZero) u4 := by
          simp only [Cond.holds_eq, hu4G, hu4_ctx.1.hZero]
        obtain ⟨y, hno, hyOut, hyList⟩ := writeNoCode_execBounded inst u4 hu4_ctx.1.hZero
          hu4_ctx.1.hOne hu4_ctx.1.hOut hw
        have hphase2 : ExecBounded w inst.spaceBound dfsPhaseCode x6 y
            (5 * inst.g.n + subtreeBudget inst.g.n (inst.g.n - inst.k - 1) + 20) :=
          (hzero.seq (hst0.seq (hu3e.seq (hdfs.seq (ExecBounded.branch_pos hcond0 hno))))).mono
            (by omega)
        refine ⟨y, (hsetup.seq (hcore.seq (ExecBounded.branch_neg hnotA
            (ExecBounded.branch_neg hnotG hphase2)))).mono (by nlinarith),
          hyOut, fun _ ↦ hyList, fun hle ↦ absurd hle hbw, ?_⟩
        rw [hyOut, hyList]
        exact hw.of_le (by simp only [List.length_singleton]; omega)

/-- **Algorithm 1 `ExecutesList` certification (`algorithm:1`, Subsection 4.1,
`main.tex:397-483`)**: On every `HBInstance` `inst` and admissible word width `w`,
`highBandwidthProgram` halts within `400 * n ^ (n - k + 1) + 1 = O(n ^ (n - k + 1))`
standard-basis instructions and returns `[0]` iff `k < β(G)` and `[1, π(0), ..., π(n - 1)]`
for a verified bandwidth-`k` layout `π` iff `β(G) ≤ k`. -/
theorem highBandwidthProgram_executesList {w : ℕ} (inst : HBInstance) (hw : inst.FitsWidth w) :
    ∃ (out : List ℕ) (t : ℕ),
      ExecutesList w highBandwidthProgram (.init inst.encode) out t ∧
      t ≤ 400 * inst.g.n ^ (inst.g.n - inst.k + 1) + 1 ∧
      (inst.k < graphBandwidth inst.g.graph → out = [0]) ∧
      (graphBandwidth inst.g.graph ≤ inst.k →
        ∃ π : Layout (Fin inst.g.n), layoutBandwidth inst.g.graph π ≤ inst.k ∧
          out = 1 :: (List.finRange inst.g.n).map (fun v ↦ (π v).val)) := by
  obtain ⟨y, hbd, hyOut, hneg, hpos, hfit⟩ := highBandwidthCode_execBounded inst hw
  obtain ⟨t, ht, hex⟩ := hbd.toExecWithin
  refine ⟨outputList y.mem (y.regs rOutBase), t + 1, hex.executesList rOutBase hfit,
    Nat.add_le_add_right ht 1, fun hlt ↦ by rw [hyOut]; exact hneg hlt,
    fun hle ↦ by rw [hyOut]; exact hpos hle⟩

/-- `highBandwidthProgram` is deterministic (uses no `rand` instructions). -/
theorem highBandwidthProgram_isRandFree : highBandwidthProgram.IsRandFree := by
  rw [highBandwidthProgram, Code.isRandFree_program]
  have hsetup : hbSetupCode.IsRandFree := by decide
  have hno : writeNoCode.IsRandFree := by decide
  have hint : dfsInternalCode.IsRandFree := by decide
  have hleaf : dfsLeafCode.IsRandFree := by
    have hbr : (Code.branch (Cond.eq rV rOne)
        (ram[ rGamma ← rOne; rAlpha ← rZero ])
        (.seq (ram[ rGamma ← rZero; rAlpha ← rOne; rDepth ← rD - rOne; rAddr ← rVisBase + rDepth ])
          (.seq (ram[ rU ← *rAddr ])
            (.seq (ram[ rAddr ← rQBase + rU ]) (ram[ *rAddr ← rZero ]))))).IsRandFree := by decide
    exact ⟨checkAndBuildCode_isRandFree, hbr⟩
  have hphase : dfsPhaseCode.IsRandFree := by
    have hpre : (ram[
        rStamp ← #0;
        while rStamp < rN do [
          rAddr ← rQBase + rStamp; *rAddr ← rZero; rStamp ← rStamp + rOne
        ]
      ] : Code .standard 32).IsRandFree := by decide
    have hmid1 : (ram[ *rAuxA ← rZero ] : Code .standard 32).IsRandFree := by decide
    have hmid2 : (ram[ rDepth ← #0; rAlpha ← #1; rGamma ← #0 ] : Code .standard 32).IsRandFree := by
      decide
    have hpost : (ram[ rTmp ← rZero ] : Code .standard 32).IsRandFree := by decide
    exact ⟨hpre, hmid1, hmid2, ⟨hleaf, hint⟩, hno, hpost⟩
  exact ⟨hsetup, alphaGammaCoreCode_isRandFree, hno, hno, hphase⟩

/-- `highBandwidthProgram` does not read the machine word size `w`. -/
theorem highBandwidthProgram_not_readsWidth : ¬ highBandwidthProgram.ReadsWidth := by
  refine Code.not_readsWidth_program ?_ rOutBase
  have hsetup : ¬ hbSetupCode.ReadsWidth := by decide
  have hno : ¬ writeNoCode.ReadsWidth := by decide
  have hint : ¬ dfsInternalCode.ReadsWidth := by decide
  have hleaf : ¬ dfsLeafCode.ReadsWidth := by
    have hbr : ¬ (Code.branch (Cond.eq rV rOne)
        (ram[ rGamma ← rOne; rAlpha ← rZero ])
        (.seq (ram[ rGamma ← rZero; rAlpha ← rOne; rDepth ← rD - rOne; rAddr ← rVisBase + rDepth ])
          (.seq (ram[ rU ← *rAddr ])
            (.seq (ram[ rAddr ← rQBase + rU ]) (ram[ *rAddr ← rZero ]))))).ReadsWidth := by decide
    rintro (h | h)
    · exact checkAndBuildCode_not_readsWidth h
    · exact hbr h
  have hphase : ¬ dfsPhaseCode.ReadsWidth := by
    have hpre : ¬ (ram[
        rStamp ← #0;
        while rStamp < rN do [
          rAddr ← rQBase + rStamp; *rAddr ← rZero; rStamp ← rStamp + rOne
        ]
      ] : Code .standard 32).ReadsWidth := by decide
    have hmid1 : ¬ (ram[ *rAuxA ← rZero ] : Code .standard 32).ReadsWidth := by decide
    have hmid2 : ¬ (ram[ rDepth ← #0; rAlpha ← #1; rGamma ← #0 ] :
        Code .standard 32).ReadsWidth := by decide
    have hpost : ¬ (ram[ rTmp ← rZero ] : Code .standard 32).ReadsWidth := by decide
    rintro (h | h | h | (h | h) | (h | h))
    · exact hpre h
    · exact hmid1 h
    · exact hmid2 h
    · exact hleaf h
    · exact hint h
    · exact hno h
    · exact hpost h
  rintro (h | h | h | (h | h))
  · exact hsetup h
  · exact alphaGammaCoreCode_not_readsWidth h
  · exact hno h
  · exact hno h
  · exact hphase h

/-! ### Concrete Non-Degenerate Word-RAM Witnesses -/

/-- CSR representation of the complete graph `K_5` (`n = 5`, `m = 10`, `β(K_5) = 4`). -/
@[expose] def completeGraphFiveCSR : CSRGraph where
  n := 5
  m := 10
  graph := (⊤ : SimpleGraph (Fin 5))
  adj
    | ⟨0, _⟩ => [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]
    | ⟨1, _⟩ => [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]
    | ⟨2, _⟩ => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]
    | ⟨3, _⟩ => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩]
    | ⟨4, _⟩ => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  adj_nodup := by decide
  mem_adj_iff := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  sum_adj_length := by decide

/-- Affirmative Word-RAM witness on `P_5` (`n = 5, m = 4, k = 2`, `β(P_5) = 1 ≤ 2`, `w = 6`):
`spaceBound = 56 < 2^6`, auxiliary space is `7 * 5 + 3 = 38` words, and `highBandwidthProgram`
halts with a verified layout `π` of bandwidth `≤ 2`. -/
theorem witness_hb_pathGraph_five :
    let inst : HBInstance := ⟨pathGraphFiveCSR, 2, by decide, by decide⟩
    inst.FitsWidth 6 ∧ inst.spaceBound = inst.inputEnd + 38 ∧
    ∃ (out : List ℕ) (t : ℕ) (π : Layout (Fin 5)),
      ExecutesList 6 highBandwidthProgram (.init inst.encode) out t ∧
      t ≤ 400 * 5 ^ 4 + 1 ∧
      layoutBandwidth (SimpleGraph.pathGraph 5) π ≤ 2 ∧
      out = 1 :: (List.finRange 5).map (fun v ↦ (π v).val) := by
  let inst : HBInstance := ⟨pathGraphFiveCSR, 2, by decide, by decide⟩
  have hw : inst.FitsWidth 6 := by change inst.spaceBound < 2 ^ 6; decide
  have hbw : graphBandwidth inst.g.graph ≤ 2 := witness_pathGraph_five_affirmative.2.2.1
  obtain ⟨out, t, hex, ht, _, hpos⟩ := highBandwidthProgram_executesList inst hw
  obtain ⟨π, hπbw, hπout⟩ := hpos hbw
  exact ⟨hw, by decide, out, t, π, hex, ht, hπbw, hπout⟩

/-- Negative Word-RAM witness on `K_5` (`n = 5, m = 10, k = 3`, `β(K_5) = 4 > 3`, `w = 7`):
`spaceBound = 68 < 2^7`, auxiliary space is `7 * 5 + 3 = 38` words, and `highBandwidthProgram`
halts outputting `[0]`. -/
theorem witness_hb_completeGraph_five :
    let inst : HBInstance := ⟨completeGraphFiveCSR, 3, by decide, by decide⟩
    inst.FitsWidth 7 ∧ inst.spaceBound = inst.inputEnd + 38 ∧
    ∃ t, ExecutesList 7 highBandwidthProgram (.init inst.encode) [0] t ∧
      t ≤ 400 * 5 ^ 3 + 1 := by
  let inst : HBInstance := ⟨completeGraphFiveCSR, 3, by decide, by decide⟩
  have hw : inst.FitsWidth 7 := by change inst.spaceBound < 2 ^ 7; decide
  have hbw : 3 < graphBandwidth inst.g.graph := witness_completeGraph_five_negative.2.2.1
  obtain ⟨out, t, hex, ht, hneg, _⟩ := highBandwidthProgram_executesList inst hw
  rw [hneg hbw] at hex
  exact ⟨hw, by decide, t, hex, ht⟩

end Papers.arxiv_2602_01755
