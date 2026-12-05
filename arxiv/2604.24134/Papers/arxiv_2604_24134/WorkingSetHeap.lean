module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, John Iacono, Eva
   Rotenberg, Daniel Rutschmann, "Near-Optimal Working-Set Heaps and Dijkstra on Pointer
   Machines", arXiv:2604.24134, https://arxiv.org/abs/2604.24134. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24134.WorkingSetDecreaseKey
public import Papers.arxiv_2604_24134.WorkingSetOps

/-!
# Working-Set Heap on Pointer Machines (Theorems 3 and 10)

Assembles the verified comparison-only pointer-machine implementations of all five heap operations
(`wsMakeHeapCode`, `wsPushCode`, `wsPeekCode`, `wsPopCode`, `wsDecreaseKeyCode`) into a
`Cslib.DataStructure.StateTransitionImpl` of `heapSpec α` equipped with a `ZeroPotentialAmortized`
certificate, establishing both main working-set heap theorems of arXiv:2604.24134:

* **Theorem 3 (`theo:main`, `main.tex:250-260`)**: `MakeHeap` in worst-case `O(1)`, `DecreaseKey`
  in amortized `O(α(n))`, `Push` in amortized `O(1)`, `Peek` in worst-case `O(1)`, `Pop` in
  worst-case `O(1 + log Γ(x_j))`, with all worst-case operations building zero amortized potential.
* **Theorem 10 (`main_final`, `main.tex:543-553`)**: refined age-aware bound with `DecreaseKey` in
  amortized `O(α(Γ(x_j)))` (proved via the unified `O(α(min (Γ(x_j)) n))` bound).

## Main definitions

* `Papers.arxiv_2604_24134.PMHeapState`: concrete pointer-machine runtime state `(pm, wsHdr,
  handles)` with zero ghost fields.
* `Papers.arxiv_2604_24134.wsExec`: concrete pointer-machine `Execution (heapSpec α)
  (PMHeapState α) ℕ` backed directly by halting `Cslib.PointerMachine.Executes` runs.
* `Papers.arxiv_2604_24134.wsRep`, `Papers.arxiv_2604_24134.wsPotential`: representation
  relation and non-negative potential function `AbstractHeap α → PMHeapState α → ℕ`.
* `Papers.arxiv_2604_24134.wsImpl`: `StateTransitionImpl (heapSpec α) wsExec`.

## Main results

* `Papers.arxiv_2604_24134.workingSet_zeroPotential_unified`: unified `ZeroPotentialAmortized`
  certificate with `DecreaseKey` amortized bound `86 * α(min (Γ(x_j)) n) + 1001`.
* `Papers.arxiv_2604_24134.theorem_main`: **Theorem 3 (`theo:main`, `main.tex:250-260`)**.
* `Papers.arxiv_2604_24134.theorem_main_age_aware`: **Theorem 10 (`main_final`,
  `main.tex:543-553`)**.
* `Papers.arxiv_2604_24134.workingSetHeap_nondegenerate_witness`: multi-operation non-degenerate
  witness on `ℕ` exercising `MakeHeap`, `Push`, `Peek`, `DecreaseKey`, and `Pop`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine Cslib.DataStructure WorkingSetPM

section PMDeterminism

private theorem runs_uncons {M : Model} {L : Layout} {code : List (Instr M L)}
    {x y : State M L} {n : ℕ} (h : Runs code x y (n + 1)) :
    ∃ z, step code x = some z ∧ Runs code z y n := by
  induction n generalizing y with
  | zero =>
    cases h with
    | tail _ _ _ h0 hs =>
      cases h0
      exact ⟨y, hs, .refl _⟩
  | succ k ih =>
    cases h with
    | tail _ _ _ h1 hs =>
      obtain ⟨z, hxz, hzy⟩ := ih h1
      exact ⟨z, hxz, .tail z _ y k hzy hs⟩

/-- Pointer-machine halting execution `Cslib.PointerMachine.Executes` is deterministic in both
final state and instruction count. -/
theorem executes_deterministic {M : Model} {L : Layout} {code : List (Instr M L)}
    {x y₁ y₂ : State M L} {t₁ t₂ : ℕ}
    (h₁ : Cslib.PointerMachine.Executes code x y₁ t₁)
    (h₂ : Cslib.PointerMachine.Executes code x y₂ t₂) :
    y₁ = y₂ ∧ t₁ = t₂ := by
  obtain ⟨n₁, hr₁, hh₁, rfl⟩ := h₁
  obtain ⟨n₂, hr₂, hh₂, rfl⟩ := h₂
  have hstep_halt : ∀ z, code[z.pc]? = some .halt → step code z = none := fun z hz => by
    simp [step, hz]
  have haux : ∀ n₁ n₂ (x : State M L),
      Runs code x y₁ n₁ → Runs code x y₂ n₂ → y₁ = y₂ ∧ n₁ = n₂ := by
    intro n₁
    induction n₁ with
    | zero =>
      intro n₂ x h1 h2
      cases h1
      cases n₂ with
      | zero => cases h2; exact ⟨rfl, rfl⟩
      | succ k₂ =>
        obtain ⟨_, hst, _⟩ := runs_uncons h2
        rw [hstep_halt y₁ hh₁] at hst; cases hst
    | succ k₁ ih =>
      intro n₂ x h1 h2
      obtain ⟨z₁, hst1, hrest1⟩ := runs_uncons h1
      cases n₂ with
      | zero =>
        cases h2
        rw [hstep_halt y₂ hh₂] at hst1; cases hst1
      | succ k₂ =>
        obtain ⟨z₂, hst2, hrest2⟩ := runs_uncons h2
        have hmid : z₁ = z₂ := Option.some.inj (hst1.symm.trans hst2)
        subst hmid
        obtain ⟨hy, hn⟩ := ih k₂ z₁ hrest1 hrest2
        exact ⟨hy, congrArg Nat.succ hn⟩
  obtain ⟨hy, hn⟩ := haux n₁ n₂ x hr₁ hr₂
  exact ⟨hy, congrArg (· + 1) hn⟩

/-- Determinism specialized to compiled `Code` blocks: avoids unfolding `c.program` or `c.size`. -/
private theorem executes_code_det {M : Model} {L : Layout} {c : Code M L}
    {x y₁ y₂ : State M L} {t₁ t₂ : ℕ}
    (h₁ : Cslib.PointerMachine.Executes c.program x { y₁ with pc := c.size } t₁)
    (h₂ : Cslib.PointerMachine.Executes c.program x { y₂ with pc := c.size } t₂) :
    y₁.ptr = y₂.ptr ∧ y₁.data = y₂.data ∧ y₁.heap = y₂.heap ∧ t₁ = t₂ := by
  obtain ⟨hy, ht⟩ := executes_deterministic h₁ h₂
  exact ⟨by simpa using congrArg State.ptr hy, by simpa using congrArg State.data hy,
    by simpa using congrArg State.heap hy, ht⟩

/-- From `WP c x0 Q` and `x0.pc = 0`, extract a halting `Executes c.program x0` with exact
instruction count `time = n + 1`. -/
private theorem wp_to_executes {M : Model} {L : Layout} {c : Code M L} {x0 : State M L}
    {Q : State M L → ℕ → Prop} (hwp : WP c x0 Q) (hpc : x0.pc = 0) :
    ∃ (y : State M L) (n : ℕ),
      Cslib.PointerMachine.Executes c.program x0 { y with pc := c.size } (n + 1) ∧ Q y n := by
  obtain ⟨y, n, hrun, hq⟩ := hwp
  exact ⟨y, n, Cslib.PointerMachine.Exec.executes hrun hpc, hq⟩

end PMDeterminism

section WorkingSetHeapImpl

/-- Concrete pointer-machine runtime state of a working-set heap: machine registers/heap `pm`,
root header address `wsHdr`, and handle-to-node address table `handles`. Contains no ghost
representation or potential fields. -/
@[ext] structure PMHeapState (α : Type) [LinearOrder α] where
  /-- Concrete pointer-machine state (`pc`, pointer/data registers, heap memory). -/
  pm : State (cmpModel α) pmLayout
  /-- Heap address of the working-set heap header `wsHdr`. -/
  wsHdr : ℕ
  /-- Table mapping each issued handle `j : ℕ` to its allocated data-node pointer `some a`. -/
  handles : List Pointer

variable {α : Type} [LinearOrder α]

/-- Blank initial pointer-machine state (before `MakeHeap`). -/
@[expose] def PMHeapState.init : PMHeapState α :=
  ⟨⟨0, fun _ => none, fun _ => ⊤, []⟩, 0, []⟩

/-- Concrete pointer-machine execution relation `Execution (heapSpec α) (PMHeapState α) ℕ`: each
heap operation executes its corresponding compiled pointer-machine program (`wsMakeHeapCode`,
`wsPushCode`, `wsPeekCode`, `wsPopCode`, `wsDecreaseKeyCode`) to halting and records the exact
instruction count `time : ℕ`. -/
@[expose] def wsExec (c : PMHeapState α) (o : HeapOp α) (res : o.Result)
    (c' : PMHeapState α) (time : ℕ) : Prop :=
  match o, res with
  | .makeHeap, () =>
    ∃ y : State (cmpModel α) pmLayout,
      Cslib.PointerMachine.Executes (wsMakeHeapCode (α := α)).program { c.pm with pc := 0 }
        { y with pc := (wsMakeHeapCode (α := α)).size } time ∧
      y.ptr rWsNull = none ∧
      y.ptr rWsHdr = some c'.wsHdr ∧
      c'.pm = { y with pc := 0 } ∧
      c'.handles = []
  | .push v, h =>
    ∃ (y : State (cmpModel α) pmLayout) (a : ℕ),
      Cslib.PointerMachine.Executes (wsPushCode (α := α)).program
        ({ c.pm with pc := 0 }.setData dWsVal (v : WithTop α))
        { y with pc := (wsPushCode (α := α)).size } time ∧
      y.ptr rWsOut = some a ∧
      c'.pm = { y with pc := 0 } ∧
      c'.wsHdr = c.wsHdr ∧
      c'.handles = c.handles ++ [some a] ∧
      h = c.handles.length
  | .peek, resVal =>
    ∃ y : State (cmpModel α) pmLayout,
      Cslib.PointerMachine.Executes (wsPeekCode (α := α)).program { c.pm with pc := 0 }
        { y with pc := (wsPeekCode (α := α)).size } time ∧
      resVal = y.data dWsVal ∧
      c'.pm = { y with pc := 0 } ∧
      c'.wsHdr = c.wsHdr ∧
      c'.handles = c.handles
  | .pop, resOpt =>
    ∃ y : State (cmpModel α) pmLayout,
      Cslib.PointerMachine.Executes (wsPopCode (α := α)).program { c.pm with pc := 0 }
        { y with pc := (wsPopCode (α := α)).size } time ∧
      c'.pm = { y with pc := 0 } ∧
      c'.wsHdr = c.wsHdr ∧
      c'.handles = c.handles ∧
      match y.ptr rWsOut with
      | none => resOpt = none
      | some m => ∃ (j : ℕ) (v : α),
          c.handles[j]? = some (some m) ∧
          y.data dWsVal = (v : WithTop α) ∧
          resOpt = some (j, v)
  | .decreaseKey j v, () =>
    ∃ (a : ℕ) (y : State (cmpModel α) pmLayout),
      c.handles[j]? = some (some a) ∧
      Cslib.PointerMachine.Executes (wsDecreaseKeyCode (α := α)).program
        (({ c.pm with pc := 0 }.setPtr rWsX (some a)).setData dWsVal (v : WithTop α))
        { y with pc := (wsDecreaseKeyCode (α := α)).size } time ∧
      c'.pm = { y with pc := 0 } ∧
      c'.wsHdr = c.wsHdr ∧
      c'.handles = c.handles

/-- Representation invariant linking an abstract heap `H : AbstractHeap α` to a concrete
pointer-machine runtime state `c : PMHeapState α`. -/
def wsRep (H : AbstractHeap α) (c : PMHeapState α) : Prop :=
  c.pm.pc = 0 ∧
  c.pm.ptr rWsNull = none ∧
  c.pm.ptr rWsHdr = some c.wsHdr ∧
  (∀ (j a : ℕ), c.handles[j]? = some (some a) → a < c.pm.heap.length) ∧
  (∀ (j₁ j₂ a : ℕ), c.handles[j₁]? = some (some a) → c.handles[j₂]? = some (some a) → j₁ = j₂) ∧
  ∃ M : WSModel α,
    M.wsHdr = c.wsHdr ∧
    (M.chron = [] → M.buckets.length = 1) ∧
    WSRep H M c.handles c.pm.heap

/-- Set of valid model potentials representing `(H, c)`. -/
private def wsPotSet (H : AbstractHeap α) (c : PMHeapState α) : Set ℕ :=
  { p : ℕ | ∃ M : WSModel α,
      M.wsHdr = c.wsHdr ∧
      (M.chron = [] → M.buckets.length = 1) ∧
      WSRep H M c.handles c.pm.heap ∧
      M.potential = p }

/-- Non-negative amortized potential `Φ(H, c) : ℕ` defined as the least `M.potential` over all
valid internal `WSModel` witnesses for `(H, c)` (zero ghost state in `PMHeapState`). -/
noncomputable def wsPotential (H : AbstractHeap α) (c : PMHeapState α) : ℕ := by
  classical
  exact if h : ∃ p : ℕ, p ∈ wsPotSet H c then Nat.find h else 0

private theorem wsPotential_le {H : AbstractHeap α} {c : PMHeapState α} {M : WSModel α}
    (hhdr : M.wsHdr = c.wsHdr) (hempty : M.chron = [] → M.buckets.length = 1)
    (hrep : WSRep H M c.handles c.pm.heap) :
    wsPotential H c ≤ M.potential := by
  classical
  have hmem : M.potential ∈ wsPotSet H c := ⟨M, hhdr, hempty, hrep, rfl⟩
  have hex : ∃ p : ℕ, p ∈ wsPotSet H c := ⟨M.potential, hmem⟩
  unfold wsPotential
  split_ifs
  exact Nat.find_min' hex hmem

private theorem exists_optimal_model {H : AbstractHeap α} {c : PMHeapState α}
    (hr : wsRep H c) :
    ∃ M : WSModel α,
      M.wsHdr = c.wsHdr ∧
      (M.chron = [] → M.buckets.length = 1) ∧
      WSRep H M c.handles c.pm.heap ∧
      M.potential = wsPotential H c := by
  classical
  obtain ⟨_, _, _, _, _, M0, hhdr0, hempty0, hrep0⟩ := hr
  have hex : ∃ p : ℕ, p ∈ wsPotSet H c := ⟨M0.potential, M0, hhdr0, hempty0, hrep0, rfl⟩
  have hspec := Nat.find_spec hex
  obtain ⟨M, hhdr, hempty, hrep, hpot⟩ := hspec
  refine ⟨M, hhdr, hempty, hrep, ?_⟩
  unfold wsPotential
  split_ifs
  exact hpot

/-- Unified per-operation charge function achieving `O(α(min (Γ(x_j)) n))` on `DecreaseKey`,
`O(1)` on `MakeHeap`/`Push`/`Peek`, and `O(1 + log Γ(x_j))` on `Pop`. -/
@[expose] def wsChargeUnified (H : AbstractHeap α) :
    (o : HeapOp α) → o.Result → ℕ
  | .makeHeap, _ => 36
  | .push _, _ => cWsReb + 477031
  | .peek, _ => 6
  | .pop, none => 16
  | .pop, some (j, _) => 3880 * Nat.log 2 (H.age j) + 4251
  | .decreaseKey j _, _ => 86 * Nat.inverseAckermann (min (H.age j) H.size) + 1001

omit [LinearOrder α] in
/-- Unified charge of `MakeHeap`. -/
@[simp] theorem wsChargeUnified_makeHeap (H : AbstractHeap α) :
    wsChargeUnified H .makeHeap () = 36 := rfl

omit [LinearOrder α] in
/-- Unified charge of `Push`. -/
@[simp] theorem wsChargeUnified_push (H : AbstractHeap α) (v : α) (h : ℕ) :
    wsChargeUnified H (.push v) h = cWsReb + 477031 := rfl

omit [LinearOrder α] in
/-- Unified charge of `Peek`. -/
@[simp] theorem wsChargeUnified_peek (H : AbstractHeap α) (v : WithTop α) :
    wsChargeUnified H .peek v = 6 := rfl

omit [LinearOrder α] in
/-- Unified charge of empty `Pop`. -/
@[simp] theorem wsChargeUnified_pop_none (H : AbstractHeap α) :
    wsChargeUnified H .pop none = 16 := rfl

omit [LinearOrder α] in
/-- Unified charge of non-empty `Pop`. -/
@[simp] theorem wsChargeUnified_pop_some (H : AbstractHeap α) (j : ℕ) (v : α) :
    wsChargeUnified H .pop (some (j, v)) = 3880 * Nat.log 2 (H.age j) + 4251 := rfl

omit [LinearOrder α] in
/-- Unified charge of `DecreaseKey`. -/
@[simp] theorem wsChargeUnified_decreaseKey (H : AbstractHeap α) (j : ℕ) (v : α) :
    wsChargeUnified H (.decreaseKey j v) () =
      86 * Nat.inverseAckermann (min (H.age j) H.size) + 1001 := rfl

/-- Theorem 3 (`theo:main`, `main.tex:250-260`) charge function with `DecreaseKey` in
`O(α(n))`. -/
@[expose] def wsChargeMain (H : AbstractHeap α) :
    (o : HeapOp α) → o.Result → ℕ
  | .makeHeap, _ => 36
  | .push _, _ => cWsReb + 477031
  | .peek, _ => 6
  | .pop, none => 16
  | .pop, some (j, _) => 3880 * Nat.log 2 (H.age j) + 4251
  | .decreaseKey _ _, _ => 86 * Nat.inverseAckermann H.size + 1001

/-- Theorem 10 (`main_final`, `main.tex:543-553`) age-aware charge function with `DecreaseKey` in
`O(α(Γ(x_j)))`. -/
@[expose] def wsChargeAgeAware (H : AbstractHeap α) :
    (o : HeapOp α) → o.Result → ℕ
  | .makeHeap, _ => 36
  | .push _, _ => cWsReb + 477031
  | .peek, _ => 6
  | .pop, none => 16
  | .pop, some (j, _) => 3880 * Nat.log 2 (H.age j) + 4251
  | .decreaseKey j _, _ => 86 * Nat.inverseAckermann (H.age j) + 1001

/-- `MakeHeap` succeeds from any concrete pointer-machine state (in particular `PMHeapState.init`),
producing a valid representation of `AbstractHeap.empty` with zero potential in `36` steps. -/
theorem wsExec_makeHeap_exists (c0 : PMHeapState α) :
    ∃ (c1 : PMHeapState α) (time : ℕ),
      wsExec c0 .makeHeap () c1 time ∧
      time = 36 ∧
      wsRep AbstractHeap.empty c1 ∧
      wsPotential AbstractHeap.empty c1 = 0 := by
  obtain ⟨y, n, hexec, M0, hn, hchron0, hblen0, hpot0, hnull', hhdr', hrep'⟩ :=
    wp_to_executes (wp_wsMakeHeapCode (α := α) { c0.pm with pc := 0 }) rfl
  let c1 : PMHeapState α := ⟨{ y with pc := 0 }, M0.wsHdr, []⟩
  have hrep1 : wsRep AbstractHeap.empty c1 :=
    ⟨rfl, hnull', hhdr', fun _ _ h => by simp [c1] at h, fun _ _ _ h => by simp [c1] at h,
      M0, rfl, fun _ => hblen0, hrep'⟩
  have hpot1 : wsPotential AbstractHeap.empty c1 = 0 :=
    Nat.eq_zero_of_le_zero ((wsPotential_le rfl (fun _ => hblen0) hrep').trans (by omega))
  exact ⟨c1, n + 1, ⟨y, hexec, hnull', hhdr', rfl, rfl⟩, by omega, hrep1, hpot1⟩

/-- Every valid heap operation on a represented `PMHeapState` admits a halting pointer-machine
execution under `wsExec`. -/
private theorem wsExec_total {H : AbstractHeap α} {c : PMHeapState α} (o : HeapOp α)
    (hr : wsRep H c) (hv : (heapSpec α).valid H o) :
    ∃ (res : o.Result) (c' : PMHeapState α) (time : ℕ), wsExec c o res c' time := by
  obtain ⟨hpc, hnull, hhdr, _, _, M, hMhdr, hempty, hrep⟩ := hr
  cases o with
  | makeHeap =>
    obtain ⟨c1, time, hex, _, _, _⟩ := wsExec_makeHeap_exists c
    exact ⟨(), c1, time, hex⟩
  | push v =>
    have hwp := wp_wsPushCode (x0 := { c.pm with pc := 0 }.setData dWsVal (v : WithTop α))
      (v := v) hrep hempty hnull (hMhdr.symm ▸ hhdr)
      data_setData_self
    obtain ⟨y, n, hexec, M', _, _, hout, _, _, _, _, _⟩ := wp_to_executes hwp rfl
    set a := c.pm.heap.length
    exact ⟨c.handles.length, ⟨{ y with pc := 0 }, c.wsHdr, c.handles ++ [some a]⟩, n + 1,
      ⟨y, a, hexec, hout, rfl, rfl, rfl, rfl⟩⟩
  | peek =>
    have hwp := wp_wsPeekCode (x0 := { c.pm with pc := 0 }) hrep hnull (hMhdr.symm ▸ hhdr)
    obtain ⟨y, n, hexec, _⟩ := wp_to_executes hwp rfl
    exact ⟨y.data dWsVal, ⟨{ y with pc := 0 }, c.wsHdr, c.handles⟩, n + 1,
      ⟨y, hexec, rfl, rfl, rfl, rfl⟩⟩
  | pop =>
    have hwp := wp_wsPopCode (x0 := { c.pm with pc := 0 }) hrep hnull (hMhdr.symm ▸ hhdr)
    obtain ⟨y, n, hexec, _, _, hmatch⟩ := wp_to_executes hwp rfl
    cases hout : y.ptr rWsOut with
    | none =>
      exact ⟨none, ⟨{ y with pc := 0 }, c.wsHdr, c.handles⟩, n + 1,
        ⟨y, hexec, rfl, rfl, rfl, by rw [hout]⟩⟩
    | some m =>
      rw [hout] at hmatch
      obtain ⟨j, v, _, hjm, _, hval, _, _, _, _, _, _⟩ := hmatch
      exact ⟨some (j, v), ⟨{ y with pc := 0 }, c.wsHdr, c.handles⟩, n + 1,
        ⟨y, hexec, rfl, rfl, rfl, by rw [hout]; exact ⟨j, v, hjm, hval, rfl⟩⟩⟩
  | decreaseKey j v =>
    obtain ⟨oldKey, hkey, hdec⟩ := hv
    have hj : j ∈ H.live := (H.key_isSome_iff j).mp (by simp [hkey])
    obtain ⟨a, hja, _⟩ := hrep.live_handle j hj
    let xIn := ({ c.pm with pc := 0 }.setPtr rWsX (some a)).setData dWsVal (v : WithTop α)
    have hwp := wp_wsDecreaseKeyCode (x0 := xIn) hrep hempty hkey hdec hja
      (by simp only [xIn, State.ptr_setData]; exact (ptr_setPtr_ne (by decide)).trans hnull)
      (by simp only [xIn, State.ptr_setData]
          exact (ptr_setPtr_ne (by decide)).trans (hMhdr.symm ▸ hhdr))
      (by simp only [xIn, State.ptr_setData]; exact ptr_setPtr_self)
      data_setData_self
    obtain ⟨y, n, hexec, _⟩ := wp_to_executes hwp rfl
    exact ⟨(), ⟨{ y with pc := 0 }, c.wsHdr, c.handles⟩, n + 1,
      ⟨a, y, hja, hexec, rfl, rfl, rfl⟩⟩

/-- Combined correctness and unified `ZeroPotentialAmortized` step proof for all five working-set
heap operations. -/
private theorem wsExec_step_unified {H : AbstractHeap α} {c c' : PMHeapState α}
    {o : HeapOp α} {res : o.Result} {time : ℕ}
    (hr : wsRep H c) (hv : (heapSpec α).valid H o) (hex : wsExec c o res c' time) :
    ∃ H', (heapSpec α).step H o H' res ∧ wsRep H' c' ∧
      time + wsPotential H' c' ≤ wsChargeUnified H o res + wsPotential H c ∧
      (o.isWorstCase = true →
        time ≤ wsChargeUnified H o res ∧ wsPotential H' c' ≤ wsPotential H c) := by
  obtain ⟨M, hMhdr, hempty, hrep, hMpot⟩ := exists_optimal_model hr
  obtain ⟨hpc, hnull, hhdr, hlt, hinj, _⟩ := hr
  cases o with
  | makeHeap =>
    cases res
    obtain ⟨y, hexec, _, hy_hdr, hc'pm, hc'h⟩ := hex
    obtain ⟨y0, n0, hexec0, M0, hn0, _, hblen0, hpot0, hnull0, hhdr0, hrep0⟩ :=
      wp_to_executes (wp_wsMakeHeapCode (α := α) { c.pm with pc := 0 }) rfl
    obtain ⟨hy_ptr, _, hy_heap, ht_eq⟩ := executes_code_det hexec hexec0
    have hwsHdr_eq : M0.wsHdr = c'.wsHdr := Option.some.inj (hhdr0.symm.trans (hy_ptr ▸ hy_hdr))
    have hrep' : wsRep AbstractHeap.empty c' := by
      refine ⟨by rw [hc'pm], by rw [hc'pm]; exact hy_ptr.symm ▸ hnull0,
        by rw [hc'pm]; exact hy_hdr,
        fun _ _ h => by simp [hc'h] at h, fun _ _ _ h => by simp [hc'h] at h,
        M0, hwsHdr_eq, fun _ => hblen0, ?_⟩
      rw [hc'pm, hc'h]; dsimp only; rw [hy_heap]; exact hrep0
    have hpot' : wsPotential AbstractHeap.empty c' ≤ 0 := by
      rw [← hpot0]
      exact wsPotential_le hwsHdr_eq (fun _ => hblen0) (by
        rw [hc'pm, hc'h]; dsimp only; rw [hy_heap]; exact hrep0)
    refine ⟨AbstractHeap.empty, rfl, hrep', ?_, fun _ => ⟨?_, ?_⟩⟩
    · simp only [wsChargeUnified]; omega
    · simp only [wsChargeUnified]; omega
    · omega
  | push v =>
    obtain ⟨y, a, hexec, hy_out, hc'pm, hc'hdr, hc'h, hres⟩ := hex
    let xIn := { c.pm with pc := 0 }.setData dWsVal (v : WithTop α)
    have hwp := wp_wsPushCode (x0 := xIn) (v := v) hrep hempty hnull (hMhdr.symm ▸ hhdr)
      data_setData_self
    obtain ⟨y0, n0, hexec0, M', hnull0, hhdr0, hout0, hM'hdr, _, hM'chron, hpot_le, hrep0⟩ :=
      wp_to_executes hwp rfl
    obtain ⟨hy_ptr, _, hy_heap, ht_eq⟩ := executes_code_det hexec hexec0
    have ha_eq : a = c.pm.heap.length := Option.some.inj (hy_out.symm.trans (hy_ptr ▸ hout0))
    subst ha_eq
    have hlen_le : c.pm.heap.length < y0.heap.length := by
      obtain ⟨b, hb_get, hb_mem⟩ := hrep0.live_handle H.nextHandle (Finset.mem_insert_self ..)
      have hba : b = c.pm.heap.length := by
        have h1 : (c.handles ++ [some c.pm.heap.length])[H.nextHandle]? =
            some (some c.pm.heap.length) := by simp [hrep.handles_len]
        exact Option.some.inj (Option.some.inj (hb_get.symm.trans h1))
      exact hba ▸ hrep0.chron_ll.mem_lt hb_mem
    have hlt' : ∀ (j' : ℕ) b, c'.handles[j']? = some (some b) → b < c'.pm.heap.length := by
      intro j' b hget
      rw [hc'h] at hget; rw [hc'pm]; dsimp only; rw [hy_heap]
      by_cases hjlt : j' < c.handles.length
      · rw [List.getElem?_append_left hjlt] at hget
        exact lt_trans (hlt j' b hget) hlen_le
      · have hjeq : j' = c.handles.length := by
          have h1 : j' < (c.handles ++ [some c.pm.heap.length]).length :=
            List.getElem?_eq_some_iff.mp hget |>.1
          simp only [List.length_append, List.length_singleton] at h1; omega
        subst hjeq
        have hb : b = c.pm.heap.length := by simpa using hget.symm
        exact hb ▸ hlen_le
    have hinj' : ∀ (j₁ j₂ : ℕ) b, c'.handles[j₁]? = some (some b) →
        c'.handles[j₂]? = some (some b) → j₁ = j₂ := by
      intro j₁ j₂ b h1 h2
      rw [hc'h] at h1 h2
      by_cases h1lt : j₁ < c.handles.length <;> by_cases h2lt : j₂ < c.handles.length
      · rw [List.getElem?_append_left h1lt] at h1
        rw [List.getElem?_append_left h2lt] at h2
        exact hinj j₁ j₂ b h1 h2
      · rw [List.getElem?_append_left h1lt] at h1
        have h2eq : j₂ = c.handles.length := by
          have hl := (List.getElem?_eq_some_iff.mp h2).1
          simp only [List.length_append, List.length_singleton] at hl; omega
        subst h2eq
        have hb : b = c.pm.heap.length := by simpa using h2.symm
        exact absurd (hb ▸ hlt j₁ b h1) (Nat.lt_irrefl _)
      · rw [List.getElem?_append_left h2lt] at h2
        have h1eq : j₁ = c.handles.length := by
          have hl := (List.getElem?_eq_some_iff.mp h1).1
          simp only [List.length_append, List.length_singleton] at hl; omega
        subst h1eq
        have hb : b = c.pm.heap.length := by simpa using h1.symm
        exact absurd (hb ▸ hlt j₂ b h2) (Nat.lt_irrefl _)
      · have h1eq : j₁ = c.handles.length := by
          have hl := (List.getElem?_eq_some_iff.mp h1).1
          simp only [List.length_append, List.length_singleton] at hl; omega
        have h2eq : j₂ = c.handles.length := by
          have hl := (List.getElem?_eq_some_iff.mp h2).1
          simp only [List.length_append, List.length_singleton] at hl; omega
        exact h1eq.trans h2eq.symm
    have hempty' : M'.chron = [] → M'.buckets.length = 1 := fun h => by
      rw [hM'chron] at h; cases h
    have hrep_c' : WSRep (H.push v) M' c'.handles c'.pm.heap := by
      rw [hc'pm, hc'h]; dsimp only; rw [hy_heap]; exact hrep0
    have hM'hdr' : M'.wsHdr = c'.wsHdr := hM'hdr.trans (hMhdr.trans hc'hdr.symm)
    have hrep' : wsRep (H.push v) c' :=
      ⟨by rw [hc'pm], by rw [hc'pm]; exact hy_ptr.symm ▸ hnull0,
        by rw [hc'pm, hc'hdr, ← hMhdr]; exact hy_ptr.symm ▸ hhdr0,
        hlt', hinj', M', hM'hdr', hempty', hrep_c'⟩
    have hpot' : wsPotential (H.push v) c' ≤ M'.potential :=
      wsPotential_le hM'hdr' hempty' hrep_c'
    refine ⟨H.push v, ⟨rfl, hres.trans hrep.handles_len⟩, hrep', ?_,
      fun h => by simp at h⟩
    simp only [wsChargeUnified]
    omega
  | peek =>
    obtain ⟨y, hexec, hres, hc'pm, hc'hdr, hc'h⟩ := hex
    obtain ⟨y0, n0, hexec0, hn0, hy0_heap, hnull0, hhdr0, hmin0⟩ :=
      wp_to_executes
        (wp_wsPeekCode (x0 := { c.pm with pc := 0 }) hrep hnull (hMhdr.symm ▸ hhdr)) rfl
    obtain ⟨hy_ptr, hy_data, hy_heap0, ht_eq⟩ := executes_code_det hexec hexec0
    have hy_heap : y.heap = c.pm.heap := hy_heap0.trans hy0_heap
    have hrep_c' : WSRep H M c'.handles c'.pm.heap := by
      rw [hc'pm, hc'h]; dsimp only; rw [hy_heap]; exact hrep
    have hrep' : wsRep H c' :=
      ⟨by rw [hc'pm], by rw [hc'pm]; exact hy_ptr.symm ▸ hnull0,
        by rw [hc'pm, hc'hdr, ← hMhdr]; exact hy_ptr.symm ▸ hhdr0,
        fun j b hg => by rw [hc'pm]; dsimp only; rw [hy_heap]; exact hlt j b (hc'h ▸ hg),
        fun j₁ j₂ b h1 h2 => hinj j₁ j₂ b (hc'h ▸ h1) (hc'h ▸ h2),
        M, hMhdr.trans hc'hdr.symm, hempty, hrep_c'⟩
    have hpot' : wsPotential H c' ≤ wsPotential H c :=
      (wsPotential_le (hMhdr.trans hc'hdr.symm) hempty hrep_c').trans (le_of_eq hMpot)
    refine ⟨H, ⟨rfl, by rw [hres, hy_data]; exact hmin0⟩, hrep', ?_, fun _ => ⟨?_, hpot'⟩⟩
    · simp only [wsChargeUnified]; omega
    · simp only [wsChargeUnified]; omega
  | pop =>
    obtain ⟨y, hexec, hc'pm, hc'hdr, hc'h, hmatch_y⟩ := hex
    obtain ⟨y0, n0, hexec0, hnull0, hhdr0, hmatch0⟩ :=
      wp_to_executes (wp_wsPopCode (x0 := { c.pm with pc := 0 }) hrep hnull (hMhdr.symm ▸ hhdr)) rfl
    obtain ⟨hy_ptr, hy_data, hy_heap, ht_eq⟩ := executes_code_det hexec hexec0
    cases hout : y0.ptr rWsOut with
    | none =>
      rw [hout] at hmatch0
      rw [hy_ptr, hout] at hmatch_y
      subst hmatch_y
      obtain ⟨hn0, hy0_heap, hlive_empty, _, hrep0⟩ := hmatch0
      have hrep_c' : WSRep H M c'.handles c'.pm.heap := by
        rw [hc'pm, hc'h]; dsimp only; rw [hy_heap]; exact hrep0
      have hrep' : wsRep H c' :=
        ⟨by rw [hc'pm], by rw [hc'pm]; exact hy_ptr.symm ▸ hnull0,
          by rw [hc'pm, hc'hdr, ← hMhdr]; exact hy_ptr.symm ▸ hhdr0,
          fun j b hg => by
            rw [hc'pm]; dsimp only; rw [hy_heap, hy0_heap]; exact hlt j b (hc'h ▸ hg),
          fun j₁ j₂ b h1 h2 => hinj j₁ j₂ b (hc'h ▸ h1) (hc'h ▸ h2),
          M, hMhdr.trans hc'hdr.symm, hempty, hrep_c'⟩
      have hpot' : wsPotential H c' ≤ wsPotential H c :=
        (wsPotential_le (hMhdr.trans hc'hdr.symm) hempty hrep_c').trans (le_of_eq hMpot)
      refine ⟨H, ⟨hlive_empty, rfl⟩, hrep', ?_, fun _ => ⟨?_, hpot'⟩⟩
      · simp only [wsChargeUnified]; omega
      · simp only [wsChargeUnified]; omega
    | some m =>
      rw [hout] at hmatch0
      rw [hy_ptr, hout] at hmatch_y
      obtain ⟨j, v, M', hjm, hminNode, hy0_val, hn0, hM'hdr, hM'chron, hM'blen, hM'pot, hrep0⟩ :=
        hmatch0
      obtain ⟨j', v', hj'm, hy_val, hres_eq⟩ := hmatch_y
      have hjj' : j' = j := hinj j' j m hj'm hjm
      subst hjj'
      have hvv' : v' = v :=
        WithTop.coe_inj.mp (hy_val.symm.trans ((congrFun hy_data dWsVal).trans hy0_val))
      subst hvv'
      subst hres_eq
      have hlen_le : c.pm.heap.length ≤ y0.heap.length := by
        have hwp_len := wp_heap_length_le
          (wp_wsPopCode (x0 := { c.pm with pc := 0 }) hrep hnull (hMhdr.symm ▸ hhdr))
        obtain ⟨y1, n1, hexec1, _, hle1⟩ := wp_to_executes hwp_len rfl
        obtain ⟨_, _, hy1_heap, _⟩ := executes_code_det hexec0 hexec1
        rw [hy1_heap]; exact hle1
      have hempty' : M'.chron = [] → M'.buckets.length = 1 := fun h => by
        rw [hM'blen]; exact hempty (hM'chron ▸ h)
      have hrep_c' : WSRep (H.erase j') M' c'.handles c'.pm.heap := by
        rw [hc'pm, hc'h]; dsimp only; rw [hy_heap]; exact hrep0
      have hM'hdr' : M'.wsHdr = c'.wsHdr := hM'hdr.trans (hMhdr.trans hc'hdr.symm)
      have hrep' : wsRep (H.erase j') c' :=
        ⟨by rw [hc'pm], by rw [hc'pm]; exact hy_ptr.symm ▸ hnull0,
          by rw [hc'pm, hc'hdr, ← hMhdr]; exact hy_ptr.symm ▸ hhdr0,
          fun k b hg => by
            rw [hc'pm]; dsimp only; rw [hy_heap]
            exact lt_of_lt_of_le (hlt k b (hc'h ▸ hg)) hlen_le,
          fun j₁ j₂ b h1 h2 => hinj j₁ j₂ b (hc'h ▸ h1) (hc'h ▸ h2),
          M', hM'hdr', hempty', hrep_c'⟩
      have hpot' : wsPotential (H.erase j') c' ≤ wsPotential H c :=
        (wsPotential_le hM'hdr' hempty' hrep_c').trans (hM'pot.trans (le_of_eq hMpot))
      refine ⟨H.erase j', ⟨hminNode, rfl⟩, hrep', ?_, fun _ => ⟨?_, hpot'⟩⟩
      · simp only [wsChargeUnified]; omega
      · simp only [wsChargeUnified]; omega
  | decreaseKey j v =>
    cases res
    obtain ⟨oldKey, hkey, hdec⟩ := hv
    have hj_live : j ∈ H.live := (H.key_isSome_iff j).mp (by simp [hkey])
    obtain ⟨a, y, hja, hexec, hc'pm, hc'hdr, hc'h⟩ := hex
    let xIn := ({ c.pm with pc := 0 }.setPtr rWsX (some a)).setData dWsVal (v : WithTop α)
    have hwp := wp_wsDecreaseKeyCode (x0 := xIn) hrep hempty hkey hdec hja
      (by simp only [xIn, State.ptr_setData]; exact (ptr_setPtr_ne (by decide)).trans hnull)
      (by simp only [xIn, State.ptr_setData]
          exact (ptr_setPtr_ne (by decide)).trans (hMhdr.symm ▸ hhdr))
      (by simp only [xIn, State.ptr_setData]; exact ptr_setPtr_self)
      data_setData_self
    obtain ⟨y0, n0, hexec0, M', hnull0, hhdr0, hM'hdr, hempty', hpot_le, hrep0⟩ :=
      wp_to_executes hwp rfl
    obtain ⟨hy_ptr, _, hy_heap, ht_eq⟩ := executes_code_det hexec hexec0
    have hlen_le : c.pm.heap.length ≤ y0.heap.length := by
      obtain ⟨y1, n1, hexec1, _, hle1⟩ := wp_to_executes (wp_heap_length_le hwp) rfl
      obtain ⟨_, _, hy1_heap, _⟩ := executes_code_det hexec0 hexec1
      rw [hy1_heap]; exact hle1
    have hrep_c' : WSRep (H.decreaseKey j hj_live v) M' c'.handles c'.pm.heap := by
      rw [hc'pm, hc'h]; dsimp only; rw [hy_heap]; exact hrep0
    have hM'hdr' : M'.wsHdr = c'.wsHdr := hM'hdr.trans (hMhdr.trans hc'hdr.symm)
    have hrep' : wsRep (H.decreaseKey j hj_live v) c' :=
      ⟨by rw [hc'pm], by rw [hc'pm]; exact hy_ptr.symm ▸ hnull0,
        by rw [hc'pm, hc'hdr, ← hMhdr]; exact hy_ptr.symm ▸ hhdr0,
        fun k b hg => by
          rw [hc'pm]; dsimp only; rw [hy_heap]
          exact lt_of_lt_of_le (hlt k b (hc'h ▸ hg)) hlen_le,
        fun j₁ j₂ b h1 h2 => hinj j₁ j₂ b (hc'h ▸ h1) (hc'h ▸ h2),
        M', hM'hdr', hempty', hrep_c'⟩
    have hpot' : wsPotential (H.decreaseKey j hj_live v) c' ≤ M'.potential :=
      wsPotential_le hM'hdr' hempty' hrep_c'
    refine ⟨H.decreaseKey j hj_live v, ⟨hj_live, rfl⟩, hrep', ?_,
      fun h => by simp at h⟩
    simp only [wsChargeUnified]
    omega

/-- Complete `Cslib.DataStructure.StateTransitionImpl` of `heapSpec α` realized by the concrete
comparison-only pointer-machine working-set heap `wsExec`. -/
def wsImpl : StateTransitionImpl (heapSpec α) (wsExec (α := α)) where
  rep := wsRep
  total o hr hv := wsExec_total o hr hv
  correct hr hv hex := by
    obtain ⟨H', hstep, hrep', _, _⟩ := wsExec_step_unified hr hv hex
    exact ⟨H', hstep, hrep'⟩

/-- Unified `ZeroPotentialAmortized` certificate for the pointer-machine working-set heap `wsImpl`:
* `MakeHeap`: worst-case `≤ 36` instructions, zero potential (`Φ' ≤ Φ`, in fact `Φ' = 0`).
* `Peek`: worst-case `≤ 6` instructions, zero potential (`Φ' ≤ Φ`).
* `Pop`: worst-case `≤ 3880 * Nat.log 2 (H.age j) + 4251` instructions, zero potential (`Φ' ≤ Φ`).
* `Push`: amortized `≤ cWsReb + 477031 = 1677031` instructions.
* `DecreaseKey j v`: amortized `≤ 86 * Nat.inverseAckermann (min (H.age j) H.size) + 1001`. -/
theorem workingSet_zeroPotential_unified :
    ZeroPotentialAmortized (wsImpl (α := α)) id wsPotential HeapOp.isWorstCase wsChargeUnified where
  step hr hv hex := wsExec_step_unified hr hv hex

/-- **Theorem 3 (`theo:main`, `main.tex:250-260`)**: A heap can be implemented on a comparison-only
pointer machine (`wsImpl`, backed by `Cslib.PointerMachine.Executes` on `cmpModel α` and `pmLayout`)
supporting:
* `MakeHeap` in worst-case `O(1)` (`≤ 36`) instructions (starting from zero potential `Φ = 0`),
* `DecreaseKey` in amortized `O(α(n))` (`≤ 86 * Nat.inverseAckermann H.size + 1001`) instructions,
* `Push` in amortized `O(1)` (`≤ 1677031`) instructions,
* `Peek` in worst-case `O(1)` (`≤ 6`) instructions, and
* `Pop` in worst-case `O(1 + log Γ(x_j))` (`≤ 3880 * Nat.log 2 (H.age j) + 4251`) instructions,
where all worst-case operations (`MakeHeap`, `Peek`, `Pop`) build zero amortized potential
(`Φ' ≤ Φ`). -/
theorem theorem_main :
    (∃ (c0 : PMHeapState α) (time : ℕ),
      wsExec PMHeapState.init .makeHeap () c0 time ∧
      time ≤ 36 ∧
      (wsImpl (α := α)).rep AbstractHeap.empty c0 ∧
      wsPotential AbstractHeap.empty c0 = 0) ∧
    ZeroPotentialAmortized (wsImpl (α := α)) id wsPotential HeapOp.isWorstCase wsChargeMain := by
  refine ⟨?_, ⟨fun {H c o a c' t} hr hv hex => ?_⟩⟩
  · obtain ⟨c0, time, hex, ht, hrep, hpot⟩ := wsExec_makeHeap_exists (PMHeapState.init (α := α))
    exact ⟨c0, time, hex, by omega, hrep, hpot⟩
  · obtain ⟨H', hstep, hrep', ham, hwc⟩ := workingSet_zeroPotential_unified.step hr hv hex
    have hle : wsChargeUnified H o a ≤ wsChargeMain H o a := by
      cases o with
      | makeHeap | push _ | peek => exact le_rfl
      | pop => cases a <;> exact le_rfl
      | decreaseKey j v =>
        simp only [wsChargeUnified, wsChargeMain]
        have hm := Nat.inverseAckermann_mono (Nat.min_le_right (H.age j) H.size)
        omega
    exact ⟨H', hstep, hrep', le_trans ham (by omega), fun h =>
      ⟨le_trans (hwc h).1 hle, (hwc h).2⟩⟩

/-- **Theorem 10 (`main_final`, `main.tex:543-553`)**: Age-aware working-set heap on a
comparison-only pointer machine (`wsImpl`, backed by `Cslib.PointerMachine.Executes` on
`cmpModel α` and `pmLayout`) supporting:
* `MakeHeap` in worst-case `O(1)` (`≤ 36`) instructions (starting from zero potential `Φ = 0`),
* `DecreaseKey` in amortized `O(α(Γ(x_j)))` (`≤ 86 * Nat.inverseAckermann (H.age j) + 1001`)
  instructions,
* `Push` in amortized `O(1)` (`≤ 1677031`) instructions,
* `Peek` in worst-case `O(1)` (`≤ 6`) instructions, and
* `Pop` in worst-case `O(1 + log Γ(x_j))` (`≤ 3880 * Nat.log 2 (H.age j) + 4251`) instructions,
where all worst-case operations (`MakeHeap`, `Peek`, `Pop`) build zero amortized potential
(`Φ' ≤ Φ`). -/
theorem theorem_main_age_aware :
    (∃ (c0 : PMHeapState α) (time : ℕ),
      wsExec PMHeapState.init .makeHeap () c0 time ∧
      time ≤ 36 ∧
      (wsImpl (α := α)).rep AbstractHeap.empty c0 ∧
      wsPotential AbstractHeap.empty c0 = 0) ∧
    ZeroPotentialAmortized (wsImpl (α := α)) id wsPotential HeapOp.isWorstCase
      wsChargeAgeAware := by
  refine ⟨?_, ⟨fun {H c o a c' t} hr hv hex => ?_⟩⟩
  · obtain ⟨c0, time, hex, ht, hrep, hpot⟩ := wsExec_makeHeap_exists (PMHeapState.init (α := α))
    exact ⟨c0, time, hex, by omega, hrep, hpot⟩
  · obtain ⟨H', hstep, hrep', ham, hwc⟩ := workingSet_zeroPotential_unified.step hr hv hex
    have hle : wsChargeUnified H o a ≤ wsChargeAgeAware H o a := by
      cases o with
      | makeHeap | push _ | peek => exact le_rfl
      | pop => cases a <;> exact le_rfl
      | decreaseKey j v =>
        simp only [wsChargeUnified, wsChargeAgeAware]
        have hm := Nat.inverseAckermann_mono (Nat.min_le_left (H.age j) H.size)
        omega
    exact ⟨H', hstep, hrep', le_trans ham (by omega), fun h =>
      ⟨le_trans (hwc h).1 hle, (hwc h).2⟩⟩

/-! ### Unconditional non-degenerate multi-operation witness -/

/-- Concrete non-degenerate multi-operation witness on `ℕ` exercising all five pointer-machine
operations (`MakeHeap` → `Push 30` → `Push 10` → `Push 20` → `Peek` (= `10`) → `DecreaseKey 0 5`
→ `Pop` (= `some (0, 5)` with age `3`) → `Pop` (= `some (1, 10)`)). -/
theorem workingSetHeap_nondegenerate_witness :
    ∃ (c0 c1 c2 c3 c4 c5 c6 c7 : PMHeapState ℕ)
      (t0 t1 t2 t3 t4 t5 t6 t7 : ℕ),
      wsExec PMHeapState.init .makeHeap () c0 t0 ∧
      wsExec c0 (.push 30) (0 : ℕ) c1 t1 ∧
      wsExec c1 (.push 10) (1 : ℕ) c2 t2 ∧
      wsExec c2 (.push 20) (2 : ℕ) c3 t3 ∧
      wsExec c3 .peek (WithTop.some 10) c4 t4 ∧
      wsExec c4 (.decreaseKey 0 5) () c5 t5 ∧
      wsExec c5 .pop (some (0, 5)) c6 t6 ∧
      wsExec c6 .pop (some (1, 10)) c7 t7 := by
  obtain ⟨c0, t0, he0, _, hr0, _⟩ := (theorem_main (α := ℕ)).1
  obtain ⟨h0, c1, t1, he1⟩ := wsImpl.total (.push 30) hr0 trivial
  obtain ⟨_, ⟨rfl, hh0⟩, hr1⟩ := wsImpl.correct (o := .push 30) hr0 trivial he1
  have hh0' : h0 = (0 : ℕ) := hh0
  subst hh0'
  obtain ⟨h1, c2, t2, he2⟩ := wsImpl.total (.push 10) hr1 trivial
  obtain ⟨_, ⟨rfl, hh1⟩, hr2⟩ := wsImpl.correct (o := .push 10) hr1 trivial he2
  have hh1' : h1 = (1 : ℕ) := hh1
  subst hh1'
  obtain ⟨h2, c3, t3, he3⟩ := wsImpl.total (.push 20) hr2 trivial
  obtain ⟨_, ⟨rfl, hh2⟩, hr3⟩ := wsImpl.correct (o := .push 20) hr2 trivial he3
  have hh2' : h2 = (2 : ℕ) := hh2
  subst hh2'
  obtain ⟨pk, c4, t4, he4⟩ := wsImpl.total .peek hr3 trivial
  obtain ⟨_, ⟨rfl, hmin_pk⟩, hr4⟩ := wsImpl.correct (o := .peek) hr3 trivial he4
  set H3 : AbstractHeap ℕ := ((AbstractHeap.empty.push 30).push 10).push 20
  have hH3_live : ∀ j, j ∈ H3.live ↔ j = 2 ∨ j = 1 ∨ j = 0 := fun j => by
    simp [H3]
  have hH3_k0 : H3.key 0 = some 30 := by simp [H3]
  have hH3_k1 : H3.key 1 = some 10 := by simp [H3]
  have hH3_k2 : H3.key 2 = some 20 := by simp [H3]
  have hpk_eq : pk = WithTop.some 10 := by
    cases pk with
    | none =>
      have h0mem : 0 ∈ H3.live := (hH3_live 0).mpr (by omega)
      rw [hmin_pk] at h0mem; exact absurd h0mem (by simp)
    | some w =>
      obtain ⟨⟨x, hx_live, hx_key⟩, hle_all⟩ := hmin_pk
      have h10 : w ≤ 10 := hle_all 1 ((hH3_live 1).mpr (by omega)) 10 hH3_k1
      have hge10 : 10 ≤ w := by
        rcases (hH3_live x).mp hx_live with rfl | rfl | rfl
        · rw [hH3_k2] at hx_key; cases hx_key; omega
        · rw [hH3_k1] at hx_key; cases hx_key; omega
        · rw [hH3_k0] at hx_key; cases hx_key; omega
      exact congrArg WithTop.some (le_antisymm h10 hge10)
  subst hpk_eq
  have hdk_valid : (heapSpec ℕ).valid H3 (.decreaseKey 0 5) := ⟨30, hH3_k0, by omega⟩
  obtain ⟨⟨⟩, c5, t5, he5⟩ := wsImpl.total (.decreaseKey 0 5) hr4 hdk_valid
  obtain ⟨_, ⟨h0_live, rfl⟩, hr5⟩ := wsImpl.correct hr4 hdk_valid he5
  set H5 : AbstractHeap ℕ := H3.decreaseKey 0 h0_live 5
  have hH5_live : ∀ j, j ∈ H5.live ↔ j = 2 ∨ j = 1 ∨ j = 0 := fun j => by
    simpa [H5] using hH3_live j
  have hH5_k0 : H5.key 0 = some 5 := by simp [H5]
  have hH5_k1 : H5.key 1 = some 10 := by simp [H5, hH3_k1]
  have hH5_k2 : H5.key 2 = some 20 := by simp [H5, hH3_k2]
  obtain ⟨pop1, c6, t6, he6⟩ := wsImpl.total .pop hr5 trivial
  obtain ⟨H6, hstep6, hr6⟩ := wsImpl.correct (o := .pop) hr5 trivial he6
  have hpop1_eq : pop1 = some (0, 5) := by
    cases pop1 with
    | none =>
      have h0mem : 0 ∈ H5.live := (hH5_live 0).mpr (by omega)
      rw [hstep6.1] at h0mem; exact absurd h0mem (by simp)
    | some p =>
      rcases p with ⟨j1, v1⟩
      obtain ⟨⟨hj1_live, hj1_key, hj1_le⟩, _⟩ := hstep6
      have hv5 : v1 ≤ 5 := hj1_le 0 ((hH5_live 0).mpr (by omega)) 5 hH5_k0
      rcases (hH5_live j1).mp hj1_live with rfl | rfl | rfl
      · rw [hH5_k2] at hj1_key; cases hj1_key; omega
      · rw [hH5_k1] at hj1_key; cases hj1_key; omega
      · rw [hH5_k0] at hj1_key; cases hj1_key; rfl
  subst hpop1_eq
  obtain ⟨_, rfl⟩ := hstep6
  set H6' : AbstractHeap ℕ := H5.erase 0
  have hH6_live : ∀ j, j ∈ H6'.live ↔ j = 2 ∨ j = 1 := fun j => by
    simp only [H6', AbstractHeap.erase_live, Finset.mem_erase, hH5_live]; omega
  have hH6_k1 : H6'.key 1 = some 10 := by simp [H6', hH5_k1]
  have hH6_k2 : H6'.key 2 = some 20 := by simp [H6', hH5_k2]
  obtain ⟨pop2, c7, t7, he7⟩ := wsImpl.total .pop hr6 trivial
  obtain ⟨_, hstep7, _⟩ := wsImpl.correct (o := .pop) hr6 trivial he7
  have hpop2_eq : pop2 = some (1, 10) := by
    cases pop2 with
    | none =>
      have h1mem : 1 ∈ H6'.live := (hH6_live 1).mpr (by omega)
      rw [hstep7.1] at h1mem; exact absurd h1mem (by simp)
    | some p =>
      rcases p with ⟨j2, v2⟩
      obtain ⟨⟨hj2_live, hj2_key, hj2_le⟩, _⟩ := hstep7
      have hv10 : v2 ≤ 10 := hj2_le 1 ((hH6_live 1).mpr (by omega)) 10 hH6_k1
      rcases (hH6_live j2).mp hj2_live with rfl | rfl
      · rw [hH6_k2] at hj2_key; cases hj2_key; omega
      · rw [hH6_k1] at hj2_key; cases hj2_key; rfl
  subst hpop2_eq
  exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, t0, t1, t2, t3, t4, t5, t6, t7,
    he0, he1, he2, he3, he4, he5, he6, he7⟩

end WorkingSetHeapImpl

end Papers.arxiv_2604_24134
