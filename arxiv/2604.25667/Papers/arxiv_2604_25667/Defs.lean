module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesper Larsson Träff, "Two Efficient
   Message-passing Exclusive Scan Algorithms", arXiv:2604.25667,
   https://arxiv.org/abs/2604.25667. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Bitwise

/-!
# Core Definitions for Message-Passing Inclusive and Exclusive Scans

This module establishes the foundational algebraic and synchronous message-passing definitions for
formalizing Jesper Larsson Träff, *"Two Efficient Message-passing Exclusive Scan Algorithms"*
(`arXiv:2604.25667`).

## Main definitions

* `Papers.arxiv_2604_25667.rangeProd`: ordered associative reduction
  `V lo * V (lo + 1) * ⋯ * V hi` over an arbitrary `Semigroup` (no commutativity or identity).
* `Papers.arxiv_2604_25667.inclusiveScan`, `exclusiveScan`, `allReduce`: prefix-sum and
  all-reduce specifications from `main.tex:146-154` and `main.tex:711-715`.
* `Papers.arxiv_2604_25667.OnePortTopology`, `circulantTopology`: one-ported synchronous
  send-receive communication topologies and circulant skip rounds (`main.tex:310-318`).
* `Papers.arxiv_2604_25667.ScanState`, `OnePortRoundSpec`, `execOnePortRound`, `execRounds`:
  distributed synchronous one-ported round execution tracking both local buffers and exact
  semigroup operator application counts per processor.
* `Papers.arxiv_2604_25667.roundZeroSpec`, `inclusiveExScanSpec`, `exclusiveExScanSpec`,
  `straightDoublingSpec`: the four elementary circulant communication rounds used across
  Section 2 and Section 3.
* `Papers.arxiv_2604_25667.popcnt`: binary population count (`popcnt`, `main.tex:34, 813`).
-/

public section

namespace Papers.arxiv_2604_25667

/-! ### Semigroup Range Products and Scan Specifications -/

/-- Ordered associative reduction `V lo * V (lo + 1) * ⋯ * V hi` for `lo ≤ hi < p`. -/
def rangeProd {α : Type*} [Semigroup α] {p : ℕ} (V : Fin p → α)
    (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < p) : α :=
  if h : lo = hi then
    V ⟨hi, hhi⟩
  else
    rangeProd V lo (hi - 1) (by omega) (by omega) * V ⟨hi, hhi⟩
termination_by hi - lo

@[simp]
theorem rangeProd_self {α : Type*} [Semigroup α] {p : ℕ} (V : Fin p → α)
    (i : ℕ) (hi : i < p) :
    rangeProd V i i le_rfl hi = V ⟨i, hi⟩ := by
  unfold rangeProd
  simp

/-- Extending an ordered associative reduction by one element on the right. -/
theorem rangeProd_succ {α : Type*} [Semigroup α] {p : ℕ} (V : Fin p → α)
    {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi + 1 < p) :
    rangeProd V lo (hi + 1) (by omega) hhi =
      rangeProd V lo hi hlo (by omega) * V ⟨hi + 1, hhi⟩ := by
  conv_lhs => unfold rangeProd
  have hne : lo ≠ hi + 1 := by omega
  simp [hne]

/-- Proof irrelevance and endpoint congruence for `rangeProd`. -/
theorem rangeProd_congr_bounds {α : Type*} [Semigroup α] {p : ℕ} (V : Fin p → α)
    {lo₁ hi₁ lo₂ hi₂ : ℕ} (hlo : lo₁ = lo₂) (hhi : hi₁ = hi₂)
    (hle₁ : lo₁ ≤ hi₁) (hlt₁ : hi₁ < p) (hle₂ : lo₂ ≤ hi₂) (hlt₂ : hi₂ < p) :
    rangeProd V lo₁ hi₁ hle₁ hlt₁ = rangeProd V lo₂ hi₂ hle₂ hlt₂ := by
  subst hlo
  subst hhi
  rfl

/-- Associative concatenation of two adjacent non-empty range products. -/
theorem rangeProd_append {α : Type*} [Semigroup α] {p : ℕ} (V : Fin p → α)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b + 1 ≤ c) (hc : c < p) :
    rangeProd V a b hab (by omega) * rangeProd V (b + 1) c hbc hc =
      rangeProd V a c (by omega) hc := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hbc
  induction d with
  | zero =>
    have h1 : b + 1 + 0 = b + 1 := rfl
    rw [rangeProd_congr_bounds V rfl h1 le_rfl hc le_rfl hc, rangeProd_self,
      rangeProd_congr_bounds V rfl h1 (by omega) hc (by omega) hc, rangeProd_succ V hab hc]
  | succ d ih =>
    have hstep : b + 1 + (d + 1) = (b + 1 + d) + 1 := by omega
    rw [rangeProd_congr_bounds V rfl hstep hbc hc (by omega) (by omega),
      rangeProd_succ V (by omega) (by omega), ← mul_assoc,
      ih (by omega) (by omega),
      ← rangeProd_succ V (by omega) (by omega)]
    exact rangeProd_congr_bounds V rfl hstep.symm (by omega) (by omega) (by omega) hc

/-- Congruence of `rangeProd` under pointwise agreement on `[lo, hi]`. -/
theorem rangeProd_congr {α : Type*} [Semigroup α] {p : ℕ} {V V' : Fin p → α}
    {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < p)
    (hV : ∀ i : Fin p, lo ≤ i.1 → i.1 ≤ hi → V i = V' i) :
    rangeProd V lo hi hlo hhi = rangeProd V' lo hi hlo hhi := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlo
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    rw [rangeProd_self, rangeProd_self]
    exact hV ⟨lo, hhi⟩ le_rfl (by omega)
  | succ d ih =>
    have hstep : lo + (d + 1) = (lo + d) + 1 := by omega
    rw [rangeProd_congr_bounds V rfl hstep hlo hhi (by omega) (by omega),
      rangeProd_succ V (by omega) (by omega),
      rangeProd_congr_bounds V' rfl hstep hlo hhi (by omega) (by omega),
      rangeProd_succ V' (by omega) (by omega)]
    congr 1
    · exact ih (by omega) (by omega) (fun i h1 h2 ↦ hV i h1 (by omega))
    · exact hV ⟨lo + d + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)

/-- Element-wise vector reduction (`Fin m → α`) computes `rangeProd` coordinate by coordinate. -/
theorem rangeProd_pi {α : Type*} [Semigroup α] {p m : ℕ} (V : Fin p → Fin m → α)
    {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < p) (j : Fin m) :
    rangeProd V lo hi hlo hhi j = rangeProd (fun i ↦ V i j) lo hi hlo hhi := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlo
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    rw [rangeProd_self, rangeProd_self]
  | succ d ih =>
    have hstep : lo + (d + 1) = (lo + d) + 1 := by omega
    rw [rangeProd_congr_bounds V rfl hstep hlo hhi (by omega) (by omega),
      rangeProd_succ V (by omega) (by omega),
      rangeProd_congr_bounds (fun i ↦ V i j) rfl hstep hlo hhi (by omega) (by omega),
      rangeProd_succ (fun i ↦ V i j) (by omega) (by omega), Pi.mul_apply,
      ih (by omega) (by omega)]

/-- Inclusive prefix sum `W_r = V_0 * V_1 * ⋯ * V_r` for `0 ≤ r < p` (`main.tex:146-149`). -/
def inclusiveScan {α : Type*} [Semigroup α] {p : ℕ} (V : Fin p → α) (r : Fin p) : α :=
  rangeProd V 0 r.1 (Nat.zero_le _) r.2

/-- Exclusive prefix sum `W_r = V_0 * V_1 * ⋯ * V_{r-1}` for `0 < r < p` (`main.tex:151-154`). -/
def exclusiveScan {α : Type*} [Semigroup α] {p : ℕ} (V : Fin p → α) (r : Fin p)
    (hr : 0 < r.1) : α :=
  rangeProd V 0 (r.1 - 1) (Nat.zero_le _) (by omega)

/-- All-reduce `W = V_0 * V_1 * ⋯ * V_{p-1}` for `0 < p` (`main.tex:711-715`). -/
def allReduce {α : Type*} [Semigroup α] {p : ℕ} (hp : 0 < p) (V : Fin p → α) : α :=
  rangeProd V 0 (p - 1) (Nat.zero_le _) (by omega)

/-- Characterization of `inclusiveScan` in terms of `rangeProd`. -/
theorem inclusiveScan_eq_rangeProd {α : Type*} [Semigroup α] {p : ℕ} (V : Fin p → α) (r : Fin p) :
    inclusiveScan V r = rangeProd V 0 r.1 (Nat.zero_le _) r.2 := by
  rfl

/-- Characterization of `exclusiveScan` in terms of `rangeProd`. -/
theorem exclusiveScan_eq_rangeProd {α : Type*} [Semigroup α] {p : ℕ} (V : Fin p → α)
    (r : Fin p) (hr : 0 < r.1) :
    exclusiveScan V r hr = rangeProd V 0 (r.1 - 1) (Nat.zero_le _) (by omega) := by
  rfl

/-- Characterization of `allReduce` as the final inclusive prefix sum. -/
theorem allReduce_eq_inclusiveScan_last {α : Type*} [Semigroup α] {p : ℕ} (hp : 0 < p)
    (V : Fin p → α) :
    allReduce hp V = inclusiveScan V ⟨p - 1, by omega⟩ := by
  rfl

@[simp]
theorem inclusiveScan_zero {α : Type*} [Semigroup α] {p : ℕ} (hp : 0 < p) (V : Fin p → α) :
    inclusiveScan V ⟨0, hp⟩ = V ⟨0, hp⟩ := by
  exact rangeProd_self V 0 hp

@[simp]
theorem exclusiveScan_one {α : Type*} [Semigroup α] {p : ℕ} (hp : 1 < p) (V : Fin p → α) :
    exclusiveScan V ⟨1, hp⟩ Nat.zero_lt_one = V ⟨0, by omega⟩ := by
  exact rangeProd_self V 0 (by omega)

/-- For `r > 0`, the `r`-th inclusive prefix sum equals the `r`-th exclusive prefix sum times `V r`.
-/
theorem inclusiveScan_eq_exclusiveScan_mul {α : Type*} [Semigroup α] {p : ℕ} (V : Fin p → α)
    (r : Fin p) (hr : 0 < r.1) :
    inclusiveScan V r = exclusiveScan V r hr * V r := by
  rw [inclusiveScan_eq_rangeProd, exclusiveScan_eq_rangeProd]
  have hr' : r.1 = (r.1 - 1) + 1 := by omega
  rw [rangeProd_congr_bounds V rfl hr' (Nat.zero_le _) r.2 (Nat.zero_le _) (by omega),
    rangeProd_succ V (Nat.zero_le _) (by omega)]
  congr 1
  exact congrArg V (Fin.ext hr'.symm)

/-- Element-wise vector exclusive scan computes `exclusiveScan` independently on each coordinate. -/
theorem exclusiveScan_pi {α : Type*} [Semigroup α] {p m : ℕ} (V : Fin p → Fin m → α)
    (r : Fin p) (hr : 0 < r.1) (j : Fin m) :
    exclusiveScan V r hr j = exclusiveScan (fun i ↦ V i j) r hr := by
  exact rangeProd_pi V (Nat.zero_le _) (by omega) j

/-- Element-wise vector inclusive scan computes `inclusiveScan` independently on each coordinate. -/
theorem inclusiveScan_pi {α : Type*} [Semigroup α] {p m : ℕ} (V : Fin p → Fin m → α)
    (r : Fin p) (j : Fin m) :
    inclusiveScan V r j = inclusiveScan (fun i ↦ V i j) r := by
  exact rangeProd_pi V (Nat.zero_le _) r.2 j

/-! ### One-Ported Message-Passing Model and Circulant Skip Rounds -/

/-- A one-ported synchronous send-receive communication topology on `p` processors. Each processor
sends to at most one destination and receives from at most one source, with exact send-receive
pairing (`main.tex:88-91, 310-318`). -/
@[ext]
structure OnePortTopology (p : ℕ) where
  /-- Destination processor sent to by processor `u`, if any. -/
  sendTo : Fin p → Option (Fin p)
  /-- Source processor received from by processor `v`, if any. -/
  recvFrom : Fin p → Option (Fin p)
  /-- Exact 1-to-1 send-receive pairing across all processors. -/
  paired : ∀ u v : Fin p, sendTo u = some v ↔ recvFrom v = some u

/-- If processor `v` receives from `u`, then processor `u` sends to `v`. -/
theorem OnePortTopology.sendTo_of_recvFrom {p : ℕ} (topo : OnePortTopology p)
    {u v : Fin p} (h : topo.recvFrom v = some u) : topo.sendTo u = some v :=
  (topo.paired u v).mpr h

/-- If processor `u` sends to `v`, then processor `v` receives from `u`. -/
theorem OnePortTopology.recvFrom_of_sendTo {p : ℕ} (topo : OnePortTopology p)
    {u v : Fin p} (h : topo.sendTo u = some v) : topo.recvFrom v = some u :=
  (topo.paired u v).mp h

/-- Circulant skip topology on `p` processors with skip `s` and active sender lower bound `minSrc`:
processor `r` sends to `r + s` when `minSrc ≤ r` and `r + s < p`, and receives from `r - s` when
`minSrc + s ≤ r` (`main.tex:310-318`). -/
def circulantTopology (p s minSrc : ℕ) : OnePortTopology p where
  sendTo r := if h : minSrc ≤ r.1 ∧ r.1 + s < p then some ⟨r.1 + s, h.2⟩ else none
  recvFrom r := if h : minSrc + s ≤ r.1 then some ⟨r.1 - s, by omega⟩ else none
  paired u v := by
    constructor
    · intro h
      split_ifs at h with hu
      · cases h
        split_ifs with hv
        · simp only [Option.some.injEq, Fin.ext_iff]
          omega
        · exfalso
          exact hv (by dsimp; omega)
    · intro h
      split_ifs at h with hv
      · cases h
        split_ifs with hu
        · simp only [Option.some.injEq, Fin.ext_iff]
          omega
        · exfalso
          exact hu ⟨by dsimp; omega, by dsimp; omega⟩

/-- Evaluation of `sendTo` on `circulantTopology`. -/
theorem circulantTopology_sendTo (p s minSrc : ℕ) (r : Fin p) :
    (circulantTopology p s minSrc).sendTo r =
      if h : minSrc ≤ r.1 ∧ r.1 + s < p then some ⟨r.1 + s, h.2⟩ else none := by
  rfl

/-- Evaluation of `recvFrom` on `circulantTopology`. -/
theorem circulantTopology_recvFrom (p s minSrc : ℕ) (r : Fin p) :
    (circulantTopology p s minSrc).recvFrom r =
      if h : minSrc + s ≤ r.1 then some ⟨r.1 - s, by omega⟩ else none := by
  rfl

/-- Distributed processor state during a scan execution: local partial-result buffer `buf r` (`W_r`)
and exact cumulative count `opCount r` of applications of the semigroup operator. -/
@[ext]
structure ScanState (p : ℕ) (α : Type*) where
  /-- Current partial-result buffer `W_r` at processor `r` (`none` when uninitialized / void). -/
  buf : Fin p → Option α
  /-- Cumulative number of semigroup operator applications performed by processor `r`. -/
  opCount : Fin p → ℕ

/-- Initial empty state before Round 0 of an exclusive scan (`W_r` uninitialized, `0` ops). -/
def initScanState (p : ℕ) (α : Type*) : ScanState p α where
  buf := fun _ ↦ none
  opCount := fun _ ↦ 0

/-- Initial state for straight doubling inclusive scan (`W_r = V_r`, `0` ops; `main.tex:329`). -/
def initInclusiveState {p : ℕ} {α : Type*} (V : Fin p → α) : ScanState p α where
  buf := fun r ↦ some (V r)
  opCount := fun _ ↦ 0

@[simp]
theorem initScanState_buf (p : ℕ) (α : Type*) (r : Fin p) :
    (initScanState p α).buf r = none := by
  rfl

@[simp]
theorem initScanState_opCount (p : ℕ) (α : Type*) (r : Fin p) :
    (initScanState p α).opCount r = 0 := by
  rfl

@[simp]
theorem initInclusiveState_buf {p : ℕ} {α : Type*} (V : Fin p → α) (r : Fin p) :
    (initInclusiveState V).buf r = some (V r) := by
  rfl

@[simp]
theorem initInclusiveState_opCount {p : ℕ} {α : Type*} (V : Fin p → α) (r : Fin p) :
    (initInclusiveState V).opCount r = 0 := by
  rfl

/-- Specification of one synchronous one-ported communication round: a paired topology, a strictly
local send-preparation function returning `(outgoingMsg, localSendOps)`, and a strictly local
receive-update function returning `(newBuf, localRecvOps)`. -/
structure OnePortRoundSpec (p : ℕ) (α : Type*) where
  /-- Paired one-ported send-receive topology for this round. -/
  topo : OnePortTopology p
  /-- Local outgoing message and operator count prepared by processor `r` from `(V r, W r)`. -/
  prepareSend : Fin p → α → Option α → Option α × ℕ
  /-- Local buffer update and operator count at processor `r` from `(V r, W r, received)`. -/
  onRecv : Fin p → α → Option α → Option α → Option α × ℕ

/-- Execute one synchronous one-ported round across all `p` processors. Each processor prepares its
message strictly from its own `(V r, W r)` (paying `sendOps` only when sending) and updates its
buffer strictly from `(V r, W r)` and the message received from `topo.recvFrom r`. -/
def execOnePortRound {p : ℕ} {α : Type*} (spec : OnePortRoundSpec p α)
    (V : Fin p → α) (st : ScanState p α) : ScanState p α where
  buf r :=
    let incoming := match spec.topo.recvFrom r with
      | some f => (spec.prepareSend f (V f) (st.buf f)).1
      | none => none
    (spec.onRecv r (V r) (st.buf r) incoming).1
  opCount r :=
    let sendOps := match spec.topo.sendTo r with
      | some _ => (spec.prepareSend r (V r) (st.buf r)).2
      | none => 0
    let incoming := match spec.topo.recvFrom r with
      | some f => (spec.prepareSend f (V f) (st.buf f)).1
      | none => none
    let recvOps := (spec.onRecv r (V r) (st.buf r) incoming).2
    st.opCount r + sendOps + recvOps

/-- Execute a finite sequence of synchronous one-ported communication rounds in order. -/
def execRounds {p : ℕ} {α : Type*} (specs : List (OnePortRoundSpec p α))
    (V : Fin p → α) (st : ScanState p α) : ScanState p α :=
  specs.foldl (fun s spec ↦ execOnePortRound spec V s) st

@[simp]
theorem execRounds_nil {p : ℕ} {α : Type*} (V : Fin p → α) (st : ScanState p α) :
    execRounds [] V st = st := by
  rfl

@[simp]
theorem execRounds_cons {p : ℕ} {α : Type*} (spec : OnePortRoundSpec p α)
    (specs : List (OnePortRoundSpec p α)) (V : Fin p → α) (st : ScanState p α) :
    execRounds (spec :: specs) V st = execRounds specs V (execOnePortRound spec V st) := by
  rfl

/-- Executing concatenated round lists equals sequential execution. -/
theorem execRounds_append {p : ℕ} {α : Type*} (specs₁ specs₂ : List (OnePortRoundSpec p α))
    (V : Fin p → α) (st : ScanState p α) :
    execRounds (specs₁ ++ specs₂) V st = execRounds specs₂ V (execRounds specs₁ V st) := by
  exact List.foldl_append

/-- Local buffer update equation for `execOnePortRound`. -/
theorem execOnePortRound_buf {p : ℕ} {α : Type*} (spec : OnePortRoundSpec p α)
    (V : Fin p → α) (st : ScanState p α) (r : Fin p) :
    (execOnePortRound spec V st).buf r =
      (spec.onRecv r (V r) (st.buf r)
        (match spec.topo.recvFrom r with
        | some f => (spec.prepareSend f (V f) (st.buf f)).1
        | none => none)).1 := by
  rfl

/-! ### Elementary Circulant Scan Rounds -/

/-- Initial shift round (`s = 1`, `minSrc = 0`): processor `r` sends `V_r` to `r + 1` and receives
`V_{r-1}` into `W_r`, using `0` semigroup operator applications (`alg:exscan` L266-273,
`alg:adjustedexscan` L772-778). -/
def roundZeroSpec (p : ℕ) (α : Type*) : OnePortRoundSpec p α where
  topo := circulantTopology p 1 0
  prepareSend _ v _ := (some v, 0)
  onRecv _ _ w incoming :=
    match incoming with
    | some t => (some t, 0)
    | none => (w, 0)

/-- Inclusive-phase exclusive-scan round with skip `s` (`minSrc = 0`): sender `r > 0` computes
`W' = W_r * V_r` (`1` op) and sends `W'`, sender `r = 0` sends `V_0` (`0` ops), and receiver
`r ≥ s` receives `T` and updates `W_r ← T * W_r` (`1` op). Matches `alg:exscan` L276-289 and
`alg:adjustedexscan` L786-801 when `ε = 0`. -/
def inclusiveExScanSpec (p s : ℕ) (α : Type*) [Semigroup α] : OnePortRoundSpec p α where
  topo := circulantTopology p s 0
  prepareSend r v w :=
    if r.1 = 0 then
      (some v, 0)
    else
      match w with
      | some wv => (some (wv * v), 1)
      | none => (none, 0)
  onRecv _ _ w incoming :=
    match incoming, w with
    | some t, some wv => (some (t * wv), 1)
    | _, _ => (w, 0)

/-- Exclusive-phase scan round with skip `s` (`minSrc = 1`): active sender `r ≥ 1` sends `W_r`
(`0` ops), processor `r = 0` is idle, and receiver `r ≥ s + 1` receives `T` and updates
`W_r ← T * W_r` (`1` op). Matches `alg:exscan` L294-303 and `alg:adjustedexscan` L786-801 when
`ε = 1`. -/
def exclusiveExScanSpec (p s : ℕ) (α : Type*) [Semigroup α] : OnePortRoundSpec p α where
  topo := circulantTopology p s 1
  prepareSend _ _ w := (w, 0)
  onRecv _ _ w incoming :=
    match incoming, w with
    | some t, some wv => (some (t * wv), 1)
    | _, _ => (w, 0)

/-- Straight doubling inclusive-scan round with skip `s` (`minSrc = 0`): sender `r` sends `W_r`
(`0` ops) and receiver `r ≥ s` receives `T` and updates `W_r ← T * W_r` (`1` op)
(`main.tex:319-338`). -/
def straightDoublingSpec (p s : ℕ) (α : Type*) [Semigroup α] : OnePortRoundSpec p α where
  topo := circulantTopology p s 0
  prepareSend _ _ w := (w, 0)
  onRecv _ _ w incoming :=
    match incoming, w with
    | some t, some wv => (some (t * wv), 1)
    | _, _ => (w, 0)

/-- Effect of Round 0 on local buffers: every processor `r > 0` holds `some (V (r - 1))`. -/
theorem execOnePortRound_roundZero_buf {p : ℕ} {α : Type*} (V : Fin p → α)
    (st : ScanState p α) (r : Fin p) :
    (execOnePortRound (roundZeroSpec p α) V st).buf r =
      if h : 0 < r.1 then some (V ⟨r.1 - 1, by omega⟩) else st.buf r := by
  simp only [execOnePortRound, roundZeroSpec, circulantTopology_recvFrom, Nat.zero_add]
  split_ifs with h1 h2
  · rfl
  · omega
  · omega
  · rfl

/-- Round 0 performs zero semigroup operator applications on every processor. -/
theorem execOnePortRound_roundZero_opCount {p : ℕ} {α : Type*} (V : Fin p → α)
    (st : ScanState p α) (r : Fin p) :
    (execOnePortRound (roundZeroSpec p α) V st).opCount r = st.opCount r := by
  simp only [execOnePortRound, roundZeroSpec, circulantTopology_sendTo, circulantTopology_recvFrom]
  split_ifs <;> simp

/-- Operator-count increment in `inclusiveExScanSpec` is at most `2` per processor. -/
theorem execOnePortRound_inclusiveExScan_opCount_le {p s : ℕ} {α : Type*} [Semigroup α]
    (V : Fin p → α) (st : ScanState p α) (r : Fin p) :
    (execOnePortRound (inclusiveExScanSpec p s α) V st).opCount r ≤ st.opCount r + 2 := by
  simp only [execOnePortRound, inclusiveExScanSpec, circulantTopology_sendTo,
    circulantTopology_recvFrom, Nat.zero_add, Nat.zero_le, true_and]
  have hsend : (match (if h : r.1 + s < p then some (⟨r.1 + s, h⟩ : Fin p) else none)
      with
      | some _ => (if r.1 = 0 then (some (V r), 0)
          else match st.buf r with | some wv => (some (wv * V r), 1) | none => (none, 0)).2
      | none => 0) ≤ 1 := by
    by_cases h1 : r.1 + s < p
    · simp only [h1, ↓reduceDIte]
      by_cases h0 : r.1 = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        cases st.buf r <;> simp
    · simp [h1]
  have hrecv : (match (match (if h : s ≤ r.1 then some (⟨r.1 - s, by omega⟩ : Fin p) else none)
      with
      | some f => (if f.1 = 0 then (some (V f), 0)
          else match st.buf f with | some wv => (some (wv * V f), 1) | none => (none, 0)).1
      | none => none), st.buf r with
      | some t, some wv => (some (t * wv), 1)
      | _, _ => (st.buf r, 0)).2 ≤ 1 := by
    split <;> simp
  omega

/-- When `p ≤ 2 * s`, no processor can simultaneously send and receive in `inclusiveExScanSpec`, so
every processor performs at most `1` semigroup operator application (`main.tex:825-827`). -/
theorem execOnePortRound_inclusiveExScan_opCount_le_one {p s : ℕ} {α : Type*} [Semigroup α]
    (h2s : p ≤ 2 * s) (V : Fin p → α) (st : ScanState p α) (r : Fin p) :
    (execOnePortRound (inclusiveExScanSpec p s α) V st).opCount r ≤ st.opCount r + 1 := by
  simp only [execOnePortRound, inclusiveExScanSpec, circulantTopology_sendTo,
    circulantTopology_recvFrom, Nat.zero_add, Nat.zero_le, true_and]
  by_cases hrecvCond : s ≤ r.1
  · have hnoSend : ¬ (r.1 + s < p) := by omega
    simp only [hnoSend, ↓reduceDIte]
    have hrecv : (match (match (if h : s ≤ r.1 then some (⟨r.1 - s, by omega⟩ : Fin p) else none)
        with
        | some f => (if f.1 = 0 then (some (V f), 0)
            else match st.buf f with | some wv => (some (wv * V f), 1) | none => (none, 0)).1
        | none => none), st.buf r with
        | some t, some wv => (some (t * wv), 1)
        | _, _ => (st.buf r, 0)).2 ≤ 1 := by
      split <;> simp
    omega
  · simp only [hrecvCond, ↓reduceDIte]
    have hsend : (match (if h : r.1 + s < p then some (⟨r.1 + s, h⟩ : Fin p) else none)
        with
        | some _ => (if r.1 = 0 then (some (V r), 0)
            else match st.buf r with | some wv => (some (wv * V r), 1) | none => (none, 0)).2
        | none => 0) ≤ 1 := by
      by_cases h1 : r.1 + s < p
      · simp only [h1, ↓reduceDIte]
        by_cases h0 : r.1 = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte]
          cases st.buf r <;> simp
      · simp [h1]
    omega

/-- Operator-count increment in `exclusiveExScanSpec` is at most `1` per processor. -/
theorem execOnePortRound_exclusiveExScan_opCount_le {p s : ℕ} {α : Type*} [Semigroup α]
    (V : Fin p → α) (st : ScanState p α) (r : Fin p) :
    (execOnePortRound (exclusiveExScanSpec p s α) V st).opCount r ≤ st.opCount r + 1 := by
  simp only [execOnePortRound, exclusiveExScanSpec, circulantTopology_sendTo,
    circulantTopology_recvFrom]
  have hsend : (match (if h : 1 ≤ r.1 ∧ r.1 + s < p then some (⟨r.1 + s, h.2⟩ : Fin p) else none)
      with
      | some _ => 0
      | none => 0) = 0 := by split_ifs <;> rfl
  have hrecv : (match (match (if h : 1 + s ≤ r.1 then some (⟨r.1 - s, by omega⟩ : Fin p) else none)
      with
      | some f => st.buf f
      | none => none), st.buf r with
      | some t, some wv => (some (t * wv), 1)
      | _, _ => (st.buf r, 0)).2 ≤ 1 := by
    split <;> simp
  omega

/-- Operator-count increment in `straightDoublingSpec` is at most `1` per processor. -/
theorem execOnePortRound_straightDoubling_opCount_le {p s : ℕ} {α : Type*} [Semigroup α]
    (V : Fin p → α) (st : ScanState p α) (r : Fin p) :
    (execOnePortRound (straightDoublingSpec p s α) V st).opCount r ≤ st.opCount r + 1 := by
  simp only [execOnePortRound, straightDoublingSpec, circulantTopology_sendTo,
    circulantTopology_recvFrom, Nat.zero_add]
  have hsend : (match (if h : 0 ≤ r.1 ∧ r.1 + s < p then some (⟨r.1 + s, h.2⟩ : Fin p) else none)
      with
      | some _ => 0
      | none => 0) = 0 := by split_ifs <;> rfl
  have hrecv : (match (match (if h : s ≤ r.1 then some (⟨r.1 - s, by omega⟩ : Fin p) else none)
      with
      | some f => st.buf f
      | none => none), st.buf r with
      | some t, some wv => (some (t * wv), 1)
      | _, _ => (st.buf r, 0)).2 ≤ 1 := by
    split <;> simp
  omega

/-- Preservation of the inclusive-phase exclusive-scan invariant
`W_r = ⊕_{i = max(0, r - s + 1)}^{r - 1} V_i` under `inclusiveExScanSpec` with skip `s ≥ 2`.
After the round, the invariant holds with span `2 * s` (`main.tex:344, 392-399, 728-738`). -/
theorem execOnePortRound_inclusiveExScan_inv {p s : ℕ} {α : Type*} [Semigroup α]
    (hs : 2 ≤ s) (V : Fin p → α) (st : ScanState p α)
    (hinv : ∀ r : Fin p, (hr : 0 < r.1) →
      st.buf r = some (rangeProd V (r.1 + 1 - s) (r.1 - 1) (by omega) (by omega))) :
    ∀ r : Fin p, (hr : 0 < r.1) →
      (execOnePortRound (inclusiveExScanSpec p s α) V st).buf r =
        some (rangeProd V (r.1 + 1 - 2 * s) (r.1 - 1) (by omega) (by omega)) := by
  intro r hr
  simp only [execOnePortRound, inclusiveExScanSpec, circulantTopology_recvFrom, Nat.zero_add]
  by_cases hrs : s ≤ r.1
  · simp only [hrs, ↓reduceDIte]
    have hrw := hinv r hr
    by_cases hfz : r.1 - s = 0
    · simp only [hfz, ↓reduceIte, hrw]
      congr 1
      have hV0 : V ⟨0, by omega⟩ =
          rangeProd V (r.1 + 1 - 2 * s) 0 (by omega) (by omega) := by
        have hlo : r.1 + 1 - 2 * s = 0 := by omega
        rw [rangeProd_congr_bounds V hlo rfl (by omega) (by omega) le_rfl (by omega),
          rangeProd_self]
      rw [hV0]
      have hlo2 : r.1 + 1 - s = 0 + 1 := by omega
      rw [rangeProd_congr_bounds V hlo2 rfl (by omega) (by omega) (by omega) (by omega)]
      exact rangeProd_append V (by omega) (by omega) (by omega)
    · have hfpos : 0 < r.1 - s := by omega
      have hfw := hinv ⟨r.1 - s, by omega⟩ hfpos
      simp only [hfz, ↓reduceIte, hfw, hrw]
      congr 1
      have h1 : rangeProd V (r.1 - s + 1 - s) (r.1 - s - 1) (by omega) (by omega) *
          V ⟨r.1 - s, by omega⟩ =
          rangeProd V (r.1 + 1 - 2 * s) (r.1 - s) (by omega) (by omega) := by
        have hlo : r.1 - s + 1 - s = r.1 + 1 - 2 * s := by omega
        have hhi : r.1 - s = (r.1 - s - 1) + 1 := by omega
        have hV : V ⟨r.1 - s, by omega⟩ = V ⟨(r.1 - s - 1) + 1, by omega⟩ :=
          congrArg V (Fin.ext hhi)
        rw [rangeProd_congr_bounds V hlo rfl (by omega) (by omega) (by omega) (by omega), hV,
          ← rangeProd_succ V (by omega) (by omega)]
        exact rangeProd_congr_bounds V rfl hhi.symm (by omega) (by omega) (by omega) (by omega)
      rw [h1]
      have hlo2 : r.1 + 1 - s = (r.1 - s) + 1 := by omega
      rw [rangeProd_congr_bounds V hlo2 rfl (by omega) (by omega) (by omega) (by omega)]
      exact rangeProd_append V (by omega) (by omega) (by omega)
  · simp only [hrs, ↓reduceDIte]
    rw [hinv r hr]
    congr 1
    exact rangeProd_congr_bounds V (by omega) rfl (by omega) (by omega) (by omega) (by omega)

/-- Preservation of the exclusive-phase invariant `W_r = ⊕_{i = max(0, r - s)}^{r - 1} V_i` under
`exclusiveExScanSpec` with skip `s ≥ 1`. After the round, the invariant holds with span `2 * s`
(`main.tex:357, 368-373, 728-738`). -/
theorem execOnePortRound_exclusiveExScan_inv {p s : ℕ} {α : Type*} [Semigroup α]
    (hs : 1 ≤ s) (V : Fin p → α) (st : ScanState p α)
    (hinv : ∀ r : Fin p, (hr : 0 < r.1) →
      st.buf r = some (rangeProd V (r.1 - s) (r.1 - 1) (by omega) (by omega))) :
    ∀ r : Fin p, (hr : 0 < r.1) →
      (execOnePortRound (exclusiveExScanSpec p s α) V st).buf r =
        some (rangeProd V (r.1 - 2 * s) (r.1 - 1) (by omega) (by omega)) := by
  intro r hr
  simp only [execOnePortRound, exclusiveExScanSpec, circulantTopology_recvFrom]
  by_cases hrs : 1 + s ≤ r.1
  · simp only [hrs, ↓reduceDIte]
    have hfpos : 0 < r.1 - s := by omega
    have hfw := hinv ⟨r.1 - s, by omega⟩ hfpos
    have hrw := hinv r hr
    simp only [hfw, hrw]
    congr 1
    have hlo1 : r.1 - s - s = r.1 - 2 * s := by omega
    have hlo2 : r.1 - s = (r.1 - s - 1) + 1 := by omega
    rw [rangeProd_congr_bounds V hlo1 rfl (by omega) (by omega) (by omega) (by omega),
      rangeProd_congr_bounds V hlo2 rfl (by omega) (by omega) (by omega) (by omega)]
    exact rangeProd_append V (by omega) (by omega) (by omega)
  · simp only [hrs, ↓reduceDIte]
    rw [hinv r hr]
    congr 1
    exact rangeProd_congr_bounds V (by omega) rfl (by omega) (by omega) (by omega) (by omega)

/-- Preservation of the straight doubling inclusive-scan invariant
`W_r = ⊕_{i = max(0, r - s + 1)}^{r} V_i` under `straightDoublingSpec` with skip `s ≥ 1`
(`main.tex:325-336`). -/
theorem execOnePortRound_straightDoubling_inv {p s : ℕ} {α : Type*} [Semigroup α]
    (hs : 1 ≤ s) (V : Fin p → α) (st : ScanState p α)
    (hinv : ∀ r : Fin p,
      st.buf r = some (rangeProd V (r.1 + 1 - s) r.1 (by omega) r.2)) :
    ∀ r : Fin p,
      (execOnePortRound (straightDoublingSpec p s α) V st).buf r =
        some (rangeProd V (r.1 + 1 - 2 * s) r.1 (by omega) r.2) := by
  intro r
  simp only [execOnePortRound, straightDoublingSpec, circulantTopology_recvFrom, Nat.zero_add]
  by_cases hrs : s ≤ r.1
  · simp only [hrs, ↓reduceDIte]
    have hfw := hinv ⟨r.1 - s, by omega⟩
    have hrw := hinv r
    simp only [hfw, hrw]
    congr 1
    have hlo1 : r.1 - s + 1 - s = r.1 + 1 - 2 * s := by omega
    have hlo2 : r.1 + 1 - s = (r.1 - s) + 1 := by omega
    rw [rangeProd_congr_bounds V hlo1 rfl (by omega) (by omega) (by omega) (by omega),
      rangeProd_congr_bounds V hlo2 rfl (by omega) r.2 (by omega) r.2]
    exact rangeProd_append V (by omega) (by omega) r.2
  · simp only [hrs, ↓reduceDIte]
    rw [hinv r]
    congr 1
    exact rangeProd_congr_bounds V (by omega) rfl (by omega) r.2 (by omega) r.2

/-! ### Binary Population Count (`popcnt`) -/

/-- Population count (`popcnt`): the number of set (`1`) bits in the binary representation of `n`
(`main.tex:34, 118, 237, 813`). -/
def popcnt (n : ℕ) : ℕ := n.bits.count true

@[simp]
theorem popcnt_zero : popcnt 0 = 0 := by
  simp [popcnt]

@[simp]
theorem popcnt_one : popcnt 1 = 1 := by
  simp [popcnt]

/-- Binary recurrence for `popcnt`: dividing by `2` drops the least-significant bit `n % 2`. -/
theorem popcnt_eq_div_two_add_mod (n : ℕ) : popcnt n = popcnt (n / 2) + n % 2 := by
  unfold popcnt
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h =>
    rw [Nat.bits_append_bit n b h]
    cases b
    · have hdiv : (2 * n) / 2 = n := by omega
      simp [Nat.bit_val, hdiv]
    · have hdiv : (2 * n + 1) / 2 = n := by omega
      simp [Nat.bit_val, hdiv]

/-- Shifting right by one drops the least significant bit from `popcnt`. -/
theorem popcnt_shiftRight_succ (n k : ℕ) :
    popcnt (n >>> k) = popcnt (n >>> (k + 1)) + (n >>> k) % 2 := by
  rw [Nat.shiftRight_succ]
  exact popcnt_eq_div_two_add_mod (n >>> k)

/-- Every positive integer has at least one set bit. -/
theorem popcnt_pos_of_pos {n : ℕ} (hn : 0 < n) : 0 < popcnt n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [popcnt_eq_div_two_add_mod]
    by_cases hmod : n % 2 = 1
    · omega
    · have hdiv : 0 < n / 2 := by omega
      have := ih (n / 2) (by omega) hdiv
      omega

/-- Every odd integer `n ≥ 3` has at least two set bits. -/
theorem two_le_popcnt_of_odd_of_three_le {n : ℕ} (hodd : Odd n) (h3 : 3 ≤ n) : 2 ≤ popcnt n := by
  rw [popcnt_eq_div_two_add_mod]
  have hmod : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hdiv : 0 < n / 2 := by omega
  have hpos := popcnt_pos_of_pos hdiv
  omega

/-- `popcnt n` equals the sum of the least-significant `k` bits of `n` whenever `n < 2 ^ k`. -/
theorem popcnt_eq_sum_testBit {n k : ℕ} (h : n < 2 ^ k) :
    popcnt n = ∑ i ∈ Finset.range k, if n.testBit i then 1 else 0 := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simp at h; omega
    subst hn
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ', popcnt_eq_div_two_add_mod]
    have hdiv : n / 2 < 2 ^ k := by
      rw [Nat.pow_succ] at h
      omega
    rw [ih hdiv]
    have htest0 : (if n.testBit 0 then 1 else 0) = n % 2 := by
      rw [Nat.testBit_zero]
      by_cases hmod : n % 2 = 1
      · simp [hmod]
      · have h0 : n % 2 = 0 := by omega
        simp [h0]
    rw [htest0]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.testBit_succ]

/-- `popcnt n` equals the sum of binary digits `(Nat.digits 2 n).sum`. -/
theorem popcnt_eq_digits_sum (n : ℕ) : popcnt n = (Nat.digits 2 n).sum := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [popcnt_eq_div_two_add_mod, Nat.digits_def' Nat.one_lt_two hn, List.sum_cons,
        ih (n / 2) (by omega), Nat.add_comm]

end Papers.arxiv_2604_25667
