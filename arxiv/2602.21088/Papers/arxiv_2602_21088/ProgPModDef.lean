module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Edenhofer, "A Space-space Trade-off
   for Directed st-Connectivity", arXiv:2602.21088, https://arxiv.org/abs/2602.21088. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21088.BaseQEncoding
public import Papers.arxiv_2602_21088.StackExecution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Catalytic In-Place `P^{(ℓ)}_{i, j}` Engine Definitions & Space Bounds (`ProgPModDef`)

Defines the flat base-`q` register bijection (`blocksOfRegs`, `regsOfBlocks`), the non-recursive
unwind/rewind iterative control-stack state machine (`ProgPModState`, `progPModInit`,
`progPModStep`, `progPModRun`), linear-space transition computability (`progPMod*_inSpace`), and
state-length bounds (`ProgPModBounded`, `length_encProgPModState_of_bounded`).

## Main definitions

* `Papers.arxiv_2602_21088.blocksOfRegs`, `regsOfBlocks`: bijection between `ModBlockState`
  and flat base-`q` register tuples `Fin ((r + 2) * blockLen n k) → Fin q`.
* `Papers.arxiv_2602_21088.ProgPModState`, `encProgPModState`, `progPModInit`,
  `progPModStep`, `progPModCatIdx`, `progPModCatWrite`, `progPModEdgeQuery`, `progPModDone`,
  `progPModRun`.
* `Papers.arxiv_2602_21088.ProgPModBounded`.

## Main results

* `Papers.arxiv_2602_21088.progPModInit_inSpace`, `progPModCatIdx_inSpace`,
  `progPModCatWrite_inSpace`, `progPModEdgeQuery_inSpace`, `progPModStep_inSpace`.
* `Papers.arxiv_2602_21088.length_encProgPModState_of_bounded`.
-/

public section

namespace Papers.arxiv_2602_21088

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Finset

/-! ### Part 1: Flat Register Layout Bijection (`ModBlockState` ↔ `Fin m → Fin q`) -/

theorem blockLen_pos {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) : 1 ≤ blockLen n k := by
  rw [blockLen_eq_div]
  exact (Nat.le_div_iff_mul_le hk).mpr (by omega)

theorem blockLen_le {n k : ℕ} (hk : 1 ≤ k) : blockLen n k ≤ n := by
  rw [blockLen_eq_div]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.div_eq_of_lt (show k - 1 < k by omega)]
  · have h1 : n + k - 1 < (n + 1) * k := by
      have : n ≤ n * k := Nat.le_mul_of_pos_right n hk
      rw [Nat.add_one_mul]; omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hk).mpr h1)

theorem regIdx_lt {r blk b slot : ℕ} (hb : b < r + 2) (hs : slot < blk) :
    b * blk + slot < (r + 2) * blk := by
  calc b * blk + slot < b * blk + blk := Nat.add_lt_add_left hs _
    _ = (b + 1) * blk := by rw [Nat.add_one_mul]
    _ ≤ (r + 2) * blk := Nat.mul_le_mul_right blk hb

/-- View a flat tuple of `(r + 2) * blockLen n k` registers in `Fin q` as a `ModBlockState`. -/
@[expose] def blocksOfRegs {r n k q : ℕ} (regs : Fin ((r + 2) * blockLen n k) → Fin q) :
    ModBlockState (r + 2) n k q :=
  fun bIdx slot =>
    ((regs ⟨bIdx.val * blockLen n k + slot.val, regIdx_lt bIdx.isLt slot.isLt⟩).val : ZMod q)

theorem blocksOfRegs_apply {r n k q : ℕ} (regs : Fin ((r + 2) * blockLen n k) → Fin q)
    (bIdx : Fin (r + 2)) (slot : Fin (blockLen n k)) :
    blocksOfRegs regs bIdx slot =
      ((regs ⟨bIdx.val * blockLen n k + slot.val, regIdx_lt bIdx.isLt slot.isLt⟩).val : ZMod q) :=
  rfl

/-- Flatten a `ModBlockState` into `(r + 2) * blockLen n k` registers in `Fin q` (`q > 0`). -/
@[expose] def regsOfBlocks {r n k q : ℕ} (hq : 0 < q) (hblk : 0 < blockLen n k)
    (st : ModBlockState (r + 2) n k q) : Fin ((r + 2) * blockLen n k) → Fin q :=
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  fun idx =>
    ⟨(st ⟨idx.val / blockLen n k, (Nat.div_lt_iff_lt_mul hblk).mpr idx.isLt⟩
        ⟨idx.val % blockLen n k, Nat.mod_lt _ hblk⟩).val,
      ZMod.val_lt _⟩

theorem regsOfBlocks_val {r n k q : ℕ} (hq : 0 < q) (hblk : 0 < blockLen n k)
    (st : ModBlockState (r + 2) n k q) (idx : Fin ((r + 2) * blockLen n k)) :
    (regsOfBlocks hq hblk st idx).val =
      (st ⟨idx.val / blockLen n k, (Nat.div_lt_iff_lt_mul hblk).mpr idx.isLt⟩
        ⟨idx.val % blockLen n k, Nat.mod_lt _ hblk⟩).val := rfl

theorem blocksOfRegs_regsOfBlocks {r n k q : ℕ} (hq : 0 < q) (hblk : 0 < blockLen n k)
    (st : ModBlockState (r + 2) n k q) :
    blocksOfRegs (regsOfBlocks hq hblk st) = st := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  funext bIdx slot
  dsimp only [blocksOfRegs, regsOfBlocks]
  have hdiv : (bIdx.val * blockLen n k + slot.val) / blockLen n k = bIdx.val := by
    rw [mul_comm, Nat.mul_add_div hblk, Nat.div_eq_of_lt slot.isLt, add_zero]
  have hmod : (bIdx.val * blockLen n k + slot.val) % blockLen n k = slot.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt slot.isLt]
  have hb : (⟨(bIdx.val * blockLen n k + slot.val) / blockLen n k,
      (Nat.div_lt_iff_lt_mul hblk).mpr (regIdx_lt bIdx.isLt slot.isLt)⟩ : Fin (r + 2)) = bIdx :=
    Fin.ext hdiv
  have hs : (⟨(bIdx.val * blockLen n k + slot.val) % blockLen n k,
      Nat.mod_lt _ hblk⟩ : Fin (blockLen n k)) = slot := Fin.ext hmod
  rw [hb, hs, ZMod.natCast_zmod_val]

theorem regsOfBlocks_blocksOfRegs {r n k q : ℕ} (hq : 0 < q) (hblk : 0 < blockLen n k)
    (regs : Fin ((r + 2) * blockLen n k) → Fin q) :
    regsOfBlocks hq hblk (blocksOfRegs regs) = regs := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  funext idx
  apply Fin.ext
  dsimp only [regsOfBlocks, blocksOfRegs]
  have hidx : (idx.val / blockLen n k) * blockLen n k + idx.val % blockLen n k = idx.val := by
    rw [mul_comm]; exact Nat.div_add_mod idx.val (blockLen n k)
  have hfin : (⟨(idx.val / blockLen n k) * blockLen n k + idx.val % blockLen n k,
      regIdx_lt ((Nat.div_lt_iff_lt_mul hblk).mpr idx.isLt) (Nat.mod_lt _ hblk)⟩ :
      Fin ((r + 2) * blockLen n k)) = idx := Fin.ext hidx
  rw [hfin, ZMod.val_natCast_of_lt (regs idx).isLt]

/-- One in-place modular register update `R[dst] ← R[dst] ± R[src] (mod q)` on `regs` corresponds
to updating `(dBlk, vSlot)` of `blocksOfRegs regs` in `ZMod q`. -/
theorem blocksOfRegs_update_reg {r n k q dBlk sBlk vSlot uSlot : ℕ} (hq : 0 < q)
    (hd : dBlk < r + 2) (hs : sBlk < r + 2) (hv : vSlot < blockLen n k) (hu : uSlot < blockLen n k)
    (isAdd : Bool) (regs : Fin ((r + 2) * blockLen n k) → Fin q) :
    let blk := blockLen n k
    let dst := dBlk * blk + vSlot
    let src := sBlk * blk + uSlot
    let regs' : Fin ((r + 2) * blk) → Fin q := fun j =>
      if j.val = dst then
        ⟨if !isAdd then ((regs j).val + q - (regs ⟨src, regIdx_lt hs hu⟩).val) % q
         else ((regs j).val + (regs ⟨src, regIdx_lt hs hu⟩).val) % q,
         by split_ifs <;> exact Nat.mod_lt _ hq⟩
      else regs j
    blocksOfRegs regs' = fun b lam =>
      if b.val = dBlk ∧ lam.val = vSlot then
        blocksOfRegs regs b lam +
          (if isAdd then (1 : ZMod q) else -1) * blocksOfRegs regs ⟨sBlk, hs⟩ ⟨uSlot, hu⟩
      else blocksOfRegs regs b lam := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  funext b lam
  dsimp only [blocksOfRegs]
  have hblk : 0 < blockLen n k := lt_of_le_of_lt (Nat.zero_le _) hv
  have hiff : b.val * blockLen n k + lam.val = dBlk * blockLen n k + vSlot ↔
      b.val = dBlk ∧ lam.val = vSlot := by
    constructor
    · intro h
      have hdiv := congrArg (· / blockLen n k) h
      have hmod := congrArg (· % blockLen n k) h
      rw [mul_comm b.val, mul_comm dBlk, Nat.mul_add_div hblk, Nat.mul_add_div hblk,
        Nat.div_eq_of_lt lam.isLt, Nat.div_eq_of_lt hv, add_zero, add_zero] at hdiv
      rw [mul_comm b.val, mul_comm dBlk, Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt lam.isLt, Nat.mod_eq_of_lt hv] at hmod
      exact ⟨hdiv, hmod⟩
    · rintro ⟨rfl, rfl⟩; rfl
  by_cases h : b.val = dBlk ∧ lam.val = vSlot
  · have h' : b.val * blockLen n k + lam.val = dBlk * blockLen n k + vSlot := hiff.mpr h
    have hfin : (⟨b.val * blockLen n k + lam.val, regIdx_lt b.isLt lam.isLt⟩ :
        Fin ((r + 2) * blockLen n k)) = ⟨dBlk * blockLen n k + vSlot, regIdx_lt hd hv⟩ :=
      Fin.ext h'
    rw [ite_eq_left h', ite_eq_left h, hfin]
    set a := (regs ⟨dBlk * blockLen n k + vSlot, regIdx_lt hd hv⟩).val
    set c := (regs ⟨sBlk * blockLen n k + uSlot, regIdx_lt hs hu⟩).val
    have hc : c < q := (regs ⟨sBlk * blockLen n k + uSlot, regIdx_lt hs hu⟩).isLt
    cases isAdd
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
      rw [ZMod.natCast_mod, Nat.cast_sub (by omega : c ≤ a + q), Nat.cast_add,
        ZMod.natCast_self, add_zero, sub_eq_add_neg]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [ZMod.natCast_mod, Nat.cast_add]
  · have h' : b.val * blockLen n k + lam.val ≠ dBlk * blockLen n k + vSlot := fun heq =>
      h (hiff.mp heq)
    rw [ite_eq_right h', ite_eq_right h]

/-- Every `RegUpdate` emitted by `progTrace` from valid distinct root blocks satisfies
`op.srcBlk ≠ op.dstBlk`, `op.srcBlk < m`, and `op.dstBlk < m`. -/
theorem progTrace_valid {k m : ℕ} (isAdd : Bool) (ℓ i j uBlk vBlk r : ℕ)
    (huv : uBlk ≠ vBlk) (hu : uBlk < m) (hv : vBlk < m) (hm : r + 2 ≤ m)
    (hdisj : ∀ idx < r, idx + 2 ≠ uBlk ∧ idx + 2 ≠ vBlk) :
    ∀ op ∈ progTrace k isAdd ℓ i j uBlk vBlk r,
      op.srcBlk ≠ op.dstBlk ∧ op.srcBlk < m ∧ op.dstBlk < m := by
  induction ℓ using Nat.strongRecOn generalizing isAdd i j uBlk vBlk r with
  | ind ℓ ih =>
    match ℓ with
    | 0 => intro op hop; simp [progTrace_zero] at hop
    | 1 =>
      intro op hop; simp only [progTrace_one, List.mem_singleton] at hop
      subst hop; exact ⟨huv, hu, hv⟩
    | ℓ' + 2 =>
      intro op hop
      rw [progTrace_succ_succ] at hop
      by_cases hr : 0 < r
      · simp only [hr, ↓reduceIte, List.mem_flatMap, List.mem_range, List.mem_append] at hop
        obtain ⟨mid, _, (h1 | h2) | h3⟩ := hop
        · exact ih (ceilHalf (ℓ' + 2)) (ceilHalf_lt (by omega)) true i mid uBlk (r + 1) (r - 1)
            (by have := (hdisj (r - 1) (by omega)).1; omega) hu (by omega) (by omega)
            (fun idx hidx => ⟨(hdisj idx (by omega)).1, by omega⟩) op h1
        · exact ih (floorHalf (ℓ' + 2)) (floorHalf_lt (by omega)) isAdd mid j (r + 1) vBlk (r - 1)
            (by have := (hdisj (r - 1) (by omega)).2; omega) (by omega) hv (by omega)
            (fun idx hidx => ⟨by omega, (hdisj idx (by omega)).2⟩) op h2
        · exact ih (ceilHalf (ℓ' + 2)) (ceilHalf_lt (by omega)) false i mid uBlk (r + 1) (r - 1)
            (by have := (hdisj (r - 1) (by omega)).1; omega) hu (by omega) (by omega)
            (fun idx hidx => ⟨(hdisj idx (by omega)).1, by omega⟩) op h3
      · simp only [hr, ↓reduceIte, List.not_mem_nil] at hop

/-! ### Part 2: Non-Recursive Stack Micro-Stepper (`ProgPModState`) -/

/-- Raw stack frame `(stage, mid)` with `stage < 3` and `mid < k`. -/
abbrev RawFrame := ℕ × ℕ

/-- Binary encoding of a raw stack frame. -/
@[expose] def encRawFrame : RawFrame ↪ List Bool := encPair encNat encNat

/-- Raw stack of frames, stored innermost-first. -/
abbrev RawStack := List RawFrame

/-- Binary encoding of `RawStack`. -/
@[expose] def encRawStack : RawStack ↪ List Bool := encList encRawFrame

/-- Encode typed `StackFrame`s as `RawStack`. -/
@[expose] def encodeFrames (fs : List StackFrame) : RawStack :=
  fs.map fun f => (f.stage.val, f.mid)

theorem encodeFrames_eq_map (fs : List StackFrame) :
    encodeFrames fs = fs.map fun f => (f.stage.val, f.mid) := rfl

theorem encodeFrames_nil : encodeFrames [] = [] := rfl

theorem encodeFrames_cons (f : StackFrame) (rest : List StackFrame) :
    encodeFrames (f :: rest) = (f.stage.val, f.mid) :: encodeFrames rest := rfl

theorem length_encodeFrames (fs : List StackFrame) : (encodeFrames fs).length = fs.length :=
  List.length_map _

/-- Constant root parameters of `ProgPModState`:
`((n, s, t, ℓ, k, q), (r, blk, B, rootAdd))`. -/
abbrev ProgParams := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × Bool)

/-- Binary encoding of `ProgParams`. -/
@[expose] def encProgParams : ProgParams ↪ List Bool :=
  encPair encNat6 (encPair encNat (encPair encNat (encPair encNat encBool)))

/-- Active recursive call tuple `((curLen, curI, curJ, curU, curV, curR), curAdd)`. -/
abbrev ProgCur := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × Bool

/-- Binary encoding of `ProgCur`. -/
@[expose] def encProgCur : ProgCur ↪ List Bool := encPair encNat6 encBool

/-- Control counters `((sub, vSlot, uSlot), (desc, done))` of `ProgPModState`. -/
abbrev ProgCtrl := (ℕ × ℕ × ℕ) × (Bool × Bool)

/-- Binary encoding of `ProgCtrl`. -/
@[expose] def encProgCtrl : ProgCtrl ↪ List Bool :=
  encPair encNat3 (encPair encBool encBool)

/-- Full state of the catalytic in-place `progPModSigned` execution engine:
`(params, (ctrl, cur), (frames, rev), opSt)`. -/
abbrev ProgPModState :=
  ProgParams × (ProgCtrl × ProgCur) × (RawStack × RawStack) × BaseQOpState

/-- Binary encoding of `ProgPModState`. -/
@[expose] def encProgPModState : ProgPModState ↪ List Bool :=
  encPair encProgParams
    (encPair (encPair encProgCtrl encProgCur)
      (encPair (encPair encRawStack encRawStack) encBaseQOpState))

/-- One bottom-up step of `evalControlPath` on `ProgCur` and `RawFrame`. -/
@[expose] def evalFrameStep (cur : ProgCur) (f : RawFrame) : ProgCur :=
  let ((ℓ, i, j, uBlk, vBlk, r), isAdd) := cur
  let (st, mid) := f
  let wTop := r + 1
  if st = 0 then ((ceilHalf ℓ, i, mid, uBlk, wTop, r - 1), true)
  else if st = 1 then ((floorHalf ℓ, mid, j, wTop, vBlk, r - 1), isAdd)
  else ((ceilHalf ℓ, i, mid, uBlk, wTop, r - 1), false)

theorem evalFrameStep_eq (cur : ProgCur) (f : RawFrame) :
    evalFrameStep cur f =
      let ((ℓ, i, j, uBlk, vBlk, r), isAdd) := cur
      let (st, mid) := f
      if st = 0 then ((ceilHalf ℓ, i, mid, uBlk, r + 1, r - 1), true)
      else if st = 1 then ((floorHalf ℓ, mid, j, r + 1, vBlk, r - 1), isAdd)
      else ((ceilHalf ℓ, i, mid, uBlk, r + 1, r - 1), false) := rfl

theorem foldl_evalFrameStep_eq_evalControlPath (rootAdd : Bool)
    (rootLen rootI rootJ rootU rootV rootR : ℕ) (fs : List StackFrame) :
    (encodeFrames fs).reverse.foldl evalFrameStep
        ((rootLen, rootI, rootJ, rootU, rootV, rootR), rootAdd) =
      let (isAdd, ℓ, i, j, uBlk, vBlk, r) :=
        evalControlPath rootAdd rootLen rootI rootJ rootU rootV rootR fs
      ((ℓ, i, j, uBlk, vBlk, r), isAdd) := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    simp only [encodeFrames, List.map_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    change evalFrameStep
      ((encodeFrames rest).reverse.foldl evalFrameStep
        ((rootLen, rootI, rootJ, rootU, rootV, rootR), rootAdd)) (f.stage.val, f.mid) = _
    rw [ih, evalControlPath_cons]
    dsimp only [evalFrameStep]
    rcases f with ⟨⟨st, hst⟩, mid⟩
    match st with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => omega

/-- Initialize `ProgPModState` to execute `progPModSigned` from root
`(n, s, t, ℓ, k, q, r, blk, B, rootAdd)`. -/
@[expose] def progPModInit (n s t ℓ k q r blk B : ℕ) (rootAdd : Bool) : ProgPModState :=
  (((n, s, t, ℓ, k, q), (r, blk, B, rootAdd)),
   (((0, 0, 0), (true, false)), ((ℓ, s, t, 0, 1, r), rootAdd)),
   (([], []), baseQOpInit 0 0 0 0 0 0 false))

theorem progPModInit_eq (n s t ℓ k q r blk B : ℕ) (rootAdd : Bool) :
    progPModInit n s t ℓ k q r blk B rootAdd =
      (((n, s, t, ℓ, k, q), (r, blk, B, rootAdd)),
       (((0, 0, 0), (true, false)), ((ℓ, s, t, 0, 1, r), rootAdd)),
       (([], []), baseQOpInit 0 0 0 0 0 0 false)) := rfl

/-- Completion flag of `ProgPModState`. -/
@[expose] def progPModDone (st : ProgPModState) : Bool :=
  st.2.1.1.2.2

theorem progPModDone_eq (st : ProgPModState) : progPModDone st = st.2.1.1.2.2 := rfl

theorem progPModDone_init (n s t ℓ k q r blk B : ℕ) (rootAdd : Bool) :
    progPModDone (progPModInit n s t ℓ k q r blk B rootAdd) = false := rfl

/-- Active catalytic bit index accessed by `ProgPModState`. -/
@[expose] def progPModCatIdx (st : ProgPModState) : ℕ :=
  if !st.2.1.1.2.2 && decide (st.2.1.1.1.1 = 4) then baseQOpCatIdx st.2.2.2 else 0

theorem progPModCatIdx_eq (st : ProgPModState) :
    progPModCatIdx st =
      if !st.2.1.1.2.2 && decide (st.2.1.1.1.1 = 4) then baseQOpCatIdx st.2.2.2 else 0 := rfl

/-- Catalytic bit written by `ProgPModState` given currently read catalytic bit `cb`. -/
@[expose] def progPModCatWrite (st : ProgPModState) (cb : Bool) : Bool :=
  if !st.2.1.1.2.2 && decide (st.2.1.1.1.1 = 4) then baseQOpCatWrite st.2.2.2 cb else cb

theorem progPModCatWrite_eq (st : ProgPModState) (cb : Bool) :
    progPModCatWrite st cb =
      if !st.2.1.1.2.2 && decide (st.2.1.1.1.1 = 4) then baseQOpCatWrite st.2.2.2 cb else cb :=
  rfl

/-- Clamped edge query `(u, v)` (`u < n`, `v < n` whenever `1 ≤ n`) issued by `ProgPModState`. -/
@[expose] def progPModEdgeQuery (st : ProgPModState) : ℕ × ℕ :=
  let ((n, _, _, _, k, _), _) := st.1
  let (_, vSlot, uSlot) := st.2.1.1.1
  let ((_, curI, curJ, _, _, _), _) := st.2.1.2
  let u := uSlot * k + curI % k
  let v := vSlot * k + curJ % k
  (if u < n then u else 0, if v < n then v else 0)

/-- One workspace transition step of `ProgPModState` given `(edgeBit, catBit)`. -/
@[expose] def progPModStep (st : ProgPModState) (edgeBit cb : Bool) : ProgPModState :=
  let P := st.1
  let ((n, s, t, ℓ, k, q), (r, blk, B, rootAdd)) := P
  let (((sub, vSlot, uSlot), (desc, done)), cur) := st.2.1
  let ((frames, rev), opSt) := st.2.2
  if done then st
  else if sub = 0 then
    if desc then
      (P, (((1, 0, 0), (true, false)), cur), ((frames, []), opSt))
    else if frames.isEmpty then
      (P, (((0, 0, 0), (false, true)), cur), (([], []), opSt))
    else
      let f := frames.headD (0, 0)
      let rest := frames.tail
      if f.1 = 0 then
        (P, (((0, 0, 0), (true, false)), cur), (((1, f.2) :: rest, []), opSt))
      else if f.1 = 1 then
        (P, (((0, 0, 0), (true, false)), cur), (((2, f.2) :: rest, []), opSt))
      else if f.2 + 1 < k then
        (P, (((0, 0, 0), (true, false)), cur), (((0, f.2 + 1) :: rest, []), opSt))
      else
        (P, (((0, 0, 0), (false, false)), cur), ((rest, []), opSt))
  else if sub = 1 then
    if frames.isEmpty then
      (P, (((2, 0, 0), (true, false)), ((ℓ, s, t, 0, 1, r), rootAdd)), (([], rev), opSt))
    else
      (P, (((1, 0, 0), (true, false)), cur), ((frames.tail, frames.headD (0, 0) :: rev), opSt))
  else if sub = 2 then
    if rev.isEmpty then
      let ((curLen, curI, curJ, curU, curV, curR), curAdd) := cur
      if curLen = 0 then
        (P, (((0, 0, 0), (false, false)), cur), ((frames, []), opSt))
      else if curLen = 1 then
        (P, (((3, 0, 0), (false, false)), ((curLen, curI, curJ, curU, curV, curR), curAdd)),
          ((frames, []), opSt))
      else if 0 < curR ∧ 0 < k then
        (P, (((0, 0, 0), (true, false)), cur), (((0, 0) :: frames, []), opSt))
      else
        (P, (((0, 0, 0), (false, false)), cur), ((frames, []), opSt))
    else
      let f := rev.headD (0, 0)
      (P, (((2, 0, 0), (true, false)), evalFrameStep cur f), ((f :: frames, rev.tail), opSt))
  else if sub = 3 then
    let ((_, curI, curJ, curU, curV, _), curAdd) := cur
    let u := uSlot * k + curI % k
    let v := vSlot * k + curJ % k
    if u < n ∧ v < n ∧ edgeBit = true then
      (P, (((4, vSlot, uSlot), (false, false)), cur),
        ((frames, []), baseQOpInit q B 2 (curV * blk + vSlot) (curU * blk + uSlot) 0 (!curAdd)))
    else if uSlot + 1 < blk then
      (P, (((3, vSlot, uSlot + 1), (false, false)), cur), ((frames, []), opSt))
    else if vSlot + 1 < blk then
      (P, (((3, vSlot + 1, 0), (false, false)), cur), ((frames, []), opSt))
    else
      (P, (((0, 0, 0), (false, false)), cur), ((frames, []), opSt))
  else
    let op' := baseQOpStep opSt cb
    if baseQOpDone op' then
      if uSlot + 1 < blk then
        (P, (((3, vSlot, uSlot + 1), (false, false)), cur), ((frames, []), op'))
      else if vSlot + 1 < blk then
        (P, (((3, vSlot + 1, 0), (false, false)), cur), ((frames, []), op'))
      else
        (P, (((0, 0, 0), (false, false)), cur), ((frames, []), op'))
    else
      (P, (((4, vSlot, uSlot), (false, false)), cur), ((frames, []), op'))

theorem progPModStep_of_done {st : ProgPModState} (h : progPModDone st = true) (eb cb : Bool) :
    progPModStep st eb cb = st := by
  rcases st with ⟨P, ⟨⟨c1, ⟨desc, done⟩⟩, cur⟩, ⟨fr, opSt⟩⟩
  simp [progPModDone] at h
  simp [progPModStep, h]

theorem progPModStep_eq (st : ProgPModState) (edgeBit cb : Bool) :
    progPModStep st edgeBit cb =
      let P := st.1
      let ((n, s, t, ℓ, k, q), (r, blk, B, rootAdd)) := P
      let (((sub, vSlot, uSlot), (desc, done)), cur) := st.2.1
      let ((frames, rev), opSt) := st.2.2
      if done then st
      else if sub = 0 then
        if desc then
          (P, (((1, 0, 0), (true, false)), cur), ((frames, []), opSt))
        else if frames.isEmpty then
          (P, (((0, 0, 0), (false, true)), cur), (([], []), opSt))
        else
          let f := frames.headD (0, 0)
          let rest := frames.tail
          if f.1 = 0 then
            (P, (((0, 0, 0), (true, false)), cur), (((1, f.2) :: rest, []), opSt))
          else if f.1 = 1 then
            (P, (((0, 0, 0), (true, false)), cur), (((2, f.2) :: rest, []), opSt))
          else if f.2 + 1 < k then
            (P, (((0, 0, 0), (true, false)), cur), (((0, f.2 + 1) :: rest, []), opSt))
          else
            (P, (((0, 0, 0), (false, false)), cur), ((rest, []), opSt))
      else if sub = 1 then
        if frames.isEmpty then
          (P, (((2, 0, 0), (true, false)), ((ℓ, s, t, 0, 1, r), rootAdd)), (([], rev), opSt))
        else
          (P, (((1, 0, 0), (true, false)), cur), ((frames.tail, frames.headD (0, 0) :: rev), opSt))
      else if sub = 2 then
        if rev.isEmpty then
          let ((curLen, curI, curJ, curU, curV, curR), curAdd) := cur
          if curLen = 0 then
            (P, (((0, 0, 0), (false, false)), cur), ((frames, []), opSt))
          else if curLen = 1 then
            (P, (((3, 0, 0), (false, false)), ((curLen, curI, curJ, curU, curV, curR), curAdd)),
              ((frames, []), opSt))
          else if 0 < curR ∧ 0 < k then
            (P, (((0, 0, 0), (true, false)), cur), (((0, 0) :: frames, []), opSt))
          else
            (P, (((0, 0, 0), (false, false)), cur), ((frames, []), opSt))
        else
          let f := rev.headD (0, 0)
          (P, (((2, 0, 0), (true, false)), evalFrameStep cur f), ((f :: frames, rev.tail), opSt))
      else if sub = 3 then
        let ((_, curI, curJ, curU, curV, _), curAdd) := cur
        let u := uSlot * k + curI % k
        let v := vSlot * k + curJ % k
        if u < n ∧ v < n ∧ edgeBit = true then
          (P, (((4, vSlot, uSlot), (false, false)), cur),
            ((frames, []),
              baseQOpInit q B 2 (curV * blk + vSlot) (curU * blk + uSlot) 0 (!curAdd)))
        else if uSlot + 1 < blk then
          (P, (((3, vSlot, uSlot + 1), (false, false)), cur), ((frames, []), opSt))
        else if vSlot + 1 < blk then
          (P, (((3, vSlot + 1, 0), (false, false)), cur), ((frames, []), opSt))
        else
          (P, (((0, 0, 0), (false, false)), cur), ((frames, []), opSt))
      else
        let op' := baseQOpStep opSt cb
        if baseQOpDone op' then
          if uSlot + 1 < blk then
            (P, (((3, vSlot, uSlot + 1), (false, false)), cur), ((frames, []), op'))
          else if vSlot + 1 < blk then
            (P, (((3, vSlot + 1, 0), (false, false)), cur), ((frames, []), op'))
          else
            (P, (((0, 0, 0), (false, false)), cur), ((frames, []), op'))
        else
          (P, (((4, vSlot, uSlot), (false, false)), cur), ((frames, []), op')) := rfl

/-- Single joint `(state, cat)` transition step of `ProgPModState` against an edge oracle `edge`. -/
@[expose] def progPModStepCfg (edge : ℕ → ℕ → Bool) (cfg : ProgPModState × (ℤ → Bool)) :
    ProgPModState × (ℤ → Bool) :=
  if progPModDone cfg.1 then cfg
  else
    let q := progPModEdgeQuery cfg.1
    let idx := progPModCatIdx cfg.1
    let cb := cfg.2 (idx : ℤ)
    (progPModStep cfg.1 (edge q.1 q.2) cb,
      Function.update cfg.2 (idx : ℤ) (progPModCatWrite cfg.1 cb))

theorem progPModStepCfg_of_not_done (edge : ℕ → ℕ → Bool) {cfg : ProgPModState × (ℤ → Bool)}
    (h : progPModDone cfg.1 = false) :
    progPModStepCfg edge cfg =
      (progPModStep cfg.1 (edge (progPModEdgeQuery cfg.1).1 (progPModEdgeQuery cfg.1).2)
        (cfg.2 (progPModCatIdx cfg.1 : ℤ)),
       Function.update cfg.2 (progPModCatIdx cfg.1 : ℤ)
         (progPModCatWrite cfg.1 (cfg.2 (progPModCatIdx cfg.1 : ℤ)))) := by
  simp [progPModStepCfg, h]

/-- Joint `(state, cat)` run of `ProgPModState` for `t` steps. -/
@[expose] def progPModRun (edge : ℕ → ℕ → Bool) (st : ProgPModState) (cat : ℤ → Bool) (t : ℕ) :
    ProgPModState × (ℤ → Bool) :=
  (progPModStepCfg edge)^[t] (st, cat)

theorem progPModRun_zero (edge : ℕ → ℕ → Bool) (st : ProgPModState) (cat : ℤ → Bool) :
    progPModRun edge st cat 0 = (st, cat) := rfl

theorem progPModRun_one (edge : ℕ → ℕ → Bool) (st : ProgPModState) (cat : ℤ → Bool) :
    progPModRun edge st cat 1 = progPModStepCfg edge (st, cat) := rfl

theorem progPModRun_succ (edge : ℕ → ℕ → Bool) (st : ProgPModState) (cat : ℤ → Bool) (t : ℕ) :
    progPModRun edge st cat (t + 1) = progPModStepCfg edge (progPModRun edge st cat t) :=
  Function.iterate_succ_apply' _ _ _

theorem progPModRun_add (edge : ℕ → ℕ → Bool) (st : ProgPModState) (cat : ℤ → Bool) (a b : ℕ) :
    progPModRun edge st cat (a + b) =
      progPModRun edge (progPModRun edge st cat a).1 (progPModRun edge st cat a).2 b := by
  unfold progPModRun; rw [add_comm, Function.iterate_add_apply]

/-! ### Part 3: Linear-Space Computability of `ProgPModState` Transitions -/

theorem progPModInit_inSpace :
    ComputableInSpace
      (fun p : ProgParams =>
        progPModInit p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2
          p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      encProgParams encProgPModState fun p => (encProgParams p).length := by
  have hP := inSpace_id encProgParams
  have h1 := fst' hP; have h2 := snd' hP
  have hs := fst' (snd' h1); have ht := fst' (snd' (snd' h1))
  have hℓ := fst' (snd' (snd' (snd' h1)))
  have hr := fst' h2; have hra := snd' (snd' (snd' h2))
  have hctrl : ComputableInSpace
      (fun _ : ProgParams => (((0, 0, 0), (true, false)) : ProgCtrl))
      encProgParams encProgCtrl fun p => (encProgParams p).length :=
    budget_const (((0, 0, 0), (true, false)) : ProgCtrl)
  have hcur := budget_prod
    (budget_prod hℓ (budget_prod hs (budget_prod ht (budget_prod (bNatConst 0)
      (budget_prod (bNatConst 1) hr))))) hra
  have hnil : ComputableInSpace (fun _ : ProgParams => ([] : RawStack))
      encProgParams encRawStack fun p => (encProgParams p).length := budget_const []
  have hop0 : ComputableInSpace (fun _ : ProgParams => baseQOpInit 0 0 0 0 0 0 false)
      encProgParams encBaseQOpState fun p => (encProgParams p).length :=
    budget_const (baseQOpInit 0 0 0 0 0 0 false)
  exact (budget_prod hP (budget_prod (budget_prod hctrl hcur)
    (budget_prod (budget_prod hnil hnil) hop0))).of_enc_eq fun _ => rfl

theorem budget_progPModInit {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {n s t ℓ k q r blk B : α → ℕ} {rootAdd : α → Bool}
    (hn : ComputableInSpace n encIn encNat Bs) (hs : ComputableInSpace s encIn encNat Bs)
    (ht : ComputableInSpace t encIn encNat Bs) (hℓ : ComputableInSpace ℓ encIn encNat Bs)
    (hk : ComputableInSpace k encIn encNat Bs) (hq : ComputableInSpace q encIn encNat Bs)
    (hr : ComputableInSpace r encIn encNat Bs) (hblk : ComputableInSpace blk encIn encNat Bs)
    (hB : ComputableInSpace B encIn encNat Bs) (hra : ComputableInSpace rootAdd encIn encBool Bs) :
    ComputableInSpace (fun x => progPModInit (n x) (s x) (t x) (ℓ x) (k x) (q x)
      (r x) (blk x) (B x) (rootAdd x)) encIn encProgPModState Bs :=
  (budget_comp_linear progPModInit_inSpace
    (budget_prod (budget_prod hn (budget_prod hs (budget_prod ht (budget_prod hℓ
      (budget_prod hk hq))))) (budget_prod hr (budget_prod hblk (budget_prod hB hra))))).of_enc_eq
    fun _ => rfl

theorem progPModCatIdx_inSpace :
    ComputableInSpace progPModCatIdx encProgPModState encNat
      fun st => (encProgPModState st).length := by
  have hid := inSpace_id encProgPModState
  have hctrl := fst' (fst' (snd' hid))
  have hsub := fst' (fst' hctrl)
  have hdone := snd' (snd' hctrl)
  have hop := snd' (snd' (snd' hid))
  have hcond := budget_finite (encC := encBool) (fun p : Bool × Bool => !p.1 && p.2)
    (budget_prod hdone (budget_natEq hsub (bNatConst 4)))
  exact (budget_ite hcond (budget_baseQOpCatIdx hop) (bNatConst 0)).of_enc_eq fun _ => rfl

theorem budget_progPModCatIdx {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {st : α → ProgPModState} (hst : ComputableInSpace st encIn encProgPModState Bs) :
    ComputableInSpace (fun x => progPModCatIdx (st x)) encIn encNat Bs :=
  (budget_comp_linear progPModCatIdx_inSpace hst).of_enc_eq fun _ => rfl

theorem progPModCatWrite_inSpace :
    ComputableInSpace (fun p : ProgPModState × Bool => progPModCatWrite p.1 p.2)
      (encPair encProgPModState encBool) encBool
      fun p => (encPair encProgPModState encBool p).length := by
  have hst := fst encProgPModState encBool
  have hcb := snd encProgPModState encBool
  have hctrl := fst' (fst' (snd' hst))
  have hsub := fst' (fst' hctrl)
  have hdone := snd' (snd' hctrl)
  have hop := snd' (snd' (snd' hst))
  have hcond := budget_finite (encC := encBool) (fun p : Bool × Bool => !p.1 && p.2)
    (budget_prod hdone (budget_natEq hsub (bNatConst 4)))
  exact (budget_ite hcond (budget_baseQOpCatWrite hop hcb) hcb).of_enc_eq fun _ => rfl

theorem budget_progPModCatWrite {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {st : α → ProgPModState} {cb : α → Bool}
    (hst : ComputableInSpace st encIn encProgPModState Bs)
    (hcb : ComputableInSpace cb encIn encBool Bs) :
    ComputableInSpace (fun x => progPModCatWrite (st x) (cb x)) encIn encBool Bs :=
  (budget_comp_linear (g := fun p : ProgPModState × Bool => progPModCatWrite p.1 p.2)
    progPModCatWrite_inSpace (budget_prod hst hcb)).of_enc_eq fun _ => rfl

theorem progPModEdgeQuery_inSpace :
    ComputableInSpace progPModEdgeQuery encProgPModState encNat2
      fun st => (encProgPModState st).length := by
  have hid := inSpace_id encProgPModState
  have hP1 := fst' (fst' hid)
  have hn := fst' hP1
  have hk := fst' (snd' (snd' (snd' (snd' hP1))))
  have hctrl1 := fst' (fst' (fst' (snd' hid)))
  have hvSlot := fst' (snd' hctrl1); have huSlot := snd' (snd' hctrl1)
  have hcur1 := fst' (snd' (fst' (snd' hid)))
  have hcurI := fst' (snd' hcur1); have hcurJ := fst' (snd' (snd' hcur1))
  have hu := budget_natAdd (budget_natMul huSlot hk) (budget_natMod hcurI hk)
  have hv := budget_natAdd (budget_natMul hvSlot hk) (budget_natMod hcurJ hk)
  exact (budget_prod (budget_ite (budget_natLt hu hn) hu (bNatConst 0))
    (budget_ite (budget_natLt hv hn) hv (bNatConst 0))).of_enc_eq fun st => by
      simp only [progPModEdgeQuery, id, decide_eq_true_eq]

theorem budget_progPModEdgeQuery {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {st : α → ProgPModState} (hst : ComputableInSpace st encIn encProgPModState Bs) :
    ComputableInSpace (fun x => progPModEdgeQuery (st x)) encIn encNat2 Bs :=
  (budget_comp_linear progPModEdgeQuery_inSpace hst).of_enc_eq fun _ => rfl

theorem progPModStep_inSpace :
    ComputableInSpace (fun p : ProgPModState × Bool × Bool => progPModStep p.1 p.2.1 p.2.2)
      (encPair encProgPModState (encPair encBool encBool)) encProgPModState
      fun p => (encPair encProgPModState (encPair encBool encBool) p).length := by
  let encIn := encPair encProgPModState (encPair encBool encBool)
  have hst := fst encProgPModState (encPair encBool encBool)
  have hbits := snd encProgPModState (encPair encBool encBool)
  have heb := fst' hbits; have hcb := snd' hbits
  have hP := fst' hst; have hP1 := fst' hP; have hP2 := snd' hP
  have hn := fst' hP1; have hs := fst' (snd' hP1); have ht := fst' (snd' (snd' hP1))
  have hℓ := fst' (snd' (snd' (snd' hP1))); have hk := fst' (snd' (snd' (snd' (snd' hP1))))
  have hq := snd' (snd' (snd' (snd' (snd' hP1))))
  have hr := fst' hP2; have hblk := fst' (snd' hP2); have hB := fst' (snd' (snd' hP2))
  have hra := snd' (snd' (snd' hP2))
  have h21 := fst' (snd' hst); have h22 := snd' (snd' hst)
  have hctrl := fst' h21; have hcur := snd' h21
  have hsub := fst' (fst' hctrl); have hvSlot := fst' (snd' (fst' hctrl))
  have huSlot := snd' (snd' (fst' hctrl))
  have hdesc := fst' (snd' hctrl); have hdone := snd' (snd' hctrl)
  have hcur1 := fst' hcur; have hcurAdd := snd' hcur
  have hcurLen := fst' hcur1; have hcurI := fst' (snd' hcur1)
  have hcurJ := fst' (snd' (snd' hcur1)); have hcurU := fst' (snd' (snd' (snd' hcur1)))
  have hcurV := fst' (snd' (snd' (snd' (snd' hcur1))))
  have hcurR := snd' (snd' (snd' (snd' (snd' hcur1))))
  have hstacks := fst' h22; have hop := snd' h22
  have hfr := fst' hstacks; have hrev := snd' hstacks
  have hnil : ComputableInSpace (fun _ : ProgPModState × Bool × Bool => ([] : RawStack))
      encIn encRawStack fun p => (encIn p).length := budget_const []
  have hmk (csub cv cu : ProgPModState × Bool × Bool → ℕ)
      (cdesc cdone : ProgPModState × Bool × Bool → Bool)
      (ccur : ProgPModState × Bool × Bool → ProgCur)
      (cfr crev : ProgPModState × Bool × Bool → RawStack)
      (cop : ProgPModState × Bool × Bool → BaseQOpState)
      (isub : ComputableInSpace csub encIn encNat fun p => (encIn p).length)
      (iv : ComputableInSpace cv encIn encNat fun p => (encIn p).length)
      (iu : ComputableInSpace cu encIn encNat fun p => (encIn p).length)
      (idesc : ComputableInSpace cdesc encIn encBool fun p => (encIn p).length)
      (idone : ComputableInSpace cdone encIn encBool fun p => (encIn p).length)
      (icur : ComputableInSpace ccur encIn encProgCur fun p => (encIn p).length)
      (ifr : ComputableInSpace cfr encIn encRawStack fun p => (encIn p).length)
      (irev : ComputableInSpace crev encIn encRawStack fun p => (encIn p).length)
      (iop : ComputableInSpace cop encIn encBaseQOpState fun p => (encIn p).length) :=
    budget_prod hP (budget_prod
      (budget_prod (budget_prod (budget_prod isub (budget_prod iv iu))
        (budget_prod idesc idone)) icur)
      (budget_prod (budget_prod ifr irev) iop))
  -- sub = 0
  have hfrEmpty := budget_isEmpty hfr
  have hfHead := budget_headD (0, 0) hfr
  have hfTail := budget_tail hfr
  have hf1 := fst' hfHead; have hf2 := snd' hfHead
  have hbr0Desc := hmk _ _ _ _ _ _ _ _ _ (bNatConst 1) (bNatConst 0) (bNatConst 0)
    (bBoolConst true) (bBoolConst false) hcur hfr hnil hop
  have hbr0Done := hmk _ _ _ _ _ _ _ _ _ (bNatConst 0) (bNatConst 0) (bNatConst 0)
    (bBoolConst false) (bBoolConst true) hcur hnil hnil hop
  have hbr0St0 := hmk _ _ _ _ _ _ _ _ _ (bNatConst 0) (bNatConst 0) (bNatConst 0)
    (bBoolConst true) (bBoolConst false) hcur (budget_cons (budget_prod (bNatConst 1) hf2) hfTail)
    hnil hop
  have hbr0St1 := hmk _ _ _ _ _ _ _ _ _ (bNatConst 0) (bNatConst 0) (bNatConst 0)
    (bBoolConst true) (bBoolConst false) hcur (budget_cons (budget_prod (bNatConst 2) hf2) hfTail)
    hnil hop
  have hbr0NextM := hmk _ _ _ _ _ _ _ _ _ (bNatConst 0) (bNatConst 0) (bNatConst 0)
    (bBoolConst true) (bBoolConst false) hcur
    (budget_cons (budget_prod (bNatConst 0) (budget_natSucc hf2)) hfTail) hnil hop
  have hbr0Pop := hmk _ _ _ _ _ _ _ _ _ (bNatConst 0) (bNatConst 0) (bNatConst 0)
    (bBoolConst false) (bBoolConst false) hcur hfTail hnil hop
  have hsub0 := budget_ite hdesc hbr0Desc
    (budget_ite hfrEmpty hbr0Done
      (budget_ite (budget_natEq hf1 (bNatConst 0)) hbr0St0
        (budget_ite (budget_natEq hf1 (bNatConst 1)) hbr0St1
          (budget_ite (budget_natLt (budget_natSucc hf2) hk) hbr0NextM hbr0Pop))))
  -- sub = 1
  have hcurRoot := budget_prod
    (budget_prod hℓ (budget_prod hs (budget_prod ht (budget_prod (bNatConst 0)
      (budget_prod (bNatConst 1) hr))))) hra
  have hbr1Empty := hmk _ _ _ _ _ _ _ _ _ (bNatConst 2) (bNatConst 0) (bNatConst 0)
    (bBoolConst true) (bBoolConst false) hcurRoot hnil hrev hop
  have hbr1Move := hmk _ _ _ _ _ _ _ _ _ (bNatConst 1) (bNatConst 0) (bNatConst 0)
    (bBoolConst true) (bBoolConst false) hcur hfTail (budget_cons hfHead hrev) hop
  have hsub1 := budget_ite hfrEmpty hbr1Empty hbr1Move
  -- sub = 2
  have hrevEmpty := budget_isEmpty hrev
  have hrHead := budget_headD (0, 0) hrev
  have hrTail := budget_tail hrev
  have hr1 := fst' hrHead; have hr2 := snd' hrHead
  have hceil := budget_natDiv (budget_natSucc hcurLen) (bNatConst 2)
  have hfloor := budget_natDiv hcurLen (bNatConst 2)
  have hwTop := budget_natSucc hcurR; have hrPred := budget_natPred hcurR
  have hcurS0 := budget_prod (budget_prod hceil (budget_prod hcurI (budget_prod hr2
    (budget_prod hcurU (budget_prod hwTop hrPred))))) (bBoolConst true)
  have hcurS1 := budget_prod (budget_prod hfloor (budget_prod hr2 (budget_prod hcurJ
    (budget_prod hwTop (budget_prod hcurV hrPred))))) hcurAdd
  have hcurS2 := budget_prod (budget_prod hceil (budget_prod hcurI (budget_prod hr2
    (budget_prod hcurU (budget_prod hwTop hrPred))))) (bBoolConst false)
  have hcurEval := budget_ite (budget_natEq hr1 (bNatConst 0)) hcurS0
    (budget_ite (budget_natEq hr1 (bNatConst 1)) hcurS1 hcurS2)
  have hbr2L0 := hmk _ _ _ _ _ _ _ _ _ (bNatConst 0) (bNatConst 0) (bNatConst 0)
    (bBoolConst false) (bBoolConst false) hcur hfr hnil hop
  have hbr2L1 := hmk _ _ _ _ _ _ _ _ _ (bNatConst 3) (bNatConst 0) (bNatConst 0)
    (bBoolConst false) (bBoolConst false) hcur hfr hnil hop
  have hbr2Push := hmk _ _ _ _ _ _ _ _ _ (bNatConst 0) (bNatConst 0) (bNatConst 0)
    (bBoolConst true) (bBoolConst false) hcur
    (budget_cons (budget_prod (bNatConst 0) (bNatConst 0)) hfr) hnil hop
  have hposRK := budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && p.2)
    (budget_prod (budget_natLt (bNatConst 0) hcurR) (budget_natLt (bNatConst 0) hk))
  have hbr2Rew := hmk _ _ _ _ _ _ _ _ _ (bNatConst 2) (bNatConst 0) (bNatConst 0)
    (bBoolConst true) (bBoolConst false) hcurEval (budget_cons hrHead hfr) hrTail hop
  have hsub2 := budget_ite hrevEmpty
    (budget_ite (budget_natEq hcurLen (bNatConst 0)) hbr2L0
      (budget_ite (budget_natEq hcurLen (bNatConst 1)) hbr2L1
        (budget_ite hposRK hbr2Push hbr2L0)))
    hbr2Rew
  -- sub = 3
  have hu := budget_natAdd (budget_natMul huSlot hk) (budget_natMod hcurI hk)
  have hv := budget_natAdd (budget_natMul hvSlot hk) (budget_natMod hcurJ hk)
  have hedgeOk := budget_finite (encC := encBool)
    (fun p : Bool × Bool × Bool => p.1 && p.2.1 && p.2.2)
    (budget_prod (budget_natLt hu hn) (budget_prod (budget_natLt hv hn) heb))
  have hdstIdx := budget_natAdd (budget_natMul hcurV hblk) hvSlot
  have hsrcIdx := budget_natAdd (budget_natMul hcurU hblk) huSlot
  have hnAdd := budget_finite (encC := encBool) (fun b : Bool => !b) hcurAdd
  have hopNew := budget_baseQOpInit hq hB (bNatConst 2) hdstIdx hsrcIdx (bNatConst 0) hnAdd
  have hbr3Run := hmk _ _ _ _ _ _ _ _ _ (bNatConst 4) hvSlot huSlot
    (bBoolConst false) (bBoolConst false) hcur hfr hnil hopNew
  have hbr3U := hmk _ _ _ _ _ _ _ _ _ (bNatConst 3) hvSlot (budget_natSucc huSlot)
    (bBoolConst false) (bBoolConst false) hcur hfr hnil hop
  have hbr3V := hmk _ _ _ _ _ _ _ _ _ (bNatConst 3) (budget_natSucc hvSlot) (bNatConst 0)
    (bBoolConst false) (bBoolConst false) hcur hfr hnil hop
  have hbr3End := hmk _ _ _ _ _ _ _ _ _ (bNatConst 0) (bNatConst 0) (bNatConst 0)
    (bBoolConst false) (bBoolConst false) hcur hfr hnil hop
  have hsub3 := budget_ite hedgeOk hbr3Run
    (budget_ite (budget_natLt (budget_natSucc huSlot) hblk) hbr3U
      (budget_ite (budget_natLt (budget_natSucc hvSlot) hblk) hbr3V hbr3End))
  -- sub = 4
  have hop' := budget_baseQOpStep hop hcb
  have hopDone := snd' (snd' (snd' (snd' (fst' (snd' hop')))))
  have hbr4U := hmk _ _ _ _ _ _ _ _ _ (bNatConst 3) hvSlot (budget_natSucc huSlot)
    (bBoolConst false) (bBoolConst false) hcur hfr hnil hop'
  have hbr4V := hmk _ _ _ _ _ _ _ _ _ (bNatConst 3) (budget_natSucc hvSlot) (bNatConst 0)
    (bBoolConst false) (bBoolConst false) hcur hfr hnil hop'
  have hbr4End := hmk _ _ _ _ _ _ _ _ _ (bNatConst 0) (bNatConst 0) (bNatConst 0)
    (bBoolConst false) (bBoolConst false) hcur hfr hnil hop'
  have hbr4Cont := hmk _ _ _ _ _ _ _ _ _ (bNatConst 4) hvSlot huSlot
    (bBoolConst false) (bBoolConst false) hcur hfr hnil hop'
  have hsub4 := budget_ite hopDone
    (budget_ite (budget_natLt (budget_natSucc huSlot) hblk) hbr4U
      (budget_ite (budget_natLt (budget_natSucc hvSlot) hblk) hbr4V hbr4End))
    hbr4Cont
  have hfull := budget_ite hdone hst
    (budget_ite (budget_natEq hsub (bNatConst 0)) hsub0
      (budget_ite (budget_natEq hsub (bNatConst 1)) hsub1
        (budget_ite (budget_natEq hsub (bNatConst 2)) hsub2
          (budget_ite (budget_natEq hsub (bNatConst 3)) hsub3 hsub4))))
  refine hfull.of_enc_eq fun p => ?_
  rcases p with ⟨⟨⟨⟨n, s, t, ℓ, k, q⟩, ⟨r, blk, B, rootAdd⟩⟩,
    ⟨⟨⟨sub, vSlot, uSlot⟩, ⟨desc, done⟩⟩, ⟨⟨curLen, curI, curJ, curU, curV, curR⟩, curAdd⟩⟩,
    ⟨⟨frames, rev⟩, opSt⟩⟩, ⟨eb, cb⟩⟩
  dsimp only [progPModStep, evalFrameStep]
  rw [ceilHalf_eq_div, floorHalf_eq_div, baseQOpDone_eq]
  cases done
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hs0 : sub = 0
    · simp only [hs0, ↓reduceIte, decide_true]
      cases desc
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases frames with _ | ⟨⟨f1, f2⟩, rest⟩
        · rfl
        · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
            List.tail_cons]
          by_cases hf0 : f1 = 0
          · simp only [hf0, ↓reduceIte, decide_true]
          · simp only [hf0, ↓reduceIte, decide_false, Bool.false_eq_true]
            by_cases hf1' : f1 = 1
            · simp only [hf1', ↓reduceIte, decide_true]
            · simp only [hf1', ↓reduceIte, decide_false, Bool.false_eq_true]
              by_cases hmk' : f2 + 1 < k
              · simp only [hmk', ↓reduceIte, decide_true]
              · simp only [hmk', ↓reduceIte, decide_false, Bool.false_eq_true]
      · rfl
    · simp only [hs0, ↓reduceIte, decide_false, Bool.false_eq_true]
      by_cases hs1 : sub = 1
      · simp only [hs1, ↓reduceIte, decide_true]
      · simp only [hs1, ↓reduceIte, decide_false, Bool.false_eq_true]
        by_cases hs2 : sub = 2
        · simp only [hs2, ↓reduceIte, decide_true]
          rcases rev with _ | ⟨⟨r1, r2⟩, restR⟩
          · simp only [List.isEmpty_nil, ↓reduceIte]
            by_cases hl0 : curLen = 0
            · simp only [hl0, ↓reduceIte, decide_true]
            · simp only [hl0, ↓reduceIte, decide_false, Bool.false_eq_true]
              by_cases hl1 : curLen = 1
              · simp only [hl1, ↓reduceIte, decide_true]
              · simp only [hl1, ↓reduceIte, decide_false, Bool.false_eq_true]
                by_cases hrk : 0 < curR ∧ 0 < k
                · simp only [hrk, and_self, ↓reduceIte, decide_true, Bool.and_self]
                · have hbf : (decide (0 < curR) && decide (0 < k)) = false := by
                    cases h1 : decide (0 < curR) <;> cases h2 : decide (0 < k)
                    · rfl
                    · rfl
                    · rfl
                    · exfalso; exact hrk ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
                  simp only [hrk, hbf, ↓reduceIte, Bool.false_eq_true]
          · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
              List.tail_cons]
            by_cases hr0 : r1 = 0
            · simp only [hr0, ↓reduceIte, decide_true]
            · simp only [hr0, ↓reduceIte, decide_false, Bool.false_eq_true]
              by_cases hr1' : r1 = 1
              · simp only [hr1', ↓reduceIte, decide_true]
              · simp only [hr1', ↓reduceIte, decide_false, Bool.false_eq_true]
        · simp only [hs2, ↓reduceIte, decide_false, Bool.false_eq_true]
          by_cases hs3 : sub = 3
          · simp only [hs3, ↓reduceIte, decide_true]
            set u := uSlot * k + curI % k
            set v := vSlot * k + curJ % k
            by_cases hok : u < n ∧ v < n ∧ eb = true
            · simp only [hok, and_self, ↓reduceIte, decide_true, Bool.and_self]
            · have hbf : (decide (u < n) && decide (v < n) && eb) = false := by
                cases h1 : decide (u < n) <;> cases h2 : decide (v < n) <;> cases eb
                · rfl
                · rfl
                · rfl
                · rfl
                · rfl
                · rfl
                · rfl
                · exfalso; exact hok ⟨of_decide_eq_true h1, of_decide_eq_true h2, rfl⟩
              simp only [hok, hbf, ↓reduceIte, Bool.false_eq_true]
              by_cases hu' : uSlot + 1 < blk
              · simp only [hu', ↓reduceIte, decide_true]
              · simp only [hu', ↓reduceIte, decide_false, Bool.false_eq_true]
                by_cases hv' : vSlot + 1 < blk
                · simp only [hv', ↓reduceIte, decide_true]
                · simp only [hv', ↓reduceIte, decide_false, Bool.false_eq_true]
          · simp only [hs3, ↓reduceIte, decide_false, Bool.false_eq_true, decide_eq_true_eq]
  · simp

theorem budget_progPModStep {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {st : α → ProgPModState} {eb cb : α → Bool}
    (hst : ComputableInSpace st encIn encProgPModState Bs)
    (heb : ComputableInSpace eb encIn encBool Bs)
    (hcb : ComputableInSpace cb encIn encBool Bs) :
    ComputableInSpace (fun x => progPModStep (st x) (eb x) (cb x)) encIn encProgPModState Bs :=
  (budget_comp_linear
    (g := fun p : ProgPModState × Bool × Bool => progPModStep p.1 p.2.1 p.2.2)
    progPModStep_inSpace (budget_prod hst (budget_prod heb hcb))).of_enc_eq fun _ => rfl

/-! ### Part 4: Boundedness & Workspace Length Bound -/

/-- Boundedness invariant for `ProgPModState`. -/
@[expose] def ProgPModBounded (Smax cap r k : ℕ) (st : ProgPModState) : Prop :=
  st.1.1.1 ≤ Smax ∧ st.1.1.2.1 ≤ Smax ∧ st.1.1.2.2.1 ≤ Smax ∧ st.1.1.2.2.2.1 ≤ Smax ∧
  st.1.1.2.2.2.2.1 ≤ Smax ∧ st.1.1.2.2.2.2.2 ≤ Smax ∧
  st.1.2.1 ≤ Smax ∧ st.1.2.2.1 ≤ Smax ∧ st.1.2.2.2.1 ≤ Smax ∧
  st.2.1.1.1.1 ≤ 4 ∧ st.2.1.1.1.2.1 ≤ Smax ∧ st.2.1.1.1.2.2 ≤ Smax ∧
  st.2.1.2.1.1 ≤ Smax ∧ st.2.1.2.1.2.1 ≤ Smax ∧ st.2.1.2.1.2.2.1 ≤ Smax ∧
  st.2.1.2.1.2.2.2.1 ≤ Smax ∧ st.2.1.2.1.2.2.2.2.1 ≤ Smax ∧ st.2.1.2.1.2.2.2.2.2 ≤ Smax ∧
  st.2.2.1.1.length + st.2.2.1.2.length ≤ r ∧
  (∀ f ∈ st.2.2.1.1, f.1 ≤ 2 ∧ f.2 ≤ k) ∧
  (∀ f ∈ st.2.2.1.2, f.1 ≤ 2 ∧ f.2 ≤ k) ∧
  BaseQOpBounded cap st.2.2.2

theorem ProgPModBounded_iff (Smax cap r k : ℕ) (st : ProgPModState) :
    ProgPModBounded Smax cap r k st ↔
      st.1.1.1 ≤ Smax ∧ st.1.1.2.1 ≤ Smax ∧ st.1.1.2.2.1 ≤ Smax ∧ st.1.1.2.2.2.1 ≤ Smax ∧
      st.1.1.2.2.2.2.1 ≤ Smax ∧ st.1.1.2.2.2.2.2 ≤ Smax ∧
      st.1.2.1 ≤ Smax ∧ st.1.2.2.1 ≤ Smax ∧ st.1.2.2.2.1 ≤ Smax ∧
      st.2.1.1.1.1 ≤ 4 ∧ st.2.1.1.1.2.1 ≤ Smax ∧ st.2.1.1.1.2.2 ≤ Smax ∧
      st.2.1.2.1.1 ≤ Smax ∧ st.2.1.2.1.2.1 ≤ Smax ∧ st.2.1.2.1.2.2.1 ≤ Smax ∧
      st.2.1.2.1.2.2.2.1 ≤ Smax ∧ st.2.1.2.1.2.2.2.2.1 ≤ Smax ∧ st.2.1.2.1.2.2.2.2.2 ≤ Smax ∧
      st.2.2.1.1.length + st.2.2.1.2.length ≤ r ∧
      (∀ f ∈ st.2.2.1.1, f.1 ≤ 2 ∧ f.2 ≤ k) ∧
      (∀ f ∈ st.2.2.1.2, f.1 ≤ 2 ∧ f.2 ≤ k) ∧
      BaseQOpBounded cap st.2.2.2 := Iff.rfl

private theorem length_encRawStack_le {k : ℕ} {l : RawStack}
    (h : ∀ f ∈ l, f.1 ≤ 2 ∧ f.2 ≤ k) :
    (encRawStack l).length ≤ l.length * (4 * (encNat k).length + 32) := by
  induction l with
  | nil => simp [encRawStack]
  | cons f rest ih =>
    have hf := h f (by simp)
    have hrest := ih fun g hg => h g (by simp [hg])
    have h1 := length_encNat_mono hf.1
    have h2 := length_encNat_mono hf.2
    have h2len : (encNat 2).length = 2 := by decide
    have hfLen : (encRawFrame f).length ≤ 2 * (encNat k).length + 8 := by
      enc_len [encRawFrame] at h1 h2 h2len ⊢
    simp only [encRawStack, encList_cons, List.length_append, length_frame, List.length_cons]
    have hmul : (rest.length + 1) * (4 * (encNat k).length + 32) =
        rest.length * (4 * (encNat k).length + 32) + (4 * (encNat k).length + 32) := by ring
    dsimp only [encRawStack] at hrest
    omega

theorem length_encProgPModState_of_bounded {Smax cap r k : ℕ} {st : ProgPModState}
    (hb : ProgPModBounded Smax cap r k st) :
    (encProgPModState st).length ≤
      64 * r * ((encNat k).length + 8) + 4096 * (encNat Smax).length +
      16384 * (encNat cap).length + 65536 := by
  rcases hb with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    hlen, hfr, hrev, hop⟩
  have l1 := length_encNat_mono a1; have l2 := length_encNat_mono a2
  have l3 := length_encNat_mono a3; have l4 := length_encNat_mono a4
  have l5 := length_encNat_mono a5; have l6 := length_encNat_mono a6
  have l7 := length_encNat_mono a7; have l8 := length_encNat_mono a8
  have l9 := length_encNat_mono a9
  have l10 := length_encNat_mono a10; have l4len : (encNat 4).length = 3 := by decide
  have l11 := length_encNat_mono a11; have l12 := length_encNat_mono a12
  have l13 := length_encNat_mono a13; have l14 := length_encNat_mono a14
  have l15 := length_encNat_mono a15; have l16 := length_encNat_mono a16
  have l17 := length_encNat_mono a17; have l18 := length_encNat_mono a18
  have ls1 := length_encRawStack_le hfr
  have ls2 := length_encRawStack_le hrev
  have lop := length_encBaseQOpState_of_bounded hop
  have hsum : (encRawStack st.2.2.1.1).length + (encRawStack st.2.2.1.2).length ≤
      r * (4 * (encNat k).length + 32) := by
    calc (encRawStack st.2.2.1.1).length + (encRawStack st.2.2.1.2).length
        ≤ st.2.2.1.1.length * (4 * (encNat k).length + 32) +
          st.2.2.1.2.length * (4 * (encNat k).length + 32) := Nat.add_le_add ls1 ls2
      _ = (st.2.2.1.1.length + st.2.2.1.2.length) * (4 * (encNat k).length + 32) := by
          rw [← add_mul]
      _ ≤ r * (4 * (encNat k).length + 32) := Nat.mul_le_mul_right _ hlen
  have hmain : (encProgPModState st).length ≤
      8 * ((encRawStack st.2.2.1.1).length + (encRawStack st.2.2.1.2).length) +
      4096 * (encNat Smax).length + 8 * (encBaseQOpState st.2.2.2).length + 2048 := by
    enc_len [encProgPModState, encProgParams, encProgCtrl, encProgCur]
      at l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l4len l11 l12 l13 l14 l15 l16 l17 l18 ⊢
  have hr_mul : 8 * (r * (4 * (encNat k).length + 32)) ≤ 64 * r * ((encNat k).length + 8) := by
    have h1 : 8 * (r * (4 * (encNat k).length + 32)) = 32 * r * ((encNat k).length + 8) := by ring
    rw [h1]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- Default idle `BaseQOpState` is bounded by `baseQFieldCap q m`. -/
theorem baseQOpInit_zero_bounded {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    BaseQOpBounded (baseQFieldCap q m) (baseQOpInit 0 0 0 0 0 0 false) := by
  have harith := baseQFieldCap_arith hq hm
  dsimp only at harith
  have hprec : crrBitPrec 0 0 0 ≤ baseQFieldCap q m := by
    have h1 : 0 + 0 + 0 + 4 ≤
        2 * (baseQBits q m + (baseQBits q m + 1) * (2 * baseQBits q m + 2)) + 4 := by omega
    exact (crrBitPrec_le_poly 0 0 0).trans
      ((Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left h1 3)).trans harith.2.2.2.2.2.2)
  have hprec2 : crrBitPrec 0 2 2 ≤ baseQFieldCap q m := by
    have hB1 : 1 ≤ baseQBits q m := baseQBits_pos hq hm
    have hmul : 8 ≤ (baseQBits q m + 1) * (2 * baseQBits q m + 2) := by nlinarith
    have h1 : 0 + 2 + 2 + 4 ≤
        2 * (baseQBits q m + (baseQBits q m + 1) * (2 * baseQBits q m + 2)) + 4 := by omega
    exact (crrBitPrec_le_poly 0 2 2).trans
      ((Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left h1 3)).trans harith.2.2.2.2.2.2)
  have hpl : powLog 0 0 = 0 := rfl
  have hcap2 : 2 ≤ baseQFieldCap q m := le_trans hq harith.1
  simp only [BaseQOpBounded_iff, baseQOpInit_eq, BaseQReadBounded_iff, baseQReadInit_eq,
    BaseQAddBounded_iff, baseQAddInit_eq, CRRBitBounded_iff, crrBitInit_eq,
    show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, hpl]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      ⟨by omega, by omega, by omega, hprec2, by omega, by omega, by omega, by omega,
        by omega, by omega⟩⟩,
    ⟨by omega, by omega, by omega, by omega, by omega,
      ⟨by omega, by omega, by omega, hprec, by omega, by omega, by omega, by omega,
        by omega, by omega⟩⟩⟩

end Papers.arxiv_2602_21088
