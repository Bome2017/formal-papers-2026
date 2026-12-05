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

public import Papers.arxiv_2602_21088.Alg2ModEngine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Catalytic CRR-to-Binary Walk-Counting Engine (`CRRWalkState`)

Wraps the outer `CRRBitEngine` bit-extraction loop (`K = 0, ..., N - 1`) around the catalytic
Algorithm 2 modular walk-counting engine `Alg2ModState`, against an abstract binary edge oracle
`edge : ℕ → ℕ → Bool`.

Because every call to `Alg2ModState` restores the catalytic tape identically for arbitrary
initial catalyst `cat : ℤ → Bool`, all prime moduli `q = oddPrime u` (`u < (N + 4) * (N + 1)`)
reuse the same catalytic prefix of length at most
`baseQBits (oddPrimeBound ((N + 4) * (N + 1))) ((r + 2) * blockLen n k)`.

This single engine drives:
* exact `N`-bit LSB-first binary output of `walkCount adj ℓ s t` (Theorems 2.5 & 1.1),
* boolean reachability via `anyOne = decide (0 < walkCount adj ℓ s t)` on both explicit
  `Cslib.Complexity.STCONInstance` graphs (Theorems 2.5 & 1.1) and implicit
  `MultiTapeNTM` configuration graphs (Corollary 1.2).

## Main definitions

* `Papers.arxiv_2602_21088.CRRWalkState`, `encCRRWalkState`, `crrWalkInit`, `crrWalkStep`,
  `crrWalkCatIdx`, `crrWalkCatWrite`, `crrWalkEdgeQuery`, `crrWalkEmit`, `crrWalkDone`,
  `crrWalkAnyOne`, `crrWalkRun`, `crrWalkOutput`, `CRRWalkBounded`.

## Main results

* `Papers.arxiv_2602_21088.crrWalkInit_inSpace`, `crrWalkCatIdx_inSpace`,
  `crrWalkCatWrite_inSpace`, `crrWalkEdgeQuery_inSpace`, `crrWalkEmit_inSpace`,
  `crrWalkStep_inSpace`.
* `Papers.arxiv_2602_21088.length_encCRRWalkState_of_bounded`.
* `Papers.arxiv_2602_21088.crrWalk_correct`: exact computation of the `N`-bit binary
  expansion of `walkCount adj ℓ s t` and `decide (0 < walkCount adj ℓ s t)` with exact
  catalyst restoration and `O(r · (log k + 1) + log n + log ℓ + log k + log N)` workspace.
-/

public section

namespace Papers.arxiv_2602_21088

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Finset

/-! ### Part 1: Monotonicity Helpers for `baseQBits` and Boundedness Predicates -/

theorem baseQBits_mono_left {q₁ q₂ m : ℕ} (hq : q₁ ≤ q₂) :
    baseQBits q₁ m ≤ baseQBits q₂ m :=
  Nat.clog_mono_right 2 (Nat.pow_le_pow_left hq m)

theorem baseQFieldCap_mono_left {q₁ q₂ m : ℕ} (hq : q₁ ≤ q₂) :
    baseQFieldCap q₁ m ≤ baseQFieldCap q₂ m := by
  rw [baseQFieldCap_eq, baseQFieldCap_eq]
  exact Nat.pow_le_pow_left (by omega) 25

theorem crrBitBounded_mono {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) {st : CRRBitState}
    (h : CRRBitBounded c₁ st) : CRRBitBounded c₂ st :=
  ⟨h.1.trans hc, h.2.1.trans hc, h.2.2.1.trans hc, h.2.2.2.1.trans hc,
   h.2.2.2.2.1.trans hc, h.2.2.2.2.2.1.trans hc, h.2.2.2.2.2.2.1.trans hc,
   h.2.2.2.2.2.2.2.1.trans hc, h.2.2.2.2.2.2.2.2.1.trans hc, h.2.2.2.2.2.2.2.2.2.trans hc⟩

theorem baseQOpBounded_mono {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) {st : BaseQOpState}
    (h : BaseQOpBounded c₁ st) : BaseQOpBounded c₂ st :=
  ⟨h.1.trans hc, h.2.1.trans hc, h.2.2.1.trans hc, h.2.2.2.1.trans hc,
   h.2.2.2.2.1.trans hc, h.2.2.2.2.2.1.trans hc, h.2.2.2.2.2.2.1.trans hc,
   h.2.2.2.2.2.2.2.1.trans hc, h.2.2.2.2.2.2.2.2.1.trans hc,
   ⟨h.2.2.2.2.2.2.2.2.2.1.1.trans hc, h.2.2.2.2.2.2.2.2.2.1.2.1.trans hc,
    h.2.2.2.2.2.2.2.2.2.1.2.2.1.trans hc, h.2.2.2.2.2.2.2.2.2.1.2.2.2.1.trans hc,
    h.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1.trans hc, h.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1.trans hc,
    h.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1.trans hc,
    h.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1.trans hc,
    crrBitBounded_mono hc h.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2⟩,
   ⟨h.2.2.2.2.2.2.2.2.2.2.1.trans hc, h.2.2.2.2.2.2.2.2.2.2.2.1.trans hc,
    h.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hc, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hc,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hc,
    crrBitBounded_mono hc h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

theorem progPModBounded_mono {S₁ S₂ c₁ c₂ r k : ℕ} (hS : S₁ ≤ S₂) (hc : c₁ ≤ c₂)
    {st : ProgPModState} (h : ProgPModBounded S₁ c₁ r k st) : ProgPModBounded S₂ c₂ r k st :=
  ⟨h.1.trans hS, h.2.1.trans hS, h.2.2.1.trans hS, h.2.2.2.1.trans hS,
   h.2.2.2.2.1.trans hS, h.2.2.2.2.2.1.trans hS, h.2.2.2.2.2.2.1.trans hS,
   h.2.2.2.2.2.2.2.1.trans hS, h.2.2.2.2.2.2.2.2.1.trans hS,
   h.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.1.trans hS, h.2.2.2.2.2.2.2.2.2.2.2.1.trans hS,
   h.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hS, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hS,
   h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hS, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hS,
   h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hS,
   h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hS,
   h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   baseQOpBounded_mono hc h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem alg2ModBounded_mono {S₁ S₂ c₁ c₂ r k : ℕ} (hS : S₁ ≤ S₂) (hc : c₁ ≤ c₂)
    {st : Alg2ModState} (h : Alg2ModBounded S₁ c₁ r k st) : Alg2ModBounded S₂ c₂ r k st :=
  ⟨h.1.trans hS, h.2.1.trans hS, h.2.2.1.trans hS, h.2.2.2.1.trans hS,
   h.2.2.2.2.1.trans hS, h.2.2.2.2.2.1.trans hS, h.2.2.2.2.2.2.1.trans hS,
   h.2.2.2.2.2.2.2.1.trans hS, h.2.2.2.2.2.2.2.2.1.trans hS,
   h.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.1.trans hS, h.2.2.2.2.2.2.2.2.2.2.2.1.trans hS,
   h.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hS,
   progPModBounded_mono hS hc h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   baseQOpBounded_mono hc h.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Walk count bit-length bound: `walkCount adj ℓ s t < 2 ^ (ℓ * (Nat.log2 n + 1) + 1)`. -/
theorem walkCount_lt_two_pow_bits {n : ℕ} (adj : Fin n → Fin n → Bool) (ℓ : ℕ) (s t : Fin n) :
    walkCount adj ℓ s t < 2 ^ (ℓ * (Nat.log2 n + 1) + 1) := by
  have h1 : walkCount adj ℓ s t ≤ n ^ ℓ := walkCount_le_pow adj ℓ s t
  have h2 : n ≤ 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self.le
  have h3 : n ^ ℓ ≤ 2 ^ (ℓ * (Nat.log2 n + 1)) := by
    calc n ^ ℓ ≤ (2 ^ (Nat.log2 n + 1)) ^ ℓ := Nat.pow_le_pow_left h2 ℓ
      _ = 2 ^ (ℓ * (Nat.log2 n + 1)) := by rw [← pow_mul, mul_comm]
  have h4 : 2 ^ (ℓ * (Nat.log2 n + 1)) < 2 ^ (ℓ * (Nat.log2 n + 1) + 1) :=
    Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)
  omega

/-! ### Part 2: `CRRWalkState` Machine Definition -/

/-- Constant parameters `((n, s, t, ℓ, k), (r, blk, N))` of `CRRWalkState`. -/
abbrev CRRWalkParams := (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

/-- Binary encoding of `CRRWalkParams`. -/
@[expose] def encCRRWalkParams : CRRWalkParams ↪ List Bool :=
  encPair encNat5 encNat3

/-- Control fields `((sub, K), (bitVal, anyOne, done))` of `CRRWalkState`.
* `sub = 0`: launch `Alg2ModState` for prime `q = nthOddPrime bst.2.1.2.2.2`.
* `sub = 1`: step `Alg2ModState`; on completion feed `alg2ModOut` into `crrBitStep`.
* `sub = 2`: emit `[bitVal]` and advance `K` (or set `done = true` when `K + 1 = N`). -/
abbrev CRRWalkCtrl := (ℕ × ℕ) × (Bool × Bool × Bool)

/-- Binary encoding of `CRRWalkCtrl`. -/
@[expose] def encCRRWalkCtrl : CRRWalkCtrl ↪ List Bool :=
  encPair encNat2 (encPair encBool (encPair encBool encBool))

/-- Full workspace state of `CRRWalkState`. -/
abbrev CRRWalkState := CRRWalkParams × CRRWalkCtrl × (CRRBitState × Alg2ModState)

/-- Binary encoding of `CRRWalkState`. -/
@[expose] def encCRRWalkState : CRRWalkState ↪ List Bool :=
  encPair encCRRWalkParams (encPair encCRRWalkCtrl (encPair encCRRBitState encAlg2ModState))

/-- Initialize `CRRWalkState` for `(n, s, t, ℓ, k, r, blk, N)`. -/
@[expose] def crrWalkInit (n s t ℓ k r blk N : ℕ) : CRRWalkState :=
  (((n, s, t, ℓ, k), (r, blk, N)),
   ((0, 0), (false, false, false)),
   (crrBitInit 0 N 0, alg2ModInit 0 0 0 0 0 0 0 0 0))

theorem crrWalkInit_eq (n s t ℓ k r blk N : ℕ) :
    crrWalkInit n s t ℓ k r blk N =
      (((n, s, t, ℓ, k), (r, blk, N)),
       ((0, 0), (false, false, false)),
       (crrBitInit 0 N 0, alg2ModInit 0 0 0 0 0 0 0 0 0)) := rfl

/-- Completion flag of `CRRWalkState`. -/
@[expose] def crrWalkDone (st : CRRWalkState) : Bool :=
  st.2.1.2.2.2

theorem crrWalkDone_eq (st : CRRWalkState) : crrWalkDone st = st.2.1.2.2.2 := rfl

theorem crrWalkDone_init (n s t ℓ k r blk N : ℕ) :
    crrWalkDone (crrWalkInit n s t ℓ k r blk N) = false := rfl

/-- Cumulative OR of all emitted bits (`decide (0 < walkCount adj ℓ s t)` upon halting). -/
@[expose] def crrWalkAnyOne (st : CRRWalkState) : Bool :=
  st.2.1.2.2.1

/-- Output bits emitted on this step (`[bitVal]` during `sub = 2` while unhalted). -/
@[expose] def crrWalkEmit (st : CRRWalkState) : List Bool :=
  if !st.2.1.2.2.2 && decide (st.2.1.1.1 = 2) then [st.2.1.2.1] else []

theorem crrWalkEmit_eq (st : CRRWalkState) :
    crrWalkEmit st =
      if !st.2.1.2.2.2 && decide (st.2.1.1.1 = 2) then [st.2.1.2.1] else [] := rfl

/-- Active catalytic bit index accessed by `CRRWalkState`. -/
@[expose] def crrWalkCatIdx (st : CRRWalkState) : ℕ :=
  if !st.2.1.2.2.2 && decide (st.2.1.1.1 = 1) then alg2ModCatIdx st.2.2.2 else 0

/-- Catalytic bit written by `CRRWalkState` given currently read bit `cb`. -/
@[expose] def crrWalkCatWrite (st : CRRWalkState) (cb : Bool) : Bool :=
  if !st.2.1.2.2.2 && decide (st.2.1.1.1 = 1) then alg2ModCatWrite st.2.2.2 cb else cb

/-- Edge query `(u, v)` issued by `CRRWalkState`. -/
@[expose] def crrWalkEdgeQuery (st : CRRWalkState) : ℕ × ℕ :=
  if !st.2.1.2.2.2 && decide (st.2.1.1.1 = 1) then alg2ModEdgeQuery st.2.2.2 else (0, 0)

/-- One workspace transition step of `CRRWalkState` given `(edgeBit, catBit)`. -/
@[expose] def crrWalkStep (st : CRRWalkState) (edgeBit cb : Bool) : CRRWalkState :=
  let P := st.1
  let ((n, s, t, ℓ, k), (r, blk, N)) := P
  let ((sub, K), (bitVal, anyOne, done)) := st.2.1
  let (bst, alg) := st.2.2
  if done then st
  else if sub = 0 then
    let q := nthOddPrime bst.2.1.2.2.2
    let B := powClog q ((r + 2) * blk)
    (P, ((1, K), (bitVal, anyOne, false)), (bst, alg2ModInit n s t ℓ k q r blk B))
  else if sub = 1 then
    let alg' := alg2ModStep alg edgeBit cb
    if alg2ModDone alg' then
      let bst' := crrBitStep bst (alg2ModOut alg')
      if crrBitHalted bst' then
        let b := crrBitOut bst'
        (P, ((2, K), (b, anyOne || b, false)), (bst', alg'))
      else
        (P, ((0, K), (bitVal, anyOne, false)), (bst', alg'))
    else
      (P, ((1, K), (bitVal, anyOne, false)), (bst, alg'))
  else
    if K + 1 < N then
      (P, ((0, K + 1), (false, anyOne, false)), (crrBitInit 0 N (K + 1), alg))
    else
      (P, ((0, N), (false, anyOne, true)), (bst, alg))

/-- Single joint `(state, cat)` transition step of `CRRWalkState`. -/
@[expose] def crrWalkStepCfg (edge : ℕ → ℕ → Bool) (cfg : CRRWalkState × (ℤ → Bool)) :
    CRRWalkState × (ℤ → Bool) :=
  if crrWalkDone cfg.1 then cfg
  else
    let q := crrWalkEdgeQuery cfg.1
    let idx := crrWalkCatIdx cfg.1
    let cb := cfg.2 (idx : ℤ)
    (crrWalkStep cfg.1 (edge q.1 q.2) cb,
      Function.update cfg.2 (idx : ℤ) (crrWalkCatWrite cfg.1 cb))

theorem crrWalkStepCfg_of_not_done (edge : ℕ → ℕ → Bool) {cfg : CRRWalkState × (ℤ → Bool)}
    (h : crrWalkDone cfg.1 = false) :
    crrWalkStepCfg edge cfg =
      (crrWalkStep cfg.1
          (edge (crrWalkEdgeQuery cfg.1).1 (crrWalkEdgeQuery cfg.1).2)
          (cfg.2 (crrWalkCatIdx cfg.1 : ℤ)),
       Function.update cfg.2 (crrWalkCatIdx cfg.1 : ℤ)
         (crrWalkCatWrite cfg.1 (cfg.2 (crrWalkCatIdx cfg.1 : ℤ)))) := by
  simp [crrWalkStepCfg, h]

/-- Joint `(state, cat)` run of `CRRWalkState` for `t` steps. -/
@[expose] def crrWalkRun (edge : ℕ → ℕ → Bool) (st : CRRWalkState) (cat : ℤ → Bool) (t : ℕ) :
    CRRWalkState × (ℤ → Bool) :=
  (crrWalkStepCfg edge)^[t] (st, cat)

theorem crrWalkRun_zero (edge : ℕ → ℕ → Bool) (st : CRRWalkState) (cat : ℤ → Bool) :
    crrWalkRun edge st cat 0 = (st, cat) := rfl

/-- Emitted bit-stream across steps `0, ..., t - 1` of `CRRWalkState`. -/
@[expose] def crrWalkStream (edge : ℕ → ℕ → Bool) (st : CRRWalkState) (cat : ℤ → Bool) (t : ℕ) :
    List Bool :=
  ((List.range t).map fun i => crrWalkEmit (crrWalkRun edge st cat i).1).flatten

theorem crrWalkStream_zero (edge : ℕ → ℕ → Bool) (st : CRRWalkState) (cat : ℤ → Bool) :
    crrWalkStream edge st cat 0 = [] := rfl

theorem crrWalkStream_succ (edge : ℕ → ℕ → Bool) (st : CRRWalkState) (cat : ℤ → Bool) (t : ℕ) :
    crrWalkStream edge st cat (t + 1) =
      crrWalkStream edge st cat t ++ crrWalkEmit (crrWalkRun edge st cat t).1 := by
  simp [crrWalkStream, List.range_succ]

theorem crrWalkRun_succ (edge : ℕ → ℕ → Bool) (st : CRRWalkState) (cat : ℤ → Bool) (t : ℕ) :
    crrWalkRun edge st cat (t + 1) = crrWalkStepCfg edge (crrWalkRun edge st cat t) :=
  Function.iterate_succ_apply' _ _ _

theorem crrWalkRun_add (edge : ℕ → ℕ → Bool) (st : CRRWalkState) (cat : ℤ → Bool) (a b : ℕ) :
    crrWalkRun edge st cat (a + b) =
      crrWalkRun edge (crrWalkRun edge st cat a).1 (crrWalkRun edge st cat a).2 b := by
  unfold crrWalkRun; rw [add_comm, Function.iterate_add_apply]

theorem crrWalkStream_add (edge : ℕ → ℕ → Bool) (st : CRRWalkState) (cat : ℤ → Bool) (a b : ℕ) :
    crrWalkStream edge st cat (a + b) =
      crrWalkStream edge st cat a ++
        crrWalkStream edge (crrWalkRun edge st cat a).1 (crrWalkRun edge st cat a).2 b := by
  unfold crrWalkStream
  rw [List.range_add, List.map_append, List.flatten_append]
  congr 1
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  dsimp only [Function.comp_apply]
  rw [crrWalkRun_add]

/-! ### Part 3: Linear-Space Computability of `CRRWalkState` Transitions -/

theorem crrWalkInit_inSpace :
    ComputableInSpace
      (fun p : CRRWalkParams =>
        crrWalkInit p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2.1 p.2.2.1 p.2.2.2)
      encCRRWalkParams encCRRWalkState fun p => (encCRRWalkParams p).length := by
  have hP := inSpace_id encCRRWalkParams
  have hN := snd' (snd' (snd' hP))
  have hctrl : ComputableInSpace
      (fun _ : CRRWalkParams => (((0, 0), (false, false, false)) : CRRWalkCtrl))
      encCRRWalkParams encCRRWalkCtrl fun p => (encCRRWalkParams p).length :=
    budget_const (((0, 0), (false, false, false)) : CRRWalkCtrl)
  have hbst := budget_crrBitInit (bNatConst 0) hN (bNatConst 0)
  have halg : ComputableInSpace (fun _ : CRRWalkParams => alg2ModInit 0 0 0 0 0 0 0 0 0)
      encCRRWalkParams encAlg2ModState fun p => (encCRRWalkParams p).length :=
    budget_const (alg2ModInit 0 0 0 0 0 0 0 0 0)
  exact (budget_prod hP (budget_prod hctrl (budget_prod hbst halg))).of_enc_eq fun _ => rfl

theorem budget_crrWalkInit {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {n s t ℓ k r blk N : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hs : ComputableInSpace s encIn encNat Bs)
    (ht : ComputableInSpace t encIn encNat Bs) (hℓ : ComputableInSpace ℓ encIn encNat Bs)
    (hk : ComputableInSpace k encIn encNat Bs) (hr : ComputableInSpace r encIn encNat Bs)
    (hblk : ComputableInSpace blk encIn encNat Bs) (hN : ComputableInSpace N encIn encNat Bs) :
    ComputableInSpace (fun x => crrWalkInit (n x) (s x) (t x) (ℓ x) (k x) (r x) (blk x) (N x))
      encIn encCRRWalkState Bs :=
  (budget_comp_linear crrWalkInit_inSpace
    (budget_prod (budget_prod hn (budget_prod hs (budget_prod ht (budget_prod hℓ hk))))
      (budget_prod hr (budget_prod hblk hN)))).of_enc_eq fun _ => rfl

theorem crrWalkEmit_inSpace :
    ComputableInSpace crrWalkEmit encCRRWalkState encBits
      fun st => (encCRRWalkState st).length := by
  have hid := inSpace_id encCRRWalkState
  have hctrl := fst' (snd' hid)
  have hsub := fst' (fst' hctrl)
  have hbit := fst' (snd' hctrl)
  have hdone := snd' (snd' (snd' hctrl))
  have hcond := budget_finite (encC := encBool) (fun p : Bool × Bool => !p.1 && p.2)
    (budget_prod hdone (budget_natEq hsub (bNatConst 2)))
  have hnil : ComputableInSpace (fun _ : CRRWalkState => ([] : List Bool))
      encCRRWalkState encBits fun st => (encCRRWalkState st).length := budget_const []
  have hsing := budget_finite (encC := encBits) (fun b : Bool => [b]) hbit
  exact (budget_ite hcond hsing hnil).of_enc_eq fun _ => rfl

theorem budget_crrWalkEmit {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {st : α → CRRWalkState} (hst : ComputableInSpace st encIn encCRRWalkState Bs) :
    ComputableInSpace (fun x => crrWalkEmit (st x)) encIn encBits Bs :=
  (budget_comp_linear crrWalkEmit_inSpace hst).of_enc_eq fun _ => rfl

theorem crrWalkCatIdx_inSpace :
    ComputableInSpace crrWalkCatIdx encCRRWalkState encNat
      fun st => (encCRRWalkState st).length := by
  have hid := inSpace_id encCRRWalkState
  have hctrl := fst' (snd' hid)
  have hsub := fst' (fst' hctrl)
  have hdone := snd' (snd' (snd' hctrl))
  have halg := snd' (snd' (snd' hid))
  have hcond := budget_finite (encC := encBool) (fun p : Bool × Bool => !p.1 && p.2)
    (budget_prod hdone (budget_natEq hsub (bNatConst 1)))
  exact (budget_ite hcond (budget_alg2ModCatIdx halg) (bNatConst 0)).of_enc_eq fun _ => rfl

theorem budget_crrWalkCatIdx {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {st : α → CRRWalkState} (hst : ComputableInSpace st encIn encCRRWalkState Bs) :
    ComputableInSpace (fun x => crrWalkCatIdx (st x)) encIn encNat Bs :=
  (budget_comp_linear crrWalkCatIdx_inSpace hst).of_enc_eq fun _ => rfl

theorem crrWalkCatWrite_inSpace :
    ComputableInSpace (fun p : CRRWalkState × Bool => crrWalkCatWrite p.1 p.2)
      (encPair encCRRWalkState encBool) encBool
      fun p => (encPair encCRRWalkState encBool p).length := by
  have hst := fst encCRRWalkState encBool
  have hcb := snd encCRRWalkState encBool
  have hctrl := fst' (snd' hst)
  have hsub := fst' (fst' hctrl)
  have hdone := snd' (snd' (snd' hctrl))
  have halg := snd' (snd' (snd' hst))
  have hcond := budget_finite (encC := encBool) (fun p : Bool × Bool => !p.1 && p.2)
    (budget_prod hdone (budget_natEq hsub (bNatConst 1)))
  exact (budget_ite hcond (budget_alg2ModCatWrite halg hcb) hcb).of_enc_eq fun _ => rfl

theorem budget_crrWalkCatWrite {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {st : α → CRRWalkState} {cb : α → Bool}
    (hst : ComputableInSpace st encIn encCRRWalkState Bs)
    (hcb : ComputableInSpace cb encIn encBool Bs) :
    ComputableInSpace (fun x => crrWalkCatWrite (st x) (cb x)) encIn encBool Bs :=
  (budget_comp_linear (g := fun p : CRRWalkState × Bool => crrWalkCatWrite p.1 p.2)
    crrWalkCatWrite_inSpace (budget_prod hst hcb)).of_enc_eq fun _ => rfl

theorem crrWalkEdgeQuery_inSpace :
    ComputableInSpace crrWalkEdgeQuery encCRRWalkState encNat2
      fun st => (encCRRWalkState st).length := by
  have hid := inSpace_id encCRRWalkState
  have hctrl := fst' (snd' hid)
  have hsub := fst' (fst' hctrl)
  have hdone := snd' (snd' (snd' hctrl))
  have halg := snd' (snd' (snd' hid))
  have hcond := budget_finite (encC := encBool) (fun p : Bool × Bool => !p.1 && p.2)
    (budget_prod hdone (budget_natEq hsub (bNatConst 1)))
  exact (budget_ite hcond (budget_alg2ModEdgeQuery halg)
    (budget_prod (bNatConst 0) (bNatConst 0))).of_enc_eq fun _ => rfl

theorem budget_crrWalkEdgeQuery {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {st : α → CRRWalkState} (hst : ComputableInSpace st encIn encCRRWalkState Bs) :
    ComputableInSpace (fun x => crrWalkEdgeQuery (st x)) encIn encNat2 Bs :=
  (budget_comp_linear crrWalkEdgeQuery_inSpace hst).of_enc_eq fun _ => rfl

theorem crrWalkStep_inSpace :
    ComputableInSpace (fun p : CRRWalkState × Bool × Bool => crrWalkStep p.1 p.2.1 p.2.2)
      (encPair encCRRWalkState (encPair encBool encBool)) encCRRWalkState
      fun p => (encPair encCRRWalkState (encPair encBool encBool) p).length := by
  let encIn := encPair encCRRWalkState (encPair encBool encBool)
  have hst := fst encCRRWalkState (encPair encBool encBool)
  have hbits := snd encCRRWalkState (encPair encBool encBool)
  have heb := fst' hbits; have hcb := snd' hbits
  have hP := fst' hst; have hP1 := fst' hP; have hP2 := snd' hP
  have hn := fst' hP1; have hs := fst' (snd' hP1); have ht := fst' (snd' (snd' hP1))
  have hℓ := fst' (snd' (snd' (snd' hP1))); have hk := snd' (snd' (snd' (snd' hP1)))
  have hr := fst' hP2; have hblk := fst' (snd' hP2); have hN := snd' (snd' hP2)
  have hctrl := fst' (snd' hst); have hsubP := snd' (snd' hst)
  have hsub := fst' (fst' hctrl); have hK := snd' (fst' hctrl)
  have hbit := fst' (snd' hctrl); have hany := fst' (snd' (snd' hctrl))
  have hdone := snd' (snd' (snd' hctrl))
  have hbst := fst' hsubP; have halg := snd' hsubP
  have hmk (csub cK : CRRWalkState × Bool × Bool → ℕ)
      (cbit cany cd : CRRWalkState × Bool × Bool → Bool)
      (cbst : CRRWalkState × Bool × Bool → CRRBitState)
      (calg : CRRWalkState × Bool × Bool → Alg2ModState)
      (isub : ComputableInSpace csub encIn encNat fun p => (encIn p).length)
      (iK : ComputableInSpace cK encIn encNat fun p => (encIn p).length)
      (ibit : ComputableInSpace cbit encIn encBool fun p => (encIn p).length)
      (iany : ComputableInSpace cany encIn encBool fun p => (encIn p).length)
      (id_ : ComputableInSpace cd encIn encBool fun p => (encIn p).length)
      (ibst : ComputableInSpace cbst encIn encCRRBitState fun p => (encIn p).length)
      (ialg : ComputableInSpace calg encIn encAlg2ModState fun p => (encIn p).length) :=
    budget_prod hP (budget_prod
      (budget_prod (budget_prod isub iK) (budget_prod ibit (budget_prod iany id_)))
      (budget_prod ibst ialg))
  -- sub = 0: launch `Alg2ModState` for `q = nthOddPrime idx`, `B = powClog q ((r + 2) * blk)`.
  have hidx := snd' (snd' (snd' (fst' (snd' hbst))))
  have hq := budget_comp_linear nthOddPrime_inSpace hidx
  have hm := budget_natMul (budget_natAdd hr (bNatConst 2)) hblk
  have hB := budget_powClog hq hm
  have halgNew := budget_alg2ModInit hn hs ht hℓ hk hq hr hblk hB
  have hs0 := hmk _ _ _ _ _ _ _ (bNatConst 1) hK hbit hany (bBoolConst false) hbst halgNew
  -- sub = 1: step `Alg2ModState` and feed output to `crrBitStep`.
  have halg' := budget_alg2ModStep halg heb hcb
  have halgDone := snd' (snd' (fst' (snd' halg')))
  have halgOut := snd' (snd' (snd' (fst' (fst' (snd' halg')))))
  have hbst' := budget_crrBitStep hbst halgOut
  have hbstHalt := budget_natLt (bNatConst 1) (fst' (fst' (snd' hbst')))
  have hbstOut := snd' (snd' (snd' (snd' hbst')))
  have hany' := budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 || p.2)
    (budget_prod hany hbstOut)
  have hs1 := budget_ite halgDone
    (budget_ite hbstHalt
      (hmk _ _ _ _ _ _ _ (bNatConst 2) hK hbstOut hany' (bBoolConst false) hbst' halg')
      (hmk _ _ _ _ _ _ _ (bNatConst 0) hK hbit hany (bBoolConst false) hbst' halg'))
    (hmk _ _ _ _ _ _ _ (bNatConst 1) hK hbit hany (bBoolConst false) hbst halg')
  -- sub = 2: advance `K` or halt.
  have hK1 := budget_natSucc hK
  have hbstNext := budget_crrBitInit (bNatConst 0) hN hK1
  have hs2 := budget_ite (budget_natLt hK1 hN)
    (hmk _ _ _ _ _ _ _ (bNatConst 0) hK1 (bBoolConst false) hany (bBoolConst false) hbstNext halg)
    (hmk _ _ _ _ _ _ _ (bNatConst 0) hN (bBoolConst false) hany (bBoolConst true) hbst halg)
  have hfull := budget_ite hdone hst
    (budget_ite (budget_natEq hsub (bNatConst 0)) hs0
      (budget_ite (budget_natEq hsub (bNatConst 1)) hs1 hs2))
  refine hfull.of_enc_eq fun p => ?_
  dsimp only [crrWalkStep]
  rw [alg2ModDone_eq, alg2ModOut_eq, crrBitHalted_eq, crrBitOut_eq]
  simp only [decide_eq_true_eq, show ∀ a : ℕ, (1 < a) ↔ (2 ≤ a) by intro a; omega]

theorem budget_crrWalkStep {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {st : α → CRRWalkState} {eb cb : α → Bool}
    (hst : ComputableInSpace st encIn encCRRWalkState Bs)
    (heb : ComputableInSpace eb encIn encBool Bs)
    (hcb : ComputableInSpace cb encIn encBool Bs) :
    ComputableInSpace (fun x => crrWalkStep (st x) (eb x) (cb x)) encIn encCRRWalkState Bs :=
  (budget_comp_linear
    (g := fun p : CRRWalkState × Bool × Bool => crrWalkStep p.1 p.2.1 p.2.2)
    crrWalkStep_inSpace (budget_prod hst (budget_prod heb hcb))).of_enc_eq fun _ => rfl

/-! ### Part 4: Boundedness, State Length, and Correctness (`crrWalk_correct`) -/

/-- Boundedness invariant for `CRRWalkState`. -/
@[expose] def CRRWalkBounded (Wmax capMax r k : ℕ) (st : CRRWalkState) : Prop :=
  st.1.1.1 ≤ Wmax ∧ st.1.1.2.1 ≤ Wmax ∧ st.1.1.2.2.1 ≤ Wmax ∧ st.1.1.2.2.2.1 ≤ Wmax ∧
  st.1.1.2.2.2.2 ≤ Wmax ∧ st.1.2.1 ≤ Wmax ∧ st.1.2.2.1 ≤ Wmax ∧ st.1.2.2.2 ≤ Wmax ∧
  st.2.1.1.1 ≤ 2 ∧ st.2.1.1.2 ≤ Wmax ∧
  CRRBitBounded Wmax st.2.2.1 ∧ Alg2ModBounded Wmax capMax r k st.2.2.2

theorem CRRWalkBounded_iff (Wmax capMax r k : ℕ) (st : CRRWalkState) :
    CRRWalkBounded Wmax capMax r k st ↔
      st.1.1.1 ≤ Wmax ∧ st.1.1.2.1 ≤ Wmax ∧ st.1.1.2.2.1 ≤ Wmax ∧ st.1.1.2.2.2.1 ≤ Wmax ∧
      st.1.1.2.2.2.2 ≤ Wmax ∧ st.1.2.1 ≤ Wmax ∧ st.1.2.2.1 ≤ Wmax ∧ st.1.2.2.2 ≤ Wmax ∧
      st.2.1.1.1 ≤ 2 ∧ st.2.1.1.2 ≤ Wmax ∧
      CRRBitBounded Wmax st.2.2.1 ∧ Alg2ModBounded Wmax capMax r k st.2.2.2 := Iff.rfl

theorem length_encCRRWalkState_of_bounded {Wmax capMax r k : ℕ} {st : CRRWalkState}
    (hb : CRRWalkBounded Wmax capMax r k st) :
    (encCRRWalkState st).length ≤
      1024 * r * ((encNat k).length + 8) + 262144 * (encNat Wmax).length +
      524288 * (encNat capMax).length + 4194304 := by
  rcases hb with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hbst, halg⟩
  have l1 := length_encNat_mono a1; have l2 := length_encNat_mono a2
  have l3 := length_encNat_mono a3; have l4 := length_encNat_mono a4
  have l5 := length_encNat_mono a5; have l6 := length_encNat_mono a6
  have l7 := length_encNat_mono a7; have l8 := length_encNat_mono a8
  have l9 := length_encNat_mono a9; have l2len : (encNat 2).length = 2 := by decide
  have l10 := length_encNat_mono a10
  have lbst := length_encCRRBitState_of_bounded hbst
  have lalg := length_encAlg2ModState_of_bounded halg
  have hmain : (encCRRWalkState st).length ≤
      4 * (encCRRBitState st.2.2.1).length + 4 * (encAlg2ModState st.2.2.2).length +
      16384 * (encNat Wmax).length + 4096 := by
    enc_len [encCRRWalkState, encCRRWalkParams, encCRRWalkCtrl]
      at l1 l2 l3 l4 l5 l6 l7 l8 l9 l2len l10 ⊢
  have hmul : 4 * (256 * r * ((encNat k).length + 8)) = 1024 * r * ((encNat k).length + 8) := by
    ring
  omega

/-- Idle `alg2ModInit 0 0 0 0 0 0 0 0 0` satisfies `Alg2ModBounded`. -/
private theorem alg2ModInit_zero_bounded {Wmax r k q m : ℕ} (hW : 1 ≤ Wmax) (hq : 2 ≤ q)
    (hm : 1 ≤ m) :
    Alg2ModBounded Wmax (baseQFieldCap q m) r k (alg2ModInit 0 0 0 0 0 0 0 0 0) := by
  rw [Alg2ModBounded_iff, alg2ModInit_eq]
  dsimp only
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, progPModInit_zero_bounded hW hq hm,
    baseQOpInit_zero_bounded hq hm⟩

/-- Helper: simulate `Alg2ModState` inside `CRRWalkState` during `sub = 1`. -/
private theorem crrWalk_sim_alg (edge : ℕ → ℕ → Bool) (P : CRRWalkParams)
    (K : ℕ) (bitVal anyOne : Bool) (bst : CRRBitState) (alg0 : Alg2ModState) (cat : ℤ → Bool)
    {T : ℕ} (hpre : ∀ i < T, alg2ModDone (alg2ModRun edge alg0 cat i).1 = false) :
    ∀ i < T,
      crrWalkRun edge (P, ((1, K), (bitVal, anyOne, false)), (bst, alg0)) cat i =
      ((P, ((1, K), (bitVal, anyOne, false)), (bst, (alg2ModRun edge alg0 cat i).1)),
        (alg2ModRun edge alg0 cat i).2) := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [crrWalkRun_succ, ih (by omega)]
    have hpre_i := hpre i (by omega)
    have hpre_s := hpre (i + 1) hi
    have ha_s : alg2ModRun edge alg0 cat (i + 1) =
        (alg2ModStep (alg2ModRun edge alg0 cat i).1
          (edge (alg2ModEdgeQuery (alg2ModRun edge alg0 cat i).1).1
                (alg2ModEdgeQuery (alg2ModRun edge alg0 cat i).1).2)
          ((alg2ModRun edge alg0 cat i).2 (alg2ModCatIdx (alg2ModRun edge alg0 cat i).1 : ℤ)),
         Function.update (alg2ModRun edge alg0 cat i).2
          (alg2ModCatIdx (alg2ModRun edge alg0 cat i).1 : ℤ)
          (alg2ModCatWrite (alg2ModRun edge alg0 cat i).1
            ((alg2ModRun edge alg0 cat i).2
              (alg2ModCatIdx (alg2ModRun edge alg0 cat i).1 : ℤ)))) := by
      rw [alg2ModRun_succ, alg2ModStepCfg_of_not_done edge hpre_i]
    have hst_s : alg2ModStep (alg2ModRun edge alg0 cat i).1
        (edge (alg2ModEdgeQuery (alg2ModRun edge alg0 cat i).1).1
              (alg2ModEdgeQuery (alg2ModRun edge alg0 cat i).1).2)
        ((alg2ModRun edge alg0 cat i).2 (alg2ModCatIdx (alg2ModRun edge alg0 cat i).1 : ℤ)) =
        (alg2ModRun edge alg0 cat (i + 1)).1 := by simpa using congrArg Prod.fst ha_s.symm
    have hcat_s : Function.update (alg2ModRun edge alg0 cat i).2
        (alg2ModCatIdx (alg2ModRun edge alg0 cat i).1 : ℤ)
        (alg2ModCatWrite (alg2ModRun edge alg0 cat i).1
          ((alg2ModRun edge alg0 cat i).2
            (alg2ModCatIdx (alg2ModRun edge alg0 cat i).1 : ℤ))) =
        (alg2ModRun edge alg0 cat (i + 1)).2 := by simpa using congrArg Prod.snd ha_s.symm
    simp only [crrWalkStepCfg, crrWalkDone, Bool.false_eq_true, ↓reduceIte, crrWalkEdgeQuery,
      crrWalkCatIdx, crrWalkCatWrite, Bool.not_false, decide_true, Bool.and_self, crrWalkStep,
      show (1 : ℕ) ≠ 0 by decide, hst_s, hcat_s, hpre_s]

/-- **Correctness of `CRRWalkState`**: computes the exact `N`-bit LSB-first binary expansion of
`x = walkCount adj ℓ ⟨s, hs⟩ ⟨t, ht⟩` (whenever `x < 2 ^ N`) and `decide (0 < x)` against an
abstract edge oracle `edge` on **any** initial catalytic tape `cat : ℤ → Bool`, restoring `cat`
identically, accessing only catalytic bit indices `< baseQBits pMax ((r + 2) * blockLen n k)`,
and keeping all workspace states within `CRRWalkBounded Wmax capMax r k`. -/
theorem crrWalk_correct {n s t ℓ k r N : ℕ} (adj : Fin n → Fin n → Bool)
    (edge : ℕ → ℕ → Bool)
    (hedge : ∀ (u v : ℕ) (hu : u < n) (hv : v < n), edge u v = adj ⟨u, hu⟩ ⟨v, hv⟩)
    (hn : 1 ≤ n) (hs : s < n) (ht : t < n) (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k)
    (hr : Nat.clog 2 ℓ ≤ r) (hN : 1 ≤ N)
    (hx : walkCount adj ℓ ⟨s, hs⟩ ⟨t, ht⟩ < 2 ^ N) (cat : ℤ → Bool) :
    let blk := blockLen n k
    let m := (r + 2) * blk
    let pMax := oddPrimeBound ((N + 4) * (N + 1))
    let Bmax := baseQBits pMax m
    let precMax := 128 * (2 * N + 4) ^ 3
    let Wmax := max (max n ℓ) (max k (max (r + 2) (max pMax (max Bmax precMax))))
    let capMax := baseQFieldCap pMax m
    let st0 := crrWalkInit n s t ℓ k r blk N
    ∃ T,
      crrWalkDone (crrWalkRun edge st0 cat T).1 = true ∧
      (∀ i < T, crrWalkDone (crrWalkRun edge st0 cat i).1 = false ∧
        crrWalkCatIdx (crrWalkRun edge st0 cat i).1 < Bmax) ∧
      (∀ i ≤ T, CRRWalkBounded Wmax capMax r k (crrWalkRun edge st0 cat i).1) ∧
      (crrWalkRun edge st0 cat T).2 = cat ∧
      crrWalkStream edge st0 cat T =
        (List.range N).map (walkCount adj ℓ ⟨s, hs⟩ ⟨t, ht⟩).testBit ∧
      crrWalkAnyOne (crrWalkRun edge st0 cat T).1 =
        decide (0 < walkCount adj ℓ ⟨s, hs⟩ ⟨t, ht⟩) := by
  dsimp only
  set x := walkCount adj ℓ ⟨s, hs⟩ ⟨t, ht⟩
  set blk := blockLen n k
  set m := (r + 2) * blk
  set pMax := oddPrimeBound ((N + 4) * (N + 1))
  set Bmax := baseQBits pMax m
  set precMax := 128 * (2 * N + 4) ^ 3
  set Wmax := max (max n ℓ) (max k (max (r + 2) (max pMax (max Bmax precMax))))
  set capMax := baseQFieldCap pMax m
  set P : CRRWalkParams := ((n, s, t, ℓ, k), (r, blk, N))
  have hblk_pos : 1 ≤ blk := blockLen_pos hn hk
  have hblk_le : blk ≤ n := blockLen_le hk
  have hm_pos : 1 ≤ m := by dsimp only [m]; nlinarith
  have hpMax_ge3 : 3 ≤ pMax := by
    have h0 : 3 ≤ oddPrime 0 := by have := oddPrime_ge 0; omega
    have h1 : oddPrime 0 ≤ oddPrimeBound 0 := oddPrime_le_bound 0
    have h2 : oddPrimeBound 0 ≤ pMax := oddPrimeBound_mono (Nat.zero_le _)
    omega
  have hBmax_pos : 1 ≤ Bmax := baseQBits_pos (by omega) hm_pos
  have hN_le_prec : (N + 4) * (N + 1) ≤ precMax := by
    dsimp only [precMax]
    have h1 : N + 4 ≤ 2 * N + 4 := by omega
    have h2 : N + 1 ≤ 2 * N + 4 := by omega
    have h3 : (N + 4) * (N + 1) ≤ (2 * N + 4) * (2 * N + 4) := Nat.mul_le_mul h1 h2
    have h4 : (2 * N + 4) * (2 * N + 4) = (2 * N + 4) ^ 2 := (sq _).symm
    have h5 : (2 * N + 4) ^ 2 ≤ (2 * N + 4) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hcol_le_prec : ∀ K < N, crrBitColLen N K + 2 ≤ precMax := by
    intro K hK
    have h1 := crrBitColLen_le N K
    have h2 : (N + 4) ^ 2 * (K + 1) ≤ (2 * N + 4) ^ 3 := by
      have ha : (N + 4) ^ 2 ≤ (2 * N + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hb : K + 1 ≤ 2 * N + 4 := by omega
      calc (N + 4) ^ 2 * (K + 1) ≤ (2 * N + 4) ^ 2 * (2 * N + 4) := Nat.mul_le_mul ha hb
        _ = (2 * N + 4) ^ 3 := by ring
    have h3 : 1 ≤ (2 * N + 4) ^ 3 := Nat.one_le_pow 3 _ (by omega)
    dsimp only [precMax]; omega
  have hprec_le : ∀ K < N, crrBitPrec 0 N K ≤ precMax := by
    intro K hK
    exact (crrBitPrec_le_poly 0 N K).trans
      (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left (by omega) 3))
  have hW1 : 1 ≤ Wmax := by dsimp only [Wmax]; omega
  have halg0_bnd : Alg2ModBounded Wmax capMax r k (alg2ModInit 0 0 0 0 0 0 0 0 0) :=
    alg2ModInit_zero_bounded hW1 (by omega) hm_pos
  have mkBnd : ∀ sub K bitVal anyOne done bst alg,
      sub ≤ 2 → K ≤ N → CRRBitBounded Wmax bst → Alg2ModBounded Wmax capMax r k alg →
      CRRWalkBounded Wmax capMax r k (P, ((sub, K), (bitVal, anyOne, done)), (bst, alg)) := by
    intro sub K bitVal anyOne done bst alg hsub hK hbst halg
    have hN_W : N ≤ Wmax := by
      have h1 : N ≤ precMax := by
        have : N ≤ (N + 4) * (N + 1) := by nlinarith
        omega
      dsimp only [Wmax]; omega
    dsimp only [CRRWalkBounded, P, Wmax] at hN_W ⊢
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      hsub, by omega, hbst, halg⟩
  -- Helper: execute one `CRRBitEngine` step (`sub = 0` launch + `sub = 1` full `Alg2ModState`).
  have hone_crr_step : ∀ (K : ℕ) (hK : K < N) (bitVal anyOne : Bool) (bst : CRRBitState)
      (algIn : Alg2ModState),
      bst.2.1.2.2.2 ≤ (N + 4) * (K + 1) →
      CRRBitBounded Wmax bst →
      Alg2ModBounded Wmax capMax r k algIn →
      let q := oddPrime bst.2.1.2.2.2
      let bst' := crrBitStep bst (x % q)
      ∃ (Ts : ℕ) (algEnd : Alg2ModState),
        Alg2ModBounded Wmax capMax r k algEnd ∧
        (∀ i < Ts,
          crrWalkDone (crrWalkRun edge
            (P, ((0, K), (bitVal, anyOne, false)), (bst, algIn)) cat i).1 = false ∧
          crrWalkCatIdx (crrWalkRun edge
            (P, ((0, K), (bitVal, anyOne, false)), (bst, algIn)) cat i).1 < Bmax ∧
          CRRWalkBounded Wmax capMax r k (crrWalkRun edge
            (P, ((0, K), (bitVal, anyOne, false)), (bst, algIn)) cat i).1) ∧
        crrWalkStream edge (P, ((0, K), (bitVal, anyOne, false)), (bst, algIn)) cat Ts = [] ∧
        crrWalkRun edge (P, ((0, K), (bitVal, anyOne, false)), (bst, algIn)) cat Ts =
          ((P, (if crrBitHalted bst'
                then ((2, K), (crrBitOut bst', anyOne || crrBitOut bst', false))
                else ((0, K), (bitVal, anyOne, false))), (bst', algEnd)), cat) := by
    intro K hK bitVal anyOne bst algIn hidxLe hbstB halgInB
    dsimp only
    set q := oddPrime bst.2.1.2.2.2
    have hq3 : 3 ≤ q := by have := oddPrime_ge bst.2.1.2.2.2; omega
    have hq2 : 2 ≤ q := by omega
    have hq_le : q ≤ pMax :=
      (oddPrime_le_bound bst.2.1.2.2.2).trans
        (oddPrimeBound_mono (hidxLe.trans (Nat.mul_le_mul_left _ (by omega))))
    set Bq := baseQBits q m
    have hBq_le : Bq ≤ Bmax := baseQBits_mono_left hq_le
    have hcap_le : baseQFieldCap q m ≤ capMax := baseQFieldCap_mono_left hq_le
    have hSmax_le : max (max n ℓ) (max k (max q (max (r + 2) Bq))) ≤ Wmax := by
      dsimp only [Wmax]; omega
    have hpowClog : powClog q m = Bq := powClog_eq (Or.inl (by omega))
    set alg0 := alg2ModInit n s t ℓ k q r blk Bq
    -- Step 0 (`sub = 0 → sub = 1`): 1 step, no catalytic change, no emit.
    have hstep0 : crrWalkRun edge (P, ((0, K), (bitVal, anyOne, false)), (bst, algIn)) cat 1 =
        ((P, ((1, K), (bitVal, anyOne, false)), (bst, alg0)), cat) := by
      rw [crrWalkRun, Function.iterate_one]
      simp [crrWalkStepCfg, crrWalkDone, crrWalkCatIdx, crrWalkCatWrite, crrWalkStep, P,
        nthOddPrime_eq, q, hpowClog, m, alg0]
    obtain ⟨Ta, haD0, haP0, haB0, haCat0, haOut0⟩ :=
      alg2Mod_correct adj edge hedge hn hs ht hℓ hk hq2 hr cat
    have haD : alg2ModDone (alg2ModRun edge alg0 cat Ta).1 = true := haD0
    have haP : ∀ i < Ta, alg2ModDone (alg2ModRun edge alg0 cat i).1 = false ∧
        alg2ModCatIdx (alg2ModRun edge alg0 cat i).1 < Bq := haP0
    have haB : ∀ i ≤ Ta, Alg2ModBounded (max (max n ℓ) (max k (max q (max (r + 2) Bq))))
        (baseQFieldCap q m) r k (alg2ModRun edge alg0 cat i).1 := haB0
    have haCat : (alg2ModRun edge alg0 cat Ta).2 = cat := haCat0
    have haOut : alg2ModOut (alg2ModRun edge alg0 cat Ta).1 = x % q := haOut0
    have hTa_pos : 0 < Ta := by
      by_contra h0; have : Ta = 0 := by omega
      rw [this, alg2ModRun_zero] at haD
      rw [alg2ModDone_init] at haD; exact Bool.false_ne_true haD
    have hsim := crrWalk_sim_alg edge P K bitVal anyOne bst alg0 cat (fun i hi => (haP i hi).1)
    have hlast : alg2ModRun edge alg0 cat Ta =
        (alg2ModStep (alg2ModRun edge alg0 cat (Ta - 1)).1
          (edge (alg2ModEdgeQuery (alg2ModRun edge alg0 cat (Ta - 1)).1).1
                (alg2ModEdgeQuery (alg2ModRun edge alg0 cat (Ta - 1)).1).2)
          ((alg2ModRun edge alg0 cat (Ta - 1)).2
            (alg2ModCatIdx (alg2ModRun edge alg0 cat (Ta - 1)).1 : ℤ)),
         Function.update (alg2ModRun edge alg0 cat (Ta - 1)).2
          (alg2ModCatIdx (alg2ModRun edge alg0 cat (Ta - 1)).1 : ℤ)
          (alg2ModCatWrite (alg2ModRun edge alg0 cat (Ta - 1)).1
            ((alg2ModRun edge alg0 cat (Ta - 1)).2
              (alg2ModCatIdx (alg2ModRun edge alg0 cat (Ta - 1)).1 : ℤ)))) := by
      conv_lhs => rw [show Ta = (Ta - 1) + 1 by omega, alg2ModRun_succ]
      rw [alg2ModStepCfg_of_not_done edge (haP (Ta - 1) (by omega)).1]
    have hstL : alg2ModStep (alg2ModRun edge alg0 cat (Ta - 1)).1
        (edge (alg2ModEdgeQuery (alg2ModRun edge alg0 cat (Ta - 1)).1).1
              (alg2ModEdgeQuery (alg2ModRun edge alg0 cat (Ta - 1)).1).2)
        ((alg2ModRun edge alg0 cat (Ta - 1)).2
          (alg2ModCatIdx (alg2ModRun edge alg0 cat (Ta - 1)).1 : ℤ)) =
        (alg2ModRun edge alg0 cat Ta).1 := by simpa using congrArg Prod.fst hlast.symm
    have hcatL : Function.update (alg2ModRun edge alg0 cat (Ta - 1)).2
        (alg2ModCatIdx (alg2ModRun edge alg0 cat (Ta - 1)).1 : ℤ)
        (alg2ModCatWrite (alg2ModRun edge alg0 cat (Ta - 1)).1
          ((alg2ModRun edge alg0 cat (Ta - 1)).2
            (alg2ModCatIdx (alg2ModRun edge alg0 cat (Ta - 1)).1 : ℤ))) =
        (alg2ModRun edge alg0 cat Ta).2 := by simpa using congrArg Prod.snd hlast.symm
    refine ⟨1 + Ta, (alg2ModRun edge alg0 cat Ta).1,
      alg2ModBounded_mono hSmax_le hcap_le (haB Ta le_rfl), fun i hi => ?_, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact ⟨rfl, by simp [crrWalkRun, crrWalkCatIdx]; omega,
          mkBnd 0 K bitVal anyOne false bst algIn (by omega) hK.le hbstB halgInB⟩
      · rw [show i = 1 + (i - 1) by omega, crrWalkRun_add, hstep0, hsim (i - 1) (by omega)]
        refine ⟨rfl, ?_, mkBnd 1 K bitVal anyOne false bst _ (by omega) hK.le hbstB
          (alg2ModBounded_mono hSmax_le hcap_le (haB (i - 1) (by omega)))⟩
        simp only [crrWalkCatIdx, Bool.not_false, decide_true, Bool.and_self, ↓reduceIte]
        exact lt_of_lt_of_le (haP (i - 1) (by omega)).2 hBq_le
    · unfold crrWalkStream
      rw [List.flatten_eq_nil_iff]
      intro l hl
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
      have hi' : i < 1 + Ta := List.mem_range.mp hi
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simp [crrWalkRun, crrWalkEmit]
      · rw [show i = 1 + (i - 1) by omega, crrWalkRun_add, hstep0, hsim (i - 1) (by omega)]
        simp [crrWalkEmit]
    · rw [crrWalkRun_add, hstep0]
      conv_lhs => rw [show Ta = (Ta - 1) + 1 by omega, crrWalkRun_succ]
      rw [hsim (Ta - 1) (by omega)]
      simp only [crrWalkStepCfg, crrWalkDone, Bool.false_eq_true, ↓reduceIte, crrWalkEdgeQuery,
        crrWalkCatIdx, crrWalkCatWrite, Bool.not_false, decide_true, Bool.and_self, crrWalkStep,
        show (1 : ℕ) ≠ 0 by decide, hstL, hcatL, haD, haOut, haCat]
      cases crrBitHalted (crrBitStep bst (x % q)) <;>
        simp only [Bool.false_eq_true, ↓reduceIte]
  -- Helper: compute one full bit `K < N` of `x = walkCount adj ℓ s t`, emitting `[x.testBit K]`.
  have hone_bit : ∀ (K : ℕ) (hK : K < N) (anyOne : Bool) (algIn : Alg2ModState),
      Alg2ModBounded Wmax capMax r k algIn →
      ∃ (Tk : ℕ) (bstEnd : CRRBitState) (algEnd : Alg2ModState),
        CRRBitBounded Wmax bstEnd ∧
        Alg2ModBounded Wmax capMax r k algEnd ∧
        (∀ i < Tk,
          crrWalkDone (crrWalkRun edge
            (P, ((0, K), (false, anyOne, false)), (crrBitInit 0 N K, algIn)) cat i).1 = false ∧
          crrWalkCatIdx (crrWalkRun edge
            (P, ((0, K), (false, anyOne, false)), (crrBitInit 0 N K, algIn)) cat i).1 < Bmax ∧
          CRRWalkBounded Wmax capMax r k (crrWalkRun edge
            (P, ((0, K), (false, anyOne, false)), (crrBitInit 0 N K, algIn)) cat i).1) ∧
        crrWalkStream edge
          (P, ((0, K), (false, anyOne, false)), (crrBitInit 0 N K, algIn)) cat Tk =
          [x.testBit K] ∧
        crrWalkRun edge
          (P, ((0, K), (false, anyOne, false)), (crrBitInit 0 N K, algIn)) cat Tk =
          ((P, (if K + 1 < N then ((0, K + 1), (false, anyOne || x.testBit K, false))
                else ((0, N), (false, anyOne || x.testBit K, true))),
            (if K + 1 < N then crrBitInit 0 N (K + 1) else bstEnd, algEnd)), cat) := by
    intro K hK anyOne algIn halgInB
    let res : ℕ → ℕ := fun idx => x % oddPrime idx
    obtain ⟨hCpre, hChalt, hCout, hCbnd⟩ :=
      crrBitEngine_correct (base := 0) (N := N) (K := K) (x := x) (res := res) hx
        (fun idx _ => by simp [res])
    set Tsteps := crrBitSteps 0 N K
    set stepFn : CRRBitState → CRRBitState := fun st => crrBitStep st (res st.2.1.2.2.2)
    have hbst_W : ∀ t ≤ Tsteps, CRRBitBounded Wmax (stepFn^[t] (crrBitInit 0 N K)) := by
      intro t ht
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hCbnd t ht
      have hprec := hprec_le K hK
      have hcol := hcol_le_prec K hK
      have hidxW : (N + 4) * (K + 1) ≤ Wmax := by
        have : (N + 4) * (K + 1) ≤ (N + 4) * (N + 1) := Nat.mul_le_mul_left _ (by omega)
        dsimp only [Wmax]; omega
      have hN4 : N + 4 ≤ Wmax := by
        have : N + 4 ≤ (N + 4) * (N + 1) := Nat.le_mul_of_pos_right _ (by omega)
        dsimp only [Wmax]; omega
      rw [CRRBitBounded_iff]
      rw [h1]
      dsimp only [Wmax] at hprec hcol hidxW hN4 ⊢
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega⟩
    have hloop : ∀ t ≤ Tsteps,
        ∃ (Tt : ℕ) (algT : Alg2ModState),
          Alg2ModBounded Wmax capMax r k algT ∧
          (∀ i < Tt,
            crrWalkDone (crrWalkRun edge
              (P, ((0, K), (false, anyOne, false)), (crrBitInit 0 N K, algIn)) cat i).1 = false ∧
            crrWalkCatIdx (crrWalkRun edge
              (P, ((0, K), (false, anyOne, false)), (crrBitInit 0 N K, algIn)) cat i).1 < Bmax ∧
            CRRWalkBounded Wmax capMax r k (crrWalkRun edge
              (P, ((0, K), (false, anyOne, false)), (crrBitInit 0 N K, algIn)) cat i).1) ∧
          crrWalkStream edge
            (P, ((0, K), (false, anyOne, false)), (crrBitInit 0 N K, algIn)) cat Tt = [] ∧
          crrWalkRun edge
            (P, ((0, K), (false, anyOne, false)), (crrBitInit 0 N K, algIn)) cat Tt =
            ((P, (if t < Tsteps then ((0, K), (false, anyOne, false))
                  else ((2, K), (x.testBit K, anyOne || x.testBit K, false))),
              (stepFn^[t] (crrBitInit 0 N K), algT)), cat) := by
      intro t ht
      induction t with
      | zero =>
        have hTpos : 0 < Tsteps := by
          by_contra h0; have : Tsteps = 0 := by omega
          rw [this] at hChalt; simp [crrBitInit_eq, crrBitHalted_eq] at hChalt
        refine ⟨0, algIn, halgInB, fun i hi => by omega, rfl, ?_⟩
        rw [ite_eq_left hTpos]; rfl
      | succ t ih =>
        obtain ⟨Tt, algT, halgT, hpreT, hstrT, hrunT⟩ := ih (by omega)
        have htlt : t < Tsteps := by omega
        rw [ite_eq_left htlt] at hrunT
        set bstT := stepFn^[t] (crrBitInit 0 N K)
        have hidxT : bstT.2.1.2.2.2 ≤ (N + 4) * (K + 1) := (hCbnd t htlt.le).2.2.2.2.1
        obtain ⟨Ts, algS, halgS, hpreS, hstrS, hrunS⟩ :=
          hone_crr_step K hK false anyOne bstT algT hidxT (hbst_W t htlt.le) halgT
        have hnext_bst : crrBitStep bstT (x % oddPrime bstT.2.1.2.2.2) =
            stepFn^[t + 1] (crrBitInit 0 N K) := by
          rw [Function.iterate_succ_apply']
        refine ⟨Tt + Ts, algS, halgS, fun i hi => ?_, ?_, ?_⟩
        · rcases lt_or_ge i Tt with hlt | hge
          · exact hpreT i hlt
          · rw [show i = Tt + (i - Tt) by omega, crrWalkRun_add, hrunT]
            exact hpreS (i - Tt) (by omega)
        · rw [crrWalkStream_add, hstrT, hrunT, hstrS]; rfl
        · rw [crrWalkRun_add, hrunT, hrunS, hnext_bst]
          by_cases hlt1 : t + 1 < Tsteps
          · have hnh := hCpre (t + 1) hlt1
            rw [ite_eq_left hlt1, ite_eq_right (by rw [hnh]; exact Bool.false_ne_true)]
          · have heqT : t + 1 = Tsteps := by omega
            rw [ite_eq_right hlt1, heqT, ite_eq_left hChalt, hCout]
    obtain ⟨Tbit, algBit, halgBit, hpreBit, hstrBit, hrunBit⟩ := hloop Tsteps le_rfl
    rw [ite_eq_right (lt_irrefl Tsteps)] at hrunBit
    -- Final 1 emit step (`sub = 2`).
    set bstEnd := stepFn^[Tsteps] (crrBitInit 0 N K)
    have hbstEndB : CRRBitBounded Wmax bstEnd := hbst_W Tsteps le_rfl
    have hemit1 : crrWalkStream edge
        (P, ((2, K), (x.testBit K, anyOne || x.testBit K, false)), (bstEnd, algBit)) cat 1 =
        [x.testBit K] := by
      simp [crrWalkStream, crrWalkRun, crrWalkEmit]
    have hstep1 : crrWalkRun edge
        (P, ((2, K), (x.testBit K, anyOne || x.testBit K, false)), (bstEnd, algBit)) cat 1 =
        ((P, (if K + 1 < N then ((0, K + 1), (false, anyOne || x.testBit K, false))
              else ((0, N), (false, anyOne || x.testBit K, true))),
          (if K + 1 < N then crrBitInit 0 N (K + 1) else bstEnd, algBit)), cat) := by
      rw [crrWalkRun, Function.iterate_one]
      simp only [crrWalkStepCfg, crrWalkDone, Bool.false_eq_true, ↓reduceIte, crrWalkCatIdx,
        crrWalkCatWrite, Bool.not_false, show (2 : ℕ) ≠ 1 by decide, decide_false, Bool.and_false,
        Function.update_eq_self, crrWalkStep, P, show (2 : ℕ) ≠ 0 by decide]
      by_cases hK1 : K + 1 < N <;> simp only [hK1, ↓reduceIte]
    refine ⟨Tbit + 1, bstEnd, algBit, hbstEndB, halgBit, fun i hi => ?_, ?_, ?_⟩
    · rcases lt_or_ge i Tbit with hlt | hge
      · exact hpreBit i hlt
      · have : i = Tbit := by omega
        subst this; rw [hrunBit]
        exact ⟨rfl, by simp [crrWalkCatIdx]; omega,
          mkBnd 2 K (x.testBit K) (anyOne || x.testBit K) false bstEnd algBit
            le_rfl hK.le hbstEndB halgBit⟩
    · rw [crrWalkStream_add, hstrBit, hrunBit, hemit1]; rfl
    · rw [crrWalkRun_add, hrunBit, hstep1]
  -- Chain `hone_bit` across `cnt = 0 .. N`!
  have hchain : ∀ cnt ≤ N,
      ∃ (Tc : ℕ) (bstC : CRRBitState) (algC : Alg2ModState),
        CRRBitBounded Wmax bstC ∧
        Alg2ModBounded Wmax capMax r k algC ∧
        (∀ i < Tc,
          crrWalkDone (crrWalkRun edge (crrWalkInit n s t ℓ k r blk N) cat i).1 = false ∧
          crrWalkCatIdx (crrWalkRun edge (crrWalkInit n s t ℓ k r blk N) cat i).1 < Bmax ∧
          CRRWalkBounded Wmax capMax r k
            (crrWalkRun edge (crrWalkInit n s t ℓ k r blk N) cat i).1) ∧
        crrWalkStream edge (crrWalkInit n s t ℓ k r blk N) cat Tc =
          (List.range cnt).map x.testBit ∧
        crrWalkRun edge (crrWalkInit n s t ℓ k r blk N) cat Tc =
          ((P, (if cnt < N then ((0, cnt), (false, ((List.range cnt).map x.testBit).any id, false))
                else ((0, N), (false, ((List.range N).map x.testBit).any id, true))),
            (if cnt < N then crrBitInit 0 N cnt else bstC, algC)), cat) := by
    intro cnt hcnt
    induction cnt with
    | zero =>
      have hbst0 : CRRBitBounded Wmax (crrBitInit 0 N 0) := by
        have hprec0 := hprec_le 0 (by omega)
        have hN_W : N ≤ Wmax := by
          have h1 : N ≤ (N + 4) * (N + 1) := by nlinarith
          dsimp only [Wmax]; omega
        rw [CRRBitBounded_iff, crrBitInit_eq]
        dsimp only [Wmax] at hprec0 hN_W ⊢
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega⟩
      refine ⟨0, crrBitInit 0 N 0, alg2ModInit 0 0 0 0 0 0 0 0 0, hbst0, halg0_bnd,
        fun i hi => by omega, rfl, ?_⟩
      rw [ite_eq_left (by omega : 0 < N), ite_eq_left (by omega : 0 < N)]; rfl
    | succ cnt ih =>
      obtain ⟨Tc, bstC, algC, hbstC, halgC, hpreC, hstrC, hrunC⟩ := ih (by omega)
      have hclt : cnt < N := by omega
      rw [ite_eq_left hclt, ite_eq_left hclt] at hrunC
      set anyC := ((List.range cnt).map x.testBit).any id
      obtain ⟨Tk, bstK, algK, hbstK, halgK, hpreK, hstrK, hrunK⟩ :=
        hone_bit cnt hclt anyC algC halgC
      have hany_succ : (anyC || x.testBit cnt) = ((List.range (cnt + 1)).map x.testBit).any id := by
        simp [anyC, List.range_succ]
      refine ⟨Tc + Tk, bstK, algK, hbstK, halgK, fun i hi => ?_, ?_, ?_⟩
      · rcases lt_or_ge i Tc with hlt | hge
        · exact hpreC i hlt
        · rw [show i = Tc + (i - Tc) by omega, crrWalkRun_add, hrunC]
          exact hpreK (i - Tc) (by omega)
      · rw [crrWalkStream_add, hstrC, hrunC, hstrK, List.range_succ, List.map_append]; rfl
      · rw [crrWalkRun_add, hrunC, hrunK, hany_succ]
        by_cases hlt1 : cnt + 1 < N
        · simp only [hlt1, ↓reduceIte]
        · have heqN : cnt + 1 = N := by omega
          simp only [heqN, lt_irrefl, ↓reduceIte]
  obtain ⟨Ttot, bstEnd, algEnd, hbstEnd, halgEnd, hpreTot, hstrTot, hrunTot⟩ := hchain N le_rfl
  rw [ite_eq_right (lt_irrefl N), ite_eq_right (lt_irrefl N)] at hrunTot
  have hany_eq : ((List.range N).map x.testBit).any id = decide (0 < x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_map, List.mem_range, id_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, hbit⟩
      by_contra h0; have hx0 : x = 0 := by omega
      rw [hx0] at hbit; simp at hbit
    · intro hpos
      have hlog_lt : Nat.log2 x < N := by
        have h1 : 2 ^ Nat.log2 x ≤ x := Nat.log2_self_le (by omega)
        by_contra hge
        have h2 : 2 ^ N ≤ 2 ^ Nat.log2 x := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      refine ⟨true, ⟨Nat.log2 x, hlog_lt, ?_⟩, rfl⟩
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : x / 2 ^ Nat.log2 x = 1 := by
        have h1 : 2 ^ Nat.log2 x ≤ x := Nat.log2_self_le (by omega)
        have h2 : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
        rw [pow_succ] at h2
        have hge1 : 1 ≤ x / 2 ^ Nat.log2 x := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
        have hlt2 : x / 2 ^ Nat.log2 x < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
        omega
      rw [hdiv]; rfl
  refine ⟨Ttot, by rw [hrunTot]; rfl, fun i hi => ⟨(hpreTot i hi).1, (hpreTot i hi).2.1⟩,
    fun i hi => ?_, by rw [hrunTot], hstrTot, by rw [hrunTot]; exact hany_eq⟩
  · rcases lt_or_eq_of_le hi with hlt | rfl
    · exact (hpreTot i hlt).2.2
    · rw [hrunTot]
      exact mkBnd 0 N false (((List.range N).map x.testBit).any id) true bstEnd algEnd
        (by omega) le_rfl hbstEnd halgEnd

end Papers.arxiv_2602_21088
