module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaikumar Radhakrishnan, Chaitanya Reddy, and
   Rakesh Venkat, "Optimal Two－Round Communication Lower Bound for Graph Connectivity via Pointer
   Chasing", lipics-itcs-2026-110, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.110. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_itcs_2026_110.Problems
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Papers.lipics_itcs_2026_110.RoundReduction

/-!
# Upper Bounds for Graph Connectivity and Pointer Chasing

This module formalizes the deterministic communication upper bounds in the paper:
- 1-round `O(n log n)` upper bounds for `GraphConn` and `HamCycle`
- **Theorem 27**: `k'`-round Bob-first protocol for `PC(n, k)` using `O(n k log log n)` bits
  whenever `k' ≥ ⌈(k + 5) / 3⌉`
- **Theorem 28**: `k'`-round Bob-first protocol for `bPC(n, k)` using `O(n k log log n)` bits
  whenever `k' ≥ ⌈(k + 6) / 4⌉`
- **Theorem 3**: combined upper-bound statement for `PC(n, k)` and `bPC(n, k)`
-/

public section

namespace Papers.lipics_itcs_2026_110

open Cslib.Communication

private theorem pubEcomplexityRoundsFrom_le_det {X Y Z : Type*} (first : Player) (r : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Z) {p : Protocol X Y Z}
    (hp : p.run = f) (hr : roundsStartingWith first p ≤ r) :
    pubEcomplexityRoundsFrom first r ε f ≤ p.depth := by
  classical
  let μ : PublicCoin X Y Z := PMF.pure p
  have hsol : μ.Solves ε (fun x y z => f x y = z) Set.univ Set.univ := by
    intro x _ y _
    have hp_eq : f x y = p.run x y := (congrFun (congrFun hp x) y).symm
    have hmem : p ∉ {q : Protocol X Y Z | f x y ≠ q.run x y} := by
      simp [hp_eq]
    have herr0 : μ.errorProb (fun x y z => f x y = z) x y = 0 := by
      unfold PublicCoin.errorProb Cslib.Probability.PMF.errorProb
      simp only [μ, PMF.toOuterMeasure_pure_apply, hmem, ↓reduceIte, ENNReal.toReal_zero]
    exact herr0.le.trans hε
  have hrm : ∀ q ∈ μ.support, roundsStartingWith first q ≤ r := by
    intro q hq
    rw [PMF.mem_support_pure_iff] at hq
    rwa [hq]
  have hdepth : μ.depth ≤ p.depth := by
    refine PublicCoin.depth_le_iff.mpr fun q hq => ?_
    rw [PMF.mem_support_pure_iff] at hq
    rw [hq]
  exact (pubEcomplexityRoundsFrom_le_depth hsol hrm).trans hdepth

/-! ### Pointer Chasing Upper Bounds (`Theorem 27`, `Theorem 28`, `Theorem 3`) -/

section PointerUpper

private theorem chaseStep_eq_of_le (n k : ℕ) (v₀ : Fin n)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) {t : ℕ} (ht : k ≤ t) :
    chaseStep n k v₀ fA fB t = chaseStep n k v₀ fA fB k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [← add_assoc, chaseStep_succ, dite_eq_right (by omega : ¬ (k + d < k)), ih (by omega)]

private def bobSendTable {X Y Z : Type*} (k₁ k₂ d : ℕ)
    (f : Y → Fin k₁ → Fin k₂ → Fin (2 ^ d))
    (cont : (Fin k₁ → Fin k₂ → Fin (2 ^ d)) → Protocol X Y Z) : Protocol X Y Z :=
  bobSendVec (k₁ * k₂) d
    (fun y p => f y (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
    (fun vec => cont fun i j => vec (finProdFinEquiv (i, j)))

private theorem bobSendTable_run {X Y Z : Type*} (k₁ k₂ d : ℕ)
    (f : Y → Fin k₁ → Fin k₂ → Fin (2 ^ d))
    (cont : (Fin k₁ → Fin k₂ → Fin (2 ^ d)) → Protocol X Y Z) (x : X) (y : Y) :
    (bobSendTable k₁ k₂ d f cont).run x y = (cont (f y)).run x y := by
  simp only [bobSendTable, bobSendVec_run]
  refine congrArg (fun g => (cont g).run x y) ?_
  ext i j
  simp

private theorem bobSendTable_depth_le {X Y Z : Type*} (k₁ k₂ d : ℕ)
    (f : Y → Fin k₁ → Fin k₂ → Fin (2 ^ d))
    (cont : (Fin k₁ → Fin k₂ → Fin (2 ^ d)) → Protocol X Y Z) (D : ℕ)
    (hD : ∀ g, (cont g).depth ≤ D) :
    (bobSendTable k₁ k₂ d f cont).depth ≤ k₁ * k₂ * d + D :=
  bobSendVec_depth_le _ _ _ _ D fun _ => hD _

private theorem bobSendTable_rounds_alice_le {X Y Z : Type*} (k₁ k₂ d : ℕ)
    (f : Y → Fin k₁ → Fin k₂ → Fin (2 ^ d))
    (cont : (Fin k₁ → Fin k₂ → Fin (2 ^ d)) → Protocol X Y Z) (r : ℕ) (hr1 : 1 ≤ r)
    (hr : ∀ g, roundsStartingWith .bob (cont g) ≤ r) :
    roundsStartingWith .bob (bobSendTable k₁ k₂ d f cont) ≤ r :=
  bobSendVec_rounds_bob_le _ _ _ _ r hr1 fun _ => hr _

private def aliceSendTable {X Y Z : Type*} (k₁ k₂ d : ℕ)
    (f : X → Fin k₁ → Fin k₂ → Fin (2 ^ d))
    (cont : (Fin k₁ → Fin k₂ → Fin (2 ^ d)) → Protocol X Y Z) : Protocol X Y Z :=
  aliceSendVec (k₁ * k₂) d
    (fun x p => f x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
    (fun vec => cont fun i j => vec (finProdFinEquiv (i, j)))

private theorem aliceSendTable_run {X Y Z : Type*} (k₁ k₂ d : ℕ)
    (f : X → Fin k₁ → Fin k₂ → Fin (2 ^ d))
    (cont : (Fin k₁ → Fin k₂ → Fin (2 ^ d)) → Protocol X Y Z) (x : X) (y : Y) :
    (aliceSendTable k₁ k₂ d f cont).run x y = (cont (f x)).run x y := by
  simp only [aliceSendTable, aliceSendVec_run]
  refine congrArg (fun g => (cont g).run x y) ?_
  ext i j
  simp

private theorem aliceSendTable_depth_le {X Y Z : Type*} (k₁ k₂ d : ℕ)
    (f : X → Fin k₁ → Fin k₂ → Fin (2 ^ d))
    (cont : (Fin k₁ → Fin k₂ → Fin (2 ^ d)) → Protocol X Y Z) (D : ℕ)
    (hD : ∀ g, (cont g).depth ≤ D) :
    (aliceSendTable k₁ k₂ d f cont).depth ≤ k₁ * k₂ * d + D :=
  aliceSendVec_depth_le _ _ _ _ D fun _ => hD _

private theorem aliceSendTable_rounds_alice_le {X Y Z : Type*} (k₁ k₂ d : ℕ)
    (f : X → Fin k₁ → Fin k₂ → Fin (2 ^ d))
    (cont : (Fin k₁ → Fin k₂ → Fin (2 ^ d)) → Protocol X Y Z) (r : ℕ) (hr1 : 1 ≤ r)
    (hr : ∀ g, roundsStartingWith .alice (cont g) ≤ r) :
    roundsStartingWith .alice (aliceSendTable k₁ k₂ d f cont) ≤ r :=
  aliceSendVec_rounds_alice_le _ _ _ _ r hr1 fun _ => hr _

private theorem bucket_cap_le (n : ℕ) (hn : 4 ≤ n) :
    let B := Nat.clog 2 n
    let M := (n + B - 1) / B
    0 < B ∧ n ≤ M * B := by
  intro B M
  have hB : 0 < B := Nat.clog_pos (by norm_num) (by omega)
  refine ⟨hB, ?_⟩
  have hdiv : M * B + (n + B - 1) % B = n + B - 1 := by
    simpa [M, mul_comm] using Nat.div_add_mod (n + B - 1) B
  have hmod : (n + B - 1) % B ≤ B - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ hB)
  omega

private def toVtxBits (n : ℕ) (v : Fin n) : Fin (2 ^ Nat.clog 2 n) :=
  ⟨v.1, lt_of_lt_of_le v.isLt (Nat.le_pow_clog (by norm_num) n)⟩

private def fromVtxBits (n : ℕ) (hn : 0 < n) (u : Fin (2 ^ Nat.clog 2 n)) : Fin n :=
  if h : u.1 < n then ⟨u.1, h⟩ else ⟨0, hn⟩

private theorem fromVtxBits_toVtxBits (n : ℕ) (hn : 0 < n) (v : Fin n) :
    fromVtxBits n hn (toVtxBits n v) = v := by
  simp [fromVtxBits, toVtxBits, v.isLt]

private def vtxBucket (n : ℕ) (hn : 4 ≤ n) (v : Fin n) : Fin (2 ^ Nat.clog 2 (Nat.clog 2 n)) :=
  have hB : 0 < Nat.clog 2 n := (bucket_cap_le n hn).1
  ⟨v.1 % Nat.clog 2 n, lt_of_lt_of_le (Nat.mod_lt _ hB)
    (Nat.le_pow_clog (by norm_num) (Nat.clog 2 n))⟩

private def bucketElem (n : ℕ) (hn : 4 ≤ n)
    (r : Fin (2 ^ Nat.clog 2 (Nat.clog 2 n))) (idx : Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n)) :
    Fin n :=
  ⟨min (n - 1) (idx.1 * Nat.clog 2 n + r.1), by omega⟩

private theorem bucketElem_vtxBucket (n : ℕ) (hn : 4 ≤ n) (v : Fin n) :
    bucketElem n hn (vtxBucket n hn v)
      ⟨v.1 / Nat.clog 2 n, by
        obtain ⟨_hB, hmul⟩ := bucket_cap_le n hn
        exact Nat.div_lt_of_lt_mul
          (lt_of_lt_of_le v.isLt (by simpa [mul_comm] using hmul))⟩ = v := by
  obtain ⟨_hB, _⟩ := bucket_cap_le n hn
  ext
  dsimp [bucketElem, vtxBucket]
  have hdm := Nat.div_add_mod v.1 (Nat.clog 2 n)
  rw [Nat.mul_comm (v.1 / Nat.clog 2 n) (Nat.clog 2 n), hdm]
  exact min_eq_right (Nat.le_pred_of_lt v.isLt)

private def sendPairAlice {Y Z : Type*} (n : ℕ) (hn : 4 ≤ n) (X : Type*)
    (v : X → Fin n) (cand : X → Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n)
    (cont : Fin n → (Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n) → Protocol X Y Z) :
    Protocol X Y Z :=
  let bVtx := Nat.clog 2 n
  let M := (n + Nat.clog 2 n - 1) / Nat.clog 2 n
  aliceSendBits bVtx (fun x => toVtxBits n (v x)) fun vb =>
    aliceSendVec M bVtx (fun x idx => toVtxBits n (cand x idx)) fun cb =>
      cont (fromVtxBits n (by omega) vb) (fun idx => fromVtxBits n (by omega) (cb idx))

private theorem sendPairAlice_run {X Y Z : Type*} (n : ℕ) (hn : 4 ≤ n)
    (v : X → Fin n) (cand : X → Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n)
    (cont : Fin n → (Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n) → Protocol X Y Z)
    (x : X) (y : Y) :
    (sendPairAlice n hn X v cand cont).run x y = (cont (v x) (cand x)).run x y := by
  simp only [sendPairAlice, aliceSendBits_run, aliceSendVec_run, fromVtxBits_toVtxBits]

private theorem sendPairAlice_depth_le {X Y Z : Type*} (n : ℕ) (hn : 4 ≤ n)
    (v : X → Fin n) (cand : X → Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n)
    (cont : Fin n → (Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n) → Protocol X Y Z)
    (D : ℕ) (hD : ∀ u g, (cont u g).depth ≤ D) :
    (sendPairAlice n hn X v cand cont).depth ≤
      (1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n + D := by
  refine (aliceSendBits_depth_le _ _ _ _ fun _ =>
    aliceSendVec_depth_le _ _ _ _ D fun _ => hD _ _).trans_eq ?_
  ring

private theorem sendPairAlice_rounds_alice_le {X Y Z : Type*} (n : ℕ) (hn : 4 ≤ n)
    (v : X → Fin n) (cand : X → Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n)
    (cont : Fin n → (Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n) → Protocol X Y Z)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : ∀ u g, roundsStartingWith .alice (cont u g) ≤ r) :
    roundsStartingWith .alice (sendPairAlice n hn X v cand cont) ≤ r :=
  aliceSendBits_rounds_alice_le _ _ _ r hr1 fun _ =>
    aliceSendVec_rounds_alice_le _ _ _ _ r hr1 fun _ => hr _ _

private def sendPairBob {X Z : Type*} (n : ℕ) (hn : 4 ≤ n) (Y : Type*)
    (v : Y → Fin n) (cand : Y → Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n)
    (cont : Fin n → (Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n) → Protocol X Y Z) :
    Protocol X Y Z :=
  let bVtx := Nat.clog 2 n
  let M := (n + Nat.clog 2 n - 1) / Nat.clog 2 n
  bobSendBits bVtx (fun y => toVtxBits n (v y)) fun vb =>
    bobSendVec M bVtx (fun y idx => toVtxBits n (cand y idx)) fun cb =>
      cont (fromVtxBits n (by omega) vb) (fun idx => fromVtxBits n (by omega) (cb idx))

private theorem sendPairBob_run {X Y Z : Type*} (n : ℕ) (hn : 4 ≤ n)
    (v : Y → Fin n) (cand : Y → Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n)
    (cont : Fin n → (Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n) → Protocol X Y Z)
    (x : X) (y : Y) :
    (sendPairBob n hn Y v cand cont).run x y = (cont (v y) (cand y)).run x y := by
  simp only [sendPairBob, bobSendBits_run, bobSendVec_run, fromVtxBits_toVtxBits]

private theorem sendPairBob_depth_le {X Y Z : Type*} (n : ℕ) (hn : 4 ≤ n)
    (v : Y → Fin n) (cand : Y → Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n)
    (cont : Fin n → (Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n) → Protocol X Y Z)
    (D : ℕ) (hD : ∀ u g, (cont u g).depth ≤ D) :
    (sendPairBob n hn Y v cand cont).depth ≤
      (1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n + D := by
  refine (bobSendBits_depth_le _ _ _ _ fun _ =>
    bobSendVec_depth_le _ _ _ _ D fun _ => hD _ _).trans_eq ?_
  ring

private theorem sendPairBob_rounds_bob_le {X Y Z : Type*} (n : ℕ) (hn : 4 ≤ n)
    (v : Y → Fin n) (cand : Y → Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n)
    (cont : Fin n → (Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n) → Protocol X Y Z)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : ∀ u g, roundsStartingWith .bob (cont u g) ≤ r) :
    roundsStartingWith .bob (sendPairBob n hn Y v cand cont) ≤ r :=
  bobSendBits_rounds_bob_le _ _ _ r hr1 fun _ =>
    bobSendVec_rounds_bob_le _ _ _ _ r hr1 fun _ => hr _ _

private theorem roundsStartingWith_bob_le_succ_alice' {X Y Z : Type*} (q : Protocol X Y Z)
    {r : ℕ} (h : roundsStartingWith .alice q ≤ r) :
    roundsStartingWith .bob q ≤ 1 + r := by
  cases q <;> simp at h ⊢ <;> omega

private theorem roundsStartingWith_alice_le_succ_bob' {X Y Z : Type*} (q : Protocol X Y Z)
    {r : ℕ} (h : roundsStartingWith .bob q ≤ r) :
    roundsStartingWith .alice q ≤ 1 + r := by
  cases q <;> simp at h ⊢ <;> omega

private theorem roundsStartingWith_alice_le_of_bob {X Y Z : Type*} (q : Protocol X Y Z)
    {r : ℕ} (h : roundsStartingWith .bob q ≤ r) :
    roundsStartingWith .alice q ≤ r + 1 := by
  cases q <;> simp at h ⊢ <;> omega

private theorem roundsStartingWith_bob_le_of_alice {X Y Z : Type*} (q : Protocol X Y Z)
    {r : ℕ} (h : roundsStartingWith .alice q ≤ r) :
    roundsStartingWith .bob q ≤ r + 1 := by
  cases q <;> simp at h ⊢ <;> omega

private def aliceStepFn {n k : ℕ} (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) (m : ℕ)
    (v : Fin n) : Fin n :=
  if hm : m < k then
    if _hpar : m % 2 = 0 then fA ⟨m / 2, by omega⟩ v else v
  else v

private def bobStepFn {n k : ℕ} (fB : Fin (k / 2) → Equiv.Perm (Fin n)) (m : ℕ)
    (v : Fin n) : Fin n :=
  if hm : m < k then
    if _hpar : m % 2 = 1 then fB ⟨m / 2, by omega⟩ v else v
  else v

private theorem chaseStep_succ_even {n k : ℕ} (v₀ : Fin n)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) {m : ℕ} (hm : m % 2 = 0) :
    chaseStep n k v₀ fA fB (m + 1) = aliceStepFn fA m (chaseStep n k v₀ fA fB m) := by
  simp [chaseStep_succ, aliceStepFn, hm]

private theorem chaseStep_succ_odd {n k : ℕ} (v₀ : Fin n)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) {m : ℕ} (hm : m % 2 = 1) :
    chaseStep n k v₀ fA fB (m + 1) = bobStepFn fB m (chaseStep n k v₀ fA fB m) := by
  simp [chaseStep_succ, bobStepFn, hm]

private noncomputable def pcChaseLoop (n k : ℕ) (hn : 4 ≤ n) (v₀ : Fin n)
    (tB : Fin (k / 2) → Fin n → Fin (2 ^ Nat.clog 2 (Nat.clog 2 n)))
    (tA : Fin ((k + 1) / 2) → Fin n → Fin (2 ^ Nat.clog 2 (Nat.clog 2 n))) :
    (rem m : ℕ) → (turn : Player) → Fin n →
      (Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n) →
      Protocol (Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
        (Fin (k / 2) → Equiv.Perm (Fin n)) (Fin n)
  | 0, _, _, vCur, _ => .output vCur
  | rem + 1, m, .alice, vCur, cand =>
      let B := Nat.clog 2 n
      let M := (n + B - 1) / B
      let bVtx := Nat.clog 2 n
      let u1 (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) := aliceStepFn fA m vCur
      let u2 (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) :=
        if _h1 : m + 1 < k then
          cand ⟨(u1 fA).1 / B, by
            obtain ⟨_, hmul⟩ := bucket_cap_le n hn
            exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le (u1 fA).isLt
              (by simpa [mul_comm] using hmul))⟩
        else u1 fA
      let u3 (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) := aliceStepFn fA (m + 2) (u2 fA)
      if _hle : k ≤ m + 3 then
        aliceSendBits bVtx (fun fA => toVtxBits n (u3 fA)) fun vb =>
          .output (fromVtxBits n (by omega) vb)
      else
        let nextBucket (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) :=
          if h3 : m + 3 < k ∧ (m + 3) % 2 = 1 then
            tB ⟨(m + 3) / 2, by omega⟩ (u3 fA)
          else ⟨0, by positivity⟩
        let nextCand (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) (idx : Fin M) : Fin n :=
          aliceStepFn fA (m + 4) (bucketElem n hn (nextBucket fA) idx)
        sendPairAlice n hn _ u3 nextCand fun vNext candNext =>
          pcChaseLoop n k hn v₀ tB tA rem (m + 3) .bob vNext candNext
  | rem + 1, m, .bob, vCur, cand =>
      let B := Nat.clog 2 n
      let M := (n + B - 1) / B
      let bVtx := Nat.clog 2 n
      let u1 (fB : Fin (k / 2) → Equiv.Perm (Fin n)) := bobStepFn fB m vCur
      let u2 (fB : Fin (k / 2) → Equiv.Perm (Fin n)) :=
        if _h1 : m + 1 < k then
          cand ⟨(u1 fB).1 / B, by
            obtain ⟨_, hmul⟩ := bucket_cap_le n hn
            exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le (u1 fB).isLt
              (by simpa [mul_comm] using hmul))⟩
        else u1 fB
      let u3 (fB : Fin (k / 2) → Equiv.Perm (Fin n)) := bobStepFn fB (m + 2) (u2 fB)
      if _hle : k ≤ m + 3 then
        bobSendBits bVtx (fun fB => toVtxBits n (u3 fB)) fun vb =>
          .output (fromVtxBits n (by omega) vb)
      else
        let nextBucket (fB : Fin (k / 2) → Equiv.Perm (Fin n)) :=
          if h3 : m + 3 < k ∧ (m + 3) % 2 = 0 then
            tA ⟨(m + 3) / 2, by omega⟩ (u3 fB)
          else ⟨0, by positivity⟩
        let nextCand (fB : Fin (k / 2) → Equiv.Perm (Fin n)) (idx : Fin M) : Fin n :=
          bobStepFn fB (m + 4) (bucketElem n hn (nextBucket fB) idx)
        sendPairBob n hn _ u3 nextCand fun vNext candNext =>
          pcChaseLoop n k hn v₀ tB tA rem (m + 3) .alice vNext candNext

private theorem pcChaseLoop_run (n k : ℕ) (hn : 4 ≤ n) (v₀ : Fin n)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) (fB : Fin (k / 2) → Equiv.Perm (Fin n))
    (tB : Fin (k / 2) → Fin n → Fin (2 ^ Nat.clog 2 (Nat.clog 2 n)))
    (tA : Fin ((k + 1) / 2) → Fin n → Fin (2 ^ Nat.clog 2 (Nat.clog 2 n)))
    (htB : tB = fun j u => vtxBucket n hn (fB j u))
    (htA : tA = fun i u => vtxBucket n hn (fA i u)) :
    ∀ (rem m : ℕ) (turn : Player) (vCur : Fin n)
      (cand : Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n),
      k ≤ m + 3 * rem →
      m % 2 = (match turn with | .alice => 0 | .bob => 1) →
      vCur = chaseStep n k v₀ fA fB m →
      (m + 1 < k →
        cand ⟨(chaseStep n k v₀ fA fB (m + 1)).1 / Nat.clog 2 n, by
          obtain ⟨_, hmul⟩ := bucket_cap_le n hn
          exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le (chaseStep n k v₀ fA fB (m + 1)).isLt
            (by simpa [mul_comm] using hmul))⟩ =
          chaseStep n k v₀ fA fB (m + 2)) →
      (pcChaseLoop n k hn v₀ tB tA rem m turn vCur cand).run fA fB =
        chaseStep n k v₀ fA fB k := by
  intro rem
  induction rem with
  | zero =>
      intro m turn vCur cand hkm _ hv _
      simp only [pcChaseLoop, Protocol.run]
      have hmk : k ≤ m := by omega
      rw [hv, chaseStep_eq_of_le n k v₀ fA fB hmk]
  | succ rem ih =>
      intro m turn vCur cand hkm hm_par hv hcand
      cases turn with
      | alice =>
          have hm0 : m % 2 = 0 := hm_par
          have hm2 : (m + 2) % 2 = 0 := by omega
          have hu1 : aliceStepFn fA m vCur = chaseStep n k v₀ fA fB (m + 1) := by
            rw [hv, ← chaseStep_succ_even v₀ fA fB hm0]
          have hu2 : (if _h1 : m + 1 < k then
                cand ⟨(aliceStepFn fA m vCur).1 / Nat.clog 2 n, by
                  obtain ⟨_, hmul⟩ := bucket_cap_le n hn
                  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le (aliceStepFn fA m vCur).isLt
                    (by simpa [mul_comm] using hmul))⟩
              else aliceStepFn fA m vCur) = chaseStep n k v₀ fA fB (m + 2) := by
            by_cases h1 : m + 1 < k
            · rw [dite_eq_left h1]
              simp only [hu1]
              exact hcand h1
            · rw [dite_eq_right h1, hu1]
              have hk1 : k ≤ m + 1 := by omega
              rw [chaseStep_eq_of_le n k v₀ fA fB hk1,
                chaseStep_eq_of_le n k v₀ fA fB (by omega : k ≤ m + 2)]
          have hu3 : aliceStepFn fA (m + 2) (if _h1 : m + 1 < k then
                cand ⟨(aliceStepFn fA m vCur).1 / Nat.clog 2 n, by
                  obtain ⟨_, hmul⟩ := bucket_cap_le n hn
                  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le (aliceStepFn fA m vCur).isLt
                    (by simpa [mul_comm] using hmul))⟩
              else aliceStepFn fA m vCur) = chaseStep n k v₀ fA fB (m + 3) := by
            rw [hu2, ← chaseStep_succ_even v₀ fA fB hm2]
          dsimp only [pcChaseLoop]
          by_cases hle : k ≤ m + 3
          · rw [dite_eq_left hle, aliceSendBits_run]
            simp only [Protocol.run, fromVtxBits_toVtxBits]
            rw [hu3, chaseStep_eq_of_le n k v₀ fA fB hle]
          · rw [dite_eq_right hle, sendPairAlice_run]
            refine ih (m + 3) .bob _ _ (by omega) (by dsimp only; omega) hu3 fun h4 => ?_
            have h3 : m + 3 < k := by omega
            have h3odd : (m + 3) % 2 = 1 := by omega
            have hm4even : (m + 4) % 2 = 0 := by omega
            rw [dite_eq_left ⟨h3, h3odd⟩, hu3, htB]
            have hnb : vtxBucket n hn (fB ⟨(m + 3) / 2, by omega⟩ (chaseStep n k v₀ fA fB (m + 3)))
                = vtxBucket n hn (chaseStep n k v₀ fA fB (m + 4)) := by
              rw [chaseStep_succ_odd v₀ fA fB h3odd]
              simp [bobStepFn, h3, h3odd]
            dsimp only
            rw [hnb, bucketElem_vtxBucket, ← chaseStep_succ_even v₀ fA fB hm4even]
      | bob =>
          have hm1 : m % 2 = 1 := hm_par
          have hm2 : (m + 2) % 2 = 1 := by omega
          have hu1 : bobStepFn fB m vCur = chaseStep n k v₀ fA fB (m + 1) := by
            rw [hv, ← chaseStep_succ_odd v₀ fA fB hm1]
          have hu2 : (if _h1 : m + 1 < k then
                cand ⟨(bobStepFn fB m vCur).1 / Nat.clog 2 n, by
                  obtain ⟨_, hmul⟩ := bucket_cap_le n hn
                  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le (bobStepFn fB m vCur).isLt
                    (by simpa [mul_comm] using hmul))⟩
              else bobStepFn fB m vCur) = chaseStep n k v₀ fA fB (m + 2) := by
            by_cases h1 : m + 1 < k
            · rw [dite_eq_left h1]
              simp only [hu1]
              exact hcand h1
            · rw [dite_eq_right h1, hu1]
              have hk1 : k ≤ m + 1 := by omega
              rw [chaseStep_eq_of_le n k v₀ fA fB hk1,
                chaseStep_eq_of_le n k v₀ fA fB (by omega : k ≤ m + 2)]
          have hu3 : bobStepFn fB (m + 2) (if _h1 : m + 1 < k then
                cand ⟨(bobStepFn fB m vCur).1 / Nat.clog 2 n, by
                  obtain ⟨_, hmul⟩ := bucket_cap_le n hn
                  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le (bobStepFn fB m vCur).isLt
                    (by simpa [mul_comm] using hmul))⟩
              else bobStepFn fB m vCur) = chaseStep n k v₀ fA fB (m + 3) := by
            rw [hu2, ← chaseStep_succ_odd v₀ fA fB hm2]
          dsimp only [pcChaseLoop]
          by_cases hle : k ≤ m + 3
          · rw [dite_eq_left hle, bobSendBits_run]
            simp only [Protocol.run, fromVtxBits_toVtxBits]
            rw [hu3, chaseStep_eq_of_le n k v₀ fA fB hle]
          · rw [dite_eq_right hle, sendPairBob_run]
            refine ih (m + 3) .alice _ _ (by omega) (by dsimp only; omega) hu3 fun h4 => ?_
            have h3 : m + 3 < k := by omega
            have h3even : (m + 3) % 2 = 0 := by omega
            have hm4odd : (m + 4) % 2 = 1 := by omega
            rw [dite_eq_left ⟨h3, h3even⟩, hu3, htA]
            have hnb : vtxBucket n hn (fA ⟨(m + 3) / 2, by omega⟩ (chaseStep n k v₀ fA fB (m + 3)))
                = vtxBucket n hn (chaseStep n k v₀ fA fB (m + 4)) := by
              rw [chaseStep_succ_even v₀ fA fB h3even]
              simp [aliceStepFn, h3, h3even]
            dsimp only
            rw [hnb, bucketElem_vtxBucket, ← chaseStep_succ_odd v₀ fA fB hm4odd]

private theorem pcChaseLoop_depth_le (n k : ℕ) (hn : 4 ≤ n) (v₀ : Fin n)
    (tB : Fin (k / 2) → Fin n → Fin (2 ^ Nat.clog 2 (Nat.clog 2 n)))
    (tA : Fin ((k + 1) / 2) → Fin n → Fin (2 ^ Nat.clog 2 (Nat.clog 2 n))) :
    ∀ (rem m : ℕ) (turn : Player) (vCur : Fin n)
      (cand : Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n),
      (pcChaseLoop n k hn v₀ tB tA rem m turn vCur cand).depth ≤
        rem * ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; simp [pcChaseLoop]
  | succ rem ih =>
      intro m turn vCur cand
      cases turn <;> dsimp only [pcChaseLoop] <;> by_cases hle : k ≤ m + 3
      · rw [dite_eq_left hle]
        refine (aliceSendBits_depth_le _ _ _ 0 fun _ => by simp).trans ?_
        have hstep : Nat.clog 2 n ≤
            (1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n :=
          Nat.le_mul_of_pos_left _ (by positivity)
        nlinarith
      · rw [dite_eq_right hle]
        refine (sendPairAlice_depth_le n hn _ _ _ _ fun _ _ => ih _ _ _ _).trans ?_
        have : (rem + 1) * ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n) =
            (1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n +
              rem * ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n) := by ring
        omega
      · rw [dite_eq_left hle]
        refine (bobSendBits_depth_le _ _ _ 0 fun _ => by simp).trans ?_
        have hstep : Nat.clog 2 n ≤
            (1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n :=
          Nat.le_mul_of_pos_left _ (by positivity)
        nlinarith
      · rw [dite_eq_right hle]
        refine (sendPairBob_depth_le n hn _ _ _ _ fun _ _ => ih _ _ _ _).trans ?_
        have : (rem + 1) * ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n) =
            (1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n +
              rem * ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n) := by ring
        omega

private theorem pcChaseLoop_rounds_le (n k : ℕ) (hn : 4 ≤ n) (v₀ : Fin n)
    (tB : Fin (k / 2) → Fin n → Fin (2 ^ Nat.clog 2 (Nat.clog 2 n)))
    (tA : Fin ((k + 1) / 2) → Fin n → Fin (2 ^ Nat.clog 2 (Nat.clog 2 n))) :
    ∀ (rem m : ℕ) (turn : Player) (vCur : Fin n)
      (cand : Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n),
      roundsStartingWith turn (pcChaseLoop n k hn v₀ tB tA rem m turn vCur cand) ≤ rem := by
  intro rem
  induction rem with
  | zero => intro _ turn _ _; cases turn <;> simp [pcChaseLoop]
  | succ rem ih =>
      intro m turn vCur cand
      cases turn <;> dsimp only [pcChaseLoop] <;> by_cases hle : k ≤ m + 3
      · rw [dite_eq_left hle]
        exact aliceSendBits_rounds_alice_le _ _ _ (rem + 1) (by omega) fun _ => by simp
      · rw [dite_eq_right hle]
        exact sendPairAlice_rounds_alice_le n hn _ _ _ (rem + 1) (by omega) fun _ _ =>
          roundsStartingWith_alice_le_of_bob _ (ih _ _ _ _)
      · rw [dite_eq_left hle]
        exact bobSendBits_rounds_bob_le _ _ _ (rem + 1) (by omega) fun _ => by simp
      · rw [dite_eq_right hle]
        exact sendPairBob_rounds_bob_le n hn _ _ _ (rem + 1) (by omega) fun _ _ =>
          roundsStartingWith_bob_le_of_alice _ (ih _ _ _ _)

private noncomputable def pcUpperProt (n k k' : ℕ) (hn : 4 ≤ n) (v₀ : Fin n) :
    Protocol (Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
      (Fin (k / 2) → Equiv.Perm (Fin n)) (Fin n) :=
  let B := Nat.clog 2 n
  let bSmall := Nat.clog 2 B
  let M := (n + B - 1) / B
  bobSendTable (k / 2) n bSmall (fun fB j u => vtxBucket n hn (fB j u)) fun tB =>
    aliceSendTable ((k + 1) / 2) n bSmall (fun fA i u => vtxBucket n hn (fA i u)) fun tA =>
      if _hk1 : k ≤ 1 then
        aliceSendBits B (fun fA => toVtxBits n (aliceStepFn fA 0 v₀)) fun vb =>
          .output (fromVtxBits n (by omega) vb)
      else
        let v1 (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) := aliceStepFn fA 0 v₀
        let b1 (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) :=
          tB ⟨0, by omega⟩ (v1 fA)
        let cand1 (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) (idx : Fin M) : Fin n :=
          aliceStepFn fA 2 (bucketElem n hn (b1 fA) idx)
        sendPairAlice n hn _ v1 cand1 fun vNext candNext =>
          pcChaseLoop n k hn v₀ tB tA (k' - 2) 1 .bob vNext candNext

private theorem pcUpperProt_run (n k k' : ℕ) (hn : 4 ≤ n) (hk' : k + 5 ≤ 3 * k') (v₀ : Fin n) :
    (pcUpperProt n k k' hn v₀).run = pcFun n k v₀ := by
  funext fA fB
  simp only [pcUpperProt, bobSendTable_run, aliceSendTable_run, pcFun_eq_chaseStep]
  by_cases hk1 : k ≤ 1
  · rw [dite_eq_left hk1, aliceSendBits_run]
    simp only [Protocol.run, fromVtxBits_toVtxBits]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
    · simp [aliceStepFn]
    · simp [aliceStepFn, chaseStep_succ]
  · rw [dite_eq_right hk1, sendPairAlice_run]
    refine pcChaseLoop_run n k hn v₀ fA fB _ _ rfl rfl (k' - 2) 1 .bob _ _ (by omega) rfl
      ?_ (fun h2 => ?_)
    · rw [chaseStep_succ_even v₀ fA fB rfl]
      rfl
    · have hkgt : 1 < k := by omega
      have h1eq : aliceStepFn fA 0 v₀ = chaseStep n k v₀ fA fB 1 :=
        (chaseStep_succ_even v₀ fA fB rfl).symm
      have hb1 : vtxBucket n hn (fB ⟨0, by omega⟩ (aliceStepFn fA 0 v₀)) =
          vtxBucket n hn (chaseStep n k v₀ fA fB 2) := by
        rw [h1eq, chaseStep_succ_odd v₀ fA fB (m := 1) rfl]
        simp [bobStepFn, hkgt]
      rw [hb1, bucketElem_vtxBucket, ← chaseStep_succ_even v₀ fA fB rfl]

private theorem pcUpperProt_rounds (n k k' : ℕ) (hn : 4 ≤ n) (hk' : 2 ≤ k') (v₀ : Fin n) :
    roundsStartingWith .bob (pcUpperProt n k k' hn v₀) ≤ k' := by
  dsimp only [pcUpperProt]
  refine bobSendTable_rounds_alice_le _ _ _ _ _ k' (by omega) fun tB =>
    (roundsStartingWith_bob_le_of_alice _
      (aliceSendTable_rounds_alice_le _ _ _ _ _ (k' - 1) (by omega) fun tA => ?_)).trans_eq
      (by omega)
  split_ifs
  · exact aliceSendBits_rounds_alice_le _ _ _ (k' - 1) (by omega) fun _ => by simp
  · exact sendPairAlice_rounds_alice_le n hn _ _ _ (k' - 1) (by omega) fun _ _ =>
      (roundsStartingWith_alice_le_of_bob _ (pcChaseLoop_rounds_le n k hn v₀ tB tA _ _ _ _ _)).trans
        (by omega)

private theorem pcUpperProt_depth (n k k' : ℕ) (hn : 4 ≤ n) (hk' : 2 ≤ k') (v₀ : Fin n) :
    (pcUpperProt n k k' hn v₀).depth ≤
      (k / 2 + (k + 1) / 2) * n * Nat.clog 2 (Nat.clog 2 n) +
        (k' - 1) * ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n) := by
  dsimp only [pcUpperProt]
  refine (bobSendTable_depth_le _ _ _ _ _
    ((k + 1) / 2 * n * Nat.clog 2 (Nat.clog 2 n) +
      (k' - 1) * ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n)) fun tB =>
    aliceSendTable_depth_le _ _ _ _ _
      ((k' - 1) * ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n)) fun tA => ?_).trans
      ?_
  · split_ifs
    · refine (aliceSendBits_depth_le _ _ _ 0 fun _ => by simp).trans ?_
      have hB_le : Nat.clog 2 n ≤
          (1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n :=
        Nat.le_mul_of_pos_left _ (by positivity)
      have hk1 : 1 ≤ k' - 1 := by omega
      exact hB_le.trans (Nat.le_mul_of_pos_left _ hk1)
    · refine (sendPairAlice_depth_le n hn _ _ _ _ fun _ _ =>
        pcChaseLoop_depth_le n k hn v₀ tB tA (k' - 2) 1 .bob _ _).trans_eq ?_
      have hmul : 1 + (k' - 2) = k' - 1 := by omega
      calc (1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n +
            (k' - 2) * ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n)
          = (1 + (k' - 2)) *
              ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n) := by ring
        _ = (k' - 1) * ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n) := by
            rw [hmul]
  · have : k / 2 * n * Nat.clog 2 (Nat.clog 2 n) +
        ((k + 1) / 2 * n * Nat.clog 2 (Nat.clog 2 n) +
          (k' - 1) * ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n)) =
        (k / 2 + (k + 1) / 2) * n * Nat.clog 2 (Nat.clog 2 n) +
          (k' - 1) * ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n) := by ring
    exact le_of_eq this

private def boolToBit (b : Bool) : Fin (2 ^ 1) :=
  if b then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩

private def bitToBool (u : Fin (2 ^ 1)) : Bool :=
  decide (u.1 = 1)

private theorem bitToBool_boolToBit (b : Bool) : bitToBool (boolToBit b) = b := by
  cases b <;> rfl

private noncomputable def bpcChaseLoop (n k k' : ℕ) (hn : 4 ≤ n) (v₀ : Fin n)
    (tB : Fin (k / 2) → Fin n → Fin (2 ^ Nat.clog 2 (Nat.clog 2 n)))
    (tA : Fin ((k + 1) / 2) → Fin n → Fin (2 ^ Nat.clog 2 (Nat.clog 2 n))) :
    (rem m i : ℕ) → (turn : Player) → Fin n →
      (Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n) → (Fin n → Bool) →
      Protocol (Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
        (Fin (k / 2) → Equiv.Perm (Fin n)) Bool
  | 0, _, _, _, vCur, _, chi => .output (chi vCur)
  | 1, m, _, .alice, vCur, cand, chi =>
      let B := Nat.clog 2 n
      let u1 (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) := aliceStepFn fA m vCur
      let u2 (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) :=
        if _h1 : m + 1 < k then
          cand ⟨(u1 fA).1 / B, by
            obtain ⟨_, hmul⟩ := bucket_cap_le n hn
            exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le (u1 fA).isLt
              (by simpa [mul_comm] using hmul))⟩
        else u1 fA
      let u3 (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) := aliceStepFn fA (m + 2) (u2 fA)
      aliceSendBits 1 (fun fA => boolToBit (chi (u3 fA))) fun b => .output (bitToBool b)
  | 1, m, _, .bob, vCur, cand, chi =>
      let B := Nat.clog 2 n
      let u1 (fB : Fin (k / 2) → Equiv.Perm (Fin n)) := bobStepFn fB m vCur
      let u2 (fB : Fin (k / 2) → Equiv.Perm (Fin n)) :=
        if _h1 : m + 1 < k then
          cand ⟨(u1 fB).1 / B, by
            obtain ⟨_, hmul⟩ := bucket_cap_le n hn
            exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le (u1 fB).isLt
              (by simpa [mul_comm] using hmul))⟩
        else u1 fB
      let u3 (fB : Fin (k / 2) → Equiv.Perm (Fin n)) := bobStepFn fB (m + 2) (u2 fB)
      bobSendBits 1 (fun fB => boolToBit (chi (u3 fB))) fun b => .output (bitToBool b)
  | rem + 2, m, i, .alice, vCur, cand, chi =>
      let B := Nat.clog 2 n
      let M := (n + B - 1) / B
      let s := 4 * k' - 6 - i
      let u1 (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) := aliceStepFn fA m vCur
      let u2 (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) :=
        if _h1 : m + 1 < k then
          cand ⟨(u1 fA).1 / B, by
            obtain ⟨_, hmul⟩ := bucket_cap_le n hn
            exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le (u1 fA).isLt
              (by simpa [mul_comm] using hmul))⟩
        else u1 fA
      let u3 (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) := aliceStepFn fA (m + 2) (u2 fA)
      let nextBucket (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) :=
        if h3 : m + 3 < k ∧ (m + 3) % 2 = 1 then
          tB ⟨(m + 3) / 2, by omega⟩ (u3 fA)
        else ⟨0, by positivity⟩
      let nextCand (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) (idx : Fin M) : Fin n :=
        aliceStepFn fA (m + 4) (bucketElem n hn (nextBucket fA) idx)
      let nextChi (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) (u : Fin n) : Bool :=
        chi (aliceStepFn fA s u)
      sendPairAlice n hn _ u3 nextCand fun vNext candNext =>
        aliceSendVec n 1 (fun fA u => boolToBit (nextChi fA u)) fun chiBits =>
          bpcChaseLoop n k k' hn v₀ tB tA (rem + 1) (m + 3) (i + 1) .bob vNext candNext
            (fun u => bitToBool (chiBits u))
  | rem + 2, m, i, .bob, vCur, cand, chi =>
      let B := Nat.clog 2 n
      let M := (n + B - 1) / B
      let s := 4 * k' - 6 - i
      let u1 (fB : Fin (k / 2) → Equiv.Perm (Fin n)) := bobStepFn fB m vCur
      let u2 (fB : Fin (k / 2) → Equiv.Perm (Fin n)) :=
        if _h1 : m + 1 < k then
          cand ⟨(u1 fB).1 / B, by
            obtain ⟨_, hmul⟩ := bucket_cap_le n hn
            exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le (u1 fB).isLt
              (by simpa [mul_comm] using hmul))⟩
        else u1 fB
      let u3 (fB : Fin (k / 2) → Equiv.Perm (Fin n)) := bobStepFn fB (m + 2) (u2 fB)
      let nextBucket (fB : Fin (k / 2) → Equiv.Perm (Fin n)) :=
        if h3 : m + 3 < k ∧ (m + 3) % 2 = 0 then
          tA ⟨(m + 3) / 2, by omega⟩ (u3 fB)
        else ⟨0, by positivity⟩
      let nextCand (fB : Fin (k / 2) → Equiv.Perm (Fin n)) (idx : Fin M) : Fin n :=
        bobStepFn fB (m + 4) (bucketElem n hn (nextBucket fB) idx)
      let nextChi (fB : Fin (k / 2) → Equiv.Perm (Fin n)) (u : Fin n) : Bool :=
        chi (bobStepFn fB s u)
      sendPairBob n hn _ u3 nextCand fun vNext candNext =>
        bobSendVec n 1 (fun fB u => boolToBit (nextChi fB u)) fun chiBits =>
          bpcChaseLoop n k k' hn v₀ tB tA (rem + 1) (m + 3) (i + 1) .alice vNext candNext
            (fun u => bitToBool (chiBits u))

private theorem bpcChaseLoop_run (n k k' : ℕ) (hn : 4 ≤ n) (v₀ : Fin n)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) (fB : Fin (k / 2) → Equiv.Perm (Fin n))
    (tB : Fin (k / 2) → Fin n → Fin (2 ^ Nat.clog 2 (Nat.clog 2 n)))
    (tA : Fin ((k + 1) / 2) → Fin n → Fin (2 ^ Nat.clog 2 (Nat.clog 2 n)))
    (htB : tB = fun j u => vtxBucket n hn (fB j u))
    (htA : tA = fun i u => vtxBucket n hn (fA i u)) :
    ∀ (rem : ℕ) (m i : ℕ) (turn : Player) (vCur : Fin n)
      (cand : Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n) (chi : Fin n → Bool),
      1 ≤ rem →
      m + 3 * rem = 3 * k' - 5 →
      i + rem = k' + 1 →
      1 ≤ i →
      m % 2 = (match turn with | .alice => 0 | .bob => 1) →
      i % 2 = (match turn with | .alice => 0 | .bob => 1) →
      vCur = chaseStep n k v₀ fA fB m →
      (m + 1 < k →
        cand ⟨(chaseStep n k v₀ fA fB (m + 1)).1 / Nat.clog 2 n, by
          obtain ⟨_, hmul⟩ := bucket_cap_le n hn
          exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le (chaseStep n k v₀ fA fB (m + 1)).isLt
            (by simpa [mul_comm] using hmul))⟩ =
          chaseStep n k v₀ fA fB (m + 2)) →
      chi (chaseStep n k v₀ fA fB (min k (4 * k' - 6 - (i - 1)))) =
        bpcFun n k v₀ fA fB →
      (bpcChaseLoop n k k' hn v₀ tB tA rem m i turn vCur cand chi).run fA fB =
        bpcFun n k v₀ fA fB := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ h1; omega
  | succ rem ih =>
      intro m i turn vCur cand chi _ hm3 hi_eq hi1 hm_par hi_par hv hcand hchi
      have compute_u3_alice : ∀ (hma : m % 2 = 0),
          aliceStepFn fA (m + 2) (if _h1 : m + 1 < k then
            cand ⟨(aliceStepFn fA m vCur).1 / Nat.clog 2 n, by
              obtain ⟨_, hmul⟩ := bucket_cap_le n hn
              exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le (aliceStepFn fA m vCur).isLt
                (by simpa [mul_comm] using hmul))⟩
          else aliceStepFn fA m vCur) = chaseStep n k v₀ fA fB (m + 3) := by
        intro hma
        have hu1 : aliceStepFn fA m vCur = chaseStep n k v₀ fA fB (m + 1) := by
          rw [hv, ← chaseStep_succ_even v₀ fA fB hma]
        have hu2 : (if _h1 : m + 1 < k then
              cand ⟨(aliceStepFn fA m vCur).1 / Nat.clog 2 n, by
                obtain ⟨_, hmul⟩ := bucket_cap_le n hn
                exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le (aliceStepFn fA m vCur).isLt
                  (by simpa [mul_comm] using hmul))⟩
            else aliceStepFn fA m vCur) = chaseStep n k v₀ fA fB (m + 2) := by
          by_cases h1 : m + 1 < k
          · rw [dite_eq_left h1]; simp only [hu1]; exact hcand h1
          · rw [dite_eq_right h1, hu1]
            rw [chaseStep_eq_of_le n k v₀ fA fB (by omega : k ≤ m + 1),
              chaseStep_eq_of_le n k v₀ fA fB (by omega : k ≤ m + 2)]
        rw [hu2, ← chaseStep_succ_even v₀ fA fB (by omega : (m + 2) % 2 = 0)]
      have compute_u3_bob : ∀ (hmb : m % 2 = 1),
          bobStepFn fB (m + 2) (if _h1 : m + 1 < k then
            cand ⟨(bobStepFn fB m vCur).1 / Nat.clog 2 n, by
              obtain ⟨_, hmul⟩ := bucket_cap_le n hn
              exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le (bobStepFn fB m vCur).isLt
                (by simpa [mul_comm] using hmul))⟩
          else bobStepFn fB m vCur) = chaseStep n k v₀ fA fB (m + 3) := by
        intro hmb
        have hu1 : bobStepFn fB m vCur = chaseStep n k v₀ fA fB (m + 1) := by
          rw [hv, ← chaseStep_succ_odd v₀ fA fB hmb]
        have hu2 : (if _h1 : m + 1 < k then
              cand ⟨(bobStepFn fB m vCur).1 / Nat.clog 2 n, by
                obtain ⟨_, hmul⟩ := bucket_cap_le n hn
                exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le (bobStepFn fB m vCur).isLt
                  (by simpa [mul_comm] using hmul))⟩
            else bobStepFn fB m vCur) = chaseStep n k v₀ fA fB (m + 2) := by
          by_cases h1 : m + 1 < k
          · rw [dite_eq_left h1]; simp only [hu1]; exact hcand h1
          · rw [dite_eq_right h1, hu1]
            rw [chaseStep_eq_of_le n k v₀ fA fB (by omega : k ≤ m + 1),
              chaseStep_eq_of_le n k v₀ fA fB (by omega : k ≤ m + 2)]
        rw [hu2, ← chaseStep_succ_odd v₀ fA fB (by omega : (m + 2) % 2 = 1)]
      rcases rem with _ | rem
      · have hk'i : i = k' := by omega
        have hm3_eq : m + 3 = 3 * k' - 5 := by omega
        have hmin_eq : 4 * k' - 6 - (i - 1) = 3 * k' - 5 := by omega
        cases turn with
        | alice =>
            simp only [bpcChaseLoop, aliceSendBits_run, Protocol.run, bitToBool_boolToBit]
            rw [compute_u3_alice hm_par, hm3_eq]
            by_cases hkm : k ≤ 3 * k' - 5
            · have he1 : min k (4 * k' - 6 - (i - 1)) = k := by omega
              rw [chaseStep_eq_of_le n k v₀ fA fB hkm]
              simpa [he1] using hchi
            · have he1 : min k (4 * k' - 6 - (i - 1)) = 3 * k' - 5 := by omega
              simpa [he1] using hchi
        | bob =>
            simp only [bpcChaseLoop, bobSendBits_run, Protocol.run, bitToBool_boolToBit]
            rw [compute_u3_bob hm_par, hm3_eq]
            by_cases hkm : k ≤ 3 * k' - 5
            · have he1 : min k (4 * k' - 6 - (i - 1)) = k := by omega
              rw [chaseStep_eq_of_le n k v₀ fA fB hkm]
              simpa [he1] using hchi
            · have he1 : min k (4 * k' - 6 - (i - 1)) = 3 * k' - 5 := by omega
              simpa [he1] using hchi
      · have hi_le : i ≤ k' - 1 := by omega
        have hk'_ge : 2 ≤ k' := by omega
        cases turn with
        | alice =>
            dsimp only at hm_par hi_par
            simp only [bpcChaseLoop, sendPairAlice_run, aliceSendVec_run]
            have hu3 := compute_u3_alice hm_par
            have hchi_fn : (fun u => bitToBool (boolToBit (chi (aliceStepFn fA (4 * k' - 6 - i)
                u)))) = fun u => chi (aliceStepFn fA (4 * k' - 6 - i) u) := by
              ext u; exact bitToBool_boolToBit _
            rw [hchi_fn]
            refine ih (m + 3) (i + 1) .bob _ _ _ (by omega) (by omega) (by omega) (by omega)
              (by dsimp only; omega) (by dsimp only; omega) hu3 (fun h4 => ?_) ?_
            · have h3 : m + 3 < k := by omega
              have h3odd : (m + 3) % 2 = 1 := by omega
              have hm4even : (m + 4) % 2 = 0 := by omega
              rw [dite_eq_left ⟨h3, h3odd⟩, hu3, htB]
              have hnb : vtxBucket n hn (fB ⟨(m + 3) / 2, by omega⟩
                  (chaseStep n k v₀ fA fB (m + 3))) =
                  vtxBucket n hn (chaseStep n k v₀ fA fB (m + 4)) := by
                rw [chaseStep_succ_odd v₀ fA fB h3odd]
                simp [bobStepFn, h3, h3odd]
              dsimp only
              rw [hnb, bucketElem_vtxBucket, ← chaseStep_succ_even v₀ fA fB hm4even]
            · set s := 4 * k' - 6 - i
              have hs_even : s % 2 = 0 := by omega
              have hs1_eq : 4 * k' - 6 - (i - 1) = s + 1 := by omega
              have hi1_eq : 4 * k' - 6 - (i + 1 - 1) = s := by omega
              rw [hi1_eq]
              by_cases hsk : s < k
              · have hm1 : min k s = s := by omega
                have hm2 : min k (4 * k' - 6 - (i - 1)) = s + 1 := by omega
                rw [hm1, ← chaseStep_succ_even v₀ fA fB hs_even]
                simpa [hm2] using hchi
              · have hm1 : min k s = k := by omega
                have hm2 : min k (4 * k' - 6 - (i - 1)) = k := by omega
                rw [hm1]
                simpa [aliceStepFn, hsk, hm2] using hchi
        | bob =>
            dsimp only at hm_par hi_par
            simp only [bpcChaseLoop, sendPairBob_run, bobSendVec_run]
            have hu3 := compute_u3_bob hm_par
            have hchi_fn : (fun u => bitToBool (boolToBit (chi (bobStepFn fB (4 * k' - 6 - i)
                u)))) = fun u => chi (bobStepFn fB (4 * k' - 6 - i) u) := by
              ext u; exact bitToBool_boolToBit _
            rw [hchi_fn]
            refine ih (m + 3) (i + 1) .alice _ _ _ (by omega) (by omega) (by omega) (by omega)
              (by dsimp only; omega) (by dsimp only; omega) hu3 (fun h4 => ?_) ?_
            · have h3 : m + 3 < k := by omega
              have h3even : (m + 3) % 2 = 0 := by omega
              have hm4odd : (m + 4) % 2 = 1 := by omega
              rw [dite_eq_left ⟨h3, h3even⟩, hu3, htA]
              have hnb : vtxBucket n hn (fA ⟨(m + 3) / 2, by omega⟩
                  (chaseStep n k v₀ fA fB (m + 3))) =
                  vtxBucket n hn (chaseStep n k v₀ fA fB (m + 4)) := by
                rw [chaseStep_succ_even v₀ fA fB h3even]
                simp [aliceStepFn, h3, h3even]
              dsimp only
              rw [hnb, bucketElem_vtxBucket, ← chaseStep_succ_odd v₀ fA fB hm4odd]
            · set s := 4 * k' - 6 - i
              have hs_odd : s % 2 = 1 := by omega
              have hi1_eq : 4 * k' - 6 - (i + 1 - 1) = s := by omega
              rw [hi1_eq]
              by_cases hsk : s < k
              · have hm1 : min k s = s := by omega
                have hm2 : min k (4 * k' - 6 - (i - 1)) = s + 1 := by omega
                rw [hm1, ← chaseStep_succ_odd v₀ fA fB hs_odd]
                simpa [hm2] using hchi
              · have hm1 : min k s = k := by omega
                have hm2 : min k (4 * k' - 6 - (i - 1)) = k := by omega
                rw [hm1]
                simpa [bobStepFn, hsk, hm2] using hchi

private theorem bpcChaseLoop_depth_le (n k k' : ℕ) (hn : 4 ≤ n) (v₀ : Fin n)
    (tB : Fin (k / 2) → Fin n → Fin (2 ^ Nat.clog 2 (Nat.clog 2 n)))
    (tA : Fin ((k + 1) / 2) → Fin n → Fin (2 ^ Nat.clog 2 (Nat.clog 2 n))) :
    ∀ (rem m i : ℕ) (turn : Player) (vCur : Fin n)
      (cand : Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n) (chi : Fin n → Bool),
      1 ≤ rem →
      (bpcChaseLoop n k k' hn v₀ tB tA rem m i turn vCur cand chi).depth ≤
        (rem - 1) * ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n + n) + 1 := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ h1; omega
  | succ rem ih =>
      intro m i turn vCur cand chi _
      rcases rem with _ | rem
      · cases turn <;> dsimp only [bpcChaseLoop]
        · exact (aliceSendBits_depth_le 1 _ _ 0 fun _ => by simp).trans_eq (by simp)
        · exact (bobSendBits_depth_le 1 _ _ 0 fun _ => by simp).trans_eq (by simp)
      · cases turn <;> dsimp only [bpcChaseLoop]
        · refine (sendPairAlice_depth_le n hn _ _ _ _ fun _ _ =>
            aliceSendVec_depth_le n 1 _ _ _ fun _ =>
              ih _ _ _ _ _ _ (by omega)).trans_eq ?_
          simp only [Nat.add_sub_cancel]
          ring
        · refine (sendPairBob_depth_le n hn _ _ _ _ fun _ _ =>
            bobSendVec_depth_le n 1 _ _ _ fun _ =>
              ih _ _ _ _ _ _ (by omega)).trans_eq ?_
          simp only [Nat.add_sub_cancel]
          ring

private theorem bpcChaseLoop_rounds_le (n k k' : ℕ) (hn : 4 ≤ n) (v₀ : Fin n)
    (tB : Fin (k / 2) → Fin n → Fin (2 ^ Nat.clog 2 (Nat.clog 2 n)))
    (tA : Fin ((k + 1) / 2) → Fin n → Fin (2 ^ Nat.clog 2 (Nat.clog 2 n))) :
    ∀ (rem m i : ℕ) (turn : Player) (vCur : Fin n)
      (cand : Fin ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) → Fin n) (chi : Fin n → Bool),
      roundsStartingWith turn (bpcChaseLoop n k k' hn v₀ tB tA rem m i turn vCur cand chi) ≤
        rem := by
  intro rem
  induction rem with
  | zero => intro _ _ turn _ _ _; cases turn <;> simp [bpcChaseLoop]
  | succ rem ih =>
      intro m i turn vCur cand chi
      rcases rem with _ | rem
      · cases turn <;> dsimp only [bpcChaseLoop]
        · exact aliceSendBits_rounds_alice_le 1 _ _ 1 le_rfl fun _ => by simp
        · exact bobSendBits_rounds_bob_le 1 _ _ 1 le_rfl fun _ => by simp
      · cases turn <;> dsimp only [bpcChaseLoop]
        · exact sendPairAlice_rounds_alice_le n hn _ _ _ (rem + 2) (by omega) fun _ _ =>
            aliceSendVec_rounds_alice_le n 1 _ _ (rem + 2) (by omega) fun _ =>
              roundsStartingWith_alice_le_of_bob _ (ih _ _ _ _ _ _)
        · exact sendPairBob_rounds_bob_le n hn _ _ _ (rem + 2) (by omega) fun _ _ =>
            bobSendVec_rounds_bob_le n 1 _ _ (rem + 2) (by omega) fun _ =>
              roundsStartingWith_bob_le_of_alice _ (ih _ _ _ _ _ _)

private noncomputable def bpcUpperProt (n k k' : ℕ) (hn : 4 ≤ n) (v₀ : Fin n) :
    Protocol (Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
      (Fin (k / 2) → Equiv.Perm (Fin n)) Bool :=
  let B := Nat.clog 2 n
  let bSmall := Nat.clog 2 B
  let M := (n + B - 1) / B
  let s1 := 4 * k' - 7
  let s2 := 4 * k' - 8
  bobSendTable (k / 2) n bSmall (fun fB j u => vtxBucket n hn (fB j u)) fun tB =>
    bobSendVec n 1 (fun fB u => boolToBit (vertexParity (bobStepFn fB s1 u))) fun chi1Bits =>
      let chi1 (u : Fin n) : Bool := bitToBool (chi1Bits u)
      if _hk1 : k ≤ 1 then
        aliceSendBits 1 (fun fA => boolToBit (vertexParity (aliceStepFn fA 0 v₀))) fun b =>
          .output (bitToBool b)
      else if _hk'2 : k' = 2 then
        aliceSendBits 1 (fun fA => boolToBit (chi1 (aliceStepFn fA 0 v₀))) fun b =>
          .output (bitToBool b)
      else
        aliceSendTable ((k + 1) / 2) n bSmall (fun fA i u => vtxBucket n hn (fA i u)) fun tA =>
          let v1 (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) := aliceStepFn fA 0 v₀
          let b1 (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) :=
            tB ⟨0, by omega⟩ (v1 fA)
          let cand1 (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) (idx : Fin M) : Fin n :=
            aliceStepFn fA 2 (bucketElem n hn (b1 fA) idx)
          sendPairAlice n hn _ v1 cand1 fun vNext candNext =>
            aliceSendVec n 1 (fun fA u => boolToBit (chi1 (aliceStepFn fA s2 u)))
              fun chi2Bits =>
                bpcChaseLoop n k k' hn v₀ tB tA (k' - 2) 1 3 .bob vNext candNext
                  (fun u => bitToBool (chi2Bits u))

private theorem bpcUpperProt_run (n k k' : ℕ) (hn : 4 ≤ n) (hk' : k + 6 ≤ 4 * k') (v₀ : Fin n) :
    (bpcUpperProt n k k' hn v₀).run = bpcFun n k v₀ := by
  funext fA fB
  simp only [bpcUpperProt, bobSendTable_run, bobSendVec_run, bpcFun_eq, pcFun_eq_chaseStep]
  by_cases hk1 : k ≤ 1
  · rw [dite_eq_left hk1, aliceSendBits_run]
    simp only [Protocol.run, bitToBool_boolToBit]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
    · simp [aliceStepFn]
    · simp [aliceStepFn, chaseStep_succ]
  · rw [dite_eq_right hk1]
    by_cases hk'2 : k' = 2
    · rw [dite_eq_left hk'2, aliceSendBits_run]
      simp only [Protocol.run, bitToBool_boolToBit]
      have hk_eq2 : k = 2 := by omega
      subst hk_eq2
      have hs1 : 4 * 2 - 7 = 1 := rfl
      have hstep1 : aliceStepFn fA 0 v₀ = chaseStep n 2 v₀ fA fB 1 :=
        (chaseStep_succ_even v₀ fA fB rfl).symm
      have hstep2 : bobStepFn fB (4 * k' - 7) (chaseStep n 2 v₀ fA fB 1) =
          chaseStep n 2 v₀ fA fB 2 := by
        rw [hk'2, hs1]
        exact (chaseStep_succ_odd v₀ fA fB (m := 1) rfl).symm
      rw [hstep1, hstep2]
    · rw [dite_eq_right hk'2, aliceSendTable_run, sendPairAlice_run, aliceSendVec_run]
      have hk'_ge3 : 3 ≤ k' := by omega
      have hchi2_fn : (fun u => bitToBool (boolToBit (bitToBool (boolToBit (vertexParity
          (bobStepFn fB (4 * k' - 7) (aliceStepFn fA (4 * k' - 8) u))))))) =
          fun u => vertexParity (bobStepFn fB (4 * k' - 7) (aliceStepFn fA (4 * k' - 8) u)) := by
        ext u
        simp [bitToBool_boolToBit]
      rw [hchi2_fn]
      refine bpcChaseLoop_run n k k' hn v₀ fA fB _ _ rfl rfl (k' - 2) 1 3 .bob _ _ _
        (by omega) (by omega) (by omega) (by omega) rfl rfl ?_ (fun h2 => ?_) ?_
      · rw [chaseStep_succ_even v₀ fA fB rfl]; rfl
      · have hkgt : 1 < k := by omega
        have h1eq : aliceStepFn fA 0 v₀ = chaseStep n k v₀ fA fB 1 :=
          (chaseStep_succ_even v₀ fA fB rfl).symm
        have hb1 : vtxBucket n hn (fB ⟨0, by omega⟩ (aliceStepFn fA 0 v₀)) =
            vtxBucket n hn (chaseStep n k v₀ fA fB 2) := by
          rw [h1eq, chaseStep_succ_odd v₀ fA fB (m := 1) rfl]
          simp [bobStepFn, hkgt]
        rw [hb1, bucketElem_vtxBucket, ← chaseStep_succ_even v₀ fA fB rfl]
      · set s1 := 4 * k' - 7
        set s2 := 4 * k' - 8
        have hs1_odd : s1 % 2 = 1 := by omega
        have hs2_even : s2 % 2 = 0 := by omega
        have hs2_eq : 4 * k' - 6 - (3 - 1) = s2 := by omega
        rw [hs2_eq]
        by_cases hs2k : s2 < k
        · have hm2 : min k s2 = s2 := by omega
          rw [hm2, ← chaseStep_succ_even v₀ fA fB hs2_even]
          have hs2_succ : s2 + 1 = s1 := by omega
          rw [hs2_succ]
          by_cases hs1k : s1 < k
          · have hk_eq : k = s1 + 1 := by omega
            rw [← chaseStep_succ_odd v₀ fA fB hs1_odd, ← hk_eq]; rfl
          · have hk_eq : k = s1 := by omega
            rw [bobStepFn, dite_eq_right hs1k, ← hk_eq]; rfl
        · have hm2 : min k s2 = k := by omega
          have hs1k : ¬ (s1 < k) := by omega
          rw [hm2]
          simp [aliceStepFn, bobStepFn, hs2k, hs1k]; rfl

private theorem bpcUpperProt_rounds (n k k' : ℕ) (hn : 4 ≤ n) (hk' : 2 ≤ k') (v₀ : Fin n) :
    roundsStartingWith .bob (bpcUpperProt n k k' hn v₀) ≤ k' := by
  dsimp only [bpcUpperProt]
  refine bobSendTable_rounds_alice_le _ _ _ _ _ k' (by omega) fun tB =>
    bobSendVec_rounds_bob_le _ _ _ _ k' (by omega) fun chi1Bits => ?_
  split_ifs with hk1 hk'2
  · exact (roundsStartingWith_bob_le_of_alice _
      (aliceSendBits_rounds_alice_le 1 _ _ (k' - 1) (by omega) fun _ => by simp)).trans_eq
      (by omega)
  · exact (roundsStartingWith_bob_le_of_alice _
      (aliceSendBits_rounds_alice_le 1 _ _ (k' - 1) (by omega) fun _ => by simp)).trans_eq
      (by omega)
  · have hk3 : 3 ≤ k' := by omega
    refine (roundsStartingWith_bob_le_of_alice _
      (aliceSendTable_rounds_alice_le _ _ _ _ _ (k' - 1) (by omega) fun tA =>
        sendPairAlice_rounds_alice_le n hn _ _ _ (k' - 1) (by omega) fun _ _ =>
          aliceSendVec_rounds_alice_le n 1 _ _ (k' - 1) (by omega) fun _ =>
            (roundsStartingWith_alice_le_of_bob _
              (bpcChaseLoop_rounds_le n k k' hn v₀ tB tA (k' - 2) 1 3 .bob _ _ _)).trans
              (by omega))).trans_eq (by omega)

private theorem bpcUpperProt_depth (n k k' : ℕ) (hn : 4 ≤ n) (hk' : 2 ≤ k') (v₀ : Fin n) :
    (bpcUpperProt n k k' hn v₀).depth ≤
      (k / 2 + (k + 1) / 2) * n * Nat.clog 2 (Nat.clog 2 n) +
        (k' - 1) * ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n + n) + 1 := by
  let D₂ : ℕ := (k' - 1) * ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n) +
    (k' - 2) * n + 1
  let D₁ : ℕ := (k + 1) / 2 * n * Nat.clog 2 (Nat.clog 2 n) + D₂
  dsimp only [bpcUpperProt]
  refine (bobSendTable_depth_le _ _ _ _ _ (n * 1 + D₁) fun tB =>
    bobSendVec_depth_le n 1 _ _ D₁ fun chi1Bits => ?_).trans ?_
  · split_ifs with hk1 hk'2
    · refine (aliceSendBits_depth_le 1 _ _ 0 fun _ => by simp).trans ?_
      dsimp only [D₁, D₂]
      omega
    · refine (aliceSendBits_depth_le 1 _ _ 0 fun _ => by simp).trans ?_
      dsimp only [D₁, D₂]
      omega
    · have hk3 : 3 ≤ k' := by omega
      refine aliceSendTable_depth_le _ _ _ _ _ D₂ fun tA =>
        (sendPairAlice_depth_le n hn _ _ _ _ fun _ _ =>
          aliceSendVec_depth_le n 1 _ _ _ fun _ =>
            bpcChaseLoop_depth_le n k k' hn v₀ tB tA (k' - 2) 1 3 .bob _ _ _ (by omega)).trans ?_
      have h1k : 1 + (k' - 2 - 1) = k' - 2 := by omega
      dsimp only [D₂]
      calc (1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n +
            (n * 1 + ((k' - 2 - 1) * ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) *
              Nat.clog 2 n + n) + 1))
          = (1 + (k' - 2 - 1)) * ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) *
              Nat.clog 2 n) + (1 + (k' - 2 - 1)) * n + 1 := by ring
        _ = (k' - 2) * ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n) +
              (k' - 2) * n + 1 := by rw [h1k]
        _ ≤ (k' - 1) * ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n) +
              (k' - 2) * n + 1 := by gcongr; omega
  · have hk2_eq : 1 + (k' - 2) = k' - 1 := by omega
    dsimp only [D₁, D₂]
    calc k / 2 * n * Nat.clog 2 (Nat.clog 2 n) +
          (n * 1 + ((k + 1) / 2 * n * Nat.clog 2 (Nat.clog 2 n) +
            ((k' - 1) * ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n) +
              (k' - 2) * n + 1)))
        = (k / 2 + (k + 1) / 2) * n * Nat.clog 2 (Nat.clog 2 n) +
            (k' - 1) * ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n) +
            (1 + (k' - 2)) * n + 1 := by ring
      _ ≤ (k / 2 + (k + 1) / 2) * n * Nat.clog 2 (Nat.clog 2 n) +
            (k' - 1) * ((1 + (n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n + n) +
            1 := by rw [hk2_eq]; ring_nf; exact le_rfl

private theorem pubEcomplexityRoundsFrom_mono_rounds {X Y Z : Type*} (first : Player)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (ε : ℝ) (f : X → Y → Z) :
    pubEcomplexityRoundsFrom first r₂ ε f ≤ pubEcomplexityRoundsFrom first r₁ ε f :=
  le_pubEcomplexityRoundsFrom_iff.mpr fun _μ hμ hrm =>
    pubEcomplexityRoundsFrom_le_depth hμ fun p hp => (hrm p hp).trans hr

private theorem clog_le_logb_add_one (n : ℕ) (hn : 1 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ Real.logb 2 n + 1 := by
  by_cases hpow : ∃ k, n = 2 ^ k
  · rcases hpow with ⟨k, rfl⟩
    rw [Nat.clog_pow _ _ (by norm_num : 1 < 2),
      show ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k by push_cast; rfl, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    linarith
  · have hclog_le : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
      Nat.clog_le_of_le_pow (le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) n))
    have hlog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
      have h1 : (2 : ℝ) ^ (Nat.log 2 n : ℕ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h2
    have hclog_real : (Nat.clog 2 n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hclog_le
    linarith

private theorem clog_clog_le_three_logb_logb {n : ℕ} (hn : 16 ≤ n) :
    (Nat.clog 2 (Nat.clog 2 n) : ℝ) ≤ 3 * Real.logb 2 (Real.logb 2 n) ∧
      (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) ∧ (Nat.clog 2 n : ℝ) ≤ n := by
  have hB4 : 4 ≤ Nat.clog 2 n := by
    refine le_of_not_gt fun hlt => ?_
    have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
    have hpow3 : 2 ^ Nat.clog 2 n ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hlog4 : 4 ≤ Real.logb 2 n := by
    have h1 : (2 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ^ 4 ≤ n)
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    rwa [Real.logb_pow, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      mul_one] at h2
  have hloglog2 : 2 ≤ Real.logb 2 (Real.logb 2 n) := by
    have h1 : (2 : ℝ) ^ (2 : ℕ) ≤ Real.logb 2 n := by norm_num; linarith
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    rwa [Real.logb_pow, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      mul_one] at h2
  have hclog_le : (Nat.clog 2 (Nat.clog 2 n) : ℝ) ≤ Real.logb 2 (Nat.clog 2 n) + 1 :=
    clog_le_logb_add_one (Nat.clog 2 n) (by omega)
  have hB_le : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 n + 1 := clog_le_logb_add_one n (by omega)
  have hB_le2 : (Nat.clog 2 n : ℝ) ≤ 2 * Real.logb 2 n := by linarith
  have hlogB : Real.logb 2 (Nat.clog 2 n) ≤ Real.logb 2 (2 * Real.logb 2 n) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast (by omega : 0 < Nat.clog 2 n)) hB_le2
  have hlog2mul : Real.logb 2 (2 * Real.logb 2 n) = 1 + Real.logb 2 (Real.logb 2 n) := by
    rw [Real.logb_mul (by norm_num) (by linarith),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  have hBn : Nat.clog 2 n ≤ n := by
    refine Nat.clog_le_of_le_pow ?_
    exact Nat.lt_pow_self (by norm_num : 1 < 2) |>.le
  refine ⟨by linarith, by linarith, by exact_mod_cast hBn⟩

/-- **Theorem 27**: For `k' ≥ ⌈(k + 5) / 3⌉`, `C^{B, k'}(PC(n, k)) = O(n k log log n)`
(deterministic 0-error complexity). -/
theorem theorem27_pc_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ k' : ℕ, Nat.ceil (((k : ℝ) + 5) / 3) ≤ k' →
      ∀ n : ℕ, 16 ≤ n → ∀ v₀ : Fin n,
        pubEcomplexityRoundsFrom .bob k' 0 (pcFun n k v₀) ≤
          ((Nat.floor (C * (n : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n)) : ℕ) : ℕ∞) := by
  refine ⟨20, by norm_num, fun k hk k' hk' n hn v₀ => ?_⟩
  let k0 : ℕ := (k + 7) / 3
  have hk0_le : k0 ≤ k' := by
    have hdiv : ((k : ℝ) + 5) / 3 ≤ ((k' : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hk')
    have hnat : k + 5 ≤ 3 * k' := by
      have : ((k : ℝ) + 5) ≤ 3 * (k' : ℝ) := by linarith
      exact_mod_cast this
    dsimp only [k0]; omega
  have hk0_spec : k + 5 ≤ 3 * k0 := by dsimp only [k0]; omega
  have hk0_2 : 2 ≤ k0 := by omega
  have hk0_bd : k0 - 1 ≤ k := by dsimp only [k0]; omega
  refine (pubEcomplexityRoundsFrom_mono_rounds .bob hk0_le 0 (pcFun n k v₀)).trans ?_
  refine (pubEcomplexityRoundsFrom_le_det .bob k0 le_rfl (pcFun n k v₀)
    (pcUpperProt_run n k k0 (by omega) hk0_spec v₀)
    (pcUpperProt_rounds n k k0 (by omega) hk0_2 v₀)).trans ?_
  have hd := pcUpperProt_depth n k k0 (by omega) hk0_2 v₀
  obtain ⟨hcc, hll1, hBn⟩ := clog_clog_le_three_logb_logb hn
  obtain ⟨hBpos, hMmul⟩ := bucket_cap_le n (by omega)
  have hM_le : ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n ≤ n + Nat.clog 2 n := by
    have h1 := Nat.div_mul_le_self (n + Nat.clog 2 n - 1) (Nat.clog 2 n)
    omega
  have hk_sum : k / 2 + (k + 1) / 2 = k := by omega
  have hd_real : ((pcUpperProt n k k0 (by omega) v₀).depth : ℝ) ≤
      20 * (n : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n) := by
    have hd' : ((pcUpperProt n k k0 (by omega) v₀).depth : ℝ) ≤
        ((k : ℝ) * (n : ℝ) * (Nat.clog 2 (Nat.clog 2 n) : ℝ)) +
          ((k0 - 1 : ℕ) : ℝ) * ((Nat.clog 2 n : ℝ) + ((n : ℝ) + (Nat.clog 2 n : ℝ))) := by
      have hsub : (pcUpperProt n k k0 (by omega) v₀).depth ≤
          k * n * Nat.clog 2 (Nat.clog 2 n) +
            (k0 - 1) * (Nat.clog 2 n + (n + Nat.clog 2 n)) := by
        refine hd.trans ?_
        rw [hk_sum, add_mul, one_mul]
        gcongr
      exact_mod_cast hsub
    have hkn_nn : 0 ≤ (k : ℝ) * (n : ℝ) := by positivity
    have hk0_real : ((k0 - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0_bd
    have hn_nn : (0 : ℝ) ≤ n := by positivity
    have hterm1 : (k : ℝ) * (n : ℝ) * (Nat.clog 2 (Nat.clog 2 n) : ℝ) ≤
        3 * (n : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n) := by nlinarith
    have hterm2 : ((k0 - 1 : ℕ) : ℝ) * ((Nat.clog 2 n : ℝ) + ((n : ℝ) + (Nat.clog 2 n : ℝ))) ≤
        3 * (n : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n) := by
      have h1 : (Nat.clog 2 n : ℝ) + ((n : ℝ) + (Nat.clog 2 n : ℝ)) ≤ 3 * (n : ℝ) := by linarith
      have h2 : ((k0 - 1 : ℕ) : ℝ) * (3 * (n : ℝ)) ≤ (k : ℝ) * (3 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hk0_real (by positivity)
      nlinarith
    linarith
  have hd_nat : (pcUpperProt n k k0 (by omega) v₀).depth ≤
      Nat.floor (20 * (n : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n)) :=
    Nat.le_floor hd_real
  exact_mod_cast hd_nat

/-- **Theorem 28**: For `k' ≥ ⌈(k + 6) / 4⌉`, `C^{B, k'}(bPC(n, k)) = O(n k log log n)`
(deterministic 0-error complexity). -/
theorem theorem28_bpc_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ k' : ℕ, Nat.ceil (((k : ℝ) + 6) / 4) ≤ k' →
      ∀ n : ℕ, 16 ≤ n → ∀ v₀ : Fin n,
        pubEcomplexityRoundsFrom .bob k' 0 (bpcFun n k v₀) ≤
          ((Nat.floor (C * (n : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n)) : ℕ) : ℕ∞) := by
  refine ⟨20, by norm_num, fun k hk k' hk' n hn v₀ => ?_⟩
  let k0 : ℕ := (k + 9) / 4
  have hk0_le : k0 ≤ k' := by
    have hdiv : ((k : ℝ) + 6) / 4 ≤ ((k' : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hk')
    have hnat : k + 6 ≤ 4 * k' := by
      have : ((k : ℝ) + 6) ≤ 4 * (k' : ℝ) := by linarith
      exact_mod_cast this
    dsimp only [k0]; omega
  have hk0_spec : k + 6 ≤ 4 * k0 := by dsimp only [k0]; omega
  have hk0_2 : 2 ≤ k0 := by omega
  have hk0_bd : k0 - 1 ≤ k := by dsimp only [k0]; omega
  refine (pubEcomplexityRoundsFrom_mono_rounds .bob hk0_le 0 (bpcFun n k v₀)).trans ?_
  refine (pubEcomplexityRoundsFrom_le_det .bob k0 le_rfl (bpcFun n k v₀)
    (bpcUpperProt_run n k k0 (by omega) hk0_spec v₀)
    (bpcUpperProt_rounds n k k0 (by omega) hk0_2 v₀)).trans ?_
  have hd := bpcUpperProt_depth n k k0 (by omega) hk0_2 v₀
  obtain ⟨hcc, hll1, hBn⟩ := clog_clog_le_three_logb_logb hn
  have hM_le : ((n + Nat.clog 2 n - 1) / Nat.clog 2 n) * Nat.clog 2 n ≤ n + Nat.clog 2 n := by
    have h1 := Nat.div_mul_le_self (n + Nat.clog 2 n - 1) (Nat.clog 2 n)
    omega
  have hk_sum : k / 2 + (k + 1) / 2 = k := by omega
  have hd_real : ((bpcUpperProt n k k0 (by omega) v₀).depth : ℝ) ≤
      20 * (n : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n) := by
    have hd' : ((bpcUpperProt n k k0 (by omega) v₀).depth : ℝ) ≤
        ((k : ℝ) * (n : ℝ) * (Nat.clog 2 (Nat.clog 2 n) : ℝ)) +
          ((k0 - 1 : ℕ) : ℝ) * ((Nat.clog 2 n : ℝ) + ((n : ℝ) + (Nat.clog 2 n : ℝ)) + (n : ℝ)) +
          1 := by
      have hsub : (bpcUpperProt n k k0 (by omega) v₀).depth ≤
          k * n * Nat.clog 2 (Nat.clog 2 n) +
            (k0 - 1) * (Nat.clog 2 n + (n + Nat.clog 2 n) + n) + 1 := by
        refine hd.trans ?_
        rw [hk_sum, add_mul, one_mul]
        gcongr
      exact_mod_cast hsub
    have hk0_real : ((k0 - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0_bd
    have hkn_ge1 : (1 : ℝ) ≤ (n : ℝ) * (k : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hterm1 : (k : ℝ) * (n : ℝ) * (Nat.clog 2 (Nat.clog 2 n) : ℝ) ≤
        3 * (n : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n) := by nlinarith
    have hterm2 : ((k0 - 1 : ℕ) : ℝ) *
        ((Nat.clog 2 n : ℝ) + ((n : ℝ) + (Nat.clog 2 n : ℝ)) + (n : ℝ)) ≤
        4 * (n : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n) := by
      have h1 : (Nat.clog 2 n : ℝ) + ((n : ℝ) + (Nat.clog 2 n : ℝ)) + (n : ℝ) ≤ 4 * (n : ℝ) := by
        linarith
      have h2 : ((k0 - 1 : ℕ) : ℝ) * (4 * (n : ℝ)) ≤ (k : ℝ) * (4 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hk0_real (by positivity)
      nlinarith
    nlinarith
  have hd_nat : (bpcUpperProt n k k0 (by omega) v₀).depth ≤
      Nat.floor (20 * (n : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n)) :=
    Nat.le_floor hd_real
  exact_mod_cast hd_nat

/-- **Theorem 3** (Summary of upper bounds for `PC(n, k)` and `bPC(n, k)`). -/
theorem theorem3_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, 16 ≤ n → ∀ v₀ : Fin n,
      (∀ k' : ℕ, Nat.ceil (((k : ℝ) + 5) / 3) ≤ k' →
        pubEcomplexityRoundsFrom .bob k' 0 (pcFun n k v₀) ≤
          ((Nat.floor (C * (n : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n)) : ℕ) : ℕ∞)) ∧
      (∀ k' : ℕ, Nat.ceil (((k : ℝ) + 6) / 4) ≤ k' →
        pubEcomplexityRoundsFrom .bob k' 0 (bpcFun n k v₀) ≤
          ((Nat.floor (C * (n : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n)) : ℕ) : ℕ∞)) := by
  obtain ⟨C₁, hC₁, hpc⟩ := theorem27_pc_upper
  obtain ⟨C₂, hC₂, hbpc⟩ := theorem28_bpc_upper
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁,
    fun k hk n hn v₀ => ⟨fun k' hk' => ?_, fun k' hk' => ?_⟩⟩
  · refine (hpc k hk k' hk' n hn v₀).trans ?_
    exact_mod_cast Nat.floor_mono (by
      have : 0 ≤ (n : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n) := by
        have := (clog_clog_le_three_logb_logb hn).2.1
        positivity
      nlinarith [le_max_left C₁ C₂])
  · refine (hbpc k hk k' hk' n hn v₀).trans ?_
    exact_mod_cast Nat.floor_mono (by
      have : 0 ≤ (n : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n) := by
        have := (clog_clog_le_three_logb_logb hn).2.1
        positivity
      nlinarith [le_max_right C₁ C₂])

end PointerUpper

end Papers.lipics_itcs_2026_110

