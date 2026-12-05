module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Suzuki, Yutaro Yamaguchi, "Approximate
   Maintenance of Maximum Subarray Sum in the Sliding Window Model", arXiv:2604.23168,
   https://arxiv.org/abs/2604.23168. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2604_23168.Defs
import Mathlib.Data.Fintype.Prod

/-!
# Kadane's Algorithm for Maximum Subarray Sum

Formalization of Kadane's algorithm (Section 2.2, `sec:Kadane`) from Ryo Suzuki and
Yutaro Yamaguchi, *Approximate Maintenance of Maximum Subarray Sum in the Sliding Window Model*
(`arXiv:2604.23168`), as a deterministic streaming algorithm `Cslib.Streaming.Algorithm` with
`O(1)` operations per element (`Cslib.Algorithms.Lean.TimeM`) and `O(log n)` bits of space
(`Cslib.Streaming.Algorithm.SpaceLE`) under polynomially bounded integer inputs.

## Main definitions

* `Papers.arxiv_2604_23168.KadaneState`: state `(μ_i, μ*_i)` storing the maximum suffix sum
  and maximum subarray sum.
* `Papers.arxiv_2604_23168.kadaneStep`, `Papers.arxiv_2604_23168.kadaneStepT`: one-element
  update step and its `TimeM ℕ`-instrumented version.
* `Papers.arxiv_2604_23168.kadaneAlg`, `Papers.arxiv_2604_23168.kadaneBoundedAlg`:
  Kadane's streaming algorithm over `ℤ` and over bounded integers `Set.Icc (-M : ℤ) M`.

## Main results

* `Papers.arxiv_2604_23168.kadaneAlg_state`, `Papers.arxiv_2604_23168.kadaneAlg_run`:
  exact correctness (`state W = ⟨Suf(W), f(W)⟩` and `run W = f(W)`).
* `Papers.arxiv_2604_23168.kadaneStepT_time`: constant `1` operation per update.
* `Papers.arxiv_2604_23168.kadaneBoundedAlg_spaceLE`: `2 * Nat.clog 2 (m * M + 1)` bits
  of memory on streams of length at most `m` with entries in `[-M, M]`.
-/

public section

namespace Papers.arxiv_2604_23168

open Cslib.Algorithms.Lean

/-- State `(μ_i, μ*_i)` of Kadane's algorithm (Section 2.2): `suf` holds the maximum suffix sum
and `mss` holds the maximum subarray sum over the elements seen so far. -/
@[ext] structure KadaneState where
  /-- Current maximum suffix sum `μ_i = Suf(W)`. -/
  suf : ℕ
  /-- Current maximum subarray sum `μ*_i = f(W)`. -/
  mss : ℕ
  deriving DecidableEq

/-- One-element update of Kadane's algorithm:
`μ_{i+1} = max(0, μ_i + x)`, `μ*_{i+1} = max(μ*_i, μ_{i+1})`. -/
@[expose] def kadaneStep (st : KadaneState) (x : ℤ) : KadaneState :=
  let suf' := ((st.suf : ℤ) + x).toNat
  ⟨suf', max st.mss suf'⟩

/-- Suffix-sum projection after one Kadane step. -/
theorem kadaneStep_suf (st : KadaneState) (x : ℤ) :
    (kadaneStep st x).suf = ((st.suf : ℤ) + x).toNat := by rfl

/-- Maximum-subarray-sum projection after one Kadane step. -/
theorem kadaneStep_mss (st : KadaneState) (x : ℤ) :
    (kadaneStep st x).mss = max st.mss ((st.suf : ℤ) + x).toNat := by rfl

/-- One Kadane step from the initial zero state `(0, 0)`. -/
theorem kadaneStep_zero (x : ℤ) :
    kadaneStep ⟨0, 0⟩ x = ⟨x.toNat, x.toNat⟩ := by
  ext <;> simp [kadaneStep]

/-- `TimeM ℕ`-instrumented one-element update of Kadane's algorithm (`1` operation per element). -/
@[expose] def kadaneStepT (st : KadaneState) (x : ℤ) : TimeM ℕ KadaneState := do
  TimeM.tick 1
  return kadaneStep st x

@[simp] theorem kadaneStepT_ret (st : KadaneState) (x : ℤ) :
    (kadaneStepT st x).ret = kadaneStep st x := by
  simp [kadaneStepT]

@[simp] theorem kadaneStepT_time (st : KadaneState) (x : ℤ) :
    (kadaneStepT st x).time = 1 := by
  simp [kadaneStepT]

/-- Kadane's algorithm as a deterministic streaming algorithm over `ℤ`. -/
@[expose] def kadaneAlg : Cslib.Streaming.Algorithm KadaneState ℤ ℕ where
  init := ⟨0, 0⟩
  update := kadaneStep
  output st := st.mss

/-- Update function of `kadaneAlg` equals `kadaneStep`. -/
theorem kadaneAlg_update (st : KadaneState) (x : ℤ) :
    kadaneAlg.update st x = kadaneStep st x := by rfl

/-- Kadane's algorithm restricted to bounded integers `x ∈ [-M, M]`. -/
@[expose] def kadaneBoundedAlg (M : ℕ) :
    Cslib.Streaming.Algorithm KadaneState (Set.Icc (-(M : ℤ)) (M : ℤ)) ℕ where
  init := ⟨0, 0⟩
  update st x := kadaneStep st x.1
  output st := st.mss

/-- Exact invariant of Kadane's algorithm: after reading `W`, the state is
`⟨maxSuffixSum W, maxSubarraySum W⟩`. -/
theorem kadaneAlg_state (W : List ℤ) :
    kadaneAlg.state W = ⟨maxSuffixSum W, maxSubarraySum W⟩ := by
  induction W using List.reverseRecOn with
  | nil =>
    simp [Cslib.Streaming.Algorithm.state, kadaneAlg]
  | append_singleton W x ih =>
    rw [Cslib.Streaming.Algorithm.state_append, ih]
    simp only [Cslib.Streaming.Algorithm.stateFrom_cons, Cslib.Streaming.Algorithm.stateFrom_nil,
      kadaneAlg, kadaneStep]
    ext
    · exact (maxSuffixSum_append_singleton W x).symm
    · rw [maxSubarraySum_append_singleton, maxSuffixSum_append_singleton]

/-- Exact correctness of Kadane's algorithm: `kadaneAlg.run W = maxSubarraySum W`. -/
theorem kadaneAlg_run (W : List ℤ) :
    kadaneAlg.run W = maxSubarraySum W := by
  rw [Cslib.Streaming.Algorithm.run, kadaneAlg_state]
  rfl

/-- State of `kadaneBoundedAlg M` equals the state of `kadaneAlg` on the underlying `ℤ` list. -/
theorem kadaneBoundedAlg_state (M : ℕ) (W : List (Set.Icc (-(M : ℤ)) (M : ℤ))) :
    (kadaneBoundedAlg M).state W = kadaneAlg.state (W.map Subtype.val) := by
  induction W using List.reverseRecOn with
  | nil => rfl
  | append_singleton W x ih =>
    rw [List.map_append, List.map_singleton, Cslib.Streaming.Algorithm.state_append,
      Cslib.Streaming.Algorithm.state_append, ih]
    rfl

/-- Correctness of `kadaneBoundedAlg M`. -/
theorem kadaneBoundedAlg_run (M : ℕ) (W : List (Set.Icc (-(M : ℤ)) (M : ℤ))) :
    (kadaneBoundedAlg M).run W = maxSubarraySum (W.map Subtype.val) := by
  rw [Cslib.Streaming.Algorithm.run, kadaneBoundedAlg_state, kadaneAlg_state]
  rfl

/-- The finite box of Kadane states with both `suf ≤ B` and `mss ≤ B`. -/
def kadaneStateBox (B : ℕ) : Finset KadaneState :=
  (Finset.univ : Finset (Fin (B + 1) × Fin (B + 1))).image fun p ↦ ⟨p.1.1, p.2.1⟩

/-- Every `KadaneState` with `suf ≤ B` and `mss ≤ B` belongs to `kadaneStateBox B`. -/
theorem mem_kadaneStateBox {B : ℕ} {st : KadaneState} (hsuf : st.suf ≤ B) (hmss : st.mss ≤ B) :
    st ∈ kadaneStateBox B := by
  refine Finset.mem_image.mpr ⟨(⟨st.suf, Nat.lt_succ_of_le hsuf⟩, ⟨st.mss, Nat.lt_succ_of_le hmss⟩),
    Finset.mem_univ _, ?_⟩
  ext <;> rfl

/-- Cardinality of `kadaneStateBox B` is at most `(B + 1)^2 ≤ 2^(2 * Nat.clog 2 (B + 1))`. -/
theorem card_kadaneStateBox_le (B : ℕ) :
    (kadaneStateBox B).card ≤ 2 ^ (2 * Nat.clog 2 (B + 1)) := by
  have h1 : (kadaneStateBox B).card ≤ (B + 1) * (B + 1) := by
    calc (kadaneStateBox B).card
        ≤ (Finset.univ : Finset (Fin (B + 1) × Fin (B + 1))).card := Finset.card_image_le
      _ = (B + 1) * (B + 1) := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have h2 : B + 1 ≤ 2 ^ Nat.clog 2 (B + 1) := Nat.le_pow_clog (by decide) (B + 1)
  calc (kadaneStateBox B).card
      ≤ (B + 1) * (B + 1) := h1
    _ ≤ 2 ^ Nat.clog 2 (B + 1) * 2 ^ Nat.clog 2 (B + 1) := Nat.mul_le_mul h2 h2
    _ = 2 ^ (2 * Nat.clog 2 (B + 1)) := by rw [← pow_add, two_mul]

/-- Value-bounded space lemma for Kadane's algorithm: any set of Kadane states with `mss ≤ B`
(and `suf ≤ mss`) embeds into `2 * Nat.clog 2 (B + 1)` bits. -/
theorem kadane_exists_injOn_of_mss_le (B : ℕ) :
    ∃ enc : KadaneState → Cslib.BitString (2 * Nat.clog 2 (B + 1)),
      Set.InjOn enc {st : KadaneState | st.suf ≤ B ∧ st.mss ≤ B} :=
  Cslib.Streaming.Algorithm.exists_injOn_of_subset_finset
    (S := {st : KadaneState | st.suf ≤ B ∧ st.mss ≤ B})
    (T := kadaneStateBox B)
    (fun _ h ↦ Finset.mem_coe.mpr (mem_kadaneStateBox h.1 h.2))
    (card_kadaneStateBox_le B)

/-- Space complexity of Kadane's algorithm (Section 2.2): on streams of length at most `m`
with integer entries bounded in absolute value by `M`, Kadane's algorithm uses at most
`2 * Nat.clog 2 (m * M + 1)` bits of memory (`O(log n)` bits when `m = n` and
`M = O(poly(n))`). -/
theorem kadaneBoundedAlg_spaceLE (M m : ℕ) :
    (kadaneBoundedAlg M).SpaceLE m (2 * Nat.clog 2 (m * M + 1)) := by
  refine Cslib.Streaming.Algorithm.spaceLE_of_subset_finset
    (T := kadaneStateBox (m * M)) ?_ (card_kadaneStateBox_le (m * M))
  rintro _ ⟨s, hs, rfl⟩
  rw [kadaneBoundedAlg_state, kadaneAlg_state]
  have hM : ∀ x ∈ s.map Subtype.val, |x| ≤ (M : ℤ) := by
    intro x hx
    obtain ⟨⟨y, hy1, hy2⟩, _, rfl⟩ := List.mem_map.mp hx
    exact abs_le.mpr ⟨hy1, hy2⟩
  have hmss : maxSubarraySum (s.map Subtype.val) ≤ m * M := by
    calc maxSubarraySum (s.map Subtype.val)
        ≤ (s.map Subtype.val).length * M := maxSubarraySum_le_length_mul hM
      _ = s.length * M := by rw [List.length_map]
      _ ≤ m * M := Nat.mul_le_mul_right M hs
  have hsuf : maxSuffixSum (s.map Subtype.val) ≤ m * M :=
    (maxSuffixSum_le_maxSubarraySum _).trans hmss
  exact Finset.mem_coe.mpr (mem_kadaneStateBox hsuf hmss)

end Papers.arxiv_2604_23168
