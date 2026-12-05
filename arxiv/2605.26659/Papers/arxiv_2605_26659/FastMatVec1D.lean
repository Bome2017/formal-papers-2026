module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Cheng, Qichen Liao, Hao Wu, Shuai
   Yang, "FINOM: Fast Sinkhorn on Non-uniform Meshes", arXiv:2605.26659v1,
   https://arxiv.org/abs/2605.26659v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26659.DividingIndex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Fast 1D Matrix-Vector Multiplication and Log-Domain Stabilization

Formalizes Section 2.3 and Remark 2.1 of Qihao Cheng, Qichen Liao, Hao Wu, and Shuai Yang,
*FINOM: Fast Sinkhorn on Non-uniform Meshes* (`arXiv:2605.26659`), in rectangular generality
`N M : ℕ`. We define the forward and backward dynamic programming recurrences for `K_L *ᵥ ψ` and
`K_U *ᵥ ψ`, prove exact equality with `K *ᵥ ψ` and `Kᵀ *ᵥ φ`, derive exact multiplication and
addition counts (including boundary behavior when `ζ(0) = 0` or `ζ(N - 1) = M`), and formalize
log-domain stabilized fast matvec and absorption invariance.

## Main declarations

* `lowerBlockDot`, `upperBlockDot`: block-edge dot products and `Finset.Ico`/filtered identities.
* `fastLowerMulVec`, `fastUpperMulVec`, `fastMulVec1D`: `O(N)` recurrences and exactness for
  `lowerKernel`, `upperKernel`, `kernel1D`, and `(kernel1D)ᵀ`.
* `lowerMulCount`, `lowerAddCount`, `upperMulCount`, `upperAddCount`, `totalMulCount1D`,
  `totalAddCount1D`: exact arithmetic operation counts, linear bounds, and worked-example counts.
* `stabilizedKernel1D`, `stabFastMulVec1D`, `logAbsorbUpdate`: stabilized kernel, fast recurrences,
  matrix-vector exactness, and absorption invariance.

## Source correspondence

* Equations (2.10)--(2.12) of `FINOM.tex`: block decomposition and DP recurrences.
* Equations (2.13)--(2.14) of `FINOM.tex`: arithmetic operation counts.
* Remark 2.1 (`rem:log-domain-stabilization`) of `FINOM.tex`: log-domain stabilization.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace Papers.arxiv_2605_26659

/-! ### Block-Edge Vector Dot Products -/

section BlockDot

/-- Dot product of the `i`-th lower block-edge vector `η_i` against the slice of `ψ`. -/
noncomputable def lowerBlockDot {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (ψ : Fin M → ℝ) (i : Fin N) : ℝ :=
  ∑ k : Fin (lowerHi x y i - lowerLo x y i), lowerBlockEdge x y ε i k *
    ψ ⟨lowerLo x y i + k.val, lt_of_lt_of_le (Nat.add_lt_of_lt_sub' k.isLt) (lowerHi_le x y i)⟩

/-- Definitional formula for `lowerBlockDot`. -/
theorem lowerBlockDot_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (ψ : Fin M → ℝ) (i : Fin N) : lowerBlockDot x y ε ψ i =
      ∑ k : Fin (lowerHi x y i - lowerLo x y i), lowerBlockEdge x y ε i k *
        ψ ⟨lowerLo x y i + k.val,
          lt_of_lt_of_le (Nat.add_lt_of_lt_sub' k.isLt) (lowerHi_le x y i)⟩ := rfl

/-- Dot product of the `i`-th upper block-edge vector `η'_i` against the slice of `ψ`. -/
noncomputable def upperBlockDot {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (ψ : Fin M → ℝ) (i : Fin N) : ℝ :=
  ∑ k : Fin (upperHi x y i - upperLo x y i), upperBlockEdge x y ε i k *
    ψ ⟨upperLo x y i + k.val, lt_of_lt_of_le (Nat.add_lt_of_lt_sub' k.isLt) (upperHi_le x y i)⟩

/-- Definitional formula for `upperBlockDot`. -/
theorem upperBlockDot_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (ψ : Fin M → ℝ) (i : Fin N) : upperBlockDot x y ε ψ i =
      ∑ k : Fin (upperHi x y i - upperLo x y i), upperBlockEdge x y ε i k *
        ψ ⟨upperLo x y i + k.val,
          lt_of_lt_of_le (Nat.add_lt_of_lt_sub' k.isLt) (upperHi_le x y i)⟩ := rfl

private theorem blockDot_eq_sum_Ico {M lo hi : ℕ} (hhi : hi ≤ M) (row ψ : Fin M → ℝ) :
    (∑ k : Fin (hi - lo), row ⟨lo + k.val, lt_of_lt_of_le (Nat.add_lt_of_lt_sub' k.isLt) hhi⟩ *
      ψ ⟨lo + k.val, lt_of_lt_of_le (Nat.add_lt_of_lt_sub' k.isLt) hhi⟩) =
      ∑ j ∈ Finset.Ico lo hi, if hj : j < M then row ⟨j, hj⟩ * ψ ⟨j, hj⟩ else 0 := by
  let f : ℕ → ℝ := fun j ↦ if hj : j < M then row ⟨j, hj⟩ * ψ ⟨j, hj⟩ else 0
  have hterm : (∑ k : Fin (hi - lo),
      row ⟨lo + k.val, lt_of_lt_of_le (Nat.add_lt_of_lt_sub' k.isLt) hhi⟩ *
        ψ ⟨lo + k.val, lt_of_lt_of_le (Nat.add_lt_of_lt_sub' k.isLt) hhi⟩) =
      ∑ k : Fin (hi - lo), f (lo + k.val) := Finset.sum_congr rfl fun k _ ↦ by
    dsimp only [f]; rw [dite_eq_left (lt_of_lt_of_le (Nat.add_lt_of_lt_sub' k.isLt) hhi)]
  rw [hterm, Fin.sum_univ_eq_sum_range (fun k ↦ f (lo + k)), ← Finset.sum_Ico_eq_sum_range]

/-- Expression of `lowerBlockDot` as a `Finset.Ico` sum over `[lowerLo x y i, lowerHi x y i)`. -/
theorem lowerBlockDot_eq_sum_Ico {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (ψ : Fin M → ℝ) (i : Fin N) :
    lowerBlockDot x y ε ψ i = ∑ j ∈ Finset.Ico (lowerLo x y i) (lowerHi x y i),
      if hj : j < M then lowerKernel x y ε i ⟨j, hj⟩ * ψ ⟨j, hj⟩ else 0 := by
  rw [lowerBlockDot_def]; simp_rw [lowerBlockEdge_def]
  exact blockDot_eq_sum_Ico (lowerHi_le x y i) (lowerKernel x y ε i) ψ

/-- Expression of `upperBlockDot` as a `Finset.Ico` sum over `[upperLo x y i, upperHi x y i)`. -/
theorem upperBlockDot_eq_sum_Ico {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (ψ : Fin M → ℝ) (i : Fin N) :
    upperBlockDot x y ε ψ i = ∑ j ∈ Finset.Ico (upperLo x y i) (upperHi x y i),
      if hj : j < M then upperKernel x y ε i ⟨j, hj⟩ * ψ ⟨j, hj⟩ else 0 := by
  rw [upperBlockDot_def]; simp_rw [upperBlockEdge_def]
  exact blockDot_eq_sum_Ico (upperHi_le x y i) (upperKernel x y ε i) ψ

private theorem sum_Ico_eq_sum_filter {M a b : ℕ} (hb : b ≤ M) (g : Fin M → ℝ) :
    (∑ j ∈ Finset.Ico a b, if hj : j < M then g ⟨j, hj⟩ else 0) =
      ∑ j : Fin M with a ≤ j.val ∧ j.val < b, g j := by
  symm
  refine Finset.sum_bij (fun j _ ↦ j.val)
    (fun j hj ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun j _ ↦ by rw [dite_eq_left j.isLt])
  intro n hn
  exact ⟨⟨n, lt_of_lt_of_le (Finset.mem_Ico.mp hn).2 hb⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hn⟩, rfl⟩

/-- Expression of `lowerBlockDot` as a filtered sum over `Fin M`. -/
theorem lowerBlockDot_eq_sum_filter {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (ψ : Fin M → ℝ) (i : Fin N) :
    lowerBlockDot x y ε ψ i = ∑ j : Fin M with lowerLo x y i ≤ j.val ∧ j.val < lowerHi x y i,
      lowerKernel x y ε i j * ψ j := by
  rw [lowerBlockDot_eq_sum_Ico]
  exact sum_Ico_eq_sum_filter (lowerHi_le x y i) fun j ↦ lowerKernel x y ε i j * ψ j

/-- Expression of `upperBlockDot` as a filtered sum over `Fin M`. -/
theorem upperBlockDot_eq_sum_filter {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (ψ : Fin M → ℝ) (i : Fin N) :
    upperBlockDot x y ε ψ i = ∑ j : Fin M with upperLo x y i ≤ j.val ∧ j.val < upperHi x y i,
      upperKernel x y ε i j * ψ j := by
  rw [upperBlockDot_eq_sum_Ico]
  exact sum_Ico_eq_sum_filter (upperHi_le x y i) fun j ↦ upperKernel x y ε i j * ψ j

end BlockDot

/-! ### Linear Recurrence Combinators and Fast 1D Matrix-Vector Multiplication -/

section FastMatVec

/-- Auxiliary `ℕ`-indexed forward recurrence `p_0 = b_0`, `p_{i+1} = r_i * p_i + b_{i+1}`. -/
def forwardScanAux {N : ℕ} (r : Fin (N - 1) → ℝ) (b : Fin N → ℝ) : (i : ℕ) → i < N → ℝ
  | 0, hi => b ⟨0, hi⟩
  | i + 1, hi =>
      r ⟨i, Nat.lt_sub_of_add_lt hi⟩ * forwardScanAux r b i (Nat.lt_of_succ_lt hi) + b ⟨i + 1, hi⟩

/-- Forward linear scan on `Fin N`: `p_0 = b_0`, `p_{i+1} = r_i * p_i + b_{i+1}`. -/
def forwardScan {N : ℕ} (r : Fin (N - 1) → ℝ) (b : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ forwardScanAux r b i.val i.isLt

/-- Auxiliary `ℕ`-indexed backward recurrence indexed by steps `d` from the end (`i+d+1 = N`). -/
def backwardScanAux {N : ℕ} (r : Fin (N - 1) → ℝ) (b : Fin N → ℝ) :
    (d i : ℕ) → i + d + 1 = N → ℝ
  | 0, i, hi => b ⟨i, by omega⟩
  | d + 1, i, hi =>
      r ⟨i, by omega⟩ * backwardScanAux r b d (i + 1) (by omega) + b ⟨i, by omega⟩

private theorem backwardScanAux_congr {N : ℕ} (r : Fin (N - 1) → ℝ) (b : Fin N → ℝ)
    {d₁ d₂ i : ℕ} (hd : d₁ = d₂) (h₁ : i + d₁ + 1 = N) (h₂ : i + d₂ + 1 = N) :
    backwardScanAux r b d₁ i h₁ = backwardScanAux r b d₂ i h₂ := by
  subst hd; cases d₁ with | zero => rfl | succ d => simp only [backwardScanAux]

/-- Backward linear scan on `Fin N`: `q_{N-1} = b_{N-1}`, `q_i = r_i * q_{i+1} + b_i`. -/
def backwardScan {N : ℕ} (r : Fin (N - 1) → ℝ) (b : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ backwardScanAux r b (N - 1 - i.val) i.val (by omega)

/-- Terminal value of `backwardScan` at `N - 1`. -/
theorem backwardScan_last {N : ℕ} [NeZero N] (r : Fin (N - 1) → ℝ) (b : Fin N → ℝ) :
    backwardScan r b ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ =
      b ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ := by
  have hi : (⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ : Fin N).val + 0 + 1 = N := by
    simp only; have := NeZero.pos N; omega
  rw [backwardScan, backwardScanAux_congr r b (Nat.sub_self (N - 1)) _ hi]; rfl

/-- Backward recurrence step of `backwardScan` at `i.castSucc`. -/
theorem backwardScan_castSucc {N : ℕ} (r : Fin ((N + 1) - 1) → ℝ) (b : Fin (N + 1) → ℝ)
    (i : Fin N) :
    backwardScan r b i.castSucc =
      r ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.add_sub_cancel N 1).symm⟩ *
        backwardScan r b i.succ + b i.castSucc := by
  rw [backwardScan]
  have hd : N + 1 - 1 - i.castSucc.val = (N - (i.val + 1)) + 1 := by
    simp only [Fin.val_castSucc]; omega
  rw [backwardScanAux_congr r b hd _ (by simp only [Fin.val_castSucc]; omega)]
  simp only [backwardScanAux, backwardScan]
  have hd' : N - (i.val + 1) = N + 1 - 1 - i.succ.val := by simp only [Fin.val_succ]; omega
  rw [backwardScanAux_congr r b hd' _ (by simp only [Fin.val_succ]; omega)]; rfl

/-- Scaling equivariance for `forwardScan` along a gauge vector `s`. -/
theorem forwardScan_scale {N : ℕ} (s : Fin N → ℝ) (u r : Fin (N - 1) → ℝ) (b : Fin N → ℝ)
    (hs : ∀ (k : ℕ) (hk : k + 1 < N),
      s ⟨k + 1, hk⟩ = u ⟨k, Nat.lt_sub_of_add_lt hk⟩ * s ⟨k, Nat.lt_of_succ_lt hk⟩)
    (i : Fin N) :
    forwardScan (fun k ↦ u k * r k) (fun k ↦ s k * b k) i = s i * forwardScan r b i := by
  cases N with
  | zero => exact i.elim0
  | succ N' =>
      suffices h : ∀ (k : ℕ) (hk : k < N' + 1),
          forwardScan (fun j ↦ u j * r j) (fun j ↦ s j * b j) ⟨k, hk⟩ =
            s ⟨k, hk⟩ * forwardScan r b ⟨k, hk⟩ from h i.val i.isLt
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
          intro hk; have hk' : k < N' + 1 := Nat.lt_of_succ_lt hk
          change (u ⟨k, Nat.lt_sub_of_add_lt hk⟩ * r ⟨k, Nat.lt_sub_of_add_lt hk⟩) *
              forwardScan (fun j ↦ u j * r j) (fun j ↦ s j * b j) ⟨k, hk'⟩ +
              s ⟨k + 1, hk⟩ * b ⟨k + 1, hk⟩ =
            s ⟨k + 1, hk⟩ * (r ⟨k, Nat.lt_sub_of_add_lt hk⟩ * forwardScan r b ⟨k, hk'⟩ +
              b ⟨k + 1, hk⟩)
          rw [ih hk', hs k hk]; ring

/-- Scaling equivariance for `backwardScan` along a gauge vector `s`. -/
theorem backwardScan_scale {N : ℕ} (s : Fin N → ℝ) (u r : Fin (N - 1) → ℝ) (b : Fin N → ℝ)
    (hs : ∀ (k : ℕ) (hk : k + 1 < N),
      s ⟨k, Nat.lt_of_succ_lt hk⟩ = u ⟨k, Nat.lt_sub_of_add_lt hk⟩ * s ⟨k + 1, hk⟩)
    (i : Fin N) :
    backwardScan (fun k ↦ u k * r k) (fun k ↦ s k * b k) i = s i * backwardScan r b i := by
  cases N with
  | zero => exact i.elim0
  | succ N' =>
      suffices h : ∀ (d k : ℕ) (hk : k + d = N'),
          backwardScan (fun j ↦ u j * r j) (fun j ↦ s j * b j) ⟨k, by omega⟩ =
            s ⟨k, by omega⟩ * backwardScan r b ⟨k, by omega⟩ from
        h (N' - i.val) i.val (by omega)
      intro d; induction d with
      | zero =>
          intro k hk
          have hlast : (⟨k, by omega⟩ : Fin (N' + 1)) =
              ⟨(N' + 1) - 1, Nat.sub_lt (Nat.succ_pos N') Nat.one_pos⟩ := Fin.ext (by simp; omega)
          rw [hlast, backwardScan_last (N := N' + 1), backwardScan_last (N := N' + 1)]
      | succ d ih =>
          intro k hk; let j : Fin N' := ⟨k, by omega⟩
          have hcast : (⟨k, by omega⟩ : Fin (N' + 1)) = j.castSucc := rfl
          have hih : backwardScan (fun t ↦ u t * r t) (fun t ↦ s t * b t) j.succ =
              s j.succ * backwardScan r b j.succ := ih (k + 1) (by omega)
          have hsk : s j.castSucc =
              u ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.add_sub_cancel N' 1).symm⟩ * s j.succ :=
            hs k (by omega)
          rw [hcast, backwardScan_castSucc, backwardScan_castSucc, hih, hsk]; ring

/-- Forward dynamic programming recurrence computing `K_L *ᵥ ψ` in linear time. -/
noncomputable def fastLowerMulVec {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (ψ : Fin M → ℝ) : Fin N → ℝ :=
  forwardScan (lowerRatio x y ε) (lowerBlockDot x y ε ψ)

/-- Definitional formula for `fastLowerMulVec`. -/
theorem fastLowerMulVec_def {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (ψ : Fin M → ℝ) :
    fastLowerMulVec x y ε ψ = forwardScan (lowerRatio x y ε) (lowerBlockDot x y ε ψ) := rfl

/-- Initial value of `fastLowerMulVec` at row `0`. -/
@[simp]
theorem fastLowerMulVec_zero {N M : ℕ} [NeZero N] [NeZero M] (x : Fin N → ℝ)
    (y : Fin M → ℝ) (ε : ℝ) (ψ : Fin M → ℝ) :
    fastLowerMulVec x y ε ψ 0 = lowerBlockDot x y ε ψ 0 := rfl

/-- Forward recurrence step of `fastLowerMulVec` at row `i.succ`. -/
theorem fastLowerMulVec_succ {N M : ℕ} [NeZero M] (x : Fin (N + 1) → ℝ)
    (y : Fin M → ℝ) (ε : ℝ) (ψ : Fin M → ℝ) (i : Fin N) :
    fastLowerMulVec x y ε ψ i.succ =
      lowerRatio x y ε ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.add_sub_cancel N 1).symm⟩ *
        fastLowerMulVec x y ε ψ i.castSucc + lowerBlockDot x y ε ψ i.succ := rfl

/-- Backward dynamic programming recurrence computing `K_U *ᵥ ψ` in linear time. -/
noncomputable def fastUpperMulVec {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (ψ : Fin M → ℝ) : Fin N → ℝ :=
  backwardScan (upperRatio x y ε) (upperBlockDot x y ε ψ)

/-- Definitional formula for `fastUpperMulVec`. -/
theorem fastUpperMulVec_def {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (ψ : Fin M → ℝ) :
    fastUpperMulVec x y ε ψ = backwardScan (upperRatio x y ε) (upperBlockDot x y ε ψ) := rfl

/-- Terminal value of `fastUpperMulVec` at the last row `N - 1`. -/
@[simp]
theorem fastUpperMulVec_last {N M : ℕ} [NeZero N] [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (ψ : Fin M → ℝ) :
    fastUpperMulVec x y ε ψ ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ =
      upperBlockDot x y ε ψ ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ := backwardScan_last _ _

/-- Backward recurrence step of `fastUpperMulVec` at row `i.castSucc`. -/
theorem fastUpperMulVec_castSucc {N M : ℕ} [NeZero M] (x : Fin (N + 1) → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (ψ : Fin M → ℝ) (i : Fin N) :
    fastUpperMulVec x y ε ψ i.castSucc =
      upperRatio x y ε ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.add_sub_cancel N 1).symm⟩ *
        fastUpperMulVec x y ε ψ i.succ + upperBlockDot x y ε ψ i.castSucc :=
  backwardScan_castSucc _ _ i

/-- Fast 1D matrix-vector product `K *ᵥ ψ` computed via `fastLowerMulVec + fastUpperMulVec`. -/
noncomputable def fastMulVec1D {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (ψ : Fin M → ℝ) : Fin N → ℝ := fastLowerMulVec x y ε ψ + fastUpperMulVec x y ε ψ

/-- Definitional formula for `fastMulVec1D`. -/
theorem fastMulVec1D_def {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (ψ : Fin M → ℝ) :
    fastMulVec1D x y ε ψ = fastLowerMulVec x y ε ψ + fastUpperMulVec x y ε ψ := rfl

/-- Entrywise evaluation of `fastMulVec1D`. -/
@[simp]
theorem fastMulVec1D_apply {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (ψ : Fin M → ℝ) (i : Fin N) :
    fastMulVec1D x y ε ψ i = fastLowerMulVec x y ε ψ i + fastUpperMulVec x y ε ψ i := rfl

private theorem mulVec_filter_of_zero {M : ℕ} (row ψ : Fin M → ℝ) (P : Fin M → Prop)
    [DecidablePred P] (h0 : ∀ j, ¬ P j → row j = 0) :
    row ⬝ᵥ ψ = ∑ j : Fin M with P j, row j * ψ j := by
  simp only [dotProduct]; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have hzero : (∑ j : Fin M with ¬ P j, row j * ψ j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [h0 j (Finset.mem_filter.mp hj).2, zero_mul]
  rw [hzero, add_zero]

/-- Filtered sum representation of `(lowerKernel x y ε *ᵥ ψ) i`. -/
theorem lowerKernel_mulVec_apply {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (ψ : Fin M → ℝ) (i : Fin N) : (lowerKernel x y ε *ᵥ ψ) i =
      ∑ j : Fin M with j.val < dividingIndex x y i, lowerKernel x y ε i j * ψ j :=
  mulVec_filter_of_zero _ ψ _ fun j hj ↦ by rw [lowerKernel_apply, ite_eq_right hj]

/-- Filtered sum representation of `(upperKernel x y ε *ᵥ ψ) i`. -/
theorem upperKernel_mulVec_apply {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (ψ : Fin M → ℝ) (i : Fin N) : (upperKernel x y ε *ᵥ ψ) i =
      ∑ j : Fin M with dividingIndex x y i ≤ j.val, upperKernel x y ε i j * ψ j :=
  mulVec_filter_of_zero _ ψ _ fun j hj ↦ by rw [upperKernel_apply, ite_eq_right hj]

private theorem sum_filter_split {α : Type*} [Fintype α] (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ a, P a → Q a) (f : α → ℝ) :
    (∑ a with P a, f a) + (∑ a with ¬ P a ∧ Q a, f a) = ∑ a with Q a, f a := by
  classical
  have h1 : Finset.univ.filter P = (Finset.univ.filter Q).filter P := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hp ↦ ⟨hPQ a hp, hp⟩, And.right⟩
  have h2 : Finset.univ.filter (fun a ↦ ¬ P a ∧ Q a) =
      (Finset.univ.filter Q).filter (fun a ↦ ¬ P a) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
  rw [h1, h2]; exact Finset.sum_filter_add_sum_filter_not (Finset.univ.filter Q) P f

/-- Exactness of `fastLowerMulVec`: `fastLowerMulVec x y ε ψ = lowerKernel x y ε *ᵥ ψ`. -/
theorem fastLowerMulVec_eq_mulVec {N M : ℕ} [NeZero M] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) (ε : ℝ) (ψ : Fin M → ℝ) :
    fastLowerMulVec x y ε ψ = lowerKernel x y ε *ᵥ ψ := by
  cases N with
  | zero => funext i; exact i.elim0
  | succ N' =>
      suffices h : ∀ (k : ℕ) (hk : k < N' + 1),
          fastLowerMulVec x y ε ψ ⟨k, hk⟩ = (lowerKernel x y ε *ᵥ ψ) ⟨k, hk⟩ by
        funext i; exact h i.val i.isLt
      intro k; induction k with
      | zero =>
          intro _; change fastLowerMulVec x y ε ψ 0 = (lowerKernel x y ε *ᵥ ψ) 0
          rw [fastLowerMulVec_zero, lowerBlockDot_eq_sum_filter, lowerKernel_mulVec_apply]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext j; simp [lowerLo_zero, lowerHi_def]
      | succ k ih =>
          intro hk; let i : Fin N' := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
          have hih : fastLowerMulVec x y ε ψ i.castSucc = (lowerKernel x y ε *ᵥ ψ) i.castSucc :=
            ih (Nat.lt_of_succ_lt hk)
          change fastLowerMulVec x y ε ψ i.succ = (lowerKernel x y ε *ᵥ ψ) i.succ
          rw [fastLowerMulVec_succ, hih, lowerKernel_mulVec_apply, lowerKernel_mulVec_apply,
            lowerBlockDot_eq_sum_filter, Finset.mul_sum]
          have hpref : (∑ j : Fin M with j.val < dividingIndex x y i.castSucc,
              lowerRatio x y ε ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.add_sub_cancel N' 1).symm⟩ *
                (lowerKernel x y ε i.castSucc j * ψ j)) =
              ∑ j : Fin M with j.val < dividingIndex x y i.castSucc,
                lowerKernel x y ε i.succ j * ψ j :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [← mul_assoc, ← lowerKernel_succ_row_prefix hx ε i (Finset.mem_filter.mp hj).2]
          have hfilt : (Finset.univ.filter fun j : Fin M ↦
              lowerLo x y i.succ ≤ j.val ∧ j.val < lowerHi x y i.succ) =
              Finset.univ.filter fun j : Fin M ↦
                ¬ j.val < dividingIndex x y i.castSucc ∧ j.val < dividingIndex x y i.succ := by
            ext j; simp [lowerLo_succ, lowerHi_def]
          rw [hpref, hfilt]
          exact sum_filter_split (fun j : Fin M ↦ j.val < dividingIndex x y i.castSucc)
            (fun j : Fin M ↦ j.val < dividingIndex x y i.succ)
            (fun j hj ↦ lt_of_lt_of_le hj (dividingIndex_mono hx (Fin.castSucc_le_succ i))) _

/-- Exactness of `fastUpperMulVec`: `fastUpperMulVec x y ε ψ = upperKernel x y ε *ᵥ ψ`. -/
theorem fastUpperMulVec_eq_mulVec {N M : ℕ} [NeZero M] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) (ε : ℝ) (ψ : Fin M → ℝ) :
    fastUpperMulVec x y ε ψ = upperKernel x y ε *ᵥ ψ := by
  cases N with
  | zero => funext i; exact i.elim0
  | succ N' =>
      suffices h : ∀ (d k : ℕ) (hk : k + d = N'),
          fastUpperMulVec x y ε ψ ⟨k, by omega⟩ = (upperKernel x y ε *ᵥ ψ) ⟨k, by omega⟩ by
        funext i; exact h (N' - i.val) i.val (by omega)
      intro d; induction d with
      | zero =>
          intro k hk
          have hlast : (⟨k, by omega⟩ : Fin (N' + 1)) =
              ⟨(N' + 1) - 1, Nat.sub_lt (Nat.succ_pos N') Nat.one_pos⟩ := Fin.ext (by simp; omega)
          rw [hlast, fastUpperMulVec_last, upperBlockDot_eq_sum_filter, upperKernel_mulVec_apply]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          have hhi : upperHi x y ⟨(N' + 1) - 1, Nat.sub_lt (Nat.succ_pos N') Nat.one_pos⟩ = M :=
            upperHi_last x y
          ext j; rw [hhi]; simp [upperLo_def]
      | succ d ih =>
          intro k hk; let i : Fin N' := ⟨k, by omega⟩
          have hcast : (⟨k, by omega⟩ : Fin (N' + 1)) = i.castSucc := rfl
          have hih : fastUpperMulVec x y ε ψ i.succ = (upperKernel x y ε *ᵥ ψ) i.succ :=
            ih (k + 1) (by omega)
          rw [hcast, fastUpperMulVec_castSucc, hih, upperKernel_mulVec_apply,
            upperKernel_mulVec_apply, upperBlockDot_eq_sum_filter, Finset.mul_sum]
          have hsuff : (∑ j : Fin M with dividingIndex x y i.succ ≤ j.val,
              upperRatio x y ε ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.add_sub_cancel N' 1).symm⟩ *
                (upperKernel x y ε i.succ j * ψ j)) =
              ∑ j : Fin M with dividingIndex x y i.succ ≤ j.val,
                upperKernel x y ε i.castSucc j * ψ j :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [← mul_assoc, ← upperKernel_castSucc_row_suffix hx ε i (Finset.mem_filter.mp hj).2]
          have hfilt : (Finset.univ.filter fun j : Fin M ↦
              upperLo x y i.castSucc ≤ j.val ∧ j.val < upperHi x y i.castSucc) =
              Finset.univ.filter fun j : Fin M ↦
                ¬ dividingIndex x y i.succ ≤ j.val ∧ dividingIndex x y i.castSucc ≤ j.val := by
            ext j; simp only [upperLo_def, upperHi_castSucc, mem_filter, mem_univ, true_and, not_le]
            exact and_comm
          rw [hsuff, hfilt]
          exact sum_filter_split (fun j : Fin M ↦ dividingIndex x y i.succ ≤ j.val)
            (fun j : Fin M ↦ dividingIndex x y i.castSucc ≤ j.val)
            (fun j hj ↦ le_trans (dividingIndex_mono hx (Fin.castSucc_le_succ i)) hj) _

/-- Exactness of `fastMulVec1D`: `fastMulVec1D x y ε ψ = kernel1D x y ε *ᵥ ψ`. -/
theorem fastMulVec1D_eq_mulVec {N M : ℕ} [NeZero M] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) (hy : StrictMono y) (ε : ℝ) (ψ : Fin M → ℝ) :
    fastMulVec1D x y ε ψ = kernel1D x y ε *ᵥ ψ := by
  rw [fastMulVec1D_def, fastLowerMulVec_eq_mulVec hx ε ψ, fastUpperMulVec_eq_mulVec hx ε ψ,
    ← Matrix.add_mulVec, ← kernel1D_eq_lowerKernel_add_upperKernel hy ε]

/-- Exactness of transposed `fastMulVec1D`:
`fastMulVec1D y x ε φ = (kernel1D x y ε)ᵀ *ᵥ φ`. -/
theorem fastMulVec1D_transpose_eq_mulVec {N M : ℕ} [NeZero N] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : StrictMono x) (hy : Monotone y) (ε : ℝ) (φ : Fin N → ℝ) :
    fastMulVec1D y x ε φ = (kernel1D x y ε)ᵀ *ᵥ φ := by
  rw [kernel1D_transpose]; exact fastMulVec1D_eq_mulVec hy hx ε φ

end FastMatVec

/-! ### Arithmetic Operation Counts and Complexity Bounds -/

section OperationCounts

/-- Additions in a dot product of length `L`: `L - 1` in `ℕ` (`0` if `L = 0`). -/
def dotAddCount (L : ℕ) : ℕ := L - 1

/-- Additions in `r * prev + dot` where `dot` has length `L`: `0` if `L = 0`, else `(L - 1) + 1`. -/
def stepAddCount (L : ℕ) : ℕ := if L = 0 then 0 else (L - 1) + 1

/-- `stepAddCount L` simplifies to `L` for every `L : ℕ`. -/
@[simp]
theorem stepAddCount_eq (L : ℕ) : stepAddCount L = L := by
  rw [stepAddCount]; split_ifs <;> omega

/-- Exact multiplication count for `fastLowerMulVec`. -/
noncomputable def lowerMulCount {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) : ℕ :=
  match N with
  | 0 => 0
  | N' + 1 => (lowerHi x y 0 - lowerLo x y 0) +
      ∑ i : Fin N', (1 + (lowerHi x y i.succ - lowerLo x y i.succ))

/-- Exact addition count for `fastLowerMulVec`. -/
noncomputable def lowerAddCount {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) : ℕ :=
  match N with
  | 0 => 0
  | N' + 1 => dotAddCount (lowerHi x y 0 - lowerLo x y 0) +
      ∑ i : Fin N', stepAddCount (lowerHi x y i.succ - lowerLo x y i.succ)

/-- Exact multiplication count for `fastUpperMulVec`. -/
noncomputable def upperMulCount {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) : ℕ :=
  match N with
  | 0 => 0
  | N' + 1 => (upperHi x y (Fin.last N') - upperLo x y (Fin.last N')) +
      ∑ i : Fin N', (1 + (upperHi x y i.castSucc - upperLo x y i.castSucc))

/-- Exact addition count for `fastUpperMulVec`. -/
noncomputable def upperAddCount {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) : ℕ :=
  match N with
  | 0 => 0
  | N' + 1 => dotAddCount (upperHi x y (Fin.last N') - upperLo x y (Fin.last N')) +
      ∑ i : Fin N', stepAddCount (upperHi x y i.castSucc - upperLo x y i.castSucc)

/-- Total multiplication count for `fastMulVec1D`. -/
noncomputable def totalMulCount1D {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) : ℕ :=
  lowerMulCount x y + upperMulCount x y

/-- Definitional formula for `totalMulCount1D`. -/
theorem totalMulCount1D_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) :
    totalMulCount1D x y = lowerMulCount x y + upperMulCount x y := rfl

/-- Total addition count for `fastMulVec1D` (including `N` additions for `p + q`). -/
noncomputable def totalAddCount1D {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) : ℕ :=
  lowerAddCount x y + upperAddCount x y + N

/-- Definitional formula for `totalAddCount1D`. -/
theorem totalAddCount1D_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) :
    totalAddCount1D x y = lowerAddCount x y + upperAddCount x y + N := rfl

/-- Exact formula for `lowerMulCount`: `N + dividingIndex x y ⟨N - 1, ...⟩ - 1`. -/
theorem lowerMulCount_eq {N M : ℕ} [NeZero N] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) :
    lowerMulCount x y =
      N + dividingIndex x y ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ - 1 := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ N' =>
      have hsum := sum_lowerHi_sub_lowerLo (y := y) hx; rw [Fin.sum_univ_succ] at hsum
      simp only [lowerMulCount, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]; omega

/-- Exact formula for `upperMulCount`: `N + M - dividingIndex x y 0 - 1`. -/
theorem upperMulCount_eq {N M : ℕ} [NeZero N] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) : upperMulCount x y = N + M - dividingIndex x y 0 - 1 := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ N' =>
      have hsum := sum_upperHi_sub_upperLo (y := y) hx; rw [Fin.sum_univ_castSucc] at hsum
      have hle := dividingIndex_le x y (0 : Fin (N' + 1))
      simp only [upperMulCount, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]; omega

/-- Exact rectangular formula for `totalMulCount1D`. -/
theorem totalMulCount1D_eq {N M : ℕ} [NeZero N] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) :
    totalMulCount1D x y =
      2 * N + M + dividingIndex x y ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ -
        dividingIndex x y 0 - 2 := by
  have h0_le_M := dividingIndex_le x y (0 : Fin N)
  have h0_le_last := dividingIndex_mono (y := y) hx
    (Fin.zero_le ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩)
  have hNpos := NeZero.pos N
  rw [totalMulCount1D, lowerMulCount_eq hx, upperMulCount_eq hx]; omega

/-- Square-mesh specialization of `totalMulCount1D`. -/
theorem totalMulCount1D_sq_eq {N : ℕ} [NeZero N] {x y : Fin N → ℝ} (hx : Monotone x) :
    totalMulCount1D x y = 3 * N + dividingIndex x y ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ -
      dividingIndex x y 0 - 2 := by rw [totalMulCount1D_eq hx]; omega

/-- Linear multiplication complexity bound for rectangular meshes: `< 2 * N + 2 * M`. -/
theorem totalMulCount1D_lt {N M : ℕ} [NeZero N] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) : totalMulCount1D x y < 2 * N + 2 * M := by
  have hlast := dividingIndex_le x y ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
  have hNpos := NeZero.pos N; rw [totalMulCount1D_eq hx]; omega

/-- Linear multiplication complexity bound for square meshes: `totalMulCount1D x y < 4 * N`. -/
theorem totalMulCount1D_sq_lt {N : ℕ} [NeZero N] {x y : Fin N → ℝ} (hx : Monotone x) :
    totalMulCount1D x y < 4 * N := by have h := totalMulCount1D_lt (y := y) hx; omega

/-- Exact formula for `lowerAddCount` across both boundary regimes of `ζ(0)`. -/
theorem lowerAddCount_eq {N M : ℕ} [NeZero N] {x : Fin N → ℝ} {y : Fin M → ℝ} (hx : Monotone x) :
    lowerAddCount x y = dividingIndex x y ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ -
      (if 0 < dividingIndex x y 0 then 1 else 0) := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ N' =>
      have hsum := sum_lowerHi_sub_lowerLo (y := y) hx; rw [Fin.sum_univ_succ] at hsum
      have h0 : lowerHi x y 0 - lowerLo x y 0 = dividingIndex x y 0 := by
        simp [lowerHi_def, lowerLo_zero]
      have hmono := dividingIndex_mono (y := y) hx
        (Fin.zero_le ⟨N' + 1 - 1, Nat.sub_lt (Nat.succ_pos N') Nat.one_pos⟩)
      simp only [lowerAddCount, stepAddCount_eq, dotAddCount, h0]; split_ifs <;> omega

/-- Exact formula for `lowerAddCount` when `0 < dividingIndex x y 0`. -/
theorem lowerAddCount_eq_of_pos {N M : ℕ} [NeZero N] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) (hpos : 0 < dividingIndex x y 0) :
    lowerAddCount x y = dividingIndex x y ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ - 1 := by
  rw [lowerAddCount_eq hx, ite_eq_left hpos]

/-- Exact formula for `lowerAddCount` when `dividingIndex x y 0 = 0`. -/
theorem lowerAddCount_eq_of_zero {N M : ℕ} [NeZero N] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) (hzero : dividingIndex x y 0 = 0) :
    lowerAddCount x y = dividingIndex x y ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ := by
  rw [lowerAddCount_eq hx, ite_eq_right (by omega : ¬ 0 < dividingIndex x y 0), Nat.sub_zero]

/-- Exact formula for `upperAddCount` across both boundary regimes of `ζ(N - 1)`. -/
theorem upperAddCount_eq {N M : ℕ} [NeZero N] {x : Fin N → ℝ} {y : Fin M → ℝ} (hx : Monotone x) :
    upperAddCount x y = (M - dividingIndex x y 0) -
      (if dividingIndex x y ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ < M then 1 else 0) := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ N' =>
      have hsum := sum_upperHi_sub_upperLo (y := y) hx; rw [Fin.sum_univ_castSucc] at hsum
      have hhi : upperHi x y (Fin.last N') = M := upperHi_last x y
      have hlo : upperLo x y (Fin.last N') = dividingIndex x y (Fin.last N') := rfl
      have hlast : Fin.last N' = ⟨N' + 1 - 1, Nat.sub_lt (Nat.succ_pos N') Nat.one_pos⟩ := rfl
      have hmono := dividingIndex_mono (y := y) hx (Fin.zero_le (Fin.last N'))
      have hle := dividingIndex_le x y (Fin.last N')
      simp only [upperAddCount, stepAddCount_eq, dotAddCount, hhi, hlo]
      rw [← hlast]; split_ifs <;> omega

/-- Exact formula for `upperAddCount` when `dividingIndex x y ⟨N - 1, ...⟩ < M`. -/
theorem upperAddCount_eq_of_lt {N M : ℕ} [NeZero N] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) (hlt : dividingIndex x y ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ < M) :
    upperAddCount x y = M - dividingIndex x y 0 - 1 := by
  rw [upperAddCount_eq hx, ite_eq_left hlt]

/-- Exact formula for `upperAddCount` when `dividingIndex x y ⟨N - 1, ...⟩ = M`. -/
theorem upperAddCount_eq_of_eq {N M : ℕ} [NeZero N] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) (heq : dividingIndex x y ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ = M) :
    upperAddCount x y = M - dividingIndex x y 0 := by
  rw [upperAddCount_eq hx, ite_eq_right (by omega), Nat.sub_zero]

/-- Interior formula for `totalAddCount1D` when `0 < ζ(0)` and `ζ(N - 1) < M`. -/
theorem totalAddCount1D_eq_of_interior {N M : ℕ} [NeZero N] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) (hpos : 0 < dividingIndex x y 0)
    (hlt : dividingIndex x y ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ < M) :
    totalAddCount1D x y = N + M + dividingIndex x y ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ -
      dividingIndex x y 0 - 2 := by
  have hmono := dividingIndex_mono (y := y) hx
    (Fin.zero_le ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩)
  rw [totalAddCount1D, lowerAddCount_eq_of_pos hx hpos, upperAddCount_eq_of_lt hx hlt]; omega

/-- Interior square-mesh formula and `< 3 * N` bound for `totalAddCount1D`. -/
theorem totalAddCount1D_sq_lt_of_interior {N : ℕ} [NeZero N] {x y : Fin N → ℝ}
    (hx : Monotone x) (hpos : 0 < dividingIndex x y 0)
    (hlt : dividingIndex x y ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ < N) :
    totalAddCount1D x y = 2 * N + dividingIndex x y ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ -
      dividingIndex x y 0 - 2 ∧ totalAddCount1D x y < 3 * N := by
  have heq := totalAddCount1D_eq_of_interior hx hpos hlt; exact ⟨by rw [heq]; omega, by omega⟩

/-- Unconditional rectangular addition bound: `totalAddCount1D x y ≤ N + 2 * M`. -/
theorem totalAddCount1D_le {N M : ℕ} {x : Fin N → ℝ} {y : Fin M → ℝ} (hx : Monotone x) :
    totalAddCount1D x y ≤ N + 2 * M := by
  cases N with
  | zero => simp [totalAddCount1D, lowerAddCount, upperAddCount]
  | succ N' =>
      have hlast := dividingIndex_le x y ⟨N' + 1 - 1, Nat.sub_lt (Nat.succ_pos N') Nat.one_pos⟩
      rw [totalAddCount1D, lowerAddCount_eq hx, upperAddCount_eq hx]; omega

/-- Unconditional square-mesh addition bound: `totalAddCount1D x y ≤ 3 * N`. -/
theorem totalAddCount1D_sq_le {N : ℕ} {x y : Fin N → ℝ} (hx : Monotone x) :
    totalAddCount1D x y ≤ 3 * N := by have h := totalAddCount1D_le (y := y) hx; omega

/-- Verified multiplication counts on the 5-point benchmark `(exX, exY)`. -/
theorem ex_mulCount :
    lowerMulCount exX exY = 9 ∧ upperMulCount exX exY = 9 ∧
      totalMulCount1D exX exY = 18 ∧ totalMulCount1D exX exY < 4 * 5 := by
  have hx := exX_strictMono.monotone
  have hl : lowerMulCount exX exY = 9 := by rw [lowerMulCount_eq hx]; simp [ex_dividingIndex]
  have hu : upperMulCount exX exY = 9 := by rw [upperMulCount_eq hx]; simp [ex_dividingIndex]
  exact ⟨hl, hu, by rw [totalMulCount1D, hl, hu], by rw [totalMulCount1D, hl, hu]; omega⟩

/-- Sharp boundary addition count on `(exX, exY)`: since `ζ(0) = 0` and `ζ(4) = 5`, we get
`lowerAddCount = 5`, `upperAddCount = 5`, and `totalAddCount1D = 15 = 3 * 5`. -/
theorem ex_addCount_boundary :
    lowerAddCount exX exY = 5 ∧ upperAddCount exX exY = 5 ∧
      totalAddCount1D exX exY = 15 ∧ ¬ totalAddCount1D exX exY < 3 * 5 := by
  have hx := exX_strictMono.monotone
  have h0 : dividingIndex exX exY 0 = 0 := by simp [ex_dividingIndex]
  have h4 : dividingIndex exX exY ⟨5 - 1, by omega⟩ = 5 := by simp [ex_dividingIndex]
  have hl : lowerAddCount exX exY = 5 := by rw [lowerAddCount_eq_of_zero hx h0, h4]
  have hu : upperAddCount exX exY = 5 := by rw [upperAddCount_eq_of_eq hx h4, h0]
  exact ⟨hl, hu, by rw [totalAddCount1D, hl, hu], by rw [totalAddCount1D, hl, hu]; omega⟩

end OperationCounts

/-! ### Log-Domain Stabilization in 1D -/

section LogDomainStabilization

/-- Log-domain stabilized 1D kernel matrix `diag(exp(a / ε)) * K * diag(exp(b / ε))`. -/
noncomputable def stabilizedKernel1D {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (b : Fin M → ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.diagonal (fun i ↦ Real.exp (a i / ε)) * kernel1D x y ε *
    Matrix.diagonal (fun j ↦ Real.exp (b j / ε))

/-- Definitional formula for `stabilizedKernel1D`. -/
theorem stabilizedKernel1D_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (b : Fin M → ℝ) : stabilizedKernel1D x y ε a b =
      Matrix.diagonal (fun i ↦ Real.exp (a i / ε)) * kernel1D x y ε *
        Matrix.diagonal (fun j ↦ Real.exp (b j / ε)) := rfl

/-- Entrywise evaluation of `stabilizedKernel1D`. -/
@[simp]
theorem stabilizedKernel1D_apply {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (b : Fin M → ℝ) (i : Fin N) (j : Fin M) :
    stabilizedKernel1D x y ε a b i j = Real.exp ((a i + b j) / ε) * kernel1D x y ε i j := by
  rw [stabilizedKernel1D_def, Matrix.mul_diagonal, Matrix.diagonal_mul, add_div, Real.exp_add]; ring

/-- Every entry of `stabilizedKernel1D` is strictly positive. -/
theorem stabilizedKernel1D_pos {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (b : Fin M → ℝ) (i : Fin N) (j : Fin M) :
    0 < stabilizedKernel1D x y ε a b i j := by
  rw [stabilizedKernel1D_apply]; exact mul_pos (Real.exp_pos _) (kernel1D_pos x y ε i j)

/-- Transposing `stabilizedKernel1D` swaps the meshes and absorption vectors. -/
@[simp]
theorem stabilizedKernel1D_transpose {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (b : Fin M → ℝ) :
    (stabilizedKernel1D x y ε a b)ᵀ = stabilizedKernel1D y x ε b a := by
  ext i j; simp only [Matrix.transpose_apply, stabilizedKernel1D_apply, kernel1D_apply]
  rw [add_comm (a j) (b i), abs_sub_comm]

/-- Stabilized lower sub-block `exp((a i + b j) / ε) * lowerKernel x y ε i j`. -/
noncomputable def stabLowerKernel {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (b : Fin M → ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦ Real.exp ((a i + b j) / ε) * lowerKernel x y ε i j

/-- Stabilized upper sub-block `exp((a i + b j) / ε) * upperKernel x y ε i j`. -/
noncomputable def stabUpperKernel {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (b : Fin M → ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦ Real.exp ((a i + b j) / ε) * upperKernel x y ε i j

/-- Entrywise evaluation of `stabLowerKernel`. -/
@[simp]
theorem stabLowerKernel_apply {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (b : Fin M → ℝ) (i : Fin N) (j : Fin M) :
    stabLowerKernel x y ε a b i j = Real.exp ((a i + b j) / ε) * lowerKernel x y ε i j := rfl

/-- Entrywise evaluation of `stabUpperKernel`. -/
@[simp]
theorem stabUpperKernel_apply {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (b : Fin M → ℝ) (i : Fin N) (j : Fin M) :
    stabUpperKernel x y ε a b i j = Real.exp ((a i + b j) / ε) * upperKernel x y ε i j := rfl

/-- Partition of the stabilized 1D kernel matrix: `K' = K'_L + K'_U`. -/
theorem stabilizedKernel1D_eq_add {N M : ℕ} {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hy : StrictMono y) (ε : ℝ) (a : Fin N → ℝ) (b : Fin M → ℝ) :
    stabilizedKernel1D x y ε a b = stabLowerKernel x y ε a b + stabUpperKernel x y ε a b := by
  ext i j; simp only [Matrix.add_apply, stabilizedKernel1D_apply, stabLowerKernel_apply,
    stabUpperKernel_apply]
  have hk := congrFun (congrFun (kernel1D_eq_lowerKernel_add_upperKernel (x := x) hy ε) i) j
  simp only [Matrix.add_apply] at hk; rw [hk, mul_add]

/-- Stabilized lower ratio entry `exp((a_{i+1} - a_i) / ε) * r_i`. -/
noncomputable def stabLowerRatio {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (a : Fin N → ℝ) (i : Fin (N - 1)) : ℝ :=
  Real.exp ((a ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
    a ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩) / ε) * lowerRatio x y ε i

/-- Definitional formula for `stabLowerRatio`. -/
theorem stabLowerRatio_def {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (i : Fin (N - 1)) : stabLowerRatio x y ε a i = Real.exp ((a ⟨i.val + 1,
      Nat.add_lt_of_lt_sub i.isLt⟩ - a ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩) / ε) *
      lowerRatio x y ε i := rfl

/-- Stabilized upper ratio entry `exp((a_i - a_{i+1}) / ε) * r'_i`. -/
noncomputable def stabUpperRatio {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (a : Fin N → ℝ) (i : Fin (N - 1)) : ℝ :=
  Real.exp ((a ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩ -
    a ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) / ε) * upperRatio x y ε i

/-- Definitional formula for `stabUpperRatio`. -/
theorem stabUpperRatio_def {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (i : Fin (N - 1)) : stabUpperRatio x y ε a i = Real.exp ((a ⟨i.val,
      lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩ - a ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) / ε) *
      upperRatio x y ε i := rfl

/-- Explicit exponential formula for `stabLowerRatio` when `0 < dividingIndex x y i`. -/
theorem stabLowerRatio_eq_exp {N M : ℕ} [NeZero M] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) (ε : ℝ) (a : Fin N → ℝ) (i : Fin (N - 1))
    (hpos : 0 < dividingIndex x y ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩) :
    stabLowerRatio x y ε a i = Real.exp (((a ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
      a ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩) - (x ⟨i.val + 1,
      Nat.add_lt_of_lt_sub i.isLt⟩ - x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩)) / ε) := by
  rw [stabLowerRatio_def, lowerRatio_eq_exp hx ε i hpos, ← Real.exp_add]; congr 1; ring

/-- Explicit exponential formula for `stabUpperRatio` when `dividingIndex x y (i + 1) < M`. -/
theorem stabUpperRatio_eq_exp {N M : ℕ} [NeZero M] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) (ε : ℝ) (a : Fin N → ℝ) (i : Fin (N - 1))
    (hlt : dividingIndex x y ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ < M) :
    stabUpperRatio x y ε a i = Real.exp (((a ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩ -
      a ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) - (x ⟨i.val + 1,
      Nat.add_lt_of_lt_sub i.isLt⟩ - x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩)) / ε) := by
  rw [stabUpperRatio_def, upperRatio_eq_exp hx ε i hlt, ← Real.exp_add]; congr 1; ring

/-- Stabilized lower block-edge vector. -/
noncomputable def stabLowerBlockEdge {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (b : Fin M → ℝ) (i : Fin N) : Fin (lowerHi x y i - lowerLo x y i) → ℝ :=
  fun k ↦ Real.exp ((a i + b ⟨lowerLo x y i + k.val,
    lt_of_lt_of_le (Nat.add_lt_of_lt_sub' k.isLt) (lowerHi_le x y i)⟩) / ε) *
    lowerBlockEdge x y ε i k

/-- Definitional formula for `stabLowerBlockEdge`. -/
theorem stabLowerBlockEdge_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (b : Fin M → ℝ) (i : Fin N) (k : Fin (lowerHi x y i - lowerLo x y i)) :
    stabLowerBlockEdge x y ε a b i k = Real.exp ((a i + b ⟨lowerLo x y i + k.val,
      lt_of_lt_of_le (Nat.add_lt_of_lt_sub' k.isLt) (lowerHi_le x y i)⟩) / ε) *
      lowerBlockEdge x y ε i k := rfl

/-- Stabilized upper block-edge vector. -/
noncomputable def stabUpperBlockEdge {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (b : Fin M → ℝ) (i : Fin N) : Fin (upperHi x y i - upperLo x y i) → ℝ :=
  fun k ↦ Real.exp ((a i + b ⟨upperLo x y i + k.val,
    lt_of_lt_of_le (Nat.add_lt_of_lt_sub' k.isLt) (upperHi_le x y i)⟩) / ε) *
    upperBlockEdge x y ε i k

/-- Definitional formula for `stabUpperBlockEdge`. -/
theorem stabUpperBlockEdge_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (b : Fin M → ℝ) (i : Fin N) (k : Fin (upperHi x y i - upperLo x y i)) :
    stabUpperBlockEdge x y ε a b i k = Real.exp ((a i + b ⟨upperLo x y i + k.val,
      lt_of_lt_of_le (Nat.add_lt_of_lt_sub' k.isLt) (upperHi_le x y i)⟩) / ε) *
      upperBlockEdge x y ε i k := rfl

/-- Stabilized lower block-edge dot product. -/
noncomputable def stabLowerBlockDot {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ) (i : Fin N) : ℝ :=
  ∑ k : Fin (lowerHi x y i - lowerLo x y i), stabLowerBlockEdge x y ε a b i k *
    ψ ⟨lowerLo x y i + k.val, lt_of_lt_of_le (Nat.add_lt_of_lt_sub' k.isLt) (lowerHi_le x y i)⟩

/-- Definitional formula for `stabLowerBlockDot`. -/
theorem stabLowerBlockDot_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ) (i : Fin N) :
    stabLowerBlockDot x y ε a b ψ i = ∑ k : Fin (lowerHi x y i - lowerLo x y i),
      stabLowerBlockEdge x y ε a b i k * ψ ⟨lowerLo x y i + k.val,
        lt_of_lt_of_le (Nat.add_lt_of_lt_sub' k.isLt) (lowerHi_le x y i)⟩ := rfl

/-- Stabilized upper block-edge dot product. -/
noncomputable def stabUpperBlockDot {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ) (i : Fin N) : ℝ :=
  ∑ k : Fin (upperHi x y i - upperLo x y i), stabUpperBlockEdge x y ε a b i k *
    ψ ⟨upperLo x y i + k.val, lt_of_lt_of_le (Nat.add_lt_of_lt_sub' k.isLt) (upperHi_le x y i)⟩

/-- Definitional formula for `stabUpperBlockDot`. -/
theorem stabUpperBlockDot_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ) (i : Fin N) :
    stabUpperBlockDot x y ε a b ψ i = ∑ k : Fin (upperHi x y i - upperLo x y i),
      stabUpperBlockEdge x y ε a b i k * ψ ⟨upperLo x y i + k.val,
        lt_of_lt_of_le (Nat.add_lt_of_lt_sub' k.isLt) (upperHi_le x y i)⟩ := rfl

/-- Scaling identity relating `stabLowerBlockDot` to `lowerBlockDot`. -/
theorem stabLowerBlockDot_eq_exp_mul {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ) (i : Fin N) :
    stabLowerBlockDot x y ε a b ψ i =
      Real.exp (a i / ε) * lowerBlockDot x y ε (fun j ↦ Real.exp (b j / ε) * ψ j) i := by
  rw [stabLowerBlockDot_def, lowerBlockDot_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [stabLowerBlockEdge_def, add_div, Real.exp_add]; ring

/-- Scaling identity relating `stabUpperBlockDot` to `upperBlockDot`. -/
theorem stabUpperBlockDot_eq_exp_mul {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ) (i : Fin N) :
    stabUpperBlockDot x y ε a b ψ i =
      Real.exp (a i / ε) * upperBlockDot x y ε (fun j ↦ Real.exp (b j / ε) * ψ j) i := by
  rw [stabUpperBlockDot_def, upperBlockDot_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [stabUpperBlockEdge_def, add_div, Real.exp_add]; ring

/-- Stabilized forward dynamic programming recurrence computing `K'_L *ᵥ ψ`. -/
noncomputable def stabFastLowerMulVec {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (a : Fin N → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ) : Fin N → ℝ :=
  forwardScan (stabLowerRatio x y ε a) (stabLowerBlockDot x y ε a b ψ)

/-- Definitional formula for `stabFastLowerMulVec`. -/
theorem stabFastLowerMulVec_def {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (a : Fin N → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ) :
    stabFastLowerMulVec x y ε a b ψ =
      forwardScan (stabLowerRatio x y ε a) (stabLowerBlockDot x y ε a b ψ) := rfl

/-- Initial value of `stabFastLowerMulVec` at row `0`. -/
@[simp]
theorem stabFastLowerMulVec_zero {N M : ℕ} [NeZero N] [NeZero M] (x : Fin N → ℝ)
    (y : Fin M → ℝ) (ε : ℝ) (a : Fin N → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ) :
    stabFastLowerMulVec x y ε a b ψ 0 = stabLowerBlockDot x y ε a b ψ 0 := rfl

/-- Forward recurrence step of `stabFastLowerMulVec` at row `i.succ`. -/
theorem stabFastLowerMulVec_succ {N M : ℕ} [NeZero M] (x : Fin (N + 1) → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (a : Fin (N + 1) → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ) (i : Fin N) :
    stabFastLowerMulVec x y ε a b ψ i.succ =
      stabLowerRatio x y ε a ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.add_sub_cancel N 1).symm⟩ *
        stabFastLowerMulVec x y ε a b ψ i.castSucc + stabLowerBlockDot x y ε a b ψ i.succ := rfl

/-- Stabilized backward dynamic programming recurrence computing `K'_U *ᵥ ψ`. -/
noncomputable def stabFastUpperMulVec {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (a : Fin N → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ) : Fin N → ℝ :=
  backwardScan (stabUpperRatio x y ε a) (stabUpperBlockDot x y ε a b ψ)

/-- Definitional formula for `stabFastUpperMulVec`. -/
theorem stabFastUpperMulVec_def {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (a : Fin N → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ) :
    stabFastUpperMulVec x y ε a b ψ =
      backwardScan (stabUpperRatio x y ε a) (stabUpperBlockDot x y ε a b ψ) := rfl

/-- Terminal value of `stabFastUpperMulVec` at the last row `N - 1`. -/
@[simp]
theorem stabFastUpperMulVec_last {N M : ℕ} [NeZero N] [NeZero M] (x : Fin N → ℝ)
    (y : Fin M → ℝ) (ε : ℝ) (a : Fin N → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ) :
    stabFastUpperMulVec x y ε a b ψ ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ =
      stabUpperBlockDot x y ε a b ψ ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ :=
  backwardScan_last _ _

/-- Backward recurrence step of `stabFastUpperMulVec` at row `i.castSucc`. -/
theorem stabFastUpperMulVec_castSucc {N M : ℕ} [NeZero M] (x : Fin (N + 1) → ℝ)
    (y : Fin M → ℝ) (ε : ℝ) (a : Fin (N + 1) → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ)
    (i : Fin N) :
    stabFastUpperMulVec x y ε a b ψ i.castSucc =
      stabUpperRatio x y ε a ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.add_sub_cancel N 1).symm⟩ *
        stabFastUpperMulVec x y ε a b ψ i.succ + stabUpperBlockDot x y ε a b ψ i.castSucc :=
  backwardScan_castSucc _ _ i

/-- Stabilized fast 1D matrix-vector multiplication `K' *ᵥ ψ`. -/
noncomputable def stabFastMulVec1D {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (a : Fin N → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ) : Fin N → ℝ :=
  stabFastLowerMulVec x y ε a b ψ + stabFastUpperMulVec x y ε a b ψ

/-- Definitional formula for `stabFastMulVec1D`. -/
theorem stabFastMulVec1D_def {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (a : Fin N → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ) :
    stabFastMulVec1D x y ε a b ψ =
      stabFastLowerMulVec x y ε a b ψ + stabFastUpperMulVec x y ε a b ψ := rfl

/-- Entrywise evaluation of `stabFastMulVec1D`. -/
@[simp]
theorem stabFastMulVec1D_apply {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (a : Fin N → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ) (i : Fin N) :
    stabFastMulVec1D x y ε a b ψ i =
      stabFastLowerMulVec x y ε a b ψ i + stabFastUpperMulVec x y ε a b ψ i := rfl

/-- Scaling relation between `stabFastLowerMulVec` and `fastLowerMulVec`. -/
theorem stabFastLowerMulVec_eq_exp_mul {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (a : Fin N → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ) (i : Fin N) :
    stabFastLowerMulVec x y ε a b ψ i =
      Real.exp (a i / ε) * fastLowerMulVec x y ε (fun j ↦ Real.exp (b j / ε) * ψ j) i := by
  let u : Fin (N - 1) → ℝ := fun k ↦ Real.exp ((a ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ -
    a ⟨k.val, lt_of_lt_of_le k.isLt (Nat.sub_le N 1)⟩) / ε)
  rw [stabFastLowerMulVec_def, show stabLowerRatio x y ε a = fun k ↦ u k * lowerRatio x y ε k from
    rfl, show stabLowerBlockDot x y ε a b ψ = fun k ↦ Real.exp (a k / ε) *
    lowerBlockDot x y ε (fun j ↦ Real.exp (b j / ε) * ψ j) k from
    funext (stabLowerBlockDot_eq_exp_mul x y ε a b ψ), fastLowerMulVec_def]
  exact forwardScan_scale (fun k ↦ Real.exp (a k / ε)) u _ _
    (fun k hk ↦ by rw [← Real.exp_add]; congr 1; ring) i

/-- Scaling relation between `stabFastUpperMulVec` and `fastUpperMulVec`. -/
theorem stabFastUpperMulVec_eq_exp_mul {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (a : Fin N → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ) (i : Fin N) :
    stabFastUpperMulVec x y ε a b ψ i =
      Real.exp (a i / ε) * fastUpperMulVec x y ε (fun j ↦ Real.exp (b j / ε) * ψ j) i := by
  let u : Fin (N - 1) → ℝ := fun k ↦ Real.exp ((a ⟨k.val, lt_of_lt_of_le k.isLt (Nat.sub_le N 1)⟩ -
    a ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) / ε)
  rw [stabFastUpperMulVec_def, show stabUpperRatio x y ε a = fun k ↦ u k * upperRatio x y ε k from
    rfl, show stabUpperBlockDot x y ε a b ψ = fun k ↦ Real.exp (a k / ε) *
    upperBlockDot x y ε (fun j ↦ Real.exp (b j / ε) * ψ j) k from
    funext (stabUpperBlockDot_eq_exp_mul x y ε a b ψ), fastUpperMulVec_def]
  exact backwardScan_scale (fun k ↦ Real.exp (a k / ε)) u _ _
    (fun k hk ↦ by rw [← Real.exp_add]; congr 1; ring) i

/-- Scaling relation between `stabFastMulVec1D` and `fastMulVec1D`. -/
theorem stabFastMulVec1D_eq_exp_mul {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (a : Fin N → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ) (i : Fin N) :
    stabFastMulVec1D x y ε a b ψ i =
      Real.exp (a i / ε) * fastMulVec1D x y ε (fun j ↦ Real.exp (b j / ε) * ψ j) i := by
  rw [stabFastMulVec1D_apply, stabFastLowerMulVec_eq_exp_mul, stabFastUpperMulVec_eq_exp_mul,
    fastMulVec1D_apply, mul_add]

/-- Exactness of `stabFastLowerMulVec`: `stabFastLowerMulVec x y ε a b ψ = K'_L *ᵥ ψ`. -/
theorem stabFastLowerMulVec_eq_mulVec {N M : ℕ} [NeZero M] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) (ε : ℝ) (a : Fin N → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ) :
    stabFastLowerMulVec x y ε a b ψ = stabLowerKernel x y ε a b *ᵥ ψ := by
  ext i; rw [stabFastLowerMulVec_eq_exp_mul, fastLowerMulVec_eq_mulVec hx]
  simp only [Matrix.mulVec, dotProduct, stabLowerKernel_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [add_div, Real.exp_add]; ring

/-- Exactness of `stabFastUpperMulVec`: `stabFastUpperMulVec x y ε a b ψ = K'_U *ᵥ ψ`. -/
theorem stabFastUpperMulVec_eq_mulVec {N M : ℕ} [NeZero M] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) (ε : ℝ) (a : Fin N → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ) :
    stabFastUpperMulVec x y ε a b ψ = stabUpperKernel x y ε a b *ᵥ ψ := by
  ext i; rw [stabFastUpperMulVec_eq_exp_mul, fastUpperMulVec_eq_mulVec hx]
  simp only [Matrix.mulVec, dotProduct, stabUpperKernel_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [add_div, Real.exp_add]; ring

/-- Exactness of `stabFastMulVec1D`: `stabFastMulVec1D = stabilizedKernel1D *ᵥ ψ`. -/
theorem stabFastMulVec1D_eq_mulVec {N M : ℕ} [NeZero M] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) (hy : StrictMono y) (ε : ℝ) (a : Fin N → ℝ) (b : Fin M → ℝ) (ψ : Fin M → ℝ) :
    stabFastMulVec1D x y ε a b ψ = stabilizedKernel1D x y ε a b *ᵥ ψ := by
  rw [stabFastMulVec1D_def, stabFastLowerMulVec_eq_mulVec hx, stabFastUpperMulVec_eq_mulVec hx,
    ← Matrix.add_mulVec, ← stabilizedKernel1D_eq_add hy]

/-- Exactness of transposed `stabFastMulVec1D`:
`stabFastMulVec1D y x ε b a φ = (stabilizedKernel1D x y ε a b)ᵀ *ᵥ φ`. -/
theorem stabFastMulVec1D_transpose_eq_mulVec {N M : ℕ} [NeZero N] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : StrictMono x) (hy : Monotone y) (ε : ℝ) (a : Fin N → ℝ) (b : Fin M → ℝ) (φ : Fin N → ℝ) :
    stabFastMulVec1D y x ε b a φ = (stabilizedKernel1D x y ε a b)ᵀ *ᵥ φ := by
  rw [stabilizedKernel1D_transpose]; exact stabFastMulVec1D_eq_mulVec hy hx ε b a φ

/-- One log-domain absorption update `(a + ε log φ, b + ε log ψ, 1, 1)`. -/
noncomputable def logAbsorbUpdate {N M : ℕ} (a : Fin N → ℝ) (b : Fin M → ℝ) (φ : Fin N → ℝ)
    (ψ : Fin M → ℝ) (ε : ℝ) : (Fin N → ℝ) × (Fin M → ℝ) × (Fin N → ℝ) × (Fin M → ℝ) :=
  (fun i ↦ a i + ε * Real.log (φ i), fun j ↦ b j + ε * Real.log (ψ j), fun _ ↦ 1, fun _ ↦ 1)

/-- Definitional formula for `logAbsorbUpdate`. -/
theorem logAbsorbUpdate_def {N M : ℕ} (a : Fin N → ℝ) (b : Fin M → ℝ) (φ : Fin N → ℝ)
    (ψ : Fin M → ℝ) (ε : ℝ) : logAbsorbUpdate a b φ ψ ε = (fun i ↦ a i + ε * Real.log (φ i),
      fun j ↦ b j + ε * Real.log (ψ j), fun _ ↦ 1, fun _ ↦ 1) := rfl

/-- Exact invariance of `diag(φ) * K' * diag(ψ)` under log-domain absorption (`0 < ε, φ, ψ`). -/
theorem logAbsorb_invariant {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) {ε : ℝ}
    (hε : 0 < ε) (a : Fin N → ℝ) (b : Fin M → ℝ) (φ : Fin N → ℝ) (ψ : Fin M → ℝ)
    (hφ : ∀ i, 0 < φ i) (hψ : ∀ j, 0 < ψ j) :
    Matrix.diagonal φ * stabilizedKernel1D x y ε a b * Matrix.diagonal ψ =
      stabilizedKernel1D x y ε (fun i ↦ a i + ε * Real.log (φ i))
        (fun j ↦ b j + ε * Real.log (ψ j)) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, stabilizedKernel1D_apply, stabilizedKernel1D_apply]
  have hexp : ((a i + ε * Real.log (φ i)) + (b j + ε * Real.log (ψ j))) / ε =
      (a i + b j) / ε + (Real.log (φ i) + Real.log (ψ j)) := by field_simp [hε.ne']; ring
  rw [hexp, Real.exp_add, Real.exp_add, Real.exp_log (hφ i), Real.exp_log (hψ j)]; ring

end LogDomainStabilization

end Papers.arxiv_2605_26659
