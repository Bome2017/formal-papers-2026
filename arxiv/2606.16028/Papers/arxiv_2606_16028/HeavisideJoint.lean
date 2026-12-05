/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Dittrich, Oliver Potocki, Philipp
   Grohs, "The Information-Theoretic Benefit of Shared Representations under Orthogonality
   Constraints", arXiv:2606.16028 (v1), https://arxiv.org/abs/2606.16028v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16028.HeavisideProduct
public import Papers.arxiv_2606_16028.WaveletBounds
public import Papers.arxiv_2606_16028.WalshModes

import all Papers.arxiv_2606_16028.Basis
import all Papers.arxiv_2606_16028.HeavisideProduct
import Mathlib.Tactic.Positivity

/-!
# Joint Approximation of Orthogonal Target Functions by Heaviside Networks

Constructs the shared-trunk shallow input Heaviside network `jointInputNet` (`\Phi^{(I)}`) and
fixed-weight deep skip-connected output Heaviside network `jointOutputNet` (`\Phi^{(O)}`) for
the orthogonal Sawtooth–Walsh target class `\mathcal{F}` from `arXiv:2606.16028v1`, and proves
the uniform `L^∞([0, 1]; ℝ^M)` approximation rate (`thm:heaviside_joint`) together with the
`N`-bit parameterization and cardinality bound `≤ 2^N`.

## Main declarations

* `Papers.arxiv_2606_16028.dyadicStepEval`,
  `Papers.arxiv_2606_16028.dyadicStepShallowNet`,
  `Papers.arxiv_2606_16028.stackShallowNets`: exact realization of dyadic step functions on
  `[0, 1)` by 1-hidden-layer Heaviside networks and multi-output stacking with padding.
* `Papers.arxiv_2606_16028.jointTruncLevel`,
  `Papers.arxiv_2606_16028.jointInputNet`,
  `Papers.arxiv_2606_16028.jointOutputNet`: shared shallow input network of width `N + 2 M^2`
  and `M + 1` outputs, and fixed-weight skip-connected output network of width `≤ 12 M` and
  depth `2 S^2`.
* `Papers.arxiv_2606_16028.jointHeavisideEval`,
  `Papers.arxiv_2606_16028.jointHeavisideLp`,
  `Papers.arxiv_2606_16028.thm_heaviside_joint`: `L^∞` realization and uniform rate bound
  `‖jointHeavisideLp - orthTargetElem‖ ≤ 64 M (N⁻¹ + S 2^{-S})`.
* `Papers.arxiv_2606_16028.bitIndex`, `Papers.arxiv_2606_16028.seqOfBits`,
  `Papers.arxiv_2606_16028.bitsOfSeq`, `Papers.arxiv_2606_16028.jointCodebook`,
  `Papers.arxiv_2606_16028.jointRealizeFromParams`,
  `Papers.arxiv_2606_16028.jointHeaviside_range_ncard_le`: explicit `N`-bit parameterization,
  `QuantizedParams 1 N` containment, and `≤ 2^N` cardinality bound.

## Source correspondence

* `main.tex` (Section 4, `thm:heaviside_joint`,
  lines 1393–1453; bit parameterization for `thm:network_gap`, lines 1474–1480).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2606_16028

open MeasureTheory Set NeuralNetwork

/-! ### 1. Dyadic Step-Function Realization by `ShallowHeavisideNet` -/

/-- Canonical left endpoint `k · 2^{-K}` of the `k`-th dyadic subinterval `dyadicU K k`. -/
noncomputable def dyadicPoint (K : ℕ) (k : Fin (2 ^ K)) : ℝ :=
  (k.val : ℝ) * (2 : ℝ) ^ (-(K : ℤ))

lemma dyadicPoint_def (K : ℕ) (k : Fin (2 ^ K)) :
    dyadicPoint K k = (k.val : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) := by
  rw [dyadicPoint]

lemma dyadicPoint_mem_dyadicU (K : ℕ) (k : Fin (2 ^ K)) :
    dyadicPoint K k ∈ dyadicU K k.val := by
  rw [dyadicPoint_def, mem_dyadicU]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(K : ℤ)) := by positivity
  exact ⟨le_rfl, mul_lt_mul_of_pos_right (by linarith) hpos⟩

lemma mem_Ico_iff_exists_dyadicU (K : ℕ) {x : ℝ} :
    x ∈ Set.Ico (0 : ℝ) 1 ↔ ∃ k : Fin (2 ^ K), x ∈ dyadicU K k.val := by
  constructor
  · intro hx
    have hpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    have hmul0 : 0 ≤ (2 : ℝ) ^ K * x := mul_nonneg hpos.le hx.1
    have hmul1 : (2 : ℝ) ^ K * x < (2 : ℝ) ^ K := by
      simpa using mul_lt_mul_of_pos_left hx.2 hpos
    have hfl0 : (0 : ℤ) ≤ ⌊(2 : ℝ) ^ K * x⌋ := Int.floor_nonneg.mpr hmul0
    have hlt : ⌊(2 : ℝ) ^ K * x⌋.toNat < 2 ^ K := by
      have hfl : (⌊(2 : ℝ) ^ K * x⌋ : ℝ) < (2 : ℝ) ^ K := (Int.floor_le _).trans_lt hmul1
      have hfl2 : (⌊(2 : ℝ) ^ K * x⌋.toNat : ℝ) < ((2 ^ K : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Int.cast_natCast, Int.toNat_of_nonneg hfl0]
        exact hfl
      exact_mod_cast hfl2
    refine ⟨⟨⌊(2 : ℝ) ^ K * x⌋.toNat, hlt⟩, ?_⟩
    rw [mem_dyadicU, zpow_neg, zpow_natCast]
    have hcast : ((⌊(2 : ℝ) ^ K * x⌋.toNat : ℕ) : ℝ) = (⌊(2 : ℝ) ^ K * x⌋ : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl0]
    rw [hcast]
    constructor
    · rw [← div_eq_mul_inv, div_le_iff₀ hpos, mul_comm]
      exact Int.floor_le _
    · rw [← div_eq_mul_inv, lt_div_iff₀ hpos, mul_comm]
      exact Int.lt_floor_add_one _
  · rintro ⟨k, hxk⟩
    exact dyadicU_subset_Ico k.isLt hxk

/-- Heaviside step-function combination realizing a dyadic step function with values `v`. -/
noncomputable def dyadicStepEval (K : ℕ) (v : Fin (2 ^ K) → ℝ) (x : ℝ) : ℝ :=
  v ⟨0, Nat.pow_pos (by norm_num)⟩ +
    ∑ i : Fin (2 ^ K - 1),
      (v ⟨i.val + 1, by have := i.isLt; have := Nat.one_le_two_pow (n := K); omega⟩ -
        v ⟨i.val, by have := i.isLt; omega⟩) *
        heaviside (x - ((i.val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(K : ℤ)))

lemma dyadicStepEval_def (K : ℕ) (v : Fin (2 ^ K) → ℝ) (x : ℝ) :
    dyadicStepEval K v x =
      v ⟨0, Nat.pow_pos (by norm_num)⟩ +
        ∑ i : Fin (2 ^ K - 1),
          (v ⟨i.val + 1, by have := i.isLt; have := Nat.one_le_two_pow (n := K); omega⟩ -
            v ⟨i.val, by have := i.isLt; omega⟩) *
            heaviside (x - ((i.val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(K : ℤ))) := by
  rw [dyadicStepEval]

private lemma dyadicStepEval_eq_of_cutoff (K : ℕ) (v : Fin (2 ^ K) → ℝ) (x : ℝ)
    (m : Fin (2 ^ K))
    (hm : ∀ i : Fin (2 ^ K - 1),
      heaviside (x - ((i.val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(K : ℤ))) =
        if i.val < m.val then 1 else 0) :
    dyadicStepEval K v x = v m := by
  rw [dyadicStepEval_def]
  have h2K : 0 < 2 ^ K := Nat.pow_pos (by norm_num)
  let vNat : ℕ → ℝ := fun i ↦ if h : i < 2 ^ K then v ⟨i, h⟩ else 0
  have hrew :
      ∑ i : Fin (2 ^ K - 1),
          (v ⟨i.val + 1, by have := i.isLt; omega⟩ -
            v ⟨i.val, by have := i.isLt; omega⟩) *
            heaviside (x - ((i.val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(K : ℤ))) =
        ∑ i : Fin (2 ^ K - 1),
          (if i.val < m.val then vNat (i.val + 1) - vNat i.val else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : i.val + 1 < 2 ^ K := by have := i.isLt; omega
    have hi0 : i.val < 2 ^ K := by have := i.isLt; omega
    rw [hm i]
    simp only [vNat, hi1, hi0, ↓reduceDIte]
    split_ifs <;> ring
  have hsum :
      ∑ i : Fin (2 ^ K - 1),
          (if i.val < m.val then vNat (i.val + 1) - vNat i.val else 0) =
        ∑ i ∈ Finset.range (2 ^ K - 1),
          (if i < m.val then vNat (i + 1) - vNat i else 0) :=
    Fin.sum_univ_eq_sum_range (fun i ↦ if i < m.val then vNat (i + 1) - vNat i else 0) _
  have hm_le : m.val ≤ 2 ^ K - 1 := by have := m.isLt; omega
  have hfilt :
      ∑ i ∈ Finset.range (2 ^ K - 1),
          (if i < m.val then vNat (i + 1) - vNat i else 0) =
        ∑ i ∈ Finset.range m.val, (vNat (i + 1) - vNat i) := by
    rw [← Finset.sum_filter]
    have hset : Finset.filter (fun i ↦ i < m.val) (Finset.range (2 ^ K - 1)) =
        Finset.range m.val := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hset]
  have htele :
      ∑ i ∈ Finset.range m.val, (vNat (i + 1) - vNat i) =
        v m - v ⟨0, h2K⟩ := by
    rw [Finset.sum_range_sub vNat m.val]
    simp [vNat, m.isLt, h2K]
  rw [hrew, hsum, hfilt, htele]
  ring

/-- `dyadicStepEval K v x` equals `v m` on each dyadic interval `dyadicU K m.val`. -/
lemma dyadicStepEval_eq_on_dyadicU (K : ℕ) (v : Fin (2 ^ K) → ℝ) (m : Fin (2 ^ K))
    {x : ℝ} (hx : x ∈ dyadicU K m.val) : dyadicStepEval K v x = v m := by
  refine dyadicStepEval_eq_of_cutoff K v x m fun i ↦ ?_
  rw [mem_dyadicU] at hx
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(K : ℤ)) := by positivity
  by_cases hi : i.val < m.val
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    have hle : ((i.val + 1 : ℕ) : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast hi
    have hmul : ((i.val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) ≤
        (m.val : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) := mul_le_mul_of_nonneg_right hle hpos.le
    exact heaviside_of_nonneg (by linarith [hx.1])
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
    have hle : (m.val : ℝ) + 1 ≤ ((i.val + 1 : ℕ) : ℝ) := by
      have : m.val + 1 ≤ i.val + 1 := by omega
      exact_mod_cast this
    have hmul : ((m.val : ℝ) + 1) * (2 : ℝ) ^ (-(K : ℤ)) ≤
        ((i.val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) :=
      mul_le_mul_of_nonneg_right hle hpos.le
    exact heaviside_of_neg (by linarith [hx.2])

/-- Any function constant on every `dyadicU K k.val` agrees with `dyadicStepEval K v` on `[0, 1)`.
-/
theorem dyadicStep_eq_sum (K : ℕ) (v : Fin (2 ^ K) → ℝ) (f : ℝ → ℝ)
    (hf : ∀ k : Fin (2 ^ K), ∀ x ∈ dyadicU K k.val, f x = v k)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    f x = dyadicStepEval K v x := by
  rcases (mem_Ico_iff_exists_dyadicU K).mp hx with ⟨m, hxm⟩
  rw [hf m x hxm, dyadicStepEval_eq_on_dyadicU K v m hxm]

/-- Sum-over-`Finset.Ico 1 (2 ^ K)` form of the dyadic step-function representation on `[0, 1)`. -/
theorem dyadicStep_eq_sum_Ico (K : ℕ) (v : Fin (2 ^ K) → ℝ) (f : ℝ → ℝ)
    (hf : ∀ k : Fin (2 ^ K), ∀ x ∈ dyadicU K k.val, f x = v k)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    f x = v ⟨0, Nat.pow_pos (by norm_num)⟩ +
      ∑ k ∈ Finset.Ico 1 (2 ^ K),
        ((if hk : k < 2 ^ K then v ⟨k, hk⟩ else 0) -
          (if hk' : k - 1 < 2 ^ K then v ⟨k - 1, hk'⟩ else 0)) *
          heaviside (x - (k : ℝ) * (2 : ℝ) ^ (-(K : ℤ))) := by
  rw [dyadicStep_eq_sum K v f hf hx, dyadicStepEval_def]
  congr 1
  have h2K : 0 < 2 ^ K := Nat.pow_pos (by norm_num)
  let term : ℕ → ℝ := fun i ↦
    ((if h1 : i + 1 < 2 ^ K then v ⟨i + 1, h1⟩ else 0) -
      (if h0 : i < 2 ^ K then v ⟨i, h0⟩ else 0)) *
      heaviside (x - ((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(K : ℤ)))
  have hrew :
      ∑ i : Fin (2 ^ K - 1),
          (v ⟨i.val + 1, by have := i.isLt; omega⟩ -
            v ⟨i.val, by have := i.isLt; omega⟩) *
            heaviside (x - ((i.val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(K : ℤ))) =
        ∑ i : Fin (2 ^ K - 1), term i.val := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : i.val + 1 < 2 ^ K := by have := i.isLt; omega
    have hi0 : i.val < 2 ^ K := by have := i.isLt; omega
    simp [term, hi1, hi0]
  rw [hrew, Fin.sum_univ_eq_sum_range term, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [term, Nat.add_sub_cancel, add_comm 1 i]

/-- For every `x : ℝ` (not only on `[0, 1)`), `dyadicStepEval K v x` lies in `Set.range v`. -/
lemma dyadicStepEval_mem_range (K : ℕ) (v : Fin (2 ^ K) → ℝ) (x : ℝ) :
    dyadicStepEval K v x ∈ Set.range v := by
  by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
  · rcases (mem_Ico_iff_exists_dyadicU K).mp hx with ⟨m, hxm⟩
    exact ⟨m, (dyadicStepEval_eq_on_dyadicU K v m hxm).symm⟩
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(K : ℤ)) := by positivity
    have h2K : 0 < 2 ^ K := Nat.pow_pos (by norm_num)
    rw [mem_Ico, not_and_or, not_le, not_lt] at hx
    rcases hx with hlt0 | hge1
    · refine ⟨⟨0, h2K⟩, (dyadicStepEval_eq_of_cutoff K v x ⟨0, h2K⟩ fun i ↦ ?_).symm⟩
      simp only [Nat.not_lt_zero, ↓reduceIte]
      have hhi : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) := by positivity
      exact heaviside_of_neg (by linarith)
    · refine ⟨⟨2 ^ K - 1, by omega⟩,
        (dyadicStepEval_eq_of_cutoff K v x ⟨2 ^ K - 1, by omega⟩ fun i ↦ ?_).symm⟩
      simp only [i.isLt, ↓reduceIte]
      have hi1 : ((i.val + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ K := by
        have : i.val + 1 ≤ 2 ^ K := by omega
        exact_mod_cast this
      have hle : ((i.val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) ≤ 1 := by
        calc ((i.val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(K : ℤ))
            ≤ (2 : ℝ) ^ K * (2 : ℝ) ^ (-(K : ℤ)) :=
              mul_le_mul_of_nonneg_right hi1 hpos.le
          _ = (2 : ℝ) ^ (K : ℤ) * (2 : ℝ) ^ (-(K : ℤ)) := by rw [zpow_natCast]
          _ = 1 := by rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
      exact heaviside_of_nonneg (by linarith)

lemma abs_dyadicStepEval_le (K : ℕ) (v : Fin (2 ^ K) → ℝ) {B : ℝ} (hv : ∀ k, |v k| ≤ B)
    (x : ℝ) : |dyadicStepEval K v x| ≤ B := by
  rcases dyadicStepEval_mem_range K v x with ⟨k, hk⟩
  rw [← hk]
  exact hv k

/-- Single-output shallow Heaviside network of hidden width `2^K - 1` realizing a dyadic step
function with values `v`. -/
noncomputable def dyadicStepShallowNet (K : ℕ) (v : Fin (2 ^ K) → ℝ) :
    ShallowHeavisideNet 1 (2 ^ K - 1) 1 where
  hidden :=
    { weight := Matrix.of fun _ _ ↦ 1
      bias := fun i ↦ -(((i.val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(K : ℤ))) }
  out :=
    { weight := Matrix.of fun _ i ↦
        v ⟨i.val + 1, by have := i.isLt; have := Nat.one_le_two_pow (n := K); omega⟩ -
          v ⟨i.val, by have := i.isLt; omega⟩
      bias := fun _ ↦ v ⟨0, Nat.pow_pos (by norm_num)⟩ }

@[simp]
lemma eval_dyadicStepShallowNet (K : ℕ) (v : Fin (2 ^ K) → ℝ) (x : ℝ) :
    (dyadicStepShallowNet K v).eval ![x] 0 = dyadicStepEval K v x := by
  rw [ShallowHeavisideNet.eval_def, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  rw [dyadicStepEval_def, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [dyadicStepShallowNet, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, sub_eq_add_neg]

lemma eval_dyadicStepShallowNet_on_dyadicU (K : ℕ) (v : Fin (2 ^ K) → ℝ) (m : Fin (2 ^ K))
    {x : ℝ} (hx : x ∈ dyadicU K m.val) :
    (dyadicStepShallowNet K v).eval ![x] 0 = v m := by
  rw [eval_dyadicStepShallowNet]
  exact dyadicStepEval_eq_on_dyadicU K v m hx

theorem eval_dyadicStepShallowNet_of_eq_on_dyadicU (K : ℕ) (v : Fin (2 ^ K) → ℝ) (f : ℝ → ℝ)
    (hf : ∀ k : Fin (2 ^ K), ∀ x ∈ dyadicU K k.val, f x = v k)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (dyadicStepShallowNet K v).eval ![x] 0 = f x := by
  rw [eval_dyadicStepShallowNet]
  exact (dyadicStep_eq_sum K v f hf hx).symm

lemma abs_eval_dyadicStepShallowNet_le (K : ℕ) (v : Fin (2 ^ K) → ℝ) {B : ℝ}
    (hv : ∀ k, |v k| ≤ B) (x : ℝ) :
    |(dyadicStepShallowNet K v).eval ![x] 0| ≤ B := by
  rw [eval_dyadicStepShallowNet]
  exact abs_dyadicStepEval_le K v hv x

/-- Cumulative hidden-neuron offset of the `j`-th sub-network inside a stacked shallow network. -/
def stackOffset {dOut : ℕ} (w : Fin dOut → ℕ) (j : Fin dOut) : ℕ :=
  ∑ k ∈ Finset.Iio j, w k

private lemma stackOffset_add_le_of_lt {dOut : ℕ} (w : Fin dOut → ℕ) {j₁ j₂ : Fin dOut}
    (hlt : j₁ < j₂) : stackOffset w j₁ + w j₁ ≤ stackOffset w j₂ := by
  rw [stackOffset, stackOffset, add_comm,
    ← Finset.sum_insert (by simp : j₁ ∉ Finset.Iio j₁)]
  refine Finset.sum_le_sum_of_subset fun k hk ↦ ?_
  rw [Finset.mem_insert, Finset.mem_Iio] at hk
  rw [Finset.mem_Iio]
  rcases hk with rfl | hk <;> [exact hlt; exact hk.trans hlt]

private lemma stackOffset_add_le_sum {dOut : ℕ} (w : Fin dOut → ℕ) (j : Fin dOut) :
    stackOffset w j + w j ≤ ∑ k : Fin dOut, w k := by
  rw [stackOffset, add_comm, ← Finset.sum_insert (by simp : j ∉ Finset.Iio j)]
  exact Finset.sum_le_sum_of_subset fun _ _ ↦ Finset.mem_univ _

private noncomputable def stackOwner {dOut : ℕ} (w : Fin dOut → ℕ) (u : ℕ) :
    Option ((j : Fin dOut) × Fin (w j)) := by
  classical
  exact if h : ∃ j : Fin dOut, stackOffset w j ≤ u ∧ u < stackOffset w j + w j then
    let j := Classical.choose h
    have hj : stackOffset w j ≤ u ∧ u < stackOffset w j + w j := Classical.choose_spec h
    some ⟨j, ⟨u - stackOffset w j, by omega⟩⟩
  else none

private lemma stackOwner_unique {dOut : ℕ} (w : Fin dOut → ℕ) {u : ℕ} {j₁ j₂ : Fin dOut}
    (h₁ : stackOffset w j₁ ≤ u ∧ u < stackOffset w j₁ + w j₁)
    (h₂ : stackOffset w j₂ ≤ u ∧ u < stackOffset w j₂ + w j₂) : j₁ = j₂ := by
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have := stackOffset_add_le_of_lt w hlt; omega
  · rfl
  · have := stackOffset_add_le_of_lt w hgt; omega

private lemma sigma_fin_ext {d : ℕ} {w : Fin d → ℕ} {j₁ j₂ : Fin d}
    {r₁ : Fin (w j₁)} {r₂ : Fin (w j₂)} (hj : j₁ = j₂) (hr : r₁.val = r₂.val) :
    (⟨j₁, r₁⟩ : (j : Fin d) × Fin (w j)) = ⟨j₂, r₂⟩ := by
  subst hj
  exact congrArg (Sigma.mk j₁) (Fin.ext hr)

private lemma stackOwner_add {dOut : ℕ} (w : Fin dOut → ℕ) (j : Fin dOut) (r : Fin (w j)) :
    stackOwner w (stackOffset w j + r.val) = some ⟨j, r⟩ := by
  classical
  have hex : ∃ j' : Fin dOut,
      stackOffset w j' ≤ stackOffset w j + r.val ∧
        stackOffset w j + r.val < stackOffset w j' + w j' :=
    ⟨j, Nat.le_add_right _ _, by have := r.isLt; omega⟩
  simp only [stackOwner, hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = j :=
    stackOwner_unique w hspec ⟨Nat.le_add_right _ _, by have := r.isLt; omega⟩
  exact congrArg some
    (sigma_fin_ext heq (by dsimp only; rw [heq]; exact Nat.add_sub_cancel_left _ _))

/-- Stack `dOut` scalar-output shallow Heaviside networks in parallel into a single `dOut`-output
shallow Heaviside network of fixed hidden width `width` (zero-padding any unused neurons when
`∑ j, w j ≤ width`). -/
noncomputable def stackShallowNets {dIn dOut : ℕ} (w : Fin dOut → ℕ)
    (nets : (j : Fin dOut) → ShallowHeavisideNet dIn (w j) 1) (width : ℕ) :
    ShallowHeavisideNet dIn width dOut where
  hidden :=
    { weight := Matrix.of fun u c ↦ match stackOwner w u.val with
        | some ⟨j, r⟩ => (nets j).hidden.weight r c
        | none => 0
      bias := fun u ↦ match stackOwner w u.val with
        | some ⟨j, r⟩ => (nets j).hidden.bias r
        | none => 0 }
  out :=
    { weight := Matrix.of fun j u ↦
        if h : stackOffset w j ≤ u.val ∧ u.val < stackOffset w j + w j then
          (nets j).out.weight 0 ⟨u.val - stackOffset w j, by omega⟩
        else 0
      bias := fun j ↦ (nets j).out.bias 0 }

/-- Each coordinate output `j` of `stackShallowNets` equals `(nets j).eval x 0` whenever
`∑ j, w j ≤ width`. -/
theorem eval_stackShallowNets {dIn dOut : ℕ} (w : Fin dOut → ℕ)
    (nets : (j : Fin dOut) → ShallowHeavisideNet dIn (w j) 1) {width : ℕ}
    (hw : ∑ j : Fin dOut, w j ≤ width) (x : Fin dIn → ℝ) (j : Fin dOut) :
    (stackShallowNets w nets width).eval x j = (nets j).eval x 0 := by
  classical
  rw [ShallowHeavisideNet.eval_def, ShallowHeavisideNet.eval_def,
    AffineLayer.eval_apply, AffineLayer.eval_apply, Matrix.mulVec, Matrix.mulVec,
    dotProduct, dotProduct]
  change (∑ u : Fin width, _) + (nets j).out.bias 0 =
    (∑ r : Fin (w j), _) + (nets j).out.bias 0
  congr 1
  let S : Finset (Fin width) :=
    Finset.univ.filter fun u : Fin width ↦ stackOffset w j ≤ u.val ∧ u.val < stackOffset w j + w j
  have hzero :
      ∑ u ∈ Finset.univ \ S,
        (stackShallowNets w nets width).out.weight j u *
          multidimAct heaviside ((stackShallowNets w nets width).hidden.eval x) u = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hnot : ¬ (stackOffset w j ≤ u.val ∧ u.val < stackOffset w j + w j) := by
      simpa [S] using (Finset.mem_sdiff.mp hu).2
    simp [stackShallowNets, hnot]
  rw [← Finset.sum_sdiff (Finset.subset_univ S), hzero, zero_add]
  by_cases hwj : w j = 0
  · have hS : S = ∅ := by
      ext u
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro _; omega
    have hu : (Finset.univ : Finset (Fin (w j))) = ∅ := by
      rw [Finset.univ_eq_empty_iff]; exact Fin.isEmpty_iff.mpr hwj
    simp [hS, hu]
  · have hwj_pos : 0 < w j := Nat.pos_of_ne_zero hwj
    refine (Finset.sum_nbij'
      (fun r : Fin (w j) ↦ ⟨stackOffset w j + r.val, by
        have := stackOffset_add_le_sum w j
        have := r.isLt
        omega⟩)
      (fun u : Fin width ↦
        if h : stackOffset w j ≤ u.val ∧ u.val < stackOffset w j + w j then
          ⟨u.val - stackOffset w j, by omega⟩
        else ⟨0, hwj_pos⟩) ?_ ?_ ?_ ?_ ?_).symm
    · intro r _
      simp [S, r.isLt]
    · intro u _
      exact Finset.mem_coe.mpr (Finset.mem_univ _)
    · intro r _
      have hmem : stackOffset w j ≤ stackOffset w j + r.val ∧
          stackOffset w j + r.val < stackOffset w j + w j :=
        ⟨Nat.le_add_right _ _, by have := r.isLt; omega⟩
      simp [hmem]
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hu
      simp only [hu, and_self, ↓reduceDIte]
      ext
      dsimp only
      omega
    · intro r _
      have hmem : stackOffset w j ≤ stackOffset w j + r.val ∧
          stackOffset w j + r.val < stackOffset w j + w j :=
        ⟨Nat.le_add_right _ _, by have := r.isLt; omega⟩
      have howner := stackOwner_add w j r
      have hhidden :
          (stackShallowNets w nets width).hidden.eval x
              ⟨stackOffset w j + r.val, by
                have := stackOffset_add_le_sum w j; have := r.isLt; omega⟩ =
            (nets j).hidden.eval x r := by
        simp [stackShallowNets, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, howner]
      have hweight :
          (stackShallowNets w nets width).out.weight j
              ⟨stackOffset w j + r.val, by
                have := stackOffset_add_le_sum w j; have := r.isLt; omega⟩ =
            (nets j).out.weight 0 r := by
        simp only [stackShallowNets, Matrix.of_apply, hmem, and_self, ↓reduceDIte]
        congr 1
        exact Fin.ext (Nat.add_sub_cancel_left _ _)
      simp only [multidimAct_apply, hhidden, hweight]

/-! ### 2. Input Network `jointInputNet` and Output Network `jointOutputNet` -/

/-- Truncation level `L₁ = ⌊log_2 (N + 1)⌋ - 1` used by the shared input network. -/
def jointTruncLevel (N : ℕ) : ℕ :=
  Nat.log 2 (N + 1) - 1

lemma jointTruncLevel_def (N : ℕ) : jointTruncLevel N = Nat.log 2 (N + 1) - 1 := by
  rw [jointTruncLevel]

lemma one_le_of_two_pow_targetLevel_succ_sub_one_le {M N : ℕ}
    (hN : 2 ^ (targetLevel M + 1) - 1 ≤ N) : 1 ≤ N := by
  have hpos : 2 ≤ 2 ^ (targetLevel M + 1) := by
    rw [pow_succ']
    have := Nat.one_le_two_pow (n := targetLevel M)
    omega
  omega

lemma targetLevel_le_jointTruncLevel {M N : ℕ}
    (hN : 2 ^ (targetLevel M + 1) - 1 ≤ N) : targetLevel M ≤ jointTruncLevel N := by
  have h1 : 1 ≤ 2 ^ (targetLevel M + 1) := Nat.one_le_two_pow
  have hle : 2 ^ (targetLevel M + 1) ≤ N + 1 := by omega
  have hlog : targetLevel M + 1 ≤ Nat.log 2 (N + 1) :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hle
  rw [jointTruncLevel_def]
  omega

lemma two_pow_jointTruncLevel_succ_sub_one_le {N : ℕ} (hN : 1 ≤ N) :
    2 ^ (jointTruncLevel N + 1) - 1 ≤ N := by
  have hlog1 : 1 ≤ Nat.log 2 (N + 1) :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
  have hsucc : jointTruncLevel N + 1 = Nat.log 2 (N + 1) := by
    rw [jointTruncLevel_def]; omega
  have hpow : 2 ^ (jointTruncLevel N + 1) ≤ N + 1 := by
    rw [hsucc]
    exact Nat.pow_log_le_self 2 (by omega)
  omega

lemma two_zpow_neg_jointTruncLevel_succ_le {N : ℕ} (hN : 1 ≤ N) :
    (2 : ℝ) ^ (-((jointTruncLevel N + 1 : ℕ) : ℤ)) ≤ 2 / (N : ℝ) := by
  have hlog1 : 1 ≤ Nat.log 2 (N + 1) :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
  have hsucc : jointTruncLevel N + 1 = Nat.log 2 (N + 1) := by
    rw [jointTruncLevel_def]; omega
  have hlt : N + 1 < 2 ^ (jointTruncLevel N + 1 + 1) := by
    rw [hsucc]
    exact Nat.lt_pow_succ_log_self (by norm_num) (N + 1)
  have hlt2 : N < 2 * 2 ^ (jointTruncLevel N + 1) := by
    rw [pow_succ'] at hlt
    omega
  have hltR : (N : ℝ) < 2 * (2 : ℝ) ^ (jointTruncLevel N + 1) := by exact_mod_cast hlt2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (jointTruncLevel N + 1) := by positivity
  rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_le_div_iff₀ hpow_pos hNpos]
  linarith

private lemma abs_waveletPartial_sub_le {L K : ℕ} (hLK : L ≤ K) (b : SignSeq) (x : ℝ) :
    |waveletPartial K b x - waveletPartial L b x| ≤ (2 : ℝ) ^ (-(L : ℤ)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hLK
  clear hLK
  have hgeom : ∑ m ∈ Finset.range r, (2 : ℝ) ^ (-(((L + m : ℕ) : ℤ) + 1)) =
      (2 : ℝ) ^ (-(L : ℤ)) - (2 : ℝ) ^ (-((L + r : ℕ) : ℤ)) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      have h2 : (2 : ℝ) ^ (-((L + r : ℕ) : ℤ)) =
          2 * (2 : ℝ) ^ (-((L + (r + 1) : ℕ) : ℤ)) := by
        rw [show -((L + r : ℕ) : ℤ) = 1 + -((L + (r + 1) : ℕ) : ℤ) by push_cast; omega,
          zpow_add₀ (by norm_num), zpow_one]
      have h2' : (2 : ℝ) ^ (-(((L + r : ℕ) : ℤ) + 1)) =
          (2 : ℝ) ^ (-((L + (r + 1) : ℕ) : ℤ)) := by
        congr 1
      linarith
  have hdiff : waveletPartial (L + r) b x - waveletPartial L b x =
      ∑ m ∈ Finset.range r, waveletLevel (L + m) b x := by
    clear hgeom
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← add_assoc, waveletPartial_succ, Finset.sum_range_succ, ← ih]
      ring
  have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-((L + r : ℕ) : ℤ)) := by positivity
  calc |waveletPartial (L + r) b x - waveletPartial L b x|
      = |∑ m ∈ Finset.range r, waveletLevel (L + m) b x| := by rw [hdiff]
    _ ≤ ∑ m ∈ Finset.range r, |waveletLevel (L + m) b x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range r, (2 : ℝ) ^ (-(((L + m : ℕ) : ℤ) + 1)) :=
        Finset.sum_le_sum fun m _ ↦ abs_waveletLevel_le (L + m) b x
    _ = (2 : ℝ) ^ (-(L : ℤ)) - (2 : ℝ) ^ (-((L + r : ℕ) : ℤ)) := hgeom
    _ ≤ (2 : ℝ) ^ (-(L : ℤ)) := by linarith

/-- Dyadic step values of the scaled wavelet tail `2^L (g_{L₁} - g_{L-1})` on `dyadicU (L₁ + 1)`.
-/
noncomputable def jointTailVals (M N : ℕ) (b : SignSeq)
    (k : Fin (2 ^ (jointTruncLevel N + 1))) : ℝ :=
  (2 : ℝ) ^ (targetLevel M) *
    (waveletPartial (jointTruncLevel N + 1) b (dyadicPoint (jointTruncLevel N + 1) k) -
      waveletPartial (targetLevel M) b (dyadicPoint (jointTruncLevel N + 1) k))

lemma abs_jointTailVals_le_one {M N : ℕ} (hN : 2 ^ (targetLevel M + 1) - 1 ≤ N)
    (b : SignSeq) (k : Fin (2 ^ (jointTruncLevel N + 1))) :
    |jointTailVals M N b k| ≤ 1 := by
  have hL : targetLevel M ≤ jointTruncLevel N + 1 :=
    (targetLevel_le_jointTruncLevel hN).trans (Nat.le_succ _)
  rw [jointTailVals, abs_mul, abs_of_pos (by positivity)]
  have hpow : (2 : ℝ) ^ (targetLevel M) * (2 : ℝ) ^ (-(targetLevel M : ℤ)) = 1 := by
    rw [← zpow_natCast (2 : ℝ) (targetLevel M), ← zpow_add₀ (by norm_num), add_neg_cancel,
      zpow_zero]
  calc (2 : ℝ) ^ (targetLevel M) *
        |waveletPartial (jointTruncLevel N + 1) b (dyadicPoint (jointTruncLevel N + 1) k) -
          waveletPartial (targetLevel M) b (dyadicPoint (jointTruncLevel N + 1) k)|
      ≤ (2 : ℝ) ^ (targetLevel M) * (2 : ℝ) ^ (-(targetLevel M : ℤ)) :=
        mul_le_mul_of_nonneg_left (abs_waveletPartial_sub_le hL b _) (by positivity)
    _ = 1 := hpow

/-- Hidden-neuron width allocated to each of the `M + 1` outputs of `jointInputNet`. -/
def jointInputWidths (M N : ℕ) : Fin (M + 1) → ℕ
  | ⟨0, _⟩ => 2 ^ (jointTruncLevel N + 1) - 1
  | ⟨_ + 1, _⟩ => 2 ^ targetLevel M - 1

lemma sum_jointInputWidths_le {M N : ℕ} (hN : 2 ^ (targetLevel M + 1) - 1 ≤ N) :
    ∑ k : Fin (M + 1), jointInputWidths M N k ≤ N + 2 * M ^ 2 := by
  rw [Fin.sum_univ_succ]
  have h0 : jointInputWidths M N 0 = 2 ^ (jointTruncLevel N + 1) - 1 := rfl
  have h1 : ∀ i : Fin M, jointInputWidths M N i.succ = 2 ^ targetLevel M - 1 := fun _ ↦ rfl
  simp_rw [h0, h1, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hN1 : 1 ≤ N := one_le_of_two_pow_targetLevel_succ_sub_one_le hN
  have hleft : 2 ^ (jointTruncLevel N + 1) - 1 ≤ N :=
    two_pow_jointTruncLevel_succ_sub_one_le hN1
  have hright : M * (2 ^ targetLevel M - 1) ≤ 2 * M ^ 2 := by
    by_cases hM : M = 0
    · subst hM; simp
    · have hlt : 2 ^ targetLevel M < 2 * M :=
        two_pow_targetLevel_lt_two_mul (Nat.pos_of_ne_zero hM)
      have hle : 2 ^ targetLevel M - 1 ≤ 2 * M := by omega
      calc M * (2 ^ targetLevel M - 1) ≤ M * (2 * M) := Nat.mul_le_mul_left M hle
        _ = 2 * M ^ 2 := by ring
  omega

private noncomputable def jointInputComponent (M : ℕ)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (N : ℕ) (b : SignSeq) :
    (k : Fin (M + 1)) → ShallowHeavisideNet 1 (jointInputWidths M N k) 1
  | ⟨0, _⟩ => dyadicStepShallowNet (jointTruncLevel N + 1) (jointTailVals M N b)
  | ⟨i + 1, hi⟩ =>
      dyadicStepShallowNet (targetLevel M) fun m ↦
        W (permDyadic (targetLevel M) b m)
          (Fin.castLE (le_two_pow_targetLevel M) ⟨i, Nat.succ_lt_succ_iff.mp hi⟩)

/-- Shared shallow input Heaviside network `Φ^{(I)}` of hidden width `N + 2 M^2` and `M + 1`
outputs realizing the rescaled wavelet tail `2^L (g_{L₁} - g_{L-1})` in coordinate `0` and the
`M` Walsh factors `ω_i^{(L)} ∘ g_{L-1}` in coordinates `1, ..., M`. -/
noncomputable def jointInputNet (M : ℕ)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (N : ℕ) (b : SignSeq) : ShallowHeavisideNet 1 (N + 2 * M ^ 2) (M + 1) :=
  stackShallowNets (jointInputWidths M N) (jointInputComponent M W N b) (N + 2 * M ^ 2)

theorem eval_jointInputNet_zero {M N : ℕ} (hN : 2 ^ (targetLevel M + 1) - 1 ≤ N)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ) (b : SignSeq)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (jointInputNet M W N b).eval ![x] 0 =
      (2 : ℝ) ^ (targetLevel M) *
        (waveletPartial (jointTruncLevel N + 1) b x - waveletPartial (targetLevel M) b x) := by
  rw [jointInputNet, eval_stackShallowNets _ _ (sum_jointInputWidths_le hN)]
  change (dyadicStepShallowNet (jointTruncLevel N + 1) (jointTailVals M N b)).eval ![x] 0 = _
  refine eval_dyadicStepShallowNet_of_eq_on_dyadicU (jointTruncLevel N + 1)
    (jointTailVals M N b)
    (fun y ↦ (2 : ℝ) ^ (targetLevel M) *
      (waveletPartial (jointTruncLevel N + 1) b y - waveletPartial (targetLevel M) b y))
    (fun k y hy ↦ ?_) hx
  have hk := dyadicPoint_mem_dyadicU (jointTruncLevel N + 1) k
  have hL : targetLevel M ≤ jointTruncLevel N + 1 :=
    (targetLevel_le_jointTruncLevel hN).trans (Nat.le_succ _)
  rw [jointTailVals,
    waveletPartial_const_on_dyadicU le_rfl b k.isLt hy hk,
    waveletPartial_const_on_dyadicU hL b k.isLt hy hk]

lemma abs_eval_jointInputNet_zero_le_one {M N : ℕ} (hN : 2 ^ (targetLevel M + 1) - 1 ≤ N)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ) (b : SignSeq) (x : ℝ) :
    |(jointInputNet M W N b).eval ![x] 0| ≤ 1 := by
  rw [jointInputNet, eval_stackShallowNets _ _ (sum_jointInputWidths_le hN)]
  exact abs_eval_dyadicStepShallowNet_le _ _ (abs_jointTailVals_le_one hN b) x

theorem eval_jointInputNet_succ {M N : ℕ} (hN : 2 ^ (targetLevel M + 1) - 1 ≤ N)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ) (b : SignSeq)
    (i : Fin M) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (jointInputNet M W N b).eval ![x] i.succ =
      walshStretched (targetLevel M) W (Fin.castLE (le_two_pow_targetLevel M) i)
        (waveletPartial (targetLevel M) b x) := by
  rw [jointInputNet, eval_stackShallowNets _ _ (sum_jointInputWidths_le hN)]
  let idx := Fin.castLE (le_two_pow_targetLevel M) i
  change (dyadicStepShallowNet (targetLevel M)
    (fun m ↦ W (permDyadic (targetLevel M) b m) idx)).eval ![x] 0 = _
  refine eval_dyadicStepShallowNet_of_eq_on_dyadicU (targetLevel M) _
    (fun y ↦ walshStretched (targetLevel M) W idx (waveletPartial (targetLevel M) b y))
    (fun m y hy ↦ walshStretched_waveletPartial_on_dyadicU (targetLevel M) W b idx m hy) hx

lemma abs_eval_jointInputNet_succ_le_one {M N : ℕ} (hN : 2 ^ (targetLevel M + 1) - 1 ≤ N)
    {W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ} (hW : W.IsHadamard)
    (b : SignSeq) (i : Fin M) (x : ℝ) :
    |(jointInputNet M W N b).eval ![x] i.succ| ≤ 1 := by
  rw [jointInputNet, eval_stackShallowNets _ _ (sum_jointInputWidths_le hN)]
  change |(dyadicStepShallowNet (targetLevel M)
    (fun m ↦ W (permDyadic (targetLevel M) b m)
      (Fin.castLE (le_two_pow_targetLevel M) i))).eval ![x] 0| ≤ 1
  refine abs_eval_dyadicStepShallowNet_le _ _ (fun m ↦ ?_) x
  have hsq : (W (permDyadic (targetLevel M) b m)
      (Fin.castLE (le_two_pow_targetLevel M) i)) ^ 2 = 1 :=
    hadamard_entry_sq hW _ _
  have habs : |W (permDyadic (targetLevel M) b m)
      (Fin.castLE (le_two_pow_targetLevel M) i)| = 1 := by
    nlinarith [sq_abs (W (permDyadic (targetLevel M) b m)
      (Fin.castLE (le_two_pow_targetLevel M) i)), abs_nonneg (W (permDyadic (targetLevel M) b m)
      (Fin.castLE (le_two_pow_targetLevel M) i))]
  exact habs.le

private def zeroWidthSkipNet : ℕ → SkipHeavisideNet 0 0
  | 0 => SkipHeavisideNet.affine ⟨0, 0⟩
  | d + 1 => SkipHeavisideNet.cons (hWidth := 0) (sWidth := 0) ⟨0, 0⟩ (zeroWidthSkipNet d)

private lemma depth_zeroWidthSkipNet (d : ℕ) : (zeroWidthSkipNet d).depth = d := by
  induction d with
  | zero => simp [zeroWidthSkipNet]
  | succ d ih => simp [zeroWidthSkipNet, ih]

private lemma maxWidth_zeroWidthSkipNet (d : ℕ) : (zeroWidthSkipNet d).maxWidth = 0 := by
  induction d with
  | zero => simp [zeroWidthSkipNet]
  | succ d ih => simp [zeroWidthSkipNet, ih]

private noncomputable def parallelMulScaledAux (S : ℕ) :
    (M : ℕ) → { net : SkipHeavisideNet (2 * M) M // net.depth = 2 * S ^ 2 }
  | 0 => ⟨zeroWidthSkipNet (2 * S ^ 2), depth_zeroWidthSkipNet _⟩
  | 1 => ⟨mulScaledHeavisideNet S, depth_mulScaledHeavisideNet S⟩
  | k + 2 =>
      let prev := parallelMulScaledAux S (k + 1)
      ⟨SkipHeavisideNet.parallel₂ (dIn₁ := 2 * (k + 1)) (dOut₁ := k + 1) (dIn₂ := 2) (dOut₂ := 1)
          prev.1 (mulScaledHeavisideNet S)
          (prev.2.trans (depth_mulScaledHeavisideNet S).symm),
        (SkipHeavisideNet.depth_parallel₂ _ _ _).trans prev.2⟩

/-- `M` parallel copies of `mulScaledHeavisideNet S` mapping `ℝ^{2M}` to `ℝ^M`. -/
noncomputable def parallelMulScaled (S M : ℕ) : SkipHeavisideNet (2 * M) M :=
  (parallelMulScaledAux S M).1

lemma depth_parallelMulScaled (S M : ℕ) : (parallelMulScaled S M).depth = 2 * S ^ 2 :=
  (parallelMulScaledAux S M).2

lemma maxWidth_parallelMulScaled_le (S M : ℕ) : (parallelMulScaled S M).maxWidth ≤ 12 * M := by
  rw [parallelMulScaled]
  induction M with
  | zero =>
    rw [parallelMulScaledAux, maxWidth_zeroWidthSkipNet]
  | succ k ih =>
    cases k with
    | zero =>
      rw [parallelMulScaledAux]
      simpa using maxWidth_mulScaledHeavisideNet_le S
    | succ k' =>
      rw [parallelMulScaledAux]
      dsimp only
      have hpar := SkipHeavisideNet.maxWidth_parallel₂_le (parallelMulScaledAux S (k' + 1)).1
        (mulScaledHeavisideNet S)
        ((parallelMulScaledAux S (k' + 1)).2.trans (depth_mulScaledHeavisideNet S).symm)
      have hm := maxWidth_mulScaledHeavisideNet_le S
      omega

private lemma eval_parallelMulScaled (S M : ℕ) (v : Fin (2 * M) → ℝ) (i : Fin M) :
    (parallelMulScaled S M).eval v i =
      (mulScaledHeavisideNet S).eval
        ![v ⟨2 * i.val, by omega⟩, v ⟨2 * i.val + 1, by omega⟩] 0 := by
  rw [parallelMulScaled]
  induction M with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases k with
    | zero =>
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      rw [parallelMulScaledAux]
      dsimp only
      congr 1
      ext j
      fin_cases j <;> rfl
    | succ k' =>
      let vInit : Fin (2 * (k' + 1)) → ℝ := fun j ↦ v (Fin.castAdd 2 j)
      let vLast : Fin 2 → ℝ := fun j ↦ v (Fin.natAdd (2 * (k' + 1)) j)
      have happ : v = Fin.append vInit vLast := by
        ext j
        by_cases hj : j.val < 2 * (k' + 1)
        · have heq : j = Fin.castAdd 2 ⟨j.val, hj⟩ := Fin.ext rfl
          rw [heq, Fin.append_left]
        · have hj' : j.val - 2 * (k' + 1) < 2 := by omega
          have heq : j = Fin.natAdd (2 * (k' + 1)) ⟨j.val - 2 * (k' + 1), hj'⟩ := by
            ext; dsimp; omega
          rw [heq, Fin.append_right]
      have hpar : (parallelMulScaledAux S (k' + 2)).1.eval v =
          Fin.append ((parallelMulScaledAux S (k' + 1)).1.eval vInit)
            ((mulScaledHeavisideNet S).eval vLast) := by
        rw [parallelMulScaledAux, happ, SkipHeavisideNet.eval_parallel₂]
      rw [hpar]
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
      · have hlast : Fin.last (k' + 1) = Fin.natAdd (k' + 1) 0 := Fin.ext rfl
        rw [hlast, Fin.append_right]
        have hvLast :
            vLast = ![v ⟨2 * (k' + 1), by omega⟩, v ⟨2 * (k' + 1) + 1, by omega⟩] := by
          ext j
          fin_cases j <;> rfl
        rw [hvLast]
        rfl
      · have hcast : i₀.castSucc = Fin.castAdd 1 i₀ := Fin.ext rfl
        rw [hcast, Fin.append_left]
        exact ih vInit i₀

private noncomputable def jointFanOutLayer (M : ℕ) : AffineLayer (M + 1) (2 * M) where
  weight := Matrix.of fun k j ↦
    if k.val % 2 = 0 then
      if j = (0 : Fin (M + 1)) then 1 else 0
    else
      if j.val = k.val / 2 + 1 then 1 else 0
  bias := 0

private lemma eval_jointFanOutLayer_even (M : ℕ) (v : Fin (M + 1) → ℝ) (i : Fin M) :
    (jointFanOutLayer M).eval v ⟨2 * i.val, by omega⟩ = v 0 := by
  rw [AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  have heven : (2 * i.val) % 2 = 0 := by omega
  simp [jointFanOutLayer, heven]

private lemma eval_jointFanOutLayer_odd (M : ℕ) (v : Fin (M + 1) → ℝ) (i : Fin M) :
    (jointFanOutLayer M).eval v ⟨2 * i.val + 1, by omega⟩ = v i.succ := by
  rw [AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  have hodd : (2 * i.val + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * i.val + 1) / 2 + 1 = i.succ.val := by simp; omega
  simp only [jointFanOutLayer, Matrix.of_apply, Pi.zero_apply, add_zero, hodd, ↓reduceIte, hdiv]
  rw [Finset.sum_eq_single i.succ (fun j _ hj ↦ by
    have hne : j.val ≠ i.val + 1 := by
      have : j.val ≠ i.succ.val := Fin.val_ne_of_ne hj
      simpa using this
    simp [hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

private noncomputable def jointScaleLayer (M : ℕ) : AffineLayer M M where
  weight := Matrix.of fun i j ↦ if i = j then Real.sqrt 3 else 0
  bias := 0

private lemma eval_jointScaleLayer (M : ℕ) (u : Fin M → ℝ) (i : Fin M) :
    (jointScaleLayer M).eval u i = Real.sqrt 3 * u i := by
  rw [AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  simp only [jointScaleLayer, Matrix.of_apply, Pi.zero_apply, add_zero]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- Fixed-weight deep skip-connected output Heaviside network `Φ^{(O)}` of width `≤ 12 M` and
depth `2 S^2`, independent of `b`. -/
noncomputable def jointOutputNet (M S : ℕ) : SkipHeavisideNet (M + 1) M :=
  ((SkipHeavisideNet.affine (jointScaleLayer M)).comp (parallelMulScaled S M)).comp
    (SkipHeavisideNet.affine (jointFanOutLayer M))

lemma depth_jointOutputNet (M S : ℕ) : (jointOutputNet M S).depth = 2 * S ^ 2 := by
  simp only [jointOutputNet, SkipHeavisideNet.depth_comp, SkipHeavisideNet.depth_affine,
    depth_parallelMulScaled]
  ring

lemma depth_jointOutputNet_le (M S : ℕ) : (jointOutputNet M S).depth ≤ 2 * S ^ 2 + 2 := by
  rw [depth_jointOutputNet]
  omega

lemma maxWidth_jointOutputNet_le (M S : ℕ) : (jointOutputNet M S).maxWidth ≤ 12 * M := by
  simp only [jointOutputNet, SkipHeavisideNet.maxWidth_comp, SkipHeavisideNet.maxWidth_affine,
    zero_max, max_zero]
  exact maxWidth_parallelMulScaled_le S M

@[simp]
lemma eval_jointOutputNet (M S : ℕ) (v : Fin (M + 1) → ℝ) (i : Fin M) :
    (jointOutputNet M S).eval v i =
      Real.sqrt 3 * (mulScaledHeavisideNet S).eval ![v 0, v i.succ] 0 := by
  rw [jointOutputNet, SkipHeavisideNet.eval_comp, SkipHeavisideNet.eval_comp,
    SkipHeavisideNet.eval_affine, SkipHeavisideNet.eval_affine, eval_jointScaleLayer,
    eval_parallelMulScaled, eval_jointFanOutLayer_even, eval_jointFanOutLayer_odd]

/-! ### 3. Realization, `L^∞` Embedding, and Joint Approximation Rate (`thm:heaviside_joint`) -/

/-- Pointwise evaluation `(Φ^{(O)} ∘ Φ^{(I)})(x)` of the joint Heaviside architecture. -/
noncomputable def jointHeavisideEval (M : ℕ)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (N S : ℕ) (b : SignSeq) (x : ℝ) : Fin M → ℝ :=
  (jointOutputNet M S).eval ((jointInputNet M W N b).eval ![x])

lemma jointHeavisideEval_def (M : ℕ)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (N S : ℕ) (b : SignSeq) (x : ℝ) :
    jointHeavisideEval M W N S b x =
      (jointOutputNet M S).eval ((jointInputNet M W N b).eval ![x]) := by
  rw [jointHeavisideEval]

lemma measurable_shallowHeavisideNet_eval {dIn width dOut : ℕ}
    (net : ShallowHeavisideNet dIn width dOut) : Measurable net.eval := by
  have heq : net.eval = fun x ↦ net.out.eval (multidimAct heaviside (net.hidden.eval x)) := by
    funext x; exact net.eval_def x
  rw [heq]
  refine net.out.continuous_eval.measurable.comp ?_
  rw [measurable_pi_iff]
  intro i
  exact measurable_heaviside.comp ((continuous_apply i).measurable.comp
    net.hidden.continuous_eval.measurable)

private lemma bounded_affineLayer_eval {m n : ℕ} (L : AffineLayer m n) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin m → ℝ, ‖x‖ ≤ B → ‖L.eval x‖ ≤ C := by
  let C : ℝ := ∑ i : Fin n, ((∑ j : Fin m, |L.weight i j|) * max B 0 + |L.bias i|)
  have hC0 : 0 ≤ C :=
    Finset.sum_nonneg fun i _ ↦
      add_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (le_max_right _ _))
        (abs_nonneg _)
  refine ⟨C, hC0, fun x hx ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg hC0]
  intro i
  rw [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs]
  have hdot : |∑ j : Fin m, L.weight i j * x j| ≤ (∑ j : Fin m, |L.weight i j|) * max B 0 := by
    calc |∑ j : Fin m, L.weight i j * x j|
        ≤ ∑ j : Fin m, |L.weight i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin m, |L.weight i j| * |x j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : Fin m, |L.weight i j| * max B 0 := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hxj : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
          exact hxj.trans (hx.trans (le_max_left _ _))
      _ = (∑ j : Fin m, |L.weight i j|) * max B 0 := by rw [← Finset.sum_mul]
  have hsingle : |∑ j : Fin m, L.weight i j * x j| + |L.bias i| ≤ C :=
    (add_le_add hdot (le_refl |L.bias i|)).trans
      (Finset.single_le_sum
        (f := fun k : Fin n ↦ (∑ j : Fin m, |L.weight k j|) * max B 0 + |L.bias k|)
        (fun k _ ↦
          add_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (le_max_right _ _))
            (abs_nonneg _))
        (Finset.mem_univ i))
  exact (abs_add_le _ _).trans hsingle

lemma bounded_shallowHeavisideNet_eval {dIn width dOut : ℕ}
    (net : ShallowHeavisideNet dIn width dOut) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin dIn → ℝ, ‖net.eval x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := bounded_affineLayer_eval net.out 1
  refine ⟨C, hC0, fun x ↦ ?_⟩
  rw [net.eval_def]
  refine hC _ ?_
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [multidimAct_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [heaviside_nonneg (net.hidden.eval x i)], heaviside_le_one _⟩

lemma measurable_skipHeavisideNet_eval :
    {dIn dOut : ℕ} → (net : SkipHeavisideNet dIn dOut) → Measurable net.eval
  | _, _, SkipHeavisideNet.affine outLayer => by
    have heq : (SkipHeavisideNet.affine outLayer).eval = outLayer.eval := by
      funext x; simp
    rw [heq]
    exact outLayer.continuous_eval.measurable
  | _, _, SkipHeavisideNet.cons (hWidth := h) (sWidth := s) layer tail => by
    have heq : (SkipHeavisideNet.cons layer tail).eval =
        fun x ↦ tail.eval (mixedHeaviside h s (layer.eval x)) := by
      funext x; simp
    rw [heq]
    refine (measurable_skipHeavisideNet_eval tail).comp ?_
    rw [measurable_pi_iff]
    intro i
    simp only [mixedHeaviside_apply]
    split_ifs
    · exact measurable_heaviside.comp ((continuous_apply i).measurable.comp
        layer.continuous_eval.measurable)
    · exact (continuous_apply i).measurable.comp layer.continuous_eval.measurable

lemma bounded_skipHeavisideNet_eval :
    {dIn dOut : ℕ} → (net : SkipHeavisideNet dIn dOut) → (B : ℝ) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin dIn → ℝ, ‖x‖ ≤ B → ‖net.eval x‖ ≤ C
  | _, _, SkipHeavisideNet.affine outLayer, B => by
    obtain ⟨C, hC0, hC⟩ := bounded_affineLayer_eval outLayer B
    exact ⟨C, hC0, fun x hx ↦ by simpa using hC x hx⟩
  | _, _, SkipHeavisideNet.cons (hWidth := h) (sWidth := s) layer tail, B => by
    obtain ⟨B₁, hB₁0, hB₁⟩ := bounded_affineLayer_eval layer B
    obtain ⟨C, hC0, hC⟩ := bounded_skipHeavisideNet_eval tail (max B₁ 1)
    refine ⟨C, hC0, fun x hx ↦ ?_⟩
    rw [SkipHeavisideNet.eval_cons]
    refine hC _ ?_
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [mixedHeaviside_apply, Real.norm_eq_abs]
    split_ifs
    · rw [abs_le]
      exact ⟨by linarith [heaviside_nonneg (layer.eval x i), le_max_right B₁ 1],
        (heaviside_le_one _).trans (le_max_right _ _)⟩
    · have hi : |layer.eval x i| ≤ ‖layer.eval x‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (layer.eval x) i
      exact hi.trans ((hB₁ x hx).trans (le_max_left _ _))

lemma measurable_jointHeavisideEval (M : ℕ)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (N S : ℕ) (b : SignSeq) : Measurable (jointHeavisideEval M W N S b) := by
  have heq : jointHeavisideEval M W N S b =
      (jointOutputNet M S).eval ∘ (jointInputNet M W N b).eval ∘ fun x : ℝ ↦ ![x] := by
    funext x; exact jointHeavisideEval_def M W N S b x
  rw [heq]
  have hvec : Measurable (fun x : ℝ ↦ (![x] : Fin 1 → ℝ)) := by
    rw [measurable_pi_iff]
    intro i
    fin_cases i
    exact measurable_id
  exact (measurable_skipHeavisideNet_eval _).comp
    ((measurable_shallowHeavisideNet_eval _).comp hvec)

lemma memLp_jointHeavisideEval (M : ℕ)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (N S : ℕ) (b : SignSeq) :
    MemLp (jointHeavisideEval M W N S b) ⊤ unitMeasure := by
  obtain ⟨B, _, hB⟩ := bounded_shallowHeavisideNet_eval (jointInputNet M W N b)
  obtain ⟨C, _, hC⟩ := bounded_skipHeavisideNet_eval (jointOutputNet M S) B
  exact memLp_top_of_bound (measurable_jointHeavisideEval M W N S b).aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by rw [jointHeavisideEval_def]; exact hC _ (hB ![x]))

/-- `L^∞([0, 1]; ℝ^M)` element realized by the joint Heaviside network `(Φ^{(O)} ∘ Φ^{(I)})`. -/
noncomputable def jointHeavisideLp (M : ℕ)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (N S : ℕ) (b : SignSeq) : Lp (Fin M → ℝ) ⊤ unitMeasure :=
  (memLp_jointHeavisideEval M W N S b).toLp (jointHeavisideEval M W N S b)

lemma jointHeavisideLp_ae_eq (M : ℕ)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (N S : ℕ) (b : SignSeq) :
    (jointHeavisideLp M W N S b : ℝ → Fin M → ℝ) =ᵐ[unitMeasure]
      jointHeavisideEval M W N S b := by
  rw [jointHeavisideLp]
  exact MemLp.coeFn_toLp _

lemma orthTargetElem_ae_eq (M : ℕ)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (b : SignSeq) :
    (orthTargetElem M W hW b : ℝ → Fin M → ℝ) =ᵐ[unitMeasure]
      fun x j ↦ sawtoothWalsh (targetLevel M) W
        (Fin.castLE (le_two_pow_targetLevel M) j) (waveletSeries b x) := by
  have hae : ∀ j : Fin M,
      (((memLp_sawtoothWalsh_comp hW (Fin.castLE (le_two_pow_targetLevel M) j) b).toLp
        (fun x ↦ sawtoothWalsh (targetLevel M) W
          (Fin.castLE (le_two_pow_targetLevel M) j) (waveletSeries b x)) :
          Lp ℝ ⊤ unitMeasure) : ℝ → ℝ) =ᵐ[unitMeasure]
        fun x ↦ sawtoothWalsh (targetLevel M) W
          (Fin.castLE (le_two_pow_targetLevel M) j) (waveletSeries b x) :=
    fun _ ↦ MemLp.coeFn_toLp _
  have hvec : (orthTargetElem M W hW b : ℝ → Fin M → ℝ) =ᵐ[unitMeasure] fun x j ↦
      (((memLp_sawtoothWalsh_comp hW (Fin.castLE (le_two_pow_targetLevel M) j) b).toLp
        (fun x ↦ sawtoothWalsh (targetLevel M) W
          (Fin.castLE (le_two_pow_targetLevel M) j) (waveletSeries b x)) :
          Lp ℝ ⊤ unitMeasure) : ℝ → ℝ) x :=
    vecOfCoords_ae_eq _
  filter_upwards [hvec, ae_all_iff.mpr hae] with x hx1 hx2
  ext j
  rw [hx1]
  exact hx2 j

/-- Joint approximation by Heaviside networks (`thm:heaviside_joint`): `Φ^{(O)} ∘ Φ^{(I)}`
approximates `orthTargetElem M W hW b` in `L^∞([0, 1]; ℝ^M)` within
`64 * M * (N⁻¹ + S * 2^(-S))`. -/
theorem thm_heaviside_joint {M : ℕ} (hM : 0 < M)
    {W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ} (hW : W.IsHadamard)
    {N S : ℕ} (hN : 2 ^ (targetLevel M + 1) - 1 ≤ N) (hS : 0 < S) (b : SignSeq) :
    ‖jointHeavisideLp M W N S b - orthTargetElem M W hW b‖ ≤
      64 * (M : ℝ) * ((N : ℝ)⁻¹ + (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ))) := by
  set C : ℝ := 64 * (M : ℝ) * ((N : ℝ)⁻¹ + (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ)))
  have hC0 : 0 ≤ C := by positivity
  refine norm_lp_top_le_of_ae_bound _ hC0 ?_
  have hIco : ∀ᵐ x ∂unitMeasure, x ∈ Set.Ico (0 : ℝ) 1 := by
    rw [unitMeasure_eq_restrict_Ico]
    exact ae_restrict_mem measurableSet_Ico
  have hmul : ∀ᵐ x ∂unitMeasure, ∀ i : Fin M,
      sawtoothWalsh (targetLevel M) W (Fin.castLE (le_two_pow_targetLevel M) i)
        (waveletSeries b x) =
      (2 : ℝ) ^ (targetLevel M) * Real.sqrt 3 *
        (waveletSeries b x - waveletPartial (targetLevel M) b x) *
        walshStretched (targetLevel M) W (Fin.castLE (le_two_pow_targetLevel M) i)
          (waveletPartial (targetLevel M) b x) :=
    ae_all_iff.mpr fun i ↦
      sawtoothWalsh_comp_ae_eq (targetLevel M) W (Fin.castLE (le_two_pow_targetLevel M) i) b
  filter_upwards [Lp.coeFn_sub (jointHeavisideLp M W N S b) (orthTargetElem M W hW b),
    jointHeavisideLp_ae_eq M W N S b, orthTargetElem_ae_eq M W hW b, hIco, hmul] with
    x hsub hjoint horth hxIco hmulx
  rw [hsub, Pi.sub_apply, hjoint, horth, pi_norm_le_iff_of_nonneg hC0]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, jointHeavisideEval_def, eval_jointOutputNet]
  set u : ℝ := (jointInputNet M W N b).eval ![x] 0
  set w : ℝ := (jointInputNet M W N b).eval ![x] i.succ
  set uStar : ℝ :=
    (2 : ℝ) ^ (targetLevel M) * (waveletSeries b x - waveletPartial (targetLevel M) b x)
  have hu_eq : u = (2 : ℝ) ^ (targetLevel M) *
      (waveletPartial (jointTruncLevel N + 1) b x - waveletPartial (targetLevel M) b x) :=
    eval_jointInputNet_zero hN W b hxIco
  have hw_eq : w = walshStretched (targetLevel M) W
      (Fin.castLE (le_two_pow_targetLevel M) i) (waveletPartial (targetLevel M) b x) :=
    eval_jointInputNet_succ hN W b i hxIco
  have hu_bd : u ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (abs_eval_jointInputNet_zero_le_one hN W b x)
  have hw_bd : w ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (abs_eval_jointInputNet_succ_le_one hN hW b i x)
  have hprod := abs_mul_sub_mulScaledHeavisideNet_le hS hu_bd hw_bd
  have htrunc : |u - uStar| ≤ (2 : ℝ) ^ (targetLevel M) * (2 / (N : ℝ)) := by
    have hdiff : u - uStar = (2 : ℝ) ^ (targetLevel M) *
        (waveletPartial (jointTruncLevel N + 1) b x - waveletSeries b x) := by
      rw [hu_eq]
      dsimp [uStar]
      ring
    rw [hdiff, abs_mul, abs_of_pos (by positivity), abs_sub_comm]
    have hN1 : 1 ≤ N := one_le_of_two_pow_targetLevel_succ_sub_one_le hN
    exact mul_le_mul_of_nonneg_left
      ((abs_waveletSeries_sub_waveletPartial_le (jointTruncLevel N + 1) b x).trans
        (two_zpow_neg_jointTruncLevel_succ_le hN1))
      (by positivity)
  have hsqrt3 : Real.sqrt 3 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have htwoL : (2 : ℝ) ^ (targetLevel M) ≤ 2 * (M : ℝ) := by
    have hlt : (2 ^ targetLevel M : ℝ) < (2 * M : ℝ) := by
      exact_mod_cast two_pow_targetLevel_lt_two_mul hM
    simpa using hlt.le
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hw_abs : |w| ≤ 1 := abs_le.mpr hw_bd
  have hrew : Real.sqrt 3 * (mulScaledHeavisideNet S).eval ![u, w] 0 -
      sawtoothWalsh (targetLevel M) W (Fin.castLE (le_two_pow_targetLevel M) i)
        (waveletSeries b x) =
      Real.sqrt 3 * (((mulScaledHeavisideNet S).eval ![u, w] 0 - u * w) + (u - uStar) * w) := by
    rw [hmulx i, ← hw_eq]
    dsimp [uStar]
    ring
  rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
  have hinner : |((mulScaledHeavisideNet S).eval ![u, w] 0 - u * w) + (u - uStar) * w| ≤
      28 * (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) + (2 : ℝ) ^ (targetLevel M) * (2 / (N : ℝ)) := by
    calc |((mulScaledHeavisideNet S).eval ![u, w] 0 - u * w) + (u - uStar) * w|
        ≤ |(mulScaledHeavisideNet S).eval ![u, w] 0 - u * w| + |(u - uStar) * w| :=
          abs_add_le _ _
      _ = |u * w - (mulScaledHeavisideNet S).eval ![u, w] 0| + |u - uStar| * |w| := by
          rw [abs_sub_comm, abs_mul]
      _ ≤ 28 * (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) + (2 : ℝ) ^ (targetLevel M) * (2 / (N : ℝ)) * 1 :=
          add_le_add hprod (mul_le_mul htrunc hw_abs (abs_nonneg _) (by positivity))
      _ = 28 * (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) + (2 : ℝ) ^ (targetLevel M) * (2 / (N : ℝ)) := by
          ring
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have hSnonneg : (0 : ℝ) ≤ (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) := by positivity
  calc Real.sqrt 3 * |((mulScaledHeavisideNet S).eval ![u, w] 0 - u * w) + (u - uStar) * w|
      ≤ 2 * (28 * (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) +
          (2 : ℝ) ^ (targetLevel M) * (2 / (N : ℝ))) :=
        mul_le_mul hsqrt3 hinner (abs_nonneg _) (by positivity)
    _ ≤ 2 * (28 * (M : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) + (2 * (M : ℝ)) * (2 / (N : ℝ))) := by
        have h1 : 28 * (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) ≤
            28 * (M : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) := by nlinarith
        have h2 : (2 : ℝ) ^ (targetLevel M) * (2 / (N : ℝ)) ≤
            (2 * (M : ℝ)) * (2 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right htwoL (by positivity)
        linarith
    _ = 56 * (M : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) + 8 * (M : ℝ) * (N : ℝ)⁻¹ := by ring
    _ ≤ 64 * (M : ℝ) * ((N : ℝ)⁻¹ + (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ))) := by nlinarith

/-! ### 4. Finite-Bit Parameterization and Cardinality Bound (`≤ 2^N`) -/

/-- Level-order index `(2^l - 1) + m` of the `(l, m)` Rademacher coordinate. -/
def bitIndex (l : ℕ) (m : Fin (2 ^ l)) : ℕ :=
  2 ^ l - 1 + m.val

lemma bitIndex_lt_two_pow_succ (l : ℕ) (m : Fin (2 ^ l)) :
    bitIndex l m < 2 ^ (l + 1) - 1 := by
  have h1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hm := m.isLt
  rw [bitIndex, pow_succ']
  omega

lemma bitIndex_lt_of_le_jointTruncLevel {N l : ℕ} (hN : 1 ≤ N) (hl : l ≤ jointTruncLevel N)
    (m : Fin (2 ^ l)) : bitIndex l m < N := by
  have h1 := bitIndex_lt_two_pow_succ l m
  have h2 : 2 ^ (l + 1) ≤ 2 ^ (jointTruncLevel N + 1) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hl)
  have h3 := two_pow_jointTruncLevel_succ_sub_one_le hN
  omega

/-- Embed an `N`-bit vector `p : Fin N → Bool` into a `SignSeq` (padding higher levels with
`false`). -/
def seqOfBits (N : ℕ) (p : Fin N → Bool) : SignSeq :=
  fun l m ↦ if h : bitIndex l m < N then p ⟨bitIndex l m, h⟩ else false

/-- Extract the first `N` Rademacher sign bits of `b : SignSeq` in level-order. -/
def bitsOfSeq (N : ℕ) (b : SignSeq) : Fin N → Bool :=
  fun k ↦
    let l := Nat.log 2 (k.val + 1)
    b l ⟨k.val + 1 - 2 ^ l, by
      have h1 : 2 ^ l ≤ k.val + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero k.val)
      have h2 : k.val + 1 < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) (k.val + 1)
      rw [pow_succ'] at h2
      omega⟩

private lemma signSeq_heq_ext (b : SignSeq) {l₁ l₂ : ℕ} {m₁ : Fin (2 ^ l₁)} {m₂ : Fin (2 ^ l₂)}
    (hl : l₁ = l₂) (hm : m₁.val = m₂.val) : b l₁ m₁ = b l₂ m₂ := by
  subst hl
  exact congrArg (b l₁) (Fin.ext hm)

lemma seqOfBits_bitsOfSeq_of_lt {N : ℕ} (b : SignSeq) {l : ℕ} {m : Fin (2 ^ l)}
    (h : bitIndex l m < N) : seqOfBits N (bitsOfSeq N b) l m = b l m := by
  simp only [seqOfBits, h, ↓reduceDIte, bitsOfSeq]
  have h1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hsum : bitIndex l m + 1 = 2 ^ l + m.val := by
    rw [bitIndex]
    omega
  have hlog : Nat.log 2 (bitIndex l m + 1) = l := by
    apply le_antisymm
    · rw [← Nat.lt_succ_iff]
      refine Nat.log_lt_of_lt_pow (by omega) ?_
      have hm := m.isLt
      rw [pow_succ']
      omega
    · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  exact signSeq_heq_ext b hlog (by dsimp only; rw [hlog]; omega)

lemma seqOfBits_bitsOfSeq_of_le {N : ℕ} (hN : 1 ≤ N) (b : SignSeq) {l : ℕ}
    (hl : l ≤ jointTruncLevel N) (m : Fin (2 ^ l)) :
    seqOfBits N (bitsOfSeq N b) l m = b l m :=
  seqOfBits_bitsOfSeq_of_lt b (bitIndex_lt_of_le_jointTruncLevel hN hl m)

private lemma waveletPartial_eq_of_eq_lt {L : ℕ} {b c : SignSeq}
    (hbc : ∀ l < L, b l = c l) (x : ℝ) :
    waveletPartial L b x = waveletPartial L c x := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [waveletPartial_succ, waveletPartial_succ, ih (fun l hl ↦ hbc l (Nat.lt_succ_of_lt hl))]
    congr 1
    simp only [waveletLevel_def, hbc L (Nat.lt_succ_self L)]

private lemma permDyadic_eq_of_eq_lt {L : ℕ} {b c : SignSeq}
    (hbc : ∀ l < L, b l = c l) : permDyadic L b = permDyadic L c := by
  refine Equiv.ext fun i ↦ ?_
  let x := dyadicPoint L i
  have hx := dyadicPoint_mem_dyadicU L i
  have hb := waveletPartial_on_dyadicU L b i hx
  have hc := waveletPartial_on_dyadicU L c i hx
  have heq : waveletPartial L b x = waveletPartial L c x := waveletPartial_eq_of_eq_lt hbc x
  rw [hb, hc] at heq
  have hpos : (2 : ℝ) ^ (-(L : ℤ)) ≠ 0 := by positivity
  have h1 : (2 * ((permDyadic L b i).val : ℝ) + 1) * (2 : ℝ) ^ (-(L : ℤ)) =
      (2 * ((permDyadic L c i).val : ℝ) + 1) * (2 : ℝ) ^ (-(L : ℤ)) := by linarith
  have h2 : 2 * ((permDyadic L b i).val : ℝ) + 1 = 2 * ((permDyadic L c i).val : ℝ) + 1 :=
    mul_right_cancel₀ hpos h1
  have h3 : ((permDyadic L b i).val : ℝ) = ((permDyadic L c i).val : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective h3)

/-- `jointInputNet M W N b` depends only on the boolean coordinates `(b l m)` for
`l ≤ jointTruncLevel N`. -/
theorem jointInputNet_eq_of_eq_on_trunc {M N : ℕ} (hN : 2 ^ (targetLevel M + 1) - 1 ≤ N)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ) {b c : SignSeq}
    (hbc : ∀ l ≤ jointTruncLevel N, b l = c l) :
    jointInputNet M W N b = jointInputNet M W N c := by
  have hL : targetLevel M ≤ jointTruncLevel N := targetLevel_le_jointTruncLevel hN
  have hcomp : jointInputComponent M W N b = jointInputComponent M W N c := by
    funext k
    rcases k with ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [jointInputComponent]
      congr 1
      ext m
      rw [jointTailVals, jointTailVals,
        waveletPartial_eq_of_eq_lt (fun l hl ↦ hbc l (by omega)),
        waveletPartial_eq_of_eq_lt (fun l hl ↦ hbc l (by omega))]
    | succ i =>
      simp only [jointInputComponent]
      congr 1
      ext m
      rw [permDyadic_eq_of_eq_lt (fun l hl ↦ hbc l (by omega))]
  rw [jointInputNet, jointInputNet, hcomp]

theorem jointInputNet_eq_seqOfBits_bitsOfSeq {M N : ℕ} (hN : 2 ^ (targetLevel M + 1) - 1 ≤ N)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ) (b : SignSeq) :
    jointInputNet M W N b = jointInputNet M W N (seqOfBits N (bitsOfSeq N b)) := by
  have hN1 : 1 ≤ N := one_le_of_two_pow_targetLevel_succ_sub_one_le hN
  refine jointInputNet_eq_of_eq_on_trunc hN W fun l hl ↦ ?_
  ext m
  exact (seqOfBits_bitsOfSeq_of_le hN1 b hl m).symm

theorem jointHeavisideLp_eq_seqOfBits_bitsOfSeq {M N : ℕ} (hN : 2 ^ (targetLevel M + 1) - 1 ≤ N)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ) (S : ℕ) (b : SignSeq) :
    jointHeavisideLp M W N S b = jointHeavisideLp M W N S (seqOfBits N (bitsOfSeq N b)) := by
  ext1
  have hnet := jointInputNet_eq_seqOfBits_bitsOfSeq hN W b
  have heval : jointHeavisideEval M W N S b =
      jointHeavisideEval M W N S (seqOfBits N (bitsOfSeq N b)) := by
    ext x i
    rw [jointHeavisideEval_def, jointHeavisideEval_def, hnet]
  filter_upwards [jointHeavisideLp_ae_eq M W N S b,
    jointHeavisideLp_ae_eq M W N S (seqOfBits N (bitsOfSeq N b))] with x hx1 hx2
  rw [hx1, hx2, heval]

/-- 1-bit sign codebook `±1` for the `N` adaptive boolean parameters of `jointInputNet`. -/
def jointCodebook (N : ℕ) : QuantizedParams 1 N where
  levels bit := signVal (bit 0)

@[simp]
lemma jointCodebook_levels (N : ℕ) (bit : Fin 1 → Bool) :
    (jointCodebook N).levels bit = signVal (bit 0) := by
  rw [jointCodebook]

/-- Decode a real parameter vector `θ : Fin N → ℝ` into an `L^∞([0, 1]; ℝ^M)` joint Heaviside
network realization via sign thresholding. -/
noncomputable def jointRealizeFromParams (M : ℕ)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (N S : ℕ) (θ : Fin N → ℝ) : Lp (Fin M → ℝ) ⊤ unitMeasure :=
  jointHeavisideLp M W N S (seqOfBits N (fun k ↦ decide (0 ≤ θ k)))

lemma jointRealizeFromParams_def (M : ℕ)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (N S : ℕ) (θ : Fin N → ℝ) :
    jointRealizeFromParams M W N S θ =
      jointHeavisideLp M W N S (seqOfBits N (fun k ↦ decide (0 ≤ θ k))) := by
  rw [jointRealizeFromParams]

lemma jointRealizeFromParams_codebook (M : ℕ)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (N S : ℕ) (p : Fin N → Bool) :
    jointRealizeFromParams M W N S (fun k ↦ (jointCodebook N).levels (fun _ ↦ p k)) =
      jointHeavisideLp M W N S (seqOfBits N p) := by
  rw [jointRealizeFromParams_def]
  have hbits : (fun k : Fin N ↦ decide (0 ≤ (jointCodebook N).levels (fun _ ↦ p k))) = p := by
    ext k
    cases hp : p k <;> simp
  rw [hbits]

lemma range_jointHeavisideLp_subset_quantizedRealizeSet {M N : ℕ}
    (hN : 2 ^ (targetLevel M + 1) - 1 ≤ N)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ) (S : ℕ) :
    Set.range (fun b ↦ jointHeavisideLp M W N S b) ⊆
      quantizedRealizeSet (jointCodebook N) (jointRealizeFromParams M W N S) := by
  rintro _ ⟨b, rfl⟩
  refine ⟨fun k _ ↦ bitsOfSeq N b k, ?_⟩
  dsimp only
  rw [jointRealizeFromParams_codebook, ← jointHeavisideLp_eq_seqOfBits_bitsOfSeq hN W S b]

lemma jointHeaviside_range_finite {M N : ℕ} (hN : 2 ^ (targetLevel M + 1) - 1 ≤ N)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ) (S : ℕ) :
    (Set.range (fun b ↦ jointHeavisideLp M W N S b)).Finite :=
  (quantizedRealizeSet_finite (jointCodebook N) (jointRealizeFromParams M W N S)).subset
    (range_jointHeavisideLp_subset_quantizedRealizeSet hN W S)

/-- The family `{jointHeavisideLp M W N S b | b ∈ SignSeq}` has cardinality at most `2^N`. -/
theorem jointHeaviside_range_ncard_le {M N : ℕ} (hN : 2 ^ (targetLevel M + 1) - 1 ≤ N)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ) (S : ℕ) :
    (Set.range (fun b ↦ jointHeavisideLp M W N S b)).ncard ≤ 2 ^ N := by
  calc (Set.range (fun b ↦ jointHeavisideLp M W N S b)).ncard
      ≤ (quantizedRealizeSet (jointCodebook N) (jointRealizeFromParams M W N S)).ncard :=
        Set.ncard_le_ncard (range_jointHeavisideLp_subset_quantizedRealizeSet hN W S)
          (quantizedRealizeSet_finite _ _)
    _ ≤ 2 ^ (1 * N) := ncard_quantizedRealizeSet_le _ _
    _ = 2 ^ N := by rw [one_mul]

end Papers.arxiv_2606_16028
