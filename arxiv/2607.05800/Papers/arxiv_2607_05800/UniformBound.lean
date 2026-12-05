module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "Computing Smith Forms
   Modulo $p^2$ of Sparse Matrices Faster Than Matrix Multiplication", arXiv:2607.05800,
   https://arxiv.org/abs/2607.05800. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Uniform Block-Size Complexity Bound for Sparse SNF Modulo `p^2`

This module formalizes Section 7.2 of `arXiv:2607.05800` (`main.tex:1209-1346`), proving the
uniform complexity bound `Lemma 7.2` for the cost function
`C(a, k, t)` with block size `t = min {a, k, ⌈n^{1/(ω-1)}⌉}`, as well as the strict sub-`n^ω`
exponent inequality `2 < 3 - 1/(ω-1) < ω` for all `2 < ω ≤ 3`.

## Main definitions

* `Papers.arxiv_2607_05800.snfExponent`: `τ(ω) = 3 - 1 / (ω - 1)`.
* `Papers.arxiv_2607_05800.chosenBlockSize`: `t = min {a, k, ⌈n^{1/(ω-1)}⌉}`.
* `Papers.arxiv_2607_05800.rawSchurRankCost` / `schurRankCost`: the cost function `C(a, k, t)`.

## Main results

* `Papers.arxiv_2607_05800.snfExponent_gt_two` / `snfExponent_lt_omega`:
  `2 < τ(ω) < ω` for every `2 < ω ≤ 3`.
* `Papers.arxiv_2607_05800.uniform_complexity_bound`: Lemma 7.2 (`lem:uniform-bound`),
  uniform bound `C(a, k, t) + n^2 ≤ (5 + 2^{ω-1} + 2^{ω-2}) n^τ` for all `a + k = n`.
-/

public section

namespace Papers.arxiv_2607_05800

/-- The block-size exponent `θ(ω) = 1 / (ω - 1)`. -/
@[expose] noncomputable def blockExponent (ω : ℝ) : ℝ :=
  1 / (ω - 1)

/-- The SNF complexity exponent `τ(ω) = 3 - 1 / (ω - 1)`. -/
@[expose] noncomputable def snfExponent (ω : ℝ) : ℝ :=
  3 - 1 / (ω - 1)

/-- The working block size `t = min {a, k, ⌈n^{1/(ω-1)}⌉}` (`main.tex:1147, 1290`). -/
@[expose] noncomputable def chosenBlockSize (ω : ℝ) (n a k : ℕ) : ℕ :=
  min a (min k (Nat.ceil ((n : ℝ) ^ blockExponent ω)))

/-- The unsimplified Schur-rank cost `C(a, k, t)` from `main.tex:1258-1266`. -/
@[expose] noncomputable def rawSchurRankCost (ω : ℝ) (n a k t : ℕ) : ℝ :=
  (k : ℝ) / (t : ℝ) *
      ((n : ℝ) * (t : ℝ) + (a : ℝ) * (n : ℝ) + (a : ℝ) ^ 2 + (a : ℝ) * (t : ℝ) ^ (ω - 1)) +
    (k : ℝ) ^ 2 + (k : ℝ) * (t : ℝ) ^ (ω - 1)

/-- The simplified Schur-rank cost `C(a, k, t)` from `main.tex:1274-1277`. -/
@[expose] noncomputable def schurRankCost (ω : ℝ) (n a k t : ℕ) : ℝ :=
  (k : ℝ) * (n : ℝ) + (a : ℝ) * (k : ℝ) * (n : ℝ) / (t : ℝ) +
    (a : ℝ) * (k : ℝ) * (t : ℝ) ^ (ω - 2) + (k : ℝ) ^ 2 + (k : ℝ) * (t : ℝ) ^ (ω - 1)

/-- Total algebraic cost envelope across all branches `a + k = n` (including the `n^2` setup
overhead and the degenerate `a = 0` or `k = 0` branches). -/
@[expose] noncomputable def totalSchurCost (ω : ℝ) (n a k : ℕ) : ℝ :=
  if a = 0 ∨ k = 0 then (n : ℝ) ^ 2
  else rawSchurRankCost ω n a k (chosenBlockSize ω n a k) + (n : ℝ) ^ 2

/-- Explicit sum expansion of `rawSchurRankCost`. -/
theorem rawSchurRankCost_eq_sum (ω : ℝ) (n a k t : ℕ) :
    rawSchurRankCost ω n a k t =
      (k : ℝ) / (t : ℝ) *
          ((n : ℝ) * (t : ℝ) + (a : ℝ) * (n : ℝ) + (a : ℝ) ^ 2 + (a : ℝ) * (t : ℝ) ^ (ω - 1)) +
        (k : ℝ) ^ 2 + (k : ℝ) * (t : ℝ) ^ (ω - 1) :=
  rfl

/-- Nontrivial-branch formula for `totalSchurCost` when `a ≠ 0` and `k ≠ 0`. -/
theorem totalSchurCost_of_ne_zero (ω : ℝ) {n a k : ℕ} (ha : a ≠ 0) (hk : k ≠ 0) :
    totalSchurCost ω n a k =
      rawSchurRankCost ω n a k (chosenBlockSize ω n a k) + (n : ℝ) ^ 2 := by
  have hnot : ¬ (a = 0 ∨ k = 0) := by omega
  simp [totalSchurCost, hnot]

/-- For every `ω ≥ 2`, `2 ≤ τ(ω)`. -/
theorem two_le_snfExponent {ω : ℝ} (hω : 2 ≤ ω) : 2 ≤ snfExponent ω := by
  unfold snfExponent
  have h1 : 1 ≤ ω - 1 := by linarith
  have h2 : 1 / (ω - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact h1
  linarith

/-- For every `ω > 2`, `2 < τ(ω)` (`main.tex:1211-1212, 1344`). -/
theorem snfExponent_gt_two {ω : ℝ} (hω : 2 < ω) : 2 < snfExponent ω := by
  unfold snfExponent
  have h1 : 1 < ω - 1 := by linarith
  have h2 : 1 / (ω - 1) < 1 := by
    rw [div_lt_one (by linarith)]
    exact h1
  linarith

/-- For every `ω > 2`, `τ(ω) < ω` (`main.tex:306, 1211-1212`), showing the algorithm is
asymptotically faster than dense `n^ω` matrix multiplication. -/
theorem snfExponent_lt_omega {ω : ℝ} (hω : 2 < ω) : snfExponent ω < ω := by
  unfold snfExponent
  have hpos : 0 < ω - 1 := by linarith
  rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hpos]
  nlinarith

/-- With classical cubic matrix multiplication (`ω = 3`), `τ(3) = 5 / 2 = 2.5` (`main.tex:176`). -/
theorem snfExponent_three : snfExponent 3 = 5 / 2 := by
  unfold snfExponent
  norm_num

/-- With `ω = 2.371339`, `τ(ω) < 2.270786` (`main.tex:178-179, 1446-1448`). -/
theorem snfExponent_fast_mm : snfExponent (2.371339 : ℝ) < 2.270786 := by
  unfold snfExponent
  norm_num

/-- `chosenBlockSize` satisfies `1 ≤ t ≤ min a k` whenever `1 ≤ n`, `0 < a`, `0 < k`, and
`2 ≤ ω`. -/
theorem chosenBlockSize_bounds {ω : ℝ} (hω : 2 ≤ ω) {n a k : ℕ} (hn : 1 ≤ n)
    (ha : 0 < a) (hk : 0 < k) :
    1 ≤ chosenBlockSize ω n a k ∧
      chosenBlockSize ω n a k ≤ a ∧
      chosenBlockSize ω n a k ≤ k ∧
      chosenBlockSize ω n a k ≤ Nat.ceil ((n : ℝ) ^ blockExponent ω) := by
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hθ_nonneg : 0 ≤ blockExponent ω := by
    unfold blockExponent; exact div_nonneg zero_le_one (by linarith)
  have hpow : (1 : ℝ) ≤ (n : ℝ) ^ blockExponent ω :=
    Real.one_le_rpow hn_pos hθ_nonneg
  have hceil_pos : 1 ≤ Nat.ceil ((n : ℝ) ^ blockExponent ω) := by
    exact Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hle : (n : ℝ) ^ blockExponent ω ≤ 0 := by
        simpa [h0] using Nat.le_ceil ((n : ℝ) ^ blockExponent ω)
      linarith)
  refine ⟨?_, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩
  unfold chosenBlockSize
  omega

/-- Relating `rawSchurRankCost` and `schurRankCost` using `a ≤ n` (`main.tex:1268-1278`). -/
theorem rawSchurRankCost_le {ω : ℝ} {n a k t : ℕ} (ha : a ≤ n) (ht : 0 < t) :
    rawSchurRankCost ω n a k t ≤
      schurRankCost ω n a k t + (a : ℝ) * (k : ℝ) * (n : ℝ) / (t : ℝ) := by
  unfold rawSchurRankCost schurRankCost
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
  have ha_le : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha
  have hpow : (t : ℝ) ^ (ω - 1) / (t : ℝ) = (t : ℝ) ^ (ω - 2) := by
    rw [← Real.rpow_sub_one ht_ne (ω - 1)]
    congr 1
    ring
  have h1 : (k : ℝ) / (t : ℝ) * ((n : ℝ) * (t : ℝ)) = (k : ℝ) * (n : ℝ) := by
    field_simp [ht_ne]
  have h2 : (k : ℝ) / (t : ℝ) * ((a : ℝ) * (n : ℝ)) = (a : ℝ) * (k : ℝ) * (n : ℝ) / (t : ℝ) := by
    ring
  have h3 : (k : ℝ) / (t : ℝ) * ((a : ℝ) * (t : ℝ) ^ (ω - 1)) =
      (a : ℝ) * (k : ℝ) * (t : ℝ) ^ (ω - 2) := by
    rw [← hpow]
    ring
  have h4 : (k : ℝ) / (t : ℝ) * (a : ℝ) ^ 2 ≤ (a : ℝ) * (k : ℝ) * (n : ℝ) / (t : ℝ) := by
    have hmul : (k : ℝ) * (a : ℝ) ^ 2 ≤ (a : ℝ) * (k : ℝ) * (n : ℝ) := by
      have : (a : ℝ) ^ 2 ≤ (a : ℝ) * (n : ℝ) := by nlinarith
      nlinarith
    calc
      (k : ℝ) / (t : ℝ) * (a : ℝ) ^ 2 = ((k : ℝ) * (a : ℝ) ^ 2) / (t : ℝ) := by ring
      _ ≤ ((a : ℝ) * (k : ℝ) * (n : ℝ)) / (t : ℝ) := div_le_div_of_nonneg_right hmul ht_pos.le
  calc
    (k : ℝ) / (t : ℝ) *
        ((n : ℝ) * (t : ℝ) + (a : ℝ) * (n : ℝ) + (a : ℝ) ^ 2 + (a : ℝ) * (t : ℝ) ^ (ω - 1)) +
      (k : ℝ) ^ 2 + (k : ℝ) * (t : ℝ) ^ (ω - 1)
      = (k : ℝ) / (t : ℝ) * ((n : ℝ) * (t : ℝ)) +
        (k : ℝ) / (t : ℝ) * ((a : ℝ) * (n : ℝ)) +
        (k : ℝ) / (t : ℝ) * (a : ℝ) ^ 2 +
        (k : ℝ) / (t : ℝ) * ((a : ℝ) * (t : ℝ) ^ (ω - 1)) +
        (k : ℝ) ^ 2 + (k : ℝ) * (t : ℝ) ^ (ω - 1) := by ring
    _ ≤ (k : ℝ) * (n : ℝ) + (a : ℝ) * (k : ℝ) * (n : ℝ) / (t : ℝ) +
        (a : ℝ) * (k : ℝ) * (n : ℝ) / (t : ℝ) +
        (a : ℝ) * (k : ℝ) * (t : ℝ) ^ (ω - 2) +
        (k : ℝ) ^ 2 + (k : ℝ) * (t : ℝ) ^ (ω - 1) := by
          rw [h1, h2, h3]; linarith
    _ = _ := by ring

/-- Upper bound `⌈n^θ⌉ ≤ 2 * n^θ` for `1 ≤ n` and `0 ≤ θ`. -/
private theorem ceil_rpow_le_two_mul {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : 0 ≤ θ) :
    (Nat.ceil ((n : ℝ) ^ θ) : ℝ) ≤ 2 * (n : ℝ) ^ θ := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ θ := Real.one_le_rpow (by exact_mod_cast hn) hθ
  have h2 : (Nat.ceil ((n : ℝ) ^ θ) : ℝ) < (n : ℝ) ^ θ + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  linarith

/-- **Lemma 7.2 (`lem:uniform-bound`, `main.tex:1296-1303`)** (simplified cost):
For all `ω ≥ 2`, `n ≥ 1`, and `a, k > 0` with `a + k = n`, setting
`t = min {a, k, ⌈n^{1/(ω-1)}⌉}` yields
`schurRankCost ω n a k t + n^2 ≤ (4 + 2^{ω-1} + 2^{ω-2}) * n^{3 - 1/(ω-1)}`. -/
theorem uniform_schurRankCost_bound {ω : ℝ} (hω : 2 ≤ ω) {n a k : ℕ} (hn : 1 ≤ n)
    (ha : 0 < a) (hk : 0 < k) (hsum : a + k = n) :
    schurRankCost ω n a k (chosenBlockSize ω n a k) + (n : ℝ) ^ 2 ≤
      (4 + (2 : ℝ) ^ (ω - 1) + (2 : ℝ) ^ (ω - 2)) * (n : ℝ) ^ snfExponent ω := by
  set θ := blockExponent ω
  set τ := snfExponent ω
  set t := chosenBlockSize ω n a k
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha_le : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : a ≤ n)
  have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
  have hθ_pos : 0 < θ := by unfold θ blockExponent; exact div_pos one_pos (by linarith)
  have hθ_mul : θ * (ω - 1) = 1 := by
    unfold θ blockExponent; field_simp [(by linarith : ω - 1 ≠ 0)]
  have hτ_ge2 : 2 ≤ τ := two_le_snfExponent hω
  have hn2_le : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ τ := by
    rw [← Real.rpow_natCast (n : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; exact hτ_ge2)
  have hkn : (k : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ τ := by nlinarith
  have hk2 : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ τ := by nlinarith
  have ⟨ht1, hta, htk, ht_ceil⟩ := chosenBlockSize_bounds hω hn ha hk
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have ht_le_two : (t : ℝ) ≤ 2 * (n : ℝ) ^ θ :=
    (by exact_mod_cast ht_ceil : (t : ℝ) ≤ _).trans (ceil_rpow_le_two_mul hn hθ_pos.le)
  have hkt : (k : ℝ) * (t : ℝ) ^ (ω - 1) ≤ (2 : ℝ) ^ (ω - 1) * (n : ℝ) ^ τ := by
    have h1 : (t : ℝ) ^ (ω - 1) ≤ (2 * (n : ℝ) ^ θ) ^ (ω - 1) :=
      Real.rpow_le_rpow ht_pos.le ht_le_two (by linarith)
    have h2 : (2 * (n : ℝ) ^ θ) ^ (ω - 1) = (2 : ℝ) ^ (ω - 1) * (n : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le, hθ_mul, Real.rpow_one]
    have h3 : (k : ℝ) * (t : ℝ) ^ (ω - 1) ≤ (n : ℝ) * ((2 : ℝ) ^ (ω - 1) * (n : ℝ)) := by
      rw [← h2]
      exact mul_le_mul hk_le h1 (Real.rpow_nonneg ht_pos.le _) hn_pos.le
    have h2pos : 0 ≤ (2 : ℝ) ^ (ω - 1) := by positivity
    nlinarith
  have hakn_and_akt :
      (a : ℝ) * (k : ℝ) * (n : ℝ) / (t : ℝ) ≤ (n : ℝ) ^ τ ∧
      (a : ℝ) * (k : ℝ) * (t : ℝ) ^ (ω - 2) ≤ (2 : ℝ) ^ (ω - 2) * (n : ℝ) ^ τ := by
    by_cases hcase : Nat.ceil ((n : ℝ) ^ θ) ≤ min a k
    · have ht_eq : t = Nat.ceil ((n : ℝ) ^ θ) := by
        change min a (min k (Nat.ceil ((n : ℝ) ^ θ))) = _
        omega
      have ht_ge : (n : ℝ) ^ θ ≤ (t : ℝ) := by
        rw [ht_eq]; exact Nat.le_ceil _
      have hpow_ge : 0 < (n : ℝ) ^ θ := Real.rpow_pos_of_pos hn_pos θ
      have h1 : (a : ℝ) * (k : ℝ) * (n : ℝ) / (t : ℝ) ≤ (n : ℝ) ^ τ := by
        have hak_le : (a : ℝ) * (k : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        calc
          (a : ℝ) * (k : ℝ) * (n : ℝ) / (t : ℝ)
            ≤ ((n : ℝ) ^ 2 * (n : ℝ)) / (n : ℝ) ^ θ := by
              exact div_le_div₀ (by positivity) (by nlinarith) hpow_ge ht_ge
          _ = (n : ℝ) ^ (3 : ℝ) / (n : ℝ) ^ θ := by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          _ = (n : ℝ) ^ τ := by
              rw [← Real.rpow_sub hn_pos]; rfl
      have h2 : (a : ℝ) * (k : ℝ) * (t : ℝ) ^ (ω - 2) ≤ (2 : ℝ) ^ (ω - 2) * (n : ℝ) ^ τ := by
        have hak_le : (a : ℝ) * (k : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        have htp : (t : ℝ) ^ (ω - 2) ≤ (2 * (n : ℝ) ^ θ) ^ (ω - 2) :=
          Real.rpow_le_rpow ht_pos.le ht_le_two (by linarith)
        have hexp : 2 + θ * (ω - 2) = τ := by
          unfold τ θ snfExponent blockExponent
          field_simp [(by linarith : ω - 1 ≠ 0)]
          ring
        calc
          (a : ℝ) * (k : ℝ) * (t : ℝ) ^ (ω - 2)
            ≤ (n : ℝ) ^ 2 * (2 * (n : ℝ) ^ θ) ^ (ω - 2) :=
              mul_le_mul hak_le htp (Real.rpow_nonneg ht_pos.le _) (by positivity)
          _ = (2 : ℝ) ^ (ω - 2) * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (θ * (ω - 2))) := by
              rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_pos.le _),
                ← Real.rpow_mul hn_pos.le,
                show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              ring
          _ = (2 : ℝ) ^ (ω - 2) * (n : ℝ) ^ τ := by
              rw [← Real.rpow_add hn_pos, hexp]
      exact ⟨h1, h2⟩
    · have ht_eq : t = min a k := by
        change min a (min k (Nat.ceil ((n : ℝ) ^ θ))) = min a k
        omega
      have ht_lt_ceil : t < Nat.ceil ((n : ℝ) ^ θ) := by omega
      have ht_lt : (t : ℝ) < (n : ℝ) ^ θ := by
        by_contra hge
        push Not at hge
        exact absurd (Nat.ceil_le.mpr hge) (not_le.mpr ht_lt_ceil)
      have hmax_mul : (a : ℝ) * (k : ℝ) = ((max a k : ℕ) : ℝ) * (t : ℝ) := by
        rw [ht_eq]
        rcases le_total a k with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]; ring
        · rw [min_eq_right hle, max_eq_left hle]
      have hmax_le : ((max a k : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast max_le (by omega : a ≤ n) (by omega : k ≤ n)
      have h1 : (a : ℝ) * (k : ℝ) * (n : ℝ) / (t : ℝ) ≤ (n : ℝ) ^ τ := by
        have hdiv : (a : ℝ) * (k : ℝ) * (n : ℝ) / (t : ℝ) = ((max a k : ℕ) : ℝ) * (n : ℝ) := by
          rw [hmax_mul]; field_simp [ht_pos.ne']
        rw [hdiv]
        nlinarith
      have h2 : (a : ℝ) * (k : ℝ) * (t : ℝ) ^ (ω - 2) ≤ (2 : ℝ) ^ (ω - 2) * (n : ℝ) ^ τ := by
        have hcomb : (t : ℝ) * (t : ℝ) ^ (ω - 2) = (t : ℝ) ^ (ω - 1) := by
          rw [show (t : ℝ) * (t : ℝ) ^ (ω - 2) = (t : ℝ) ^ (1 : ℝ) * (t : ℝ) ^ (ω - 2) by
            rw [Real.rpow_one]]
          rw [← Real.rpow_add ht_pos]
          congr 1; ring
        have htp : (t : ℝ) ^ (ω - 1) ≤ ((n : ℝ) ^ θ) ^ (ω - 1) :=
          Real.rpow_le_rpow ht_pos.le ht_lt.le (by linarith)
        have hnp : ((n : ℝ) ^ θ) ^ (ω - 1) = (n : ℝ) := by
          rw [← Real.rpow_mul hn_pos.le, hθ_mul, Real.rpow_one]
        have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ω - 2) :=
          Real.one_le_rpow (by norm_num) (by linarith)
        calc
          (a : ℝ) * (k : ℝ) * (t : ℝ) ^ (ω - 2)
            = ((max a k : ℕ) : ℝ) * ((t : ℝ) * (t : ℝ) ^ (ω - 2)) := by rw [hmax_mul]; ring
          _ = ((max a k : ℕ) : ℝ) * (t : ℝ) ^ (ω - 1) := by rw [hcomb]
          _ ≤ (n : ℝ) * (n : ℝ) := by
              have htp' : (t : ℝ) ^ (ω - 1) ≤ (n : ℝ) := hnp ▸ htp
              exact mul_le_mul hmax_le htp' (Real.rpow_nonneg ht_pos.le _) hn_pos.le
          _ = (n : ℝ) ^ 2 := by ring
          _ ≤ (n : ℝ) ^ τ := hn2_le
          _ ≤ (2 : ℝ) ^ (ω - 2) * (n : ℝ) ^ τ := by
              have hτpos : 0 ≤ (n : ℝ) ^ τ := by positivity
              nlinarith
      exact ⟨h1, h2⟩
  unfold schurRankCost
  linarith [hakn_and_akt.1, hakn_and_akt.2]

/-- **Lemma 7.2 (`lem:uniform-bound`, `main.tex:1296-1303`)** (full uniform bound for all `a, k ≥ 0`
with `a + k = n`): `totalSchurCost ω n a k ≤ (5 + 2^{ω-1} + 2^{ω-2}) * n^{3 - 1/(ω-1)}`. -/
theorem uniform_complexity_bound {ω : ℝ} (hω : 2 ≤ ω) {n a k : ℕ} (hn : 1 ≤ n)
    (hsum : a + k = n) :
    totalSchurCost ω n a k ≤
      (5 + (2 : ℝ) ^ (ω - 1) + (2 : ℝ) ^ (ω - 2)) * (n : ℝ) ^ snfExponent ω := by
  unfold totalSchurCost
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hτ_ge2 : 2 ≤ snfExponent ω := two_le_snfExponent hω
  have hn2_le : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ snfExponent ω := by
    rw [← Real.rpow_natCast (n : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; exact hτ_ge2)
  split_ifs with hdeg
  · have hpos1 : 0 ≤ (2 : ℝ) ^ (ω - 1) := by positivity
    have hpos2 : 0 ≤ (2 : ℝ) ^ (ω - 2) := by positivity
    have hnt : 0 ≤ (n : ℝ) ^ snfExponent ω := by positivity
    nlinarith
  · push Not at hdeg
    have ha : 0 < a := Nat.pos_of_ne_zero hdeg.1
    have hk : 0 < k := Nat.pos_of_ne_zero hdeg.2
    have ⟨ht1, _, _, _⟩ := chosenBlockSize_bounds hω hn ha hk
    have hraw := rawSchurRankCost_le (ω := ω) (n := n) (a := a) (k := k)
      (t := chosenBlockSize ω n a k) (by omega) ht1
    have hschur := uniform_schurRankCost_bound hω hn ha hk hsum
    have hakn_le : (a : ℝ) * (k : ℝ) * (n : ℝ) / (chosenBlockSize ω n a k : ℝ) ≤
        (n : ℝ) ^ snfExponent ω := by
      set θ := blockExponent ω
      set t := chosenBlockSize ω n a k
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      by_cases hcase : Nat.ceil ((n : ℝ) ^ θ) ≤ min a k
      · have ht_eq : t = Nat.ceil ((n : ℝ) ^ θ) := by
          change min a (min k (Nat.ceil ((n : ℝ) ^ θ))) = _; omega
        have ht_ge : (n : ℝ) ^ θ ≤ (t : ℝ) := by rw [ht_eq]; exact Nat.le_ceil _
        have ha_le : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : a ≤ n)
        have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
        have hak_le : (a : ℝ) * (k : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        calc
          (a : ℝ) * (k : ℝ) * (n : ℝ) / (t : ℝ)
            ≤ ((n : ℝ) ^ 2 * (n : ℝ)) / (n : ℝ) ^ θ :=
              div_le_div₀ (by positivity) (by nlinarith) (Real.rpow_pos_of_pos hn_pos θ) ht_ge
          _ = (n : ℝ) ^ (3 : ℝ) / (n : ℝ) ^ θ := by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          _ = (n : ℝ) ^ snfExponent ω := by rw [← Real.rpow_sub hn_pos]; rfl
      · have ht_eq : t = min a k := by
          change min a (min k (Nat.ceil ((n : ℝ) ^ θ))) = min a k; omega
        have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
        have hmax_mul : (a : ℝ) * (k : ℝ) = ((max a k : ℕ) : ℝ) * (t : ℝ) := by
          rw [ht_eq]
          rcases le_total a k with hle | hle
          · rw [min_eq_left hle, max_eq_right hle]; ring
          · rw [min_eq_right hle, max_eq_left hle]
        have hmax_le : ((max a k : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast max_le (by omega : a ≤ n) (by omega : k ≤ n)
        have hdiv : (a : ℝ) * (k : ℝ) * (n : ℝ) / (t : ℝ) = ((max a k : ℕ) : ℝ) * (n : ℝ) := by
          rw [hmax_mul]; field_simp [ht_pos.ne']
        rw [hdiv]
        nlinarith
    linarith

end Papers.arxiv_2607_05800
