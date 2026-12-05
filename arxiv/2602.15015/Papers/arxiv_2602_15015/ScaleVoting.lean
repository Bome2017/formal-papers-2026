module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Arun Jambulapati,
   Thatchaphol Saranurak, "Expander Decomposition with Almost Optimal Overhead",
   arXiv:2602.15015, https://arxiv.org/abs/2602.15015. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15015.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2602_15015.Clustering
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scale Voting, Validity, and Balanced Clustering (Section 3.1–3.4)

This module formalizes the parameter definitions, scale voting, validity propositions, and balanced
clustering bounds from Section 3 of Nikhil Bansal, Arun Jambulapati, and Thatchaphol Saranurak,
*Expander Decomposition with Almost Optimal Overhead* (`arXiv:2602.15015`):

- Radius thresholds `Δ_i = 1 / (4 φ |A| 8^i)`, mass thresholds `a_j = |A| / 2^(γ^j)`, exact
  Algorithm 1 parameters `γ(|A|) = exp(√(log₂ log₂ |A|))` and `L(|A|) = ⌈log_γ log₂ |A|⌉ + 1`, and
  the overhead factor `β(γ, L) = 16 · 8^L · L² · γ²`.
- **Proposition 3.3**: `1 ≤ i_x ≤ L` for every `x ∈ supp(A)`.
- **Proposition 3.4**: `1 ≤ j_x ≤ L` and
  `A(B(x, Δ_{i_x})) ∈ (a_{j_x}, a_{j_x - 1}]` for every `x ∈ supp(A)`.
- **Lemma 3.7**:
  `∑_{v ∈ N} |δ_G(S_v)| ≤ 16 φ 8^L γ² |A| log₂(|A| / a_{j*-2})`.
- **Lemma 3.8**: `A(S) ≤ a_{j*-2}` for each cluster `S`.
- **Lemma 3.9**: `A(V(𝒮)) ≥ |A| / L²`.

All scale-voting and clustering theorems are parametrized over arbitrary `(γ, L)` satisfying
`1 < γ`, `1 ≤ L`, and `log₂ |A| < γ^L`, so they apply directly both to the exact parameters of
Algorithm 1 and to the integer-power parameters used by the polynomial-time implementation.

## Main results

- `Papers.arxiv_2602_15015.edLExact_eq_ceil_logb`, `Papers.arxiv_2602_15015.edBetaExact_le_exp`
- `Papers.arxiv_2602_15015.prop_bound_radius` (**Proposition 3.3**)
- `Papers.arxiv_2602_15015.prop_bound_size` (**Proposition 3.4**)
- `Papers.arxiv_2602_15015.lem_cluster_cut` (**Lemma 3.7**)
- `Papers.arxiv_2602_15015.lem_bound_size_cluster` (**Lemma 3.8**)
- `Papers.arxiv_2602_15015.lem_balanced_enough` (**Lemma 3.9**)
- `Papers.arxiv_2602_15015.balanced_clustering_step`
-/

public section

namespace Papers.arxiv_2602_15015

open Finset

/-! ### Thresholds and parameter choices (Algorithm 1, Step 2) -/

section Parameters

/-- Radius threshold `Δ_i = 1 / (4 φ |A| 8^i)` from Step 2 of Algorithm 1. -/
noncomputable def radiusThresh (φ W : ℝ) (i : ℕ) : ℝ :=
  1 / (4 * φ * W * (8 : ℝ) ^ i)

/-- Mass threshold `a_j = |A| / 2^(γ^j)` for integer `j ≥ -1` from Step 2 of Algorithm 1. -/
noncomputable def massThresh (W γ : ℝ) (j : ℤ) : ℝ :=
  W / (2 : ℝ) ^ (γ ^ j)

/-- Exact growth parameter `γ(|A|) = exp(√(log₂ log₂ |A|))` for `|A| ≥ 3` (and `2` for `|A| ≤ 2`).
-/
noncomputable def edGammaExact (N : ℕ) : ℝ :=
  if 3 ≤ N then Real.exp (Real.sqrt (Real.logb 2 (Real.logb 2 (N : ℝ)))) else 2

/-- Exact scale count `L(|A|) = ⌈(ln 2) √(log₂ log₂ |A|)⌉ + 1 = ⌈log_γ log₂ |A|⌉ + 1` for
`|A| ≥ 3` (and `1` for `|A| ≤ 2`). -/
noncomputable def edLExact (N : ℕ) : ℕ :=
  if 3 ≤ N then Nat.ceil (Real.log 2 * Real.sqrt (Real.logb 2 (Real.logb 2 (N : ℝ)))) + 1 else 1

/-- Overhead multiplier `β(γ, L) = 16 · 8^L · L² · γ²` appearing in Lemma 3.10. -/
noncomputable def edBeta (γ : ℝ) (L : ℕ) : ℝ :=
  16 * (8 : ℝ) ^ L * (L : ℝ) ^ 2 * γ ^ 2

/-- Exact Algorithm 1 overhead multiplier `β(|A|) = edBeta (edGammaExact |A|) (edLExact |A|)`. -/
noncomputable def edBetaExact (N : ℕ) : ℝ :=
  edBeta (edGammaExact N) (edLExact N)

theorem radiusThresh_eq (φ W : ℝ) (i : ℕ) :
    radiusThresh φ W i = 1 / (4 * φ * W * (8 : ℝ) ^ i) := by
  unfold radiusThresh; rfl

theorem massThresh_eq (W γ : ℝ) (j : ℤ) :
    massThresh W γ j = W / (2 : ℝ) ^ (γ ^ j) := by
  unfold massThresh; rfl

theorem edBeta_eq (γ : ℝ) (L : ℕ) :
    edBeta γ L = 16 * (8 : ℝ) ^ L * (L : ℝ) ^ 2 * γ ^ 2 := by
  unfold edBeta; rfl

theorem edBetaExact_eq (N : ℕ) :
    edBetaExact N = edBeta (edGammaExact N) (edLExact N) := by
  unfold edBetaExact; rfl

theorem edBetaExact_two : edBetaExact 2 = 512 := by
  unfold edBetaExact edBeta edGammaExact edLExact
  norm_num

theorem radiusThresh_pos {φ W : ℝ} (hφ : 0 < φ) (hW : 0 < W) (i : ℕ) :
    0 < radiusThresh φ W i := by
  rw [radiusThresh_eq]
  positivity

theorem radiusThresh_anti {φ W : ℝ} (hφ : 0 < φ) (hW : 0 < W) {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    radiusThresh φ W i₂ ≤ radiusThresh φ W i₁ := by
  rw [radiusThresh_eq, radiusThresh_eq]
  apply one_div_le_one_div_of_le (by positivity)
  have hpow : (8 : ℝ) ^ i₁ ≤ (8 : ℝ) ^ i₂ :=
    pow_le_pow_right₀ (by norm_num) h
  nlinarith [mul_pos hφ hW]

theorem eight_mul_radiusThresh_succ {φ W : ℝ} (i : ℕ) :
    8 * radiusThresh φ W (i + 1) = radiusThresh φ W i := by
  rw [radiusThresh_eq, radiusThresh_eq, pow_succ]
  by_cases hφ : φ = 0
  · simp [hφ]
  · by_cases hW : W = 0
    · simp [hW]
    · field_simp [hφ, hW]

theorem massThresh_pos {W γ : ℝ} (hW : 0 < W) (j : ℤ) :
    0 < massThresh W γ j := by
  rw [massThresh_eq]
  exact div_pos hW (Real.rpow_pos_of_pos (by norm_num) _)

theorem massThresh_zero (W γ : ℝ) :
    massThresh W γ 0 = W / 2 := by
  rw [massThresh_eq, zpow_zero, Real.rpow_one]

theorem massThresh_strictAnti {W γ : ℝ} (hW : 0 < W) (hγ : 1 < γ) {j₁ j₂ : ℤ} (h : j₁ < j₂) :
    massThresh W γ j₂ < massThresh W γ j₁ := by
  rw [massThresh_eq, massThresh_eq]
  apply div_lt_div_of_pos_left hW (Real.rpow_pos_of_pos (by norm_num) _)
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (zpow_lt_zpow_right₀ hγ h)

theorem logb_div_massThresh {W γ : ℝ} (hW : 0 < W) (j : ℤ) :
    Real.logb 2 (W / massThresh W γ j) = γ ^ j := by
  rw [massThresh_eq]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (γ ^ j) := Real.rpow_pos_of_pos (by norm_num) _
  have heq : W / (W / (2 : ℝ) ^ (γ ^ j)) = (2 : ℝ) ^ (γ ^ j) := by
    field_simp [hW.ne', hpos.ne']
  rw [heq, Real.logb_rpow (by norm_num) (by norm_num)]

theorem logb_three_gt_three_halves : (3 / 2 : ℝ) < Real.logb 2 3 := by
  have h1 : (2 : ℝ) ^ (3 / 2 : ℝ) < 3 := by
    have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 < 3 ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) (3 / 2 : ℝ)]
  calc (3 / 2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (3 / 2 : ℝ)) :=
        (Real.logb_rpow (by norm_num) (by norm_num)).symm
    _ < Real.logb 2 3 := Real.logb_lt_logb (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) h1

theorem half_lt_logb_logb_of_three_le {N : ℕ} (hN : 3 ≤ N) :
    (1 / 2 : ℝ) < Real.logb 2 (Real.logb 2 (N : ℝ)) := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog3 : (3 / 2 : ℝ) < Real.logb 2 (N : ℝ) :=
    lt_of_lt_of_le logb_three_gt_three_halves
      (Real.logb_le_logb_of_le (by norm_num) (by norm_num) hN3)
  have h2half : (2 : ℝ) ^ (1 / 2 : ℝ) < 3 / 2 := by
    have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) (1 / 2 : ℝ)]
  calc (1 / 2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (1 / 2 : ℝ)) :=
        (Real.logb_rpow (by norm_num) (by norm_num)).symm
    _ < Real.logb 2 (3 / 2) :=
        Real.logb_lt_logb (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) h2half
    _ < Real.logb 2 (Real.logb 2 (N : ℝ)) :=
        Real.logb_lt_logb (by norm_num) (by norm_num) hlog3

theorem half_lt_sqrt_logb_logb_of_three_le {N : ℕ} (hN : 3 ≤ N) :
    (1 / 2 : ℝ) < Real.sqrt (Real.logb 2 (Real.logb 2 (N : ℝ))) := by
  have h := half_lt_logb_logb_of_three_le hN
  have hsq : (1 / 2 : ℝ) ^ 2 < Real.logb 2 (Real.logb 2 (N : ℝ)) := by linarith
  calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ < Real.sqrt (Real.logb 2 (Real.logb 2 (N : ℝ))) := Real.sqrt_lt_sqrt (by norm_num) hsq

private lemma log_two_lt_141_div_200 : Real.log 2 < 141 / 200 := by
  -- `(1 + 47 / 1400)^21 = (1447 / 1400)^21 > 2`, while `21 * (47 / 1400) = 141 / 200`.
  have hbase : (1447 / 1400 : ℝ) ≤ Real.exp (47 / 1400) := by
    have := Real.add_one_le_exp (47 / 1400 : ℝ)
    linarith
  have hpow : (2 : ℝ) < (1447 / 1400 : ℝ) ^ 21 := by norm_num
  have hexp : (2 : ℝ) < Real.exp (141 / 200) := by
    calc (2 : ℝ) < (1447 / 1400 : ℝ) ^ 21 := hpow
      _ ≤ (Real.exp (47 / 1400)) ^ 21 := pow_le_pow_left₀ (by norm_num) hbase 21
      _ = Real.exp ((21 : ℕ) * (47 / 1400 : ℝ)) := (Real.exp_nat_mul _ 21).symm
      _ = Real.exp (141 / 200) := by norm_num
  calc Real.log 2 < Real.log (Real.exp (141 / 200)) := Real.log_lt_log (by norm_num) hexp
    _ = 141 / 200 := Real.log_exp _

theorem two_le_edGammaExact (N : ℕ) : 2 ≤ edGammaExact N := by
  unfold edGammaExact
  split_ifs with hN
  · have hhalf := half_lt_logb_logb_of_three_le hN
    have hlog2_lt : Real.log 2 < 141 / 200 := log_two_lt_141_div_200
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsq : (Real.log 2) ^ 2 < Real.logb 2 (Real.logb 2 (N : ℝ)) := by nlinarith
    have hlt : Real.log 2 < Real.sqrt (Real.logb 2 (Real.logb 2 (N : ℝ))) := by
      rw [← Real.sqrt_sq hlog2_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.sqrt (Real.logb 2 (Real.logb 2 (N : ℝ)))) :=
          Real.exp_le_exp.mpr hlt.le
  · exact le_rfl

theorem one_lt_edGammaExact (N : ℕ) : 1 < edGammaExact N :=
  lt_of_lt_of_le (by norm_num) (two_le_edGammaExact N)

theorem one_le_edLExact (N : ℕ) : 1 ≤ edLExact N := by
  unfold edLExact
  split_ifs <;> omega

/-- For `|A| ≥ 3`, `edLExact |A| = ⌈log_γ(log₂ |A|)⌉ + 1` verbatim as in Algorithm 1. -/
theorem edLExact_eq_ceil_logb {N : ℕ} (hN : 3 ≤ N) :
    edLExact N = Nat.ceil (Real.logb (edGammaExact N) (Real.logb 2 (N : ℝ))) + 1 := by
  unfold edLExact edGammaExact
  simp only [hN, ↓reduceIte]
  congr 2
  set y := Real.logb 2 (N : ℝ)
  set z := Real.logb 2 y
  have hz_pos : 0 < z := lt_trans (by norm_num) (half_lt_logb_logb_of_three_le hN)
  have hu_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz_pos
  have hlog_eq : Real.log y = Real.log 2 * z := by
    rw [show z = Real.log y / Real.log 2 from rfl,
      mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  rw [show Real.logb (Real.exp (Real.sqrt z)) y = Real.log y / Real.log (Real.exp (Real.sqrt z))
    from rfl, Real.log_exp, hlog_eq, mul_div_assoc]
  have hdiv : z / Real.sqrt z = Real.sqrt z := by
    rw [div_eq_iff hu_pos.ne']
    exact (Real.mul_self_sqrt hz_pos.le).symm
  rw [hdiv]

theorem logb_lt_edGammaExact_pow_edLExact {N : ℕ} (hN : 3 ≤ N) :
    Real.logb 2 (N : ℝ) < (edGammaExact N) ^ (edLExact N) := by
  unfold edGammaExact edLExact
  simp only [hN, ↓reduceIte]
  rw [← Real.exp_nat_mul]
  set y := Real.logb 2 (N : ℝ)
  set z := Real.logb 2 y
  have hz_pos : 0 < z := lt_trans (by norm_num) (half_lt_logb_logb_of_three_le hN)
  have hu_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz_pos
  have hy_pos : 0 < y := by
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [logb_three_gt_three_halves,
      Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hN3]
  have hceil :
      Real.log 2 * Real.sqrt z < ((Nat.ceil (Real.log 2 * Real.sqrt z) + 1 : ℕ) : ℝ) := by
    have hle := Nat.le_ceil (Real.log 2 * Real.sqrt z)
    push_cast
    linarith
  have hlog_eq : Real.log y = (Real.log 2 * Real.sqrt z) * Real.sqrt z := by
    rw [mul_assoc, Real.mul_self_sqrt hz_pos.le,
      show z = Real.log y / Real.log 2 from rfl,
      mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  have hmul :
      Real.log y < ((Nat.ceil (Real.log 2 * Real.sqrt z) + 1 : ℕ) : ℝ) * Real.sqrt z := by
    rw [hlog_eq]
    exact mul_lt_mul_of_pos_right hceil hu_pos
  calc y = Real.exp (Real.log y) := (Real.exp_log hy_pos).symm
    _ < Real.exp _ := Real.exp_lt_exp.mpr hmul

theorem edGammaExact_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    edGammaExact N₁ ≤ edGammaExact N₂ := by
  by_cases h1 : 3 ≤ N₁
  · have h2 : 3 ≤ N₂ := le_trans h1 h
    unfold edGammaExact
    simp only [h1, h2, ↓reduceIte]
    apply Real.exp_le_exp.mpr
    apply Real.sqrt_le_sqrt
    have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by positivity
    have hlog1 : 0 < Real.logb 2 (N₁ : ℝ) := by
      have hN1_3 : (3 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast h1
      linarith [logb_three_gt_three_halves,
        Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hN1_3]
    exact Real.logb_le_logb_of_le (by norm_num) hlog1
      (Real.logb_le_logb_of_le (by norm_num) hN1_pos (by exact_mod_cast h))
  · unfold edGammaExact
    simp only [h1, ↓reduceIte]
    exact two_le_edGammaExact N₂

theorem edLExact_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    edLExact N₁ ≤ edLExact N₂ := by
  by_cases h1 : 3 ≤ N₁
  · have h2 : 3 ≤ N₂ := le_trans h1 h
    unfold edLExact
    simp only [h1, h2, ↓reduceIte]
    apply Nat.add_le_add_right
    apply Nat.ceil_mono
    apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by norm_num))
    apply Real.sqrt_le_sqrt
    have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by positivity
    have hlog1 : 0 < Real.logb 2 (N₁ : ℝ) := by
      have hN1_3 : (3 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast h1
      linarith [logb_three_gt_three_halves,
        Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hN1_3]
    exact Real.logb_le_logb_of_le (by norm_num) hlog1
      (Real.logb_le_logb_of_le (by norm_num) hN1_pos (by exact_mod_cast h))
  · unfold edLExact
    simp only [h1, ↓reduceIte]
    exact one_le_edLExact N₂

theorem edBeta_mono {γ₁ γ₂ : ℝ} {L₁ L₂ : ℕ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) (hL : L₁ ≤ L₂) :
    edBeta γ₁ L₁ ≤ edBeta γ₂ L₂ := by
  unfold edBeta
  have h1 : (8 : ℝ) ^ L₁ ≤ (8 : ℝ) ^ L₂ := pow_le_pow_right₀ (by norm_num) hL
  have h2 : (L₁ : ℝ) ^ 2 ≤ (L₂ : ℝ) ^ 2 := by
    have hL' : (L₁ : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast hL
    nlinarith
  have h3 : γ₁ ^ 2 ≤ γ₂ ^ 2 := by nlinarith
  calc 16 * (8 : ℝ) ^ L₁ * (L₁ : ℝ) ^ 2 * γ₁ ^ 2
      ≤ 16 * (8 : ℝ) ^ L₂ * (L₁ : ℝ) ^ 2 * γ₁ ^ 2 := by gcongr
    _ ≤ 16 * (8 : ℝ) ^ L₂ * (L₂ : ℝ) ^ 2 * γ₁ ^ 2 := by gcongr
    _ ≤ 16 * (8 : ℝ) ^ L₂ * (L₂ : ℝ) ^ 2 * γ₂ ^ 2 := by gcongr

theorem twelve_le_edBeta {γ : ℝ} {L : ℕ} (hγ : 1 < γ) (hL : 1 ≤ L) :
    12 ≤ edBeta γ L := by
  unfold edBeta
  have h8 : (8 : ℝ) ≤ (8 : ℝ) ^ L := by
    simpa using pow_le_pow_right₀ (a := (8 : ℝ)) (by norm_num) hL
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    nlinarith
  have hγ2 : (1 : ℝ) ≤ γ ^ 2 := by nlinarith
  calc (12 : ℝ) ≤ 16 * 8 * 1 * 1 := by norm_num
    _ ≤ 16 * (8 : ℝ) ^ L * (L : ℝ) ^ 2 * γ ^ 2 := by gcongr

theorem edBetaExact_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    edBetaExact N₁ ≤ edBetaExact N₂ :=
  edBeta_mono (by linarith [one_lt_edGammaExact N₁]) (edGammaExact_mono h) (edLExact_mono h)

/-- Explicit sublogarithmic exponential upper bound on `edBetaExact N` for all `N ≥ 3`. -/
theorem edBetaExact_le_exp {N : ℕ} (hN : 3 ≤ N) :
    edBetaExact N ≤ Real.exp (37 * Real.sqrt (Real.logb 2 (Real.logb 2 (N : ℝ)))) := by
  let u := Real.sqrt (Real.logb 2 (Real.logb 2 (N : ℝ)))
  have hu : 1 / 2 < u := half_lt_sqrt_logb_logb_of_three_le hN
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hL_le : (edLExact N : ℝ) ≤ 5 * u := by
    unfold edLExact
    simp only [hN, ↓reduceIte]
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hceil : ((Nat.ceil (Real.log 2 * u) : ℕ) : ℝ) < Real.log 2 * u + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (Real.log_nonneg (by norm_num)) (by linarith))
    push_cast
    nlinarith
  have h8L : (8 : ℝ) ^ (edLExact N) ≤ Real.exp (15 * u) := by
    have h8e : (8 : ℝ) ≤ Real.exp 3 := by
      have : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2e 3
      rw [← Real.exp_nat_mul] at this
      norm_num at this
      exact this
    calc (8 : ℝ) ^ (edLExact N)
        ≤ (Real.exp 3) ^ (edLExact N) := pow_le_pow_left₀ (by norm_num) h8e _
      _ = Real.exp ((edLExact N : ℝ) * 3) := (Real.exp_nat_mul 3 _).symm
      _ ≤ Real.exp (15 * u) := Real.exp_le_exp.mpr (by linarith)
  have hL2 : (edLExact N : ℝ) ^ 2 ≤ 25 * Real.exp (2 * u) := by
    have hu_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hu2 : u ^ 2 ≤ Real.exp (2 * u) := by
      calc u ^ 2 ≤ (Real.exp u) ^ 2 := by nlinarith
        _ = Real.exp (2 * u) := by rw [sq, ← Real.exp_add, two_mul]
    calc (edLExact N : ℝ) ^ 2 ≤ (5 * u) ^ 2 := by nlinarith
      _ = 25 * u ^ 2 := by ring
      _ ≤ 25 * Real.exp (2 * u) := by nlinarith
  have h400 : (400 : ℝ) ≤ Real.exp (18 * u) := by
    have h29 : (400 : ℝ) ≤ (2 : ℝ) ^ 9 := by norm_num
    have h9e : (2 : ℝ) ^ 9 ≤ Real.exp 9 := by
      have := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) h2e 9
      rw [← Real.exp_nat_mul] at this
      simpa using this
    exact (h29.trans h9e).trans (Real.exp_le_exp.mpr (by linarith))
  have hγ2 : (edGammaExact N) ^ 2 = Real.exp (2 * u) := by
    unfold edGammaExact
    simp only [hN, ↓reduceIte]
    rw [sq, ← Real.exp_add, two_mul]
  unfold edBetaExact edBeta
  rw [hγ2]
  have hmul :
      16 * (8 : ℝ) ^ (edLExact N) * (edLExact N : ℝ) ^ 2 * Real.exp (2 * u) ≤
        400 * Real.exp (15 * u) * Real.exp (2 * u) * Real.exp (2 * u) := by
    have h1 : 16 * (8 : ℝ) ^ (edLExact N) * (edLExact N : ℝ) ^ 2 ≤
        16 * Real.exp (15 * u) * (25 * Real.exp (2 * u)) := by gcongr
    have h2 : 16 * Real.exp (15 * u) * (25 * Real.exp (2 * u)) =
        400 * Real.exp (15 * u) * Real.exp (2 * u) := by ring
    nlinarith [Real.exp_pos (2 * u)]
  calc 16 * (8 : ℝ) ^ (edLExact N) * (edLExact N : ℝ) ^ 2 * Real.exp (2 * u)
      ≤ 400 * Real.exp (15 * u) * Real.exp (2 * u) * Real.exp (2 * u) := hmul
    _ ≤ Real.exp (18 * u) * Real.exp (15 * u) * Real.exp (2 * u) * Real.exp (2 * u) := by gcongr
    _ = Real.exp (37 * u) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring

end Parameters

/-! ### Parametrized Scale Voting & Balanced Clustering (Props 3.3–3.4, Lemmas 3.7–3.9) -/

section NatWeightHelpers

theorem nodeWeightSum_natWeight {V : Type*} (A : V → ℕ) (S : Finset V) :
    nodeWeightSum (natWeight A) S = ((∑ v ∈ S, A v : ℕ) : ℝ) := by
  rw [nodeWeightSum_eq_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ => natWeight_apply A v

end NatWeightHelpers

section ScaleVoting

variable {V : Type*} [Fintype V]

/-- Total integral mass `|A| = ∑ v, A v` of an integral node-weighting `A : V → ℕ`. -/
def totalNatWeight (A : V → ℕ) : ℕ :=
  ∑ v : V, A v

theorem totalNatWeight_eq_sum (A : V → ℕ) : totalNatWeight A = ∑ v : V, A v := by
  unfold totalNatWeight; rfl

theorem totalWeight_natWeight (A : V → ℕ) :
    totalWeight (natWeight A) = (totalNatWeight A : ℝ) := by
  rw [totalWeight_eq_sum, totalNatWeight_eq_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ => natWeight_apply A v

/-- Radius scale `i_x` of vertex `x` (Algorithm 1, Step 4): the smallest `i ≥ 1` with
`log₂(|A| / A(B(x, Δ_i))) ≤ γ · log₂(|A| / A(B(x, Δ_{i-1})))` (or `0` if none exists). -/
noncomputable def radiusScale (G : SimpleGraph V) (ℓ : EdgeLength G) (A : V → ℕ)
    (φ γ : ℝ) (x : V) : ℕ := by
  classical
  let W := totalWeight (natWeight A)
  let P : ℕ → Prop := fun i =>
    1 ≤ i ∧
    Real.logb 2 (W / nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W i))) ≤
      γ * Real.logb 2 (W / nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W (i - 1))))
  exact if h : ∃ i, P i then Nat.find h else 0

/-- Mass scale `j_x` of vertex `x` (Algorithm 1, Step 4): the smallest `j ≥ 1` with
`a_j < A(B(x, Δ_{i_x}))` (or `0` if none exists). -/
noncomputable def massScale (G : SimpleGraph V) (ℓ : EdgeLength G) (A : V → ℕ)
    (φ γ : ℝ) (x : V) : ℕ := by
  classical
  let W := totalWeight (natWeight A)
  let i := radiusScale G ℓ A φ γ x
  let P : ℕ → Prop := fun j =>
    1 ≤ j ∧ massThresh W γ (j : ℤ) < nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W i))
  exact if h : ∃ j, P j then Nat.find h else 0

/-- Scale class `V_{i, j} = {x ∈ supp(A) | i_x = i ∧ j_x = j}` from Step 5 of Algorithm 1. -/
noncomputable def scaleClass (G : SimpleGraph V) (ℓ : EdgeLength G) (A : V → ℕ)
    (φ γ : ℝ) (i j : ℕ) : Finset V := by
  classical
  exact (weightSupport (natWeight A)).filter fun x =>
    radiusScale G ℓ A φ γ x = i ∧ massScale G ℓ A φ γ x = j

theorem radiusScale_le_of_pred {G : SimpleGraph V} {ℓ : EdgeLength G} {A : V → ℕ}
    {φ γ : ℝ} {x : V} {t : ℕ} (ht : 1 ≤ t)
    (hpred :
      let W := totalWeight (natWeight A)
      Real.logb 2 (W / nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W t))) ≤
        γ * Real.logb 2
          (W / nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W (t - 1))))) :
    radiusScale G ℓ A φ γ x ≤ t := by
  classical
  unfold radiusScale
  have hex : ∃ i, 1 ≤ i ∧
      Real.logb 2 (totalWeight (natWeight A) /
        nodeWeightSum (natWeight A)
          (ball G ℓ x (radiusThresh φ (totalWeight (natWeight A)) i))) ≤
      γ * Real.logb 2 (totalWeight (natWeight A) /
        nodeWeightSum (natWeight A)
          (ball G ℓ x (radiusThresh φ (totalWeight (natWeight A)) (i - 1)))) :=
    ⟨t, ht, hpred⟩
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨ht, hpred⟩

theorem massScale_le_of_pred {G : SimpleGraph V} {ℓ : EdgeLength G} {A : V → ℕ}
    {φ γ : ℝ} {x : V} {t : ℕ} (ht : 1 ≤ t)
    (hpred :
      let W := totalWeight (natWeight A)
      massThresh W γ (t : ℤ) <
        nodeWeightSum (natWeight A)
          (ball G ℓ x (radiusThresh φ W (radiusScale G ℓ A φ γ x)))) :
    massScale G ℓ A φ γ x ≤ t := by
  classical
  unfold massScale
  have hex : ∃ j : ℕ, 1 ≤ j ∧
      massThresh (totalWeight (natWeight A)) γ (j : ℤ) <
        nodeWeightSum (natWeight A)
          (ball G ℓ x
            (radiusThresh φ (totalWeight (natWeight A)) (radiusScale G ℓ A φ γ x))) :=
    ⟨t, ht, hpred⟩
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨ht, hpred⟩

theorem mem_scaleClass_iff {G : SimpleGraph V} {ℓ : EdgeLength G} {A : V → ℕ}
    {φ γ : ℝ} {i j : ℕ} {x : V} :
    x ∈ scaleClass G ℓ A φ γ i j ↔
      x ∈ weightSupport (natWeight A) ∧
      radiusScale G ℓ A φ γ x = i ∧ massScale G ℓ A φ γ x = j := by
  classical
  simp [scaleClass]

/-- Any vertex in `supp(A)` contributes at least `1` to every metric ball centered at it. -/
theorem ball_mass_ge_one_of_mem_supp {G : SimpleGraph V} {ℓ : EdgeLength G} {A : V → ℕ}
    {x : V} (hx : x ∈ weightSupport (natWeight A)) (r : ℝ) :
    (1 : ℝ) ≤ nodeWeightSum (natWeight A) (ball G ℓ x r) := by
  rw [mem_weightSupport_iff, natWeight_apply] at hx
  have hAx : 1 ≤ A x := by exact_mod_cast hx
  have hx_mem : x ∈ ball G ℓ x r := self_mem_ball G ℓ x r
  rw [nodeWeightSum_eq_sum]
  calc (1 : ℝ) ≤ (A x : ℝ) := by exact_mod_cast hAx
    _ = natWeight A x := (natWeight_apply A x).symm
    _ ≤ ∑ v ∈ ball G ℓ x r, natWeight A v :=
        Finset.single_le_sum (fun v _ => natWeight_nonneg A v) hx_mem

/-- **Proposition 3.3**: when no ball of radius `Δ₀` is heavy
(`A(B(x, Δ₀)) < |A| / 2` for `x ∈ supp(A)`), and `γ > 1, L ≥ 1, γ^L > log₂ |A|`, the radius scale
`i_x` satisfies `1 ≤ i_x ≤ L` and the defining stabilization inequality holds at `i_x`. -/
theorem prop_bound_radius (G : SimpleGraph V) (ℓ : EdgeLength G) (A : V → ℕ)
    {φ γ : ℝ} {L : ℕ} (hγ : 1 < γ)
    (hγL : Real.logb 2 (totalWeight (natWeight A)) < γ ^ L)
    {x : V} (hx : x ∈ weightSupport (natWeight A))
    (hnoHeavy : nodeWeightSum (natWeight A)
      (ball G ℓ x (radiusThresh φ (totalWeight (natWeight A)) 0)) <
        totalWeight (natWeight A) / 2) :
    let W := totalWeight (natWeight A)
    let i := radiusScale G ℓ A φ γ x
    1 ≤ i ∧ i ≤ L ∧
    Real.logb 2 (W / nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W i))) ≤
      γ * Real.logb 2
        (W / nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W (i - 1)))) := by
  classical
  intro W
  have hW_pos : 0 < W := by
    have h1 := ball_mass_ge_one_of_mem_supp (G := G) (ℓ := ℓ) hx (radiusThresh φ W 0)
    linarith
  have hex : ∃ i, 1 ≤ i ∧ i ≤ L ∧
      Real.logb 2 (W / nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W i))) ≤
        γ * Real.logb 2
          (W / nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W (i - 1)))) := by
    by_contra hnone
    push Not at hnone
    have hstep : ∀ k ≤ L,
        γ ^ k * Real.logb 2 (W / nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W 0))) ≤
          Real.logb 2 (W / nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W k))) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ m ih =>
        intro hmL
        have hih := ih (by omega)
        have hgt := hnone (m + 1) (by omega) hmL
        simp only [Nat.add_sub_cancel] at hgt
        calc γ ^ (m + 1) *
              Real.logb 2 (W / nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W 0)))
            = γ * (γ ^ m * Real.logb 2
                (W / nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W 0)))) := by
              ring
          _ ≤ γ * Real.logb 2 (W / nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W m))) :=
              mul_le_mul_of_nonneg_left hih (by linarith)
          _ ≤ Real.logb 2
                (W / nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W (m + 1)))) := hgt.le
    have hL_bound := hstep L le_rfl
    have h0_pos : 0 < nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W 0)) :=
      lt_of_lt_of_le zero_lt_one (ball_mass_ge_one_of_mem_supp hx _)
    have h0_ge_one :
        (1 : ℝ) ≤
          Real.logb 2 (W / nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W 0))) := by
      have h2le : (2 : ℝ) ≤ W / nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W 0)) := by
        rw [le_div_iff₀ h0_pos]; linarith
      rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2le
    have hL_le_logW :
        Real.logb 2 (W / nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W L))) ≤
          Real.logb 2 W := by
      have h1 : (1 : ℝ) ≤ nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W L)) :=
        ball_mass_ge_one_of_mem_supp hx _
      have hdiv : W / nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W L)) ≤ W :=
        div_le_self hW_pos.le h1
      exact Real.logb_le_logb_of_le (by norm_num) (div_pos hW_pos (by linarith)) hdiv
    have hγL_le : γ ^ L ≤
        γ ^ L * Real.logb 2 (W / nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W 0))) :=
      le_mul_of_one_le_right (pow_nonneg (by linarith) L) h0_ge_one
    linarith
  rcases hex with ⟨i₀, hi₀1, hi₀L, hi₀P⟩
  have hex' : ∃ i, 1 ≤ i ∧
      Real.logb 2 (W / nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W i))) ≤
        γ * Real.logb 2
          (W / nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W (i - 1)))) :=
    ⟨i₀, hi₀1, hi₀P⟩
  have hspec := Nat.find_spec hex'
  have hmin : Nat.find hex' ≤ i₀ := Nat.find_min' hex' ⟨hi₀1, hi₀P⟩
  have hrad_eq : radiusScale G ℓ A φ γ x = Nat.find hex' := by
    unfold radiusScale
    dsimp only [W] at hex' ⊢
    simp only [hex', ↓reduceDIte]
  dsimp only
  rw [hrad_eq]
  exact ⟨hspec.1, hmin.trans hi₀L, hspec.2⟩

/-- **Proposition 3.4**: under the same hypotheses as Proposition 3.3,
the mass scale `j_x` satisfies `1 ≤ j_x ≤ L` and
`a_{j_x} < A(B(x, Δ_{i_x})) ≤ a_{j_x - 1}`. -/
theorem prop_bound_size (G : SimpleGraph V) (ℓ : EdgeLength G) (A : V → ℕ)
    {φ γ : ℝ} {L : ℕ} (hφ : 0 < φ) (hL : 1 ≤ L)
    (hγL : Real.logb 2 (totalWeight (natWeight A)) < γ ^ L)
    {x : V} (hx : x ∈ weightSupport (natWeight A))
    (hnoHeavy : nodeWeightSum (natWeight A)
      (ball G ℓ x (radiusThresh φ (totalWeight (natWeight A)) 0)) <
        totalWeight (natWeight A) / 2) :
    let W := totalWeight (natWeight A)
    let i := radiusScale G ℓ A φ γ x
    let j := massScale G ℓ A φ γ x
    1 ≤ j ∧ j ≤ L ∧
    massThresh W γ (j : ℤ) < nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W i)) ∧
    nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W i)) ≤
      massThresh W γ ((j : ℤ) - 1) := by
  classical
  intro W i
  have hW_pos : 0 < W := by
    have h1 := ball_mass_ge_one_of_mem_supp (G := G) (ℓ := ℓ) hx (radiusThresh φ W 0)
    linarith
  have haL_lt_one : massThresh W γ (L : ℤ) < 1 := by
    rw [massThresh_eq, div_lt_one (Real.rpow_pos_of_pos (by norm_num) _)]
    have hpow : W < (2 : ℝ) ^ (γ ^ L) := by
      calc W = (2 : ℝ) ^ (Real.logb 2 W) := (Real.rpow_logb (by norm_num) (by norm_num) hW_pos).symm
        _ < (2 : ℝ) ^ (γ ^ L) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hγL
    simpa [zpow_natCast] using hpow
  have hmass_ge1 : (1 : ℝ) ≤ nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W i)) :=
    ball_mass_ge_one_of_mem_supp hx _
  have hmass_lt_a0 : nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W i)) <
      massThresh W γ 0 := by
    rw [massThresh_zero]
    have hmono : ball G ℓ x (radiusThresh φ W i) ⊆ ball G ℓ x (radiusThresh φ W 0) :=
      ball_mono G ℓ x (radiusThresh_anti hφ hW_pos (Nat.zero_le i))
    exact lt_of_le_of_lt (nodeWeightSum_mono (natWeight_nonneg A) hmono) hnoHeavy
  have hex : ∃ j : ℕ, 1 ≤ j ∧
      massThresh W γ (j : ℤ) < nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W i)) :=
    ⟨L, hL, lt_of_lt_of_le haL_lt_one hmass_ge1⟩
  have hspec := Nat.find_spec hex
  have hmin : Nat.find hex ≤ L := Nat.find_min' hex ⟨hL, lt_of_lt_of_le haL_lt_one hmass_ge1⟩
  have hle_prev : nodeWeightSum (natWeight A) (ball G ℓ x (radiusThresh φ W i)) ≤
      massThresh W γ ((Nat.find hex : ℤ) - 1) := by
    by_cases hj1 : Nat.find hex = 1
    · rw [hj1]
      simpa using hmass_lt_a0.le
    · have hgt1 : 1 ≤ Nat.find hex - 1 := by omega
      have hnot := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push Not at hnot
      have hle := hnot hgt1
      have hcast : ((Nat.find hex - 1 : ℕ) : ℤ) = (Nat.find hex : ℤ) - 1 := by omega
      rwa [hcast] at hle
  have hmass_eq : massScale G ℓ A φ γ x = Nat.find hex := by
    unfold massScale
    dsimp only [W, i] at hex ⊢
    simp only [hex, ↓reduceDIte]
  dsimp only
  rw [hmass_eq]
  exact ⟨hspec.1, hmin, hspec.2, hle_prev⟩

/-- **Scale voting (Algorithm 1, Step 5)**: there exists `(i*, j*) ∈ [1, L] × [1, L]` with
`A(V_{i*, j*}) ≥ |A| / L²`. -/
theorem exists_winning_scale_class (G : SimpleGraph V) (ℓ : EdgeLength G) (A : V → ℕ)
    {φ γ : ℝ} {L : ℕ} (hφ : 0 < φ) (hγ : 1 < γ) (hL : 1 ≤ L)
    (hγL : Real.logb 2 (totalWeight (natWeight A)) < γ ^ L)
    (hnoHeavy : ∀ x ∈ weightSupport (natWeight A),
      nodeWeightSum (natWeight A)
        (ball G ℓ x (radiusThresh φ (totalWeight (natWeight A)) 0)) <
          totalWeight (natWeight A) / 2) :
    ∃ i ∈ Finset.Icc 1 L, ∃ j ∈ Finset.Icc 1 L,
      totalWeight (natWeight A) / (L : ℝ) ^ 2 ≤
        nodeWeightSum (natWeight A) (scaleClass G ℓ A φ γ i j) := by
  classical
  let pairs := Finset.Icc 1 L ×ˢ Finset.Icc 1 L
  have hpairs_ne : pairs.Nonempty :=
    ⟨(1, 1), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hL⟩,
      Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩⟩
  obtain ⟨⟨i₀, j₀⟩, hp₀, hmax⟩ := Finset.exists_max_image pairs
    (fun p => nodeWeightSum (natWeight A) (scaleClass G ℓ A φ γ p.1 p.2)) hpairs_ne
  refine ⟨i₀, (Finset.mem_product.mp hp₀).1, j₀, (Finset.mem_product.mp hp₀).2, ?_⟩
  have hsum_eq :
      ∑ p ∈ pairs, nodeWeightSum (natWeight A) (scaleClass G ℓ A φ γ p.1 p.2) =
        totalWeight (natWeight A) := by
    have hdisj : Set.PairwiseDisjoint (pairs : Set (ℕ × ℕ))
        (fun p => scaleClass G ℓ A φ γ p.1 p.2) := by
      intro p _ q _ hpq
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxp hxq
      simp only [scaleClass, Finset.mem_filter] at hxp hxq
      exact hpq (Prod.ext (hxp.2.1.symm.trans hxq.2.1) (hxp.2.2.symm.trans hxq.2.2))
    have hunion : pairs.biUnion (fun p => scaleClass G ℓ A φ γ p.1 p.2) =
        weightSupport (natWeight A) := by
      ext x
      simp only [Finset.mem_biUnion, pairs, Finset.mem_product, Finset.mem_Icc,
        scaleClass, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hx, _, _⟩; exact hx
      · intro hx
        have hi := prop_bound_radius G ℓ A hγ hγL hx (hnoHeavy x hx)
        have hj := prop_bound_size G ℓ A hφ hL hγL hx (hnoHeavy x hx)
        exact ⟨(radiusScale G ℓ A φ γ x, massScale G ℓ A φ γ x),
          ⟨⟨hi.1, hi.2.1⟩, ⟨hj.1, hj.2.1⟩⟩, hx, rfl, rfl⟩
    have hbi :
        ∑ p ∈ pairs, nodeWeightSum (natWeight A) (scaleClass G ℓ A φ γ p.1 p.2) =
          nodeWeightSum (natWeight A) (pairs.biUnion fun p => scaleClass G ℓ A φ γ p.1 p.2) := by
      simp_rw [nodeWeightSum_eq_sum]
      exact (Finset.sum_biUnion hdisj).symm
    rw [hbi, hunion, nodeWeightSum_eq_sum, totalWeight_eq_sum]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    rw [mem_weightSupport_iff] at hx
    exact le_antisymm (not_lt.mp hx) (natWeight_nonneg A x)
  have hcard : (#pairs : ℝ) = (L : ℝ) ^ 2 := by
    simp [pairs, Finset.card_product, sq]
  have hL2_pos : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    positivity
  have hsum_le :
      totalWeight (natWeight A) ≤
        (#pairs : ℝ) * nodeWeightSum (natWeight A) (scaleClass G ℓ A φ γ i₀ j₀) := by
    rw [← hsum_eq]
    calc ∑ p ∈ pairs, nodeWeightSum (natWeight A) (scaleClass G ℓ A φ γ p.1 p.2)
        ≤ ∑ _p ∈ pairs, nodeWeightSum (natWeight A) (scaleClass G ℓ A φ γ i₀ j₀) :=
          Finset.sum_le_sum fun p hp => hmax p hp
      _ = (#pairs : ℝ) * nodeWeightSum (natWeight A) (scaleClass G ℓ A φ γ i₀ j₀) := by simp
  rw [hcard] at hsum_le
  rw [div_le_iff₀ hL2_pos]
  linarith

/-- **Maximal packing net (Algorithm 1, Step 6)**: for any vertex subset `S` and radius `Δ ≥ 0`,
there exists a subset `N ⊆ S` whose `Δ`-balls are pairwise disjoint and whose `2 Δ`-balls cover
all of `S`. -/
theorem exists_maximal_packing_net (G : SimpleGraph V) (ℓ : EdgeLength G)
    (S : Finset V) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ N : Finset V,
      N ⊆ S ∧
      (∀ u ∈ N, ∀ v ∈ N, u ≠ v → Disjoint (ball G ℓ u Δ) (ball G ℓ v Δ)) ∧
      (∀ w ∈ S, ∃ v ∈ N, w ∈ ball G ℓ v (2 * Δ)) := by
  classical
  let valid : Finset (Finset V) :=
    S.powerset.filter fun N => ∀ u ∈ N, ∀ v ∈ N, u ≠ v → Disjoint (ball G ℓ u Δ) (ball G ℓ v Δ)
  have hne : valid.Nonempty := ⟨∅, by simp [valid]⟩
  obtain ⟨N, hN_mem, hN_max⟩ := Finset.exists_max_image valid Finset.card hne
  simp only [valid, Finset.mem_filter, Finset.mem_powerset] at hN_mem
  refine ⟨N, hN_mem.1, hN_mem.2, ?_⟩
  intro w hw
  by_cases hwN : w ∈ N
  · exact ⟨w, hwN, self_mem_ball G ℓ w (2 * Δ)⟩
  · have hnot : insert w N ∉ valid := by
      intro hmem
      have hle := hN_max (insert w N) hmem
      rw [Finset.card_insert_of_notMem hwN] at hle
      omega
    simp only [valid, Finset.mem_filter, Finset.mem_powerset] at hnot
    have hsub : insert w N ⊆ S := Finset.insert_subset hw hN_mem.1
    have hfail : ¬(∀ u ∈ insert w N, ∀ v ∈ insert w N, u ≠ v →
        Disjoint (ball G ℓ u Δ) (ball G ℓ v Δ)) := fun h => hnot ⟨hsub, h⟩
    push Not at hfail
    rcases hfail with ⟨u, hu, v, hv, huv, hndisj⟩
    have hex_v : ∃ v' ∈ N, ¬Disjoint (ball G ℓ w Δ) (ball G ℓ v' Δ) := by
      rcases Finset.mem_insert.mp hu with rfl | huN
      · rcases Finset.mem_insert.mp hv with rfl | hvN
        · exact absurd rfl huv
        · exact ⟨v, hvN, hndisj⟩
      · rcases Finset.mem_insert.mp hv with rfl | hvN
        · exact ⟨u, huN, fun h => hndisj h.symm⟩
        · exact absurd (hN_mem.2 u huN v hvN huv) hndisj
    rcases hex_v with ⟨v', hv'N, hnd⟩
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨z, hzw, hzv'⟩
    refine ⟨v', hv'N, ?_⟩
    rw [mem_ball_iff] at hzw hzv' ⊢
    calc weightedDist G ℓ v' w
        ≤ weightedDist G ℓ v' z + weightedDist G ℓ z w := weightedDist_triangle G ℓ v' z w
      _ = weightedDist G ℓ v' z + weightedDist G ℓ w z := by rw [weightedDist_comm G ℓ z w]
      _ ≤ ENNReal.ofReal Δ + ENNReal.ofReal Δ := add_le_add hzv' hzw
      _ = ENNReal.ofReal (2 * Δ) := by rw [← ENNReal.ofReal_add hΔ hΔ, two_mul]

/-- **Lemma 3.7**: given a net `N ⊆ V_{i*, j*}` of disjoint
`Δ_{i*}`-balls and clusters `{S_v}_{v ∈ N}` from Lemma 3.2 with `R = 2 Δ_{i*}`,
`∑_{v ∈ N} |δ_G(S_v)| ≤ 16 φ 8^L γ² |A| log₂(|A| / a_{j*-2})`. -/
theorem lem_cluster_cut [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : EdgeLength G)
    (A : V → ℕ) {φ γ : ℝ} {L iStar jStar : ℕ} (hφ : 0 < φ) (hγ : 1 < γ) (hℓ : ℓ.totalLength ≤ 1)
    (hi_le : iStar ≤ L) (hAtot : 0 < totalWeight (natWeight A))
    {N : Finset V} (hN_ne : N.Nonempty)
    (hN_mass : ∀ v ∈ N,
      massThresh (totalWeight (natWeight A)) γ (jStar : ℤ) <
        nodeWeightSum (natWeight A)
          (ball G ℓ v (radiusThresh φ (totalWeight (natWeight A)) iStar)))
    (hN_disj : ∀ u ∈ N, ∀ v ∈ N, u ≠ v →
      Disjoint (ball G ℓ u (radiusThresh φ (totalWeight (natWeight A)) iStar))
        (ball G ℓ v (radiusThresh φ (totalWeight (natWeight A)) iStar)))
    {clusterOf : V → Finset V}
    (hcut : ∑ v ∈ N, (cutSize G (clusterOf v) : ℝ) ≤
      4 * Real.logb 2 (2 * (#N : ℝ)) *
        (ℓ.totalLength / (2 * radiusThresh φ (totalWeight (natWeight A)) iStar))) :
    ∑ v ∈ N, (cutSize G (clusterOf v) : ℝ) ≤
      16 * φ * (8 : ℝ) ^ L * γ ^ 2 * totalWeight (natWeight A) *
        Real.logb 2 (totalWeight (natWeight A) /
          massThresh (totalWeight (natWeight A)) γ ((jStar : ℤ) - 2)) := by
  let W := totalWeight (natWeight A)
  have ha_pos : 0 < massThresh W γ (jStar : ℤ) := massThresh_pos hAtot (jStar : ℤ)
  have hN_card_le : (#N : ℝ) ≤ W / massThresh W γ (jStar : ℤ) := by
    rw [le_div_iff₀ ha_pos]
    have hdisj_set : Set.PairwiseDisjoint (N : Set V)
        (fun v => ball G ℓ v (radiusThresh φ W iStar)) := fun u hu v hv huv => hN_disj u hu v hv huv
    have hsum_le_W :
        ∑ v ∈ N, nodeWeightSum (natWeight A) (ball G ℓ v (radiusThresh φ W iStar)) ≤ W := by
      simp_rw [nodeWeightSum_eq_sum]
      rw [← Finset.sum_biUnion hdisj_set]
      dsimp only [W]
      rw [totalWeight_eq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        natWeight_nonneg A _
    calc (#N : ℝ) * massThresh W γ (jStar : ℤ)
        = ∑ _v ∈ N, massThresh W γ (jStar : ℤ) := by simp
      _ ≤ ∑ v ∈ N, nodeWeightSum (natWeight A) (ball G ℓ v (radiusThresh φ W iStar)) :=
          Finset.sum_le_sum fun v hv => (hN_mass v hv).le
      _ ≤ W := hsum_le_W
  have hN_pos : (0 : ℝ) < (#N : ℝ) := by exact_mod_cast Finset.card_pos.mpr hN_ne
  have hlogN_le : Real.logb 2 (2 * (#N : ℝ)) ≤
      2 * γ ^ 2 * Real.logb 2 (W / massThresh W γ ((jStar : ℤ) - 2)) := by
    rw [Real.logb_mul (by norm_num) hN_pos.ne', Real.logb_self_eq_one (by norm_num),
      logb_div_massThresh hAtot]
    have h1 : Real.logb 2 (#N : ℝ) ≤ γ ^ (jStar : ℤ) := by
      calc Real.logb 2 (#N : ℝ)
          ≤ Real.logb 2 (W / massThresh W γ (jStar : ℤ)) :=
            Real.logb_le_logb_of_le (by norm_num) hN_pos hN_card_le
        _ = γ ^ (jStar : ℤ) := logb_div_massThresh hAtot (jStar : ℤ)
    have hge1 : (1 : ℝ) ≤ γ ^ (jStar : ℤ) := by
      rw [zpow_natCast]
      exact one_le_pow₀ (by linarith)
    have hpow_eq : γ ^ (jStar : ℤ) = γ ^ 2 * γ ^ ((jStar : ℤ) - 2) := by
      have hγ_ne : γ ≠ 0 := by linarith
      rw [← zpow_natCast γ 2, ← zpow_add₀ hγ_ne]
      congr 1; omega
    linarith
  have hrad_inv : ℓ.totalLength / (2 * radiusThresh φ W iStar) ≤ 2 * φ * W * (8 : ℝ) ^ L := by
    have hΔ_pos : 0 < 2 * radiusThresh φ W iStar :=
      mul_pos two_pos (radiusThresh_pos hφ hAtot iStar)
    have h1 : ℓ.totalLength / (2 * radiusThresh φ W iStar) ≤ 1 / (2 * radiusThresh φ W iStar) :=
      div_le_div_of_nonneg_right hℓ hΔ_pos.le
    have h2 : 1 / (2 * radiusThresh φ W iStar) = 2 * φ * W * (8 : ℝ) ^ iStar := by
      rw [radiusThresh_eq]
      field_simp [hφ.ne', hAtot.ne']
      ring
    have h8 : (8 : ℝ) ^ iStar ≤ (8 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hi_le
    calc ℓ.totalLength / (2 * radiusThresh φ W iStar)
        ≤ 1 / (2 * radiusThresh φ W iStar) := h1
      _ = 2 * φ * W * (8 : ℝ) ^ iStar := h2
      _ ≤ 2 * φ * W * (8 : ℝ) ^ L := by nlinarith [mul_pos hφ hAtot]
  have hlog2N_nn : 0 ≤ Real.logb 2 (2 * (#N : ℝ)) := by
    apply Real.logb_nonneg (by norm_num)
    have : (1 : ℝ) ≤ (#N : ℝ) := by exact_mod_cast Finset.card_pos.mpr hN_ne
    linarith
  have hrad_nn : 0 ≤ ℓ.totalLength / (2 * radiusThresh φ W iStar) :=
    div_nonneg ℓ.totalLength_nonneg (by positivity [radiusThresh_pos hφ hAtot iStar])
  calc ∑ v ∈ N, (cutSize G (clusterOf v) : ℝ)
      ≤ 4 * Real.logb 2 (2 * (#N : ℝ)) * (ℓ.totalLength / (2 * radiusThresh φ W iStar)) := hcut
    _ ≤ 4 * (2 * γ ^ 2 * Real.logb 2 (W / massThresh W γ ((jStar : ℤ) - 2))) *
          (2 * φ * W * (8 : ℝ) ^ L) := by
        have hmul1 : 4 * Real.logb 2 (2 * (#N : ℝ)) ≤
            4 * (2 * γ ^ 2 * Real.logb 2 (W / massThresh W γ ((jStar : ℤ) - 2))) := by linarith
        exact mul_le_mul hmul1 hrad_inv hrad_nn (by linarith)
    _ = 16 * φ * (8 : ℝ) ^ L * γ ^ 2 * W *
          Real.logb 2 (W / massThresh W γ ((jStar : ℤ) - 2)) := by ring

/-- **Lemma 3.8**: for every cluster `S ⊆ B(v, 4 Δ_{i*})` around
a vertex `v` of radius scale `i* ≥ 1` and mass scale `j* ≥ 1`, `A(S) ≤ a_{j* - 2}`. -/
theorem lem_bound_size_cluster (G : SimpleGraph V) (ℓ : EdgeLength G) (A : V → ℕ)
    {φ γ : ℝ} {iStar jStar : ℕ} (hφ : 0 < φ) (hγ : 1 < γ)
    (hi_ge : 1 ≤ iStar) (hAtot : 0 < totalWeight (natWeight A))
    {v : V} {S : Finset V}
    (hS_sub : S ⊆ ball G ℓ v (2 * (2 * radiusThresh φ (totalWeight (natWeight A)) iStar)))
    (hv_mass_pos : 0 < nodeWeightSum (natWeight A)
      (ball G ℓ v (radiusThresh φ (totalWeight (natWeight A)) iStar)))
    (hv_rad : Real.logb 2 (totalWeight (natWeight A) /
      nodeWeightSum (natWeight A) (ball G ℓ v (radiusThresh φ (totalWeight (natWeight A)) iStar))) ≤
      γ * Real.logb 2 (totalWeight (natWeight A) /
        nodeWeightSum (natWeight A)
          (ball G ℓ v (radiusThresh φ (totalWeight (natWeight A)) (iStar - 1)))))
    (hv_mass_le : nodeWeightSum (natWeight A)
      (ball G ℓ v (radiusThresh φ (totalWeight (natWeight A)) iStar)) ≤
        massThresh (totalWeight (natWeight A)) γ ((jStar : ℤ) - 1)) :
    nodeWeightSum (natWeight A) S ≤
      massThresh (totalWeight (natWeight A)) γ ((jStar : ℤ) - 2) := by
  let W := totalWeight (natWeight A)
  have h4_le_prev : 2 * (2 * radiusThresh φ W iStar) ≤ radiusThresh φ W (iStar - 1) := by
    have h8 := eight_mul_radiusThresh_succ (φ := φ) (W := W) (iStar - 1)
    have hidx : iStar - 1 + 1 = iStar := by omega
    rw [hidx] at h8
    have hpos := radiusThresh_pos hφ hAtot iStar
    linarith
  have hS_prev : S ⊆ ball G ℓ v (radiusThresh φ W (iStar - 1)) :=
    hS_sub.trans (ball_mono G ℓ v h4_le_prev)
  have hprev_pos : 0 < nodeWeightSum (natWeight A) (ball G ℓ v (radiusThresh φ W (iStar - 1))) := by
    have hmono := ball_mono G ℓ v (radiusThresh_anti hφ hAtot (Nat.sub_le iStar 1))
    exact lt_of_lt_of_le hv_mass_pos (nodeWeightSum_mono (natWeight_nonneg A) hmono)
  have hlog_ge : γ ^ ((jStar : ℤ) - 1) ≤
      Real.logb 2 (W / nodeWeightSum (natWeight A)
        (ball G ℓ v (radiusThresh φ W iStar))) := by
    rw [← logb_div_massThresh hAtot ((jStar : ℤ) - 1)]
    exact Real.logb_le_logb_of_le (by norm_num)
      (div_pos hAtot (massThresh_pos hAtot _))
      (div_le_div_of_nonneg_left hAtot.le hv_mass_pos hv_mass_le)
  have hlog_prev : γ ^ ((jStar : ℤ) - 2) ≤
      Real.logb 2 (W / nodeWeightSum (natWeight A)
        (ball G ℓ v (radiusThresh φ W (iStar - 1)))) := by
    have hγ_pos : 0 < γ := by linarith
    have hpow : γ ^ ((jStar : ℤ) - 1) = γ * γ ^ ((jStar : ℤ) - 2) := by
      have : γ ^ ((jStar : ℤ) - 1) = γ ^ (1 : ℤ) * γ ^ ((jStar : ℤ) - 2) := by
        rw [← zpow_add₀ hγ_pos.ne']; congr 1; omega
      simpa using this
    nlinarith
  have h2pow : (2 : ℝ) ^ (γ ^ ((jStar : ℤ) - 2)) ≤
      W / nodeWeightSum (natWeight A) (ball G ℓ v (radiusThresh φ W (iStar - 1))) := by
    calc (2 : ℝ) ^ (γ ^ ((jStar : ℤ) - 2))
        ≤ (2 : ℝ) ^ (Real.logb 2
            (W / nodeWeightSum (natWeight A) (ball G ℓ v (radiusThresh φ W (iStar - 1))))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_prev
      _ = W / nodeWeightSum (natWeight A) (ball G ℓ v (radiusThresh φ W (iStar - 1))) :=
          Real.rpow_logb (by norm_num) (by norm_num) (div_pos hAtot hprev_pos)
  have hprev_le :
      nodeWeightSum (natWeight A) (ball G ℓ v (radiusThresh φ W (iStar - 1))) ≤
        massThresh W γ ((jStar : ℤ) - 2) := by
    rw [massThresh_eq, le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
    have h1 := (le_div_iff₀ hprev_pos).mp h2pow
    linarith
  exact (nodeWeightSum_mono (natWeight_nonneg A) hS_prev).trans hprev_le

/-- **Lemma 3.9**: if `N` is a maximal `Δ_{i*}`-packing net of
`V_{i*, j*}` and `{S_v}_{v ∈ N}` covers `⋃_{v ∈ N} B(v, 2 Δ_{i*})`, then
`A(V(𝒮)) ≥ A(V_{i*, j*}) ≥ |A| / L²`. -/
theorem lem_balanced_enough [DecidableEq V] (G : SimpleGraph V) (ℓ : EdgeLength G) (A : V → ℕ)
    {φ : ℝ} {L iStar : ℕ} {Vstar N : Finset V} {clusterOf : V → Finset V}
    (hVstar_mass : totalWeight (natWeight A) / (L : ℝ) ^ 2 ≤ nodeWeightSum (natWeight A) Vstar)
    (hN_cov : ∀ w ∈ Vstar, ∃ v ∈ N,
      w ∈ ball G ℓ v (2 * radiusThresh φ (totalWeight (natWeight A)) iStar))
    (hclust_cov : ∀ v ∈ N,
      ball G ℓ v (2 * radiusThresh φ (totalWeight (natWeight A)) iStar) ⊆ N.biUnion clusterOf) :
    totalWeight (natWeight A) / (L : ℝ) ^ 2 ≤
      nodeWeightSum (natWeight A) (N.biUnion clusterOf) := by
  have hsub : Vstar ⊆ N.biUnion clusterOf := by
    intro w hw
    obtain ⟨v, hvN, hwb⟩ := hN_cov w hw
    exact hclust_cov v hvN hwb
  exact hVstar_mass.trans (nodeWeightSum_mono (natWeight_nonneg A) hsub)

/-- Combined Steps 4–7 of Algorithm 1 for any valid parameter pair `(γ, L)`: returns pairwise
disjoint clusters `S_v` (`v ∈ N`) together with the cut bound (Lemma 3.7), cluster size bound
(Lemma 3.8), and balanced-progress bound (Lemma 3.9). -/
theorem balanced_clustering_step [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : EdgeLength G) (A : V → ℕ) {φ γ : ℝ} {L : ℕ} (hφ : 0 < φ) (hγ : 1 < γ) (hL : 1 ≤ L)
    (hℓ : ℓ.totalLength ≤ 1) (hAtot : 0 < totalWeight (natWeight A))
    (hγL : Real.logb 2 (totalWeight (natWeight A)) < γ ^ L)
    (hnoHeavy : ∀ x ∈ weightSupport (natWeight A),
      nodeWeightSum (natWeight A)
        (ball G ℓ x (radiusThresh φ (totalWeight (natWeight A)) 0)) <
          totalWeight (natWeight A) / 2) :
    ∃ (jStar : ℕ) (N : Finset V) (clusterOf : V → Finset V),
      1 ≤ jStar ∧ jStar ≤ L ∧
      (∀ u ∈ N, ∀ v ∈ N, u ≠ v → Disjoint (clusterOf u) (clusterOf v)) ∧
      totalWeight (natWeight A) / (L : ℝ) ^ 2 ≤
        nodeWeightSum (natWeight A) (N.biUnion clusterOf) ∧
      (∀ v ∈ N, nodeWeightSum (natWeight A) (clusterOf v) ≤
        massThresh (totalWeight (natWeight A)) γ ((jStar : ℤ) - 2)) ∧
      (∑ v ∈ N, (cutSize G (clusterOf v) : ℝ) ≤
        16 * φ * (8 : ℝ) ^ L * γ ^ 2 * totalWeight (natWeight A) *
          Real.logb 2 (totalWeight (natWeight A) /
            massThresh (totalWeight (natWeight A)) γ ((jStar : ℤ) - 2))) := by
  let W := totalWeight (natWeight A)
  obtain ⟨iStar, hiStar, jStar, hjStar, hwin⟩ :=
    exists_winning_scale_class G ℓ A hφ hγ hL hγL hnoHeavy
  rw [Finset.mem_Icc] at hiStar hjStar
  let Vstar := scaleClass G ℓ A φ γ iStar jStar
  have hΔ_pos : 0 < radiusThresh φ W iStar := radiusThresh_pos hφ hAtot iStar
  obtain ⟨N, hN_sub, hN_disj, hN_cov⟩ := exists_maximal_packing_net G ℓ Vstar hΔ_pos.le
  have hN_ne : N.Nonempty := by
    have hL2_pos : (0 : ℝ) < (L : ℝ) ^ 2 := by
      have : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
      positivity
    have hVstar_pos : 0 < nodeWeightSum (natWeight A) Vstar :=
      lt_of_lt_of_le (div_pos hAtot hL2_pos) hwin
    have hVstar_ne : Vstar.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      rw [hE, nodeWeightSum_eq_sum] at hVstar_pos
      simp at hVstar_pos
    obtain ⟨w, hw⟩ := hVstar_ne
    obtain ⟨v, hv, _⟩ := hN_cov w hw
    exact ⟨v, hv⟩
  obtain ⟨clusterOf, hclust_disj, hclust_diam, hclust_cov, hclust_cut, _⟩ :=
    sparse_neighborhood_cover G ℓ N (mul_pos two_pos hΔ_pos)
  have hN_props : ∀ v ∈ N,
      v ∈ weightSupport (natWeight A) ∧
      radiusScale G ℓ A φ γ v = iStar ∧ massScale G ℓ A φ γ v = jStar := by
    intro v hv
    have hv' := hN_sub hv
    unfold Vstar scaleClass at hv'
    classical
    simpa only [Finset.mem_filter] using hv'
  refine ⟨jStar, N, clusterOf, hjStar.1, hjStar.2, hclust_disj,
    lem_balanced_enough G ℓ A hwin hN_cov hclust_cov, ?_, ?_⟩
  · intro v hv
    obtain ⟨hv_supp, hv_i, hv_j⟩ := hN_props v hv
    have hrad := prop_bound_radius G ℓ A hγ hγL hv_supp (hnoHeavy v hv_supp)
    have hsize := prop_bound_size G ℓ A hφ hL hγL hv_supp (hnoHeavy v hv_supp)
    rw [hv_i] at hrad hsize
    rw [hv_j] at hsize
    have hpos_b : 0 < nodeWeightSum (natWeight A) (ball G ℓ v (radiusThresh φ W iStar)) :=
      lt_of_lt_of_le zero_lt_one (ball_mass_ge_one_of_mem_supp hv_supp _)
    exact lem_bound_size_cluster G ℓ A hφ hγ hiStar.1 hAtot (hclust_diam v hv) hpos_b
      hrad.2.2 hsize.2.2.2
  · refine lem_cluster_cut G ℓ A hφ hγ hℓ hiStar.2 hAtot hN_ne ?_ hN_disj
      (hclust_cut hN_ne)
    intro v hv
    obtain ⟨hv_supp, hv_i, hv_j⟩ := hN_props v hv
    have hsize := prop_bound_size G ℓ A hφ hL hγL hv_supp (hnoHeavy v hv_supp)
    rw [hv_i, hv_j] at hsize
    exact hsize.2.2.1

end ScaleVoting

end Papers.arxiv_2602_15015
