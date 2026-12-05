module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph D. Lakey, "Towards direct
   $L^2$-bounds for maximal partial sums of Walsh--Fourier series: The case of dyadic partial
   sums", arXiv:2602.17627, https://arxiv.org/abs/2602.17627. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17627.WalshSystem

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Standard Truncations, Branching in DTWH Matrices, and Conjecture 6

This module formalizes Section 3.1–3.2 and the structural block decompositions of Section 3.3 of
Lakey (`arXiv:2602.17627`), establishing:
1. The standard dyadic truncation exponents `standardTruncatedExp N` and standard truncated
   Walsh–Hadamard matrix `standardTruncatedWH N` ($W_N^{\mathrm{opt}}$), the first-negative-entry
   characterization of its truncation lengths, entrywise nonnegativity, symmetry, and unit lower
   norm bound `1 ≤ ‖standardTruncatedWH N‖`.
2. Branches (`IsBranch`), complete branches (`IsCompleteBranch`), bifurcated column sets
   (`IsBifurcated`), and nodal levels (`HasNodeAtLevel`) in DTWH matrices, together with the
   prefix-divergence characterization `hasNodeAtLevel_iff`, completeness and node-freeness of
   `standardTruncatedExp N`, and unconditional optimality `‖dyadicTruncatedWH N r‖ ≤
   ‖standardTruncatedWH N‖` for every single-branch or node-free DTWH matrix.
3. Conjecture 6 (`OneNodeConjecture N`) and the structural dyadic-block decomposition lemmas
   (`exists_deepest_node`, `orthogonal_of_ne_dyadicBlock_of_ge_level`,
   `inner_below_above_node_eq_of_ge_level`).

## Main declarations

* `Papers.arxiv_2602_17627.standardTruncatedExp`,
  `Papers.arxiv_2602_17627.standardTruncatedWH`,
  `Papers.arxiv_2602_17627.standardTruncatedWH_eq_first_neg`,
  `Papers.arxiv_2602_17627.standardTruncatedWH_nonneg`,
  `Papers.arxiv_2602_17627.isSymm_standardTruncatedWH`,
  `Papers.arxiv_2602_17627.one_le_opNorm_standardTruncatedWH`: the standard truncation
  $W_N^{\mathrm{opt}}$ and its structural properties.
* `Papers.arxiv_2602_17627.IsBranch`,
  `Papers.arxiv_2602_17627.IsCompleteBranch`,
  `Papers.arxiv_2602_17627.IsBifurcated`,
  `Papers.arxiv_2602_17627.HasNodeAtLevel`,
  `Papers.arxiv_2602_17627.hasNodeAtLevel_iff`,
  `Papers.arxiv_2602_17627.isCompleteBranch_standardTruncatedExp_univ`,
  `Papers.arxiv_2602_17627.not_hasNodeAtLevel_standardTruncatedExp`,
  `Papers.arxiv_2602_17627.exists_xorFin_eq_standardTruncatedExp_of_isCompleteBranch_univ`,
  and `opNorm_dyadicTruncatedWH_eq_standardTruncatedWH_of_isCompleteBranch_univ`,
  `Papers.arxiv_2602_17627.opNorm_dyadicTruncatedWH_le_standardTruncatedWH_of_not_hasNode`:
  DTWH branching definitions, node characterization, complete-branch uniqueness, and node-free
  optimality.
* `Papers.arxiv_2602_17627.HasNodeAtLevelOn`,
  `Papers.arxiv_2602_17627.IsCompleteAboveNodeOn`,
  `Papers.arxiv_2602_17627.OneNodeConjecture`,
  `Papers.arxiv_2602_17627.dyadicBlock`,
  `Papers.arxiv_2602_17627.exists_deepest_node`,
  `Papers.arxiv_2602_17627.orthogonal_of_ne_dyadicBlock_of_ge_level`,
  `Papers.arxiv_2602_17627.inner_below_above_node_eq_of_ge_level`:
  Conjecture 6 and the structural dyadic-block lemmas of Proposition 7.

## Source correspondence

* `\label{def:standard_truncation}` (i): `standardTruncatedExp`, `standardTruncatedWH`,
  `standardTruncatedExp_zero`, `standardTruncatedExp_one`, `standardTruncatedExp_of_pow_le`,
  `standardTruncatedExp_of_pow_sub_one_le`, `standardTruncatedWH_eq_first_neg`,
  `standardTruncatedWH_nonneg`, `isSymm_standardTruncatedWH`, `one_le_opNorm_standardTruncatedWH`.
* `\label{def:branch}`: `IsBranch`, `IsCompleteBranch`, `IsBifurcated`, `HasNodeAtLevel`,
  `hasNodeAtLevel_iff`, `isCompleteBranch_standardTruncatedExp_univ`,
  `not_hasNodeAtLevel_standardTruncatedExp`,
  `exists_xorFin_eq_standardTruncatedExp_of_isCompleteBranch_univ`,
  `opNorm_dyadicTruncatedWH_eq_standardTruncatedWH_of_isCompleteBranch_univ`.
* `\label{claim:one_node}`: `HasNodeAtLevelOn`, `IsCompleteAboveNodeOn`, `OneNodeConjecture`.
* `\label{prop:strong_dyad}`: `dyadicBlock`, `exists_deepest_node`,
  `orthogonal_of_ne_dyadicBlock_of_ge_level`, `inner_below_above_node_eq_of_ge_level`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology WithLp
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2602_17627

/-! ### Section 3.1: Standard Truncation $W_N^{\mathrm{opt}}$ -/

/-- Dyadic exponent map of the standard truncation `W_N^{opt}`:
`0 ↦ N` and `j ↦ N - 1 - ⌊log₂ j⌋` for `0 < j < 2^N`. -/
def standardTruncatedExp (N : ℕ) (j : Fin (2 ^ N)) : Fin (N + 1) :=
  ⟨if j.val = 0 then N else N - 1 - Nat.log 2 j.val, by split_ifs <;> omega⟩

/-- Unfolding lemma for `standardTruncatedExp`. -/
theorem standardTruncatedExp_def (N : ℕ) (j : Fin (2 ^ N)) :
    standardTruncatedExp N j =
      ⟨if j.val = 0 then N else N - 1 - Nat.log 2 j.val, by split_ifs <;> omega⟩ := by
  rw [standardTruncatedExp]

/-- Column `0` of `W_N^{opt}` has truncation exponent `N` (full length `2^N`). -/
@[simp, grind =]
theorem standardTruncatedExp_zero (N : ℕ) :
    (standardTruncatedExp N 0).val = N := by simp [standardTruncatedExp]

/-- Column `1` of `W_N^{opt}` has truncation exponent `N - 1` (length `2^{N-1}`) for `1 ≤ N`. -/
theorem standardTruncatedExp_one {N : ℕ} (_hN : 1 ≤ N) :
    (standardTruncatedExp N ⟨1, Nat.one_lt_two_pow (by omega)⟩).val = N - 1 := by
  simp [standardTruncatedExp]

/-- For `2^k ≤ j < 2^{k+1}`, the standard truncation exponent of column `j` is `N - 1 - k`. -/
theorem standardTruncatedExp_of_pow_le {N k : ℕ} {j : Fin (2 ^ N)}
    (hlo : 2 ^ k ≤ j.val) (hhi : j.val < 2 ^ (k + 1)) :
    (standardTruncatedExp N j).val = N - 1 - k := by
  have hj_pos : 0 < j.val := lt_of_lt_of_le (Nat.two_pow_pos k) hlo
  simp [standardTruncatedExp, Nat.ne_of_gt hj_pos, (Nat.log_eq_iff (by omega)).mpr ⟨hlo, hhi⟩]

/-- For `1 ≤ K ≤ N` and `2^{K-1} ≤ j < 2^K`, the standard truncation exponent is `N - K`. -/
theorem standardTruncatedExp_of_pow_sub_one_le {N K : ℕ} (hK1 : 1 ≤ K) {j : Fin (2 ^ N)}
    (hlo : 2 ^ (K - 1) ≤ j.val) (hhi : j.val < 2 ^ K) :
    (standardTruncatedExp N j).val = N - K := by
  have hhi' : j.val < 2 ^ (K - 1 + 1) := by rwa [Nat.sub_add_cancel hK1]
  rw [standardTruncatedExp_of_pow_le hlo hhi']; omega

/-- The `2^N × 2^N` standard truncated Walsh–Hadamard matrix `W_N^{opt}`. -/
noncomputable def standardTruncatedWH (N : ℕ) : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ :=
  dyadicTruncatedWH N (standardTruncatedExp N)

/-- Unfolding lemma for `standardTruncatedWH`. -/
theorem standardTruncatedWH_def (N : ℕ) :
    standardTruncatedWH N = dyadicTruncatedWH N (standardTruncatedExp N) := by
  rw [standardTruncatedWH]

/-- Entrywise evaluation of `standardTruncatedWH`. -/
@[simp, grind =]
theorem standardTruncatedWH_apply (N : ℕ) (n j : Fin (2 ^ N)) :
    standardTruncatedWH N n j =
      if n.val < 2 ^ (standardTruncatedExp N j).val then walshHadamard N n j else 0 := by
  rw [standardTruncatedWH, dyadicTruncatedWH_apply]

private theorem walshSign_zero_right (N n : ℕ) : walshSign N n 0 = 1 := by
  rw [walshSign_def]; exact Finset.prod_eq_one fun i _ ↦ by simp

/-- Every entry in column `0` of `walshHadamard N` is strictly positive. -/
theorem walshHadamard_pos_of_zero_col (N : ℕ) (n : Fin (2 ^ N)) :
    0 < walshHadamard N n ⟨0, Nat.two_pow_pos N⟩ := by
  rw [walshHadamard_apply, walshSign_zero_right, mul_one]; positivity

/-- For `2^k ≤ j < 2^{k+1}` and `n < 2^{N - k - 1}`, `walshHadamard N n j` is strictly positive. -/
theorem walshHadamard_pos_before_first_neg {N k : ℕ} {j n : Fin (2 ^ N)}
    (hlo : 2 ^ k ≤ j.val) (hhi : j.val < 2 ^ (k + 1)) (hn : n.val < 2 ^ (N - k - 1)) :
    0 < walshHadamard N n j := by
  have hkN : k < N := by
    by_contra hge; have : 2 ^ N ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
  rw [walshHadamard_apply]
  have hsign : walshSign N n.val j.val = 1 := by
    rw [walshSign_def]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hik : i ≤ k
    · have hdiv : n.val / 2 ^ (N - 1 - i) = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hdiv]
    · have hdiv : j.val / 2 ^ i = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hdiv]
  rw [hsign, mul_one]; positivity

/-- For `2^k ≤ j < 2^{k+1}`, row `2^{N - k - 1}` is the first negative entry in column `j` of
`walshHadamard N`. -/
theorem walshHadamard_neg_at_first_neg {N k : ℕ} {j : Fin (2 ^ N)}
    (hlo : 2 ^ k ≤ j.val) (hhi : j.val < 2 ^ (k + 1)) (hn : 2 ^ (N - k - 1) < 2 ^ N) :
    walshHadamard N ⟨2 ^ (N - k - 1), hn⟩ j < 0 := by
  have hkN : k < N := by
    by_contra hge; have : 2 ^ N ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
  rw [walshHadamard_apply]
  have hsign : walshSign N (2 ^ (N - k - 1)) j.val = -1 := by
    rw [walshSign_def, Finset.prod_eq_single k]
    · have hexp : N - 1 - k = N - k - 1 := by omega
      have hndiv : 2 ^ (N - k - 1) / 2 ^ (N - 1 - k) = 1 := by
        rw [hexp, Nat.div_self (Nat.two_pow_pos _)]
      have hjdiv : j.val / 2 ^ k = 1 := by
        refine le_antisymm ?_ (Nat.div_pos hlo (Nat.two_pow_pos k))
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr
          (by rw [← pow_succ']; exact hhi))
      simp [hndiv, hjdiv]
    · intro i _ hik
      by_cases hilt : i < k
      · have hexp : N - k - 1 < N - 1 - i := by omega
        have hdiv : 2 ^ (N - k - 1) / 2 ^ (N - 1 - i) = 0 :=
          Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) hexp)
        simp [hdiv]
      · have hexp : k + 1 ≤ i := by omega
        have hdiv : j.val / 2 ^ i = 0 :=
          Nat.div_eq_of_lt (lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by omega) hexp))
        simp [hdiv]
    · intro hk_mem; exact False.elim (hk_mem (Finset.mem_range.mpr hkN))
  rw [hsign]
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ N)⁻¹.sqrt := by positivity
  linarith

/-- First-negative-entry characterization of `W_N^{opt}` (`\label{def:standard_truncation}` (i)):
column `0` of `WH_N` is strictly positive everywhere, while for `2^k ≤ j < 2^{k+1}`, column `j`
of `WH_N` is strictly positive on rows `< 2^{N - k - 1}` and strictly negative at row
`2^{N - k - 1}`. -/
theorem standardTruncatedWH_eq_first_neg (N : ℕ) (j : Fin (2 ^ N)) :
    (j.val = 0 → ∀ n : Fin (2 ^ N), 0 < walshHadamard N n j) ∧
      ∀ k : ℕ, 2 ^ k ≤ j.val → j.val < 2 ^ (k + 1) →
        (∀ n : Fin (2 ^ N), n.val < 2 ^ (N - k - 1) → 0 < walshHadamard N n j) ∧
          ∃ (hn : 2 ^ (N - k - 1) < 2 ^ N),
            walshHadamard N ⟨2 ^ (N - k - 1), hn⟩ j < 0 := by
  refine ⟨fun hj0 n ↦ ?_, fun k hlo hhi ↦ ?_⟩
  · have hj_eq : j = ⟨0, Nat.two_pow_pos N⟩ := Fin.ext hj0
    rw [hj_eq]; exact walshHadamard_pos_of_zero_col N n
  · have hkN : k < N := by
      by_contra hge
      have hpow : 2 ^ N ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hn : 2 ^ (N - k - 1) < 2 ^ N := Nat.pow_lt_pow_right (by omega) (by omega)
    exact ⟨fun n hlt ↦ walshHadamard_pos_before_first_neg hlo hhi hlt, hn,
      walshHadamard_neg_at_first_neg hlo hhi hn⟩

/-- Every entry of `standardTruncatedWH N` is nonnegative. -/
theorem standardTruncatedWH_nonneg (N : ℕ) (n j : Fin (2 ^ N)) :
    0 ≤ standardTruncatedWH N n j := by
  rw [standardTruncatedWH_apply]
  split_ifs with hlt
  · by_cases hj0 : j.val = 0
    · exact le_of_lt ((standardTruncatedWH_eq_first_neg N j).1 hj0 n)
    · let k := Nat.log 2 j.val
      have hlo : 2 ^ k ≤ j.val := Nat.pow_log_le_self 2 hj0
      have hhi : j.val < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) j.val
      have hexp : (standardTruncatedExp N j).val = N - k - 1 := by
        rw [standardTruncatedExp_of_pow_le hlo hhi]; omega
      rw [hexp] at hlt
      exact le_of_lt (((standardTruncatedWH_eq_first_neg N j).2 k hlo hhi).1 n hlt)
  · exact le_rfl

/-- `standardTruncatedWH N` is symmetric (`(W_N^{opt})ᵀ = W_N^{opt}`). -/
theorem isSymm_standardTruncatedWH (N : ℕ) : (standardTruncatedWH N).IsSymm := by
  ext n j
  simp only [Matrix.transpose_apply, standardTruncatedWH_apply]
  have hsymm : walshHadamard N j n = walshHadamard N n j := by
    simpa [Matrix.transpose_apply] using (congrFun (congrFun (transpose_walshHadamard N) j) n).symm
  have hcond : j.val < 2 ^ (standardTruncatedExp N n).val ↔
      n.val < 2 ^ (standardTruncatedExp N j).val := by
    by_cases hn0 : n.val = 0 <;> by_cases hj0 : j.val = 0
    · simp [hn0, hj0]
    · have hn_eq : n = 0 := Fin.ext (by simp [hn0])
      rw [hn_eq, standardTruncatedExp_zero]; exact iff_of_true j.isLt (Nat.two_pow_pos _)
    · have hj_eq : j = 0 := Fin.ext (by simp [hj0])
      rw [hj_eq, standardTruncatedExp_zero]; exact iff_of_true (Nat.two_pow_pos _) n.isLt
    · let a := Nat.log 2 n.val
      let b := Nat.log 2 j.val
      have ha_lo : 2 ^ a ≤ n.val := Nat.pow_log_le_self 2 hn0
      have ha_hi : n.val < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by omega) n.val
      have hb_lo : 2 ^ b ≤ j.val := Nat.pow_log_le_self 2 hj0
      have hb_hi : j.val < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by omega) j.val
      have haN : a < N := by
        by_contra hge; have : 2 ^ N ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega); omega
      have hbN : b < N := by
        by_contra hge; have : 2 ^ N ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega); omega
      rw [standardTruncatedExp_of_pow_le ha_lo ha_hi, standardTruncatedExp_of_pow_le hb_lo hb_hi]
      constructor
      · intro hlt
        have hblt : b < N - 1 - a := by
          by_contra hge
          have : 2 ^ (N - 1 - a) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega); omega
        exact lt_of_lt_of_le ha_hi (Nat.pow_le_pow_right (by omega) (by omega))
      · intro hlt
        have halt : a < N - 1 - b := by
          by_contra hge
          have : 2 ^ (N - 1 - b) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega); omega
        exact lt_of_lt_of_le hb_hi (Nat.pow_le_pow_right (by omega) (by omega))
  rw [hsymm]
  by_cases h1 : j.val < 2 ^ (standardTruncatedExp N n).val
  · simp [h1, hcond.mp h1]
  · simp [h1, mt hcond.mpr h1]

/-- The transpose of `standardTruncatedWH N` equals `standardTruncatedWH N`. -/
@[simp, grind =]
theorem transpose_standardTruncatedWH (N : ℕ) :
    (standardTruncatedWH N)ᵀ = standardTruncatedWH N :=
  isSymm_standardTruncatedWH N

/-- The Euclidean operator norm of `standardTruncatedWH N` is at least `1`. -/
theorem one_le_opNorm_standardTruncatedWH (N : ℕ) : 1 ≤ ‖standardTruncatedWH N‖ := by
  let e₀ : EuclideanSpace ℝ (Fin (2 ^ N)) :=
    WithLp.toLp 2 (fun j ↦ if j.val = 0 then (1 : ℝ) else 0)
  have he₀_norm : ‖e₀‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (0 : Fin (2 ^ N))]
    · simp [e₀]
    · intro j _ hj; simp [e₀, hj]
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  have hcol0 : ∀ n : Fin (2 ^ N),
      (standardTruncatedWH N *ᵥ e₀.ofLp) n = ((2 : ℝ) ^ N)⁻¹.sqrt := fun n ↦ by
    simp only [Matrix.mulVec, dotProduct, e₀]
    rw [Finset.sum_eq_single (0 : Fin (2 ^ N))]
    · have hnlt : n.val < 2 ^ (standardTruncatedExp N 0).val := by
        rw [standardTruncatedExp_zero]; exact n.isLt
      rw [standardTruncatedWH_apply, ite_eq_left hnlt, walshHadamard_apply, Fin.val_zero,
        walshSign_zero_right]
      simp
    · intro j _ hj; simp [hj]
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  have himg_norm : ‖WithLp.toLp 2 (standardTruncatedWH N *ᵥ e₀.ofLp)‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ n : Fin (2 ^ N),
          ‖WithLp.toLp 2 (standardTruncatedWH N *ᵥ e₀.ofLp) n‖ ^ 2 = ((2 : ℝ) ^ N)⁻¹ := fun n ↦ by
        change |(standardTruncatedWH N *ᵥ e₀.ofLp) n| ^ 2 = ((2 : ℝ) ^ N)⁻¹
        rw [hcol0 n, sq_abs, Real.sq_sqrt (by positivity)]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_inv_cancel₀ (by positivity), one_pow]
  calc (1 : ℝ) = ‖WithLp.toLp 2 (standardTruncatedWH N *ᵥ e₀.ofLp)‖ := himg_norm.symm
    _ ≤ ‖standardTruncatedWH N‖ * ‖e₀‖ := (standardTruncatedWH N).l2_opNorm_mulVec e₀
    _ = ‖standardTruncatedWH N‖ := by rw [he₀_norm, mul_one]

/-! ### Section 3.2: Branches, Completeness, Bifurcation, and Nodes -/

/-- A subset `S` of columns of a DTWH matrix `dyadicTruncatedWH N r` is a *branch* if every pair
of columns in `S` has nonzero inner product. -/
def IsBranch (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1)) (S : Finset (Fin (2 ^ N))) : Prop :=
  ∀ j ∈ S, ∀ k ∈ S,
    (fun n ↦ dyadicTruncatedWH N r n j) ⬝ᵥ (fun n ↦ dyadicTruncatedWH N r n k) ≠ 0

/-- Unfolding lemma for `IsBranch`. -/
theorem isBranch_def (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1)) (S : Finset (Fin (2 ^ N))) :
    IsBranch N r S ↔
      ∀ j ∈ S, ∀ k ∈ S,
        (fun n ↦ dyadicTruncatedWH N r n j) ⬝ᵥ (fun n ↦ dyadicTruncatedWH N r n k) ≠ 0 := by
  rw [IsBranch]

/-- Dyadic-block characterization of `IsBranch`. -/
theorem isBranch_iff_div (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1)) (S : Finset (Fin (2 ^ N))) :
    IsBranch N r S ↔
      ∀ j ∈ S, ∀ k ∈ S,
        j.val / 2 ^ (N - min (r j).val (r k).val) =
          k.val / 2 ^ (N - min (r j).val (r k).val) := by
  simp only [isBranch_def, dyadicTruncatedWH_col_dotProduct_ne_zero_iff]

/-- A branch `S` of `dyadicTruncatedWH N r` is *complete* if no column `j ∈ S` can have its
exponent `r j` strictly increased without becoming orthogonal to at least one column in `S`. -/
def IsCompleteBranch (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1))
    (S : Finset (Fin (2 ^ N))) : Prop :=
  IsBranch N r S ∧
    ∀ j ∈ S, ∀ r' : Fin (N + 1), (r j).val < r'.val →
      ∃ k ∈ S,
        (fun n ↦ dyadicTruncatedWH N (Function.update r j r') n j) ⬝ᵥ
          (fun n ↦ dyadicTruncatedWH N (Function.update r j r') n k) = 0

/-- Unfolding lemma for `IsCompleteBranch`. -/
theorem isCompleteBranch_def (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1))
    (S : Finset (Fin (2 ^ N))) :
    IsCompleteBranch N r S ↔
      IsBranch N r S ∧
        ∀ j ∈ S, ∀ r' : Fin (N + 1), (r j).val < r'.val →
          ∃ k ∈ S,
            (fun n ↦ dyadicTruncatedWH N (Function.update r j r') n j) ⬝ᵥ
              (fun n ↦ dyadicTruncatedWH N (Function.update r j r') n k) = 0 := by
  rw [IsCompleteBranch]

/-- A subset `S` of columns of `dyadicTruncatedWH N r` is *bifurcated* if it does not form a
branch. -/
def IsBifurcated (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1)) (S : Finset (Fin (2 ^ N))) : Prop :=
  ¬ IsBranch N r S

/-- Unfolding lemma for `IsBifurcated`. -/
theorem isBifurcated_def (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1)) (S : Finset (Fin (2 ^ N))) :
    IsBifurcated N r S ↔ ¬ IsBranch N r S := by
  rw [IsBifurcated]

/-- `r` has a *node at level `L`* if there exist orthogonal columns `g_j, g_k` with
`2^L < min (2^{r j}) (2^{r k})` that agree on all rows `n < 2^L` and differ at row `2^L`. -/
def HasNodeAtLevel (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1)) (L : ℕ) : Prop :=
  ∃ j k : Fin (2 ^ N),
    2 ^ L < min (2 ^ (r j).val) (2 ^ (r k).val) ∧
    (fun n ↦ dyadicTruncatedWH N r n j) ⬝ᵥ (fun n ↦ dyadicTruncatedWH N r n k) = 0 ∧
    (∀ n : Fin (2 ^ N), n.val < 2 ^ L → dyadicTruncatedWH N r n j = dyadicTruncatedWH N r n k) ∧
    ∃ (hL : 2 ^ L < 2 ^ N),
      dyadicTruncatedWH N r ⟨2 ^ L, hL⟩ j ≠ dyadicTruncatedWH N r ⟨2 ^ L, hL⟩ k

/-- Unfolding lemma for `HasNodeAtLevel`. -/
theorem hasNodeAtLevel_def (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1)) (L : ℕ) :
    HasNodeAtLevel N r L ↔
      ∃ j k : Fin (2 ^ N),
        2 ^ L < min (2 ^ (r j).val) (2 ^ (r k).val) ∧
        (fun n ↦ dyadicTruncatedWH N r n j) ⬝ᵥ (fun n ↦ dyadicTruncatedWH N r n k) = 0 ∧
        (∀ n : Fin (2 ^ N), n.val < 2 ^ L →
          dyadicTruncatedWH N r n j = dyadicTruncatedWH N r n k) ∧
        ∃ (hL : 2 ^ L < 2 ^ N),
          dyadicTruncatedWH N r ⟨2 ^ L, hL⟩ j ≠ dyadicTruncatedWH N r ⟨2 ^ L, hL⟩ k := by
  rw [HasNodeAtLevel]

private theorem walshSign_succ_two_pow (L a : ℕ) :
    walshSign (L + 1) (2 ^ L) a = (-1 : ℝ) ^ (a % 2) := by
  rw [walshSign_def, Finset.prod_range_succ']
  have hexp0 : L + 1 - 1 - 0 = L := by omega
  rw [hexp0, Nat.div_self (Nat.two_pow_pos L), pow_zero, Nat.div_one, mul_comm]
  have hrest : ∏ i ∈ Finset.range L,
      ((-1 : ℝ) ^ (2 ^ L / 2 ^ (L + 1 - 1 - (i + 1)))) ^ ((a / 2 ^ (i + 1)) % 2) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hexpi : L + 1 - 1 - (i + 1) = L - (i + 1) := by omega
    have hpow : 2 ^ L = 2 ^ (L - (i + 1)) * (2 ^ i * 2) := by
      rw [← mul_assoc, ← pow_add, ← pow_succ]; congr 1; omega
    rw [hexpi, hpow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), mul_comm, pow_mul,
      show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_pow]
  rw [hrest, mul_one, pow_one]

/-- Dyadic-prefix characterization of `HasNodeAtLevel N r L`: a node at level `L` exists if and
only if `L < N` and some pair of columns `j, k` has `L < r j`, `L < r k`, identical level-`L`
blocks `j / 2^{N - L} = k / 2^{N - L}`, and distinct level-`(L + 1)` blocks
`j / 2^{N - (L + 1)} ≠ k / 2^{N - (L + 1)}`. -/
theorem hasNodeAtLevel_iff (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1)) (L : ℕ) :
    HasNodeAtLevel N r L ↔
      L < N ∧ ∃ j k : Fin (2 ^ N),
        L < (r j).val ∧ L < (r k).val ∧
        j.val / 2 ^ (N - L) = k.val / 2 ^ (N - L) ∧
        j.val / 2 ^ (N - (L + 1)) ≠ k.val / 2 ^ (N - (L + 1)) := by
  constructor
  · rintro ⟨j, k, hmin, _, heq_rows, hL2N, hdiff_row⟩
    have hmin_lt : L < (r j).val ∧ L < (r k).val := by
      rw [lt_min_iff] at hmin
      exact ⟨(Nat.pow_lt_pow_iff_right (by omega)).mp hmin.1,
        (Nat.pow_lt_pow_iff_right (by omega)).mp hmin.2⟩
    have hLN : L < N := lt_of_lt_of_le hmin_lt.1 (Nat.lt_succ_iff.mp (r j).isLt)
    have hsign_eq : ∀ n < 2 ^ L,
        walshSign L (j.val / 2 ^ (N - L)) n = walshSign L (k.val / 2 ^ (N - L)) n := by
      intro n hn
      have hnN : n < 2 ^ N := lt_trans hn hL2N
      have hrow := heq_rows ⟨n, hnN⟩ hn
      simp only [dyadicTruncatedWH_apply, lt_trans hn (lt_min_iff.mp hmin).1,
        lt_trans hn (lt_min_iff.mp hmin).2, ↓reduceIte, walshHadamard_apply] at hrow
      have hsqrt : ((2 : ℝ) ^ N)⁻¹.sqrt ≠ 0 := by positivity
      have hs := mul_left_cancel₀ hsqrt hrow
      rw [walshSign_prefix hLN.le hn, walshSign_prefix hLN.le hn,
        walshSign_comm L n, walshSign_comm L n] at hs
      exact hs
    have hj_divL : j.val / 2 ^ (N - L) < 2 ^ L := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, show L + (N - L) = N by omega]
      exact j.isLt
    have hk_divL : k.val / 2 ^ (N - L) < 2 ^ L := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, show L + (N - L) = N by omega]
      exact k.isLt
    have hdivL : j.val / 2 ^ (N - L) = k.val / 2 ^ (N - L) := by
      by_contra hneL
      have hsum0 := sum_walshSign_mul L _ _ hj_divL hk_divL
      rw [ite_eq_right hneL] at hsum0
      have hsum_pos : ∑ n ∈ Finset.range (2 ^ L),
          walshSign L (j.val / 2 ^ (N - L)) n * walshSign L (k.val / 2 ^ (N - L)) n =
          (2 : ℝ) ^ L := by
        have hterm : ∀ n ∈ Finset.range (2 ^ L),
            walshSign L (j.val / 2 ^ (N - L)) n * walshSign L (k.val / 2 ^ (N - L)) n = 1 := by
          intro n hn; rw [Finset.mem_range] at hn
          rw [hsign_eq n hn, walshSign_def, ← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun i _ ↦ ?_
          have hsq1 : ((-1 : ℝ) ^ (k.val / 2 ^ (N - L) / 2 ^ (L - 1 - i))) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
          rw [← sq, ← pow_mul, mul_comm _ 2, pow_mul, hsq1, one_pow]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one, Nat.cast_pow, Nat.cast_ofNat]
      rw [hsum_pos] at hsum0
      exact (ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)) hsum0
    have hdivL1 : j.val / 2 ^ (N - (L + 1)) ≠ k.val / 2 ^ (N - (L + 1)) := by
      intro heqL1
      apply hdiff_row
      simp only [dyadicTruncatedWH_apply, (lt_min_iff.mp hmin).1, (lt_min_iff.mp hmin).2,
        ↓reduceIte, walshHadamard_apply]
      have hlt2L : 2 ^ L < 2 ^ (L + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self L)
      rw [walshSign_prefix (Nat.succ_le_of_lt hLN) hlt2L,
        walshSign_prefix (Nat.succ_le_of_lt hLN) hlt2L, heqL1]
    exact ⟨hLN, j, k, hmin_lt.1, hmin_lt.2, hdivL, hdivL1⟩
  · rintro ⟨hLN, j, k, hrj, hrk, hdivL, hdivL1⟩
    have hmin : 2 ^ L < min (2 ^ (r j).val) (2 ^ (r k).val) :=
      lt_min (Nat.pow_lt_pow_right (by omega) hrj) (Nat.pow_lt_pow_right (by omega) hrk)
    have hL2N : 2 ^ L < 2 ^ N := Nat.pow_lt_pow_right (by omega) hLN
    have horth :
        (fun n ↦ dyadicTruncatedWH N r n j) ⬝ᵥ (fun n ↦ dyadicTruncatedWH N r n k) = 0 := by
      by_contra hne0
      have hdivm := (dyadicTruncatedWH_col_dotProduct_ne_zero_iff N r j k).mp hne0
      let m := min (r j).val (r k).val
      have hmL1 : L + 1 ≤ m := by omega
      have hmN : m ≤ N := le_trans (min_le_left _ _) (Nat.lt_succ_iff.mp (r j).isLt)
      have hpow : 2 ^ (N - (L + 1)) = 2 ^ (N - m) * 2 ^ ((N - (L + 1)) - (N - m)) := by
        rw [← pow_add]; congr 1; omega
      apply hdivL1
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdivm]
    have heq_rows : ∀ n : Fin (2 ^ N), n.val < 2 ^ L →
        dyadicTruncatedWH N r n j = dyadicTruncatedWH N r n k := by
      intro n hn
      simp only [dyadicTruncatedWH_apply, lt_trans hn (lt_min_iff.mp hmin).1,
        lt_trans hn (lt_min_iff.mp hmin).2, ↓reduceIte, walshHadamard_apply]
      rw [walshSign_prefix hLN.le hn, walshSign_prefix hLN.le hn, hdivL]
    have hdiff_row :
        dyadicTruncatedWH N r ⟨2 ^ L, hL2N⟩ j ≠ dyadicTruncatedWH N r ⟨2 ^ L, hL2N⟩ k := by
      simp only [dyadicTruncatedWH_apply, (lt_min_iff.mp hmin).1, (lt_min_iff.mp hmin).2,
        ↓reduceIte, walshHadamard_apply]
      intro heq
      have hsqrt : ((2 : ℝ) ^ N)⁻¹.sqrt ≠ 0 := by positivity
      have hs := mul_left_cancel₀ hsqrt heq
      have hlt2L : 2 ^ L < 2 ^ (L + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self L)
      rw [walshSign_prefix (Nat.succ_le_of_lt hLN) hlt2L,
        walshSign_prefix (Nat.succ_le_of_lt hLN) hlt2L,
        walshSign_succ_two_pow, walshSign_succ_two_pow] at hs
      have hab_half :
          (j.val / 2 ^ (N - (L + 1))) / 2 = (k.val / 2 ^ (N - (L + 1))) / 2 := by
        have hpow : 2 ^ (N - L) = 2 ^ (N - (L + 1)) * 2 := by
          rw [← pow_succ]; congr 1; omega
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← hpow]
        exact hdivL
      let a := j.val / 2 ^ (N - (L + 1))
      let b := k.val / 2 ^ (N - (L + 1))
      have hmod : a % 2 = b % 2 := by
        have ha2 : a % 2 < 2 := Nat.mod_lt a (by omega)
        have hb2 : b % 2 < 2 := Nat.mod_lt b (by omega)
        interval_cases h1 : a % 2 <;> interval_cases h2 : b % 2
        · rfl
        · simp at hs; norm_num at hs
        · simp at hs; norm_num at hs
        · rfl
      exact hdivL1 (by omega)
    exact ⟨j, k, hmin, horth, heq_rows, hL2N, hdiff_row⟩

private theorem lt_two_pow_sub_standardTruncatedExp (N : ℕ) (j : Fin (2 ^ N)) :
    j.val < 2 ^ (N - (standardTruncatedExp N j).val) := by
  by_cases hj0 : j.val = 0
  · simp [hj0]
  · let a := Nat.log 2 j.val
    have ha_lo : 2 ^ a ≤ j.val := Nat.pow_log_le_self 2 hj0
    have ha_hi : j.val < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by omega) j.val
    have haN : a < N := by
      by_contra hge
      have hpow : 2 ^ N ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega); omega
    rw [standardTruncatedExp_of_pow_le ha_lo ha_hi, show N - (N - 1 - a) = a + 1 by omega]
    exact ha_hi

/-- All columns of `standardTruncatedWH N` form a single complete branch on `Finset.univ`. -/
theorem isCompleteBranch_standardTruncatedExp_univ (N : ℕ) :
    IsCompleteBranch N (standardTruncatedExp N) Finset.univ := by
  refine ⟨?_, ?_⟩
  · rw [isBranch_iff_div]
    intro j _ k _
    let m := min (standardTruncatedExp N j).val (standardTruncatedExp N k).val
    have hj_lt : j.val < 2 ^ (N - m) := lt_of_lt_of_le (lt_two_pow_sub_standardTruncatedExp N j)
      (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left (min_le_left _ _) N))
    have hk_lt : k.val < 2 ^ (N - m) := lt_of_lt_of_le (lt_two_pow_sub_standardTruncatedExp N k)
      (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left (min_le_right _ _) N))
    rw [Nat.div_eq_of_lt hj_lt, Nat.div_eq_of_lt hk_lt]
  · intro j _ r' hr'
    have hj0 : j.val ≠ 0 := by
      intro h0
      have hj_eq : j = 0 := Fin.ext (by simp [h0])
      rw [hj_eq, standardTruncatedExp_zero] at hr'; omega
    let a := Nat.log 2 j.val
    have ha_lo : 2 ^ a ≤ j.val := Nat.pow_log_le_self 2 hj0
    have ha_hi : j.val < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by omega) j.val
    have haN : a < N := by
      by_contra hge
      have hpow : 2 ^ N ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega); omega
    rw [standardTruncatedExp_of_pow_le ha_lo ha_hi] at hr'
    let k : Fin (2 ^ N) := ⟨j.val - 2 ^ a, by omega⟩
    refine ⟨k, Finset.mem_univ k, ?_⟩
    have hkj : k ≠ j := by
      intro heq; have hval := congrArg Fin.val heq; dsimp only [k] at hval
      have hpos := Nat.two_pow_pos a; omega
    have hk_lt : k.val < 2 ^ a := by dsimp only [k]; rw [pow_succ] at ha_hi; omega
    have hk_exp : N - a ≤ (standardTruncatedExp N k).val := by
      by_cases hk0 : k.val = 0
      · have hk_eq : k = 0 := Fin.ext (by simp [hk0])
        rw [hk_eq, standardTruncatedExp_zero]; omega
      · let b := Nat.log 2 k.val
        have hb_lo : 2 ^ b ≤ k.val := Nat.pow_log_le_self 2 hk0
        have hb_hi : k.val < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by omega) k.val
        have hba : b < a := by
          by_contra hge
          have hpow : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega); omega
        rw [standardTruncatedExp_of_pow_le hb_lo hb_hi]; omega
    by_contra hne0
    have hdiv := (dyadicTruncatedWH_col_dotProduct_ne_zero_iff N
      (Function.update (standardTruncatedExp N) j r') j k).mp hne0
    simp only [Function.update_self, Function.update_of_ne hkj] at hdiv
    let m' := min r'.val (standardTruncatedExp N k).val
    have hm' : N - a ≤ m' := le_min (by omega) hk_exp
    have hpow : 2 ^ a = 2 ^ (N - m') * 2 ^ (a - (N - m')) := by
      rw [← pow_add]; congr 1; omega
    have hj_diva : j.val / 2 ^ a = 1 := by
      refine le_antisymm ?_ (Nat.div_pos ha_lo (Nat.two_pow_pos a))
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a)).mpr
        (by rw [← pow_succ']; exact ha_hi))
    have hk_diva : k.val / 2 ^ a = 0 := Nat.div_eq_of_lt hk_lt
    have hdiva : j.val / 2 ^ a = k.val / 2 ^ a := by
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]
    omega

/-- `standardTruncatedExp N` has no nodes at any level `L`. -/
theorem not_hasNodeAtLevel_standardTruncatedExp (N L : ℕ) :
    ¬ HasNodeAtLevel N (standardTruncatedExp N) L := by
  rintro ⟨j, k, _, horth, _⟩
  exact (isCompleteBranch_standardTruncatedExp_univ N).1 j (Finset.mem_univ j)
    k (Finset.mem_univ k) horth

private theorem xor_div_two_pow_eq_iff (a b m d : ℕ) :
    (a ^^^ m) / 2 ^ d = (b ^^^ m) / 2 ^ d ↔ a / 2 ^ d = b / 2 ^ d := by
  simp only [Nat.eq_iff_testBit_eq, Nat.testBit_div_two_pow, Nat.testBit_xor]
  refine forall_congr' fun i ↦ ?_
  cases m.testBit (i + d) <;> simp

private theorem div_two_pow_eq_zero_of_xor_div_eq {x y d : ℕ}
    (h : (x ^^^ y) / 2 ^ d = y / 2 ^ d) : x < 2 ^ d := by
  have hzero : x / 2 ^ d = 0 := by
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    have htb := congrArg (·.testBit i) h
    simp only [Nat.testBit_div_two_pow, Nat.testBit_xor] at htb ⊢
    cases hx : x.testBit (i + d) <;> cases hy : y.testBit (i + d) <;> simp_all
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos d)).mp hzero

private theorem le_standardTruncatedExp_of_isBranch {N : ℕ}
    {r : Fin (2 ^ N) → Fin (N + 1)} (hb : IsBranch N r Finset.univ)
    {m : Fin (2 ^ N)} (hm_max : ∀ j : Fin (2 ^ N), (r j).val ≤ (r m).val)
    (j : Fin (2 ^ N)) :
    (r (xorFin N m j)).val ≤ (standardTruncatedExp N j).val := by
  have hbranch := (isBranch_iff_div N r Finset.univ).mp hb
    (xorFin N m j) (Finset.mem_univ _) m (Finset.mem_univ _)
  have hmin : min (r (xorFin N m j)).val (r m).val = (r (xorFin N m j)).val :=
    min_eq_left (hm_max (xorFin N m j))
  rw [hmin, val_xorFin] at hbranch
  have hj_lt : j.val < 2 ^ (N - (r (xorFin N m j)).val) :=
    div_two_pow_eq_zero_of_xor_div_eq hbranch
  by_cases hj0 : j.val = 0
  · have hj_eq : j = 0 := Fin.ext (by simp [hj0])
    rw [hj_eq, standardTruncatedExp_zero]
    have := (r (xorFin N m j)).isLt; omega
  · let a := Nat.log 2 j.val
    have ha_lo : 2 ^ a ≤ j.val := Nat.pow_log_le_self 2 hj0
    have ha_hi : j.val < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by omega) j.val
    have ha_lt : a < N - (r (xorFin N m j)).val := by
      by_contra hge
      have hpow : 2 ^ (N - (r (xorFin N m j)).val) ≤ 2 ^ a :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [standardTruncatedExp_of_pow_le ha_lo ha_hi]
    omega

/-- Every complete single-branch DTWH exponent map on `Finset.univ` is an XOR-permutation of
`standardTruncatedExp N`. -/
theorem exists_xorFin_eq_standardTruncatedExp_of_isCompleteBranch_univ {N : ℕ}
    {r : Fin (2 ^ N) → Fin (N + 1)} (hc : IsCompleteBranch N r Finset.univ) :
    ∃ m : Fin (2 ^ N), (fun j ↦ r (xorFin N m j)) = standardTruncatedExp N := by
  rcases hc with ⟨hb, hcomp⟩
  obtain ⟨m, _, hm_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j ↦ (r j).val) Finset.univ_nonempty
  have hmN : (r m).val = N := by
    by_contra hne
    have hlt : (r m).val < N := by have := (r m).isLt; omega
    let s : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    obtain ⟨k, _, hdot⟩ := hcomp m (Finset.mem_univ m) s hlt
    have hkm : k ≠ m := by
      rintro rfl
      refine (dyadicTruncatedWH_col_dotProduct_ne_zero_iff N
        (Function.update r k s) k k).mpr rfl hdot
    have hbranch := (isBranch_iff_div N r Finset.univ).mp hb
      m (Finset.mem_univ _) k (Finset.mem_univ _)
    have hmin_upd : min (Function.update r m s m).val (Function.update r m s k).val =
        (r k).val := by
      rw [Function.update_self, Function.update_of_ne hkm]
      exact min_eq_right (le_trans (hm_max k (Finset.mem_univ _)) hlt.le)
    have hmin_orig : min (r m).val (r k).val = (r k).val :=
      min_eq_right (hm_max k (Finset.mem_univ _))
    rw [hmin_orig] at hbranch
    refine (dyadicTruncatedWH_col_dotProduct_ne_zero_iff N
      (Function.update r m s) m k).mpr ?_ hdot
    rw [hmin_upd]
    exact hbranch
  refine ⟨m, funext fun j ↦ Fin.ext (le_antisymm ?_ ?_)⟩
  · exact le_standardTruncatedExp_of_isBranch hb (fun x ↦ hm_max x (Finset.mem_univ x)) j
  · by_contra hnot
    have hlt : (r (xorFin N m j)).val < (standardTruncatedExp N j).val := Nat.lt_of_not_le hnot
    let xj := xorFin N m j
    let s := standardTruncatedExp N j
    obtain ⟨k, _, hdot⟩ := hcomp xj (Finset.mem_univ xj) s hlt
    have hkxj : k ≠ xj := by
      intro h; rw [h] at hdot
      exact (dyadicTruncatedWH_col_dotProduct_ne_zero_iff N
        (Function.update r xj s) xj xj).mpr rfl hdot
    let l := xorFin N m k
    have hk_eq : k = xorFin N m l := (xorFin_xorFin N m k).symm
    have hle_l : (r (xorFin N m l)).val ≤ (standardTruncatedExp N l).val :=
      le_standardTruncatedExp_of_isBranch hb (fun x ↦ hm_max x (Finset.mem_univ x)) l
    let r' := Function.update r xj s
    have hr'xj : r' xj = s := Function.update_self xj s r
    have hr'k : r' k = r (xorFin N m l) := by
      dsimp only [r']; rw [Function.update_of_ne hkxj, hk_eq]
    let m' := min (r' xj).val (r' k).val
    let m_std := min (standardTruncatedExp N j).val (standardTruncatedExp N l).val
    have hm'_le : m' ≤ m_std := by
      dsimp only [m', m_std]; rw [hr'xj, hr'k]
      exact min_le_min le_rfl hle_l
    have hm_std_N : m_std ≤ N :=
      le_trans (min_le_left _ _) (Nat.lt_succ_iff.mp (standardTruncatedExp N j).isLt)
    have hstd_div := (isBranch_iff_div N (standardTruncatedExp N) Finset.univ).mp
      (isCompleteBranch_standardTruncatedExp_univ N).1 j (Finset.mem_univ _) l (Finset.mem_univ _)
    have hjl_div : j.val / 2 ^ (N - m') = l.val / 2 ^ (N - m') := by
      have hpow : 2 ^ (N - m') = 2 ^ (N - m_std) * 2 ^ ((N - m') - (N - m_std)) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      exact congrArg (· / 2 ^ ((N - m') - (N - m_std))) hstd_div
    refine (dyadicTruncatedWH_col_dotProduct_ne_zero_iff N r' xj k).mpr ?_ hdot
    change xj.val / 2 ^ (N - m') = k.val / 2 ^ (N - m')
    rw [show xj.val = j.val ^^^ m.val from val_xorFin N m j, hk_eq, val_xorFin,
      xor_div_two_pow_eq_iff]
    exact hjl_div

/-- Every complete single-branch DTWH matrix on `Finset.univ` has the same operator norm as
`standardTruncatedWH N`. -/
theorem opNorm_dyadicTruncatedWH_eq_standardTruncatedWH_of_isCompleteBranch_univ {N : ℕ}
    {r : Fin (2 ^ N) → Fin (N + 1)} (hc : IsCompleteBranch N r Finset.univ) :
    ‖dyadicTruncatedWH N r‖ = ‖standardTruncatedWH N‖ := by
  obtain ⟨m, hm⟩ := exists_xorFin_eq_standardTruncatedExp_of_isCompleteBranch_univ hc
  rw [← opNorm_dyadicTruncatedWH_comp_xorFin N r m, hm, standardTruncatedWH_def]

private theorem opNorm_le_of_nonneg_le {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    ‖A‖ ≤ ‖B‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ ?_
  let absX : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ |x.ofLp j|)
  have habsX_norm : ‖absX‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [absX]
  have hvec_le :
      ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin m))‖ ≤
        ‖(WithLp.toLp 2 (B *ᵥ absX.ofLp) : EuclideanSpace ℝ (Fin m))‖ := by
    refine (sq_le_sq₀
      (norm_nonneg (WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin m)))
      (norm_nonneg (WithLp.toLp 2 (B *ᵥ absX.ofLp) : EuclideanSpace ℝ (Fin m)))).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
    have hrow_abs : |∑ j : Fin n, A i j * x.ofLp j| ≤ ∑ j : Fin n, B i j * absX.ofLp j := by
      calc |∑ j : Fin n, A i j * x.ofLp j|
          ≤ ∑ j : Fin n, |A i j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, A i j * |x.ofLp j| :=
            Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hA i j)]
        _ ≤ ∑ j : Fin n, B i j * absX.ofLp j :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i j) (abs_nonneg _)
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (le_trans (abs_nonneg _) hrow_abs)).mpr hrow_abs
  change ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin m))‖ ≤ ‖B‖ * ‖x‖
  calc ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin m))‖
      ≤ ‖(WithLp.toLp 2 (B *ᵥ absX.ofLp) : EuclideanSpace ℝ (Fin m))‖ := hvec_le
    _ ≤ ‖B‖ * ‖absX‖ := B.l2_opNorm_mulVec absX
    _ = ‖B‖ * ‖x‖ := by rw [habsX_norm]

/-- Every single-branch DTWH matrix `dyadicTruncatedWH N r` has operator norm at most
`‖standardTruncatedWH N‖`. -/
theorem opNorm_dyadicTruncatedWH_le_standardTruncatedWH_of_isBranch {N : ℕ}
    {r : Fin (2 ^ N) → Fin (N + 1)} (hb : IsBranch N r Finset.univ) :
    ‖dyadicTruncatedWH N r‖ ≤ ‖standardTruncatedWH N‖ := by
  obtain ⟨m, _, hm_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j ↦ (r j).val) Finset.univ_nonempty
  rw [← opNorm_dyadicTruncatedWH_comp_xorFin N r m]
  have hle_exp : ∀ j : Fin (2 ^ N), (r (xorFin N m j)).val ≤ (standardTruncatedExp N j).val :=
    le_standardTruncatedExp_of_isBranch hb (fun x ↦ hm_max x (Finset.mem_univ x))
  refine opNorm_le_of_nonneg_le (fun n j ↦ ?_) (fun n j ↦ ?_)
  · simp only [dyadicTruncatedWH_apply]
    split_ifs with hlt
    · have hlt_std : n.val < 2 ^ (standardTruncatedExp N j).val :=
        lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (hle_exp j))
      have hstd := standardTruncatedWH_nonneg N n j
      simpa [standardTruncatedWH_apply, hlt_std] using hstd
    · exact le_rfl
  · simp only [dyadicTruncatedWH_apply, standardTruncatedWH_apply]
    by_cases h1 : n.val < 2 ^ (r (xorFin N m j)).val
    · have h2 : n.val < 2 ^ (standardTruncatedExp N j).val :=
        lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (hle_exp j))
      rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right h1]
      by_cases h2 : n.val < 2 ^ (standardTruncatedExp N j).val
      · have hstd := standardTruncatedWH_nonneg N n j
        rw [standardTruncatedWH_apply, ite_eq_left h2] at hstd
        rw [ite_eq_left h2]; exact hstd
      · rw [ite_eq_right h2]

/-- Every node-free DTWH matrix is a single branch and hence has operator norm at most
`‖standardTruncatedWH N‖`. -/
theorem opNorm_dyadicTruncatedWH_le_standardTruncatedWH_of_not_hasNode {N : ℕ}
    {r : Fin (2 ^ N) → Fin (N + 1)} (h : ∀ L, ¬ HasNodeAtLevel N r L) :
    ‖dyadicTruncatedWH N r‖ ≤ ‖standardTruncatedWH N‖ := by
  refine opNorm_dyadicTruncatedWH_le_standardTruncatedWH_of_isBranch ?_
  rw [isBranch_iff_div]
  intro j _ k _
  by_contra hne_m
  let m := min (r j).val (r k).val
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    have h0j : j.val / 2 ^ (N - m) = 0 := by
      rw [hm_eq, Nat.sub_zero]; exact Nat.div_eq_of_lt j.isLt
    have h0k : k.val / 2 ^ (N - m) = 0 := by
      rw [hm_eq, Nat.sub_zero]; exact Nat.div_eq_of_lt k.isLt
    exact hne_m (h0j.trans h0k.symm)
  let S : Finset ℕ := (Finset.range m).filter fun L ↦
    j.val / 2 ^ (N - L) = k.val / 2 ^ (N - L)
  have hS_ne : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_pos, ?_⟩⟩
    rw [Nat.sub_zero, Nat.div_eq_of_lt j.isLt, Nat.div_eq_of_lt k.isLt]
  let L := S.max' hS_ne
  have hL_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
  have hLm : L < m := Finset.mem_range.mp hL_mem.1
  have hL1_ne : j.val / 2 ^ (N - (L + 1)) ≠ k.val / 2 ^ (N - (L + 1)) := by
    intro heq
    by_cases hL1m : L + 1 = m
    · rw [hL1m] at heq; exact hne_m heq
    · have hL1_mem : L + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩
      have := Finset.le_max' S (L + 1) hL1_mem
      omega
  have hLN : L < N :=
    lt_of_lt_of_le hLm (le_trans (min_le_left _ _) (Nat.lt_succ_iff.mp (r j).isLt))
  exact h L ((hasNodeAtLevel_iff N r L).mpr ⟨hLN, j, k,
    lt_of_lt_of_le hLm (min_le_left _ _), lt_of_lt_of_le hLm (min_le_right _ _),
    hL_mem.2, hL1_ne⟩)

/-! ### Section 3.3: Conjecture 6 and Structural Block Lemmas -/

/-- `r` has a node at level `L` restricted to the column subset `C`. -/
def HasNodeAtLevelOn (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1))
    (C : Finset (Fin (2 ^ N))) (L : ℕ) : Prop :=
  ∃ j ∈ C, ∃ k ∈ C,
    2 ^ L < min (2 ^ (r j).val) (2 ^ (r k).val) ∧
    (fun n ↦ dyadicTruncatedWH N r n j) ⬝ᵥ (fun n ↦ dyadicTruncatedWH N r n k) = 0 ∧
    (∀ n : Fin (2 ^ N), n.val < 2 ^ L → dyadicTruncatedWH N r n j = dyadicTruncatedWH N r n k) ∧
    ∃ (hL : 2 ^ L < 2 ^ N),
      dyadicTruncatedWH N r ⟨2 ^ L, hL⟩ j ≠ dyadicTruncatedWH N r ⟨2 ^ L, hL⟩ k

/-- Unfolding lemma for `HasNodeAtLevelOn`. -/
theorem hasNodeAtLevelOn_def (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1))
    (C : Finset (Fin (2 ^ N))) (L : ℕ) :
    HasNodeAtLevelOn N r C L ↔
      ∃ j ∈ C, ∃ k ∈ C,
        2 ^ L < min (2 ^ (r j).val) (2 ^ (r k).val) ∧
        (fun n ↦ dyadicTruncatedWH N r n j) ⬝ᵥ (fun n ↦ dyadicTruncatedWH N r n k) = 0 ∧
        (∀ n : Fin (2 ^ N), n.val < 2 ^ L →
          dyadicTruncatedWH N r n j = dyadicTruncatedWH N r n k) ∧
        ∃ (hL : 2 ^ L < 2 ^ N),
          dyadicTruncatedWH N r ⟨2 ^ L, hL⟩ j ≠ dyadicTruncatedWH N r ⟨2 ^ L, hL⟩ k := by
  rw [HasNodeAtLevelOn]

/-- `HasNodeAtLevelOn` on `Finset.univ` is equivalent to `HasNodeAtLevel`. -/
theorem hasNodeAtLevelOn_univ_iff (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1)) (L : ℕ) :
    HasNodeAtLevelOn N r Finset.univ L ↔ HasNodeAtLevel N r L := by
  simp [hasNodeAtLevelOn_def, hasNodeAtLevel_def]

/-- Every maximal branch of `C` strictly above nodal level `L` (`L < (r j).val`, i.e.,
`ℓ(g_j) > 2^L`) is complete. -/
def IsCompleteAboveNodeOn (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1))
    (C : Finset (Fin (2 ^ N))) (L : ℕ) : Prop :=
  let Cabove := C.filter fun j ↦ L < (r j).val
  ∀ B ⊆ Cabove, IsBranch N r B →
    (∀ j ∈ Cabove, j ∉ B → ¬ IsBranch N r (insert j B)) →
    IsCompleteBranch N r B

/-- Unfolding lemma for `IsCompleteAboveNodeOn`. -/
theorem isCompleteAboveNodeOn_def (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1))
    (C : Finset (Fin (2 ^ N))) (L : ℕ) :
    IsCompleteAboveNodeOn N r C L ↔
      let Cabove := C.filter fun j ↦ L < (r j).val
      ∀ B ⊆ Cabove, IsBranch N r B →
        (∀ j ∈ Cabove, j ∉ B → ¬ IsBranch N r (insert j B)) →
        IsCompleteBranch N r B := by
  rw [IsCompleteAboveNodeOn]

/-- **Conjecture 6**: for a column subset `C` of a DTWH matrix having a
unique nodal level `L < N` in which each branch above the node is complete, there exist a maximal
primary branch `B₀` strictly above the node and a modification `r'` agreeing with `r` on `B₀` and
on columns below level `L` (`(r j).val < L`), keeping columns at or above level `L` at or above
level `L`, and uniting all columns at or above level `L` into a single complete branch, such that
`‖W_{r, C}‖ ≤ ‖W_{r', C}‖`. -/
def OneNodeConjecture (N : ℕ) : Prop :=
  ∀ (r : Fin (2 ^ N) → Fin (N + 1)) (C : Finset (Fin (2 ^ N))) (L : ℕ),
    L < N →
    HasNodeAtLevelOn N r C L →
    (∀ L', HasNodeAtLevelOn N r C L' → L' = L) →
    IsCompleteAboveNodeOn N r C L →
    let Cabove := C.filter fun j ↦ L < (r j).val
    ∃ B₀ ⊆ Cabove, IsBranch N r B₀ ∧
      (∀ j ∈ Cabove, j ∉ B₀ → ¬ IsBranch N r (insert j B₀)) ∧
      ∃ r' : Fin (2 ^ N) → Fin (N + 1),
        (∀ j ∈ B₀, r' j = r j) ∧
        (∀ j ∈ C, (r j).val < L → r' j = r j) ∧
        (∀ j ∈ C, L ≤ (r j).val → L ≤ (r' j).val) ∧
        IsCompleteBranch N r' (C.filter fun j ↦ L ≤ (r j).val) ∧
        ‖(dyadicTruncatedWH N r).submatrix id (fun j : C ↦ j.1)‖ ≤
          ‖(dyadicTruncatedWH N r').submatrix id (fun j : C ↦ j.1)‖

/-- Unfolding lemma for `OneNodeConjecture`. -/
theorem oneNodeConjecture_def (N : ℕ) :
    OneNodeConjecture N ↔
      ∀ (r : Fin (2 ^ N) → Fin (N + 1)) (C : Finset (Fin (2 ^ N))) (L : ℕ),
        L < N →
        HasNodeAtLevelOn N r C L →
        (∀ L', HasNodeAtLevelOn N r C L' → L' = L) →
        IsCompleteAboveNodeOn N r C L →
        let Cabove := C.filter fun j ↦ L < (r j).val
        ∃ B₀ ⊆ Cabove, IsBranch N r B₀ ∧
          (∀ j ∈ Cabove, j ∉ B₀ → ¬ IsBranch N r (insert j B₀)) ∧
          ∃ r' : Fin (2 ^ N) → Fin (N + 1),
            (∀ j ∈ B₀, r' j = r j) ∧
            (∀ j ∈ C, (r j).val < L → r' j = r j) ∧
            (∀ j ∈ C, L ≤ (r j).val → L ≤ (r' j).val) ∧
            IsCompleteBranch N r' (C.filter fun j ↦ L ≤ (r j).val) ∧
            ‖(dyadicTruncatedWH N r).submatrix id (fun j : C ↦ j.1)‖ ≤
              ‖(dyadicTruncatedWH N r').submatrix id (fun j : C ↦ j.1)‖ := by
  rw [OneNodeConjecture]

/-- The `b`-th dyadic block of `2^{N - L}` consecutive columns at level `L ≤ N`. -/
def dyadicBlock (N L : ℕ) (b : Fin (2 ^ L)) : Finset (Fin (2 ^ N)) :=
  Finset.univ.filter fun j : Fin (2 ^ N) ↦ j.val / 2 ^ (N - L) = b.val

/-- Unfolding lemma for `dyadicBlock`. -/
theorem dyadicBlock_def (N L : ℕ) (b : Fin (2 ^ L)) :
    dyadicBlock N L b = Finset.univ.filter fun j : Fin (2 ^ N) ↦ j.val / 2 ^ (N - L) = b.val := by
  rw [dyadicBlock]

/-- Membership characterization for `dyadicBlock`. -/
@[simp, grind =]
theorem mem_dyadicBlock_iff (N L : ℕ) (b : Fin (2 ^ L)) (j : Fin (2 ^ N)) :
    j ∈ dyadicBlock N L b ↔ j.val / 2 ^ (N - L) = b.val := by
  simp [dyadicBlock]

/-- Any DTWH matrix with at least one node possesses a deepest nodal level `L < N`. -/
theorem exists_deepest_node {N : ℕ} {r : Fin (2 ^ N) → Fin (N + 1)}
    (hnode : ∃ L, HasNodeAtLevel N r L) :
    ∃ L < N, HasNodeAtLevel N r L ∧ ∀ L', HasNodeAtLevel N r L' → L' ≤ L := by
  classical
  let S : Finset ℕ := (Finset.range N).filter fun L ↦ HasNodeAtLevel N r L
  have hS_ne : S.Nonempty := by
    rcases hnode with ⟨L₀, hL₀⟩
    have hL₀N : L₀ < N := ((hasNodeAtLevel_iff N r L₀).mp hL₀).1
    exact ⟨L₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hL₀N, hL₀⟩⟩
  let L := S.max' hS_ne
  have hL_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
  refine ⟨L, Finset.mem_range.mp hL_mem.1, hL_mem.2, fun L' hL' ↦ ?_⟩
  have hL'N : L' < N := ((hasNodeAtLevel_iff N r L').mp hL').1
  exact Finset.le_max' S L' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hL'N, hL'⟩)

/-- Columns `j, k` in distinct level-`L` dyadic blocks (`j / 2^{N - L} ≠ k / 2^{N - L}`) with
`L ≤ r j` and `L ≤ r k` are orthogonal. -/
theorem orthogonal_of_ne_dyadicBlock_of_ge_level {N L : ℕ}
    {r : Fin (2 ^ N) → Fin (N + 1)} {j k : Fin (2 ^ N)}
    (hj : L ≤ (r j).val) (hk : L ≤ (r k).val)
    (hne : j.val / 2 ^ (N - L) ≠ k.val / 2 ^ (N - L)) :
    (fun n ↦ dyadicTruncatedWH N r n j) ⬝ᵥ (fun n ↦ dyadicTruncatedWH N r n k) = 0 := by
  by_contra hdot
  have hdiv := (dyadicTruncatedWH_col_dotProduct_ne_zero_iff N r j k).mp hdot
  let m := min (r j).val (r k).val
  have hmL : L ≤ m := le_min hj hk
  have hmN : m ≤ N := le_trans (min_le_left _ _) (Nat.lt_succ_iff.mp (r j).isLt)
  have hpow : 2 ^ (N - L) = 2 ^ (N - m) * 2 ^ ((N - L) - (N - m)) := by
    rw [← pow_add]; congr 1; omega
  apply hne
  rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]

/-- Any modification `r'` agreeing with `r` below level `L` and keeping exponents `≥ L` at or above
level `L` preserves all inner products between below-node columns (`(r j₁).val < L`) and at-or-above
node columns (`L ≤ (r j₂).val`). -/
theorem inner_below_above_node_eq_of_ge_level {N L : ℕ}
    {r r' : Fin (2 ^ N) → Fin (N + 1)}
    (hbelow : ∀ j : Fin (2 ^ N), (r j).val < L → r' j = r j)
    (habove : ∀ j : Fin (2 ^ N), L ≤ (r j).val → L ≤ (r' j).val)
    {j₁ j₂ : Fin (2 ^ N)} (hj₁ : (r j₁).val < L) (hj₂ : L ≤ (r j₂).val) :
    (fun n ↦ dyadicTruncatedWH N r' n j₁) ⬝ᵥ (fun n ↦ dyadicTruncatedWH N r' n j₂) =
      (fun n ↦ dyadicTruncatedWH N r n j₁) ⬝ᵥ (fun n ↦ dyadicTruncatedWH N r n j₂) := by
  have hgram' : (fun n ↦ dyadicTruncatedWH N r' n j₁) ⬝ᵥ (fun n ↦ dyadicTruncatedWH N r' n j₂) =
      ((dyadicTruncatedWH N r')ᵀ * dyadicTruncatedWH N r') j₁ j₂ := by
    simp [Matrix.mul_apply, dotProduct]
  have hgram : (fun n ↦ dyadicTruncatedWH N r n j₁) ⬝ᵥ (fun n ↦ dyadicTruncatedWH N r n j₂) =
      ((dyadicTruncatedWH N r)ᵀ * dyadicTruncatedWH N r) j₁ j₂ := by
    simp [Matrix.mul_apply, dotProduct]
  have hr'1 : r' j₁ = r j₁ := hbelow j₁ hj₁
  have hmin' : min (r' j₁).val (r' j₂).val = (r j₁).val := by
    rw [hr'1]; exact min_eq_left (le_trans hj₁.le (habove j₂ hj₂))
  have hmin : min (r j₁).val (r j₂).val = (r j₁).val := min_eq_left (le_trans hj₁.le hj₂)
  have hpow_min' : min ((2 : ℝ) ^ (r' j₁).val) ((2 : ℝ) ^ (r' j₂).val) = (2 : ℝ) ^ (r j₁).val := by
    rw [hr'1]
    exact min_eq_left (pow_le_pow_right₀ (by norm_num) (le_trans hj₁.le (habove j₂ hj₂)))
  have hpow_min : min ((2 : ℝ) ^ (r j₁).val) ((2 : ℝ) ^ (r j₂).val) = (2 : ℝ) ^ (r j₁).val :=
    min_eq_left (pow_le_pow_right₀ (by norm_num) (le_trans hj₁.le hj₂))
  rw [hgram', hgram, gram_dyadicTruncatedWH_apply, gram_dyadicTruncatedWH_apply,
    hmin', hmin, hpow_min', hpow_min]

end Papers.arxiv_2602_17627
