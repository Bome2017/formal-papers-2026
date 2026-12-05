module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sujoy Majumder,
   Nabadwip Sarkar, "Sharp Bohr-Rogosinski radii for Schwarz functions and Euler operators in
   C^n", arXiv:2601.06630v1, https://arxiv.org/abs/2601.06630. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06630.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Convex Combination Bohr--Rogosinski Inequalities and Theorem D

Formalization of Theorem 2.3 (convex-combination Bohr--Rogosinski inequality for holomorphic
functions on the unit polydisc and Schwarz maps in `IsPolydiscSchwarzClass`), its `t = 0`
reduction to the classical Bohr radius `1 / (3n)`, 1D sharpness (`n = 1`), the 1D explicit
convex Bohr--Rogosinski radius (Theorem D), and higher-dimensional non-sharpness (`n ≥ 2`),
from `arXiv:2601.06630v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_06630.convexBohrPoly`: the characteristic polynomial $Q_t(\rho)$.
* `Papers.arxiv_2601_06630.convexBohrRadius`: the root $R_{m,n,t} \in (0, 1]$ of $Q_t$.
* `Papers.arxiv_2601_06630.convexBohrRogosinskiSum_le_one`: Theorem 2.3 on the unit polydisc.
* `Papers.arxiv_2601_06630.convexBohrRadius_zero`, `convexBohrRogosinskiSum_zero`: the `t = 0`
  reduction to the classical Bohr inequality.
* `Papers.arxiv_2601_06630.exists_isPolydiscStrictSchur_one_lt_convexBohrRogosinskiSum_finOne`:
  1D sharpness of `convexBohrRadius m 1 t` for `t ∈ [0, 1)`.
* `Papers.arxiv_2601_06630.convexBohrRadius_one_one`, `theoremD_finOne`,
  `theoremD_sharp_finOne`: Theorem D on the unit disc.
* `Papers.arxiv_2601_06630.not_sharp_convexBohrRadius_of_two_le_dim`: non-sharpness of
  `convexBohrRadius m n t / n` for `n ≥ 2`.
-/

public section

open Filter Finset Metric Set Topology

namespace Papers.arxiv_2601_06630

/-! ### Section 1: Characteristic Polynomial and Radius $R_{m,n,t}$ -/

section CharacteristicPoly

/-- The characteristic polynomial
$Q_t(\rho) = (4t - 3)\rho^{m+1} - (2t - 1)\rho^m + (2t - 3)n^{m-1}\rho + n^{m-1}$
whose minimum positive root defines `convexBohrRadius m n t`. -/
def convexBohrPoly (m n : ℕ) (t ρ : ℝ) : ℝ :=
  (4 * t - 3) * ρ ^ (m + 1) - (2 * t - 1) * ρ ^ m +
    (2 * t - 3) * (n : ℝ) ^ (m - 1) * ρ + (n : ℝ) ^ (m - 1)

/-- Definitional expansion of `convexBohrPoly`. -/
theorem convexBohrPoly_def (m n : ℕ) (t ρ : ℝ) :
    convexBohrPoly m n t ρ =
      (4 * t - 3) * ρ ^ (m + 1) - (2 * t - 1) * ρ ^ m +
        (2 * t - 3) * (n : ℝ) ^ (m - 1) * ρ + (n : ℝ) ^ (m - 1) := by
  rw [convexBohrPoly]

/-- Evaluation lemma for `convexBohrPoly`. -/
@[simp, grind =]
theorem convexBohrPoly_apply (m n : ℕ) (t ρ : ℝ) :
    convexBohrPoly m n t ρ =
      (4 * t - 3) * ρ ^ (m + 1) - (2 * t - 1) * ρ ^ m +
        (2 * t - 3) * (n : ℝ) ^ (m - 1) * ρ + (n : ℝ) ^ (m - 1) := by
  rw [convexBohrPoly]

/-- Value of `convexBohrPoly m n t` at `0` for `1 ≤ m`. -/
theorem convexBohrPoly_at_zero {m n : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    convexBohrPoly m n t 0 = (n : ℝ) ^ (m - 1) := by
  rw [convexBohrPoly_def, zero_pow (Nat.succ_ne_zero m), zero_pow (by omega)]
  ring

/-- Value of `convexBohrPoly m n t` at `1`. -/
theorem convexBohrPoly_at_one (m n : ℕ) (t : ℝ) :
    convexBohrPoly m n t 1 = (2 * t - 2) * (1 + (n : ℝ) ^ (m - 1)) := by
  rw [convexBohrPoly_def, one_pow, one_pow]; ring

/-- Factorization of `convexBohrPoly` at `t = 0`. -/
theorem convexBohrPoly_zero_eq (m n : ℕ) (ρ : ℝ) :
    convexBohrPoly m n 0 ρ = (1 - 3 * ρ) * (ρ ^ m + (n : ℝ) ^ (m - 1)) := by
  rw [convexBohrPoly_def, pow_succ]; ring

/-- Factorization of `convexBohrPoly` at `t = 1`. -/
theorem convexBohrPoly_one_eq (m n : ℕ) (ρ : ℝ) :
    convexBohrPoly m n 1 ρ = (1 - ρ) * ((n : ℝ) ^ (m - 1) - ρ ^ m) := by
  rw [convexBohrPoly_def, pow_succ]; ring

/-- Explicit quadratic form of `convexBohrPoly` for `m = 1` and `n = 1`. -/
theorem convexBohrPoly_finOne_one (t ρ : ℝ) :
    convexBohrPoly 1 1 t ρ = (4 * t - 3) * ρ ^ 2 - 2 * ρ + 1 := by
  rw [convexBohrPoly_def]
  simp only [Nat.reduceAdd, pow_one, Nat.sub_self, pow_zero, Nat.cast_one, mul_one]
  ring

private lemma nat_le_three_pow_pred {m : ℕ} (hm : 1 ≤ m) : (m : ℝ) ≤ (3 : ℝ) ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk1 : (k : ℝ) + 1 ≤ 3 * (k : ℝ) := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hpow : (3 : ℝ) ^ (k + 1 - 1) = 3 * (3 : ℝ) ^ (k - 1) := by
      rw [Nat.add_sub_cancel, ← pow_succ', Nat.sub_add_cancel hk]
    rw [Nat.cast_add, Nat.cast_one, hpow]
    exact hk1.trans (by linarith)

private noncomputable def convexBohrPolyDeriv (m n : ℕ) (t ρ : ℝ) : ℝ :=
  (4 * t - 3) * ((m + 1 : ℕ) : ℝ) * ρ ^ m - (2 * t - 1) * (m : ℝ) * ρ ^ (m - 1) +
    (2 * t - 3) * (n : ℝ) ^ (m - 1)

private lemma hasDerivAt_convexBohrPoly (m n : ℕ) (t ρ : ℝ) :
    HasDerivAt (convexBohrPoly m n t) (convexBohrPolyDeriv m n t ρ) ρ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (4 * t - 3) * x ^ (m + 1))
      ((4 * t - 3) * (((m + 1 : ℕ) : ℝ) * ρ ^ m)) ρ := by
    simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (m + 1) ρ).const_mul (4 * t - 3)
  have h2 := (hasDerivAt_pow m ρ).const_mul (2 * t - 1)
  have h3 : HasDerivAt (fun x : ℝ ↦ (2 * t - 3) * (n : ℝ) ^ (m - 1) * x)
      ((2 * t - 3) * (n : ℝ) ^ (m - 1)) ρ := by
    simpa using (hasDerivAt_id ρ).const_mul ((2 * t - 3) * (n : ℝ) ^ (m - 1))
  have h4 := hasDerivAt_const ρ ((n : ℝ) ^ (m - 1))
  have heq : convexBohrPoly m n t = fun x : ℝ ↦
      (4 * t - 3) * x ^ (m + 1) - (2 * t - 1) * x ^ m +
        (2 * t - 3) * (n : ℝ) ^ (m - 1) * x + (n : ℝ) ^ (m - 1) :=
    funext fun x ↦ convexBohrPoly_def m n t x
  rw [heq]
  exact (((h1.sub h2).add h3).add h4).congr_deriv (by dsimp [convexBohrPolyDeriv]; ring)

private lemma convexBohrPolyDeriv_neg {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Ico 0 1) {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) :
    convexBohrPolyDeriv m n t ρ < 0 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (m - 1) := one_le_pow₀ (by exact_mod_cast hn)
  have hpm : ρ ^ m = ρ * ρ ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  let d0 : ℝ :=
    -3 * ((m + 1 : ℕ) : ℝ) * ρ ^ m + (m : ℝ) * ρ ^ (m - 1) - 3 * (n : ℝ) ^ (m - 1)
  let d1 : ℝ :=
    ((m + 1 : ℕ) : ℝ) * ρ ^ m - (m : ℝ) * ρ ^ (m - 1) - (n : ℝ) ^ (m - 1)
  have hdecomp : convexBohrPolyDeriv m n t ρ = (1 - t) * d0 + t * d1 := by
    dsimp [convexBohrPolyDeriv, d0, d1]; ring
  have hd0 : d0 ≤ -2 := by
    by_cases hρ3 : 1 / 3 ≤ ρ
    · have hmul : 3 * ((m + 1 : ℕ) : ℝ) * (1 / 3 : ℝ) ≤ 3 * ((m + 1 : ℕ) : ℝ) * ρ := by gcongr
      have hlin : (m : ℝ) - 3 * ((m + 1 : ℕ) : ℝ) * ρ ≤ 0 := by push_cast at hmul ⊢; linarith
      have hfac : -3 * ((m + 1 : ℕ) : ℝ) * ρ ^ m + (m : ℝ) * ρ ^ (m - 1) =
          ρ ^ (m - 1) * ((m : ℝ) - 3 * ((m + 1 : ℕ) : ℝ) * ρ) := by rw [hpm]; ring
      linarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hρ.1 (m - 1)) hlin]
    · have hterm1 : (m : ℝ) * ρ ^ (m - 1) ≤ 1 := by
        calc (m : ℝ) * ρ ^ (m - 1)
            ≤ (3 : ℝ) ^ (m - 1) * (1 / 3 : ℝ) ^ (m - 1) :=
              mul_le_mul (nat_le_three_pow_pred hm)
                (pow_le_pow_left₀ hρ.1 (lt_of_not_ge hρ3).le (m - 1)) (pow_nonneg hρ.1 _)
                (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * ((m + 1 : ℕ) : ℝ)) (pow_nonneg hρ.1 m)]
  have hd1 : d1 ≤ 0 := by
    have hfac : ((m + 1 : ℕ) : ℝ) * ρ ^ m - (m : ℝ) * ρ ^ (m - 1) =
        ρ ^ (m - 1) * (((m + 1 : ℕ) : ℝ) * ρ - (m : ℝ)) := by rw [hpm]; ring
    have hmul : ((m + 1 : ℕ) : ℝ) * ρ ≤ ((m + 1 : ℕ) : ℝ) * 1 := by gcongr; exact hρ.2
    have hbr : ((m + 1 : ℕ) : ℝ) * ρ - (m : ℝ) ≤ 1 := by push_cast at hmul ⊢; linarith
    have hprod : ρ ^ (m - 1) * (((m + 1 : ℕ) : ℝ) * ρ - (m : ℝ)) ≤ 1 := by
      by_cases hsign : 0 ≤ ((m + 1 : ℕ) : ℝ) * ρ - (m : ℝ)
      · exact (mul_le_mul (pow_le_one₀ hρ.1 hρ.2) hbr hsign zero_le_one).trans_eq (one_mul 1)
      · exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hρ.1 _)
          (le_of_not_ge hsign)).trans zero_le_one
    dsimp [d1]; linarith
  have h1mt : 0 < 1 - t := sub_pos.mpr ht.2
  have hle := add_le_add (mul_le_mul_of_nonneg_left hd0 h1mt.le)
    (mul_le_mul_of_nonneg_left hd1 ht.1)
  rw [hdecomp]
  linarith

/-- For `1 ≤ m`, `1 ≤ n`, and `t ∈ [0, 1)`, `convexBohrPoly m n t` is strictly decreasing on
`[0, 1]`. -/
theorem strictAntiOn_convexBohrPoly {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    StrictAntiOn (convexBohrPoly m n t) (Set.Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (fun ρ _ ↦ (hasDerivAt_convexBohrPoly m n t ρ).continuousAt.continuousWithinAt)
    fun ρ hρ ↦ ?_
  rw [(hasDerivAt_convexBohrPoly m n t ρ).deriv]
  exact convexBohrPolyDeriv_neg hm hn ht (interior_subset hρ)

/-- The convex-combination Bohr--Rogosinski radius $R_{m,n,t}$: the minimum positive root in
`(0, 1]` of `convexBohrPoly m n t ρ = 0` for `t ∈ [0, 1]` (equal to `1` when `t = 1`). -/
noncomputable def convexBohrRadius (m n : ℕ) (t : ℝ) : ℝ :=
  sSup {ρ : ℝ | ρ ∈ Set.Icc 0 1 ∧ 0 ≤ convexBohrPoly m n t ρ}

/-- Definitional expansion of `convexBohrRadius`. -/
theorem convexBohrRadius_def (m n : ℕ) (t : ℝ) :
    convexBohrRadius m n t = sSup {ρ : ℝ | ρ ∈ Set.Icc 0 1 ∧ 0 ≤ convexBohrPoly m n t ρ} := by
  rw [convexBohrRadius]

private lemma exists_root_convexBohrPoly {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    ∃ ρ₀ ∈ Set.Ioo (0 : ℝ) 1, convexBohrPoly m n t ρ₀ = 0 := by
  have hcont : ContinuousOn (convexBohrPoly m n t) (Set.Icc 0 1) :=
    fun ρ _ ↦ (hasDerivAt_convexBohrPoly m n t ρ).continuousAt.continuousWithinAt
  have h0 : 0 < convexBohrPoly m n t 0 := by
    rw [convexBohrPoly_at_zero hm]; exact pow_pos (by exact_mod_cast hn) _
  have h1 : convexBohrPoly m n t 1 < 0 := by
    rw [convexBohrPoly_at_one]
    exact mul_neg_of_neg_of_pos (by linarith [ht.2]) (by positivity)
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_eq⟩ := intermediate_value_Icc' zero_le_one hcont ⟨h1.le, h0.le⟩
  exact ⟨ρ₀, ⟨lt_of_le_of_ne hρ₀_mem.1 (fun h ↦ by subst h; linarith),
    lt_of_le_of_ne hρ₀_mem.2 (fun h ↦ by subst h; linarith)⟩, hρ₀_eq⟩

private lemma convexBohrRadius_eq_root {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Ico 0 1) {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hzero : convexBohrPoly m n t ρ₀ = 0) :
    convexBohrRadius m n t = ρ₀ := by
  have hanti := strictAntiOn_convexBohrPoly hm hn ht
  have hset : {ρ : ℝ | ρ ∈ Set.Icc 0 1 ∧ 0 ≤ convexBohrPoly m n t ρ} = Set.Icc 0 ρ₀ := by
    ext ρ
    constructor
    · rintro ⟨hρ_icc, hnonneg⟩
      refine ⟨hρ_icc.1, ?_⟩
      by_contra hgt
      push Not at hgt
      linarith [hanti ⟨hρ₀.1.le, hρ₀.2.le⟩ hρ_icc hgt]
    · intro hρ_icc
      have hρ1 : ρ ≤ 1 := hρ_icc.2.trans hρ₀.2.le
      refine ⟨⟨hρ_icc.1, hρ1⟩, ?_⟩
      rcases eq_or_lt_of_le hρ_icc.2 with rfl | hlt
      · exact hzero.ge
      · exact hzero.symm.le.trans (hanti ⟨hρ_icc.1, hρ1⟩ ⟨hρ₀.1.le, hρ₀.2.le⟩ hlt).le
  rw [convexBohrRadius_def, hset, csSup_Icc hρ₀.1.le]

/-- At `t = 1`, `convexBohrRadius m n 1 = 1` for `1 ≤ n`. -/
theorem convexBohrRadius_one {m n : ℕ} (hn : 1 ≤ n) :
    convexBohrRadius m n 1 = 1 := by
  have hset : {ρ : ℝ | ρ ∈ Set.Icc 0 1 ∧ 0 ≤ convexBohrPoly m n 1 ρ} = Set.Icc 0 1 := by
    ext ρ
    refine ⟨fun h ↦ h.1, fun hρ ↦ ⟨hρ, ?_⟩⟩
    rw [convexBohrPoly_one_eq]
    exact mul_nonneg (sub_nonneg.mpr hρ.2) (sub_nonneg.mpr
      ((pow_le_one₀ hρ.1 hρ.2).trans (one_le_pow₀ (by exact_mod_cast hn))))
  rw [convexBohrRadius_def, hset, csSup_Icc zero_le_one]

/-- For `1 ≤ m`, `1 ≤ n`, and `t ∈ [0, 1)`, `convexBohrRadius m n t ∈ (0, 1)`. -/
theorem convexBohrRadius_mem_Ioo {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    convexBohrRadius m n t ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨ρ₀, hρ₀, hzero⟩ := exists_root_convexBohrPoly hm hn ht
  rwa [convexBohrRadius_eq_root hm hn ht hρ₀ hzero]

/-- For `1 ≤ m`, `1 ≤ n`, and `t ∈ [0, 1]`, `convexBohrRadius m n t ∈ (0, 1]`. -/
theorem convexBohrRadius_mem_Ioc {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    convexBohrRadius m n t ∈ Set.Ioc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [convexBohrRadius_one hn]; exact ⟨zero_lt_one, le_rfl⟩
  · have hmem := convexBohrRadius_mem_Ioo hm hn ⟨ht.1, ht1⟩; exact ⟨hmem.1, hmem.2.le⟩

/-- `convexBohrRadius m n t` is a root of `convexBohrPoly m n t` for all `t ∈ [0, 1]`. -/
theorem convexBohrPoly_eq_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    convexBohrPoly m n t (convexBohrRadius m n t) = 0 := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [convexBohrRadius_one hn, convexBohrPoly_at_one]; ring
  · obtain ⟨ρ₀, hρ₀, hzero⟩ := exists_root_convexBohrPoly hm hn ⟨ht.1, ht1⟩
    rwa [convexBohrRadius_eq_root hm hn ⟨ht.1, ht1⟩ hρ₀ hzero]

/-- `convexBohrPoly m n t ρ ≥ 0` on `[0, convexBohrRadius m n t]` for `t ∈ [0, 1]`. -/
theorem convexBohrPoly_nonneg_of_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρR : ρ ≤ convexBohrRadius m n t) :
    0 ≤ convexBohrPoly m n t ρ := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [convexBohrRadius_one hn] at hρR
    rw [convexBohrPoly_one_eq]
    exact mul_nonneg (sub_nonneg.mpr hρR) (sub_nonneg.mpr
      ((pow_le_one₀ hρ0 hρR).trans (one_le_pow₀ (by exact_mod_cast hn))))
  · have hR := convexBohrRadius_mem_Ioo hm hn ⟨ht.1, ht1⟩
    have hanti := strictAntiOn_convexBohrPoly hm hn ⟨ht.1, ht1⟩
    have hroot := convexBohrPoly_eq_zero hm hn ht
    rcases eq_or_lt_of_le hρR with rfl | hlt
    · exact hroot.ge
    · exact hroot.symm.le.trans (hanti ⟨hρ0, hρR.trans hR.2.le⟩ ⟨hR.1.le, hR.2.le⟩ hlt).le

/-- `convexBohrPoly m n t ρ < 0` for `ρ ∈ (convexBohrRadius m n t, 1]` when `t ∈ [0, 1)`. -/
theorem convexBohrPoly_neg_of_gt {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Ico 0 1) {ρ : ℝ} (hRρ : convexBohrRadius m n t < ρ)
    (hρ1 : ρ ≤ 1) :
    convexBohrPoly m n t ρ < 0 := by
  have hR := convexBohrRadius_mem_Ioo hm hn ht
  rw [← convexBohrPoly_eq_zero hm hn ⟨ht.1, ht.2.le⟩]
  exact strictAntiOn_convexBohrPoly hm hn ht
    ⟨hR.1.le, hR.2.le⟩ ⟨hR.1.le.trans hRρ.le, hρ1⟩ hRρ

/-- Uniqueness of the root of `convexBohrPoly m n t` in `[0, 1]` for `t ∈ [0, 1]`. -/
theorem eq_convexBohrRadius_of_mem_Icc {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (hzero : convexBohrPoly m n t ρ = 0) :
    ρ = convexBohrRadius m n t := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [convexBohrRadius_one hn]
    by_contra hne
    have hlt : ρ < 1 := lt_of_le_of_ne hρ.2 hne
    have hpos : 0 < convexBohrPoly m n 1 ρ := by
      rw [convexBohrPoly_one_eq]
      exact mul_pos (sub_pos.mpr hlt) (sub_pos.mpr
        ((pow_lt_one₀ hρ.1 hlt (by omega)).trans_le (one_le_pow₀ (by exact_mod_cast hn))))
    linarith
  · have hR := convexBohrRadius_mem_Ioo hm hn ⟨ht.1, ht1⟩
    have hanti := strictAntiOn_convexBohrPoly hm hn ⟨ht.1, ht1⟩
    have hroot := convexBohrPoly_eq_zero hm hn ht
    rcases lt_trichotomy ρ (convexBohrRadius m n t) with hlt | heq | hgt
    · linarith [hanti hρ ⟨hR.1.le, hR.2.le⟩ hlt]
    · exact heq
    · linarith [hanti ⟨hR.1.le, hR.2.le⟩ hρ hgt]

/-- Minimality among positive roots: `convexBohrRadius m n t` is the minimum positive root of
`convexBohrPoly m n t ρ = 0` on `(0, ∞)`. -/
theorem convexBohrRadius_le_of_pos_of_poly_eq_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hzero : convexBohrPoly m n t ρ = 0) :
    convexBohrRadius m n t ≤ ρ := by
  by_cases hρ1 : ρ ≤ 1
  · exact (eq_convexBohrRadius_of_mem_Icc hm hn ht ⟨hρ.le, hρ1⟩ hzero).ge
  · linarith [(convexBohrRadius_mem_Ioc hm hn ht).2, not_le.mp hρ1]

end CharacteristicPoly

/-! ### Section 2: Theorem 2.3 and the $t = 0$ Reduction -/

section MainTheorem

private lemma mobius_bound_mono {a₀ u v : ℝ} (ha₀ : a₀ ∈ Set.Icc 0 1) (hu : 0 ≤ u)
    (huv : u ≤ v) :
    (a₀ + u) / (1 + a₀ * u) ≤ (a₀ + v) / (1 + a₀ * v) := by
  have ha0 : 0 ≤ a₀ := ha₀.1
  have hv : 0 ≤ v := hu.trans huv
  have hd1 : 0 < 1 + a₀ * u := by positivity
  have hd2 : 0 < 1 + a₀ * v := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hdiff : (a₀ + v) * (1 + a₀ * u) - (a₀ + u) * (1 + a₀ * v) = (1 - a₀ ^ 2) * (v - u) := by
    ring
  linarith [mul_nonneg (by nlinarith [ha₀.1, ha₀.2] : 0 ≤ 1 - a₀ ^ 2) (sub_nonneg.mpr huv)]

private lemma convexBohrCombo_le_one {n m' n' : ℕ} (hm' : 1 ≤ m') (hn' : 1 ≤ n')
    {t r : ℝ} (ht : t ∈ Set.Icc 0 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hnr : (n' : ℝ) * r < 1) {f : (Fin n → ℂ) → ℂ} (hf : Complex.IsPolydiscSchur n f)
    {ω : (Fin n → ℂ) → (Fin n → ℂ)} {z : Fin n → ℂ}
    (hωz : ω z ∈ ball (0 : Fin n → ℂ) 1) (hω_le : ‖ω z‖ ≤ (n' : ℝ) * r ^ m')
    (hbs : bohrSum f z ≤ ‖f 0‖ + (1 - ‖f 0‖ ^ 2) * ((n' : ℝ) * r) / (1 - (n' : ℝ) * r))
    (hpoly : 0 ≤ convexBohrPoly m' n' t ((n' : ℝ) * r)) :
    convexBohrRogosinskiSum f ω t z ≤ 1 := by
  let x : ℝ := ‖f 0‖
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨norm_nonneg _, hf.norm_apply_zero_le_one⟩
  have hfω : ‖f (ω z)‖ ≤ ((n' : ℝ) * r ^ m' + x) / (1 + (n' : ℝ) * r ^ m' * x) := by
    have hmono := mobius_bound_mono hx (norm_nonneg _) hω_le
    refine (hf.norm_le_add_div_one_add_mul hωz).trans ?_
    simpa [x, add_comm, mul_comm, mul_left_comm, mul_assoc] using hmono
  have hcomb : convexBohrRogosinskiSum f ω t z ≤
      t * (((n' : ℝ) * r ^ m' + x) / (1 + (n' : ℝ) * r ^ m' * x)) +
        (1 - t) * (x + (1 - x ^ 2) * ((n' : ℝ) * r) / (1 - (n' : ℝ) * r)) := by
    rw [convexBohrRogosinskiSum_def]
    exact add_le_add (mul_le_mul_of_nonneg_left hfω ht.1)
      (mul_le_mul_of_nonneg_left hbs (sub_nonneg.mpr ht.2))
  have hm1 : m' = (m' - 1) + 1 := (Nat.sub_add_cancel hm').symm
  let nR : ℝ := (n' : ℝ)
  let q1 : ℝ :=
    (4 * t - 3) * nR ^ 2 * r * r ^ m' - (2 * t - 1) * nR * r ^ m' + (2 * t - 3) * nR * r + 1
  have hnq : nR ^ (m' - 1) * q1 = convexBohrPoly m' n' t (nR * r) := by
    rw [convexBohrPoly_def]
    have hpow_m : nR ^ m' = nR ^ (m' - 1) * nR := by conv_lhs => rw [hm1, pow_succ]
    have hpow_m1 : (nR * r) ^ (m' + 1) = nR ^ (m' - 1) * nR ^ 2 * r * r ^ m' := by
      rw [mul_pow, pow_succ nR m', pow_succ r m', hpow_m]; ring
    have hpow_m0 : (nR * r) ^ m' = nR ^ (m' - 1) * nR * r ^ m' := by rw [mul_pow, hpow_m]
    dsimp [q1, nR]; rw [hpow_m1, hpow_m0]; ring
  have hnpos : 0 < (n' : ℝ) ^ (m' - 1) := pow_pos (by exact_mod_cast hn') _
  have hq1 : 0 ≤ q1 :=
    nonneg_of_mul_nonneg_right (hnq.symm ▸ hpoly) (by simpa [nR] using hnpos)
  have hrm : r ^ m' ≤ r := by
    conv_rhs => rw [← pow_one r]
    exact pow_le_pow_of_le_one hr0 hr1 hm'
  have hx0 : 0 ≤ x := hx.1
  have h1 : 0 ≤ nR := Nat.cast_nonneg n'
  have hrm0 : 0 ≤ r ^ m' := pow_nonneg hr0 m'
  have h4 : 0 ≤ nR * r * r ^ m' * x + 3 * nR * r * r ^ m' + (r - r ^ m') := by
    linarith [mul_nonneg (mul_nonneg (mul_nonneg h1 hr0) hrm0) hx0,
      mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * nR) hr0) hrm0, sub_nonneg.mpr hrm]
  have hα :
      (1 - nR * r) * (t * (nR * r ^ m' + x) - (1 + nR * r ^ m' * x)) +
        (1 - t) * (1 + nR * r ^ m' * x) * (x * (1 - nR * r) + (1 - x ^ 2) * (nR * r)) ≤ 0 := by
    rw [show (1 - nR * r) * (t * (nR * r ^ m' + x) - (1 + nR * r ^ m' * x)) +
        (1 - t) * (1 + nR * r ^ m' * x) * (x * (1 - nR * r) + (1 - x ^ 2) * (nR * r)) =
      -(1 - x) * (q1 + nR * (1 - t) * (1 - x) *
        (nR * r * r ^ m' * x + 3 * nR * r * r ^ m' + (r - r ^ m'))) from by dsimp [q1]; ring]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hx.2))
      (add_nonneg hq1 (mul_nonneg (mul_nonneg (mul_nonneg h1 (sub_nonneg.mpr ht.2))
        (sub_nonneg.mpr hx.2)) h4))
  have hd1 : 0 < 1 + nR * r ^ m' * x := by positivity
  have hd2 : 0 < 1 - nR * r := sub_pos.mpr hnr
  have hid :
      t * ((nR * r ^ m' + x) / (1 + nR * r ^ m' * x)) +
        (1 - t) * (x + (1 - x ^ 2) * (nR * r) / (1 - nR * r)) - 1 =
      ((1 - nR * r) * (t * (nR * r ^ m' + x) - (1 + nR * r ^ m' * x)) +
        (1 - t) * (1 + nR * r ^ m' * x) * (x * (1 - nR * r) + (1 - x ^ 2) * (nR * r))) /
        ((1 + nR * r ^ m' * x) * (1 - nR * r)) := by
    field_simp [hd1.ne', hd2.ne']; ring
  exact hcomb.trans (sub_nonpos.mp (hid ▸ div_nonpos_of_nonpos_of_nonneg hα (mul_pos hd1 hd2).le))

/-- **Theorem 2.3 (Convex-combination Bohr--Rogosinski inequality)**: for `1 ≤ m`, `1 ≤ n`,
`t ∈ [0, 1]`, `f ∈ IsPolydiscSchur n`, `ω ∈ IsPolydiscSchwarzClass n m`, and `z ∈ ball 0 1`
satisfying `(n : ℝ) * ‖z‖ ≤ convexBohrRadius m n t`, we have
`convexBohrRogosinskiSum f ω t z ≤ 1`. -/
theorem convexBohrRogosinskiSum_le_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) {f : (Fin n → ℂ) → ℂ} (hf : Complex.IsPolydiscSchur n f)
    {ω : (Fin n → ℂ) → (Fin n → ℂ)} (hω : IsPolydiscSchwarzClass n m ω)
    {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1)
    (hr : (n : ℝ) * ‖z‖ ≤ convexBohrRadius m n t) :
    convexBohrRogosinskiSum f ω t z ≤ 1 := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [convexBohrRogosinskiSum_def, sub_self, zero_mul, add_zero, one_mul]
    exact hf.norm_le_one (hω.mapsTo_ball hm hz)
  · have hnr_lt : (n : ℝ) * ‖z‖ < 1 :=
      hr.trans_lt (convexBohrRadius_mem_Ioo hm hn ⟨ht.1, ht1⟩).2
    have hω_norm : ‖ω z‖ ≤ (n : ℝ) * ‖z‖ ^ m :=
      (hω.norm_le_pow hz).trans
        (le_mul_of_one_le_left (pow_nonneg (norm_nonneg z) m) (by exact_mod_cast hn))
    exact convexBohrCombo_le_one hm hn ht (norm_nonneg z) (mem_ball_zero_iff.mp hz).le hnr_lt hf
      (hω.mapsTo_ball hm hz) hω_norm (bohrSum_le_add_mul hf hnr_lt)
      (convexBohrPoly_nonneg_of_le hm hn ht (by positivity) hr)

/-- Variant of Theorem 2.3 for `t ∈ [0, 1)`, where `(n : ℝ) * ‖z‖ ≤ convexBohrRadius m n t`
automatically implies `z ∈ Metric.ball (0 : Fin n → ℂ) 1`. -/
theorem convexBohrRogosinskiSum_le_one_of_lt_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Ico 0 1) {f : (Fin n → ℂ) → ℂ} (hf : Complex.IsPolydiscSchur n f)
    {ω : (Fin n → ℂ) → (Fin n → ℂ)} (hω : IsPolydiscSchwarzClass n m ω)
    {z : Fin n → ℂ} (hr : (n : ℝ) * ‖z‖ ≤ convexBohrRadius m n t) :
    convexBohrRogosinskiSum f ω t z ≤ 1 := by
  have hz : z ∈ ball (0 : Fin n → ℂ) 1 := by
    rw [mem_ball_zero_iff]
    exact (le_mul_of_one_le_left (norm_nonneg z) (by exact_mod_cast hn)).trans_lt
      (hr.trans_lt (convexBohrRadius_mem_Ioo hm hn ht).2)
  exact convexBohrRogosinskiSum_le_one hm hn ⟨ht.1, ht.2.le⟩ hf hω hz hr

/-- Reduction at `t = 0`: `convexBohrRogosinskiSum f ω 0 z = bohrSum f z`. -/
theorem convexBohrRogosinskiSum_zero {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (ω : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ) :
    convexBohrRogosinskiSum f ω 0 z = bohrSum f z := by
  simp [convexBohrRogosinskiSum_apply]

/-- Evaluation at `t = 1`: `convexBohrRogosinskiSum f ω 1 z = ‖f (ω z)‖`. -/
theorem convexBohrRogosinskiSum_one {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (ω : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ) :
    convexBohrRogosinskiSum f ω 1 z = ‖f (ω z)‖ := by
  simp [convexBohrRogosinskiSum_apply]

/-- Remark after Theorem 2.3: for `t = 0`, `convexBohrRadius m n 0 = 1 / 3` (recovering the
classical polydisc Bohr radius `1 / (3n)`). -/
theorem convexBohrRadius_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    convexBohrRadius m n 0 = 1 / 3 := by
  have hzero : convexBohrPoly m n 0 (1 / 3) = 0 := by rw [convexBohrPoly_zero_eq]; norm_num
  exact (eq_convexBohrRadius_of_mem_Icc hm hn ⟨le_rfl, zero_le_one⟩
    ⟨by norm_num, by norm_num⟩ hzero).symm

end MainTheorem

/-! ### Section 3: 1D Sharpness, Theorem D, and Higher-Dimensional Non-Sharpness -/

section SharpnessAndTheoremD

private lemma exists_extremal_param_one_lt_convexBohrSum {m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : t ∈ Set.Ico 0 1) {r : ℝ} (hr : r ∈ Set.Ioo (convexBohrRadius m 1 t) 1) :
    ∃ a ∈ Set.Ico (0 : ℝ) 1,
      1 < t * ((a + r ^ m) / (1 + a * r ^ m)) +
        (1 - t) * (a + (1 - a ^ 2) * r / (1 - a * r)) := by
  have hr0 : 0 < r := (convexBohrRadius_mem_Ioo hm le_rfl ht).1.trans hr.1
  let ρ : ℝ → ℝ := fun a ↦
    2 * a ^ 2 * r ^ (m + 1) * (1 - t) - ((2 * t - 1) * a * r + a - t * (1 + a)) * r ^ m -
      r * ((t - 1) * (1 + a) - a) - 1
  have hρ_one : ρ 1 = -convexBohrPoly m 1 t r := by
    dsimp [ρ]; rw [convexBohrPoly_def]
    simp only [Nat.cast_one, one_pow, mul_one, pow_succ]; ring
  have hρ_pos : 0 < ρ 1 := by linarith [convexBohrPoly_neg_of_gt hm le_rfl ht hr.1 hr.2.le]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (by dsimp only [ρ]; fun_prop : Continuous ρ).continuousAt (ρ 1) hρ_pos
  let a : ℝ := 1 - min (1 / 2) (δ / 2)
  have hmin_pos : 0 < min (1 / 2) (δ / 2) := lt_min (by norm_num) (half_pos hδ_pos)
  have ha_mem : a ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by linarith [min_le_left (1 / 2) (δ / 2)], by linarith⟩
  have ha_dist : dist a 1 < δ := by
    rw [Real.dist_eq, show a - 1 = -min (1 / 2) (δ / 2) by dsimp [a]; ring, abs_neg,
      abs_of_pos hmin_pos]
    linarith [min_le_right (1 / 2) (δ / 2)]
  have hρa_pos : 0 < ρ a := by
    have hdist := hδ ha_dist; rw [Real.dist_eq, abs_lt] at hdist; linarith
  have ha0 : 0 ≤ a := ha_mem.1
  have hr_nonneg : 0 ≤ r := hr0.le
  have hd1 : 0 < 1 + a * r ^ m := by positivity
  have hd2 : 0 < 1 - a * r := by
    linarith [(mul_le_of_le_one_right ha0 hr.2.le).trans_lt ha_mem.2]
  have hdiff_eq :
      t * ((a + r ^ m) / (1 + a * r ^ m)) + (1 - t) * (a + (1 - a ^ 2) * r / (1 - a * r)) - 1 =
      (1 - a) * ρ a / ((1 + a * r ^ m) * (1 - a * r)) := by
    field_simp [hd1.ne', hd2.ne']; dsimp [ρ]; rw [pow_succ r m]; ring
  exact ⟨a, ha_mem, sub_pos.mp (hdiff_eq ▸ div_pos (mul_pos (sub_pos.mpr ha_mem.2) hρa_pos)
    (mul_pos hd1 hd2))⟩

/-- 1D Sharpness of Theorem 2.3: for `1 ≤ m`, `t ∈ [0, 1)`, and any
`r ∈ (convexBohrRadius m 1 t, 1)`, there exist `f ∈ Complex.IsPolydiscStrictSchur 1`,
`ω ∈ IsPolydiscSchwarzClass 1 m`, and `z : Fin 1 → ℂ` with `‖z‖ = r` such that
`1 < convexBohrRogosinskiSum f ω t z`. -/
theorem exists_isPolydiscStrictSchur_one_lt_convexBohrRogosinskiSum_finOne
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ Set.Ico 0 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (convexBohrRadius m 1 t) 1) :
    ∃ (f : (Fin 1 → ℂ) → ℂ) (ω : (Fin 1 → ℂ) → (Fin 1 → ℂ)) (z : Fin 1 → ℂ),
      Complex.IsPolydiscStrictSchur 1 f ∧ IsPolydiscSchwarzClass 1 m ω ∧
        ‖z‖ = r ∧ 1 < convexBohrRogosinskiSum f ω t z := by
  have hr0 : 0 < r := (convexBohrRadius_mem_Ioo hm le_rfl ht).1.trans hr.1
  obtain ⟨a, ha_mem, hgt⟩ := exists_extremal_param_one_lt_convexBohrSum hm ht hr
  have ha0 : 0 ≤ a := ha_mem.1
  have hr_nonneg : 0 ≤ r := hr0.le
  let ζ : ℂ := Complex.exp (Real.pi * Complex.I / (m : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp [ζ]
    rw [show Real.pi * Complex.I / (m : ℂ) = ((Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hζ_pow : ζ ^ m = -1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
      Complex.exp_pi_mul_I]
  let ω : (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun z i ↦ z i ^ m
  let z : Fin 1 → ℂ := fun _ ↦ ζ * (r : ℂ)
  have hz_norm : ‖z‖ = r := by
    dsimp [z]; rw [pi_norm_const, norm_mul, hζ_norm, one_mul, Complex.norm_of_nonneg hr0.le]
  let f : (Fin 1 → ℂ) → ℂ := multidimBohrExtremal 1 a
  have hf : Complex.IsPolydiscStrictSchur 1 f :=
    isPolydiscStrictSchur_multidimBohrExtremal_finOne ha_mem
  have hfω_norm : ‖f (ω z)‖ = (a + r ^ m) / (1 + a * r ^ m) := by
    have hωz : ω z = fun _ ↦ -((r : ℂ) ^ m) := by
      ext i; dsimp [ω, z]; rw [mul_pow, hζ_pow, neg_one_mul]
    rw [hωz]
    dsimp [f]
    rw [multidimBohrExtremal_def, Fin.sum_univ_one]
    have hdiv : ((a : ℂ) - -((r : ℂ) ^ m)) / (1 - (a : ℂ) * -((r : ℂ) ^ m)) =
        (((a + r ^ m) / (1 + a * r ^ m) : ℝ) : ℂ) := by push_cast; ring
    rw [hdiv, Complex.norm_of_nonneg (by positivity)]
  have hbs_eq : bohrSum f z = a + (1 - a ^ 2) * r / (1 - a * r) := by
    rw [bohrSum_finOne hf.differentiableOn z]
    have hz0 : ‖z 0‖ = r := by
      dsimp [z]; rw [norm_mul, hζ_norm, one_mul, Complex.norm_of_nonneg hr0.le]
    have hf_eq : (fun w : ℂ ↦ f (fun _ ↦ w)) = Complex.bohrExtremal a :=
      funext fun w ↦ by simp [f]
    rw [hf_eq, hz0, Complex.bohrMajorant_bohrExtremal ha_mem hr0.le hr.2]
  have hsum : convexBohrRogosinskiSum f ω t z =
      t * ((a + r ^ m) / (1 + a * r ^ m)) + (1 - t) * (a + (1 - a ^ 2) * r / (1 - a * r)) := by
    rw [convexBohrRogosinskiSum_def, hfω_norm, hbs_eq]
  exact ⟨f, ω, z, hf, isPolydiscSchwarzClass_pow 1 m, hz_norm, hsum ▸ hgt⟩

/-- Clean algebraic expression for the 1D convex Bohr--Rogosinski radius `convexBohrRadius 1 1 t`
for all `t ∈ [0, 1]`. -/
theorem convexBohrRadius_one_one_eq_inv {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    convexBohrRadius 1 1 t = 1 / (1 + 2 * Real.sqrt (1 - t)) := by
  let u : ℝ := Real.sqrt (1 - t)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 1 - t := Real.sq_sqrt (sub_nonneg.mpr ht.2)
  have hden : 0 < 1 + 2 * u := by positivity
  let ρ : ℝ := 1 / (1 + 2 * u)
  have h4t : 4 * t - 3 = (1 - 2 * u) * (1 + 2 * u) := by
    calc 4 * t - 3 = 1 - 4 * (1 - t) := by ring
      _ = 1 - 4 * u ^ 2 := by rw [hu2]
      _ = (1 - 2 * u) * (1 + 2 * u) := by ring
  have hzero : convexBohrPoly 1 1 t ρ = 0 := by
    rw [convexBohrPoly_finOne_one, h4t]; dsimp [ρ]; field_simp [hden.ne']; ring
  exact (eq_convexBohrRadius_of_mem_Icc le_rfl le_rfl ht
    ⟨by positivity, div_le_one_of_le₀ (by linarith) hden.le⟩ hzero).symm

/-- Explicit value of `convexBohrRadius 1 1` at `t = 3 / 4`. -/
theorem convexBohrRadius_one_one_three_fourths :
    convexBohrRadius 1 1 (3 / 4) = 1 / 2 := by
  rw [convexBohrRadius_one_one_eq_inv ⟨by norm_num, by norm_num⟩,
    show (1 - 3 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Explicit formula for `convexBohrRadius 1 1 t` for `t ∈ [0, 1]` with `t ≠ 3 / 4`. -/
theorem convexBohrRadius_one_one_of_ne {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hne : t ≠ 3 / 4) :
    convexBohrRadius 1 1 t = (1 - 2 * Real.sqrt (1 - t)) / (4 * t - 3) := by
  rw [convexBohrRadius_one_one_eq_inv ht]
  let u : ℝ := Real.sqrt (1 - t)
  have hu2 : u ^ 2 = 1 - t := Real.sq_sqrt (sub_nonneg.mpr ht.2)
  have h4t : 4 * t - 3 = (1 - 2 * u) * (1 + 2 * u) := by
    calc 4 * t - 3 = 1 - 4 * (1 - t) := by ring
      _ = 1 - 4 * u ^ 2 := by rw [hu2]
      _ = (1 - 2 * u) * (1 + 2 * u) := by ring
  have h1m2u : 1 - 2 * u ≠ 0 := fun h0 ↦ by
    have hu_eq : 2 * u = 1 := by linarith
    have : 4 * u ^ 2 = 1 := by nlinarith
    exact hne (by linarith [hu2])
  have hden : 0 < 1 + 2 * u := by positivity [Real.sqrt_nonneg (1 - t)]
  dsimp only [u] at h4t h1m2u hden ⊢
  rw [h4t]
  field_simp [h1m2u, hden.ne']

/-- **Theorem D explicit radius**: for `t ∈ [0, 1]`, `convexBohrRadius 1 1 t` equals `1 / 2`
when `t = 3 / 4` and `(1 - 2 * Real.sqrt (1 - t)) / (4 * t - 3)` otherwise. -/
theorem convexBohrRadius_one_one {t : ℝ} [Decidable (t = 3 / 4)] (ht : t ∈ Set.Icc 0 1) :
    convexBohrRadius 1 1 t =
      if t = 3 / 4 then 1 / 2 else (1 - 2 * Real.sqrt (1 - t)) / (4 * t - 3) := by
  split_ifs with h34
  · subst h34; exact convexBohrRadius_one_one_three_fourths
  · exact convexBohrRadius_one_one_of_ne ht h34

/-- **Theorem D (1D convex Bohr inequality, upper bound)**: for `f ∈ Complex.IsUnitDiscSelfMap`,
`t ∈ [0, 1]`, and `z ∈ ball 0 1` with `‖z‖ ≤ convexBohrRadius 1 1 t`,
`t * ‖f z‖ + (1 - t) * Complex.bohrMajorant f ‖z‖ ≤ 1`. -/
theorem theoremD_finOne {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hr : ‖z‖ ≤ convexBohrRadius 1 1 t) :
    t * ‖f z‖ + (1 - t) * Complex.bohrMajorant f ‖z‖ ≤ 1 := by
  let F : (Fin 1 → ℂ) → ℂ := fun w ↦ f (w 0)
  let ω : (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun w i ↦ w i ^ 1
  let w : Fin 1 → ℂ := fun _ ↦ z
  have hF : Complex.IsPolydiscSchur 1 F := isPolydiscSchur_finOne_iff.mpr
    (Complex.isDiskSchur_iff.mpr ⟨hf.differentiableOn, fun ζ hζ ↦ hf.norm_le_one hζ⟩)
  have hw_ball : w ∈ ball (0 : Fin 1 → ℂ) 1 := by
    simpa [w, mem_ball_zero_iff, pi_norm_const] using mem_ball_zero_iff.mp hz
  have hwr : (1 : ℕ) * ‖w‖ ≤ convexBohrRadius 1 1 t := by simpa [w, pi_norm_const] using hr
  have hle := convexBohrRogosinskiSum_le_one le_rfl le_rfl ht hF
    (isPolydiscSchwarzClass_pow 1 1) hw_ball hwr
  have hFω : F (ω w) = f z := by simp [F, ω, w]
  have hbs : bohrSum F w = Complex.bohrMajorant f ‖z‖ := by
    rw [bohrSum_finOne hF.differentiableOn w]
  rw [convexBohrRogosinskiSum_def, hFω, hbs] at hle
  exact hle

/-- **Theorem D (1D convex Bohr inequality, sharpness)**: for `t ∈ [0, 1)` and
`r ∈ (convexBohrRadius 1 1 t, 1)`, there exist `f ∈ Complex.IsUnitDiscSelfMap` and `z : ℂ` with
`‖z‖ = r` such that `1 < t * ‖f z‖ + (1 - t) * Complex.bohrMajorant f ‖z‖`. -/
theorem theoremD_sharp_finOne {t : ℝ} (ht : t ∈ Set.Ico 0 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (convexBohrRadius 1 1 t) 1) :
    ∃ (f : ℂ → ℂ) (z : ℂ), Complex.IsUnitDiscSelfMap f ∧ ‖z‖ = r ∧
      1 < t * ‖f z‖ + (1 - t) * Complex.bohrMajorant f ‖z‖ := by
  have hr0 : 0 < r := (convexBohrRadius_mem_Ioo le_rfl le_rfl ht).1.trans hr.1
  obtain ⟨a, ha_mem, hgt⟩ := exists_extremal_param_one_lt_convexBohrSum le_rfl ht hr
  have ha0 : 0 ≤ a := ha_mem.1
  have hr_nonneg : 0 ≤ r := hr0.le
  let f : ℂ → ℂ := Complex.bohrExtremal a
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha_mem.1]; exact ha_mem.2
  let z : ℂ := -(r : ℂ)
  have hz_norm : ‖z‖ = r := by dsimp [z]; rw [norm_neg, Complex.norm_of_nonneg hr0.le]
  have hfz_norm : ‖f z‖ = (a + r) / (1 + a * r) := by
    have hval : f z = (((a + r) / (1 + a * r) : ℝ) : ℂ) := by
      dsimp [f, z]; push_cast; ring
    rw [hval, Complex.norm_of_nonneg (by positivity)]
  have hbm : Complex.bohrMajorant f ‖z‖ = a + (1 - a ^ 2) * r / (1 - a * r) := by
    rw [hz_norm]; exact Complex.bohrMajorant_bohrExtremal ha_mem hr0.le hr.2
  refine ⟨f, z, Complex.isUnitDiscSelfMap_bohrExtremal ha_abs, hz_norm, ?_⟩
  rw [hfz_norm, hbm]
  simpa [pow_one] using hgt

/-- Non-sharpness of `convexBohrRadius m n t / n` in dimension `n ≥ 2`: for every `2 ≤ n`,
`1 ≤ m`, and `t ∈ [0, 1]`, there exists a radius `R ∈ (convexBohrRadius m n t / n, 1)`
such that `convexBohrRogosinskiSum f ω t z ≤ 1` holds for all `f ∈ IsPolydiscSchur n`,
`ω ∈ IsPolydiscSchwarzClass n m`, and `‖z‖ ≤ R`. -/
theorem not_sharp_convexBohrRadius_of_two_le_dim {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∃ R : ℝ, convexBohrRadius m n t / (n : ℝ) < R ∧ R < 1 ∧
      ∀ {f : (Fin n → ℂ) → ℂ} {ω : (Fin n → ℂ) → (Fin n → ℂ)},
        Complex.IsPolydiscSchur n f → IsPolydiscSchwarzClass n m ω →
        ∀ {z : Fin n → ℂ}, ‖z‖ ≤ R → convexBohrRogosinskiSum f ω t z ≤ 1 := by
  let R : ℝ := convexBohrRadius 1 1 t / Real.sqrt n
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsn_gt : 1 < Real.sqrt n := by
    rw [Real.lt_sqrt zero_le_one, one_pow]; exact_mod_cast (by omega : 1 < n)
  have hsn_pos : 0 < Real.sqrt n := zero_lt_one.trans hsn_gt
  have hR_lt_one : R < 1 := by
    dsimp [R]; rw [div_lt_one hsn_pos]
    exact (convexBohrRadius_mem_Ioc le_rfl le_rfl ht).2.trans_lt hsn_gt
  have hlt_R : convexBohrRadius m n t / (n : ℝ) < R := by
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · dsimp [R]
      rw [convexBohrRadius_one hn1, convexBohrRadius_one le_rfl]
      gcongr
      calc Real.sqrt n = 1 * Real.sqrt n := (one_mul _).symm
        _ < Real.sqrt n * Real.sqrt n := by gcongr
        _ = n := Real.mul_self_sqrt hn_pos.le
    · have h3t_gt : 1 < 3 - 2 * t := by linarith
      have h3t_ne : 3 - 2 * t ≠ 0 := by linarith
      let ρ₀ : ℝ := 1 / (3 - 2 * t)
      have hρ₀_mem : ρ₀ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ h3t_gt.le (by positivity)⟩
      have hpoly_ρ₀ : convexBohrPoly m n t ρ₀ ≤ 0 := by
        rw [convexBohrPoly_def]
        have hlin : (2 * t - 3) * (n : ℝ) ^ (m - 1) * ρ₀ + (n : ℝ) ^ (m - 1) = 0 := by
          dsimp [ρ₀]; field_simp [h3t_ne]; ring
        have hcoeff : (4 * t - 3) * ρ₀ - (2 * t - 1) = -4 * t * (1 - t) / (3 - 2 * t) := by
          refine mul_left_cancel₀ h3t_ne ?_
          dsimp [ρ₀]; rw [mul_sub, mul_left_comm, mul_one_div_cancel h3t_ne,
            mul_div_cancel₀ _ h3t_ne]; ring
        have hlead : (4 * t - 3) * ρ₀ ^ (m + 1) - (2 * t - 1) * ρ₀ ^ m =
            ρ₀ ^ m * (-4 * t * (1 - t) / (3 - 2 * t)) := by rw [pow_succ ρ₀ m, ← hcoeff]; ring
        rw [add_assoc, hlin, add_zero, hlead]
        exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hρ₀_mem.1 m)
          (div_nonpos_of_nonpos_of_nonneg (by nlinarith [ht.1, ht1.le]) (by positivity))
      have hR_le : convexBohrRadius m n t ≤ ρ₀ := by
        by_contra hgt
        push Not at hgt
        have hR_mem := convexBohrRadius_mem_Ioo hm hn1 ⟨ht.1, ht1⟩
        have hlt := strictAntiOn_convexBohrPoly hm hn1 ⟨ht.1, ht1⟩
          hρ₀_mem ⟨hR_mem.1.le, hR_mem.2.le⟩ hgt
        rw [convexBohrPoly_eq_zero hm hn1 ht] at hlt; linarith
      let u : ℝ := Real.sqrt (1 - t)
      have hu0 : 0 ≤ u := Real.sqrt_nonneg _
      have hu2 : u ^ 2 = 1 - t := Real.sq_sqrt (sub_nonneg.mpr ht.2)
      have hsq_lt : (1 + 2 * u) ^ 2 < (Real.sqrt n * (1 + 2 * u ^ 2)) ^ 2 := by
        have hsum : 0 < 8 * u ^ 4 + (2 * u - 1) ^ 2 := by
          by_cases hu_z : u = 0
          · rw [hu_z]; norm_num
          · linarith [pow_pos (lt_of_le_of_ne hu0 (Ne.symm hu_z)) 4, sq_nonneg (2 * u - 1)]
        have hdiff : (Real.sqrt n * (1 + 2 * u ^ 2)) ^ 2 - (1 + 2 * u) ^ 2 =
            ((n : ℝ) - 2) * (1 + 2 * u ^ 2) ^ 2 + (8 * u ^ 4 + (2 * u - 1) ^ 2) := by
          rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring
        linarith [mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn : (2 : ℝ) ≤ n))
          (sq_nonneg (1 + 2 * u ^ 2))]
      have hden_lt : Real.sqrt n * (1 + 2 * u) < (n : ℝ) * (3 - 2 * t) := by
        calc Real.sqrt n * (1 + 2 * u)
            < Real.sqrt n * (Real.sqrt n * (1 + 2 * u ^ 2)) :=
              mul_lt_mul_of_pos_left (lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt) hsn_pos
          _ = (n : ℝ) * (3 - 2 * t) := by
              rw [← mul_assoc, Real.mul_self_sqrt hn_pos.le,
                show 1 + 2 * u ^ 2 = 3 - 2 * t by linarith [hu2]]
      have hinv_lt : 1 / ((n : ℝ) * (3 - 2 * t)) < R := by
        rw [show R = 1 / (Real.sqrt n * (1 + 2 * u)) by
          dsimp [R, u]; rw [convexBohrRadius_one_one_eq_inv ht, div_div, mul_comm]]
        exact one_div_lt_one_div_of_lt (by positivity) hden_lt
      exact ((div_le_div_of_nonneg_right hR_le hn_pos.le).trans_eq
        (by dsimp [ρ₀]; rw [div_div, mul_comm])).trans_lt hinv_lt
  refine ⟨R, hlt_R, hR_lt_one, fun {f ω} hf hω {z} hzR ↦ ?_⟩
  have hz_ball : z ∈ ball (0 : Fin n → ℂ) 1 := mem_ball_zero_iff.mpr (hzR.trans_lt hR_lt_one)
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [convexBohrRogosinskiSum_one]; exact hf.norm_le_one (hω.mapsTo_ball hm hz_ball)
  · let ρ : ℝ := Real.sqrt n * ‖z‖
    have hρ0 : 0 ≤ ρ := by positivity
    have hρ_le_R11 : ρ ≤ convexBohrRadius 1 1 t := by
      dsimp [ρ, R] at hzR ⊢
      have := mul_le_mul_of_nonneg_left hzR hsn_pos.le
      rwa [mul_div_cancel₀ _ hsn_pos.ne'] at this
    have hρ1 : ρ < 1 :=
      hρ_le_R11.trans_lt (convexBohrRadius_mem_Ioo le_rfl le_rfl ⟨ht.1, ht1⟩).2
    have hω_norm : ‖ω z‖ ≤ (1 : ℕ) * ρ ^ 1 := by
      have h2 : ‖z‖ ^ m ≤ ‖z‖ := by
        conv_rhs => rw [← pow_one ‖z‖]
        exact pow_le_pow_of_le_one (norm_nonneg z) (mem_ball_zero_iff.mp hz_ball).le hm
      simpa using (hω.norm_le_pow hz_ball).trans
        (h2.trans (le_mul_of_one_le_left (norm_nonneg z) hsn_gt.le))
    have hbs : bohrSum f z ≤ ‖f 0‖ + (1 - ‖f 0‖ ^ 2) * ((1 : ℕ) * ρ) / (1 - (1 : ℕ) * ρ) := by
      rw [bohrSum_eq_norm_zero_add_tsum hf hz_ball]; simp only [Nat.cast_one, one_mul]; gcongr
      simpa [pow_one, ρ] using bohrTail_le_sqrt hf le_rfl hρ1
    exact convexBohrCombo_le_one le_rfl le_rfl ht hρ0 hρ1.le (by simpa using hρ1) hf
      (hω.mapsTo_ball hm hz_ball) hω_norm hbs
      (by simpa using convexBohrPoly_nonneg_of_le le_rfl le_rfl ht hρ0 hρ_le_R11)

end SharpnessAndTheoremD

end Papers.arxiv_2601_06630
