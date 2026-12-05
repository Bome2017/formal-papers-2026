module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Hung Le, "Breaking ACDGV MinRank
   Gabidulin encryption schemes over matrix codes", arXiv:2608.03328 (v2),
   https://arxiv.org/abs/2608.03328v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03328.Cryptanalysis
public import Papers.arxiv_2608_03328.CodeExtension

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Complexity Analysis, Macaulay Dimensions, and Discrepancy Counterexamples

Formalizes Section 7 (`article_asiacrypt.tex:1480-1512`), Table 1
(`article_asiacrypt.tex:91-136`), Appendices A–B Macaulay column counts
(`article_asiacrypt.tex:1519-1648`), and concrete counterexamples for the verified
source discrepancies (`article_asiacrypt.tex:441-464, 1708, 1753-1755`) of
*Breaking ACDGV MinRank Gabidulin encryption schemes over matrix codes* (`arXiv:2608.03328v2`).

## Main declarations

* Section 7 & Table 1: `rhoVtoU`, `rhoUtoV`, `costVtoU`, `costUtoV`, `hybridCostLog2`,
  `costVtoU_ell2_zero`, `costUtoV_ell1_zero`, `Table1Row`, `table1Rows`, `costVtoU_table1_bounds`,
  `costUtoV_table1_bounds`, `costUtoV_table1_ell2_zero_bounds`, `hybridCostLog2_table1`.
* Appendices A–B: `macaulayColCount`, `monomialLeEquivSym`, `card_monomialLe_eq_macaulayColCount`,
  `card_monomialLe_eq_choose`, `natCard_monomialLe_eq_macaulayColCount`,
  `appendixA_macaulayColCount`, `appendixB_macaulayColCount`.
* Source discrepancy counterexamples: `prop_main_prop_counterexample`,
  `appendixD_omitted_scrambler_decodable_counterexample`.

## Source correspondence

* `article_asiacrypt.tex:91-136, 1480-1512`: Table 1 (`tab:attack_cost_summary`) and Section 7
  complexity formulas (`eq:guessV_solveU_cost_main`, `eq:guessU_solveV_cost_main`,
  `eq:hybrid_attack_min_cost`) with `ω = 2.8 = 14 / 5`.
* `article_asiacrypt.tex:1519-1648`: Appendices A–B Macaulay matrix column counts
  `binom(n + D, D)`.
* `article_asiacrypt.tex:441-464`: `prop:main_prop` (left-equivalence hyperplane counterexample).
* `article_asiacrypt.tex:1708, 1753-1755`: Appendix C (`fig:egmc_mceliece`, `fig:egmc_niederreiter`)
  omitted left scrambler `P` in `Y - (E' | N) Q` (and omitted `P, Q, N', N''` in Figure 2).

## Implementation notes

* For the 4 Table 1 rows with `ℓ₂ = 0` (`article_asiacrypt.tex:114, 122-124`),
  `eq:guessU_solveV_cost_main` evaluates to `174..175`, `242..243`, `263..264`, and `241..242`
  bits respectively, whereas Table 1 prints `186, 255, 275, 253` (~12 bits higher); the winning
  direction `min(V→U, U→V)` (`35, 38, 41, 41`) is unaffected.
* `prop:main_prop` (`article_asiacrypt.tex:441-464`) fails under two-sided equivalence when `L`
  does not preserve `F_{q^m}`-linearity (`prop_main_prop_counterexample`, minimal binary instance
  `q = 2, m = 3, k = 1`; note at `q = 2, m = 2, k = 1`, `GL₂(F₂) = F₄ˣ ⋊ Gal(F₄/F₂)` always
  preserves `F₄`-lines).
* Appendix C Figure 1's `Y - (E' | N) * Q = ∑ μ_i M_i` (`article_asiacrypt.tex:1708`) omits `P`
  and `(N' | N'')` (`appendixD_omitted_scrambler_decodable_counterexample`, `k = 1, m = 3, r = 1`
  within the unique decoding radius `2r < m - k + 1`); Figure 2 Steps 5–6 (`fig:egmc_niederreiter`,
  `article_asiacrypt.tex:1753-1755`) has the analogous omitted `P, Q, N', N''` issue, repaired by
  `egmcNiederreiter_decrypt_syndrome`.
-/

open scoped Matrix Finset

public section

namespace Papers.arxiv_2608_03328

section ComplexityAndTable1

/-- Kernel dimension `ρ = m + (k + 1) * ℓ₁` in the guess-`V`-solve-`U` direction
(`article_asiacrypt.tex`, `eq:guessV_solveU_cost_main`). -/
def rhoVtoU (m k ℓ₁ : ℕ) : ℕ :=
  m + (k + 1) * ℓ₁

theorem rhoVtoU_def : rhoVtoU = fun m k ℓ₁ ↦ m + (k + 1) * ℓ₁ := by rfl

@[simp]
theorem rhoVtoU_apply (m k ℓ₁ : ℕ) : rhoVtoU m k ℓ₁ = m + (k + 1) * ℓ₁ := by rfl

/-- Kernel dimension `ρ_H = m + ℓ₂ * (1 + k * (m - k))` in the guess-`U`-solve-`V` direction
(`article_asiacrypt.tex`, `eq:guessU_solveV_cost_main`). -/
def rhoUtoV (m k ℓ₂ : ℕ) : ℕ :=
  m + ℓ₂ * (1 + k * (m - k))

theorem rhoUtoV_def : rhoUtoV = fun m k ℓ₂ ↦ m + ℓ₂ * (1 + k * (m - k)) := by rfl

@[simp]
theorem rhoUtoV_apply (m k ℓ₂ : ℕ) : rhoUtoV m k ℓ₂ = m + ℓ₂ * (1 + k * (m - k)) := by rfl

/-- Complexity estimate `C_{V→U} = q^((k + 1) * ℓ₂) * binom(ρ + 1, 2)^ω`
(`article_asiacrypt.tex:1485-1492`). -/
noncomputable def costVtoU (q k m ℓ₁ ℓ₂ : ℕ) (ω : ℝ) : ℝ :=
  (q : ℝ) ^ ((k + 1) * ℓ₂) * ((Nat.choose (rhoVtoU m k ℓ₁ + 1) 2 : ℝ) ^ ω)

theorem costVtoU_def :
    costVtoU = fun (q k m ℓ₁ ℓ₂ : ℕ) (ω : ℝ) ↦
      (q : ℝ) ^ ((k + 1) * ℓ₂) * ((Nat.choose (rhoVtoU m k ℓ₁ + 1) 2 : ℝ) ^ ω) := by rfl

@[simp]
theorem costVtoU_apply (q k m ℓ₁ ℓ₂ : ℕ) (ω : ℝ) :
    costVtoU q k m ℓ₁ ℓ₂ ω =
      (q : ℝ) ^ ((k + 1) * ℓ₂) * ((Nat.choose (rhoVtoU m k ℓ₁ + 1) 2 : ℝ) ^ ω) := by rfl

/-- Complexity estimate `C_{U→V} = q^(m * ℓ₁) * binom(ρ_H + 1, 2)^ω`
(`article_asiacrypt.tex:1496-1503`). -/
noncomputable def costUtoV (q k m ℓ₁ ℓ₂ : ℕ) (ω : ℝ) : ℝ :=
  (q : ℝ) ^ (m * ℓ₁) * ((Nat.choose (rhoUtoV m k ℓ₂ + 1) 2 : ℝ) ^ ω)

theorem costUtoV_def :
    costUtoV = fun (q k m ℓ₁ ℓ₂ : ℕ) (ω : ℝ) ↦
      (q : ℝ) ^ (m * ℓ₁) * ((Nat.choose (rhoUtoV m k ℓ₂ + 1) 2 : ℝ) ^ ω) := by rfl

@[simp]
theorem costUtoV_apply (q k m ℓ₁ ℓ₂ : ℕ) (ω : ℝ) :
    costUtoV q k m ℓ₁ ℓ₂ ω =
      (q : ℝ) ^ (m * ℓ₁) * ((Nat.choose (rhoUtoV m k ℓ₂ + 1) 2 : ℝ) ^ ω) := by rfl

/-- Overall hybrid distinguisher log-complexity `min {log₂ C_{V→U}, log₂ C_{U→V}}`
(`article_asiacrypt.tex:1509-1511`). -/
noncomputable def hybridCostLog2 (q k m ℓ₁ ℓ₂ : ℕ) (ω : ℝ) : ℝ :=
  min (Real.logb 2 (costVtoU q k m ℓ₁ ℓ₂ ω)) (Real.logb 2 (costUtoV q k m ℓ₁ ℓ₂ ω))

theorem hybridCostLog2_def :
    hybridCostLog2 = fun (q k m ℓ₁ ℓ₂ : ℕ) (ω : ℝ) ↦
      min (Real.logb 2 (costVtoU q k m ℓ₁ ℓ₂ ω)) (Real.logb 2 (costUtoV q k m ℓ₁ ℓ₂ ω)) := by
  rfl

@[simp]
theorem hybridCostLog2_apply (q k m ℓ₁ ℓ₂ : ℕ) (ω : ℝ) :
    hybridCostLog2 q k m ℓ₁ ℓ₂ ω =
      min (Real.logb 2 (costVtoU q k m ℓ₁ ℓ₂ ω)) (Real.logb 2 (costUtoV q k m ℓ₁ ℓ₂ ω)) := by
  rfl

private lemma choose_two_le_sq (N : ℕ) : Nat.choose N 2 ≤ N ^ 2 := by
  rw [Nat.choose_two_right, sq]
  exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left N (Nat.sub_le N 1))

private lemma choose_two_rpow_le {N : ℕ} {ω : ℝ} (hω : 0 ≤ ω) :
    (Nat.choose N 2 : ℝ) ^ ω ≤ (N : ℝ) ^ (2 * ω) := by
  have hle : (Nat.choose N 2 : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by
    have hnat : (Nat.choose N 2 : ℝ) ≤ ((N ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr (choose_two_le_sq N)
    simpa [Real.rpow_natCast] using hnat
  calc (Nat.choose N 2 : ℝ) ^ ω
      ≤ ((N : ℝ) ^ (2 : ℝ)) ^ ω := Real.rpow_le_rpow (Nat.cast_nonneg _) hle hω
    _ = (N : ℝ) ^ (2 * ω) := by rw [← Real.rpow_mul (Nat.cast_nonneg _)]

/-- Polynomial-time regime for guess-`V`-solve-`U` when `ℓ₂ = 0` (`article_asiacrypt.tex:90,
1504-1506`):
the cost simplifies to `binom(m + (k + 1) * ℓ₁ + 1, 2)^ω`, independent of `q`. -/
theorem costVtoU_ell2_zero (q k m ℓ₁ : ℕ) (ω : ℝ) :
    costVtoU q k m ℓ₁ 0 ω = (Nat.choose (m + (k + 1) * ℓ₁ + 1) 2 : ℝ) ^ ω := by
  simp [costVtoU_apply, rhoVtoU_apply]

/-- Independence of `q` when `ℓ₂ = 0` in `costVtoU`. -/
theorem costVtoU_ell2_zero_indep (q₁ q₂ k m ℓ₁ : ℕ) (ω : ℝ) :
    costVtoU q₁ k m ℓ₁ 0 ω = costVtoU q₂ k m ℓ₁ 0 ω := by
  rw [costVtoU_ell2_zero, costVtoU_ell2_zero]

/-- Polynomial upper bound `(m + (k + 1) * ℓ₁ + 1)^(2 * ω)` when `ℓ₂ = 0` and `0 ≤ ω`. -/
theorem costVtoU_ell2_zero_le (q k m ℓ₁ : ℕ) {ω : ℝ} (hω : 0 ≤ ω) :
    costVtoU q k m ℓ₁ 0 ω ≤ ((m + (k + 1) * ℓ₁ + 1 : ℕ) : ℝ) ^ (2 * ω) := by
  rw [costVtoU_ell2_zero]
  exact choose_two_rpow_le hω

/-- Polynomial-time regime for guess-`U`-solve-`V` when `ℓ₁ = 0` (`article_asiacrypt.tex:90,
1504-1506`):
the cost simplifies to `binom(m + ℓ₂ * (1 + k * (m - k)) + 1, 2)^ω`, independent of `q`. -/
theorem costUtoV_ell1_zero (q k m ℓ₂ : ℕ) (ω : ℝ) :
    costUtoV q k m 0 ℓ₂ ω =
      (Nat.choose (m + ℓ₂ * (1 + k * (m - k)) + 1) 2 : ℝ) ^ ω := by
  simp [costUtoV_apply, rhoUtoV_apply]

/-- Independence of `q` when `ℓ₁ = 0` in `costUtoV`. -/
theorem costUtoV_ell1_zero_indep (q₁ q₂ k m ℓ₂ : ℕ) (ω : ℝ) :
    costUtoV q₁ k m 0 ℓ₂ ω = costUtoV q₂ k m 0 ℓ₂ ω := by
  rw [costUtoV_ell1_zero, costUtoV_ell1_zero]

/-- Polynomial upper bound `(m + ℓ₂ * (1 + k * (m - k)) + 1)^(2 * ω)` when `ℓ₁ = 0` and
`0 ≤ ω`. -/
theorem costUtoV_ell1_zero_le (q k m ℓ₂ : ℕ) {ω : ℝ} (hω : 0 ≤ ω) :
    costUtoV q k m 0 ℓ₂ ω ≤ ((m + ℓ₂ * (1 + k * (m - k)) + 1 : ℕ) : ℝ) ^ (2 * ω) := by
  rw [costUtoV_ell1_zero]
  exact choose_two_rpow_le hω

/-- Parameter and complexity entry from Table 1 (`article_asiacrypt.tex:91-136`). -/
structure Table1Row where
  /-- Base field cardinality `q`. -/
  q : ℕ
  /-- Gabidulin dimension `k`. -/
  k : ℕ
  /-- Extension degree / code length `m = n`. -/
  m : ℕ
  /-- Appended random rows `ℓ₁`. -/
  ℓ₁ : ℕ
  /-- Appended random columns `ℓ₂`. -/
  ℓ₂ : ℕ
  /-- Reported rounded `log₂` cost in the `V → U` direction. -/
  repVtoU : ℕ
  /-- Reported rounded `log₂` cost in the `U → V` direction. -/
  repUtoV : ℕ
  /-- Strict integer lower bound `L` on `log₂ C_{U→V}` under `(1568)`. -/
  uToVLo : ℕ
  /-- Strict integer upper bound `U` on `log₂ C_{U→V}` under `(1568)`. -/
  uToVHi : ℕ
  /-- Reported winning `log₂` cost `min(V→U, U→V)`. -/
  repMin : ℕ
  deriving DecidableEq

/-- The 16 concrete EGMC-Niederreiter parameter sets of Table 1 (`article_asiacrypt.tex:109-134`).
For the 12 rows with `ℓ₂ > 0`, `[uToVLo, uToVHi] = [repUtoV - 1, repUtoV + 1]`; for the 4 rows
with `ℓ₂ = 0`, formula `(1568)` lies strictly in `(174, 175)`, `(242, 243)`, `(263, 264)`,
`(241, 242)` whereas Table 1 prints `186, 255, 275, 253`. -/
def table1Rows : List Table1Row :=
  [ ⟨2, 17, 37, 3, 3, 88, 164, 163, 165, 88⟩,
    ⟨2, 25, 37, 3, 3, 114, 164, 163, 165, 114⟩,
    ⟨2, 35, 43, 2, 2, 108, 135, 134, 136, 108⟩,
    ⟨2, 47, 53, 2, 2, 134, 155, 154, 156, 134⟩,
    ⟨2, 17, 37, 4, 0, 35, 186, 174, 175, 35⟩,
    ⟨16, 13, 23, 1, 1, 82, 130, 129, 131, 82⟩,
    ⟨16, 7, 23, 0, 5, 183, 49, 48, 50, 49⟩,
    ⟨2, 51, 59, 2, 2, 142, 170, 169, 171, 142⟩,
    ⟨2, 23, 43, 5, 0, 38, 255, 242, 243, 38⟩,
    ⟨2, 33, 47, 5, 0, 41, 275, 263, 264, 41⟩,
    ⟨2, 41, 53, 4, 0, 41, 253, 241, 242, 41⟩,
    ⟨2, 23, 47, 3, 3, 108, 198, 197, 199, 108⟩,
    ⟨2, 37, 53, 3, 2, 115, 214, 213, 215, 115⟩,
    ⟨2, 71, 79, 2, 2, 185, 213, 212, 214, 185⟩,
    ⟨16, 9, 29, 2, 1, 69, 272, 271, 273, 69⟩,
    ⟨16, 17, 29, 2, 1, 103, 273, 272, 274, 103⟩ ]

theorem table1Rows_def :
    table1Rows =
      [ ⟨2, 17, 37, 3, 3, 88, 164, 163, 165, 88⟩,
        ⟨2, 25, 37, 3, 3, 114, 164, 163, 165, 114⟩,
        ⟨2, 35, 43, 2, 2, 108, 135, 134, 136, 108⟩,
        ⟨2, 47, 53, 2, 2, 134, 155, 154, 156, 134⟩,
        ⟨2, 17, 37, 4, 0, 35, 186, 174, 175, 35⟩,
        ⟨16, 13, 23, 1, 1, 82, 130, 129, 131, 82⟩,
        ⟨16, 7, 23, 0, 5, 183, 49, 48, 50, 49⟩,
        ⟨2, 51, 59, 2, 2, 142, 170, 169, 171, 142⟩,
        ⟨2, 23, 43, 5, 0, 38, 255, 242, 243, 38⟩,
        ⟨2, 33, 47, 5, 0, 41, 275, 263, 264, 41⟩,
        ⟨2, 41, 53, 4, 0, 41, 253, 241, 242, 41⟩,
        ⟨2, 23, 47, 3, 3, 108, 198, 197, 199, 108⟩,
        ⟨2, 37, 53, 3, 2, 115, 214, 213, 215, 115⟩,
        ⟨2, 71, 79, 2, 2, 185, 213, 212, 214, 185⟩,
        ⟨16, 9, 29, 2, 1, 69, 272, 271, 273, 69⟩,
        ⟨16, 17, 29, 2, 1, 103, 273, 272, 274, 103⟩ ] := by rfl

theorem table1Rows_length : table1Rows.length = 16 := by decide

private def pow2Split (k : ℕ) : ℕ :=
  2 ^ (k / 2) * 2 ^ (k - k / 2)

private lemma pow2Split_eq (k : ℕ) : pow2Split k = 2 ^ k := by
  dsimp only [pow2Split]
  rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self k 2)]

private def checkRowBounds (q b a rho L U : ℕ) : Bool :=
  (q == 2 ^ b) && (2 ≤ rho + 1) && (b * a ≤ L) && (L ≤ U) &&
    (pow2Split (5 * (L - b * a)) < ((rho + 1) * rho / 2) ^ 14) &&
    (((rho + 1) * rho / 2) ^ 14 < pow2Split (5 * (U - b * a)))

private lemma cost_bounds_of_checkRowBounds {q b a rho L U : ℕ}
    (h : checkRowBounds q b a rho L U = true) :
    (2 : ℝ) ^ L < (q : ℝ) ^ a * ((Nat.choose (rho + 1) 2 : ℝ) ^ ((14 : ℝ) / 5)) ∧
      (q : ℝ) ^ a * ((Nat.choose (rho + 1) 2 : ℝ) ^ ((14 : ℝ) / 5)) < (2 : ℝ) ^ U ∧
      (L : ℝ) < Real.logb 2 ((q : ℝ) ^ a * ((Nat.choose (rho + 1) 2 : ℝ) ^ ((14 : ℝ) / 5))) ∧
      Real.logb 2 ((q : ℝ) ^ a * ((Nat.choose (rho + 1) 2 : ℝ) ^ ((14 : ℝ) / 5))) < (U : ℝ) := by
  simp only [checkRowBounds, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    pow2Split_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hq, hrho⟩, hbaL⟩, hLU⟩, hlow⟩, hup⟩
  have hN_eq : Nat.choose (rho + 1) 2 = (rho + 1) * rho / 2 := by
    rw [Nat.choose_two_right]; simp
  set N : ℕ := Nat.choose (rho + 1) 2
  have hN_pos : 0 < N := Nat.choose_pos hrho
  have hN_cast_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  set Y : ℝ := (N : ℝ) ^ ((14 : ℝ) / 5)
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hN_cast_pos _
  have hY_pow : Y ^ (5 : ℕ) = (N : ℝ) ^ (14 : ℕ) := by
    dsimp only [Y]
    rw [← Real.rpow_natCast ((N : ℝ) ^ ((14 : ℝ) / 5)) 5, ← Real.rpow_mul hN_cast_pos.le]
    norm_num
  have hL_pow : ((2 : ℝ) ^ (L - b * a)) ^ (5 : ℕ) < Y ^ (5 : ℕ) := by
    rw [hY_pow, ← pow_mul, mul_comm (L - b * a) 5]
    exact_mod_cast (hN_eq ▸ hlow)
  have hU_pow : Y ^ (5 : ℕ) < ((2 : ℝ) ^ (U - b * a)) ^ (5 : ℕ) := by
    rw [hY_pow, ← pow_mul, mul_comm (U - b * a) 5]
    exact_mod_cast (hN_eq ▸ hup)
  have hY_low : (2 : ℝ) ^ (L - b * a) < Y :=
    lt_of_pow_lt_pow_left₀ 5 hY_pos.le hL_pow
  have hY_up : Y < (2 : ℝ) ^ (U - b * a) :=
    lt_of_pow_lt_pow_left₀ 5 (by positivity) hU_pow
  have hq_pow : (q : ℝ) ^ a = (2 : ℝ) ^ (b * a) := by
    rw [hq]; push_cast; rw [← pow_mul]
  have hbaU : b * a ≤ U := hbaL.trans hLU
  have h_low : (2 : ℝ) ^ L < (q : ℝ) ^ a * Y := by
    rw [hq_pow]
    calc (2 : ℝ) ^ L = (2 : ℝ) ^ (b * a) * (2 : ℝ) ^ (L - b * a) := by
          rw [← pow_add, Nat.add_sub_cancel' hbaL]
      _ < (2 : ℝ) ^ (b * a) * Y := mul_lt_mul_of_pos_left hY_low (by positivity)
  have h_up : (q : ℝ) ^ a * Y < (2 : ℝ) ^ U := by
    rw [hq_pow]
    calc (2 : ℝ) ^ (b * a) * Y < (2 : ℝ) ^ (b * a) * (2 : ℝ) ^ (U - b * a) :=
          mul_lt_mul_of_pos_left hY_up (by positivity)
      _ = (2 : ℝ) ^ U := by rw [← pow_add, Nat.add_sub_cancel' hbaU]
  have hlog_low : (L : ℝ) < Real.logb 2 ((q : ℝ) ^ a * Y) := by
    have h := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h_low
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  have hlog_up : Real.logb 2 ((q : ℝ) ^ a * Y) < (U : ℝ) := by
    have h := Real.logb_lt_logb (b := 2) (by norm_num)
      (mul_pos (by rw [hq_pow]; positivity) hY_pos) h_up
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  exact ⟨h_low, h_up, hlog_low, hlog_up⟩

private def validTable1V (r : Table1Row) : Bool :=
  let b := if r.q == 2 then 1 else if r.q == 16 then 4 else 0
  (1 ≤ r.repVtoU) &&
    checkRowBounds r.q b ((r.k + 1) * r.ℓ₂) (rhoVtoU r.m r.k r.ℓ₁) (r.repVtoU - 1) (r.repVtoU + 1)

private def validTable1U (r : Table1Row) : Bool :=
  let b := if r.q == 2 then 1 else if r.q == 16 then 4 else 0
  checkRowBounds r.q b (r.m * r.ℓ₁) (rhoUtoV r.m r.k r.ℓ₂) r.uToVLo r.uToVHi

/-- Exact `V → U` complexity bounds across all 16 parameter rows of Table 1
(`article_asiacrypt.tex:91-136`,
`ω = 14 / 5`): every row satisfies `2^(v - 1) < C_{V→U} < 2^(v + 1)` and
`v - 1 < log₂ C_{V→U} < v + 1`, where `v = r.repVtoU` is the reported rounded integer. -/
theorem costVtoU_table1_bounds :
    ∀ r ∈ table1Rows,
      (2 : ℝ) ^ (r.repVtoU - 1) < costVtoU r.q r.k r.m r.ℓ₁ r.ℓ₂ ((14 : ℝ) / 5) ∧
      costVtoU r.q r.k r.m r.ℓ₁ r.ℓ₂ ((14 : ℝ) / 5) < (2 : ℝ) ^ (r.repVtoU + 1) ∧
      ((r.repVtoU - 1 : ℕ) : ℝ) <
        Real.logb 2 (costVtoU r.q r.k r.m r.ℓ₁ r.ℓ₂ ((14 : ℝ) / 5)) ∧
      Real.logb 2 (costVtoU r.q r.k r.m r.ℓ₁ r.ℓ₂ ((14 : ℝ) / 5)) <
        ((r.repVtoU + 1 : ℕ) : ℝ) := by
  have hall : table1Rows.all validTable1V = true := by decide
  intro r hr
  have hv := List.all_eq_true.mp hall r hr
  simp only [validTable1V, Bool.and_eq_true] at hv
  simpa [costVtoU_apply] using cost_bounds_of_checkRowBounds hv.2

/-- Exact `U → V` complexity bounds across all 16 parameter rows of Table 1
(`article_asiacrypt.tex:91-136`,
`ω = 14 / 5`): for the 12 rows with `ℓ₂ > 0`, `r.uToVLo = r.repUtoV - 1` and
`r.uToVHi = r.repUtoV + 1`; for the 4 rows with `ℓ₂ = 0`, formula `(1568)` lies in `(174, 175)`,
`(242, 243)`, `(263, 264)`, `(241, 242)` whereas Table 1 prints `186, 255, 275, 253`. -/
theorem costUtoV_table1_bounds :
    ∀ r ∈ table1Rows,
      (2 : ℝ) ^ r.uToVLo < costUtoV r.q r.k r.m r.ℓ₁ r.ℓ₂ ((14 : ℝ) / 5) ∧
      costUtoV r.q r.k r.m r.ℓ₁ r.ℓ₂ ((14 : ℝ) / 5) < (2 : ℝ) ^ r.uToVHi ∧
      (r.uToVLo : ℝ) < Real.logb 2 (costUtoV r.q r.k r.m r.ℓ₁ r.ℓ₂ ((14 : ℝ) / 5)) ∧
      Real.logb 2 (costUtoV r.q r.k r.m r.ℓ₁ r.ℓ₂ ((14 : ℝ) / 5)) < (r.uToVHi : ℝ) := by
  have hall : table1Rows.all validTable1U = true := by decide
  intro r hr
  have hv := List.all_eq_true.mp hall r hr
  simpa [costUtoV_apply] using cost_bounds_of_checkRowBounds hv

/-- Explicit `U → V` bounds from `(1568)` (`ω = 14 / 5`) for the 4 polynomial-time (`ℓ₂ = 0`)
rows in Table 1 (`article_asiacrypt.tex:114, 122-124`), where Table 1 prints `186, 255, 275, 253`
while
`(1568)` evaluates strictly inside `(174, 175)`, `(242, 243)`, `(263, 264)`, `(241, 242)`. -/
theorem costUtoV_table1_ell2_zero_bounds :
    ((174 : ℝ) < Real.logb 2 (costUtoV 2 17 37 4 0 ((14 : ℝ) / 5)) ∧
      Real.logb 2 (costUtoV 2 17 37 4 0 ((14 : ℝ) / 5)) < 175) ∧
    ((242 : ℝ) < Real.logb 2 (costUtoV 2 23 43 5 0 ((14 : ℝ) / 5)) ∧
      Real.logb 2 (costUtoV 2 23 43 5 0 ((14 : ℝ) / 5)) < 243) ∧
    ((263 : ℝ) < Real.logb 2 (costUtoV 2 33 47 5 0 ((14 : ℝ) / 5)) ∧
      Real.logb 2 (costUtoV 2 33 47 5 0 ((14 : ℝ) / 5)) < 264) ∧
    ((241 : ℝ) < Real.logb 2 (costUtoV 2 41 53 4 0 ((14 : ℝ) / 5)) ∧
      Real.logb 2 (costUtoV 2 41 53 4 0 ((14 : ℝ) / 5)) < 242) := by
  have h := costUtoV_table1_bounds
  have h1 : ⟨2, 17, 37, 4, 0, 35, 186, 174, 175, 35⟩ ∈ table1Rows := by decide
  have h2 : ⟨2, 23, 43, 5, 0, 38, 255, 242, 243, 38⟩ ∈ table1Rows := by decide
  have h3 : ⟨2, 33, 47, 5, 0, 41, 275, 263, 264, 41⟩ ∈ table1Rows := by decide
  have h4 : ⟨2, 41, 53, 4, 0, 41, 253, 241, 242, 41⟩ ∈ table1Rows := by decide
  exact ⟨⟨(h _ h1).2.2.1, (h _ h1).2.2.2⟩, ⟨(h _ h2).2.2.1, (h _ h2).2.2.2⟩,
    ⟨(h _ h3).2.2.1, (h _ h3).2.2.2⟩, ⟨(h _ h4).2.2.1, (h _ h4).2.2.2⟩⟩

private def validTable1Min (r : Table1Row) : Bool :=
  (r.repMin == min r.repVtoU r.repUtoV) &&
    (r.repMin - 1 ≤ r.repVtoU - 1) && (r.repMin - 1 ≤ r.uToVLo) &&
    ((r.repVtoU + 1 ≤ r.repMin + 1) || (r.uToVHi ≤ r.repMin + 1))

/-- Exact winning attack complexity bounds `v_min - 1 < hybridCostLog2 < v_min + 1` across
all 16 rows of Table 1 (`article_asiacrypt.tex:91-136, 1509-1511`, `ω = 14 / 5`), including the four
`ℓ₂ = 0`
rows (`35, 38, 41, 41`) and the `ℓ₁ = 0` row (`49`). -/
theorem hybridCostLog2_table1 :
    ∀ r ∈ table1Rows,
      r.repMin = min r.repVtoU r.repUtoV ∧
      ((r.repMin - 1 : ℕ) : ℝ) < hybridCostLog2 r.q r.k r.m r.ℓ₁ r.ℓ₂ ((14 : ℝ) / 5) ∧
      hybridCostLog2 r.q r.k r.m r.ℓ₁ r.ℓ₂ ((14 : ℝ) / 5) < ((r.repMin + 1 : ℕ) : ℝ) := by
  have hall : table1Rows.all validTable1Min = true := by decide
  intro r hr
  have hm := List.all_eq_true.mp hall r hr
  simp only [validTable1Min, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hm
  rcases hm with ⟨⟨⟨hmin, hloV⟩, hloU⟩, hhi⟩
  have hV := costVtoU_table1_bounds r hr
  have hU := costUtoV_table1_bounds r hr
  refine ⟨hmin, ?_, ?_⟩
  · rw [hybridCostLog2_apply, lt_min_iff]
    exact ⟨lt_of_le_of_lt (Nat.cast_le.mpr hloV) hV.2.2.1,
      lt_of_le_of_lt (Nat.cast_le.mpr hloU) hU.2.2.1⟩
  · rw [hybridCostLog2_apply, min_lt_iff]
    rcases hhi with hhiV | hhiU
    · exact Or.inl (lt_of_lt_of_le hV.2.2.2 (Nat.cast_le.mpr hhiV))
    · exact Or.inr (lt_of_lt_of_le hU.2.2.2 (Nat.cast_le.mpr hhiU))

end ComplexityAndTable1

section AppendicesMacaulay

/-- Number of columns `binom(n + D, D)` of the degree-`D` Macaulay matrix in `n` affine
variables (`article_asiacrypt.tex:1519-1648`). -/
def macaulayColCount (n D : ℕ) : ℕ :=
  Nat.choose (n + D) D

theorem macaulayColCount_def : macaulayColCount = fun n D ↦ Nat.choose (n + D) D := by rfl

@[simp]
theorem macaulayColCount_apply (n D : ℕ) : macaulayColCount n D = Nat.choose (n + D) D := by rfl

private def finLeEquivFinSuccEq (n D : ℕ) :
    {f : Fin n → ℕ // ∑ i : Fin n, f i ≤ D} ≃
      {g : Fin (n + 1) → ℕ // ∑ i : Fin (n + 1), g i = D} where
  toFun f := ⟨Fin.snoc f.1 (D - ∑ i : Fin n, f.1 i), by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have h := f.2
    omega⟩
  invFun g := ⟨fun i ↦ g.1 (Fin.castSucc i), by
    have h := g.2
    rw [Fin.sum_univ_castSucc] at h
    dsimp only
    omega⟩
  left_inv f := by
    ext i
    simp [Fin.snoc_castSucc]
  right_inv g := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ by simp [Fin.snoc_castSucc]) i
    have h := g.2
    rw [Fin.sum_univ_castSucc] at h
    simp only [Fin.snoc_last]
    omega

private noncomputable def finFunEqEquivAntidiag (N D : ℕ) :
    {g : Fin N → ℕ // ∑ i : Fin N, g i = D} ≃
      (Finset.univ : Finset (Fin N)).finsuppAntidiag D :=
  let e0 : Fin N ≃ ↥(Finset.univ : Finset (Fin N)) :=
    (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
  let e₁ : {g : Fin N → ℕ // ∑ i : Fin N, g i = D} ≃
      {P : Fin N →₀ ℕ // P.sum (fun _ e ↦ e) = D} :=
    Equiv.subtypeEquiv Finsupp.equivFunOnFinite.symm fun g ↦ by
      simp [Finsupp.sum_fintype]
  let eDom : (Fin N →₀ ℕ) ≃ (↥(Finset.univ : Finset (Fin N)) →₀ ℕ) :=
    AddEquiv.toEquiv (Finsupp.domCongr e0)
  let e₂ : {P : Fin N →₀ ℕ // P.sum (fun _ e ↦ e) = D} ≃
      {P : ↥(Finset.univ : Finset (Fin N)) →₀ ℕ // (P.sum fun _ ↦ id) = D} :=
    Equiv.subtypeEquiv eDom fun P ↦ by
      simp only [eDom, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, Finsupp.domCongr_apply,
        Finsupp.sum_equivMapDomain, id_eq]
  (e₁.trans e₂).trans
    (Finset.finsuppAntidiagEquivSubtype (Finset.univ : Finset (Fin N)) D).symm

/-- Stars-and-bars bijection between monomials of total degree `≤ D` in `n` variables
`{α : Fin n →₀ ℕ // α.sum (fun _ e ↦ e) ≤ D}` and `Sym (Fin (n + 1)) D`
(`article_asiacrypt.tex:1519-1648`). -/
noncomputable def monomialLeEquivSym (n D : ℕ) :
    {α : Fin n →₀ ℕ // α.sum (fun _ e ↦ e) ≤ D} ≃ Sym (Fin (n + 1)) D :=
  let e₁ : {α : Fin n →₀ ℕ // α.sum (fun _ e ↦ e) ≤ D} ≃
      {f : Fin n → ℕ // ∑ i : Fin n, f i ≤ D} :=
    Equiv.subtypeEquiv Finsupp.equivFunOnFinite fun α ↦ by
      simp [Finsupp.sum_fintype]
  let e₂ := (finLeEquivFinSuccEq n D).trans (finFunEqEquivAntidiag (n + 1) D)
  let e₃ := Finset.finsuppAntidiagEquiv (Finset.univ : Finset (Fin (n + 1))) D
  let e₄ := Sym.equivCongr (Equiv.subtypeUnivEquiv (Finset.mem_univ : ∀ x : Fin (n + 1), _))
    (n := D)
  ((e₁.trans e₂).trans e₃).trans e₄

/-- Exact count of monomials of degree `≤ D` in `n` variables via `Fintype.card`:
`Fintype.card {α : Fin n →₀ ℕ // α.sum (fun _ e ↦ e) ≤ D} = macaulayColCount n D`
(`article_asiacrypt.tex:1519-1648`). -/
theorem card_monomialLe_eq_macaulayColCount (n D : ℕ)
    [Fintype {α : Fin n →₀ ℕ // α.sum (fun _ e ↦ e) ≤ D}] :
    Fintype.card {α : Fin n →₀ ℕ // α.sum (fun _ e ↦ e) ≤ D} = macaulayColCount n D := by
  rw [Fintype.card_congr (monomialLeEquivSym n D), Sym.card_sym_eq_choose, Fintype.card_fin,
    macaulayColCount_apply]
  congr 1
  omega

/-- Exact count of monomials of degree `≤ D` in `n` variables as `Nat.choose (n + D) D`. -/
theorem card_monomialLe_eq_choose (n D : ℕ)
    [Fintype {α : Fin n →₀ ℕ // α.sum (fun _ e ↦ e) ≤ D}] :
    Fintype.card {α : Fin n →₀ ℕ // α.sum (fun _ e ↦ e) ≤ D} = Nat.choose (n + D) D :=
  (card_monomialLe_eq_macaulayColCount n D).trans (macaulayColCount_apply n D)

/-- Exact count of monomials of degree `≤ D` in `n` variables via `Nat.card`:
`Nat.card {α : Fin n →₀ ℕ // α.sum (fun _ e ↦ e) ≤ D} = macaulayColCount n D`. -/
theorem natCard_monomialLe_eq_macaulayColCount (n D : ℕ) :
    Nat.card {α : Fin n →₀ ℕ // α.sum (fun _ e ↦ e) ≤ D} = macaulayColCount n D := by
  let _ : Fintype {α : Fin n →₀ ℕ // α.sum (fun _ e ↦ e) ≤ D} :=
    Fintype.ofEquiv (Sym (Fin (n + 1)) D) (monomialLeEquivSym n D).symm
  rw [Nat.card_eq_fintype_card, card_monomialLe_eq_macaulayColCount]

/-- Concrete verification of all 11 Macaulay column counts (`D = 2, 3, 4`, `n = ρ - 1`) in
Appendix A (`article_asiacrypt.tex:1519-1598`, `guess-V-solve-U` direction). -/
theorem appendixA_macaulayColCount :
    let rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
      [ (2, 2, 4, 1, 28, 84, 210),
        (2, 3, 4, 1, 36, 120, 330),
        (2, 3, 6, 1, 55, 220, 715),
        (2, 6, 7, 1, 105, 560, 2380),
        (2, 5, 7, 1, 91, 455, 1820),
        (2, 4, 7, 1, 78, 364, 1365),
        (2, 4, 7, 2, 153, 969, 4845),
        (2, 4, 5, 1, 55, 220, 715),
        (2, 3, 5, 1, 45, 165, 495),
        (2, 2, 5, 1, 36, 120, 330),
        (2, 4, 5, 2, 120, 680, 3060) ]
    ∀ r ∈ rows,
      macaulayColCount (rhoVtoU r.2.2.1 r.2.1 r.2.2.2.1 - 1) 2 = r.2.2.2.2.1 ∧
      macaulayColCount (rhoVtoU r.2.2.1 r.2.1 r.2.2.2.1 - 1) 3 = r.2.2.2.2.2.1 ∧
      macaulayColCount (rhoVtoU r.2.2.1 r.2.1 r.2.2.2.1 - 1) 4 = r.2.2.2.2.2.2 := by
  decide

/-- Concrete verification of all 9 compiled Macaulay column counts (`D = 2, 3, 4`, `n = ρ_H - 1`)
in Appendix B (`article_asiacrypt.tex:1599-1648`, `guess-U-solve-V` direction). -/
theorem appendixB_macaulayColCount :
    let rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
      [ (2, 2, 4, 1, 45, 165, 495),
        (2, 3, 4, 1, 36, 120, 330),
        (2, 3, 4, 2, 78, 364, 1365),
        (2, 3, 6, 1, 136, 816, 3876),
        (2, 6, 7, 1, 105, 560, 2380),
        (2, 4, 5, 1, 55, 220, 715),
        (2, 3, 5, 1, 78, 364, 1365),
        (2, 2, 5, 1, 78, 364, 1365),
        (2, 4, 5, 2, 120, 680, 3060) ]
    ∀ r ∈ rows,
      macaulayColCount (rhoUtoV r.2.2.1 r.2.1 r.2.2.2.1 - 1) 2 = r.2.2.2.2.1 ∧
      macaulayColCount (rhoUtoV r.2.2.1 r.2.1 r.2.2.2.1 - 1) 3 = r.2.2.2.2.2.1 ∧
      macaulayColCount (rhoUtoV r.2.2.1 r.2.1 r.2.2.2.1 - 1) 4 = r.2.2.2.2.2.2 := by
  decide

end AppendicesMacaulay

section ErrataCounterexamples

private lemma char2_add_self {E : Type*} [Ring E] [Algebra (ZMod 2) E] (x : E) : x + x = 0 := by
  have h2 : (2 : E) = 0 := by
    calc (2 : E) = algebraMap (ZMod 2) E (2 : ZMod 2) :=
          (map_ofNat (algebraMap (ZMod 2) E) 2).symm
      _ = algebraMap (ZMod 2) E 0 := by rw [show (2 : ZMod 2) = 0 by decide]
      _ = 0 := map_zero _
  calc x + x = 2 * x := (two_mul x).symm
    _ = 0 := by rw [h2, zero_mul]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private noncomputable def nonBinaryFieldElem (n : ℕ) (hn : 2 ≤ n) :
    {α : GaloisField 2 n // α ≠ 0 ∧ α ≠ 1} := by
  classical
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 n (by omega)
  let S : Finset (GaloisField 2 n) := {0, 1}
  have h2n : 2 < 2 ^ n := by
    calc 2 < 2 ^ 2 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hS : S.card < Fintype.card (GaloisField 2 n) := by
    rw [hcard]
    exact (Finset.card_le_two).trans_lt h2n
  have hex : (Finset.univ \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (GaloisField 2 n)) ⊆ S :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hc := Finset.card_le_card hsub
    rw [Finset.card_univ] at hc
    omega
  refine ⟨hex.choose, ?_⟩
  have hmem := Finset.mem_sdiff.mp hex.choose_spec
  simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
  exact hmem.2

private lemma f8Generator_powerBasis_li :
    let α : GaloisField 2 3 := (nonBinaryFieldElem 3 (by decide)).1
    LinearIndependent (ZMod 2) (fun i : Fin 3 ↦ α ^ (i : ℕ)) := by
  intro α
  have hα0 : α ≠ 0 := (nonBinaryFieldElem 3 (by decide)).2.1
  have hα1 : α ≠ 1 := (nonBinaryFieldElem 3 (by decide)).2.2
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 3) = 8 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 3 (by decide)
  have hpow7 : α ^ 7 = 1 := by
    simpa [hcard] using FiniteField.pow_card_sub_one_eq_one α hα0
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • (1 : GaloisField 2 3) + c 1 • α + c 2 • α ^ 2 = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hc
  have hzero : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
    rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (c 1) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (c 2) with h2 | h2
    · exact ⟨h0, h1, h2⟩
    · exfalso
      simp only [h0, h1, h2, zero_smul, zero_add, one_smul] at hsum
      exact hα0 (mul_self_eq_zero.mp (sq α ▸ hsum))
    · exfalso
      simp only [h0, h1, h2, zero_smul, zero_add, add_zero, one_smul] at hsum
      exact hα0 hsum
    · exfalso
      simp only [h0, h1, h2, zero_smul, zero_add, one_smul] at hsum
      have hfac : α * (1 + α) = 0 := by
        calc α * (1 + α) = α + α ^ 2 := by ring
          _ = 0 := hsum
      rcases mul_eq_zero.mp hfac with h | h
      · exact hα0 h
      · apply hα1
        calc α = (1 + α) + 1 := by rw [add_comm 1 α, add_assoc, char2_add_self, add_zero]
          _ = 1 := by rw [h, zero_add]
    · exfalso
      simp only [h0, h1, h2, zero_smul, add_zero, one_smul] at hsum
      exact one_ne_zero hsum
    · exfalso
      simp only [h0, h1, h2, zero_smul, add_zero, one_smul] at hsum
      have hsq : (1 + α) * (1 + α) = 0 := by
        calc (1 + α) * (1 + α) = 1 + (α + α) + α ^ 2 := by ring
          _ = 1 + α ^ 2 := by rw [char2_add_self, add_zero]
          _ = 0 := hsum
      have h1a : 1 + α = 0 := mul_self_eq_zero.mp hsq
      apply hα1
      calc α = (1 + α) + 1 := by rw [add_comm 1 α, add_assoc, char2_add_self, add_zero]
        _ = 1 := by rw [h1a, zero_add]
    · exfalso
      simp only [h0, h1, h2, zero_smul, add_zero, one_smul] at hsum
      apply hα1
      calc α = (1 + α) + 1 := by rw [add_comm 1 α, add_assoc, char2_add_self, add_zero]
        _ = 1 := by rw [hsum, zero_add]
    · exfalso
      simp only [h0, h1, h2, one_smul] at hsum
      have hcub : α ^ 3 = 1 := by
        have hmul : (1 + α) * (1 + α + α ^ 2) = 1 + α ^ 3 := by
          calc (1 + α) * (1 + α + α ^ 2)
              = 1 + (α + α) + (α ^ 2 + α ^ 2) + α ^ 3 := by ring
            _ = 1 + α ^ 3 := by rw [char2_add_self, char2_add_self, add_zero, add_zero]
        have h13 : 1 + α ^ 3 = 0 := by rw [← hmul, hsum, mul_zero]
        calc α ^ 3 = (1 + α ^ 3) + 1 := by
              rw [add_comm 1 (α ^ 3), add_assoc, char2_add_self, add_zero]
          _ = 1 := by rw [h13, zero_add]
      apply hα1
      calc α = α * (α ^ 3) ^ 2 := by rw [hcub, one_pow, mul_one]
        _ = α ^ 7 := by ring
        _ = 1 := hpow7
  intro i
  fin_cases i
  · exact hzero.1
  · exact hzero.2.1
  · exact hzero.2.2

/-- **Refutation of Proposition `prop:main_prop` (`article_asiacrypt.tex:441-464`)**:
Over `F = ZMod 2`, `E = GaloisField 2 3`, `k = 1`, `m = 3` (the minimal binary instance, since
at `m = 2` one has `GL₂(F₂) = F₄ˣ ⋊ Gal(F₄/F₂)` preserving `F₄`-lines), taking basis
`γ = (1, α, α²)` with `α ∉ F₂`, `g = ![1, α]`, `U = L` with `L = I + E_{0,2} ∈ GL₃(F₂)`,
and `V = 1`, the compressed code `S = compressedCode C U V` is equivalent to
`matrixGabidulinCode γ g 1`, `U` and `V` have full ranks `3` and `2`, and `g` is `F₂`-linearly
independent, yet `colExpand γ (S)` is not annihilated by any nonzero `h ∈ E²`. -/
theorem prop_main_prop_counterexample :
    ∃ (γ : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3))
      (g : Fin 2 → GaloisField 2 3)
      (U : Matrix (Fin 3) (Fin 3) (ZMod 2))
      (V : Matrix (Fin 2) (Fin 2) (ZMod 2)),
      LinearIndependent (ZMod 2) g ∧
      U.rank = 3 ∧ V.rank = 2 ∧
      let C := RankMetric.matrixGabidulinCode γ g 1
      let S := compressedCode C U V
      IsMatrixCodeEquiv S (RankMetric.matrixGabidulinCode γ g 1) ∧
      ¬ ∃ h : Fin 2 → GaloisField 2 3, h ≠ 0 ∧
        ((S.map (colExpand γ).toLinearMap :
            Submodule (ZMod 2) (Fin 2 → GaloisField 2 3)) :
          Set (Fin 2 → GaloisField 2 3)) = {x | h ⬝ᵥ x = 0} := by
  let α : GaloisField 2 3 := (nonBinaryFieldElem 3 (by decide)).1
  have hm : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 :=
    GaloisField.finrank (p := 2) (n := 3) (by decide)
  let b : Fin 3 → GaloisField 2 3 := fun i ↦ α ^ (i : ℕ)
  have hb_li : LinearIndependent (ZMod 2) b := f8Generator_powerBasis_li
  let γ : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3) :=
    basisOfLinearIndependentOfCardEqFinrank' b hb_li (by rw [hm, Fintype.card_fin])
  have hγ0 : γ 0 = 1 := by
    simp [γ, b, coe_basisOfLinearIndependentOfCardEqFinrank']
  have hγ1 : γ 1 = α := by
    simp [γ, b, coe_basisOfLinearIndependentOfCardEqFinrank']
  have hγ2 : γ 2 = α ^ 2 := by
    simp [γ, b, coe_basisOfLinearIndependentOfCardEqFinrank']
  let g : Fin 2 → GaloisField 2 3 := ![1, α]
  have hg_eq : g = γ ∘ Fin.castLE (by decide : 2 ≤ 3) := by
    ext i; fin_cases i <;> simp [g, hγ0, hγ1]
  have hg_li : LinearIndependent (ZMod 2) g := by
    rw [hg_eq]
    exact γ.linearIndependent.comp _ (Fin.castLE_injective _)
  let Lmat : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 0, 1; 0, 1, 0; 0, 0, 1]
  have hLL : Lmat * Lmat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  let L : GL (Fin 3) (ZMod 2) := ⟨Lmat, Lmat, hLL, hLL⟩
  let U : Matrix (Fin 3) (Fin 3) (ZMod 2) := L.val
  let V : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
  have hU_rk : U.rank = 3 := by
    apply le_antisymm ((Matrix.rank_le_card_height U).trans (by simp))
    calc 3 = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).rank := by simp
      _ = (L.val * L.val).rank := by rw [show L.val * L.val = 1 from hLL]
      _ ≤ U.rank := Matrix.rank_mul_le_left _ _
  have hV_rk : V.rank = 2 := by simp [V]
  refine ⟨γ, g, U, V, hg_li, hU_rk, hV_rk, ?_⟩
  intro C S
  have hS_eq : S = C.map (mulLeftRightMap L.val (1 : GL (Fin 2) (ZMod 2)).val) := by
    ext Y
    simp only [S, mem_compressedCode_iff, Submodule.mem_map, mulLeftRightMap_apply, U, V]
    rfl
  have hS_equiv : IsMatrixCodeEquiv S C := by
    refine isMatrixCodeEquiv_symm ?_
    rw [isMatrixCodeEquiv_def]
    exact ⟨L, 1, hS_eq⟩
  refine ⟨hS_equiv, ?_⟩
  rintro ⟨h, hh_ne, hset⟩
  have hmem_of_gab : ∀ x ∈ RankMetric.gabidulinCode (ZMod 2) g 1,
      h ⬝ᵥ colExpand γ (U * RankMetric.basisCoordMatrix γ x) = 0 := by
    intro x hx
    have hxC : RankMetric.basisCoordMatrix γ x ∈ C :=
      RankMetric.mem_matrixGabidulinCode_iff.mpr ⟨x, hx, rfl⟩
    have hxS : U * RankMetric.basisCoordMatrix γ x ∈ S := by
      rw [hS_eq, Submodule.mem_map]
      exact ⟨_, hxC, by simp [mulLeftRightMap_apply, U]⟩
    have hxCol : colExpand γ (U * RankMetric.basisCoordMatrix γ x) ∈
        (S.map (colExpand γ).toLinearMap : Submodule (ZMod 2) (Fin 2 → GaloisField 2 3)) :=
      Submodule.mem_map.mpr ⟨_, hxS, rfl⟩
    have hxMem : colExpand γ (U * RankMetric.basisCoordMatrix γ x) ∈ {y | h ⬝ᵥ y = 0} := by
      rw [← hset]; exact hxCol
    exact hxMem
  have hx1 : ![1, α] ∈ RankMetric.gabidulinCode (ZMod 2) g 1 := by
    refine ⟨![1], ?_⟩
    ext j; fin_cases j <;> simp [g]
  have hx2 : ![α, α ^ 2] ∈ RankMetric.gabidulinCode (ZMod 2) g 1 := by
    refine ⟨![α], ?_⟩
    ext j; fin_cases j <;> simp [g, sq]
  have hcol1 : colExpand γ (U * RankMetric.basisCoordMatrix γ ![1, α]) = ![1, α] := by
    have hM : RankMetric.basisCoordMatrix γ ![1, α] = !![1, 0; 0, 1; 0, 0] := by
      ext i j
      rw [RankMetric.basisCoordMatrix_apply]
      fin_cases j
      · have h0 : ![1, α] 0 = γ 0 := hγ0.symm
        change γ.repr (![1, α] 0) i = !![1, 0; 0, 1; 0, 0] i 0
        rw [h0, γ.repr_self, Finsupp.single_apply]
        fin_cases i <;> decide
      · have h1 : ![1, α] 1 = γ 1 := hγ1.symm
        change γ.repr (![1, α] 1) i = !![1, 0; 0, 1; 0, 0] i 1
        rw [h1, γ.repr_self, Finsupp.single_apply]
        fin_cases i <;> decide
    have hUM : U * RankMetric.basisCoordMatrix γ ![1, α] = !![1, 0; 0, 1; 0, 0] := by
      rw [hM]
      change Lmat * !![1, 0; 0, 1; 0, 0] = !![1, 0; 0, 1; 0, 0]
      ext i j; fin_cases i <;> fin_cases j <;> decide
    ext j; rw [hUM, colExpand_apply]; fin_cases j <;> simp [Fin.sum_univ_three, hγ0, hγ1, hγ2]
  have hcol2 : colExpand γ (U * RankMetric.basisCoordMatrix γ ![α, α ^ 2]) = ![α, 1 + α ^ 2] := by
    have hM : RankMetric.basisCoordMatrix γ ![α, α ^ 2] = !![0, 0; 1, 0; 0, 1] := by
      ext i j
      rw [RankMetric.basisCoordMatrix_apply]
      fin_cases j
      · have h1 : ![α, α ^ 2] 0 = γ 1 := hγ1.symm
        change γ.repr (![α, α ^ 2] 0) i = !![0, 0; 1, 0; 0, 1] i 0
        rw [h1, γ.repr_self, Finsupp.single_apply]
        fin_cases i <;> decide
      · have h2 : ![α, α ^ 2] 1 = γ 2 := hγ2.symm
        change γ.repr (![α, α ^ 2] 1) i = !![0, 0; 1, 0; 0, 1] i 1
        rw [h2, γ.repr_self, Finsupp.single_apply]
        fin_cases i <;> decide
    have hUM : U * RankMetric.basisCoordMatrix γ ![α, α ^ 2] = !![0, 1; 1, 0; 0, 1] := by
      rw [hM]
      change Lmat * !![0, 0; 1, 0; 0, 1] = !![0, 1; 1, 0; 0, 1]
      ext i j; fin_cases i <;> fin_cases j <;> decide
    ext j; rw [hUM, colExpand_apply]; fin_cases j <;> simp [Fin.sum_univ_three, hγ0, hγ1, hγ2]
  have heq1 : h 0 + h 1 * α = 0 := by
    have := hmem_of_gab _ hx1
    rw [hcol1] at this
    simpa [dotProduct, Fin.sum_univ_two] using this
  have heq2 : h 0 * α + h 1 * (1 + α ^ 2) = 0 := by
    have := hmem_of_gab _ hx2
    rw [hcol2] at this
    simpa [dotProduct, Fin.sum_univ_two] using this
  have hh0 : h 0 = h 1 * α := by
    have h2 : (h 1 * α) + (h 1 * α) = 0 := char2_add_self _
    calc h 0 = h 0 + (h 1 * α + h 1 * α) := by rw [h2, add_zero]
      _ = (h 0 + h 1 * α) + h 1 * α := by ring
      _ = h 1 * α := by rw [heq1, zero_add]
  have hh1_ne : h 1 ≠ 0 := by
    intro hh1
    apply hh_ne
    ext j
    fin_cases j
    · simp [hh0, hh1]
    · simp [hh1]
  have hh1 : h 1 = 0 := by
    rw [hh0] at heq2
    have hchar : h 1 * α * α + h 1 * (1 + α ^ 2) = h 1 := by
      calc h 1 * α * α + h 1 * (1 + α ^ 2)
          = h 1 + h 1 * (α ^ 2 + α ^ 2) := by ring
        _ = h 1 := by rw [char2_add_self _, mul_zero, add_zero]
    rwa [hchar] at heq2
  exact hh1_ne hh1

private lemma rowTrunc_zero_eq_one (m : ℕ) :
    rowTrunc m 0 (ZMod 2) = 1 := by
  ext i j
  change rowTrunc m 0 (ZMod 2) i (Fin.castAdd 0 j) = (1 : Matrix (Fin m) (Fin m) (ZMod 2)) i j
  rw [rowTrunc_castAdd]

private lemma colExtend_zero_one (m : ℕ) :
    colExtend m 0 (1 : Matrix (Fin m) (Fin m) (ZMod 2)) = 1 := by
  ext i j
  change colExtend m 0 (1 : Matrix (Fin m) (Fin m) (ZMod 2)) (Fin.castAdd 0 i) j =
    (1 : Matrix (Fin m) (Fin m) (ZMod 2)) i j
  rw [colExtend_castAdd]

/-- **Decodable counterexample to Appendix C's omitted left scrambler (`article_asiacrypt.tex:1708,
1753-1755`)**: over `F = ZMod 2`, `E = GaloisField 2 3`, `k = 1`, `m = 3`, `ℓ₁ = ℓ₂ = 0`, `r = 1`
(so `2 * r < m - k + 1` holds and honest Gabidulin decoding succeeds), choosing `P ≠ 1`, `Q = 1`,
`μ = 0`, and nonzero rank-1 `Err` still violates `Y - E' * Q = ∑ μ_i M_i`, while the sound
full-block equation with `P` holds. -/
theorem appendixD_omitted_scrambler_decodable_counterexample :
    ∃ (sk : EGMCSecret (ZMod 2) (GaloisField 2 3) 1 3 3 0 0)
      (μ : Fin (1 * 3) → ZMod 2)
      (Err : Matrix (Fin (3 + 0)) (Fin (3 + 0)) (ZMod 2)),
      sk.P ≠ 1 ∧ sk.Q = 1 ∧ Err ≠ 0 ∧ Err.rank ≤ 1 ∧ 2 * 1 < 3 - 1 + 1 ∧
      let M := rrcTransform sk.P sk.Q sk.B sk.R sk.R' sk.R''
      let Y := egmcMcElieceEncrypt M μ Err
      let E' : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
        rowTrunc 3 0 (ZMod 2) * (sk.P⁻¹.val * Err * sk.Q⁻¹.val) *
          colExtend 3 0 (1 : Matrix (Fin 3) (Fin 3) (ZMod 2))
      Y - E' * sk.Q.val ≠ ∑ i : Fin (1 * 3), μ i • M i ∧
      ∃ (N : Matrix (Fin 3) (Fin 0) (ZMod 2)) (N' : Matrix (Fin 0) (Fin 3) (ZMod 2))
        (N'' : Matrix (Fin 0) (Fin 0) (ZMod 2)),
        Y - sk.P.val * blockEmbed E' N N' N'' * sk.Q.val = ∑ i : Fin (1 * 3), μ i • M i := by
  let α : GaloisField 2 3 := (nonBinaryFieldElem 3 (by decide)).1
  have hm : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 :=
    GaloisField.finrank (p := 2) (n := 3) (by decide)
  let b : Fin 3 → GaloisField 2 3 := fun i ↦ α ^ (i : ℕ)
  have hb_li : LinearIndependent (ZMod 2) b := f8Generator_powerBasis_li
  let γ : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3) :=
    basisOfLinearIndependentOfCardEqFinrank' b hb_li (by rw [hm, Fintype.card_fin])
  let Pmat : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 1, 0; 0, 1, 0; 0, 0, 1]
  have hPP : Pmat * Pmat = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  let P : GL (Fin 3) (ZMod 2) := ⟨Pmat, Pmat, hPP, hPP⟩
  let sk : EGMCSecret (ZMod 2) (GaloisField 2 3) 1 3 3 0 0 :=
    { γ := γ
      g := b
      hg := hb_li
      B := gabidulinMatrixBasis γ b
      hB_li := linearIndependent_gabidulinMatrixBasis γ hb_li (by decide)
      hB_span := span_gabidulinMatrixBasis γ hb_li (by decide)
      P := P
      Q := 1
      R := fun _ ↦ 0
      R' := fun _ ↦ 0
      R'' := fun _ ↦ 0 }
  let μ : Fin (1 * 3) → ZMod 2 := 0
  let Err : Matrix (Fin (3 + 0)) (Fin (3 + 0)) (ZMod 2) :=
    Matrix.vecMulVec ![0, 1, 0] ![1, 0, 0]
  have hP_ne : sk.P ≠ 1 := by
    intro h
    have h01 := congr_fun (congr_fun (congrArg (fun g : GL (Fin 3) (ZMod 2) ↦ g.val) h) 0) 1
    change Pmat 0 1 = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 1 at h01
    revert h01; decide
  have hQ_eq : sk.Q = 1 := rfl
  have hErr_ne : Err ≠ 0 := by
    intro h
    have h10 := congr_fun (congr_fun h 1) 0
    simp [Err] at h10
  have hErr_rk : Err.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  refine ⟨sk, μ, Err, hP_ne, hQ_eq, hErr_ne, hErr_rk, by decide, ?_⟩
  intro M Y E'
  constructor
  · intro hbad
    have hY : Y = Err := by simp [Y, egmcMcElieceEncrypt_def, μ]
    have hE' : E' = Pmat * Err := by
      dsimp only [E']
      rw [rowTrunc_zero_eq_one 3, colExtend_zero_one 3]
      simp only [sk, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
      rfl
    have hQval : sk.Q.val = 1 := rfl
    have hrhs : ∑ i : Fin (1 * 3), μ i • M i = 0 := by simp [μ]
    rw [hY, hE', hQval, Matrix.mul_one, hrhs] at hbad
    have hentry := congr_fun (congr_fun hbad 0) 0
    revert hentry
    decide
  · exact (egmcMcEliece_decrypt_fullBlock_residual sk μ Err).1

end ErrataCounterexamples

end Papers.arxiv_2608_03328
