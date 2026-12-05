module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn E. Hare, Franklin Mendivil, "The
   attainable almost sure large dimensions", arXiv:2604.09899, https://arxiv.org/abs/2604.09899.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09899.TwoSimilarities.Bridge

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Similarity Random Moran IFS: Proposition 13 and Figure 1 Examples

Specializes Section 6's minimization theory to two equally likely IFSs (Proposition 13, both on
the combinatorial envelope `M` and on the actual random measure dimension `upperPhiDimMeasure`),
establishes the sharp boundary criterion `1/2 < p₀ ↔ 0 < β₁ - α₁` (together with the
counterexample at `β₁ = α₁`), and formalizes the two concrete Figure 1 witnesses
(`L = 10, a = 1/2` and `L = 3, a = 1/3`).

## Main declarations

- `twoIFSConfig`, `twoIFS_case_i`, `twoIFS_case_ii`, `twoIFS_case_iii`,
  `twoIFS_case_i_upperPhiDimMeasure`, `twoIFS_case_ii_upperPhiDimMeasure`,
  `errata_twoIFS_p0_eq_half`: Proposition 13, its measure-dimension specialization, and the
  counterexample to strict `p₀ > 1/2` when `β₁ = α₁`.
- `fig1TopConfig`, `fig1Top_isStronglySeparated`, `fig1Top_min_at_join`, `fig1Top_ae_gap`:
  Figure 1 top witness (`L = 10, a = 1/2`).
- `fig1BottomConfig`, `fig1Bottom_isStronglySeparated`, `fig1Bottom_min_at_S2`,
  `fig1Bottom_ae_gap`: Figure 1 bottom witness (`L = 3, a = 1/3`).

## Source correspondence

Formalizes Figure 1 and its Remark (lines 1669–1716 and 1949–1955) and Proposition 13
(Section 6.4, lines 1957–2009) of
`RangeLargeDimFunc_arxiv.tex` (`arXiv:2604.09899v1`).

## Formalization notes

Proposition 13(ii) (`arXiv:2604.09899v1`, line 1978) states `p₀ > 1/2` assuming
`β₂ - α₂ ≥ 0`; when `β₂ = α₂`, `p₀ = 1/2`. Proved sharp (`1/2 < p₀ ↔ 0 < β₁ - α₁` in
0-based indexing) in `twoIFS_case_ii` and witnessed in `errata_twoIFS_p0_eq_half`.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Metric Set

namespace Papers.arxiv_2604_09899.TwoSimilarities

open Papers.arxiv_2604_09899

/-! ### Proposition 13: Special Case of Two Equally Likely IFSs (lines 1957–2009) -/

section TwoIFSSpecialCase

/-- Canonical `TwoSimConfig` for two equally likely two-similarity IFSs (`L = 2, π = ![1/2, 1/2]`)
with contraction factors `(a^α₀, a^β₀)` and `(a^α₁, a^β₁)` satisfying `β₀ - α₀ > β₁ - α₁` and
`β₀ - α₀ ≥ 0`. -/
noncomputable def twoIFSConfig (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (α₀ β₀ α₁ β₁ : ℝ)
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hanti : β₁ - α₁ < β₀ - α₀) (h0 : 0 ≤ β₀ - α₀) : TwoSimConfig where
  L := 2
  hL := by decide
  a := a
  ha_pos := ha0
  ha_lt_one := ha1
  α := ![α₀, α₁]
  β := ![β₀, β₁]
  hα := fun i ↦ by fin_cases i <;> assumption
  hβ := fun i ↦ by fin_cases i <;> assumption
  π := ![1 / 2, 1 / 2]
  hπ_pos := fun i ↦ by fin_cases i <;> norm_num
  hπ_sum := by simp [Fin.sum_univ_two]; norm_num
  strictAnti_diff := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij
    exact hanti
  N := if 0 ≤ β₁ - α₁ then 2 else 1
  hN_pos := by split_ifs <;> decide
  hN_le := by split_ifs <;> decide
  diff_nonneg := fun i hi ↦ by
    split_ifs at hi with h1
    · fin_cases i
      · simpa using h0
      · simpa using h1
    · fin_cases i
      · simpa using h0
      · simp at hi
  diff_neg := fun i hi ↦ by
    split_ifs at hi with h1
    · fin_cases i <;> simp at hi
    · fin_cases i
      · simp at hi
      · exact lt_of_not_ge h1

/-- Proposition 13(i): if `β₀ - α₀ ≥ 0 > β₁ - α₁`, then `p = 1/2` is the unique minimizer of `M`
on `(0, 1)` and `M(1/2) = 2 * log 2 / ((α₀ + β₁) * |log a|)`. -/
theorem twoIFS_case_i (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (α₀ β₀ α₁ β₁ : ℝ)
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (h0 : 0 ≤ β₀ - α₀) (h1 : β₁ - α₁ < 0) :
    let cfg := twoIFSConfig a ha0 ha1 α₀ β₀ α₁ β₁ hα₀ hβ₀ hα₁ hβ₁ (by linarith) h0
    (∀ q ∈ Ioo (0 : ℝ) 1, q ≠ 1 / 2 → cfg.M (1 / 2) < cfg.M q) ∧
      cfg.M (1 / 2) = 2 * Real.log 2 / ((α₀ + β₁) * |Real.log a|) := by
  intro cfg
  have hN1 : cfg.N = 1 := by simp [cfg, twoIFSConfig, not_le.mpr h1]
  let i1 : Fin (cfg.L + 1) := ⟨1, by change 1 < 2 + 1; omega⟩
  have hS1 : cfg.S i1 = 1 / 2 := by
    rw [TwoSimConfig.S_def]
    change ∑ x : Fin 2, (if (x : ℕ) < 1 then cfg.π x else 0) = 1 / 2
    rw [Fin.sum_univ_two]; simp [cfg, twoIFSConfig]
  have hT1 : cfg.T i1 = (α₀ + β₁) / 2 := by
    rw [TwoSimConfig.T_def]
    change ∑ x : Fin 2, (if (x : ℕ) < 1 then cfg.α x * cfg.π x else cfg.β x * cfg.π x) =
      (α₀ + β₁) / 2
    rw [Fin.sum_univ_two]; simp [cfg, twoIFSConfig]; ring
  have hM_half : cfg.M (1 / 2) = cfg.f i1 (1 / 2) := by
    have hi_eq : (⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ : Fin (cfg.L + 1)) = i1 := Fin.ext hN1
    rw [← hi_eq]
    by_cases hne : α₀ = β₀
    · refine (cfg.M_half_tie_of_eq ?_).1
      have hidx : (⟨cfg.N - 1, cfg.pred_N_lt_L⟩ : Fin cfg.L) = ⟨0, by change 0 < 2; omega⟩ :=
        Fin.ext (by dsimp; rw [hN1])
      rw [hidx]; simpa [cfg, twoIFSConfig] using hne
    · refine (cfg.M_half_unique_of_ne ?_).1
      have hidx : (⟨cfg.N - 1, cfg.pred_N_lt_L⟩ : Fin cfg.L) = ⟨0, by change 0 < 2; omega⟩ :=
        Fin.ext (by dsimp; rw [hN1])
      rw [hidx]; simpa [cfg, twoIFSConfig] using hne
  have hmin := cfg.unique_min_of_S (hS1 ▸ (by norm_num : (1 : ℝ) / 2 ∈ Ioo 0 1)) (hS1 ▸ hM_half)
  rw [hS1] at hmin
  refine ⟨hmin, ?_⟩
  rw [hM_half, cfg.f_half, hT1, show cfg.a = a from rfl, abs_of_neg (Real.log_neg ha0 ha1),
    Real.log_div one_ne_zero (by norm_num), Real.log_one]
  have ha_ne := (Real.log_neg ha0 ha1).ne; have hab_ne : α₀ + β₁ ≠ 0 := by linarith
  field_simp [ha_ne, hab_ne]; ring

/-- Proposition 13(ii) and (iii) (sharpened): if `β₀ - α₀ > β₁ - α₁ ≥ 0`, then there is a unique
`θ₀ > 0` satisfying `θ₀ = 2 * log (1 + a ^ ((β₁ - α₁) * θ₀)) / ((α₀ + α₁) * |log a|)`. Setting
`p₀ = 1 / (1 + a ^ ((β₁ - α₁) * θ₀))`, `p₀` is the unique minimizer of `M` on `(0, 1)` with
`M(p₀) = θ₀`, and `1/2 < p₀ ↔ 0 < β₁ - α₁` (with `p₀ = 1/2` when `β₁ = α₁`). -/
theorem twoIFS_case_ii (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (α₀ β₀ α₁ β₁ : ℝ)
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hanti : β₁ - α₁ < β₀ - α₀) (h1 : 0 ≤ β₁ - α₁) :
    let cfg := twoIFSConfig a ha0 ha1 α₀ β₀ α₁ β₁ hα₀ hβ₀ hα₁ hβ₁ hanti (le_trans h1 hanti.le)
    ∃! θ₀ : ℝ, 0 < θ₀ ∧
      θ₀ = 2 * Real.log (1 + a ^ ((β₁ - α₁) * θ₀)) / ((α₀ + α₁) * |Real.log a|) ∧
      let p₀ := 1 / (1 + a ^ ((β₁ - α₁) * θ₀))
      p₀ ∈ Ioo (0 : ℝ) 1 ∧ (∀ q ∈ Ioo (0 : ℝ) 1, q ≠ p₀ → cfg.M p₀ < cfg.M q) ∧
        cfg.M p₀ = θ₀ ∧ (1 / 2 < p₀ ↔ 0 < β₁ - α₁) := by
  intro cfg
  set d := β₁ - α₁; set C := (α₀ + α₁) * |Real.log a|
  have hC : 0 < C := mul_pos (by linarith) (abs_pos.mpr (Real.log_neg ha0 ha1).ne)
  let φ : ℝ → ℝ := fun θ ↦ θ - 2 * Real.log (1 + a ^ (d * θ)) / C
  have hφ_cont : Continuous φ := by
    refine continuous_id.sub ((continuous_const.mul (Continuous.log ?_ fun θ ↦ ?_)).div_const C)
    · exact continuous_const.add
        (continuous_const.rpow (continuous_const.mul continuous_id) fun _ ↦ Or.inl ha0.ne')
    · exact (add_pos one_pos (Real.rpow_pos_of_pos ha0 _)).ne'
  have hφ_mono : StrictMono φ := fun θ₁ θ₂ hlt ↦ by
    have hpow : a ^ (d * θ₂) ≤ a ^ (d * θ₁) :=
      Real.rpow_le_rpow_of_exponent_ge ha0 ha1.le (mul_le_mul_of_nonneg_left hlt.le h1)
    have hlog : Real.log (1 + a ^ (d * θ₂)) ≤ Real.log (1 + a ^ (d * θ₁)) :=
      Real.log_le_log (by linarith [Real.rpow_pos_of_pos ha0 (d * θ₂)]) (by linarith)
    have hdiv : 2 * Real.log (1 + a ^ (d * θ₂)) / C ≤ 2 * Real.log (1 + a ^ (d * θ₁)) / C :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) hC.le
    dsimp [φ]; linarith
  have hφ0 : φ 0 < 0 := by
    dsimp [φ]; simp only [mul_zero, Real.rpow_zero, zero_sub]
    exact neg_lt_zero.mpr (div_pos (mul_pos two_pos (Real.log_pos (by norm_num))) hC)
  have hφU : 0 < φ (2 * Real.log 2 / C + 1) := by
    have hU0 : 0 ≤ 2 * Real.log 2 / C + 1 := by positivity
    have hpow : a ^ (d * (2 * Real.log 2 / C + 1)) ≤ 1 :=
      Real.rpow_le_one ha0.le ha1.le (mul_nonneg h1 hU0)
    have hlog : Real.log (1 + a ^ (d * (2 * Real.log 2 / C + 1))) ≤ Real.log 2 :=
      Real.log_le_log (by linarith [Real.rpow_pos_of_pos ha0 (d * (2 * Real.log 2 / C + 1))])
        (by linarith)
    have hdiv : 2 * Real.log (1 + a ^ (d * (2 * Real.log 2 / C + 1))) / C ≤ 2 * Real.log 2 / C :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) hC.le
    dsimp [φ]; linarith
  obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := intermediate_value_Ioo
    (by positivity : 0 ≤ 2 * Real.log 2 / C + 1) hφ_cont.continuousOn ⟨hφ0, hφU⟩
  have hθ₀_pos : 0 < θ₀ := hθ₀_mem.1
  have hθ₀_fix : θ₀ = 2 * Real.log (1 + a ^ (d * θ₀)) / C := sub_eq_zero.mp hθ₀_eq
  let i0 : Fin (cfg.L + 1) := ⟨0, by change 0 < 2 + 1; omega⟩
  let i1 : Fin (cfg.L + 1) := ⟨1, by change 1 < 2 + 1; omega⟩
  let i2 : Fin (cfg.L + 1) := ⟨2, by change 2 < 2 + 1; omega⟩
  have hT2 : cfg.T i2 = (α₀ + α₁) / 2 := by
    rw [TwoSimConfig.T_def]
    change ∑ x : Fin 2, (if (x : ℕ) < 2 then cfg.α x * cfg.π x else cfg.β x * cfg.π x) =
      (α₀ + α₁) / 2
    rw [Fin.sum_univ_two]; simp [cfg, twoIFSConfig]; ring
  have hT1 : cfg.T i1 = (α₀ + β₁) / 2 := by
    rw [TwoSimConfig.T_def]
    change ∑ x : Fin 2, (if (x : ℕ) < 1 then cfg.α x * cfg.π x else cfg.β x * cfg.π x) =
      (α₀ + β₁) / 2
    rw [Fin.sum_univ_two]; simp [cfg, twoIFSConfig]; ring
  have hS1 : cfg.S i1 = 1 / 2 := by
    rw [TwoSimConfig.S_def]; change ∑ x : Fin 2, (if (x : ℕ) < 1 then cfg.π x else 0) = 1 / 2
    rw [Fin.sum_univ_two]; simp [cfg, twoIFSConfig]
  have hS2 : cfg.S i2 = 1 := cfg.S_last
  set p₀ := 1 / (1 + a ^ (d * θ₀))
  have hrpow := Real.rpow_pos_of_pos ha0 (d * θ₀)
  have hp₀_pos : 0 < p₀ := div_pos one_pos (by linarith)
  have hp₀_lt1 : p₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hp₀Ioo : p₀ ∈ Ioo (0 : ℝ) 1 := ⟨hp₀_pos, hp₀_lt1⟩
  have hlog_p₀ : Real.log p₀ = -Real.log (1 + a ^ (d * θ₀)) := by
    rw [show p₀ = (1 + a ^ (d * θ₀))⁻¹ from one_div _, Real.log_inv]
  have hlog_1p₀ : Real.log (1 - p₀) = d * θ₀ * Real.log a - Real.log (1 + a ^ (d * θ₀)) := by
    have h1p : 1 - p₀ = a ^ (d * θ₀) / (1 + a ^ (d * θ₀)) := by
      dsimp [p₀]; field_simp [(by linarith : 1 + a ^ (d * θ₀) ≠ 0)]; ring
    rw [h1p, Real.log_div hrpow.ne' (by linarith), Real.log_rpow ha0]
  have hC' : C = -(α₀ + α₁) * Real.log a := by
    simp only [C, abs_of_neg (Real.log_neg ha0 ha1)]; ring
  have ha_ne := (Real.log_neg ha0 ha1).ne
  have ha_eq : cfg.a = a := rfl
  have hf2_eq : cfg.f i2 p₀ = θ₀ := by
    have hlog_2 : Real.log (1 + a ^ (d * θ₀)) = C * θ₀ / 2 := by
      have := hC.ne'; field_simp [this] at hθ₀_fix ⊢; linarith
    rw [TwoSimConfig.f_def, hS2, hT2, ha_eq, hlog_p₀, hlog_2, hC']
    have hab_ne : α₀ + α₁ ≠ 0 := by linarith
    field_simp [ha_ne, hab_ne]; ring
  have hf1_eq : cfg.f i1 p₀ = θ₀ := by
    rw [TwoSimConfig.f_def, hS1, hT1, ha_eq, hlog_p₀, hlog_1p₀]
    have hlog_2 : Real.log (1 + a ^ (d * θ₀)) = C * θ₀ / 2 := by
      have := hC.ne'; field_simp [this] at hθ₀_fix ⊢; linarith
    have hab_ne : α₀ + β₁ ≠ 0 := by linarith
    rw [hlog_2, hC']; dsimp [d]; field_simp [ha_ne, hab_ne]; ring
  have hp₀_half_iff : 1 / 2 < p₀ ↔ 0 < d := by
    rw [show p₀ = 1 / (1 + a ^ (d * θ₀)) from rfl, one_div_lt_one_div (by norm_num) (by linarith)]
    constructor
    · intro hlt; by_contra hle
      rw [le_antisymm (not_lt.mp hle) h1, zero_mul, Real.rpow_zero] at hlt; linarith
    · intro hdpos; have := Real.rpow_lt_rpow_of_exponent_gt ha0 ha1 (mul_pos hdpos hθ₀_pos)
      rw [Real.rpow_zero] at this; linarith
  have hp₀_ge_half : 1 / 2 ≤ p₀ := by
    rw [show p₀ = 1 / (1 + a ^ (d * θ₀)) from rfl, one_div_le_one_div (by norm_num) (by linarith)]
    linarith [Real.rpow_le_one ha0.le ha1.le (mul_nonneg h1 hθ₀_pos.le)]
  have hf0_lt : cfg.f i0 p₀ ≤ cfg.f i1 p₀ := by
    have hT0_eq : cfg.T i0 = (β₀ + β₁) / 2 := by
      rw [TwoSimConfig.T_def]
      change ∑ x : Fin 2, (if (x : ℕ) < 0 then cfg.α x * cfg.π x else cfg.β x * cfg.π x) =
        (β₀ + β₁) / 2
      rw [Fin.sum_univ_two]; simp [cfg, twoIFSConfig]; ring
    have hf0_eq : cfg.f i0 p₀ = Real.log (1 - p₀) / ((β₀ + β₁) / 2 * Real.log a) := by
      rw [TwoSimConfig.f_def, show cfg.S i0 = 0 from cfg.S_zero, hT0_eq, ha_eq]; ring
    have hsum_log : Real.log p₀ + Real.log (1 - p₀) = θ₀ * (α₀ + β₁) * Real.log a := by
      have h1' : (1 / 2 * Real.log p₀ + (1 - 1 / 2) * Real.log (1 - p₀)) /
          ((α₀ + β₁) / 2 * Real.log a) = θ₀ := by
        simpa [TwoSimConfig.f_def, hS1, hT1, ha_eq] using hf1_eq
      rw [div_eq_iff (mul_ne_zero (by linarith) ha_ne)] at h1'; linarith
    have hdiff_log : Real.log (1 - p₀) - Real.log p₀ = θ₀ * d * Real.log a := by
      rw [hlog_p₀, hlog_1p₀]; ring
    have hlog1p_exact : 2 * Real.log (1 - p₀) = θ₀ * (α₀ + β₁ + d) * Real.log a := by linarith
    have hneg_den : (β₀ + β₁) / 2 * Real.log a < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (Real.log_neg ha0 ha1)
    rw [hf0_eq, hf1_eq, div_le_iff_of_neg hneg_den]
    have hgap : 0 < (β₀ - α₀) - d := by dsimp [d]; linarith
    have hprod : 0 < θ₀ * ((β₀ - α₀) - d) * (-Real.log a) :=
      mul_pos (mul_pos hθ₀_pos hgap) (neg_pos.mpr (Real.log_neg ha0 ha1))
    have hmul2 : θ₀ * ((β₀ + β₁) / 2 * Real.log a) * 2 = θ₀ * (β₀ + β₁) * Real.log a := by ring
    have hsub : θ₀ * (α₀ + β₁ + d) * Real.log a - θ₀ * (β₀ + β₁) * Real.log a =
        θ₀ * ((β₀ - α₀) - d) * (-Real.log a) := by dsimp [d]; ring
    linarith [hlog1p_exact, hmul2, hsub, hprod]
  have hM_eq : cfg.M p₀ = θ₀ := by
    rw [cfg.M_eq_sup_f hp₀Ioo]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_)
      (hf2_eq ▸ Finset.le_sup' (fun j ↦ cfg.f j p₀) (Finset.mem_univ i2))
    obtain ⟨k, hk⟩ := j
    have hk3 : k < 3 := by change k < cfg.L + 1 at hk; simpa [cfg, twoIFSConfig] using hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact le_trans hf0_lt hf1_eq.le
    · exact hf1_eq.le
    · exact hf2_eq.le
  refine ⟨θ₀, ⟨hθ₀_pos, hθ₀_fix, hp₀Ioo, cfg.unique_min_of_join hp₀Ioo (hM_eq.trans hf1_eq.symm)
    (hM_eq.trans hf2_eq.symm) (by rw [hS1]; exact hp₀_ge_half) (by rw [hS2]; exact hp₀_lt1.le),
    hM_eq, hp₀_half_iff⟩, fun θ' ⟨_, hfix', _⟩ ↦ hφ_mono.injective (by
      change θ' - 2 * Real.log (1 + a ^ (d * θ')) / C = θ₀ - 2 * Real.log (1 + a ^ (d * θ₀)) / C
      rw [← hfix', ← hθ₀_fix, sub_self, sub_self])⟩

/-- Proposition 13(iii): when `β₁ = α₁`, the minimal dimension is
`2 * log 2 / ((α₀ + α₁) * |log a|)`. -/
theorem twoIFS_case_iii (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (α₀ β₀ α₁ β₁ : ℝ)
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hanti : β₁ - α₁ < β₀ - α₀) (heq : β₁ = α₁) :
    let cfg := twoIFSConfig a ha0 ha1 α₀ β₀ α₁ β₁ hα₀ hβ₀ hα₁ hβ₁ hanti (by linarith)
    ∃ p ∈ Ioo (0 : ℝ) 1, (∀ q ∈ Ioo (0 : ℝ) 1, cfg.M p ≤ cfg.M q) ∧
      cfg.M p = 2 * Real.log 2 / ((α₀ + α₁) * |Real.log a|) := by
  intro cfg
  obtain ⟨θ₀, ⟨_, hfix, hp₀Ioo, hmin, hM, _⟩, _⟩ :=
    twoIFS_case_ii a ha0 ha1 α₀ β₀ α₁ β₁ hα₀ hβ₀ hα₁ hβ₁ hanti (by linarith)
  have hd0 : β₁ - α₁ = 0 := sub_eq_zero.mpr heq
  rw [hd0, zero_mul, Real.rpow_zero, one_add_one_eq_two] at hfix
  refine ⟨1 / (1 + a ^ ((β₁ - α₁) * θ₀)), hp₀Ioo, fun q hq ↦ by
    by_cases hq' : q = 1 / (1 + a ^ ((β₁ - α₁) * θ₀))
    · rw [hq']
    · exact (hmin q hq hq').le, hM.trans hfix⟩

/-- Measure-level Proposition 13(i): when strongly separated and `β₀ - α₀ ≥ 0 > β₁ - α₁`, the
minimal attainable almost sure upper large `Φ`-dimension over all independent models equals
`ENNReal.ofReal (2 * log 2 / ((α₀ + β₁) * |log a|))` and is attained at `(1/2, 1/2)`. -/
theorem twoIFS_case_i_upperPhiDimMeasure (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (α₀ β₀ α₁ β₁ : ℝ)
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (h0 : 0 ≤ β₀ - α₀) (h1 : β₁ - α₁ < 0)
    (hsep : (twoIFSConfig a ha0 ha1 α₀ β₀ α₁ β₁ hα₀ hβ₀ hα₁ hβ₁
      (by linarith) h0).IsStronglySeparated) :
    let cfg := twoIFSConfig a ha0 ha1 α₀ β₀ α₁ β₁ hα₀ hβ₀ hα₁ hβ₁ (by linarith) h0
    let F := cfg.toMoranIFSFamily hsep
    let pstar := cfg.twoProbVecOf hsep (1 / 2) (by norm_num : (1 : ℝ) / 2 ∈ Ioo 0 1)
    (∀ᵐ ω ∂(F.singleWeightModel pstar).prodMeasure,
      ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
        upperPhiDimMeasure Φ (moranMeasure (F.singleWeightModel pstar) ω) =
          ENNReal.ofReal (2 * Real.log 2 / ((α₀ + β₁) * |Real.log a|))) ∧
    ∀ {Φ : ℝ → ℝ}, IsLargeDimFunction Φ →
      sInf { y : ℝ≥0∞ | ∃ (R : Measure (ProbSimplex F.K)) (M : RandomMoranModel (Fin cfg.L)
        (ProbSimplex F.K)), M.toMoranIFSFamily = F ∧ M.IsIndependent R ∧
        ∀ᵐ ω ∂M.prodMeasure, upperPhiDimMeasure Φ (moranMeasure M ω) = y } =
        ENNReal.ofReal (2 * Real.log 2 / ((α₀ + β₁) * |Real.log a|)) := by
  intro cfg F pstar
  obtain ⟨hstrict, hval⟩ := twoIFS_case_i a ha0 ha1 α₀ β₀ α₁ β₁ hα₀ hβ₀ hα₁ hβ₁ h0 h1
  have hmin_eq : cfg.minAlgorithm.1 = 1 / 2 := by
    by_contra hne
    linarith [hstrict cfg.minAlgorithm.1 cfg.minAlgorithm_spec.2.1 hne,
      cfg.minAlgorithm_spec.2.2.2 (1 / 2) (by norm_num) (Ne.symm hne)]
  obtain ⟨hmeas, hinf⟩ := cfg.ae_upperPhiDimMeasure_minAlgorithm hsep
  have hp_eq : cfg.twoProbVecOf hsep cfg.minAlgorithm.1 cfg.minAlgorithm_spec.2.1 = pstar := by
    ext i; simp only [TwoSimConfig.twoProbVecOf_apply, pstar, hmin_eq]
  rw [hp_eq] at hmeas
  rw [hmin_eq, hval] at hmeas hinf
  exact ⟨hmeas, hinf⟩

/-- Measure-level Proposition 13(ii)-(iii): when strongly separated and `β₀ - α₀ > β₁ - α₁ ≥ 0`,
the minimal attainable almost sure upper large `Φ`-dimension equals `ENNReal.ofReal θ₀` and is
attained at `p₀ = 1 / (1 + a ^ ((β₁ - α₁) * θ₀))`. -/
theorem twoIFS_case_ii_upperPhiDimMeasure (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (α₀ β₀ α₁ β₁ : ℝ)
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hanti : β₁ - α₁ < β₀ - α₀) (h1 : 0 ≤ β₁ - α₁)
    (hsep : (twoIFSConfig a ha0 ha1 α₀ β₀ α₁ β₁ hα₀ hβ₀ hα₁ hβ₁
      hanti (le_trans h1 hanti.le)).IsStronglySeparated) :
    let cfg := twoIFSConfig a ha0 ha1 α₀ β₀ α₁ β₁ hα₀ hβ₀ hα₁ hβ₁ hanti (le_trans h1 hanti.le)
    let F := cfg.toMoranIFSFamily hsep
    ∃ θ₀ : ℝ, 0 < θ₀ ∧
      θ₀ = 2 * Real.log (1 + a ^ ((β₁ - α₁) * θ₀)) / ((α₀ + α₁) * |Real.log a|) ∧
      ∃ hp₀ : 1 / (1 + a ^ ((β₁ - α₁) * θ₀)) ∈ Ioo (0 : ℝ) 1,
        let pstar := cfg.twoProbVecOf hsep (1 / (1 + a ^ ((β₁ - α₁) * θ₀))) hp₀
        (∀ᵐ ω ∂(F.singleWeightModel pstar).prodMeasure,
          ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
            upperPhiDimMeasure Φ (moranMeasure (F.singleWeightModel pstar) ω) =
              ENNReal.ofReal θ₀) ∧
        ∀ {Φ : ℝ → ℝ}, IsLargeDimFunction Φ →
          sInf { y : ℝ≥0∞ | ∃ (R : Measure (ProbSimplex F.K)) (M : RandomMoranModel (Fin cfg.L)
            (ProbSimplex F.K)), M.toMoranIFSFamily = F ∧ M.IsIndependent R ∧
            ∀ᵐ ω ∂M.prodMeasure, upperPhiDimMeasure Φ (moranMeasure M ω) = y } =
            ENNReal.ofReal θ₀ := by
  intro cfg F
  obtain ⟨θ₀, ⟨hθ₀_pos, hfix, hp₀Ioo, hmin, hM, _⟩, _⟩ :=
    twoIFS_case_ii a ha0 ha1 α₀ β₀ α₁ β₁ hα₀ hβ₀ hα₁ hβ₁ hanti h1
  have hmin_eq : cfg.minAlgorithm.1 = 1 / (1 + a ^ ((β₁ - α₁) * θ₀)) := by
    by_contra hne
    linarith [hmin cfg.minAlgorithm.1 cfg.minAlgorithm_spec.2.1 hne,
      cfg.minAlgorithm_spec.2.2.2 (1 / (1 + a ^ ((β₁ - α₁) * θ₀))) hp₀Ioo (Ne.symm hne)]
  obtain ⟨hmeas, hinf⟩ := cfg.ae_upperPhiDimMeasure_minAlgorithm hsep
  refine ⟨θ₀, hθ₀_pos, hfix, hp₀Ioo, ?_⟩
  have hp_eq : cfg.twoProbVecOf hsep cfg.minAlgorithm.1 cfg.minAlgorithm_spec.2.1 =
      cfg.twoProbVecOf hsep (1 / (1 + a ^ ((β₁ - α₁) * θ₀))) hp₀Ioo := by
    ext i; simp only [TwoSimConfig.twoProbVecOf_apply, hmin_eq]
  rw [hp_eq] at hmeas
  rw [hmin_eq, hM] at hmeas hinf
  exact ⟨hmeas, hinf⟩

/-- Concrete counterexample to the strict inequality `p₀ > 1/2` in Proposition 13(ii) of
`arXiv:2604.09899v1`: for `L = 2, a = 1/2, α = ![1, 2], β = ![3, 2], π = ![1/2, 1/2]`
(so `β₁ = α₁ = 2`), the unique minimizer occurs at `p₀ = 1/2`, not `p₀ > 1/2`. -/
theorem errata_twoIFS_p0_eq_half :
    let cfg := twoIFSConfig (1 / 2) (by norm_num) (by norm_num) 1 3 2 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (∀ q ∈ Ioo (0 : ℝ) 1, q ≠ 1 / 2 → cfg.M (1 / 2) < cfg.M q) ∧ ¬ (1 / 2 < (1 : ℝ) / 2) := by
  intro cfg
  obtain ⟨θ₀, ⟨_, _, _, hmin, _, _⟩, _⟩ :=
    twoIFS_case_ii (1 / 2) (by norm_num) (by norm_num) 1 3 2 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp : (1 : ℝ) / (1 + (1 / 2 : ℝ) ^ (((2 : ℝ) - 2) * θ₀)) = 1 / 2 := by norm_num
  rw [hp] at hmin
  exact ⟨hmin, lt_irrefl _⟩

end TwoIFSSpecialCase

/-! ### Figure 1 Concrete Witnesses (lines 1669–1716 and Remark at lines 1949–1955) -/

section Figure1Examples

private noncomputable def fig1TopAlpha : Fin 10 → ℝ :=
  ![11 / 10, 13 / 10, 15 / 10, 18 / 10, 17 / 10, 19 / 10, 16 / 10, 29 / 10, 5, 7]

private noncomputable def fig1TopBeta : Fin 10 → ℝ :=
  ![101 / 10, 7, 46 / 10, 42 / 10, 28 / 10, 22 / 10, 17 / 10, 16 / 10, 28 / 10, 3]

private lemma fig1TopAlpha_apply (k : Fin 10) :
    fig1TopAlpha k =
      match k.1 with
      | 0 => 11 / 10
      | 1 => 13 / 10
      | 2 => 15 / 10
      | 3 => 18 / 10
      | 4 => 17 / 10
      | 5 => 19 / 10
      | 6 => 16 / 10
      | 7 => 29 / 10
      | 8 => 5
      | _ => 7 := by
  fin_cases k <;> norm_num [fig1TopAlpha]

private lemma fig1TopBeta_apply (k : Fin 10) :
    fig1TopBeta k =
      match k.1 with
      | 0 => 101 / 10
      | 1 => 7
      | 2 => 46 / 10
      | 3 => 42 / 10
      | 4 => 28 / 10
      | 5 => 22 / 10
      | 6 => 17 / 10
      | 7 => 16 / 10
      | 8 => 28 / 10
      | _ => 3 := by
  fin_cases k <;> norm_num [fig1TopBeta]

/-- Concrete `TwoSimConfig` for the Figure 1 top example (`arXiv:2604.09899v1`, lines 1672–1686):
`L = 10, N = 7, a = 1/2, π_i = 1/10`, strongly separated with `β_i - α_i` strictly decreasing
(`9.0, 5.7, 3.1, 2.4, 1.1, 0.3, 0.1, -1.3, -2.2, -4.0`). -/
noncomputable def fig1TopConfig : TwoSimConfig where
  L := 10
  hL := by decide
  a := 1 / 2
  ha_pos := by norm_num
  ha_lt_one := by norm_num
  α := fig1TopAlpha
  β := fig1TopBeta
  hα := fun i ↦ by fin_cases i <;> norm_num [fig1TopAlpha]
  hβ := fun i ↦ by fin_cases i <;> norm_num [fig1TopBeta]
  π := fun _ ↦ 1 / 10
  hπ_pos := fun _ ↦ by norm_num
  hπ_sum := by simp
  strictAnti_diff := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [fig1TopAlpha, fig1TopBeta]
  N := 7
  hN_pos := by decide
  hN_le := by decide
  diff_nonneg := fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num [fig1TopAlpha, fig1TopBeta]
  diff_neg := fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num [fig1TopAlpha, fig1TopBeta]

private lemma fig1Top_L : fig1TopConfig.L = 10 := by dsimp [fig1TopConfig]

private lemma rpow_half_le_pow (n : ℕ) {x : ℝ} (hx : (n : ℝ) ≤ x) :
    (1 / 2 : ℝ) ^ x ≤ (1 / 2 : ℝ) ^ n := by
  rw [← Real.rpow_natCast (1 / 2 : ℝ) n]
  exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hx

lemma fig1Top_isStronglySeparated : fig1TopConfig.IsStronglySeparated := by
  rw [TwoSimConfig.isStronglySeparated_iff]
  intro i
  let k : Fin 10 := Fin.cast fig1Top_L i
  have ha_eq : fig1TopConfig.α i = fig1TopAlpha k := congrArg fig1TopAlpha (Fin.ext rfl)
  have hb_eq : fig1TopConfig.β i = fig1TopBeta k := congrArg fig1TopBeta (Fin.ext rfl)
  change (1 / 2 : ℝ) ^ fig1TopConfig.α i + (1 / 2 : ℝ) ^ fig1TopConfig.β i < 1
  rw [ha_eq, hb_eq, fig1TopAlpha_apply k, fig1TopBeta_apply k]
  have hstep : ∀ {α β : ℝ} (n m : ℕ), (n : ℝ) ≤ α → (m : ℝ) ≤ β →
      (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ m < 1 → (1 / 2 : ℝ) ^ α + (1 / 2 : ℝ) ^ β < 1 :=
    fun n m hn hm hlt ↦ by linarith [rpow_half_le_pow n hn, rpow_half_le_pow m hm]
  have hk10 : (k : ℕ) < 10 := k.isLt
  interval_cases hkv : (k : ℕ)
  · exact hstep 1 10 (by norm_num) (by norm_num) (by norm_num)
  · exact hstep 1 7 (by norm_num) (by norm_num) (by norm_num)
  · exact hstep 1 4 (by norm_num) (by norm_num) (by norm_num)
  · exact hstep 1 4 (by norm_num) (by norm_num) (by norm_num)
  · exact hstep 1 2 (by norm_num) (by norm_num) (by norm_num)
  · exact hstep 1 2 (by norm_num) (by norm_num) (by norm_num)
  · have h1 : (1 / 2 : ℝ) ^ (16 / 10 : ℝ) < 1 / 2 := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num) (by norm_num : (1 : ℝ) < 16 / 10)
    have h2 := rpow_half_le_pow 1 (by norm_num : ((1 : ℕ) : ℝ) ≤ 17 / 10)
    norm_num; linarith
  · exact hstep 2 1 (by norm_num) (by norm_num) (by norm_num)
  · exact hstep 5 2 (by norm_num) (by norm_num) (by norm_num)
  · exact hstep 7 3 (by norm_num) (by norm_num) (by norm_num)

private lemma fig1Top_S_eq (j : Fin (fig1TopConfig.L + 1)) :
    fig1TopConfig.S j = (j : ℝ) / 10 := by
  rw [TwoSimConfig.S_def]
  let he : Fin fig1TopConfig.L ≃ Fin 10 := (Fin.castOrderIso fig1Top_L).toEquiv
  change ∑ i : Fin fig1TopConfig.L, (if (i : ℕ) < (j : ℕ) then (1 / 10 : ℝ) else 0) = (j : ℝ) / 10
  rw [← Equiv.sum_comp he.symm]
  have hcongr : ∀ k : Fin 10,
      (if ((he.symm k : Fin fig1TopConfig.L) : ℕ) < (j : ℕ) then (1 / 10 : ℝ) else 0) =
        if (k : ℕ) < (j : ℕ) then 1 / 10 else 0 := fun k ↦ by
    have hk : ((he.symm k : Fin fig1TopConfig.L) : ℕ) = (k : ℕ) := by dsimp [he]; simp
    rw [hk]
  simp_rw [hcongr]
  have hj : (j : ℕ) < 11 := calc (j : ℕ) < fig1TopConfig.L + 1 := j.isLt
    _ = 11 := by rw [fig1Top_L]
  interval_cases (j : ℕ) <;> simp [Fin.sum_univ_succ] <;> norm_num

private lemma fig1Top_T_eq (j : Fin (fig1TopConfig.L + 1)) :
    fig1TopConfig.T j =
      match j.1 with
      | 0 => 400 / 100
      | 1 => 310 / 100
      | 2 => 253 / 100
      | 3 => 222 / 100
      | 4 => 198 / 100
      | 5 => 187 / 100
      | 6 => 184 / 100
      | 7 => 183 / 100
      | 8 => 196 / 100
      | 9 => 218 / 100
      | _ => 258 / 100 := by
  rw [TwoSimConfig.T_def]
  let he : Fin fig1TopConfig.L ≃ Fin 10 := (Fin.castOrderIso fig1Top_L).toEquiv
  change ∑ i : Fin fig1TopConfig.L, (if (i : ℕ) < (j : ℕ) then fig1TopAlpha i * (1 / 10 : ℝ)
      else fig1TopBeta i * (1 / 10 : ℝ)) = _
  rw [← Equiv.sum_comp he.symm]
  have hcongr : ∀ k : Fin 10,
      (if ((he.symm k : Fin fig1TopConfig.L) : ℕ) < (j : ℕ)
        then fig1TopAlpha (he.symm k) * (1 / 10 : ℝ)
        else fig1TopBeta (he.symm k) * (1 / 10 : ℝ)) =
      if (k : ℕ) < (j : ℕ) then fig1TopAlpha k * (1 / 10 : ℝ)
        else fig1TopBeta k * (1 / 10 : ℝ) := fun k ↦ by
    have hk : ((he.symm k : Fin fig1TopConfig.L) : ℕ) = (k : ℕ) := by dsimp [he]; simp
    have ha : fig1TopAlpha (he.symm k) = fig1TopAlpha k := by
      have h1 : fig1TopAlpha (he.symm k) = fig1TopAlpha (Fin.cast fig1Top_L (he.symm k)) :=
        congrArg fig1TopAlpha (Fin.ext rfl)
      rw [h1, show Fin.cast fig1Top_L (he.symm k) = k from Fin.ext hk]
    have hb : fig1TopBeta (he.symm k) = fig1TopBeta k := by
      have h1 : fig1TopBeta (he.symm k) = fig1TopBeta (Fin.cast fig1Top_L (he.symm k)) :=
        congrArg fig1TopBeta (Fin.ext rfl)
      rw [h1, show Fin.cast fig1Top_L (he.symm k) = k from Fin.ext hk]
    rw [hk, ha, hb]
  simp_rw [hcongr]
  have hj : (j : ℕ) < 11 := calc (j : ℕ) < fig1TopConfig.L + 1 := j.isLt
    _ = 11 := by rw [fig1Top_L]
  interval_cases hjn : (j : ℕ) <;> simp [Fin.sum_univ_succ, fig1TopAlpha, fig1TopBeta] <;> norm_num

/-- Figure 1 top example (`arXiv:2604.09899v1`, lines 1672–1686 and 1949–1955):
the unique global minimizer `p*` of `M` occurs at the intersection point
`p* ∈ (1/2, 3/5) ∩ (21/40, 66/125)` (`(0.525, 0.528) ⊂ (0.52, 0.53)`) where
`f₅(p*) = f₆(p*) = M(p*)`, with `0.53 < M(p*) < 0.54`. -/
theorem fig1Top_min_at_join :
    let i5 : Fin (fig1TopConfig.L + 1) := ⟨5, by rw [fig1Top_L]; decide⟩
    let i6 : Fin (fig1TopConfig.L + 1) := ⟨6, by rw [fig1Top_L]; decide⟩
    ∃ pstar ∈ Ioo (52 / 100 : ℝ) (53 / 100),
      fig1TopConfig.M pstar = fig1TopConfig.f i5 pstar ∧
      fig1TopConfig.M pstar = fig1TopConfig.f i6 pstar ∧
      (53 / 100 : ℝ) < fig1TopConfig.M pstar ∧ fig1TopConfig.M pstar < 54 / 100 ∧
      (∀ q ∈ Ioo (0 : ℝ) 1, q ≠ pstar → fig1TopConfig.M pstar < fig1TopConfig.M q) := by
  intro i5 i6
  let ψ : ℝ → ℝ := fun p ↦ (1 - p) ^ 86 - p ^ 101
  have hψ_cont : Continuous ψ :=
    ((continuous_const.sub continuous_id).pow 86).sub (continuous_id.pow 101)
  have hψ_pos : 0 < ψ (21 / 40) := by dsimp [ψ]; norm_num
  have hψ_neg : ψ (66 / 125) < 0 := by dsimp [ψ]; norm_num
  obtain ⟨pstar, hpstar_sub, hpstar_eq⟩ := intermediate_value_Ioo'
    (by norm_num : (21 : ℝ) / 40 ≤ 66 / 125) hψ_cont.continuousOn ⟨hψ_neg, hψ_pos⟩
  have hpstar_mem : pstar ∈ Ioo (52 / 100 : ℝ) (53 / 100) :=
    ⟨by linarith [hpstar_sub.1], by linarith [hpstar_sub.2]⟩
  have hp0 : 0 < pstar := by linarith [hpstar_mem.1]
  have hp1 : pstar < 1 := by linarith [hpstar_mem.2]
  have h1p : 0 < 1 - pstar := sub_pos.mpr hp1
  have hpIoo : pstar ∈ Ioo (0 : ℝ) 1 := ⟨hp0, hp1⟩
  have hpow_eq : (1 - pstar) ^ 86 = pstar ^ 101 := sub_eq_zero.mp hpstar_eq
  have hlog_pow := congrArg Real.log hpow_eq
  rw [Real.log_pow, Real.log_pow] at hlog_pow
  push_cast at hlog_pow
  have hrel : Real.log pstar = 86 / 101 * Real.log (1 - pstar) := by linarith
  have hf5_eq : fig1TopConfig.f i5 pstar = -50 * Real.log (1 - pstar) / (101 * Real.log 2) := by
    rw [TwoSimConfig.f_def, fig1Top_S_eq i5, fig1Top_T_eq i5]
    change ((5 : ℝ) / 10 * Real.log pstar + (1 - (5 : ℝ) / 10) * Real.log (1 - pstar)) /
      ((187 / 100 : ℝ) * Real.log (1 / 2)) = -50 * Real.log (1 - pstar) / (101 * Real.log 2)
    rw [show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv], hrel]
    have hlog2 := (Real.log_pos one_lt_two).ne'
    field_simp [hlog2]; ring
  have hf6_eq : fig1TopConfig.f i6 pstar = -50 * Real.log (1 - pstar) / (101 * Real.log 2) := by
    rw [TwoSimConfig.f_def, fig1Top_S_eq i6, fig1Top_T_eq i6]
    change ((6 : ℝ) / 10 * Real.log pstar + (1 - (6 : ℝ) / 10) * Real.log (1 - pstar)) /
      ((184 / 100 : ℝ) * Real.log (1 / 2)) = -50 * Real.log (1 - pstar) / (101 * Real.log 2)
    rw [show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv], hrel]
    have hlog2 := (Real.log_pos one_lt_two).ne'
    field_simp [hlog2]; ring
  have hneg_1p : 0 < -Real.log (1 - pstar) := neg_pos.mpr (Real.log_neg h1p (by linarith))
  have hf_le : ∀ j : Fin (fig1TopConfig.L + 1),
      fig1TopConfig.f j pstar ≤ fig1TopConfig.f i5 pstar := by
    intro j
    rw [TwoSimConfig.f_def, fig1Top_S_eq j, hf5_eq]
    have hTpos : 0 < fig1TopConfig.T j := fig1TopConfig.T_pos j
    have ha_eq : fig1TopConfig.a = 1 / 2 := rfl
    rw [ha_eq, show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv], hrel]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hnum_eq : ((j : ℝ) / 10 * (86 / 101 * Real.log (1 - pstar)) +
        (1 - (j : ℝ) / 10) * Real.log (1 - pstar)) / (fig1TopConfig.T j * -Real.log 2) =
        ((1010 - 15 * (j : ℝ)) / (1010 * fig1TopConfig.T j)) *
          (-Real.log (1 - pstar) / Real.log 2) := by
      have := hTpos.ne'; have := hlog2_pos.ne'; field_simp; ring
    have hrhs_eq : -50 * Real.log (1 - pstar) / (101 * Real.log 2) =
        (50 / 101 : ℝ) * (-Real.log (1 - pstar) / Real.log 2) := by ring
    rw [hnum_eq, hrhs_eq]
    refine mul_le_mul_of_nonneg_right ?_ (div_pos hneg_1p hlog2_pos).le
    rw [fig1Top_T_eq j]
    have hj : (j : ℕ) < 11 := calc (j : ℕ) < fig1TopConfig.L + 1 := j.isLt
      _ = 11 := by rw [fig1Top_L]
    interval_cases (j : ℕ) <;> norm_num
  have hM5 : fig1TopConfig.M pstar = fig1TopConfig.f i5 pstar := by
    rw [fig1TopConfig.M_eq_sup_f hpIoo]
    exact le_antisymm (Finset.sup'_le _ _ fun j _ ↦ hf_le j)
      (Finset.le_sup' (fun j ↦ fig1TopConfig.f j pstar) (Finset.mem_univ i5))
  have hM6 : fig1TopConfig.M pstar = fig1TopConfig.f i6 pstar :=
    hM5.trans (hf5_eq.trans hf6_eq.symm)
  have hS5 : fig1TopConfig.S i5 ≤ pstar := by
    rw [fig1Top_S_eq i5]; change (5 : ℝ) / 10 ≤ pstar; linarith [hpstar_mem.1]
  have hS6 : pstar ≤ fig1TopConfig.S i6 := by
    rw [fig1Top_S_eq i6]; change pstar ≤ (6 : ℝ) / 10; linarith [hpstar_mem.2]
  have hM_lo : (53 / 100 : ℝ) < fig1TopConfig.M pstar := by
    rw [hM5, hf5_eq, lt_div_iff₀ (mul_pos (by norm_num) (Real.log_pos one_lt_two))]
    have h1p_lt : 1 - pstar < 19 / 40 := by linarith [hpstar_sub.1]
    have hlog_1p : Real.log (1 - pstar) < Real.log (19 / 40) := Real.log_lt_log h1p h1p_lt
    have hexp : (2 : ℝ) ^ (15 : ℕ) * (19 / 40 : ℝ) ^ (14 : ℕ) < 1 := by norm_num
    have hlog_cmp := Real.log_lt_log (by positivity) hexp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_one] at hlog_cmp
    push_cast at hlog_cmp
    linarith
  have hM_hi : fig1TopConfig.M pstar < 54 / 100 := by
    rw [hM5, hf5_eq, div_lt_iff₀ (mul_pos (by norm_num) (Real.log_pos one_lt_two))]
    have h1p_gt : (59 / 125 : ℝ) < 1 - pstar := by linarith [hpstar_sub.2]
    have hlog_1p : Real.log (59 / 125) < Real.log (1 - pstar) :=
      Real.log_lt_log (by norm_num) h1p_gt
    have hexp : (1 : ℝ) < (2 : ℝ) ^ (13 : ℕ) * (59 / 125 : ℝ) ^ (12 : ℕ) := by norm_num
    have hlog_cmp := Real.log_lt_log zero_lt_one hexp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_one] at hlog_cmp
    push_cast at hlog_cmp
    linarith
  exact ⟨pstar, hpstar_mem, hM5, hM6, hM_lo, hM_hi,
    fig1TopConfig.unique_min_of_join hpIoo hM5 hM6 hS5 hS6⟩

/-- Figure 1 top example satisfies `Cor. \ref{cor:gap_finite}`: all independent models have a
uniform strict dimension gap away from `D`. -/
theorem fig1Top_ae_gap :
    let F := fig1TopConfig.toMoranIFSFamily fig1Top_isStronglySeparated
    ∃ δ₁ > 0, ∃ δ₂ > 0,
      ∀ {𝒲 : Type*} [MeasurableSpace 𝒲] (R : Measure 𝒲)
        (M : RandomMoranModel (Fin fig1TopConfig.L) 𝒲),
        M.toMoranIFSFamily = F → M.IsIndependent R →
          ∀ᵐ ω ∂M.prodMeasure, ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
            ENNReal.ofReal (hausdorffDimParam F + δ₁) <
              upperPhiDimMeasure Φ (moranMeasure M ω) ∧
            lowerPhiDimMeasure Φ (moranMeasure M ω) <
              ENNReal.ofReal (hausdorffDimParam F - δ₂) := by
  let F := fig1TopConfig.toMoranIFSFamily fig1Top_isStronglySeparated
  let i0 : Fin F.K := ⟨0, F.K_pos⟩
  let u0 : Fin fig1TopConfig.L := ⟨0, fig1TopConfig.hL⟩
  let u9 : Fin fig1TopConfig.L := ⟨9, by rw [fig1Top_L]; decide⟩
  refine ae_gap_finite_of_naturalWeight_ne F
    (fun i ↦ fig1TopConfig.toMoranIFSFamily_Q_singleton_pos fig1Top_isStronglySeparated i)
    ⟨i0, u0, u9, fig1TopConfig.naturalWeight_ne_of_diff_ne fig1Top_isStronglySeparated ?_⟩
  have ha0 : fig1TopConfig.α u0 = 11 / 10 := by
    have hk : Fin.cast fig1Top_L u0 = 0 := Fin.ext rfl
    change fig1TopAlpha u0 = 11 / 10
    rw [show fig1TopAlpha u0 = fig1TopAlpha (Fin.cast fig1Top_L u0) from
      congrArg fig1TopAlpha (Fin.ext rfl), hk, fig1TopAlpha_apply 0]; rfl
  have hb0 : fig1TopConfig.β u0 = 101 / 10 := by
    have hk : Fin.cast fig1Top_L u0 = 0 := Fin.ext rfl
    change fig1TopBeta u0 = 101 / 10
    rw [show fig1TopBeta u0 = fig1TopBeta (Fin.cast fig1Top_L u0) from
      congrArg fig1TopBeta (Fin.ext rfl), hk, fig1TopBeta_apply 0]; rfl
  have ha9 : fig1TopConfig.α u9 = 7 := by
    have hk : Fin.cast fig1Top_L u9 = 9 := Fin.ext rfl
    change fig1TopAlpha u9 = 7
    rw [show fig1TopAlpha u9 = fig1TopAlpha (Fin.cast fig1Top_L u9) from
      congrArg fig1TopAlpha (Fin.ext rfl), hk, fig1TopAlpha_apply 9]; rfl
  have hb9 : fig1TopConfig.β u9 = 3 := by
    have hk : Fin.cast fig1Top_L u9 = 9 := Fin.ext rfl
    change fig1TopBeta u9 = 3
    rw [show fig1TopBeta u9 = fig1TopBeta (Fin.cast fig1Top_L u9) from
      congrArg fig1TopBeta (Fin.ext rfl), hk, fig1TopBeta_apply 9]; rfl
  rw [ha0, hb0, ha9, hb9]; norm_num

private noncomputable def fig1BottomAlpha : Fin 3 → ℝ := ![11 / 10, 11 / 10, 1]
private noncomputable def fig1BottomBeta : Fin 3 → ℝ := ![41 / 10, 31 / 10, 2]

private lemma fig1BottomAlpha_apply (k : Fin 3) :
    fig1BottomAlpha k =
      match k.1 with
      | 0 => 11 / 10
      | 1 => 11 / 10
      | _ => 1 := by
  fin_cases k <;> norm_num [fig1BottomAlpha]

private lemma fig1BottomBeta_apply (k : Fin 3) :
    fig1BottomBeta k =
      match k.1 with
      | 0 => 41 / 10
      | 1 => 31 / 10
      | _ => 2 := by
  fin_cases k <;> norm_num [fig1BottomBeta]

/-- Concrete `TwoSimConfig` for the Figure 1 bottom example (`arXiv:2604.09899v1`,
lines 1689–1696): `L = 3, N = 3, a = 1/3, π_i = 1/3`, with `β_i - α_i = (3.0, 2.0, 1.0)`. -/
noncomputable def fig1BottomConfig : TwoSimConfig where
  L := 3
  hL := by decide
  a := 1 / 3
  ha_pos := by norm_num
  ha_lt_one := by norm_num
  α := fig1BottomAlpha
  β := fig1BottomBeta
  hα := fun i ↦ by fin_cases i <;> norm_num [fig1BottomAlpha]
  hβ := fun i ↦ by fin_cases i <;> norm_num [fig1BottomBeta]
  π := fun _ ↦ 1 / 3
  hπ_pos := fun _ ↦ by norm_num
  hπ_sum := by simp
  strictAnti_diff := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [fig1BottomAlpha, fig1BottomBeta]
  N := 3
  hN_pos := by decide
  hN_le := by decide
  diff_nonneg := fun i _ ↦ by fin_cases i <;> norm_num [fig1BottomAlpha, fig1BottomBeta]
  diff_neg := fun i hi ↦ by have := i.isLt; omega

private lemma fig1Bottom_L : fig1BottomConfig.L = 3 := by dsimp [fig1BottomConfig]

private lemma rpow_third_le_pow (n : ℕ) {x : ℝ} (hx : (n : ℝ) ≤ x) :
    (1 / 3 : ℝ) ^ x ≤ (1 / 3 : ℝ) ^ n := by
  rw [← Real.rpow_natCast (1 / 3 : ℝ) n]
  exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hx

lemma fig1Bottom_isStronglySeparated : fig1BottomConfig.IsStronglySeparated := by
  rw [TwoSimConfig.isStronglySeparated_iff]
  intro i
  let k : Fin 3 := Fin.cast fig1Bottom_L i
  have ha_eq : fig1BottomConfig.α i = fig1BottomAlpha k := congrArg fig1BottomAlpha (Fin.ext rfl)
  have hb_eq : fig1BottomConfig.β i = fig1BottomBeta k := congrArg fig1BottomBeta (Fin.ext rfl)
  change (1 / 3 : ℝ) ^ fig1BottomConfig.α i + (1 / 3 : ℝ) ^ fig1BottomConfig.β i < 1
  rw [ha_eq, hb_eq, fig1BottomAlpha_apply k, fig1BottomBeta_apply k]
  have hk3 : (k : ℕ) < 3 := k.isLt
  interval_cases hkv : (k : ℕ)
  · have h1 := rpow_third_le_pow 1 (by norm_num : ((1 : ℕ) : ℝ) ≤ 11 / 10)
    have h2 := rpow_third_le_pow 4 (by norm_num : ((4 : ℕ) : ℝ) ≤ 41 / 10)
    norm_num; linarith
  · have h1 := rpow_third_le_pow 1 (by norm_num : ((1 : ℕ) : ℝ) ≤ 11 / 10)
    have h2 := rpow_third_le_pow 3 (by norm_num : ((3 : ℕ) : ℝ) ≤ 31 / 10)
    norm_num; linarith
  · norm_num

private lemma fig1Bottom_S_eq (j : Fin (fig1BottomConfig.L + 1)) :
    fig1BottomConfig.S j = (j : ℝ) / 3 := by
  rw [TwoSimConfig.S_def]
  let he : Fin fig1BottomConfig.L ≃ Fin 3 := (Fin.castOrderIso fig1Bottom_L).toEquiv
  change ∑ i : Fin fig1BottomConfig.L, (if (i : ℕ) < (j : ℕ) then (1 / 3 : ℝ) else 0) = (j : ℝ) / 3
  rw [← Equiv.sum_comp he.symm]
  have hcongr : ∀ k : Fin 3,
      (if ((he.symm k : Fin fig1BottomConfig.L) : ℕ) < (j : ℕ) then (1 / 3 : ℝ) else 0) =
        if (k : ℕ) < (j : ℕ) then 1 / 3 else 0 := fun k ↦ by
    have hk : ((he.symm k : Fin fig1BottomConfig.L) : ℕ) = (k : ℕ) := by dsimp [he]; simp
    rw [hk]
  simp_rw [hcongr]
  have hj : (j : ℕ) < 4 := calc (j : ℕ) < fig1BottomConfig.L + 1 := j.isLt
    _ = 4 := by rw [fig1Bottom_L]
  interval_cases (j : ℕ) <;> simp [Fin.sum_univ_three]; norm_num

private lemma fig1Bottom_T_eq (j : Fin (fig1BottomConfig.L + 1)) :
    fig1BottomConfig.T j =
      match j.1 with
      | 0 => 92 / 30
      | 1 => 62 / 30
      | 2 => 42 / 30
      | _ => 32 / 30 := by
  rw [TwoSimConfig.T_def]
  let he : Fin fig1BottomConfig.L ≃ Fin 3 := (Fin.castOrderIso fig1Bottom_L).toEquiv
  change ∑ i : Fin fig1BottomConfig.L, (if (i : ℕ) < (j : ℕ) then fig1BottomAlpha i * (1 / 3 : ℝ)
      else fig1BottomBeta i * (1 / 3 : ℝ)) = _
  rw [← Equiv.sum_comp he.symm]
  have hcongr : ∀ k : Fin 3,
      (if ((he.symm k : Fin fig1BottomConfig.L) : ℕ) < (j : ℕ)
        then fig1BottomAlpha (he.symm k) * (1 / 3 : ℝ)
        else fig1BottomBeta (he.symm k) * (1 / 3 : ℝ)) =
      if (k : ℕ) < (j : ℕ) then fig1BottomAlpha k * (1 / 3 : ℝ)
        else fig1BottomBeta k * (1 / 3 : ℝ) := fun k ↦ by
    have hk : ((he.symm k : Fin fig1BottomConfig.L) : ℕ) = (k : ℕ) := by dsimp [he]; simp
    have ha : fig1BottomAlpha (he.symm k) = fig1BottomAlpha k := by
      have h1 : fig1BottomAlpha (he.symm k) = fig1BottomAlpha (Fin.cast fig1Bottom_L (he.symm k)) :=
        congrArg fig1BottomAlpha (Fin.ext rfl)
      rw [h1, show Fin.cast fig1Bottom_L (he.symm k) = k from Fin.ext hk]
    have hb : fig1BottomBeta (he.symm k) = fig1BottomBeta k := by
      have h1 : fig1BottomBeta (he.symm k) = fig1BottomBeta (Fin.cast fig1Bottom_L (he.symm k)) :=
        congrArg fig1BottomBeta (Fin.ext rfl)
      rw [h1, show Fin.cast fig1Bottom_L (he.symm k) = k from Fin.ext hk]
    rw [hk, ha, hb]
  simp_rw [hcongr]
  have hj : (j : ℕ) < 4 := calc (j : ℕ) < fig1BottomConfig.L + 1 := j.isLt
    _ = 4 := by rw [fig1Bottom_L]
  interval_cases (j : ℕ) <;> simp [Fin.sum_univ_three, fig1BottomAlpha, fig1BottomBeta] <;> norm_num

/-- Figure 1 bottom example (`arXiv:2604.09899v1`, lines 1689–1696 and 1949–1955):
the unique global minimizer of `M` occurs at the local minimum `S₂ = 2/3` of `f₂`, with
`M(2/3) = f₂(2/3) = (3 log 3 - 2 log 2) / (4.2 log 3) ∈ (0.41, 0.42)`. -/
theorem fig1Bottom_min_at_S2 :
    let i2 : Fin (fig1BottomConfig.L + 1) := ⟨2, by rw [fig1Bottom_L]; decide⟩
    fig1BottomConfig.M (2 / 3) = fig1BottomConfig.f i2 (2 / 3) ∧
    (41 / 100 : ℝ) < fig1BottomConfig.M (2 / 3) ∧ fig1BottomConfig.M (2 / 3) < 42 / 100 ∧
    ∀ q ∈ Ioo (0 : ℝ) 1, q ≠ 2 / 3 → fig1BottomConfig.M (2 / 3) < fig1BottomConfig.M q := by
  intro i2
  let i0 : Fin (fig1BottomConfig.L + 1) := ⟨0, by rw [fig1Bottom_L]; decide⟩
  let i1 : Fin (fig1BottomConfig.L + 1) := ⟨1, by rw [fig1Bottom_L]; decide⟩
  let i3 : Fin (fig1BottomConfig.L + 1) := ⟨3, by rw [fig1Bottom_L]; decide⟩
  have hpIoo : (2 : ℝ) / 3 ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog_third : Real.log (1 / 3 : ℝ) = -Real.log 3 := by rw [one_div, Real.log_inv]
  have hlog_23 : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have hf_val : ∀ j : Fin (fig1BottomConfig.L + 1),
      fig1BottomConfig.f j (2 / 3) =
        (3 * Real.log 3 - (j : ℝ) * Real.log 2) / (3 * fig1BottomConfig.T j * Real.log 3) := by
    intro j
    rw [TwoSimConfig.f_def, fig1Bottom_S_eq j]
    change ((j : ℝ) / 3 * Real.log (2 / 3 : ℝ) +
        (1 - (j : ℝ) / 3) * Real.log (1 - 2 / 3 : ℝ)) /
      (fig1BottomConfig.T j * Real.log (1 / 3 : ℝ)) = _
    rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num, hlog_23, hlog_third]
    have hTne := (fig1BottomConfig.T_pos j).ne'
    have h3ne := hlog3_pos.ne'
    field_simp [hTne, h3ne]; ring
  have hlog_lo : 3 * Real.log 3 < 5 * Real.log 2 := by
    have h := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ (3 : ℕ) < 2 ^ 5)
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; exact h
  have hlog_hi : 3 * Real.log 2 < 2 * Real.log 3 := by
    have h := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (3 : ℕ) < 3 ^ 2)
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; exact h
  have hi0 : ((i0 : ℕ) : ℝ) = 0 := by norm_num [i0]
  have hi1 : ((i1 : ℕ) : ℝ) = 1 := by norm_num [i1]
  have hi2 : ((i2 : ℕ) : ℝ) = 2 := by norm_num [i2]
  have hi3 : ((i3 : ℕ) : ℝ) = 3 := by norm_num [i3]
  have hT0 : fig1BottomConfig.T i0 = 92 / 30 := by rw [fig1Bottom_T_eq]; rfl
  have hT1 : fig1BottomConfig.T i1 = 62 / 30 := by rw [fig1Bottom_T_eq]; rfl
  have hT2 : fig1BottomConfig.T i2 = 42 / 30 := by rw [fig1Bottom_T_eq]; rfl
  have hT3 : fig1BottomConfig.T i3 = 32 / 30 := by rw [fig1Bottom_T_eq]; rfl
  have hlt0 : fig1BottomConfig.f i0 (2 / 3) < fig1BottomConfig.f i2 (2 / 3) := by
    rw [hf_val i0, hf_val i2, hi0, hi2, hT0, hT2,
      div_lt_div_iff₀ (mul_pos (by norm_num) hlog3_pos) (mul_pos (by norm_num) hlog3_pos)]
    nlinarith [hlog_lo, hlog_hi]
  have hlt1 : fig1BottomConfig.f i1 (2 / 3) < fig1BottomConfig.f i2 (2 / 3) := by
    rw [hf_val i1, hf_val i2, hi1, hi2, hT1, hT2,
      div_lt_div_iff₀ (mul_pos (by norm_num) hlog3_pos) (mul_pos (by norm_num) hlog3_pos)]
    nlinarith [hlog_lo, hlog_hi]
  have hlt3 : fig1BottomConfig.f i3 (2 / 3) < fig1BottomConfig.f i2 (2 / 3) := by
    rw [hf_val i3, hf_val i2, hi3, hi2, hT3, hT2,
      div_lt_div_iff₀ (mul_pos (by norm_num) hlog3_pos) (mul_pos (by norm_num) hlog3_pos)]
    nlinarith [hlog_lo, hlog_hi]
  have hM2 : fig1BottomConfig.M (2 / 3) = fig1BottomConfig.f i2 (2 / 3) := by
    rw [fig1BottomConfig.M_eq_sup_f hpIoo]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_)
      (Finset.le_sup' (fun j ↦ fig1BottomConfig.f j (2 / 3)) (Finset.mem_univ i2))
    have hj : (j : ℕ) < 4 := calc (j : ℕ) < fig1BottomConfig.L + 1 := j.isLt
      _ = 4 := by rw [fig1Bottom_L]
    interval_cases hjn : (j : ℕ)
    · rw [show j = i0 from Fin.ext hjn]; exact hlt0.le
    · rw [show j = i1 from Fin.ext hjn]; exact hlt1.le
    · rw [show j = i2 from Fin.ext hjn]
    · rw [show j = i3 from Fin.ext hjn]; exact hlt3.le
  have hS2 : fig1BottomConfig.S i2 = 2 / 3 := by rw [fig1Bottom_S_eq i2, hi2]
  have hmin := fig1BottomConfig.unique_min_of_S (hS2 ▸ hpIoo) (hS2 ▸ hM2)
  rw [hS2] at hmin
  have hM2_lo : (41 / 100 : ℝ) < fig1BottomConfig.M (2 / 3) := by
    rw [hM2, hf_val i2, hi2, hT2, lt_div_iff₀ (mul_pos (by norm_num) hlog3_pos)]
    have hpow' := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (19 : ℕ) < 3 ^ 12)
    rw [Real.log_pow, Real.log_pow] at hpow'; push_cast at hpow'
    linarith
  have hM2_hi : fig1BottomConfig.M (2 / 3) < 42 / 100 := by
    rw [hM2, hf_val i2, hi2, hT2, div_lt_iff₀ (mul_pos (by norm_num) hlog3_pos)]
    have hpow' := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ (5 : ℕ) < 2 ^ 8)
    rw [Real.log_pow, Real.log_pow] at hpow'; push_cast at hpow'
    linarith
  exact ⟨hM2, hM2_lo, hM2_hi, hmin⟩

/-- Figure 1 bottom example satisfies `Cor. \ref{cor:gap_finite}`: all independent models have a
uniform strict dimension gap away from `D`. -/
theorem fig1Bottom_ae_gap :
    let F := fig1BottomConfig.toMoranIFSFamily fig1Bottom_isStronglySeparated
    ∃ δ₁ > 0, ∃ δ₂ > 0,
      ∀ {𝒲 : Type*} [MeasurableSpace 𝒲] (R : Measure 𝒲)
        (M : RandomMoranModel (Fin fig1BottomConfig.L) 𝒲),
        M.toMoranIFSFamily = F → M.IsIndependent R →
          ∀ᵐ ω ∂M.prodMeasure, ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
            ENNReal.ofReal (hausdorffDimParam F + δ₁) <
              upperPhiDimMeasure Φ (moranMeasure M ω) ∧
            lowerPhiDimMeasure Φ (moranMeasure M ω) <
              ENNReal.ofReal (hausdorffDimParam F - δ₂) := by
  let F := fig1BottomConfig.toMoranIFSFamily fig1Bottom_isStronglySeparated
  let i0 : Fin F.K := ⟨0, F.K_pos⟩
  let u0 : Fin fig1BottomConfig.L := ⟨0, fig1BottomConfig.hL⟩
  let u2 : Fin fig1BottomConfig.L := ⟨2, by rw [fig1Bottom_L]; decide⟩
  refine ae_gap_finite_of_naturalWeight_ne F
    (fun i ↦ fig1BottomConfig.toMoranIFSFamily_Q_singleton_pos fig1Bottom_isStronglySeparated i)
    ⟨i0, u0, u2, fig1BottomConfig.naturalWeight_ne_of_diff_ne fig1Bottom_isStronglySeparated ?_⟩
  have ha0 : fig1BottomConfig.α u0 = 11 / 10 := by
    have hk : Fin.cast fig1Bottom_L u0 = 0 := Fin.ext rfl
    change fig1BottomAlpha u0 = 11 / 10
    rw [show fig1BottomAlpha u0 = fig1BottomAlpha (Fin.cast fig1Bottom_L u0) from
      congrArg fig1BottomAlpha (Fin.ext rfl), hk, fig1BottomAlpha_apply 0]; rfl
  have hb0 : fig1BottomConfig.β u0 = 41 / 10 := by
    have hk : Fin.cast fig1Bottom_L u0 = 0 := Fin.ext rfl
    change fig1BottomBeta u0 = 41 / 10
    rw [show fig1BottomBeta u0 = fig1BottomBeta (Fin.cast fig1Bottom_L u0) from
      congrArg fig1BottomBeta (Fin.ext rfl), hk, fig1BottomBeta_apply 0]; rfl
  have ha2 : fig1BottomConfig.α u2 = 1 := by
    have hk : Fin.cast fig1Bottom_L u2 = 2 := Fin.ext rfl
    change fig1BottomAlpha u2 = 1
    rw [show fig1BottomAlpha u2 = fig1BottomAlpha (Fin.cast fig1Bottom_L u2) from
      congrArg fig1BottomAlpha (Fin.ext rfl), hk, fig1BottomAlpha_apply 2]; rfl
  have hb2 : fig1BottomConfig.β u2 = 2 := by
    have hk : Fin.cast fig1Bottom_L u2 = 2 := Fin.ext rfl
    change fig1BottomBeta u2 = 2
    rw [show fig1BottomBeta u2 = fig1BottomBeta (Fin.cast fig1Bottom_L u2) from
      congrArg fig1BottomBeta (Fin.ext rfl), hk, fig1BottomBeta_apply 2]; rfl
  rw [ha0, hb0, ha2, hb2]; norm_num

end Figure1Examples

end Papers.arxiv_2604_09899.TwoSimilarities
