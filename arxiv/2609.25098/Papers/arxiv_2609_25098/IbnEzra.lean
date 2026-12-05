module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doron Zeilberger, "Approximating Pi (and
   other constants) by Radicals in the Footsteps of Rabbi Abraham Ibn Ezra and Guru RSJ Reddy",
   arXiv:2609.25098 (v1), https://arxiv.org/abs/2609.25098v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25098.Defs
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ibn Ezra Radical Approximations to Pi and Continued Fraction Champions

Formalization of Section "Approximating Pi the Ibn-Ezra Way":
* Proposition 1: `(20 / 9) * √2` is the best approximation to `π` of the form `(a / b) * √2`
  with positive integers `a, b` and `b < 77`, and the bound `b < 77` is sharp (`(171 / 77) * √2`
  improves upon it).
* Continued fraction convergents of `x / √2` are strict best Ibn Ezra approximations up to their
  denominator (`Lagrange's best approximation theorem of the second kind`), together with exact
  verification of the first twenty convergents of `π / √2` and their champion optimality.

## Main declarations

* `Papers.arxiv_2609_25098.prop1_strict`: strict optimality of `(20 / 9) * √2` for `b < 77`.
* `Papers.arxiv_2609_25098.prop1`: Proposition 1 of the paper.
* `Papers.arxiv_2609_25098.prop1_sharp_at_77`: sharpness at `b = 77` via `(171 / 77) * √2`.
* `Papers.arxiv_2609_25098.isStrictBestIbnEzraApprox_of_half_den_sq`: every Legendre rational
  approximation `|x / √2 - a / b| < 1 / (2 * b ^ 2)` is both a convergent of `x / √2` and a
  strict best Ibn Ezra approximation up to `b + 1`.
* `Papers.arxiv_2609_25098.isStrictBestIbnEzraApprox_of_convergent`: every continued fraction
  convergent `(p_n / q_n) * √2` (`n ≥ 1`) of `x / √2` is a strict best Ibn Ezra approximation
  up to `q_n + 1`.
* `Papers.arxiv_2609_25098.pi_div_sqrt_two_first_twenty_convergents`: exact values of the
  first twenty continued fraction convergents of `π / √2`.
* `Papers.arxiv_2609_25098.pi_div_sqrt_two_convergents_strict_best`: strict Ibn Ezra champion
  optimality for the convergents of `π / √2`.

## Source correspondence

* `reddy.tex`, lines 82–94 (Proposition 1).
* `reddy.tex`, lines 99–107 (convergents of `π / √2` as champions).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25098

private theorem pi_gt_d15 : (3141592653589793 : ℝ) / 10 ^ 15 < Real.pi := by
  have h := Real.pi_gt_d20
  linarith

private theorem pi_lt_d15 : Real.pi < (3141592653589794 : ℝ) / 10 ^ 15 := by
  have h := Real.pi_lt_d20
  linarith

private theorem sqrt_two_gt_d15 : (1414213562373095 : ℝ) / 10 ^ 15 < Real.sqrt 2 := by
  have h := sqrt_two_gt_d21
  linarith

private theorem sqrt_two_lt_d15 : Real.sqrt 2 < (1414213562373096 : ℝ) / 10 ^ 15 := by
  have h := sqrt_two_lt_d21
  linarith

/-- Certified 15-digit error bounds for Ibn Ezra's approximation `(20 / 9) * √2`. -/
theorem ibn_ezra_20_9_error_bounds :
    (1104151683750 : ℝ) / 10 ^ 15 < |Real.pi - ibnEzraApprox 20 9| ∧
      |Real.pi - ibnEzraApprox 20 9| < (1104151683752 : ℝ) / 10 ^ 15 := by
  rw [ibnEzraApprox_def]
  norm_num
  have hpi_lo := Real.pi_gt_d20
  have hpi_hi := Real.pi_lt_d20
  have hs_lo := sqrt_two_gt_d21
  have hs_hi := sqrt_two_lt_d21
  have hnonneg : 0 ≤ 20 / 9 * Real.sqrt 2 - Real.pi := by linarith
  rw [abs_sub_comm, abs_of_nonneg hnonneg]
  constructor <;> linarith

/-- `(20 / 9) * √2` is the strictly best approximation of `π` in the form `(a / b) * √2` with
positive integers `a, b` and `b < 77`. -/
theorem prop1_strict : IsStrictBestIbnEzraApprox Real.pi 77 20 9 := by
  refine isStrictBestIbnEzraApprox_of_cert (D := 10 ^ 15) (P_lo := 3141592653589793)
    (P_hi := 3141592653589794) (S_lo := 1414213562373095) (S_hi := 1414213562373096)
    (E_hi := 1104151683752) (by positivity) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ?_ (by exact_mod_cast ibn_ezra_20_9_error_bounds.2) fun b' hb' hb'B ↦ ?_
  · exact_mod_cast pi_gt_d15
  · exact_mod_cast pi_lt_d15
  · exact_mod_cast sqrt_two_gt_d15
  · exact_mod_cast sqrt_two_lt_d15
  · have hmem : b' ∈ Finset.Ico 1 77 := Finset.mem_Ico.mpr ⟨hb', hb'B⟩
    have hall : ∀ x ∈ Finset.Ico 1 77,
        ibnEzraCertRow 3141592653589793 3141592653589794
          1414213562373095 1414213562373096 1104151683752 20 9 x = true := by decide
    exact hall b' hmem

/-- **Proposition 1** (`reddy.tex`, lines 92–93): `(20 / 9) * √2` is the best approximation of
`π` in the form `(a / b) * √2` with positive integers `a, b` and `b < 77`. -/
theorem prop1 : IsBestIbnEzraApprox Real.pi 77 20 9 :=
  prop1_strict.isBestIbnEzraApprox

/-- Sharpness of `b < 77` in Proposition 1: at `b = 77`, `(171 / 77) * √2` is strictly closer
to `π` than `(20 / 9) * √2`. -/
theorem prop1_sharp_at_77 :
    |Real.pi - ibnEzraApprox 171 77| < |Real.pi - ibnEzraApprox 20 9| ∧
      ¬ IsBestIbnEzraApprox Real.pi 78 20 9 := by
  have h171 : |Real.pi - ibnEzraApprox 171 77| < (94 : ℝ) / 10 ^ 5 := by
    rw [ibnEzraApprox_def]
    norm_num
    rw [abs_lt]
    have hpi_lo := Real.pi_gt_d20
    have hpi_hi := Real.pi_lt_d20
    have hs_lo := sqrt_two_gt_d21
    have hs_hi := sqrt_two_lt_d21
    constructor <;> linarith
  have hlt : |Real.pi - ibnEzraApprox 171 77| < |Real.pi - ibnEzraApprox 20 9| := by
    have h20 := ibn_ezra_20_9_error_bounds.1
    linarith
  refine ⟨hlt, fun hbest ↦ ?_⟩
  rw [isBestIbnEzraApprox_iff] at hbest
  have hle := hbest.2.2.2 171 77 (by decide) (by decide) (by decide)
  linarith

/-- Any rational `a / b` satisfying Legendre's condition `|x / √2 - a / b| < 1 / (2 * b ^ 2)` is
both a continued fraction convergent of `x / √2` and a strict best Ibn Ezra approximation up to
denominator `b + 1`. -/
theorem isStrictBestIbnEzraApprox_of_half_den_sq {x : ℝ} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hleg : |x / Real.sqrt 2 - (a : ℝ) / (b : ℝ)| < 1 / (2 * (b : ℝ) ^ 2)) :
    IsStrictBestIbnEzraApprox x (b + 1) a b ∧
      ∃ n : ℕ, ((a : ℚ) / (b : ℚ)) = (x / Real.sqrt 2).convergent n := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨⟨ha, hb, Nat.lt_succ_self b, fun a' b' ha' hb' hb'B hne ↦ ?_⟩, ?_⟩
  · have hb'_le : b' ≤ b := Nat.lt_succ_iff.mp hb'B
    have hb'_pos : (0 : ℝ) < (b' : ℝ) := Nat.cast_pos.mpr hb'
    have hb'_le' : (b' : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb'_le
    have hdiff_ge : (1 : ℝ) ≤ |(a' : ℝ) * (b : ℝ) - (a : ℝ) * (b' : ℝ)| := by
      have hz : ((a' : ℤ) * (b : ℤ) - (a : ℤ) * (b' : ℤ)) ≠ 0 := by
        intro h0
        apply hne
        have h0' : (a' : ℤ) * (b : ℤ) = (a : ℤ) * (b' : ℤ) := sub_eq_zero.mp h0
        exact_mod_cast h0'
      have h1 : (1 : ℤ) ≤ |(a' : ℤ) * (b : ℤ) - (a : ℤ) * (b' : ℤ)| := Int.one_le_abs hz
      exact_mod_cast h1
    have hrat_sep : 1 / ((b : ℝ) ^ 2) ≤ |(a' : ℝ) / (b' : ℝ) - (a : ℝ) / (b : ℝ)| := by
      have hrew : (a' : ℝ) / (b' : ℝ) - (a : ℝ) / (b : ℝ) =
          ((a' : ℝ) * (b : ℝ) - (a : ℝ) * (b' : ℝ)) / ((b' : ℝ) * (b : ℝ)) := by
        field_simp [ne_of_gt hb'_pos, ne_of_gt hb_pos]
      rw [hrew, abs_div, abs_of_pos (mul_pos hb'_pos hb_pos)]
      calc 1 / (b : ℝ) ^ 2 = 1 / ((b : ℝ) * (b : ℝ)) := by ring
        _ ≤ 1 / ((b' : ℝ) * (b : ℝ)) := by gcongr
        _ ≤ |(a' : ℝ) * (b : ℝ) - (a : ℝ) * (b' : ℝ)| / ((b' : ℝ) * (b : ℝ)) := by gcongr
    have htri : |x / Real.sqrt 2 - (a : ℝ) / (b : ℝ)| <
        |x / Real.sqrt 2 - (a' : ℝ) / (b' : ℝ)| := by
      have hsub : |(a' : ℝ) / (b' : ℝ) - (a : ℝ) / (b : ℝ)| ≤
          |x / Real.sqrt 2 - (a' : ℝ) / (b' : ℝ)| + |x / Real.sqrt 2 - (a : ℝ) / (b : ℝ)| := by
        have h1 := abs_sub_le ((a' : ℝ) / (b' : ℝ)) (x / Real.sqrt 2) ((a : ℝ) / (b : ℝ))
        rwa [abs_sub_comm ((a' : ℝ) / (b' : ℝ)) (x / Real.sqrt 2)] at h1
      have hhalf : 1 / (2 * (b : ℝ) ^ 2) + 1 / (2 * (b : ℝ) ^ 2) = 1 / (b : ℝ) ^ 2 := by ring
      linarith
    rw [abs_sub_ibnEzraApprox_eq_sqrt_two_mul, abs_sub_ibnEzraApprox_eq_sqrt_two_mul]
    exact mul_lt_mul_of_pos_left htri hsqrt_pos
  · have hdivInt : ((a : ℚ) / (b : ℚ)) = Rat.divInt (a : ℤ) (b : ℤ) :=
      Rat.intCast_div_eq_divInt (a : ℤ) (b : ℤ)
    have hdvd0 : ((Rat.divInt (a : ℤ) (b : ℤ)).den : ℤ) ≤ (b : ℤ) :=
      Int.le_of_dvd (by exact_mod_cast hb) (Rat.den_dvd (a : ℤ) (b : ℤ))
    have hdvd : (((a : ℚ) / (b : ℚ)).den : ℤ) ≤ (b : ℤ) := by
      rw [hdivInt]
      exact hdvd0
    have hden_le : (((a : ℚ) / (b : ℚ)).den : ℝ) ≤ (b : ℝ) := by exact_mod_cast hdvd
    have hleg' : |x / Real.sqrt 2 - (((a : ℚ) / (b : ℚ) : ℚ) : ℝ)| <
        1 / (2 * (((a : ℚ) / (b : ℚ)).den : ℝ) ^ 2) := by
      have hcast : (((a : ℚ) / (b : ℚ) : ℚ) : ℝ) = (a : ℝ) / (b : ℝ) := by push_cast; rfl
      rw [hcast]
      refine lt_of_lt_of_le hleg ?_
      have hden_pos : (0 : ℝ) < (((a : ℚ) / (b : ℚ)).den : ℝ) :=
        Nat.cast_pos.mpr ((a : ℚ) / (b : ℚ)).pos
      gcongr
    exact Real.exists_rat_eq_convergent hleg'

/-! ### Continued Fraction Convergents and Lagrange Optimality -/

/-- Recursive continued fraction remainder `ξ_n`. -/
noncomputable def cfRem : ℝ → ℕ → ℝ
  | ξ, 0 => ξ
  | ξ, n + 1 => (Int.fract (cfRem ξ n))⁻¹

/-- Partial quotient `a_n = ⌊ξ_n⌋` of the continued fraction of `ξ`. -/
noncomputable def cfCoeff (ξ : ℝ) (n : ℕ) : ℤ :=
  ⌊cfRem ξ n⌋

/-- Convergent numerator `p_n` of the continued fraction of `ξ`. -/
noncomputable def cfNum (ξ : ℝ) : ℕ → ℤ
  | 0 => cfCoeff ξ 0
  | 1 => cfCoeff ξ 0 * cfCoeff ξ 1 + 1
  | n + 2 => cfCoeff ξ (n + 2) * cfNum ξ (n + 1) + cfNum ξ n

/-- Convergent denominator `q_n` of the continued fraction of `ξ`. -/
noncomputable def cfDen (ξ : ℝ) : ℕ → ℤ
  | 0 => 1
  | 1 => cfCoeff ξ 1
  | n + 2 => cfCoeff ξ (n + 2) * cfDen ξ (n + 1) + cfDen ξ n

private theorem cfRem_succ (ξ : ℝ) (n : ℕ) :
    cfRem ξ (n + 1) = cfRem ((Int.fract ξ)⁻¹) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Int.fract (cfRem ξ (n + 1)))⁻¹ = (Int.fract (cfRem ((Int.fract ξ)⁻¹) n))⁻¹
    rw [ih]

private theorem cfCoeff_succ (ξ : ℝ) (n : ℕ) :
    cfCoeff ξ (n + 1) = cfCoeff ((Int.fract ξ)⁻¹) n := by
  rw [cfCoeff, cfCoeff, cfRem_succ]

private theorem cfNum_cfDen_shift (ξ : ℝ) (n : ℕ) :
    cfNum ξ (n + 1) = cfCoeff ξ 0 * cfNum ((Int.fract ξ)⁻¹) n + cfDen ((Int.fract ξ)⁻¹) n ∧
      cfDen ξ (n + 1) = cfNum ((Int.fract ξ)⁻¹) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · constructor <;> simp only [cfNum, cfDen, cfCoeff_succ]
    · constructor
      · have h2 : cfNum ξ 2 = cfCoeff ξ 2 * cfNum ξ 1 + cfNum ξ 0 := rfl
        have h1 : cfNum ξ 1 = cfCoeff ξ 0 * cfCoeff ξ 1 + 1 := rfl
        have h0 : cfNum ξ 0 = cfCoeff ξ 0 := rfl
        have hn1 : cfNum ((Int.fract ξ)⁻¹) 1 =
            cfCoeff ((Int.fract ξ)⁻¹) 0 * cfCoeff ((Int.fract ξ)⁻¹) 1 + 1 := rfl
        have hd1 : cfDen ((Int.fract ξ)⁻¹) 1 = cfCoeff ((Int.fract ξ)⁻¹) 1 := rfl
        rw [h2, h1, h0, hn1, hd1, cfCoeff_succ ξ 0, cfCoeff_succ ξ 1]
        ring
      · have h2 : cfDen ξ 2 = cfCoeff ξ 2 * cfDen ξ 1 + cfDen ξ 0 := rfl
        have h1 : cfDen ξ 1 = cfCoeff ξ 1 := rfl
        have h0 : cfDen ξ 0 = 1 := rfl
        have hn1 : cfNum ((Int.fract ξ)⁻¹) 1 =
            cfCoeff ((Int.fract ξ)⁻¹) 0 * cfCoeff ((Int.fract ξ)⁻¹) 1 + 1 := rfl
        rw [h2, h1, h0, hn1, cfCoeff_succ ξ 0, cfCoeff_succ ξ 1]
        ring
    · obtain ⟨ihn1, ihd1⟩ := ih (k + 1) (by omega)
      obtain ⟨ihn0, ihd0⟩ := ih k (by omega)
      have hnum : cfNum ξ (k + 3) = cfCoeff ξ (k + 3) * cfNum ξ (k + 2) + cfNum ξ (k + 1) := rfl
      have hden : cfDen ξ (k + 3) = cfCoeff ξ (k + 3) * cfDen ξ (k + 2) + cfDen ξ (k + 1) := rfl
      have hn' : cfNum ((Int.fract ξ)⁻¹) (k + 2) =
          cfCoeff ((Int.fract ξ)⁻¹) (k + 2) * cfNum ((Int.fract ξ)⁻¹) (k + 1) +
            cfNum ((Int.fract ξ)⁻¹) k := rfl
      have hd' : cfDen ((Int.fract ξ)⁻¹) (k + 2) =
          cfCoeff ((Int.fract ξ)⁻¹) (k + 2) * cfDen ((Int.fract ξ)⁻¹) (k + 1) +
            cfDen ((Int.fract ξ)⁻¹) k := rfl
      rw [hnum, hden, hn', hd', ihn1, ihd1, ihn0, ihd0, cfCoeff_succ ξ (k + 2)]
      constructor <;> ring

private theorem cfNum_mul_cfDen_sub (ξ : ℝ) (n : ℕ) :
    cfNum ξ (n + 1) * cfDen ξ n - cfNum ξ n * cfDen ξ (n + 1) = (-1 : ℤ) ^ n := by
  induction n with
  | zero =>
    simp only [cfNum, cfDen, pow_zero]
    ring
  | succ n ih =>
    have hnum : cfNum ξ (n + 2) = cfCoeff ξ (n + 2) * cfNum ξ (n + 1) + cfNum ξ n := rfl
    have hden : cfDen ξ (n + 2) = cfCoeff ξ (n + 2) * cfDen ξ (n + 1) + cfDen ξ n := rfl
    rw [hnum, hden, pow_succ]
    linarith

private theorem fract_pos_of_ne_zero {y : ℝ} (hy : Int.fract y ≠ 0) : 0 < Int.fract y :=
  lt_of_le_of_ne (Int.fract_nonneg y) (Ne.symm hy)

private theorem cfCoeff_succ_pos {ξ : ℝ} {n : ℕ} (hrem : Int.fract (cfRem ξ n) ≠ 0) :
    1 ≤ cfCoeff ξ (n + 1) := by
  have hf : 0 < Int.fract (cfRem ξ n) := fract_pos_of_ne_zero hrem
  have h1 : (1 : ℝ) < (Int.fract (cfRem ξ n))⁻¹ := (one_lt_inv₀ hf).mpr (Int.fract_lt_one _)
  have hrem' : cfRem ξ (n + 1) = (Int.fract (cfRem ξ n))⁻¹ := rfl
  rw [cfCoeff, hrem']
  exact Int.le_floor.mpr (by exact_mod_cast le_of_lt h1)

private theorem cfDen_pos {ξ : ℝ} {n : ℕ} (hrem : ∀ m < n, Int.fract (cfRem ξ m) ≠ 0) :
    0 < cfDen ξ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp [cfDen]
    · have hc1 : 1 ≤ cfCoeff ξ 1 := cfCoeff_succ_pos (hrem 0 (by omega))
      have hd1 : cfDen ξ 1 = cfCoeff ξ 1 := rfl
      rw [hd1]
      omega
    · have hc2 : 1 ≤ cfCoeff ξ (k + 2) := cfCoeff_succ_pos (hrem (k + 1) (by omega))
      have hd1 : 0 < cfDen ξ (k + 1) := ih (k + 1) (by omega) fun m hm ↦ hrem m (by omega)
      have hd0 : 0 < cfDen ξ k := ih k (by omega) fun m hm ↦ hrem m (by omega)
      have hd2 : cfDen ξ (k + 2) = cfCoeff ξ (k + 2) * cfDen ξ (k + 1) + cfDen ξ k := rfl
      nlinarith

private theorem cfDen_lt_succ {ξ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hrem : ∀ m ≤ n, Int.fract (cfRem ξ m) ≠ 0) :
    cfDen ξ n < cfDen ξ (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hc2 : 1 ≤ cfCoeff ξ (k + 2) := cfCoeff_succ_pos (hrem (k + 1) le_rfl)
  have hd1 : 0 < cfDen ξ (k + 1) := cfDen_pos fun m hm ↦ hrem m (by omega)
  have hd0 : 0 < cfDen ξ k := cfDen_pos fun m hm ↦ hrem m (by omega)
  have hd2 : cfDen ξ (k + 2) = cfCoeff ξ (k + 2) * cfDen ξ (k + 1) + cfDen ξ k := rfl
  nlinarith

private theorem cfNum_pos_of_pos {ξ : ℝ} (hpos : 0 < ξ) {n : ℕ} (h1 : 1 ≤ ξ ∨ 1 ≤ n)
    (hrem : ∀ m < n, Int.fract (cfRem ξ m) ≠ 0) :
    0 < cfNum ξ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rcases h1 with hξ1 | hn1
      · have hn0 : cfNum ξ 0 = ⌊ξ⌋ := rfl
        rw [hn0]
        exact Int.le_floor.mpr (by simpa using hξ1)
      · omega
    · have hc0 : 0 ≤ cfCoeff ξ 0 := Int.floor_nonneg.mpr (le_of_lt hpos)
      have hc1 : 1 ≤ cfCoeff ξ 1 := cfCoeff_succ_pos (hrem 0 (by omega))
      have hn1 : cfNum ξ 1 = cfCoeff ξ 0 * cfCoeff ξ 1 + 1 := rfl
      nlinarith
    · have hc2 : 1 ≤ cfCoeff ξ (k + 2) := cfCoeff_succ_pos (hrem (k + 1) (by omega))
      have hn1 : 0 < cfNum ξ (k + 1) :=
        ih (k + 1) (by omega) (Or.inr (by omega)) fun m hm ↦ hrem m (by omega)
      have hn0 : 0 ≤ cfNum ξ k := by
        rcases k with _ | k'
        · have hn0' : cfNum ξ 0 = ⌊ξ⌋ := rfl
          rw [hn0']
          exact Int.floor_nonneg.mpr (le_of_lt hpos)
        · exact le_of_lt (ih (k' + 1) (by omega) (Or.inr (by omega)) fun m hm ↦ hrem m (by omega))
      have hn2 : cfNum ξ (k + 2) = cfCoeff ξ (k + 2) * cfNum ξ (k + 1) + cfNum ξ k := rfl
      nlinarith

/-- The ratio `cfNum ξ n / cfDen ξ n` equals `Mathlib`'s `Real.convergent ξ n`. -/
theorem cfNum_div_cfDen_eq_convergent {ξ : ℝ} (hpos : 0 < ξ) {n : ℕ}
    (hrem : ∀ m ≤ n, Int.fract (cfRem ξ m) ≠ 0) :
    (cfNum ξ n : ℚ) / (cfDen ξ n : ℚ) = ξ.convergent n := by
  induction n generalizing ξ with
  | zero =>
    simp [cfNum, cfDen, cfCoeff, cfRem, Real.convergent_zero]
  | succ n ih =>
    have hf0 : 0 < Int.fract ξ := fract_pos_of_ne_zero (hrem 0 (Nat.zero_le _))
    have hξ'_pos : 0 < (Int.fract ξ)⁻¹ := inv_pos.mpr hf0
    have hξ'_gt1 : 1 ≤ (Int.fract ξ)⁻¹ := le_of_lt ((one_lt_inv₀ hf0).mpr (Int.fract_lt_one ξ))
    have hrem' : ∀ m ≤ n, Int.fract (cfRem ((Int.fract ξ)⁻¹) m) ≠ 0 := by
      intro m hm
      rw [← cfRem_succ]
      exact hrem (m + 1) (Nat.succ_le_succ hm)
    obtain ⟨hnum_s, hden_s⟩ := cfNum_cfDen_shift ξ n
    have hnum'_pos : 0 < cfNum ((Int.fract ξ)⁻¹) n :=
      cfNum_pos_of_pos hξ'_pos (Or.inl hξ'_gt1) fun m hm ↦ hrem' m (Nat.le_of_lt hm)
    have hden'_pos : 0 < cfDen ((Int.fract ξ)⁻¹) n := cfDen_pos fun m hm ↦
      hrem' m (Nat.le_of_lt hm)
    have hnum'_ne : (cfNum ((Int.fract ξ)⁻¹) n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hnum'_pos)
    have hden'_ne : (cfDen ((Int.fract ξ)⁻¹) n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hden'_pos)
    rw [Real.convergent_succ, ← ih hξ'_pos hrem', hnum_s, hden_s]
    push_cast
    have hc0 : (cfCoeff ξ 0 : ℚ) = (⌊ξ⌋ : ℚ) := rfl
    rw [hc0]
    field_simp [hnum'_ne, hden'_ne]

private theorem cf_self_eq {ξ : ℝ} {n : ℕ}
    (hrem : ∀ m ≤ n + 1, Int.fract (cfRem ξ m) ≠ 0) :
    ξ = ((cfNum ξ (n + 1) : ℝ) * cfRem ξ (n + 2) + (cfNum ξ n : ℝ)) /
      ((cfDen ξ (n + 1) : ℝ) * cfRem ξ (n + 2) + (cfDen ξ n : ℝ)) := by
  induction n generalizing ξ with
  | zero =>
    have hf0 : Int.fract ξ ≠ 0 := hrem 0 (by omega)
    have hf1 : Int.fract (cfRem ξ 1) ≠ 0 := hrem 1 le_rfl
    have hrem1 : cfRem ξ 1 = (Int.fract ξ)⁻¹ := rfl
    have hrem2 : cfRem ξ 2 = (Int.fract (cfRem ξ 1))⁻¹ := rfl
    have hnum1 : (cfNum ξ 1 : ℝ) = (⌊ξ⌋ : ℝ) * (cfCoeff ξ 1 : ℝ) + 1 := by
      simp [cfNum, cfCoeff, cfRem]
    have hnum0 : (cfNum ξ 0 : ℝ) = (⌊ξ⌋ : ℝ) := by simp [cfNum, cfCoeff, cfRem]
    have hden1 : (cfDen ξ 1 : ℝ) = (cfCoeff ξ 1 : ℝ) := rfl
    have hden0 : (cfDen ξ 0 : ℝ) = 1 := by simp [cfDen]
    rw [hnum1, hnum0, hden1, hden0, hrem2]
    have hc1 : (1 : ℝ) ≤ (cfCoeff ξ 1 : ℝ) := by
      exact_mod_cast cfCoeff_succ_pos (n := 0) hf0
    have hr2_pos : 0 < (Int.fract (cfRem ξ 1))⁻¹ := inv_pos.mpr (fract_pos_of_ne_zero hf1)
    have hden_pos : 0 < (cfCoeff ξ 1 : ℝ) * (Int.fract (cfRem ξ 1))⁻¹ + 1 := by nlinarith
    have hr1_eq : (cfCoeff ξ 1 : ℝ) + Int.fract (cfRem ξ 1) = (Int.fract ξ)⁻¹ := by
      rw [cfCoeff, Int.floor_add_fract, hrem1]
    have hfl : ξ = (⌊ξ⌋ : ℝ) + Int.fract ξ := (Int.floor_add_fract ξ).symm
    conv_lhs => rw [hfl]
    field_simp [hf0, hf1, ne_of_gt hden_pos]
    rw [hr1_eq, add_mul, mul_inv_cancel₀ hf0, ← hr1_eq]
    ring
  | succ n ih =>
    have hf0 : Int.fract ξ ≠ 0 := hrem 0 (Nat.zero_le _)
    have hrem' : ∀ m ≤ n + 1, Int.fract (cfRem ((Int.fract ξ)⁻¹) m) ≠ 0 := by
      intro m hm
      rw [← cfRem_succ]
      exact hrem (m + 1) (Nat.succ_le_succ hm)
    have ih_eq := ih hrem'
    rw [← cfRem_succ] at ih_eq
    obtain ⟨hnum2, hden2⟩ := cfNum_cfDen_shift ξ (n + 1)
    obtain ⟨hnum1, hden1⟩ := cfNum_cfDen_shift ξ n
    have hfl : ξ = (⌊ξ⌋ : ℝ) + Int.fract ξ := (Int.floor_add_fract ξ).symm
    have hr3_gt1 : 1 < cfRem ξ (n + 3) := by
      have hfn : 0 < Int.fract (cfRem ξ (n + 2)) :=
        fract_pos_of_ne_zero (hrem (n + 2) le_rfl)
      exact (one_lt_inv₀ hfn).mpr (Int.fract_lt_one _)
    have hden'_pos : 0 < (cfDen ((Int.fract ξ)⁻¹) (n + 1) : ℝ) * cfRem ξ (n + 3) +
        (cfDen ((Int.fract ξ)⁻¹) n : ℝ) := by
      have hd1 : (0 : ℝ) < cfDen ((Int.fract ξ)⁻¹) (n + 1) :=
        Int.cast_pos.mpr (cfDen_pos fun m hm ↦ hrem' m (by omega))
      have hd0 : (0 : ℝ) < cfDen ((Int.fract ξ)⁻¹) n :=
        Int.cast_pos.mpr (cfDen_pos fun m hm ↦ hrem' m (by omega))
      nlinarith
    have hnum'_pos : 0 < (cfNum ((Int.fract ξ)⁻¹) (n + 1) : ℝ) * cfRem ξ (n + 3) +
        (cfNum ((Int.fract ξ)⁻¹) n : ℝ) := by
      have hξ'_pos : 0 < (Int.fract ξ)⁻¹ := inv_pos.mpr (fract_pos_of_ne_zero hf0)
      have hξ'_gt1 : 1 ≤ (Int.fract ξ)⁻¹ :=
        le_of_lt ((one_lt_inv₀ (fract_pos_of_ne_zero hf0)).mpr (Int.fract_lt_one ξ))
      have hn1 : (0 : ℝ) < cfNum ((Int.fract ξ)⁻¹) (n + 1) :=
        Int.cast_pos.mpr (cfNum_pos_of_pos hξ'_pos (Or.inl hξ'_gt1) fun m hm ↦ hrem' m (by omega))
      have hn0 : (0 : ℝ) < cfNum ((Int.fract ξ)⁻¹) n :=
        Int.cast_pos.mpr (cfNum_pos_of_pos hξ'_pos (Or.inl hξ'_gt1) fun m hm ↦ hrem' m (by omega))
      nlinarith
    rw [hnum2, hnum1, hden2, hden1]
    push_cast
    have hc0 : (cfCoeff ξ 0 : ℝ) = (⌊ξ⌋ : ℝ) := rfl
    rw [hc0]
    have hinv : Int.fract ξ = ((Int.fract ξ)⁻¹)⁻¹ := (inv_inv _).symm
    conv_lhs => rw [hfl, hinv, ih_eq]
    field_simp [ne_of_gt hden'_pos, ne_of_gt hnum'_pos]
    ring

/-- **Lagrange's best approximation theorem of the second kind** (`reddy.tex`, line 99):
for every `n ≥ 1`, the `n`-th continued fraction convergent `(p_n / q_n) * √2` of `x / √2` is a
strict best Ibn Ezra approximation to `x` among all positive integers `a', b'` with `b' ≤ q_n`. -/
theorem isStrictBestIbnEzraApprox_of_convergent {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n)
    (hrem : ∀ m ≤ n + 1, Int.fract (cfRem (x / Real.sqrt 2) m) ≠ 0) :
    IsStrictBestIbnEzraApprox x
      ((cfDen (x / Real.sqrt 2) n).toNat + 1)
      (cfNum (x / Real.sqrt 2) n).toNat
      (cfDen (x / Real.sqrt 2) n).toNat := by
  set ξ := x / Real.sqrt 2
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hξ_pos : 0 < ξ := div_pos hx hsqrt_pos
  have hp_pos : 0 < cfNum ξ n :=
    cfNum_pos_of_pos hξ_pos (Or.inr hn) fun m hm ↦ hrem m (by omega)
  have hq_pos : 0 < cfDen ξ n := cfDen_pos fun m hm ↦ hrem m (by omega)
  have hq1_pos : 0 < cfDen ξ (n + 1) := cfDen_pos fun m hm ↦ hrem m (by omega)
  have hq_lt : cfDen ξ n < cfDen ξ (n + 1) := cfDen_lt_succ hn fun m hm ↦ hrem m (by omega)
  have hp_eq : ((cfNum ξ n).toNat : ℤ) = cfNum ξ n := Int.toNat_of_nonneg (le_of_lt hp_pos)
  have hq_eq : ((cfDen ξ n).toNat : ℤ) = cfDen ξ n := Int.toNat_of_nonneg (le_of_lt hq_pos)
  refine ⟨by omega, by omega, Nat.lt_succ_self _, fun a' b' ha' hb' hb'B hne ↦ ?_⟩
  have hb'_le : (b' : ℤ) ≤ cfDen ξ n := by
    have : b' ≤ (cfDen ξ n).toNat := Nat.lt_succ_iff.mp hb'B
    omega
  have hr_gt1 : 1 < cfRem ξ (n + 2) := by
    have hfn : 0 < Int.fract (cfRem ξ (n + 1)) := fract_pos_of_ne_zero (hrem (n + 1) le_rfl)
    exact (one_lt_inv₀ hfn).mpr (Int.fract_lt_one _)
  have hξ_eq := cf_self_eq hrem
  have hdet_int : cfNum ξ (n + 1) * cfDen ξ n - cfNum ξ n * cfDen ξ (n + 1) = (-1 : ℤ) ^ n :=
    cfNum_mul_cfDen_sub ξ n
  generalize hp0_def : cfNum ξ n = p0 at hp_pos hp_eq hξ_eq hdet_int hne
  generalize hp1_def : cfNum ξ (n + 1) = p1 at hξ_eq hdet_int
  generalize hq0_def : cfDen ξ n = q0 at hq_pos hq_lt hq_eq hb'_le hξ_eq hdet_int hne
  generalize hq1_def : cfDen ξ (n + 1) = q1 at hq1_pos hq_lt hξ_eq hdet_int
  generalize hr2_def : cfRem ξ (n + 2) = r2 at hr_gt1 hξ_eq
  generalize heps_def : (-1 : ℤ) ^ n = eps at hdet_int
  have hD_pos : 0 < (q1 : ℝ) * r2 + (q0 : ℝ) := by
    have hq1' : (0 : ℝ) < q1 := Int.cast_pos.mpr hq1_pos
    have hq0' : (0 : ℝ) < q0 := Int.cast_pos.mpr hq_pos
    nlinarith
  have hdet_real : (p1 : ℝ) * (q0 : ℝ) - (p0 : ℝ) * (q1 : ℝ) = (eps : ℝ) := by
    exact_mod_cast hdet_int
  have herr_n : (q0 : ℝ) * ξ - (p0 : ℝ) = ((eps : ℝ) * r2) / ((q1 : ℝ) * r2 + (q0 : ℝ)) := by
    calc (q0 : ℝ) * ξ - (p0 : ℝ)
        = (q0 : ℝ) * (((p1 : ℝ) * r2 + (p0 : ℝ)) / ((q1 : ℝ) * r2 + (q0 : ℝ))) -
            (p0 : ℝ) := by congr 2
      _ = ((eps : ℝ) * r2) / ((q1 : ℝ) * r2 + (q0 : ℝ)) := by
          field_simp [ne_of_gt hD_pos]
          have hring : (q0 : ℝ) * ((p1 : ℝ) * r2 + (p0 : ℝ)) -
              (p0 : ℝ) * (r2 * (q1 : ℝ) + (q0 : ℝ)) =
              ((p1 : ℝ) * (q0 : ℝ) - (p0 : ℝ) * (q1 : ℝ)) * r2 := by ring
          rw [hring, hdet_real]
          ring
  have herr_n1 : (q1 : ℝ) * ξ - (p1 : ℝ) = -(eps : ℝ) / ((q1 : ℝ) * r2 + (q0 : ℝ)) := by
    calc (q1 : ℝ) * ξ - (p1 : ℝ)
        = (q1 : ℝ) * (((p1 : ℝ) * r2 + (p0 : ℝ)) / ((q1 : ℝ) * r2 + (q0 : ℝ))) -
            (p1 : ℝ) := by congr 2
      _ = -(eps : ℝ) / ((q1 : ℝ) * r2 + (q0 : ℝ)) := by
          field_simp [ne_of_gt hD_pos]
          linarith [hdet_real]
  set u : ℤ := -eps * ((a' : ℤ) * q1 - (b' : ℤ) * p1)
  set v : ℤ := -eps * ((b' : ℤ) * p0 - (a' : ℤ) * q0)
  have heps_sq : eps * eps = 1 := by
    rw [← heps_def, ← pow_add, ← two_mul, pow_mul]
    norm_num
  have ha'_decomp : (a' : ℤ) = u * p0 + v * p1 := by
    have h1 : u * p0 + v * p1 = eps * ((a' : ℤ) * (p1 * q0 - p0 * q1)) := by
      simp only [u, v]
      ring
    rw [h1, hdet_int]
    calc (a' : ℤ) = (eps * eps) * (a' : ℤ) := by rw [heps_sq, one_mul]
      _ = eps * ((a' : ℤ) * eps) := by ring
  have hb'_decomp : (b' : ℤ) = u * q0 + v * q1 := by
    have h1 : u * q0 + v * q1 = eps * ((b' : ℤ) * (p1 * q0 - p0 * q1)) := by
      simp only [u, v]
      ring
    rw [h1, hdet_int]
    calc (b' : ℤ) = (eps * eps) * (b' : ℤ) := by rw [heps_sq, one_mul]
      _ = eps * ((b' : ℤ) * eps) := by ring
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hb'_u : (b' : ℤ) = u * q0 := by rw [hb'_decomp, hv0]; ring
    have ha'_u : (a' : ℤ) = u * p0 := by rw [ha'_decomp, hv0]; ring
    apply hne
    have hcross : (a' : ℤ) * (q0.toNat : ℤ) = (p0.toNat : ℤ) * (b' : ℤ) := by
      rw [hp_eq, hq_eq, ha'_u, hb'_u]
      ring
    exact_mod_cast hcross
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hb'_v : (b' : ℤ) = v * q1 := by rw [hb'_decomp, hu0]; ring
    rcases lt_or_gt_of_ne hv_ne with hv_neg | hv_pos
    · have : v * q1 < 0 := mul_neg_of_neg_of_pos hv_neg hq1_pos
      linarith
    · have : q1 ≤ v * q1 := le_mul_of_one_le_left (le_of_lt hq1_pos) (by omega)
      linarith
  have huv_opp : (u < 0 ∧ 0 < v) ∨ (0 < u ∧ v < 0) := by
    rcases lt_or_gt_of_ne hv_ne with hv_neg | hv_pos
    · right
      refine ⟨?_, hv_neg⟩
      rcases lt_trichotomy u 0 with hu_neg | hu0 | hu_pos
      · exfalso
        have h1 : u * q0 < 0 := mul_neg_of_neg_of_pos hu_neg hq_pos
        have h2 : v * q1 < 0 := mul_neg_of_neg_of_pos hv_neg hq1_pos
        linarith
      · exact False.elim (hu_ne hu0)
      · exact hu_pos
    · left
      refine ⟨?_, hv_pos⟩
      rcases lt_trichotomy u 0 with hu_neg | hu0 | hu_pos
      · exact hu_neg
      · exact False.elim (hu_ne hu0)
      · exfalso
        have h1 : 0 < u * q0 := mul_pos hu_pos hq_pos
        have h2 : q1 ≤ v * q1 := le_mul_of_one_le_left (le_of_lt hq1_pos) (by omega)
        linarith
  have hlin_comb : (b' : ℝ) * ξ - (a' : ℝ) =
      (u : ℝ) * ((q0 : ℝ) * ξ - (p0 : ℝ)) + (v : ℝ) * ((q1 : ℝ) * ξ - (p1 : ℝ)) := by
    have ha'_r : (a' : ℝ) = (u : ℝ) * (p0 : ℝ) + (v : ℝ) * (p1 : ℝ) := by exact_mod_cast ha'_decomp
    have hb'_r : (b' : ℝ) = (u : ℝ) * (q0 : ℝ) + (v : ℝ) * (q1 : ℝ) := by exact_mod_cast hb'_decomp
    rw [ha'_r, hb'_r]
    ring
  have hcomb_val : (b' : ℝ) * ξ - (a' : ℝ) =
      ((eps : ℝ) * ((u : ℝ) * r2 - (v : ℝ))) / ((q1 : ℝ) * r2 + (q0 : ℝ)) := by
    rw [hlin_comb, herr_n, herr_n1]
    field_simp [ne_of_gt hD_pos]
    ring
  have habs_uv : r2 < |(u : ℝ) * r2 - (v : ℝ)| := by
    rcases huv_opp with ⟨hu_neg, hv_pos⟩ | ⟨hu_pos, hv_neg⟩
    · have hu_le : (u : ℝ) ≤ -1 := by exact_mod_cast (show u ≤ -1 by omega)
      have hv_ge : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
      have hneg : (u : ℝ) * r2 - (v : ℝ) < -r2 := by nlinarith
      rw [abs_of_neg (by linarith)]
      linarith
    · have hu_ge : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show 1 ≤ u by omega)
      have hv_le : (v : ℝ) ≤ -1 := by exact_mod_cast (show v ≤ -1 by omega)
      have hpos' : r2 < (u : ℝ) * r2 - (v : ℝ) := by nlinarith
      rw [abs_of_pos (by linarith)]
      linarith
  have habs_sign : |(eps : ℝ)| = 1 := by
    have heps_r : (eps : ℝ) = (-1 : ℝ) ^ n := by exact_mod_cast heps_def.symm
    rw [heps_r, abs_pow, abs_neg, abs_one, one_pow]
  have hr2_pos : 0 < r2 := by linarith
  have hform_lt : |(q0 : ℝ) * ξ - (p0 : ℝ)| < |(b' : ℝ) * ξ - (a' : ℝ)| := by
    rw [herr_n, hcomb_val, abs_div, abs_div, abs_mul, abs_mul, habs_sign, one_mul, one_mul,
      abs_of_pos hr2_pos, abs_of_pos hD_pos]
    exact div_lt_div_of_pos_right habs_uv hD_pos
  have hq_real : ((q0.toNat : ℕ) : ℝ) = (q0 : ℝ) := by exact_mod_cast hq_eq
  have hp_real : ((p0.toNat : ℕ) : ℝ) = (p0 : ℝ) := by exact_mod_cast hp_eq
  have hq_pos_r : (0 : ℝ) < ((q0.toNat : ℕ) : ℝ) := by
    rw [hq_real]
    exact Int.cast_pos.mpr hq_pos
  have hb'_pos_r : (0 : ℝ) < (b' : ℝ) := Nat.cast_pos.mpr hb'
  have hb'_le_r : (b' : ℝ) ≤ ((q0.toNat : ℕ) : ℝ) := by
    rw [hq_real]
    exact_mod_cast hb'_le
  have hquot_lt : |ξ - ((p0.toNat : ℕ) : ℝ) / ((q0.toNat : ℕ) : ℝ)| <
      |ξ - (a' : ℝ) / (b' : ℝ)| := by
    have hl : |ξ - ((p0.toNat : ℕ) : ℝ) / ((q0.toNat : ℕ) : ℝ)| =
        |(q0 : ℝ) * ξ - (p0 : ℝ)| / ((q0.toNat : ℕ) : ℝ) := by
      have hrew : ξ - ((p0.toNat : ℕ) : ℝ) / ((q0.toNat : ℕ) : ℝ) =
          ((q0 : ℝ) * ξ - (p0 : ℝ)) / ((q0.toNat : ℕ) : ℝ) := by
        rw [hq_real, hp_real]
        field_simp [ne_of_gt (Int.cast_pos.mpr hq_pos)]
      rw [hrew, abs_div, abs_of_pos hq_pos_r]
    have hr : |ξ - (a' : ℝ) / (b' : ℝ)| = |(b' : ℝ) * ξ - (a' : ℝ)| / (b' : ℝ) := by
      have hrew : ξ - (a' : ℝ) / (b' : ℝ) = ((b' : ℝ) * ξ - (a' : ℝ)) / (b' : ℝ) := by
        field_simp [ne_of_gt hb'_pos_r]
      rw [hrew, abs_div, abs_of_pos hb'_pos_r]
    rw [hl, hr]
    calc |(q0 : ℝ) * ξ - (p0 : ℝ)| / ((q0.toNat : ℕ) : ℝ)
          < |(b' : ℝ) * ξ - (a' : ℝ)| / ((q0.toNat : ℕ) : ℝ) :=
            div_lt_div_of_pos_right hform_lt hq_pos_r
      _ ≤ |(b' : ℝ) * ξ - (a' : ℝ)| / (b' : ℝ) :=
            div_le_div_of_nonneg_left (abs_nonneg _) hb'_pos_r hb'_le_r
  rw [abs_sub_ibnEzraApprox_eq_sqrt_two_mul, abs_sub_ibnEzraApprox_eq_sqrt_two_mul]
  exact mul_lt_mul_of_pos_left hquot_lt hsqrt_pos

/-! ### Exact First Twenty Convergents of `π / √2` -/

private theorem real_convergent_step_of_Ioo {ξ lo hi : ℝ} {a : ℤ}
    (ha_lo : (a : ℝ) < lo) (hhi_a : hi < (a : ℝ) + 1) (hlo : lo < ξ) (hhi : ξ < hi) :
    ⌊ξ⌋ = a ∧
      1 / (hi - (a : ℝ)) < (Int.fract ξ)⁻¹ ∧
      (Int.fract ξ)⁻¹ < 1 / (lo - (a : ℝ)) ∧
      ξ.convergent 0 = a ∧
      ∀ n : ℕ, ξ.convergent (n + 1) = a + ((Int.fract ξ)⁻¹.convergent n)⁻¹ := by
  have hfl : ⌊ξ⌋ = a := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hfr_lo : lo - (a : ℝ) < Int.fract ξ := by
    rw [Int.fract, hfl]
    linarith
  have hfr_hi : Int.fract ξ < hi - (a : ℝ) := by
    rw [Int.fract, hfl]
    linarith
  have hfr_pos : 0 < Int.fract ξ := by linarith
  refine ⟨hfl, ?_, ?_, ?_, ?_⟩
  · simpa only [one_div] using one_div_lt_one_div_of_lt hfr_pos hfr_hi
  · simpa only [one_div] using one_div_lt_one_div_of_lt (by linarith) hfr_lo
  · rw [Real.convergent_zero, hfl]
  · intro n
    rw [Real.convergent_succ, hfl]

private theorem pi_div_sqrt_two_bounds_d19 :
    (22214414690791831235 : ℝ) / 10 ^ 19 < Real.pi / Real.sqrt 2 ∧
      Real.pi / Real.sqrt 2 < (22214414690791831236 : ℝ) / 10 ^ 19 :=
  ⟨pi_div_sqrt_two_gt_d19, pi_div_sqrt_two_lt_d19⟩

/-- Exact values of the first twenty continued fraction convergents of `π / √2`
(`reddy.tex`, lines 100–107). -/
theorem pi_div_sqrt_two_first_twenty_convergents :
    List.ofFn (fun i : Fin 20 ↦ (Real.pi / Real.sqrt 2).convergent i) =
      [2, 9 / 4, 11 / 5, 20 / 9, 311 / 140, 953 / 429, 1264 / 569, 11065 / 4981,
        45524 / 20493, 56589 / 25474, 102113 / 45967, 158702 / 71441, 260815 / 117408,
        1201962 / 541073, 1462777 / 658481, 2664739 / 1199554, 9456994 / 4257143,
        12121733 / 5456697, 70065659 / 31540628, 82187392 / 36997325] := by
  obtain ⟨h0_lo, h0_hi⟩ := pi_div_sqrt_two_bounds_d19
  obtain ⟨_, h1_lo, h1_hi, hc0, hs0⟩ :=
    real_convergent_step_of_Ioo (a := 2) (by norm_num) (by norm_num) h0_lo h0_hi
  obtain ⟨_, h2_lo, h2_hi, hc1, hs1⟩ :=
    real_convergent_step_of_Ioo (a := 4) (by norm_num) (by norm_num) h1_lo h1_hi
  obtain ⟨_, h3_lo, h3_hi, hc2, hs2⟩ :=
    real_convergent_step_of_Ioo (a := 1) (by norm_num) (by norm_num) h2_lo h2_hi
  obtain ⟨_, h4_lo, h4_hi, hc3, hs3⟩ :=
    real_convergent_step_of_Ioo (a := 1) (by norm_num) (by norm_num) h3_lo h3_hi
  obtain ⟨_, h5_lo, h5_hi, hc4, hs4⟩ :=
    real_convergent_step_of_Ioo (a := 15) (by norm_num) (by norm_num) h4_lo h4_hi
  obtain ⟨_, h6_lo, h6_hi, hc5, hs5⟩ :=
    real_convergent_step_of_Ioo (a := 3) (by norm_num) (by norm_num) h5_lo h5_hi
  obtain ⟨_, h7_lo, h7_hi, hc6, hs6⟩ :=
    real_convergent_step_of_Ioo (a := 1) (by norm_num) (by norm_num) h6_lo h6_hi
  obtain ⟨_, h8_lo, h8_hi, hc7, hs7⟩ :=
    real_convergent_step_of_Ioo (a := 8) (by norm_num) (by norm_num) h7_lo h7_hi
  obtain ⟨_, h9_lo, h9_hi, hc8, hs8⟩ :=
    real_convergent_step_of_Ioo (a := 4) (by norm_num) (by norm_num) h8_lo h8_hi
  obtain ⟨_, h10_lo, h10_hi, hc9, hs9⟩ :=
    real_convergent_step_of_Ioo (a := 1) (by norm_num) (by norm_num) h9_lo h9_hi
  obtain ⟨_, h11_lo, h11_hi, hc10, hs10⟩ :=
    real_convergent_step_of_Ioo (a := 1) (by norm_num) (by norm_num) h10_lo h10_hi
  obtain ⟨_, h12_lo, h12_hi, hc11, hs11⟩ :=
    real_convergent_step_of_Ioo (a := 1) (by norm_num) (by norm_num) h11_lo h11_hi
  obtain ⟨_, h13_lo, h13_hi, hc12, hs12⟩ :=
    real_convergent_step_of_Ioo (a := 1) (by norm_num) (by norm_num) h12_lo h12_hi
  obtain ⟨_, h14_lo, h14_hi, hc13, hs13⟩ :=
    real_convergent_step_of_Ioo (a := 4) (by norm_num) (by norm_num) h13_lo h13_hi
  obtain ⟨_, h15_lo, h15_hi, hc14, hs14⟩ :=
    real_convergent_step_of_Ioo (a := 1) (by norm_num) (by norm_num) h14_lo h14_hi
  obtain ⟨_, h16_lo, h16_hi, hc15, hs15⟩ :=
    real_convergent_step_of_Ioo (a := 1) (by norm_num) (by norm_num) h15_lo h15_hi
  obtain ⟨_, h17_lo, h17_hi, hc16, hs16⟩ :=
    real_convergent_step_of_Ioo (a := 3) (by norm_num) (by norm_num) h16_lo h16_hi
  obtain ⟨_, h18_lo, h18_hi, hc17, hs17⟩ :=
    real_convergent_step_of_Ioo (a := 1) (by norm_num) (by norm_num) h17_lo h17_hi
  obtain ⟨_, h19_lo, h19_hi, hc18, hs18⟩ :=
    real_convergent_step_of_Ioo (a := 5) (by norm_num) (by norm_num) h18_lo h18_hi
  obtain ⟨_, _, _, hc19, _⟩ :=
    real_convergent_step_of_Ioo (a := 1) (by norm_num) (by norm_num) h19_lo h19_hi
  simp only [List.ofFn_succ, Fin.val_zero, Fin.val_succ, List.ofFn_zero, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc0]; norm_num
  · rw [hs0, hc1]; norm_num
  · rw [hs0, hs1, hc2]; norm_num
  · rw [hs0, hs1, hs2, hc3]; norm_num
  · rw [hs0, hs1, hs2, hs3, hc4]; norm_num
  · rw [hs0, hs1, hs2, hs3, hs4, hc5]; norm_num
  · rw [hs0, hs1, hs2, hs3, hs4, hs5, hc6]; norm_num
  · rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hc7]; norm_num
  · rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hc8]; norm_num
  · rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hc9]; norm_num
  · rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hc10]; norm_num
  · rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hc11]; norm_num
  · rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hc12]; norm_num
  · rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hc13]; norm_num
  · rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hc14]; norm_num
  · rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hc15]
    norm_num
  · rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hc16]
    norm_num
  · rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16,
      hc17]
    norm_num
  · rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16,
      hs17, hc18]
    norm_num
  · rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16,
      hs17, hs18, hc19]
    norm_num

private theorem cfRem_step_of_Ioo {ξ : ℝ} {lo hi lo' hi' : ℚ} {a : ℤ}
    (hlo : (lo : ℝ) < ξ) (hhi : ξ < (hi : ℝ))
    (ha_lo : (a : ℚ) < lo) (hhi_a : hi < (a : ℚ) + 1)
    (hlo' : lo' ≤ 1 / (hi - a)) (hhi' : 1 / (lo - a) ≤ hi') :
    Int.fract ξ ≠ 0 ∧ (lo' : ℝ) < (Int.fract ξ)⁻¹ ∧ (Int.fract ξ)⁻¹ < (hi' : ℝ) := by
  have ha_lo' : (a : ℝ) < (lo : ℝ) := by exact_mod_cast ha_lo
  have hhi_a' : (hi : ℝ) < (a : ℝ) + 1 := by exact_mod_cast hhi_a
  have hlo'_r : (lo' : ℝ) ≤ 1 / ((hi : ℝ) - (a : ℝ)) := by exact_mod_cast hlo'
  have hhi'_r : 1 / ((lo : ℝ) - (a : ℝ)) ≤ (hi' : ℝ) := by exact_mod_cast hhi'
  have hfl : ⌊ξ⌋ = a := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hfr_lo : (lo : ℝ) - (a : ℝ) < Int.fract ξ := by
    rw [Int.fract, hfl]
    linarith
  have hfr_hi : Int.fract ξ < (hi : ℝ) - (a : ℝ) := by
    rw [Int.fract, hfl]
    linarith
  have hfr_pos : 0 < Int.fract ξ := by linarith
  refine ⟨ne_of_gt hfr_pos, ?_, ?_⟩
  · refine lt_of_le_of_lt hlo'_r ?_
    simpa only [one_div] using one_div_lt_one_div_of_lt hfr_pos hfr_hi
  · refine lt_of_lt_of_le ?_ hhi'_r
    simpa only [one_div] using one_div_lt_one_div_of_lt (by linarith) hfr_lo

private theorem pi_div_sqrt_two_cfRem_ne_zero :
    ∀ m ≤ 20, Int.fract (cfRem (Real.pi / Real.sqrt 2) m) ≠ 0 := by
  obtain ⟨h0_lo', h0_hi'⟩ := pi_div_sqrt_two_bounds_d19
  have h0_lo : ((22214414690791831235 / 10 ^ 19 : ℚ) : ℝ) < cfRem (Real.pi / Real.sqrt 2) 0 := by
    push_cast; exact h0_lo'
  have h0_hi : cfRem (Real.pi / Real.sqrt 2) 0 < ((22214414690791831236 / 10 ^ 19 : ℚ) : ℝ) := by
    push_cast; exact h0_hi'
  obtain ⟨hf0, h1_lo, h1_hi⟩ := cfRem_step_of_Ioo h0_lo h0_hi (a := 2)
    (lo' := 4515865994559581 / 10 ^ 15) (hi' := 4515865994559581003 / 10 ^ 18)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hf1, h2_lo, h2_hi⟩ := cfRem_step_of_Ioo h1_lo h1_hi (a := 4)
    (lo' := 1938487922340659237 / 10 ^ 18) (hi' := 1938487922340659249 / 10 ^ 18)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hf2, h3_lo, h3_hi⟩ := cfRem_step_of_Ioo h2_lo h2_hi (a := 1)
    (lo' := 1065543813825461937 / 10 ^ 18) (hi' := 16649122091022843 / 15625000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hf3, h4_lo, h4_hi⟩ := cfRem_step_of_Ioo h3_lo h3_hi (a := 1)
    (lo' := 3814242495344113477 / 250000000000000000) (hi' := 76284849906882287 / 5000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hf4, h5_lo, h5_hi⟩ := cfRem_step_of_Ioo h4_lo h4_hi (a := 15)
    (lo' := 3891505126954942249 / 10 ^ 18) (hi' := 3891505126954995133 / 10 ^ 18)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hf5, h6_lo, h6_hi⟩ := cfRem_step_of_Ioo h5_lo h5_hi (a := 3)
    (lo' := 224339708155258179 / 200000000000000000)
    (hi' := 224339708155271487 / 200000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hf6, h7_lo, h7_hi⟩ := cfRem_step_of_Ioo h6_lo h6_hi (a := 1)
    (lo' := 8217025394229472609 / 10 ^ 18) (hi' := 4108512697116982679 / 500000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hf7, h8_lo, h8_hi⟩ := cfRem_step_of_Ioo h7_lo h7_hi (a := 8)
    (lo' := 921551142463950357 / 200000000000000000)
    (hi' := 2303877856207569597 / 500000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hf8, h9_lo, h9_hi⟩ := cfRem_step_of_Ioo h8_lo h8_hi (a := 4)
    (lo' := 1645397944555938329 / 10 ^ 18) (hi' := 205674743101772993 / 125000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hf9, h10_lo, h10_hi⟩ := cfRem_step_of_Ioo h9_lo h9_hi (a := 1)
    (lo' := 1549431646064366191 / 10 ^ 18) (hi' := 1549431646684346363 / 10 ^ 18)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hf10, h11_lo, h11_hi⟩ := cfRem_step_of_Ioo h10_lo h10_hi (a := 1)
    (lo' := 4550156539192351 / 2500000000000000) (hi' := 910031308865352017 / 500000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hf11, h12_lo, h12_hi⟩ := cfRem_step_of_Ioo h11_lo h11_hi (a := 1)
    (lo' := 152427384564733421 / 125000000000000000) (hi' := 1219419079571778749 / 10 ^ 18)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hf12, h13_lo, h13_hi⟩ := cfRem_step_of_Ioo h12_lo h12_hi (a := 1)
    (lo' := 455748881 / 10 ^ 8) (hi' := 56968611 / 12500000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hf13, h14_lo, h14_hi⟩ := cfRem_step_of_Ioo h13_lo h13_hi (a := 4)
    (lo' := 7175031 / 4000000) (hi' := 89687899 / 50000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hf14, h15_lo, h15_hi⟩ := cfRem_step_of_Ioo h14_lo h14_hi (a := 1)
    (lo' := 25196597 / 20000000) (hi' := 62991511 / 50000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hf15, h16_lo, h16_hi⟩ := cfRem_step_of_Ioo h15_lo h15_hi (a := 1)
    (lo' := 192433351 / 50000000) (hi' := 384867251 / 10 ^ 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hf16, h17_lo, h17_hi⟩ := cfRem_step_of_Ioo h16_lo h16_hi (a := 3)
    (lo' := 117831081 / 10 ^ 8) (hi' := 23566369 / 20000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hf17, h18_lo, h18_hi⟩ := cfRem_step_of_Ioo h17_lo h17_hi (a := 1)
    (lo' := 280397233 / 50000000) (hi' := 112163699 / 20000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hf18, h19_lo, h19_hi⟩ := cfRem_step_of_Ioo h18_lo h18_hi (a := 5)
    (lo' := 164423667 / 10 ^ 8) (hi' := 10280541 / 6250000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hf19, h20_lo, h20_hi⟩ := cfRem_step_of_Ioo h19_lo h19_hi (a := 1)
    (lo' := 9691627 / 6250000) (hi' := 155222459 / 10 ^ 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hf20, _, _⟩ := cfRem_step_of_Ioo h20_lo h20_hi (a := 1)
    (lo' := 90542871 / 50000000) (hi' := 45400039 / 25000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro m hm
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    k
  · exact hf0
  · exact hf1
  · exact hf2
  · exact hf3
  · exact hf4
  · exact hf5
  · exact hf6
  · exact hf7
  · exact hf8
  · exact hf9
  · exact hf10
  · exact hf11
  · exact hf12
  · exact hf13
  · exact hf14
  · exact hf15
  · exact hf16
  · exact hf17
  · exact hf18
  · exact hf19
  · exact hf20
  · omega

/-- All of the first twenty continued fraction convergents of `π / √2` are strict best Ibn Ezra
champions up to their respective denominators (`reddy.tex`, lines 99–107). -/
theorem pi_div_sqrt_two_convergents_strict_best :
    IsStrictBestIbnEzraApprox Real.pi 2 2 1 ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 19 →
        IsStrictBestIbnEzraApprox Real.pi
          ((cfDen (Real.pi / Real.sqrt 2) n).toNat + 1)
          (cfNum (Real.pi / Real.sqrt 2) n).toNat
          (cfDen (Real.pi / Real.sqrt 2) n).toNat := by
  refine ⟨?_, fun n hn1 hn19 ↦ ?_⟩
  · refine (isStrictBestIbnEzraApprox_of_half_den_sq (x := Real.pi) (a := 2) (b := 1)
      (by decide) (by decide) ?_).1
    obtain ⟨h0_lo, h0_hi⟩ := pi_div_sqrt_two_bounds_d19
    rw [abs_lt]
    constructor <;> linarith
  · exact isStrictBestIbnEzraApprox_of_convergent Real.pi_pos hn1 fun m hm ↦
      pi_div_sqrt_two_cfRem_ne_zero m (by omega)

end Papers.arxiv_2609_25098
