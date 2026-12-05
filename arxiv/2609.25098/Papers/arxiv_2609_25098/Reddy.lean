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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# RSJ Reddy Radical Approximations to Pi

Formalization of Proposition 2 (optimality and uniqueness of RSJ Reddy's "Cosmic Pi"
`(14 - √2) / 4` among `(a - b * √2) / c` with positive integers `a, b, c` and `b, c ≤ 6`,
together with sharpness at `K = 8` via `(35 - 7 * √2) / 8`) and the four
`BestRad(Pi, sqrt(2), K)` evaluations for `K ∈ {10, 20, 40, 100}` from Section "Approximating Pi
the RSJ Reddy way".

## Main declarations

* `Papers.arxiv_2609_25098.prop2_unique`: unique optimality of `(14 - √2) / 4` for `b, c ≤ 6`.
* `Papers.arxiv_2609_25098.prop2`: Proposition 2 of the paper.
* `Papers.arxiv_2609_25098.prop2_sharp_at_8`: counterexample `(35 - 7 * √2) / 8` at `K = 8`.
* `Papers.arxiv_2609_25098.bestRad_pi_sqrt2_10`: `BestRad(Pi, sqrt(2), 10) = 41 / 9 - √2`.
* `Papers.arxiv_2609_25098.bestRad_pi_sqrt2_20`: `BestRad(Pi, sqrt(2), 20) = 71 / 19 - 8√2 / 19`.
* `Papers.arxiv_2609_25098.bestRad_pi_sqrt2_40`: `BestRad(Pi, sqrt(2), 40) = 52 / 11 - 37√2 / 33`.
* `Papers.arxiv_2609_25098.bestRad_pi_sqrt2_100`:
  `BestRad(Pi, sqrt(2), 100) = 192 / 17 - 98√2 / 17`.

## Source correspondence

* `reddy.tex`, lines 114–124 (Proposition 2).
* `reddy.tex`, lines 126–137 (`BestRad` evaluations for
  `K = 10, 20, 40, 100`).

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

private def reddyCertBand (P_lo P_hi S_lo S_hi E_hi D a₀ b₀ c₀ K b' : ℕ) : Bool :=
  (List.range K).all fun i ↦
    reddyCertRow P_lo P_hi S_lo S_hi E_hi D a₀ b₀ c₀ b' (i + 1)

private theorem isUniqueBestReddyApprox_of_band {K a₀ b₀ c₀ E_hi : ℕ}
    (ha₀ : 1 ≤ a₀) (hb₀ : 1 ≤ b₀) (hb₀K : b₀ ≤ K) (hc₀ : 1 ≤ c₀) (hc₀K : c₀ ≤ K)
    (hE_hi : |Real.pi - reddyApprox (Real.sqrt 2) a₀ b₀ c₀| < (E_hi : ℝ) / ((10 ^ 15 : ℕ) : ℝ))
    (hband : (List.range K).all (fun j ↦
      reddyCertBand 3141592653589793 3141592653589794
        1414213562373095 1414213562373096 E_hi (10 ^ 15) a₀ b₀ c₀ K (j + 1)) = true) :
    IsUniqueBestReddyApprox Real.pi (Real.sqrt 2) K a₀ b₀ c₀ := by
  refine isUniqueBestReddyApprox_of_cert (D := 10 ^ 15) (P_lo := 3141592653589793)
    (P_hi := 3141592653589794) (S_lo := 1414213562373095) (S_hi := 1414213562373096)
    (by positivity) ha₀ hb₀ hb₀K hc₀ hc₀K
    ?_ ?_ ?_ ?_ hE_hi fun b' c' hb' hb'K hc' hc'K ↦ ?_
  · exact_mod_cast pi_gt_d15
  · exact_mod_cast pi_lt_d15
  · exact_mod_cast sqrt_two_gt_d15
  · exact_mod_cast sqrt_two_lt_d15
  · rw [List.all_eq_true] at hband
    have hb_mem : b' - 1 ∈ List.range K := List.mem_range.mpr (by omega)
    have hrow := hband (b' - 1) hb_mem
    have hb_eq : b' - 1 + 1 = b' := by omega
    rw [hb_eq] at hrow
    unfold reddyCertBand at hrow
    rw [List.all_eq_true] at hrow
    have hc_mem : c' - 1 ∈ List.range K := List.mem_range.mpr (by omega)
    have hc_eq : c' - 1 + 1 = c' := by omega
    simpa [hc_eq] using hrow (c' - 1) hc_mem

private theorem reddyApprox_pi_sqrt2_error_bounds {a b c : ℕ} {lo hi : ℝ}
    (h : ∀ p s : ℝ,
      (3.14159265358979323846 : ℝ) < p → p < (3.14159265358979323847 : ℝ) →
      (1414213562373095048801 : ℝ) / 10 ^ 21 < s →
      s < (1414213562373095048802 : ℝ) / 10 ^ 21 →
      lo < |p - ((a : ℝ) - (b : ℝ) * s) / (c : ℝ)| ∧
        |p - ((a : ℝ) - (b : ℝ) * s) / (c : ℝ)| < hi) :
    lo < |Real.pi - reddyApprox (Real.sqrt 2) a b c| ∧
      |Real.pi - reddyApprox (Real.sqrt 2) a b c| < hi := by
  rw [reddyApprox_def]
  exact h Real.pi (Real.sqrt 2) Real.pi_gt_d20 Real.pi_lt_d20 sqrt_two_gt_d21 sqrt_two_lt_d21

private theorem reddyApprox_pi_sqrt2_error_lt {a b c : ℕ} {hi : ℝ}
    (h : ∀ p s : ℝ,
      (3.14159265358979323846 : ℝ) < p → p < (3.14159265358979323847 : ℝ) →
      (1414213562373095048801 : ℝ) / 10 ^ 21 < s →
      s < (1414213562373095048802 : ℝ) / 10 ^ 21 →
      |p - ((a : ℝ) - (b : ℝ) * s) / (c : ℝ)| < hi) :
    |Real.pi - reddyApprox (Real.sqrt 2) a b c| < hi := by
  rw [reddyApprox_def]
  exact h Real.pi (Real.sqrt 2) Real.pi_gt_d20 Real.pi_lt_d20 sqrt_two_gt_d21 sqrt_two_lt_d21

/-- Certified 15-digit error bounds for Reddy's Cosmic Pi `(14 - √2) / 4`. -/
theorem cosmic_pi_error_bounds :
    (4853955816932 : ℝ) / 10 ^ 15 < |Real.pi - reddyApprox (Real.sqrt 2) 14 1 4| ∧
      |Real.pi - reddyApprox (Real.sqrt 2) 14 1 4| < (4853955816934 : ℝ) / 10 ^ 15 :=
  reddyApprox_pi_sqrt2_error_bounds fun p s _ _ _ _ ↦ by
    norm_num
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    constructor <;> linarith

/-- Reddy's Cosmic Pi `(14 - √2) / 4` is the unique best approximation of `π` in the form
`(a - b * √2) / c` with positive integers `a, b, c` and `b, c ≤ 6`. -/
theorem prop2_unique : IsUniqueBestReddyApprox Real.pi (Real.sqrt 2) 6 14 1 4 :=
  isUniqueBestReddyApprox_of_band (E_hi := 4853955816934)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by exact_mod_cast cosmic_pi_error_bounds.2) (by decide)

/-- **Proposition 2** (`reddy.tex`, lines 120–124): `(14 - √2) / 4` is the best approximation of
`π` in the form `(a - b * √2) / c` with positive integers `a, b, c` and `b, c ≤ 6`. -/
theorem prop2 : IsBestReddyApprox Real.pi (Real.sqrt 2) 6 14 1 4 :=
  prop2_unique.isBestReddyApprox

/-- Sharpness of `b, c ≤ 6` in Proposition 2: at `b = 7, c = 8`, `(35 - 7 * √2) / 8` is strictly
closer to `π` than `(14 - √2) / 4`. -/
theorem prop2_sharp_at_8 :
    |Real.pi - reddyApprox (Real.sqrt 2) 35 7 8| <
        |Real.pi - reddyApprox (Real.sqrt 2) 14 1 4| ∧
      ¬ IsBestReddyApprox Real.pi (Real.sqrt 2) 8 14 1 4 := by
  have h35 : |Real.pi - reddyApprox (Real.sqrt 2) 35 7 8| < (41 : ℝ) / 10 ^ 4 :=
    reddyApprox_pi_sqrt2_error_lt fun _ _ _ _ _ _ ↦ by
      norm_num; rw [abs_lt]; constructor <;> linarith
  have hlt : |Real.pi - reddyApprox (Real.sqrt 2) 35 7 8| <
      |Real.pi - reddyApprox (Real.sqrt 2) 14 1 4| := by
    have h14 := cosmic_pi_error_bounds.1
    linarith
  refine ⟨hlt, fun hbest ↦ ?_⟩
  rw [isBestReddyApprox_iff] at hbest
  have hle := hbest.2.2.2.2.2 35 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith

private theorem bestRad_pi_sqrt2_cert {K a b c E_hi : ℕ} {rhs lo : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hbK : b ≤ K) (hc : 1 ≤ c) (hcK : c ≤ K)
    (herr : ∀ p s : ℝ,
      (3.14159265358979323846 : ℝ) < p → p < (3.14159265358979323847 : ℝ) →
      (1414213562373095048801 : ℝ) / 10 ^ 21 < s →
      s < (1414213562373095048802 : ℝ) / 10 ^ 21 →
      lo < |p - ((a : ℝ) - (b : ℝ) * s) / (c : ℝ)| ∧
        |p - ((a : ℝ) - (b : ℝ) * s) / (c : ℝ)| < (E_hi : ℝ) / 10 ^ 15)
    (hrhs : ((a : ℝ) - (b : ℝ) * Real.sqrt 2) / (c : ℝ) = rhs)
    (hband : (List.range K).all (fun j ↦
      reddyCertBand 3141592653589793 3141592653589794
        1414213562373095 1414213562373096 E_hi (10 ^ 15) a b c K (j + 1)) = true) :
    IsUniqueBestReddyApprox Real.pi (Real.sqrt 2) K a b c ∧
      reddyApprox (Real.sqrt 2) a b c = rhs ∧
      lo < |Real.pi - reddyApprox (Real.sqrt 2) a b c| ∧
      |Real.pi - reddyApprox (Real.sqrt 2) a b c| < (E_hi : ℝ) / 10 ^ 15 := by
  have hbnd := reddyApprox_pi_sqrt2_error_bounds herr
  have hE : |Real.pi - reddyApprox (Real.sqrt 2) a b c| <
      (E_hi : ℝ) / ((10 ^ 15 : ℕ) : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hbnd.2
  refine ⟨isUniqueBestReddyApprox_of_band ha hb hbK hc hcK hE hband, ?_, hbnd.1, hbnd.2⟩
  rw [reddyApprox_def]
  exact hrhs

/-- `BestRad(Pi, sqrt(2), 10)`: `(41 - 9 * √2) / 9 = 41 / 9 - √2` is the unique best Reddy
approximation to `π` for `1 ≤ b, c ≤ 10`, with error `0.000250660407332731...`. -/
theorem bestRad_pi_sqrt2_10 :
    IsUniqueBestReddyApprox Real.pi (Real.sqrt 2) 10 41 9 9 ∧
      reddyApprox (Real.sqrt 2) 41 9 9 = 41 / 9 - Real.sqrt 2 ∧
      (250660407332 : ℝ) / 10 ^ 15 < |Real.pi - reddyApprox (Real.sqrt 2) 41 9 9| ∧
      |Real.pi - reddyApprox (Real.sqrt 2) 41 9 9| < (250660407334 : ℝ) / 10 ^ 15 :=
  bestRad_pi_sqrt2_cert (K := 10) (a := 41) (b := 9) (c := 9) (E_hi := 250660407334)
    (rhs := 41 / 9 - Real.sqrt 2) (lo := (250660407332 : ℝ) / 10 ^ 15)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ ↦ by
      norm_num; rw [abs_of_nonneg (by linarith)]; constructor <;> linarith)
    (by norm_num; ring) (by decide)

/-- `BestRad(Pi, sqrt(2), 20)`: `(71 - 8 * √2) / 19 = 71 / 19 - 8 * √2 / 19` is the unique best
Reddy approximation to `π` for `1 ≤ b, c ≤ 20`, with error `0.00020889037846483...`. -/
theorem bestRad_pi_sqrt2_20 :
    IsUniqueBestReddyApprox Real.pi (Real.sqrt 2) 20 71 8 19 ∧
      reddyApprox (Real.sqrt 2) 71 8 19 = 71 / 19 - 8 * Real.sqrt 2 / 19 ∧
      (208890378464 : ℝ) / 10 ^ 15 < |Real.pi - reddyApprox (Real.sqrt 2) 71 8 19| ∧
      |Real.pi - reddyApprox (Real.sqrt 2) 71 8 19| < (208890378466 : ℝ) / 10 ^ 15 :=
  bestRad_pi_sqrt2_cert (K := 20) (a := 71) (b := 8) (c := 19) (E_hi := 208890378466)
    (rhs := 71 / 19 - 8 * Real.sqrt 2 / 19) (lo := (208890378464 : ℝ) / 10 ^ 15)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ ↦ by
      norm_num; rw [abs_of_nonneg (by linarith)]; constructor <;> linarith)
    (by norm_num; ring) (by decide)

/-- `BestRad(Pi, sqrt(2), 40)`: `(156 - 37 * √2) / 33 = 52 / 11 - 37 * √2 / 33` is the unique best
Reddy approximation to `π` for `1 ≤ b, c ≤ 40`, with error `0.00004668556764564621...`. -/
theorem bestRad_pi_sqrt2_40 :
    IsUniqueBestReddyApprox Real.pi (Real.sqrt 2) 40 156 37 33 ∧
      reddyApprox (Real.sqrt 2) 156 37 33 = 52 / 11 - 37 * Real.sqrt 2 / 33 ∧
      (46685567645 : ℝ) / 10 ^ 15 < |Real.pi - reddyApprox (Real.sqrt 2) 156 37 33| ∧
      |Real.pi - reddyApprox (Real.sqrt 2) 156 37 33| < (46685567647 : ℝ) / 10 ^ 15 :=
  bestRad_pi_sqrt2_cert (K := 40) (a := 156) (b := 37) (c := 33) (E_hi := 46685567647)
    (rhs := 52 / 11 - 37 * Real.sqrt 2 / 33) (lo := (46685567645 : ℝ) / 10 ^ 15)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ ↦ by
      norm_num; rw [abs_sub_comm, abs_of_nonneg (by linarith)]; constructor <;> linarith)
    (by norm_num; ring) (by decide)

/-- `BestRad(Pi, sqrt(2), 100)`: `(192 - 98 * √2) / 17 = 192 / 17 - 98 * √2 / 17` is the unique
best Reddy approximation to `π` for `1 ≤ b, c ≤ 100`, with error `2.484464588... × 10^{-7}`. -/
theorem bestRad_pi_sqrt2_100 :
    IsUniqueBestReddyApprox Real.pi (Real.sqrt 2) 100 192 98 17 ∧
      reddyApprox (Real.sqrt 2) 192 98 17 = 192 / 17 - 98 * Real.sqrt 2 / 17 ∧
      (248446458 : ℝ) / 10 ^ 15 < |Real.pi - reddyApprox (Real.sqrt 2) 192 98 17| ∧
      |Real.pi - reddyApprox (Real.sqrt 2) 192 98 17| < (248446460 : ℝ) / 10 ^ 15 :=
  bestRad_pi_sqrt2_cert (K := 100) (a := 192) (b := 98) (c := 17) (E_hi := 248446460)
    (rhs := 192 / 17 - 98 * Real.sqrt 2 / 17) (lo := (248446458 : ℝ) / 10 ^ 15)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ ↦ by
      norm_num; rw [abs_of_nonneg (by linarith)]; constructor <;> linarith)
    (by norm_num; ring) (by decide)

end Papers.arxiv_2609_25098
