module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karsten Müller, "Gain Bounds for Diagonal
   Superelliptic Equations under the Strong ABC Conjecture", arXiv:2602.19061,
   https://arxiv.org/abs/2602.19061. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2602.19061/README.md.
-/

public import Papers.arxiv_2602_19061.GainBounds
public import Papers.arxiv_2602_19061.TripleArithmetic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sharpness Examples, Non-Triviality Counterexamples, and Concluding Gain Bounds

Formalization of Sections 6, 7, and 9 of Karsten Müller's *Gain Bounds for Diagonal Superelliptic
Equations under the Strong ABC Conjecture* (`arXiv:2602.19061`) in Lean with standard axioms:
rational enclosures for `G_a`, `G_p`, `q`, and `G_{a,min}` on the Reyssat (1987) and de Weger
(1985) triples, Nitaj (1993) `x = 1` and diagonal `(2, 7, 5)` counterexamples for `G_p < 3`,
and concluding `G_a` upper bounds.

## Main declarations

* Section 6.1 (Reyssat 1987): `reyssatSol`, `isDiagSuperellipticSol_reyssat`,
  `reyssat_approxGain_bounds`, `reyssat_powerGain_bounds`, `reyssat_quality_bounds`,
  `reyssat_abcTripleQuality_eq`, `not_strongAbcBound_of_le_reyssat`,
  `not_strongAbcBound_three_halves`, `not_explicitAbcConjectureWithExponent_three_halves`.
* Section 6.2 (de Weger 1985): `deWegerSol`, `isDiagSuperellipticSol_deWeger`,
  `deWeger_powerGain_bounds`, `deWeger_approxGain_bounds`, `deWeger_quality_bounds`,
  `deWeger_quality_gt_three_halves`, `deWeger_structuralApproxGainMin_bounds`,
  `deWeger_strongAbc_upper_bound_bounds`, `deWeger_powerGain_lt_of_effectiveStrongAbc`,
  `deWeger_ultraStrong_threshold_bounds`.
* Section 7.1 (Nitaj 1993): `not_isPosSuperellipticSol_nitaj_printed`,
  `not_isCoprimeSuperellipticSol_nitaj_printed`, `isCoprimeSuperellipticSol_nitaj_actual`,
  `nitaj_actual_powerGain_gt`, `nitaj_actual_powerGain_gt_three`, `nitaj_actual_quality_lt_two`,
  `nitaj_actual_powerGain_lt_strongAbc_limit`, `isCoprimeSuperellipticSol_nitaj_second`,
  `nitaj_second_powerGain_gt_three`, `nitaj_second_quality_lt_two`,
  `nitaj_second_powerGain_lt_strongAbc_limit`,
  `exists_coprimeSuperellipticSol_x_eq_one_powerGain_gt_three`, `isDiagSuperellipticSol_nitaj_diag`,
  `nitaj_diag_powerGain_gt_three`, `exists_diagSuperellipticSol_powerGain_gt_three`.
* Section 9 (Conclusion): `approxGain_lt_three_halves_of_quality_lt_three_halves`,
  `approxGain_lt_three_halves_of_unitCoeffStrongAbc`, `approxGain_lt_two_of_effectiveStrongAbc`,
  `IsDiagSuperellipticSol.approxGain_lt_two_of_effectiveStrongAbc`,
  `DiagSuperellipticSol.approxGain_lt_two_of_effectiveStrongAbc`.

## Source correspondence

* `Power_bound_superelliptic.tex`, line 69 (§1), lines 166–180 (§6.1), lines 182–226 (§6.2 and
  §6.2.1), lines 228–254 (§7 and §7.1), and lines 259–262 (§9).
-/

public section

namespace Papers.arxiv_2602_19061

/-! ### Private Logarithmic Ratio Helpers -/

private lemma div_lt_log_div_log {a b p q : ℕ} (hb : 2 ≤ b) (hq : 1 ≤ q) (hpow : b ^ p < a ^ q) :
    (p : ℝ) / (q : ℝ) < Real.log (a : ℝ) / Real.log (b : ℝ) := by
  have hb_pos : 0 < b := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlt : Real.log (((b ^ p : ℕ) : ℝ)) < Real.log (((a ^ q : ℕ) : ℝ)) :=
    Real.log_lt_log (by exact_mod_cast pow_pos hb_pos p) (by exact_mod_cast hpow)
  simp only [Nat.cast_pow, Real.log_pow] at hlt
  rw [div_lt_div_iff₀ hq_pos hlogb_pos, mul_comm (Real.log (a : ℝ))]
  exact hlt

private lemma log_div_log_lt_div {a b p q : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (hq : 1 ≤ q)
    (hpow : a ^ q < b ^ p) :
    Real.log (a : ℝ) / Real.log (b : ℝ) < (p : ℝ) / (q : ℝ) := by
  have ha_pos : 0 < a := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlt : Real.log (((a ^ q : ℕ) : ℝ)) < Real.log (((b ^ p : ℕ) : ℝ)) :=
    Real.log_lt_log (by exact_mod_cast pow_pos ha_pos q) (by exact_mod_cast hpow)
  simp only [Nat.cast_pow, Real.log_pow] at hlt
  rw [div_lt_div_iff₀ hlogb_pos hq_pos, mul_comm (Real.log (a : ℝ))]
  exact hlt

private lemma lt_log_div_log_of_pow_lt {a b p q : ℕ} {c : ℝ} (hb : 2 ≤ b) (hq : 1 ≤ q)
    (hc : c ≤ (p : ℝ) / (q : ℝ)) (hpow : b ^ p < a ^ q) :
    c < Real.log (a : ℝ) / Real.log (b : ℝ) :=
  hc.trans_lt (div_lt_log_div_log hb hq hpow)

private lemma log_div_log_lt_of_pow_lt {a b p q : ℕ} {c : ℝ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hq : 1 ≤ q) (hc : (p : ℝ) / (q : ℝ) ≤ c) (hpow : a ^ q < b ^ p) :
    Real.log (a : ℝ) / Real.log (b : ℝ) < c :=
  (log_div_log_lt_div ha hb hq hpow).trans_le hc

/-! ### Section 6.1: The Reyssat Triple (1987) -/

/-- Canonical `DiagSuperellipticSol` structure for the Reyssat (1987) triple
`1 * 23 ^ 5 = 109 * 9 ^ 5 + 2`. -/
def reyssatSol : DiagSuperellipticSol where
  n := 5
  x := 9
  y := 23
  A := 109
  B := 1
  k := 2
  two_le_n := by decide
  two_le_x := by decide
  two_le_y := by decide
  one_le_A := by decide
  one_le_B := le_rfl
  one_le_k := by decide
  eq := reyssat_eq
  coprime := reyssat_gcd_eq_one

/-- The Reyssat (1987) parameters `(n, x, y, A, B, k) = (5, 9, 23, 109, 1, 2)` form a non-trivial
diagonal superelliptic solution `1 * 23 ^ 5 = 109 * 9 ^ 5 + 2`. -/
theorem isDiagSuperellipticSol_reyssat : IsDiagSuperellipticSol 5 9 23 109 1 2 :=
  reyssatSol.isDiagSuperellipticSol

/-- Sharpness enclosure `73 / 50 < G_a < 3 / 2` (`1.46 < G_a < 1.5`) for the adapted approximation
gain of the Reyssat triple `(5, 9, 23, 109, 1, 2)`. -/
theorem reyssat_approxGain_bounds :
    (73 : ℝ) / 50 < approxGain 5 9 23 109 1 2 ∧ approxGain 5 9 23 109 1 2 < 3 / 2 := by
  rw [approxGain_def, isDiagSuperellipticSol_reyssat.isPosSuperellipticSol.max_eq_by_pow,
    termProduct_def, reyssat_termProd_eq]
  exact ⟨lt_log_div_log_of_pow_lt (by norm_num) (by norm_num) (by norm_num) reyssat_pow_ga_gt,
    log_div_log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      reyssat_pow_ga_lt⟩

/-- Rational enclosure `111 / 100 < G_p < 28 / 25 < 3` (`1.11 < G_p < 1.12 < 3`) for the adapted
power gain of the Reyssat triple `(5, 9, 23, 109, 1, 2)`. -/
theorem reyssat_powerGain_bounds :
    (111 : ℝ) / 100 < powerGain 9 23 109 1 2 ∧
      powerGain 9 23 109 1 2 < 28 / 25 ∧
      powerGain 9 23 109 1 2 < 3 := by
  have hlo : (111 : ℝ) / 100 < powerGain 9 23 109 1 2 := by
    rw [powerGain_def, termProduct_def, reyssat_radical_eq, reyssat_termProd_eq]
    exact lt_log_div_log_of_pow_lt (by norm_num) (by norm_num) (by norm_num) reyssat_pow_gp_gt
  have hhi : powerGain 9 23 109 1 2 < 28 / 25 := by
    rw [powerGain_def, termProduct_def, reyssat_radical_eq, reyssat_termProd_eq]
    exact log_div_log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      reyssat_pow_gp_lt
  exact ⟨hlo, hhi, by linarith⟩

/-- Rational enclosure `81 / 50 < q < 75 / 46` (`1.62 < q < 1.6305`) for the ABC-like quality of
the Reyssat triple `(5, 9, 23, 109, 1, 2)`. -/
theorem reyssat_quality_bounds :
    (81 : ℝ) / 50 < superellipticQuality 5 9 23 109 1 2 ∧
      superellipticQuality 5 9 23 109 1 2 < 75 / 46 := by
  rw [superellipticQuality_def, isDiagSuperellipticSol_reyssat.isPosSuperellipticSol.max_eq_by_pow,
    termProduct_def, reyssat_radical_eq]
  exact ⟨lt_log_div_log_of_pow_lt (by norm_num) (by norm_num) (by norm_num) reyssat_pow_q_gt,
    log_div_log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      reyssat_pow_q_lt⟩

/-- The ABC quality of Reyssat's exponential triple `2 + 3 ^ 10 * 109 = 23 ^ 5` coincides with
`superellipticQuality 5 9 23 109 1 2`. -/
theorem reyssat_abcTripleQuality_eq :
    abcTripleQuality 2 (3 ^ 10 * 109) (23 ^ 5) = superellipticQuality 5 9 23 109 1 2 := by
  have hSol := isDiagSuperellipticSol_reyssat.isCoprimeSuperellipticSol
  have hp : 2 * (3 ^ 10 * 109) * 23 ^ 5 = 109 * 9 ^ 5 * 2 * 23 ^ 5 := by norm_num
  rw [← hSol.abcTripleQuality_eq_superellipticQuality, abcTripleQuality_def, abcTripleQuality_def]
  simp only [one_mul, hp]

/-- Every global quality threshold `qMax ≤ 81 / 50` fails on all coprime positive integer triples,
witnessed by the Reyssat triple `109 * 9 ^ 5 + 2 = 1 * 23 ^ 5`. -/
theorem not_strongAbcBound_of_le_reyssat {qMax : ℝ} (hq : qMax ≤ 81 / 50) :
    ¬ StrongAbcBound qMax := by
  intro hAbc
  have hlt := hAbc.superellipticQuality_lt isDiagSuperellipticSol_reyssat.isCoprimeSuperellipticSol
  linarith [reyssat_quality_bounds.1]

/-- The unrestricted global quality bound `StrongAbcBound (3 / 2)` (`abcTripleQuality a b c < 3 / 2`
for all coprime positive triples `a + b = c`) fails, refuted by the Reyssat triple. -/
theorem not_strongAbcBound_three_halves : ¬ StrongAbcBound (3 / 2) :=
  not_strongAbcBound_of_le_reyssat (by norm_num)

/-- The unrestricted global explicit ABC bound `ExplicitAbcConjectureWithExponent (3 / 2)`
fails, refuted by the Reyssat triple. -/
theorem not_explicitAbcConjectureWithExponent_three_halves :
    ¬ ExplicitAbcConjectureWithExponent (3 / 2) :=
  fun h ↦ not_strongAbcBound_three_halves
    ((strongAbcBound_iff_explicitAbcConjectureWithExponent (3 / 2)).mpr h)

/-! ### Section 6.2: The de Weger Triple (1985) and Comparison with the Structural Bound -/

/-- Canonical `DiagSuperellipticSol` structure for the de Weger (1985) triple
`23 * 128 ^ 3 = 3087 * 25 ^ 3 + 121`. -/
def deWegerSol : DiagSuperellipticSol where
  n := 3
  x := 25
  y := 128
  A := 3087
  B := 23
  k := 121
  two_le_n := by decide
  two_le_x := by decide
  two_le_y := by decide
  one_le_A := by decide
  one_le_B := by decide
  one_le_k := by decide
  eq := deWeger_eq
  coprime := deWeger_gcd_eq_one

/-- The de Weger (1985) parameters `(n, x, y, A, B, k) = (3, 25, 128, 3087, 23, 121)` form a
non-trivial diagonal superelliptic solution `23 * 128 ^ 3 = 3087 * 25 ^ 3 + 121`. -/
theorem isDiagSuperellipticSol_deWeger : IsDiagSuperellipticSol 3 25 128 3087 23 121 :=
  deWegerSol.isDiagSuperellipticSol

/-- Rational enclosure `11 / 5 < G_p < 95 / 43` (`2.20 < G_p < 2.2094`) for the adapted power gain
of the de Weger triple `(3, 25, 128, 3087, 23, 121)`. -/
theorem deWeger_powerGain_bounds :
    (11 : ℝ) / 5 < powerGain 25 128 3087 23 121 ∧ powerGain 25 128 3087 23 121 < 95 / 43 := by
  rw [powerGain_def, termProduct_def, deWeger_radical_eq, deWeger_termProd_eq]
  exact ⟨lt_log_div_log_of_pow_lt (by norm_num) (by norm_num) (by norm_num) deWeger_pow_gp_gt,
    log_div_log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      deWeger_pow_gp_lt⟩

/-- Rational enclosure `25 / 34 < G_a < 53 / 72` (`0.7352 < G_a < 0.7362`) for the adapted
approximation gain of the de Weger triple `(3, 25, 128, 3087, 23, 121)`. -/
theorem deWeger_approxGain_bounds :
    (25 : ℝ) / 34 < approxGain 3 25 128 3087 23 121 ∧
      approxGain 3 25 128 3087 23 121 < 53 / 72 := by
  rw [approxGain_def, isDiagSuperellipticSol_deWeger.isPosSuperellipticSol.max_eq_by_pow,
    deWeger_lhs_eq, termProduct_def, deWeger_termProd_eq]
  exact ⟨lt_log_div_log_of_pow_lt (by norm_num) (by norm_num) (by norm_num) deWeger_pow_ga_gt,
    log_div_log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      deWeger_pow_ga_lt⟩

/-- Rational enclosure `13 / 8 < q < 83 / 51` (`1.625 < q < 1.6275`) for the ABC-like quality of
the de Weger triple `(3, 25, 128, 3087, 23, 121)`. -/
theorem deWeger_quality_bounds :
    (13 : ℝ) / 8 < superellipticQuality 3 25 128 3087 23 121 ∧
      superellipticQuality 3 25 128 3087 23 121 < 83 / 51 := by
  rw [superellipticQuality_def,
    isDiagSuperellipticSol_deWeger.isPosSuperellipticSol.max_eq_by_pow,
    deWeger_lhs_eq, termProduct_def, deWeger_radical_eq]
  exact ⟨lt_log_div_log_of_pow_lt (by norm_num) (by norm_num) (by norm_num) deWeger_pow_q_gt,
    log_div_log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      deWeger_pow_q_lt⟩

/-- The de Weger triple `(3, 25, 128, 3087, 23, 121)` also satisfies `3 / 2 < q`, since
`3 / 2 < 13 / 8 < q`. -/
theorem deWeger_quality_gt_three_halves :
    (3 : ℝ) / 2 < superellipticQuality 3 25 128 3087 23 121 := by
  linarith [deWeger_quality_bounds.1]

/-- Rational enclosure `45 / 94 < G_{a,min} < 12 / 25` (`0.4787 < G_{a,min} < 0.48`) for the
structural approximation-gain lower bound on the de Weger parameters `(3, 128, 3087, 23)`. -/
theorem deWeger_structuralApproxGainMin_bounds :
    (45 : ℝ) / 94 < structuralApproxGainMin 3 128 3087 23 ∧
      structuralApproxGainMin 3 128 3087 23 < 12 / 25 := by
  rw [structuralApproxGainMin_eq_div_log_by_pow (by decide) (by decide) (by decide),
    deWeger_AB_eq, deWeger_lhs_eq]
  set r : ℝ := Real.log ((71001 : ℕ) : ℝ) / Real.log ((48234496 : ℕ) : ℝ)
  have hr_lo : (5 : ℝ) / 8 < r :=
    lt_log_div_log_of_pow_lt (by norm_num) (by norm_num) (by norm_num) deWeger_pow_gamin_lo
  have hr_hi : r < (19 : ℝ) / 30 :=
    log_div_log_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      deWeger_pow_gamin_hi
  have hden_eq :
      ((3 : ℕ) : ℝ) + 2 + (((3 : ℕ) : ℝ) - 1) * Real.log ((71001 : ℕ) : ℝ) /
        Real.log ((48234496 : ℕ) : ℝ) = 5 + 2 * r := by
    simp only [r, mul_div_assoc]
    norm_num
  rw [hden_eq]
  have hden_pos : (0 : ℝ) < 5 + 2 * r := by linarith
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) hden_pos]
    linarith [show ((3 : ℕ) : ℝ) = 3 by norm_num]
  · rw [div_lt_div_iff₀ hden_pos (by norm_num)]
    linarith [show ((3 : ℕ) : ℝ) = 3 by norm_num]

/-- Rational enclosure `25 / 6 < 2 / G_{a,min} < 188 / 45` (`4.1666 < 2 / G_{a,min} < 4.1778`) for
the `q < 2` theoretical power-gain ceiling on the de Weger parameters, together with the
unconditional verification `G_p < 2 / G_{a,min}`. -/
theorem deWeger_strongAbc_upper_bound_bounds :
    (25 : ℝ) / 6 < (2 : ℝ) / structuralApproxGainMin 3 128 3087 23 ∧
      (2 : ℝ) / structuralApproxGainMin 3 128 3087 23 < 188 / 45 ∧
      powerGain 25 128 3087 23 121 < (2 : ℝ) / structuralApproxGainMin 3 128 3087 23 := by
  obtain ⟨hg_lo, hg_hi⟩ := deWeger_structuralApproxGainMin_bounds
  have hg_pos : 0 < structuralApproxGainMin 3 128 3087 23 := by linarith
  have hceil_lo : (25 : ℝ) / 6 < (2 : ℝ) / structuralApproxGainMin 3 128 3087 23 := by
    rw [div_lt_div_iff₀ (by norm_num) hg_pos]
    linarith
  have hceil_hi : (2 : ℝ) / structuralApproxGainMin 3 128 3087 23 < 188 / 45 := by
    rw [div_lt_div_iff₀ hg_pos (by norm_num)]
    linarith
  have hq_lt_two : superellipticQuality 3 25 128 3087 23 121 < 2 := by
    linarith [deWeger_quality_bounds.2]
  exact ⟨hceil_lo, hceil_hi, powerGain_lt_div_structuralApproxGainMin_of_superellipticQuality_lt
    isDiagSuperellipticSol_deWeger.isPosSuperellipticSol hq_lt_two⟩

/-- Conditional derivation of `G_p < 2 / G_{a,min}` for the de Weger triple directly from
`EffectiveStrongAbcConjecture`. -/
theorem deWeger_powerGain_lt_of_effectiveStrongAbc (hAbc : EffectiveStrongAbcConjecture) :
    powerGain 25 128 3087 23 121 < (2 : ℝ) / structuralApproxGainMin 3 128 3087 23 :=
  powerGain_lt_div_structuralApproxGainMin_of_strongAbcBound
    ((strongAbcBound_iff_explicitAbcConjectureWithExponent 2).mpr hAbc)
    isDiagSuperellipticSol_deWeger.isCoprimeSuperellipticSol

/-- Rational enclosure `25 / 8 < (3 / 2) / G_{a,min} < 47 / 15`
(`3.125 < 1.5 / G_{a,min} < 3.1334`) for the `qMax = 3 / 2` structural ceiling on the de Weger
parameters, together with `G_p < (3 / 2) / G_{a,min}`. -/
theorem deWeger_ultraStrong_threshold_bounds :
    (25 : ℝ) / 8 < (3 / 2 : ℝ) / structuralApproxGainMin 3 128 3087 23 ∧
      (3 / 2 : ℝ) / structuralApproxGainMin 3 128 3087 23 < 47 / 15 ∧
      powerGain 25 128 3087 23 121 < (3 / 2 : ℝ) / structuralApproxGainMin 3 128 3087 23 := by
  obtain ⟨hg_lo, hg_hi⟩ := deWeger_structuralApproxGainMin_bounds
  have hg_pos : 0 < structuralApproxGainMin 3 128 3087 23 := by linarith
  have hceil_lo : (25 : ℝ) / 8 < (3 / 2 : ℝ) / structuralApproxGainMin 3 128 3087 23 := by
    rw [div_lt_div_iff₀ (by norm_num) hg_pos]
    linarith
  have hceil_hi : (3 / 2 : ℝ) / structuralApproxGainMin 3 128 3087 23 < 47 / 15 := by
    rw [div_lt_div_iff₀ hg_pos (by norm_num)]
    linarith
  have hgp_lt : powerGain 25 128 3087 23 121 < (3 / 2 : ℝ) /
      structuralApproxGainMin 3 128 3087 23 := by
    linarith [deWeger_powerGain_bounds.2, hceil_lo]
  exact ⟨hceil_lo, hceil_hi, hgp_lt⟩

/-! ### Section 7.1: The Nitaj Case — Why `x ≥ 2` Is Necessary -/

/-- The printed Nitaj parameters `(59, 1, 2, nitajA, 1, nitajK)` do not satisfy
`IsPosSuperellipticSol` because `1 * 2 ^ 59 ≠ nitajA * 1 ^ 59 + nitajK`. -/
theorem not_isPosSuperellipticSol_nitaj_printed :
    ¬ IsPosSuperellipticSol 59 1 2 nitajA 1 nitajK := by
  rw [isPosSuperellipticSol_iff]
  rintro ⟨_, _, _, _, _, _, heq⟩
  exact nitaj_printed_eq_discrepancy heq

/-- The printed Nitaj parameters `(59, 1, 2, nitajA, 1, nitajK)` do not satisfy
`IsCoprimeSuperellipticSol`. -/
theorem not_isCoprimeSuperellipticSol_nitaj_printed :
    ¬ IsCoprimeSuperellipticSol 59 1 2 nitajA 1 nitajK :=
  fun h ↦ not_isPosSuperellipticSol_nitaj_printed h.isPosSuperellipticSol

/-- Nitaj's (1993) actual `x = 1` representation
`(2 * 5 ^ 23 * 953) * 3 ^ 3 = nitajA * 1 ^ 3 + nitajK` satisfies `IsCoprimeSuperellipticSol`. -/
theorem isCoprimeSuperellipticSol_nitaj_actual :
    IsCoprimeSuperellipticSol 3 1 3 nitajA (2 * 5 ^ 23 * 953) nitajK := by
  rw [isCoprimeSuperellipticSol_iff]
  refine ⟨by decide, by decide, by decide, ?_, by norm_num, ?_, nitaj_actual_eq,
    nitaj_actual_gcd_eq_one⟩
  · rw [nitajA_val]; norm_num
  · rw [nitajK_val]; norm_num

/-- The genuine Nitaj `x = 1` representation `(3, 1, 3, nitajA, 2 * 5 ^ 23 * 953, nitajK)` has
adapted power gain strictly greater than `39 / 10 = 3.9`. -/
theorem nitaj_actual_powerGain_gt :
    (39 : ℝ) / 10 < powerGain 1 3 nitajA (2 * 5 ^ 23 * 953) nitajK := by
  rw [powerGain_def, termProduct_def, nitaj_actual_radical_eq]
  exact lt_log_div_log_of_pow_lt (by norm_num) (by norm_num) (by norm_num) nitaj_actual_pow_gp_gt

/-- The genuine Nitaj `x = 1` representation `(3, 1, 3, nitajA, 2 * 5 ^ 23 * 953, nitajK)` exceeds
the `G_p < 3` power-gain threshold for non-trivial solutions. -/
theorem nitaj_actual_powerGain_gt_three :
    3 < powerGain 1 3 nitajA (2 * 5 ^ 23 * 953) nitajK :=
  lt_trans (by norm_num) nitaj_actual_powerGain_gt

/-- The genuine Nitaj `x = 1` representation `(3, 1, 3, nitajA, 2 * 5 ^ 23 * 953, nitajK)`
satisfies the effective Strong ABC quality bound `q < 2`. -/
theorem nitaj_actual_quality_lt_two :
    superellipticQuality 3 1 3 nitajA (2 * 5 ^ 23 * 953) nitajK < 2 := by
  rw [superellipticQuality_def,
    isCoprimeSuperellipticSol_nitaj_actual.isPosSuperellipticSol.max_eq_by_pow,
    termProduct_def, nitaj_actual_radical_eq]
  exact log_div_log_lt_of_pow_lt (q := 1) (p := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Unconditional verification that the genuine Nitaj `x = 1` representation obeys the structural
Strong ABC power-gain ceiling `G_p < 2 / G_{a,min}`. -/
theorem nitaj_actual_powerGain_lt_strongAbc_limit :
    powerGain 1 3 nitajA (2 * 5 ^ 23 * 953) nitajK <
      (2 : ℝ) / structuralApproxGainMin 3 3 nitajA (2 * 5 ^ 23 * 953) :=
  powerGain_lt_div_structuralApproxGainMin_of_superellipticQuality_lt
    isCoprimeSuperellipticSol_nitaj_actual.isPosSuperellipticSol nitaj_actual_quality_lt_two

/-- Nitaj's (1993) companion `x = 1` representation
`(3 ^ 22 * 5 ^ 4) * 2 ^ 8 = (7 * 29 ^ 2 * 31 ^ 8) * 1 ^ 8 + 19 * 1307` satisfies
`IsCoprimeSuperellipticSol`. -/
theorem isCoprimeSuperellipticSol_nitaj_second :
    IsCoprimeSuperellipticSol 8 1 2 (7 * 29 ^ 2 * 31 ^ 8) (3 ^ 22 * 5 ^ 4) (19 * 1307) := by
  rw [isCoprimeSuperellipticSol_iff]
  exact ⟨by decide, by decide, by decide, by norm_num, by norm_num, by norm_num,
    nitaj_second_eq, nitaj_second_gcd_eq_one⟩

/-- Nitaj's companion `x = 1` representation
`(8, 1, 2, 7 * 29 ^ 2 * 31 ^ 8, 3 ^ 22 * 5 ^ 4, 19 * 1307)` achieves adapted power gain `G_p > 3`.
-/
theorem nitaj_second_powerGain_gt_three :
    3 < powerGain 1 2 (7 * 29 ^ 2 * 31 ^ 8) (3 ^ 22 * 5 ^ 4) (19 * 1307) := by
  rw [powerGain_def, termProduct_def, nitaj_second_radical_eq]
  refine lt_log_div_log_of_pow_lt (q := 1) (p := 3) (by norm_num) (by norm_num) (by norm_num) ?_
  simpa only [pow_one] using nitaj_second_pow_gp_gt_three

/-- Nitaj's companion `x = 1` representation
`(8, 1, 2, 7 * 29 ^ 2 * 31 ^ 8, 3 ^ 22 * 5 ^ 4, 19 * 1307)` satisfies `q < 2`. -/
theorem nitaj_second_quality_lt_two :
    superellipticQuality 8 1 2 (7 * 29 ^ 2 * 31 ^ 8) (3 ^ 22 * 5 ^ 4) (19 * 1307) < 2 := by
  rw [superellipticQuality_def,
    isCoprimeSuperellipticSol_nitaj_second.isPosSuperellipticSol.max_eq_by_pow,
    termProduct_def, nitaj_second_radical_eq]
  exact log_div_log_lt_of_pow_lt (q := 1) (p := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Unconditional verification that Nitaj's companion `x = 1` representation obeys the structural
Strong ABC power-gain ceiling `G_p < 2 / G_{a,min}`. -/
theorem nitaj_second_powerGain_lt_strongAbc_limit :
    powerGain 1 2 (7 * 29 ^ 2 * 31 ^ 8) (3 ^ 22 * 5 ^ 4) (19 * 1307) <
      (2 : ℝ) / structuralApproxGainMin 8 2 (7 * 29 ^ 2 * 31 ^ 8) (3 ^ 22 * 5 ^ 4) :=
  powerGain_lt_div_structuralApproxGainMin_of_superellipticQuality_lt
    isCoprimeSuperellipticSol_nitaj_second.isPosSuperellipticSol nitaj_second_quality_lt_two

/-- When `x = 1` is permitted, there exist genuine coprime positive superelliptic solutions with
ABC-like quality `q < 2` whose adapted power gain strictly exceeds `3`. -/
theorem exists_coprimeSuperellipticSol_x_eq_one_powerGain_gt_three :
    ∃ n y A B k : ℕ, IsCoprimeSuperellipticSol n 1 y A B k ∧
      3 < powerGain 1 y A B k ∧ superellipticQuality n 1 y A B k < 2 :=
  ⟨3, 3, nitajA, 2 * 5 ^ 23 * 953, nitajK, isCoprimeSuperellipticSol_nitaj_actual,
    nitaj_actual_powerGain_gt_three, nitaj_actual_quality_lt_two⟩

/-- Nitaj's diagonal reorganization
`(2 * 3 ^ 3 * 5 ^ 21 * 953) * 5 ^ 2 = (41 ^ 2 * 311 ^ 3) * 7 ^ 2 + nitajK` satisfies
`IsDiagSuperellipticSol` with `x = 7 ≥ 2` and `y = 5 ≥ 2`. -/
theorem isDiagSuperellipticSol_nitaj_diag :
    IsDiagSuperellipticSol 2 7 5 (41 ^ 2 * 311 ^ 3) (2 * 3 ^ 3 * 5 ^ 21 * 953) nitajK := by
  rw [isDiagSuperellipticSol_iff]
  refine ⟨by decide, by decide, by decide, by norm_num, by norm_num, ?_,
    nitaj_diag_eq, nitaj_diag_gcd_eq_one⟩
  rw [nitajK_val]; norm_num

/-- Nitaj's diagonal representation `(2, 7, 5, 41 ^ 2 * 311 ^ 3, 2 * 3 ^ 3 * 5 ^ 21 * 953, nitajK)`
achieves adapted power gain `G_p > 3` despite `x, y ≥ 2` because `A` and `B` are large. -/
theorem nitaj_diag_powerGain_gt_three :
    3 < powerGain 7 5 (41 ^ 2 * 311 ^ 3) (2 * 3 ^ 3 * 5 ^ 21 * 953) nitajK := by
  rw [powerGain_def, termProduct_def, nitaj_diag_radical_eq]
  refine lt_log_div_log_of_pow_lt (q := 1) (p := 3) (by norm_num) (by norm_num) (by norm_num) ?_
  simpa only [pow_one] using nitaj_diag_pow_gp_gt_three

/-- Even with `x, y ≥ 2`, there exist non-trivial coprime diagonal superelliptic solutions with
large coefficients `A, B` whose adapted power gain strictly exceeds `3`. -/
theorem exists_diagSuperellipticSol_powerGain_gt_three :
    ∃ n x y A B k : ℕ, IsDiagSuperellipticSol n x y A B k ∧ 3 < powerGain x y A B k :=
  ⟨2, 7, 5, 41 ^ 2 * 311 ^ 3, 2 * 3 ^ 3 * 5 ^ 21 * 953, nitajK,
    isDiagSuperellipticSol_nitaj_diag, nitaj_diag_powerGain_gt_three⟩

/-! ### Section 9: Concluding Upper Bounds on Approximation Gain -/

/-- Any positive superelliptic solution satisfying the ultra-strong quality bound `q < 3 / 2`
immediately satisfies `G_a < 3 / 2` via `G_a ≤ q`. -/
theorem approxGain_lt_three_halves_of_quality_lt_three_halves {n x y A B k : ℕ}
    (hSol : IsPosSuperellipticSol n x y A B k)
    (hq : superellipticQuality n x y A B k < 3 / 2) :
    approxGain n x y A B k < 3 / 2 :=
  hSol.approxGain_le_superellipticQuality.trans_lt hq

/-- Under `UnitCoeffStrongAbcBound (3 / 2)`, every non-trivial coprime unit-coefficient solution
`y ^ n = x ^ n + k` (`x, y ≥ 2`) satisfies `approxGain n x y 1 1 k < 3 / 2`. -/
theorem approxGain_lt_three_halves_of_unitCoeffStrongAbc {n x y k : ℕ}
    (hAbc : UnitCoeffStrongAbcBound (3 / 2))
    (hSol : IsDiagSuperellipticSol n x y 1 1 k) :
    approxGain n x y 1 1 k < 3 / 2 :=
  approxGain_lt_three_halves_of_quality_lt_three_halves hSol.isPosSuperellipticSol
    ((unitCoeffStrongAbcBound_iff (3 / 2)).mp hAbc n x y k hSol)

/-- Under `EffectiveStrongAbcConjecture`, every coprime superelliptic solution satisfies
`approxGain n x y A B k < 2`. -/
theorem approxGain_lt_two_of_effectiveStrongAbc {n x y A B k : ℕ}
    (hAbc : EffectiveStrongAbcConjecture)
    (hSol : IsCoprimeSuperellipticSol n x y A B k) :
    approxGain n x y A B k < 2 :=
  ((strongAbcBound_iff_explicitAbcConjectureWithExponent 2).mpr hAbc).approxGain_lt hSol

/-- Specialization of `approxGain_lt_two_of_effectiveStrongAbc` to non-trivial diagonal
superelliptic solutions. -/
theorem IsDiagSuperellipticSol.approxGain_lt_two_of_effectiveStrongAbc {n x y A B k : ℕ}
    (hSol : IsDiagSuperellipticSol n x y A B k) (hAbc : EffectiveStrongAbcConjecture) :
    approxGain n x y A B k < 2 :=
  Papers.arxiv_2602_19061.approxGain_lt_two_of_effectiveStrongAbc hAbc
    hSol.isCoprimeSuperellipticSol

/-- Specialization of `approxGain_lt_two_of_effectiveStrongAbc` to `DiagSuperellipticSol`. -/
theorem DiagSuperellipticSol.approxGain_lt_two_of_effectiveStrongAbc
    (s : DiagSuperellipticSol) (hAbc : EffectiveStrongAbcConjecture) :
    approxGain s.n s.x s.y s.A s.B s.k < 2 :=
  s.isDiagSuperellipticSol.approxGain_lt_two_of_effectiveStrongAbc hAbc

end Papers.arxiv_2602_19061

end
