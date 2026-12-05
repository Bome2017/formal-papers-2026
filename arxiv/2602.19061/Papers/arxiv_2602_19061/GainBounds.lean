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

public import Papers.arxiv_2602_19061.QualityLimits

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power Gain Bounds and Unit-Shift Non-Existence

This module formalizes Sections 3 and 4 of Karsten Müller's *Gain Bounds for Diagonal
Superelliptic Equations under the Strong ABC Conjecture* (`arXiv:2602.19061v1`) in Lean with
standard Lean axioms, building directly on `Papers.arxiv_2602_19061.QualityAsymptotics`.

## Main declarations

* `powerGain_lt_div_structuralApproxGainMin_of_superellipticQuality_lt`,
  `powerGain_lt_of_superellipticQuality_lt`,
  `powerGain_lt_div_structuralApproxGainMin_of_strongAbcBound`, `powerGain_lt_of_strongAbcBound`,
  `powerGain_lt_of_explicitAbcConjectureWithExponent`,
  `IsDiagSuperellipticSol.powerGain_lt_of_strongAbcBound`,
  `DiagSuperellipticSol.powerGain_lt_of_strongAbcBound`,
  `powerGain_lt_of_strongAbcBound_unit_coeffs`, `powerGain_lt_of_unitCoeffStrongAbcBound`:
  uniform upper bounds on `G_p` (Theorem 2).
* `powerGain_lt_three_of_quality_lt_three_halves_sq`,
  `powerGain_lt_five_halves_of_quality_lt_three_halves_cube`,
  `powerGain_lt_three_of_unitCoeffStrongAbc_sq`,
  `powerGain_lt_five_halves_of_unitCoeffStrongAbc_cube`: numerical bounds `G_p < 3` (`n = 2`) and
  `G_p < 5 / 2` (`n = 3`) for unit coefficients under `q < 3 / 2` and `UnitCoeffStrongAbcBound`
  (Theorem 3).
* `diagSol_sq_witness`, `diagSol_cube_witness`, `diagSuperellipticSol_sq_witness`,
  `diagSuperellipticSol_cube_witness`: unconditional joint-hypothesis witnesses for `n = 2` and
  `n = 3`.
* `one_le_exponent_of_pow_eq_pow_add_one`,
  `superellipticQuality_eq_abcTripleQuality_of_pow_eq_pow_add_one`,
  `half_mul_lt_superellipticQuality_of_pow_eq_pow_add_one`,
  `half_mul_lt_abcTripleQuality_of_pow_eq_pow_add_one`,
  `exponent_lt_two_mul_of_pow_eq_pow_add_one_of_strongAbcBound`,
  `not_exists_pow_eq_pow_add_one_of_effectiveStrongAbc`,
  `not_exists_pow_eq_pow_add_one_of_strongAbcBound_two`,
  `not_exists_pow_eq_pow_add_one_of_unitCoeffStrongAbc_three_halves`,
  `finite_pow_eq_pow_add_one_three_le_of_abcConjecture`, `pow_eq_pow_add_one_linear_witness`:
  lower bound `q > n / 2` for `y ^ n = x ^ n + 1` (`x, y ≥ 2`), ABC exclusions, and finiteness
  (Theorem 4).

## Source correspondence

* `Power_bound_superelliptic.tex`, lines 98–116 (§3, Theorems 2–3).
* `Power_bound_superelliptic.tex`, lines 117–136 (§4, Theorem 4 and corollaries).
-/

public section

open UniqueFactorizationMonoid

namespace Papers.arxiv_2602_19061

/-! ### Section 3: Power Gain Bounds -/

section PowerGainBounds
variable {n x y A B k : ℕ} {qMax : ℝ}

/-- Pointwise quotient bound `G_p < qMax / G_{a,min}` whenever `q < qMax`. -/
theorem powerGain_lt_div_structuralApproxGainMin_of_superellipticQuality_lt
    (hSol : IsPosSuperellipticSol n x y A B k) (hq : superellipticQuality n x y A B k < qMax) :
    powerGain x y A B k < qMax / structuralApproxGainMin n y A B := by
  have hGmin_pos := structuralApproxGainMin_pos hSol.one_le_n hSol.two_le_y hSol.one_le_A
    hSol.one_le_B
  have hGp_pos := powerGain_pos hSol.one_le_x hSol.two_le_y hSol.one_le_A hSol.one_le_B
    hSol.one_le_k
  rw [lt_div_iff₀ hGmin_pos]
  calc powerGain x y A B k * structuralApproxGainMin n y A B
      < powerGain x y A B k * approxGain n x y A B k :=
        mul_lt_mul_of_pos_left hSol.structuralApproxGainMin_lt_approxGain hGp_pos
    _ = superellipticQuality n x y A B k := by
        rw [mul_comm, superellipticQuality_eq_approxGain_mul_powerGain n hSol.one_le_x
          hSol.two_le_y hSol.one_le_A hSol.one_le_B hSol.one_le_k]
    _ < qMax := hq

/-- Pointwise expanded upper bound on `G_p` (Theorem 2) whenever `superellipticQuality < qMax`. -/
theorem powerGain_lt_of_superellipticQuality_lt (hSol : IsPosSuperellipticSol n x y A B k)
    (hq : superellipticQuality n x y A B k < qMax) :
    powerGain x y A B k < qMax * (((n : ℝ) + 2) / (n : ℝ) +
      ((n : ℝ) - 1) * Real.log ((A * B : ℕ) : ℝ) /
        ((n : ℝ) * ((n : ℝ) * Real.log (y : ℝ) + Real.log (B : ℝ)))) := by
  have hlt := powerGain_lt_div_structuralApproxGainMin_of_superellipticQuality_lt hSol hq
  rwa [structuralApproxGainMin_def, one_div, div_inv_eq_mul] at hlt

/-- Under `StrongAbcBound qMax`, every coprime solution satisfies `G_p < qMax / G_{a,min}`. -/
theorem powerGain_lt_div_structuralApproxGainMin_of_strongAbcBound (hAbc : StrongAbcBound qMax)
    (hSol : IsCoprimeSuperellipticSol n x y A B k) :
    powerGain x y A B k < qMax / structuralApproxGainMin n y A B :=
  powerGain_lt_div_structuralApproxGainMin_of_superellipticQuality_lt hSol.isPosSuperellipticSol
    (hAbc.superellipticQuality_lt hSol)

/-- Power gain bound under `StrongAbcBound qMax` (Theorem 2): every coprime superelliptic solution
satisfies `G_p < qMax * ((n + 2) / n + ((n - 1) * ln(A * B)) / (n * (n * ln y + ln B)))`. -/
theorem powerGain_lt_of_strongAbcBound (hAbc : StrongAbcBound qMax)
    (hSol : IsCoprimeSuperellipticSol n x y A B k) :
    powerGain x y A B k < qMax * (((n : ℝ) + 2) / (n : ℝ) +
      ((n : ℝ) - 1) * Real.log ((A * B : ℕ) : ℝ) /
        ((n : ℝ) * ((n : ℝ) * Real.log (y : ℝ) + Real.log (B : ℝ)))) :=
  powerGain_lt_of_superellipticQuality_lt hSol.isPosSuperellipticSol
    (hAbc.superellipticQuality_lt hSol)

/-- Power gain bound under `ExplicitAbcConjectureWithExponent qMax`. -/
theorem powerGain_lt_of_explicitAbcConjectureWithExponent
    (hAbc : ExplicitAbcConjectureWithExponent qMax)
    (hSol : IsCoprimeSuperellipticSol n x y A B k) :
    powerGain x y A B k < qMax * (((n : ℝ) + 2) / (n : ℝ) +
      ((n : ℝ) - 1) * Real.log ((A * B : ℕ) : ℝ) /
        ((n : ℝ) * ((n : ℝ) * Real.log (y : ℝ) + Real.log (B : ℝ)))) :=
  powerGain_lt_of_strongAbcBound
    ((strongAbcBound_iff_explicitAbcConjectureWithExponent qMax).mpr hAbc) hSol

/-- Specialization of `powerGain_lt_of_strongAbcBound` to `IsDiagSuperellipticSol`. -/
theorem IsDiagSuperellipticSol.powerGain_lt_of_strongAbcBound
    (hSol : IsDiagSuperellipticSol n x y A B k) (hAbc : StrongAbcBound qMax) :
    powerGain x y A B k < qMax * (((n : ℝ) + 2) / (n : ℝ) +
      ((n : ℝ) - 1) * Real.log ((A * B : ℕ) : ℝ) /
        ((n : ℝ) * ((n : ℝ) * Real.log (y : ℝ) + Real.log (B : ℝ)))) :=
  Papers.arxiv_2602_19061.powerGain_lt_of_strongAbcBound hAbc hSol.isCoprimeSuperellipticSol

/-- Specialization of `powerGain_lt_of_strongAbcBound` to `DiagSuperellipticSol`. -/
theorem DiagSuperellipticSol.powerGain_lt_of_strongAbcBound
    (s : DiagSuperellipticSol) (hAbc : StrongAbcBound qMax) :
    powerGain s.x s.y s.A s.B s.k < qMax * (((s.n : ℝ) + 2) / (s.n : ℝ) +
      ((s.n : ℝ) - 1) * Real.log ((s.A * s.B : ℕ) : ℝ) /
        ((s.n : ℝ) * ((s.n : ℝ) * Real.log (s.y : ℝ) + Real.log (s.B : ℝ)))) :=
  s.isDiagSuperellipticSol.powerGain_lt_of_strongAbcBound hAbc

/-- For `A = 1` and `B = 1`, `StrongAbcBound qMax` implies `G_p < qMax * ((n + 2) / n)`. -/
theorem powerGain_lt_of_strongAbcBound_unit_coeffs (hAbc : StrongAbcBound qMax)
    (hSol : IsCoprimeSuperellipticSol n x y 1 1 k) :
    powerGain x y 1 1 k < qMax * (((n : ℝ) + 2) / (n : ℝ)) := by
  simpa using powerGain_lt_of_strongAbcBound hAbc hSol

/-- Under `UnitCoeffStrongAbcBound qMax`, every non-trivial diagonal solution with `A = B = 1`
satisfies `G_p < qMax * ((n + 2) / n)`. -/
theorem powerGain_lt_of_unitCoeffStrongAbcBound (hAbc : UnitCoeffStrongAbcBound qMax)
    (hSol : IsDiagSuperellipticSol n x y 1 1 k) :
    powerGain x y 1 1 k < qMax * (((n : ℝ) + 2) / (n : ℝ)) := by
  have hq : superellipticQuality n x y 1 1 k < qMax :=
    (unitCoeffStrongAbcBound_iff qMax).mp hAbc n x y k hSol
  simpa using powerGain_lt_of_superellipticQuality_lt hSol.isPosSuperellipticSol hq

/-- Pointwise numerical implication (Theorem 3, `n = 2`): any positive solution to
`y ^ 2 = x ^ 2 + k` (`y ≥ 2`) with `q < 3 / 2` satisfies `G_p < 3`. -/
theorem powerGain_lt_three_of_quality_lt_three_halves_sq
    (hSol : IsPosSuperellipticSol 2 x y 1 1 k) (hq : superellipticQuality 2 x y 1 1 k < 3 / 2) :
    powerGain x y 1 1 k < 3 := by
  have h := powerGain_lt_of_superellipticQuality_lt hSol hq
  norm_num at h; exact h

/-- Pointwise numerical implication (Theorem 3, `n = 3`): any positive solution to
`y ^ 3 = x ^ 3 + k` (`y ≥ 2`) with `q < 3 / 2` satisfies `G_p < 5 / 2`. -/
theorem powerGain_lt_five_halves_of_quality_lt_three_halves_cube
    (hSol : IsPosSuperellipticSol 3 x y 1 1 k) (hq : superellipticQuality 3 x y 1 1 k < 3 / 2) :
    powerGain x y 1 1 k < 5 / 2 := by
  have h := powerGain_lt_of_superellipticQuality_lt hSol hq
  norm_num at h; exact h

/-- Under `UnitCoeffStrongAbcBound (3 / 2)`, every non-trivial coprime solution to
`y ^ 2 = x ^ 2 + k` (`x, y ≥ 2`) satisfies `G_p < 3`. -/
theorem powerGain_lt_three_of_unitCoeffStrongAbc_sq (hAbc : UnitCoeffStrongAbcBound (3 / 2))
    (hSol : IsDiagSuperellipticSol 2 x y 1 1 k) : powerGain x y 1 1 k < 3 :=
  powerGain_lt_three_of_quality_lt_three_halves_sq hSol.isPosSuperellipticSol
    ((unitCoeffStrongAbcBound_iff (3 / 2)).mp hAbc 2 x y k hSol)

/-- Under `UnitCoeffStrongAbcBound (3 / 2)`, every non-trivial coprime solution to
`y ^ 3 = x ^ 3 + k` (`x, y ≥ 2`) satisfies `G_p < 5 / 2`. -/
theorem powerGain_lt_five_halves_of_unitCoeffStrongAbc_cube (hAbc : UnitCoeffStrongAbcBound (3 / 2))
    (hSol : IsDiagSuperellipticSol 3 x y 1 1 k) : powerGain x y 1 1 k < 5 / 2 :=
  powerGain_lt_five_halves_of_quality_lt_three_halves_cube hSol.isPosSuperellipticSol
    ((unitCoeffStrongAbcBound_iff (3 / 2)).mp hAbc 3 x y k hSol)

end PowerGainBounds

private lemma nat_radical_prime {p : ℕ} (hp : Nat.Prime p) : radical p = p := by
  simpa using radical_of_prime hp.prime

private lemma nat_radical_prime_pow {p m : ℕ} (hp : Nat.Prime p) (hm : m ≠ 0) :
    radical (p ^ m) = p := by
  simpa using radical_pow_of_prime hp.prime hm

private lemma nat_isRelPrime_of_coprime {a b : ℕ} (h : Nat.Coprime a b) : IsRelPrime a b :=
  fun _ ha hb ↦ Nat.isUnit_iff.mpr (Nat.eq_one_of_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd ha hb))

/-- Unconditional witness at `n = 2`: `(3, 5, 1, 1, 16)` (`5 ^ 2 = 3 ^ 2 + 16`) satisfies
`IsDiagSuperellipticSol`, `q < 3 / 2`, and `G_p < 3`. -/
theorem diagSol_sq_witness : IsDiagSuperellipticSol 2 3 5 1 1 16 ∧
    superellipticQuality 2 3 5 1 1 16 < 3 / 2 ∧ powerGain 3 5 1 1 16 < 3 := by
  have hSol : IsDiagSuperellipticSol 2 3 5 1 1 16 := by rw [isDiagSuperellipticSol_iff]; decide
  have hrad : radical (termProduct 3 5 1 1 16) = 30 := by
    rw [show termProduct 3 5 1 1 16 = 2 ^ 4 * (3 * 5) by rw [termProduct_def]; decide,
      radical_mul (nat_isRelPrime_of_coprime (by decide)),
      radical_mul (nat_isRelPrime_of_coprime (by decide)),
      nat_radical_prime_pow (by decide) (by decide), nat_radical_prime (by decide),
      nat_radical_prime (by decide)]
    norm_num
  have hq : superellipticQuality 2 3 5 1 1 16 < 3 / 2 := by
    have hlog30 : 0 < Real.log (30 : ℝ) := Real.log_pos (by norm_num)
    have hlog_lt := Real.log_lt_log (x := 25) (y := 30) (by norm_num) (by norm_num)
    rw [superellipticQuality_def, hSol.isPosSuperellipticSol.max_eq_by_pow, hrad]
    norm_num; rw [div_lt_iff₀ hlog30]; linarith
  exact ⟨hSol, hq, powerGain_lt_three_of_quality_lt_three_halves_sq hSol.isPosSuperellipticSol hq⟩

/-- Unconditional witness at `n = 3`: `(2, 3, 1, 1, 19)` (`3 ^ 3 = 2 ^ 3 + 19`) satisfies
`IsDiagSuperellipticSol`, `q < 3 / 2`, and `G_p < 5 / 2`. -/
theorem diagSol_cube_witness : IsDiagSuperellipticSol 3 2 3 1 1 19 ∧
    superellipticQuality 3 2 3 1 1 19 < 3 / 2 ∧ powerGain 2 3 1 1 19 < 5 / 2 := by
  have hSol : IsDiagSuperellipticSol 3 2 3 1 1 19 := by rw [isDiagSuperellipticSol_iff]; decide
  have hrad : radical (termProduct 2 3 1 1 19) = 114 := by
    rw [show termProduct 2 3 1 1 19 = 2 * (3 * 19) by rw [termProduct_def],
      radical_mul (nat_isRelPrime_of_coprime (by decide)),
      radical_mul (nat_isRelPrime_of_coprime (by decide)), nat_radical_prime (by decide),
      nat_radical_prime (by decide), nat_radical_prime (by decide)]
    norm_num
  have hq : superellipticQuality 3 2 3 1 1 19 < 3 / 2 := by
    have hlog114 : 0 < Real.log (114 : ℝ) := Real.log_pos (by norm_num)
    have hlog_lt := Real.log_lt_log (x := 27) (y := 114) (by norm_num) (by norm_num)
    rw [superellipticQuality_def, hSol.isPosSuperellipticSol.max_eq_by_pow, hrad]
    norm_num; rw [div_lt_iff₀ hlog114]; linarith
  exact ⟨hSol, hq,
    powerGain_lt_five_halves_of_quality_lt_three_halves_cube hSol.isPosSuperellipticSol hq⟩

/-- Canonical `DiagSuperellipticSol` witness at `n = 2`: `5 ^ 2 = 3 ^ 2 + 16`. -/
def diagSuperellipticSol_sq_witness : DiagSuperellipticSol where
  n := 2
  x := 3
  y := 5
  A := 1
  B := 1
  k := 16
  two_le_n := le_rfl
  two_le_x := by decide
  two_le_y := by decide
  one_le_A := le_rfl
  one_le_B := le_rfl
  one_le_k := by decide
  eq := by decide
  coprime := by decide

/-- Canonical `DiagSuperellipticSol` witness at `n = 3`: `3 ^ 3 = 2 ^ 3 + 19`. -/
def diagSuperellipticSol_cube_witness : DiagSuperellipticSol where
  n := 3
  x := 2
  y := 3
  A := 1
  B := 1
  k := 19
  two_le_n := by decide
  two_le_x := le_rfl
  two_le_y := by decide
  one_le_A := le_rfl
  one_le_B := le_rfl
  one_le_k := by decide
  eq := by decide
  coprime := by decide

/-! ### Section 4: Non-Existence for `k = 1` via Quality and ABC Bounds -/

section UnitShift
variable {n x y : ℕ}

/-- Any integer solution `y ^ n = x ^ n + 1` with `2 ≤ x` automatically satisfies `1 ≤ n`. -/
theorem one_le_exponent_of_pow_eq_pow_add_one (hx : 2 ≤ x) (heq : y ^ n = x ^ n + 1) : 1 ≤ n := by
  have hx_pos : 0 < x := by omega
  cases n with
  | zero => simp at heq
  | succ m => exact Nat.succ_le_succ (Nat.zero_le m)

/-- For `x, y ≥ 2` with `y ^ n = x ^ n + 1`, `superellipticQuality n x y 1 1 1` equals
`abcTripleQuality (x ^ n) 1 (y ^ n)`. -/
theorem superellipticQuality_eq_abcTripleQuality_of_pow_eq_pow_add_one (hx : 2 ≤ x) (hy : 2 ≤ y)
    (heq : y ^ n = x ^ n + 1) :
    superellipticQuality n x y 1 1 1 = abcTripleQuality (x ^ n) 1 (y ^ n) := by
  have hn := one_le_exponent_of_pow_eq_pow_add_one hx heq
  have hPos : IsPosSuperellipticSol n x y 1 1 1 :=
    (isPosSuperellipticSol_iff ..).mpr ⟨hn, by omega, hy, le_rfl, le_rfl, le_rfl,
      by simpa using heq⟩
  simpa using hPos.abcTripleQuality_eq_superellipticQuality.symm

/-- Lower bound `(n : ℝ) / 2 < superellipticQuality n x y 1 1 1` (Theorem 4) whenever
`y ^ n = x ^ n + 1` with `x, y ≥ 2`. -/
theorem half_mul_lt_superellipticQuality_of_pow_eq_pow_add_one (hx : 2 ≤ x) (hy : 2 ≤ y)
    (heq : y ^ n = x ^ n + 1) : (n : ℝ) / 2 < superellipticQuality n x y 1 1 1 := by
  have hn := one_le_exponent_of_pow_eq_pow_add_one hx heq
  have hPos : IsPosSuperellipticSol n x y 1 1 1 :=
    (isPosSuperellipticSol_iff ..).mpr ⟨hn, by omega, hy, le_rfl, le_rfl, le_rfl,
      by simpa using heq⟩
  have hx_lt_y : x < y := by by_contra hxy; have := Nat.pow_le_pow_left (not_lt.mp hxy) n; omega
  have hrad2 : 2 ≤ radical (x * y) := Nat.two_le_radical_iff.mpr (by nlinarith)
  have hlogR_pos : 0 < Real.log ((radical (x * y) : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < radical (x * y)))
  have hrad_lt : radical (x * y) < y ^ 2 :=
    (Nat.radical_le_self_iff.mpr (by positivity)).trans_lt (by nlinarith)
  have hlogR_lt : Real.log ((radical (x * y) : ℕ) : ℝ) < 2 * Real.log (y : ℝ) := by
    simpa [Nat.cast_pow, Real.log_pow] using Real.log_lt_log
      (by exact_mod_cast Nat.radical_pos (x * y))
      (by exact_mod_cast hrad_lt : ((radical (x * y) : ℕ) : ℝ) < ((y ^ 2 : ℕ) : ℝ))
  have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [superellipticQuality_def, hPos.max_eq_by_pow, one_mul, show termProduct x y 1 1 1 = x * y by
    simp [termProduct_def], Nat.cast_pow, Real.log_pow, div_lt_div_iff₀ (by norm_num) hlogR_pos]
  nlinarith

/-- Lower bound `(n : ℝ) / 2 < abcTripleQuality (x ^ n) 1 (y ^ n)` when `y ^ n = x ^ n + 1`
(`x, y ≥ 2`). -/
theorem half_mul_lt_abcTripleQuality_of_pow_eq_pow_add_one (hx : 2 ≤ x) (hy : 2 ≤ y)
    (heq : y ^ n = x ^ n + 1) : (n : ℝ) / 2 < abcTripleQuality (x ^ n) 1 (y ^ n) := by
  rw [← superellipticQuality_eq_abcTripleQuality_of_pow_eq_pow_add_one hx hy heq]
  exact half_mul_lt_superellipticQuality_of_pow_eq_pow_add_one hx hy heq

/-- Under `StrongAbcBound qMax`, `y ^ n = x ^ n + 1` (`x, y ≥ 2`) forces `n < 2 * qMax`. -/
theorem exponent_lt_two_mul_of_pow_eq_pow_add_one_of_strongAbcBound {qMax : ℝ}
    (hAbc : StrongAbcBound qMax) (hx : 2 ≤ x) (hy : 2 ≤ y) (heq : y ^ n = x ^ n + 1) :
    (n : ℝ) < 2 * qMax := by
  have hlow := half_mul_lt_abcTripleQuality_of_pow_eq_pow_add_one hx hy heq
  have hhigh := (strongAbcBound_iff qMax).mp hAbc (x ^ n) 1 (y ^ n) (pow_pos (by omega) n)
    zero_lt_one (Nat.coprime_one_right _) heq.symm
  linarith

/-- Under `EffectiveStrongAbcConjecture`, `y ^ n = x ^ n + 1` has no `x, y ≥ 2` solutions for
`n ≥ 4` (Theorem 4 corollary). -/
theorem not_exists_pow_eq_pow_add_one_of_effectiveStrongAbc (hAbc : EffectiveStrongAbcConjecture)
    (hn : 4 ≤ n) : ¬ ∃ x y : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ y ^ n = x ^ n + 1 := by
  rintro ⟨x, y, hx, hy, heq⟩
  have hlt := exponent_lt_two_mul_of_pow_eq_pow_add_one_of_strongAbcBound
    ((strongAbcBound_iff_explicitAbcConjectureWithExponent 2).mpr hAbc) hx hy heq
  linarith [show (4 : ℝ) ≤ n by exact_mod_cast hn]

/-- Under `StrongAbcBound 2`, `y ^ n = x ^ n + 1` has no `x, y ≥ 2` solutions for `n ≥ 4`. -/
theorem not_exists_pow_eq_pow_add_one_of_strongAbcBound_two (hAbc : StrongAbcBound 2)
    (hn : 4 ≤ n) : ¬ ∃ x y : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ y ^ n = x ^ n + 1 :=
  not_exists_pow_eq_pow_add_one_of_effectiveStrongAbc
    ((strongAbcBound_iff_explicitAbcConjectureWithExponent 2).mp hAbc) hn

/-- Under `UnitCoeffStrongAbcBound (3 / 2)`, `y ^ n = x ^ n + 1` has no `x, y ≥ 2` solutions for
`n ≥ 3`. -/
theorem not_exists_pow_eq_pow_add_one_of_unitCoeffStrongAbc_three_halves
    (hAbc : UnitCoeffStrongAbcBound (3 / 2)) (hn : 3 ≤ n) :
    ¬ ∃ x y : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ y ^ n = x ^ n + 1 := by
  rintro ⟨x, y, hx, hy, heq⟩
  have hSol : IsDiagSuperellipticSol n x y 1 1 1 :=
    (isDiagSuperellipticSol_iff ..).mpr ⟨by omega, hx, hy, le_rfl, le_rfl, le_rfl,
      by simpa using heq, Nat.gcd_one_right _⟩
  have hlow := half_mul_lt_superellipticQuality_of_pow_eq_pow_add_one hx hy heq
  have hhigh := (unitCoeffStrongAbcBound_iff (3 / 2)).mp hAbc n x y 1 hSol
  linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn]

end UnitShift

/-- Under the qualitative ABC conjecture (`TauCeti.AbcConjecture`), only finitely many triples
`(n, x, y)` with `n ≥ 3` and `x, y ≥ 2` satisfy `y ^ n = x ^ n + 1`. -/
theorem finite_pow_eq_pow_add_one_three_le_of_abcConjecture (hAbc : TauCeti.AbcConjecture) :
    {(n, x, y) : ℕ × ℕ × ℕ | 3 ≤ n ∧ 2 ≤ x ∧ 2 ≤ y ∧ y ^ n = x ^ n + 1}.Finite := by
  let ψ : DiagSuperellipticSol → ℕ × ℕ × ℕ := fun s ↦ (s.n, s.x, s.y)
  have hfin := (finite_diagSuperellipticSol_quality_ge_of_abcConjecture hAbc (q₀ := 3 / 2)
    (by norm_num)).image ψ
  refine hfin.subset ?_
  rintro ⟨n, x, y⟩ ⟨hn, hx, hy, heq⟩
  refine ⟨({
      n := n
      x := x
      y := y
      A := 1
      B := 1
      k := 1
      two_le_n := by omega
      two_le_x := hx
      two_le_y := hy
      one_le_A := le_rfl
      one_le_B := le_rfl
      one_le_k := le_rfl
      eq := by simpa using heq
      coprime := Nat.gcd_one_right _ } : DiagSuperellipticSol), ?_, rfl⟩
  have hq := half_mul_lt_superellipticQuality_of_pow_eq_pow_add_one hx hy heq
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hn) (by norm_num)).trans hq.le

/-- Unconditional witness at `n = 1`: `(x, y) = (2, 3)` satisfies `3 ^ 1 = 2 ^ 1 + 1` and
`1 / 2 < superellipticQuality 1 2 3 1 1 1`. -/
theorem pow_eq_pow_add_one_linear_witness :
    (3 : ℕ) ^ 1 = 2 ^ 1 + 1 ∧ (1 : ℝ) / 2 < superellipticQuality 1 2 3 1 1 1 := by
  refine ⟨rfl, ?_⟩
  have h := half_mul_lt_superellipticQuality_of_pow_eq_pow_add_one (n := 1) (x := 2) (y := 3)
    (by decide) (by decide) rfl
  norm_num at h; exact h

end Papers.arxiv_2602_19061

end
