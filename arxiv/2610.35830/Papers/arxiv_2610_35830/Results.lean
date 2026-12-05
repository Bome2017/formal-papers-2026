module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Zubrilina,
   "Improved lattice-packing bounds in small dimensions", arXiv:2610.35830 (v1),
   https://arxiv.org/abs/2610.35830. Original paper copyright (c) 2026 Nina Zubrilina,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2610_35830.Certificates
public import Papers.arxiv_2610_35830.ClassBound

/-!
# End-to-End Rational Certificate Verification Bounds and Dimension Instantiations

Combines the modulo-`2` coset linear-programming density theorem (`ClassBound`), exact rational
Laguerre certificate verification (`Certificates`), and parity Gamma / Machin `π` arithmetic
(`MachinPi`) for Nina Zubrilina, *Improved lattice-packing bounds in small dimensions*
(`arXiv:2610.35830v1`, Sections 3–4):

1. **End-to-end certificate packing-density theorems (`LaguerreCertificate.IsValid`)**:
   - `LaguerreCertificate.IsValid.pointDensity_le`: any valid certificate
     `C : LaguerreCertificate n` bounds the point density of every full discrete
     unit-minimum-norm lattice `Λ ⊂ EuclideanSpace ℝ (Fin n)` by
     `(τ₀ / (2π)) ^ (n / 2) * ρ₊`.
   - `LaguerreCertificate.IsValid.optimalLatticePackingDensity_le`: establishes the
     main rational certificate bound
     $\Delta_n^{\mathrm{lat}} \le \tau_0^{n / 2} \rho_+ / (8^{n / 2} \Gamma(n / 2 + 1))$.
   - `LaguerreCertificate.IsValid.optimalLatticePackingDensity_le_even`,
     `LaguerreCertificate.IsValid.optimalLatticePackingDensity_le_even_of_le`: exact rational
     comparison test in even dimensions `n = 2 * m`.
   - `LaguerreCertificate.IsValid.optimalLatticePackingDensity_le_odd`,
     `LaguerreCertificate.IsValid.optimalLatticePackingDensity_le_odd_of_sq_le`,
     `LaguerreCertificate.IsValid.optimalLatticePackingDensity_le_odd_of_sq_lt`,
     `LaguerreCertificate.IsValid.optimalLatticePackingDensity_le_odd_of_machinPi_sq_le`:
     exact rational squaring test in odd dimensions `n = 2 * m + 1` using Machin's `π` lower
     bounds `machinPiLower k`.
2. **Concrete dimension instantiations and Section 4 numerical comparison**:
   - `optimalLatticePackingDensity_le_of_linearLaguerreCertificate`,
     `optimalLatticePackingDensity_two_le_linearLaguerreCertificate`,
     `optimalLatticePackingDensity_three_le_linearLaguerreCertificate`: non-vacuous end-to-end
     instantiations of the certificate verifier in all dimensions `n ≥ 2` and explicitly in
     dimensions `n = 2` (even) and `n = 3` (odd).
   - `pi_pow_five_div_120_mul_two_rpow_lt`: rigorous verification of the Section 4 Mordell-type
     comparison threshold $\pi^5 / (120 \cdot 2^{35 / 8}) < 0.122903$ in dimension `10`.

## Main declarations

- **Certificate density bounds (`LaguerreCertificate.IsValid`)**:
  `LaguerreCertificate.IsValid.pointDensity_le`,
  `LaguerreCertificate.IsValid.optimalLatticePackingDensity_le`,
  `LaguerreCertificate.IsValid.optimalLatticePackingDensity_le_even`,
  `LaguerreCertificate.IsValid.optimalLatticePackingDensity_le_even_of_le`,
  `LaguerreCertificate.IsValid.optimalLatticePackingDensity_le_odd`,
  `LaguerreCertificate.IsValid.optimalLatticePackingDensity_le_odd_of_sq_le`,
  `LaguerreCertificate.IsValid.optimalLatticePackingDensity_le_odd_of_sq_lt`,
  `LaguerreCertificate.IsValid.optimalLatticePackingDensity_le_odd_of_machinPi_sq_le`.
- **Concrete certificate instantiations and numerical comparison (`Papers.arxiv_2610_35830`)**:
  `optimalLatticePackingDensity_le_of_linearLaguerreCertificate`,
  `optimalLatticePackingDensity_two_le_linearLaguerreCertificate`,
  `optimalLatticePackingDensity_three_le_linearLaguerreCertificate`,
  `pi_pow_five_div_120_mul_two_rpow_lt`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.35830v1`, Sections 3–4):
- Section 3:
  - Point-density bound $\rho(\Lambda) \le (\tau_0 / (2\pi))^{n / 2} \rho_+$:
    `LaguerreCertificate.IsValid.pointDensity_le`.
  - Packing-density bound
    $\Delta_n^{\mathrm{lat}} \le \tau_0^{n / 2} \rho_+ / (8^{n / 2} \Gamma(n / 2 + 1))$:
    `LaguerreCertificate.IsValid.optimalLatticePackingDensity_le`.
  - Even-dimension rational test (`n = 2m`):
    `LaguerreCertificate.IsValid.optimalLatticePackingDensity_le_even`,
    `LaguerreCertificate.IsValid.optimalLatticePackingDensity_le_even_of_le`.
  - Odd-dimension rational squaring test (`n = 2m + 1`) with Machin's `π` lower bound:
    `LaguerreCertificate.IsValid.optimalLatticePackingDensity_le_odd`,
    `LaguerreCertificate.IsValid.optimalLatticePackingDensity_le_odd_of_sq_le`,
    `LaguerreCertificate.IsValid.optimalLatticePackingDensity_le_odd_of_sq_lt`,
    `LaguerreCertificate.IsValid.optimalLatticePackingDensity_le_odd_of_machinPi_sq_le`.
  - Concrete certificate instantiations:
    `optimalLatticePackingDensity_le_of_linearLaguerreCertificate`,
    `optimalLatticePackingDensity_two_le_linearLaguerreCertificate`,
    `optimalLatticePackingDensity_three_le_linearLaguerreCertificate`.
- Section 4:
  - Dimension-`10` Mordell comparison bound $\pi^5 / (120 \cdot 2^{35 / 8}) < 0.122903$:
    `pi_pow_five_div_120_mul_two_rpow_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_35830

open EuclideanGeometry MeasureTheory Module ZLattice
open scoped FourierTransform Nat Polynomial Real SchwartzMap

/-! ### 1. End-to-End Certificate Verification Bounds -/

namespace LaguerreCertificate.IsValid

variable {n : ℕ} {C : LaguerreCertificate n}

/-- **Point-density bound from a valid Laguerre certificate**: for any valid certificate
`hC : C.IsValid` and any full discrete unit-minimum-norm lattice
`Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))`,
`pointDensity Λ ≤ (τ₀ / (2π)) ^ (n / 2) * ρ₊`. -/
theorem pointDensity_le (hC : C.IsValid)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hΛ : ZLattice.IsUnitMinNorm Λ) :
    pointDensity Λ ≤ ((C.τ₀ : ℝ) / (2 * Real.pi)) ^ ((n : ℝ) / 2) * (C.ρPlus : ℝ) := by
  have hbound := pointDensity_le_of_stepWeight Λ hΛ hC.isAdmissible_toStepWeight
    (fun y ↦ (hC.fourier_rescaledSchwartz_re_pos y).le)
    (hC.fourier_rescaledSchwartz_re_pos 0)
    (fun _ hx1 hx2 ↦ hC.rescaledSchwartz_le_toStepWeight hx1 hx2)
    (fun _ hx ↦ hC.rescaledSchwartz_nonpos_of_ge hx)
  rwa [hC.rescaledSchwartz_bound_eq_rpow_mul_ρPlus] at hbound

/-- **Optimal lattice packing density bound from a valid Laguerre certificate**: any valid
certificate `hC : C.IsValid` establishes
$\Delta_n^{\mathrm{lat}} \le \tau_0^{n / 2} \rho_+ / (8^{n / 2} \Gamma(n / 2 + 1))$. -/
theorem optimalLatticePackingDensity_le (hC : C.IsValid) :
    optimalLatticePackingDensity n ≤
      (C.τ₀ : ℝ) ^ ((n : ℝ) / 2) * (C.ρPlus : ℝ) /
        ((8 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1)) := by
  have hbound := optimalLatticePackingDensity_le_of_stepWeight hC.isAdmissible_toStepWeight
    (fun y ↦ (hC.fourier_rescaledSchwartz_re_pos y).le)
    (hC.fourier_rescaledSchwartz_re_pos 0)
    (fun _ hx1 hx2 ↦ hC.rescaledSchwartz_le_toStepWeight hx1 hx2)
    (fun _ hx ↦ hC.rescaledSchwartz_nonpos_of_ge hx)
  rwa [hC.rescaledSchwartz_bound_eq_rpow_mul_ρPlus,
    hC.unitBallVolume_div_two_pow_mul_rpow_ρPlus] at hbound

/-- **Even-dimension (`n = 2 * m`) rational certificate bound**: any valid certificate
`hC : C.IsValid` in even dimension `n = 2 * m` proves
`optimalLatticePackingDensity n ≤ ((C.τ₀ ^ m * C.ρPlus / (8 ^ m * m!) : ℚ) : ℝ)`. -/
theorem optimalLatticePackingDensity_le_even (hC : C.IsValid) {m : ℕ} (hn : n = 2 * m) :
    optimalLatticePackingDensity n ≤
      ((C.τ₀ ^ m * C.ρPlus / ((8 : ℚ) ^ m * (m ! : ℚ)) : ℚ) : ℝ) := by
  subst hn
  have hmain := hC.optimalLatticePackingDensity_le
  rw [claims_bound_even m (Rat.cast_pos.mpr hC.τ₀_pos).le (C.ρPlus : ℝ)] at hmain
  simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] using
    hmain

/-- **Even-dimension rational comparison test**: if `hC : C.IsValid` in dimension `n = 2 * m` and
`C.τ₀ ^ m * C.ρPlus / ((8 : ℚ) ^ m * (m ! : ℚ)) ≤ D` in `ℚ`, then
`optimalLatticePackingDensity n ≤ (D : ℝ)`. -/
theorem optimalLatticePackingDensity_le_even_of_le (hC : C.IsValid) {m : ℕ} (hn : n = 2 * m)
    {D : ℚ} (hD : C.τ₀ ^ m * C.ρPlus / ((8 : ℚ) ^ m * (m ! : ℚ)) ≤ D) :
    optimalLatticePackingDensity n ≤ (D : ℝ) :=
  (hC.optimalLatticePackingDensity_le_even hn).trans (Rat.cast_le.mpr hD)

/-- **Odd-dimension (`n = 2 * m + 1`) certificate bound**: any valid certificate `hC : C.IsValid`
in odd dimension `n = 2 * m + 1` proves
`optimalLatticePackingDensity n ≤ (2 * τ₀ ^ m * ρ₊ / (4 ^ m * (2 * m + 1)‼)) * √(τ₀ / (8 * π))`. -/
theorem optimalLatticePackingDensity_le_odd (hC : C.IsValid) {m : ℕ} (hn : n = 2 * m + 1) :
    optimalLatticePackingDensity n ≤
      (2 * (C.τ₀ : ℝ) ^ m * (C.ρPlus : ℝ) / ((4 : ℝ) ^ m * ((2 * m + 1)‼ : ℝ))) *
        Real.sqrt ((C.τ₀ : ℝ) / (8 * Real.pi)) := by
  subst hn
  have hmain := hC.optimalLatticePackingDensity_le
  rwa [claims_bound_odd m (Rat.cast_pos.mpr hC.τ₀_pos).le (C.ρPlus : ℝ)] at hmain

/-- **Odd-dimension rational squaring test (`≤`)**: in odd dimension `n = 2 * m + 1`, if
`hC : C.IsValid`, `0 < ξ`, `(ξ : ℝ) < Real.pi`, `0 < D`, and
`(2 * C.τ₀ ^ m * C.ρPlus / (4 ^ m * (2 * m + 1)‼)) ^ 2 * (C.τ₀ / (8 * ξ)) ≤ D ^ 2` in `ℚ`, then
`optimalLatticePackingDensity n ≤ (D : ℝ)`. -/
theorem optimalLatticePackingDensity_le_odd_of_sq_le (hC : C.IsValid) {m : ℕ} (hn : n = 2 * m + 1)
    {ξ D : ℚ} (hξ_pos : 0 < ξ) (hξ_lt : (ξ : ℝ) < Real.pi) (hD : 0 < D)
    (hsq : (2 * C.τ₀ ^ m * C.ρPlus / ((4 : ℚ) ^ m * ((2 * m + 1)‼ : ℚ))) ^ 2 *
      (C.τ₀ / (8 * ξ)) ≤ D ^ 2) :
    optimalLatticePackingDensity n ≤ (D : ℝ) := by
  have hρ_nonneg : 0 ≤ C.ρPlus := by
    have hpos : (0 : ℝ) < optimalLatticePackingDensity n :=
      optimalLatticePackingDensity_pos hC.one_le_dim
    have hodd := hC.optimalLatticePackingDensity_le_odd hn
    have hlt : 0 < (2 * (C.τ₀ : ℝ) ^ m * (C.ρPlus : ℝ) / ((4 : ℝ) ^ m * ((2 * m + 1)‼ : ℝ))) *
        Real.sqrt ((C.τ₀ : ℝ) / (8 * Real.pi)) := hpos.trans_le hodd
    have hmul_pos : 0 < 2 * (C.τ₀ : ℝ) ^ m * (C.ρPlus : ℝ) := by
      by_contra! hle
      have hnonpos : (2 * (C.τ₀ : ℝ) ^ m * (C.ρPlus : ℝ) / ((4 : ℝ) ^ m * ((2 * m + 1)‼ : ℝ))) *
          Real.sqrt ((C.τ₀ : ℝ) / (8 * Real.pi)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hle (by positivity))
          (Real.sqrt_nonneg _)
      linarith
    have hρ_real : (0 : ℝ) < (C.ρPlus : ℝ) := by
      have hτ_pow_pos : (0 : ℝ) < 2 * (C.τ₀ : ℝ) ^ m :=
        mul_pos zero_lt_two (pow_pos (Rat.cast_pos.mpr hC.τ₀_pos) m)
      exact pos_of_mul_pos_right hmul_pos hτ_pow_pos.le
    exact (Rat.cast_pos.mp hρ_real).le
  exact (hC.optimalLatticePackingDensity_le_odd hn).trans
    (claims_bound_odd_le_of_sq_le m hC.τ₀_pos hρ_nonneg hξ_pos hξ_lt hD hsq)

/-- **Odd-dimension rational squaring test using Machin's `π` lower bound**: for any truncation
index `k ≥ 1`, replacing `π` by `machinPiLower k` reduces odd-dimension decimal verification to a
single rational inequality. -/
theorem optimalLatticePackingDensity_le_odd_of_machinPi_sq_le (hC : C.IsValid) {m : ℕ}
    (hn : n = 2 * m + 1) {k : ℕ} (hk : 1 ≤ k) {D : ℚ} (hD : 0 < D)
    (hsq : (2 * C.τ₀ ^ m * C.ρPlus / ((4 : ℚ) ^ m * ((2 * m + 1)‼ : ℚ))) ^ 2 *
      (C.τ₀ / (8 * machinPiLower k)) ≤ D ^ 2) :
    optimalLatticePackingDensity n ≤ (D : ℝ) :=
  hC.optimalLatticePackingDensity_le_odd_of_sq_le hn
    (machinPiLower_pos hk) machinPiLower_lt_pi hD hsq

end LaguerreCertificate.IsValid

/-! ### 2. Concrete Dimension Instantiations and Section 4 Numerical Threshold -/

section ConcreteBounds

/-- Explicit lattice packing density upper bound induced by `linearLaguerreCertificate n` in every
dimension `n ≥ 2`. -/
theorem optimalLatticePackingDensity_le_of_linearLaguerreCertificate {n : ℕ} (hn : 2 ≤ n) :
    optimalLatticePackingDensity n ≤
      ((linearLaguerreCertificate n).τ₀ : ℝ) ^ ((n : ℝ) / 2) *
          ((linearLaguerreCertificate n).ρPlus : ℝ) /
        ((8 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1)) :=
  (isValid_linearLaguerreCertificate hn).optimalLatticePackingDensity_le

/-- Concrete even-dimension (`n = 2`) instantiation of the certificate verifier on
`linearLaguerreCertificate 2`. -/
theorem optimalLatticePackingDensity_two_le_linearLaguerreCertificate :
    optimalLatticePackingDensity 2 ≤
      (((linearLaguerreCertificate 2).τ₀ ^ 1 * (linearLaguerreCertificate 2).ρPlus /
        ((8 : ℚ) ^ 1 * ((1 : ℕ)! : ℚ)) : ℚ) : ℝ) :=
  (isValid_linearLaguerreCertificate (by omega : 2 ≤ 2)).optimalLatticePackingDensity_le_even rfl

/-- Concrete odd-dimension (`n = 3`) instantiation of the Machin-`π` squaring verifier on
`linearLaguerreCertificate 3` using `machinPiLower 1`. -/
theorem optimalLatticePackingDensity_three_le_linearLaguerreCertificate {D : ℚ} (hD : 0 < D)
    (hsq : (2 * (linearLaguerreCertificate 3).τ₀ ^ 1 * (linearLaguerreCertificate 3).ρPlus /
        ((4 : ℚ) ^ 1 * ((3 : ℕ)‼ : ℚ))) ^ 2 *
      ((linearLaguerreCertificate 3).τ₀ / (8 * machinPiLower 1)) ≤ D ^ 2) :
    optimalLatticePackingDensity 3 ≤ (D : ℝ) :=
  (isValid_linearLaguerreCertificate
    (by omega : 2 ≤ 3)).optimalLatticePackingDensity_le_odd_of_machinPi_sq_le rfl le_rfl hD hsq

/-- Section 4 dimension-`10` Mordell comparison inequality:
$\pi^5 / (120 \cdot 2^{35 / 8}) < 0.122903$. -/
theorem pi_pow_five_div_120_mul_two_rpow_lt :
    Real.pi ^ 5 / (120 * (2 : ℝ) ^ ((35 : ℝ) / 8)) < (122903 / 1000000 : ℝ) := by
  have hpi_ub : Real.pi < (3141593 / 1000000 : ℝ) := by
    have h5 : Real.arctan ((1 / 5 : ℚ) : ℝ) < (ratArctanPartial 5 (1 / 5) : ℝ) :=
      arctan_lt_cast_ratArctanPartial_two_mul_add_one 2 (by norm_num : (0 : ℚ) < 1 / 5)
    have h239 : (ratArctanPartial 2 (1 / 239) : ℝ) < Real.arctan ((1 / 239 : ℚ) : ℝ) :=
      cast_ratArctanPartial_two_mul_lt_arctan 1 (by norm_num : (0 : ℚ) < 1 / 239)
    have hmachin : Real.pi =
        16 * Real.arctan ((1 / 5 : ℚ) : ℝ) - 4 * Real.arctan ((1 / 239 : ℚ) : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        pi_eq_sixteen_arctan_inv_five_sub_four_arctan_inv_239
    have hrat : ((16 * ratArctanPartial 5 (1 / 5) - 4 * ratArctanPartial 2 (1 / 239) : ℚ) : ℝ) <
        (3141593 / 1000000 : ℝ) := by
      norm_num [ratArctanPartial_def, Finset.sum_range_succ, Nat.factorial]
    push_cast at hrat
    linarith
  have hpi_pow : Real.pi ^ 5 < (3141593 / 1000000 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ hpi_ub Real.pi_pos.le (by norm_num)
  have htwo_lb : (1296839 / 1000000 : ℝ) < (2 : ℝ) ^ ((3 : ℝ) / 8) := by
    have h8 : ((1296839 / 1000000 : ℝ)) ^ 8 < ((2 : ℝ) ^ ((3 : ℝ) / 8)) ^ 8 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((3 : ℝ) / 8)) 8, ← Real.rpow_mul zero_le_two,
        show ((3 : ℝ) / 8) * (8 : ℕ) = (3 : ℝ) by norm_num]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 8 (Real.rpow_nonneg zero_le_two _) h8
  have htwo35 : (2 : ℝ) ^ ((35 : ℝ) / 8) = 16 * (2 : ℝ) ^ ((3 : ℝ) / 8) := by
    rw [show ((35 : ℝ) / 8) = (4 : ℝ) + (3 : ℝ) / 8 by norm_num, Real.rpow_add zero_lt_two]
    norm_num
  have hden_pos : (0 : ℝ) < 120 * (2 : ℝ) ^ ((35 : ℝ) / 8) := by positivity
  rw [div_lt_iff₀ hden_pos, htwo35]
  nlinarith [show (0 : ℝ) < (3141593 / 1000000 : ℝ) ^ 5 by positivity]

end ConcreteBounds

end Papers.arxiv_2610_35830
