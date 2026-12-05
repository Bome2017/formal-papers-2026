module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Falcó, Rebecca M. Crossley, Martina
   Conte, Tommaso Lorenzi, "Speed and stability of segregated waves in a pressure-based model of
   heterogeneous cell populations", arXiv:2609.09043 (v1), https://arxiv.org/abs/2609.09043.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2609_09043.CircularWaveLeadingOrder

/-!
# Linear Stability and Fingering Mode Matrix for Incompressible Circular Waves

This module formalizes the first-order (`O(ε)`) angular Fourier-mode perturbation problem for
incompressible segregated circular waves in two spatial dimensions (Section 4.2 and Appendix A).

## Main declarations

* `inner_outer_perturbation_velocity_eq`: equivalence of inner and outer normal-velocity forms
  for the `O(ε)` inner interface evolution (`eq: R1 ev`).
* `outerFourierMode`: radial harmonic mode `b_n(r)` in the outer annulus `(R₀, R̃₀)` with
  boundary value `b_n(R̃₀) = R̃̇₀ ã_n / ν`.
* `innerFourierMode`: inner modified Bessel mode `C_n I_{|n|}(r / √(μ p̄))` in `(0, R₀)`.
* `besselLogDerivParam`, `besselLogDerivParam_pos`: logarithmic derivative parameter
  `I_n = (1 / √(μ p̄)) I_{|n|}'(R₀ / √(μ p̄)) / I_{|n|}(R₀ / √(μ p̄)) > 0`.
* `modeDeterminant`, `modeDeterminant_pos`: mode coupling determinant `D_n > 0` for `n ≠ 0` and
  `0 < R₀ < R̃₀`.
* `outerModeAmplitude`, `outerModeAmplitude_iff_interface_jump`: unique amplitude `B_n` enforcing
  the `O(ε)` interface pressure and velocity jump conditions at `r = R₀`.
* `stabilityMatrixLambda`, `mode_evolution_matrix_system`: exact `2 × 2` mode evolution matrix
  `Λ(t)` governing `(ȧ_n, ȧ̃_n)ᵀ = Λ(t) (a_n, ã_n)ᵀ`.

## Source correspondence

* Section 4.2 (`sec:stab2d`, Eqs. `eq: R1 time ev`–`eq: 2x2 an system`).
* Appendix A (`ap: a`, `main.tex:995-1068`).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2609_09043

/-- Equivalence of the inner and outer normal-velocity forms for the first-order inner interface
perturbation evolution (`eq: R1 ev`, `main.tex:729`): under the interface velocity jump
`ν ∂_r p₁(R₀⁺) - μ ∂_r p₁(R₀⁻) = -R₁ G(p₀(R₀))`,
`-μ ∂_r p₁(R₀⁻) - R₁ (-G(p₀(R₀)) + Ṙ₀ / R₀) = -ν ∂_r p₁(R₀⁺) - R₁ (Ṙ₀ / R₀)`. -/
theorem inner_outer_perturbation_velocity_eq
    {mu nu R₀ dR₀ R₁ gR₀ dprMinus dprPlus : ℝ}
    (hjump : nu * dprPlus - mu * dprMinus = -R₁ * gR₀) :
    -mu * dprMinus - R₁ * (-gR₀ + dR₀ / R₀) = -nu * dprPlus - R₁ * (dR₀ / R₀) := by
  linarith

/-- Outer annulus Fourier mode solution (`main.tex:842`) for azimuthal mode `n ∈ ℤ` (`k = |n|`):
`b_n(r) = B_n (r^k - R̃₀^{2k} / r^k) + (R̃̇₀ ã_n / ν) (R̃₀ / r)^k`. -/
def outerFourierMode (Rtilde₀ dRtilde₀ nu : ℝ) (n : ℤ) (Bn aTilde r : ℝ) : ℝ :=
  let k := n.natAbs
  Bn * (r ^ k - Rtilde₀ ^ (2 * k) / r ^ k) + (dRtilde₀ * aTilde / nu) * (Rtilde₀ / r) ^ k

theorem outerFourierMode_def (Rtilde₀ dRtilde₀ nu : ℝ) (n : ℤ) (Bn aTilde r : ℝ) :
    outerFourierMode Rtilde₀ dRtilde₀ nu n Bn aTilde r =
      let k := n.natAbs
      Bn * (r ^ k - Rtilde₀ ^ (2 * k) / r ^ k) + (dRtilde₀ * aTilde / nu) * (Rtilde₀ / r) ^ k := by
  unfold outerFourierMode; rfl

/-- Outer boundary condition `b_n(R̃₀) = R̃̇₀ ã_n / ν` (`main.tex:840`). -/
@[simp]
theorem outerFourierMode_at_outer (dRtilde₀ nu : ℝ) (n : ℤ) (Bn aTilde : ℝ)
    {Rtilde₀ : ℝ} (hRt : Rtilde₀ ≠ 0) :
    outerFourierMode Rtilde₀ dRtilde₀ nu n Bn aTilde Rtilde₀ = dRtilde₀ * aTilde / nu := by
  unfold outerFourierMode
  dsimp only
  set k := n.natAbs
  have hpow : Rtilde₀ ^ (2 * k) / Rtilde₀ ^ k = Rtilde₀ ^ k := by
    rw [two_mul, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero k hRt)]
  rw [hpow, sub_self, mul_zero, zero_add, div_self hRt, one_pow, mul_one]

/-- Radial derivative of `outerFourierMode` (`main.tex:838`–`852`):
`∂_r b_n(r) = B_n (k r^{k - 1} + k R̃₀^{2k} / r^{k + 1}) - (k R̃̇₀ ã_n / ν) R̃₀^k / r^{k + 1}`. -/
def outerFourierModeDeriv (Rtilde₀ dRtilde₀ nu : ℝ) (n : ℤ) (Bn aTilde r : ℝ) : ℝ :=
  let k : ℕ := n.natAbs
  Bn * ((k : ℝ) * r ^ (k - 1 : ℤ) + (k : ℝ) * Rtilde₀ ^ (2 * k) / r ^ (k + 1)) -
    ((k : ℝ) * dRtilde₀ * aTilde / nu) * Rtilde₀ ^ k / r ^ (k + 1)

theorem outerFourierModeDeriv_def (Rtilde₀ dRtilde₀ nu : ℝ) (n : ℤ) (Bn aTilde r : ℝ) :
    outerFourierModeDeriv Rtilde₀ dRtilde₀ nu n Bn aTilde r =
      let k : ℕ := n.natAbs
      Bn * ((k : ℝ) * r ^ (k - 1 : ℤ) + (k : ℝ) * Rtilde₀ ^ (2 * k) / r ^ (k + 1)) -
        ((k : ℝ) * dRtilde₀ * aTilde / nu) * Rtilde₀ ^ k / r ^ (k + 1) := by
  unfold outerFourierModeDeriv; rfl

/-- `outerFourierMode` solves the radial Euler ODE `∂_r² b_n + (1/r) ∂_r b_n - (n²/r²) b_n = 0`
for `r ≠ 0` (`main.tex:838`), and its slopes at `R₀⁺` and `R̃₀⁻` match the paper's expressions. -/
theorem outerFourierMode_solves_ode_and_slopes {R₀ Rtilde₀ dRtilde₀ nu : ℝ}
    (hnu : nu ≠ 0) (hR₀ : R₀ ≠ 0) (hRt : Rtilde₀ ≠ 0) (n : ℤ) (Bn aTilde : ℝ) :
    let k : ℕ := n.natAbs
    (∀ {r : ℝ}, r ≠ 0 →
      HasDerivAt (outerFourierMode Rtilde₀ dRtilde₀ nu n Bn aTilde)
        (outerFourierModeDeriv Rtilde₀ dRtilde₀ nu n Bn aTilde r) r ∧
      ∃ d2b : ℝ,
        HasDerivAt (outerFourierModeDeriv Rtilde₀ dRtilde₀ nu n Bn aTilde) d2b r ∧
        d2b + (1 / r) * outerFourierModeDeriv Rtilde₀ dRtilde₀ nu n Bn aTilde r -
          ((n : ℝ) ^ 2 / r ^ 2) * outerFourierMode Rtilde₀ dRtilde₀ nu n Bn aTilde r = 0) ∧
    outerFourierMode Rtilde₀ dRtilde₀ nu n Bn aTilde R₀ =
      Bn * (R₀ ^ k - Rtilde₀ ^ (2 * k) / R₀ ^ k) +
        (dRtilde₀ * aTilde / nu) * (Rtilde₀ / R₀) ^ k ∧
    outerFourierModeDeriv Rtilde₀ dRtilde₀ nu n Bn aTilde R₀ =
      ((k : ℝ) / R₀) * Bn * (R₀ ^ k + Rtilde₀ ^ (2 * k) / R₀ ^ k) -
        ((k : ℝ) * dRtilde₀ * aTilde / (nu * R₀)) * (Rtilde₀ / R₀) ^ k ∧
    outerFourierModeDeriv Rtilde₀ dRtilde₀ nu n Bn aTilde Rtilde₀ =
      2 * (k : ℝ) * Rtilde₀ ^ (k - 1 : ℤ) * Bn -
        ((k : ℝ) * dRtilde₀ / (nu * Rtilde₀)) * aTilde := by
  intro k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    have hpow_k : HasDerivAt (fun x : ℝ => x ^ k) ((k : ℝ) * r ^ (k - 1 : ℤ)) r := by
      simpa [zpow_natCast] using (hasDerivAt_zpow (k : ℤ) r (Or.inl hr))
    have hpow_negk :
        HasDerivAt (fun x : ℝ => (x ^ k)⁻¹) (-(k : ℝ) / r ^ (k + 1)) r := by
      have h1 := hasDerivAt_zpow (-(k : ℤ)) r (Or.inl hr)
      have hfun : (fun x : ℝ => (x ^ k)⁻¹) = (fun x : ℝ => x ^ (-(k : ℤ))) := by
        ext x; rw [zpow_neg, zpow_natCast]
      rw [hfun]
      refine h1.congr_deriv ?_
      have hexp : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hexp, zpow_neg, zpow_natCast]
      push_cast
      field_simp [pow_ne_zero (k + 1) hr]
    have hterm1 : HasDerivAt (fun x : ℝ => Bn * (x ^ k - Rtilde₀ ^ (2 * k) / x ^ k))
        (Bn * ((k : ℝ) * r ^ (k - 1 : ℤ) + (k : ℝ) * Rtilde₀ ^ (2 * k) / r ^ (k + 1))) r := by
      have hfun : (fun x : ℝ => Bn * (x ^ k - Rtilde₀ ^ (2 * k) / x ^ k)) =
          (fun x : ℝ => Bn * (x ^ k - Rtilde₀ ^ (2 * k) * (x ^ k)⁻¹)) := by
        ext x; rw [div_eq_mul_inv]
      rw [hfun]
      refine ((hpow_k.sub (hpow_negk.const_mul (Rtilde₀ ^ (2 * k)))).const_mul Bn).congr_deriv ?_
      ring
    have hterm2 : HasDerivAt (fun x : ℝ => (dRtilde₀ * aTilde / nu) * (Rtilde₀ / x) ^ k)
        (-((k : ℝ) * dRtilde₀ * aTilde / nu) * Rtilde₀ ^ k / r ^ (k + 1)) r := by
      have hrew : (fun x : ℝ => (dRtilde₀ * aTilde / nu) * (Rtilde₀ / x) ^ k) =
          (fun x : ℝ => ((dRtilde₀ * aTilde / nu) * Rtilde₀ ^ k) * (x ^ k)⁻¹) := by
        ext x; rw [div_pow, div_eq_mul_inv]; ring
      rw [hrew]
      refine (hpow_negk.const_mul ((dRtilde₀ * aTilde / nu) * Rtilde₀ ^ k)).congr_deriv ?_
      ring
    have hdb : HasDerivAt (outerFourierMode Rtilde₀ dRtilde₀ nu n Bn aTilde)
        (outerFourierModeDeriv Rtilde₀ dRtilde₀ nu n Bn aTilde r) r := by
      unfold outerFourierMode outerFourierModeDeriv
      dsimp only [k]
      refine (hterm1.add hterm2).congr_deriv ?_
      ring
    have hd2_1 : HasDerivAt (fun x : ℝ => (k : ℝ) * x ^ (k - 1 : ℤ))
        ((k : ℝ) * ((k - 1 : ℤ) : ℝ) * r ^ ((k - 1 : ℤ) - 1)) r := by
      refine ((hasDerivAt_zpow (k - 1 : ℤ) r (Or.inl hr)).const_mul (k : ℝ)).congr_deriv ?_
      ring
    have hd2_2 : HasDerivAt (fun x : ℝ => (x ^ (k + 1))⁻¹)
        (-((k + 1 : ℕ) : ℝ) / r ^ (k + 2)) r := by
      have h1 := hasDerivAt_zpow (-((k + 1 : ℕ) : ℤ)) r (Or.inl hr)
      have hfun : (fun x : ℝ => (x ^ (k + 1))⁻¹) = (fun x : ℝ => x ^ (-((k + 1 : ℕ) : ℤ))) := by
        ext x; rw [zpow_neg, zpow_natCast]
      rw [hfun]
      refine h1.congr_deriv ?_
      have hexp : -((k + 1 : ℕ) : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hexp, zpow_neg, zpow_natCast]
      push_cast
      field_simp [pow_ne_zero (k + 2) hr]
    let d2b : ℝ :=
      Bn * ((k : ℝ) * ((k - 1 : ℤ) : ℝ) * r ^ ((k - 1 : ℤ) - 1) +
        (k : ℝ) * Rtilde₀ ^ (2 * k) * (-((k + 1 : ℕ) : ℝ) / r ^ (k + 2))) -
      ((k : ℝ) * dRtilde₀ * aTilde / nu) * Rtilde₀ ^ k * (-((k + 1 : ℕ) : ℝ) / r ^ (k + 2))
    refine ⟨hdb, d2b, ?_, ?_⟩
    · unfold outerFourierModeDeriv
      dsimp only [k, d2b]
      have hfun :
          (fun x : ℝ =>
            Bn * ((k : ℝ) * x ^ (k - 1 : ℤ) + (k : ℝ) * Rtilde₀ ^ (2 * k) / x ^ (k + 1)) -
              ((k : ℝ) * dRtilde₀ * aTilde / nu) * Rtilde₀ ^ k / x ^ (k + 1)) =
          (fun x : ℝ =>
            Bn * ((k : ℝ) * x ^ (k - 1 : ℤ) + ((k : ℝ) * Rtilde₀ ^ (2 * k)) * (x ^ (k + 1))⁻¹) -
              (((k : ℝ) * dRtilde₀ * aTilde / nu) * Rtilde₀ ^ k) * (x ^ (k + 1))⁻¹) := by
        ext x; simp only [div_eq_mul_inv]
      rw [hfun]
      exact ((hd2_1.add (hd2_2.const_mul _)).const_mul Bn).sub (hd2_2.const_mul _)
    · unfold outerFourierMode outerFourierModeDeriv
      dsimp only [k, d2b]
      have hnsq : (n : ℝ) ^ 2 = (n.natAbs : ℝ) ^ 2 := by
        obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simp
      have hcast_sub : (((n.natAbs - 1 : ℤ) : ℝ)) = (n.natAbs : ℝ) - 1 := by
        rw [Int.cast_sub]; norm_num
      rw [hnsq, hcast_sub]
      have hzk1 : r ^ (n.natAbs - 1 : ℤ) = r ^ n.natAbs * r⁻¹ := by
        rw [zpow_sub₀ hr, zpow_natCast, zpow_one, div_eq_mul_inv]
      have hzk2 : r ^ ((n.natAbs - 1 : ℤ) - 1) = r ^ n.natAbs * (r ^ 2)⁻¹ := by
        have hexp : (n.natAbs - 1 : ℤ) - 1 = (n.natAbs : ℤ) - 2 := by ring
        rw [hexp, zpow_sub₀ hr, zpow_natCast, div_eq_mul_inv]
        norm_cast
      have hpk1 : r ^ (n.natAbs + 1) = r ^ n.natAbs * r := by rw [pow_succ]
      have hpk2 : r ^ (n.natAbs + 2) = r ^ n.natAbs * r ^ 2 := by rw [pow_add]
      rw [hzk1, hzk2, hpk1, hpk2, div_pow]
      push_cast
      have hrk : r ^ n.natAbs ≠ 0 := pow_ne_zero n.natAbs hr
      field_simp [hnu, hr, hrk]
      ring
  · unfold outerFourierMode; rfl
  · unfold outerFourierModeDeriv
    dsimp only [k]
    have hzk : R₀ ^ (n.natAbs - 1 : ℤ) = R₀ ^ n.natAbs / R₀ := by
      rw [zpow_sub₀ hR₀, zpow_natCast, zpow_one]
    rw [hzk, pow_succ, div_pow]
    field_simp [hnu, hR₀, pow_ne_zero n.natAbs hR₀]
  · unfold outerFourierModeDeriv
    dsimp only [k]
    have hpow2 : Rtilde₀ ^ (2 * n.natAbs) / Rtilde₀ ^ (n.natAbs + 1) =
        Rtilde₀ ^ (n.natAbs - 1 : ℤ) := by
      rw [zpow_sub₀ hRt, zpow_natCast, zpow_one, pow_succ, ← div_div, two_mul, pow_add,
        mul_div_cancel_right₀ _ (pow_ne_zero n.natAbs hRt)]
    have hpow1 : Rtilde₀ ^ n.natAbs / Rtilde₀ ^ (n.natAbs + 1) = Rtilde₀⁻¹ := by
      rw [pow_succ, div_mul_cancel_left₀ (pow_ne_zero n.natAbs hRt)]
    rw [mul_div_assoc, mul_div_assoc, hpow2, hpow1]
    field_simp [hnu, hRt]
    ring

/-- Inner disc Fourier mode solution (`main.tex:867`): `b_n(r) = C_n I_{|n|}(r / √(μ p̄))`. -/
def innerFourierMode (mu pBar : ℝ) (n : ℤ) (Cn r : ℝ) : ℝ :=
  let β := 1 / Real.sqrt (mu * pBar)
  Cn * Real.besselI (n.natAbs : ℝ) (β * r)

theorem innerFourierMode_def (mu pBar : ℝ) (n : ℤ) (Cn r : ℝ) :
    innerFourierMode mu pBar n Cn r =
      let β := 1 / Real.sqrt (mu * pBar)
      Cn * Real.besselI (n.natAbs : ℝ) (β * r) := by
  unfold innerFourierMode; rfl

/-- `innerFourierMode` solves the inner radial Bessel ODE
`∂_r² b_n + (1/r) ∂_r b_n - (1 / (μ p̄) + n² / r²) b_n = 0` for `r > 0` (`main.tex:863`). -/
theorem innerFourierMode_solves_ode {mu pBar : ℝ} (hmu : 0 < mu) (hpBar : 0 < pBar)
    (n : ℤ) (Cn : ℝ) {r : ℝ} (hr : 0 < r) :
    let β := 1 / Real.sqrt (mu * pBar)
    let db : ℝ := Cn * β * besselIDeriv (n.natAbs : ℝ) (β * r)
    HasDerivAt (innerFourierMode mu pBar n Cn) db r ∧
    ∃ d2b : ℝ,
      HasDerivAt (fun x => Cn * β * besselIDeriv (n.natAbs : ℝ) (β * x)) d2b r ∧
      d2b + (1 / r) * db - (1 / (mu * pBar) + (n : ℝ) ^ 2 / r ^ 2) *
        innerFourierMode mu pBar n Cn r = 0 := by
  intro β db
  have hsqrt : 0 < Real.sqrt (mu * pBar) := Real.sqrt_pos.mpr (mul_pos hmu hpBar)
  have hβ : 0 < β := one_div_pos.mpr hsqrt
  have hβr : 0 < β * r := mul_pos hβ hr
  have hβsq : β ^ 2 = 1 / (mu * pBar) := by
    dsimp [β]
    rw [div_pow, one_pow, Real.sq_sqrt (mul_pos hmu hpBar).le]
  have hd1 : HasDerivAt (innerFourierMode mu pBar n Cn) db r := by
    unfold innerFourierMode
    dsimp only [db]
    refine (((hasDerivAt_besselI_eq_besselIDeriv (n.natAbs : ℝ) hβr.ne').comp r
      (by simpa using (hasDerivAt_id' r).const_mul β)).const_mul Cn).congr_deriv ?_
    ring
  have hd2 : HasDerivAt (fun x => Cn * β * besselIDeriv (n.natAbs : ℝ) (β * x))
      (Cn * β ^ 2 * ((1 + (n.natAbs : ℝ) ^ 2 / (β * r) ^ 2) *
        Real.besselI (n.natAbs : ℝ) (β * r) -
        (1 / (β * r)) * besselIDeriv (n.natAbs : ℝ) (β * r))) r := by
    refine (((besselI_modified_ode (n.natAbs : ℝ) hβr.ne').comp r
      (by simpa using (hasDerivAt_id' r).const_mul β)).const_mul (Cn * β)).congr_deriv ?_
    ring
  refine ⟨hd1, _, hd2, ?_⟩
  unfold innerFourierMode
  dsimp only [db]
  have hnsq : (n : ℝ) ^ 2 = (n.natAbs : ℝ) ^ 2 := by
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simp
  rw [hnsq]
  have h1 : Cn * β ^ 2 * ((1 + (n.natAbs : ℝ) ^ 2 / (β * r) ^ 2) *
      Real.besselI (n.natAbs : ℝ) (β * r) -
      (1 / (β * r)) * besselIDeriv (n.natAbs : ℝ) (β * r)) +
      1 / r * (Cn * β * besselIDeriv (n.natAbs : ℝ) (β * r)) =
      Cn * (β ^ 2 + (n.natAbs : ℝ) ^ 2 / r ^ 2) * Real.besselI (n.natAbs : ℝ) (β * r) := by
    field_simp [hβ.ne', hr.ne']
    ring
  rw [h1, hβsq]
  ring

/-- Logarithmic derivative parameter
`I_n = (1 / √(μ p̄)) I_{|n|}'(R₀ / √(μ p̄)) / I_{|n|}(R₀ / √(μ p̄))` (`main.tex:911`). -/
def besselLogDerivParam (mu pBar R₀ : ℝ) (n : ℤ) : ℝ :=
  let β := 1 / Real.sqrt (mu * pBar)
  β * (besselIDeriv (n.natAbs : ℝ) (β * R₀) / Real.besselI (n.natAbs : ℝ) (β * R₀))

theorem besselLogDerivParam_def (mu pBar R₀ : ℝ) (n : ℤ) :
    besselLogDerivParam mu pBar R₀ n =
      let β := 1 / Real.sqrt (mu * pBar)
      β * (besselIDeriv (n.natAbs : ℝ) (β * R₀) / Real.besselI (n.natAbs : ℝ) (β * R₀)) := by
  unfold besselLogDerivParam; rfl

/-- Positivity `I_n > 0` for all `μ, p̄, R₀ > 0` and `n ∈ ℤ` (`main.tex:920`). -/
theorem besselLogDerivParam_pos {mu pBar R₀ : ℝ}
    (hmu : 0 < mu) (hpBar : 0 < pBar) (hR₀ : 0 < R₀) (n : ℤ) :
    0 < besselLogDerivParam mu pBar R₀ n := by
  unfold besselLogDerivParam
  dsimp only
  rw [besselIDeriv_def]
  have hsqrt : 0 < Real.sqrt (mu * pBar) := Real.sqrt_pos.mpr (mul_pos hmu hpBar)
  have hβ : 0 < 1 / Real.sqrt (mu * pBar) := one_div_pos.mpr hsqrt
  have hβR : 0 < (1 / Real.sqrt (mu * pBar)) * R₀ := mul_pos hβ hR₀
  have hknonneg : (0 : ℝ) ≤ (n.natAbs : ℝ) := Nat.cast_nonneg n.natAbs
  have hIn : 0 < Real.besselI (n.natAbs : ℝ) ((1 / Real.sqrt (mu * pBar)) * R₀) :=
    Real.besselI_pos (by linarith) hβR
  have hIn1 : 0 < Real.besselI ((n.natAbs : ℝ) + 1) ((1 / Real.sqrt (mu * pBar)) * R₀) :=
    Real.besselI_pos (by linarith) hβR
  have hnum : 0 < Real.besselI ((n.natAbs : ℝ) + 1) ((1 / Real.sqrt (mu * pBar)) * R₀) +
      (n.natAbs : ℝ) / ((1 / Real.sqrt (mu * pBar)) * R₀) *
        Real.besselI (n.natAbs : ℝ) ((1 / Real.sqrt (mu * pBar)) * R₀) := by
    positivity
  positivity

/-- Mode coupling denominator `D_n` (`main.tex:998`):
`D_n := ν |n| (R₀^{|n|} + R̃₀^{2|n|} / R₀^{|n|}) - μ R₀ I_n (R₀^{|n|} - R̃₀^{2|n|} / R₀^{|n|})`. -/
def modeDeterminant (mu nu pBar R₀ Rtilde₀ : ℝ) (n : ℤ) : ℝ :=
  let k := n.natAbs
  let In := besselLogDerivParam mu pBar R₀ n
  nu * (k : ℝ) * (R₀ ^ k + Rtilde₀ ^ (2 * k) / R₀ ^ k) -
    mu * R₀ * In * (R₀ ^ k - Rtilde₀ ^ (2 * k) / R₀ ^ k)

theorem modeDeterminant_def (mu nu pBar R₀ Rtilde₀ : ℝ) (n : ℤ) :
    modeDeterminant mu nu pBar R₀ Rtilde₀ n =
      let k := n.natAbs
      let In := besselLogDerivParam mu pBar R₀ n
      nu * (k : ℝ) * (R₀ ^ k + Rtilde₀ ^ (2 * k) / R₀ ^ k) -
        mu * R₀ * In * (R₀ ^ k - Rtilde₀ ^ (2 * k) / R₀ ^ k) := by
  unfold modeDeterminant; rfl

/-- Strict positivity `D_n > 0` for all `μ, ν, p̄ > 0`, `0 < R₀ < R̃₀`,
and nonzero mode `n ≠ 0`. -/
theorem modeDeterminant_pos {mu nu pBar R₀ Rtilde₀ : ℝ}
    (hmu : 0 < mu) (hnu : 0 < nu) (hpBar : 0 < pBar) (hR₀ : 0 < R₀) (hRt : R₀ < Rtilde₀)
    {n : ℤ} (hn : n ≠ 0) :
    0 < modeDeterminant mu nu pBar R₀ Rtilde₀ n := by
  unfold modeDeterminant
  dsimp only
  set k := n.natAbs
  have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hRt_pos : 0 < Rtilde₀ := lt_trans hR₀ hRt
  have hIn : 0 < besselLogDerivParam mu pBar R₀ n := besselLogDerivParam_pos hmu hpBar hR₀ n
  have hR₀k : 0 < R₀ ^ k := pow_pos hR₀ k
  have hgeom : R₀ ^ k < Rtilde₀ ^ (2 * k) / R₀ ^ k := by
    rw [lt_div_iff₀ hR₀k, ← pow_add, ← two_mul]
    exact pow_lt_pow_left₀ hRt hR₀.le (by omega)
  have hdiff_neg : R₀ ^ k - Rtilde₀ ^ (2 * k) / R₀ ^ k < 0 := sub_neg.mpr hgeom
  have hterm1 : 0 < nu * (k : ℝ) * (R₀ ^ k + Rtilde₀ ^ (2 * k) / R₀ ^ k) := by positivity
  have hterm2 : 0 < -(mu * R₀ * besselLogDerivParam mu pBar R₀ n *
      (R₀ ^ k - Rtilde₀ ^ (2 * k) / R₀ ^ k)) := by
    nlinarith [mul_pos (mul_pos hmu hR₀) hIn]
  linarith

/-- Outer mode amplitude `B_n` solving the `O(ε)` interface jump conditions
(`main.tex:878-908`). -/
def outerModeAmplitude (mu nu pBar R₀ Rtilde₀ dR₀ dRtilde₀ gR₀ : ℝ) (n : ℤ)
    (an aTilde : ℝ) : ℝ :=
  let k := n.natAbs
  let In := besselLogDerivParam mu pBar R₀ n
  let Dn := modeDeterminant mu nu pBar R₀ Rtilde₀ n
  (-R₀ * an * gR₀ + (k : ℝ) * dRtilde₀ * aTilde * (Rtilde₀ / R₀) ^ k -
    (mu / nu) * R₀ * In *
      (an * dR₀ * (1 - nu / mu) - dRtilde₀ * aTilde * (Rtilde₀ / R₀) ^ k)) / Dn

theorem outerModeAmplitude_def (mu nu pBar R₀ Rtilde₀ dR₀ dRtilde₀ gR₀ : ℝ) (n : ℤ)
    (an aTilde : ℝ) :
    outerModeAmplitude mu nu pBar R₀ Rtilde₀ dR₀ dRtilde₀ gR₀ n an aTilde =
      let k := n.natAbs
      let In := besselLogDerivParam mu pBar R₀ n
      let Dn := modeDeterminant mu nu pBar R₀ Rtilde₀ n
      (-R₀ * an * gR₀ + (k : ℝ) * dRtilde₀ * aTilde * (Rtilde₀ / R₀) ^ k -
        (mu / nu) * R₀ * In *
          (an * dR₀ * (1 - nu / mu) - dRtilde₀ * aTilde * (Rtilde₀ / R₀) ^ k)) / Dn := by
  unfold outerModeAmplitude; rfl

/-- Characterization of `outerModeAmplitude`: `Bn = outerModeAmplitude ...` holds if and only if
the outer mode `b_n(R₀⁺)` and inner mode `b_n(R₀⁻)` (with `∂_r b_n(R₀⁻) = I_n b_n(R₀⁻)`) satisfy
both `O(ε)` interface jump conditions (`main.tex:871-874`):
`b_n(R₀⁺) - b_n(R₀⁻) = a_n Ṙ₀ (1/ν - 1/μ)` and
`ν ∂_r b_n(R₀⁺) - μ ∂_r b_n(R₀⁻) = -a_n G(p₀(R₀))`. -/
theorem outerModeAmplitude_iff_interface_jump {mu nu pBar R₀ Rtilde₀ dR₀ dRtilde₀ gR₀ : ℝ}
    (hmu : 0 < mu) (hnu : 0 < nu) (hpBar : 0 < pBar) (hR₀ : 0 < R₀) (hRt : R₀ < Rtilde₀)
    {n : ℤ} (hn : n ≠ 0) (an aTilde Bn : ℝ) :
    (let bPlus := outerFourierMode Rtilde₀ dRtilde₀ nu n Bn aTilde R₀
     let dbPlus := outerFourierModeDeriv Rtilde₀ dRtilde₀ nu n Bn aTilde R₀
     let bMinus := bPlus - an * dR₀ * (1 / nu - 1 / mu)
     let dbMinus := besselLogDerivParam mu pBar R₀ n * bMinus
     nu * dbPlus - mu * dbMinus = -an * gR₀) ↔
    Bn = outerModeAmplitude mu nu pBar R₀ Rtilde₀ dR₀ dRtilde₀ gR₀ n an aTilde := by
  dsimp only
  set k := n.natAbs
  set In := besselLogDerivParam mu pBar R₀ n
  set Dn := modeDeterminant mu nu pBar R₀ Rtilde₀ n
  have hDn : Dn ≠ 0 := (modeDeterminant_pos hmu hnu hpBar hR₀ hRt hn).ne'
  obtain ⟨_, hbR, hdbR, _⟩ :=
    outerFourierMode_solves_ode_and_slopes hnu.ne' hR₀.ne' (lt_trans hR₀ hRt).ne' n Bn aTilde
  rw [hbR, hdbR]
  have hlin : R₀ * (nu * (((k : ℝ) / R₀) * Bn * (R₀ ^ k + Rtilde₀ ^ (2 * k) / R₀ ^ k) -
      ((k : ℝ) * dRtilde₀ * aTilde / (nu * R₀)) * (Rtilde₀ / R₀) ^ k) -
      mu * (In * (Bn * (R₀ ^ k - Rtilde₀ ^ (2 * k) / R₀ ^ k) +
        (dRtilde₀ * aTilde / nu) * (Rtilde₀ / R₀) ^ k - an * dR₀ * (1 / nu - 1 / mu))) -
      (-an * gR₀)) =
      Dn * Bn - (-R₀ * an * gR₀ + (k : ℝ) * dRtilde₀ * aTilde * (Rtilde₀ / R₀) ^ k -
        (mu / nu) * R₀ * In *
          (an * dR₀ * (1 - nu / mu) - dRtilde₀ * aTilde * (Rtilde₀ / R₀) ^ k)) := by
    dsimp [Dn, modeDeterminant, k, In]
    field_simp [hmu.ne', hnu.ne', hR₀.ne']
    ring
  constructor
  · intro heq
    have h0 : Dn * Bn - (-R₀ * an * gR₀ + (k : ℝ) * dRtilde₀ * aTilde * (Rtilde₀ / R₀) ^ k -
        (mu / nu) * R₀ * In *
          (an * dR₀ * (1 - nu / mu) - dRtilde₀ * aTilde * (Rtilde₀ / R₀) ^ k)) = 0 := by
      rw [← hlin, heq, sub_self, mul_zero]
    unfold outerModeAmplitude
    dsimp only
    rw [eq_div_iff hDn]
    linarith
  · intro hBn
    have hmul : Dn * Bn = -R₀ * an * gR₀ + (k : ℝ) * dRtilde₀ * aTilde * (Rtilde₀ / R₀) ^ k -
        (mu / nu) * R₀ * In *
          (an * dR₀ * (1 - nu / mu) - dRtilde₀ * aTilde * (Rtilde₀ / R₀) ^ k) := by
      rw [hBn]
      unfold outerModeAmplitude
      dsimp only
      exact mul_div_cancel₀ _ hDn
    have h0 : R₀ * (nu * (((k : ℝ) / R₀) * Bn * (R₀ ^ k + Rtilde₀ ^ (2 * k) / R₀ ^ k) -
        ((k : ℝ) * dRtilde₀ * aTilde / (nu * R₀)) * (Rtilde₀ / R₀) ^ k) -
        mu * (In * (Bn * (R₀ ^ k - Rtilde₀ ^ (2 * k) / R₀ ^ k) +
          (dRtilde₀ * aTilde / nu) * (Rtilde₀ / R₀) ^ k - an * dR₀ * (1 / nu - 1 / mu))) -
        (-an * gR₀)) = 0 := by
      rw [hlin, hmul, sub_self]
    have hres := (mul_eq_zero.mp h0).resolve_left hR₀.ne'
    exact sub_eq_zero.mp hres

/-- Explicit `2 × 2` mode stability matrix `Λ(t)` from Appendix A
(`ap: a`, `main.tex:1013-1067`). -/
def stabilityMatrixLambda (mu nu pBar R₀ Rtilde₀ dR₀ dRtilde₀ gR₀ : ℝ) (n : ℤ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let k := n.natAbs
  let In := besselLogDerivParam mu pBar R₀ n
  let Dn := modeDeterminant mu nu pBar R₀ Rtilde₀ n
  let S := R₀ ^ k + Rtilde₀ ^ (2 * k) / R₀ ^ k
  let Q := (Rtilde₀ / R₀) ^ k
  let F := gR₀ + (mu / nu) * In * dR₀ * (1 - nu / mu)
  let H := (k : ℝ) + (mu / nu) * R₀ * In
  !![(nu * (k : ℝ) / Dn) * S * F - dR₀ / R₀,
     -(nu * (k : ℝ) * dRtilde₀ / (R₀ * Dn)) * S * Q * H + ((k : ℝ) * dRtilde₀ / R₀) * Q;
     (2 * nu * (k : ℝ) * R₀ * Rtilde₀ ^ (k - 1 : ℤ) / Dn) * F,
     -(2 * nu * (k : ℝ) * dRtilde₀ * Rtilde₀ ^ (k - 1 : ℤ) / Dn) * Q * H +
       ((k : ℝ) - 1) * (dRtilde₀ / Rtilde₀)]

theorem stabilityMatrixLambda_def (mu nu pBar R₀ Rtilde₀ dR₀ dRtilde₀ gR₀ : ℝ) (n : ℤ) :
    stabilityMatrixLambda mu nu pBar R₀ Rtilde₀ dR₀ dRtilde₀ gR₀ n =
      let k := n.natAbs
      let In := besselLogDerivParam mu pBar R₀ n
      let Dn := modeDeterminant mu nu pBar R₀ Rtilde₀ n
      let S := R₀ ^ k + Rtilde₀ ^ (2 * k) / R₀ ^ k
      let Q := (Rtilde₀ / R₀) ^ k
      let F := gR₀ + (mu / nu) * In * dR₀ * (1 - nu / mu)
      let H := (k : ℝ) + (mu / nu) * R₀ * In
      !![(nu * (k : ℝ) / Dn) * S * F - dR₀ / R₀,
         -(nu * (k : ℝ) * dRtilde₀ / (R₀ * Dn)) * S * Q * H + ((k : ℝ) * dRtilde₀ / R₀) * Q;
         (2 * nu * (k : ℝ) * R₀ * Rtilde₀ ^ (k - 1 : ℤ) / Dn) * F,
         -(2 * nu * (k : ℝ) * dRtilde₀ * Rtilde₀ ^ (k - 1 : ℤ) / Dn) * Q * H +
           ((k : ℝ) - 1) * (dRtilde₀ / Rtilde₀)] := by
  unfold stabilityMatrixLambda; rfl

/-- Exact `2 × 2` linear ODE system `(ȧ_n, ȧ̃_n)ᵀ = Λ(t) (a_n, ã_n)ᵀ` (`eq: 2x2 an system` and
Appendix A `ap: a`): substituting `Bn = outerModeAmplitude ...` into the kinematic interface
evolution equations `ȧ_n = -ν ∂_r b_n(R₀⁺) - a_n Ṙ₀ / R₀` and
`ȧ̃_n = -ν ∂_r b_n(R̃₀⁻) - ã_n R̃̇₀ / R̃₀` produces the exact matrix entries of
`stabilityMatrixLambda`. -/
theorem mode_evolution_matrix_system {mu nu pBar R₀ Rtilde₀ dR₀ dRtilde₀ gR₀ : ℝ}
    (hmu : 0 < mu) (hnu : 0 < nu) (hpBar : 0 < pBar) (hR₀ : 0 < R₀) (hRt : R₀ < Rtilde₀)
    {n : ℤ} (hn : n ≠ 0) (an aTilde : ℝ) :
    let Bn := outerModeAmplitude mu nu pBar R₀ Rtilde₀ dR₀ dRtilde₀ gR₀ n an aTilde
    let da := -nu * outerFourierModeDeriv Rtilde₀ dRtilde₀ nu n Bn aTilde R₀ - an * (dR₀ / R₀)
    let daTilde := -nu * outerFourierModeDeriv Rtilde₀ dRtilde₀ nu n Bn aTilde Rtilde₀ -
      aTilde * (dRtilde₀ / Rtilde₀)
    let Λ := stabilityMatrixLambda mu nu pBar R₀ Rtilde₀ dR₀ dRtilde₀ gR₀ n
    da = Λ 0 0 * an + Λ 0 1 * aTilde ∧
    daTilde = Λ 1 0 * an + Λ 1 1 * aTilde := by
  intro Bn da daTilde Λ
  have hRt_pos : 0 < Rtilde₀ := lt_trans hR₀ hRt
  have hDn : modeDeterminant mu nu pBar R₀ Rtilde₀ n ≠ 0 :=
    (modeDeterminant_pos hmu hnu hpBar hR₀ hRt hn).ne'
  obtain ⟨_, _, hdbR, hdbRt⟩ :=
    outerFourierMode_solves_ode_and_slopes hnu.ne' hR₀.ne' hRt_pos.ne' n Bn aTilde
  refine ⟨?_, ?_⟩
  · dsimp only [da, Λ]
    rw [hdbR]
    dsimp only [Bn]
    unfold stabilityMatrixLambda outerModeAmplitude
    dsimp only
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one]
    field_simp [hnu.ne', hR₀.ne', hDn]
    ring
  · dsimp only [daTilde, Λ]
    rw [hdbRt]
    dsimp only [Bn]
    unfold stabilityMatrixLambda outerModeAmplitude
    dsimp only
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one]
    field_simp [hnu.ne', hRt_pos.ne', hDn]
    ring

end Papers.arxiv_2609_09043
