module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alvaro H. Salas, "Painlevé Integrability, Hamiltonian Structure and Exact Elliptic Reductions of a
Generalized Nonlinear Wave Equation", arXiv:2609.12006 (v1), https://arxiv.org/abs/2609.12006v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_12006/README.md. -/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Painlevé Degree Threshold, Leading Balances, and Resonance Sets

Local Weiss--Tabor--Carnevale (WTC) dominant-balance analysis, leading-order coefficient equations,
linearized Fuchsian resonance polynomials, and higher-degree fractional-branch obstructions for
polynomial generalized Korteweg--de Vries (pgKdV) equations `u_t + P_m(u) u_x + κ u_{xxx} = 0`.

## Main declarations

* **WTC dominant balance and principal pole orders**:
  * `Papers.arxiv_2609_12006.wtcDominantExponent`, `wtcDominantExponent_def`,
    `wtcDominantExponentReal`, `wtcDominantExponentReal_def`, `ratCast_wtcDominantExponent`:
    universal WTC leading exponent `p = -2 / m` over `ℚ` and `ℝ`.
  * `Papers.arxiv_2609_12006.hasDerivAt_rpow_branch`, `wtc_convection_branch_eq`,
    `wtc_dispersion_branch_eq`, `wtc_zpow_kdv_branch_eq`, `wtc_zpow_mkdv_branch_eq`: exact
    convection and third-order dispersion identities for power-law and Laurent pole branches.
  * `Papers.arxiv_2609_12006.wtc_dominant_exponent_eq`, `wtc_dominant_exponent_real_eq`,
    `wtc_dominant_exponent_neg`, `wtc_integer_pole_order_iff`, `wtc_neg_integer_pole_order_iff`:
    dominant-balance exponent identification and characterization `p ∈ ℤ_{<0} ↔ m ∈ {1, 2}`.
  * `Papers.arxiv_2609_12006.wtcLeadingBalanceEq`, `wtcLeadingBalanceEq_def`,
    `wtcLeadingBalanceEq_iff`, `wtc_leading_balance_iff`, `wtc_leading_coeff_kdv`,
    `wtc_leading_coeff_mkdv`: leading-coefficient balance equation and explicit formulas
    `u₀ = -12 κ φ_x^2 / a₁` (`m = 1`) and `u₀^2 = -6 κ φ_x^2 / a₂` (`m = 2`).
* **Resonance polynomials, linearization, and higher-degree obstruction**:
  * `Papers.arxiv_2609_12006.wtcResonancePoly`, `wtcResonancePoly_def`,
    `wtcResonancePoly_factor`, `eval_wtcResonancePoly`: WTC resonance polynomial and its universal
    factorization `κ (r + 1) (r + p - 2) (r + 2p - 2)`.
  * `Papers.arxiv_2609_12006.wtc_linearized_convection_deriv`,
    `wtc_linearized_dispersion_deriv`, `wtc_linearized_resonance_deriv`,
    `wtc_linearized_resonance_kruskal`: first-variation derivation of the resonance polynomial
    along `u₀ φ^p + ε u_r φ^{p+r}`.
  * `Papers.arxiv_2609_12006.wtc_resonance_poly_kdv`, `wtc_resonance_roots_kdv`,
    `wtc_resonance_poly_mkdv`, `wtc_resonance_roots_mkdv`: resonance sets `{-1, 4, 6}` (`m = 1`)
    and `{-1, 3, 4}` (`m = 2`).
  * `Papers.arxiv_2609_12006.wtc_obstruction_higher_degree`,
    `wtc_obstruction_higher_degree_real`, `wtc_cubic_exponent_noninteger`: strong WTC integer-pole
    obstruction `-1 < -2 / m < 0` for all `m ≥ 3` and the cubic case `p = -2 / 3`.

## Source correspondence

* `main.tex` (`arXiv:2609.12006v1`):
  * Section 3: `wtcDominantExponent`, `wtcDominantExponentReal`,
    `hasDerivAt_rpow_branch`, `wtc_convection_branch_eq`, `wtc_dispersion_branch_eq`,
    `wtc_dominant_exponent_eq`, `wtc_dominant_exponent_neg`, `wtc_integer_pole_order_iff`,
    `wtc_neg_integer_pole_order_iff`, `wtcLeadingBalanceEq`, `wtc_leading_balance_iff`,
    `wtc_leading_coeff_kdv`, `wtc_leading_coeff_mkdv`.
  * Section 3.1 (`\label{eq:respert}`, Proposition 3.2, Corollary 3.3) and Appendix A:
    `wtcResonancePoly`, `wtcResonancePoly_factor`, `wtc_linearized_convection_deriv`,
    `wtc_linearized_dispersion_deriv`, `wtc_linearized_resonance_deriv`,
    `wtc_linearized_resonance_kruskal`, `wtc_resonance_poly_kdv`, `wtc_resonance_roots_kdv`,
    `wtc_resonance_poly_mkdv`, `wtc_resonance_roots_mkdv`, `wtc_obstruction_higher_degree`,
    `wtc_cubic_exponent_noninteger`.
-/

public section

noncomputable section

open Filter Polynomial
open scoped ContDiff Topology

namespace Papers.arxiv_2609_12006

/-! ### 1. WTC Dominant Balance and Principal Pole Orders -/

section DominantExponent

/-- Universal WTC dominant-balance exponent `p = -2 / m` over `ℚ` for polynomial degree `m`. -/
def wtcDominantExponent (m : ℕ) : ℚ := -2 / (m : ℚ)

/-- Definitional expansion of `wtcDominantExponent`. -/
theorem wtcDominantExponent_def (m : ℕ) : wtcDominantExponent m = -2 / (m : ℚ) := by rfl

@[simp] theorem wtcDominantExponent_one : wtcDominantExponent 1 = -2 := by
  norm_num [wtcDominantExponent]

@[simp] theorem wtcDominantExponent_two : wtcDominantExponent 2 = -1 := by
  norm_num [wtcDominantExponent]

/-- Universal WTC dominant-balance exponent `p = -2 / m` over `ℝ` for polynomial degree `m`. -/
def wtcDominantExponentReal (m : ℕ) : ℝ := -2 / (m : ℝ)

/-- Definitional expansion of `wtcDominantExponentReal`. -/
theorem wtcDominantExponentReal_def (m : ℕ) : wtcDominantExponentReal m = -2 / (m : ℝ) := by rfl

@[simp] theorem wtcDominantExponentReal_one : wtcDominantExponentReal 1 = -2 := by
  norm_num [wtcDominantExponentReal]

@[simp] theorem wtcDominantExponentReal_two : wtcDominantExponentReal 2 = -1 := by
  norm_num [wtcDominantExponentReal]

@[simp, norm_cast] theorem ratCast_wtcDominantExponent (m : ℕ) :
    (wtcDominantExponent m : ℝ) = wtcDominantExponentReal m := by
  simp [wtcDominantExponent, wtcDominantExponentReal]

end DominantExponent

section BranchCalculus

/-- First spatial derivative of a real singular power-law branch `z ↦ u₀ * φ z ^ p` at a
noncharacteristic point where `0 < φ x`. -/
theorem hasDerivAt_rpow_branch {φ : ℝ → ℝ} {x : ℝ} (hφ : DifferentiableAt ℝ φ x)
    (hφ_pos : 0 < φ x) (u₀ p : ℝ) :
    HasDerivAt (fun z ↦ u₀ * φ z ^ p) (u₀ * p * φ x ^ (p - 1) * deriv φ x) x := by
  convert ((hφ.hasDerivAt).rpow_const (Or.inl hφ_pos.ne')).const_mul u₀ using 1
  ring

private lemma eventuallyEq_deriv_rpow_branch {φ : ℝ → ℝ} {x : ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hφ_pos : 0 < φ x) (q : ℝ) :
    deriv (fun z ↦ φ z ^ q) =ᶠ[𝓝 x] fun z ↦ q * (φ z ^ (q - 1) * deriv φ z) := by
  have h_ev_cd : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 φ z := hφ.eventually (by simp)
  have h_ev_pos : ∀ᶠ z in 𝓝 x, 0 < φ z := hφ.continuousAt.eventually (lt_mem_nhds hφ_pos)
  filter_upwards [h_ev_cd, h_ev_pos] with z hz_cd hz_pos
  have h1 := hasDerivAt_rpow_branch (hz_cd.differentiableAt (by norm_num)) hz_pos 1 q
  simpa [mul_assoc] using h1.deriv

private lemma second_deriv_rpow_branch {φ : ℝ → ℝ} {x : ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hφ_pos : 0 < φ x) (q : ℝ) :
    iteratedDeriv 2 (fun z ↦ φ z ^ q) x =
      q * (q - 1) * φ x ^ (q - 2) * deriv φ x ^ 2 +
        q * φ x ^ (q - 1) * iteratedDeriv 2 φ x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    (eventuallyEq_deriv_rpow_branch hφ hφ_pos q).deriv_eq, deriv_const_mul_field]
  have hφ1 : DifferentiableAt ℝ φ x := hφ.differentiableAt (by norm_num)
  have hpow : HasDerivAt (fun z ↦ φ z ^ (q - 1))
      ((q - 1) * φ x ^ (q - 2) * deriv φ x) x := by
    have hexp : q - 1 - 1 = q - 2 := by ring
    rw [← hexp]
    convert (hφ1.hasDerivAt).rpow_const (Or.inl hφ_pos.ne') using 1
    ring
  have hdφ : HasDerivAt (deriv φ) (iteratedDeriv 2 φ x) x := by
    have hd1 : ContDiffAt ℝ 1 (deriv φ) x := hφ.derivWithin (by norm_num)
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hd1.differentiableAt one_ne_zero).hasDerivAt
  have hmul : HasDerivAt (fun z ↦ φ z ^ (q - 1) * deriv φ z)
      (((q - 1) * φ x ^ (q - 2) * deriv φ x) * deriv φ x +
        φ x ^ (q - 1) * iteratedDeriv 2 φ x) x :=
    hpow.mul hdφ
  rw [hmul.deriv]
  ring

/-- Exact convection power-law identity for `a_m u^m u_x` evaluated along `u(z) = u₀ * φ z ^ p`
at a point where `0 < φ x`. -/
theorem wtc_convection_branch_eq {φ : ℝ → ℝ} {x : ℝ} (hφ : DifferentiableAt ℝ φ x)
    (hφ_pos : 0 < φ x) (a_m u₀ p : ℝ) (m : ℕ) :
    a_m * (u₀ * φ x ^ p) ^ m * deriv (fun z ↦ u₀ * φ z ^ p) x =
      a_m * u₀ ^ (m + 1) * p * deriv φ x * φ x ^ ((m + 1 : ℝ) * p - 1) := by
  rw [(hasDerivAt_rpow_branch hφ hφ_pos u₀ p).deriv, mul_pow,
    ← Real.rpow_natCast (φ x ^ p) m, ← Real.rpow_mul hφ_pos.le]
  have hrpow : φ x ^ (p * (m : ℝ)) * φ x ^ (p - 1) = φ x ^ ((m + 1 : ℝ) * p - 1) := by
    rw [← Real.rpow_add hφ_pos]
    congr 1
    ring
  calc a_m * (u₀ ^ m * φ x ^ (p * (m : ℝ))) * (u₀ * p * φ x ^ (p - 1) * deriv φ x)
      = a_m * u₀ ^ (m + 1) * p * deriv φ x * (φ x ^ (p * (m : ℝ)) * φ x ^ (p - 1)) := by ring
    _ = a_m * u₀ ^ (m + 1) * p * deriv φ x * φ x ^ ((m + 1 : ℝ) * p - 1) := by rw [hrpow]

/-- Exact third-order spatial dispersion formula for `∂_x^3 (u₀ * φ z ^ p)` at a `C^3` point `x`
with `0 < φ x`. -/
theorem wtc_dispersion_branch_eq {φ : ℝ → ℝ} {x : ℝ} (hφ : ContDiffAt ℝ 3 φ x)
    (hφ_pos : 0 < φ x) (u₀ p : ℝ) :
    iteratedDeriv 3 (fun z ↦ u₀ * φ z ^ p) x =
      u₀ * p * (p - 1) * (p - 2) * (deriv φ x) ^ 3 * φ x ^ (p - 3) +
        3 * u₀ * p * (p - 1) * deriv φ x * iteratedDeriv 2 φ x * φ x ^ (p - 2) +
        u₀ * p * iteratedDeriv 3 φ x * φ x ^ (p - 1) := by
  have hφ2 : ContDiffAt ℝ 2 φ x := hφ.of_le (by norm_num)
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_succ',
    (eventuallyEq_deriv_rpow_branch hφ2 hφ_pos p).iteratedDeriv_eq 2,
    iteratedDeriv_const_mul_field]
  have hg1 : ContDiffAt ℝ 2 (fun z ↦ φ z ^ (p - 1)) x := hφ2.rpow_const_of_ne hφ_pos.ne'
  have hg2 : ContDiffAt ℝ 2 (deriv φ) x := hφ.derivWithin (by norm_num)
  rw [iteratedDeriv_fun_mul hg1 hg2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat,
    iteratedDeriv_zero, iteratedDeriv_one, Nat.sub_zero, Nat.sub_self, Nat.reduceSub]
  have hd1 : deriv (fun z ↦ φ z ^ (p - 1)) x = (p - 1) * φ x ^ (p - 2) * deriv φ x := by
    have h1 := hasDerivAt_rpow_branch (hφ2.differentiableAt (by norm_num)) hφ_pos 1 (p - 1)
    have hexp : (p - 1) - 1 = p - 2 := by ring
    simpa [hexp] using h1.deriv
  have hd2 : iteratedDeriv 2 (fun z ↦ φ z ^ (p - 1)) x =
      (p - 1) * (p - 2) * φ x ^ (p - 3) * deriv φ x ^ 2 +
        (p - 1) * φ x ^ (p - 2) * iteratedDeriv 2 φ x := by
    have h2 := second_deriv_rpow_branch hφ2 hφ_pos (p - 1)
    have hexp1 : (p - 1) - 1 = p - 2 := by ring
    have hexp2 : (p - 1) - 2 = p - 3 := by ring
    simpa [hexp1, hexp2] using h2
  have hφ2' : deriv (deriv φ) x = iteratedDeriv 2 φ x := by
    rw [← iteratedDeriv_one (f := φ), ← iteratedDeriv_succ]
  have hφ3 : iteratedDeriv 2 (deriv φ) x = iteratedDeriv 3 φ x :=
    (congr_fun (iteratedDeriv_succ' (n := 2) (f := φ)) x).symm
  rw [hd1, hd2, hφ2', hφ3]
  ring

/-- Two-sided Laurent pole convection identity for the KdV sector (`m = 1`, `p = -2`): for any
`φ x ≠ 0` (either sign of `φ x`), `a₁ u u_x` along `u(z) = u₀ * φ z ^ (-2 : ℤ)` has singular order
`φ x ^ (-5 : ℤ)` matching `p - 3 = wtcDominantExponent 1 - 3`. -/
theorem wtc_zpow_kdv_branch_eq {φ : ℝ → ℝ} {x : ℝ} (hφ : DifferentiableAt ℝ φ x)
    (hφ_ne : φ x ≠ 0) (a₁ u₀ : ℝ) :
    a₁ * (u₀ * φ x ^ (-2 : ℤ)) * deriv (fun z ↦ u₀ * φ z ^ (-2 : ℤ)) x =
      a₁ * u₀ ^ 2 * (wtcDominantExponentReal 1) * deriv φ x * φ x ^ (-5 : ℤ) := by
  have hd : HasDerivAt (fun z ↦ u₀ * φ z ^ (-2 : ℤ))
      (u₀ * ((-2 : ℤ) * φ x ^ (-2 - 1 : ℤ) * deriv φ x)) x :=
    ((hasDerivAt_zpow (-2 : ℤ) (φ x) (Or.inl hφ_ne)).comp x hφ.hasDerivAt).const_mul u₀
  rw [hd.deriv, wtcDominantExponentReal_one]
  have hz : φ x ^ (-2 : ℤ) * φ x ^ (-3 : ℤ) = φ x ^ (-5 : ℤ) :=
    (zpow_add₀ hφ_ne (-2 : ℤ) (-3 : ℤ)).symm
  calc a₁ * (u₀ * φ x ^ (-2 : ℤ)) * (u₀ * ((-2 : ℤ) * φ x ^ (-2 - 1 : ℤ) * deriv φ x))
      = a₁ * u₀ ^ 2 * (-2 : ℝ) * deriv φ x * (φ x ^ (-2 : ℤ) * φ x ^ (-3 : ℤ)) := by
          norm_num; ring
    _ = a₁ * u₀ ^ 2 * (-2 : ℝ) * deriv φ x * φ x ^ (-5 : ℤ) := by rw [hz]

/-- Two-sided Laurent pole convection identity for the mKdV sector (`m = 2`, `p = -1`): for any
`φ x ≠ 0` (either sign of `φ x`), `a₂ u^2 u_x` along `u(z) = u₀ * φ z ^ (-1 : ℤ)` has singular
order `φ x ^ (-4 : ℤ)` matching `p - 3 = wtcDominantExponent 2 - 3`. -/
theorem wtc_zpow_mkdv_branch_eq {φ : ℝ → ℝ} {x : ℝ} (hφ : DifferentiableAt ℝ φ x)
    (hφ_ne : φ x ≠ 0) (a₂ u₀ : ℝ) :
    a₂ * (u₀ * φ x ^ (-1 : ℤ)) ^ 2 * deriv (fun z ↦ u₀ * φ z ^ (-1 : ℤ)) x =
      a₂ * u₀ ^ 3 * (wtcDominantExponentReal 2) * deriv φ x * φ x ^ (-4 : ℤ) := by
  have hd : HasDerivAt (fun z ↦ u₀ * φ z ^ (-1 : ℤ))
      (u₀ * ((-1 : ℤ) * φ x ^ (-1 - 1 : ℤ) * deriv φ x)) x :=
    ((hasDerivAt_zpow (-1 : ℤ) (φ x) (Or.inl hφ_ne)).comp x hφ.hasDerivAt).const_mul u₀
  rw [hd.deriv, wtcDominantExponentReal_two, mul_pow, ← zpow_natCast (φ x ^ (-1 : ℤ)) 2,
    ← zpow_mul]
  have hz : φ x ^ (-2 : ℤ) * φ x ^ (-2 : ℤ) = φ x ^ (-4 : ℤ) :=
    (zpow_add₀ hφ_ne (-2 : ℤ) (-2 : ℤ)).symm
  calc a₂ * (u₀ ^ 2 * φ x ^ ((-1 : ℤ) * (2 : ℕ))) *
        (u₀ * ((-1 : ℤ) * φ x ^ (-1 - 1 : ℤ) * deriv φ x))
      = a₂ * u₀ ^ 3 * (-1 : ℝ) * deriv φ x * (φ x ^ (-2 : ℤ) * φ x ^ (-2 : ℤ)) := by
          norm_num; ring
    _ = a₂ * u₀ ^ 3 * (-1 : ℝ) * deriv φ x * φ x ^ (-4 : ℤ) := by rw [hz]

end BranchCalculus

section TheoremThreeOne

/-- Dominant-balance exponent equality `((m : ℚ) + 1) * p - 1 = p - 3` holds if and only if
`p = wtcDominantExponent m` (`-2 / m`) whenever `1 ≤ m`. -/
theorem wtc_dominant_exponent_eq {m : ℕ} (hm : 1 ≤ m) (p : ℚ) :
    ((m : ℚ) + 1) * p - 1 = p - 3 ↔ p = wtcDominantExponent m := by
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [wtcDominantExponent_def, eq_div_iff hm_ne]
  constructor <;> intro h <;> linarith

/-- Real version of the dominant-balance exponent equality `((m : ℝ) + 1) * p - 1 = p - 3 ↔
p = wtcDominantExponentReal m` whenever `1 ≤ m`. -/
theorem wtc_dominant_exponent_real_eq {m : ℕ} (hm : 1 ≤ m) (p : ℝ) :
    ((m : ℝ) + 1) * p - 1 = p - 3 ↔ p = wtcDominantExponentReal m := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [wtcDominantExponentReal_def, eq_div_iff hm_ne]
  constructor <;> intro h <;> linarith

/-- For every polynomial degree `m ≥ 1`, the WTC dominant exponent `-2 / m` is strictly negative. -/
theorem wtc_dominant_exponent_neg {m : ℕ} (hm : 1 ≤ m) : wtcDominantExponent m < 0 := by
  rw [wtcDominantExponent_def]
  exact div_neg_of_neg_of_pos (by norm_num) (Nat.cast_pos.mpr (by omega))

/-- For `1 ≤ m`, the WTC dominant exponent `wtcDominantExponent m = -2 / m` is an integer if and
only if `m = 1` (giving `-2`) or `m = 2` (giving `-1`). -/
theorem wtc_integer_pole_order_iff {m : ℕ} (hm : 1 ≤ m) :
    (∃ n : ℤ, wtcDominantExponent m = (n : ℚ)) ↔ m = 1 ∨ m = 2 := by
  constructor
  · rintro ⟨n, hn⟩
    rw [wtcDominantExponent_def] at hn
    have hm_pos : (0 : ℚ) < m := Nat.cast_pos.mpr (by omega)
    have hprod : (n : ℚ) * m = -2 := ((div_eq_iff hm_pos.ne').mp hn).symm
    have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast hm
    have hn_ge : -2 ≤ n := by
      by_contra hlt
      have hn_le : (n : ℚ) ≤ -3 := by exact_mod_cast (by omega : n ≤ -3)
      nlinarith
    have hn_le : n ≤ -1 := by
      by_contra hlt
      have hn_ge0 : (0 : ℚ) ≤ n := by exact_mod_cast (by omega : 0 ≤ n)
      nlinarith
    rcases (by omega : n = -2 ∨ n = -1) with rfl | rfl
    · left
      push_cast at hprod
      have hm_eq : (m : ℚ) = 1 := by linarith
      exact_mod_cast hm_eq
    · right
      push_cast at hprod
      have hm_eq : (m : ℚ) = 2 := by linarith
      exact_mod_cast hm_eq
  · rintro (rfl | rfl)
    · exact ⟨-2, by norm_num⟩
    · exact ⟨-1, by norm_num⟩

/-- For `1 ≤ m`, `wtcDominantExponent m = -2 / m` is a negative integer (`ℤ_{<0}`) if and only
if `m = 1` or `m = 2`. -/
theorem wtc_neg_integer_pole_order_iff {m : ℕ} (hm : 1 ≤ m) :
    (∃ n : ℤ, n < 0 ∧ wtcDominantExponent m = (n : ℚ)) ↔ m = 1 ∨ m = 2 := by
  constructor
  · rintro ⟨n, -, hn⟩
    exact (wtc_integer_pole_order_iff hm).mp ⟨n, hn⟩
  · intro hm12
    obtain ⟨n, hn⟩ := (wtc_integer_pole_order_iff hm).mpr hm12
    have hneg : (n : ℚ) < 0 := hn ▸ wtc_dominant_exponent_neg hm
    exact ⟨n, Int.cast_lt_zero.mp hneg, hn⟩

end TheoremThreeOne

section LeadingBalance

/-- Leading-order WTC algebraic balance equation `a_m u₀^m + κ (p - 1) (p - 2) φ_x^2 = 0` for a
degree-`m` characteristic speed with top coefficient `a_m`. -/
def wtcLeadingBalanceEq {k : Type*} [CommRing k] (m : ℕ) (a_m κ φ_x u₀ p : k) : Prop :=
  a_m * u₀ ^ m + κ * (p - 1) * (p - 2) * φ_x ^ 2 = 0

/-- Definitional expansion of `wtcLeadingBalanceEq`. -/
theorem wtcLeadingBalanceEq_def {k : Type*} [CommRing k] (m : ℕ) (a_m κ φ_x u₀ p : k) :
    wtcLeadingBalanceEq m a_m κ φ_x u₀ p ↔
      a_m * u₀ ^ m + κ * (p - 1) * (p - 2) * φ_x ^ 2 = 0 := by
  exact Iff.rfl

@[simp] theorem wtcLeadingBalanceEq_iff {k : Type*} [CommRing k] (m : ℕ) (a_m κ φ_x u₀ p : k) :
    wtcLeadingBalanceEq m a_m κ φ_x u₀ p ↔
      a_m * u₀ ^ m + κ * (p - 1) * (p - 2) * φ_x ^ 2 = 0 := by
  exact Iff.rfl

/-- At the dominant balance exponent `((m : k) + 1) * p - 1 = p - 3` (`1 ≤ m`) with nonzero
`u₀` and `φ_x`, vanishing of the leading singular coefficient of `a_m u^m u_x + κ u_{xxx}` is
equivalent to `wtcLeadingBalanceEq m a_m κ φ_x u₀ p`. -/
theorem wtc_leading_balance_iff {k : Type*} [Field k] [CharZero k] {m : ℕ} (hm : 1 ≤ m)
    {a_m κ φ_x u₀ p : k} (hp : ((m : k) + 1) * p - 1 = p - 3) (hu₀ : u₀ ≠ 0) (hφ_x : φ_x ≠ 0) :
    a_m * u₀ ^ (m + 1) * p * φ_x + κ * u₀ * p * (p - 1) * (p - 2) * φ_x ^ 3 = 0 ↔
      wtcLeadingBalanceEq m a_m κ φ_x u₀ p := by
  have hm_ne : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hp' := hp
    rw [hp0, mul_zero, zero_sub, zero_sub] at hp'
    exact (by norm_num : (-1 : k) ≠ -3) hp'
  have hfac : a_m * u₀ ^ (m + 1) * p * φ_x + κ * u₀ * p * (p - 1) * (p - 2) * φ_x ^ 3 =
      (u₀ * p * φ_x) * (a_m * u₀ ^ m + κ * (p - 1) * (p - 2) * φ_x ^ 2) := by
    ring
  rw [wtcLeadingBalanceEq_iff, hfac, mul_eq_zero]
  simp [hu₀, hp_ne, hφ_x]

/-- Explicit leading-branch coefficient `u₀ = -12 κ φ_x^2 / a₁` in the quadratic-flux (`m = 1`,
`p = -2`) KdV sector when `a₁ ≠ 0`. -/
theorem wtc_leading_coeff_kdv {k : Type*} [Field k] {a₁ : k} (ha₁ : a₁ ≠ 0) (κ φ_x u₀ : k) :
    wtcLeadingBalanceEq 1 a₁ κ φ_x u₀ (-2) ↔ u₀ = -12 * κ * φ_x ^ 2 / a₁ := by
  rw [wtcLeadingBalanceEq_iff, eq_div_iff ha₁]
  have h1 : a₁ * u₀ ^ 1 + κ * (-2 - 1) * (-2 - 2) * φ_x ^ 2 = a₁ * u₀ + 12 * κ * φ_x ^ 2 := by
    ring
  rw [h1]
  constructor <;> intro h
  · linear_combination h
  · linear_combination h

/-- Explicit leading-branch square `u₀^2 = -6 κ φ_x^2 / a₂` in the cubic-flux (`m = 2`,
`p = -1`) modified KdV sector when `a₂ ≠ 0`. -/
theorem wtc_leading_coeff_mkdv {k : Type*} [Field k] {a₂ : k} (ha₂ : a₂ ≠ 0) (κ φ_x u₀ : k) :
    wtcLeadingBalanceEq 2 a₂ κ φ_x u₀ (-1) ↔ u₀ ^ 2 = -6 * κ * φ_x ^ 2 / a₂ := by
  rw [wtcLeadingBalanceEq_iff, eq_div_iff ha₂]
  have h1 : a₂ * u₀ ^ 2 + κ * (-1 - 1) * (-1 - 2) * φ_x ^ 2 =
      a₂ * u₀ ^ 2 + 6 * κ * φ_x ^ 2 := by
    ring
  rw [h1]
  constructor <;> intro h
  · linear_combination h
  · linear_combination h

end LeadingBalance

/-! ### 2. Resonance Polynomials, Linearization, and Higher-Degree Obstruction -/

section ResonancePolynomials

section CommRing

variable {k : Type*} [CommRing k]

/-- WTC resonance polynomial `κ (X + p - 2) ((X + p)(X + p - 1) - (p - 1)(p - 2))` governing
linearized perturbations `u_r φ^{p + r}` around the leading singular branch. -/
def wtcResonancePoly (κ p : k) : Polynomial k :=
  C κ * (X + C (p - 2)) * ((X + C p) * (X + C (p - 1)) - C ((p - 1) * (p - 2)))

/-- Definitional expansion of `wtcResonancePoly`. -/
theorem wtcResonancePoly_def (κ p : k) :
    wtcResonancePoly κ p =
      C κ * (X + C (p - 2)) * ((X + C p) * (X + C (p - 1)) - C ((p - 1) * (p - 2))) := by
  rfl

/-- Universal three-root factorization `κ (X + 1) (X + p - 2) (X + 2p - 2)` of
`wtcResonancePoly κ p`. -/
theorem wtcResonancePoly_factor (κ p : k) :
    wtcResonancePoly κ p = C κ * (X + 1) * (X + C (p - 2)) * (X + C (2 * p - 2)) := by
  rw [wtcResonancePoly_def]
  simp only [map_sub, map_mul, map_one, map_ofNat]
  ring

@[simp] theorem eval_wtcResonancePoly (κ p r : k) :
    (wtcResonancePoly κ p).eval r = κ * (r + 1) * (r + (p - 2)) * (r + (2 * p - 2)) := by
  rw [wtcResonancePoly_factor]
  simp only [eval_mul, eval_add, eval_C, eval_X, eval_one]

/-- Specialized resonance polynomial `κ (X + 1)(X - 4)(X - 6)` for the KdV sector (`p = -2`). -/
theorem wtc_resonance_poly_kdv (κ : k) :
    wtcResonancePoly κ (-2) = C κ * (X + 1) * (X - 4) * (X - 6) := by
  rw [wtcResonancePoly_factor]
  simp only [sub_eq_add_neg, map_add, map_neg, map_mul, map_ofNat]
  ring

/-- Specialized resonance polynomial `κ (X + 1)(X - 3)(X - 4)` for the mKdV sector (`p = -1`). -/
theorem wtc_resonance_poly_mkdv (κ : k) :
    wtcResonancePoly κ (-1) = C κ * (X + 1) * (X - 3) * (X - 4) := by
  rw [wtcResonancePoly_factor]
  simp only [sub_eq_add_neg, map_add, map_neg, map_mul, map_one, map_ofNat]
  ring

end CommRing

section IsDomain

variable {k : Type*} [CommRing k] [IsDomain k]

/-- For `κ ≠ 0`, the WTC resonances of the KdV sector (`p = -2`) are `{-1, 4, 6}`. -/
theorem wtc_resonance_roots_kdv {κ : k} (hκ : κ ≠ 0) (r : k) :
    (wtcResonancePoly κ (-2)).IsRoot r ↔ r = -1 ∨ r = 4 ∨ r = 6 := by
  rw [IsRoot.def, wtc_resonance_poly_kdv]
  simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one, eval_ofNat, mul_eq_zero, hκ,
    false_or, add_eq_zero_iff_eq_neg, sub_eq_zero, or_assoc]

/-- For `κ ≠ 0`, the WTC resonances of the mKdV sector (`p = -1`) are `{-1, 3, 4}`. -/
theorem wtc_resonance_roots_mkdv {κ : k} (hκ : κ ≠ 0) (r : k) :
    (wtcResonancePoly κ (-1)).IsRoot r ↔ r = -1 ∨ r = 3 ∨ r = 4 := by
  rw [IsRoot.def, wtc_resonance_poly_mkdv]
  simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one, eval_ofNat, mul_eq_zero, hκ,
    false_or, add_eq_zero_iff_eq_neg, sub_eq_zero, or_assoc]

end IsDomain

section LinearizedResonance

/-- First-order `ε`-derivative at `ε = 0` of the nonlinear convection term
`a_m u_ε(x, ε)^m ∂_x u_ε(x, ε)` along `u_ε z ε = u₀ * φ z ^ p + ε * u_r * φ z ^ (p + r)`. -/
theorem wtc_linearized_convection_deriv {φ : ℝ → ℝ} {x : ℝ} (hφ : DifferentiableAt ℝ φ x)
    (hφ_pos : 0 < φ x) (a_m u₀ u_r p r : ℝ) (m : ℕ) :
    let u_ε : ℝ → ℝ → ℝ := fun z ε ↦ u₀ * φ z ^ p + ε * u_r * φ z ^ (p + r)
    HasDerivAt (fun ε ↦ a_m * (u_ε x ε) ^ m * deriv (fun z ↦ u_ε z ε) x)
      (a_m * u₀ ^ m * u_r * ((m + 1 : ℝ) * p + r) * deriv φ x *
        φ x ^ ((m + 1 : ℝ) * p + r - 1)) 0 := by
  intro u_ε
  have h1 := hasDerivAt_rpow_branch hφ hφ_pos u₀ p
  have h2 := hasDerivAt_rpow_branch hφ hφ_pos u_r (p + r)
  have hdx : ∀ ε : ℝ, deriv (fun z ↦ u_ε z ε) x =
      u₀ * p * φ x ^ (p - 1) * deriv φ x +
        ε * (u_r * (p + r) * φ x ^ (p + r - 1) * deriv φ x) := fun ε ↦ by
    have heq : (fun z ↦ u_ε z ε) = fun z ↦ u₀ * φ z ^ p + ε * (u_r * φ z ^ (p + r)) :=
      funext fun z ↦ by dsimp only [u_ε]; ring
    rw [heq]
    exact (h1.add (h2.const_mul ε)).deriv
  simp_rw [hdx]
  have hu_val : HasDerivAt (fun ε ↦ u_ε x ε) (u_r * φ x ^ (p + r)) 0 := by
    have heq : (fun ε ↦ u_ε x ε) = fun ε ↦ u₀ * φ x ^ p + ε * (u_r * φ x ^ (p + r)) :=
      funext fun ε ↦ by dsimp only [u_ε]; ring
    rw [heq]
    simpa using ((hasDerivAt_id 0).mul_const (u_r * φ x ^ (p + r))).const_add (u₀ * φ x ^ p)
  have hu_dx : HasDerivAt
      (fun ε ↦ u₀ * p * φ x ^ (p - 1) * deriv φ x +
        ε * (u_r * (p + r) * φ x ^ (p + r - 1) * deriv φ x))
      (u_r * (p + r) * φ x ^ (p + r - 1) * deriv φ x) 0 := by
    simpa using ((hasDerivAt_id 0).mul_const
      (u_r * (p + r) * φ x ^ (p + r - 1) * deriv φ x)).const_add
        (u₀ * p * φ x ^ (p - 1) * deriv φ x)
  have htot := ((hu_val.pow m).const_mul a_m).mul hu_dx
  convert htot using 1
  rcases m with _ | m
  · simp [u_ε]
    ring
  · have hu0 : u_ε x 0 = u₀ * φ x ^ p := by simp [u_ε]
    simp only [Pi.pow_apply, hu0]
    rw [Nat.add_sub_cancel, mul_pow, mul_pow,
      ← Real.rpow_natCast (φ x ^ p) m, ← Real.rpow_natCast (φ x ^ p) (m + 1),
      ← Real.rpow_mul hφ_pos.le, ← Real.rpow_mul hφ_pos.le]
    have hr1 : φ x ^ (p * (m : ℝ)) * φ x ^ (p + r) * φ x ^ (p - 1) =
        φ x ^ (((m + 1 : ℕ) + 1 : ℝ) * p + r - 1) := by
      rw [← Real.rpow_add hφ_pos, ← Real.rpow_add hφ_pos]
      congr 1
      push_cast
      ring
    have hr2 : φ x ^ (p * ((m + 1 : ℕ) : ℝ)) * φ x ^ (p + r - 1) =
        φ x ^ (((m + 1 : ℕ) + 1 : ℝ) * p + r - 1) := by
      rw [← Real.rpow_add hφ_pos]
      congr 1
      push_cast
      ring
    calc a_m * u₀ ^ (m + 1) * u_r * (((m + 1 : ℕ) + 1 : ℝ) * p + r) * deriv φ x *
          φ x ^ (((m + 1 : ℕ) + 1 : ℝ) * p + r - 1)
        = a_m * (((m + 1 : ℕ) : ℝ) * u₀ ^ (m + 1) * u_r * p * deriv φ x *
            (φ x ^ (p * (m : ℝ)) * φ x ^ (p + r) * φ x ^ (p - 1))) +
          a_m * u₀ ^ (m + 1) * u_r * (p + r) * deriv φ x *
            (φ x ^ (p * ((m + 1 : ℕ) : ℝ)) * φ x ^ (p + r - 1)) := by
              rw [hr1, hr2]; push_cast; ring
      _ = a_m * (((m + 1 : ℕ) : ℝ) * (u₀ ^ m * φ x ^ (p * (m : ℝ))) *
            (u_r * φ x ^ (p + r))) * (u₀ * p * φ x ^ (p - 1) * deriv φ x +
            0 * (u_r * (p + r) * φ x ^ (p + r - 1) * deriv φ x)) +
          a_m * (u₀ ^ (m + 1) * φ x ^ (p * ((m + 1 : ℕ) : ℝ))) *
            (u_r * (p + r) * φ x ^ (p + r - 1) * deriv φ x) := by
              ring

/-- First-order `ε`-derivative at `ε = 0` of the third-order dispersion term
`κ ∂_x^3 u_ε(x, ε)` along `u_ε z ε = u₀ * φ z ^ p + ε * u_r * φ z ^ (p + r)`. -/
theorem wtc_linearized_dispersion_deriv {φ : ℝ → ℝ} {x : ℝ} (hφ : ContDiffAt ℝ 3 φ x)
    (hφ_pos : 0 < φ x) (κ u₀ u_r p r : ℝ) :
    let u_ε : ℝ → ℝ → ℝ := fun z ε ↦ u₀ * φ z ^ p + ε * u_r * φ z ^ (p + r)
    HasDerivAt (fun ε ↦ κ * iteratedDeriv 3 (fun z ↦ u_ε z ε) x)
      (κ * u_r * iteratedDeriv 3 (fun z ↦ φ z ^ (p + r)) x) 0 := by
  intro u_ε
  have hf1 : ContDiffAt ℝ 3 (fun z ↦ u₀ * φ z ^ p) x :=
    contDiffAt_const.mul (hφ.rpow_const_of_ne hφ_pos.ne')
  have hf2 : ContDiffAt ℝ 3 (fun z ↦ u_r * φ z ^ (p + r)) x :=
    contDiffAt_const.mul (hφ.rpow_const_of_ne hφ_pos.ne')
  have hdisp : ∀ ε : ℝ, κ * iteratedDeriv 3 (fun z ↦ u_ε z ε) x =
      κ * iteratedDeriv 3 (fun z ↦ u₀ * φ z ^ p) x +
        ε * (κ * u_r * iteratedDeriv 3 (fun z ↦ φ z ^ (p + r)) x) := fun ε ↦ by
    have heq : (fun z ↦ u_ε z ε) =
        (fun z ↦ u₀ * φ z ^ p) + (fun z ↦ ε * (u_r * φ z ^ (p + r))) :=
      funext fun z ↦ by simp only [u_ε, Pi.add_apply]; ring
    rw [heq, iteratedDeriv_add hf1 (contDiffAt_const.mul hf2),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field]
    ring
  simp_rw [hdisp]
  simpa using ((hasDerivAt_id 0).mul_const
    (κ * u_r * iteratedDeriv 3 (fun z ↦ φ z ^ (p + r)) x)).const_add
      (κ * iteratedDeriv 3 (fun z ↦ u₀ * φ z ^ p) x)

/-- Complete first-order `ε`-derivative at `ε = 0` of the dominant WTC operator
`a_m u_ε^m ∂_x u_ε + κ ∂_x^3 u_ε` along `u_ε z ε = u₀ * φ z ^ p + ε * u_r * φ z ^ (p + r)`.
At the dominant balance `((m : ℝ) + 1) * p - 1 = p - 3` and `wtcLeadingBalanceEq`, the leading
`φ x ^ (p + r - 3)` coefficient is `(wtcResonancePoly κ p).eval r`. -/
theorem wtc_linearized_resonance_deriv {φ : ℝ → ℝ} {x : ℝ} (hφ : ContDiffAt ℝ 3 φ x)
    (hφ_pos : 0 < φ x) {m : ℕ} {a_m κ u₀ p : ℝ}
    (hp : ((m : ℝ) + 1) * p - 1 = p - 3)
    (hbal : wtcLeadingBalanceEq m a_m κ (deriv φ x) u₀ p) (u_r r : ℝ) :
    let u_ε : ℝ → ℝ → ℝ := fun z ε ↦ u₀ * φ z ^ p + ε * u_r * φ z ^ (p + r)
    HasDerivAt
      (fun ε ↦ a_m * (u_ε x ε) ^ m * deriv (fun z ↦ u_ε z ε) x +
        κ * iteratedDeriv 3 (fun z ↦ u_ε z ε) x)
      ((wtcResonancePoly κ p).eval r * u_r * (deriv φ x) ^ 3 * φ x ^ (p + r - 3) +
        3 * κ * (p + r) * (p + r - 1) * u_r * deriv φ x * iteratedDeriv 2 φ x *
          φ x ^ (p + r - 2) +
        κ * (p + r) * u_r * iteratedDeriv 3 φ x * φ x ^ (p + r - 1)) 0 := by
  intro u_ε
  have hconv := wtc_linearized_convection_deriv (hφ.differentiableAt (by norm_num)) hφ_pos
    a_m u₀ u_r p r m
  have hdisp := wtc_linearized_dispersion_deriv hφ hφ_pos κ u₀ u_r p r
  have hbranch := wtc_dispersion_branch_eq hφ hφ_pos 1 (p + r)
  simp only [one_mul] at hbranch
  have hsum := hconv.add hdisp
  convert hsum using 1
  rw [hbranch, eval_wtcResonancePoly]
  have hexp1 : ((m : ℝ) + 1) * p + r - 1 = p + r - 3 := by linear_combination hp
  have hexp2 : ((m : ℝ) + 1) * p + r = r + (p - 2) := by linear_combination hp
  have ham : a_m * u₀ ^ m = -κ * (p - 1) * (p - 2) * (deriv φ x) ^ 2 := by
    linear_combination (wtcLeadingBalanceEq_iff m a_m κ (deriv φ x) u₀ p).mp hbal
  rw [hexp1, hexp2, ham]
  ring

/-- Kruskal-gauge (`φ z = z - x₀`, so `φ_x = 1` and `φ_{xx} = φ_{xxx} = 0`) specialization of
`wtc_linearized_resonance_deriv`, showing that the `ε`-derivative at `0` equals
`(wtcResonancePoly κ p).eval r * u_r * (x - x₀) ^ (p + r - 3)`. -/
theorem wtc_linearized_resonance_kruskal {x x₀ : ℝ} (hx : x₀ < x) {m : ℕ} {a_m κ u₀ p : ℝ}
    (hp : ((m : ℝ) + 1) * p - 1 = p - 3)
    (hbal : wtcLeadingBalanceEq m a_m κ 1 u₀ p) (u_r r : ℝ) :
    let φ : ℝ → ℝ := fun z ↦ z - x₀
    let u_ε : ℝ → ℝ → ℝ := fun z ε ↦ u₀ * φ z ^ p + ε * u_r * φ z ^ (p + r)
    HasDerivAt
      (fun ε ↦ a_m * (u_ε x ε) ^ m * deriv (fun z ↦ u_ε z ε) x +
        κ * iteratedDeriv 3 (fun z ↦ u_ε z ε) x)
      ((wtcResonancePoly κ p).eval r * u_r * (x - x₀) ^ (p + r - 3)) 0 := by
  intro φ u_ε
  have hφ : ContDiffAt ℝ 3 φ x := (contDiff_id.sub contDiff_const).contDiffAt
  have hφ_pos : 0 < φ x := sub_pos.mpr hx
  have hd1 : deriv φ x = 1 := by
    simp [φ]
  have hd2 : iteratedDeriv 2 φ x = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hconst : deriv φ = fun _ ↦ (1 : ℝ) := funext fun z ↦ by
      simp [φ]
    rw [hconst, deriv_const]
  have hd3 : iteratedDeriv 3 φ x = 0 := by
    rw [iteratedDeriv_succ]
    have hconst : iteratedDeriv 2 φ = fun _ ↦ (0 : ℝ) := funext fun z ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hc : deriv φ = fun _ ↦ (1 : ℝ) := funext fun w ↦ by
        simp [φ]
      rw [hc, deriv_const]
    rw [hconst, deriv_const]
  have hbal' : wtcLeadingBalanceEq m a_m κ (deriv φ x) u₀ p := by simpa [hd1] using hbal
  have hres := wtc_linearized_resonance_deriv hφ hφ_pos hp hbal' u_r r
  convert hres using 1
  simp [φ, hd1, hd2, hd3]

end LinearizedResonance

section Obstruction

/-- Strong WTC pole obstruction: for every polynomial degree `m ≥ 3`, the universal dominant
exponent `wtcDominantExponent m = -2 / m` satisfies `-1 < -2 / m < 0` and is therefore never an
integer. -/
theorem wtc_obstruction_higher_degree {m : ℕ} (hm : 3 ≤ m) :
    (¬ ∃ n : ℤ, wtcDominantExponent m = (n : ℚ)) ∧
      (-1 < wtcDominantExponent m ∧ wtcDominantExponent m < 0) := by
  have hm_pos : (0 : ℚ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge3 : (3 : ℚ) ≤ m := by exact_mod_cast hm
  have hgt : -1 < wtcDominantExponent m := by
    rw [wtcDominantExponent_def, lt_div_iff₀ hm_pos]
    linarith
  have hlt : wtcDominantExponent m < 0 := wtc_dominant_exponent_neg (by omega)
  refine ⟨?_, hgt, hlt⟩
  rintro ⟨n, hn⟩
  rw [hn] at hgt hlt
  have hn_gt : (-1 : ℤ) < n := by exact_mod_cast hgt
  have hn_lt : n < (0 : ℤ) := by exact_mod_cast hlt
  omega

/-- Real version of the strong WTC pole obstruction for every polynomial degree `m ≥ 3`. -/
theorem wtc_obstruction_higher_degree_real {m : ℕ} (hm : 3 ≤ m) :
    (¬ ∃ n : ℤ, wtcDominantExponentReal m = (n : ℝ)) ∧
      (-1 < wtcDominantExponentReal m ∧ wtcDominantExponentReal m < 0) := by
  obtain ⟨_, hgt, hlt⟩ := wtc_obstruction_higher_degree hm
  have hgt' : -1 < wtcDominantExponentReal m := by
    rw [← ratCast_wtcDominantExponent]
    exact_mod_cast hgt
  have hlt' : wtcDominantExponentReal m < 0 := by
    rw [← ratCast_wtcDominantExponent]
    exact_mod_cast hlt
  refine ⟨?_, hgt', hlt'⟩
  rintro ⟨n, hn⟩
  rw [hn] at hgt' hlt'
  have hn_gt : (-1 : ℤ) < n := by exact_mod_cast hgt'
  have hn_lt : n < (0 : ℤ) := by exact_mod_cast hlt'
  omega

/-- First genuinely cubic characteristic speed (`m = 3`) has dominant exponent `-2 / 3`, which is
non-integer and produces an algebraic branch point rather than a Laurent pole. -/
theorem wtc_cubic_exponent_noninteger :
    wtcDominantExponent 3 = -2 / 3 ∧ ¬ ∃ n : ℤ, wtcDominantExponent 3 = (n : ℚ) :=
  ⟨by norm_num [wtcDominantExponent], (wtc_obstruction_higher_degree le_rfl).1⟩

end Obstruction

end ResonancePolynomials

end Papers.arxiv_2609_12006
