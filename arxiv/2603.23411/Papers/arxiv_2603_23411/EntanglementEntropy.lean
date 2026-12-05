module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing-Sheng Lin, Tai-Hua Heng, "Deformation
   quantization for systems with second-class constraints in deformed fermionic phase space",
   arXiv:2603.23411, https://arxiv.org/abs/2603.23411, DOI:
   https://doi.org/10.1142/S0217732322501073. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2603_23411.TwoFermionicOscillators

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Entanglement Entropy of Fermionic Oscillators in Deformed NAC Space

This module formalizes Section 4 (`\label{sec4}`, Eqs. (41)–(57)) of Bing-Sheng Lin and Tai-Hua
Heng, *Deformation quantization for systems with second-class constraints in deformed fermionic
phase space* (`arXiv:2603.23411`), and connects it to the Hilbert-space operator formalism of
Section 5 (`OperatorFormalism.lean`), under standard Lean axioms:

1. **Quantum Rényi and von Neumann entropies of total Wigner states (Eqs. (41)–(43))**:
   - Using iterated Moyal star powers `nacStarPow`, we define the phase-space quantum Rényi
     entropy `S_α(W) = (1 / (1 - α)) ln Tr(W_*^α)` and prove `S_n(W_{ij}) = 0` for all `n ≥ 2`
     as well as the exact star-logarithm vanishing `W_{ij} * (1 - W_{ij})_*^n = 0` for all `n ≥ 1`,
     confirming that every energy eigenstate `W_{ij}` is pure (`S_1(W_{ij}) = 0`).
2. **Reduced Wigner functions via partial Berezin–Hodge trace (Eqs. (44)–(45))**:
   - Defining the 2D Hodge duals `hodgeStar2_13` and `hodgeStar2_24`, we compute the reduced-state
     Wigner functions `W_{ij}^{(1)}(θ_1, θ_3)` and `W_{ij}^{(2)}(θ_2, θ_4)` for all four
     eigenstates `W_{++}, W_{--}, W_{+-}, W_{-+}`.
3. **Reduced star-eigenfunctions, quasi-probability eigenvalues, and partial entanglement
   entropies (Eqs. (46)–(50))**:
   - We construct the complete orthogonal star-idempotents `f_1, f_2 = 1/2 ∓ (i / ħ) θ_1 θ_3`,
     derive the star-eigenvalue equations `W_{ij}^{(1)} * f_k = p_k f_k`, verify the
     quasi-probability bounds `p_1 ≥ 1`, `p_2 ≤ 0` for `W_{++}, W_{--}` and `0 ≤ q_2 ≤ q_1 ≤ 1`
     for `W_{+-}, W_{-+}`, and derive the closed-form partial entanglement entropies `E_p(W_{ij})`
     (Eqs. (49)–(50)), proving exact agreement with the Hilbert-space density-matrix entanglement
     entropy of Section 5.
4. **Specializations and monotonicity in the non-anticommutativity parameter (Eqs. (51)–(52))**:
   - We prove the closed formulas for `c = d` (Eq. (51)), `c = -d` (Eq. (52), where
     `E_p(W_{+-}) = E_p(W_{-+}) = ln 2` is maximally entangled for every `|c| < ħ`), and the
     undeformed commutative limit `c = d = 0` (`E_p(W_{++}) = 0`, `E_p(W_{+-}) = ln 2`), as well
     as strict monotonicity of `E_p(W_{++})` and strict anti-monotonicity of `E_p(W_{+-})` in `|c|`
     when `c = d`.

## Main declarations

- `Papers.arxiv_2603_23411.nacStarPow`, `Papers.arxiv_2603_23411.quantumRenyiEntropy`,
  `Papers.arxiv_2603_23411.quantumRenyiEntropyNat`,
  `Papers.arxiv_2603_23411.quantumRenyiEntropyNat_totalWigner_eq_zero`,
  `Papers.arxiv_2603_23411.totalWigner_star_one_sub_pow_eq_zero`: phase-space quantum Rényi
  entropy and purity of `W_{ij}`.
- `Papers.arxiv_2603_23411.hodgeStar2_13`, `Papers.arxiv_2603_23411.hodgeStar2_24`,
  `Papers.arxiv_2603_23411.reducedWigner1`, `Papers.arxiv_2603_23411.reducedWigner2`,
  `Papers.arxiv_2603_23411.reducedWigner1_pp`, `Papers.arxiv_2603_23411.reducedWigner2_pp`:
  reduced-state Wigner functions on `(θ_1, θ_3)` and `(θ_2, θ_4)`.
- `Papers.arxiv_2603_23411.reducedEigenfunc1`, `Papers.arxiv_2603_23411.reducedEigenfunc2`,
  `Papers.arxiv_2603_23411.reducedWigner1_pp_star_f1`,
  `Papers.arxiv_2603_23411.reducedWigner1_pp_star_f2`,
  `Papers.arxiv_2603_23411.reducedEigenvalDiff1`,
  `Papers.arxiv_2603_23411.reducedEigenvalDiff2`,
  `Papers.arxiv_2603_23411.partialEntanglementEntropy`: reduced star-eigenfunctions,
  eigenvalues, and partial entanglement entropies.
- `Papers.arxiv_2603_23411.partialEntanglementEntropy_pp_eq_cd`,
  `Papers.arxiv_2603_23411.partialEntanglementEntropy_pm_eq_cd`,
  `Papers.arxiv_2603_23411.partialEntanglementEntropy_pp_eq_neg_cd`,
  `Papers.arxiv_2603_23411.partialEntanglementEntropy_pm_eq_neg_cd`,
  `Papers.arxiv_2603_23411.partialEntanglementEntropy_pp_cd_strictMono`,
  `Papers.arxiv_2603_23411.partialEntanglementEntropy_pm_cd_strictAnti`: equal/opposite
  deformation specializations, commutative limit, and monotonicity in `|c|`.

## Source correspondence

- `DeformNAC.tex`, Section 4:
  - Quantum Rényi and von Neumann entropies and purity of `W_{ij}`: Eqs. (41)–(43),
    lines 545–562.
  - Reduced Wigner functions `W_{++}^{(1)}` and `W_{++}^{(2)}`: Eqs. (44)–(45), lines 565–574.
  - Absolute-value quasi-probability entropy, star-eigenfunctions `f_1, f_2`, and star-eigenvalues
    `p_1, p_2`: Eqs. (46)–(48), lines 579–606.
  - Partial entanglement entropies `E_p(W_{++}) = E_p(W_{--})` and `E_p(W_{+-}) = E_p(W_{-+})`:
    Eqs. (49)–(50), lines 607–624.
  - Special cases `c = d`, `c = -d`, `c = d = 0`, and monotonicity in `|c|`: Eqs. (51)–(52),
    lines 627–669.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_23411

/-! ### 1. Quantum Rényi and von Neumann entropies of pure states (Eqs. (41)–(43)) -/

section PhaseSpaceEntropies

/-- Iterated Moyal star power `W_*^n` on `ExteriorAlgebra ℂ (Fin 4 → ℂ)`. -/
noncomputable def nacStarPow (ħ c d : ℂ) (W : ExteriorAlgebra ℂ (Fin 4 → ℂ)) :
    ℕ → ExteriorAlgebra ℂ (Fin 4 → ℂ)
  | 0 => 1
  | n + 1 => nacStar ħ c d (nacStarPow ħ c d W n) W

/-- For an idempotent element `W * W = W`, every positive star power satisfies `W_*^n = W`. -/
theorem nacStarPow_idem {ħ c d : ℂ} {W : ExteriorAlgebra ℂ (Fin 4 → ℂ)}
    (hidem : nacStar ħ c d W W = W) :
    ∀ {n : ℕ}, 1 ≤ n → nacStarPow ħ c d W n = W
  | 1, _ => by simp [nacStarPow, one_nacStar]
  | n + 2, _ => by
    rw [nacStarPow, nacStarPow_idem hidem (Nat.succ_le_succ (Nat.zero_le n)), hidem]

/-- Phase-space quantum Rényi entropy `S_α(W) = (1 / (1 - α)) ln Re(Tr(W_*^α))` (Eq. (41)). -/
noncomputable def quantumRenyiEntropy (α : ℝ) (ħ : ℂ)
    (W_pow_alpha : ExteriorAlgebra ℂ (Fin 4 → ℂ)) : ℝ :=
  (1 / (1 - α)) * Real.log (nacTrace4 ħ W_pow_alpha).re

/-- Integer-order phase-space quantum Rényi entropy `S_n(W)` for `n : ℕ`. -/
noncomputable def quantumRenyiEntropyNat (n : ℕ) (ħ c d : ℝ)
    (W : ExteriorAlgebra ℂ (Fin 4 → ℂ)) : ℝ :=
  quantumRenyiEntropy (n : ℝ) (ħ : ℂ) (nacStarPow (ħ : ℂ) (c : ℂ) (d : ℂ) W n)

/-- Every total energy eigenstate `W_{ij}` has vanishing quantum Rényi entropy `S_n(W_{ij}) = 0`
for all `n ≥ 2` (Eq. (43)). -/
theorem quantumRenyiEntropyNat_totalWigner_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {ħ c d : ℝ} (hħ : ħ ≠ 0) (hc : |c| < ħ) (hd : |d| < ħ)
    {ω : ℂ} (hω : ω ≠ 0) (i j : Bool) :
    quantumRenyiEntropyNat n ħ c d (totalWigner i j ħ c d ω) = 0 := by
  have hidem : nacStar (ħ : ℂ) (c : ℂ) (d : ℂ)
      (totalWigner i j ħ c d ω) (totalWigner i j ħ c d ω) = totalWigner i j ħ c d ω := by
    rw [totalWigner_star_mul hc hd hω i j i j]
    simp
  rw [quantumRenyiEntropyNat, quantumRenyiEntropy,
    nacStarPow_idem hidem (le_trans (by decide : 1 ≤ 2) hn),
    nacTrace4_totalWigner hħ hc hd hω i j]
  simp

/-- Each complementary element `1 - W_{ij}` is star-idempotent (`(1 - W_{ij})_*^n = 1 - W_{ij}`)
and star-orthogonal to `W_{ij}`, so every term `W_{ij} * (1 - W_{ij})_*^n`
of the phase-space von Neumann entropy `S_1(W_{ij}) = -Tr(W_{ij} * ln_* W_{ij})` vanishes
identically (Eqs. (42)–(43)). -/
theorem totalWigner_star_one_sub_pow_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {ħ c d : ℝ} (hc : |c| < ħ) (hd : |d| < ħ)
    {ω : ℂ} (hω : ω ≠ 0) (i j : Bool) :
    nacStar (ħ : ℂ) (c : ℂ) (d : ℂ) (totalWigner i j ħ c d ω)
      (nacStarPow (ħ : ℂ) (c : ℂ) (d : ℂ) (1 - totalWigner i j ħ c d ω) n) = 0 := by
  have hidemW : nacStar (ħ : ℂ) (c : ℂ) (d : ℂ)
      (totalWigner i j ħ c d ω) (totalWigner i j ħ c d ω) = totalWigner i j ħ c d ω := by
    rw [totalWigner_star_mul hc hd hω i j i j]
    simp
  have hidem1W : nacStar (ħ : ℂ) (c : ℂ) (d : ℂ)
      (1 - totalWigner i j ħ c d ω) (1 - totalWigner i j ħ c d ω) =
      1 - totalWigner i j ħ c d ω := by
    simp only [map_sub, LinearMap.sub_apply, one_nacStar, nacStar_one, hidemW]
    abel
  rw [nacStarPow_idem hidem1W hn]
  simp only [map_sub, nacStar_one, hidemW, sub_self]

end PhaseSpaceEntropies

/-! ### 2. Reduced Wigner functions via partial Berezin–Hodge trace (Eqs. (44)–(45)) -/

section ReducedWignerFunctions

/-- 2-dimensional Hodge star operator on the `(θ_1, θ_3)` Grassmann subspace. -/
noncomputable def hodgeStar2_13 :
    ExteriorAlgebra ℂ (Fin 4 → ℂ) →ₗ[ℂ] ExteriorAlgebra ℂ (Fin 4 → ℂ) :=
  coeff0.smulRight (theta1 * theta3) +
  (coeff1 0).smulRight theta3 -
  (coeff1 2).smulRight theta1 +
  (coeff2 0 2).smulRight (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ))

/-- 2-dimensional Hodge star operator on the `(θ_2, θ_4)` Grassmann subspace. -/
noncomputable def hodgeStar2_24 :
    ExteriorAlgebra ℂ (Fin 4 → ℂ) →ₗ[ℂ] ExteriorAlgebra ℂ (Fin 4 → ℂ) :=
  coeff0.smulRight (theta2 * theta4) +
  (coeff1 1).smulRight theta4 -
  (coeff1 3).smulRight theta2 +
  (coeff2 1 3).smulRight (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ))

/-- Partial trace over `(θ_2, θ_4)` yielding the reduced Wigner function
`W^{(1)}(θ_1, θ_3) = Tr_{θ_2 θ_4}(W)` on the first fermionic oscillator (Eq. (44)). -/
noncomputable def reducedWigner1 (ħ : ℂ) (F : ExteriorAlgebra ℂ (Fin 4 → ℂ)) :
    ExteriorAlgebra ℂ (Fin 4 → ℂ) :=
  -(hodgeStar2_13 ((2 / ħ ^ 2) • berezinInt1 ħ 3 (berezinInt1 ħ 1 (hodgeStar4 F))))

/-- Partial trace over `(θ_1, θ_3)` yielding the reduced Wigner function
`W^{(2)}(θ_2, θ_4) = Tr_{θ_1 θ_3}(W)` on the second fermionic oscillator (Eq. (45)). -/
noncomputable def reducedWigner2 (ħ : ℂ) (F : ExteriorAlgebra ℂ (Fin 4 → ℂ)) :
    ExteriorAlgebra ℂ (Fin 4 → ℂ) :=
  -(hodgeStar2_24 ((2 / ħ ^ 2) • berezinInt1 ħ 2 (berezinInt1 ħ 0 (hodgeStar4 F))))

private lemma coeff0_one : coeff0 (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) = 1 :=
  map_one (Superalgebra.exteriorAugmentation ℂ (Fin 4 → ℂ))

private lemma coeff0_grassmannGen (i : Fin 4) : coeff0 (grassmannGen ℂ i) = 0 := by
  simp [coeff0_def, grassmannGen_def, Superalgebra.exteriorAugmentation_ι]

private lemma coeff0_mul (x y : ExteriorAlgebra ℂ (Fin 4 → ℂ)) :
    coeff0 (x * y) = coeff0 x * coeff0 y :=
  map_mul (Superalgebra.exteriorAugmentation ℂ (Fin 4 → ℂ)) x y

private lemma reducedWigner1_general {ħ : ℂ} (hħ : ħ ≠ 0) (a0 a13 a24 a14 a23 a1234 : ℂ) :
    reducedWigner1 ħ
      (a0 • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
       a13 • (theta1 * theta3) + a24 • (theta2 * theta4) +
       a14 • (theta1 * theta4) + a23 • (theta2 * theta3) +
       a1234 • (theta1 * theta2 * theta3 * theta4)) =
      (2 * a0) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) + (2 * a13) • (theta1 * theta3) := by
  unfold reducedWigner1 hodgeStar2_13
  simp only [hodgeStar4_def, coeff1_def, coeff2_def, coeff3_def, coeff4_def, berezinInt1_def,
    map_add, map_sub, map_smul, map_zero,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, theta1_def, theta2_def, theta3_def, theta4_def,
    grassmannLeftDeriv_fin4_mul_gen, grassmannLeftDeriv_fin4_gen, grassmannLeftDeriv_fin4_one,
    coeff0_one, coeff0_grassmannGen, coeff0_mul, smul_eq_mul, mul_assoc]
  simp only [Fin.reduceEq, ↓reduceIte, one_mul, zero_mul, mul_zero, sub_zero, zero_sub,
    add_zero, smul_zero, smul_add, smul_sub, smul_smul]
  have h2 : 2 / ħ ^ 2 * (a0 * (ħ * (ħ * -1))) = -(2 * a0) := by field_simp [hħ]
  have h3 : 2 / ħ ^ 2 * (a13 * (ħ * (ħ * 1))) = 2 * a13 := by field_simp [hħ]
  simp only [h2, h3, neg_smul]
  module

private lemma reducedWigner2_general {ħ : ℂ} (hħ : ħ ≠ 0) (a0 a13 a24 a14 a23 a1234 : ℂ) :
    reducedWigner2 ħ
      (a0 • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
       a13 • (theta1 * theta3) + a24 • (theta2 * theta4) +
       a14 • (theta1 * theta4) + a23 • (theta2 * theta3) +
       a1234 • (theta1 * theta2 * theta3 * theta4)) =
      (2 * a0) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) + (2 * a24) • (theta2 * theta4) := by
  unfold reducedWigner2 hodgeStar2_24
  simp only [hodgeStar4_def, coeff1_def, coeff2_def, coeff3_def, coeff4_def, berezinInt1_def,
    map_add, map_sub, map_smul, map_zero,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, theta1_def, theta2_def, theta3_def, theta4_def,
    grassmannLeftDeriv_fin4_mul_gen, grassmannLeftDeriv_fin4_gen, grassmannLeftDeriv_fin4_one,
    coeff0_one, coeff0_grassmannGen, coeff0_mul, smul_eq_mul, mul_assoc]
  simp only [Fin.reduceEq, ↓reduceIte, one_mul, zero_mul, mul_zero, sub_zero,
    add_zero, smul_zero, smul_add, smul_sub, smul_smul]
  have h2 : 2 / ħ ^ 2 * (a0 * (ħ * (ħ * 1))) = 2 * a0 := by field_simp [hħ]
  have h3 : 2 / ħ ^ 2 * (a24 * (ħ * (ħ * 1))) = 2 * a24 := by field_simp [hħ]
  simp only [h2, h3]
  module

private lemma totalWigner_pp_monomial_expand {ħ c d : ℝ} (hc : |c| < ħ) (hd : |d| < ħ)
    {ω : ℂ} (hω : ω ≠ 0) :
    totalWigner true true ħ c d ω =
      (1 / 4 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
        (-(Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)))) •
          (theta1 * theta3) +
        (-(Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)))) •
          (theta2 * theta4) +
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta4) +
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta2 * theta3) +
        (1 / ((chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta2 * theta3 * theta4) := by
  rw [totalWigner_pp_eq hc hd hω]
  module

/-- Reduced Wigner function `W_{++}^{(1)}(θ_1, θ_3) = 1/2 - i (h_+ + h_-) / (2 h_+ h_-) θ_1 θ_3`
(Eq. (44)). -/
theorem reducedWigner1_pp {ħ c d : ℝ} (hħ : ħ ≠ 0) (hc : |c| < ħ) (hd : |d| < ħ)
    {ω : ℂ} (hω : ω ≠ 0) :
    reducedWigner1 (ħ : ℂ) (totalWigner true true ħ c d ω) =
      (1 / 2 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) -
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
          (2 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta3) := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  rw [totalWigner_pp_monomial_expand hc hd hω, reducedWigner1_general hħc]
  have c0 : (2 : ℂ) * (1 / 4) = 1 / 2 := by ring
  have c13 : (2 : ℂ) *
      (-(Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
        (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)))) =
      -(Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
        (2 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) := by ring
  rw [c0, c13, neg_smul, ← sub_eq_add_neg]

/-- Reduced Wigner function `W_{++}^{(2)}(θ_2, θ_4) = 1/2 - i (h_+ + h_-) / (2 h_+ h_-) θ_2 θ_4`
(Eq. (45)). -/
theorem reducedWigner2_pp {ħ c d : ℝ} (hħ : ħ ≠ 0) (hc : |c| < ħ) (hd : |d| < ħ)
    {ω : ℂ} (hω : ω ≠ 0) :
    reducedWigner2 (ħ : ℂ) (totalWigner true true ħ c d ω) =
      (1 / 2 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) -
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
          (2 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta2 * theta4) := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  rw [totalWigner_pp_monomial_expand hc hd hω, reducedWigner2_general hħc]
  have c0 : (2 : ℂ) * (1 / 4) = 1 / 2 := by ring
  have c24 : (2 : ℂ) *
      (-(Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
        (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)))) =
      -(Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
        (2 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) := by ring
  rw [c0, c24, neg_smul, ← sub_eq_add_neg]

/-- Reduced Wigner function `W_{--}^{(1)}(θ_1, θ_3) = 1/2 + i (h_+ + h_-) / (2 h_+ h_-) θ_1 θ_3`. -/
theorem reducedWigner1_mm {ħ c d : ℝ} (hħ : ħ ≠ 0) (hc : |c| < ħ) (hd : |d| < ħ)
    {ω : ℂ} (hω : ω ≠ 0) :
    reducedWigner1 (ħ : ℂ) (totalWigner false false ħ c d ω) =
      (1 / 2 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
          (2 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta3) := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  rw [totalWigner_mm_eq hc hd hω]
  have hrw :
      (1 / 4 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta3 + theta2 * theta4) -
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta4 + theta2 * theta3) +
        (1 / ((chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta2 * theta3 * theta4) =
      (1 / 4 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta3) +
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta2 * theta4) +
        (-(Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)))) •
          (theta1 * theta4) +
        (-(Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)))) •
          (theta2 * theta3) +
        (1 / ((chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta2 * theta3 * theta4) := by module
  rw [hrw, reducedWigner1_general hħc]
  have c0 : (2 : ℂ) * (1 / 4) = 1 / 2 := by ring
  have c13 : (2 : ℂ) *
      (Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
        (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) =
      Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
        (2 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)) := by ring
  rw [c0, c13]

/-- Reduced Wigner function `W_{+-}^{(1)}(θ_1, θ_3) = 1/2 + i (h_+ - h_-) / (2 h_+ h_-) θ_1 θ_3`. -/
theorem reducedWigner1_pm {ħ c d : ℝ} (hħ : ħ ≠ 0) (hc : |c| < ħ) (hd : |d| < ħ)
    {ω : ℂ} (hω : ω ≠ 0) :
    reducedWigner1 (ħ : ℂ) (totalWigner true false ħ c d ω) =
      (1 / 2 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
          (2 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta3) := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  rw [totalWigner_pm_eq hc hd hω]
  have hrw :
      (1 / 4 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta3 + theta2 * theta4) -
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta4 + theta2 * theta3) -
        (1 / ((chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta2 * theta3 * theta4) =
      (1 / 4 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta3) +
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta2 * theta4) +
        (-(Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)))) •
          (theta1 * theta4) +
        (-(Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)))) •
          (theta2 * theta3) +
        (-(1 / ((chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)))) •
          (theta1 * theta2 * theta3 * theta4) := by module
  rw [hrw, reducedWigner1_general hħc]
  have c0 : (2 : ℂ) * (1 / 4) = 1 / 2 := by ring
  have c13 : (2 : ℂ) *
      (Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
        (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) =
      Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
        (2 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)) := by ring
  rw [c0, c13]

/-- Reduced Wigner function `W_{-+}^{(1)}(θ_1, θ_3) = 1/2 - i (h_+ - h_-) / (2 h_+ h_-) θ_1 θ_3`. -/
theorem reducedWigner1_mp {ħ c d : ℝ} (hħ : ħ ≠ 0) (hc : |c| < ħ) (hd : |d| < ħ)
    {ω : ℂ} (hω : ω ≠ 0) :
    reducedWigner1 (ħ : ℂ) (totalWigner false true ħ c d ω) =
      (1 / 2 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) -
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
          (2 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta3) := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  rw [totalWigner_mp_eq hc hd hω]
  have hrw :
      (1 / 4 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) -
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta3 + theta2 * theta4) +
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta4 + theta2 * theta3) -
        (1 / ((chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta2 * theta3 * theta4) =
      (1 / 4 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
        (-(Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)))) •
          (theta1 * theta3) +
        (-(Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)))) •
          (theta2 * theta4) +
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta4) +
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta2 * theta3) +
        (-(1 / ((chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)))) •
          (theta1 * theta2 * theta3 * theta4) := by module
  rw [hrw, reducedWigner1_general hħc]
  have c0 : (2 : ℂ) * (1 / 4) = 1 / 2 := by ring
  have c13 : (2 : ℂ) *
      (-(Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
        (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)))) =
      -(Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
        (2 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) := by ring
  rw [c0, c13, neg_smul, ← sub_eq_add_neg]

end ReducedWignerFunctions

/-! ### 3. Star-eigenfunctions, eigenvalues, and partial entanglement entropies (Eqs. (46)–(50)) -/

section ReducedEigenstatesAndEntropy

/-- First star-eigenfunction `f_1 = 1/2 - (i / ħ) θ_1 θ_3` on `(θ_1, θ_3)` (Eq. (46)). -/
noncomputable def reducedEigenfunc1 (ħ : ℂ) : ExteriorAlgebra ℂ (Fin 4 → ℂ) :=
  (1 / 2 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) - (Complex.I / ħ) • (theta1 * theta3)

/-- Second star-eigenfunction `f_2 = 1/2 + (i / ħ) θ_1 θ_3` on `(θ_1, θ_3)` (Eq. (46)). -/
noncomputable def reducedEigenfunc2 (ħ : ℂ) : ExteriorAlgebra ℂ (Fin 4 → ℂ) :=
  (1 / 2 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) + (Complex.I / ħ) • (theta1 * theta3)

/-- Completeness `f_1 + f_2 = 1` (Eq. (47a)). -/
theorem reducedEigenfunc_sum_eq_one (ħ : ℂ) :
    reducedEigenfunc1 ħ + reducedEigenfunc2 ħ = 1 := by
  unfold reducedEigenfunc1 reducedEigenfunc2
  module

private lemma nacStar_theta13_theta13 (ħ c d : ℂ) :
    nacStar ħ c d (theta1 * theta3) (theta1 * theta3) =
      (-((ħ ^ 2) / 4)) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  have h13 : theta1 * theta3 = nacStar ħ c d theta1 theta3 := by
    rw [nacStar_theta1_mul]
    simp only [theta3_def, grassmannLeftDeriv_fin4_gen, Fin.reduceEq, ↓reduceIte,
      zero_smul, smul_zero, add_zero]
  rw [h13, nacStar_assoc, nacStar_theta3_mul, nacStar_theta1_mul, ← h13]
  simp only [theta1_def, theta3_def, grassmannLeftDeriv_fin4_mul_gen, grassmannLeftDeriv_fin4_gen,
    Algebra.algebraMap_eq_smul_one, Fin.reduceEq, ↓reduceIte, mul_one,
    one_smul, zero_smul, map_add, map_neg, map_smul, mul_add, mul_smul_comm, mul_neg,
    grassmannGen_mul_self, smul_smul, sub_zero, zero_sub, mul_zero, neg_zero,
    smul_zero, add_zero, zero_add]
  rw [← mul_assoc (grassmannGen ℂ 2) (grassmannGen ℂ 0), grassmannGen_mul_comm 2 0,
    neg_mul, mul_neg, mul_assoc, ← mul_assoc (grassmannGen ℂ 0) (grassmannGen ℂ 0),
    grassmannGen_mul_self, zero_mul, neg_zero, zero_add]
  module

/-- Star-orthonormality and idempotency `f_i * f_j = δ_{ij} f_i` (Eq. (47b)). -/
theorem reducedEigenfunc_star_mul {ħ : ℂ} (hħ : ħ ≠ 0) (c d : ℂ) :
    nacStar ħ c d (reducedEigenfunc1 ħ) (reducedEigenfunc1 ħ) = reducedEigenfunc1 ħ ∧
    nacStar ħ c d (reducedEigenfunc2 ħ) (reducedEigenfunc2 ħ) = reducedEigenfunc2 ħ ∧
    nacStar ħ c d (reducedEigenfunc1 ħ) (reducedEigenfunc2 ħ) = 0 ∧
    nacStar ħ c d (reducedEigenfunc2 ħ) (reducedEigenfunc1 ħ) = 0 := by
  unfold reducedEigenfunc1 reducedEigenfunc2
  simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, map_smul,
    LinearMap.smul_apply, nacStar_one, one_nacStar, nacStar_theta13_theta13,
    smul_add, smul_sub, smul_smul]
  have c1 : (1 / 2 : ℂ) * (1 / 2) + (Complex.I / ħ) * ((Complex.I / ħ) * -((ħ ^ 2) / 4)) =
      1 / 2 := by
    field_simp [hħ]
    ring_nf
    simp [Complex.I_sq]
    ring
  have c2 : (1 / 2 : ℂ) * (1 / 2) - (Complex.I / ħ) * ((Complex.I / ħ) * -((ħ ^ 2) / 4)) =
      0 := by
    field_simp [hħ]
    ring_nf
    simp [Complex.I_sq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ = ((1 / 2 : ℂ) * (1 / 2) + (Complex.I / ħ) * ((Complex.I / ħ) * -((ħ ^ 2) / 4))) •
            (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) -
          (Complex.I / ħ) • (theta1 * theta3) := by module
      _ = (1 / 2 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) -
            (Complex.I / ħ) • (theta1 * theta3) := by rw [c1]
  · calc
      _ = ((1 / 2 : ℂ) * (1 / 2) + (Complex.I / ħ) * ((Complex.I / ħ) * -((ħ ^ 2) / 4))) •
            (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
          (Complex.I / ħ) • (theta1 * theta3) := by module
      _ = (1 / 2 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
            (Complex.I / ħ) • (theta1 * theta3) := by rw [c1]
  · calc
      _ = ((1 / 2 : ℂ) * (1 / 2) - (Complex.I / ħ) * ((Complex.I / ħ) * -((ħ ^ 2) / 4))) •
            (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) := by module
      _ = 0 := by rw [c2, zero_smul]
  · calc
      _ = ((1 / 2 : ℂ) * (1 / 2) - (Complex.I / ħ) * ((Complex.I / ħ) * -((ħ ^ 2) / 4))) •
            (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) := by module
      _ = 0 := by rw [c2, zero_smul]

private lemma reducedAnsatz_star_eigen {ħ : ℂ} (hħ : ħ ≠ 0) (c d α : ℂ) :
    nacStar ħ c d
      ((1 / 2 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) - (Complex.I * α) • (theta1 * theta3))
      (reducedEigenfunc1 ħ) =
      (1 / 2 + ħ * α / 2) • reducedEigenfunc1 ħ ∧
    nacStar ħ c d
      ((1 / 2 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) - (Complex.I * α) • (theta1 * theta3))
      (reducedEigenfunc2 ħ) =
      (1 / 2 - ħ * α / 2) • reducedEigenfunc2 ħ := by
  unfold reducedEigenfunc1 reducedEigenfunc2
  simp only [map_add, map_sub, LinearMap.sub_apply, map_smul,
    LinearMap.smul_apply, nacStar_one, one_nacStar, nacStar_theta13_theta13,
    smul_add, smul_sub, smul_smul]
  have e1_0 : (1 / 2 : ℂ) * (1 / 2) + (Complex.I * α) * ((Complex.I / ħ) * -((ħ ^ 2) / 4)) =
      (1 / 2 + ħ * α / 2) * (1 / 2) := by
    field_simp [hħ]
    ring_nf
    simp [Complex.I_sq]
  have e1_13 : -((1 / 2 : ℂ) * (Complex.I / ħ)) - (Complex.I * α) * (1 / 2) =
      -((1 / 2 + ħ * α / 2) * (Complex.I / ħ)) := by
    field_simp [hħ]
    ring
  have e2_0 : (1 / 2 : ℂ) * (1 / 2) - (Complex.I * α) * ((Complex.I / ħ) * -((ħ ^ 2) / 4)) =
      (1 / 2 - ħ * α / 2) * (1 / 2) := by
    field_simp [hħ]
    ring_nf
    simp [Complex.I_sq]
    ring
  have e2_13 : (1 / 2 : ℂ) * (Complex.I / ħ) - (Complex.I * α) * (1 / 2) =
      (1 / 2 - ħ * α / 2) * (Complex.I / ħ) := by
    field_simp [hħ]
  refine ⟨?_, ?_⟩
  · calc
      _ = ((1 / 2 : ℂ) * (1 / 2) + (Complex.I * α) * ((Complex.I / ħ) * -((ħ ^ 2) / 4))) •
            (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
          (-((1 / 2 : ℂ) * (Complex.I / ħ)) - (Complex.I * α) * (1 / 2)) •
            (theta1 * theta3) := by module
      _ = ((1 / 2 + ħ * α / 2) * (1 / 2)) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
            (-((1 / 2 + ħ * α / 2) * (Complex.I / ħ))) • (theta1 * theta3) := by rw [e1_0, e1_13]
      _ = _ := by module
  · calc
      _ = ((1 / 2 : ℂ) * (1 / 2) - (Complex.I * α) * ((Complex.I / ħ) * -((ħ ^ 2) / 4))) •
            (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
          ((1 / 2 : ℂ) * (Complex.I / ħ) - (Complex.I * α) * (1 / 2)) •
            (theta1 * theta3) := by module
      _ = ((1 / 2 - ħ * α / 2) * (1 / 2)) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
            ((1 / 2 - ħ * α / 2) * (Complex.I / ħ)) • (theta1 * theta3) := by rw [e2_0, e2_13]
      _ = _ := by module

/-- Star-eigenvalue equations `W_{++}^{(1)} * f_1 = p_1 f_1` and `W_{++}^{(1)} * f_2 = p_2 f_2`
with eigenvalues `p_1 = reducedEigenval1` and `p_2 = reducedEigenval2` (Eq. (48)). -/
theorem reducedWigner1_pp_star_eigen {ħ c d : ℝ} (hħ : ħ ≠ 0) (hc : |c| < ħ) (hd : |d| < ħ)
    {ω : ℂ} (hω : ω ≠ 0) :
    nacStar (ħ : ℂ) (c : ℂ) (d : ℂ)
        (reducedWigner1 (ħ : ℂ) (totalWigner true true ħ c d ω))
        (reducedEigenfunc1 (ħ : ℂ)) =
      ((reducedEigenval1 ħ c d : ℝ) : ℂ) • reducedEigenfunc1 (ħ : ℂ) ∧
    nacStar (ħ : ℂ) (c : ℂ) (d : ℂ)
        (reducedWigner1 (ħ : ℂ) (totalWigner true true ħ c d ω))
        (reducedEigenfunc2 (ħ : ℂ)) =
      ((reducedEigenval2 ħ c d : ℝ) : ℂ) • reducedEigenfunc2 (ħ : ℂ) := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  rw [reducedWigner1_pp hħ hc hd hω]
  obtain ⟨h1, h2⟩ := reducedAnsatz_star_eigen hħc (c : ℂ) (d : ℂ)
    (((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
      (2 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)))
  have hp1 : (1 / 2 : ℂ) + (ħ : ℂ) *
      (((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
        (2 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) / 2 =
      ((reducedEigenval1 ħ c d : ℝ) : ℂ) := by
    rw [reducedEigenval1_def]
    push_cast
    ring
  have hp2 : (1 / 2 : ℂ) - (ħ : ℂ) *
      (((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
        (2 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) / 2 =
      ((reducedEigenval2 ħ c d : ℝ) : ℂ) := by
    rw [reducedEigenval2_def]
    push_cast
    ring
  rw [hp1] at h1
  rw [hp2] at h2
  exact ⟨by simpa only [mul_div_assoc] using h1, by simpa only [mul_div_assoc] using h2⟩

/-- First quasi-probability eigenvalue `q_1 = 1/2 + ħ (h_+ - h_-) / (4 h_+ h_-)` of the reduced
states `W_{+-}^{(1)}` and `W_{-+}^{(1)}`. -/
noncomputable def reducedEigenvalDiff1 (ħ c d : ℝ) : ℝ :=
  1 / 2 + ħ * (chiralScalePlus ħ c d - chiralScaleMinus ħ c d) /
    (4 * chiralScalePlus ħ c d * chiralScaleMinus ħ c d)

/-- Second quasi-probability eigenvalue `q_2 = 1/2 - ħ (h_+ - h_-) / (4 h_+ h_-)` of the reduced
states `W_{+-}^{(1)}` and `W_{-+}^{(1)}`. -/
noncomputable def reducedEigenvalDiff2 (ħ c d : ℝ) : ℝ :=
  1 / 2 - ħ * (chiralScalePlus ħ c d - chiralScaleMinus ħ c d) /
    (4 * chiralScalePlus ħ c d * chiralScaleMinus ħ c d)

/-- Star-eigenvalue equations for `W_{+-}^{(1)}` and `W_{-+}^{(1)}` on `f_1, f_2`. -/
theorem reducedWigner1_pm_star_eigen {ħ c d : ℝ} (hħ : ħ ≠ 0) (hc : |c| < ħ) (hd : |d| < ħ)
    {ω : ℂ} (hω : ω ≠ 0) :
    nacStar (ħ : ℂ) (c : ℂ) (d : ℂ)
        (reducedWigner1 (ħ : ℂ) (totalWigner true false ħ c d ω))
        (reducedEigenfunc1 (ħ : ℂ)) =
      ((reducedEigenvalDiff2 ħ c d : ℝ) : ℂ) • reducedEigenfunc1 (ħ : ℂ) ∧
    nacStar (ħ : ℂ) (c : ℂ) (d : ℂ)
        (reducedWigner1 (ħ : ℂ) (totalWigner true false ħ c d ω))
        (reducedEigenfunc2 (ħ : ℂ)) =
      ((reducedEigenvalDiff1 ħ c d : ℝ) : ℂ) • reducedEigenfunc2 (ħ : ℂ) := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  rw [reducedWigner1_pm hħ hc hd hω]
  have hrw :
      (1 / 2 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
          (2 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta3) =
      (1 / 2 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) -
        (Complex.I * (-(((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
          (2 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))))) •
          (theta1 * theta3) := by module
  rw [hrw]
  obtain ⟨h1, h2⟩ := reducedAnsatz_star_eigen hħc (c : ℂ) (d : ℂ)
    (-(((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
      (2 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))))
  have hq2 : (1 / 2 : ℂ) + (ħ : ℂ) *
      (-(((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
        (2 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)))) / 2 =
      ((reducedEigenvalDiff2 ħ c d : ℝ) : ℂ) := by
    unfold reducedEigenvalDiff2
    push_cast
    ring
  have hq1 : (1 / 2 : ℂ) - (ħ : ℂ) *
      (-(((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
        (2 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)))) / 2 =
      ((reducedEigenvalDiff1 ħ c d : ℝ) : ℂ) := by
    unfold reducedEigenvalDiff1
    push_cast
    ring
  rw [hq2] at h1
  rw [hq1] at h2
  exact ⟨h1, h2⟩

/-- Sum-to-one normalization `q_1 + q_2 = 1` for the quasi-probability eigenvalues of
`W_{+-}^{(1)}` and `W_{-+}^{(1)}`. -/
theorem reducedEigenvalDiff_add_eq_one (ħ c d : ℝ) :
    reducedEigenvalDiff1 ħ c d + reducedEigenvalDiff2 ħ c d = 1 := by
  unfold reducedEigenvalDiff1 reducedEigenvalDiff2
  ring

/-- Partial entanglement entropy `E_p(W_{ij}) = S(W_{ij}^{(1)})` defined by
`-(|p_1| ln |p_1| + |p_2| ln |p_2|)` for the four total energy eigenstates `W_{ij}`
(Eqs. (49)–(50)). -/
noncomputable def partialEntanglementEntropy (i j : Bool) (ħ c d : ℝ) : ℝ :=
  if i = j then
    absVonNeumannEntropy2 (reducedEigenval1 ħ c d) (reducedEigenval2 ħ c d)
  else
    absVonNeumannEntropy2 (reducedEigenvalDiff1 ħ c d) (reducedEigenvalDiff2 ħ c d)

/-- Equality `E_p(W_{--}) = E_p(W_{++})` (Eq. (49)). -/
theorem partialEntanglementEntropy_mm_eq_pp (ħ c d : ℝ) :
    partialEntanglementEntropy false false ħ c d =
      partialEntanglementEntropy true true ħ c d := rfl

/-- Closed-form partial entanglement entropy of `W_{++}` and `W_{--}` for `0 < ħ` and
`|c|, |d| < ħ` (Eq. (49)):
`E_p(W_{++}) = -p_1 ln(p_1) - (-p_2) ln(-p_2)` with `p_{1,2} = 1/2 ± ħ(h_+ + h_-)/(4 h_+ h_-)`. -/
theorem partialEntanglementEntropy_pp_formula {ħ c d : ℝ}
    (hħ : 0 < ħ) (hc : |c| < ħ) (hd : |d| < ħ) :
    partialEntanglementEntropy true true ħ c d =
      -(reducedEigenval1 ħ c d * Real.log (reducedEigenval1 ħ c d) +
        (-reducedEigenval2 ħ c d) * Real.log (-reducedEigenval2 ħ c d)) := by
  simp only [partialEntanglementEntropy, ↓reduceIte]
  exact absVonNeumannEntropy2_reducedEigenvals hħ hc hd

/-- Exact equivalence between the phase-space partial entanglement entropy `E_p(W_{++})` of
Section 4 and the Hilbert-space reduced density-matrix entropy `S(Ŵ_{++}^{(1)})` of Section 5. -/
theorem partialEntanglementEntropy_pp_eq_operator_entropy (ħ c d : ℝ) :
    partialEntanglementEntropy true true ħ c d =
      absVonNeumannEntropy2 (reducedEigenval1 ħ c d) (reducedEigenval2 ħ c d) := rfl

/-- Equality `E_p(W_{-+}) = E_p(W_{+-})` (Eq. (50)). -/
theorem partialEntanglementEntropy_mp_eq_pm (ħ c d : ℝ) :
    partialEntanglementEntropy false true ħ c d =
      partialEntanglementEntropy true false ħ c d := rfl

private lemma chiralScalePlus_eq_self {ħ c : ℝ} (hc : |c| < ħ) :
    chiralScalePlus ħ c c = ħ + c := by
  have hc' := abs_lt.mp hc
  rw [chiralScalePlus_def, ← sq, Real.sqrt_sq (by linarith)]

private lemma chiralScaleMinus_eq_self {ħ c : ℝ} (hc : |c| < ħ) :
    chiralScaleMinus ħ c c = ħ - c := by
  have hc' := abs_lt.mp hc
  rw [chiralScaleMinus_def, ← sq, Real.sqrt_sq (by linarith)]

private lemma chiralScalePlus_neg_self (ħ c : ℝ) :
    chiralScalePlus ħ c (-c) = Real.sqrt (ħ ^ 2 - c ^ 2) := by
  rw [chiralScalePlus_def]
  congr 1
  ring

private lemma chiralScaleMinus_neg_self (ħ c : ℝ) :
    chiralScaleMinus ħ c (-c) = Real.sqrt (ħ ^ 2 - c ^ 2) := by
  rw [chiralScaleMinus_def]
  congr 1
  ring

/-- Equal-deformation specialization `c = d` (`|c| < ħ`) for `E_p(W_{++}) = E_p(W_{--})`
(Eq. (51a)):
`E_p(W_{++}) = -(2 ħ^2 - c^2)/(2(ħ^2 - c^2)) ln(...) - c^2/(2(ħ^2 - c^2)) ln(...)`. -/
theorem partialEntanglementEntropy_pp_eq_cd {ħ c : ℝ} (hħ : 0 < ħ) (hc : |c| < ħ) :
    partialEntanglementEntropy true true ħ c c =
      -((2 * ħ ^ 2 - c ^ 2) / (2 * (ħ ^ 2 - c ^ 2)) *
          Real.log ((2 * ħ ^ 2 - c ^ 2) / (2 * (ħ ^ 2 - c ^ 2))) +
        (c ^ 2 / (2 * (ħ ^ 2 - c ^ 2))) *
          Real.log (c ^ 2 / (2 * (ħ ^ 2 - c ^ 2)))) := by
  have hc' := abs_lt.mp hc
  have h1 : reducedEigenval1 ħ c c = (2 * ħ ^ 2 - c ^ 2) / (2 * (ħ ^ 2 - c ^ 2)) := by
    rw [reducedEigenval1_def, chiralScalePlus_eq_self hc, chiralScaleMinus_eq_self hc]
    have h1' : ħ + c ≠ 0 := by linarith
    have h2' : ħ - c ≠ 0 := by linarith
    have h3' : ħ ^ 2 - c ^ 2 ≠ 0 := by nlinarith
    field_simp [h1', h2', h3']
    ring
  have h2 : -reducedEigenval2 ħ c c = c ^ 2 / (2 * (ħ ^ 2 - c ^ 2)) := by
    rw [reducedEigenval2_def, chiralScalePlus_eq_self hc, chiralScaleMinus_eq_self hc]
    have h1' : ħ + c ≠ 0 := by linarith
    have h2' : ħ - c ≠ 0 := by linarith
    have h3' : ħ ^ 2 - c ^ 2 ≠ 0 := by nlinarith
    field_simp [h1', h2', h3']
    ring
  rw [partialEntanglementEntropy_pp_formula hħ hc hc, h1, h2]

/-- Evenness `E_p(W_{++})|_{(-c,-c)} = E_p(W_{++})|_{(c,c)}` in `c` when `c = d`. -/
theorem partialEntanglementEntropy_pp_cd_neg {ħ c : ℝ} (hħ : 0 < ħ) (hc : |c| < ħ) :
    partialEntanglementEntropy true true ħ (-c) (-c) =
      partialEntanglementEntropy true true ħ c c := by
  have hnc : |-c| < ħ := by rwa [abs_neg]
  rw [partialEntanglementEntropy_pp_eq_cd hħ hnc, partialEntanglementEntropy_pp_eq_cd hħ hc]
  simp only [neg_sq]

/-- Equal-deformation specialization `c = d` (`|c| < ħ`) for `E_p(W_{+-}) = E_p(W_{-+})`
(Eq. (51b)):
`E_p(W_{+-}) = -|q_1| ln |q_1| - |q_2| ln |q_2|` for `q_{1,2} = (ħ^2 ± ħ c - c^2)/(2(ħ^2 - c^2))`.
-/
theorem partialEntanglementEntropy_pm_eq_cd {ħ c : ℝ} (hc : |c| < ħ) :
    partialEntanglementEntropy true false ħ c c =
      absVonNeumannEntropy2
        ((ħ ^ 2 + ħ * c - c ^ 2) / (2 * (ħ ^ 2 - c ^ 2)))
        ((ħ ^ 2 - ħ * c - c ^ 2) / (2 * (ħ ^ 2 - c ^ 2))) := by
  have hc' := abs_lt.mp hc
  have h1' : ħ + c ≠ 0 := by linarith
  have h2' : ħ - c ≠ 0 := by linarith
  have h3' : ħ ^ 2 - c ^ 2 ≠ 0 := by nlinarith
  have hq1 : reducedEigenvalDiff1 ħ c c =
      (ħ ^ 2 + ħ * c - c ^ 2) / (2 * (ħ ^ 2 - c ^ 2)) := by
    unfold reducedEigenvalDiff1
    rw [chiralScalePlus_eq_self hc, chiralScaleMinus_eq_self hc]
    field_simp [h1', h2', h3']
    ring
  have hq2 : reducedEigenvalDiff2 ħ c c =
      (ħ ^ 2 - ħ * c - c ^ 2) / (2 * (ħ ^ 2 - c ^ 2)) := by
    unfold reducedEigenvalDiff2
    rw [chiralScalePlus_eq_self hc, chiralScaleMinus_eq_self hc]
    field_simp [h1', h2', h3']
    ring
  simp only [partialEntanglementEntropy, Bool.true_eq_false, ↓reduceIte, hq1, hq2]

/-- Evenness `E_p(W_{+-})|_{(-c,-c)} = E_p(W_{+-})|_{(c,c)}` in `c` when `c = d`. -/
theorem partialEntanglementEntropy_pm_cd_neg {ħ c : ℝ} (hc : |c| < ħ) :
    partialEntanglementEntropy true false ħ (-c) (-c) =
      partialEntanglementEntropy true false ħ c c := by
  have hnc : |-c| < ħ := by rwa [abs_neg]
  rw [partialEntanglementEntropy_pm_eq_cd hnc, partialEntanglementEntropy_pm_eq_cd hc]
  simp only [absVonNeumannEntropy2_def, neg_sq, mul_neg, sub_neg_eq_add]
  have hsub : ħ ^ 2 + -(ħ * c) - c ^ 2 = ħ ^ 2 - ħ * c - c ^ 2 := by ring
  rw [hsub, add_comm]

/-- Opposite-deformation specialization `c = -d` (`|c| < ħ`) for `E_p(W_{++}) = E_p(W_{--})`
(Eq. (52a)):
`E_p(W_{++}) = -(ħ + √(ħ^2 - c^2))/(2√(ħ^2 - c^2)) ln(...) - (ħ - √(ħ^2 - c^2))/...`. -/
theorem partialEntanglementEntropy_pp_eq_neg_cd {ħ c : ℝ} (hħ : 0 < ħ) (hc : |c| < ħ) :
    partialEntanglementEntropy true true ħ c (-c) =
      -((ħ + Real.sqrt (ħ ^ 2 - c ^ 2)) / (2 * Real.sqrt (ħ ^ 2 - c ^ 2)) *
          Real.log ((ħ + Real.sqrt (ħ ^ 2 - c ^ 2)) / (2 * Real.sqrt (ħ ^ 2 - c ^ 2))) +
        (ħ - Real.sqrt (ħ ^ 2 - c ^ 2)) / (2 * Real.sqrt (ħ ^ 2 - c ^ 2)) *
          Real.log ((ħ - Real.sqrt (ħ ^ 2 - c ^ 2)) / (2 * Real.sqrt (ħ ^ 2 - c ^ 2)))) := by
  have hd : |-c| < ħ := by rwa [abs_neg]
  have hsq_pos : 0 < Real.sqrt (ħ ^ 2 - c ^ 2) := by
    rw [abs_lt] at hc
    exact Real.sqrt_pos.mpr (by nlinarith)
  have h1 : reducedEigenval1 ħ c (-c) =
      (ħ + Real.sqrt (ħ ^ 2 - c ^ 2)) / (2 * Real.sqrt (ħ ^ 2 - c ^ 2)) := by
    rw [reducedEigenval1_def, chiralScalePlus_neg_self, chiralScaleMinus_neg_self]
    field_simp [hsq_pos.ne']
    ring
  have h2 : -reducedEigenval2 ħ c (-c) =
      (ħ - Real.sqrt (ħ ^ 2 - c ^ 2)) / (2 * Real.sqrt (ħ ^ 2 - c ^ 2)) := by
    rw [reducedEigenval2_def, chiralScalePlus_neg_self, chiralScaleMinus_neg_self]
    field_simp [hsq_pos.ne']
    ring
  rw [partialEntanglementEntropy_pp_formula hħ hc hd, h1, h2]

/-- Opposite-deformation specialization `c = -d` (`|c| < ħ`) for `E_p(W_{+-}) = E_p(W_{-+})`
(Eq. (52b)): `W_{+-}` and `W_{-+}` remain maximally entangled with `E_p = ln 2` for every
`c = -d`. -/
theorem partialEntanglementEntropy_pm_eq_neg_cd (ħ c : ℝ) :
    partialEntanglementEntropy true false ħ c (-c) = Real.log 2 := by
  have hq1 : reducedEigenvalDiff1 ħ c (-c) = 1 / 2 := by
    unfold reducedEigenvalDiff1
    rw [chiralScalePlus_neg_self, chiralScaleMinus_neg_self]
    simp
  have hq2 : reducedEigenvalDiff2 ħ c (-c) = 1 / 2 := by
    unfold reducedEigenvalDiff2
    rw [chiralScalePlus_neg_self, chiralScaleMinus_neg_self]
    simp
  simp only [partialEntanglementEntropy, Bool.true_eq_false, ↓reduceIte,
    absVonNeumannEntropy2_def, hq1, hq2]
  have habs : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  rw [habs, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
  ring

/-- Undeformed commutative limit `c = d = 0` (`0 < ħ`, line 648): `E_p(W_{++}) = E_p(W_{--}) = 0`
(unentangled product eigenstates) and `E_p(W_{+-}) = E_p(W_{-+}) = ln 2` (maximally entangled
Bell-like states). -/
theorem partialEntanglementEntropy_zero {ħ : ℝ} (hħ : 0 < ħ) :
    partialEntanglementEntropy true true ħ 0 0 = 0 ∧
    partialEntanglementEntropy true false ħ 0 0 = Real.log 2 := by
  refine ⟨?_, ?_⟩
  · simp only [partialEntanglementEntropy, ↓reduceIte]
    exact absVonNeumannEntropy2_reducedEigenvals_zero hħ
  · simpa using partialEntanglementEntropy_pm_eq_neg_cd ħ 0

private noncomputable def entPlusAuxiliary (u : ℝ) : ℝ :=
  -((1 + u) * Real.log (1 + u) + u * Real.log u)

private lemma entPlusAuxiliary_strictMonoOn :
    StrictMonoOn entPlusAuxiliary (Set.Icc 0 (2 / 21)) := by
  have hcont : ContinuousOn entPlusAuxiliary (Set.Icc 0 (2 / 21)) := by
    unfold entPlusAuxiliary
    refine ContinuousOn.neg (ContinuousOn.add ?_ ?_)
    · exact (continuous_const.add continuous_id).continuousOn.mul
        ((continuous_const.add continuous_id).continuousOn.log fun x hx ↦ by
          dsimp; linarith [hx.1])
    · exact Real.continuous_mul_log.continuousOn
  have hderiv : ∀ x ∈ interior (Set.Icc (0 : ℝ) (2 / 21)),
      HasDerivWithinAt entPlusAuxiliary (-(Real.log (1 + x) + Real.log x + 2))
        (interior (Set.Icc 0 (2 / 21))) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := hx.1
    have h1x : 0 < 1 + x := by linarith
    have hd1 := ((hasDerivAt_id x).const_add 1).mul
      (((hasDerivAt_id x).const_add 1).log h1x.ne')
    have hd2 := (hasDerivAt_id x).mul ((hasDerivAt_id x).log hx0.ne')
    have hsum : HasDerivAt entPlusAuxiliary (-(Real.log (1 + x) + Real.log x + 2)) x := by
      have heq : (-(1 * Real.log (1 + id x) + (1 + id x) * (1 / (1 + id x)) +
          (1 * Real.log (id x) + id x * (1 / id x)))) = -(Real.log (1 + x) + Real.log x + 2) := by
        simp only [id_eq]
        field_simp [h1x.ne', hx0.ne']
        ring
      rw [← heq]
      exact (hd1.add hd2).neg
    exact hsum.hasDerivWithinAt
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (2 / 21)) hcont hderiv fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx0 : 0 < x := hx.1
  have h1x : 0 < 1 + x := by linarith
  have hprod_lt : x * (1 + x) < Real.exp (-2) := by
    have h1 : x * (1 + x) ≤ (2 / 21 : ℝ) * (1 + 2 / 21) :=
      mul_le_mul hx.2.le (by linarith [hx.2]) (by positivity) (by positivity)
    have hstep : (9 / 10 : ℝ) ≤ Real.exp (-1 / 10) := by
      have := Real.add_one_le_exp (-1 / 10 : ℝ)
      linarith
    have hpow : (9 / 10 : ℝ) ^ 20 ≤ Real.exp (-2) := by
      calc
        (9 / 10 : ℝ) ^ 20 ≤ (Real.exp (-1 / 10)) ^ 20 := by gcongr
        _ = Real.exp ((20 : ℕ) * (-1 / 10 : ℝ)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-2) := by norm_num
    linarith
  have hlog : Real.log (x * (1 + x)) < -2 := by
    have h := Real.log_lt_log (mul_pos hx0 h1x) hprod_lt
    rwa [Real.log_exp] at h
  rw [Real.log_mul hx0.ne' h1x.ne'] at hlog
  linarith

/-- Strict monotonicity of `E_p(W_{++}) = E_p(W_{--})` with respect to `|c|` in the perturbative
regime `|c| ≤ (2/5) ħ` when `c = d` (Eq. (51a), line 666). -/
theorem partialEntanglementEntropy_pp_cd_strictMono {ħ c₁ c₂ : ℝ}
    (hħ : 0 < ħ) (hc₁ : 0 ≤ c₁) (h12 : c₁ < c₂) (hc₂ : c₂ ≤ (2 / 5) * ħ) :
    partialEntanglementEntropy true true ħ c₁ c₁ <
      partialEntanglementEntropy true true ħ c₂ c₂ := by
  have hc₁_lt : |c₁| < ħ := by
    rw [abs_of_nonneg hc₁]
    linarith
  have hc₂_nonneg : 0 ≤ c₂ := le_trans hc₁ h12.le
  have hc₂_lt : |c₂| < ħ := by
    rw [abs_of_nonneg hc₂_nonneg]
    linarith
  have hval : ∀ {c : ℝ}, 0 ≤ c → c < ħ →
      partialEntanglementEntropy true true ħ c c =
        entPlusAuxiliary (c ^ 2 / (2 * (ħ ^ 2 - c ^ 2))) := by
    intro c hc0 hch
    have habs : |c| < ħ := by rwa [abs_of_nonneg hc0]
    rw [partialEntanglementEntropy_pp_eq_cd hħ habs, entPlusAuxiliary]
    have hden : ħ ^ 2 - c ^ 2 ≠ 0 := by nlinarith
    have h1 : 1 + c ^ 2 / (2 * (ħ ^ 2 - c ^ 2)) =
        (2 * ħ ^ 2 - c ^ 2) / (2 * (ħ ^ 2 - c ^ 2)) := by
      field_simp [hden]
      ring
    rw [h1]
  rw [hval hc₁ (by linarith), hval hc₂_nonneg (by linarith)]
  refine entPlusAuxiliary_strictMonoOn ?_ ?_ ?_
  · refine ⟨div_nonneg (sq_nonneg c₁) (by nlinarith), ?_⟩
    have hd : 0 < 2 * (ħ ^ 2 - c₁ ^ 2) := by nlinarith
    rw [div_le_div_iff₀ hd (by norm_num)]
    nlinarith
  · refine ⟨div_nonneg (sq_nonneg c₂) (by nlinarith), ?_⟩
    have hd : 0 < 2 * (ħ ^ 2 - c₂ ^ 2) := by nlinarith
    rw [div_le_div_iff₀ hd (by norm_num)]
    nlinarith
  · have hd1 : 0 < 2 * (ħ ^ 2 - c₁ ^ 2) := by nlinarith
    have hd2 : 0 < 2 * (ħ ^ 2 - c₂ ^ 2) := by nlinarith
    rw [div_lt_div_iff₀ hd1 hd2]
    have hsq : c₁ ^ 2 < c₂ ^ 2 := by nlinarith
    nlinarith

private noncomputable def entMinusAuxiliary (v : ℝ) : ℝ :=
  -((1 / 2 + v) * Real.log (1 / 2 + v) + (1 / 2 - v) * Real.log (1 / 2 - v))

private lemma entMinusAuxiliary_strictAntiOn :
    StrictAntiOn entMinusAuxiliary (Set.Icc 0 (1 / 3)) := by
  have hcont : ContinuousOn entMinusAuxiliary (Set.Icc 0 (1 / 3)) := by
    unfold entMinusAuxiliary
    refine ContinuousOn.neg (ContinuousOn.add ?_ ?_)
    · exact (continuous_const.add continuous_id).continuousOn.mul
        ((continuous_const.add continuous_id).continuousOn.log fun x hx ↦ by
          dsimp; linarith [hx.1])
    · exact (continuous_const.sub continuous_id).continuousOn.mul
        ((continuous_const.sub continuous_id).continuousOn.log fun x hx ↦ by
          dsimp; linarith [hx.2])
  have hderiv : ∀ x ∈ interior (Set.Icc (0 : ℝ) (1 / 3)),
      HasDerivWithinAt entMinusAuxiliary (Real.log (1 / 2 - x) - Real.log (1 / 2 + x))
        (interior (Set.Icc 0 (1 / 3))) x := by
    intro x hx
    rw [interior_Icc] at hx
    have h1 : 0 < 1 / 2 + x := by linarith [hx.1]
    have h2 : 0 < 1 / 2 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 + t) * Real.log (1 / 2 + t))
        (1 * Real.log (1 / 2 + x) + (1 / 2 + x) * (1 / (1 / 2 + x))) x :=
      ((hasDerivAt_id x).const_add (1 / 2)).mul
        (((hasDerivAt_id x).const_add (1 / 2)).log h1.ne')
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 - t) * Real.log (1 / 2 - t))
        ((0 - 1) * Real.log (1 / 2 - x) + (1 / 2 - x) * ((0 - 1) / (1 / 2 - x))) x :=
      ((hasDerivAt_const x (1 / 2)).sub (hasDerivAt_id x)).mul
        (((hasDerivAt_const x (1 / 2)).sub (hasDerivAt_id x)).log h2.ne')
    have hsum : HasDerivAt entMinusAuxiliary (Real.log (1 / 2 - x) - Real.log (1 / 2 + x)) x := by
      have heq : (-(1 * Real.log (1 / 2 + x) + (1 / 2 + x) * (1 / (1 / 2 + x)) +
          ((0 - 1) * Real.log (1 / 2 - x) + (1 / 2 - x) * ((0 - 1) / (1 / 2 - x))))) =
          Real.log (1 / 2 - x) - Real.log (1 / 2 + x) := by
        rw [mul_one_div_cancel h1.ne', mul_div_cancel₀ (0 - 1) h2.ne']
        ring
      rw [← heq]
      exact (hd1.add hd2).neg
    exact hsum.hasDerivWithinAt
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 (1 / 3)) hcont hderiv fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have h2 : 0 < 1 / 2 - x := by linarith [hx.2]
  have hlt : 1 / 2 - x < 1 / 2 + x := by linarith [hx.1]
  linarith [Real.log_lt_log h2 hlt]

/-- Strict anti-monotonicity of `E_p(W_{+-}) = E_p(W_{-+})` with respect to `|c|` in the
perturbative regime `|c| ≤ (1/2) ħ` when `c = d` (Eq. (51b), line 667). -/
theorem partialEntanglementEntropy_pm_cd_strictAnti {ħ c₁ c₂ : ℝ}
    (hħ : 0 < ħ) (hc₁ : 0 ≤ c₁) (h12 : c₁ < c₂) (hc₂ : c₂ ≤ (1 / 2) * ħ) :
    partialEntanglementEntropy true false ħ c₂ c₂ <
      partialEntanglementEntropy true false ħ c₁ c₁ := by
  have hc₂_nonneg : 0 ≤ c₂ := le_trans hc₁ h12.le
  have hval : ∀ {c : ℝ}, 0 ≤ c → c ≤ (1 / 2) * ħ →
      partialEntanglementEntropy true false ħ c c =
        entMinusAuxiliary (ħ * c / (2 * (ħ ^ 2 - c ^ 2))) := by
    intro c hc0 hch
    have habs : |c| < ħ := by
      rw [abs_of_nonneg hc0]
      linarith
    rw [partialEntanglementEntropy_pm_eq_cd habs, absVonNeumannEntropy2_def, entMinusAuxiliary]
    have hden : ħ ^ 2 - c ^ 2 ≠ 0 := by nlinarith
    have h1 : (ħ ^ 2 + ħ * c - c ^ 2) / (2 * (ħ ^ 2 - c ^ 2)) =
        1 / 2 + ħ * c / (2 * (ħ ^ 2 - c ^ 2)) := by
      field_simp [hden]
      ring
    have h2 : (ħ ^ 2 - ħ * c - c ^ 2) / (2 * (ħ ^ 2 - c ^ 2)) =
        1 / 2 - ħ * c / (2 * (ħ ^ 2 - c ^ 2)) := by
      field_simp [hden]
      ring
    have hp1 : 0 ≤ 1 / 2 + ħ * c / (2 * (ħ ^ 2 - c ^ 2)) := by
      have : 0 ≤ ħ * c / (2 * (ħ ^ 2 - c ^ 2)) := div_nonneg (by positivity) (by nlinarith)
      linarith
    have hp2 : 0 ≤ 1 / 2 - ħ * c / (2 * (ħ ^ 2 - c ^ 2)) := by
      have hd : 0 < 2 * (ħ ^ 2 - c ^ 2) := by nlinarith
      rw [sub_nonneg, div_le_div_iff₀ hd (by norm_num)]
      nlinarith
    rw [h1, h2, abs_of_nonneg hp1, abs_of_nonneg hp2]
  rw [hval hc₁ (by linarith), hval hc₂_nonneg hc₂]
  refine entMinusAuxiliary_strictAntiOn ?_ ?_ ?_
  · refine ⟨div_nonneg (by positivity) (by nlinarith), ?_⟩
    have hd : 0 < 2 * (ħ ^ 2 - c₁ ^ 2) := by nlinarith
    rw [div_le_div_iff₀ hd (by norm_num)]
    nlinarith
  · refine ⟨div_nonneg (by positivity) (by nlinarith), ?_⟩
    have hd : 0 < 2 * (ħ ^ 2 - c₂ ^ 2) := by nlinarith
    rw [div_le_div_iff₀ hd (by norm_num)]
    nlinarith
  · have hd1 : 0 < 2 * (ħ ^ 2 - c₁ ^ 2) := by nlinarith
    have hd2 : 0 < 2 * (ħ ^ 2 - c₂ ^ 2) := by nlinarith
    rw [div_lt_div_iff₀ hd1 hd2]
    have hsub : 0 < c₂ - c₁ := sub_pos.mpr h12
    have hcub : 0 ≤ ħ * c₁ * c₂ * (c₂ - c₁) := by positivity
    have hcub2 : 0 < ħ ^ 2 * (ħ * (c₂ - c₁)) := by positivity
    nlinarith

end ReducedEigenstatesAndEntropy

end Papers.arxiv_2603_23411
