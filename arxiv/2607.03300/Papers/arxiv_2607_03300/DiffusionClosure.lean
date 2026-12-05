module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucija Nora Farkaš, Sebastian Morel Balbi,
   Hrvoje Štefančić, István Zoltán Kiss, Vinko Zlatić, "Variance of the $SIS$ Epidemic on
   Networks: A Diffusion Approximation", arXiv:2607.03300 (v1),
   https://arxiv.org/abs/2607.03300v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.HypergeometricMoments
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2607_03300.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Hypergeometric Neighborhood Closure, Jacobian, and Diffusion Matrices

This module formalizes Section 3.1 (`sec:approx-pm-sk`) and Tables 1–3 of Farkaš, Morel Balbi,
Štefančić, Kiss, and Zlatić, *Variance of the SIS Epidemic on Networks: A Diffusion Approximation*
(`arXiv:2607.03300v1`):

1. **Hypergeometric neighborhood closure and macroscopic wedge identities** (Eqs. `eq: P(m|S,k)`
   and the wedge approximations): finite-population hypergeometric expectations
   `hypergeom_joint_descFactorial_expectation`, `hypergeom_wedgeSSI_expectation`, and
   `hypergeom_wedgeISI_expectation` under `TauCeti.Probability.hypergeometricMeasure`, together
   with their large-`N` macroscopic closure identities `macro_rStar_closure`,
   `macro_wedgeSSI_closure`, and `macro_wedgeISI_closure`.
2. **Equivalent formulations of the star-motif factor `κ^{(r)}`** (Eq. `eq: mu over phiSk` and
   conditional degree expectations): `starFactor_one`, `starFactor_eq_cond_descFactorial`, and
   `starFactor_eq_cond_choose`.
3. **Closed deterministic drift derivatives and Jacobian matrix `J`** (Eq. `eq:closed-drift` and
   Table 1): `hasDerivAt_closedDrift_coord` verifying all nine partial derivatives
   `∂(closedDrift_a)/∂x_b = J_{a,b}`.
4. **Falling-factorial jump outer products, diffusion matrices `B^{S → I}` and `B^{I → S}`, and
   symmetry** (Tables 2 and 3): exact falling-factorial polynomial decompositions
   `infectionJumpOuter_eq_descPoly` and `recoveryJumpOuter_eq_descPoly`, their large-`N`
   hypergeometric closure evaluations `macroClosureExpectS_infectionJumpDescPoly` and
   `macroClosureExpectI_recoveryJumpDescPoly`, and matrix symmetry
   `infectionDiffusionMatrix_isSymm`, `recoveryDiffusionMatrix_isSymm`,
   `totalDiffusionMatrix_isSymm`, and `lyapunovRHS_isSymm`.

## Main declarations

- `Papers.arxiv_2607_03300.hypergeom_joint_descFactorial_expectation`,
  `Papers.arxiv_2607_03300.hypergeom_wedgeSSI_expectation`,
  `Papers.arxiv_2607_03300.hypergeom_wedgeISI_expectation`,
  `Papers.arxiv_2607_03300.macro_rStar_closure`,
  `Papers.arxiv_2607_03300.macro_wedgeSSI_closure`,
  `Papers.arxiv_2607_03300.macro_wedgeISI_closure`.
- `Papers.arxiv_2607_03300.starFactor_one`,
  `Papers.arxiv_2607_03300.starFactor_eq_cond_descFactorial`,
  `Papers.arxiv_2607_03300.starFactor_eq_cond_choose`.
- `Papers.arxiv_2607_03300.hasDerivAt_closedDrift_coord`.
- `Papers.arxiv_2607_03300.infectionJumpOuter_eq_descPoly`,
  `Papers.arxiv_2607_03300.recoveryJumpOuter_eq_descPoly`,
  `Papers.arxiv_2607_03300.macroClosureExpectS_infectionJumpDescPoly`,
  `Papers.arxiv_2607_03300.macroClosureExpectI_recoveryJumpDescPoly`,
  `Papers.arxiv_2607_03300.infectionDiffusionMatrix_isSymm`,
  `Papers.arxiv_2607_03300.recoveryDiffusionMatrix_isSymm`,
  `Papers.arxiv_2607_03300.totalDiffusionMatrix_isSymm`,
  `Papers.arxiv_2607_03300.lyapunovRHS_isSymm`.

## Source correspondence

- `MainForSubmission.tex` (`arXiv:2607.03300v1`): Section 3.1
  (`sec:approx-pm-sk`), Eq. `eq: P(m|S,k)`, Eq. `eq: mu over phiSk`, Eq. `eq: muI over phiSk`,
  Eq. `eq:closed-drift`, Table 1 (`tab:Jacobian-matrix-elements`), Table 2
  (`tab:infection-diffusion-matrix-elements`), and Table 3
  (`tab:recovery-diffusion-matrix-elements`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_03300

open scoped Matrix Nat
open ProbabilityTheory TauCeti.Probability

/-! ### Hypergeometric Neighborhood Closure & Macroscopic Wedge Identities -/

/-- Exact joint falling-factorial expectation `𝔼[(m)_a (k - m)_b]` when `m` is drawn from the
hypergeometric half-edge pool `hypergeometricMeasure (X_SS + X_SI) X_SI k`. -/
theorem hypergeom_joint_descFactorial_expectation {X_SS X_SI k a b : ℕ}
    (hk : k ≤ X_SS + X_SI) (hab : a + b ≤ k) :
    ∫ m, (m.descFactorial a : ℝ) * ((k - m).descFactorial b : ℝ)
        ∂hypergeometricMeasure (X_SS + X_SI) X_SI k =
      (((X_SI.descFactorial a : ℝ) * (X_SS.descFactorial b : ℝ)) /
        (((X_SS + X_SI).descFactorial (a + b) : ℕ) : ℝ)) *
        (k.descFactorial (a + b) : ℝ) := by
  have hK : X_SI ≤ X_SS + X_SI := by omega
  have hsub : (X_SS + X_SI) - X_SI = X_SS := by omega
  rw [integral_descFactorial_mul_sub_hypergeometricMeasure hK hk hab, hsub]
  ring

/-- Finite-population hypergeometric expectation of the `S-S-I` wedge factor `m (k - m)` for a
susceptible vertex of degree `k ≥ 2`. -/
theorem hypergeom_wedgeSSI_expectation {X_SS X_SI k : ℕ}
    (hk2 : 2 ≤ k) (hk : k ≤ X_SS + X_SI) :
    ∫ m, (m : ℝ) * ((k : ℝ) - (m : ℝ))
        ∂hypergeometricMeasure (X_SS + X_SI) X_SI k =
      (((X_SI : ℝ) * (X_SS : ℝ)) / (((X_SS + X_SI).descFactorial 2 : ℕ) : ℝ)) *
        (k.descFactorial 2 : ℝ) := by
  have hK : X_SI ≤ X_SS + X_SI := by omega
  have hsub : (X_SS + X_SI) - X_SI = X_SS := by omega
  have hN2 : (((X_SS + X_SI).descFactorial 2 : ℕ) : ℝ) =
      ((X_SS + X_SI : ℕ) : ℝ) * (((X_SS + X_SI) - 1 : ℕ) : ℝ) := by
    simp [Nat.descFactorial_succ, Nat.mul_comm]
  have hk_desc2 : (k.descFactorial 2 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    simp [Nat.descFactorial_succ, Nat.mul_comm]
  rw [integral_mul_sub_hypergeometricMeasure hK hk hk2, hsub, hN2, hk_desc2]
  ring

/-- Finite-population hypergeometric expectation of twice the `I-S-I` wedge count `2 \binom{m}{2}`
for a susceptible vertex of degree `k ≤ X_SS + X_SI`. -/
theorem hypergeom_wedgeISI_expectation {X_SS X_SI k : ℕ}
    (hk : k ≤ X_SS + X_SI) :
    ∫ m, (2 : ℝ) * ((m.choose 2 : ℕ) : ℝ)
        ∂hypergeometricMeasure (X_SS + X_SI) X_SI k =
      ((X_SI.descFactorial 2 : ℝ) / (((X_SS + X_SI).descFactorial 2 : ℕ) : ℝ)) *
        (k.descFactorial 2 : ℝ) := by
  have hK : X_SI ≤ X_SS + X_SI := by omega
  have h_integrand : (fun m : ℕ ↦ (2 : ℝ) * ((m.choose 2 : ℕ) : ℝ)) =
      fun m : ℕ ↦ (m.descFactorial 2 : ℝ) := by
    ext m
    have hnat : 2 * m.choose 2 = m.descFactorial 2 := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      simp
    exact_mod_cast hnat
  rw [h_integrand, TauCeti.Probability.integral_descFactorial_hypergeometricMeasure hK hk 2]
  ring

/-- General large-`N` macroscopic closure identity expressing the `r`-th falling-factorial
degree sum in terms of `starFactor` (`κ_S^{(r)}`) when `r ≥ 1`. -/
theorem macro_rStar_closure {kMin kMax r : ℕ} {ϕJoint : ℕ → ℝ} {ϕS ϕSI ϕSS c : ℝ}
    (hr : 1 ≤ r) (h_half : ∑ k ∈ Finset.Icc kMin kMax, (k : ℝ) * ϕJoint k = ϕSI + ϕSS)
    (hS_def : ϕS = ∑ k ∈ Finset.Icc kMin kMax, ϕJoint k)
    (hS : ϕS ≠ 0) (h_edge : ϕSI + ϕSS ≠ 0) :
    (c / (ϕSI + ϕSS) ^ r) *
        ∑ k ∈ Finset.Icc kMin kMax, (k.descFactorial r : ℝ) * ϕJoint k =
      starFactor kMin kMax ϕJoint r * (c / ϕS ^ (r - 1)) := by
  have hr1 : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  have hS_pow : ϕS ^ (r - 1) ≠ 0 := pow_ne_zero _ hS
  have hedge_pow : (ϕSI + ϕSS) ^ r ≠ 0 := pow_ne_zero _ h_edge
  rw [starFactor_def, ← hS_def, h_half]
  field_simp [hS_pow, hedge_pow]

/-- Large-`N` macroscopic `S-S-I` wedge closure identity:
`(ϕ([SI]) ϕ([SS]) / (ϕ([SI]) + ϕ([SS]))^2) ∑_k (k)_2 ϕ(S, k) = κ_S^{(2)} ϕ([SI]) ϕ([SS]) / ϕ(S)`. -/
theorem macro_wedgeSSI_closure {kMin kMax : ℕ} {ϕJoint : ℕ → ℝ} {ϕS ϕSI ϕSS : ℝ}
    (h_half : ∑ k ∈ Finset.Icc kMin kMax, (k : ℝ) * ϕJoint k = ϕSI + ϕSS)
    (hS_def : ϕS = ∑ k ∈ Finset.Icc kMin kMax, ϕJoint k)
    (hS : ϕS ≠ 0) (h_edge : ϕSI + ϕSS ≠ 0) :
    (ϕSI * ϕSS / (ϕSI + ϕSS) ^ 2) *
        ∑ k ∈ Finset.Icc kMin kMax, (k.descFactorial 2 : ℝ) * ϕJoint k =
      starFactor kMin kMax ϕJoint 2 * (ϕSI * ϕSS / ϕS) := by
  simpa using macro_rStar_closure (r := 2) (c := ϕSI * ϕSS)
    (by omega) h_half hS_def hS h_edge

/-- Large-`N` macroscopic `I-S-I` wedge closure identity:
`(ϕ([SI])^2 / (ϕ([SI]) + ϕ([SS]))^2) ∑_k (k)_2 ϕ(S, k) = κ_S^{(2)} ϕ([SI])^2 / ϕ(S)`. -/
theorem macro_wedgeISI_closure {kMin kMax : ℕ} {ϕJoint : ℕ → ℝ} {ϕS ϕSI ϕSS : ℝ}
    (h_half : ∑ k ∈ Finset.Icc kMin kMax, (k : ℝ) * ϕJoint k = ϕSI + ϕSS)
    (hS_def : ϕS = ∑ k ∈ Finset.Icc kMin kMax, ϕJoint k)
    (hS : ϕS ≠ 0) (h_edge : ϕSI + ϕSS ≠ 0) :
    (ϕSI ^ 2 / (ϕSI + ϕSS) ^ 2) *
        ∑ k ∈ Finset.Icc kMin kMax, (k.descFactorial 2 : ℝ) * ϕJoint k =
      starFactor kMin kMax ϕJoint 2 * (ϕSI ^ 2 / ϕS) := by
  simpa using macro_rStar_closure (r := 2) (c := ϕSI ^ 2)
    (by omega) h_half hS_def hS h_edge

/-! ### Equivalent Formulations of the Star-Motif Factor `κ^{(r)}` -/

/-- Normalization identity `κ^{(1)} = 1` whenever the mean half-edge density is nonzero. -/
theorem starFactor_one {kMin kMax : ℕ} {ϕJoint : ℕ → ℝ}
    (h_mean : ∑ k ∈ Finset.Icc kMin kMax, (k : ℝ) * ϕJoint k ≠ 0) :
    starFactor kMin kMax ϕJoint 1 = 1 := by
  rw [starFactor_def]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.descFactorial_one, pow_one]
  exact div_self h_mean

/-- Equivalence between the joint-measure formula (Eq. `eq: mu over phiSk`) and the conditional
falling-factorial ratio `κ_S^{(r)} = ⟨(k)_r | S⟩ / ⟨k | S⟩^r` for `r ≥ 1`. -/
theorem starFactor_eq_cond_descFactorial {kMin kMax r : ℕ} {ϕJoint P_cond : ℕ → ℝ}
    {ϕS : ℝ} (hr : 1 ≤ r) (hS_def : ϕS = ∑ k ∈ Finset.Icc kMin kMax, ϕJoint k)
    (hS : ϕS ≠ 0) (hP : ∀ k ∈ Finset.Icc kMin kMax, P_cond k = ϕJoint k / ϕS) :
    starFactor kMin kMax ϕJoint r =
      (∑ k ∈ Finset.Icc kMin kMax, (k.descFactorial r : ℝ) * P_cond k) /
        (∑ k ∈ Finset.Icc kMin kMax, (k : ℝ) * P_cond k) ^ r := by
  have hnum : ∑ k ∈ Finset.Icc kMin kMax, (k.descFactorial r : ℝ) * P_cond k =
      (∑ k ∈ Finset.Icc kMin kMax, (k.descFactorial r : ℝ) * ϕJoint k) / ϕS := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hP k hk]
    ring
  have hden : ∑ k ∈ Finset.Icc kMin kMax, (k : ℝ) * P_cond k =
      (∑ k ∈ Finset.Icc kMin kMax, (k : ℝ) * ϕJoint k) / ϕS := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hP k hk]
    ring
  have hr1 : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  have hϕS_pow : ϕS ^ r = ϕS ^ (r - 1) * ϕS := by
    conv_lhs => rw [← hr1, pow_succ]
  rw [starFactor_def, ← hS_def, hnum, hden, div_pow, hϕS_pow]
  by_cases hsum : ∑ k ∈ Finset.Icc kMin kMax, (k : ℝ) * ϕJoint k = 0
  · simp [hsum, (zero_pow (by omega : r ≠ 0) : (0 : ℝ) ^ r = 0)]
  · have hsum_pow : (∑ k ∈ Finset.Icc kMin kMax, (k : ℝ) * ϕJoint k) ^ r ≠ 0 :=
      pow_ne_zero r hsum
    have hϕS_r1 : ϕS ^ (r - 1) ≠ 0 := pow_ne_zero (r - 1) hS
    field_simp [hS, hϕS_r1, hsum_pow]

/-- Equivalence between `κ_S^{(r)}` and the conditional binomial-coefficient ratio
`⟨\binom{k}{r} | S⟩ / (⟨k | S⟩^r / r!)` for `r ≥ 1`. -/
theorem starFactor_eq_cond_choose {kMin kMax r : ℕ} {ϕJoint P_cond : ℕ → ℝ}
    {ϕS : ℝ} (hr : 1 ≤ r) (hS_def : ϕS = ∑ k ∈ Finset.Icc kMin kMax, ϕJoint k)
    (hS : ϕS ≠ 0) (hP : ∀ k ∈ Finset.Icc kMin kMax, P_cond k = ϕJoint k / ϕS) :
    starFactor kMin kMax ϕJoint r =
      (∑ k ∈ Finset.Icc kMin kMax, (k.choose r : ℝ) * P_cond k) /
        ((∑ k ∈ Finset.Icc kMin kMax, (k : ℝ) * P_cond k) ^ r / (r.factorial : ℝ)) := by
  rw [starFactor_eq_cond_descFactorial hr hS_def hS hP]
  have hnum : ∑ k ∈ Finset.Icc kMin kMax, (k.descFactorial r : ℝ) * P_cond k =
      (∑ k ∈ Finset.Icc kMin kMax, (k.choose r : ℝ) * P_cond k) * (r.factorial : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnat : k.descFactorial r = k.choose r * r.factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
    have hcast : (k.descFactorial r : ℝ) = (k.choose r : ℝ) * (r.factorial : ℝ) := by
      exact_mod_cast hnat
    rw [hcast]
    ring
  have hfac_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [hnum, div_div_eq_mul_div]

/-! ### Closed Drift Partial Derivatives and Jacobian Matrix `J` (Table 1) -/

private lemma hasDerivAt_closedDrift_zero_zero (β γ kAvg κ2S : ℝ) (x : Fin 3 → ℝ) :
    HasDerivAt (fun t ↦ closedDrift β γ kAvg κ2S (Function.update x 0 t) 0)
      (jacobianMatrix β γ κ2S x 0 0) (x 0) := by
  have hfun : (fun t ↦ closedDrift β γ kAvg κ2S (Function.update x 0 t) 0) =
      fun t ↦ -β * x 1 + γ * (1 - t) := by
    ext t
    simp
  rw [hfun]
  simp only [jacobianMatrix_apply]
  have hd : HasDerivAt (fun t : ℝ ↦ -β * x 1 + γ * (1 - t)) (0 + γ * (0 - 1)) (x 0) :=
    (hasDerivAt_const (x 0) (-β * x 1)).add
      (((hasDerivAt_const (x 0) (1 : ℝ)).sub (hasDerivAt_id (x 0))).const_mul γ)
  exact hd.congr_deriv (by ring)

private lemma hasDerivAt_closedDrift_zero_one (β γ kAvg κ2S : ℝ) (x : Fin 3 → ℝ) :
    HasDerivAt (fun t ↦ closedDrift β γ kAvg κ2S (Function.update x 1 t) 0)
      (jacobianMatrix β γ κ2S x 0 1) (x 1) := by
  have hfun : (fun t ↦ closedDrift β γ kAvg κ2S (Function.update x 1 t) 0) =
      fun t ↦ -β * t + γ * (1 - x 0) := by
    ext t
    simp
  rw [hfun, jacobianMatrix_apply]
  have hd := ((hasDerivAt_id (x 1)).const_mul (-β)).add_const (γ * (1 - x 0))
  exact hd.congr_deriv (by ring)

private lemma hasDerivAt_closedDrift_zero_two (β γ kAvg κ2S : ℝ) (x : Fin 3 → ℝ) :
    HasDerivAt (fun t ↦ closedDrift β γ kAvg κ2S (Function.update x 2 t) 0)
      (jacobianMatrix β γ κ2S x 0 2) (x 2) := by
  have hfun : (fun t ↦ closedDrift β γ kAvg κ2S (Function.update x 2 t) 0) =
      fun _ ↦ -β * x 1 + γ * (1 - x 0) := by
    ext t
    simp
  rw [hfun, jacobianMatrix_apply]
  exact hasDerivAt_const (x 2) _

private lemma hasDerivAt_closedDrift_one_zero (β γ kAvg κ2S : ℝ) (x : Fin 3 → ℝ)
    (hx0 : x 0 ≠ 0) :
    HasDerivAt (fun t ↦ closedDrift β γ kAvg κ2S (Function.update x 0 t) 1)
      (jacobianMatrix β γ κ2S x 1 0) (x 0) := by
  have hfun : (fun t ↦ closedDrift β γ kAvg κ2S (Function.update x 0 t) 1) =
      fun t ↦ (β * κ2S * (x 1 * (x 2 - x 1))) * t⁻¹ +
        (-β * x 1 + γ * ((kAvg - 2 * x 1 - x 2) - x 1)) := by
    ext t
    simp only [closedDrift_one, Function.update_self, Function.update_of_ne, Fin.isValue,
      ne_eq, one_ne_zero, not_false_eq_true, Fin.reduceEq, div_eq_mul_inv]
    ring
  rw [hfun, jacobianMatrix_apply]
  have hd := ((hasDerivAt_inv hx0).const_mul (β * κ2S * (x 1 * (x 2 - x 1)))).add_const
    (-β * x 1 + γ * ((kAvg - 2 * x 1 - x 2) - x 1))
  refine hd.congr_deriv ?_
  simp only [div_eq_mul_inv]
  ring

private lemma hasDerivAt_closedDrift_one_one (β γ kAvg κ2S : ℝ) (x : Fin 3 → ℝ) :
    HasDerivAt (fun t ↦ closedDrift β γ kAvg κ2S (Function.update x 1 t) 1)
      (jacobianMatrix β γ κ2S x 1 1) (x 1) := by
  have hfun : (fun t ↦ closedDrift β γ kAvg κ2S (Function.update x 1 t) 1) =
      fun t ↦ (β * κ2S / x 0) * (t * (x 2 - t)) - β * t +
        γ * ((kAvg - 2 * t - x 2) - t) := by
    ext t
    simp only [closedDrift_one, Function.update_self, Function.update_of_ne, Fin.isValue,
      ne_eq, zero_ne_one, not_false_eq_true, Fin.reduceEq]
    ring
  rw [hfun, jacobianMatrix_apply]
  have hprod : HasDerivAt (fun t : ℝ ↦ t * (x 2 - t))
      (1 * (x 2 - x 1) + x 1 * (0 - 1)) (x 1) :=
    (hasDerivAt_id (x 1)).mul ((hasDerivAt_const (x 1) (x 2)).sub (hasDerivAt_id (x 1)))
  have hlin : HasDerivAt (fun t : ℝ ↦ γ * ((kAvg - 2 * t - x 2) - t))
      (γ * (((0 - 2 * 1) - 0) - 1)) (x 1) := by
    convert ((((hasDerivAt_const (x 1) kAvg).sub ((hasDerivAt_id (x 1)).const_mul 2)).sub_const
      (x 2)).sub (hasDerivAt_id (x 1))).const_mul γ using 1
    · ext t
      simp
    · ring
  have hd := ((hprod.const_mul (β * κ2S / x 0)).sub ((hasDerivAt_id (x 1)).const_mul β)).add hlin
  refine hd.congr_deriv ?_
  ring

private lemma hasDerivAt_closedDrift_one_two (β γ kAvg κ2S : ℝ) (x : Fin 3 → ℝ) :
    HasDerivAt (fun t ↦ closedDrift β γ kAvg κ2S (Function.update x 2 t) 1)
      (jacobianMatrix β γ κ2S x 1 2) (x 2) := by
  have hfun : (fun t ↦ closedDrift β γ kAvg κ2S (Function.update x 2 t) 1) =
      fun t ↦ (β * κ2S * x 1 / x 0) * (t - x 1) - β * x 1 +
        γ * ((kAvg - 2 * x 1 - t) - x 1) := by
    ext t
    simp only [closedDrift_one, Function.update_self, Function.update_of_ne, Fin.isValue,
      ne_eq, Fin.reduceEq, not_false_eq_true]
    ring
  rw [hfun, jacobianMatrix_apply]
  have h1 : HasDerivAt (fun t : ℝ ↦ (β * κ2S * x 1 / x 0) * (t - x 1) - β * x 1)
      ((β * κ2S * x 1 / x 0) * (1 - 0)) (x 2) := by
    convert (((hasDerivAt_id (x 2)).sub_const (x 1)).const_mul
      (β * κ2S * x 1 / x 0)).sub_const (β * x 1) using 1
    · ext t
      simp
    · ring
  have h2 : HasDerivAt (fun t : ℝ ↦ γ * ((kAvg - 2 * x 1 - t) - x 1))
      (γ * ((0 - 1) - 0)) (x 2) := by
    convert ((((hasDerivAt_const (x 2) (kAvg - 2 * x 1)).sub (hasDerivAt_id (x 2))).sub_const
      (x 1)).const_mul γ) using 1
    · ext t
      simp
    · ring
  refine (h1.add h2).congr_deriv ?_
  ring

private lemma hasDerivAt_closedDrift_two_zero (β γ kAvg κ2S : ℝ) (x : Fin 3 → ℝ)
    (hx0 : x 0 ≠ 0) :
    HasDerivAt (fun t ↦ closedDrift β γ kAvg κ2S (Function.update x 0 t) 2)
      (jacobianMatrix β γ κ2S x 2 0) (x 0) := by
  have hfun : (fun t ↦ closedDrift β γ kAvg κ2S (Function.update x 0 t) 2) =
      fun t ↦ (-2 * β * κ2S * (x 1 * x 2)) * t⁻¹ + 2 * γ * x 1 := by
    ext t
    simp only [closedDrift_two, Function.update_self, Function.update_of_ne, Fin.isValue,
      ne_eq, one_ne_zero, not_false_eq_true, Fin.reduceEq, div_eq_mul_inv]
    ring
  rw [hfun, jacobianMatrix_apply]
  have hd := ((hasDerivAt_inv hx0).const_mul (-2 * β * κ2S * (x 1 * x 2))).add_const (2 * γ * x 1)
  refine hd.congr_deriv ?_
  simp only [div_eq_mul_inv]
  ring

private lemma hasDerivAt_closedDrift_two_one (β γ kAvg κ2S : ℝ) (x : Fin 3 → ℝ) :
    HasDerivAt (fun t ↦ closedDrift β γ kAvg κ2S (Function.update x 1 t) 2)
      (jacobianMatrix β γ κ2S x 2 1) (x 1) := by
  have hfun : (fun t ↦ closedDrift β γ kAvg κ2S (Function.update x 1 t) 2) =
      fun t ↦ (-2 * β * κ2S * (x 2 / x 0) + 2 * γ) * t := by
    ext t
    simp only [closedDrift_two, Function.update_self, Function.update_of_ne, Fin.isValue,
      ne_eq, zero_ne_one, not_false_eq_true, Fin.reduceEq]
    ring
  rw [hfun, jacobianMatrix_apply]
  simpa using (hasDerivAt_id (x 1)).const_mul (-2 * β * κ2S * (x 2 / x 0) + 2 * γ)

private lemma hasDerivAt_closedDrift_two_two (β γ kAvg κ2S : ℝ) (x : Fin 3 → ℝ) :
    HasDerivAt (fun t ↦ closedDrift β γ kAvg κ2S (Function.update x 2 t) 2)
      (jacobianMatrix β γ κ2S x 2 2) (x 2) := by
  have hfun : (fun t ↦ closedDrift β γ kAvg κ2S (Function.update x 2 t) 2) =
      fun t ↦ (-2 * β * κ2S * (x 1 / x 0)) * t + 2 * γ * x 1 := by
    ext t
    simp only [closedDrift_two, Function.update_self, Function.update_of_ne, Fin.isValue,
      ne_eq, Fin.reduceEq, not_false_eq_true]
    ring
  rw [hfun, jacobianMatrix_apply]
  simpa using ((hasDerivAt_id (x 2)).const_mul (-2 * β * κ2S * (x 1 / x 0))).add_const
    (2 * γ * x 1)

/-- Rigorous partial derivative verification for every entry `(a, b) ∈ Fin 3 × Fin 3` of the
Jacobian matrix `J` (Table 1 of `arXiv:2607.03300v1`): at any state `x` with `x 0 ≠ 0`,
`∂(closedDrift_a)/∂x_b = J_{a,b}`. -/
theorem hasDerivAt_closedDrift_coord (β γ kAvg κ2S : ℝ) (x : Fin 3 → ℝ)
    (hx0 : x 0 ≠ 0) (a b : Fin 3) :
    HasDerivAt (fun t ↦ closedDrift β γ kAvg κ2S (Function.update x b t) a)
      (jacobianMatrix β γ κ2S x a b) (x b) := by
  fin_cases a <;> fin_cases b
  · exact hasDerivAt_closedDrift_zero_zero β γ kAvg κ2S x
  · exact hasDerivAt_closedDrift_zero_one β γ kAvg κ2S x
  · exact hasDerivAt_closedDrift_zero_two β γ kAvg κ2S x
  · exact hasDerivAt_closedDrift_one_zero β γ kAvg κ2S x hx0
  · exact hasDerivAt_closedDrift_one_one β γ kAvg κ2S x
  · exact hasDerivAt_closedDrift_one_two β γ kAvg κ2S x
  · exact hasDerivAt_closedDrift_two_zero β γ kAvg κ2S x hx0
  · exact hasDerivAt_closedDrift_two_one β γ kAvg κ2S x
  · exact hasDerivAt_closedDrift_two_two β γ kAvg κ2S x

/-! ### Falling-Factorial Jump Expansions, Diffusion Matrices (Tables 2–3), and Symmetry -/

/-- Canonical 3D jump vector `(-1, \bar{m} - m, -2\bar{m})` for an infection event `S → I` at a
susceptible vertex with `m` infected neighbors and `\bar{m}` susceptible neighbors. -/
def eventJumpSI (m mbar : ℕ) : Fin 3 → ℝ
  | 0 => -1
  | 1 => (mbar : ℝ) - (m : ℝ)
  | 2 => -2 * (mbar : ℝ)

@[simp]
theorem eventJumpSI_zero (m mbar : ℕ) : eventJumpSI m mbar 0 = -1 := by simp only [eventJumpSI]

@[simp]
theorem eventJumpSI_one (m mbar : ℕ) : eventJumpSI m mbar 1 = (mbar : ℝ) - (m : ℝ) := by
  simp only [eventJumpSI]

@[simp]
theorem eventJumpSI_two (m mbar : ℕ) : eventJumpSI m mbar 2 = -2 * (mbar : ℝ) := by
  simp only [eventJumpSI]

/-- Canonical 3D jump vector `(+1, m - \bar{m}, 2\bar{m})` for a recovery event `I → S` at an
infected vertex with `m` infected neighbors and `\bar{m}` susceptible neighbors. -/
def eventJumpIS (m mbar : ℕ) : Fin 3 → ℝ
  | 0 => 1
  | 1 => (m : ℝ) - (mbar : ℝ)
  | 2 => 2 * (mbar : ℝ)

@[simp]
theorem eventJumpIS_zero (m mbar : ℕ) : eventJumpIS m mbar 0 = 1 := by simp only [eventJumpIS]

@[simp]
theorem eventJumpIS_one (m mbar : ℕ) : eventJumpIS m mbar 1 = (m : ℝ) - (mbar : ℝ) := by
  simp only [eventJumpIS]

@[simp]
theorem eventJumpIS_two (m mbar : ℕ) : eventJumpIS m mbar 2 = 2 * (mbar : ℝ) := by
  simp only [eventJumpIS]

/-- Compatibility between the graph-level jump vector `jumpVecSI` and `eventJumpSI`. -/
theorem jumpVecSI_eq_susInd_mul_eventJumpSI {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (χ : SisConfig V) (i : V) (a : Fin 3) :
    jumpVecSI G χ i a =
      susInd χ i * eventJumpSI (infNeighbors G χ i) (susNeighbors G χ i) a := by
  fin_cases a <;> simp

/-- Compatibility between the graph-level jump vector `jumpVecIS` and `eventJumpIS`. -/
theorem jumpVecIS_eq_sub_susInd_mul_eventJumpIS {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (χ : SisConfig V) (i : V) (a : Fin 3) :
    jumpVecIS G χ i a =
      (1 - susInd χ i) * eventJumpIS (infNeighbors G χ i) (susNeighbors G χ i) a := by
  fin_cases a <;> simp

/-- Falling-factorial monomial `(m)_r (\bar{m})_s` evaluated in `ℝ`. -/
def descMono (m mbar r s : ℕ) : ℝ :=
  (m.descFactorial r : ℝ) * (mbar.descFactorial s : ℝ)

theorem descMono_def (m mbar r s : ℕ) :
    descMono m mbar r s = (m.descFactorial r : ℝ) * (mbar.descFactorial s : ℝ) := by
  simp only [descMono]

private lemma descFactorial_two_real (n : ℕ) :
    (n.descFactorial 2 : ℝ) = (n : ℝ) ^ 2 - (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.descFactorial_succ]
  · have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.mul_one,
      Nat.mul_comm, Nat.cast_mul, hn1]
    ring

private lemma descFactorial_three_real (n : ℕ) :
    (n.descFactorial 3 : ℝ) = (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 2 * (n : ℝ) := by
  rcases lt_or_ge n 3 with hn3 | hn3
  · interval_cases n <;> simp [Nat.descFactorial_succ] <;> ring
  · have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
    have hnat : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
      simp [Nat.descFactorial_succ]
      ring
    rw [hnat]
    push_cast
    rw [hn1, hn2]
    ring

/-- Explicit falling-factorial polynomial expansion of the infection rate-weighted jump outer
product `β m (ΔX^{S → I})_a (ΔX^{S → I})_b` for every `(a, b) ∈ Fin 3 × Fin 3` (Table 2). -/
def infectionJumpDescPoly (β : ℝ) (m mbar : ℕ) (a b : Fin 3) : ℝ :=
  match a, b with
  | 0, 0 => β * descMono m mbar 1 0
  | 0, 1 => -β * (descMono m mbar 1 1 - descMono m mbar 2 0) + β * descMono m mbar 1 0
  | 0, 2 => 2 * β * descMono m mbar 1 1
  | 1, 0 => -β * (descMono m mbar 1 1 - descMono m mbar 2 0) + β * descMono m mbar 1 0
  | 1, 1 => β * (descMono m mbar 1 2 - 2 * descMono m mbar 2 1 + descMono m mbar 3 0) -
      β * (descMono m mbar 1 1 - 3 * descMono m mbar 2 0) + β * descMono m mbar 1 0
  | 1, 2 => -2 * β * (descMono m mbar 1 2 - descMono m mbar 2 1)
  | 2, 0 => 2 * β * descMono m mbar 1 1
  | 2, 1 => -2 * β * (descMono m mbar 1 2 - descMono m mbar 2 1)
  | 2, 2 => 4 * β * (descMono m mbar 1 2 + descMono m mbar 1 1)

/-- Exact falling-factorial polynomial identity for the infection rate-weighted jump outer product
`β m (ΔX^{S → I})_a (ΔX^{S → I})_b` across all nine matrix entries. -/
theorem infectionJumpOuter_eq_descPoly (β : ℝ) (m mbar : ℕ) (a b : Fin 3) :
    β * (m : ℝ) * eventJumpSI m mbar a * eventJumpSI m mbar b =
      infectionJumpDescPoly β m mbar a b := by
  fin_cases a <;> fin_cases b <;>
    simp only [infectionJumpDescPoly, descMono, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      eventJumpSI_zero, eventJumpSI_one, eventJumpSI_two, Nat.descFactorial_zero,
      Nat.descFactorial_one, Nat.cast_one, descFactorial_two_real, descFactorial_three_real] <;>
    ring

/-- Explicit falling-factorial polynomial expansion of the recovery rate-weighted jump outer
product `γ (ΔX^{I → S})_a (ΔX^{I → S})_b` for every `(a, b) ∈ Fin 3 × Fin 3` (Table 3). -/
def recoveryJumpDescPoly (γ : ℝ) (m mbar : ℕ) (a b : Fin 3) : ℝ :=
  match a, b with
  | 0, 0 => γ * descMono m mbar 0 0
  | 0, 1 => γ * (descMono m mbar 1 0 - descMono m mbar 0 1)
  | 0, 2 => 2 * γ * descMono m mbar 0 1
  | 1, 0 => γ * (descMono m mbar 1 0 - descMono m mbar 0 1)
  | 1, 1 => γ * (descMono m mbar 2 0 - 2 * descMono m mbar 1 1 + descMono m mbar 0 2) +
      γ * (descMono m mbar 1 0 + descMono m mbar 0 1)
  | 1, 2 => 2 * γ * (descMono m mbar 1 1 - descMono m mbar 0 2) - 2 * γ * descMono m mbar 0 1
  | 2, 0 => 2 * γ * descMono m mbar 0 1
  | 2, 1 => 2 * γ * (descMono m mbar 1 1 - descMono m mbar 0 2) - 2 * γ * descMono m mbar 0 1
  | 2, 2 => 4 * γ * (descMono m mbar 0 2 + descMono m mbar 0 1)

/-- Exact falling-factorial polynomial identity for the recovery rate-weighted jump outer product
`γ (ΔX^{I → S})_a (ΔX^{I → S})_b` across all nine matrix entries. -/
theorem recoveryJumpOuter_eq_descPoly (γ : ℝ) (m mbar : ℕ) (a b : Fin 3) :
    γ * eventJumpIS m mbar a * eventJumpIS m mbar b =
      recoveryJumpDescPoly γ m mbar a b := by
  fin_cases a <;> fin_cases b <;>
    simp only [recoveryJumpDescPoly, descMono, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      eventJumpIS_zero, eventJumpIS_one, eventJumpIS_two, Nat.descFactorial_zero,
      Nat.descFactorial_one, Nat.cast_one, descFactorial_two_real] <;>
    ring

/-- Large-`N` hypergeometric closure substitution for susceptible-centered falling-factorial
monomials `(m)_r (\bar{m})_s ↦ κ_S^{(r+s)} ϕ([SI])^r ϕ([SS])^s / ϕ(S)^{r+s-1}` (`r + s ≥ 1`). -/
noncomputable def macroClosureMonoS (κ2S κ3S : ℝ) (x : Fin 3 → ℝ) (r s : ℕ) : ℝ :=
  match r + s with
  | 0 => x 0
  | 1 => x 1 ^ r * x 2 ^ s
  | 2 => κ2S * (x 1 ^ r * x 2 ^ s / x 0)
  | _ => κ3S * (x 1 ^ r * x 2 ^ s / x 0 ^ 2)

/-- Evaluation of `infectionJumpDescPoly` under the susceptible-centered large-`N` hypergeometric
closure rule `macroClosureMonoS`, proving all nine entries of `B^{S → I}` in Table 2. -/
theorem macroClosureExpectS_infectionJumpDescPoly (β κ2S κ3S : ℝ) (x : Fin 3 → ℝ)
    (hx0 : x 0 ≠ 0) (a b : Fin 3) :
    (match a, b with
      | 0, 0 => β * macroClosureMonoS κ2S κ3S x 1 0
      | 0, 1 => -β * (macroClosureMonoS κ2S κ3S x 1 1 - macroClosureMonoS κ2S κ3S x 2 0) +
          β * macroClosureMonoS κ2S κ3S x 1 0
      | 0, 2 => 2 * β * macroClosureMonoS κ2S κ3S x 1 1
      | 1, 0 => -β * (macroClosureMonoS κ2S κ3S x 1 1 - macroClosureMonoS κ2S κ3S x 2 0) +
          β * macroClosureMonoS κ2S κ3S x 1 0
      | 1, 1 => β * (macroClosureMonoS κ2S κ3S x 1 2 -
            2 * macroClosureMonoS κ2S κ3S x 2 1 + macroClosureMonoS κ2S κ3S x 3 0) -
          β * (macroClosureMonoS κ2S κ3S x 1 1 - 3 * macroClosureMonoS κ2S κ3S x 2 0) +
          β * macroClosureMonoS κ2S κ3S x 1 0
      | 1, 2 => -2 * β * (macroClosureMonoS κ2S κ3S x 1 2 - macroClosureMonoS κ2S κ3S x 2 1)
      | 2, 0 => 2 * β * macroClosureMonoS κ2S κ3S x 1 1
      | 2, 1 => -2 * β * (macroClosureMonoS κ2S κ3S x 1 2 - macroClosureMonoS κ2S κ3S x 2 1)
      | 2, 2 => 4 * β * (macroClosureMonoS κ2S κ3S x 1 2 + macroClosureMonoS κ2S κ3S x 1 1)) =
      infectionDiffusionMatrix β κ2S κ3S x a b := by
  fin_cases a <;> fin_cases b <;>
    simp only [infectionDiffusionMatrix_apply, macroClosureMonoS, Nat.reduceAdd, pow_zero,
      pow_one, mul_one] <;>
    field_simp [hx0] ; ring

/-- Large-`N` hypergeometric closure substitution for infected-centered falling-factorial
monomials `(m)_r (\bar{m})_s ↦ κ_I^{(r+s)} ϕ([II])^r ϕ([SI])^s / ϕ(I)^{r+s-1}`. -/
noncomputable def macroClosureMonoI (kAvg κ2I : ℝ) (x : Fin 3 → ℝ) (r s : ℕ) : ℝ :=
  let ϕI := ameMacroI (x 0)
  let ϕII := ameMacroII kAvg (x 1) (x 2)
  match r + s with
  | 0 => ϕI
  | 1 => ϕII ^ r * x 1 ^ s
  | _ => κ2I * (ϕII ^ r * x 1 ^ s / ϕI)

/-- Evaluation of `recoveryJumpDescPoly` under the infected-centered large-`N` hypergeometric
closure rule `macroClosureMonoI`, proving all nine entries of `B^{I → S}` in Table 3. -/
theorem macroClosureExpectI_recoveryJumpDescPoly (γ kAvg κ2I : ℝ) (x : Fin 3 → ℝ)
    (hϕI : ameMacroI (x 0) ≠ 0) (a b : Fin 3) :
    (match a, b with
      | 0, 0 => γ * macroClosureMonoI kAvg κ2I x 0 0
      | 0, 1 => γ * (macroClosureMonoI kAvg κ2I x 1 0 - macroClosureMonoI kAvg κ2I x 0 1)
      | 0, 2 => 2 * γ * macroClosureMonoI kAvg κ2I x 0 1
      | 1, 0 => γ * (macroClosureMonoI kAvg κ2I x 1 0 - macroClosureMonoI kAvg κ2I x 0 1)
      | 1, 1 => γ * (macroClosureMonoI kAvg κ2I x 2 0 -
            2 * macroClosureMonoI kAvg κ2I x 1 1 + macroClosureMonoI kAvg κ2I x 0 2) +
          γ * (macroClosureMonoI kAvg κ2I x 1 0 + macroClosureMonoI kAvg κ2I x 0 1)
      | 1, 2 => 2 * γ * (macroClosureMonoI kAvg κ2I x 1 1 - macroClosureMonoI kAvg κ2I x 0 2) -
          2 * γ * macroClosureMonoI kAvg κ2I x 0 1
      | 2, 0 => 2 * γ * macroClosureMonoI kAvg κ2I x 0 1
      | 2, 1 => 2 * γ * (macroClosureMonoI kAvg κ2I x 1 1 - macroClosureMonoI kAvg κ2I x 0 2) -
          2 * γ * macroClosureMonoI kAvg κ2I x 0 1
      | 2, 2 => 4 * γ * (macroClosureMonoI kAvg κ2I x 0 2 + macroClosureMonoI kAvg κ2I x 0 1)) =
      recoveryDiffusionMatrix γ kAvg κ2I x a b := by
  fin_cases a <;> fin_cases b <;>
    simp only [recoveryDiffusionMatrix_apply, macroClosureMonoI, Nat.reduceAdd, pow_zero,
      pow_one, mul_one, one_mul] <;>
    field_simp [hϕI] <;>
    ring

/-- Symmetry of the infection diffusion matrix `B^{S → I}` (Table 2). -/
theorem infectionDiffusionMatrix_isSymm (β κ2S κ3S : ℝ) (x : Fin 3 → ℝ) :
    (infectionDiffusionMatrix β κ2S κ3S x).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply]
  fin_cases a <;> fin_cases b <;> simp only [infectionDiffusionMatrix_apply]

/-- Symmetry of the recovery diffusion matrix `B^{I → S}` (Table 3). -/
theorem recoveryDiffusionMatrix_isSymm (γ kAvg κ2I : ℝ) (x : Fin 3 → ℝ) :
    (recoveryDiffusionMatrix γ kAvg κ2I x).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply]
  fin_cases a <;> fin_cases b <;> simp only [recoveryDiffusionMatrix_apply]

/-- Symmetry of the total diffusion matrix `B = B^{S → I} + B^{I → S}`. -/
theorem totalDiffusionMatrix_isSymm (β γ kAvg κ2S κ3S κ2I : ℝ) (x : Fin 3 → ℝ) :
    (totalDiffusionMatrix β γ kAvg κ2S κ3S κ2I x).IsSymm := by
  rw [totalDiffusionMatrix_def, Matrix.IsSymm, Matrix.transpose_add,
    (infectionDiffusionMatrix_isSymm β κ2S κ3S x).eq,
    (recoveryDiffusionMatrix_isSymm γ kAvg κ2I x).eq]

/-- Preservation of matrix symmetry by the continuous-time Lyapunov covariance operator
`J C + C Jᵀ + B`. -/
theorem lyapunovRHS_isSymm {J B C : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : B.IsSymm) (hC : C.IsSymm) :
    (lyapunovRHS J B C).IsSymm := by
  rw [lyapunovRHS_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hB.eq, hC.eq]
  abel

end Papers.arxiv_2607_03300
