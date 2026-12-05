module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Xie, Yijin Gao, "Joint Pricing and
   Innovation Control in Regulated Recycling-Rate Diffusion", arXiv:2604.01402,
   https://arxiv.org/abs/2604.01402. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2604_01402.Model

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Hamilton–Jacobi–Bellman Equation and Pointwise Hamiltonian Maximization

This module formalizes the formal Hamilton–Jacobi–Bellman (HJB) equation in both the
price-capped regime (`p ∈ (0, p₀]`) and the unconstrained-price regime (`p > 0`), together with
pointwise Young-inequality Hamiltonian maximization and ODE reduction, for Bowen Xie and Yijin Gao,
*Joint Pricing and Innovation Control in Regulated Recycling-Rate Diffusion* (`arXiv:2604.01402v1`),
under standard Lean axioms.

## Main declarations

* `IsHJBSolution`, `isHJBSolution_iff`: `C²([0, 1])` solution predicate for the formal HJB
  equation on `p ∈ (0, p₀]`.
* `IsUnconstrainedHJBSolution`, `isUnconstrainedHJBSolution_iff`: unconstrained-price (`p > 0`)
  HJB predicate used in analyzing the `a₁ > 1` singularity.
* `derivWithin_Icc_eq_deriv_of_contDiff`, `isLUB_hjb_hamiltonian_general`,
  `isLUB_hjb_hamiltonian`, `isHJBSolution_of_ode`, `isHJBSolution_of_ode_contDiff`.

## Source correspondence

* `main.tex` (`arXiv:2604.01402v1`), Section 3.3 (`sec: hjb`):
  `IsHJBSolution`, `IsUnconstrainedHJBSolution`, `isLUB_hjb_hamiltonian`, `isHJBSolution_of_ode`.
-/

@[expose] public section

noncomputable section

open Set

namespace Papers.arxiv_2604_01402

section HJBEquations

/-- `IsHJBSolution` characterizes `Q : ℝ → ℝ` as a `C²([0, 1])` solution to the formal HJB
equation in the price-capped regime `p ∈ Ioc 0 p₀` using within-`[0, 1]` derivatives. -/
def IsHJBSolution (σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ) (Q : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 Q (Icc 0 1) ∧ derivWithin Q (Icc 0 1) 0 = C_L ∧
    derivWithin Q (Icc 0 1) 1 = 0 ∧
    ∀ r ∈ Icc 0 1,
      IsLUB
        { (1 / 2) * σ ^ 2 * derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) r +
          derivWithin Q (Icc 0 1) r * recyclingDrift γ δ u r +
          profitFn a₀ a₁ a₂ cᵥ p u r |
          (u : ℝ) (p : ℝ) (_ : 0 ≤ u) (_ : p ∈ Ioc 0 p₀) }
        (α * Q r)

/-- Definitional `↔` characterization of `IsHJBSolution`. -/
@[simp, grind =]
theorem isHJBSolution_iff {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ} {Q : ℝ → ℝ} :
    IsHJBSolution σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ Q ↔
      ContDiffOn ℝ 2 Q (Icc 0 1) ∧ derivWithin Q (Icc 0 1) 0 = C_L ∧
        derivWithin Q (Icc 0 1) 1 = 0 ∧
        ∀ r ∈ Icc 0 1,
          IsLUB
            { (1 / 2) * σ ^ 2 * derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) r +
              derivWithin Q (Icc 0 1) r * recyclingDrift γ δ u r +
              profitFn a₀ a₁ a₂ cᵥ p u r |
              (u : ℝ) (p : ℝ) (_ : 0 ≤ u) (_ : p ∈ Ioc 0 p₀) }
            (α * Q r) := Iff.rfl

/-- `IsUnconstrainedHJBSolution` characterizes `Q : ℝ → ℝ` as a `C²([0, 1])` solution to the
unconstrained-price (`p > 0`) HJB equation, used to analyze the `a₁ > 1` singularity. -/
def IsUnconstrainedHJBSolution (σ γ δ a₀ a₁ a₂ cᵥ α C_L : ℝ) (Q : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 Q (Icc 0 1) ∧ derivWithin Q (Icc 0 1) 0 = C_L ∧
    derivWithin Q (Icc 0 1) 1 = 0 ∧
    ∀ r ∈ Icc 0 1,
      IsLUB
        { (1 / 2) * σ ^ 2 * derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) r +
          derivWithin Q (Icc 0 1) r * recyclingDrift γ δ u r +
          profitFn a₀ a₁ a₂ cᵥ p u r |
          (u : ℝ) (p : ℝ) (_ : 0 ≤ u) (_ : 0 < p) }
        (α * Q r)

/-- Definitional `↔` characterization of `IsUnconstrainedHJBSolution`. -/
@[simp, grind =]
theorem isUnconstrainedHJBSolution_iff {σ γ δ a₀ a₁ a₂ cᵥ α C_L : ℝ} {Q : ℝ → ℝ} :
    IsUnconstrainedHJBSolution σ γ δ a₀ a₁ a₂ cᵥ α C_L Q ↔
      ContDiffOn ℝ 2 Q (Icc 0 1) ∧ derivWithin Q (Icc 0 1) 0 = C_L ∧
        derivWithin Q (Icc 0 1) 1 = 0 ∧
        ∀ r ∈ Icc 0 1,
          IsLUB
            { (1 / 2) * σ ^ 2 * derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) r +
              derivWithin Q (Icc 0 1) r * recyclingDrift γ δ u r +
              profitFn a₀ a₁ a₂ cᵥ p u r |
              (u : ℝ) (p : ℝ) (_ : 0 ≤ u) (_ : 0 < p) }
            (α * Q r) := Iff.rfl

/-- Bridge lemma: on `Icc 0 1`, `derivWithin Q (Icc 0 1)` agrees with `deriv Q` whenever
`Q` is globally `ContDiff ℝ 2 Q`. -/
theorem derivWithin_Icc_eq_deriv_of_contDiff {Q : ℝ → ℝ} (hQ : ContDiff ℝ 2 Q)
    {r : ℝ} (hr : r ∈ Icc 0 1) :
    derivWithin Q (Icc 0 1) r = deriv Q r ∧
      derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) r = deriv (deriv Q) r := by
  have h1 : iteratedDerivWithin 1 Q (Icc 0 1) r = iteratedDeriv 1 Q r :=
    iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
      ((hQ.of_le (by norm_num)).contDiffAt) hr
  have h2 : iteratedDerivWithin 2 Q (Icc 0 1) r = iteratedDeriv 2 Q r :=
    iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one hQ.contDiffAt hr
  rw [iteratedDerivWithin_one, iteratedDeriv_eq_iterate, Function.iterate_one] at h1
  rw [iteratedDerivWithin_eq_iterate, Function.iterate_succ', Function.iterate_one,
    Function.comp_apply, iteratedDeriv_eq_iterate, Function.iterate_succ', Function.iterate_one,
    Function.comp_apply] at h2
  exact ⟨h1, h2⟩

/-- Pointwise maximization of the HJB Hamiltonian over `u ≥ 0` and `p ∈ Ioc 0 p₀` in the
bounded-price regime `0 < a₁ ≤ 1`, `cᵥ ≤ p₀`, valid for all `q₁ : ℝ`. -/
theorem isLUB_hjb_hamiltonian_general {σ γ δ a₀ a₁ a₂ cᵥ p₀ r q₁ q₂ : ℝ}
    (hγ : 1 < γ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₁_le : a₁ ≤ 1)
    (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hr : r ∈ Icc 0 1) :
    let u_opt : ℝ := if 0 ≤ q₁ then ((1 - r) * q₁) ^ (γ / (γ - 1)) else 0
    let val : ℝ := (1 / 2) * σ ^ 2 * q₂ + (γ - 1) * (1 - r) ^ (γ / (γ - 1)) * extF γ q₁ -
      δ * r * q₁ + extG a₀ a₁ a₂ cᵥ p₀ r
    0 ≤ u_opt ∧ p₀ ∈ Ioc 0 p₀ ∧
      ((1 / 2) * σ ^ 2 * q₂ + q₁ * recyclingDrift γ δ u_opt r +
          profitFn a₀ a₁ a₂ cᵥ p₀ u_opt r = val) ∧
      IsLUB
        { (1 / 2) * σ ^ 2 * q₂ + q₁ * recyclingDrift γ δ u r + profitFn a₀ a₁ a₂ cᵥ p u r |
          (u : ℝ) (p : ℝ) (_ : 0 ≤ u) (_ : p ∈ Ioc 0 p₀) }
        val := by
  intro u_opt val
  have hp₀_pos : 0 < p₀ := hcᵥ.trans_le hp₀
  have hp₀_mem : p₀ ∈ Ioc 0 p₀ := ⟨hp₀_pos, le_rfl⟩
  have hu_opt_nn : 0 ≤ u_opt := by
    dsimp only [u_opt]; split_ifs with hq₁
    · exact Real.rpow_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) hq₁) _
    · exact le_rfl
  have hp_ub : ∀ p ∈ Ioc 0 p₀,
      (p - (1 - r) * cᵥ) * cobbDouglasDemand a₀ a₁ a₂ p r ≤ extG a₀ a₁ a₂ cᵥ p₀ r := by
    intro p hp
    rw [cobbDouglasDemand_def, extG_of_le_one ha₁_le]
    have hpow_p : p * p ^ (-a₁) = p ^ (1 - a₁) := by
      nth_rw 1 [← Real.rpow_one p]; rw [← Real.rpow_add hp.1]; ring_nf
    have hpow_p₀ : p₀ * p₀ ^ (-a₁) = p₀ ^ (1 - a₁) := by
      nth_rw 1 [← Real.rpow_one p₀]; rw [← Real.rpow_add hp₀_pos]; ring_nf
    have h1 : p ^ (1 - a₁) ≤ p₀ ^ (1 - a₁) :=
      Real.rpow_le_rpow hp.1.le hp.2 (sub_nonneg.mpr ha₁_le)
    have h2 : p₀ ^ (-a₁) ≤ p ^ (-a₁) := by
      rw [Real.rpow_neg hp₀_pos.le, Real.rpow_neg hp.1.le]
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos hp₀_pos _) (Real.rpow_pos_of_pos hp.1 _)).mpr
        (Real.rpow_le_rpow hp.1.le hp.2 ha₁.le)
    have h3 : (1 - r) * cᵥ * p₀ ^ (-a₁) ≤ (1 - r) * cᵥ * p ^ (-a₁) :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg (sub_nonneg.mpr hr.2) hcᵥ.le)
    have hdiff : p * p ^ (-a₁) - (1 - r) * cᵥ * p ^ (-a₁) ≤
        p₀ * p₀ ^ (-a₁) - (1 - r) * cᵥ * p₀ ^ (-a₁) := by rw [hpow_p, hpow_p₀]; linarith
    have heq_l : (p - (1 - r) * cᵥ) * (a₀ * p ^ (-a₁) * r ^ a₂) =
        (a₀ * r ^ a₂) * (p * p ^ (-a₁) - (1 - r) * cᵥ * p ^ (-a₁)) := by ring
    have heq_r : (p₀ - cᵥ * (1 - r)) * a₀ * p₀ ^ (-a₁) * r ^ a₂ =
        (a₀ * r ^ a₂) * (p₀ * p₀ ^ (-a₁) - (1 - r) * cᵥ * p₀ ^ (-a₁)) := by ring
    rw [heq_l, heq_r]
    exact mul_le_mul_of_nonneg_left hdiff (mul_nonneg ha₀.le (Real.rpow_nonneg hr.1 _))
  have hp_att : (p₀ - (1 - r) * cᵥ) * cobbDouglasDemand a₀ a₁ a₂ p₀ r =
      extG a₀ a₁ a₂ cᵥ p₀ r := by rw [cobbDouglasDemand_def, extG_of_le_one ha₁_le]; ring
  have hu_ub : ∀ u : ℝ, 0 ≤ u →
      q₁ * (γ * u ^ (1 / γ) * (1 - r)) - u ≤
        (γ - 1) * (1 - r) ^ (γ / (γ - 1)) * extF γ q₁ := by
    intro u hu
    rcases le_or_gt 0 q₁ with hq₁ | hq₁
    · have hconj : γ.HolderConjugate (γ / (γ - 1)) :=
        (Real.holderConjugate_iff_eq_conjExponent hγ).mpr rfl
      have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg hu (1 / γ))
        (mul_nonneg (sub_nonneg.mpr hr.2) hq₁) hconj
      have hpow1 : (u ^ (1 / γ)) ^ γ = u := by
        rw [← Real.rpow_mul hu, one_div_mul_cancel (by linarith), Real.rpow_one]
      have hpow2 : ((1 - r) * q₁) ^ (γ / (γ - 1)) =
          (1 - r) ^ (γ / (γ - 1)) * extF γ q₁ := by
        rw [extF_of_nonneg hq₁, Real.mul_rpow (sub_nonneg.mpr hr.2) hq₁]
      rw [hpow1, hpow2] at hy
      have hy_mul := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ γ)
      have hdiv1 : γ * (u / γ) = u := by field_simp [show γ ≠ 0 by linarith]
      have hdiv2 : γ * ((1 - r) ^ (γ / (γ - 1)) * extF γ q₁ / (γ / (γ - 1))) =
          (γ - 1) * (1 - r) ^ (γ / (γ - 1)) * extF γ q₁ := by
        field_simp [show γ ≠ 0 by linarith, (sub_pos.mpr hγ).ne']
      rw [mul_add, hdiv1, hdiv2] at hy_mul
      linarith [show γ * (u ^ (1 / γ) * ((1 - r) * q₁)) = q₁ * (γ * u ^ (1 / γ) * (1 - r)) by
        ring]
    · rw [extF_of_neg hq₁, mul_zero]
      have h0 : q₁ * (γ * u ^ (1 / γ) * (1 - r)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hq₁.le (mul_nonneg
          (mul_nonneg (by linarith) (Real.rpow_nonneg hu _)) (sub_nonneg.mpr hr.2))
      linarith
  have hu_att : q₁ * (γ * u_opt ^ (1 / γ) * (1 - r)) - u_opt =
      (γ - 1) * (1 - r) ^ (γ / (γ - 1)) * extF γ q₁ := by
    dsimp only [u_opt]; split_ifs with hq₁
    · have hA : 0 ≤ (1 - r) * q₁ := mul_nonneg (sub_nonneg.mpr hr.2) hq₁
      have hu1 : (((1 - r) * q₁) ^ (γ / (γ - 1))) ^ (1 / γ) =
          ((1 - r) * q₁) ^ (1 / (γ - 1)) := by
        rw [← Real.rpow_mul hA, show (γ / (γ - 1)) * (1 / γ) = 1 / (γ - 1) by
          field_simp [show γ ≠ 0 by linarith]]
      have hmul_pow : (1 - r) * q₁ * ((1 - r) * q₁) ^ (1 / (γ - 1)) =
          ((1 - r) * q₁) ^ (γ / (γ - 1)) := by
        rcases eq_or_lt_of_le hA with h0 | hpos
        · rw [← h0, zero_mul, Real.zero_rpow (div_pos (by linarith) (sub_pos.mpr hγ)).ne']
        · nth_rw 1 [← Real.rpow_one ((1 - r) * q₁)]
          rw [← Real.rpow_add hpos, show 1 + 1 / (γ - 1) = γ / (γ - 1) by
            field_simp [(sub_pos.mpr hγ).ne']; ring]
      rw [hu1, show q₁ * (γ * ((1 - r) * q₁) ^ (1 / (γ - 1)) * (1 - r)) =
          γ * (((1 - r) * q₁) * ((1 - r) * q₁) ^ (1 / (γ - 1))) by ring, hmul_pow,
        extF_of_nonneg hq₁, Real.mul_rpow (sub_nonneg.mpr hr.2) hq₁]; ring
    · rw [extF_of_neg (not_le.mp hq₁), Real.zero_rpow (by positivity)]; ring
  have hatt : (1 / 2) * σ ^ 2 * q₂ + q₁ * recyclingDrift γ δ u_opt r +
      profitFn a₀ a₁ a₂ cᵥ p₀ u_opt r = val := by
    rw [recyclingDrift_def, profitFn_def]
    calc
      (1 / 2) * σ ^ 2 * q₂ + q₁ * (γ * u_opt ^ (1 / γ) * (1 - r) - δ * r) +
          ((p₀ - (1 - r) * cᵥ) * cobbDouglasDemand a₀ a₁ a₂ p₀ r - u_opt)
          = (1 / 2) * σ ^ 2 * q₂ + (q₁ * (γ * u_opt ^ (1 / γ) * (1 - r)) - u_opt) -
              δ * r * q₁ + (p₀ - (1 - r) * cᵥ) * cobbDouglasDemand a₀ a₁ a₂ p₀ r := by ring
      _ = val := by rw [hu_att, hp_att]
  refine ⟨hu_opt_nn, hp₀_mem, hatt, isLUB_iff_le_iff.mpr fun z ↦
    ⟨fun hz y hy ↦ ?_, fun hz ↦ hz ⟨u_opt, p₀, hu_opt_nn, hp₀_mem, hatt⟩⟩⟩
  rcases hy with ⟨u, p, hu, hp, rfl⟩
  have hle_val : (1 / 2) * σ ^ 2 * q₂ + q₁ * recyclingDrift γ δ u r +
      profitFn a₀ a₁ a₂ cᵥ p u r ≤ val := by
    rw [recyclingDrift_def, profitFn_def]
    calc
      (1 / 2) * σ ^ 2 * q₂ + q₁ * (γ * u ^ (1 / γ) * (1 - r) - δ * r) +
          ((p - (1 - r) * cᵥ) * cobbDouglasDemand a₀ a₁ a₂ p r - u)
          = (1 / 2) * σ ^ 2 * q₂ + (q₁ * (γ * u ^ (1 / γ) * (1 - r)) - u) -
              δ * r * q₁ + (p - (1 - r) * cᵥ) * cobbDouglasDemand a₀ a₁ a₂ p r := by ring
      _ ≤ val := by dsimp only [val]; linarith [hu_ub u hu, hp_ub p hp]
  exact hle_val.trans hz

/-- Pointwise maximization of the HJB Hamiltonian for `0 ≤ q₁` (matching Section 3.3). -/
theorem isLUB_hjb_hamiltonian {σ γ δ a₀ a₁ a₂ cᵥ p₀ r q₁ q₂ : ℝ}
    (hγ : 1 < γ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₁_le : a₁ ≤ 1)
    (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hr : r ∈ Icc 0 1) (hq₁ : 0 ≤ q₁) :
    let u_opt : ℝ := ((1 - r) * q₁) ^ (γ / (γ - 1))
    let val : ℝ := (1 / 2) * σ ^ 2 * q₂ + (γ - 1) * (1 - r) ^ (γ / (γ - 1)) * extF γ q₁ -
      δ * r * q₁ + extG a₀ a₁ a₂ cᵥ p₀ r
    0 ≤ u_opt ∧ p₀ ∈ Ioc 0 p₀ ∧
      ((1 / 2) * σ ^ 2 * q₂ + q₁ * recyclingDrift γ δ u_opt r +
          profitFn a₀ a₁ a₂ cᵥ p₀ u_opt r = val) ∧
      IsLUB
        { (1 / 2) * σ ^ 2 * q₂ + q₁ * recyclingDrift γ δ u r + profitFn a₀ a₁ a₂ cᵥ p u r |
          (u : ℝ) (p : ℝ) (_ : 0 ≤ u) (_ : p ∈ Ioc 0 p₀) }
        val := by
  simpa only [ite_eq_left hq₁] using
    isLUB_hjb_hamiltonian_general (σ := σ) (δ := δ) (a₂ := a₂) (q₁ := q₁) (q₂ := q₂)
      hγ ha₀ ha₁ ha₁_le hcᵥ hp₀ hr

/-- Any `C²([0, 1])` solution to the extended ODE with boundary conditions `Q'(0) = C_L` and
`Q'(1) = 0` solves `IsHJBSolution` in the bounded-price regime `0 < a₁ ≤ 1`, `cᵥ ≤ p₀`. -/
theorem isHJBSolution_of_ode {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ} {Q : ℝ → ℝ}
    (hγ : 1 < γ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₁_le : a₁ ≤ 1)
    (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀)
    (hQ : ContDiffOn ℝ 2 Q (Icc 0 1)) (hQ0 : derivWithin Q (Icc 0 1) 0 = C_L)
    (hQ1 : derivWithin Q (Icc 0 1) 1 = 0)
    (hode : ∀ r ∈ Icc 0 1,
      (1 / 2) * σ ^ 2 * derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) r +
        (γ - 1) * (1 - r) ^ (γ / (γ - 1)) * extF γ (derivWithin Q (Icc 0 1) r) -
        δ * r * derivWithin Q (Icc 0 1) r + extG a₀ a₁ a₂ cᵥ p₀ r - α * Q r = 0) :
    IsHJBSolution σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ Q := by
  refine ⟨hQ, hQ0, hQ1, fun r hr ↦ ?_⟩
  have h := (isLUB_hjb_hamiltonian_general (σ := σ) (δ := δ) (a₂ := a₂)
    (q₁ := derivWithin Q (Icc 0 1) r)
    (q₂ := derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) r)
    hγ ha₀ ha₁ ha₁_le hcᵥ hp₀ hr).2.2.2
  rwa [show (1 / 2) * σ ^ 2 * derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) r +
      (γ - 1) * (1 - r) ^ (γ / (γ - 1)) * extF γ (derivWithin Q (Icc 0 1) r) -
      δ * r * derivWithin Q (Icc 0 1) r + extG a₀ a₁ a₂ cᵥ p₀ r = α * Q r by
    linarith [hode r hr]] at h

/-- Specialization of `isHJBSolution_of_ode` when `Q` is globally `ContDiff ℝ 2 Q`. -/
theorem isHJBSolution_of_ode_contDiff {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ} {Q : ℝ → ℝ}
    (hγ : 1 < γ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₁_le : a₁ ≤ 1)
    (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀)
    (hQ : ContDiff ℝ 2 Q) (hQ0 : deriv Q 0 = C_L) (hQ1 : deriv Q 1 = 0)
    (hode : ∀ r ∈ Icc 0 1,
      (1 / 2) * σ ^ 2 * deriv (deriv Q) r +
        (γ - 1) * (1 - r) ^ (γ / (γ - 1)) * extF γ (deriv Q r) -
        δ * r * deriv Q r + extG a₀ a₁ a₂ cᵥ p₀ r - α * Q r = 0) :
    IsHJBSolution σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ Q := by
  have hd0 := derivWithin_Icc_eq_deriv_of_contDiff hQ ⟨le_rfl, zero_le_one⟩
  have hd1 := derivWithin_Icc_eq_deriv_of_contDiff hQ ⟨zero_le_one, le_rfl⟩
  refine isHJBSolution_of_ode hγ ha₀ ha₁ ha₁_le hcᵥ hp₀ hQ.contDiffOn
    (hd0.1.trans hQ0) (hd1.1.trans hQ1) fun r hr ↦ ?_
  have hdr := derivWithin_Icc_eq_deriv_of_contDiff hQ hr
  rw [hdr.1, hdr.2]; exact hode r hr

end HJBEquations

end Papers.arxiv_2604_01402
