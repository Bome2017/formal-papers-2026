module

/- Source paper attribution (adapted work):
   Title: The Winding Number at the Critical Hölder Exponent 1/3:
     Failure of Universal Fourier Summation
   Authors: Rupert L. Frank, Paata Ivanisvili
   Source: arXiv:2607.25862 (July 28, 2026), https://arxiv.org/abs/2607.25862
   Copyright © 2026 Rupert L. Frank, Paata Ivanisvili.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
     https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation & disclaimer: Adapted into Lean 4 as an AI-generated formalization,
     provided without warranties (see Section 5 of CC BY 4.0) and without
     endorsement by the original authors. -/

public import Papers.arxiv_2607_25862.CubicAutocorrelationAtoms
public import Papers.arxiv_2607_25862.WeightedFourierPairing

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fifth-Order Autocorrelation Estimates along Cubic Atom Phases (Lemma 2.4)

This module formalizes Lemma 2.4 (`lem:fifth-order`) of Frank–Ivanisvili (`arXiv:2607.25862`):
for every balanced integer pair $(r, s)$ ($1 \le r \le s \le r + 1$) with $N = r + s$, the
family $b_{r,s}(\tau) = B_{e^{i\tau\phi_{r,s}}} \in Y_0$ is five times continuously
differentiable in $\tau$ with values in `WeightedSineSpace` and satisfies
$\left\|\frac{\partial^5}{\partial \tau^5} b_{r,s}(\tau)\right\|_Y \le C N^{-2}$ for all
$|\tau| \le 1$, with a universal constant $C$ independent of $(r, s)$ and $\tau$.

## Main declarations

* `Papers.arxiv_2607_25862.cubicAutocorrFamily`: the $Y$-valued curve
  $\tau \mapsto B_{e^{i\tau\phi_{r,s}}}$.
* `Papers.arxiv_2607_25862.cubicAutocorrFamily_mem_zeroSlope`: $b_{r,s}(\tau) \in Y_0$.
* `Papers.arxiv_2607_25862.phaseExpDerivFun`,
  `Papers.arxiv_2607_25862.norm_phaseExpDerivFun_bounds`: $C^3$ and $L^\infty$ bounds
  (`eq:ua-estimates`) for $u_a(x) = \phi_{r,s}(x)^a e^{i\tau\phi_{r,s}(x)}$.
* `Papers.arxiv_2607_25862.fifth_order_autocorrelation_bound`: Lemma 2.4 (`lem:fifth-order`).

## Source correspondence

* `Brezis_5.6_V4.tex` (`arXiv:2607.25862`, July 28, 2026):
  * Section 2.3.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2607_25862

/-! ### 1. The $Y_0$-Valued Curve $b_{r,s}(\tau) = B_{e^{i\tau\phi_{r,s}}}$ -/

/-- Periodic property of $\tau \cdot \phi_{r,s}$. -/
theorem periodic_smul_cubicAtomPhase (r s : ℕ) (τ : ℝ) :
    Function.Periodic (fun x : ℝ ↦ τ * cubicAtomPhase r s x) (2 * Real.pi) := fun x ↦ by
  simp [periodic_cubicAtomPhase r s x]

/-- Smoothness of $\tau \cdot \phi_{r,s}$. -/
theorem contDiff_smul_cubicAtomPhase (r s : ℕ) (τ : ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ τ * cubicAtomPhase r s x) :=
  contDiff_const.mul (contDiff_cubicAtomPhase r s)

/-- The curve $\tau \mapsto b_{r,s}(\tau) = B_{e^{i\tau\phi_{r,s}}}$ in `WeightedSineSpace`. -/
def cubicAutocorrFamily (r s : ℕ) (τ : ℝ) : WeightedSineSpace :=
  autocorrSineElem (fun x : ℝ ↦ τ * cubicAtomPhase r s x)
    (periodic_smul_cubicAtomPhase r s τ) (contDiff_smul_cubicAtomPhase r s τ)

theorem evalReal_cubicAutocorrFamily (r s : ℕ) (τ t : ℝ) :
    (cubicAutocorrFamily r s τ).evalReal t =
      imagAutocorrelation
        (circleExpPeriodic (fun x : ℝ ↦ τ * cubicAtomPhase r s x)
          (periodic_smul_cubicAtomPhase r s τ)
          (contDiff_smul_cubicAtomPhase r s τ).continuous) (t : Torus) :=
  evalReal_autocorrSineElem _ _ _ t

theorem cubicAutocorrFamily_mem_zeroSlope (r s : ℕ) (τ : ℝ) :
    cubicAutocorrFamily r s τ ∈ ZeroSlopeSineSpace :=
  autocorrSineElem_mem_zeroSlope _ _ _

/-! ### 2. Spatial $C^3$ Bounds for $u_a(x) = \phi_{r,s}(x)^a e^{i\tau\phi_{r,s}(x)}$ -/

/-- Complex phase function $\psi_{r,s}(x) = (\phi_{r,s}(x) : \mathbb{C})$. -/
def cubicAtomPhaseC (r s : ℕ) (x : ℝ) : ℂ :=
  (cubicAtomPhase r s x : ℂ)

/-- The functions $u_a(\tau, x) = \phi_{r,s}(x)^a e^{i\tau\phi_{r,s}(x)}$ appearing in the
Leibniz expansion (`eq:fifth-energy-derivative`). -/
def phaseExpDerivFun (r s a : ℕ) (τ x : ℝ) : ℂ :=
  cubicAtomPhaseC r s x ^ a * Complex.exp ((τ * cubicAtomPhase r s x : ℂ) * Complex.I)

theorem periodic_phaseExpDerivFun (r s a : ℕ) (τ : ℝ) :
    Function.Periodic (phaseExpDerivFun r s a τ) (2 * Real.pi) := fun x ↦ by
  simp [phaseExpDerivFun, cubicAtomPhaseC, periodic_cubicAtomPhase r s x]

theorem contDiff_cubicAtomPhaseC (r s : ℕ) :
    ContDiff ℝ ⊤ (cubicAtomPhaseC r s) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_cubicAtomPhase r s)

theorem contDiff_phaseExpDerivFun (r s a : ℕ) (τ : ℝ) :
    ContDiff ℝ ⊤ (phaseExpDerivFun r s a τ) :=
  ((contDiff_cubicAtomPhaseC r s).pow a).mul
    (Complex.contDiff_exp.comp
      ((contDiff_const.mul (contDiff_cubicAtomPhaseC r s)).mul contDiff_const))

theorem iteratedDeriv_cubicAtomPhaseC (r s k : ℕ) (x : ℝ) :
    iteratedDeriv k (cubicAtomPhaseC r s) x =
      ((iteratedDeriv k (cubicAtomPhase r s) x : ℝ) : ℂ) := by
  induction k generalizing x with
  | zero => simp [cubicAtomPhaseC]
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (cubicAtomPhaseC r s) =
        fun y : ℝ ↦ ((iteratedDeriv k (cubicAtomPhase r s) y : ℝ) : ℂ) := funext ih
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (fun y : ℝ ↦ iteratedDeriv k (cubicAtomPhase r s) y) x :=
      ((contDiff_cubicAtomPhase r s).differentiable_iteratedDeriv k (by simp)) x
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp x hdiff.hasFDerivAt).hasDerivAt
    exact h1.deriv

theorem norm_iteratedDeriv_cubicAtomPhaseC_le {r s : ℕ} (hbal : IsBalancedPair r s)
    (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (cubicAtomPhaseC r s) x‖ ≤
      9 * ((r + s : ℕ) : ℝ) ^ ((k : ℤ) - 1) := by
  rw [iteratedDeriv_cubicAtomPhaseC, Complex.norm_real]
  exact norm_iteratedDeriv_cubicAtomPhase_le hbal k x

/-- Inductive $C^3$ bounds for $x \mapsto \phi_{r,s}(x)^b$:
$\|(\phi_{r,s}^b)^{(j)}(x)\| \le b^j 9^b N^{j - b}$ for $j \in \{0, 1, 2, 3\}$ and all
$b \in \mathbb{N}$. -/
theorem norm_iteratedDeriv_phasePow_bounds {r s : ℕ} (hbal : IsBalancedPair r s) (b : ℕ) :
    let N : ℝ := (r + s : ℕ)
    ∀ x : ℝ,
      ‖iteratedDeriv 0 (fun y ↦ cubicAtomPhaseC r s y ^ b) x‖ ≤
        1 * (9 : ℝ) ^ b * N ^ (-(b : ℤ)) ∧
      ‖iteratedDeriv 1 (fun y ↦ cubicAtomPhaseC r s y ^ b) x‖ ≤
        (b : ℝ) * (9 : ℝ) ^ b * N ^ (1 - (b : ℤ)) ∧
      ‖iteratedDeriv 2 (fun y ↦ cubicAtomPhaseC r s y ^ b) x‖ ≤
        (b : ℝ) ^ 2 * (9 : ℝ) ^ b * N ^ (2 - (b : ℤ)) ∧
      ‖iteratedDeriv 3 (fun y ↦ cubicAtomPhaseC r s y ^ b) x‖ ≤
        (b : ℝ) ^ 3 * (9 : ℝ) ^ b * N ^ (3 - (b : ℤ)) := by
  intro N
  have hN_pos : 0 < N := by
    rcases hbal with ⟨hr1, _, _⟩
    dsimp [N]
    positivity
  have hψ0 (x : ℝ) : ‖iteratedDeriv 0 (cubicAtomPhaseC r s) x‖ ≤ 9 * N⁻¹ := by
    simpa [N, zpow_neg_one] using norm_iteratedDeriv_cubicAtomPhaseC_le hbal 0 x
  have hψ1 (x : ℝ) : ‖iteratedDeriv 1 (cubicAtomPhaseC r s) x‖ ≤ 9 := by
    simpa [N] using norm_iteratedDeriv_cubicAtomPhaseC_le hbal 1 x
  have hψ2 (x : ℝ) : ‖iteratedDeriv 2 (cubicAtomPhaseC r s) x‖ ≤ 9 * N := by
    simpa [N] using norm_iteratedDeriv_cubicAtomPhaseC_le hbal 2 x
  have hψ3 (x : ℝ) : ‖iteratedDeriv 3 (cubicAtomPhaseC r s) x‖ ≤ 9 * N ^ 2 := by
    simpa [N] using norm_iteratedDeriv_cubicAtomPhaseC_le hbal 3 x
  induction b with
  | zero =>
    intro x
    simp only [pow_zero, Nat.cast_zero, mul_one, zero_mul, zero_pow (by norm_num : 2 ≠ 0),
      zero_pow (by norm_num : 3 ≠ 0), neg_zero, zpow_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp
    · simp [iteratedDeriv_one, deriv_const' (1 : ℂ)]
    · rw [iteratedDeriv_succ', deriv_const' (1 : ℂ)]
      simp
    · rw [iteratedDeriv_succ', deriv_const' (1 : ℂ), iteratedDeriv_succ', deriv_const' (0 : ℂ)]
      simp
  | succ b ih =>
    intro x
    have hpow : (fun y : ℝ ↦ cubicAtomPhaseC r s y ^ (b + 1)) =
        cubicAtomPhaseC r s * (fun y : ℝ ↦ cubicAtomPhaseC r s y ^ b) := by
      ext y; simp [pow_succ']
    have hf : ContDiffAt ℝ 3 (cubicAtomPhaseC r s) x :=
      ((contDiff_cubicAtomPhaseC r s).of_le le_top).contDiffAt
    have hg : ContDiffAt ℝ 3 (fun y : ℝ ↦ cubicAtomPhaseC r s y ^ b) x :=
      (((contDiff_cubicAtomPhaseC r s).pow b).of_le le_top).contDiffAt
    rcases ih x with ⟨hg0, hg1, hg2, hg3⟩
    have hp0 := hψ0 x
    have hp1 := hψ1 x
    have hp2 := hψ2 x
    have hp3 := hψ3 x
    have hN_ne : N ≠ 0 := hN_pos.ne'
    have hpow_b : (9 : ℝ) ^ (b + 1) = 9 * (9 : ℝ) ^ b := pow_succ' 9 b
    have hz0 : N ^ (-((b + 1 : ℕ) : ℤ)) = N⁻¹ * N ^ (-(b : ℤ)) := by
      rw [Nat.cast_succ, neg_add, zpow_add₀ hN_ne, zpow_neg_one]; ring
    have hz1 : N ^ (1 - ((b + 1 : ℕ) : ℤ)) = N ^ (-(b : ℤ)) := by
      congr 1; omega
    have hz2 : N ^ (2 - ((b + 1 : ℕ) : ℤ)) = N ^ (1 - (b : ℤ)) := by
      congr 1; omega
    have hz3 : N ^ (3 - ((b + 1 : ℕ) : ℤ)) = N ^ (2 - (b : ℤ)) := by
      congr 1; omega
    have hN_1b : N⁻¹ * N ^ (1 - (b : ℤ)) = N ^ (-(b : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hN_ne]; congr 1; omega
    have hN_2b : N⁻¹ * N ^ (2 - (b : ℤ)) = N ^ (1 - (b : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hN_ne]; congr 1; omega
    have hN_3b : N⁻¹ * N ^ (3 - (b : ℤ)) = N ^ (2 - (b : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hN_ne]; congr 1; omega
    have hN_nb : N * N ^ (-(b : ℤ)) = N ^ (1 - (b : ℤ)) := by
      conv_lhs => lhs; rw [← zpow_one N]
      rw [← zpow_add₀ hN_ne]
      ring_nf
    have hN_n1b : N * N ^ (1 - (b : ℤ)) = N ^ (2 - (b : ℤ)) := by
      conv_lhs => lhs; rw [← zpow_one N]
      rw [← zpow_add₀ hN_ne]; congr 1; omega
    have hN_n2b : N ^ 2 * N ^ (-(b : ℤ)) = N ^ (2 - (b : ℤ)) := by
      rw [← zpow_natCast N 2, ← zpow_add₀ hN_ne]
      ring_nf
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hpow, iteratedDeriv_zero, Pi.mul_apply, norm_mul, one_mul, hpow_b, hz0]
      simp only [iteratedDeriv_zero] at hp0 hg0
      calc ‖cubicAtomPhaseC r s x‖ * ‖cubicAtomPhaseC r s x ^ b‖
          ≤ (9 * N⁻¹) * (1 * (9 : ℝ) ^ b * N ^ (-(b : ℤ))) := by gcongr
        _ = 9 * (9 : ℝ) ^ b * (N⁻¹ * N ^ (-(b : ℤ))) := by ring
    · rw [hpow, iteratedDeriv_mul (hf.of_le (by norm_num)) (hg.of_le (by norm_num))]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, tsub_zero,
        tsub_self]
      rw [Nat.cast_succ, hpow_b, hz1]
      calc ‖iteratedDeriv 0 (cubicAtomPhaseC r s) x *
              iteratedDeriv 1 (fun y ↦ cubicAtomPhaseC r s y ^ b) x +
            iteratedDeriv 1 (cubicAtomPhaseC r s) x *
              iteratedDeriv 0 (fun y ↦ cubicAtomPhaseC r s y ^ b) x‖
          ≤ ‖iteratedDeriv 0 (cubicAtomPhaseC r s) x‖ *
              ‖iteratedDeriv 1 (fun y ↦ cubicAtomPhaseC r s y ^ b) x‖ +
            ‖iteratedDeriv 1 (cubicAtomPhaseC r s) x‖ *
              ‖iteratedDeriv 0 (fun y ↦ cubicAtomPhaseC r s y ^ b) x‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ (9 * N⁻¹) * ((b : ℝ) * (9 : ℝ) ^ b * N ^ (1 - (b : ℤ))) +
              9 * (1 * (9 : ℝ) ^ b * N ^ (-(b : ℤ))) := by gcongr
        _ = (b : ℝ) * (9 : ℝ) ^ b * 9 * (N⁻¹ * N ^ (1 - (b : ℤ))) +
              9 * (9 : ℝ) ^ b * N ^ (-(b : ℤ)) := by ring
        _ = ((b : ℝ) + 1) * (9 * (9 : ℝ) ^ b) * N ^ (-(b : ℤ)) := by rw [hN_1b]; ring
    · rw [hpow, iteratedDeriv_mul (hf.of_le (by norm_num)) (hg.of_le (by norm_num))]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
        Nat.cast_one, Nat.cast_ofNat, one_mul, tsub_zero, tsub_self]
      rw [Nat.cast_succ, hpow_b, hz2]
      calc ‖iteratedDeriv 0 (cubicAtomPhaseC r s) x *
              iteratedDeriv 2 (fun y ↦ cubicAtomPhaseC r s y ^ b) x +
            2 * iteratedDeriv 1 (cubicAtomPhaseC r s) x *
              iteratedDeriv 1 (fun y ↦ cubicAtomPhaseC r s y ^ b) x +
            iteratedDeriv 2 (cubicAtomPhaseC r s) x *
              iteratedDeriv 0 (fun y ↦ cubicAtomPhaseC r s y ^ b) x‖
          ≤ ‖iteratedDeriv 0 (cubicAtomPhaseC r s) x‖ *
              ‖iteratedDeriv 2 (fun y ↦ cubicAtomPhaseC r s y ^ b) x‖ +
            2 * ‖iteratedDeriv 1 (cubicAtomPhaseC r s) x‖ *
              ‖iteratedDeriv 1 (fun y ↦ cubicAtomPhaseC r s y ^ b) x‖ +
            ‖iteratedDeriv 2 (cubicAtomPhaseC r s) x‖ *
              ‖iteratedDeriv 0 (fun y ↦ cubicAtomPhaseC r s y ^ b) x‖ := by
            have htri1 := norm_add_le
              (iteratedDeriv 0 (cubicAtomPhaseC r s) x *
                  iteratedDeriv 2 (fun y ↦ cubicAtomPhaseC r s y ^ b) x +
                2 * iteratedDeriv 1 (cubicAtomPhaseC r s) x *
                  iteratedDeriv 1 (fun y ↦ cubicAtomPhaseC r s y ^ b) x)
              (iteratedDeriv 2 (cubicAtomPhaseC r s) x *
                iteratedDeriv 0 (fun y ↦ cubicAtomPhaseC r s y ^ b) x)
            have htri2 := norm_add_le
              (iteratedDeriv 0 (cubicAtomPhaseC r s) x *
                iteratedDeriv 2 (fun y ↦ cubicAtomPhaseC r s y ^ b) x)
              (2 * iteratedDeriv 1 (cubicAtomPhaseC r s) x *
                iteratedDeriv 1 (fun y ↦ cubicAtomPhaseC r s y ^ b) x)
            have hm0 := norm_mul_le (iteratedDeriv 0 (cubicAtomPhaseC r s) x)
              (iteratedDeriv 2 (fun y ↦ cubicAtomPhaseC r s y ^ b) x)
            have hm1 := norm_mul_le (2 * iteratedDeriv 1 (cubicAtomPhaseC r s) x)
              (iteratedDeriv 1 (fun y ↦ cubicAtomPhaseC r s y ^ b) x)
            have hm1' : ‖(2 : ℂ) * iteratedDeriv 1 (cubicAtomPhaseC r s) x‖ =
                2 * ‖iteratedDeriv 1 (cubicAtomPhaseC r s) x‖ := by
              rw [norm_mul, Complex.norm_ofNat]
            rw [hm1'] at hm1
            have hm2 := norm_mul_le (iteratedDeriv 2 (cubicAtomPhaseC r s) x)
              (iteratedDeriv 0 (fun y ↦ cubicAtomPhaseC r s y ^ b) x)
            linarith
        _ ≤ (9 * N⁻¹) * ((b : ℝ) ^ 2 * (9 : ℝ) ^ b * N ^ (2 - (b : ℤ))) +
              2 * 9 * ((b : ℝ) * (9 : ℝ) ^ b * N ^ (1 - (b : ℤ))) +
              (9 * N) * (1 * (9 : ℝ) ^ b * N ^ (-(b : ℤ))) := by gcongr
        _ = (b : ℝ) ^ 2 * (9 : ℝ) ^ b * 9 * (N⁻¹ * N ^ (2 - (b : ℤ))) +
              2 * (b : ℝ) * (9 : ℝ) ^ b * 9 * N ^ (1 - (b : ℤ)) +
              (9 : ℝ) ^ b * 9 * (N * N ^ (-(b : ℤ))) := by ring
        _ = ((b : ℝ) + 1) ^ 2 * (9 * (9 : ℝ) ^ b) * N ^ (1 - (b : ℤ)) := by
              rw [hN_2b, hN_nb]; ring
    · rw [hpow, iteratedDeriv_mul hf hg]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
        show Nat.choose 3 2 = 3 by decide, Nat.cast_one, Nat.cast_ofNat, one_mul, tsub_zero,
        tsub_self]
      rw [Nat.cast_succ, hpow_b, hz3]
      calc ‖iteratedDeriv 0 (cubicAtomPhaseC r s) x *
              iteratedDeriv 3 (fun y ↦ cubicAtomPhaseC r s y ^ b) x +
            3 * iteratedDeriv 1 (cubicAtomPhaseC r s) x *
              iteratedDeriv 2 (fun y ↦ cubicAtomPhaseC r s y ^ b) x +
            3 * iteratedDeriv 2 (cubicAtomPhaseC r s) x *
              iteratedDeriv 1 (fun y ↦ cubicAtomPhaseC r s y ^ b) x +
            iteratedDeriv 3 (cubicAtomPhaseC r s) x *
              iteratedDeriv 0 (fun y ↦ cubicAtomPhaseC r s y ^ b) x‖
          ≤ ‖iteratedDeriv 0 (cubicAtomPhaseC r s) x‖ *
              ‖iteratedDeriv 3 (fun y ↦ cubicAtomPhaseC r s y ^ b) x‖ +
            3 * ‖iteratedDeriv 1 (cubicAtomPhaseC r s) x‖ *
              ‖iteratedDeriv 2 (fun y ↦ cubicAtomPhaseC r s y ^ b) x‖ +
            3 * ‖iteratedDeriv 2 (cubicAtomPhaseC r s) x‖ *
              ‖iteratedDeriv 1 (fun y ↦ cubicAtomPhaseC r s y ^ b) x‖ +
            ‖iteratedDeriv 3 (cubicAtomPhaseC r s) x‖ *
              ‖iteratedDeriv 0 (fun y ↦ cubicAtomPhaseC r s y ^ b) x‖ := by
            have htri1 := norm_add_le
              (iteratedDeriv 0 (cubicAtomPhaseC r s) x *
                  iteratedDeriv 3 (fun y ↦ cubicAtomPhaseC r s y ^ b) x +
                3 * iteratedDeriv 1 (cubicAtomPhaseC r s) x *
                  iteratedDeriv 2 (fun y ↦ cubicAtomPhaseC r s y ^ b) x +
                3 * iteratedDeriv 2 (cubicAtomPhaseC r s) x *
                  iteratedDeriv 1 (fun y ↦ cubicAtomPhaseC r s y ^ b) x)
              (iteratedDeriv 3 (cubicAtomPhaseC r s) x *
                iteratedDeriv 0 (fun y ↦ cubicAtomPhaseC r s y ^ b) x)
            have htri2 := norm_add_le
              (iteratedDeriv 0 (cubicAtomPhaseC r s) x *
                  iteratedDeriv 3 (fun y ↦ cubicAtomPhaseC r s y ^ b) x +
                3 * iteratedDeriv 1 (cubicAtomPhaseC r s) x *
                  iteratedDeriv 2 (fun y ↦ cubicAtomPhaseC r s y ^ b) x)
              (3 * iteratedDeriv 2 (cubicAtomPhaseC r s) x *
                iteratedDeriv 1 (fun y ↦ cubicAtomPhaseC r s y ^ b) x)
            have htri3 := norm_add_le
              (iteratedDeriv 0 (cubicAtomPhaseC r s) x *
                iteratedDeriv 3 (fun y ↦ cubicAtomPhaseC r s y ^ b) x)
              (3 * iteratedDeriv 1 (cubicAtomPhaseC r s) x *
                iteratedDeriv 2 (fun y ↦ cubicAtomPhaseC r s y ^ b) x)
            have hm0 := norm_mul_le (iteratedDeriv 0 (cubicAtomPhaseC r s) x)
              (iteratedDeriv 3 (fun y ↦ cubicAtomPhaseC r s y ^ b) x)
            have hm1 := norm_mul_le (3 * iteratedDeriv 1 (cubicAtomPhaseC r s) x)
              (iteratedDeriv 2 (fun y ↦ cubicAtomPhaseC r s y ^ b) x)
            have hm1' : ‖(3 : ℂ) * iteratedDeriv 1 (cubicAtomPhaseC r s) x‖ =
                3 * ‖iteratedDeriv 1 (cubicAtomPhaseC r s) x‖ := by
              rw [norm_mul, Complex.norm_ofNat]
            rw [hm1'] at hm1
            have hm2 := norm_mul_le (3 * iteratedDeriv 2 (cubicAtomPhaseC r s) x)
              (iteratedDeriv 1 (fun y ↦ cubicAtomPhaseC r s y ^ b) x)
            have hm2' : ‖(3 : ℂ) * iteratedDeriv 2 (cubicAtomPhaseC r s) x‖ =
                3 * ‖iteratedDeriv 2 (cubicAtomPhaseC r s) x‖ := by
              rw [norm_mul, Complex.norm_ofNat]
            rw [hm2'] at hm2
            have hm3 := norm_mul_le (iteratedDeriv 3 (cubicAtomPhaseC r s) x)
              (iteratedDeriv 0 (fun y ↦ cubicAtomPhaseC r s y ^ b) x)
            linarith
        _ ≤ (9 * N⁻¹) * ((b : ℝ) ^ 3 * (9 : ℝ) ^ b * N ^ (3 - (b : ℤ))) +
              3 * 9 * ((b : ℝ) ^ 2 * (9 : ℝ) ^ b * N ^ (2 - (b : ℤ))) +
              3 * (9 * N) * ((b : ℝ) * (9 : ℝ) ^ b * N ^ (1 - (b : ℤ))) +
              (9 * N ^ 2) * (1 * (9 : ℝ) ^ b * N ^ (-(b : ℤ))) := by gcongr
        _ = (b : ℝ) ^ 3 * (9 : ℝ) ^ b * 9 * (N⁻¹ * N ^ (3 - (b : ℤ))) +
              3 * (b : ℝ) ^ 2 * (9 : ℝ) ^ b * 9 * N ^ (2 - (b : ℤ)) +
              3 * (b : ℝ) * (9 : ℝ) ^ b * 9 * (N * N ^ (1 - (b : ℤ))) +
              (9 : ℝ) ^ b * 9 * (N ^ 2 * N ^ (-(b : ℤ))) := by ring
        _ = ((b : ℝ) + 1) ^ 3 * (9 * (9 : ℝ) ^ b) * N ^ (2 - (b : ℤ)) := by
              rw [hN_3b, hN_n1b, hN_n2b]; ring

/-- $C^3$ bounds for $E_\tau(x) = e^{i\tau\phi_{r,s}(x)}$ when $|\tau| \le 1$. -/
theorem norm_iteratedDeriv_phaseExp_bounds {r s : ℕ} (hbal : IsBalancedPair r s)
    {τ : ℝ} (hτ : |τ| ≤ 1) (x : ℝ) :
    let N : ℝ := (r + s : ℕ)
    ‖iteratedDeriv 0 (phaseExpDerivFun r s 0 τ) x‖ ≤ 1 ∧
    ‖iteratedDeriv 1 (phaseExpDerivFun r s 0 τ) x‖ ≤ 9 * N ∧
    ‖iteratedDeriv 2 (phaseExpDerivFun r s 0 τ) x‖ ≤ 90 * N ^ 2 ∧
    ‖iteratedDeriv 3 (phaseExpDerivFun r s 0 τ) x‖ ≤ 981 * N ^ 3 := by
  intro N
  have hN1 : 1 ≤ N := by
    rcases hbal with ⟨hr1, _, _⟩
    dsimp [N]
    exact_mod_cast (by omega : 1 ≤ r + s)
  have hN_le_N2 : N ≤ N ^ 2 := by nlinarith
  have h1_le_N2 : 1 ≤ N ^ 2 := hN1.trans hN_le_N2
  have hN2_le_N3 : N ^ 2 ≤ N ^ 3 := by nlinarith
  have hN_le_N3 : N ≤ N ^ 3 := hN_le_N2.trans hN2_le_N3
  have h1_le_N3 : 1 ≤ N ^ 3 := h1_le_N2.trans hN2_le_N3
  set E : ℝ → ℂ := phaseExpDerivFun r s 0 τ
  set θ : ℝ → ℂ := fun y : ℝ ↦ (Complex.I * (τ : ℂ)) * cubicAtomPhaseC r s y
  have hE_eq (y : ℝ) : E y = Complex.exp (θ y) := by
    simp [E, θ, phaseExpDerivFun, cubicAtomPhaseC]; ring_nf
  have hE_norm (y : ℝ) : ‖E y‖ = 1 := by
    have : ((τ * cubicAtomPhase r s y : ℂ) * Complex.I) =
        (((τ * cubicAtomPhase r s y : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    simp [E, phaseExpDerivFun, this, Complex.norm_exp_ofReal_mul_I]
  have hθ_deriv (k : ℕ) (y : ℝ) :
      ‖iteratedDeriv (k + 1) θ y‖ ≤ 9 * N ^ k := by
    have hsmul : θ = (Complex.I * (τ : ℂ)) • cubicAtomPhaseC r s := rfl
    rw [hsmul, iteratedDeriv_const_smul_field, norm_smul, norm_mul, Complex.norm_I,
      Complex.norm_real τ, Real.norm_eq_abs, one_mul]
    have hpk : ‖iteratedDeriv (k + 1) (cubicAtomPhaseC r s) y‖ ≤ 9 * N ^ k := by
      simpa [N] using norm_iteratedDeriv_cubicAtomPhaseC_le hbal (k + 1) y
    calc |τ| * ‖iteratedDeriv (k + 1) (cubicAtomPhaseC r s) y‖
        ≤ 1 * (9 * N ^ k) := by gcongr
      _ = 9 * N ^ k := one_mul _
  have hθ1 : ‖iteratedDeriv 1 θ x‖ ≤ 9 := by simpa using hθ_deriv 0 x
  have hθ2 : ‖iteratedDeriv 2 θ x‖ ≤ 9 * N := by simpa using hθ_deriv 1 x
  have hθ3 : ‖iteratedDeriv 3 θ x‖ ≤ 9 * N ^ 2 := by simpa using hθ_deriv 2 x
  have hcθ : ContDiff ℝ ⊤ θ :=
    (contDiff_cubicAtomPhaseC r s).const_smul (Complex.I * (τ : ℂ))
  have hdE : deriv E = iteratedDeriv 1 θ * E := by
    ext y
    have hθ_diff : DifferentiableAt ℝ θ y :=
      (hcθ.of_le le_top |>.differentiable one_ne_zero y)
    have h1 := ((hθ_diff.hasDerivAt).cexp).deriv
    have hE_fun : E = fun z ↦ Complex.exp (θ z) := funext hE_eq
    rw [hE_fun, h1, Pi.mul_apply, iteratedDeriv_one, mul_comm]
  have hd2E : iteratedDeriv 2 E = (iteratedDeriv 2 θ + iteratedDeriv 1 θ ^ 2) * E := by
    ext y
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdE]
    have hf : DifferentiableAt ℝ (iteratedDeriv 1 θ) y :=
      (hcθ.of_le le_top |>.differentiable_iteratedDeriv 1 (WithTop.coe_lt_top 1)) y
    have hg : DifferentiableAt ℝ E y :=
      ((contDiff_phaseExpDerivFun r s 0 τ).of_le le_top |>.differentiable one_ne_zero y)
    have hprod := (hf.hasDerivAt.mul hg.hasDerivAt).deriv
    change deriv (iteratedDeriv 1 θ * E) y = _ at hprod
    rw [hprod, hdE, Pi.mul_apply, ← iteratedDeriv_succ, iteratedDeriv_one]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  have hd3E : iteratedDeriv 3 E =
      (iteratedDeriv 3 θ + (3 : ℂ) • (iteratedDeriv 2 θ * iteratedDeriv 1 θ) +
        iteratedDeriv 1 θ ^ 3) * E := by
    ext y
    rw [iteratedDeriv_succ, hd2E]
    have hf1 : DifferentiableAt ℝ (iteratedDeriv 2 θ) y :=
      (hcθ.of_le le_top |>.differentiable_iteratedDeriv 2 (WithTop.coe_lt_top 2)) y
    have hf2 : DifferentiableAt ℝ (iteratedDeriv 1 θ) y :=
      (hcθ.of_le le_top |>.differentiable_iteratedDeriv 1 (WithTop.coe_lt_top 1)) y
    have hf : DifferentiableAt ℝ (iteratedDeriv 2 θ + iteratedDeriv 1 θ ^ 2) y := by
      rw [sq]
      exact hf1.add (hf2.mul hf2)
    have hg : DifferentiableAt ℝ E y :=
      ((contDiff_phaseExpDerivFun r s 0 τ).of_le le_top |>.differentiable one_ne_zero y)
    have hprod := (hf.hasDerivAt.mul hg.hasDerivAt).deriv
    change deriv ((iteratedDeriv 2 θ + iteratedDeriv 1 θ ^ 2) * E) y = _ at hprod
    have hpow2 : deriv (iteratedDeriv 1 θ ^ 2) y =
        2 * iteratedDeriv 1 θ y * deriv (iteratedDeriv 1 θ) y := by
      have hp := (hf2.hasDerivAt.mul hf2.hasDerivAt).deriv
      change deriv (iteratedDeriv 1 θ * iteratedDeriv 1 θ) y = _ at hp
      rw [sq, hp]
      ring
    have hf_deriv : deriv (iteratedDeriv 2 θ + iteratedDeriv 1 θ ^ 2) y =
        iteratedDeriv 3 θ y + 2 * iteratedDeriv 1 θ y * iteratedDeriv 2 θ y := by
      have hsq : DifferentiableAt ℝ (iteratedDeriv 1 θ ^ 2) y := by
        rw [sq]; exact hf2.mul hf2
      rw [deriv_add hf1 hsq, hpow2, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    rw [hprod, hf_deriv, hdE, Pi.mul_apply, iteratedDeriv_one]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hE_norm x]
  · rw [iteratedDeriv_one, hdE, Pi.mul_apply, norm_mul, hE_norm x, mul_one]
    linarith
  · rw [hd2E, Pi.mul_apply, norm_mul, hE_norm x, mul_one, Pi.add_apply, Pi.pow_apply]
    calc ‖iteratedDeriv 2 θ x + iteratedDeriv 1 θ x ^ 2‖
        ≤ ‖iteratedDeriv 2 θ x‖ + ‖iteratedDeriv 1 θ x ^ 2‖ := norm_add_le _ _
      _ ≤ ‖iteratedDeriv 2 θ x‖ + ‖iteratedDeriv 1 θ x‖ ^ 2 := by
          gcongr; exact norm_pow_le _ _
      _ ≤ 9 * N + 9 ^ 2 := by gcongr
      _ ≤ 9 * N ^ 2 + 81 * N ^ 2 := by nlinarith
      _ = 90 * N ^ 2 := by ring
  · rw [hd3E, Pi.mul_apply, norm_mul, hE_norm x, mul_one, Pi.add_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.pow_apply]
    have htri1 := norm_add_le
      (iteratedDeriv 3 θ x + (3 : ℂ) * iteratedDeriv 2 θ x * iteratedDeriv 1 θ x)
      (iteratedDeriv 1 θ x ^ 3)
    have htri2 := norm_add_le (iteratedDeriv 3 θ x)
      ((3 : ℂ) * iteratedDeriv 2 θ x * iteratedDeriv 1 θ x)
    have hm12 : ‖(3 : ℂ) * iteratedDeriv 2 θ x * iteratedDeriv 1 θ x‖ ≤
        3 * ‖iteratedDeriv 2 θ x‖ * ‖iteratedDeriv 1 θ x‖ := by
      calc ‖(3 : ℂ) * iteratedDeriv 2 θ x * iteratedDeriv 1 θ x‖
          ≤ ‖(3 : ℂ) * iteratedDeriv 2 θ x‖ * ‖iteratedDeriv 1 θ x‖ := norm_mul_le _ _
        _ = 3 * ‖iteratedDeriv 2 θ x‖ * ‖iteratedDeriv 1 θ x‖ := by
            rw [norm_mul, Complex.norm_ofNat]
    have hp3 := norm_pow_le (iteratedDeriv 1 θ x) 3
    have hb21 : 3 * ‖iteratedDeriv 2 θ x‖ * ‖iteratedDeriv 1 θ x‖ ≤ 3 * (9 * N) * 9 := by
      gcongr
    have hb3 : ‖iteratedDeriv 1 θ x‖ ^ 3 ≤ 9 ^ 3 := by gcongr
    rw [← mul_assoc (3 : ℂ)]
    calc ‖iteratedDeriv 3 θ x + (3 : ℂ) * iteratedDeriv 2 θ x * iteratedDeriv 1 θ x +
            iteratedDeriv 1 θ x ^ 3‖
        ≤ 9 * N ^ 2 + 3 * (9 * N) * 9 + 9 ^ 3 := by linarith
      _ ≤ 9 * N ^ 3 + 243 * N ^ 3 + 729 * N ^ 3 := by nlinarith
      _ = 981 * N ^ 3 := by ring

/-- Equation (`eq:ua-estimates`): uniform $L^\infty$ and $C^3$ estimates for
$u_a(\tau, x) = \phi_{r,s}(x)^a e^{i\tau\phi_{r,s}(x)}$ for $a \le 5$ and $|\tau| \le 1$. -/
theorem norm_phaseExpDerivFun_bounds {r s : ℕ} (hbal : IsBalancedPair r s)
    {a : ℕ} (ha : a ≤ 5) {τ : ℝ} (hτ : |τ| ≤ 1) (x : ℝ) :
    let N : ℝ := (r + s : ℕ)
    ‖phaseExpDerivFun r s a τ x‖ ≤ (9 : ℝ) ^ 5 * N ^ (-(a : ℤ)) ∧
    ‖iteratedDeriv 3 (phaseExpDerivFun r s a τ) x‖ ≤
      (9 : ℝ) ^ 5 * 3131 * N ^ (3 - (a : ℤ)) := by
  intro N
  have hN_pos : 0 < N := by
    rcases hbal with ⟨hr1, _, _⟩
    dsimp [N]; positivity
  have hN_ne : N ≠ 0 := hN_pos.ne'
  rcases norm_iteratedDeriv_phasePow_bounds hbal a x with ⟨hg0, hg1, hg2, hg3⟩
  rcases norm_iteratedDeriv_phaseExp_bounds hbal hτ x with ⟨he0, he1, he2, he3⟩
  have h9a : (9 : ℝ) ^ a ≤ (9 : ℝ) ^ 5 := pow_le_pow_right₀ (by norm_num) ha
  have ha_real : (a : ℝ) ≤ 5 := by exact_mod_cast ha
  have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hprod_eq : phaseExpDerivFun r s a τ =
      (fun y : ℝ ↦ cubicAtomPhaseC r s y ^ a) * phaseExpDerivFun r s 0 τ := by
    ext y; simp [phaseExpDerivFun]
  have hf : ContDiffAt ℝ 3 (fun y : ℝ ↦ cubicAtomPhaseC r s y ^ a) x :=
    (((contDiff_cubicAtomPhaseC r s).pow a).of_le le_top).contDiffAt
  have he : ContDiffAt ℝ 3 (phaseExpDerivFun r s 0 τ) x :=
    ((contDiff_phaseExpDerivFun r s 0 τ).of_le le_top).contDiffAt
  refine ⟨?_, ?_⟩
  · have h0 : ‖phaseExpDerivFun r s a τ x‖ ≤ 1 * (9 : ℝ) ^ a * N ^ (-(a : ℤ)) * 1 := by
      have hmul : ‖phaseExpDerivFun r s a τ x‖ =
          ‖iteratedDeriv 0 (fun y ↦ cubicAtomPhaseC r s y ^ a) x‖ *
            ‖iteratedDeriv 0 (phaseExpDerivFun r s 0 τ) x‖ := by
        simp [phaseExpDerivFun]
      rw [hmul]
      exact mul_le_mul hg0 he0 (norm_nonneg _) (by positivity)
    calc ‖phaseExpDerivFun r s a τ x‖
        ≤ (9 : ℝ) ^ a * N ^ (-(a : ℤ)) := by linarith
      _ ≤ (9 : ℝ) ^ 5 * N ^ (-(a : ℤ)) := by gcongr
  · rw [hprod_eq, iteratedDeriv_mul hf he]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
      show Nat.choose 3 2 = 3 by decide, Nat.cast_one, Nat.cast_ofNat, one_mul, tsub_zero,
      tsub_self]
    have hN_2a_1 : N ^ (2 - (a : ℤ)) * N = N ^ (3 - (a : ℤ)) := by
      conv_lhs => rhs; rw [← zpow_one N]
      rw [← zpow_add₀ hN_ne]; congr 1; omega
    have hN_1a_2 : N ^ (1 - (a : ℤ)) * N ^ 2 = N ^ (3 - (a : ℤ)) := by
      rw [← zpow_natCast N 2, ← zpow_add₀ hN_ne]; congr 1; omega
    have hN_na_3 : N ^ (-(a : ℤ)) * N ^ 3 = N ^ (3 - (a : ℤ)) := by
      rw [← zpow_natCast N 3, ← zpow_add₀ hN_ne]; congr 1; omega
    have htri1 := norm_add_le
      (iteratedDeriv 0 (fun y ↦ cubicAtomPhaseC r s y ^ a) x *
          iteratedDeriv 3 (phaseExpDerivFun r s 0 τ) x +
        3 * iteratedDeriv 1 (fun y ↦ cubicAtomPhaseC r s y ^ a) x *
          iteratedDeriv 2 (phaseExpDerivFun r s 0 τ) x +
        3 * iteratedDeriv 2 (fun y ↦ cubicAtomPhaseC r s y ^ a) x *
          iteratedDeriv 1 (phaseExpDerivFun r s 0 τ) x)
      (iteratedDeriv 3 (fun y ↦ cubicAtomPhaseC r s y ^ a) x *
        iteratedDeriv 0 (phaseExpDerivFun r s 0 τ) x)
    have htri2 := norm_add_le
      (iteratedDeriv 0 (fun y ↦ cubicAtomPhaseC r s y ^ a) x *
          iteratedDeriv 3 (phaseExpDerivFun r s 0 τ) x +
        3 * iteratedDeriv 1 (fun y ↦ cubicAtomPhaseC r s y ^ a) x *
          iteratedDeriv 2 (phaseExpDerivFun r s 0 τ) x)
      (3 * iteratedDeriv 2 (fun y ↦ cubicAtomPhaseC r s y ^ a) x *
        iteratedDeriv 1 (phaseExpDerivFun r s 0 τ) x)
    have htri3 := norm_add_le
      (iteratedDeriv 0 (fun y ↦ cubicAtomPhaseC r s y ^ a) x *
        iteratedDeriv 3 (phaseExpDerivFun r s 0 τ) x)
      (3 * iteratedDeriv 1 (fun y ↦ cubicAtomPhaseC r s y ^ a) x *
        iteratedDeriv 2 (phaseExpDerivFun r s 0 τ) x)
    have hm0 := norm_mul_le (iteratedDeriv 0 (fun y ↦ cubicAtomPhaseC r s y ^ a) x)
      (iteratedDeriv 3 (phaseExpDerivFun r s 0 τ) x)
    have hm1 := norm_mul_le (3 * iteratedDeriv 1 (fun y ↦ cubicAtomPhaseC r s y ^ a) x)
      (iteratedDeriv 2 (phaseExpDerivFun r s 0 τ) x)
    have hm1' : ‖(3 : ℂ) * iteratedDeriv 1 (fun y ↦ cubicAtomPhaseC r s y ^ a) x‖ =
        3 * ‖iteratedDeriv 1 (fun y ↦ cubicAtomPhaseC r s y ^ a) x‖ := by
      rw [norm_mul, Complex.norm_ofNat]
    rw [hm1'] at hm1
    have hm2 := norm_mul_le (3 * iteratedDeriv 2 (fun y ↦ cubicAtomPhaseC r s y ^ a) x)
      (iteratedDeriv 1 (phaseExpDerivFun r s 0 τ) x)
    have hm2' : ‖(3 : ℂ) * iteratedDeriv 2 (fun y ↦ cubicAtomPhaseC r s y ^ a) x‖ =
        3 * ‖iteratedDeriv 2 (fun y ↦ cubicAtomPhaseC r s y ^ a) x‖ := by
      rw [norm_mul, Complex.norm_ofNat]
    rw [hm2'] at hm2
    have hm3 := norm_mul_le (iteratedDeriv 3 (fun y ↦ cubicAtomPhaseC r s y ^ a) x)
      (iteratedDeriv 0 (phaseExpDerivFun r s 0 τ) x)
    have hb0 : ‖iteratedDeriv 0 (fun y ↦ cubicAtomPhaseC r s y ^ a) x‖ *
        ‖iteratedDeriv 3 (phaseExpDerivFun r s 0 τ) x‖ ≤
        (1 * (9 : ℝ) ^ a * N ^ (-(a : ℤ))) * (981 * N ^ 3) := by gcongr
    have hb1 : 3 * ‖iteratedDeriv 1 (fun y ↦ cubicAtomPhaseC r s y ^ a) x‖ *
        ‖iteratedDeriv 2 (phaseExpDerivFun r s 0 τ) x‖ ≤
        3 * ((a : ℝ) * (9 : ℝ) ^ a * N ^ (1 - (a : ℤ))) * (90 * N ^ 2) := by gcongr
    have hb2 : 3 * ‖iteratedDeriv 2 (fun y ↦ cubicAtomPhaseC r s y ^ a) x‖ *
        ‖iteratedDeriv 1 (phaseExpDerivFun r s 0 τ) x‖ ≤
        3 * ((a : ℝ) ^ 2 * (9 : ℝ) ^ a * N ^ (2 - (a : ℤ))) * (9 * N) := by gcongr
    have hb3 : ‖iteratedDeriv 3 (fun y ↦ cubicAtomPhaseC r s y ^ a) x‖ *
        ‖iteratedDeriv 0 (phaseExpDerivFun r s 0 τ) x‖ ≤
        ((a : ℝ) ^ 3 * (9 : ℝ) ^ a * N ^ (3 - (a : ℤ))) * 1 := by gcongr
    have hsum_le :
        ‖iteratedDeriv 0 (fun y ↦ cubicAtomPhaseC r s y ^ a) x *
            iteratedDeriv 3 (phaseExpDerivFun r s 0 τ) x +
          3 * iteratedDeriv 1 (fun y ↦ cubicAtomPhaseC r s y ^ a) x *
            iteratedDeriv 2 (phaseExpDerivFun r s 0 τ) x +
          3 * iteratedDeriv 2 (fun y ↦ cubicAtomPhaseC r s y ^ a) x *
            iteratedDeriv 1 (phaseExpDerivFun r s 0 τ) x +
          iteratedDeriv 3 (fun y ↦ cubicAtomPhaseC r s y ^ a) x *
            iteratedDeriv 0 (phaseExpDerivFun r s 0 τ) x‖ ≤
        ((a : ℝ) ^ 3 + 27 * (a : ℝ) ^ 2 + 270 * (a : ℝ) + 981) *
          (9 : ℝ) ^ a * N ^ (3 - (a : ℤ)) := by
      have hrew :
          (1 * (9 : ℝ) ^ a * N ^ (-(a : ℤ))) * (981 * N ^ 3) +
          3 * ((a : ℝ) * (9 : ℝ) ^ a * N ^ (1 - (a : ℤ))) * (90 * N ^ 2) +
          3 * ((a : ℝ) ^ 2 * (9 : ℝ) ^ a * N ^ (2 - (a : ℤ))) * (9 * N) +
          ((a : ℝ) ^ 3 * (9 : ℝ) ^ a * N ^ (3 - (a : ℤ))) * 1 =
          ((a : ℝ) ^ 3 + 27 * (a : ℝ) ^ 2 + 270 * (a : ℝ) + 981) *
            (9 : ℝ) ^ a * N ^ (3 - (a : ℤ)) := by
        calc (1 * (9 : ℝ) ^ a * N ^ (-(a : ℤ))) * (981 * N ^ 3) +
              3 * ((a : ℝ) * (9 : ℝ) ^ a * N ^ (1 - (a : ℤ))) * (90 * N ^ 2) +
              3 * ((a : ℝ) ^ 2 * (9 : ℝ) ^ a * N ^ (2 - (a : ℤ))) * (9 * N) +
              ((a : ℝ) ^ 3 * (9 : ℝ) ^ a * N ^ (3 - (a : ℤ))) * 1
            = 981 * (9 : ℝ) ^ a * (N ^ (-(a : ℤ)) * N ^ 3) +
              270 * (a : ℝ) * (9 : ℝ) ^ a * (N ^ (1 - (a : ℤ)) * N ^ 2) +
              27 * (a : ℝ) ^ 2 * (9 : ℝ) ^ a * (N ^ (2 - (a : ℤ)) * N) +
              (a : ℝ) ^ 3 * (9 : ℝ) ^ a * N ^ (3 - (a : ℤ)) := by ring
          _ = ((a : ℝ) ^ 3 + 27 * (a : ℝ) ^ 2 + 270 * (a : ℝ) + 981) *
                (9 : ℝ) ^ a * N ^ (3 - (a : ℤ)) := by
              rw [hN_na_3, hN_1a_2, hN_2a_1]; ring
      linarith
    have hpoly_a : (a : ℝ) ^ 3 + 27 * (a : ℝ) ^ 2 + 270 * (a : ℝ) + 981 ≤ 3131 := by
      have ha2 : (a : ℝ) ^ 2 ≤ 25 := by nlinarith
      have ha3 : (a : ℝ) ^ 3 ≤ 125 := by nlinarith
      linarith
    calc _ ≤ ((a : ℝ) ^ 3 + 27 * (a : ℝ) ^ 2 + 270 * (a : ℝ) + 981) *
            (9 : ℝ) ^ a * N ^ (3 - (a : ℤ)) := hsum_le
      _ ≤ 3131 * (9 : ℝ) ^ 5 * N ^ (3 - (a : ℤ)) := by gcongr
      _ = (9 : ℝ) ^ 5 * 3131 * N ^ (3 - (a : ℤ)) := by ring

/-! ### 3. Fifth-Order Differentiation in `WeightedFourierSeq` and Lemma 2.4 -/

/-- The Fourier coefficient sequence of $u_a(\tau) = \phi_{r,s}^a e^{i\tau\phi_{r,s}}$ in
`WeightedFourierSeq`. -/
def phaseFourierSeq (r s a : ℕ) (τ : ℝ) : WeightedFourierSeq where
  seq := torusFourierCoeff (phaseExpDerivFun r s a τ)
  summable_weight := by
    have hc5 : ContDiff ℝ 5 (phaseExpDerivFun r s a τ) :=
      (contDiff_phaseExpDerivFun r s a τ).of_le le_top
    obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc5.continuous.continuousOn)
    obtain ⟨M5, hM5⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hc5.continuous_iteratedDeriv 5 le_rfl).continuousOn)
    set M : ℝ := max M0 M5
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      (summable_inv_one_add_sq_int.mul_left (12 * M))
    exact norm_torusFourierCoeff_le_of_contDiff5 _ (periodic_phaseExpDerivFun r s a τ) hc5
      (fun x hx ↦ (hM0 x hx).trans (le_max_left M0 M5))
      (fun x hx ↦ (hM5 x hx).trans (le_max_right M0 M5)) m

@[simp]
theorem seq_phaseFourierSeq (r s a : ℕ) (τ : ℝ) (m : ℤ) :
    (phaseFourierSeq r s a τ).seq m = torusFourierCoeff (phaseExpDerivFun r s a τ) m := rfl

/-- Complex scalar multiplication on `WeightedFourierSeq`. -/
def mulComplex (z : ℂ) (u : WeightedFourierSeq) : WeightedFourierSeq where
  seq m := z * u.seq m
  summable_weight := by
    refine (u.summable_weight.mul_left ‖z‖).congr fun m ↦ ?_
    rw [norm_mul]; ring

@[simp]
theorem seq_mulComplex (z : ℂ) (u : WeightedFourierSeq) (m : ℤ) :
    (mulComplex z u).seq m = z * u.seq m := rfl

theorem mulComplex_mulComplex (z w : ℂ) (u : WeightedFourierSeq) :
    mulComplex z (mulComplex w u) = mulComplex (z * w) u := by
  ext m; simp [mul_assoc]

/-- Linear map underlying `mulComplexCLM`. -/
def mulComplexLM (z : ℂ) : WeightedFourierSeq →ₗ[ℝ] WeightedFourierSeq where
  toFun := mulComplex z
  map_add' u v := by
    ext m
    simp only [seq_mulComplex, WeightedFourierSeq.seq_add]
    ring
  map_smul' c u := by
    ext m
    simp only [seq_mulComplex, RingHom.id_apply, WeightedFourierSeq.seq_smul]
    ring

/-- `mulComplex z` as a continuous $\mathbb{R}$-linear operator on `WeightedFourierSeq`. -/
def mulComplexCLM (z : ℂ) : WeightedFourierSeq →L[ℝ] WeightedFourierSeq :=
  LinearMap.mkContinuous (mulComplexLM z) ‖z‖ fun u ↦ by
    rw [WeightedFourierSeq.norm_def, WeightedFourierSeq.norm_def, ← tsum_mul_left]
    refine le_of_eq (tsum_congr fun m ↦ ?_)
    simp only [mulComplexLM, LinearMap.coe_mk, AddHom.coe_mk, seq_mulComplex, norm_mul]
    ring

@[simp]
theorem mulComplexCLM_apply (z : ℂ) (u : WeightedFourierSeq) :
    mulComplexCLM z u = mulComplex z u := rfl

/-- Spatial $x$-derivative of $u_a(\tau, x)$ expressed in terms of $u_{a-1}$ and $u_a$. -/
theorem deriv_phaseExpDerivFun_x (r s a : ℕ) (τ : ℝ) :
    deriv (phaseExpDerivFun r s a τ) =
      match a with
      | 0 => fun x : ℝ ↦ (Complex.I * (τ : ℂ)) * (deriv (cubicAtomPhaseC r s) x *
          phaseExpDerivFun r s 0 τ x)
      | b + 1 => fun x : ℝ ↦ ((b + 1 : ℂ)) * (deriv (cubicAtomPhaseC r s) x *
          phaseExpDerivFun r s b τ x) +
          (Complex.I * (τ : ℂ)) * (deriv (cubicAtomPhaseC r s) x *
            phaseExpDerivFun r s (b + 1) τ x) := by
  have hψ_diff (x : ℝ) : DifferentiableAt ℝ (cubicAtomPhaseC r s) x :=
    ((contDiff_cubicAtomPhaseC r s).of_le le_top |>.differentiable one_ne_zero x)
  have hE_deriv (x : ℝ) :
      HasDerivAt (phaseExpDerivFun r s 0 τ)
        ((Complex.I * (τ : ℂ)) * (deriv (cubicAtomPhaseC r s) x *
          phaseExpDerivFun r s 0 τ x)) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ (Complex.I * (τ : ℂ)) * cubicAtomPhaseC r s y)
        ((Complex.I * (τ : ℂ)) * deriv (cubicAtomPhaseC r s) x) x :=
      (hψ_diff x).hasDerivAt.const_mul _
    have hfun : phaseExpDerivFun r s 0 τ =
        fun y : ℝ ↦ Complex.exp ((Complex.I * (τ : ℂ)) * cubicAtomPhaseC r s y) := by
      ext y; simp [phaseExpDerivFun, cubicAtomPhaseC]; ring_nf
    rw [hfun]
    convert hlin.cexp using 1
    ring
  cases a with
  | zero =>
    ext x; exact (hE_deriv x).deriv
  | succ b =>
    ext x
    have hpow_diff : ∀ m : ℕ, HasDerivAt (fun y : ℝ ↦ cubicAtomPhaseC r s y ^ (m + 1))
        ((m + 1 : ℂ) * cubicAtomPhaseC r s x ^ m * deriv (cubicAtomPhaseC r s) x) x := by
      intro m
      induction m with
      | zero => simpa using (hψ_diff x).hasDerivAt
      | succ m ihm =>
        have hmul := ihm.mul (hψ_diff x).hasDerivAt
        convert hmul using 1
        · ext y; simp [pow_succ]
        · push_cast; ring
    have hfun : phaseExpDerivFun r s (b + 1) τ =
        fun y : ℝ ↦ cubicAtomPhaseC r s y ^ (b + 1) * phaseExpDerivFun r s 0 τ y := by
      ext y; simp [phaseExpDerivFun]
    have hp := ((hpow_diff b).mul (hE_deriv x)).deriv
    change deriv (fun y : ℝ ↦ cubicAtomPhaseC r s y ^ (b + 1) * phaseExpDerivFun r s 0 τ y) x = _
      at hp
    rw [hfun, hp]
    dsimp only [phaseExpDerivFun]
    ring

/-- Pointwise $\tau$-derivative of $\partial_x^k u_a(\tau, x)$ for all $k, a \in \mathbb{N}$. -/
theorem hasDerivAt_iteratedDeriv_phaseExpDerivFun (r s k a : ℕ) (τ x : ℝ) :
    HasDerivAt (fun σ : ℝ ↦ iteratedDeriv k (phaseExpDerivFun r s a σ) x)
      (Complex.I * iteratedDeriv k (phaseExpDerivFun r s (a + 1) τ) x) τ := by
  induction k using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    cases k with
    | zero =>
      simp only [iteratedDeriv_zero]
      have hlin : HasDerivAt (fun σ : ℝ ↦ ((σ : ℂ) * cubicAtomPhaseC r s x) * Complex.I)
          ((1 * cubicAtomPhaseC r s x) * Complex.I) τ :=
        ((Complex.ofRealCLM.hasDerivAt.mul_const _).mul_const _)
      have hfun : (fun σ : ℝ ↦ phaseExpDerivFun r s a σ x) =
          fun σ : ℝ ↦ cubicAtomPhaseC r s x ^ a *
            Complex.exp (((σ : ℂ) * cubicAtomPhaseC r s x) * Complex.I) := by
        ext σ; simp [phaseExpDerivFun, cubicAtomPhaseC]
      rw [hfun]
      have hd := hlin.cexp.const_mul (cubicAtomPhaseC r s x ^ a)
      convert hd using 1
      simp [phaseExpDerivFun, cubicAtomPhaseC, pow_succ]
      ring
    | succ k =>
      have hdψ_k : ContDiff ℝ k (deriv (cubicAtomPhaseC r s)) :=
        (contDiff_succ_iff_deriv.mp ((contDiff_cubicAtomPhaseC r s).of_le le_top)).2.2
      have hleib (c : ℕ) (σ : ℝ) :
          iteratedDeriv k
            (fun y : ℝ ↦ deriv (cubicAtomPhaseC r s) y * phaseExpDerivFun r s c σ y) x =
          ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℂ) * iteratedDeriv i (deriv (cubicAtomPhaseC r s)) x *
              iteratedDeriv (k - i) (phaseExpDerivFun r s c σ) x :=
        iteratedDeriv_fun_mul hdψ_k.contDiffAt
          (((contDiff_phaseExpDerivFun r s c σ).of_le le_top).contDiffAt)
      have hdiff_factor (b : ℕ) :
          HasDerivAt
            (fun σ : ℝ ↦ iteratedDeriv k
              (fun y : ℝ ↦ deriv (cubicAtomPhaseC r s) y * phaseExpDerivFun r s b σ y) x)
            (Complex.I * iteratedDeriv k
              (fun y : ℝ ↦
                deriv (cubicAtomPhaseC r s) y * phaseExpDerivFun r s (b + 1) τ y) x) τ := by
        simp_rw [hleib b]
        have hsum : HasDerivAt
            (fun σ : ℝ ↦ ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℂ) * iteratedDeriv i (deriv (cubicAtomPhaseC r s)) x *
                iteratedDeriv (k - i) (phaseExpDerivFun r s b σ) x)
            (∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℂ) * iteratedDeriv i (deriv (cubicAtomPhaseC r s)) x *
                (Complex.I * iteratedDeriv (k - i) (phaseExpDerivFun r s (b + 1) τ) x)) τ :=
          HasDerivAt.fun_sum fun i _ ↦ (ih (k - i) (by omega) b).const_mul _
        convert hsum using 1
        rw [hleib (b + 1) τ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hlin_comb (c1 c2 : ℂ) (f1 f2 : ℝ → ℂ) (y0 : ℝ)
          (hf1 : ContDiffAt ℝ k f1 y0) (hf2 : ContDiffAt ℝ k f2 y0) :
          iteratedDeriv k (fun y ↦ c1 * f1 y + c2 * f2 y) y0 =
            c1 * iteratedDeriv k f1 y0 + c2 * iteratedDeriv k f2 y0 := by
        have h1 := iteratedDeriv_fun_add (hf1.const_smul c1) (hf2.const_smul c2)
        change iteratedDeriv k (fun y ↦ c1 • f1 y + c2 • f2 y) y0 = _
        rw [h1, iteratedDeriv_fun_const_smul_field, iteratedDeriv_fun_const_smul_field]
        rfl
      cases a with
      | zero =>
        have hrew (σ : ℝ) :
            iteratedDeriv (k + 1) (phaseExpDerivFun r s 0 σ) x =
              (Complex.I * (σ : ℂ)) * iteratedDeriv k
                (fun y : ℝ ↦ deriv (cubicAtomPhaseC r s) y * phaseExpDerivFun r s 0 σ y) x := by
          rw [iteratedDeriv_succ', deriv_phaseExpDerivFun_x r s 0 σ]
          change iteratedDeriv k
            ((Complex.I * (σ : ℂ)) •
              fun y : ℝ ↦ deriv (cubicAtomPhaseC r s) y * phaseExpDerivFun r s 0 σ y) x = _
          rw [iteratedDeriv_const_smul_field]
          rfl
        have hrew1 :
            iteratedDeriv (k + 1) (phaseExpDerivFun r s 1 τ) x =
              iteratedDeriv k
                (fun y : ℝ ↦ deriv (cubicAtomPhaseC r s) y * phaseExpDerivFun r s 0 τ y) x +
              (Complex.I * (τ : ℂ)) * iteratedDeriv k
                (fun y : ℝ ↦ deriv (cubicAtomPhaseC r s) y * phaseExpDerivFun r s 1 τ y) x := by
          rw [iteratedDeriv_succ', deriv_phaseExpDerivFun_x r s 1 τ]
          have hc1 : ContDiffAt ℝ k
              (fun y : ℝ ↦ deriv (cubicAtomPhaseC r s) y * phaseExpDerivFun r s 0 τ y) x :=
            (hdψ_k.mul ((contDiff_phaseExpDerivFun r s 0 τ).of_le le_top)).contDiffAt
          have hc2 : ContDiffAt ℝ k
              (fun y : ℝ ↦ deriv (cubicAtomPhaseC r s) y * phaseExpDerivFun r s 1 τ y) x :=
            (hdψ_k.mul ((contDiff_phaseExpDerivFun r s 1 τ).of_le le_top)).contDiffAt
          dsimp only
          rw [hlin_comb _ _ _ _ x hc1 hc2]
          simp
        simp_rw [hrew]
        rw [hrew1]
        have hlin : HasDerivAt (fun σ : ℝ ↦ Complex.I * (σ : ℂ)) (Complex.I * 1) τ :=
          Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
        have hprod := hlin.mul (hdiff_factor 0)
        convert hprod using 1
        ring
      | succ b =>
        have hrew_gen (c : ℕ) (σ : ℝ) :
            iteratedDeriv (k + 1) (phaseExpDerivFun r s (c + 1) σ) x =
              ((c + 1 : ℂ)) * iteratedDeriv k
                (fun y : ℝ ↦ deriv (cubicAtomPhaseC r s) y * phaseExpDerivFun r s c σ y) x +
              (Complex.I * (σ : ℂ)) * iteratedDeriv k
                (fun y : ℝ ↦
                  deriv (cubicAtomPhaseC r s) y * phaseExpDerivFun r s (c + 1) σ y) x := by
          rw [iteratedDeriv_succ', deriv_phaseExpDerivFun_x r s (c + 1) σ]
          have hc1 : ContDiffAt ℝ k
              (fun y : ℝ ↦ deriv (cubicAtomPhaseC r s) y * phaseExpDerivFun r s c σ y) x :=
            (hdψ_k.mul ((contDiff_phaseExpDerivFun r s c σ).of_le le_top)).contDiffAt
          have hc2 : ContDiffAt ℝ k
              (fun y : ℝ ↦ deriv (cubicAtomPhaseC r s) y * phaseExpDerivFun r s (c + 1) σ y) x :=
            (hdψ_k.mul ((contDiff_phaseExpDerivFun r s (c + 1) σ).of_le le_top)).contDiffAt
          dsimp only
          exact hlin_comb _ _ _ _ x hc1 hc2
        simp_rw [hrew_gen b]
        rw [hrew_gen (b + 1) τ]
        have hlin : HasDerivAt (fun σ : ℝ ↦ Complex.I * (σ : ℂ)) (Complex.I * 1) τ :=
          Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
        have hterm1 := (hdiff_factor b).const_mul ((b + 1 : ℂ))
        have hterm2 := hlin.mul (hdiff_factor (b + 1))
        convert hterm1.add hterm2 using 1
        push_cast
        ring

/-- Joint continuity of `(σ, y) ↦ iteratedDeriv k (phaseExpDerivFun r s a σ) y` on `ℝ × ℝ`. -/
theorem continuous_iteratedDeriv_phaseExpDerivFun_prod (r s k a : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv k (phaseExpDerivFun r s a p.1) p.2) := by
  induction k using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    cases k with
    | zero =>
      simp only [iteratedDeriv_zero, phaseExpDerivFun]
      exact (((contDiff_cubicAtomPhaseC r s).continuous.comp continuous_snd).pow a).mul
        (Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp continuous_fst).mul
            ((Complex.continuous_ofReal.comp
              ((contDiff_cubicAtomPhase r s).continuous.comp continuous_snd)))).mul
            continuous_const))
    | succ k =>
      have hdψ_k : ContDiff ℝ k (deriv (cubicAtomPhaseC r s)) :=
        (contDiff_succ_iff_deriv.mp ((contDiff_cubicAtomPhaseC r s).of_le le_top)).2.2
      have hfactor (b : ℕ) :
          Continuous (fun p : ℝ × ℝ ↦
            iteratedDeriv k
              (fun y : ℝ ↦ deriv (cubicAtomPhaseC r s) y * phaseExpDerivFun r s b p.1 y) p.2) := by
        have hleib (p : ℝ × ℝ) :
            iteratedDeriv k
              (fun y : ℝ ↦ deriv (cubicAtomPhaseC r s) y * phaseExpDerivFun r s b p.1 y) p.2 =
            ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℂ) * iteratedDeriv i (deriv (cubicAtomPhaseC r s)) p.2 *
                iteratedDeriv (k - i) (phaseExpDerivFun r s b p.1) p.2 :=
          iteratedDeriv_fun_mul hdψ_k.contDiffAt
            (((contDiff_phaseExpDerivFun r s b p.1).of_le le_top).contDiffAt)
        simp_rw [hleib]
        have hsum_cont : ∀ m : ℕ, m ≤ k + 1 → Continuous (fun p : ℝ × ℝ ↦
            ∑ i ∈ Finset.range m,
              (k.choose i : ℂ) * iteratedDeriv i (deriv (cubicAtomPhaseC r s)) p.2 *
                iteratedDeriv (k - i) (phaseExpDerivFun r s b p.1) p.2) := by
          intro m hm
          induction m with
          | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
          | succ m ihm =>
            simp_rw [Finset.sum_range_succ]
            have hdψ_m : ContDiff ℝ m (deriv (cubicAtomPhaseC r s)) :=
              (contDiff_succ_iff_deriv.mp ((contDiff_cubicAtomPhaseC r s).of_le le_top)).2.2
            have hdψ_m_cont : Continuous (iteratedDeriv m (deriv (cubicAtomPhaseC r s))) :=
              hdψ_m.continuous_iteratedDeriv m le_rfl
            exact (ihm (by omega)).add
              ((continuous_const.mul (hdψ_m_cont.comp continuous_snd)).mul
                (ih (k - m) (by omega) b))
        exact hsum_cont (k + 1) le_rfl
      have hlin_comb (c1 c2 : ℂ) (f1 f2 : ℝ → ℂ) (y0 : ℝ)
          (hf1 : ContDiffAt ℝ k f1 y0) (hf2 : ContDiffAt ℝ k f2 y0) :
          iteratedDeriv k (fun y ↦ c1 * f1 y + c2 * f2 y) y0 =
            c1 * iteratedDeriv k f1 y0 + c2 * iteratedDeriv k f2 y0 := by
        have h1 := iteratedDeriv_fun_add (hf1.const_smul c1) (hf2.const_smul c2)
        change iteratedDeriv k (fun y ↦ c1 • f1 y + c2 • f2 y) y0 = _
        rw [h1, iteratedDeriv_fun_const_smul_field, iteratedDeriv_fun_const_smul_field]
        rfl
      cases a with
      | zero =>
        have hrew (p : ℝ × ℝ) :
            iteratedDeriv (k + 1) (phaseExpDerivFun r s 0 p.1) p.2 =
              (Complex.I * (p.1 : ℂ)) * iteratedDeriv k
                (fun y : ℝ ↦ deriv (cubicAtomPhaseC r s) y * phaseExpDerivFun r s 0 p.1 y) p.2 := by
          rw [iteratedDeriv_succ', deriv_phaseExpDerivFun_x r s 0 p.1]
          change iteratedDeriv k
            ((Complex.I * (p.1 : ℂ)) •
              fun y : ℝ ↦ deriv (cubicAtomPhaseC r s) y * phaseExpDerivFun r s 0 p.1 y) p.2 = _
          rw [iteratedDeriv_const_smul_field]
          rfl
        simp_rw [hrew]
        exact ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
          (hfactor 0))
      | succ b =>
        have hrew (p : ℝ × ℝ) :
            iteratedDeriv (k + 1) (phaseExpDerivFun r s (b + 1) p.1) p.2 =
              ((b + 1 : ℂ)) * iteratedDeriv k
                (fun y : ℝ ↦ deriv (cubicAtomPhaseC r s) y * phaseExpDerivFun r s b p.1 y) p.2 +
              (Complex.I * (p.1 : ℂ)) * iteratedDeriv k
                (fun y : ℝ ↦
                  deriv (cubicAtomPhaseC r s) y * phaseExpDerivFun r s (b + 1) p.1 y) p.2 := by
          rw [iteratedDeriv_succ', deriv_phaseExpDerivFun_x r s (b + 1) p.1]
          have hc1 : ContDiffAt ℝ k
              (fun y : ℝ ↦ deriv (cubicAtomPhaseC r s) y * phaseExpDerivFun r s b p.1 y) p.2 :=
            (hdψ_k.mul ((contDiff_phaseExpDerivFun r s b p.1).of_le le_top)).contDiffAt
          have hc2 : ContDiffAt ℝ k
              (fun y : ℝ ↦
                deriv (cubicAtomPhaseC r s) y * phaseExpDerivFun r s (b + 1) p.1 y) p.2 :=
            (hdψ_k.mul ((contDiff_phaseExpDerivFun r s (b + 1) p.1).of_le le_top)).contDiffAt
          dsimp only
          exact hlin_comb _ _ _ _ p.2 hc1 hc2
        simp_rw [hrew]
        exact (continuous_const.mul (hfactor b)).add
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
            (hfactor (b + 1)))

/-- Differentiability of `τ ↦ phaseFourierSeq r s a τ` in `WeightedFourierSeq`. -/
theorem hasDerivAt_phaseFourierSeq (r s a : ℕ) (τ : ℝ) :
    HasDerivAt (phaseFourierSeq r s a)
      (mulComplex Complex.I (phaseFourierSeq r s (a + 1) τ)) τ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcomp0 : IsCompact (Icc (τ - 1) (τ + 1) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨K0, hK0⟩ := hcomp0.exists_bound_of_continuousOn
    (continuous_iteratedDeriv_phaseExpDerivFun_prod r s 0 (a + 2)).continuousOn
  obtain ⟨K5, hK5⟩ := hcomp0.exists_bound_of_continuousOn
    (continuous_iteratedDeriv_phaseExpDerivFun_prod r s 5 (a + 2)).continuousOn
  set K : ℝ := max 0 (max K0 K5)
  have hK_nonneg : 0 ≤ K := le_max_left 0 _
  set S : ℝ := ∑' m : ℤ, ((1 + (m : ℝ) ^ 2)⁻¹)
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  have hbound : ∀ᶠ h : ℝ in 𝓝[≠] 0,
      ‖h⁻¹ • (phaseFourierSeq r s a (τ + h) - phaseFourierSeq r s a τ) -
        mulComplex Complex.I (phaseFourierSeq r s (a + 1) τ)‖ ≤
      (12 * K * S) * |h| := by
    have hnhds : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with h hh_mem hh_ne
    have hh_abs : |h| ≤ 1 := abs_le.mpr ⟨hh_mem.1.le, hh_mem.2.le⟩
    set R : ℝ → ℂ := fun x : ℝ ↦
      ((h⁻¹ : ℝ) : ℂ) * (phaseExpDerivFun r s a (τ + h) x - phaseExpDerivFun r s a τ x) -
        Complex.I * phaseExpDerivFun r s (a + 1) τ x
    have hR_per : Function.Periodic R (2 * Real.pi) := fun x ↦ by
      dsimp [R]
      rw [periodic_phaseExpDerivFun r s a (τ + h) x, periodic_phaseExpDerivFun r s a τ x,
        periodic_phaseExpDerivFun r s (a + 1) τ x]
    have hR_smooth : ContDiff ℝ ⊤ R :=
      ((contDiff_const.mul ((contDiff_phaseExpDerivFun r s a (τ + h)).sub
        (contDiff_phaseExpDerivFun r s a τ))).sub
        (contDiff_const.mul (contDiff_phaseExpDerivFun r s (a + 1) τ)))
    have hR_iter (m : ℕ) (x : ℝ) :
        iteratedDeriv m R x =
          ((h⁻¹ : ℝ) : ℂ) * (iteratedDeriv m (phaseExpDerivFun r s a (τ + h)) x -
            iteratedDeriv m (phaseExpDerivFun r s a τ) x) -
          Complex.I * iteratedDeriv m (phaseExpDerivFun r s (a + 1) τ) x := by
      have hc1 : ContDiffAt ℝ m (phaseExpDerivFun r s a (τ + h)) x :=
        ((contDiff_phaseExpDerivFun r s a (τ + h)).of_le le_top).contDiffAt
      have hc2 : ContDiffAt ℝ m (phaseExpDerivFun r s a τ) x :=
        ((contDiff_phaseExpDerivFun r s a τ).of_le le_top).contDiffAt
      have hc3 : ContDiffAt ℝ m (phaseExpDerivFun r s (a + 1) τ) x :=
        ((contDiff_phaseExpDerivFun r s (a + 1) τ).of_le le_top).contDiffAt
      change iteratedDeriv m
        (fun y : ℝ ↦
          ((h⁻¹ : ℝ) : ℂ) • (phaseExpDerivFun r s a (τ + h) y - phaseExpDerivFun r s a τ y) -
            Complex.I • phaseExpDerivFun r s (a + 1) τ y) x = _
      rw [iteratedDeriv_fun_sub ((hc1.sub hc2).const_smul _) (hc3.const_smul _),
        iteratedDeriv_fun_const_smul_field, iteratedDeriv_fun_const_smul_field,
        iteratedDeriv_fun_sub hc1 hc2]
      rfl
    have hR_m_bound (m : ℕ) (hmK : ∀ σ ∈ Icc (τ - 1) (τ + 1), ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi),
        ‖iteratedDeriv m (phaseExpDerivFun r s (a + 2) σ) x‖ ≤ K)
        (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (2 * Real.pi)) :
        ‖iteratedDeriv m R x‖ ≤ K * |h| := by
      rw [hR_iter m x]
      set F : ℝ → ℂ := fun σ : ℝ ↦ iteratedDeriv m (phaseExpDerivFun r s a σ) x
      set G : ℝ → ℂ := fun σ : ℝ ↦ Complex.I * iteratedDeriv m (phaseExpDerivFun r s (a + 1) σ) x
      have hG_lip : ∀ σ ∈ uIcc τ (τ + h), ‖G σ - G τ‖ ≤ K * |h| := by
        intro σ hσ
        have hσ_mem : σ ∈ Icc (τ - 1) (τ + 1) := by
          rw [mem_uIcc] at hσ
          rcases hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by linarith [abs_le.mp hh_abs], by linarith [abs_le.mp hh_abs]⟩
          · exact ⟨by linarith [abs_le.mp hh_abs], by linarith [abs_le.mp hh_abs]⟩
        have hconv : Convex ℝ (uIcc τ (τ + h)) := convex_uIcc τ (τ + h)
        have hG_diff : ∀ u ∈ uIcc τ (τ + h),
            HasDerivWithinAt G (-iteratedDeriv m (phaseExpDerivFun r s (a + 2) u) x)
              (uIcc τ (τ + h)) u := by
          intro u _
          have hd :=
            (hasDerivAt_iteratedDeriv_phaseExpDerivFun r s m (a + 1) u x).const_mul Complex.I
          have hI2 : Complex.I * (Complex.I * iteratedDeriv m (phaseExpDerivFun r s (a + 2) u) x) =
              -iteratedDeriv m (phaseExpDerivFun r s (a + 2) u) x := by
            calc Complex.I * (Complex.I * iteratedDeriv m (phaseExpDerivFun r s (a + 2) u) x)
                = (Complex.I * Complex.I) * iteratedDeriv m (phaseExpDerivFun r s (a + 2) u) x := by
                  ring
              _ = (-1) * iteratedDeriv m (phaseExpDerivFun r s (a + 2) u) x := by
                  rw [Complex.I_mul_I]
              _ = -iteratedDeriv m (phaseExpDerivFun r s (a + 2) u) x := by ring
          rw [hI2] at hd
          exact hd.hasDerivWithinAt
        have hG_bd : ∀ u ∈ uIcc τ (τ + h),
            ‖-iteratedDeriv m (phaseExpDerivFun r s (a + 2) u) x‖ ≤ K := by
          intro u hu
          rw [norm_neg]
          have hu_mem : u ∈ Icc (τ - 1) (τ + 1) := by
            rw [mem_uIcc] at hu
            rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨by linarith [abs_le.mp hh_abs], by linarith [abs_le.mp hh_abs]⟩
            · exact ⟨by linarith [abs_le.mp hh_abs], by linarith [abs_le.mp hh_abs]⟩
          exact hmK u hu_mem x hx
        have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hG_diff hG_bd
          (left_mem_uIcc) hσ
        rw [Real.norm_eq_abs] at hmvt
        have hdist : |σ - τ| ≤ |h| := by
          rw [mem_uIcc] at hσ
          rcases hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (by linarith)]; linarith
        exact hmvt.trans (mul_le_mul_of_nonneg_left hdist hK_nonneg)
      set Φ : ℝ → ℂ := fun σ : ℝ ↦ F σ - (σ : ℂ) * G τ
      have hΦ_diff : ∀ u ∈ uIcc τ (τ + h),
          HasDerivWithinAt Φ (G u - G τ) (uIcc τ (τ + h)) u := by
        intro u _
        have hd1 := hasDerivAt_iteratedDeriv_phaseExpDerivFun r s m a u x
        have hd2 : HasDerivAt (fun σ : ℝ ↦ (σ : ℂ) * G τ) (1 * G τ) u :=
          Complex.ofRealCLM.hasDerivAt.mul_const (G τ)
        rw [one_mul] at hd2
        exact (hd1.sub hd2).hasDerivWithinAt
      have hmvt2 := (convex_uIcc τ (τ + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
        hΦ_diff hG_lip left_mem_uIcc right_mem_uIcc
      have hΦ_sub : Φ (τ + h) - Φ τ = F (τ + h) - F τ - (h : ℂ) * G τ := by
        dsimp [Φ]; push_cast; ring
      rw [hΦ_sub, Real.norm_eq_abs, add_sub_cancel_left] at hmvt2
      have hmul_eq : ((h⁻¹ : ℝ) : ℂ) * (F (τ + h) - F τ) - G τ =
          ((h⁻¹ : ℝ) : ℂ) * (F (τ + h) - F τ - (h : ℂ) * G τ) := by
        have hh_c : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_ne
        rw [Complex.ofReal_inv]
        field_simp [hh_c]
      rw [hmul_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
      calc |h|⁻¹ * ‖F (τ + h) - F τ - (h : ℂ) * G τ‖
          ≤ |h|⁻¹ * (K * |h| * |h|) := by gcongr
        _ = K * |h| := by
            have : |h| ≠ 0 := abs_ne_zero.mpr hh_ne
            field_simp
    have hK0_bd : ∀ σ ∈ Icc (τ - 1) (τ + 1), ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi),
        ‖iteratedDeriv 0 (phaseExpDerivFun r s (a + 2) σ) x‖ ≤ K := fun σ hσ x hx ↦
      (hK0 (σ, x) (mk_mem_prod hσ hx)).trans
        ((le_max_left K0 K5).trans (le_max_right 0 _))
    have hK5_bd : ∀ σ ∈ Icc (τ - 1) (τ + 1), ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi),
        ‖iteratedDeriv 5 (phaseExpDerivFun r s (a + 2) σ) x‖ ≤ K := fun σ hσ x hx ↦
      (hK5 (σ, x) (mk_mem_prod hσ hx)).trans
        ((le_max_right K0 K5).trans (le_max_right 0 _))
    have hseq_eq (m : ℤ) :
        (h⁻¹ • (phaseFourierSeq r s a (τ + h) - phaseFourierSeq r s a τ) -
          mulComplex Complex.I (phaseFourierSeq r s (a + 1) τ)).seq m =
        torusFourierCoeff R m := by
      simp only [WeightedFourierSeq.seq_sub, WeightedFourierSeq.seq_smul, seq_mulComplex,
        seq_phaseFourierSeq, torusFourierCoeff_def, R]
      have hint_sub1 :
          (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
            phaseExpDerivFun r s a (τ + h) x * Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I))) -
          (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
            phaseExpDerivFun r s a τ x * Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I))) =
          ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
            (phaseExpDerivFun r s a (τ + h) x - phaseExpDerivFun r s a τ x) *
              Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I)) := by
        rw [← intervalIntegral.integral_sub]
        · refine intervalIntegral.integral_congr fun x _ ↦ by ring
        · exact (((contDiff_phaseExpDerivFun r s a (τ + h)).continuous.mul
            (Complex.continuous_exp.comp (by fun_prop))).intervalIntegrable (0 : ℝ) (2 * Real.pi))
        · exact (((contDiff_phaseExpDerivFun r s a τ).continuous.mul
            (Complex.continuous_exp.comp (by fun_prop))).intervalIntegrable (0 : ℝ) (2 * Real.pi))
      have hint_mul :
          ((h⁻¹ : ℝ) : ℂ) * ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
            (phaseExpDerivFun r s a (τ + h) x - phaseExpDerivFun r s a τ x) *
              Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I)) =
          ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
            (((h⁻¹ : ℝ) : ℂ) * (phaseExpDerivFun r s a (τ + h) x - phaseExpDerivFun r s a τ x)) *
              Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ by ring
      have hint_mul2 :
          Complex.I * ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
            phaseExpDerivFun r s (a + 1) τ x * Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I)) =
          ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Complex.I * phaseExpDerivFun r s (a + 1) τ x) *
              Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ by ring
      have hint_sub2 :
          (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
            (((h⁻¹ : ℝ) : ℂ) * (phaseExpDerivFun r s a (τ + h) x - phaseExpDerivFun r s a τ x)) *
              Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I))) -
          (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Complex.I * phaseExpDerivFun r s (a + 1) τ x) *
              Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I))) =
          ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
            (((h⁻¹ : ℝ) : ℂ) * (phaseExpDerivFun r s a (τ + h) x - phaseExpDerivFun r s a τ x) -
              Complex.I * phaseExpDerivFun r s (a + 1) τ x) *
              Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I)) := by
        rw [← intervalIntegral.integral_sub]
        · refine intervalIntegral.integral_congr fun x _ ↦ by ring
        · exact ((continuous_const.mul ((contDiff_phaseExpDerivFun r s a (τ + h)).continuous.sub
            (contDiff_phaseExpDerivFun r s a τ).continuous)).mul
            (Complex.continuous_exp.comp (by fun_prop))).intervalIntegrable (0 : ℝ) (2 * Real.pi)
        · exact ((continuous_const.mul (contDiff_phaseExpDerivFun r s (a + 1) τ).continuous).mul
            (Complex.continuous_exp.comp (by fun_prop))).intervalIntegrable (0 : ℝ) (2 * Real.pi)
      have hfactor_out :
          ((h⁻¹ : ℝ) : ℂ) * (((2 * Real.pi : ℂ))⁻¹ *
              (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
                phaseExpDerivFun r s a (τ + h) x * Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I))) -
            ((2 * Real.pi : ℂ))⁻¹ *
              (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
                phaseExpDerivFun r s a τ x * Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I)))) -
            Complex.I * (((2 * Real.pi : ℂ))⁻¹ *
              ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
                phaseExpDerivFun r s (a + 1) τ x *
                  Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I))) =
          ((2 * Real.pi : ℂ))⁻¹ *
            (((h⁻¹ : ℝ) : ℂ) * ((∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
                phaseExpDerivFun r s a (τ + h) x *
                  Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I))) -
              (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
                phaseExpDerivFun r s a τ x *
                  Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I)))) -
            Complex.I * ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
              phaseExpDerivFun r s (a + 1) τ x *
                Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I))) := by
        rw [← mul_sub ((2 * Real.pi : ℂ))⁻¹]
        ring
      rw [hfactor_out, hint_sub1, hint_mul, hint_mul2, hint_sub2]
    rw [WeightedFourierSeq.norm_def]
    calc ∑' m : ℤ, (1 + (|m| : ℝ) ^ 3) *
            ‖(h⁻¹ • (phaseFourierSeq r s a (τ + h) - phaseFourierSeq r s a τ) -
              mulComplex Complex.I (phaseFourierSeq r s (a + 1) τ)).seq m‖
        = ∑' m : ℤ, (1 + (|m| : ℝ) ^ 3) * ‖torusFourierCoeff R m‖ :=
          tsum_congr fun m ↦ by rw [hseq_eq m]
      _ ≤ ∑' m : ℤ, (12 * (K * |h|)) * ((1 + (m : ℝ) ^ 2)⁻¹) := by
          refine Summable.tsum_le_tsum (fun m ↦ ?_)
            (by
              have : Summable (fun m : ℤ ↦ (1 + (|m| : ℝ) ^ 3) * ‖torusFourierCoeff R m‖) := by
                refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
                  (summable_inv_one_add_sq_int.mul_left (12 * (K * |h|)))
                exact norm_torusFourierCoeff_le_of_contDiff5 R hR_per (hR_smooth.of_le le_top)
                  (hR_m_bound 0 hK0_bd) (hR_m_bound 5 hK5_bd) m
              exact this)
            (summable_inv_one_add_sq_int.mul_left (12 * (K * |h|)))
          exact norm_torusFourierCoeff_le_of_contDiff5 R hR_per (hR_smooth.of_le le_top)
            (hR_m_bound 0 hK0_bd) (hR_m_bound 5 hK5_bd) m
      _ = (12 * K * S) * |h| := by
          rw [tsum_mul_left]; dsimp [S]; ring
  have hlim0 : Tendsto (fun h : ℝ ↦ (12 * K * S) * |h|) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : ℝ ↦ (12 * K * S) * |h|) (𝓝 0) (𝓝 ((12 * K * S) * |(0 : ℝ)|)) :=
      (continuous_const.mul continuous_abs).continuousAt.tendsto
    simpa using h0.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim0

/-- Scaled Fourier sequence $V_a(\tau) = i^a u_a(\tau) \in \text{WeightedFourierSeq}$
satisfying $\frac{d}{d\tau} V_a(\tau) = V_{a+1}(\tau)$. -/
def scaledPhaseFourierSeq (r s a : ℕ) (τ : ℝ) : WeightedFourierSeq :=
  mulComplex (Complex.I ^ a) (phaseFourierSeq r s a τ)

theorem hasDerivAt_scaledPhaseFourierSeq (r s a : ℕ) (τ : ℝ) :
    HasDerivAt (scaledPhaseFourierSeq r s a) (scaledPhaseFourierSeq r s (a + 1) τ) τ := by
  have hd := (mulComplexCLM (Complex.I ^ a)).hasFDerivAt.comp_hasDerivAt τ
    (hasDerivAt_phaseFourierSeq r s a τ)
  convert hd using 1
  · rfl
  · simp only [scaledPhaseFourierSeq, mulComplexCLM_apply, mulComplex_mulComplex, pow_succ,
      mul_comm (Complex.I ^ a)]

/-- Equation (`eq:fifth-energy-derivative`) in `WeightedSineSpace`:
the fifth $\tau$-derivative of $b_{r,s}(\tau)$ equals
$\sum_{a=0}^5 \binom{5}{a} \mathcal{B}(V_a(\tau), V_{5-a}(\tau))$. -/
private def energyPairingCurve (r s a b : ℕ) (σ : ℝ) : WeightedSineSpace :=
  energyPairingCLM (scaledPhaseFourierSeq r s a σ) (scaledPhaseFourierSeq r s b σ)

private theorem energyPairingCurve_zero (r s : ℕ) :
    energyPairingCurve r s 0 0 = cubicAutocorrFamily r s := by
  funext σ
  ext n
  simp only [energyPairingCurve, energyPairingCLM_apply, coeff_energyPairing,
    scaledPhaseFourierSeq, pow_zero, seq_mulComplex, one_mul, seq_phaseFourierSeq,
    cubicAutocorrFamily, coeff_autocorrSineElem]
  split_ifs with hn
  · rfl
  · have hfc (m : ℤ) :
        fourierCoeff (circleExpCMap (fun x ↦ σ * cubicAtomPhase r s x)
          (periodic_smul_cubicAtomPhase r s σ)
          (contDiff_smul_cubicAtomPhase r s σ).continuous) m =
        torusFourierCoeff (phaseExpDerivFun r s 0 σ) m := by
      rw [torusFourierCoeff_circleExp]
      refine congrArg (fun g ↦ torusFourierCoeff g m) ?_
      ext x; simp [phaseExpDerivFun]
    rw [hfc (n : ℤ), hfc (-(n : ℤ)), Complex.mul_conj, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_sub, Complex.ofReal_re]

private theorem hasDerivAt_energyPairingCurve (r s a b : ℕ) (σ : ℝ) :
    HasDerivAt (energyPairingCurve r s a b)
      (energyPairingCurve r s (a + 1) b σ + energyPairingCurve r s a (b + 1) σ) σ := by
  have hpair :
      HasDerivAt
        (fun t : ℝ ↦ (scaledPhaseFourierSeq r s a t, scaledPhaseFourierSeq r s b t))
        (scaledPhaseFourierSeq r s (a + 1) σ, scaledPhaseFourierSeq r s (b + 1) σ) σ :=
    (hasDerivAt_scaledPhaseFourierSeq r s a σ).prodMk
      (hasDerivAt_scaledPhaseFourierSeq r s b σ)
  have hd := (energyPairingCLM.isBoundedBilinearMap.hasFDerivAt
    (scaledPhaseFourierSeq r s a σ, scaledPhaseFourierSeq r s b σ)).comp_hasDerivAt σ hpair
  change HasDerivAt (energyPairingCurve r s a b)
    (energyPairingCurve r s a (b + 1) σ + energyPairingCurve r s (a + 1) b σ) σ at hd
  rw [add_comm] at hd
  exact hd

/-- Equation (`eq:fifth-energy-derivative`) in `WeightedSineSpace`:
the fifth $\tau$-derivative of $b_{r,s}(\tau)$ equals
$\sum_{a=0}^5 \binom{5}{a} \mathcal{B}(V_a(\tau), V_{5-a}(\tau))$. -/
theorem iteratedDeriv5_cubicAutocorrFamily (r s : ℕ) (τ : ℝ) :
    iteratedDeriv 5 (cubicAutocorrFamily r s) τ =
      ∑ a ∈ Finset.range 6,
        ((Nat.choose 5 a : ℝ) •
          energyPairing (scaledPhaseFourierSeq r s a τ)
            (scaledPhaseFourierSeq r s (5 - a) τ)) := by
  let P : ℕ → ℕ → ℝ → WeightedSineSpace := energyPairingCurve r s
  have hP_deriv (a b : ℕ) (σ : ℝ) :
      HasDerivAt (P a b) (P (a + 1) b σ + P a (b + 1) σ) σ :=
    hasDerivAt_energyPairingCurve r s a b σ
  have hd1 (σ : ℝ) : HasDerivAt (P 0 0) (P 1 0 σ + P 0 1 σ) σ := hP_deriv 0 0 σ
  have hd2 (σ : ℝ) : HasDerivAt (fun t ↦ P 1 0 t + P 0 1 t)
      (P 2 0 σ + (2 : ℝ) • P 1 1 σ + P 0 2 σ) σ := by
    have h := (hP_deriv 1 0 σ).add (hP_deriv 0 1 σ)
    convert h using 1
    module
  have hd3 (σ : ℝ) : HasDerivAt (fun t ↦ P 2 0 t + (2 : ℝ) • P 1 1 t + P 0 2 t)
      (P 3 0 σ + (3 : ℝ) • P 2 1 σ + (3 : ℝ) • P 1 2 σ + P 0 3 σ) σ := by
    have h := ((hP_deriv 2 0 σ).add ((hP_deriv 1 1 σ).const_smul (2 : ℝ))).add (hP_deriv 0 2 σ)
    convert h using 1
    module
  have hd4 (σ : ℝ) :
      HasDerivAt (fun t ↦ P 3 0 t + (3 : ℝ) • P 2 1 t + (3 : ℝ) • P 1 2 t + P 0 3 t)
        (P 4 0 σ + (4 : ℝ) • P 3 1 σ + (6 : ℝ) • P 2 2 σ + (4 : ℝ) • P 1 3 σ + P 0 4 σ) σ := by
    have h := (((hP_deriv 3 0 σ).add ((hP_deriv 2 1 σ).const_smul (3 : ℝ))).add
      ((hP_deriv 1 2 σ).const_smul (3 : ℝ))).add (hP_deriv 0 3 σ)
    convert h using 1
    module
  have hd5 (σ : ℝ) :
      HasDerivAt
        (fun t ↦ P 4 0 t + (4 : ℝ) • P 3 1 t + (6 : ℝ) • P 2 2 t + (4 : ℝ) • P 1 3 t + P 0 4 t)
        (P 5 0 σ + (5 : ℝ) • P 4 1 σ + (10 : ℝ) • P 3 2 σ + (10 : ℝ) • P 2 3 σ +
          (5 : ℝ) • P 1 4 σ + P 0 5 σ) σ := by
    have h := ((((hP_deriv 4 0 σ).add ((hP_deriv 3 1 σ).const_smul (4 : ℝ))).add
      ((hP_deriv 2 2 σ).const_smul (6 : ℝ))).add ((hP_deriv 1 3 σ).const_smul (4 : ℝ))).add
      (hP_deriv 0 4 σ)
    convert h using 1
    module
  have h1 : iteratedDeriv 1 (P 0 0) = fun t ↦ P 1 0 t + P 0 1 t := by
    funext t; rw [iteratedDeriv_one]; exact (hd1 t).deriv
  have h2 : iteratedDeriv 2 (P 0 0) = fun t ↦ P 2 0 t + (2 : ℝ) • P 1 1 t + P 0 2 t := by
    funext t; rw [iteratedDeriv_succ, h1]; exact (hd2 t).deriv
  have h3 : iteratedDeriv 3 (P 0 0) =
      fun t ↦ P 3 0 t + (3 : ℝ) • P 2 1 t + (3 : ℝ) • P 1 2 t + P 0 3 t := by
    funext t; rw [iteratedDeriv_succ, h2]; exact (hd3 t).deriv
  have h4 : iteratedDeriv 4 (P 0 0) =
      fun t ↦ P 4 0 t + (4 : ℝ) • P 3 1 t + (6 : ℝ) • P 2 2 t + (4 : ℝ) • P 1 3 t + P 0 4 t := by
    funext t; rw [iteratedDeriv_succ, h3]; exact (hd4 t).deriv
  have h5 : iteratedDeriv 5 (P 0 0) τ =
      P 5 0 τ + (5 : ℝ) • P 4 1 τ + (10 : ℝ) • P 3 2 τ + (10 : ℝ) • P 2 3 τ +
        (5 : ℝ) • P 1 4 τ + P 0 5 τ := by
    rw [iteratedDeriv_succ, h4]; exact (hd5 τ).deriv
  rw [← energyPairingCurve_zero r s, h5]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    show Nat.choose 5 2 = 10 by decide, show Nat.choose 5 3 = 10 by decide,
    show Nat.choose 5 4 = 5 by decide, Nat.cast_one, Nat.cast_ofNat, one_smul]
  change P 5 0 τ + (5 : ℝ) • P 4 1 τ + (10 : ℝ) • P 3 2 τ + (10 : ℝ) • P 2 3 τ +
    (5 : ℝ) • P 1 4 τ + P 0 5 τ =
    P 0 5 τ + (5 : ℝ) • P 1 4 τ + (10 : ℝ) • P 2 3 τ + (10 : ℝ) • P 3 2 τ +
      (5 : ℝ) • P 4 1 τ + P 5 0 τ
  abel

/-- Smoothness (`ContDiff ℝ 5`) of `cubicAutocorrFamily r s` with values in `WeightedSineSpace`.
Follows by iterating `hasDerivAt_phaseFourierSeq` and `energyPairingCLM`. -/
theorem contDiff5_cubicAutocorrFamily (r s : ℕ) :
    ContDiff ℝ 5 (cubicAutocorrFamily r s) := by
  have hP_diff (a b : ℕ) : Differentiable ℝ (energyPairingCurve r s a b) := fun σ ↦
    (hasDerivAt_energyPairingCurve r s a b σ).differentiableAt
  have hP_ck (k : ℕ) : ∀ a b : ℕ, ContDiff ℝ k (energyPairingCurve r s a b) := by
    induction k with
    | zero => intro a b; rw [Nat.cast_zero, contDiff_zero]; exact (hP_diff a b).continuous
    | succ k ih =>
      intro a b
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨hP_diff a b, by simp, ?_⟩
      have hd : deriv (energyPairingCurve r s a b) =
          fun σ ↦ energyPairingCurve r s (a + 1) b σ + energyPairingCurve r s a (b + 1) σ := by
        funext σ; exact (hasDerivAt_energyPairingCurve r s a b σ).deriv
      rw [hd]
      exact (ih (a + 1) b).add (ih a (b + 1))
  rw [← energyPairingCurve_zero r s]
  exact hP_ck 5 0 0

/-- Lemma 2.4 (`lem:fifth-order`):
there exists a universal constant $C$ such that for every balanced pair $(r, s)$ and every
$|\tau| \le 1$, with $N = r + s$,
$\left\|\frac{\partial^5}{\partial \tau^5} b_{r,s}(\tau)\right\|_Y \le C N^{-2}$. -/
theorem fifth_order_autocorrelation_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {r s : ℕ}, IsBalancedPair r s → ∀ {τ : ℝ}, |τ| ≤ 1 →
      ‖iteratedDeriv 5 (cubicAutocorrFamily r s) τ‖ ≤ C * (((r + s : ℕ) : ℝ) ^ 2)⁻¹ := by
  refine ⟨32 * ((9 : ℝ) ^ 5 * 3131) * ((9 : ℝ) ^ 5), by positivity, ?_⟩
  intro r s hbal τ hτ
  set N : ℝ := ((r + s : ℕ) : ℝ)
  have hN_pos : 0 < N := by
    rcases hbal with ⟨hr1, _, _⟩
    dsimp [N]; positivity
  have hN_ne : N ≠ 0 := hN_pos.ne'
  rw [iteratedDeriv5_cubicAutocorrFamily]
  have hterm_le (a : ℕ) (ha : a ≤ 5) :
      ‖energyPairing (scaledPhaseFourierSeq r s a τ)
        (scaledPhaseFourierSeq r s (5 - a) τ)‖ ≤
      ((9 : ℝ) ^ 5 * 3131) * ((9 : ℝ) ^ 5) * (N ^ 2)⁻¹ := by
    have hba : 5 - a ≤ 5 := Nat.sub_le 5 a
    have hM3 : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi),
        ‖iteratedDeriv 3 (fun y ↦ Complex.I ^ a * phaseExpDerivFun r s a τ y) x‖ ≤
          ((9 : ℝ) ^ 5 * 3131) * N ^ (3 - (a : ℤ)) := by
      intro x _
      simp only [← smul_eq_mul]
      rw [iteratedDeriv_fun_const_smul_field, norm_smul, norm_pow, Complex.norm_I, one_pow,
        one_mul]
      exact (norm_phaseExpDerivFun_bounds hbal ha hτ x).2
    have hM0 : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi),
        ‖Complex.I ^ (5 - a) * phaseExpDerivFun r s (5 - a) τ x‖ ≤
          (9 : ℝ) ^ 5 * N ^ (-((5 - a : ℕ) : ℤ)) := by
      intro x _
      rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
      exact (norm_phaseExpDerivFun_bounds hbal hba hτ x).1
    have hpair := norm_energyPairing_fourierSeq_le
      (fun y ↦ Complex.I ^ a * phaseExpDerivFun r s a τ y)
      (fun y ↦ Complex.I ^ (5 - a) * phaseExpDerivFun r s (5 - a) τ y)
      (fun y ↦ by simp [periodic_phaseExpDerivFun r s a τ y])
      ((contDiff_phaseExpDerivFun r s a τ).const_smul (Complex.I ^ a))
      (fun y ↦ by simp [periodic_phaseExpDerivFun r s (5 - a) τ y])
      ((contDiff_phaseExpDerivFun r s (5 - a) τ).const_smul (Complex.I ^ (5 - a)))
      (scaledPhaseFourierSeq r s a τ) (scaledPhaseFourierSeq r s (5 - a) τ)
      (fun m ↦ by
        simp only [scaledPhaseFourierSeq, seq_mulComplex, seq_phaseFourierSeq]
        change Complex.I ^ a *
            (((2 * Real.pi : ℂ))⁻¹ * ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
              phaseExpDerivFun r s a τ x * Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I))) =
          ((2 * Real.pi : ℂ))⁻¹ * ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Complex.I ^ a * phaseExpDerivFun r s a τ x) *
              Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I))
        rw [mul_left_comm (Complex.I ^ a), ← intervalIntegral.integral_const_mul]
        congr 1
        refine intervalIntegral.integral_congr fun x _ ↦ by ring)
      (fun m ↦ by
        simp only [scaledPhaseFourierSeq, seq_mulComplex, seq_phaseFourierSeq]
        change Complex.I ^ (5 - a) *
            (((2 * Real.pi : ℂ))⁻¹ * ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
              phaseExpDerivFun r s (5 - a) τ x * Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I))) =
          ((2 * Real.pi : ℂ))⁻¹ * ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Complex.I ^ (5 - a) * phaseExpDerivFun r s (5 - a) τ x) *
              Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I))
        rw [mul_left_comm (Complex.I ^ (5 - a)), ← intervalIntegral.integral_const_mul]
        congr 1
        refine intervalIntegral.integral_congr fun x _ ↦ by ring)
      hM3 hM0
    have hN_comb :
        N ^ (3 - (a : ℤ)) * N ^ (-((5 - a : ℕ) : ℤ)) = (N ^ 2)⁻¹ := by
      rw [← zpow_add₀ hN_ne, ← zpow_natCast N 2, ← zpow_neg]
      congr 1
      omega
    calc ‖energyPairing (scaledPhaseFourierSeq r s a τ)
            (scaledPhaseFourierSeq r s (5 - a) τ)‖
        ≤ (((9 : ℝ) ^ 5 * 3131) * N ^ (3 - (a : ℤ))) *
            ((9 : ℝ) ^ 5 * N ^ (-((5 - a : ℕ) : ℤ))) := hpair
      _ = ((9 : ℝ) ^ 5 * 3131) * ((9 : ℝ) ^ 5) *
            (N ^ (3 - (a : ℤ)) * N ^ (-((5 - a : ℕ) : ℤ))) := by ring
      _ = ((9 : ℝ) ^ 5 * 3131) * ((9 : ℝ) ^ 5) * (N ^ 2)⁻¹ := by rw [hN_comb]
  calc ‖∑ a ∈ Finset.range 6,
          ((Nat.choose 5 a : ℝ) •
            energyPairing (scaledPhaseFourierSeq r s a τ)
              (scaledPhaseFourierSeq r s (5 - a) τ))‖
      ≤ ∑ a ∈ Finset.range 6,
          ‖(Nat.choose 5 a : ℝ) •
            energyPairing (scaledPhaseFourierSeq r s a τ)
              (scaledPhaseFourierSeq r s (5 - a) τ)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ Finset.range 6,
          (Nat.choose 5 a : ℝ) *
            (((9 : ℝ) ^ 5 * 3131) * ((9 : ℝ) ^ 5) * (N ^ 2)⁻¹) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        have ha5 : a ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        exact mul_le_mul_of_nonneg_left (hterm_le a ha5) (Nat.cast_nonneg _)
    _ = (∑ a ∈ Finset.range 6, (Nat.choose 5 a : ℝ)) *
          (((9 : ℝ) ^ 5 * 3131) * ((9 : ℝ) ^ 5) * (N ^ 2)⁻¹) := by
        rw [Finset.sum_mul]
    _ = 32 * ((9 : ℝ) ^ 5 * 3131) * ((9 : ℝ) ^ 5) * (N ^ 2)⁻¹ := by
        have hbin : ∑ a ∈ Finset.range 6, (Nat.choose 5 a : ℝ) = 32 := by
          norm_num [Finset.sum_range_succ, Nat.choose]
        rw [hbin]
        ring

end Papers.arxiv_2607_25862
