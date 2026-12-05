module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Jury Radkovski, Suriyah
   Rajalingam Kannagi, "Tropical QFT and the sine-Gordon model", arXiv:2610.12653 (v1),
   https://arxiv.org/abs/2610.12653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12653.LargeOrderPerturbative
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tropical Instanton Analysis and Large-Order Asymptotics

Formalization of Section 3.13 ("Tropical instantons and tropical QFT at large order") of Borinsky,
Radkovski, and Rajalingam Kannagi, "Tropical QFT and the sine-Gordon model" (`arXiv:2610.12653v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

We prove:
1. Two-branch even symmetry and rigorous large-order `∂_t` and `∂_x²` derivative ratios for the
   factorial-over-power Ansatz (`\eqref{eq:FL}`, `\eqref{eq:Gamma2n}`).
2. Both derivations of the instanton Hamilton--Jacobi equation (`\eqref{eq:HamJac}`): from the
   leading large-order balance of the loop recursion and from the first-instanton trans-series
   Ansatz (`\eqref{eq:transseries}`), together with mirror symmetry `x ↦ -x`.
3. The classical Lagrangian, Hamiltonian, Euler--Lagrange equation (`\eqref{eq:ELeq}`), exact
   momentum identity `d(M ẋ)/dt = -M_t ẋ`, and Hamilton--Jacobi characteristic action identity
   (`\eqref{eq:ClasAction}`).
4. Characterization of the singular surface `Σ = {M = 0}` on `(0, 2π)` (including its global
   minimum at `(π, -log 2)`), pole-order convolution balance (`\eqref{eq:FMScaling}`), forced cubic
   vanishing `p = 3` (`\eqref{eq:SMScaling}`), and exact launch velocity `-2 tan(x_0 / 2)`.
5. The regularized `r`-system (`\eqref{eq:ELsystem}`), its equivalence with `\eqref{eq:ELeq}` and
   `r = 2 √(-e^t M ẋ)`, and the exact action differential and FTC integral identity.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2610_12653

/-! ### Section 1: Two-Branch Even Symmetry and Large-Order Derivative Ratios -/

/-- Single factorial-over-power instanton branch term `Γ(L + β) χ(x, t) / S(x, t)^L`
(`\eqref{eq:FL}`). -/
noncomputable def instantonBranchTerm (β : ℝ) (χ S : ℝ → ℝ → ℝ) (L : ℕ) (x t : ℝ) : ℝ :=
  Real.Gamma ((L : ℝ) + β) * χ x t / S x t ^ L

/-- Unfolding equality for `instantonBranchTerm`. -/
theorem instantonBranchTerm_def (β : ℝ) (χ S : ℝ → ℝ → ℝ) :
    instantonBranchTerm β χ S =
      fun (L : ℕ) x t ↦ Real.Gamma ((L : ℝ) + β) * χ x t / S x t ^ L := by
  funext L x t; rw [instantonBranchTerm]

/-- Pointwise evaluation formula for `instantonBranchTerm`. -/
@[simp, grind =] theorem instantonBranchTerm_apply (β : ℝ) (χ S : ℝ → ℝ → ℝ) (L : ℕ) (x t : ℝ) :
    instantonBranchTerm β χ S L x t = Real.Gamma ((L : ℝ) + β) * χ x t / S x t ^ L := by
  rw [instantonBranchTerm]

/-- Even two-branch sum `Γ(L + β) (χ_+(x, t)/S_+(x, t)^L + χ_+(-x, t)/S_+(-x, t)^L)`
(`\eqref{eq:FL}`). -/
noncomputable def instantonTwoBranch (β : ℝ) (χ_p S_p : ℝ → ℝ → ℝ) (L : ℕ) (x t : ℝ) : ℝ :=
  instantonBranchTerm β χ_p S_p L x t +
    instantonBranchTerm β (fun y s ↦ χ_p (-y) s) (fun y s ↦ S_p (-y) s) L x t

/-- Unfolding equality for `instantonTwoBranch`. -/
theorem instantonTwoBranch_def (β : ℝ) (χ_p S_p : ℝ → ℝ → ℝ) :
    instantonTwoBranch β χ_p S_p = fun L x t ↦
      instantonBranchTerm β χ_p S_p L x t +
        instantonBranchTerm β (fun y s ↦ χ_p (-y) s) (fun y s ↦ S_p (-y) s) L x t := by
  funext L x t; rw [instantonTwoBranch]

/-- Pointwise evaluation formula for `instantonTwoBranch`. -/
@[simp, grind =] theorem instantonTwoBranch_apply (β : ℝ) (χ_p S_p : ℝ → ℝ → ℝ) (L : ℕ)
    (x t : ℝ) :
    instantonTwoBranch β χ_p S_p L x t =
      instantonBranchTerm β χ_p S_p L x t +
        instantonBranchTerm β (fun y s ↦ χ_p (-y) s) (fun y s ↦ S_p (-y) s) L x t := by
  rw [instantonTwoBranch]

/-- Mirror-pair two-branch sum is even in `x`. -/
theorem instantonTwoBranch_even (β : ℝ) (χ_p S_p : ℝ → ℝ → ℝ) (L : ℕ) (x t : ℝ) :
    instantonTwoBranch β χ_p S_p L (-x) t = instantonTwoBranch β χ_p S_p L x t := by
  simp [instantonTwoBranch_apply, instantonBranchTerm_apply, add_comm]

-- Reflected branch action agrees with `S_+` at the origin `(0, 0)` (`\eqref{eq:Gamma2n}`).
private lemma instantonBranch_neg_origin (S_p : ℝ → ℝ → ℝ) :
    (fun y s ↦ S_p (-y) s) 0 0 = S_p 0 0 := by simp

/-- At `x = 0`, both mirror branches coincide, so the two-branch sum doubles the `+` branch
(`\eqref{eq:Gamma2n}`). -/
theorem instantonTwoBranch_origin (β : ℝ) (χ_p S_p : ℝ → ℝ → ℝ) (L : ℕ) (t : ℝ) :
    instantonTwoBranch β χ_p S_p L 0 t = 2 * instantonBranchTerm β χ_p S_p L 0 t := by
  simp [instantonTwoBranch_apply, instantonBranchTerm_apply, two_mul]

/-- Exact `t`-derivative of `instantonBranchTerm β χ S L x` at `t`. -/
theorem hasDerivAt_instantonBranchTerm_t {β : ℝ} {χ S : ℝ → ℝ → ℝ} {χ_t S_t x t : ℝ}
    (hχ : HasDerivAt (χ x) χ_t t) (hS : HasDerivAt (S x) S_t t) (hSne : S x t ≠ 0) (L : ℕ) :
    HasDerivAt (fun s ↦ instantonBranchTerm β χ S L x s)
      (Real.Gamma ((L : ℝ) + β) * (χ_t * S x t - (L : ℝ) * χ x t * S_t) / S x t ^ (L + 1)) t := by
  rw [show (fun s ↦ instantonBranchTerm β χ S L x s) =
    fun s ↦ (Real.Gamma ((L : ℝ) + β) * χ x s) / S x s ^ L from
    funext fun s ↦ instantonBranchTerm_apply β χ S L x s]
  have hpow : HasDerivAt (fun s ↦ S x s ^ L) ((L : ℝ) * S x t ^ (L - 1) * S_t) t :=
    ((hasDerivAt_pow L (S x t)).comp t hS).congr_deriv (by ring)
  have hnum : HasDerivAt (fun s ↦ Real.Gamma ((L : ℝ) + β) * χ x s)
      (Real.Gamma ((L : ℝ) + β) * χ_t) t := hχ.const_mul _
  refine (hnum.div hpow (pow_ne_zero L hSne)).congr_deriv ?_
  cases L with
  | zero => simp; field_simp [hSne]
  | succ k =>
    have hne : S x t ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hSne
    have hne2 : S x t ^ (k + 2) ≠ 0 := pow_ne_zero (k + 2) hSne
    simp only [Nat.add_sub_cancel]
    field_simp [hne, hne2]
    ring

private lemma tendsto_natCast_div_add (β : ℝ) :
    Tendsto (fun L : ℕ ↦ (L : ℝ) / ((L : ℝ) + β)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun L : ℕ ↦ β / ((L : ℝ) + β)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hev : (fun L : ℕ ↦ (L : ℝ) / ((L : ℝ) + β)) =ᶠ[atTop]
      fun L : ℕ ↦ 1 - β / ((L : ℝ) + β) := by
    filter_upwards [eventually_gt_atTop (Nat.ceil |β|)] with L hL
    have hpos : 0 < (L : ℝ) + β := by
      have h1 : |β| < (L : ℝ) := (Nat.le_ceil |β|).trans_lt (Nat.cast_lt.mpr hL)
      linarith [neg_abs_le β]
    field_simp [hpos.ne']
    ring
  simpa using (tendsto_const_nhds.sub h0).congr' hev.symm

/-- Large-order `t`-derivative asymptotic ratio:
`∂_t A_L(x, t) / (Γ(L + β + 1) / S(x, t)^{L + 1}) → -(∂_t S(x, t)) χ(x, t)` as `L → ∞`. -/
theorem tendsto_instantonBranchTerm_t_ratio {β : ℝ} {χ S : ℝ → ℝ → ℝ} {χ_t S_t x t : ℝ}
    (hχ : HasDerivAt (χ x) χ_t t) (hS : HasDerivAt (S x) S_t t) (hSne : S x t ≠ 0) :
    Tendsto
      (fun L : ℕ ↦ deriv (fun s ↦ instantonBranchTerm β χ S L x s) t /
        (Real.Gamma ((L : ℝ) + β + 1) / S x t ^ (L + 1)))
      atTop (𝓝 (-S_t * χ x t)) := by
  have hev : (fun L : ℕ ↦ deriv (fun s ↦ instantonBranchTerm β χ S L x s) t /
        (Real.Gamma ((L : ℝ) + β + 1) / S x t ^ (L + 1))) =ᶠ[atTop]
      fun L : ℕ ↦ (χ_t * S x t) / ((L : ℝ) + β) -
        ((L : ℝ) / ((L : ℝ) + β)) * (S_t * χ x t) := by
    filter_upwards [eventually_gt_atTop (Nat.ceil |β|)] with L hL
    have hpos : 0 < (L : ℝ) + β := by
      have h1 : |β| < (L : ℝ) := (Nat.le_ceil |β|).trans_lt (Nat.cast_lt.mpr hL)
      linarith [neg_abs_le β]
    have hGpos : 0 < Real.Gamma ((L : ℝ) + β) := Real.Gamma_pos_of_pos hpos
    have hGrec : Real.Gamma ((L : ℝ) + β + 1) = ((L : ℝ) + β) * Real.Gamma ((L : ℝ) + β) :=
      Real.Gamma_add_one hpos.ne'
    have hSneL : S x t ^ (L + 1) ≠ 0 := pow_ne_zero (L + 1) hSne
    rw [(hasDerivAt_instantonBranchTerm_t hχ hS hSne L).deriv, hGrec]
    field_simp [hpos.ne', hGpos.ne', hSneL]
  have h1 : Tendsto (fun L : ℕ ↦ (χ_t * S x t) / ((L : ℝ) + β)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun L : ℕ ↦ ((L : ℝ) / ((L : ℝ) + β)) * (S_t * χ x t)) atTop
      (𝓝 (1 * (S_t * χ x t))) :=
    (tendsto_natCast_div_add β).mul_const _
  refine ((h1.sub h2).congr' hev.symm).trans_eq ?_
  congr 1; ring

/-- Exact second `x`-derivative of `instantonBranchTerm β χ S k (·) t` at `x`. -/
theorem hasDerivAt_instantonBranchTerm_dxx {β : ℝ} {χ S : ℝ → ℝ → ℝ}
    {χ_x S_x : ℝ → ℝ} {χ_xx S_xx x t : ℝ}
    (hχ : ∀ᶠ y in 𝓝 x, HasDerivAt (fun z ↦ χ z t) (χ_x y) y)
    (hS : ∀ᶠ y in 𝓝 x, HasDerivAt (fun z ↦ S z t) (S_x y) y)
    (hχ' : HasDerivAt χ_x χ_xx x) (hS' : HasDerivAt S_x S_xx x) (hSne : S x t ≠ 0) (k : ℕ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ instantonBranchTerm β χ S k z t) y)
      (Real.Gamma ((k : ℝ) + β) *
        (χ_xx * S x t ^ 2 - (k : ℝ) * (2 * χ_x x * S_x x + χ x t * S_xx) * S x t +
          (k : ℝ) * ((k : ℝ) + 1) * χ x t * S_x x ^ 2) / S x t ^ (k + 2)) x := by
  have hScont : ContinuousAt (fun y ↦ S y t) x := hS.self_of_nhds.continuousAt
  have hSne_ev : ∀ᶠ y in 𝓝 x, S y t ≠ 0 := hScont.eventually_ne hSne
  have heq : (fun y ↦ deriv (fun z ↦ instantonBranchTerm β χ S k z t) y) =ᶠ[𝓝 x]
      fun y ↦ Real.Gamma ((k : ℝ) + β) *
        (χ_x y / S y t ^ k - (k : ℝ) * χ y t * S_x y / S y t ^ (k + 1)) := by
    filter_upwards [hχ, hS, hSne_ev] with y hχy hSy hSney
    have hd : HasDerivAt (fun z ↦ instantonBranchTerm β χ S k z t)
        (Real.Gamma ((k : ℝ) + β) * (χ_x y * S y t - (k : ℝ) * χ y t * S_x y) /
          S y t ^ (k + 1)) y := by
      have hpow : HasDerivAt (fun z ↦ S z t ^ k) ((k : ℝ) * S y t ^ (k - 1) * S_x y) y :=
        ((hasDerivAt_pow k (S y t)).comp y hSy).congr_deriv (by ring)
      have hnum : HasDerivAt (fun z ↦ Real.Gamma ((k : ℝ) + β) * χ z t)
          (Real.Gamma ((k : ℝ) + β) * χ_x y) y := hχy.const_mul _
      rw [show (fun z ↦ instantonBranchTerm β χ S k z t) =
        fun z ↦ (Real.Gamma ((k : ℝ) + β) * χ z t) / S z t ^ k from
        funext fun z ↦ instantonBranchTerm_apply β χ S k z t]
      refine (hnum.div hpow (pow_ne_zero k hSney)).congr_deriv ?_
      cases k with
      | zero => simp; field_simp [hSney]
      | succ m =>
        have hne1 : S y t ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hSney
        have hne2 : S y t ^ (m + 2) ≠ 0 := pow_ne_zero (m + 2) hSney
        simp only [Nat.add_sub_cancel]; field_simp [hne1, hne2]; ring
    rw [hd.deriv]
    have hnek : S y t ^ k ≠ 0 := pow_ne_zero k hSney
    have hnek1 : S y t ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hSney
    field_simp [hnek, hnek1]
    rw [pow_succ]; ring
  have hχx := hχ.self_of_nhds
  have hSx := hS.self_of_nhds
  have hp1 : HasDerivAt (fun y ↦ S y t ^ k) ((k : ℝ) * S x t ^ (k - 1) * S_x x) x :=
    ((hasDerivAt_pow k (S x t)).comp x hSx).congr_deriv (by ring)
  have hp2 : HasDerivAt (fun y ↦ S y t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * S x t ^ k * S_x x) x := by
    have h0 := (hasDerivAt_pow (k + 1) (S x t)).comp x hSx
    exact h0.congr_deriv (by simp only [Nat.add_sub_cancel])
  have ht1 := hχ'.div hp1 (pow_ne_zero k hSne)
  have ht2 := ((hχx.const_mul (k : ℝ)).mul hS').div hp2 (pow_ne_zero (k + 1) hSne)
  have hfull := (ht1.sub ht2).const_mul (Real.Gamma ((k : ℝ) + β))
  refine (hfull.congr_of_eventuallyEq heq).congr_deriv ?_
  cases k with
  | zero => simp; field_simp [pow_ne_zero 2 hSne]
  | succ m =>
    have hne0 : S x t ≠ 0 := hSne
    have hne1 : S x t ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hSne
    have hne2 : S x t ^ (m + 2) ≠ 0 := pow_ne_zero (m + 2) hSne
    have hne3 : S x t ^ (m + 3) ≠ 0 := pow_ne_zero (m + 3) hSne
    simp only [Pi.mul_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [hne0, hne1, hne2, hne3]
    ring

/-- Large-order second `x`-derivative asymptotic ratio:
`∂_x² A_{L-1}(x, t) / (Γ(L + β + 1) / S(x, t)^{L + 1}) → (∂_x S(x, t))² χ(x, t)` as `L → ∞`. -/
theorem tendsto_instantonBranchTerm_dxx_ratio {β : ℝ} {χ S : ℝ → ℝ → ℝ}
    {χ_x S_x : ℝ → ℝ} {χ_xx S_xx x t : ℝ}
    (hχ : ∀ᶠ y in 𝓝 x, HasDerivAt (fun z ↦ χ z t) (χ_x y) y)
    (hS : ∀ᶠ y in 𝓝 x, HasDerivAt (fun z ↦ S z t) (S_x y) y)
    (hχ' : HasDerivAt χ_x χ_xx x) (hS' : HasDerivAt S_x S_xx x) (hSne : S x t ≠ 0) :
    Tendsto
      (fun L : ℕ ↦
        deriv (fun y ↦ deriv (fun z ↦ instantonBranchTerm β χ S (L - 1) z t) y) x /
          (Real.Gamma ((L : ℝ) + β + 1) / S x t ^ (L + 1)))
      atTop (𝓝 (S_x x ^ 2 * χ x t)) := by
  have hev : (fun L : ℕ ↦
        deriv (fun y ↦ deriv (fun z ↦ instantonBranchTerm β χ S (L - 1) z t) y) x /
          (Real.Gamma ((L : ℝ) + β + 1) / S x t ^ (L + 1))) =ᶠ[atTop]
      fun L : ℕ ↦
        (χ_xx * S x t ^ 2) / (((L : ℝ) + β) * ((L : ℝ) + (β - 1))) -
          (((L : ℝ) - 1) / ((L : ℝ) + (β - 1))) *
            ((2 * χ_x x * S_x x + χ x t * S_xx) * S x t / ((L : ℝ) + β)) +
          (((L : ℝ) - 1) / ((L : ℝ) + (β - 1))) *
            ((L : ℝ) / ((L : ℝ) + β)) * (S_x x ^ 2 * χ x t) := by
    filter_upwards [eventually_gt_atTop (Nat.ceil |β| + 2)] with L hL
    have hL1 : 1 ≤ L := by omega
    have h1 : |β| + 2 < (L : ℝ) := by
      have hceil : |β| ≤ (Nat.ceil |β| : ℝ) := Nat.le_ceil |β|
      have hL' : ((Nat.ceil |β| + 2 : ℕ) : ℝ) < (L : ℝ) := Nat.cast_lt.mpr hL
      push_cast at hL'; linarith
    have hpos1 : 0 < (L : ℝ) - 1 + β := by linarith [neg_abs_le β]
    have hpos2 : 0 < (L : ℝ) + β := by linarith
    have hG1 : 0 < Real.Gamma ((L : ℝ) - 1 + β) := Real.Gamma_pos_of_pos hpos1
    have hGrec1 : Real.Gamma ((L : ℝ) + β) =
        ((L : ℝ) - 1 + β) * Real.Gamma ((L : ℝ) - 1 + β) := by
      have heq : (L : ℝ) + β = ((L : ℝ) - 1 + β) + 1 := by ring
      rw [heq, Real.Gamma_add_one hpos1.ne']
    have hGrec2 : Real.Gamma ((L : ℝ) + β + 1) = ((L : ℝ) + β) * Real.Gamma ((L : ℝ) + β) :=
      Real.Gamma_add_one hpos2.ne'
    have hpow_eq : L - 1 + 2 = L + 1 := by omega
    have hSneL : S x t ^ (L + 1) ≠ 0 := pow_ne_zero (L + 1) hSne
    rw [(hasDerivAt_instantonBranchTerm_dxx hχ hS hχ' hS' hSne (L - 1)).deriv, hpow_eq, hGrec2,
      hGrec1, Nat.cast_sub hL1, Nat.cast_one]
    have hden1 : (L : ℝ) + (β - 1) ≠ 0 := by linarith
    field_simp [hpos2.ne', hpos1.ne', hden1, hG1.ne', hSneL]
    ring
  have hrat1 : Tendsto (fun L : ℕ ↦ ((L : ℝ) - 1) / ((L : ℝ) + (β - 1))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun L : ℕ ↦ β / ((L : ℝ) + (β - 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hev1 : (fun L : ℕ ↦ ((L : ℝ) - 1) / ((L : ℝ) + (β - 1))) =ᶠ[atTop]
        fun L : ℕ ↦ 1 - β / ((L : ℝ) + (β - 1)) := by
      filter_upwards [eventually_gt_atTop (Nat.ceil |β| + 2)] with L hL
      have h1 : |β| + 2 < (L : ℝ) := by
        have hceil : |β| ≤ (Nat.ceil |β| : ℝ) := Nat.le_ceil |β|
        have hL' : ((Nat.ceil |β| + 2 : ℕ) : ℝ) < (L : ℝ) := Nat.cast_lt.mpr hL
        push_cast at hL'; linarith
      have hpos : 0 < (L : ℝ) + (β - 1) := by linarith [neg_abs_le β]
      field_simp [hpos.ne']; ring
    simpa using (tendsto_const_nhds.sub h0).congr' hev1.symm
  have hterm1 : Tendsto
      (fun L : ℕ ↦ (χ_xx * S x t ^ 2) / (((L : ℝ) + β) * ((L : ℝ) + (β - 1)))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_atTop₀
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hterm2 : Tendsto
      (fun L : ℕ ↦ (((L : ℝ) - 1) / ((L : ℝ) + (β - 1))) *
        ((2 * χ_x x * S_x x + χ x t * S_xx) * S x t / ((L : ℝ) + β))) atTop (𝓝 0) := by
    have hz : Tendsto (fun L : ℕ ↦ (2 * χ_x x * S_x x + χ x t * S_xx) * S x t / ((L : ℝ) + β))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using hrat1.mul hz
  have hterm3 : Tendsto
      (fun L : ℕ ↦ (((L : ℝ) - 1) / ((L : ℝ) + (β - 1))) * ((L : ℝ) / ((L : ℝ) + β)) *
        (S_x x ^ 2 * χ x t)) atTop (𝓝 (1 * 1 * (S_x x ^ 2 * χ x t))) :=
    (hrat1.mul (tendsto_natCast_div_add β)).mul_const _
  refine (((hterm1.sub hterm2).add hterm3).congr' hev.symm).trans_eq ?_
  congr 1; ring

/-! ### Section 2: Instanton Hamilton--Jacobi Equation and Trans-Series Derivation -/

/-- The instanton Hamilton--Jacobi PDE `\partial_t S = -(\partial_x S)^2 / (2 M(x, t)^2)` on `U`
(`\eqref{eq:HamJac}`), coupling `S` to its partial derivatives `S_x` and `S_t`. -/
def SolvesInstantonHJ (S S_x S_t : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ U,
    HasDerivAt (fun y ↦ S y p.2) (S_x p.1 p.2) p.1 ∧
      HasDerivAt (fun s ↦ S p.1 s) (S_t p.1 p.2) p.2 ∧
      S_t p.1 p.2 = -(S_x p.1 p.2) ^ 2 / (2 * instantonMassM p.1 p.2 ^ 2)

/-- Unfolding equality for `SolvesInstantonHJ`. -/
theorem SolvesInstantonHJ_def (S S_x S_t : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    SolvesInstantonHJ S S_x S_t U ↔
      ∀ p ∈ U,
        HasDerivAt (fun y ↦ S y p.2) (S_x p.1 p.2) p.1 ∧
          HasDerivAt (fun s ↦ S p.1 s) (S_t p.1 p.2) p.2 ∧
          S_t p.1 p.2 = -(S_x p.1 p.2) ^ 2 / (2 * instantonMassM p.1 p.2 ^ 2) :=
  Iff.rfl

/-- `@[simp]` characterization of `SolvesInstantonHJ`. -/
@[simp, grind =] theorem SolvesInstantonHJ_iff (S S_x S_t : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    SolvesInstantonHJ S S_x S_t U ↔
      ∀ p ∈ U,
        HasDerivAt (fun y ↦ S y p.2) (S_x p.1 p.2) p.1 ∧
          HasDerivAt (fun s ↦ S p.1 s) (S_t p.1 p.2) p.2 ∧
          S_t p.1 p.2 = -(S_x p.1 p.2) ^ 2 / (2 * instantonMassM p.1 p.2 ^ 2) :=
  Iff.rfl

/-- One-loop boundary-term factor `(-2 + 2 ∂_t) F_1 - ∂_t F_0 = (1 - M) / M` from `\eqref{eq:F1}`
and `\eqref{eq:trloopas}` at `L = 1`. -/
theorem hatF1_loop1_factor_eq {x t : ℝ} (hM : 0 < instantonMassM x t) :
    -2 * hatF1 x t + 2 * deriv (hatF1 x) t - deriv (hatF0 x) t =
      (1 - instantonMassM x t) / instantonMassM x t := by
  have h1 := (hatF1_solves_loop1 hM).2
  have h2 := one_sub_hatF0_dxx_eq_M x t
  have hne : instantonMassM x t ≠ 0 := hM.ne'
  rw [eq_div_iff hne, mul_comm]
  linarith

/-- Leading large-order balance derivation of `\eqref{eq:HamJac}`:
`-2 M S_t = S_x² (1 + (1 - M)/M)` implies `S_t = -S_x² / (2 M²)` when `M ≠ 0`. -/
theorem instantonHJ_of_large_order_balance {M S_x S_t : ℝ} (hM : M ≠ 0)
    (hbal : -2 * M * S_t = S_x ^ 2 * (1 + (1 - M) / M)) :
    -2 * M * S_t = S_x ^ 2 / M ∧ S_t = -S_x ^ 2 / (2 * M ^ 2) := by
  have h1 : 1 + (1 - M) / M = 1 / M := by field_simp [hM]; ring
  rw [h1] at hbal
  refine ⟨by rw [hbal]; ring, ?_⟩
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  field_simp [hM, hM2] at hbal ⊢
  linarith

/-- Exact `t`-derivative of the first-instanton trans-series perturbation
`exp(-S(x, t) / g²) Γ_1(x, t)` (`\eqref{eq:transseries}`). -/
theorem hasDerivAt_transseries_instanton_t {S Γ₁ : ℝ → ℝ → ℝ} {S_t Γ₁_t x t g : ℝ}
    (hS : HasDerivAt (S x) S_t t) (hΓ : HasDerivAt (Γ₁ x) Γ₁_t t) :
    HasDerivAt (fun s ↦ Real.exp (-S x s / g ^ 2) * Γ₁ x s)
      (Real.exp (-S x t / g ^ 2) * (-(S_t / g ^ 2) * Γ₁ x t + Γ₁_t)) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (-S x s / g ^ 2))
      (Real.exp (-S x t / g ^ 2) * (-S_t / g ^ 2)) t :=
    (hS.neg.div_const (g ^ 2)).exp
  refine (hexp.mul hΓ).congr_deriv ?_
  ring

/-- Exact second `x`-derivative of `exp(-S(x, t) / g²) Γ_1(x, t)` (`\eqref{eq:transseries}`). -/
theorem hasDerivAt_transseries_instanton_dxx {S Γ₁ : ℝ → ℝ → ℝ}
    {S_x Γ₁_x : ℝ → ℝ} {S_xx Γ₁_xx x t g : ℝ}
    (hS : ∀ᶠ y in 𝓝 x, HasDerivAt (fun z ↦ S z t) (S_x y) y)
    (hΓ : ∀ᶠ y in 𝓝 x, HasDerivAt (fun z ↦ Γ₁ z t) (Γ₁_x y) y)
    (hS' : HasDerivAt S_x S_xx x) (hΓ' : HasDerivAt Γ₁_x Γ₁_xx x) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ Real.exp (-S z t / g ^ 2) * Γ₁ z t) y)
      (Real.exp (-S x t / g ^ 2) *
        ((S_x x ^ 2 / g ^ 4) * Γ₁ x t -
          ((S_xx * Γ₁ x t + 2 * S_x x * Γ₁_x x) / g ^ 2) + Γ₁_xx)) x := by
  have heq : (fun y ↦ deriv (fun z ↦ Real.exp (-S z t / g ^ 2) * Γ₁ z t) y) =ᶠ[𝓝 x]
      fun y ↦ Real.exp (-S y t / g ^ 2) * (-(S_x y / g ^ 2) * Γ₁ y t + Γ₁_x y) := by
    filter_upwards [hS, hΓ] with y hSy hΓy
    have hd : HasDerivAt (fun z ↦ Real.exp (-S z t / g ^ 2) * Γ₁ z t)
        (Real.exp (-S y t / g ^ 2) * (-(S_x y / g ^ 2) * Γ₁ y t + Γ₁_x y)) y := by
      refine (((hSy.neg.div_const (g ^ 2)).exp).mul hΓy).congr_deriv ?_
      simp only [Pi.neg_apply]; ring
    exact hd.deriv
  have hSx := hS.self_of_nhds
  have hΓx := hΓ.self_of_nhds
  have hexp : HasDerivAt (fun y ↦ Real.exp (-S y t / g ^ 2))
      (Real.exp (-S x t / g ^ 2) * (-S_x x / g ^ 2)) x :=
    (hSx.neg.div_const (g ^ 2)).exp
  have hfac : HasDerivAt (fun y ↦ -(S_x y / g ^ 2) * Γ₁ y t + Γ₁_x y)
      (-(S_xx / g ^ 2) * Γ₁ x t + -(S_x x / g ^ 2) * Γ₁_x x + Γ₁_xx) x := by
    refine (((hS'.div_const (g ^ 2)).neg.mul hΓx).add hΓ').congr_deriv ?_
    simp only [Pi.neg_apply]
  refine ((hexp.mul hfac).congr_of_eventuallyEq heq).congr_deriv ?_
  ring

/-- Trans-series derivation of `\eqref{eq:HamJac}` from `\eqref{eq:loopmult}` and
`\eqref{eq:transseries}`: multiplying the linearized first-instanton PDE residual by
`g² / exp(-S / g²)` and taking `g → 0` isolates `(-2 M S_t - S_x² / M) Γ_1`, which vanishes for
`Γ_1 ≠ 0`, `M ≠ 0` iff `S_t = -S_x² / (2 M²)`. -/
theorem transseries_leading_hj {M S_x S_t S_xx Γ₁ Γ₁_x Γ₁_t Γ₁_xx : ℝ}
    (hM : M ≠ 0) :
    Tendsto
      (fun g : ℝ ↦
        g ^ 2 *
          (M * (-2 * Γ₁ + (2 - g ^ 2) * (-(S_t / g ^ 2) * Γ₁ + Γ₁_t)) -
            g ^ 2 * ((S_x ^ 2 / g ^ 4) * Γ₁ - ((S_xx * Γ₁ + 2 * S_x * Γ₁_x) / g ^ 2) + Γ₁_xx) *
              (1 + (1 - M) / M)))
      (𝓝[≠] 0)
      (𝓝 ((-2 * M * S_t - S_x ^ 2 / M) * Γ₁)) ∧
    ((Γ₁ ≠ 0 ∧ (-2 * M * S_t - S_x ^ 2 / M) * Γ₁ = 0) → S_t = -S_x ^ 2 / (2 * M ^ 2)) := by
  refine ⟨?_, ?_⟩
  · have hev : (fun g : ℝ ↦
          g ^ 2 *
            (M * (-2 * Γ₁ + (2 - g ^ 2) * (-(S_t / g ^ 2) * Γ₁ + Γ₁_t)) -
              g ^ 2 * ((S_x ^ 2 / g ^ 4) * Γ₁ - ((S_xx * Γ₁ + 2 * S_x * Γ₁_x) / g ^ 2) + Γ₁_xx) *
                (1 + (1 - M) / M))) =ᶠ[𝓝[≠] 0]
        fun g : ℝ ↦
          (-2 * M * S_t - S_x ^ 2 / M) * Γ₁ +
            g ^ 2 * (M * (-2 * Γ₁ + S_t * Γ₁ + 2 * Γ₁_t) +
              (S_xx * Γ₁ + 2 * S_x * Γ₁_x) / M) -
            g ^ 4 * (M * Γ₁_t + Γ₁_xx / M) := by
      filter_upwards [self_mem_nhdsWithin] with g (hg : g ≠ 0)
      have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg
      have hg4 : g ^ 4 ≠ 0 := pow_ne_zero 4 hg
      field_simp [hM, hg, hg2, hg4]
      ring
    have hcont : Continuous fun g : ℝ ↦
        (-2 * M * S_t - S_x ^ 2 / M) * Γ₁ +
          g ^ 2 * (M * (-2 * Γ₁ + S_t * Γ₁ + 2 * Γ₁_t) + (S_xx * Γ₁ + 2 * S_x * Γ₁_x) / M) -
          g ^ 4 * (M * Γ₁_t + Γ₁_xx / M) := by fun_prop
    have hlim : Tendsto (fun g : ℝ ↦
        (-2 * M * S_t - S_x ^ 2 / M) * Γ₁ +
          g ^ 2 * (M * (-2 * Γ₁ + S_t * Γ₁ + 2 * Γ₁_t) + (S_xx * Γ₁ + 2 * S_x * Γ₁_x) / M) -
          g ^ 4 * (M * Γ₁_t + Γ₁_xx / M)) (𝓝[≠] 0) (𝓝 ((-2 * M * S_t - S_x ^ 2 / M) * Γ₁)) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hlim.congr' hev.symm
  · rintro ⟨hΓ, hzero⟩
    have hbal : -2 * M * S_t - S_x ^ 2 / M = 0 := (mul_eq_zero.mp hzero).resolve_right hΓ
    have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
    field_simp [hM, hM2] at hbal ⊢
    linarith

/-- Mirror symmetry of `\eqref{eq:HamJac}`: if `S_+(x, t)` solves `SolvesInstantonHJ` on `U`, then
`S_-(x, t) = S_+(-x, t)` solves `SolvesInstantonHJ` on `{p | (-p.1, p.2) ∈ U}`. -/
theorem solvesInstantonHJ_reflect {S S_x S_t : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (h : SolvesInstantonHJ S S_x S_t U) :
    SolvesInstantonHJ (fun x t ↦ S (-x) t) (fun x t ↦ -S_x (-x) t) (fun x t ↦ S_t (-x) t)
      {p | (-p.1, p.2) ∈ U} := by
  intro p hp
  obtain ⟨hx, ht, hpde⟩ := h (-p.1, p.2) hp
  dsimp only at hx ht hpde ⊢
  refine ⟨?_, ht, ?_⟩
  · have hcomp := hx.comp p.1 (hasDerivAt_neg p.1)
    exact hcomp.congr_deriv (by ring)
  · rw [hpde, neg_sq, instantonMassM_neg_left]

/-! ### Section 3: Classical Lagrangian, Euler--Lagrange Equation, and Action Identity -/

/-- Classical instanton Lagrangian `\mathcal{L}(x, v, t) = (M(x, t)^2 / 2) v^2`
(`\eqref{eq:ClasAction}`). -/
noncomputable def instantonLagrangian (x v t : ℝ) : ℝ :=
  (instantonMassM x t ^ 2 / 2) * v ^ 2

/-- Unfolding equality for `instantonLagrangian`. -/
theorem instantonLagrangian_def :
    instantonLagrangian = fun x v t ↦ (instantonMassM x t ^ 2 / 2) * v ^ 2 := by
  funext x v t; rw [instantonLagrangian]

/-- Pointwise evaluation formula for `instantonLagrangian`. -/
@[simp, grind =] theorem instantonLagrangian_apply (x v t : ℝ) :
    instantonLagrangian x v t = (instantonMassM x t ^ 2 / 2) * v ^ 2 := by
  rw [instantonLagrangian]

/-- Classical instanton Hamiltonian `H(x, p, t) = p^2 / (2 M(x, t)^2)` corresponding to
`\eqref{eq:HamJac}`. -/
noncomputable def instantonHamiltonian (x p t : ℝ) : ℝ :=
  p ^ 2 / (2 * instantonMassM x t ^ 2)

/-- Unfolding equality for `instantonHamiltonian`. -/
theorem instantonHamiltonian_def :
    instantonHamiltonian = fun x p t ↦ p ^ 2 / (2 * instantonMassM x t ^ 2) := by
  funext x p t; rw [instantonHamiltonian]

/-- Pointwise evaluation formula for `instantonHamiltonian`. -/
@[simp, grind =] theorem instantonHamiltonian_apply (x p t : ℝ) :
    instantonHamiltonian x p t = p ^ 2 / (2 * instantonMassM x t ^ 2) := by
  rw [instantonHamiltonian]

/-- Velocity derivative `∂\mathcal{L}/∂v = M(x, t)^2 v`. -/
theorem hasDerivAt_instantonLagrangian_v (x v t : ℝ) :
    HasDerivAt (fun w ↦ instantonLagrangian x w t) (instantonMassM x t ^ 2 * v) v := by
  rw [show (fun w ↦ instantonLagrangian x w t) = fun w ↦ (instantonMassM x t ^ 2 / 2) * w ^ 2 from
    funext fun w ↦ instantonLagrangian_apply x w t]
  exact ((hasDerivAt_pow 2 v).const_mul (instantonMassM x t ^ 2 / 2)).congr_deriv (by ring)

/-- Position derivative `∂\mathcal{L}/∂x = M(x, t) M_x(x, t) v^2`. -/
theorem hasDerivAt_instantonLagrangian_x (x v t : ℝ) :
    HasDerivAt (fun y ↦ instantonLagrangian y v t)
      (instantonMassM x t * instantonMassMx x t * v ^ 2) x := by
  rw [show (fun y ↦ instantonLagrangian y v t) = fun y ↦ (instantonMassM y t ^ 2 / 2) * v ^ 2 from
    funext fun y ↦ instantonLagrangian_apply y v t]
  exact ((((hasDerivAt_instantonMassM_x x t).pow 2).div_const 2).mul_const (v ^ 2)).congr_deriv
    (by ring)

/-- Legendre duality between `instantonLagrangian` and `instantonHamiltonian`. -/
theorem instantonHamiltonian_legendre {x v p t : ℝ} (hM : instantonMassM x t ≠ 0)
    (hp : p = instantonMassM x t ^ 2 * v) :
    p * v - instantonLagrangian x v t = instantonHamiltonian x p t := by
  rw [instantonLagrangian_apply, instantonHamiltonian_apply, hp]
  have hM2 : instantonMassM x t ^ 2 ≠ 0 := pow_ne_zero 2 hM
  field_simp [hM2]; ring

/-- Total `t`-derivative of `M(x(t), t)` along a differentiable trajectory `x`. -/
theorem hasDerivAt_instantonMassM_comp {x : ℝ → ℝ} {v t : ℝ} (hx : HasDerivAt x v t) :
    HasDerivAt (fun s ↦ instantonMassM (x s) s)
      (instantonMassMx (x t) t * v + instantonMassMt (x t) t) t := by
  rw [show (fun s ↦ instantonMassM (x s) s) = fun s ↦ 1 - Real.exp s * (1 - Real.cos (x s)) from
    funext fun s ↦ instantonMassM_apply (x s) s]
  have hcos : HasDerivAt (fun s ↦ 1 - Real.cos (x s)) (Real.sin (x t) * v) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub ((Real.hasDerivAt_cos (x t)).comp t hx)).congr_deriv
      (by ring)
  refine ((hasDerivAt_const t (1 : ℝ)).sub ((Real.hasDerivAt_exp t).mul hcos)).congr_deriv ?_
  rw [instantonMassMx_apply, instantonMassMt_apply]; ring

/-- Exact equivalence between the Euler--Lagrange equation `d/dt (∂L/∂v) = ∂L/∂x` and
`\eqref{eq:ELeq}` (`M x'' = -x'^2 M_x - 2 x' M_t`) when `M(x(t), t) ≠ 0`. -/
theorem instantonEL_iff_euler_lagrange {x v : ℝ → ℝ} {a t : ℝ}
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v a t) (hM : instantonMassM (x t) t ≠ 0) :
    HasDerivAt (fun s ↦ instantonMassM (x s) s ^ 2 * v s)
        (instantonMassM (x t) t * instantonMassMx (x t) t * v t ^ 2) t ↔
      instantonMassM (x t) t * a =
        -(v t) ^ 2 * instantonMassMx (x t) t - 2 * v t * instantonMassMt (x t) t := by
  have hd : HasDerivAt (fun s ↦ instantonMassM (x s) s ^ 2 * v s)
      (2 * instantonMassM (x t) t * (instantonMassMx (x t) t * v t + instantonMassMt (x t) t) *
        v t + instantonMassM (x t) t ^ 2 * a) t := by
    refine (((hasDerivAt_instantonMassM_comp hx).pow 2).mul hv).congr_deriv ?_
    simp only [Pi.pow_apply]; ring
  constructor
  · intro hel
    have heq := hd.unique hel
    have hfac : instantonMassM (x t) t *
        (instantonMassM (x t) t * a + v t ^ 2 * instantonMassMx (x t) t +
          2 * v t * instantonMassMt (x t) t) = 0 := by linarith
    linarith [(mul_eq_zero.mp hfac).resolve_left hM]
  · intro hel
    refine hd.congr_deriv ?_
    linear_combination instantonMassM (x t) t * hel

/-- Solution predicate for the Euler--Lagrange equation `\eqref{eq:ELeq}` on `I`. -/
def SolvesInstantonEL (x v : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I,
    HasDerivAt x (v t) t ∧ DifferentiableAt ℝ v t ∧
      instantonMassM (x t) t * deriv v t =
        -(v t) ^ 2 * instantonMassMx (x t) t - 2 * v t * instantonMassMt (x t) t

/-- Unfolding equality for `SolvesInstantonEL`. -/
theorem SolvesInstantonEL_def (x v : ℝ → ℝ) (I : Set ℝ) :
    SolvesInstantonEL x v I ↔
      ∀ t ∈ I,
        HasDerivAt x (v t) t ∧ DifferentiableAt ℝ v t ∧
          instantonMassM (x t) t * deriv v t =
            -(v t) ^ 2 * instantonMassMx (x t) t - 2 * v t * instantonMassMt (x t) t :=
  Iff.rfl

/-- `@[simp]` characterization of `SolvesInstantonEL`. -/
@[simp, grind =] theorem SolvesInstantonEL_iff (x v : ℝ → ℝ) (I : Set ℝ) :
    SolvesInstantonEL x v I ↔
      ∀ t ∈ I,
        HasDerivAt x (v t) t ∧ DifferentiableAt ℝ v t ∧
          instantonMassM (x t) t * deriv v t =
            -(v t) ^ 2 * instantonMassMx (x t) t - 2 * v t * instantonMassMt (x t) t :=
  Iff.rfl

/-- Exact momentum identity along any Euler--Lagrange trajectory:
`d/dt (M(x(t), t) v(t)) = -M_t(x(t), t) v(t)`. -/
theorem hasDerivAt_instantonMomentum_of_EL {x v : ℝ → ℝ} {I : Set ℝ}
    (hel : SolvesInstantonEL x v I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ instantonMassM (x s) s * v s) (-instantonMassMt (x t) t * v t) t := by
  obtain ⟨hx, hv, heq⟩ := hel t ht
  refine ((hasDerivAt_instantonMassM_comp hx).mul hv.hasDerivAt).congr_deriv ?_
  linarith

/-- Nonnegativity of `d(M ẋ)/dx = -M_t = e^t (1 - cos x) ≥ 0`. -/
theorem instantonMomentum_deriv_ratio_nonneg {x v : ℝ → ℝ} {I : Set ℝ}
    (hel : SolvesInstantonEL x v I) {t : ℝ} (ht : t ∈ I) (hv : v t ≠ 0) :
    deriv (fun s ↦ instantonMassM (x s) s * v s) t / v t =
        Real.exp t * (1 - Real.cos (x t)) ∧
      0 ≤ Real.exp t * (1 - Real.cos (x t)) := by
  rw [(hasDerivAt_instantonMomentum_of_EL hel ht).deriv]
  refine ⟨?_, ?_⟩
  · rw [instantonMassMt_apply]; field_simp [hv]
  · exact mul_nonneg (Real.exp_pos t).le (sub_nonneg.mpr (Real.cos_le_one (x t)))

/-- Characteristic Hamilton--Jacobi verification: if `S` solves `\eqref{eq:HamJac}` and
`x'(t) = S_x(x(t), t) / M(x(t), t)^2`, then `d/dt S(x(t), t) = \mathcal{L}(x(t), x'(t), t)`. -/
theorem hasDerivAt_action_of_HJ {S S_x S_t : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    {x v : ℝ → ℝ} {t : ℝ} (hHJ : SolvesInstantonHJ S S_x S_t U) (hmem : (x t, t) ∈ U)
    (hM : instantonMassM (x t) t ≠ 0)
    (hcomp : HasDerivAt (fun τ ↦ S (x τ) τ) (S_x (x t) t * v t + S_t (x t) t) t)
    (hchar : v t = S_x (x t) t / instantonMassM (x t) t ^ 2) :
    HasDerivAt (fun τ ↦ S (x τ) τ) (instantonLagrangian (x t) (v t) t) t := by
  obtain ⟨_, _, hpde⟩ := hHJ (x t, t) hmem
  refine hcomp.congr_deriv ?_
  rw [hpde, instantonLagrangian_apply, hchar]
  have hM2 : instantonMassM (x t) t ^ 2 ≠ 0 := pow_ne_zero 2 hM
  field_simp [hM2]; ring

/-- Fundamental Theorem of Calculus action identity (`\eqref{eq:ClasAction}`):
along a characteristic curve solving `\eqref{eq:HamJac}`,
`∫_{t_0}^{t_1} \mathcal{L}(x(τ), v(τ), τ) dτ = S(x(t_1), t_1) - S(x(t_0), t_0)`. -/
theorem action_eq_integral_lagrangian_of_HJ {S S_x S_t : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    {x v : ℝ → ℝ} {t₀ t₁ : ℝ} (hHJ : SolvesInstantonHJ S S_x S_t U)
    (hmem : ∀ τ ∈ uIcc t₀ t₁, (x τ, τ) ∈ U)
    (hM : ∀ τ ∈ uIcc t₀ t₁, instantonMassM (x τ) τ ≠ 0)
    (hcomp : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt (fun s ↦ S (x s) s) (S_x (x τ) τ * v τ + S_t (x τ) τ) τ)
    (hchar : ∀ τ ∈ uIcc t₀ t₁, v τ = S_x (x τ) τ / instantonMassM (x τ) τ ^ 2)
    (hint : IntervalIntegrable (fun τ ↦ instantonLagrangian (x τ) (v τ) τ) volume t₀ t₁) :
    ∫ τ in t₀..t₁, instantonLagrangian (x τ) (v τ) τ = S (x t₁) t₁ - S (x t₀) t₀ :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ hasDerivAt_action_of_HJ hHJ (hmem τ hτ) (hM τ hτ) (hcomp τ hτ) (hchar τ hτ)) hint

/-! ### Section 4: Singular Surface `Σ`, Pole-Order Scaling, Cubic Vanishing, and Launch Velocity -/

/-- Singular surface `Σ = {(x, t) | M(x, t) = 0}` where the perturbative coefficients `F_L`
diverge. -/
def instantonSurfaceSigma : Set (ℝ × ℝ) := {p | instantonMassM p.1 p.2 = 0}

/-- Unfolding equality for `instantonSurfaceSigma`. -/
theorem instantonSurfaceSigma_def :
    instantonSurfaceSigma = {p : ℝ × ℝ | instantonMassM p.1 p.2 = 0} := by
  rw [instantonSurfaceSigma]

/-- `@[simp]` membership characterization for `instantonSurfaceSigma`. -/
@[simp, grind =] theorem mem_instantonSurfaceSigma (p : ℝ × ℝ) :
    p ∈ instantonSurfaceSigma ↔ instantonMassM p.1 p.2 = 0 := by
  rw [instantonSurfaceSigma]; rfl

private lemma one_sub_cos_eq_two_sin_sq_half (x : ℝ) :
    1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have h1 : Real.cos x = Real.cos (2 * (x / 2)) := by congr 1; ring
  rw [h1, Real.cos_two_mul, Real.cos_sq']; ring

private lemma sin_eq_two_sin_cos_half (x : ℝ) :
    Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
  have h1 : Real.sin x = Real.sin (2 * (x / 2)) := by congr 1; ring
  rw [h1, Real.sin_two_mul]

/-- Positivity `0 < 1 - cos x` on the period interval `x ∈ (0, 2π)`. -/
theorem one_sub_cos_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 (2 * Real.pi)) :
    0 < 1 - Real.cos x := by
  rw [one_sub_cos_eq_two_sin_sq_half]
  have hs : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1])
    (by linarith [hx.2])
  positivity

/-- Explicit graph representation of `Σ` on `(0, 2π)`:
`(x, t) ∈ Σ ↔ t = -log(1 - cos x)`. -/
theorem mem_instantonSurfaceSigma_iff {x t : ℝ} (hx : x ∈ Ioo 0 (2 * Real.pi)) :
    (x, t) ∈ instantonSurfaceSigma ↔ t = -Real.log (1 - Real.cos x) := by
  have hpos := one_sub_cos_pos_of_mem_Ioo hx
  rw [mem_instantonSurfaceSigma, instantonMassM_apply, sub_eq_zero]
  constructor
  · intro h
    have hexp : Real.exp t = (1 - Real.cos x)⁻¹ := by
      field_simp [hpos.ne']; linarith
    have hlog := congrArg Real.log hexp
    rwa [Real.log_exp, Real.log_inv] at hlog
  · intro ht
    rw [ht, Real.exp_neg, Real.exp_log hpos]
    field_simp [hpos.ne']

/-- Global minimum of the surface `Σ` on `(0, 2π)` at `(π, -log 2)` (the "minimum of the well"). -/
theorem instantonSurfaceSigma_min {x t : ℝ} (hx : x ∈ Ioo 0 (2 * Real.pi))
    (hmem : (x, t) ∈ instantonSurfaceSigma) :
    -Real.log 2 ≤ t ∧ (t = -Real.log 2 ↔ x = Real.pi) := by
  have hpos := one_sub_cos_pos_of_mem_Ioo hx
  have ht := (mem_instantonSurfaceSigma_iff hx).mp hmem
  have hle : 1 - Real.cos x ≤ 2 := by linarith [Real.neg_one_le_cos x]
  refine ⟨?_, ?_⟩
  · rw [ht]; exact neg_le_neg (Real.log_le_log hpos hle)
  · rw [ht, neg_inj, Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr hpos) (Set.mem_Ioi.mpr two_pos)]
    constructor
    · intro h
      have hcos : Real.cos x = -1 := by linarith
      have hsin2 : Real.sin (x / 2) ^ 2 = 1 := by
        have := one_sub_cos_eq_two_sin_sq_half x; linarith
      have hcos_half : Real.cos (x / 2) = 0 := by
        nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
      have hhalf_eq : x / 2 = Real.pi / 2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hlt⟩).ne' hcos_half
        · have hneg : Real.cos (x / 2) < 0 := by
            have := Real.cos_pos_of_mem_Ioo (x := Real.pi - x / 2)
              ⟨by linarith [hx.2, Real.pi_pos], by linarith⟩
            rw [Real.cos_pi_sub] at this; linarith
          exact hneg.ne hcos_half
      linarith
    · intro h; rw [h, Real.cos_pi]; norm_num

/-- On the singular surface `Σ`, `∂_t M(x, t) = -1`. -/
theorem instantonMassMt_eq_neg_one_of_mem_sigma {x t : ℝ}
    (hmem : (x, t) ∈ instantonSurfaceSigma) : instantonMassMt x t = -1 := by
  have hM : instantonMassM x t = 0 := hmem
  linarith [instantonMassM_sub_Mt_eq_one x t]

/-- On `Σ ∩ (0, 2π) × ℝ`, `∂_x M(x, t) = -sin x / (1 - cos x)` and, away from `x = π`,
`∂_x M(x, t) = -(tan(x / 2))⁻¹`. -/
theorem instantonMassMx_of_mem_sigma {x t : ℝ} (hx : x ∈ Ioo 0 (2 * Real.pi))
    (hmem : (x, t) ∈ instantonSurfaceSigma) :
    instantonMassMx x t = -Real.sin x / (1 - Real.cos x) ∧
      (x ≠ Real.pi → instantonMassMx x t = -(Real.tan (x / 2))⁻¹) := by
  have hpos := one_sub_cos_pos_of_mem_Ioo hx
  have ht := (mem_instantonSurfaceSigma_iff hx).mp hmem
  have hexp : Real.exp t = (1 - Real.cos x)⁻¹ := by
    rw [ht, Real.exp_neg, Real.exp_log hpos]
  have h1 : instantonMassMx x t = -Real.sin x / (1 - Real.cos x) := by
    rw [instantonMassMx_apply, hexp]; ring
  refine ⟨h1, fun hne ↦ ?_⟩
  rw [h1, sin_eq_two_sin_cos_half, one_sub_cos_eq_two_sin_sq_half, Real.tan_eq_sin_div_cos]
  have hsin : Real.sin (x / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne'
  have hcos : Real.cos (x / 2) ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith⟩).ne'
    · have := Real.cos_pos_of_mem_Ioo (x := Real.pi - x / 2)
        ⟨by linarith [hx.2, Real.pi_pos], by linarith⟩
      rw [Real.cos_pi_sub] at this; linarith
  field_simp [hsin, hcos]

/-- Exceptional points on `Σ ∩ (0, 2π) × ℝ`: `∂_x M(x, t) = 0 ↔ x = π`. -/
theorem instantonMassMx_eq_zero_iff_of_mem_sigma {x t : ℝ} (hx : x ∈ Ioo 0 (2 * Real.pi))
    (hmem : (x, t) ∈ instantonSurfaceSigma) :
    instantonMassMx x t = 0 ↔ x = Real.pi := by
  rw [(instantonMassMx_of_mem_sigma hx hmem).1]
  have hpos := one_sub_cos_pos_of_mem_Ioo hx
  rw [div_eq_zero_iff, neg_eq_zero]
  simp only [hpos.ne', or_false]
  rw [sin_eq_two_sin_cos_half]
  have hsin : Real.sin (x / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne'
  constructor
  · intro h
    have hcos : Real.cos (x / 2) = 0 := by
      rcases mul_eq_zero.mp h with h1 | h2
      · exfalso; exact hsin ((mul_eq_zero.mp h1).resolve_left two_ne_zero)
      · exact h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith⟩).ne' hcos
    · have := Real.cos_pos_of_mem_Ioo (x := Real.pi - x / 2)
        ⟨by linarith [hx.2, Real.pi_pos], by linarith⟩
      rw [Real.cos_pi_sub] at this; linarith
  · intro h; rw [h, Real.cos_pi_div_two]; ring

/-- Pole-order convolution balance (`\eqref{eq:FMScaling}`): every term `A` (`1 ≤ A < L`) in the
convolution sum carries leading singularity exponent `(1 - 3A) + (2 - 3(L - A)) = 3 - 3L`, while
the separate term `∂_x² F_{L - 1}` carries exponent `4 - 3L` (one power less singular). -/
theorem pole_order_convolution_balance (L A : ℕ) :
    (1 - 3 * (A : ℤ)) + (2 - 3 * ((L : ℤ) - A)) = 3 - 3 * (L : ℤ) ∧
      1 - 3 * ((L : ℤ) - 1) = (3 - 3 * (L : ℤ)) + 1 := by
  constructor <;> ring

-- Power-law version of the pole-order convolution balance for `M > 0`.
private lemma pole_order_convolution_zpow {M : ℝ} (hM : M ≠ 0) (L A : ℕ) :
    M ^ (1 - 3 * (A : ℤ)) * M ^ (2 - 3 * ((L : ℤ) - A)) = M ^ (3 - 3 * (L : ℤ)) := by
  rw [← zpow_add₀ hM, (pole_order_convolution_balance L A).1]

/-- Cubic vanishing `p = 3` (`\eqref{eq:SMScaling}`): near a generic point of `Σ`
(`M_x ≠ 0`, `M_t ≠ 0`), a power Ansatz `S = c M^p` (`c ≠ 0, p ≠ 0`) satisfying the leading
Hamilton--Jacobi balance `c p M^{p-1} M_t = -(c p M^{p-1} M_x)^2 / (2 M^2)` at two distinct
values `0 < m₁ ≠ m₂` forces `p = 3` and `c = -2 M_t / (3 M_x²)`. -/
theorem instanton_power_ansatz_forces_p_eq_three {c p M_x M_t m₁ m₂ : ℝ}
    (hc : c ≠ 0) (hp : p ≠ 0) (hMx : M_x ≠ 0) (hMt : M_t ≠ 0)
    (hm1 : 0 < m₁) (hm2 : 0 < m₂) (hne : m₁ ≠ m₂)
    (h1 : c * p * m₁ ^ (p - 1) * M_t = -(c * p * m₁ ^ (p - 1) * M_x) ^ 2 / (2 * m₁ ^ 2))
    (h2 : c * p * m₂ ^ (p - 1) * M_t = -(c * p * m₂ ^ (p - 1) * M_x) ^ 2 / (2 * m₂ ^ 2)) :
    p = 3 ∧ c = -2 * M_t / (3 * M_x ^ 2) := by
  have hred : ∀ {m : ℝ}, 0 < m →
      c * p * m ^ (p - 1) * M_t = -(c * p * m ^ (p - 1) * M_x) ^ 2 / (2 * m ^ 2) →
      m ^ (p - 3) = -2 * M_t / (c * p * M_x ^ 2) := by
    intro m hm hbal
    have hmp : m ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
    have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm.ne'
    have hpow : m ^ (p - 1) / m ^ 2 = m ^ (p - 3) := by
      rw [← Real.rpow_natCast m 2, ← Real.rpow_sub hm]; congr 1; norm_num; ring
    have hcp : c * p ≠ 0 := mul_ne_zero hc hp
    have hMx2 : M_x ^ 2 ≠ 0 := pow_ne_zero 2 hMx
    have hstep : m ^ (p - 1) / m ^ 2 = -2 * M_t / (c * p * M_x ^ 2) := by
      field_simp [hmp, hm2, hcp, hMx2] at hbal ⊢
      nlinarith [hbal]
    rwa [hpow] at hstep
  have eq1 := hred hm1 h1
  have eq2 := hred hm2 h2
  have hratio : (m₁ / m₂) ^ (p - 3) = 1 := by
    rw [Real.div_rpow hm1.le hm2.le, eq1, eq2]
    have hrhs : -2 * M_t / (c * p * M_x ^ 2) ≠ 0 :=
      div_ne_zero (mul_ne_zero (by norm_num) hMt)
        (mul_ne_zero (mul_ne_zero hc hp) (pow_ne_zero 2 hMx))
    exact div_self hrhs
  have hlog := congrArg Real.log hratio
  rw [Real.log_rpow (div_pos hm1 hm2), Real.log_one] at hlog
  have hlogne : Real.log (m₁ / m₂) ≠ 0 := by
    intro h0
    have hdiv1 : m₁ / m₂ = 1 := by
      have := congrArg Real.exp h0
      rwa [Real.exp_log (div_pos hm1 hm2), Real.exp_zero] at this
    exact hne ((div_eq_one_iff_eq hm2.ne').mp hdiv1)
  have hp3 : p = 3 := by
    have := (mul_eq_zero.mp hlog).resolve_right hlogne
    linarith
  refine ⟨hp3, ?_⟩
  rw [hp3, sub_self, Real.rpow_zero] at eq1
  have hMx2 : M_x ^ 2 ≠ 0 := pow_ne_zero 2 hMx
  field_simp [hc, hMx2] at eq1 ⊢
  linarith

/-- Exact cubic leading coefficient `c = (2 / 3) tan²(x_0 / 2)` and exact launch velocity
`\dot{x}|_Σ = 3 c M_x = -2 tan(x_0 / 2)` at any generic point `(x_0, t_0) ∈ Σ` (`x_0 ≠ π`). -/
theorem instanton_cubic_coeff_and_launch_velocity {x₀ t₀ : ℝ}
    (hx : x₀ ∈ Ioo 0 (2 * Real.pi)) (hne : x₀ ≠ Real.pi)
    (hmem : (x₀, t₀) ∈ instantonSurfaceSigma) :
    let c := (2 / 3 : ℝ) * Real.tan (x₀ / 2) ^ 2
    c = -2 * instantonMassMt x₀ t₀ / (3 * instantonMassMx x₀ t₀ ^ 2) ∧
      3 * c * instantonMassMx x₀ t₀ = -2 * Real.tan (x₀ / 2) ∧
      3 * c * instantonMassMt x₀ t₀ = -(3 * c * instantonMassMx x₀ t₀) ^ 2 / 2 := by
  have hMt : instantonMassMt x₀ t₀ = -1 := instantonMassMt_eq_neg_one_of_mem_sigma hmem
  have hMx : instantonMassMx x₀ t₀ = -(Real.tan (x₀ / 2))⁻¹ :=
    (instantonMassMx_of_mem_sigma hx hmem).2 hne
  have htan : Real.tan (x₀ / 2) ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]
    have hsin : Real.sin (x₀ / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne'
    have hcos : Real.cos (x₀ / 2) ≠ 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith⟩).ne'
      · have := Real.cos_pos_of_mem_Ioo (x := Real.pi - x₀ / 2)
          ⟨by linarith [hx.2, Real.pi_pos], by linarith⟩
        rw [Real.cos_pi_sub] at this; linarith
    exact div_ne_zero hsin hcos
  dsimp only
  rw [hMt, hMx]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [htan]
  · field_simp [htan]
  · field_simp [htan]

/-! ### Section 5: Regularized `r`-System and Exact Action Differential Identity -/

/-- Regularized first-order ODE system (`\eqref{eq:ELsystem}`):
`dx/dr = -(r / 2) e^{-t}` and `dt/dr = 2 M(x, t) / r`. -/
def SolvesInstantonRSystem (x t : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ r ∈ I,
    HasDerivAt x (-(r / 2) * Real.exp (-t r)) r ∧
      HasDerivAt t (2 * instantonMassM (x r) (t r) / r) r

/-- Unfolding equality for `SolvesInstantonRSystem`. -/
theorem SolvesInstantonRSystem_def (x t : ℝ → ℝ) (I : Set ℝ) :
    SolvesInstantonRSystem x t I ↔
      ∀ r ∈ I,
        HasDerivAt x (-(r / 2) * Real.exp (-t r)) r ∧
          HasDerivAt t (2 * instantonMassM (x r) (t r) / r) r :=
  Iff.rfl

/-- `@[simp]` characterization of `SolvesInstantonRSystem`. -/
@[simp, grind =] theorem SolvesInstantonRSystem_iff (x t : ℝ → ℝ) (I : Set ℝ) :
    SolvesInstantonRSystem x t I ↔
      ∀ r ∈ I,
        HasDerivAt x (-(r / 2) * Real.exp (-t r)) r ∧
          HasDerivAt t (2 * instantonMassM (x r) (t r) / r) r :=
  Iff.rfl

/-- Along any `r`-system solution with `r > 0`, `x'(r) < 0` and `e^{-t(r)} = -(2 / r) x'(r)`. -/
theorem instantonRSystem_monotonicity_and_time {x t : ℝ → ℝ} {I : Set ℝ}
    (hsys : SolvesInstantonRSystem x t I) {r : ℝ} (hr : r ∈ I) (hrpos : 0 < r) :
    deriv x r < 0 ∧ Real.exp (-t r) = -(2 / r) * deriv x r := by
  have hx := (hsys r hr).1.deriv
  rw [hx]
  refine ⟨?_, ?_⟩
  · have := Real.exp_pos (-t r); nlinarith
  · field_simp [hrpos.ne']

/-- Exact auxiliary-variable relation `r = 2 √(-e^{t(r)} M(x(r), t(r)) v(r))` and Euler--Lagrange
equation `\eqref{eq:ELeq}` for any `r`-system solution at `r > 0` with `M(x(r), t(r)) ≠ 0`. -/
theorem instantonRSystem_sqrt_and_EL {x t : ℝ → ℝ} {I : Set ℝ}
    (hsys : SolvesInstantonRSystem x t I) {r : ℝ} (hr : r ∈ I) (hrpos : 0 < r)
    (hM : instantonMassM (x r) (t r) ≠ 0) :
    let v : ℝ → ℝ := fun s ↦ -(s ^ 2 / (4 * instantonMassM (x s) (t s))) * Real.exp (-t s)
    let a : ℝ :=
      (-(v r) ^ 2 * instantonMassMx (x r) (t r) - 2 * v r * instantonMassMt (x r) (t r)) /
        instantonMassM (x r) (t r)
    deriv x r / deriv t r = v r ∧
      r = 2 * Real.sqrt (-Real.exp (t r) * instantonMassM (x r) (t r) * v r) ∧
      HasDerivAt v (a * deriv t r) r ∧
      instantonMassM (x r) (t r) * a =
        -(v r) ^ 2 * instantonMassMx (x r) (t r) - 2 * v r * instantonMassMt (x r) (t r) := by
  obtain ⟨hx, ht⟩ := hsys r hr
  dsimp only
  have hxr : deriv x r = -(r / 2) * Real.exp (-t r) := hx.deriv
  have htr : deriv t r = 2 * instantonMassM (x r) (t r) / r := ht.deriv
  have hv_eq : deriv x r / deriv t r =
      -(r ^ 2 / (4 * instantonMassM (x r) (t r))) * Real.exp (-t r) := by
    rw [hxr, htr]; field_simp [hrpos.ne', hM]; ring
  have hsqrt : r = 2 * Real.sqrt (-Real.exp (t r) * instantonMassM (x r) (t r) *
      (-(r ^ 2 / (4 * instantonMassM (x r) (t r))) * Real.exp (-t r))) := by
    have hprod : Real.exp (t r) * Real.exp (-t r) = 1 := by rw [← Real.exp_add]; simp
    have harg : -Real.exp (t r) * instantonMassM (x r) (t r) *
        (-(r ^ 2 / (4 * instantonMassM (x r) (t r))) * Real.exp (-t r)) = (r / 2) ^ 2 := by
      have : -Real.exp (t r) * instantonMassM (x r) (t r) *
          (-(r ^ 2 / (4 * instantonMassM (x r) (t r))) * Real.exp (-t r)) =
          (Real.exp (t r) * Real.exp (-t r)) * (r ^ 2 / 4) := by field_simp [hM]
      rw [this, hprod]; ring
    rw [harg, Real.sqrt_sq (by linarith : 0 ≤ r / 2)]; ring
  have hP : HasDerivAt (fun s ↦ -(s ^ 2 / 4) * Real.exp (-t s))
      (-instantonMassMt (x r) (t r) * (-(r / 2) * Real.exp (-t r))) r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 / 4)) (-(r / 2)) r :=
      (((hasDerivAt_pow 2 r).div_const 4).neg).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ Real.exp (-t s))
        (Real.exp (-t r) * -(2 * instantonMassM (x r) (t r) / r)) r := ht.neg.exp
    refine (h1.mul h2).congr_deriv ?_
    have hMsub := instantonMassM_sub_Mt_eq_one (x r) (t r)
    field_simp [hrpos.ne']
    nlinarith [hMsub]
  have hMcomp : HasDerivAt (fun s ↦ instantonMassM (x s) (t s))
      (instantonMassMx (x r) (t r) * (-(r / 2) * Real.exp (-t r)) +
        instantonMassMt (x r) (t r) * (2 * instantonMassM (x r) (t r) / r)) r := by
    rw [show (fun s ↦ instantonMassM (x s) (t s)) =
      fun s ↦ 1 - Real.exp (t s) * (1 - Real.cos (x s)) from
      funext fun s ↦ instantonMassM_apply (x s) (t s)]
    have hexp : HasDerivAt (fun s ↦ Real.exp (t s))
        (Real.exp (t r) * (2 * instantonMassM (x r) (t r) / r)) r := ht.exp
    have hcos : HasDerivAt (fun s ↦ 1 - Real.cos (x s))
        (Real.sin (x r) * (-(r / 2) * Real.exp (-t r))) r :=
      ((hasDerivAt_const r (1 : ℝ)).sub ((Real.hasDerivAt_cos (x r)).comp r hx)).congr_deriv
        (by ring)
    refine ((hasDerivAt_const r (1 : ℝ)).sub (hexp.mul hcos)).congr_deriv ?_
    rw [instantonMassMx_apply, instantonMassMt_apply]; ring
  have hv_deriv : HasDerivAt
      (fun s ↦ -(s ^ 2 / (4 * instantonMassM (x s) (t s))) * Real.exp (-t s))
      (((-(-(r ^ 2 / (4 * instantonMassM (x r) (t r))) * Real.exp (-t r)) ^ 2 *
          instantonMassMx (x r) (t r) -
        2 * (-(r ^ 2 / (4 * instantonMassM (x r) (t r))) * Real.exp (-t r)) *
          instantonMassMt (x r) (t r)) / instantonMassM (x r) (t r)) * deriv t r) r := by
    rw [show (fun s ↦ -(s ^ 2 / (4 * instantonMassM (x s) (t s))) * Real.exp (-t s)) =
      fun s ↦ (-(s ^ 2 / 4) * Real.exp (-t s)) / instantonMassM (x s) (t s) from
      funext fun s ↦ by ring]
    refine (hP.div hMcomp hM).congr_deriv ?_
    rw [htr]
    field_simp [hrpos.ne', hM]
    ring
  refine ⟨hv_eq, hsqrt, hv_deriv, ?_⟩
  field_simp [hM]

/-- Bulk action integrand `(r / 4) ((dx/dr)^2 - x + sin x)` in the `r`-parameterization. -/
noncomputable def instantonActionIntegrand (x x' r : ℝ) : ℝ :=
  (r / 4) * (x' ^ 2 - x + Real.sin x)

/-- Unfolding equality for `instantonActionIntegrand`. -/
theorem instantonActionIntegrand_def :
    instantonActionIntegrand = fun x x' r ↦ (r / 4) * (x' ^ 2 - x + Real.sin x) := by
  funext x x' r; rw [instantonActionIntegrand]

/-- Pointwise evaluation formula for `instantonActionIntegrand`. -/
@[simp, grind =] theorem instantonActionIntegrand_apply (x x' r : ℝ) :
    instantonActionIntegrand x x' r = (r / 4) * (x' ^ 2 - x + Real.sin x) := by
  rw [instantonActionIntegrand]

/-- Boundary term `(r^2 / 8) (x - sin x)` in the action differential formula. -/
noncomputable def instantonBoundaryTerm (x r : ℝ) : ℝ :=
  (r ^ 2 / 8) * (x - Real.sin x)

/-- Unfolding equality for `instantonBoundaryTerm`. -/
theorem instantonBoundaryTerm_def :
    instantonBoundaryTerm = fun x r ↦ (r ^ 2 / 8) * (x - Real.sin x) := by
  funext x r; rw [instantonBoundaryTerm]

/-- Pointwise evaluation formula for `instantonBoundaryTerm`. -/
@[simp, grind =] theorem instantonBoundaryTerm_apply (x r : ℝ) :
    instantonBoundaryTerm x r = (r ^ 2 / 8) * (x - Real.sin x) := by
  rw [instantonBoundaryTerm]

/-- The boundary term vanishes at launch `r = 0`. -/
theorem instantonBoundaryTerm_zero_right (x : ℝ) :
    instantonBoundaryTerm x 0 = 0 := by simp [instantonBoundaryTerm_apply]

/-- The boundary term vanishes at landing `x = 0`. -/
theorem instantonBoundaryTerm_zero_left (r : ℝ) :
    instantonBoundaryTerm 0 r = 0 := by simp [instantonBoundaryTerm_apply]

/-- Exact derivative of the boundary term `s ↦ (s^2 / 8) (x(s) - sin(x(s)))`. -/
theorem hasDerivAt_instantonBoundaryTerm {x : ℝ → ℝ} {x' r : ℝ} (hx : HasDerivAt x x' r) :
    HasDerivAt (fun s ↦ instantonBoundaryTerm (x s) s)
      ((r / 4) * (x r - Real.sin (x r)) + (r ^ 2 / 8) * (1 - Real.cos (x r)) * x') r := by
  rw [show (fun s ↦ instantonBoundaryTerm (x s) s) =
    fun s ↦ (s ^ 2 / 8) * (x s - Real.sin (x s)) from
    funext fun s ↦ instantonBoundaryTerm_apply (x s) s]
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 8) (r / 4) r :=
    ((hasDerivAt_pow 2 r).div_const 8).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s ↦ x s - Real.sin (x s)) ((1 - Real.cos (x r)) * x') r :=
    (hx.sub ((Real.hasDerivAt_sin (x r)).comp r hx)).congr_deriv (by ring)
  exact (h1.mul h2).congr_deriv (by ring)

/-- Exact action differential identity in the `r`-parameterization:
along any `SolvesInstantonRSystem` solution,
`(r / 4) M (x')² = instantonActionIntegrand x x' r + d/dr [instantonBoundaryTerm (x r) r]`,
and where `M ≠ 0`, `r ≠ 0`, this equals `\mathcal{L}(x, x'/t', t) t'`. -/
theorem instantonRSystem_action_differential {x t : ℝ → ℝ} {I : Set ℝ}
    (hsys : SolvesInstantonRSystem x t I) {r : ℝ} (hr : r ∈ I) :
    (r / 4) * instantonMassM (x r) (t r) * deriv x r ^ 2 =
        instantonActionIntegrand (x r) (deriv x r) r +
          deriv (fun s ↦ instantonBoundaryTerm (x s) s) r ∧
      (r ≠ 0 → instantonMassM (x r) (t r) ≠ 0 →
        instantonLagrangian (x r) (deriv x r / deriv t r) (t r) * deriv t r =
          (r / 4) * instantonMassM (x r) (t r) * deriv x r ^ 2) := by
  obtain ⟨hx, ht⟩ := hsys r hr
  have hbd := (hasDerivAt_instantonBoundaryTerm hx).deriv
  refine ⟨?_, fun hr0 hM ↦ ?_⟩
  · rw [hbd, hx.deriv, instantonMassM_apply, instantonActionIntegrand_apply]
    have hprod : Real.exp (t r) * Real.exp (-t r) = 1 := by rw [← Real.exp_add]; simp
    have hstep : Real.exp (t r) * (-(r / 2) * Real.exp (-t r)) = -(r / 2) := by
      calc Real.exp (t r) * (-(r / 2) * Real.exp (-t r))
          = -(r / 2) * (Real.exp (t r) * Real.exp (-t r)) := by ring
        _ = -(r / 2) := by rw [hprod, mul_one]
    linear_combination -(r / 4) * (1 - Real.cos (x r)) * (-(r / 2) * Real.exp (-t r)) * hstep
  · rw [instantonLagrangian_apply, ht.deriv]
    field_simp [hr0, hM]; ring

/-- Fundamental Theorem of Calculus action identity in `r`: along a trajectory on `[0, r*]`
launching from `r = 0` and landing at `x(r*) = 0`, the boundary term drops out completely. -/
theorem instantonRSystem_action_integral {x t : ℝ → ℝ} {rstar : ℝ} (hrstar : 0 ≤ rstar)
    (ht_cont : ContinuousOn t (Icc 0 rstar))
    (hx : ∀ r ∈ Icc 0 rstar, HasDerivAt x (-(r / 2) * Real.exp (-t r)) r)
    (hland : x rstar = 0) :
    ∫ r in (0 : ℝ)..rstar, (r / 4) * instantonMassM (x r) (t r) * deriv x r ^ 2 =
      ∫ r in (0 : ℝ)..rstar, instantonActionIntegrand (x r) (deriv x r) r := by
  have hIcc : uIcc (0 : ℝ) rstar = Icc 0 rstar := uIcc_of_le hrstar
  have hx_cont : ContinuousOn x (Icc 0 rstar) :=
    fun r hr ↦ (hx r hr).continuousAt.continuousWithinAt
  let dx : ℝ → ℝ := fun r ↦ -(r / 2) * Real.exp (-t r)
  have hdx_cont : ContinuousOn dx (Icc 0 rstar) := by
    have h1 : ContinuousOn (fun r : ℝ ↦ -(r / 2)) (Icc 0 rstar) :=
      ((continuous_id.div_const 2).neg).continuousOn
    have h2 : ContinuousOn (fun r : ℝ ↦ Real.exp (-t r)) (Icc 0 rstar) :=
      Real.continuous_exp.comp_continuousOn ht_cont.neg
    exact h1.mul h2
  let f : ℝ → ℝ := fun r ↦ instantonActionIntegrand (x r) (dx r) r
  let g : ℝ → ℝ := fun r ↦
    (r / 4) * (x r - Real.sin (x r)) + (r ^ 2 / 8) * (1 - Real.cos (x r)) * dx r
  have hf_cont : ContinuousOn f (Icc 0 rstar) := by
    have h1 : ContinuousOn (fun r : ℝ ↦ r / 4) (Icc 0 rstar) :=
      (continuous_id.div_const 4).continuousOn
    have h2 : ContinuousOn (fun r : ℝ ↦ dx r ^ 2 - x r + Real.sin (x r)) (Icc 0 rstar) :=
      ((hdx_cont.pow 2).sub hx_cont).add (Real.continuous_sin.comp_continuousOn hx_cont)
    exact h1.mul h2
  have hg_cont : ContinuousOn g (Icc 0 rstar) := by
    have h1 : ContinuousOn (fun r : ℝ ↦ (r / 4) * (x r - Real.sin (x r))) (Icc 0 rstar) :=
      (continuous_id.div_const 4).continuousOn.mul
        (hx_cont.sub (Real.continuous_sin.comp_continuousOn hx_cont))
    have h2 : ContinuousOn (fun r : ℝ ↦ (r ^ 2 / 8) * (1 - Real.cos (x r)) * dx r)
        (Icc 0 rstar) :=
      (((continuous_pow 2).div_const 8).continuousOn.mul
        (continuousOn_const.sub (Real.continuous_cos.comp_continuousOn hx_cont))).mul hdx_cont
    exact h1.add h2
  have hf_int : IntervalIntegrable f volume 0 rstar :=
    hf_cont.intervalIntegrable_of_Icc hrstar
  have hg_int : IntervalIntegrable g volume 0 rstar :=
    hg_cont.intervalIntegrable_of_Icc hrstar
  have hg_zero : ∫ r in (0 : ℝ)..rstar, g r = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ instantonBoundaryTerm (x s) s) (f' := g)
      (fun r hr ↦ by rw [hIcc] at hr; exact hasDerivAt_instantonBoundaryTerm (hx r hr)) hg_int
    rw [hftc, hland, instantonBoundaryTerm_zero_left, instantonBoundaryTerm_zero_right, sub_self]
  have hcongr_lhs :
      ∫ r in (0 : ℝ)..rstar, (r / 4) * instantonMassM (x r) (t r) * deriv x r ^ 2 =
        ∫ r in (0 : ℝ)..rstar, (f r + g r) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [hIcc] at hr
    rw [(hx r hr).deriv]
    dsimp only [f, g, dx]
    rw [instantonMassM_apply, instantonActionIntegrand_apply]
    have hprod : Real.exp (t r) * Real.exp (-t r) = 1 := by rw [← Real.exp_add]; simp
    have hstep : Real.exp (t r) * (-(r / 2) * Real.exp (-t r)) = -(r / 2) := by
      calc Real.exp (t r) * (-(r / 2) * Real.exp (-t r))
          = -(r / 2) * (Real.exp (t r) * Real.exp (-t r)) := by ring
        _ = -(r / 2) := by rw [hprod, mul_one]
    linear_combination -(r / 4) * (1 - Real.cos (x r)) * (-(r / 2) * Real.exp (-t r)) * hstep
  have hcongr_rhs :
      ∫ r in (0 : ℝ)..rstar, instantonActionIntegrand (x r) (deriv x r) r =
        ∫ r in (0 : ℝ)..rstar, f r := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [hIcc] at hr
    rw [(hx r hr).deriv]
  rw [hcongr_lhs, intervalIntegral.integral_add hf_int hg_int, hg_zero, add_zero, hcongr_rhs]

/-! ### Section 6: Concrete Non-Vacuity Witnesses -/

/-- Generic launch point `(π/2, 0) ∈ Σ` with `M_x = -1`, `M_t = -1`, cubic coefficient `2/3`,
and launch velocity `-2`. -/
theorem instantonSurfaceSigma_generic_witness :
    (Real.pi / 2, 0) ∈ instantonSurfaceSigma ∧
      instantonMassMx (Real.pi / 2) 0 = -1 ∧
      instantonMassMt (Real.pi / 2) 0 = -1 ∧
      -2 * Real.tan ((Real.pi / 2) / 2) = -2 := by
  have hpi4 : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [mem_instantonSurfaceSigma, instantonMassM_apply]
  · simp [instantonMassMx_apply]
  · simp [instantonMassMt_apply]
  · rw [hpi4, Real.tan_pi_div_four]; norm_num

/-- Minimum-of-the-well point `(π, -log 2) ∈ Σ` with `M_x = 0` and `M_t = -1`. -/
theorem instantonSurfaceSigma_min_witness :
    (Real.pi, -Real.log 2) ∈ instantonSurfaceSigma ∧
      instantonMassMx Real.pi (-Real.log 2) = 0 ∧
      instantonMassMt Real.pi (-Real.log 2) = -1 := by
  have hexp : Real.exp (-Real.log 2) = (2 : ℝ)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log two_pos]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_instantonSurfaceSigma, instantonMassM_apply, Real.cos_pi, hexp]; norm_num
  · rw [instantonMassMx_apply, Real.sin_pi]; ring
  · rw [instantonMassMt_apply, Real.cos_pi, hexp]; norm_num

-- Autonomous ODE on `ℝ × ℝ × ℝ` with constant unit speed in the third coordinate solves
-- `(α t).2.2 = t` on `Icc (t₀ - ε) (t₀ + ε)` and has component derivatives on `Ioo`.
private lemma autonomous_third_coord_ode {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {y₀ : ℝ × ℝ × ℝ}
    {t₀ : ℝ} (ht₀ : y₀.2.2 = t₀) (hf_third : ∀ y, (f y).2.2 = 1)
    (hf : ContDiffAt ℝ 1 f y₀) :
    ∃ (ε : ℝ) (α : ℝ → ℝ × ℝ × ℝ), 0 < ε ∧ α t₀ = y₀ ∧
      (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), (α t).2.2 = t) ∧
      (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
        HasDerivAt (fun s ↦ (α s).1) (f (α t)).1 t ∧
          HasDerivAt (fun s ↦ (α s).2.1) (f (α t)).2.1 t) := by
  obtain ⟨ε, hε, a, r, L, K, -, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hf
  have ht₀_mem : t₀ ∈ Icc (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  have hpl0 : IsPicardLindelof (fun _ ↦ f) (tmin := t₀ - ε) (tmax := t₀ + ε)
      ⟨t₀, ht₀_mem⟩ y₀ a 0 L K :=
    (hpl t₀).shrink ⟨t₀, ht₀_mem⟩ le_rfl le_rfl le_rfl
      (le_trans (hpl t₀).mul_max_le (tsub_le_tsub_left r.2 a))
  obtain ⟨α, hα0, hαd⟩ := hpl0.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  let p₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let p₂ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let p₃ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hg : ∀ t ∈ Icc (t₀ - ε) (t₀ + ε),
      HasDerivWithinAt (fun s ↦ (α s).2.2 - s) 0 (Icc (t₀ - ε) (t₀ + ε)) t := by
    intro t ht
    have hp3 : HasDerivWithinAt (fun s ↦ (α s).2.2) 1 (Icc (t₀ - ε) (t₀ + ε)) t := by
      have htmp := p₃.hasFDerivAt.comp_hasDerivWithinAt t (hαd t ht)
      change HasDerivWithinAt (fun s ↦ (α s).2.2) (f (α t)).2.2 (Icc (t₀ - ε) (t₀ + ε)) t at htmp
      rwa [hf_third (α t)] at htmp
    have hsub := hp3.fun_sub (hasDerivWithinAt_id t (Icc (t₀ - ε) (t₀ + ε)))
    rwa [sub_self] at hsub
  have hlt : t₀ - ε < t₀ + ε := by linarith
  have hαt : ∀ t ∈ Icc (t₀ - ε) (t₀ + ε), (α t).2.2 = t := by
    intro t ht
    have hconst : (fun s ↦ (α s).2.2 - s) t = (fun s ↦ (α s).2.2 - s) t₀ :=
      (convex_Icc (t₀ - ε) (t₀ + ε)).is_const_of_fderivWithin_eq_zero
        (fun s hs ↦ (hg s hs).differentiableWithinAt)
        (fun s hs ↦ by
          rw [(hg s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hlt s hs)]
          ext; simp)
        ht ht₀_mem
    have h0 : (α t₀).2.2 - t₀ = 0 := by rw [hα0, ht₀, sub_self]
    linarith [hconst, h0]
  refine ⟨ε, α, hε, hα0, hαt, fun t ht ↦ ?_⟩
  have hderiv : HasDerivAt α (f (α t)) t :=
    (hαd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  exact ⟨p₁.hasFDerivAt.comp_hasDerivAt t hderiv, p₂.hasFDerivAt.comp_hasDerivAt t hderiv⟩

/-- Non-degenerate open-interval Picard--Lindelöf witness for `SolvesInstantonEL` around
`(x(0), v(0), t₀) = (π/3, 1, 0)`. -/
theorem solvesInstantonEL_nonempty_witness :
    ∃ (ε : ℝ) (x v : ℝ → ℝ),
      0 < ε ∧ x 0 = Real.pi / 3 ∧ v 0 = 1 ∧ SolvesInstantonEL x v (Ioo (-ε) ε) := by
  let y₀ : ℝ × ℝ × ℝ := (Real.pi / 3, 1, 0)
  let f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun y ↦
    (y.2.1,
      (-(y.2.1) ^ 2 * instantonMassMx y.1 y.2.2 - 2 * y.2.1 * instantonMassMt y.1 y.2.2) /
        instantonMassM y.1 y.2.2,
      1)
  have hx₁ : ContDiffAt ℝ 1 (fun y : ℝ × ℝ × ℝ ↦ y.1) y₀ := contDiffAt_fst
  have hv₁ : ContDiffAt ℝ 1 (fun y : ℝ × ℝ × ℝ ↦ y.2.1) y₀ := contDiffAt_fst.comp y₀ contDiffAt_snd
  have ht₁ : ContDiffAt ℝ 1 (fun y : ℝ × ℝ × ℝ ↦ y.2.2) y₀ := contDiffAt_snd.comp y₀ contDiffAt_snd
  have hM_cd : ContDiffAt ℝ 1 (fun y : ℝ × ℝ × ℝ ↦ instantonMassM y.1 y.2.2) y₀ := by
    rw [show (fun y : ℝ × ℝ × ℝ ↦ instantonMassM y.1 y.2.2) =
      fun y ↦ 1 - Real.exp y.2.2 * (1 - Real.cos y.1) from
      funext fun y ↦ instantonMassM_apply y.1 y.2.2]
    exact contDiffAt_const.sub ((Real.contDiff_exp.comp_contDiffAt y₀ ht₁).mul
      (contDiffAt_const.sub (Real.contDiff_cos.comp_contDiffAt y₀ hx₁)))
  have hMx_cd : ContDiffAt ℝ 1 (fun y : ℝ × ℝ × ℝ ↦ instantonMassMx y.1 y.2.2) y₀ := by
    rw [show (fun y : ℝ × ℝ × ℝ ↦ instantonMassMx y.1 y.2.2) =
      fun y ↦ -Real.exp y.2.2 * Real.sin y.1 from
      funext fun y ↦ instantonMassMx_apply y.1 y.2.2]
    exact (Real.contDiff_exp.comp_contDiffAt y₀ ht₁).neg.mul
      (Real.contDiff_sin.comp_contDiffAt y₀ hx₁)
  have hMt_cd : ContDiffAt ℝ 1 (fun y : ℝ × ℝ × ℝ ↦ instantonMassMt y.1 y.2.2) y₀ := by
    rw [show (fun y : ℝ × ℝ × ℝ ↦ instantonMassMt y.1 y.2.2) =
      fun y ↦ -Real.exp y.2.2 * (1 - Real.cos y.1) from
      funext fun y ↦ instantonMassMt_apply y.1 y.2.2]
    exact (Real.contDiff_exp.comp_contDiffAt y₀ ht₁).neg.mul
      (contDiffAt_const.sub (Real.contDiff_cos.comp_contDiffAt y₀ hx₁))
  have hM0 : instantonMassM y₀.1 y₀.2.2 ≠ 0 := by
    dsimp [y₀]
    rw [instantonMassM_apply, Real.exp_zero, Real.cos_pi_div_three]
    norm_num
  have hnum : ContDiffAt ℝ 1
      (fun y : ℝ × ℝ × ℝ ↦
        -(y.2.1) ^ 2 * instantonMassMx y.1 y.2.2 - 2 * y.2.1 * instantonMassMt y.1 y.2.2) y₀ :=
    ((hv₁.pow 2).neg.mul hMx_cd).sub ((contDiffAt_const.mul hv₁).mul hMt_cd)
  have hf : ContDiffAt ℝ 1 f y₀ := hv₁.prodMk ((hnum.div hM_cd hM0).prodMk contDiffAt_const)
  obtain ⟨ε₀, α, hε₀, hα0, hαt, hαd⟩ :=
    autonomous_third_coord_ode (t₀ := 0) rfl (fun _ ↦ rfl) hf
  let x : ℝ → ℝ := fun s ↦ (α s).1
  let v : ℝ → ℝ := fun s ↦ (α s).2.1
  have hx0_cont : ContinuousAt x 0 :=
    (hαd 0 ⟨by linarith, by linarith⟩).1.continuousAt
  have hM_cont : ContinuousAt (fun s ↦ instantonMassM (x s) s) 0 :=
    (contDiff_instantonMassM.continuous.continuousAt).comp (hx0_cont.prodMk continuousAt_id)
  have hM_at0 : instantonMassM (x 0) 0 ≠ 0 := by
    have hx0 : x 0 = Real.pi / 3 := by dsimp [x]; rw [hα0]
    rw [hx0]
    exact hM0
  obtain ⟨δ, hδ, hδ_ne⟩ := Metric.eventually_nhds_iff.mp (hM_cont.eventually_ne hM_at0)
  let ε := min ε₀ δ
  have hε : 0 < ε := lt_min hε₀ hδ
  refine ⟨ε, x, v, hε, by dsimp [x]; rw [hα0], by dsimp [v]; rw [hα0], fun t ht ↦ ?_⟩
  have ht_sub : t ∈ Ioo ((0 : ℝ) - ε₀) (0 + ε₀) :=
    ⟨by linarith [ht.1, min_le_left ε₀ δ], by linarith [ht.2, min_le_left ε₀ δ]⟩
  have ht_icc : t ∈ Icc ((0 : ℝ) - ε₀) (0 + ε₀) := Ioo_subset_Icc_self ht_sub
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1, min_le_right ε₀ δ], by linarith [ht.2, min_le_right ε₀ δ]⟩
  have hMt_ne : instantonMassM (x t) t ≠ 0 := hδ_ne ht_dist
  obtain ⟨hx_d, hv_d⟩ := hαd t ht_sub
  have hαt_t : (α t).2.2 = t := hαt t ht_icc
  dsimp [f] at hx_d hv_d
  rw [hαt_t] at hv_d
  refine ⟨hx_d, hv_d.differentiableAt, ?_⟩
  rw [hv_d.deriv]
  exact mul_div_cancel₀ _ hMt_ne

/-- Non-degenerate open-interval Picard--Lindelöf witness for `SolvesInstantonRSystem` around
`(x(1), t(1), r₀) = (π/2, 0, 1)` on `(1 - ε, 1 + ε) ⊆ (0, ∞)`. -/
theorem solvesInstantonRSystem_nonempty_witness :
    ∃ (ε : ℝ) (x t : ℝ → ℝ),
      0 < ε ∧ ε < 1 ∧ x 1 = Real.pi / 2 ∧ t 1 = 0 ∧
        SolvesInstantonRSystem x t (Ioo (1 - ε) (1 + ε)) := by
  let y₀ : ℝ × ℝ × ℝ := (Real.pi / 2, 0, 1)
  let f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun y ↦
    (-(y.2.2 / 2) * Real.exp (-y.2.1), 2 * instantonMassM y.1 y.2.1 / y.2.2, 1)
  have hx₁ : ContDiffAt ℝ 1 (fun y : ℝ × ℝ × ℝ ↦ y.1) y₀ := contDiffAt_fst
  have ht₁ : ContDiffAt ℝ 1 (fun y : ℝ × ℝ × ℝ ↦ y.2.1) y₀ := contDiffAt_fst.comp y₀ contDiffAt_snd
  have hr₁ : ContDiffAt ℝ 1 (fun y : ℝ × ℝ × ℝ ↦ y.2.2) y₀ := contDiffAt_snd.comp y₀ contDiffAt_snd
  have hM_cd : ContDiffAt ℝ 1 (fun y : ℝ × ℝ × ℝ ↦ instantonMassM y.1 y.2.1) y₀ := by
    rw [show (fun y : ℝ × ℝ × ℝ ↦ instantonMassM y.1 y.2.1) =
      fun y ↦ 1 - Real.exp y.2.1 * (1 - Real.cos y.1) from
      funext fun y ↦ instantonMassM_apply y.1 y.2.1]
    exact contDiffAt_const.sub ((Real.contDiff_exp.comp_contDiffAt y₀ ht₁).mul
      (contDiffAt_const.sub (Real.contDiff_cos.comp_contDiffAt y₀ hx₁)))
  have hf1 : ContDiffAt ℝ 1 (fun y : ℝ × ℝ × ℝ ↦ -(y.2.2 / 2) * Real.exp (-y.2.1)) y₀ :=
    (hr₁.div contDiffAt_const two_ne_zero).neg.mul (Real.contDiff_exp.comp_contDiffAt y₀ ht₁.neg)
  have hf2 : ContDiffAt ℝ 1 (fun y : ℝ × ℝ × ℝ ↦ 2 * instantonMassM y.1 y.2.1 / y.2.2) y₀ :=
    (contDiffAt_const.mul hM_cd).div hr₁ (by dsimp [y₀]; norm_num)
  have hf : ContDiffAt ℝ 1 f y₀ := hf1.prodMk (hf2.prodMk contDiffAt_const)
  obtain ⟨ε₀, α, hε₀, hα1, hαr, hαd⟩ :=
    autonomous_third_coord_ode (t₀ := 1) rfl (fun _ ↦ rfl) hf
  let ε := min ε₀ (1 / 2)
  have hε0 : 0 < ε := lt_min hε₀ (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let x : ℝ → ℝ := fun r ↦ (α r).1
  let t : ℝ → ℝ := fun r ↦ (α r).2.1
  refine ⟨ε, x, t, hε0, hε1, by dsimp [x]; rw [hα1], by dsimp [t]; rw [hα1], fun r hr ↦ ?_⟩
  have hr_sub : r ∈ Ioo (1 - ε₀) (1 + ε₀) :=
    Ioo_subset_Ioo (by linarith [min_le_left ε₀ (1 / 2)])
      (by linarith [min_le_left ε₀ (1 / 2)]) hr
  have hr_icc : r ∈ Icc (1 - ε₀) (1 + ε₀) := Ioo_subset_Icc_self hr_sub
  obtain ⟨hx_d, ht_d⟩ := hαd r hr_sub
  have hαr_r : (α r).2.2 = r := hαr r hr_icc
  dsimp [f] at hx_d ht_d
  rw [hαr_r] at hx_d ht_d
  exact ⟨hx_d, ht_d⟩

/-- Concrete open-interval Picard--Lindelöf witnesses for `SolvesInstantonEL` and
`SolvesInstantonRSystem`, together with a non-degenerate `SolvesInstantonHJ` witness on `M ≠ 0`. -/
theorem instanton_dynamics_witnesses :
    (∃ (ε : ℝ) (x v : ℝ → ℝ),
        0 < ε ∧ x 0 = Real.pi / 3 ∧ v 0 = 1 ∧ SolvesInstantonEL x v (Ioo (-ε) ε)) ∧
      (∃ (ε : ℝ) (x t : ℝ → ℝ),
        0 < ε ∧ ε < 1 ∧ x 1 = Real.pi / 2 ∧ t 1 = 0 ∧
          SolvesInstantonRSystem x t (Ioo (1 - ε) (1 + ε))) ∧
      SolvesInstantonHJ (fun x t ↦ x - t / 2) (fun _ _ ↦ 1) (fun _ _ ↦ -(1 / 2))
        {p : ℝ × ℝ | p.1 = 0} ∧
      instantonMassM 0 0 = 1 := by
  refine ⟨solvesInstantonEL_nonempty_witness, solvesInstantonRSystem_nonempty_witness, ?_,
    by simp [instantonMassM_apply]⟩
  intro ⟨x, t⟩ (hx : x = 0)
  subst hx
  refine ⟨?_, ?_, ?_⟩
  · exact ((hasDerivAt_id (0 : ℝ)).sub
      (hasDerivAt_const (0 : ℝ) (t / 2))).congr_deriv (by norm_num)
  · exact ((hasDerivAt_const t (0 : ℝ)).sub
      ((hasDerivAt_id t).div_const 2)).congr_deriv (by norm_num)
  · simp [instantonMassM_apply]; norm_num

end Papers.arxiv_2610_12653
