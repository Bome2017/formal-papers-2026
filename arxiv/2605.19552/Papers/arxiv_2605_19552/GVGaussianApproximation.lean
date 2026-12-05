module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Alexandrov, Albrecht Klemm, Boris
   Pioline, "Large Order Enumerative Geometry, Black Holes and Black Rings", arXiv:2605.19552
   (v3), https://arxiv.org/abs/2605.19552, DOI: https://doi.org/10.21468/SciPostPhys.21.5.118.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2605_19552.BlackHolesAndIndex
public import Papers.arxiv_2605_19552.ConifoldAndGVAsymptotics
public import Papers.arxiv_2605_19552.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian Approximation for Gopakumar–Vafa Invariants and Ensemble Saddle-Point Scaling

Formalizes Section 3.4 (`\label{sec-GV}`, `DTgrowthpap_v3.tex`) of `arXiv:2605.19552v3`
(*Large Order Enumerative Geometry, Black Holes and Black Rings*):
1. Gaussian ansatz `gvGaussianAnsatz` (`\eqref{GV-gauss-new}`), scale `gvGaussianXi`
   (`\eqref{xi-P}`), prefactor `gvGaussianP0` (`\eqref{valBC}`), and Stirling central binomial
   asymptotic (`\eqref{appBinCoef}`).
2. Gaussian saddle-point integral `gvGaussian_saddle_integral` (`\eqref{Om5D-intapp-new3}`),
   width inversion `gvGaussianInvAFromOm` (`\eqref{invAOm}`) and `gvGaussianInvAAsymp`
   (`\eqref{invA}`), and large-`d` asymptotics `gvGaussianInvAAsymp_isEquivalent`
   (`\eqref{asymp-Agsp}`).
3. Rescaled Gaussian approximation `gvGaussianApprox` (`\eqref{GV-gauss-new-res}`), global peak
   genus `gvGaussianGTop` and peak value `gvGaussianMaxVal` (`\eqref{gtop}`–`\eqref{GVtop}`).
4. Microscopic ensemble ratio scaling `ensemble_saddle_log_ratio_tendsto` and static `γ = 3/2`
   scaling `ensemble_saddle_log_ratio_static_tendsto` (`\eqref{2545}`–`\eqref{2550}`).

## Source correspondence

- `DTgrowthpap_v3.tex` (`arXiv:2605.19552v3`), §3.4: `\eqref{GV-gauss-new}`–`\eqref{GVtop}`.
-/

public section

namespace Papers.arxiv_2605_19552

open Asymptotics Filter MeasureTheory
open scoped Topology

section GaussianGVApproximation

private lemma eventually_log_mul_log_pos :
    ∀ᶠ d : ℝ in atTop, 0 < d ∧ 1 < Real.log d ∧ 0 < Real.log (d * Real.log d) := by
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with d hd
  have hd_pos : 0 < d := lt_trans (Real.exp_pos 1) hd
  have hlogd : 1 < Real.log d := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hd
  have h2 : 2 < d := lt_trans (lt_trans (by norm_num) Real.exp_one_gt_d9) hd
  exact ⟨hd_pos, hlogd, Real.log_pos (one_lt_mul (lt_trans one_lt_two h2).le hlogd)⟩

private lemma eventually_log_mul_log_ne_zero :
    ∀ᶠ d : ℝ in atTop, Real.log (d * Real.log d) ≠ 0 :=
  eventually_log_mul_log_pos.mono fun _ h ↦ h.2.2.ne'

/-- Gaussian ansatz for GV invariants at fixed degree `d`:
`𝒫(d, g) (ξ d log d)^{2g - 2} exp(C - A (g - B)²)` (`\eqref{GV-gauss-new}`). -/
@[expose] noncomputable def gvGaussianAnsatz (P xi A B C d g : ℝ) : ℝ :=
  P * (xi * d * Real.log d) ^ (2 * g - 2) * Real.exp (C - A * (g - B) ^ 2)

/-- Definitional unfolding of `gvGaussianAnsatz`. -/
theorem gvGaussianAnsatz_def (P xi A B C d g : ℝ) :
    gvGaussianAnsatz P xi A B C d g =
      P * (xi * d * Real.log d) ^ (2 * g - 2) * Real.exp (C - A * (g - B) ^ 2) := rfl

/-- Canonical Gaussian scale `ξ = 𝒱 / (4π²)` (`\eqref{xi-P}`). -/
@[expose] noncomputable def gvGaussianXi (V : ℝ) : ℝ := V / (4 * Real.pi ^ 2)

/-- Definitional unfolding of `gvGaussianXi`. -/
theorem gvGaussianXi_def (V : ℝ) : gvGaussianXi V = V / (4 * Real.pi ^ 2) := rfl

/-- Positivity of `gvGaussianXi V` when `0 < V`. -/
theorem gvGaussianXi_pos {V : ℝ} (hV : 0 < V) : 0 < gvGaussianXi V := by
  rw [gvGaussianXi_def]; positivity [Real.pi_pos]

/-- Leading large-`d` prefactor `𝒫₀(d, g) = (a_g / d) ξ^{2 - 2g}` (`\eqref{valBC}`). -/
@[expose] noncomputable def gvGaussianP0 (V : ℝ) (d g : ℕ) : ℝ :=
  (gvAsympCoeff V g / (d : ℝ)) * (gvGaussianXi V) ^ (2 - 2 * (g : ℤ))

/-- Definitional unfolding of `gvGaussianP0`. -/
theorem gvGaussianP0_def (V : ℝ) (d g : ℕ) :
    gvGaussianP0 V d g =
      (gvAsympCoeff V g / (d : ℝ)) * (gvGaussianXi V) ^ (2 - 2 * (g : ℤ)) := rfl

/-- Bernoulli representation `\eqref{xi-P}` of `𝒫₀(d, g)`:
`𝒫₀(d, g) = (1 / d) (|(2g - 1) B_{2g}| / (2g)!) (2π)^{2g - 2}`. -/
theorem gvGaussianP0_eq_bernoulli {V : ℝ} (hV : 0 < V) (d g : ℕ) :
    gvGaussianP0 V d g =
      (1 / (d : ℝ)) *
        (|((2 * (g : ℤ) - 1 : ℤ) : ℝ) * (bernoulli (2 * g) : ℝ)| / ((2 * g).factorial : ℝ)) *
        (2 * Real.pi) ^ (2 * (g : ℤ) - 2) := by
  rw [gvGaussianP0_def, gvAsympCoeff_def, gvGaussianXi_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hv4 : V / (4 * Real.pi ^ 2) ≠ 0 := div_ne_zero hV.ne' (by positivity [Real.pi_pos])
  have hpow : (V / (2 * Real.pi)) ^ (2 * (g : ℤ) - 2) *
      (V / (4 * Real.pi ^ 2)) ^ (2 - 2 * (g : ℤ)) = (2 * Real.pi) ^ (2 * (g : ℤ) - 2) := by
    rw [show (2 - 2 * (g : ℤ)) = -(2 * (g : ℤ) - 2) by ring, zpow_neg, ← div_eq_mul_inv,
      ← div_zpow]
    congr 1; field_simp; ring
  calc
    (|((2 * (g : ℤ) - 1 : ℤ) : ℝ) * (bernoulli (2 * g) : ℝ)| / ((2 * g).factorial : ℝ) *
        (V / (2 * Real.pi)) ^ (2 * (g : ℤ) - 2) / (d : ℝ)) *
        (V / (4 * Real.pi ^ 2)) ^ (2 - 2 * (g : ℤ))
      = (1 / (d : ℝ)) *
          (|((2 * (g : ℤ) - 1 : ℤ) : ℝ) * (bernoulli (2 * g) : ℝ)| / ((2 * g).factorial : ℝ)) *
          ((V / (2 * Real.pi)) ^ (2 * (g : ℤ) - 2) *
            (V / (4 * Real.pi ^ 2)) ^ (2 - 2 * (g : ℤ))) := by ring
    _ = _ := by rw [hpow]

/-- Exact match between `gvGaussianAnsatz` at `(A, B, C, 𝒫) = (0, 0, 2π 𝒱 d, 𝒫₀(d, g))` and the
fixed-genus leading asymptotic `gvLeadingAsymp V g d` (`\eqref{valBC}`). -/
theorem gvGaussianAnsatz_zero_eq_gvLeadingAsymp {V : ℝ} (hV : 0 < V) {d : ℕ} (hd : 2 ≤ d)
    (g : ℕ) :
    gvGaussianAnsatz (gvGaussianP0 V d g) (gvGaussianXi V) 0 0
      (2 * Real.pi * V * (d : ℝ)) (d : ℝ) (g : ℝ) = gvLeadingAsymp V g d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
  have hxi_pos : 0 < gvGaussianXi V := gvGaussianXi_pos hV
  rw [gvGaussianAnsatz_def, gvGaussianP0_def, gvLeadingAsymp_def]
  have hexp_eq : 2 * (g : ℝ) - 2 = ((2 * (g : ℤ) - 2 : ℤ) : ℝ) := by push_cast; rfl
  rw [hexp_eq, Real.rpow_intCast, mul_zpow, mul_zpow, zero_mul, sub_zero]
  have hxi_cancel : (gvGaussianXi V) ^ (2 - 2 * (g : ℤ)) *
      (gvGaussianXi V) ^ (2 * (g : ℤ) - 2) = 1 := by
    rw [← zpow_add₀ hxi_pos.ne', show (2 - 2 * (g : ℤ)) + (2 * (g : ℤ) - 2) = 0 by ring,
      zpow_zero]
  have hd_pow : (d : ℝ)⁻¹ * (d : ℝ) ^ (2 * (g : ℤ) - 2) = (d : ℝ) ^ (2 * (g : ℤ) - 3) := by
    rw [← zpow_neg_one, ← zpow_add₀ hd_pos.ne', show (-1 : ℤ) + (2 * (g : ℤ) - 2) =
      2 * (g : ℤ) - 3 by ring]
  calc
    gvAsympCoeff V g / (d : ℝ) * (gvGaussianXi V) ^ (2 - 2 * (g : ℤ)) *
        ((gvGaussianXi V) ^ (2 * (g : ℤ) - 2) * (d : ℝ) ^ (2 * (g : ℤ) - 2) *
          (Real.log (d : ℝ)) ^ (2 * (g : ℤ) - 2)) *
        Real.exp (2 * Real.pi * V * (d : ℝ))
      = gvAsympCoeff V g * ((d : ℝ)⁻¹ * (d : ℝ) ^ (2 * (g : ℤ) - 2)) *
          ((gvGaussianXi V) ^ (2 - 2 * (g : ℤ)) * (gvGaussianXi V) ^ (2 * (g : ℤ) - 2)) *
          (Real.log (d : ℝ)) ^ (2 * (g : ℤ) - 2) * Real.exp (2 * Real.pi * V * (d : ℝ)) := by
        rw [div_eq_mul_inv]; ring
    _ = _ := by rw [hd_pow, hxi_cancel, mul_one]

/-- Large-`g` estimate `\eqref{xi-P}`: `𝒫₀(d, g) ~ g / (π² d)` as `g → ∞`. -/
theorem gvGaussianP0_isEquivalent_atTop {V : ℝ} (hV : 0 < V) {d : ℕ} (hd : 0 < d) :
    gvGaussianP0 V d ~[atTop] fun g : ℕ ↦ (g : ℝ) / (Real.pi ^ 2 * (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hxi_pos : 0 < gvGaussianXi V := gvGaussianXi_pos hV
  have hbase := gvAsympCoeff_isEquivalent_atTop hV
  rw [Asymptotics.isEquivalent_iff_tendsto_one (eventually_atTop.mpr ⟨1, fun g hg ↦ by
    have hg0 : (0 : ℝ) < g := Nat.cast_pos.mpr hg
    positivity [Real.pi_pos]⟩)] at hbase ⊢
  refine hbase.congr' ?_
  filter_upwards [eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩] with g hg
  have hg0 : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  dsimp only [Pi.div_apply]; rw [gvGaussianP0_def]
  have hxi_cancel : (gvGaussianXi V) ^ (2 - 2 * (g : ℤ)) *
      (gvGaussianXi V) ^ (2 * (g : ℤ) - 2) = 1 := by
    rw [← zpow_add₀ hxi_pos.ne', show (2 - 2 * (g : ℤ)) + (2 * (g : ℤ) - 2) = 0 by ring, zpow_zero]
  rw [← gvGaussianXi_def]
  have hden1 : (g : ℝ) / Real.pi ^ 2 * (gvGaussianXi V) ^ (2 * (g : ℤ) - 2) ≠ 0 :=
    mul_ne_zero (div_ne_zero hg0.ne' (pow_ne_zero 2 Real.pi_ne_zero))
      (zpow_ne_zero _ hxi_pos.ne')
  have hden2 : (g : ℝ) / (Real.pi ^ 2 * (d : ℝ)) ≠ 0 :=
    div_ne_zero hg0.ne' (mul_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) hd_pos.ne')
  rw [div_eq_div_iff hden1 hden2]
  calc gvAsympCoeff V g * ((g : ℝ) / (Real.pi ^ 2 * (d : ℝ)))
      = gvAsympCoeff V g * ((g : ℝ) / (Real.pi ^ 2 * (d : ℝ))) *
          ((gvGaussianXi V) ^ (2 - 2 * (g : ℤ)) * (gvGaussianXi V) ^ (2 * (g : ℤ) - 2)) := by
        rw [hxi_cancel, mul_one]
    _ = gvAsympCoeff V g / (d : ℝ) * (gvGaussianXi V) ^ (2 - 2 * (g : ℤ)) *
          ((g : ℝ) / Real.pi ^ 2 * (gvGaussianXi V) ^ (2 * (g : ℤ) - 2)) := by
        field_simp [hd_pos.ne', Real.pi_ne_zero]

/-- Zero-spin 5D index `\eqref{Om5D-m0}`:
`Ω_{5D}(d, 0) = ∑_{g = 0}^{g_max(d)} C(2g+2, g+1) GV_d^{(g)}`. -/
theorem omega5D_zero_spin_eq (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) :
    omega5D gmax gv d 0 =
      ∑ g ∈ Finset.range (gmax d + 1), (Nat.choose (2 * g + 2) (g + 1) : ℤ) * gv d g := by
  rw [omega5D_def, ptShellSum_def]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hcond : (Int.natAbs 0 : ℤ) + (-1) ≤ (g : ℤ) := by omega
  have h1 : Int.toNat (2 * ((g : ℤ) - (-1))) = 2 * g + 2 := by omega
  have h2 : Int.toNat ((g : ℤ) - (-1) - 0) = g + 1 := by omega
  rw [ite_eq_left hcond, h1, h2, mul_comm]

/-- Factorial expression `C(2g + 2, g + 1) = (2g + 2)! / ((g + 1)!)²` (`\eqref{Om5D-m0}`). -/
theorem choose_two_mul_succ_eq_factorial (g : ℕ) :
    ((2 * g + 2).choose (g + 1) : ℝ) =
      ((2 * g + 2).factorial : ℝ) / ((g + 1).factorial : ℝ) ^ 2 := by
  have hle : g + 1 ≤ 2 * g + 2 := by omega
  have hsub : 2 * g + 2 - (g + 1) = g + 1 := by omega
  have hdvd : (g + 1).factorial * (2 * g + 2 - (g + 1)).factorial ∣ (2 * g + 2).factorial :=
    Nat.factorial_mul_factorial_dvd_factorial hle
  rw [Nat.choose_eq_factorial_div_factorial hle, Nat.cast_div hdvd (by positivity), hsub]
  push_cast; ring

private lemma factorial_isEquivalent_stirling :
    (fun g : ℕ ↦ (g.factorial : ℝ)) ~[atTop]
      fun g : ℕ ↦ Real.sqrt (2 * Real.pi * (g : ℝ)) * ((g : ℝ) / Real.exp 1) ^ g := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one (eventually_atTop.mpr ⟨1, fun g hg ↦ by
    have hg0 : (0 : ℝ) < g := Nat.cast_pos.mpr hg
    positivity [Real.pi_pos, Real.exp_pos 1]⟩)]
  have hst := Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (Real.sqrt Real.pi)
  rw [div_self (Real.sqrt_ne_zero'.mpr Real.pi_pos)] at hst
  refine hst.congr' ?_
  filter_upwards [eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩] with g _
  dsimp only [Pi.div_apply]
  rw [Stirling.stirlingSeq, show 2 * Real.pi * (g : ℝ) = Real.pi * (2 * (g : ℝ)) by ring,
    Real.sqrt_mul Real.pi_pos.le (2 * (g : ℝ)), div_div]; ring

/-- Central binomial asymptotic `\eqref{appBinCoef}`:
`C(2g + 2, g + 1) ~ 2^{2g + 2} / √(π g)` as `g → ∞`. -/
theorem centralBinom_succ_isEquivalent :
    (fun g : ℕ ↦ ((2 * g + 2).choose (g + 1) : ℝ)) ~[atTop]
      fun g : ℕ ↦ (2 : ℝ) ^ (2 * g + 2) / Real.sqrt (Real.pi * (g : ℝ)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one (eventually_atTop.mpr ⟨1, fun g hg ↦ by
    have hg0 : (0 : ℝ) < g := Nat.cast_pos.mpr hg
    positivity [Real.pi_pos]⟩)]
  have h1 := (Asymptotics.isEquivalent_iff_tendsto_one (eventually_atTop.mpr ⟨1, fun g hg ↦ by
    have hg0 : (0 : ℝ) < g := Nat.cast_pos.mpr hg
    positivity [Real.pi_pos, Real.exp_pos 1]⟩)).mp factorial_isEquivalent_stirling
  have h2 := (Asymptotics.isEquivalent_iff_tendsto_one (eventually_atTop.mpr ⟨1, fun g hg ↦ by
    have hg0 : (0 : ℝ) < g := Nat.cast_pos.mpr hg
    positivity [Real.pi_pos, Real.exp_pos 1]⟩)).mp two_mul_factorial_isEquivalent_stirling
  have hrat : Tendsto (fun g : ℕ ↦ ((2 * g + 1 : ℝ) / (2 * ((g : ℝ) + 1)))) atTop (𝓝 1) := by
    have hcon : (fun g : ℕ ↦ ((2 * g + 1 : ℝ) / (2 * ((g : ℝ) + 1)))) =ᶠ[atTop]
        fun g : ℕ ↦ 1 - (2 * ((g : ℝ) + 1))⁻¹ := by
      filter_upwards [eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩] with g hg
      have hg0 : (0 : ℝ) < g := Nat.cast_pos.mpr hg
      field_simp; ring
    exact (tendsto_congr' hcon).mpr (by
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
        ((tendsto_atTop_add_const_right atTop (1 : ℝ)
          (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop zero_lt_two)))
  have hcomb := (hrat.mul h2).div (h1.pow 2) (by norm_num)
  simp only [mul_one, one_pow, div_one] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩] with g hg
  have hg0 : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  dsimp only [Pi.div_apply]; rw [choose_two_mul_succ_eq_factorial]
  have hfac2g2 : ((2 * g + 2).factorial : ℝ) =
      (2 * (g : ℝ) + 2) * (2 * (g : ℝ) + 1) * ((2 * g).factorial : ℝ) := by
    rw [show 2 * g + 2 = (2 * g + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hfacg1 : ((g + 1).factorial : ℝ) = ((g : ℝ) + 1) * (g.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hsq_rt : Real.sqrt (2 * Real.pi * (g : ℝ)) ^ 2 = 2 * Real.pi * (g : ℝ) :=
    Real.sq_sqrt (by positivity [Real.pi_pos])
  have hpow2 : (2 * (g : ℝ) / Real.exp 1) ^ (2 * g) =
      (2 : ℝ) ^ (2 * g) * ((g : ℝ) / Real.exp 1) ^ (2 * g) := by
    rw [show 2 * (g : ℝ) / Real.exp 1 = 2 * ((g : ℝ) / Real.exp 1) by ring, mul_pow]
  have hpowg : (((g : ℝ) / Real.exp 1) ^ g) ^ 2 = ((g : ℝ) / Real.exp 1) ^ (2 * g) := by
    rw [← pow_mul, mul_comm]
  have h2pow : (2 : ℝ) ^ (2 * g + 2) = 4 * (2 : ℝ) ^ (2 * g) := by rw [pow_add]; ring
  rw [hfac2g2, hfacg1, hpow2, h2pow,
    div_pow (g.factorial : ℝ) (Real.sqrt (2 * Real.pi * (g : ℝ)) * ((g : ℝ) / Real.exp 1) ^ g),
    mul_pow (Real.sqrt (2 * Real.pi * (g : ℝ))) (((g : ℝ) / Real.exp 1) ^ g),
    mul_pow ((g : ℝ) + 1) (g.factorial : ℝ), hsq_rt, hpowg]
  have hgf : (g.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero g)
  have hexp : ((g : ℝ) / Real.exp 1) ^ (2 * g) ≠ 0 := by positivity [Real.exp_pos 1]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt_ne : Real.sqrt (Real.pi * (g : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity [Real.pi_pos])).ne'
  field_simp; rw [Real.sq_sqrt (by positivity [Real.pi_pos])]; ring

/-- Logarithmic scale `L(d) = log(2 ξ d log d) = log((𝒱 / (2π²)) d log d)`
(`\eqref{Om5D-intap-new}`). -/
@[expose] noncomputable def gvGaussianScaleL (V d : ℝ) : ℝ :=
  Real.log (2 * gvGaussianXi V * d * Real.log d)

/-- Definitional unfolding of `gvGaussianScaleL`. -/
theorem gvGaussianScaleL_def (V d : ℝ) :
    gvGaussianScaleL V d = Real.log (2 * gvGaussianXi V * d * Real.log d) := rfl

/-- Rescaled Gaussian width parameter `𝒜 = A / (log(2 ξ d log d))²` (`\eqref{rescaleA}`). -/
@[expose] noncomputable def gvGaussianCalA (V d A : ℝ) : ℝ :=
  A / (gvGaussianScaleL V d) ^ 2

/-- Definitional unfolding of `gvGaussianCalA`. -/
theorem gvGaussianCalA_def (V d A : ℝ) :
    gvGaussianCalA V d A = A / (gvGaussianScaleL V d) ^ 2 := rfl

/-- Saddle-point genus `g_sp = 𝒜⁻¹ / log(2 ξ d log d)` (`\eqref{gsp}`). -/
@[expose] noncomputable def gvGaussianSaddleG (V d calA : ℝ) : ℝ :=
  calA⁻¹ / gvGaussianScaleL V d

/-- Definitional unfolding of `gvGaussianSaddleG`. -/
theorem gvGaussianSaddleG_def (V d calA : ℝ) :
    gvGaussianSaddleG V d calA = calA⁻¹ / gvGaussianScaleL V d := rfl

/-- When `𝒜 = A / L²`, the saddle point simplifies to `g_sp = L / A`. -/
theorem gvGaussianSaddleG_of_calA {V d A : ℝ} (hL : gvGaussianScaleL V d ≠ 0) (hA : A ≠ 0) :
    gvGaussianSaddleG V d (gvGaussianCalA V d A) = gvGaussianScaleL V d / A := by
  rw [gvGaussianSaddleG_def, gvGaussianCalA_def]; field_simp

/-- Completed-square identity in the Gaussian exponent (`\eqref{Om5D-intap-new}`):
`-A g² + (2g - 2) L = 𝒜⁻¹ - 2 L - A (g - g_sp)²`. -/
theorem gvGaussian_complete_square {V d A : ℝ} (hL : gvGaussianScaleL V d ≠ 0) (hA : A ≠ 0)
    (g : ℝ) :
    -A * g ^ 2 + (2 * g - 2) * gvGaussianScaleL V d =
      (gvGaussianCalA V d A)⁻¹ - 2 * gvGaussianScaleL V d -
        A * (g - gvGaussianSaddleG V d (gvGaussianCalA V d A)) ^ 2 := by
  rw [gvGaussianSaddleG_of_calA hL hA, gvGaussianCalA_def]; field_simp; ring

/-- Saddle-point Gaussian integral evaluation `\eqref{Om5D-intapp-new3}`:
`∫_{-∞}^∞ (16 / √(π g_sp)) 𝒫(d, g_sp) exp(2π 𝒱 d - A g² + (2g - 2) L) dg
  = 4 𝒫(d, g_sp) exp(2π 𝒱 d + 𝒜⁻¹) / ((ξ d log d)² √L)`. -/
theorem gvGaussian_saddle_integral {V d A Psp : ℝ}
    (hxid_pos : 0 < gvGaussianXi V * d * Real.log d)
    (hL_pos : 0 < gvGaussianScaleL V d) (hA : 0 < A) :
    let calA := gvGaussianCalA V d A
    let gsp := gvGaussianSaddleG V d calA
    0 < gsp ∧
      (∫ g : ℝ, (16 / Real.sqrt (Real.pi * gsp)) * Psp *
          Real.exp (2 * Real.pi * V * d - A * g ^ 2 + (2 * g - 2) * gvGaussianScaleL V d)) =
        (4 * Psp * Real.exp (2 * Real.pi * V * d + calA⁻¹)) /
          ((gvGaussianXi V * d * Real.log d) ^ 2 * Real.sqrt (gvGaussianScaleL V d)) := by
  dsimp only
  have hL : gvGaussianScaleL V d ≠ 0 := hL_pos.ne'
  have hgsp_eq : gvGaussianSaddleG V d (gvGaussianCalA V d A) = gvGaussianScaleL V d / A :=
    gvGaussianSaddleG_of_calA hL hA.ne'
  have hgsp_pos : 0 < gvGaussianSaddleG V d (gvGaussianCalA V d A) := by
    rw [hgsp_eq]; exact div_pos hL_pos hA
  refine ⟨hgsp_pos, ?_⟩
  set calA := gvGaussianCalA V d A
  set gsp := gvGaussianSaddleG V d calA
  set L := gvGaussianScaleL V d
  have h1 : (fun g : ℝ ↦ (16 / Real.sqrt (Real.pi * gsp)) * Psp *
      Real.exp (2 * Real.pi * V * d - A * g ^ 2 + (2 * g - 2) * L)) =
      fun g : ℝ ↦ ((16 / Real.sqrt (Real.pi * gsp)) * Psp *
        Real.exp (2 * Real.pi * V * d + calA⁻¹ - 2 * L)) * Real.exp (-A * (g - gsp) ^ 2) := by
    ext g
    have hexp : 2 * Real.pi * V * d - A * g ^ 2 + (2 * g - 2) * L =
        (2 * Real.pi * V * d + calA⁻¹ - 2 * L) + (-A * (g - gsp) ^ 2) := by
      linarith [gvGaussian_complete_square hL hA.ne' g]
    rw [hexp, Real.exp_add]; ring
  rw [h1, MeasureTheory.integral_const_mul,
    integral_sub_right_eq_self (fun g : ℝ ↦ Real.exp (-A * g ^ 2)) gsp, integral_gaussian A]
  have harg_pos : 0 < 2 * gvGaussianXi V * d * Real.log d := by
    rw [show 2 * gvGaussianXi V * d * Real.log d = 2 * (gvGaussianXi V * d * Real.log d) by ring]
    exact mul_pos two_pos hxid_pos
  have hexpL : Real.exp L = 2 * gvGaussianXi V * d * Real.log d := Real.exp_log harg_pos
  have hexp_split : Real.exp (2 * Real.pi * V * d + calA⁻¹ - 2 * L) =
      Real.exp (2 * Real.pi * V * d + calA⁻¹) / (Real.exp L) ^ 2 := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, ← div_eq_mul_inv,
      show 2 * L = ((2 : ℕ) : ℝ) * L by norm_num, Real.exp_nat_mul]
  have hsqrt_ratio : Real.sqrt (Real.pi / A) / Real.sqrt (Real.pi * gsp) =
      (Real.sqrt L)⁻¹ := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
    have hAgsp : Real.sqrt A * Real.sqrt gsp = Real.sqrt L := by
      rw [← Real.sqrt_mul hA.le]; congr 1; rw [hgsp_eq, mul_div_cancel₀ _ hA.ne']
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hA_rt : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
    have hgsp_rt : Real.sqrt gsp ≠ 0 := (Real.sqrt_pos.mpr hgsp_pos).ne'
    have hL_rt : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
    rw [← hAgsp]; field_simp
  rw [hexp_split, hexpL]
  have harg_ne : gvGaussianXi V * d * Real.log d ≠ 0 := by
    intro hz; rw [show 2 * gvGaussianXi V * d * Real.log d =
      2 * (gvGaussianXi V * d * Real.log d) by ring, hz, mul_zero] at harg_pos
    exact lt_irrefl 0 harg_pos
  have hL_rt : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
  calc
    (16 / Real.sqrt (Real.pi * gsp)) * Psp *
        (Real.exp (2 * Real.pi * V * d + calA⁻¹) / (2 * gvGaussianXi V * d * Real.log d) ^ 2) *
        Real.sqrt (Real.pi / A)
      = 16 * Psp * Real.exp (2 * Real.pi * V * d + calA⁻¹) /
          (2 * gvGaussianXi V * d * Real.log d) ^ 2 *
          (Real.sqrt (Real.pi / A) / Real.sqrt (Real.pi * gsp)) := by ring
    _ = 16 * Psp * Real.exp (2 * Real.pi * V * d + calA⁻¹) /
          (2 * gvGaussianXi V * d * Real.log d) ^ 2 * (Real.sqrt L)⁻¹ := by rw [hsqrt_ratio]
    _ = _ := by field_simp; ring

/-- Expression `\eqref{invAOm}` for `𝒜⁻¹` in terms of `Ω_{5D}(d, 0)`:
`log Ω_{5D}(d, 0) - 2π 𝒱 d + 2 log(ξ d log d) + (1/2) log L - log(4 𝒫(d, g_sp))`. -/
@[expose] noncomputable def gvGaussianInvAFromOm (V d om0 Psp : ℝ) : ℝ :=
  Real.log om0 - 2 * Real.pi * V * d + 2 * Real.log (gvGaussianXi V * d * Real.log d) +
    (1 / 2 : ℝ) * Real.log (gvGaussianScaleL V d) - Real.log (4 * Psp)

/-- Definitional unfolding of `gvGaussianInvAFromOm`. -/
theorem gvGaussianInvAFromOm_def (V d om0 Psp : ℝ) :
    gvGaussianInvAFromOm V d om0 Psp =
      Real.log om0 - 2 * Real.pi * V * d + 2 * Real.log (gvGaussianXi V * d * Real.log d) +
        (1 / 2 : ℝ) * Real.log (gvGaussianScaleL V d) - Real.log (4 * Psp) := rfl

/-- Exact inversion of `\eqref{Om5D-intapp-new3}`: substituting the saddle-point value of
`Ω_{5D}(d, 0)` into `\eqref{invAOm}` recovers `𝒜⁻¹`. -/
theorem gvGaussianInvAFromOm_eq_of_saddleVal {V d invA Psp : ℝ}
    (hL_pos : 0 < gvGaussianScaleL V d) (hxid_pos : 0 < gvGaussianXi V * d * Real.log d)
    (hP_pos : 0 < Psp) :
    let om0 := (4 * Psp * Real.exp (2 * Real.pi * V * d + invA)) /
      ((gvGaussianXi V * d * Real.log d) ^ 2 * Real.sqrt (gvGaussianScaleL V d))
    gvGaussianInvAFromOm V d om0 Psp = invA := by
  dsimp only
  rw [gvGaussianInvAFromOm_def]
  have hnum_pos : 0 < 4 * Psp * Real.exp (2 * Real.pi * V * d + invA) := by positivity
  have hden_pos : 0 < (gvGaussianXi V * d * Real.log d) ^ 2 * Real.sqrt (gvGaussianScaleL V d) := by
    positivity
  rw [Real.log_div hnum_pos.ne' hden_pos.ne',
    Real.log_mul (by positivity : (4 * Psp) ≠ 0) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (pow_ne_zero 2 hxid_pos.ne') (Real.sqrt_pos.mpr hL_pos).ne',
    Real.log_pow, Real.sqrt_eq_rpow, Real.log_rpow hL_pos]
  push_cast; ring

/-- Asymptotic expression `\eqref{invA}` for `𝒜⁻¹(d)` obtained by substituting
`log Ω_{5D}(d, 0) ≈ b₀ d^{3/2} √(1 + 3 c₂ / (8 d)) + α log d + β` into `\eqref{invAOm}`. -/
@[expose] noncomputable def gvGaussianInvAAsymp (kappa c2 V alpha beta d Psp : ℝ) : ℝ :=
  staticB0 kappa * d ^ (3 / 2 : ℝ) * Real.sqrt (1 + 3 * c2 / (8 * d)) -
    2 * Real.pi * V * d + (alpha + 2) * Real.log d + 2 * Real.log (Real.log d) +
    (1 / 2 : ℝ) * Real.log (Real.log (V / (2 * Real.pi ^ 2) * d * Real.log d)) +
    beta - Real.log (64 * Real.pi ^ 4 / V ^ 2 * Psp)

/-- Definitional unfolding of `gvGaussianInvAAsymp`. -/
theorem gvGaussianInvAAsymp_def (kappa c2 V alpha beta d Psp : ℝ) :
    gvGaussianInvAAsymp kappa c2 V alpha beta d Psp =
      staticB0 kappa * d ^ (3 / 2 : ℝ) * Real.sqrt (1 + 3 * c2 / (8 * d)) -
        2 * Real.pi * V * d + (alpha + 2) * Real.log d + 2 * Real.log (Real.log d) +
        (1 / 2 : ℝ) * Real.log (Real.log (V / (2 * Real.pi ^ 2) * d * Real.log d)) +
        beta - Real.log (64 * Real.pi ^ 4 / V ^ 2 * Psp) := rfl

/-- Exact match between `\eqref{invAOm}` (with `log Ω_{5D}(d, 0)` set to the nonlinear static
entropy `\eqref{expOm5new}`) and `\eqref{invA}`. -/
theorem gvGaussianInvAFromOm_eq_invAAsymp {V d om0 Psp : ℝ} (kappa c2 alpha beta : ℝ)
    (hV : 0 < V) (hd : 1 < d) (hP : 0 < Psp)
    (hlog : Real.log om0 =
      staticB0 kappa * d ^ (3 / 2 : ℝ) * Real.sqrt (1 + 3 * c2 / (8 * d)) +
        alpha * Real.log d + beta) :
    gvGaussianInvAFromOm V d om0 Psp = gvGaussianInvAAsymp kappa c2 V alpha beta d Psp := by
  have hd_pos : 0 < d := lt_trans zero_lt_one hd
  have hlogd_pos : 0 < Real.log d := Real.log_pos hd
  have hxi_pos : 0 < gvGaussianXi V := gvGaussianXi_pos hV
  rw [gvGaussianInvAFromOm_def, gvGaussianInvAAsymp_def, hlog]
  have hL_eq : gvGaussianScaleL V d = Real.log (V / (2 * Real.pi ^ 2) * d * Real.log d) := by
    rw [gvGaussianScaleL_def, gvGaussianXi_def]; congr 1; field_simp; ring
  have hlog_xid : Real.log (gvGaussianXi V * d * Real.log d) =
      Real.log (gvGaussianXi V) + Real.log d + Real.log (Real.log d) := by
    rw [Real.log_mul (mul_pos hxi_pos hd_pos).ne' hlogd_pos.ne',
      Real.log_mul hxi_pos.ne' hd_pos.ne']
  have hlog_64 : Real.log (64 * Real.pi ^ 4 / V ^ 2 * Psp) =
      Real.log (4 * Psp) - 2 * Real.log (gvGaussianXi V) := by
    have h4P : 0 < 4 * Psp := by positivity
    have hxi2 : 0 < (gvGaussianXi V) ^ 2 := by positivity
    have hid : 64 * Real.pi ^ 4 / V ^ 2 * Psp = (4 * Psp) / (gvGaussianXi V) ^ 2 := by
      rw [gvGaussianXi_def]; field_simp; ring
    rw [hid, Real.log_div h4P.ne' hxi2.ne', Real.log_pow]; push_cast; ring
  rw [hL_eq, hlog_xid, hlog_64]; ring

private lemma tendsto_log_div_rpow_atTop {p : ℝ} (hp : 0 < p) :
    Tendsto (fun d : ℝ ↦ Real.log d / d ^ p) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero

private lemma tendsto_log_log_div_rpow_atTop {p : ℝ} (hp : 0 < p) :
    Tendsto (fun d : ℝ ↦ Real.log (Real.log d) / d ^ p) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_log_div_rpow_atTop hp) ?_ ?_
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with d hd
    have hd_pos : 0 < d := lt_of_lt_of_le (Real.exp_pos 1) hd
    have hlog1 : 1 ≤ Real.log d := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hd
    exact div_nonneg (Real.log_nonneg hlog1) (Real.rpow_pos_of_pos hd_pos p).le
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with d hd
    have hd_pos : 0 < d := lt_of_lt_of_le (Real.exp_pos 1) hd
    have hlog_pos : 0 < Real.log d := lt_of_lt_of_le zero_lt_one (by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hd)
    exact div_le_div_of_nonneg_right
      ((Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)) (Real.rpow_pos_of_pos hd_pos p).le

private lemma tendsto_log_const_mul_d_log_div_log_d_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun d : ℝ ↦ Real.log (c * d * Real.log d) / Real.log (d * Real.log d))
      atTop (𝓝 1) := by
  have hlim : Tendsto (fun d : ℝ ↦ Real.log (d * Real.log d)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop)
  have hcon : (fun d : ℝ ↦ Real.log (c * d * Real.log d) / Real.log (d * Real.log d)) =ᶠ[atTop]
      fun d : ℝ ↦ 1 + Real.log c / Real.log (d * Real.log d) := by
    filter_upwards [eventually_log_mul_log_pos] with d ⟨hd_pos, hlogd, hlogdl⟩
    have hdl : 0 < d * Real.log d := mul_pos hd_pos (lt_trans zero_lt_one hlogd)
    rw [show c * d * Real.log d = c * (d * Real.log d) by ring,
      Real.log_mul hc.ne' hdl.ne', add_div, div_self hlogdl.ne', add_comm]
  exact (tendsto_congr' hcon).mpr (by
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := Real.log c)).div_atTop hlim))

/-- Logarithmic scale equivalence `gvGaussianScaleL V d ~ log(d log d)` as `d → ∞`. -/
theorem gvGaussianScaleL_isEquivalent {V : ℝ} (hV : 0 < V) :
    gvGaussianScaleL V ~[atTop] fun d : ℝ ↦ Real.log (d * Real.log d) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one eventually_log_mul_log_ne_zero]
  exact (tendsto_log_const_mul_d_log_div_log_d_log (mul_pos two_pos (gvGaussianXi_pos hV))).congr'
    (Eventually.of_forall fun d ↦ by dsimp only [Pi.div_apply]; rw [gvGaussianScaleL_def])

/-- Large-`d` asymptotics `\eqref{asymp-Agsp}` for `𝒜⁻¹`, `A`, and `g_sp`:
when `𝒫(d, g_sp)` is polynomially bounded (`d^{-c₁} ≤ 𝒫 ≤ d^{c₂}`),
`𝒜⁻¹(d) ~ b₀ d^{3/2}`, `g_sp(d) ~ b₀ d^{3/2} / log(d log d)`, and
`A(d) ~ (log(d log d))² / (b₀ d^{3/2})`. -/
theorem gvGaussianInvAAsymp_isEquivalent {kappa V c₁ c₂ : ℝ} (hk : 0 < kappa) (hV : 0 < V)
    (c2 alpha beta : ℝ) {Psp : ℝ → ℝ}
    (hP : ∀ᶠ d : ℝ in atTop, d ^ (-c₁) ≤ Psp d ∧ Psp d ≤ d ^ c₂) :
    let invA := fun d : ℝ ↦ gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d)
    (invA ~[atTop] fun d : ℝ ↦ staticB0 kappa * d ^ (3 / 2 : ℝ)) ∧
      ((fun d : ℝ ↦ gvGaussianSaddleG V d (invA d)⁻¹) ~[atTop]
        fun d : ℝ ↦ staticB0 kappa * d ^ (3 / 2 : ℝ) / Real.log (d * Real.log d)) ∧
      ((fun d : ℝ ↦ (gvGaussianScaleL V d) ^ 2 / invA d) ~[atTop]
        fun d : ℝ ↦ (Real.log (d * Real.log d)) ^ 2 / (staticB0 kappa * d ^ (3 / 2 : ℝ))) := by
  dsimp only
  have hb0 : 0 < staticB0 kappa := by rw [staticB0_def]; positivity [Real.pi_pos]
  have hsqrt1 : Tendsto (fun d : ℝ ↦ Real.sqrt (1 + 3 * c2 / (8 * d))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun d : ℝ ↦ 1 + (3 * c2 / 8) * d⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := 3 * c2 / 8)).mul tendsto_inv_atTop_zero)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h0.sqrt
  have hlog32 : Tendsto (fun d : ℝ ↦ Real.log d / d ^ (3 / 2 : ℝ)) atTop (𝓝 0) :=
    tendsto_log_div_rpow_atTop (by norm_num)
  have hll32 : Tendsto (fun d : ℝ ↦ Real.log (Real.log d) / d ^ (3 / 2 : ℝ)) atTop (𝓝 0) :=
    tendsto_log_log_div_rpow_atTop (by norm_num)
  have hlll32 : Tendsto (fun d : ℝ ↦
      Real.log (Real.log (V / (2 * Real.pi ^ 2) * d * Real.log d)) / d ^ (3 / 2 : ℝ))
      atTop (𝓝 0) := by
    have hc : 0 < V / (2 * Real.pi ^ 2) := by positivity [Real.pi_pos]
    have hle_d : ∀ᶠ d : ℝ in atTop, V / (2 * Real.pi ^ 2) * Real.log d ≤ d := by
      filter_upwards [(tendsto_log_div_rpow_atTop zero_lt_one).eventually
        (eventually_le_nhds (inv_pos.mpr hc)), eventually_gt_atTop (0 : ℝ)] with d hd hd0
      rw [Real.rpow_one] at hd
      calc
        V / (2 * Real.pi ^ 2) * Real.log d = (V / (2 * Real.pi ^ 2)) * (Real.log d / d * d) := by
          field_simp
        _ ≤ (V / (2 * Real.pi ^ 2)) * ((V / (2 * Real.pi ^ 2))⁻¹ * d) := by gcongr
        _ = d := by field_simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((tendsto_const_nhds (x := Real.log 2)).div_atTop
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2))).add hll32) ?_ ?_
    · filter_upwards [eventually_gt_atTop
        (max (Real.exp 1) (Real.exp 1 / (V / (2 * Real.pi ^ 2))))] with d hd
      have hd1 : Real.exp 1 < d := lt_of_le_of_lt (le_max_left _ _) hd
      have hd_pos : 0 < d := lt_trans (Real.exp_pos 1) hd1
      have hlogd : 1 < Real.log d := by
        rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hd1
      have hcd : Real.exp 1 < V / (2 * Real.pi ^ 2) * d := by
        have hlt := (div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_right _ _) hd)
        linarith
      have harg : Real.exp 1 ≤ V / (2 * Real.pi ^ 2) * d * Real.log d := by
        nlinarith [Real.exp_pos 1]
      have hlog1 : 1 ≤ Real.log (V / (2 * Real.pi ^ 2) * d * Real.log d) := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) harg
      exact div_nonneg (Real.log_nonneg hlog1) (Real.rpow_pos_of_pos hd_pos _).le
    · filter_upwards [hle_d, eventually_log_mul_log_pos,
        eventually_gt_atTop ((V / (2 * Real.pi ^ 2))⁻¹ + 1)] with d hd_le ⟨hd_pos, hlogd, _⟩ hdc
      have harg_pos : 0 < V / (2 * Real.pi ^ 2) * d * Real.log d := by positivity
      have hcd1 : 1 < V / (2 * Real.pi ^ 2) * d := by
        have hlt := (inv_lt_iff_one_lt_mul₀ hc).mp (lt_trans (lt_add_one _) hdc)
        linarith
      have hlog_pos : 0 < Real.log (V / (2 * Real.pi ^ 2) * d * Real.log d) :=
        Real.log_pos (one_lt_mul hcd1.le hlogd)
      have harg_le : V / (2 * Real.pi ^ 2) * d * Real.log d ≤ d ^ 2 := by
        calc
          V / (2 * Real.pi ^ 2) * d * Real.log d = (V / (2 * Real.pi ^ 2) * Real.log d) * d := by
            ring
          _ ≤ d * d := mul_le_mul_of_nonneg_right hd_le hd_pos.le
          _ = d ^ 2 := by ring
      have hlog_le : Real.log (Real.log (V / (2 * Real.pi ^ 2) * d * Real.log d)) ≤
          Real.log 2 + Real.log (Real.log d) := by
        calc
          Real.log (Real.log (V / (2 * Real.pi ^ 2) * d * Real.log d))
            ≤ Real.log (Real.log (d ^ 2)) :=
              Real.log_le_log hlog_pos (Real.log_le_log harg_pos harg_le)
          _ = Real.log (2 * Real.log d) := by rw [Real.log_pow]; push_cast; rfl
          _ = Real.log 2 + Real.log (Real.log d) :=
              Real.log_mul two_ne_zero (lt_trans zero_lt_one hlogd).ne'
      rw [← add_div]
      exact div_le_div_of_nonneg_right hlog_le (by positivity)
  have hlogP32 : Tendsto (fun d : ℝ ↦ Real.log (64 * Real.pi ^ 4 / V ^ 2 * Psp d) /
      d ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
    have hc : 0 < 64 * Real.pi ^ 4 / V ^ 2 := by positivity [Real.pi_pos]
    let k0 : ℝ := Real.log (64 * Real.pi ^ 4 / V ^ 2)
    have hk0_lim : Tendsto (fun d : ℝ ↦ k0 / d ^ (3 / 2 : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := k0)).div_atTop
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2))
    have hlow : Tendsto (fun d : ℝ ↦ (k0 + (-c₁) * Real.log d) / d ^ (3 / 2 : ℝ))
        atTop (𝓝 0) := by
      have h := hk0_lim.add ((tendsto_const_nhds (x := -c₁)).mul hlog32)
      rw [mul_zero, add_zero] at h
      exact h.congr' (Eventually.of_forall fun d ↦ by ring)
    have hhigh : Tendsto (fun d : ℝ ↦ (k0 + c₂ * Real.log d) / d ^ (3 / 2 : ℝ))
        atTop (𝓝 0) := by
      have h := hk0_lim.add ((tendsto_const_nhds (x := c₂)).mul hlog32)
      rw [mul_zero, add_zero] at h
      exact h.congr' (Eventually.of_forall fun d ↦ by ring)
    have hbds : ∀ᶠ d : ℝ in atTop,
        (k0 + (-c₁) * Real.log d) / d ^ (3 / 2 : ℝ) ≤
          Real.log (64 * Real.pi ^ 4 / V ^ 2 * Psp d) / d ^ (3 / 2 : ℝ) ∧
        Real.log (64 * Real.pi ^ 4 / V ^ 2 * Psp d) / d ^ (3 / 2 : ℝ) ≤
          (k0 + c₂ * Real.log d) / d ^ (3 / 2 : ℝ) := by
      filter_upwards [hP, eventually_gt_atTop (0 : ℝ)] with d ⟨hP1, hP2⟩ hd
      have hP_pos : 0 < Psp d := lt_of_lt_of_le (Real.rpow_pos_of_pos hd _) hP1
      have h1 : (-c₁) * Real.log d ≤ Real.log (Psp d) := by
        rw [← Real.log_rpow hd]; exact Real.log_le_log (Real.rpow_pos_of_pos hd _) hP1
      have h2 : Real.log (Psp d) ≤ c₂ * Real.log d := by
        rw [← Real.log_rpow hd]; exact Real.log_le_log hP_pos hP2
      rw [Real.log_mul hc.ne' hP_pos.ne']
      exact ⟨div_le_div_of_nonneg_right (by dsimp [k0]; linarith) (by positivity),
        div_le_div_of_nonneg_right (by dsimp [k0]; linarith) (by positivity)⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
      (hbds.mono fun _ h ↦ h.1) (hbds.mono fun _ h ↦ h.2)
  have hinvA : (fun d : ℝ ↦ gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d)) ~[atTop]
      fun d : ℝ ↦ staticB0 kappa * d ^ (3 / 2 : ℝ) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one (eventually_gt_atTop (0 : ℝ) |>.mono fun d hd ↦
      (mul_pos hb0 (Real.rpow_pos_of_pos hd _)).ne')]
    have hratio : (fun d : ℝ ↦ gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d) /
        (staticB0 kappa * d ^ (3 / 2 : ℝ))) =ᶠ[atTop]
        fun d : ℝ ↦ Real.sqrt (1 + 3 * c2 / (8 * d)) -
          (2 * Real.pi * V / staticB0 kappa) * (d ^ (1 / 2 : ℝ))⁻¹ +
          ((alpha + 2) / staticB0 kappa) * (Real.log d / d ^ (3 / 2 : ℝ)) +
          (2 / staticB0 kappa) * (Real.log (Real.log d) / d ^ (3 / 2 : ℝ)) +
          ((1 / 2) / staticB0 kappa) *
            (Real.log (Real.log (V / (2 * Real.pi ^ 2) * d * Real.log d)) / d ^ (3 / 2 : ℝ)) +
          (beta / staticB0 kappa) * (d ^ (3 / 2 : ℝ))⁻¹ -
          (1 / staticB0 kappa) *
            (Real.log (64 * Real.pi ^ 4 / V ^ 2 * Psp d) / d ^ (3 / 2 : ℝ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
      have hd_split : d / d ^ (3 / 2 : ℝ) = (d ^ (1 / 2 : ℝ))⁻¹ := by
        nth_rw 1 [← Real.rpow_one d]; rw [← Real.rpow_sub hd, ← Real.rpow_neg hd.le]; norm_num
      rw [gvGaussianInvAAsymp_def]
      have hb0_ne : staticB0 kappa ≠ 0 := hb0.ne'
      have hd32_ne : d ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hd _).ne'
      calc
        (staticB0 kappa * d ^ (3 / 2 : ℝ) * Real.sqrt (1 + 3 * c2 / (8 * d)) -
            2 * Real.pi * V * d + (alpha + 2) * Real.log d + 2 * Real.log (Real.log d) +
            (1 / 2) * Real.log (Real.log (V / (2 * Real.pi ^ 2) * d * Real.log d)) +
            beta - Real.log (64 * Real.pi ^ 4 / V ^ 2 * Psp d)) /
            (staticB0 kappa * d ^ (3 / 2 : ℝ))
          = Real.sqrt (1 + 3 * c2 / (8 * d)) -
              (2 * Real.pi * V / staticB0 kappa) * (d / d ^ (3 / 2 : ℝ)) +
              ((alpha + 2) / staticB0 kappa) * (Real.log d / d ^ (3 / 2 : ℝ)) +
              (2 / staticB0 kappa) * (Real.log (Real.log d) / d ^ (3 / 2 : ℝ)) +
              ((1 / 2) / staticB0 kappa) *
                (Real.log (Real.log (V / (2 * Real.pi ^ 2) * d * Real.log d)) / d ^ (3 / 2 : ℝ)) +
              (beta / staticB0 kappa) * (d ^ (3 / 2 : ℝ))⁻¹ -
              (1 / staticB0 kappa) *
                (Real.log (64 * Real.pi ^ 4 / V ^ 2 * Psp d) / d ^ (3 / 2 : ℝ)) := by
            field_simp
        _ = _ := by rw [hd_split]
    have ht1 : Tendsto (fun d : ℝ ↦ (2 * Real.pi * V / staticB0 kappa) * (d ^ (1 / 2 : ℝ))⁻¹)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * Real.pi * V / staticB0 kappa)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)))
    have ht2 : Tendsto (fun d : ℝ ↦ ((alpha + 2) / staticB0 kappa) *
        (Real.log d / d ^ (3 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (alpha + 2) / staticB0 kappa)).mul hlog32
    have ht3 : Tendsto (fun d : ℝ ↦ (2 / staticB0 kappa) *
        (Real.log (Real.log d) / d ^ (3 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 / staticB0 kappa)).mul hll32
    have ht4 : Tendsto (fun d : ℝ ↦ ((1 / 2) / staticB0 kappa) *
        (Real.log (Real.log (V / (2 * Real.pi ^ 2) * d * Real.log d)) / d ^ (3 / 2 : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 / 2) / staticB0 kappa)).mul hlll32
    have ht5 : Tendsto (fun d : ℝ ↦ (beta / staticB0 kappa) * (d ^ (3 / 2 : ℝ))⁻¹)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := beta / staticB0 kappa)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)))
    have ht6 : Tendsto (fun d : ℝ ↦ (1 / staticB0 kappa) *
        (Real.log (64 * Real.pi ^ 4 / V ^ 2 * Psp d) / d ^ (3 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 1 / staticB0 kappa)).mul hlogP32
    exact (tendsto_congr' hratio).mpr (by
      simpa using (((((hsqrt1.sub ht1).add ht2).add ht3).add ht4).add ht5).sub ht6)
  have hinvA_lim : Tendsto (fun d : ℝ ↦ gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d) /
      (staticB0 kappa * d ^ (3 / 2 : ℝ))) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (eventually_gt_atTop (0 : ℝ) |>.mono fun d hd ↦
      (mul_pos hb0 (Real.rpow_pos_of_pos hd _)).ne')).mp hinvA
  have hL_lim : Tendsto (fun d : ℝ ↦ gvGaussianScaleL V d / Real.log (d * Real.log d))
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one eventually_log_mul_log_ne_zero).mp
      (gvGaussianScaleL_isEquivalent hV)
  refine ⟨hinvA, ?_, ?_⟩
  · rw [Asymptotics.isEquivalent_iff_tendsto_one (eventually_log_mul_log_pos.mono fun d h ↦ by
      have ⟨hd_pos, _, hlogdl⟩ := h; positivity)]
    have hc1 := hinvA_lim.div hL_lim one_ne_zero; rw [div_one] at hc1
    refine hc1.congr' ?_
    filter_upwards [eventually_log_mul_log_pos,
      hL_lim.eventually (eventually_ne_nhds one_ne_zero)] with d ⟨hd_pos, _, hlogdl⟩ hLq
    have hL_ne : gvGaussianScaleL V d ≠ 0 := fun hz ↦ hLq (by simp [hz])
    have hb0_ne := hb0.ne'; have hd32_ne := (Real.rpow_pos_of_pos hd_pos (3 / 2 : ℝ)).ne'
    have hlogdl_ne := hlogdl.ne'
    dsimp only [Pi.div_apply]; rw [gvGaussianSaddleG_def, inv_inv]
    field_simp
  · rw [Asymptotics.isEquivalent_iff_tendsto_one (eventually_log_mul_log_pos.mono fun d h ↦ by
      have ⟨hd_pos, _, hlogdl⟩ := h; positivity)]
    have hc2 := (hL_lim.pow 2).div hinvA_lim one_ne_zero; rw [one_pow, div_one] at hc2
    refine hc2.congr' ?_
    filter_upwards [eventually_log_mul_log_pos,
      hinvA_lim.eventually (eventually_ne_nhds one_ne_zero)] with d ⟨hd_pos, _, hlogdl⟩ hAq
    have hA_ne : gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d) ≠ 0 :=
      fun hz ↦ hAq (by simp [hz])
    have hb0_ne := hb0.ne'; have hd32_ne := (Real.rpow_pos_of_pos hd_pos (3 / 2 : ℝ)).ne'
    have hlogdl_ne := hlogdl.ne'
    dsimp only [Pi.div_apply]; field_simp

/-- Rescaled Gaussian approximation `\eqref{GV-gauss-new-res}` for `GV_d^{(g)}`:
`𝒫(d, g) ((𝒱 / (4π²)) d log d)^{2g - 2} exp(2π 𝒱 d - (log((𝒱 / (2π²)) d log d))² 𝒜 g²)`. -/
@[expose] noncomputable def gvGaussianApprox (P V calA d g : ℝ) : ℝ :=
  P * (gvGaussianXi V * d * Real.log d) ^ (2 * g - 2) *
    Real.exp (2 * Real.pi * V * d - (gvGaussianScaleL V d) ^ 2 * calA * g ^ 2)

/-- Definitional unfolding of `gvGaussianApprox`. -/
theorem gvGaussianApprox_def (P V calA d g : ℝ) :
    gvGaussianApprox P V calA d g =
      P * (gvGaussianXi V * d * Real.log d) ^ (2 * g - 2) *
        Real.exp (2 * Real.pi * V * d - (gvGaussianScaleL V d) ^ 2 * calA * g ^ 2) := rfl

/-- Exact match between `gvGaussianApprox` and `gvGaussianAnsatz` under `\eqref{rescaleA}`. -/
theorem gvGaussianApprox_eq_ansatz (P V calA d g : ℝ) :
    gvGaussianApprox P V calA d g =
      gvGaussianAnsatz P (gvGaussianXi V) ((gvGaussianScaleL V d) ^ 2 * calA) 0
        (2 * Real.pi * V * d) d g := by
  rw [gvGaussianApprox_def, gvGaussianAnsatz_def, sub_zero]

/-- Peak genus `g_top(d) = (log(ξ d log d) / (log(2ξ d log d))²) 𝒜⁻¹` (`\eqref{gtop}`). -/
@[expose] noncomputable def gvGaussianGTop (V d calA : ℝ) : ℝ :=
  Real.log (gvGaussianXi V * d * Real.log d) / (gvGaussianScaleL V d) ^ 2 * calA⁻¹

/-- Definitional unfolding of `gvGaussianGTop`. -/
theorem gvGaussianGTop_def (V d calA : ℝ) :
    gvGaussianGTop V d calA =
      Real.log (gvGaussianXi V * d * Real.log d) / (gvGaussianScaleL V d) ^ 2 * calA⁻¹ := rfl

/-- Peak value `\eqref{GVtop}` of the Gaussian GV approximation at `g = g_top(d)`:
`(𝒫 / (ξ d log d)²) exp(2π 𝒱 d + (log(ξ d log d) / log(2ξ d log d))² 𝒜⁻¹)`. -/
@[expose] noncomputable def gvGaussianMaxVal (V d calA Ptop : ℝ) : ℝ :=
  (Ptop / (gvGaussianXi V * d * Real.log d) ^ 2) *
    Real.exp (2 * Real.pi * V * d +
      (Real.log (gvGaussianXi V * d * Real.log d) / gvGaussianScaleL V d) ^ 2 * calA⁻¹)

/-- Definitional unfolding of `gvGaussianMaxVal`. -/
theorem gvGaussianMaxVal_def (V d calA Ptop : ℝ) :
    gvGaussianMaxVal V d calA Ptop =
      (Ptop / (gvGaussianXi V * d * Real.log d) ^ 2) *
        Real.exp (2 * Real.pi * V * d +
          (Real.log (gvGaussianXi V * d * Real.log d) / gvGaussianScaleL V d) ^ 2 * calA⁻¹) := rfl

private lemma gvGaussianApprox_completed_form {P V calA d g : ℝ}
    (hxid : 0 < gvGaussianXi V * d * Real.log d) (hL : gvGaussianScaleL V d ≠ 0)
    (hcalA : calA ≠ 0) :
    gvGaussianApprox P V calA d g =
      gvGaussianMaxVal V d calA P *
        Real.exp (-((gvGaussianScaleL V d) ^ 2 * calA * (g - gvGaussianGTop V d calA) ^ 2)) := by
  set x := gvGaussianXi V * d * Real.log d
  set ell := Real.log x
  set L := gvGaussianScaleL V d
  have hx_ne : x ≠ 0 := hxid.ne'
  have hrpow : x ^ (2 * g - 2) = (x ^ 2)⁻¹ * Real.exp (2 * g * ell) := by
    rw [show 2 * g - 2 = (-2 : ℝ) + 2 * g by ring, Real.rpow_add hxid,
      Real.rpow_neg hxid.le, Real.rpow_two, Real.rpow_def_of_pos hxid, mul_comm ell]
  have hcs : 2 * g * ell - L ^ 2 * calA * g ^ 2 =
      (ell / L) ^ 2 * calA⁻¹ - L ^ 2 * calA * (g - ell / L ^ 2 * calA⁻¹) ^ 2 := by
    field_simp; ring
  rw [gvGaussianApprox_def, gvGaussianMaxVal_def, gvGaussianGTop_def]
  change P * x ^ (2 * g - 2) * Real.exp (2 * Real.pi * V * d - L ^ 2 * calA * g ^ 2) =
    (P / x ^ 2) * Real.exp (2 * Real.pi * V * d + (ell / L) ^ 2 * calA⁻¹) *
      Real.exp (-(L ^ 2 * calA * (g - ell / L ^ 2 * calA⁻¹) ^ 2))
  rw [hrpow, mul_assoc P, mul_assoc (x ^ 2)⁻¹, ← Real.exp_add]
  have hexp1 : 2 * Real.pi * V * d + (ell / L) ^ 2 * calA⁻¹ +
      -(L ^ 2 * calA * (g - ell / L ^ 2 * calA⁻¹) ^ 2) =
      2 * g * ell + (2 * Real.pi * V * d - L ^ 2 * calA * g ^ 2) := by linarith [hcs]
  rw [← hexp1, Real.exp_add]; ring

/-- Exact evaluation of `gvGaussianApprox` at the peak genus `g_top(d)` (`\eqref{GVtop}`). -/
theorem gvGaussianApprox_at_gTop {P V calA d : ℝ}
    (hxid : 0 < gvGaussianXi V * d * Real.log d) (hL : gvGaussianScaleL V d ≠ 0)
    (hcalA : calA ≠ 0) :
    gvGaussianApprox P V calA d (gvGaussianGTop V d calA) = gvGaussianMaxVal V d calA P := by
  rw [gvGaussianApprox_completed_form hxid hL hcalA, sub_self]; simp

/-- Global Gaussian maximum theorem: for `P > 0`, `calA > 0`, and `L(d) ≠ 0`,
`gvGaussianApprox P V calA d g ≤ gvGaussianMaxVal V d calA P` with equality iff
`g = gvGaussianGTop V d calA`. -/
theorem gvGaussianApprox_le_maxVal {P V calA d : ℝ} (hP : 0 < P)
    (hxid : 0 < gvGaussianXi V * d * Real.log d) (hL : gvGaussianScaleL V d ≠ 0)
    (hcalA : 0 < calA) (g : ℝ) :
    gvGaussianApprox P V calA d g ≤ gvGaussianMaxVal V d calA P ∧
      (gvGaussianApprox P V calA d g = gvGaussianMaxVal V d calA P ↔
        g = gvGaussianGTop V d calA) := by
  rw [gvGaussianApprox_completed_form hxid hL hcalA.ne']
  have hmax_pos : 0 < gvGaussianMaxVal V d calA P := by rw [gvGaussianMaxVal_def]; positivity
  have hquad_nonneg : 0 ≤ (gvGaussianScaleL V d) ^ 2 * calA *
      (g - gvGaussianGTop V d calA) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · calc
      gvGaussianMaxVal V d calA P *
          Real.exp (-((gvGaussianScaleL V d) ^ 2 * calA * (g - gvGaussianGTop V d calA) ^ 2))
        ≤ gvGaussianMaxVal V d calA P * Real.exp 0 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hmax_pos.le
      _ = gvGaussianMaxVal V d calA P := by simp
  · constructor
    · intro heq
      have hexp1 : Real.exp (-((gvGaussianScaleL V d) ^ 2 * calA *
          (g - gvGaussianGTop V d calA) ^ 2)) = 1 :=
        mul_left_cancel₀ hmax_pos.ne' (heq.trans (mul_one _).symm)
      have harg0 : (gvGaussianScaleL V d) ^ 2 * calA * (g - gvGaussianGTop V d calA) ^ 2 = 0 := by
        have hlog0 := congrArg Real.log hexp1
        rw [Real.log_exp, Real.log_one] at hlog0; linarith
      have hsq0 : (g - gvGaussianGTop V d calA) ^ 2 = 0 := by
        rcases mul_eq_zero.mp harg0 with h1 | h2
        · exfalso; exact mul_ne_zero (pow_ne_zero 2 hL) hcalA.ne' h1
        · exact h2
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · intro hg; rw [hg, sub_self]; simp

/-- Large-`d` asymptotics `\eqref{gtop}`–`\eqref{GVtop}`:
`g_top(d) ~ b₀ d^{3/2} / log(d log d)` and `(1 / (b₀ d^{3/2})) log GV_d^{(g_top(d))} → 1`. -/
theorem gvGaussianGTop_and_maxVal_asymptotics {kappa V c₁ c₂ : ℝ} (hk : 0 < kappa) (hV : 0 < V)
    (c2 alpha beta : ℝ) {Psp Ptop : ℝ → ℝ}
    (hPsp : ∀ᶠ d : ℝ in atTop, d ^ (-c₁) ≤ Psp d ∧ Psp d ≤ d ^ c₂)
    (hPtop : ∀ᶠ d : ℝ in atTop, d ^ (-c₁) ≤ Ptop d ∧ Ptop d ≤ d ^ c₂) :
    let invA := fun d : ℝ ↦ gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d)
    ((fun d : ℝ ↦ gvGaussianGTop V d (invA d)⁻¹) ~[atTop]
      fun d : ℝ ↦ staticB0 kappa * d ^ (3 / 2 : ℝ) / Real.log (d * Real.log d)) ∧
      Tendsto (fun d : ℝ ↦
        Real.log (gvGaussianMaxVal V d (invA d)⁻¹ (Ptop d)) /
          (staticB0 kappa * d ^ (3 / 2 : ℝ))) atTop (𝓝 1) := by
  dsimp only
  have hb0 : 0 < staticB0 kappa := by rw [staticB0_def]; positivity [Real.pi_pos]
  obtain ⟨hinvA, _, _⟩ := gvGaussianInvAAsymp_isEquivalent hk hV c2 alpha beta hPsp
  have hlogdl_ne := eventually_log_mul_log_ne_zero
  have hL_lim : Tendsto (fun d : ℝ ↦ gvGaussianScaleL V d / Real.log (d * Real.log d))
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hlogdl_ne).mp (gvGaussianScaleL_isEquivalent hV)
  have hell_lim : Tendsto (fun d : ℝ ↦ Real.log (gvGaussianXi V * d * Real.log d) /
      Real.log (d * Real.log d)) atTop (𝓝 1) :=
    tendsto_log_const_mul_d_log_div_log_d_log (gvGaussianXi_pos hV)
  have hinvA_lim : Tendsto (fun d : ℝ ↦ gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d) /
      (staticB0 kappa * d ^ (3 / 2 : ℝ))) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (eventually_gt_atTop (0 : ℝ) |>.mono fun d hd ↦
      (mul_pos hb0 (Real.rpow_pos_of_pos hd _)).ne')).mp hinvA
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [hlogdl_ne, eventually_gt_atTop (0 : ℝ)] with d hdl hd
      positivity)]
    have hc1 := (hell_lim.div (hL_lim.pow 2) (by norm_num)).mul hinvA_lim
    norm_num at hc1
    refine hc1.congr' ?_
    filter_upwards [hlogdl_ne, eventually_gt_atTop (0 : ℝ)] with d _ _
    dsimp only [Pi.div_apply]; rw [gvGaussianGTop_def, inv_inv]; field_simp
  · have hlog32 : Tendsto (fun d : ℝ ↦ Real.log d / d ^ (3 / 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_log_div_rpow_atTop (by norm_num)
    have hll32 : Tendsto (fun d : ℝ ↦ Real.log (Real.log d) / d ^ (3 / 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_log_log_div_rpow_atTop (by norm_num)
    have hlogP : Tendsto (fun d : ℝ ↦ Real.log (Ptop d) / d ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
      have hlow : Tendsto (fun d : ℝ ↦ (-c₁ * Real.log d) / d ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := -c₁)).mul hlog32; rw [mul_zero] at h
        exact h.congr' (Eventually.of_forall fun _ ↦ (mul_div_assoc _ _ _).symm)
      have hhigh : Tendsto (fun d : ℝ ↦ (c₂ * Real.log d) / d ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := c₂)).mul hlog32; rw [mul_zero] at h
        exact h.congr' (Eventually.of_forall fun _ ↦ (mul_div_assoc _ _ _).symm)
      have hbds : ∀ᶠ d : ℝ in atTop,
          (-c₁ * Real.log d) / d ^ (3 / 2 : ℝ) ≤ Real.log (Ptop d) / d ^ (3 / 2 : ℝ) ∧
          Real.log (Ptop d) / d ^ (3 / 2 : ℝ) ≤ (c₂ * Real.log d) / d ^ (3 / 2 : ℝ) := by
        filter_upwards [hPtop, eventually_gt_atTop (0 : ℝ)] with d ⟨hP1, hP2⟩ hd
        have hP_pos : 0 < Ptop d := lt_of_lt_of_le (Real.rpow_pos_of_pos hd _) hP1
        have hden : 0 ≤ d ^ (3 / 2 : ℝ) := (Real.rpow_pos_of_pos hd _).le
        exact ⟨div_le_div_of_nonneg_right
            (by rw [← Real.log_rpow hd]; exact Real.log_le_log (Real.rpow_pos_of_pos hd _) hP1)
            hden,
          div_le_div_of_nonneg_right (by rw [← Real.log_rpow hd]; exact Real.log_le_log hP_pos hP2)
            hden⟩
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
        (hbds.mono fun _ h ↦ h.1) (hbds.mono fun _ h ↦ h.2)
    have hlogxid : Tendsto (fun d : ℝ ↦ Real.log (gvGaussianXi V * d * Real.log d) /
        d ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
      have hcon : (fun d : ℝ ↦ Real.log (gvGaussianXi V * d * Real.log d) /
          d ^ (3 / 2 : ℝ)) =ᶠ[atTop]
          fun d : ℝ ↦ Real.log (gvGaussianXi V) * (d ^ (3 / 2 : ℝ))⁻¹ +
            Real.log d / d ^ (3 / 2 : ℝ) + Real.log (Real.log d) / d ^ (3 / 2 : ℝ) := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with d hd
        have hd_pos : 0 < d := lt_trans zero_lt_one hd
        have hlogd : 0 < Real.log d := Real.log_pos hd
        rw [Real.log_mul (mul_pos (gvGaussianXi_pos hV) hd_pos).ne' hlogd.ne',
          Real.log_mul (gvGaussianXi_pos hV).ne' hd_pos.ne', add_div, add_div, div_eq_mul_inv]
      exact (tendsto_congr' hcon).mpr (by
        simpa using (((tendsto_const_nhds (x := Real.log (gvGaussianXi V))).mul
          (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)))).add
          hlog32).add hll32)
    have hlin : Tendsto (fun d : ℝ ↦ 2 * Real.pi * V * d / (staticB0 kappa * d ^ (3 / 2 : ℝ)))
        atTop (𝓝 0) := by
      have hcon : (fun d : ℝ ↦ 2 * Real.pi * V * d / (staticB0 kappa * d ^ (3 / 2 : ℝ))) =ᶠ[atTop]
          fun d : ℝ ↦ (2 * Real.pi * V / staticB0 kappa) * (d ^ (1 / 2 : ℝ))⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
        have hd_split : d / d ^ (3 / 2 : ℝ) = (d ^ (1 / 2 : ℝ))⁻¹ := by
          nth_rw 1 [← Real.rpow_one d]; rw [← Real.rpow_sub hd, ← Real.rpow_neg hd.le]; norm_num
        rw [mul_div_mul_comm, hd_split]
      exact (tendsto_congr' hcon).mpr (by
        simpa using (tendsto_const_nhds (x := 2 * Real.pi * V / staticB0 kappa)).mul
          (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))))
    have hquad_term : Tendsto (fun d : ℝ ↦
        (Real.log (gvGaussianXi V * d * Real.log d) / gvGaussianScaleL V d) ^ 2 *
          gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d) /
          (staticB0 kappa * d ^ (3 / 2 : ℝ))) atTop (𝓝 1) := by
      have hdiv1 : Tendsto (fun d : ℝ ↦
          Real.log (gvGaussianXi V * d * Real.log d) / gvGaussianScaleL V d) atTop (𝓝 1) := by
        have hd0 := hell_lim.div hL_lim one_ne_zero; rw [div_one] at hd0
        refine hd0.congr' (eventually_log_mul_log_ne_zero.mono fun d hdl ↦ ?_)
        dsimp only [Pi.div_apply]; field_simp
      have hmul1 := (hdiv1.pow 2).mul hinvA_lim; norm_num at hmul1
      exact hmul1.congr' (Eventually.of_forall fun _ ↦ (mul_div_assoc _ _ _).symm)
    have hcon : (fun d : ℝ ↦
        Real.log (gvGaussianMaxVal V d
          (gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d))⁻¹ (Ptop d)) /
          (staticB0 kappa * d ^ (3 / 2 : ℝ))) =ᶠ[atTop]
        fun d : ℝ ↦ (1 / staticB0 kappa) * (Real.log (Ptop d) / d ^ (3 / 2 : ℝ)) -
          (2 / staticB0 kappa) * (Real.log (gvGaussianXi V * d * Real.log d) / d ^ (3 / 2 : ℝ)) +
          2 * Real.pi * V * d / (staticB0 kappa * d ^ (3 / 2 : ℝ)) +
          (Real.log (gvGaussianXi V * d * Real.log d) / gvGaussianScaleL V d) ^ 2 *
            gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d) /
            (staticB0 kappa * d ^ (3 / 2 : ℝ)) := by
      filter_upwards [hPtop, eventually_gt_atTop (1 : ℝ)] with d ⟨hP1, _⟩ hd
      have hd_pos : 0 < d := lt_trans zero_lt_one hd
      have hP_pos : 0 < Ptop d := lt_of_lt_of_le (Real.rpow_pos_of_pos hd_pos _) hP1
      have hxid_pos : 0 < gvGaussianXi V * d * Real.log d :=
        mul_pos (mul_pos (gvGaussianXi_pos hV) hd_pos) (Real.log_pos hd)
      rw [gvGaussianMaxVal_def, Real.log_mul (div_pos hP_pos (pow_pos hxid_pos 2)).ne'
        (Real.exp_pos _).ne', Real.log_div hP_pos.ne' (pow_ne_zero 2 hxid_pos.ne'),
        Real.log_pow, Real.log_exp, inv_inv]
      push_cast
      have hb0_ne : staticB0 kappa ≠ 0 := hb0.ne'
      have hd32_ne : d ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
      field_simp; ring
    exact (tendsto_congr' hcon).mpr (by
      simpa using ((((tendsto_const_nhds (x := 1 / staticB0 kappa)).mul hlogP).sub
        ((tendsto_const_nhds (x := 2 / staticB0 kappa)).mul hlogxid)).add hlin).add hquad_term)

private lemma tendsto_log_div_log_of_isEquivalent_rpow {f : ℝ → ℝ} {c p : ℝ} (hc : 0 < c)
    (hf : f ~[atTop] fun d : ℝ ↦ c * d ^ p) :
    Tendsto (fun d : ℝ ↦ Real.log (f d) / Real.log d) atTop (𝓝 p) := by
  have h1 : Tendsto (fun d : ℝ ↦ f d / (c * d ^ p)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (eventually_gt_atTop (0 : ℝ) |>.mono fun d hd ↦
      (mul_pos hc (Real.rpow_pos_of_pos hd _)).ne')).mp hf
  have hpos : ∀ᶠ d : ℝ in atTop, 0 < f d / (c * d ^ p) :=
    h1.eventually (eventually_gt_nhds zero_lt_one)
  have hlog1 : Tendsto (fun d : ℝ ↦ Real.log (f d / (c * d ^ p))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  have hcon : (fun d : ℝ ↦ Real.log (f d) / Real.log d) =ᶠ[atTop]
      fun d : ℝ ↦ p + (Real.log (f d / (c * d ^ p)) + Real.log c) / Real.log d := by
    filter_upwards [hpos, eventually_gt_atTop (1 : ℝ)] with d hq hd
    have hd_pos : 0 < d := lt_trans zero_lt_one hd
    have hlogd : Real.log d ≠ 0 := (Real.log_pos hd).ne'
    have hcd_pos : 0 < c * d ^ p := mul_pos hc (Real.rpow_pos_of_pos hd_pos _)
    have hf_pos : 0 < f d := by
      have := mul_pos hq hcd_pos; rwa [div_mul_cancel₀ _ hcd_pos.ne'] at this
    rw [Real.log_div hf_pos.ne' hcd_pos.ne',
      Real.log_mul hc.ne' (Real.rpow_pos_of_pos hd_pos _).ne', Real.log_rpow hd_pos]
    field_simp [hlogd]; ring
  exact (tendsto_congr' hcon).mpr (by
    simpa using tendsto_const_nhds.add ((hlog1.add tendsto_const_nhds).div_atTop
      Real.tendsto_log_atTop))

/-- Saddle-point logarithmic scaling `log g_sp(d) / log d → 3 / 2`
(`\eqref{2545}`–`\eqref{2550}`). -/
theorem gvGaussianSaddleG_log_div_log_tendsto {kappa V c₁ c₂ : ℝ} (hk : 0 < kappa) (hV : 0 < V)
    (c2 alpha beta : ℝ) {Psp : ℝ → ℝ}
    (hPsp : ∀ᶠ d : ℝ in atTop, d ^ (-c₁) ≤ Psp d ∧ Psp d ≤ d ^ c₂) :
    let invA := fun d : ℝ ↦ gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d)
    Tendsto (fun d : ℝ ↦ Real.log (gvGaussianSaddleG V d (invA d)⁻¹) / Real.log d)
      atTop (𝓝 (3 / 2 : ℝ)) := by
  dsimp only
  have hb0 : 0 < staticB0 kappa := by rw [staticB0_def]; positivity [Real.pi_pos]
  obtain ⟨_, hgsp, _⟩ := gvGaussianInvAAsymp_isEquivalent hk hV c2 alpha beta hPsp
  have hlogdl_ne := eventually_log_mul_log_ne_zero
  have hgsp_lim : Tendsto (fun d : ℝ ↦
      gvGaussianSaddleG V d (gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d))⁻¹ /
        (staticB0 kappa * d ^ (3 / 2 : ℝ) / Real.log (d * Real.log d))) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (eventually_log_mul_log_pos.mono fun d h ↦ by
      have ⟨hd_pos, _, hlogdl⟩ := h; positivity)).mp hgsp
  have hpos : ∀ᶠ d : ℝ in atTop, 0 <
      gvGaussianSaddleG V d (gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d))⁻¹ /
        (staticB0 kappa * d ^ (3 / 2 : ℝ) / Real.log (d * Real.log d)) :=
    hgsp_lim.eventually (eventually_gt_nhds zero_lt_one)
  have hlog1 : Tendsto (fun d : ℝ ↦ Real.log (
      gvGaussianSaddleG V d (gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d))⁻¹ /
        (staticB0 kappa * d ^ (3 / 2 : ℝ) / Real.log (d * Real.log d)))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hgsp_lim
  have hloglog_div : Tendsto (fun d : ℝ ↦ Real.log (Real.log d) / Real.log d) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp Real.tendsto_log_atTop
  have hll_upper : Tendsto (fun d : ℝ ↦ (Real.log 2 + Real.log (Real.log d)) / Real.log d)
      atTop (𝓝 0) := by
    have hu := ((tendsto_const_nhds (x := Real.log 2)).div_atTop Real.tendsto_log_atTop).add
      hloglog_div
    rw [add_zero] at hu
    exact hu.congr' (Eventually.of_forall fun _ ↦ (add_div _ _ _).symm)
  have hll_div : Tendsto (fun d : ℝ ↦ Real.log (Real.log (d * Real.log d)) / Real.log d)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hll_upper ?_ ?_
    · filter_upwards [eventually_gt_atTop (Real.exp 1), eventually_log_mul_log_pos] with d hd
        ⟨_, hlogd, _⟩
      have hdl : Real.exp 1 ≤ d * Real.log d := by nlinarith [hd.le]
      exact div_nonneg (Real.log_nonneg (by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hdl))
        (lt_trans zero_lt_one hlogd).le
    · filter_upwards [eventually_log_mul_log_pos] with d ⟨hd_pos, hlogd, hlogdl⟩
      have hdl_pos : 0 < d * Real.log d := mul_pos hd_pos (lt_trans zero_lt_one hlogd)
      have hdl_le : d * Real.log d ≤ d ^ 2 := by
        calc d * Real.log d
            ≤ d * d := mul_le_mul_of_nonneg_left (Real.log_le_self hd_pos.le) hd_pos.le
          _ = d ^ 2 := by ring
      have hle : Real.log (Real.log (d * Real.log d)) ≤ Real.log 2 + Real.log (Real.log d) := by
        calc Real.log (Real.log (d * Real.log d)) ≤ Real.log (Real.log (d ^ 2)) :=
              Real.log_le_log hlogdl (Real.log_le_log hdl_pos hdl_le)
          _ = Real.log (2 * Real.log d) := by rw [Real.log_pow]; push_cast; rfl
          _ = Real.log 2 + Real.log (Real.log d) :=
              Real.log_mul two_ne_zero (lt_trans zero_lt_one hlogd).ne'
      exact div_le_div_of_nonneg_right hle (lt_trans zero_lt_one hlogd).le
  have hcon : (fun d : ℝ ↦ Real.log (
      gvGaussianSaddleG V d (gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d))⁻¹) /
      Real.log d) =ᶠ[atTop]
      fun d : ℝ ↦ (3 / 2 : ℝ) +
        (Real.log (gvGaussianSaddleG V d (gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d))⁻¹ /
          (staticB0 kappa * d ^ (3 / 2 : ℝ) / Real.log (d * Real.log d))) +
          Real.log (staticB0 kappa)) / Real.log d -
        Real.log (Real.log (d * Real.log d)) / Real.log d := by
    filter_upwards [hpos, eventually_log_mul_log_pos] with d hq ⟨hd_pos, hlogd, hlogdl_pos⟩
    have hden_pos : 0 < staticB0 kappa * d ^ (3 / 2 : ℝ) / Real.log (d * Real.log d) := by
      positivity
    have hgsp_pos : 0 < gvGaussianSaddleG V d
        (gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d))⁻¹ := by
      have := mul_pos hq hden_pos; rwa [div_mul_cancel₀ _ hden_pos.ne'] at this
    rw [Real.log_div hgsp_pos.ne' hden_pos.ne',
      Real.log_div (mul_pos hb0 (Real.rpow_pos_of_pos hd_pos _)).ne' hlogdl_pos.ne',
      Real.log_mul hb0.ne' (Real.rpow_pos_of_pos hd_pos _).ne', Real.log_rpow hd_pos]
    have hlogd_ne : Real.log d ≠ 0 := (lt_trans zero_lt_one hlogd).ne'
    field_simp; ring
  exact (tendsto_congr' hcon).mpr (by
    simpa using (tendsto_const_nhds.add ((hlog1.add tendsto_const_nhds).div_atTop
      Real.tendsto_log_atTop)).sub hll_div)

private lemma gsp_tendsto_atTop {kappa V c₁ c₂ : ℝ} (hk : 0 < kappa) (hV : 0 < V)
    (c2 alpha beta : ℝ) {Psp : ℝ → ℝ}
    (hPsp : ∀ᶠ d : ℝ in atTop, d ^ (-c₁) ≤ Psp d ∧ Psp d ≤ d ^ c₂) :
    Tendsto (fun d : ℝ ↦
      gvGaussianSaddleG V d (gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d))⁻¹)
      atTop atTop := by
  have hb0 : 0 < staticB0 kappa := by rw [staticB0_def]; positivity [Real.pi_pos]
  obtain ⟨_, hgsp_eqv, _⟩ := gvGaussianInvAAsymp_isEquivalent hk hV c2 alpha beta hPsp
  have hgsp_lim : Tendsto (fun d : ℝ ↦
      gvGaussianSaddleG V d (gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d))⁻¹ /
        (staticB0 kappa * d ^ (3 / 2 : ℝ) / Real.log (d * Real.log d))) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (eventually_log_mul_log_pos.mono fun d h ↦ by
      have ⟨hd_pos, _, hlogdl⟩ := h; positivity)).mp hgsp_eqv
  have hgsp_log := gvGaussianSaddleG_log_div_log_tendsto hk hV c2 alpha beta hPsp
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_log_mul_log_pos,
    hgsp_lim.eventually (eventually_gt_nhds zero_lt_one),
    hgsp_log.eventually (eventually_gt_nhds (by norm_num : (1 : ℝ) < 3 / 2))] with d
    ⟨hd_pos, hlogd, hlogdl⟩ hq hlg
  have hden_pos : 0 < staticB0 kappa * d ^ (3 / 2 : ℝ) / Real.log (d * Real.log d) := by positivity
  have hgsp_pos : 0 < gvGaussianSaddleG V d
      (gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d))⁻¹ := by
    have := mul_pos hq hden_pos; rwa [div_mul_cancel₀ _ hden_pos.ne'] at this
  have hlt_log := (lt_div_iff₀ (lt_trans zero_lt_one hlogd)).mp hlg
  rw [one_mul] at hlt_log
  exact (Real.log_lt_log_iff hd_pos hgsp_pos).mp hlt_log |>.le

private lemma hm_div_gsp_tendsto_zero {kappa V c₁ c₂ c gamma : ℝ} (hk : 0 < kappa) (hV : 0 < V)
    (hc : 0 < c) (hgamma : 0 < gamma) (c2 alpha beta : ℝ) {Psp m : ℝ → ℝ}
    (hPsp : ∀ᶠ d : ℝ in atTop, d ^ (-c₁) ≤ Psp d ∧ Psp d ≤ d ^ c₂)
    (hm : m ~[atTop] fun d : ℝ ↦ c * d ^ (3 / 2 - gamma)) :
    Tendsto (fun d : ℝ ↦
      m d / gvGaussianSaddleG V d (gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d))⁻¹)
      atTop (𝓝 0) := by
  have hb0 : 0 < staticB0 kappa := by rw [staticB0_def]; positivity [Real.pi_pos]
  obtain ⟨_, hgsp_eqv, _⟩ := gvGaussianInvAAsymp_isEquivalent hk hV c2 alpha beta hPsp
  have hgsp_lim : Tendsto (fun d : ℝ ↦
      gvGaussianSaddleG V d (gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d))⁻¹ /
        (staticB0 kappa * d ^ (3 / 2 : ℝ) / Real.log (d * Real.log d))) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (eventually_log_mul_log_pos.mono fun d h ↦ by
      have ⟨hd_pos, _, hlogdl⟩ := h; positivity)).mp hgsp_eqv
  have hm_lim : Tendsto (fun d : ℝ ↦ m d / (c * d ^ (3 / 2 - gamma))) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (eventually_gt_atTop (0 : ℝ) |>.mono fun d hd ↦
      (mul_pos hc (Real.rpow_pos_of_pos hd _)).ne')).mp hm
  have hlog_div : Tendsto (fun d : ℝ ↦ Real.log (d * Real.log d) / d ^ gamma) atTop (𝓝 0) := by
    have hcon : (fun d : ℝ ↦ Real.log (d * Real.log d) / d ^ gamma) =ᶠ[atTop]
        fun d : ℝ ↦ Real.log d / d ^ gamma + Real.log (Real.log d) / d ^ gamma := by
      filter_upwards [eventually_log_mul_log_pos] with d ⟨hd_pos, hlogd, _⟩
      rw [Real.log_mul hd_pos.ne' (lt_trans zero_lt_one hlogd).ne', add_div]
    exact (tendsto_congr' hcon).mpr (by
      simpa using (tendsto_log_div_rpow_atTop hgamma).add (tendsto_log_log_div_rpow_atTop hgamma))
  have hlim0 := (((tendsto_const_nhds (x := c / staticB0 kappa)).mul hlog_div).mul hm_lim).div
    hgsp_lim one_ne_zero
  simp only [mul_zero, zero_mul, zero_div] at hlim0
  refine hlim0.congr' ?_
  filter_upwards [eventually_log_mul_log_pos,
    hgsp_lim.eventually (eventually_gt_nhds zero_lt_one)] with d ⟨hd_pos, _, hlogdl⟩ hq
  dsimp only [Pi.div_apply]
  have hden_pos : 0 < staticB0 kappa * d ^ (3 / 2 : ℝ) / Real.log (d * Real.log d) := by positivity
  have hgsp_ne : gvGaussianSaddleG V d
      (gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d))⁻¹ ≠ 0 := by
    have := mul_pos hq hden_pos; rw [div_mul_cancel₀ _ hden_pos.ne'] at this; exact this.ne'
  have hrpow : d ^ (3 / 2 : ℝ) = d ^ gamma * d ^ (3 / 2 - gamma) := by
    rw [← Real.rpow_add hd_pos]; congr 1; ring
  have hc_ne := hc.ne'; have hb0_ne := hb0.ne'; have hlogdl_ne := hlogdl.ne'
  have hd_g := (Real.rpow_pos_of_pos hd_pos gamma).ne'
  have hd_32g := (Real.rpow_pos_of_pos hd_pos (3 / 2 - gamma)).ne'
  rw [hrpow]
  field_simp

/-- Microscopic ensemble relation `\eqref{2545}`–`\eqref{2550}`: when `m(d) ~ c d^{3/2 - γ}`
(`c > 0`), `(log m(d) - log g_sp(d)) / log d → -γ`, and in the scaling spin regime
`0 < γ < 3 / 2` the continuous ensemble ratio `ensembleRatioReal (g_sp d) (m d)` satisfies
`log (ensembleRatioReal (g_sp d) (m d)) / log d → -γ`. -/
theorem ensemble_saddle_log_ratio_tendsto {kappa V c₁ c₂ c gamma : ℝ} (hk : 0 < kappa)
    (hV : 0 < V) (hc : 0 < c) (c2 alpha beta : ℝ) {Psp m : ℝ → ℝ}
    (hPsp : ∀ᶠ d : ℝ in atTop, d ^ (-c₁) ≤ Psp d ∧ Psp d ≤ d ^ c₂)
    (hm : m ~[atTop] fun d : ℝ ↦ c * d ^ (3 / 2 - gamma)) :
    let gsp := fun d : ℝ ↦
      gvGaussianSaddleG V d (gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d))⁻¹
    Tendsto (fun d : ℝ ↦ (Real.log (m d) - Real.log (gsp d)) / Real.log d) atTop (𝓝 (-gamma)) ∧
      (0 < gamma → gamma < 3 / 2 →
        Tendsto (fun d : ℝ ↦ Real.log (ensembleRatioReal (gsp d) (m d)) / Real.log d)
          atTop (𝓝 (-gamma))) := by
  dsimp only
  set gsp := fun d : ℝ ↦
    gvGaussianSaddleG V d (gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d))⁻¹
  have hm_log := tendsto_log_div_log_of_isEquivalent_rpow hc hm
  have hgsp_log := gvGaussianSaddleG_log_div_log_tendsto hk hV c2 alpha beta hPsp
  have hdiff : Tendsto (fun d : ℝ ↦ (Real.log (m d) - Real.log (gsp d)) / Real.log d)
      atTop (𝓝 (-gamma)) := by
    have hsub := hm_log.sub hgsp_log
    rw [show (3 / 2 - gamma) - (3 / 2 : ℝ) = -gamma by ring] at hsub
    exact hsub.congr' (Eventually.of_forall fun _ ↦ (sub_div _ _ _).symm)
  refine ⟨hdiff, fun hgamma hgamma_lt ↦ ?_⟩
  have hgsp_inf : Tendsto gsp atTop atTop := gsp_tendsto_atTop hk hV c2 alpha beta hPsp
  have hm_lim : Tendsto (fun d : ℝ ↦ m d / (c * d ^ (3 / 2 - gamma))) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (eventually_gt_atTop (0 : ℝ) |>.mono fun d hd ↦
      (mul_pos hc (Real.rpow_pos_of_pos hd _)).ne')).mp hm
  have hm_inf : Tendsto m atTop atTop := by
    have hc_inf : Tendsto (fun d : ℝ ↦ (c / 2) * d ^ (3 / 2 - gamma)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hgamma_lt)).const_mul_atTop (by positivity)
    refine tendsto_atTop_mono' atTop ?_ hc_inf
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hm_lim.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with d hd hq
    have hcd : 0 < c * d ^ (3 / 2 - gamma) := mul_pos hc (Real.rpow_pos_of_pos hd _)
    have := (lt_div_iff₀ hcd).mp hq
    linarith
  have hm_div_gsp := hm_div_gsp_tendsto_zero hk hV hc hgamma c2 alpha beta hPsp hm
  have hm1 : Tendsto (fun d : ℝ ↦ 1 + (m d)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hm_inf)
  have hg1 : Tendsto (fun d : ℝ ↦ 1 + (3 / 2 : ℝ) * (gsp d)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := (3 / 2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hgsp_inf))
  have hd2 : Tendsto (fun d : ℝ ↦ 1 + m d / gsp d + 2 * (gsp d)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add hm_div_gsp).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hgsp_inf))
  have hd3 : Tendsto (fun d : ℝ ↦ 1 + m d / gsp d + 3 * (gsp d)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add hm_div_gsp).add
      ((tendsto_const_nhds (x := (3 : ℝ))).mul (tendsto_inv_atTop_zero.comp hgsp_inf))
  have hrat1 : Tendsto (fun d : ℝ ↦ ensembleRatioReal (gsp d) (m d) / (4 * (m d / gsp d)))
      atTop (𝓝 1) := by
    have hcomb := (hm1.mul hg1).div (hd2.mul hd3) (by norm_num)
    simp only [mul_one, div_one] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hm_inf.eventually (eventually_gt_atTop (0 : ℝ)),
      hgsp_inf.eventually (eventually_gt_atTop (0 : ℝ))] with d hm_pos hg_pos
    dsimp only [Pi.div_apply]; rw [ensembleRatioReal_def]
    have hm_ne := hm_pos.ne'; have hg_ne := hg_pos.ne'
    have hd2_ne : gsp d + m d + 2 ≠ 0 := by linarith
    have hd3_ne : gsp d + m d + 3 ≠ 0 := by linarith
    field_simp; ring
  have hlog_rat : Tendsto (fun d : ℝ ↦
      Real.log (ensembleRatioReal (gsp d) (m d) / (4 * (m d / gsp d)))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hrat1
  have hcon : (fun d : ℝ ↦ Real.log (ensembleRatioReal (gsp d) (m d)) / Real.log d) =ᶠ[atTop]
      fun d : ℝ ↦ (Real.log (ensembleRatioReal (gsp d) (m d) / (4 * (m d / gsp d))) +
        Real.log 4) / Real.log d + (Real.log (m d) - Real.log (gsp d)) / Real.log d := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      hm_inf.eventually (eventually_gt_atTop (0 : ℝ)),
      hgsp_inf.eventually (eventually_gt_atTop (0 : ℝ)),
      hrat1.eventually (eventually_gt_nhds zero_lt_one)] with d hd hm_pos hg_pos hq
    have h4mg : 0 < 4 * (m d / gsp d) := by positivity
    have hR_pos : 0 < ensembleRatioReal (gsp d) (m d) := by
      have := mul_pos hq h4mg; rwa [div_mul_cancel₀ _ h4mg.ne'] at this
    rw [Real.log_div hR_pos.ne' h4mg.ne', Real.log_mul (by norm_num) (div_pos hm_pos hg_pos).ne',
      Real.log_div hm_pos.ne' hg_pos.ne', ← add_div]
    congr 1; ring
  exact (tendsto_congr' hcon).mpr (by
    simpa using ((hlog_rat.add tendsto_const_nhds).div_atTop Real.tendsto_log_atTop).add hdiff)

/-- Static / fixed-spin microscopic ensemble relation (`γ = 3 / 2`, `DTgrowthpap_v1.tex:1986`,
`\eqref{2549}`): for any fixed spin `m₀ > -1` (in particular `m₀ = 0`),
`log (ensembleRatioReal (g_sp d) m₀) / log d → -3 / 2`. -/
theorem ensemble_saddle_log_ratio_static_tendsto {kappa V c₁ c₂ m₀ : ℝ} (hk : 0 < kappa)
    (hV : 0 < V) (hm₀ : -1 < m₀) (c2 alpha beta : ℝ) {Psp : ℝ → ℝ}
    (hPsp : ∀ᶠ d : ℝ in atTop, d ^ (-c₁) ≤ Psp d ∧ Psp d ≤ d ^ c₂) :
    let gsp := fun d : ℝ ↦
      gvGaussianSaddleG V d (gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d))⁻¹
    Tendsto (fun d : ℝ ↦ Real.log (ensembleRatioReal (gsp d) m₀) / Real.log d)
      atTop (𝓝 (-3 / 2 : ℝ)) := by
  dsimp only
  set gsp := fun d : ℝ ↦
    gvGaussianSaddleG V d (gvGaussianInvAAsymp kappa c2 V alpha beta d (Psp d))⁻¹
  have hgsp_inf : Tendsto gsp atTop atTop := gsp_tendsto_atTop hk hV c2 alpha beta hPsp
  have hgsp_log := gvGaussianSaddleG_log_div_log_tendsto hk hV c2 alpha beta hPsp
  have hm1_pos : 0 < m₀ + 1 := by linarith
  have hg1 : Tendsto (fun d : ℝ ↦ 1 + (3 / 2 : ℝ) * (gsp d)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := (3 / 2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hgsp_inf))
  have hd2 : Tendsto (fun d : ℝ ↦ 1 + (m₀ + 2) * (gsp d)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := m₀ + 2)).mul (tendsto_inv_atTop_zero.comp hgsp_inf))
  have hd3 : Tendsto (fun d : ℝ ↦ 1 + (m₀ + 3) * (gsp d)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := m₀ + 3)).mul (tendsto_inv_atTop_zero.comp hgsp_inf))
  have hrat1 : Tendsto (fun d : ℝ ↦ ensembleRatioReal (gsp d) m₀ / (4 * (m₀ + 1) / gsp d))
      atTop (𝓝 1) := by
    have hcomb := hg1.div (hd2.mul hd3) (by norm_num)
    simp only [mul_one, div_one] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hgsp_inf.eventually (eventually_gt_atTop (max 0 (-m₀)))] with d hg
    have hg_pos : 0 < gsp d := lt_of_le_of_lt (le_max_left _ _) hg
    have hgm : -m₀ < gsp d := lt_of_le_of_lt (le_max_right _ _) hg
    dsimp only [Pi.div_apply]; rw [ensembleRatioReal_def]
    have hg_ne := hg_pos.ne'
    have hm1_ne := hm1_pos.ne'
    have hd2_ne : gsp d + m₀ + 2 ≠ 0 := by linarith
    have hd3_ne : gsp d + m₀ + 3 ≠ 0 := by linarith
    rw [show 1 + (3 / 2 : ℝ) * (gsp d)⁻¹ = (gsp d + 3 / 2) / gsp d by field_simp,
      show 1 + (m₀ + 2) * (gsp d)⁻¹ = (gsp d + m₀ + 2) / gsp d by field_simp; ring,
      show 1 + (m₀ + 3) * (gsp d)⁻¹ = (gsp d + m₀ + 3) / gsp d by field_simp; ring]
    field_simp; ring
  have hlog_rat : Tendsto (fun d : ℝ ↦
      Real.log (ensembleRatioReal (gsp d) m₀ / (4 * (m₀ + 1) / gsp d))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hrat1
  have hcon : (fun d : ℝ ↦ Real.log (ensembleRatioReal (gsp d) m₀) / Real.log d) =ᶠ[atTop]
      fun d : ℝ ↦ (Real.log (ensembleRatioReal (gsp d) m₀ / (4 * (m₀ + 1) / gsp d)) +
        Real.log (4 * (m₀ + 1))) / Real.log d - Real.log (gsp d) / Real.log d := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      hgsp_inf.eventually (eventually_gt_atTop (0 : ℝ)),
      hrat1.eventually (eventually_gt_nhds zero_lt_one)] with d hd hg_pos hq
    have h4m : 0 < 4 * (m₀ + 1) / gsp d := by positivity
    have hR_pos : 0 < ensembleRatioReal (gsp d) m₀ := by
      have := mul_pos hq h4m; rwa [div_mul_cancel₀ _ h4m.ne'] at this
    rw [Real.log_div hR_pos.ne' h4m.ne', Real.log_div (by positivity) hg_pos.ne', ← sub_div]
    congr 1; ring
  exact (tendsto_congr' hcon).mpr (by
    simpa [show (0 : ℝ) - 3 / 2 = -3 / 2 by ring] using
      ((hlog_rat.add tendsto_const_nhds).div_atTop Real.tendsto_log_atTop).sub hgsp_log)

end GaussianGVApproximation

end Papers.arxiv_2605_19552
