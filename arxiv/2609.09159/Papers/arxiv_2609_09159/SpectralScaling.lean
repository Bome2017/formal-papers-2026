module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Loftus, "Spectral origin of the
   topological gap exponent d + η: mechanism, kernel, decomposition, and scope",
   arXiv:2609.09159 (v1), https://arxiv.org/abs/2609.09159. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Integral Scaling and Volume–Shape Decomposition

Formalizes the analytical derivation of spectral integral scaling and the volume–shape
decomposition of the critical spectral weight for the topological gap exponent $d + \eta$.

## Main declarations

* `centeredBrillouinCoord`, `brillouinModeSqNorm`, `wavevecNorm`: centered periodic
  Brillouin-zone coordinates on `Fin d → ZMod L` and Euclidean wavevector norms $|k| = (2\pi/L)|n|$.
* `sphereSurfaceArea`, `radialSpectralIntegral`: solid angle $\Omega_d = 2\pi^{d/2}/\Gamma(d/2)$,
  continuum radial spectral integral $I(\alpha)$, closed-form evaluations
  (`radialSpectralIntegral_eq_of_ne`, `radialSpectralIntegral_eq_of_eq`), and large-$L$
  asymptotics (`tendsto_radialSpectralIntegral_*`).
* `continuumKernelIntegral_eq`, `tendsto_continuumKernelIntegral_ir`,
  `continuumKernel_exponent_eq_iff`, `continuumKernel_optimal_s_eq_two_mul_eta_iff`: continuum
  kernel scaling identity matching $L^{2+s-\eta}$ against $L^{d+\eta}$ at $s = d - 2 + 2\eta$.
* `latticePowerLawSpectralSum`, `latticePowerLawSpectralSum_def`,
  `latticePowerLawSpectralSum_eq_sum`: discrete Brillouin-zone lattice sum
  $A \sum_{n \neq 0} |k(n)|^{\alpha - (2 - \eta)}$, two-sided $\Theta$-bounds in all three regimes
  (`latticePowerLawSpectralSum_theta_*`), structure factor transfer
  (`spectralSum_theta_of_powerLaw_bounds`), and 2D shape scaling (`shapeRatio_theta_two_dim`).

## Source correspondence

Formalizes Sections 3.1, 3.2, and 3.3 (Eq. (8)) of Matthew Loftus, "Spectral origin of the
topological gap exponent $d + \eta$: mechanism, kernel, decomposition, and scope",
`arXiv:2609.09159v1` (`spectral_integral_mechanism.tex`):

* Section 3.1: `continuumKernelIntegral_eq`,
  `tendsto_continuumKernelIntegral_ir`, `continuumKernel_exponent_eq_iff`,
  `continuumKernel_optimal_s_eq_two_mul_eta_iff`.
* Section 3.2:
  `sphereSurfaceArea`, `radialSpectralIntegral`, `radialSpectralIntegral_eq_of_ne`,
  `radialSpectralIntegral_eq_of_eq`, `tendsto_radialSpectralIntegral_*`,
  `latticePowerLawSpectralSum`, and `latticePowerLawSpectralSum_theta_*`.
* Section 3.3 (, Eq. (8)): `spectralSum_theta_of_powerLaw_bounds` and
  `shapeRatio_theta_two_dim`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_09159

open Filter MeasureTheory Set
open scoped Topology

/-! ### Brillouin-zone wavevectors and norms -/

/-- Centered integer Brillouin-zone coordinate for a modular wavevector index in `ZMod L`,
mapping representatives in `[0, L/2]` to non-negative integers and `(L/2, L)` to
`[-(L-1)/2, -1]`. -/
def centeredBrillouinCoord (L : ℕ) (c : ZMod L) : ℤ :=
  if 2 * c.val ≤ L then (c.val : ℤ) else (c.val : ℤ) - (L : ℤ)

/-- Definitional unfolding of `centeredBrillouinCoord`. -/
theorem centeredBrillouinCoord_def (L : ℕ) (c : ZMod L) :
    centeredBrillouinCoord L c =
      if 2 * c.val ≤ L then (c.val : ℤ) else (c.val : ℤ) - (L : ℤ) :=
  rfl

@[simp, grind =]
theorem centeredBrillouinCoord_zero (L : ℕ) : centeredBrillouinCoord L 0 = 0 := by
  simp [centeredBrillouinCoord]

/-- For `L ≥ 2`, the centered Brillouin-zone coordinate vanishes iff the modular index is zero. -/
theorem centeredBrillouinCoord_eq_zero_iff {L : ℕ} (hL : 2 ≤ L) (c : ZMod L) :
    centeredBrillouinCoord L c = 0 ↔ c = 0 := by
  have hne : NeZero L := ⟨by omega⟩
  constructor
  · intro hc
    rw [centeredBrillouinCoord_def] at hc
    split_ifs at hc with hle
    · exact (ZMod.val_eq_zero c).mp (Int.ofNat_eq_zero.mp hc)
    · have hlt : c.val < L := ZMod.val_lt c; omega
  · rintro rfl; exact centeredBrillouinCoord_zero L

/-- Every nonzero index in `ZMod L` (`L ≥ 2`) has centered coordinate of absolute value `≥ 1`. -/
theorem one_le_natAbs_centeredBrillouinCoord_of_ne_zero {L : ℕ} (hL : 2 ≤ L)
    {c : ZMod L} (hc : c ≠ 0) :
    1 ≤ (centeredBrillouinCoord L c).natAbs :=
  Nat.succ_le_of_lt (Int.natAbs_pos.mpr (mt (centeredBrillouinCoord_eq_zero_iff hL c).mp hc))

/-- Every centered Brillouin-zone coordinate in `ZMod L` (`L ≥ 2`) satisfies `2 * |m| ≤ L`. -/
theorem natAbs_centeredBrillouinCoord_le_half {L : ℕ} (hL : 2 ≤ L) (c : ZMod L) :
    2 * (centeredBrillouinCoord L c).natAbs ≤ L := by
  have hne : NeZero L := ⟨by omega⟩
  have hlt : c.val < L := ZMod.val_lt c
  rw [centeredBrillouinCoord_def]
  split_ifs with hle
  · rw [Int.natAbs_natCast]; exact hle
  · have hsub : (c.val : ℤ) - (L : ℤ) = -((L - c.val : ℕ) : ℤ) := by omega
    rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]; omega

/-- Squared Euclidean integer mode norm `∑ i, |n_i|^2` of `n : Fin d → ZMod L`. -/
def brillouinModeSqNorm {d L : ℕ} (n : Fin d → ZMod L) : ℕ :=
  ∑ i : Fin d, (centeredBrillouinCoord L (n i)).natAbs ^ 2

/-- Definitional unfolding of `brillouinModeSqNorm`. -/
theorem brillouinModeSqNorm_def {d L : ℕ} (n : Fin d → ZMod L) :
    brillouinModeSqNorm n = ∑ i : Fin d, (centeredBrillouinCoord L (n i)).natAbs ^ 2 :=
  rfl

@[simp, grind =]
theorem brillouinModeSqNorm_zero (d L : ℕ) :
    brillouinModeSqNorm (0 : Fin d → ZMod L) = 0 := by
  simp [brillouinModeSqNorm]

/-- Any nonzero Brillouin-zone mode index (`L ≥ 2`) has strictly positive squared norm. -/
theorem brillouinModeSqNorm_pos_of_ne_zero {d L : ℕ} (hL : 2 ≤ L)
    {n : Fin d → ZMod L} (hn : n ≠ 0) :
    0 < brillouinModeSqNorm n := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have hsq : 1 ≤ (centeredBrillouinCoord L (n i)).natAbs ^ 2 :=
    Nat.one_le_pow 2 _ (one_le_natAbs_centeredBrillouinCoord_of_ne_zero hL hi)
  exact lt_of_lt_of_le Nat.zero_lt_one
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i) |>.trans' hsq)

/-- Physical Euclidean wavevector norm `|k(n)| = (2π / L) * √(∑ i, |n_i|^2)`. -/
noncomputable def wavevecNorm {d L : ℕ} (n : Fin d → ZMod L) : ℝ :=
  (2 * Real.pi / (L : ℝ)) * Real.sqrt (brillouinModeSqNorm n)

/-- Definitional unfolding of `wavevecNorm`. -/
theorem wavevecNorm_def {d L : ℕ} (n : Fin d → ZMod L) :
    wavevecNorm n = (2 * Real.pi / (L : ℝ)) * Real.sqrt (brillouinModeSqNorm n) :=
  rfl

@[simp, grind =]
theorem wavevecNorm_zero (d L : ℕ) : wavevecNorm (0 : Fin d → ZMod L) = 0 := by
  simp [wavevecNorm]

/-- Any nonzero Brillouin-zone mode index (`L ≥ 2`) has strictly positive physical norm. -/
theorem wavevecNorm_pos_of_ne_zero {d L : ℕ} (hL : 2 ≤ L)
    {n : Fin d → ZMod L} (hn : n ≠ 0) :
    0 < wavevecNorm n := by
  rw [wavevecNorm_def]
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : 0 < (brillouinModeSqNorm n : ℝ) :=
    Nat.cast_pos.mpr (brillouinModeSqNorm_pos_of_ne_zero hL hn)
  positivity

/-! ### Continuum radial spectral integral and kernel scaling -/

/-- Surface area `Ω_d = 2 π^{d/2} / Γ(d/2)` of the unit sphere in `ℝ^d`. -/
noncomputable def sphereSurfaceArea (d : ℕ) : ℝ :=
  2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)

/-- Definitional unfolding of `sphereSurfaceArea`. -/
theorem sphereSurfaceArea_def (d : ℕ) :
    sphereSurfaceArea d = 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) :=
  rfl

/-- For every dimension `d ≥ 1`, the unit sphere surface area `Ω_d` is strictly positive. -/
theorem sphereSurfaceArea_pos {d : ℕ} (hd : 1 ≤ d) : 0 < sphereSurfaceArea d := by
  rw [sphereSurfaceArea_def]
  have hgamma : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Continuum radial spectral integral approximation
`I_cont(α) = A (2π/L)^{α - 2 + η} Ω_d ∫_1^{L/(2π)} r^{(α - 2 + η) + d - 1} dr`. -/
noncomputable def radialSpectralIntegral (d : ℕ) (A η α L : ℝ) : ℝ :=
  A * (2 * Real.pi / L) ^ (α - 2 + η) * sphereSurfaceArea d *
    ∫ r in (1 : ℝ)..(L / (2 * Real.pi)), r ^ ((α - 2 + η) + (d : ℝ) - 1)

/-- Definitional unfolding of `radialSpectralIntegral`. -/
theorem radialSpectralIntegral_def (d : ℕ) (A η α L : ℝ) :
    radialSpectralIntegral d A η α L =
      A * (2 * Real.pi / L) ^ (α - 2 + η) * sphereSurfaceArea d *
        ∫ r in (1 : ℝ)..(L / (2 * Real.pi)), r ^ ((α - 2 + η) + (d : ℝ) - 1) :=
  rfl

/-- Closed-form evaluation of `radialSpectralIntegral` away from `α + d - 2 + η = 0` (`L > 2π`). -/
theorem radialSpectralIntegral_eq_of_ne (d : ℕ) (A η α L : ℝ)
    (hL : 2 * Real.pi < L) (hne : α + (d : ℝ) - 2 + η ≠ 0) :
    radialSpectralIntegral d A η α L =
      A * sphereSurfaceArea d *
        ((2 * Real.pi) ^ (-(d : ℝ)) * L ^ d - (2 * Real.pi / L) ^ (α - 2 + η)) /
        (α + (d : ℝ) - 2 + η) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hL_pos : 0 < L := lt_trans hpi hL
  have hdiv_pos : 0 < L / (2 * Real.pi) := div_pos hL_pos hpi
  have hint :
      (∫ r in (1 : ℝ)..(L / (2 * Real.pi)), r ^ ((α - 2 + η) + (d : ℝ) - 1)) =
        ((L / (2 * Real.pi)) ^ (α + (d : ℝ) - 2 + η) - 1) / (α + (d : ℝ) - 2 + η) := by
    rw [integral_rpow (Or.inr ⟨by intro h; apply hne; linarith,
      notMem_uIcc_of_lt zero_lt_one hdiv_pos⟩),
      show ((α - 2 + η) + (d : ℝ) - 1) + 1 = α + (d : ℝ) - 2 + η by ring, Real.one_rpow]
  have hprod :
      (2 * Real.pi / L) ^ (α - 2 + η) * (L / (2 * Real.pi)) ^ (α + (d : ℝ) - 2 + η) =
        (2 * Real.pi) ^ (-(d : ℝ)) * L ^ d := by
    rw [← inv_div L (2 * Real.pi), Real.inv_rpow hdiv_pos.le, ← Real.rpow_neg hdiv_pos.le,
      ← Real.rpow_add hdiv_pos, show -(α - 2 + η) + (α + (d : ℝ) - 2 + η) = (d : ℝ) by ring,
      Real.div_rpow hL_pos.le hpi.le, div_eq_mul_inv, ← Real.rpow_neg hpi.le,
      Real.rpow_natCast, mul_comm]
  rw [radialSpectralIntegral_def, hint]
  calc
    A * (2 * Real.pi / L) ^ (α - 2 + η) * sphereSurfaceArea d *
        (((L / (2 * Real.pi)) ^ (α + (d : ℝ) - 2 + η) - 1) / (α + (d : ℝ) - 2 + η))
      = A * sphereSurfaceArea d *
          ((2 * Real.pi / L) ^ (α - 2 + η) * (L / (2 * Real.pi)) ^ (α + (d : ℝ) - 2 + η) -
            (2 * Real.pi / L) ^ (α - 2 + η)) / (α + (d : ℝ) - 2 + η) := by ring
    _ = A * sphereSurfaceArea d *
          ((2 * Real.pi) ^ (-(d : ℝ)) * L ^ d - (2 * Real.pi / L) ^ (α - 2 + η)) /
          (α + (d : ℝ) - 2 + η) := by rw [hprod]

/-- Closed-form logarithmic evaluation of `radialSpectralIntegral` at `α + d - 2 + η = 0`. -/
theorem radialSpectralIntegral_eq_of_eq (d : ℕ) (A η α L : ℝ)
    (hL : 2 * Real.pi < L) (heq : α + (d : ℝ) - 2 + η = 0) :
    radialSpectralIntegral d A η α L =
      A * sphereSurfaceArea d * (2 * Real.pi) ^ (-(d : ℝ)) * L ^ d *
        Real.log (L / (2 * Real.pi)) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hL_pos : 0 < L := lt_trans hpi hL
  have hint :
      (∫ r in (1 : ℝ)..(L / (2 * Real.pi)), r ^ ((α - 2 + η) + (d : ℝ) - 1)) =
        Real.log (L / (2 * Real.pi)) := by
    simp_rw [show (α - 2 + η) + (d : ℝ) - 1 = -1 by linarith, Real.rpow_neg_one]
    rw [integral_inv_of_pos zero_lt_one (div_pos hL_pos hpi), div_one]
  rw [radialSpectralIntegral_def, hint, show α - 2 + η = -(d : ℝ) by linarith,
    Real.div_rpow hpi.le hL_pos.le, Real.rpow_neg hL_pos.le, div_inv_eq_mul, Real.rpow_natCast]
  ring

private lemma tendsto_aff_rpow_zero (a b c : ℝ) {r : ℝ} (hr : r < 0) :
    Tendsto (fun L : ℝ ↦ (a * L ^ r + b) / c) atTop (nhds (b / c)) := by
  have hpow : Tendsto (fun L : ℝ ↦ L ^ r) atTop (nhds 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hr)
  simpa only [mul_zero, zero_add] using ((hpow.const_mul a).add tendsto_const_nhds).div_const c

/-- Infrared-dominated large-$L$ limit (`α + d - 2 + η < 0`): `I_cont(α) / L^{2 - α - η}` converges
to `A Ω_d (2π)^{α - 2 + η} / (2 - α - η - d)`. -/
theorem tendsto_radialSpectralIntegral_ir {d : ℕ} {A η α : ℝ}
    (hir : α + (d : ℝ) - 2 + η < 0) :
    Tendsto (fun L : ℝ ↦ radialSpectralIntegral d A η α L / L ^ (2 - α - η)) atTop
      (nhds (A * sphereSurfaceArea d * (2 * Real.pi) ^ (α - 2 + η) /
        (2 - α - η - (d : ℝ)))) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [← show -(A * sphereSurfaceArea d * (2 * Real.pi) ^ (α - 2 + η)) / (α + (d : ℝ) - 2 + η) =
      A * sphereSurfaceArea d * (2 * Real.pi) ^ (α - 2 + η) / (2 - α - η - (d : ℝ)) by
    rw [show α + (d : ℝ) - 2 + η = -(2 - α - η - (d : ℝ)) by ring, neg_div, div_neg, neg_neg]]
  refine (tendsto_aff_rpow_zero (A * sphereSurfaceArea d * (2 * Real.pi) ^ (-(d : ℝ)))
    (-(A * sphereSurfaceArea d * (2 * Real.pi) ^ (α - 2 + η))) (α + (d : ℝ) - 2 + η) hir).congr' ?_
  filter_upwards [eventually_gt_atTop (2 * Real.pi)] with L hL
  have hL_pos : 0 < L := lt_trans hpi hL
  rw [radialSpectralIntegral_eq_of_ne d A η α L hL hir.ne]
  have h1 : L ^ d / L ^ (2 - α - η) = L ^ (α + (d : ℝ) - 2 + η) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hL_pos]; congr 1; ring
  have h2 : (2 * Real.pi / L) ^ (α - 2 + η) / L ^ (2 - α - η) = (2 * Real.pi) ^ (α - 2 + η) := by
    rw [Real.div_rpow hpi.le hL_pos.le, div_div, ← Real.rpow_add hL_pos,
      show (α - 2 + η) + (2 - α - η) = 0 by ring, Real.rpow_zero, div_one]
  symm
  calc
    A * sphereSurfaceArea d *
        ((2 * Real.pi) ^ (-(d : ℝ)) * L ^ d - (2 * Real.pi / L) ^ (α - 2 + η)) /
        (α + (d : ℝ) - 2 + η) / L ^ (2 - α - η)
      = A * sphereSurfaceArea d *
          ((2 * Real.pi) ^ (-(d : ℝ)) * (L ^ d / L ^ (2 - α - η)) -
            (2 * Real.pi / L) ^ (α - 2 + η) / L ^ (2 - α - η)) / (α + (d : ℝ) - 2 + η) := by
          ring
    _ = (A * sphereSurfaceArea d * (2 * Real.pi) ^ (-(d : ℝ)) * L ^ (α + (d : ℝ) - 2 + η) +
          -(A * sphereSurfaceArea d * (2 * Real.pi) ^ (α - 2 + η))) / (α + (d : ℝ) - 2 + η) := by
          rw [h1, h2]; ring

/-- Marginal large-$L$ logarithmic limit (`α + d - 2 + η = 0`): `I_cont(α) / (L^d log L)`
converges to `A Ω_d (2π)^{-d}`. -/
theorem tendsto_radialSpectralIntegral_marginal {d : ℕ} {A η α : ℝ}
    (hmarg : α + (d : ℝ) - 2 + η = 0) :
    Tendsto (fun L : ℝ ↦ radialSpectralIntegral d A η α L / (L ^ d * Real.log L)) atTop
      (nhds (A * sphereSurfaceArea d * (2 * Real.pi) ^ (-(d : ℝ)))) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsub : Tendsto (fun L : ℝ ↦ 1 - Real.log (2 * Real.pi) / Real.log L) atTop (nhds 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  have hlim := Tendsto.const_mul (A * sphereSurfaceArea d * (2 * Real.pi) ^ (-(d : ℝ))) hsub
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * Real.pi)] with L hL
  have hL_pos : 0 < L := lt_trans hpi hL
  have hlog_ne : Real.log L ≠ 0 := (Real.log_pos (by linarith [Real.two_le_pi])).ne'
  have hpow_ne : L ^ d ≠ 0 := (pow_pos hL_pos d).ne'
  rw [radialSpectralIntegral_eq_of_eq d A η α L hL hmarg, Real.log_div hL_pos.ne' hpi.ne']
  symm
  calc
    A * sphereSurfaceArea d * (2 * Real.pi) ^ (-(d : ℝ)) * L ^ d *
        (Real.log L - Real.log (2 * Real.pi)) / (L ^ d * Real.log L)
      = (A * sphereSurfaceArea d * (2 * Real.pi) ^ (-(d : ℝ))) *
          ((Real.log L - Real.log (2 * Real.pi)) / Real.log L) := by
          field_simp [hpow_ne, hlog_ne]
    _ = (A * sphereSurfaceArea d * (2 * Real.pi) ^ (-(d : ℝ))) *
          (1 - Real.log (2 * Real.pi) / Real.log L) := by rw [sub_div, div_self hlog_ne]

/-- At `α + d - 2 + η = 0` (`1 ≤ d`, `0 < A`), `I_cont(α) / L^d` diverges to `+∞`. -/
theorem tendsto_radialSpectralIntegral_marginal_div_pow {d : ℕ} {A η α : ℝ}
    (hd : 1 ≤ d) (hA : 0 < A) (hmarg : α + (d : ℝ) - 2 + η = 0) :
    Tendsto (fun L : ℝ ↦ radialSpectralIntegral d A η α L / L ^ d) atTop atTop := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hc : 0 < A * sphereSurfaceArea d * (2 * Real.pi) ^ (-(d : ℝ)) := by
    have := sphereSurfaceArea_pos hd; positivity
  have hlog : Tendsto (fun L : ℝ ↦ Real.log (L / (2 * Real.pi))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hpi)
  refine (hlog.const_mul_atTop hc).congr' ?_
  filter_upwards [eventually_gt_atTop (2 * Real.pi)] with L hL
  have hpow_ne : L ^ d ≠ 0 := (pow_pos (lt_trans hpi hL) d).ne'
  rw [radialSpectralIntegral_eq_of_eq d A η α L hL hmarg]
  field_simp [hpow_ne]

/-- Ultraviolet-dominated large-$L$ limit (`α + d - 2 + η > 0`): `I_cont(α) / L^d` converges to
`A Ω_d (2π)^{-d} / (α + d - 2 + η)`. -/
theorem tendsto_radialSpectralIntegral_uv {d : ℕ} {A η α : ℝ}
    (huv : 0 < α + (d : ℝ) - 2 + η) :
    Tendsto (fun L : ℝ ↦ radialSpectralIntegral d A η α L / L ^ d) atTop
      (nhds (A * sphereSurfaceArea d * (2 * Real.pi) ^ (-(d : ℝ)) /
        (α + (d : ℝ) - 2 + η))) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  refine (tendsto_aff_rpow_zero (-(A * sphereSurfaceArea d * (2 * Real.pi) ^ (α - 2 + η)))
    (A * sphereSurfaceArea d * (2 * Real.pi) ^ (-(d : ℝ))) (α + (d : ℝ) - 2 + η)
    (neg_lt_zero.mpr huv)).congr' ?_
  filter_upwards [eventually_gt_atTop (2 * Real.pi)] with L hL
  have hL_pos : 0 < L := lt_trans hpi hL
  have hpow_ne : L ^ d ≠ 0 := (pow_pos hL_pos d).ne'
  rw [radialSpectralIntegral_eq_of_ne d A η α L hL huv.ne']
  have hdiv :
      (2 * Real.pi / L) ^ (α - 2 + η) / L ^ d =
        (2 * Real.pi) ^ (α - 2 + η) * L ^ (-(α + (d : ℝ) - 2 + η)) := by
    rw [Real.div_rpow hpi.le hL_pos.le, ← Real.rpow_natCast, div_div, ← Real.rpow_add hL_pos,
      div_eq_mul_inv, ← Real.rpow_neg hL_pos.le]
    congr 2; ring
  symm
  calc
    A * sphereSurfaceArea d *
        ((2 * Real.pi) ^ (-(d : ℝ)) * L ^ d - (2 * Real.pi / L) ^ (α - 2 + η)) /
        (α + (d : ℝ) - 2 + η) / L ^ d
      = A * sphereSurfaceArea d *
          ((2 * Real.pi) ^ (-(d : ℝ)) * (L ^ d / L ^ d) -
            (2 * Real.pi / L) ^ (α - 2 + η) / L ^ d) / (α + (d : ℝ) - 2 + η) := by ring
    _ = (-(A * sphereSurfaceArea d * (2 * Real.pi) ^ (α - 2 + η)) *
          L ^ (-(α + (d : ℝ) - 2 + η)) +
          A * sphereSurfaceArea d * (2 * Real.pi) ^ (-(d : ℝ))) / (α + (d : ℝ) - 2 + η) := by
          rw [div_self hpow_ne, hdiv]; ring

/-- Closed-form evaluation of `L^d ∫_{2π/L}^π k^{-s} k^{-(2 - η)} k^{d - 1} dk` (`L > 2π`). -/
theorem continuumKernelIntegral_eq (d : ℕ) (s η L : ℝ)
    (hL : 2 * Real.pi < L) (hne : -s - 2 + η + (d : ℝ) ≠ 0) :
    L ^ d * ∫ k in (2 * Real.pi / L)..Real.pi,
        k ^ (-s) * k ^ (-(2 - η)) * k ^ ((d : ℝ) - 1) =
      (Real.pi ^ (-s - 2 + η + (d : ℝ)) * L ^ d -
        (2 * Real.pi) ^ (-s - 2 + η + (d : ℝ)) * L ^ (2 + s - η)) /
        (-s - 2 + η + (d : ℝ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hL_pos : 0 < L := lt_trans h2pi hL
  have hlow_pos : 0 < 2 * Real.pi / L := div_pos h2pi hL_pos
  have hlow_lt_pi : 2 * Real.pi / L < Real.pi := by
    rw [div_lt_iff₀ hL_pos]
    have : Real.pi * 2 < Real.pi * L :=
      mul_lt_mul_of_pos_left (by linarith [Real.two_le_pi]) hpi
    linarith
  have hcongr :
      (∫ k in (2 * Real.pi / L)..Real.pi, k ^ (-s) * k ^ (-(2 - η)) * k ^ ((d : ℝ) - 1)) =
        ∫ k in (2 * Real.pi / L)..Real.pi, k ^ (-s - 2 + η + (d : ℝ) - 1) := by
    refine intervalIntegral.integral_congr fun k hk ↦ ?_
    rw [uIcc_of_le hlow_lt_pi.le] at hk
    have hk_pos : 0 < k := lt_of_lt_of_le hlow_pos hk.1
    rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 1; ring
  have hint :
      (∫ k in (2 * Real.pi / L)..Real.pi, k ^ (-s - 2 + η + (d : ℝ) - 1)) =
        (Real.pi ^ (-s - 2 + η + (d : ℝ)) - (2 * Real.pi / L) ^ (-s - 2 + η + (d : ℝ))) /
          (-s - 2 + η + (d : ℝ)) := by
    rw [integral_rpow (Or.inr ⟨by intro h; apply hne; linarith,
      notMem_uIcc_of_lt hlow_pos hpi⟩),
      show (-s - 2 + η + (d : ℝ) - 1) + 1 = -s - 2 + η + (d : ℝ) by ring]
  have hterm :
      L ^ d * (2 * Real.pi / L) ^ (-s - 2 + η + (d : ℝ)) =
        (2 * Real.pi) ^ (-s - 2 + η + (d : ℝ)) * L ^ (2 + s - η) := by
    rw [← Real.rpow_natCast, Real.div_rpow h2pi.le hL_pos.le, mul_div_left_comm,
      ← Real.rpow_sub hL_pos]
    congr 2; ring
  rw [hcongr, hint]
  calc
    L ^ d * ((Real.pi ^ (-s - 2 + η + (d : ℝ)) -
        (2 * Real.pi / L) ^ (-s - 2 + η + (d : ℝ))) / (-s - 2 + η + (d : ℝ)))
      = (Real.pi ^ (-s - 2 + η + (d : ℝ)) * L ^ d -
          L ^ d * (2 * Real.pi / L) ^ (-s - 2 + η + (d : ℝ))) / (-s - 2 + η + (d : ℝ)) := by ring
    _ = (Real.pi ^ (-s - 2 + η + (d : ℝ)) * L ^ d -
          (2 * Real.pi) ^ (-s - 2 + η + (d : ℝ)) * L ^ (2 + s - η)) /
          (-s - 2 + η + (d : ℝ)) := by rw [hterm]

/-- In the IR-dominated regime `-s - 2 + η + d < 0`, the continuum kernel-weighted integral
divided by `L^{2 + s - η}` converges to `(2π)^{-s - 2 + η + d} / (s + 2 - η - d)`. -/
theorem tendsto_continuumKernelIntegral_ir (d : ℕ) {s η : ℝ}
    (hir : -s - 2 + η + (d : ℝ) < 0) :
    Tendsto (fun L : ℝ ↦
        (L ^ d * ∫ k in (2 * Real.pi / L)..Real.pi,
          k ^ (-s) * k ^ (-(2 - η)) * k ^ ((d : ℝ) - 1)) / L ^ (2 + s - η))
      atTop
      (nhds ((2 * Real.pi) ^ (-s - 2 + η + (d : ℝ)) / (s + 2 - η - (d : ℝ)))) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [← show -((2 * Real.pi) ^ (-s - 2 + η + (d : ℝ))) / (-s - 2 + η + (d : ℝ)) =
      (2 * Real.pi) ^ (-s - 2 + η + (d : ℝ)) / (s + 2 - η - (d : ℝ)) by
    rw [show -s - 2 + η + (d : ℝ) = -(s + 2 - η - (d : ℝ)) by ring, neg_div, div_neg, neg_neg]]
  refine (tendsto_aff_rpow_zero (Real.pi ^ (-s - 2 + η + (d : ℝ)))
    (-((2 * Real.pi) ^ (-s - 2 + η + (d : ℝ)))) (-s - 2 + η + (d : ℝ)) hir).congr' ?_
  filter_upwards [eventually_gt_atTop (2 * Real.pi)] with L hL
  have hL_pos : 0 < L := lt_trans h2pi hL
  have hpow_ne : L ^ (2 + s - η) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
  rw [continuumKernelIntegral_eq d s η L hL hir.ne]
  have hdiv : L ^ d / L ^ (2 + s - η) = L ^ (-s - 2 + η + (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hL_pos]; congr 1; ring
  symm
  calc
    (Real.pi ^ (-s - 2 + η + (d : ℝ)) * L ^ d -
        (2 * Real.pi) ^ (-s - 2 + η + (d : ℝ)) * L ^ (2 + s - η)) /
        (-s - 2 + η + (d : ℝ)) / L ^ (2 + s - η)
      = (Real.pi ^ (-s - 2 + η + (d : ℝ)) * (L ^ d / L ^ (2 + s - η)) -
          (2 * Real.pi) ^ (-s - 2 + η + (d : ℝ)) * (L ^ (2 + s - η) / L ^ (2 + s - η))) /
          (-s - 2 + η + (d : ℝ)) := by ring
    _ = (Real.pi ^ (-s - 2 + η + (d : ℝ)) * L ^ (-s - 2 + η + (d : ℝ)) +
          -((2 * Real.pi) ^ (-s - 2 + η + (d : ℝ)))) / (-s - 2 + η + (d : ℝ)) := by
          rw [hdiv, div_self hpow_ne, mul_one]; ring

/-- Exponent-matching condition for the continuum kernel scaling: `2 + s - η = d + η` holds
if and only if `s = d - 2 + 2η`. -/
theorem continuumKernel_exponent_eq_iff (d s η : ℝ) :
    2 + s - η = d + η ↔ s = d - 2 + 2 * η := by
  constructor <;> intro h <;> linarith

/-- The matched kernel exponent `s = d - 2 + 2η` equals `2η` if and only if `d = 2`. -/
theorem continuumKernel_optimal_s_eq_two_mul_eta_iff (d η : ℝ) :
    d - 2 + 2 * η = 2 * η ↔ d = 2 := by
  constructor <;> intro h <;> linarith

/-! ### Discrete Brillouin-zone lattice spectral sum and structure factor transfer -/

/-- Discrete $d$-dimensional Brillouin-zone lattice spectral sum with power-law structure factor:
`I_lat(α) = A ∑_{n ≠ 0} |k(n)|^{α - (2 - η)}` for positive lattice size `L` (and `0` at `L = 0`). -/
noncomputable def latticePowerLawSpectralSum (d : ℕ) (A η α : ℝ) : ℕ → ℝ
  | 0 => 0
  | L + 1 =>
    A * ∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod (L + 1)), (wavevecNorm n) ^ (α - (2 - η))

/-- Definitional unfolding of `latticePowerLawSpectralSum` at successor lattice size `L + 1`. -/
theorem latticePowerLawSpectralSum_def (d : ℕ) (A η α : ℝ) (L : ℕ) :
    latticePowerLawSpectralSum d A η α (L + 1) =
      A * ∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod (L + 1)), (wavevecNorm n) ^ (α - (2 - η)) :=
  rfl

/-- Unfolding of `latticePowerLawSpectralSum` for any nonzero lattice size `L` (`[NeZero L]`). -/
theorem latticePowerLawSpectralSum_eq_sum (d : ℕ) (A η α : ℝ) (L : ℕ) [NeZero L] :
    latticePowerLawSpectralSum d A η α L =
      A * ∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L), (wavevecNorm n) ^ (α - (2 - η)) := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  rfl

private def brillouinInfNorm {d L : ℕ} (n : Fin d → ZMod L) : ℕ :=
  Finset.univ.sup fun i ↦ (centeredBrillouinCoord L (n i)).natAbs

private lemma centeredBrillouinCoord_intCast {L : ℕ} (hL : 2 ≤ L) {z : ℤ}
    (hlo : -(L : ℤ) < 2 * z) (hhi : 2 * z ≤ (L : ℤ)) :
    centeredBrillouinCoord L (z : ZMod L) = z := by
  have hne : NeZero L := ⟨by omega⟩
  rw [centeredBrillouinCoord_def]
  rcases le_or_gt 0 z with hz | hz
  · lift z to ℕ using hz
    rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> omega
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = -(k : ℤ) := ⟨(-z).toNat, by omega⟩
    have hk_lt : k < L := by omega
    have hcast : ((-(k : ℤ) : ℤ) : ZMod L) = ((L - k : ℕ) : ZMod L) := by
      rw [Nat.cast_sub hk_lt.le, ZMod.natCast_self, zero_sub, Int.cast_neg, Int.cast_natCast]
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> omega

private lemma centeredBrillouinCoord_injective {L : ℕ} (hL : 2 ≤ L) :
    Function.Injective (centeredBrillouinCoord L) := by
  have hne : NeZero L := ⟨by omega⟩
  intro c₁ c₂ h
  have hlt₁ : c₁.val < L := ZMod.val_lt c₁
  have hlt₂ : c₂.val < L := ZMod.val_lt c₂
  rw [centeredBrillouinCoord_def, centeredBrillouinCoord_def] at h
  split_ifs at h with h1 h2 h2
  · exact (ZMod.val_injective L) (Int.ofNat.inj h)
  · omega
  · omega
  · exact (ZMod.val_injective L) (by omega)

private lemma wavevecNorm_rpow_bounds {d L : ℕ} (hd : 1 ≤ d) (hL : 2 ≤ L)
    {n : Fin d → ZMod L} (hn : n ≠ 0) (p : ℝ) :
    min ((2 * Real.pi) ^ p) ((2 * Real.pi * Real.sqrt d) ^ p) *
        (L : ℝ) ^ (-p) * (brillouinInfNorm n : ℝ) ^ p ≤
      (wavevecNorm n) ^ p ∧
    (wavevecNorm n) ^ p ≤
      max ((2 * Real.pi) ^ p) ((2 * Real.pi * Real.sqrt d) ^ p) *
        (L : ℝ) ^ (-p) * (brillouinInfNorm n : ℝ) ^ p := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let f : Fin d → ℕ := fun i ↦ (centeredBrillouinCoord L (n i)).natAbs
  have hm_pos : (0 : ℝ) < (brillouinInfNorm n : ℝ) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact Nat.cast_pos.mpr ((one_le_natAbs_centeredBrillouinCoord_of_ne_zero hL hi).trans
      (Finset.le_sup (f := f) (Finset.mem_univ i)))
  have hsq_le : brillouinInfNorm n ^ 2 ≤ brillouinModeSqNorm n := by
    have hsup : brillouinInfNorm n ≤ Nat.sqrt (brillouinModeSqNorm n) :=
      Finset.sup_le fun i _ ↦
        Nat.le_sqrt.mpr (by
          rw [← sq]
          exact Finset.single_le_sum (f := fun j ↦ (centeredBrillouinCoord L (n j)).natAbs ^ 2)
            (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    exact (Nat.pow_le_pow_left hsup 2).trans (by rw [sq]; exact Nat.sqrt_le _)
  have hle_sq : brillouinModeSqNorm n ≤ d * brillouinInfNorm n ^ 2 := by
    calc
      brillouinModeSqNorm n
        ≤ ∑ _i : Fin d, brillouinInfNorm n ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            Nat.pow_le_pow_left (Finset.le_sup (f := f) (Finset.mem_univ i)) 2
      _ = d * brillouinInfNorm n ^ 2 := by simp
  have hlow_pos : 0 < (2 * Real.pi / (L : ℝ)) * (brillouinInfNorm n : ℝ) := by positivity
  have hlow : (2 * Real.pi / (L : ℝ)) * (brillouinInfNorm n : ℝ) ≤ wavevecNorm n := by
    rw [wavevecNorm_def]
    exact mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (by exact_mod_cast hsq_le)) (by positivity)
  have hhigh :
      wavevecNorm n ≤ (2 * Real.pi * Real.sqrt d / (L : ℝ)) * (brillouinInfNorm n : ℝ) := by
    rw [wavevecNorm_def]
    have hle_real : (brillouinModeSqNorm n : ℝ) ≤ (d : ℝ) * (brillouinInfNorm n : ℝ) ^ 2 := by
      exact_mod_cast hle_sq
    calc
      (2 * Real.pi / (L : ℝ)) * Real.sqrt (brillouinModeSqNorm n)
        ≤ (2 * Real.pi / (L : ℝ)) * (Real.sqrt d * (brillouinInfNorm n : ℝ)) :=
          mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hle_real).trans_eq
            (by rw [Real.sqrt_mul hd_pos.le, Real.sqrt_sq hm_pos.le])) (by positivity)
      _ = (2 * Real.pi * Real.sqrt d / (L : ℝ)) * (brillouinInfNorm n : ℝ) := by ring
  have hlow_eq :
      ((2 * Real.pi / (L : ℝ)) * (brillouinInfNorm n : ℝ)) ^ p =
        (2 * Real.pi) ^ p * (L : ℝ) ^ (-p) * (brillouinInfNorm n : ℝ) ^ p := by
    rw [Real.mul_rpow (by positivity) hm_pos.le, Real.div_rpow hpi.le hL_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg hL_pos.le]
  have hhigh_eq :
      ((2 * Real.pi * Real.sqrt d / (L : ℝ)) * (brillouinInfNorm n : ℝ)) ^ p =
        (2 * Real.pi * Real.sqrt d) ^ p * (L : ℝ) ^ (-p) * (brillouinInfNorm n : ℝ) ^ p := by
    rw [Real.mul_rpow (by positivity) hm_pos.le, Real.div_rpow (by positivity) hL_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg hL_pos.le]
  have hfac_nn : 0 ≤ (L : ℝ) ^ (-p) * (brillouinInfNorm n : ℝ) ^ p := by positivity
  let a₁ := (2 * Real.pi) ^ p
  let a₂ := (2 * Real.pi * Real.sqrt d) ^ p
  have hmin_l : min a₁ a₂ * (L : ℝ) ^ (-p) * (brillouinInfNorm n : ℝ) ^ p ≤
      a₁ * (L : ℝ) ^ (-p) * (brillouinInfNorm n : ℝ) ^ p := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (min_le_left a₁ a₂) hfac_nn
  have hmin_r : min a₁ a₂ * (L : ℝ) ^ (-p) * (brillouinInfNorm n : ℝ) ^ p ≤
      a₂ * (L : ℝ) ^ (-p) * (brillouinInfNorm n : ℝ) ^ p := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (min_le_right a₁ a₂) hfac_nn
  have hmax_l : a₁ * (L : ℝ) ^ (-p) * (brillouinInfNorm n : ℝ) ^ p ≤
      max a₁ a₂ * (L : ℝ) ^ (-p) * (brillouinInfNorm n : ℝ) ^ p := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left a₁ a₂) hfac_nn
  have hmax_r : a₂ * (L : ℝ) ^ (-p) * (brillouinInfNorm n : ℝ) ^ p ≤
      max a₁ a₂ * (L : ℝ) ^ (-p) * (brillouinInfNorm n : ℝ) ^ p := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right a₁ a₂) hfac_nn
  rcases le_total 0 p with hp | hp
  · refine ⟨?_, ?_⟩
    · calc
        min a₁ a₂ * (L : ℝ) ^ (-p) * (brillouinInfNorm n : ℝ) ^ p
          ≤ a₁ * (L : ℝ) ^ (-p) * (brillouinInfNorm n : ℝ) ^ p := hmin_l
        _ = ((2 * Real.pi / (L : ℝ)) * (brillouinInfNorm n : ℝ)) ^ p := hlow_eq.symm
        _ ≤ (wavevecNorm n) ^ p := Real.rpow_le_rpow hlow_pos.le hlow hp
    · calc
        (wavevecNorm n) ^ p
          ≤ ((2 * Real.pi * Real.sqrt d / (L : ℝ)) * (brillouinInfNorm n : ℝ)) ^ p :=
            Real.rpow_le_rpow (le_trans hlow_pos.le hlow) hhigh hp
        _ = a₂ * (L : ℝ) ^ (-p) * (brillouinInfNorm n : ℝ) ^ p := hhigh_eq
        _ ≤ max a₁ a₂ * (L : ℝ) ^ (-p) * (brillouinInfNorm n : ℝ) ^ p := hmax_r
  · refine ⟨?_, ?_⟩
    · calc
        min a₁ a₂ * (L : ℝ) ^ (-p) * (brillouinInfNorm n : ℝ) ^ p
          ≤ a₂ * (L : ℝ) ^ (-p) * (brillouinInfNorm n : ℝ) ^ p := hmin_r
        _ = ((2 * Real.pi * Real.sqrt d / (L : ℝ)) * (brillouinInfNorm n : ℝ)) ^ p := hhigh_eq.symm
        _ ≤ (wavevecNorm n) ^ p :=
            Real.rpow_le_rpow_of_nonpos (wavevecNorm_pos_of_ne_zero hL hn) hhigh hp
    · calc
        (wavevecNorm n) ^ p
          ≤ ((2 * Real.pi / (L : ℝ)) * (brillouinInfNorm n : ℝ)) ^ p :=
            Real.rpow_le_rpow_of_nonpos hlow_pos hlow hp
        _ = a₁ * (L : ℝ) ^ (-p) * (brillouinInfNorm n : ℝ) ^ p := hlow_eq
        _ ≤ max a₁ a₂ * (L : ℝ) ^ (-p) * (brillouinInfNorm n : ℝ) ^ p := hmax_l

private def brillouinShell (d L m : ℕ) [NeZero L] : Finset (Fin d → ZMod L) :=
  (Finset.univ.erase (0 : Fin d → ZMod L)).filter fun n ↦ brillouinInfNorm n = m

private lemma sum_shell_eq_sum_erase (d L : ℕ) [NeZero L] (hL : 2 ≤ L) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 (L / 2), ((brillouinShell d L m).card : ℝ) * f m =
      ∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L), f (brillouinInfNorm n) := by
  have hmaps : ∀ n ∈ Finset.univ.erase (0 : Fin d → ZMod L),
      brillouinInfNorm n ∈ Finset.Icc 1 (L / 2) := by
    intro n hn
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (Finset.ne_of_mem_erase hn)
    rw [Finset.mem_Icc]
    refine ⟨(one_le_natAbs_centeredBrillouinCoord_of_ne_zero hL hi).trans
      (Finset.le_sup (f := fun j ↦ (centeredBrillouinCoord L (n j)).natAbs)
        (Finset.mem_univ i)), Finset.sup_le fun j _ ↦ ?_⟩
    have h := natAbs_centeredBrillouinCoord_le_half hL (n j)
    omega
  have hterm : ∀ m ∈ Finset.Icc 1 (L / 2),
      ((brillouinShell d L m).card : ℝ) * f m =
        ∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L) with brillouinInfNorm n = m,
          f (brillouinInfNorm n) := by
    intro m _
    rw [brillouinShell, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [(Finset.mem_filter.mp hn).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_fiberwise_eq_sum_filter,
    Finset.filter_true_of_mem hmaps]

private lemma brillouinShell_card_le {d L m : ℕ} [NeZero L] (hL : 2 ≤ L)
    (hm : 1 ≤ m) :
    (brillouinShell d L m).card ≤ 2 * d * 3 ^ (d - 1) * m ^ (d - 1) := by
  classical
  let box : Finset (ZMod L) :=
    Finset.univ.filter fun c ↦ (centeredBrillouinCoord L c).natAbs ≤ m
  let bdry : Finset (ZMod L) :=
    Finset.univ.filter fun c ↦ (centeredBrillouinCoord L c).natAbs = m
  have hinj := centeredBrillouinCoord_injective hL
  have hbox_card : box.card ≤ 3 * m := by
    have hsub : box.image (centeredBrillouinCoord L) ⊆ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨c, hc, rfl⟩
      have hle := (Finset.mem_filter.mp hc).2; rw [Finset.mem_Icc]; omega
    have hcard := (Finset.card_le_card hsub).trans' (Finset.card_image_of_injective box hinj).ge
    rw [Int.card_Icc] at hcard; omega
  have hbdry_card : bdry.card ≤ 2 := by
    have hsub : bdry.image (centeredBrillouinCoord L) ⊆ ({-(m : ℤ), (m : ℤ)} : Finset ℤ) := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨c, hc, rfl⟩
      have heq := (Finset.mem_filter.mp hc).2
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    exact ((Finset.card_le_card hsub).trans'
      (Finset.card_image_of_injective bdry hinj).ge).trans Finset.card_le_two
  let slice : Fin d → Finset (Fin d → ZMod L) := fun i₀ ↦
    Fintype.piFinset fun i ↦ if i = i₀ then bdry else box
  have hcov : brillouinShell d L m ⊆ Finset.univ.biUnion slice := by
    intro n hn
    have hnorm : brillouinInfNorm n = m := (Finset.mem_filter.mp hn).2
    have hex : ∃ i₀ : Fin d, (centeredBrillouinCoord L (n i₀)).natAbs = m := by
      by_contra hnot; push Not at hnot
      have hle : brillouinInfNorm n ≤ m - 1 := by
        refine Finset.sup_le fun i _ ↦ ?_
        have h1 : (centeredBrillouinCoord L (n i)).natAbs ≤ m :=
          (Finset.le_sup (f := fun j ↦ (centeredBrillouinCoord L (n j)).natAbs)
            (Finset.mem_univ i)).trans_eq hnorm
        have h2 := hnot i; omega
      omega
    rcases hex with ⟨i₀, hi₀⟩
    rw [Finset.mem_biUnion]
    refine ⟨i₀, Finset.mem_univ i₀, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    split_ifs with heq
    · subst heq; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.le_sup (f := fun j ↦ (centeredBrillouinCoord L (n j)).natAbs)
          (Finset.mem_univ i)).trans_eq hnorm⟩
  have hslice_card : ∀ i₀ : Fin d, (slice i₀).card ≤ 2 * (3 * m) ^ (d - 1) := by
    intro i₀
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [ite_true]
    have hcongr :
        (∏ i ∈ Finset.univ.erase i₀, (if i = i₀ then bdry else box).card) =
          box.card ^ (d - 1) := by
      calc
        (∏ i ∈ Finset.univ.erase i₀, (if i = i₀ then bdry else box).card)
          = ∏ _i ∈ Finset.univ.erase i₀, box.card := Finset.prod_congr rfl fun i hi ↦ by
            split_ifs with h
            · exact absurd h (Finset.ne_of_mem_erase hi)
            · rfl
        _ = box.card ^ (d - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
              Finset.card_univ, Fintype.card_fin]
    rw [hcongr]
    exact Nat.mul_le_mul hbdry_card (Nat.pow_le_pow_left hbox_card _)
  calc
    (brillouinShell d L m).card ≤ (Finset.univ.biUnion slice).card := Finset.card_le_card hcov
    _ ≤ ∑ i₀ : Fin d, (slice i₀).card := Finset.card_biUnion_le
    _ ≤ ∑ _i₀ : Fin d, 2 * (3 * m) ^ (d - 1) := Finset.sum_le_sum fun i₀ _ ↦ hslice_card i₀
    _ = 2 * d * 3 ^ (d - 1) * m ^ (d - 1) := by simp [Nat.mul_pow]; ring

private lemma le_brillouinShell_card {d L m : ℕ} [NeZero L] (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hm_ub : m ≤ (L - 1) / 2) :
    2 * m ^ (d - 1) ≤ (brillouinShell d L m).card := by
  classical
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  have hL : 2 ≤ L := by omega
  let coord : Bool × (Fin d' → Fin m) → Fin (d' + 1) → ℤ :=
    fun p ↦ Fin.cases (if p.1 then (m : ℤ) else -(m : ℤ)) (fun j ↦ ((p.2 j).val : ℤ))
  let embed : Bool × (Fin d' → Fin m) → Fin (d' + 1) → ZMod L :=
    fun p i ↦ (coord p i : ZMod L)
  have hcoord : ∀ p i, centeredBrillouinCoord L (embed p i) = coord p i := by
    intro ⟨s, g⟩ i
    refine centeredBrillouinCoord_intCast hL ?_ ?_
    · refine Fin.cases ?_ (fun j ↦ ?_) i <;> dsimp [coord]
      · cases s <;> simp <;> omega
      · have := (g j).isLt; omega
    · refine Fin.cases ?_ (fun j ↦ ?_) i <;> dsimp [coord]
      · cases s <;> simp <;> omega
      · have := (g j).isLt; omega
  have hinj : Function.Injective embed := by
    intro ⟨s₁, g₁⟩ ⟨s₂, g₂⟩ heq
    have hc : coord (s₁, g₁) = coord (s₂, g₂) := funext fun i ↦ by
      rw [← hcoord (s₁, g₁) i, ← hcoord (s₂, g₂) i, heq]
    have h0 := congr_fun hc 0
    simp only [coord, Fin.cases_zero] at h0
    have hs : s₁ = s₂ := by
      cases s₁ <;> cases s₂
      · rfl
      · simp at h0; omega
      · simp at h0; omega
      · rfl
    subst hs; congr 1; funext j
    have hj := congr_fun hc j.succ
    simp only [coord, Fin.cases_succ] at hj
    exact Fin.ext (Int.ofNat.inj hj)
  have hmem : ∀ p, embed p ∈ brillouinShell (d' + 1) L m := by
    intro ⟨s, g⟩
    rw [brillouinShell, Finset.mem_filter, Finset.mem_erase]
    have h0_abs : (centeredBrillouinCoord L (embed (s, g) 0)).natAbs = m := by
      rw [hcoord]; dsimp [coord]; cases s <;> simp
    have hne0 : embed (s, g) ≠ 0 := fun hzero ↦ by
      have h0 := congr_arg (fun f ↦ (centeredBrillouinCoord L (f 0)).natAbs) hzero
      rw [h0_abs, Pi.zero_apply, centeredBrillouinCoord_zero, Int.natAbs_zero] at h0
      omega
    refine ⟨⟨hne0, Finset.mem_univ _⟩, le_antisymm ?_ ?_⟩
    · refine Finset.sup_le fun i _ ↦ ?_
      rw [hcoord]; refine Fin.cases ?_ (fun j ↦ ?_) i <;> dsimp [coord]
      · cases s <;> simp
      · simp [(g j).isLt.le]
    · exact h0_abs.symm.trans_le
        (Finset.le_sup (f := fun i ↦ (centeredBrillouinCoord L (embed (s, g) i)).natAbs)
          (Finset.mem_univ 0))
  calc
    2 * m ^ ((d' + 1) - 1)
      = Fintype.card (Bool × (Fin d' → Fin m)) := by
        simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_pi, Fintype.card_fin]
    _ = (Finset.univ.image embed).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (brillouinShell (d' + 1) L m).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr fun p _ ↦ hmem p)

private lemma sum_Icc_rpow_sandwich (N : ℕ) (r : ℝ) :
    min 1 ((2 : ℝ) ^ (r - 1)) * (∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (r - 1)) ≤
      (∫ x in (1 : ℝ)..((N : ℝ) + 1), x ^ (r - 1)) ∧
    (∫ x in (1 : ℝ)..((N : ℝ) + 1), x ^ (r - 1)) ≤
      max 1 ((2 : ℝ) ^ (r - 1)) * (∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (r - 1)) := by
  have hint : ∀ k ∈ Set.Ico 1 (N + 1),
      IntervalIntegrable (fun x : ℝ ↦ x ^ (r - 1)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := fun k hk ↦
    intervalIntegral.intervalIntegrable_rpow
      (Or.inr (notMem_uIcc_of_lt (Nat.cast_pos.mpr hk.1) (by positivity)))
  have hsum : (∑ m ∈ Finset.Icc 1 N, ∫ x in (m : ℝ)..((m : ℝ) + 1), x ^ (r - 1)) =
      ∫ x in (1 : ℝ)..((N : ℝ) + 1), x ^ (r - 1) := by
    have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by ext x; simp
    rw [hIcc]
    simpa only [Nat.cast_one, Nat.cast_add] using
      intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k : ℕ ↦ (k : ℝ))
        (Nat.le_add_left 1 N) hint
  have hpt : ∀ m ∈ Finset.Icc 1 N, ∀ x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1),
      min 1 ((2 : ℝ) ^ (r - 1)) * (m : ℝ) ^ (r - 1) ≤ x ^ (r - 1) ∧
      x ^ (r - 1) ≤ max 1 ((2 : ℝ) ^ (r - 1)) * (m : ℝ) ^ (r - 1) := by
    intro m hm x hx
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hx_pos : 0 < x := lt_of_lt_of_le hm_pos hx.1
    have hx_2m : x ≤ 2 * (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith [hx.2]
    rcases le_total 0 (r - 1) with hr | hr
    · exact ⟨(mul_le_of_le_one_left (Real.rpow_nonneg hm_pos.le _) (min_le_left _ _)).trans
        (Real.rpow_le_rpow hm_pos.le hx.1 hr),
        (Real.rpow_le_rpow hx_pos.le hx_2m hr).trans
          ((Real.mul_rpow (by norm_num) hm_pos.le).trans_le
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hm_pos.le _)))⟩
    · exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hm_pos.le _)).trans
        ((Real.mul_rpow (by norm_num) hm_pos.le).symm.trans_le
          (Real.rpow_le_rpow_of_nonpos hx_pos hx_2m hr)),
        (Real.rpow_le_rpow_of_nonpos hm_pos hx.1 hr).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg hm_pos.le _) (le_max_left _ _))⟩
  rw [← hsum, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun m hm ↦ ?_, Finset.sum_le_sum fun m hm ↦ ?_⟩
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
    have hint_m : IntervalIntegrable (fun x : ℝ ↦ x ^ (r - 1)) volume (m : ℝ) ((m : ℝ) + 1) :=
      intervalIntegral.intervalIntegrable_rpow (Or.inr (notMem_uIcc_of_lt hm_pos (by positivity)))
    simpa using intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      hint_m (fun x hx ↦ (hpt m hm x hx).1)
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
    have hint_m : IntervalIntegrable (fun x : ℝ ↦ x ^ (r - 1)) volume (m : ℝ) ((m : ℝ) + 1) :=
      intervalIntegral.intervalIntegrable_rpow (Or.inr (notMem_uIcc_of_lt hm_pos (by positivity)))
    simpa using intervalIntegral.integral_mono_on (by linarith) hint_m
      intervalIntegrable_const (fun x hx ↦ (hpt m hm x hx).2)

private lemma latticePowerLawSpectralSum_theta_of_sum_bounds {d : ℕ} {A η α k₁ k₂ : ℝ}
    (hd : 1 ≤ d) (hA : 0 < A) (hk₁ : 0 < k₁) (hk_le : k₁ ≤ k₂)
    (g : ℕ → ℝ) (hg_nn : ∀ L : ℕ, 3 ≤ L → 0 ≤ g L)
    (hsum_lb : ∀ L : ℕ, 3 ≤ L →
      k₁ * g L ≤ ∑ m ∈ Finset.Icc 1 ((L - 1) / 2), (m : ℝ) ^ (α + (d : ℝ) - 2 + η - 1))
    (hsum_ub : ∀ L : ℕ, 3 ≤ L →
      (∑ m ∈ Finset.Icc 1 (L / 2), (m : ℝ) ^ (α + (d : ℝ) - 2 + η - 1)) ≤ k₂ * g L) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ L : ℕ, 3 ≤ L →
        c₁ * ((L : ℝ) ^ (-(α - (2 - η))) * g L) ≤ latticePowerLawSpectralSum d A η α L ∧
        latticePowerLawSpectralSum d A η α L ≤ c₂ * ((L : ℝ) ^ (-(α - (2 - η))) * g L) := by
  let p := α - (2 - η)
  let r := α + (d : ℝ) - 2 + η
  let c_min := min ((2 * Real.pi) ^ p) ((2 * Real.pi * Real.sqrt d) ^ p)
  let c_max := max ((2 * Real.pi) ^ p) ((2 * Real.pi * Real.sqrt d) ^ p)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hc_min_pos : 0 < c_min :=
    lt_min (Real.rpow_pos_of_pos hpi _) (Real.rpow_pos_of_pos (by positivity) _)
  have hc_le : c_min ≤ c_max := min_le_max
  have h3 : (1 : ℝ) ≤ 3 ^ (d - 1) := one_le_pow₀ (by norm_num)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpref : A * c_min * 2 ≤ A * c_max * (2 * (d : ℝ) * 3 ^ (d - 1)) := by
    have : A * c_min * 2 ≤ A * c_max * (2 * 1 * 1) := by nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  refine ⟨A * c_min * 2 * k₁, A * c_max * (2 * (d : ℝ) * 3 ^ (d - 1)) * k₂,
    by positivity, mul_le_mul hpref hk_le hk₁.le (by positivity), fun L hL ↦ ?_⟩
  have hne : NeZero L := ⟨by omega⟩
  have hL2 : 2 ≤ L := by omega
  have hrp : ((d - 1 : ℕ) : ℝ) + p = r - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]; dsimp [p, r]; ring
  rw [latticePowerLawSpectralSum_eq_sum]
  constructor
  · have hsum_n :
        c_min * (L : ℝ) ^ (-p) *
            (∑ m ∈ Finset.Icc 1 (L / 2), ((brillouinShell d L m).card : ℝ) * (m : ℝ) ^ p) ≤
          ∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L), (wavevecNorm n) ^ p := by
      rw [sum_shell_eq_sum_erase d L hL2 (fun m ↦ (m : ℝ) ^ p), Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      simpa only [c_min, mul_assoc] using
        (wavevecNorm_rpow_bounds hd hL2 (Finset.ne_of_mem_erase hn) p).1
    have hshell_lb :
        2 * (∑ m ∈ Finset.Icc 1 ((L - 1) / 2), (m : ℝ) ^ (r - 1)) ≤
          ∑ m ∈ Finset.Icc 1 (L / 2), ((brillouinShell d L m).card : ℝ) * (m : ℝ) ^ p := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun m hm ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
          fun m _ _ ↦ by positivity)
      have hm_b := Finset.mem_Icc.mp hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_b.1
      have hcard :
          (2 : ℝ) * (m : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤ ((brillouinShell d L m).card : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast le_brillouinShell_card hd hm_b.1 hm_b.2
      rw [show 2 * (m : ℝ) ^ (r - 1) = (2 * (m : ℝ) ^ ((d - 1 : ℕ) : ℝ)) * (m : ℝ) ^ p by
        rw [mul_assoc, ← Real.rpow_add hm_pos, hrp]]
      exact mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hm_pos.le _)
    calc
      (A * c_min * 2 * k₁) * ((L : ℝ) ^ (-p) * g L)
        = A * (c_min * (L : ℝ) ^ (-p) * (2 * (k₁ * g L))) := by ring
      _ ≤ A * ∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L), (wavevecNorm n) ^ p :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left (hsum_lb L hL) zero_le_two).trans hshell_lb)
            (by positivity)).trans hsum_n) hA.le
  · have hsum_n :
        (∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L), (wavevecNorm n) ^ p) ≤
          c_max * (L : ℝ) ^ (-p) *
            (∑ m ∈ Finset.Icc 1 (L / 2), ((brillouinShell d L m).card : ℝ) * (m : ℝ) ^ p) := by
      rw [sum_shell_eq_sum_erase d L hL2 (fun m ↦ (m : ℝ) ^ p), Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      simpa only [c_max, mul_assoc] using
        (wavevecNorm_rpow_bounds hd hL2 (Finset.ne_of_mem_erase hn) p).2
    have hshell_ub :
        (∑ m ∈ Finset.Icc 1 (L / 2), ((brillouinShell d L m).card : ℝ) * (m : ℝ) ^ p) ≤
          (2 * (d : ℝ) * 3 ^ (d - 1)) * (∑ m ∈ Finset.Icc 1 (L / 2), (m : ℝ) ^ (r - 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
      have hcard :
          ((brillouinShell d L m).card : ℝ) ≤
            (2 * (d : ℝ) * 3 ^ (d - 1)) * (m : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast brillouinShell_card_le hL2 (Finset.mem_Icc.mp hm).1
      have hpow_m : (2 * (d : ℝ) * 3 ^ (d - 1)) * (m : ℝ) ^ (r - 1) =
          ((2 * (d : ℝ) * 3 ^ (d - 1)) * (m : ℝ) ^ ((d - 1 : ℕ) : ℝ)) * (m : ℝ) ^ p := by
        calc
          (2 * (d : ℝ) * 3 ^ (d - 1)) * (m : ℝ) ^ (r - 1)
            = (2 * (d : ℝ) * 3 ^ (d - 1)) * ((m : ℝ) ^ ((d - 1 : ℕ) : ℝ) * (m : ℝ) ^ p) := by
              rw [← Real.rpow_add hm_pos, hrp]
          _ = ((2 * (d : ℝ) * 3 ^ (d - 1)) * (m : ℝ) ^ ((d - 1 : ℕ) : ℝ)) * (m : ℝ) ^ p := by
              ring
      rw [hpow_m]
      exact mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hm_pos.le _)
    have hL_nn : 0 ≤ (L : ℝ) ^ (-p) := Real.rpow_nonneg (Nat.cast_nonneg L) _
    have hg_L := hg_nn L hL
    calc
      A * ∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L), (wavevecNorm n) ^ p
        ≤ A * (c_max * (L : ℝ) ^ (-p) * ((2 * (d : ℝ) * 3 ^ (d - 1)) * (k₂ * g L))) :=
          mul_le_mul_of_nonneg_left (hsum_n.trans (mul_le_mul_of_nonneg_left
            (hshell_ub.trans (mul_le_mul_of_nonneg_left (hsum_ub L hL) (by positivity)))
            (by positivity))) hA.le
      _ = (A * c_max * (2 * (d : ℝ) * 3 ^ (d - 1)) * k₂) * ((L : ℝ) ^ (-p) * g L) := by ring

/-- Two-sided $\Theta$-bounds for the discrete Brillouin-zone lattice spectral sum in the
infrared-dominated regime (`α + d - 2 + η < 0`): `I_lat(α) = Θ(L^{2 - α - η})`. -/
theorem latticePowerLawSpectralSum_theta_ir {d : ℕ} {A η α : ℝ}
    (hd : 1 ≤ d) (hA : 0 < A) (hir : α + (d : ℝ) - 2 + η < 0) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ L : ℕ, 3 ≤ L →
        c₁ * (L : ℝ) ^ (2 - α - η) ≤ latticePowerLawSpectralSum d A η α L ∧
        latticePowerLawSpectralSum d A η α L ≤ c₂ * (L : ℝ) ^ (2 - α - η) := by
  let r := α + (d : ℝ) - 2 + η
  have hneg_r : 0 < -r := neg_pos.mpr hir
  let m_min := min 1 ((2 : ℝ) ^ (r - 1))
  have hm_min_pos : 0 < m_min := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := latticePowerLawSpectralSum_theta_of_sum_bounds
    (d := d) (A := A) (η := η) (α := α) (k₁ := 1) (k₂ := 1 + (1 / (-r)) / m_min)
    hd hA zero_lt_one (le_add_of_nonneg_right (by positivity))
    (g := fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
    (fun L hL ↦ by
      have hterm := Finset.single_le_sum (f := fun m : ℕ ↦ (m : ℝ) ^ (r - 1))
        (fun m _ ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _)
        (Finset.mem_Icc.mpr ⟨le_rfl, (by omega : 1 ≤ (L - 1) / 2)⟩)
      simpa using hterm)
    (fun L hL ↦ by
      have hM_pos : (0 : ℝ) < ((L / 2 : ℕ) : ℝ) + 1 := by positivity
      have hint : (∫ x in (1 : ℝ)..(((L / 2 : ℕ) : ℝ) + 1), x ^ (r - 1)) ≤ 1 / (-r) := by
        rw [integral_rpow (Or.inr ⟨by intro h; apply hir.ne; linarith,
          notMem_uIcc_of_lt zero_lt_one hM_pos⟩), show (r - 1) + 1 = r by ring, Real.one_rpow,
          show ((((L / 2 : ℕ) : ℝ) + 1) ^ r - 1) / r =
            (1 - (((L / 2 : ℕ) : ℝ) + 1) ^ r) / (-r) by field_simp [hir.ne, hneg_r.ne']; ring]
        exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg hM_pos.le r]) hneg_r.le
      have hsand := (le_div_iff₀' hm_min_pos).mpr (sum_Icc_rpow_sandwich (L / 2) r).1
      simpa only [mul_one] using hsand.trans ((div_le_div_of_nonneg_right hint hm_min_pos.le).trans
        (le_add_of_nonneg_left zero_le_one)))
  exact ⟨c₁, c₂, hc₁, hc₂, fun L hL ↦ by
    simpa only [mul_one, show -(α - (2 - η)) = 2 - α - η by ring] using h L hL⟩

/-- Two-sided $\Theta$-bounds for the discrete Brillouin-zone lattice spectral sum in the
marginal regime (`α + d - 2 + η = 0`): `I_lat(α) = Θ(L^d log L)`. -/
theorem latticePowerLawSpectralSum_theta_marginal {d : ℕ} {A η α : ℝ}
    (hd : 1 ≤ d) (hA : 0 < A) (hmarg : α + (d : ℝ) - 2 + η = 0) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ L : ℕ, 3 ≤ L →
        c₁ * ((L : ℝ) ^ d * Real.log L) ≤ latticePowerLawSpectralSum d A η α L ∧
        latticePowerLawSpectralSum d A η α L ≤ c₂ * ((L : ℝ) ^ d * Real.log L) := by
  let r := α + (d : ℝ) - 2 + η
  have hr_eq : r - 1 = -1 := by dsimp [r]; linarith
  let m_min := min 1 ((2 : ℝ) ^ (r - 1))
  let m_max := max 1 ((2 : ℝ) ^ (r - 1))
  have hm_min_pos : 0 < m_min := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
  have hm_max_pos : 0 < m_max := lt_max_of_lt_left zero_lt_one
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := latticePowerLawSpectralSum_theta_of_sum_bounds
    (d := d) (A := A) (η := η) (α := α) (k₁ := (1 / 3) / m_max) (k₂ := 1 / m_min)
    hd hA (by positivity)
    (div_le_div₀ zero_le_one (by norm_num) hm_min_pos ((min_le_left _ _).trans (le_max_left _ _)))
    (g := fun L ↦ Real.log L) (fun L hL ↦ Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L)))
    (fun L hL ↦ by
      have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      have hM0_pos : (0 : ℝ) < (((L - 1) / 2 : ℕ) : ℝ) + 1 := by positivity
      have hint : (1 / 3 : ℝ) * Real.log L ≤
          ∫ x in (1 : ℝ)..((((L - 1) / 2 : ℕ) : ℝ) + 1), x ^ (r - 1) := by
        simp_rw [hr_eq, Real.rpow_neg_one]
        rw [integral_inv_of_pos zero_lt_one hM0_pos, div_one]
        have hL_half : (L : ℝ) / 2 ≤ (((L - 1) / 2 : ℕ) : ℝ) + 1 := by
          have : (L : ℝ) ≤ 2 * ((((L - 1) / 2 : ℕ) : ℝ) + 1) := by
            exact_mod_cast (by omega : L ≤ 2 * ((L - 1) / 2 + 1))
          linarith
        have hL_cube : (L : ℝ) ≤ ((L : ℝ) / 2) ^ 3 := by
          have h3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
          have hsq : (9 / 4 : ℝ) ≤ ((L : ℝ) / 2) ^ 2 := by nlinarith
          nlinarith
        have hlog_cube := (Real.log_le_log hL_pos hL_cube).trans_eq (Real.log_pow _ 3)
        linarith [Real.log_le_log (by positivity) hL_half]
      rw [div_mul_eq_mul_div, div_le_iff₀' hm_max_pos]
      exact hint.trans (sum_Icc_rpow_sandwich ((L - 1) / 2) r).2)
    (fun L hL ↦ by
      have hM_pos : (0 : ℝ) < ((L / 2 : ℕ) : ℝ) + 1 := by positivity
      have hint : (∫ x in (1 : ℝ)..(((L / 2 : ℕ) : ℝ) + 1), x ^ (r - 1)) ≤ Real.log L := by
        simp_rw [hr_eq, Real.rpow_neg_one]
        rw [integral_inv_of_pos zero_lt_one hM_pos, div_one]
        exact Real.log_le_log hM_pos (by exact_mod_cast (by omega : L / 2 + 1 ≤ L))
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀' hm_min_pos]
      exact (sum_Icc_rpow_sandwich (L / 2) r).1.trans hint)
  have hp_eq : ∀ L : ℕ, (L : ℝ) ^ (-(α - (2 - η))) = (L : ℝ) ^ d := fun L ↦ by
    rw [show -(α - (2 - η)) = (d : ℝ) by linarith, Real.rpow_natCast]
  exact ⟨c₁, c₂, hc₁, hc₂, fun L hL ↦ by simpa only [hp_eq L] using h L hL⟩

/-- Two-sided $\Theta$-bounds for the discrete Brillouin-zone lattice spectral sum in the
ultraviolet-dominated regime (`α + d - 2 + η > 0`): `I_lat(α) = Θ(L^d)`. -/
theorem latticePowerLawSpectralSum_theta_uv {d : ℕ} {A η α : ℝ}
    (hd : 1 ≤ d) (hA : 0 < A) (huv : 0 < α + (d : ℝ) - 2 + η) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ L : ℕ, 3 ≤ L →
        c₁ * (L : ℝ) ^ d ≤ latticePowerLawSpectralSum d A η α L ∧
        latticePowerLawSpectralSum d A η α L ≤ c₂ * (L : ℝ) ^ d := by
  let r := α + (d : ℝ) - 2 + η
  have hr_pos : 0 < r := huv
  let m_min := min 1 ((2 : ℝ) ^ (r - 1))
  let m_max := max 1 ((2 : ℝ) ^ (r - 1))
  have hm_min_pos : 0 < m_min := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
  have hm_max_pos : 0 < m_max := lt_max_of_lt_left zero_lt_one
  have h2_lt : (2 : ℝ) ^ (-r) < 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_zero.mpr hr_pos)
  have h2_nn : 0 ≤ (2 : ℝ) ^ (-r) := Real.rpow_nonneg (by norm_num) _
  let k_num := (1 - (2 : ℝ) ^ (-r)) * (2 : ℝ) ^ (-r) / r
  have hk_le : k_num / m_max ≤ (1 / r) / m_min := by
    refine div_le_div₀ (by positivity) (div_le_div_of_nonneg_right ?_ hr_pos.le)
      hm_min_pos ((min_le_left _ _).trans (le_max_left _ _))
    nlinarith [h2_lt.le]
  have hexp : (r - 1) + 1 = r := by ring
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := latticePowerLawSpectralSum_theta_of_sum_bounds
    (d := d) (A := A) (η := η) (α := α) (k₁ := k_num / m_max) (k₂ := (1 / r) / m_min)
    hd hA (div_pos (div_pos (mul_pos (sub_pos.mpr h2_lt)
      (Real.rpow_pos_of_pos (by norm_num) _)) hr_pos) hm_max_pos) hk_le
    (g := fun L ↦ (L : ℝ) ^ r) (fun L _ ↦ Real.rpow_nonneg (Nat.cast_nonneg L) r)
    (fun L hL ↦ by
      have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      have hM0_pos : (0 : ℝ) < (((L - 1) / 2 : ℕ) : ℝ) + 1 := by positivity
      have hint : (∫ x in (1 : ℝ)..((((L - 1) / 2 : ℕ) : ℝ) + 1), x ^ (r - 1)) =
          (((((L - 1) / 2 : ℕ) : ℝ) + 1) ^ r - 1) / r := by
        rw [integral_rpow (Or.inr ⟨by intro h; apply hr_pos.ne'; linarith,
          notMem_uIcc_of_lt zero_lt_one hM0_pos⟩), hexp, Real.one_rpow]
      have hge2 : (2 : ℝ) ≤ (((L - 1) / 2 : ℕ) : ℝ) + 1 := by
        have : (1 : ℝ) ≤ (((L - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (L - 1) / 2)
        linarith
      have h1le : 1 ≤ (2 : ℝ) ^ (-r) * ((((L - 1) / 2 : ℕ) : ℝ) + 1) ^ r := by
        calc
          (1 : ℝ) = (2 : ℝ) ^ (-r) * (2 : ℝ) ^ r := by
            rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
          _ ≤ (2 : ℝ) ^ (-r) * ((((L - 1) / 2 : ℕ) : ℝ) + 1) ^ r :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) hge2 hr_pos.le) h2_nn
      have hL_half : (L : ℝ) / 2 ≤ (((L - 1) / 2 : ℕ) : ℝ) + 1 := by
        have : (L : ℝ) ≤ 2 * ((((L - 1) / 2 : ℕ) : ℝ) + 1) := by
          exact_mod_cast (by omega : L ≤ 2 * ((L - 1) / 2 + 1))
        linarith
      have hx_pow : (2 : ℝ) ^ (-r) * (L : ℝ) ^ r ≤ ((((L - 1) / 2 : ℕ) : ℝ) + 1) ^ r := by
        rw [show (2 : ℝ) ^ (-r) * (L : ℝ) ^ r = ((L : ℝ) / 2) ^ r by
          rw [Real.div_rpow hL_pos.le (by norm_num), div_eq_mul_inv,
            ← Real.rpow_neg (by norm_num), mul_comm]]
        exact Real.rpow_le_rpow (by positivity) hL_half hr_pos.le
      have hint_lb : k_num * (L : ℝ) ^ r ≤
          ∫ x in (1 : ℝ)..((((L - 1) / 2 : ℕ) : ℝ) + 1), x ^ (r - 1) := by
        rw [hint, show k_num * (L : ℝ) ^ r =
          (1 - (2 : ℝ) ^ (-r)) * ((2 : ℝ) ^ (-r) * (L : ℝ) ^ r) / r by dsimp [k_num]; ring]
        refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hx_pow
          (sub_nonneg.mpr h2_lt.le)).trans ?_) hr_pos.le
        linarith [show (1 - (2 : ℝ) ^ (-r)) * ((((L - 1) / 2 : ℕ) : ℝ) + 1) ^ r =
          ((((L - 1) / 2 : ℕ) : ℝ) + 1) ^ r -
            (2 : ℝ) ^ (-r) * ((((L - 1) / 2 : ℕ) : ℝ) + 1) ^ r by ring]
      rw [div_mul_eq_mul_div, div_le_iff₀' hm_max_pos]
      exact hint_lb.trans (sum_Icc_rpow_sandwich ((L - 1) / 2) r).2)
    (fun L hL ↦ by
      have hM_pos : (0 : ℝ) < ((L / 2 : ℕ) : ℝ) + 1 := by positivity
      have hint_ub : (∫ x in (1 : ℝ)..(((L / 2 : ℕ) : ℝ) + 1), x ^ (r - 1)) ≤
          (1 / r) * (L : ℝ) ^ r := by
        rw [integral_rpow (Or.inr ⟨by intro h; apply hr_pos.ne'; linarith,
          notMem_uIcc_of_lt zero_lt_one hM_pos⟩), hexp, Real.one_rpow, one_div_mul_eq_div]
        have hM_pow := Real.rpow_le_rpow hM_pos.le
          (by exact_mod_cast (by omega : L / 2 + 1 ≤ L) : ((L / 2 : ℕ) : ℝ) + 1 ≤ L) hr_pos.le
        exact div_le_div_of_nonneg_right (by linarith) hr_pos.le
      rw [div_mul_eq_mul_div, le_div_iff₀' hm_min_pos]
      exact (sum_Icc_rpow_sandwich (L / 2) r).1.trans hint_ub)
  refine ⟨c₁, c₂, hc₁, hc₂, fun L hL ↦ ?_⟩
  have hpow : (L : ℝ) ^ (-(α - (2 - η))) * (L : ℝ) ^ r = (L : ℝ) ^ d := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr (by omega)), ← Real.rpow_natCast]
    congr 1; dsimp [r]; ring
  simpa only [hpow] using h L hL

private lemma spectralSum_sandwich {d : ℕ} {η α c_low c_high : ℝ}
    {S : (L : ℕ) → (Fin d → ZMod L) → ℝ}
    (hS : ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ n : Fin d → ZMod L, n ≠ 0 →
      c_low * (wavevecNorm n) ^ (-(2 - η)) ≤ S L n ∧
        S L n ≤ c_high * (wavevecNorm n) ^ (-(2 - η)))
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    latticePowerLawSpectralSum d c_low η α L ≤
      (∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L), S L n * (wavevecNorm n) ^ α) ∧
    (∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L), S L n * (wavevecNorm n) ^ α) ≤
      latticePowerLawSpectralSum d c_high η α L := by
  have hL2 : 2 ≤ L := by omega
  rw [latticePowerLawSpectralSum_eq_sum, latticePowerLawSpectralSum_eq_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun n hn ↦ ?_, Finset.sum_le_sum fun n hn ↦ ?_⟩
  · have hn0 := Finset.ne_of_mem_erase hn
    have hkn := wavevecNorm_pos_of_ne_zero hL2 hn0
    rw [show c_low * (wavevecNorm n) ^ (α - (2 - η)) =
      (c_low * (wavevecNorm n) ^ (-(2 - η))) * (wavevecNorm n) ^ α by
        rw [mul_assoc, ← Real.rpow_add hkn]; congr 2; ring]
    exact mul_le_mul_of_nonneg_right (hS L hL n hn0).1 (Real.rpow_pos_of_pos hkn α).le
  · have hn0 := Finset.ne_of_mem_erase hn
    have hkn := wavevecNorm_pos_of_ne_zero hL2 hn0
    rw [show c_high * (wavevecNorm n) ^ (α - (2 - η)) =
      (c_high * (wavevecNorm n) ^ (-(2 - η))) * (wavevecNorm n) ^ α by
        rw [mul_assoc, ← Real.rpow_add hkn]; congr 2; ring]
    exact mul_le_mul_of_nonneg_right (hS L hL n hn0).2 (Real.rpow_pos_of_pos hkn α).le

private lemma spectralSum_theta_transfer_aux {d : ℕ} {η α c_low c_high : ℝ}
    (g : ℕ → ℝ) (hg3 : 0 < g 3)
    (hlow : ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ a₁ ≤ a₂ ∧ ∀ L : ℕ, 3 ≤ L →
      a₁ * g L ≤ latticePowerLawSpectralSum d c_low η α L ∧
        latticePowerLawSpectralSum d c_low η α L ≤ a₂ * g L)
    (hhigh : ∃ b₁ b₂ : ℝ, 0 < b₁ ∧ b₁ ≤ b₂ ∧ ∀ L : ℕ, 3 ≤ L →
      b₁ * g L ≤ latticePowerLawSpectralSum d c_high η α L ∧
        latticePowerLawSpectralSum d c_high η α L ≤ b₂ * g L)
    (S : (L : ℕ) → (Fin d → ZMod L) → ℝ)
    (hS : ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ n : Fin d → ZMod L, n ≠ 0 →
      c_low * (wavevecNorm n) ^ (-(2 - η)) ≤ S L n ∧
        S L n ≤ c_high * (wavevecNorm n) ^ (-(2 - η))) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (L : ℕ) [NeZero L], 3 ≤ L →
        c₁ * g L ≤ (∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L), S L n * (wavevecNorm n) ^ α) ∧
        (∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L), S L n * (wavevecNorm n) ^ α) ≤ c₂ * g L := by
  obtain ⟨a₁, _, ha₁_pos, _, ha₁⟩ := hlow
  obtain ⟨_, b₂, _, _, hb₂⟩ := hhigh
  have h1_le : a₁ ≤ b₂ := by
    have hL3 := spectralSum_sandwich hS (α := α) (L := 3) le_rfl
    exact le_of_mul_le_mul_right
      ((ha₁ 3 le_rfl).1.trans (hL3.1.trans (hL3.2.trans (hb₂ 3 le_rfl).2))) hg3
  refine ⟨a₁, b₂, ha₁_pos, h1_le, fun L _ hL ↦ ?_⟩
  have hsand := spectralSum_sandwich hS (α := α) hL
  exact ⟨(ha₁ L hL).1.trans hsand.1, hsand.2.trans (hb₂ L hL).2⟩

/-- Transfer of IR-dominated $\Theta(L^{2 - \alpha - \eta})$ bounds to general structure factors. -/
theorem spectralSum_theta_of_powerLaw_bounds_ir {d : ℕ} {η α c_low c_high : ℝ}
    (hd : 1 ≤ d) (hc_low : 0 < c_low) (hc_le : c_low ≤ c_high)
    (hir : α + (d : ℝ) - 2 + η < 0)
    (S : (L : ℕ) → (Fin d → ZMod L) → ℝ)
    (hS : ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ n : Fin d → ZMod L, n ≠ 0 →
      c_low * (wavevecNorm n) ^ (-(2 - η)) ≤ S L n ∧
        S L n ≤ c_high * (wavevecNorm n) ^ (-(2 - η))) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (L : ℕ) [NeZero L], 3 ≤ L →
        c₁ * (L : ℝ) ^ (2 - α - η) ≤
          (∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L), S L n * (wavevecNorm n) ^ α) ∧
        (∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L), S L n * (wavevecNorm n) ^ α) ≤
          c₂ * (L : ℝ) ^ (2 - α - η) :=
  spectralSum_theta_transfer_aux (fun L : ℕ ↦ (L : ℝ) ^ (2 - α - η))
    (Real.rpow_pos_of_pos (by norm_num) _)
    (latticePowerLawSpectralSum_theta_ir hd hc_low hir)
    (latticePowerLawSpectralSum_theta_ir hd (lt_of_lt_of_le hc_low hc_le) hir) S hS

/-- Transfer of marginal $\Theta(L^d \log L)$ bounds to general structure factors. -/
theorem spectralSum_theta_of_powerLaw_bounds_marginal {d : ℕ} {η α c_low c_high : ℝ}
    (hd : 1 ≤ d) (hc_low : 0 < c_low) (hc_le : c_low ≤ c_high)
    (hmarg : α + (d : ℝ) - 2 + η = 0)
    (S : (L : ℕ) → (Fin d → ZMod L) → ℝ)
    (hS : ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ n : Fin d → ZMod L, n ≠ 0 →
      c_low * (wavevecNorm n) ^ (-(2 - η)) ≤ S L n ∧
        S L n ≤ c_high * (wavevecNorm n) ^ (-(2 - η))) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (L : ℕ) [NeZero L], 3 ≤ L →
        c₁ * ((L : ℝ) ^ d * Real.log L) ≤
          (∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L), S L n * (wavevecNorm n) ^ α) ∧
        (∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L), S L n * (wavevecNorm n) ^ α) ≤
          c₂ * ((L : ℝ) ^ d * Real.log L) :=
  spectralSum_theta_transfer_aux (fun L : ℕ ↦ (L : ℝ) ^ d * Real.log L)
    (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
    (latticePowerLawSpectralSum_theta_marginal hd hc_low hmarg)
    (latticePowerLawSpectralSum_theta_marginal hd (lt_of_lt_of_le hc_low hc_le) hmarg) S hS

/-- Transfer of UV-dominated $\Theta(L^d)$ bounds to general structure factors. -/
theorem spectralSum_theta_of_powerLaw_bounds_uv {d : ℕ} {η α c_low c_high : ℝ}
    (hd : 1 ≤ d) (hc_low : 0 < c_low) (hc_le : c_low ≤ c_high)
    (huv : 0 < α + (d : ℝ) - 2 + η)
    (S : (L : ℕ) → (Fin d → ZMod L) → ℝ)
    (hS : ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ n : Fin d → ZMod L, n ≠ 0 →
      c_low * (wavevecNorm n) ^ (-(2 - η)) ≤ S L n ∧
        S L n ≤ c_high * (wavevecNorm n) ^ (-(2 - η))) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (L : ℕ) [NeZero L], 3 ≤ L →
        c₁ * (L : ℝ) ^ d ≤
          (∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L), S L n * (wavevecNorm n) ^ α) ∧
        (∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L), S L n * (wavevecNorm n) ^ α) ≤
          c₂ * (L : ℝ) ^ d :=
  spectralSum_theta_transfer_aux (fun L : ℕ ↦ (L : ℝ) ^ d)
    (by norm_num)
    (latticePowerLawSpectralSum_theta_uv hd hc_low huv)
    (latticePowerLawSpectralSum_theta_uv hd (lt_of_lt_of_le hc_low hc_le) huv) S hS

/-- Combined three-regime structure factor transfer theorem for `S L n = Θ(|k(n)|^{-(2 - η)})`. -/
theorem spectralSum_theta_of_powerLaw_bounds {d : ℕ} {η α c_low c_high : ℝ}
    (hd : 1 ≤ d) (hc_low : 0 < c_low) (hc_le : c_low ≤ c_high)
    (S : (L : ℕ) → (Fin d → ZMod L) → ℝ)
    (hS : ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ n : Fin d → ZMod L, n ≠ 0 →
      c_low * (wavevecNorm n) ^ (-(2 - η)) ≤ S L n ∧
        S L n ≤ c_high * (wavevecNorm n) ^ (-(2 - η))) :
    (α + (d : ℝ) - 2 + η < 0 →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ (L : ℕ) [NeZero L], 3 ≤ L →
        c₁ * (L : ℝ) ^ (2 - α - η) ≤
          (∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L), S L n * (wavevecNorm n) ^ α) ∧
        (∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L), S L n * (wavevecNorm n) ^ α) ≤
          c₂ * (L : ℝ) ^ (2 - α - η)) ∧
    (α + (d : ℝ) - 2 + η = 0 →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ (L : ℕ) [NeZero L], 3 ≤ L →
        c₁ * ((L : ℝ) ^ d * Real.log L) ≤
          (∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L), S L n * (wavevecNorm n) ^ α) ∧
        (∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L), S L n * (wavevecNorm n) ^ α) ≤
          c₂ * ((L : ℝ) ^ d * Real.log L)) ∧
    (0 < α + (d : ℝ) - 2 + η →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ (L : ℕ) [NeZero L], 3 ≤ L →
        c₁ * (L : ℝ) ^ d ≤
          (∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L), S L n * (wavevecNorm n) ^ α) ∧
        (∑ n ∈ Finset.univ.erase (0 : Fin d → ZMod L), S L n * (wavevecNorm n) ^ α) ≤
          c₂ * (L : ℝ) ^ d) :=
  ⟨fun h ↦ spectralSum_theta_of_powerLaw_bounds_ir hd hc_low hc_le h S hS,
   fun h ↦ spectralSum_theta_of_powerLaw_bounds_marginal hd hc_low hc_le h S hS,
   fun h ↦ spectralSum_theta_of_powerLaw_bounds_uv hd hc_low hc_le h S hS⟩

/-- Two-dimensional spectral shape ratio scaling `I_shape = Θ(L^η)` when `η > 0`,
`S(L,n) = Θ(|k(n)|^{-(2 - η)})`, and `I_0 = ∑_{n ≠ 0} S(L,n) = Θ(L^2)`. -/
theorem shapeRatio_theta_two_dim {η c_low c_high c₀_low c₀_high : ℝ}
    (hη : 0 < η) (hc_low : 0 < c_low) (hc_le : c_low ≤ c_high)
    (hc₀_low : 0 < c₀_low) (hc₀_le : c₀_low ≤ c₀_high)
    (S : (L : ℕ) → (Fin 2 → ZMod L) → ℝ)
    (hS : ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ n : Fin 2 → ZMod L, n ≠ 0 →
      c_low * (wavevecNorm n) ^ (-(2 - η)) ≤ S L n ∧
        S L n ≤ c_high * (wavevecNorm n) ^ (-(2 - η)))
    (hI₀ : ∀ (L : ℕ) [NeZero L], 3 ≤ L →
      c₀_low * (L : ℝ) ^ 2 ≤ (∑ n ∈ Finset.univ.erase (0 : Fin 2 → ZMod L), S L n) ∧
        (∑ n ∈ Finset.univ.erase (0 : Fin 2 → ZMod L), S L n) ≤ c₀_high * (L : ℝ) ^ 2) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (L : ℕ) [NeZero L], 3 ≤ L →
        c₁ * (L : ℝ) ^ η ≤
          (∑ n ∈ Finset.univ.erase (0 : Fin 2 → ZMod L), S L n * (wavevecNorm n) ^ (-2 * η)) /
            (∑ n ∈ Finset.univ.erase (0 : Fin 2 → ZMod L), S L n) ∧
        (∑ n ∈ Finset.univ.erase (0 : Fin 2 → ZMod L), S L n * (wavevecNorm n) ^ (-2 * η)) /
            (∑ n ∈ Finset.univ.erase (0 : Fin 2 → ZMod L), S L n) ≤
          c₂ * (L : ℝ) ^ η := by
  have hir : (-2 * η) + ((2 : ℕ) : ℝ) - 2 + η < 0 := by norm_num; linarith
  obtain ⟨k₁, k₂, hk₁_pos, hk_le, hnum⟩ :=
    spectralSum_theta_of_powerLaw_bounds_ir (by omega : 1 ≤ 2) hc_low hc_le hir S hS
  have hc₀_high : 0 < c₀_high := lt_of_lt_of_le hc₀_low hc₀_le
  refine ⟨k₁ / c₀_high, k₂ / c₀_low, div_pos hk₁_pos hc₀_high,
    div_le_div₀ (lt_of_lt_of_le hk₁_pos hk_le).le hk_le hc₀_low hc₀_le, fun L _ hL ↦ ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden := hI₀ L hL; have hnum_L := hnum L hL
  have hexp : 2 - (-2 * η) - η = 2 + η := by ring
  have hpow : (L : ℝ) ^ (2 + η) / (L : ℝ) ^ 2 = (L : ℝ) ^ η := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hL_pos]; congr 1; ring
  have hnum_pos : 0 < k₁ * (L : ℝ) ^ (2 - (-2 * η) - η) :=
    mul_pos hk₁_pos (Real.rpow_pos_of_pos hL_pos _)
  refine ⟨?_, ?_⟩
  · rw [show (k₁ / c₀_high) * (L : ℝ) ^ η =
        (k₁ * (L : ℝ) ^ (2 - (-2 * η) - η)) / (c₀_high * (L : ℝ) ^ 2) by rw [hexp, ← hpow]; ring]
    rw [div_le_div_iff₀ (mul_pos hc₀_high (pow_pos hL_pos 2))
      (lt_of_lt_of_le (by positivity) hden.1)]
    exact mul_le_mul hnum_L.1 hden.2 (lt_of_lt_of_le (by positivity) hden.1).le
      (lt_of_lt_of_le hnum_pos hnum_L.1).le
  · rw [show (k₂ / c₀_low) * (L : ℝ) ^ η =
        (k₂ * (L : ℝ) ^ (2 - (-2 * η) - η)) / (c₀_low * (L : ℝ) ^ 2) by rw [hexp, ← hpow]; ring]
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hden.1)
      (mul_pos hc₀_low (pow_pos hL_pos 2))]
    exact mul_le_mul hnum_L.2 hden.1 (mul_pos hc₀_low (pow_pos hL_pos 2)).le
      (mul_pos (lt_of_lt_of_le hk₁_pos hk_le) (Real.rpow_pos_of_pos hL_pos _)).le

end Papers.arxiv_2609_09159
