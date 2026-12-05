module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Jangid, Aman Kumbhakar, Juliane U.
   Klamser, Tridib Sadhu, "Current fluctuations in a gas of active Ornstein-Uhlenbeck
   particles", arXiv:2608.25916 (v1), https://arxiv.org/abs/2608.25916. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25916.CumulantScaling
public import TauCeti.Analysis.Convex.Conjugate

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Legendre–Fenchel Large-Deviation Rate Functions and Asymptotic Tails

This module formalizes the Legendre–Fenchel large-deviation rate function for single-time current
fluctuations in an active Ornstein–Uhlenbeck gas, bridges it to `TauCeti.fenchelConjugate`, proves
its dynamical scaling law, derives the exact closed-form annealed large-deviation function together
with its super-Gaussian `q \ln q` tail, and establishes the `(2\sqrt{2}/3)\rho_a \lambda^{3/2}`
CGF asymptotics and `q^3 / (6 \rho_a^2)` large-deviation tails in the quenched-position ensembles:

* `largeDeviationRate`, `largeDeviationRate_coe_eq_fenchelConjugate`,
  `largeDeviationRate_mul_const` — Legendre–Fenchel large-deviation function, bridge to
  `TauCeti.fenchelConjugate`, and dynamical scaling law (`Main.tex` Eq. (3), `eq:ldf scaling`).
* `largeDeviationRate_scaledCgfAn_eq`, `tendsto_largeDeviationRate_scaledCgfAn_div_mul_log` —
  exact closed-form annealed large-deviation function and `q \ln q` tail (`Main.tex` line 151).
* `tendsto_scaledCgfQuAn_div_rpow`, `tendsto_scaledCgfQuQu_div_rpow`,
  `tendsto_largeDeviationRate_scaledCgfQuAn_div_cube`,
  `tendsto_largeDeviationRate_scaledCgfQuQu_div_cube` — `(2\sqrt{2}/3)\rho_a \lambda^{3/2}` CGF
  asymptotics and `q^3 / (6 \rho_a^2)` large-deviation tails (`Main.tex` line 151).

## Source correspondence

* `Main.tex` (`arXiv:2608.25916v1`), Section "Main results" (`eq:ldf scaling`, lines 145–154).

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2608_25916

/-! ### 1. Legendre–Fenchel large-deviation rate function and annealed `q \ln q` tail -/

/-- Legendre–Fenchel large-deviation function `\Phi(q) = \sup_{\lambda \in \mathbb{R}} (\lambda q -
\psi(\lambda))` associated with a CGF `\psi : \mathbb{R} \to \mathbb{R}`. -/
def largeDeviationRate (ψ : ℝ → ℝ) (q : ℝ) : ℝ :=
  sSup (Set.range fun lam : ℝ => lam * q - ψ lam)

@[simp]
theorem largeDeviationRate_apply (ψ : ℝ → ℝ) (q : ℝ) :
    largeDeviationRate ψ q = sSup (Set.range fun lam : ℝ => lam * q - ψ lam) := (rfl)

/-- Bridge to `TauCeti.fenchelConjugate`: whenever `\{\lambda q - \psi(\lambda)\}` is bounded above,
`largeDeviationRate ψ q` coincides in `EReal` with the canonical Fenchel conjugate of `\psi` under
the standard bilinear pairing `LinearMap.mul ℝ ℝ`. -/
theorem largeDeviationRate_coe_eq_fenchelConjugate {ψ : ℝ → ℝ} {q : ℝ}
    (hbdd : BddAbove (Set.range fun lam : ℝ => lam * q - ψ lam)) :
    (largeDeviationRate ψ q : EReal) =
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun lam => (ψ lam : EReal)) q := by
  rw [largeDeviationRate_apply, TauCeti.fenchelConjugate_apply]
  apply le_antisymm
  · induction htop :
        (⨆ x : ℝ, (((LinearMap.mul ℝ ℝ x q : ℝ) : EReal) - (ψ x : EReal))) using EReal.rec with
    | bot =>
        have h0 :=
          le_iSup (fun x : ℝ => (((LinearMap.mul ℝ ℝ x q : ℝ) : EReal) - (ψ x : EReal))) 0
        rw [htop] at h0
        have hcast0 : (((LinearMap.mul ℝ ℝ 0 q : ℝ) : EReal) - (ψ 0 : EReal)) =
            ((0 * q - ψ 0 : ℝ) : EReal) := by simp
        rw [hcast0] at h0
        exact absurd h0 (not_le_of_gt (EReal.bot_lt_coe _))
    | top => exact le_top
    | coe r =>
        rw [EReal.coe_le_coe_iff]
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨lam, rfl⟩
        rw [← EReal.coe_le_coe_iff, ← htop]
        have hcast : ((lam * q - ψ lam : ℝ) : EReal) =
            ((LinearMap.mul ℝ ℝ lam q : ℝ) : EReal) - (ψ lam : EReal) := by
          simp
        rw [hcast]
        exact le_iSup (fun x : ℝ => ((LinearMap.mul ℝ ℝ x q : ℝ) : EReal) - (ψ x : EReal)) lam
  · refine iSup_le fun lam => ?_
    have hcast : ((LinearMap.mul ℝ ℝ lam q : ℝ) : EReal) - (ψ lam : EReal) =
        ((lam * q - ψ lam : ℝ) : EReal) := by
      simp
    rw [hcast, EReal.coe_le_coe_iff]
    exact le_csSup hbdd ⟨lam, rfl⟩

/-- Exact dynamical scaling of the Legendre–Fenchel large-deviation function: if `\mu(\lambda) =
r\,\psi(\lambda)` with `r > 0`, then `\Phi_\mu(Q) = r\,\Phi_\psi(Q / r)` (`Main.tex` Eq. (3),
`eq:ldf scaling`). -/
theorem largeDeviationRate_mul_const {ψ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (Q : ℝ) :
    largeDeviationRate (fun lam => r * ψ lam) Q = r * largeDeviationRate ψ (Q / r) := by
  rw [largeDeviationRate_apply, largeDeviationRate_apply]
  have hrel : ∀ lam : ℝ, lam * Q - r * ψ lam = r * (lam * (Q / r) - ψ lam) := fun lam => by
    field_simp [hr.ne']
  by_cases hbdd : BddAbove (Set.range fun lam : ℝ => lam * (Q / r) - ψ lam)
  · refine csSup_eq_of_forall_le_of_forall_lt_exists_gt (Set.range_nonempty _) ?_ ?_
    · rintro _ ⟨lam, rfl⟩
      dsimp only
      rw [hrel lam]
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨lam, rfl⟩) hr.le
    · intro w hw
      have hw' : w / r < sSup (Set.range fun lam : ℝ => lam * (Q / r) - ψ lam) :=
        (div_lt_iff₀ hr).mpr (by linarith)
      obtain ⟨_, ⟨lam, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hw'
      refine ⟨lam * Q - r * ψ lam, ⟨lam, rfl⟩, ?_⟩
      rw [hrel lam]
      have hm := (div_lt_iff₀ hr).mp hlt
      linarith
  · have hbdd_lhs : ¬ BddAbove (Set.range fun lam : ℝ => lam * Q - r * ψ lam) := by
      rintro ⟨B, hB⟩
      refine hbdd ⟨B / r, ?_⟩
      rintro _ ⟨lam, rfl⟩
      rw [le_div_iff₀ hr]
      have h1 : lam * Q - r * ψ lam ≤ B := hB ⟨lam, rfl⟩
      linarith [hrel lam]
    rw [Real.sSup_of_not_bddAbove hbdd_lhs, Real.sSup_of_not_bddAbove hbdd, mul_zero]

/-- Exact closed-form Legendre–Fenchel large-deviation function for the dimensionless annealed CGF
`scaledCgfAn ρa ρb` when `\rho_a > 0`, `\rho_b \ge 0`, and `q > 0`. -/
theorem largeDeviationRate_scaledCgfAn_eq {ρa ρb q : ℝ} (hρa : 0 < ρa) (hρb : 0 ≤ ρb)
    (hq : 0 < q) :
    let uStar := (√(2 * π) * q + √(2 * π * q ^ 2 + 4 * ρa * ρb)) / (2 * ρa)
    largeDeviationRate (scaledCgfAn ρa ρb) q =
      q * Real.log uStar -
        (ρa * (uStar - 1) + ρb * (uStar⁻¹ - 1)) / √(2 * π) := by
  intro uStar
  have hs2pi : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hrad_pos : 0 < 2 * π * q ^ 2 + 4 * ρa * ρb := by positivity
  have hu_pos : 0 < uStar := by dsimp only [uStar]; positivity
  set lamStar : ℝ := Real.log uStar
  have hexp_star : Real.exp lamStar = uStar := Real.exp_log hu_pos
  have hquad : ρa * uStar ^ 2 - √(2 * π) * q * uStar - ρb = 0 := by
    have hsq_rad : √(2 * π * q ^ 2 + 4 * ρa * ρb) ^ 2 = 2 * π * q ^ 2 + 4 * ρa * ρb :=
      Real.sq_sqrt hrad_pos.le
    have hsq2pi : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
    set R : ℝ := √(2 * π * q ^ 2 + 4 * ρa * ρb)
    set S : ℝ := √(2 * π)
    have hR2 : R ^ 2 - S ^ 2 * q ^ 2 = 4 * ρa * ρb := by
      dsimp only [R, S]
      rw [hsq_rad, hsq2pi]
      ring
    have hu_def : uStar = (S * q + R) / (2 * ρa) := rfl
    rw [hu_def]
    field_simp [hρa.ne']
    linear_combination hR2
  have hstat : ρa * uStar - ρb * uStar⁻¹ = √(2 * π) * q := by
    field_simp [hu_pos.ne']
    linarith
  let valStar : ℝ :=
    q * Real.log uStar - (ρa * (uStar - 1) + ρb * (uStar⁻¹ - 1)) / √(2 * π)
  have hpoint : ∀ lam : ℝ, lam * q - scaledCgfAn ρa ρb lam ≤ valStar := fun lam => by
    rw [scaledCgfAn_apply]
    set δ : ℝ := lam - lamStar
    have hlam : lam = lamStar + δ := by dsimp [δ]; ring
    have he1 : Real.exp lam = uStar * Real.exp δ := by
      rw [hlam, Real.exp_add, hexp_star]
    have he2 : Real.exp (-lam) = uStar⁻¹ * Real.exp (-δ) := by
      rw [hlam, neg_add, Real.exp_add, Real.exp_neg, hexp_star]
    have hineq1 : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
    have hineq2 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    have hq_eq : q = (ρa * uStar - ρb * uStar⁻¹) / √(2 * π) := by
      rw [hstat, mul_div_cancel_left₀ q hs2pi.ne']
    have hdiff : valStar - (lam * q -
        (ρa * (Real.exp lam - 1) + ρb * (Real.exp (-lam) - 1)) / √(2 * π)) =
        (ρa * uStar * (Real.exp δ - 1 - δ) + ρb * uStar⁻¹ * (Real.exp (-δ) - 1 + δ)) /
          √(2 * π) := by
      have hv_def : valStar =
          q * lamStar - (ρa * (uStar - 1) + ρb * (uStar⁻¹ - 1)) / √(2 * π) := rfl
      rw [hv_def, he1, he2, hlam, hq_eq]
      ring
    have hnn1 : 0 ≤ ρa * uStar * (Real.exp δ - 1 - δ) :=
      mul_nonneg (by positivity) (by linarith)
    have hnn2 : 0 ≤ ρb * uStar⁻¹ * (Real.exp (-δ) - 1 + δ) :=
      mul_nonneg (by positivity) (by linarith)
    have hnn : 0 ≤ (ρa * uStar * (Real.exp δ - 1 - δ) +
        ρb * uStar⁻¹ * (Real.exp (-δ) - 1 + δ)) / √(2 * π) :=
      div_nonneg (add_nonneg hnn1 hnn2) hs2pi.le
    linarith
  have hattain : lamStar * q - scaledCgfAn ρa ρb lamStar = valStar := by
    rw [scaledCgfAn_apply]
    dsimp only [valStar, lamStar]
    rw [Real.exp_log hu_pos, Real.exp_neg, Real.exp_log hu_pos]
    ring
  rw [largeDeviationRate_apply]
  exact csSup_eq_of_forall_le_of_forall_lt_exists_gt (Set.range_nonempty _)
    (by rintro _ ⟨lam, rfl⟩; exact hpoint lam)
    (fun w hw => ⟨valStar, ⟨lamStar, hattain⟩, hw⟩)

/-- Super-Gaussian `q \ln q` large-deviation tail in the annealed ensembles (`Main.tex` line 151):
for `\rho_a > 0` and `\rho_b \ge 0`, `\Phi_{\mathrm{an}}(q) / (q \ln q) \to 1` as
`q \to +\infty`. -/
theorem tendsto_largeDeviationRate_scaledCgfAn_div_mul_log {ρa ρb : ℝ}
    (hρa : 0 < ρa) (hρb : 0 ≤ ρb) :
    Tendsto (fun q : ℝ => largeDeviationRate (scaledCgfAn ρa ρb) q / (q * Real.log q))
      atTop (𝓝 1) := by
  have hlog_inv : Tendsto (fun q : ℝ => 1 / Real.log q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  set s2pi : ℝ := √(2 * π)
  have hs2pi : 0 < s2pi := Real.sqrt_pos.mpr (by positivity)
  set cLower : ℝ := s2pi / ρa
  have hcLower : 0 < cLower := by dsimp [cLower]; positivity
  set cUpper : ℝ := (s2pi + √(2 * π + 4 * ρa * ρb)) / (2 * ρa)
  have hcUpper : 0 < cUpper := by dsimp [cUpper]; positivity
  let lowerFn : ℝ → ℝ := fun q =>
    1 + (Real.log cLower - (ρa * cUpper + ρb * cLower⁻¹) / s2pi) * (1 / Real.log q)
  let upperFn : ℝ → ℝ := fun q =>
    1 + (Real.log cUpper + (ρa + ρb) / s2pi) * (1 / Real.log q)
  have hlow_lim : Tendsto lowerFn atTop (𝓝 1) := by
    dsimp only [lowerFn]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hlog_inv.const_mul _)
  have hupp_lim : Tendsto upperFn atTop (𝓝 1) := by
    dsimp only [upperFn]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hlog_inv.const_mul _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hupp_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with q hq
    have hq1 : 1 ≤ q := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hq
    have hq_pos : 0 < q := lt_of_lt_of_le one_pos hq1
    have hlogq : 1 ≤ Real.log q := by
      simpa using Real.log_le_log (Real.exp_pos 1) hq
    have hlogq_pos : 0 < Real.log q := lt_of_lt_of_le one_pos hlogq
    have hden_pos : 0 < q * Real.log q := mul_pos hq_pos hlogq_pos
    rw [largeDeviationRate_scaledCgfAn_eq hρa hρb hq_pos]
    set uStar := (√(2 * π) * q + √(2 * π * q ^ 2 + 4 * ρa * ρb)) / (2 * ρa)
    have hu_low : cLower * q ≤ uStar := by
      have hrad : √(2 * π) * q ≤ √(2 * π * q ^ 2 + 4 * ρa * ρb) := by
        have hq_sq : √((2 * π) * q ^ 2) = √(2 * π) * q := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hq_pos.le]
        rw [← hq_sq]
        exact Real.sqrt_le_sqrt (by linarith [show 0 ≤ 4 * ρa * ρb by positivity])
      have h2 : cLower * q * (2 * ρa) = 2 * (√(2 * π) * q) := by
        dsimp only [cLower, s2pi]
        field_simp [hρa.ne']
      dsimp only [uStar]
      rw [le_div_iff₀ (by positivity), h2]
      linarith
    have hq2_ge1 : 1 ≤ q ^ 2 := by nlinarith [hq1]
    have h4_le : 4 * ρa * ρb ≤ 4 * ρa * ρb * q ^ 2 :=
      le_mul_of_one_le_right (by positivity) hq2_ge1
    have hu_upp : uStar ≤ cUpper * q := by
      have hrad : √(2 * π * q ^ 2 + 4 * ρa * ρb) ≤ √(2 * π + 4 * ρa * ρb) * q := by
        have hq_sq : √((2 * π + 4 * ρa * ρb) * q ^ 2) = √(2 * π + 4 * ρa * ρb) * q := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hq_pos.le]
        rw [← hq_sq]
        exact Real.sqrt_le_sqrt (by linarith)
      have h2 : cUpper * q = (√(2 * π) * q + √(2 * π + 4 * ρa * ρb) * q) / (2 * ρa) := by
        dsimp only [cUpper, s2pi]
        ring
      dsimp only [uStar]
      rw [h2, div_le_div_iff_of_pos_right (by positivity)]
      linarith
    have hlog_u : Real.log cLower + Real.log q ≤ Real.log uStar := by
      rw [← Real.log_mul hcLower.ne' hq_pos.ne']
      exact Real.log_le_log (mul_pos hcLower hq_pos) hu_low
    have hinv_u : uStar⁻¹ ≤ cLower⁻¹ * q := by
      have h1 : cLower * 1 ≤ uStar :=
        (mul_le_mul_of_nonneg_left hq1 hcLower.le).trans hu_low
      rw [mul_one] at h1
      calc uStar⁻¹ ≤ cLower⁻¹ := inv_anti₀ hcLower h1
        _ ≤ cLower⁻¹ * q := le_mul_of_one_le_right (inv_nonneg.mpr hcLower.le) hq1
    have hnum_low : q * (Real.log cLower + Real.log q) -
        ((ρa * cUpper + ρb * cLower⁻¹) / s2pi) * q ≤
        q * Real.log uStar - (ρa * (uStar - 1) + ρb * (uStar⁻¹ - 1)) / s2pi := by
      have h1 : q * (Real.log cLower + Real.log q) ≤ q * Real.log uStar :=
        mul_le_mul_of_nonneg_left hlog_u hq_pos.le
      have h2 : ρa * (uStar - 1) + ρb * (uStar⁻¹ - 1) ≤ (ρa * cUpper + ρb * cLower⁻¹) * q := by
        have ha1 : ρa * (uStar - 1) ≤ ρa * (cUpper * q) :=
          mul_le_mul_of_nonneg_left (by linarith) hρa.le
        have hb1 : ρb * (uStar⁻¹ - 1) ≤ ρb * (cLower⁻¹ * q) :=
          mul_le_mul_of_nonneg_left (by linarith) hρb
        linarith
      have h2d := div_le_div_of_nonneg_right h2 hs2pi.le
      rw [mul_div_right_comm] at h2d
      linarith
    rw [le_div_iff₀ hden_pos]
    have hid : lowerFn q * (q * Real.log q) =
        q * (Real.log cLower + Real.log q) -
          ((ρa * cUpper + ρb * cLower⁻¹) / s2pi) * q := by
      dsimp only [lowerFn]
      field_simp [hlogq_pos.ne', hs2pi.ne']
      ring
    change lowerFn q * (q * Real.log q) ≤
      q * Real.log uStar - (ρa * (uStar - 1) + ρb * (uStar⁻¹ - 1)) / s2pi
    linarith
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with q hq
    have hq1 : 1 ≤ q := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hq
    have hq_pos : 0 < q := lt_of_lt_of_le one_pos hq1
    have hlogq : 1 ≤ Real.log q := by
      simpa using Real.log_le_log (Real.exp_pos 1) hq
    have hlogq_pos : 0 < Real.log q := lt_of_lt_of_le one_pos hlogq
    have hden_pos : 0 < q * Real.log q := mul_pos hq_pos hlogq_pos
    rw [largeDeviationRate_scaledCgfAn_eq hρa hρb hq_pos]
    set uStar := (√(2 * π) * q + √(2 * π * q ^ 2 + 4 * ρa * ρb)) / (2 * ρa)
    have hu_pos : 0 < uStar := by dsimp only [uStar]; positivity
    have hq2_ge1 : 1 ≤ q ^ 2 := by nlinarith [hq1]
    have h4_le : 4 * ρa * ρb ≤ 4 * ρa * ρb * q ^ 2 :=
      le_mul_of_one_le_right (by positivity) hq2_ge1
    have hu_upp : uStar ≤ cUpper * q := by
      have hrad : √(2 * π * q ^ 2 + 4 * ρa * ρb) ≤ √(2 * π + 4 * ρa * ρb) * q := by
        have hq_sq : √((2 * π + 4 * ρa * ρb) * q ^ 2) = √(2 * π + 4 * ρa * ρb) * q := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hq_pos.le]
        rw [← hq_sq]
        exact Real.sqrt_le_sqrt (by linarith)
      have h2 : cUpper * q = (√(2 * π) * q + √(2 * π + 4 * ρa * ρb) * q) / (2 * ρa) := by
        dsimp only [cUpper, s2pi]
        ring
      dsimp only [uStar]
      rw [h2, div_le_div_iff_of_pos_right (by positivity)]
      linarith
    have hlog_u : Real.log uStar ≤ Real.log cUpper + Real.log q := by
      rw [← Real.log_mul hcUpper.ne' hq_pos.ne']
      exact Real.log_le_log hu_pos hu_upp
    have hsub_low : -(ρa + ρb) ≤ ρa * (uStar - 1) + ρb * (uStar⁻¹ - 1) := by
      have ha1 : -ρa ≤ ρa * (uStar - 1) := by nlinarith [hu_pos.le]
      have hb1 : -ρb ≤ ρb * (uStar⁻¹ - 1) := by nlinarith [inv_nonneg.mpr hu_pos.le]
      linarith
    have hnum_upp : q * Real.log uStar - (ρa * (uStar - 1) + ρb * (uStar⁻¹ - 1)) / s2pi ≤
        q * (Real.log cUpper + Real.log q) + (ρa + ρb) / s2pi * q := by
      have h1 : q * Real.log uStar ≤ q * (Real.log cUpper + Real.log q) :=
        mul_le_mul_of_nonneg_left hlog_u hq_pos.le
      have h2 : -((ρa * (uStar - 1) + ρb * (uStar⁻¹ - 1)) / s2pi) ≤
          (ρa + ρb) / s2pi * q := by
        have h2a : -((ρa * (uStar - 1) + ρb * (uStar⁻¹ - 1)) / s2pi) ≤
            (ρa + ρb) / s2pi := by
          rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hs2pi.le
        have h2b : (ρa + ρb) / s2pi ≤ (ρa + ρb) / s2pi * q :=
          le_mul_of_one_le_right (by positivity) hq1
        exact h2a.trans h2b
      linarith
    rw [div_le_iff₀ hden_pos]
    have hid : upperFn q * (q * Real.log q) =
        q * (Real.log cUpper + Real.log q) + (ρa + ρb) / s2pi * q := by
      dsimp only [upperFn]
      field_simp [hlogq_pos.ne', hs2pi.ne']
      ring
    change q * Real.log uStar - (ρa * (uStar - 1) + ρb * (uStar⁻¹ - 1)) / s2pi ≤
      upperFn q * (q * Real.log q)
    linarith

/-! ### 2. Quenched `\lambda^{3/2}` CGF asymptotics and `q^3` large-deviation tails -/

private lemma quenched_log_integral_sandwich {lam : ℝ} (hlam : 1 ≤ lam) :
    (2 / 3) * lam ^ (3 / 2 : ℝ) - √lam * Real.log (16 * √lam) ≤
      ∫ z in Ioi (0 : ℝ), Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc z) ∧
      ∫ z in Ioi (0 : ℝ), Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc z) ≤
        (2 / 3) * lam ^ (3 / 2 : ℝ) + Real.log 2 * √lam + 1 := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam
  have hsqrt1 : 1 ≤ √lam := Real.one_le_sqrt.mpr hlam
  have hsqrt_pos : 0 < √lam := lt_of_lt_of_le one_pos hsqrt1
  have hrpow32 : √lam ^ 3 = lam ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (lam ^ (1 / 2 : ℝ)) 3,
      ← Real.rpow_mul hlam_pos.le]
    congr 1; norm_num
  let f : ℝ → ℝ := fun z => Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc z)
  have hf_int : IntegrableOn f (Ioi (0 : ℝ)) := integrableOn_log_half_erfc_Ioi lam
  have hf_nonneg : ∀ z : ℝ, 0 ≤ f z := fun z => by
    dsimp only [f]
    refine Real.log_nonneg ?_
    have hexp1 : 1 ≤ Real.exp lam := Real.one_le_exp hlam_pos.le
    have herfc_nn := (TauCeti.Real.erfc_pos z).le
    nlinarith
  have hsplit_set : Ioi (0 : ℝ) = Ioc 0 (√lam) ∪ Ioi (√lam) :=
    (Ioc_union_Ioi_eq_Ioi hsqrt_pos.le).symm
  have hf_Ioc : IntegrableOn f (Ioc 0 (√lam)) :=
    hf_int.mono_set (Ioc_subset_Ioi_self)
  have hf_Ioi_s : IntegrableOn f (Ioi (√lam)) :=
    hf_int.mono_set (Ioi_subset_Ioi hsqrt_pos.le)
  have hpoly_int : ∀ c : ℝ, ∫ z in Ioc 0 (√lam), ((lam - z ^ 2) + c) =
      (2 / 3) * lam ^ (3 / 2 : ℝ) + c * √lam := fun c => by
    rw [← intervalIntegral.integral_of_le hsqrt_pos.le]
    let P : ℝ → ℝ := fun z => (lam + c) * z - z ^ 3 / 3
    have hP : ∀ x ∈ uIcc 0 (√lam), HasDerivAt P ((lam - x ^ 2) + c) x := fun x _ => by
      have hd1 : HasDerivAt (fun z : ℝ => (lam + c) * z) (lam + c) x := by
        simpa using (hasDerivAt_id x).const_mul (lam + c)
      have hd2 : HasDerivAt (fun z : ℝ => z ^ 3 / 3) (x ^ 2) x :=
        ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
      exact (hd1.sub hd2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP
      (((continuous_const.sub (continuous_pow 2)).add continuous_const).intervalIntegrable _ _)]
    dsimp only [P]
    have hsq : √lam ^ 2 = lam := Real.sq_sqrt hlam_pos.le
    have hcube : √lam ^ 3 = lam * √lam := by rw [pow_succ', hsq, mul_comm]
    rw [← hrpow32, hcube]
    ring
  refine ⟨?_, ?_⟩
  · have hbirn : ∀ z ∈ Ioc 0 (√lam),
        (lam - z ^ 2) - Real.log (16 * √lam) ≤ f z := fun z hz => by
      have hz_pos : 0 < z := hz.1
      have hz_le : z ≤ √lam := hz.2
      have hbq := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ (√2 * z)
      rw [gaussianQ_eq_erfc_div_two, mul_div_cancel_left₀ z (Real.sqrt_pos.mpr two_pos).ne'] at hbq
      have hpdf : 2 * gaussianPDFReal 0 1 (√2 * z) = √(2 / π) * Real.exp (-z ^ 2) := by
        rw [gaussianPDFReal_def]
        simp only [sub_zero, NNReal.coe_one, mul_one]
        rw [mul_pow, Real.sq_sqrt zero_le_two, show -(2 * z ^ 2) / 2 = -z ^ 2 by ring,
          Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
        have hsq2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
        field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr pi_pos).ne']
        rw [hsq2]
      rw [hpdf] at hbq
      have hrad_den : √((√2 * z) ^ 2 + 4) + √2 * z ≤ 4 * √lam := by
        have hz2 : z ^ 2 ≤ lam := by
          calc z ^ 2 ≤ √lam ^ 2 := pow_le_pow_left₀ hz_pos.le hz_le 2
            _ = lam := Real.sq_sqrt hlam_pos.le
        have h6 : √((√2 * z) ^ 2 + 4) ≤ √6 * √lam := by
          rw [mul_pow, Real.sq_sqrt zero_le_two, ← Real.sqrt_sq hsqrt_pos.le,
            ← Real.sqrt_mul (by norm_num), Real.sq_sqrt hlam_pos.le]
          exact Real.sqrt_le_sqrt (by linarith)
        have hsum_c : √6 + √2 ≤ (4 : ℝ) := by
          have hs6 : √(6 : ℝ) ≤ 5 / 2 := by
            rw [Real.sqrt_le_iff]; norm_num
          have hs2 : √(2 : ℝ) ≤ 3 / 2 := by
            rw [Real.sqrt_le_iff]; norm_num
          linarith
        have hz_s2 : √2 * z ≤ √2 * √lam :=
          mul_le_mul_of_nonneg_left hz_le (Real.sqrt_nonneg 2)
        have h4 : (√6 + √2) * √lam ≤ 4 * √lam :=
          mul_le_mul_of_nonneg_right hsum_c hsqrt_pos.le
        linarith
      have hpi_c : (1 / 2 : ℝ) ≤ √(2 / π) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        rw [le_div_iff₀ pi_pos]
        linarith [pi_lt_four]
      have herfc_low : Real.exp (-z ^ 2) / (8 * √lam) ≤ TauCeti.Real.erfc z / 2 := by
        have hden_pos : 0 < √((√2 * z) ^ 2 + 4) + √2 * z := by positivity
        calc Real.exp (-z ^ 2) / (8 * √lam)
            = (1 / 2) * Real.exp (-z ^ 2) / (4 * √lam) := by ring
          _ ≤ √(2 / π) * Real.exp (-z ^ 2) / (4 * √lam) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hpi_c (Real.exp_pos _).le) (by positivity)
          _ ≤ √(2 / π) * Real.exp (-z ^ 2) / (√((√2 * z) ^ 2 + 4) + √2 * z) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos hrad_den
          _ ≤ TauCeti.Real.erfc z / 2 := hbq.le
      have hexp_half : Real.exp lam / 2 ≤ Real.exp lam - 1 := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hel : Real.exp 1 ≤ Real.exp lam := Real.exp_le_exp.mpr hlam
        linarith
      have harg_low : Real.exp (lam - z ^ 2) / (16 * √lam) ≤
          1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc z := by
        have hprod : (Real.exp lam / 2) * (Real.exp (-z ^ 2) / (8 * √lam)) ≤
            (Real.exp lam - 1) * (TauCeti.Real.erfc z / 2) :=
          mul_le_mul hexp_half herfc_low (by positivity) (by linarith [Real.exp_pos lam])
        have hid : (Real.exp lam / 2) * (Real.exp (-z ^ 2) / (8 * √lam)) =
            Real.exp (lam - z ^ 2) / (16 * √lam) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
        linarith
      dsimp only [f]
      have hlog_mono := Real.log_le_log (by positivity) harg_low
      rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hlog_mono
      exact hlog_mono
    have hlow_int : IntegrableOn (fun z : ℝ => (lam - z ^ 2) - Real.log (16 * √lam))
        (Ioc 0 (√lam)) :=
      ((continuous_const.sub (continuous_pow 2)).sub continuous_const).integrableOn_Ioc
    have htail_nn : 0 ≤ ∫ z in Ioi (√lam), f z :=
      setIntegral_nonneg measurableSet_Ioi fun z _ => hf_nonneg z
    have hunion_eq : ∫ z in Ioi (0 : ℝ), f z =
        (∫ z in Ioc 0 (√lam), f z) + ∫ z in Ioi (√lam), f z := by
      rw [hsplit_set, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hf_Ioc hf_Ioi_s]
    have hIoc_ge : (2 / 3) * lam ^ (3 / 2 : ℝ) - √lam * Real.log (16 * √lam) ≤
        ∫ z in Ioc 0 (√lam), f z := by
      calc (2 / 3) * lam ^ (3 / 2 : ℝ) - √lam * Real.log (16 * √lam)
          = ∫ z in Ioc 0 (√lam), ((lam - z ^ 2) + (-Real.log (16 * √lam))) := by
              rw [hpoly_int (-Real.log (16 * √lam))]; ring
        _ = ∫ z in Ioc 0 (√lam), ((lam - z ^ 2) - Real.log (16 * √lam)) :=
              setIntegral_congr_fun measurableSet_Ioc fun z _ => by ring
        _ ≤ ∫ z in Ioc 0 (√lam), f z :=
              setIntegral_mono_on hlow_int hf_Ioc measurableSet_Ioc hbirn
    linarith
  · rw [hsplit_set, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hf_Ioc hf_Ioi_s]
    have hupp_Ioc : ∫ z in Ioc 0 (√lam), f z ≤
        (2 / 3) * lam ^ (3 / 2 : ℝ) + Real.log 2 * √lam := by
      have hdom_int : IntegrableOn (fun z : ℝ => (lam - z ^ 2) + Real.log 2) (Ioc 0 (√lam)) :=
        ((continuous_const.sub (continuous_pow 2)).add continuous_const).integrableOn_Ioc
      rw [← hpoly_int (Real.log 2)]
      refine setIntegral_mono_on hf_Ioc hdom_int measurableSet_Ioc fun z hz => ?_
      have hz2 : z ^ 2 ≤ lam := by
        calc z ^ 2 ≤ √lam ^ 2 := pow_le_pow_left₀ hz.1.le hz.2 2
          _ = lam := Real.sq_sqrt hlam_pos.le
      have herfc := erfc_le_exp_neg_sq hz.1.le
      have harg_le : 1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc z ≤
          2 * Real.exp (lam - z ^ 2) := by
        have h1 : (Real.exp lam - 1) / 2 * TauCeti.Real.erfc z ≤
            Real.exp lam * Real.exp (-z ^ 2) := by
          calc (Real.exp lam - 1) / 2 * TauCeti.Real.erfc z
              ≤ Real.exp lam * TauCeti.Real.erfc z :=
                mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos lam])
                  (TauCeti.Real.erfc_pos z).le
            _ ≤ Real.exp lam * Real.exp (-z ^ 2) :=
                mul_le_mul_of_nonneg_left herfc (Real.exp_pos lam).le
        have h2 : Real.exp lam * Real.exp (-z ^ 2) = Real.exp (lam - z ^ 2) := by
          rw [sub_eq_add_neg, Real.exp_add]
        have h3 : 1 ≤ Real.exp (lam - z ^ 2) := Real.one_le_exp (by linarith)
        linarith
      dsimp only [f]
      have hlog_le := Real.log_le_log (one_add_half_erfc_pos lam z) harg_le
      rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at hlog_le
      linarith
    have hupp_tail : ∫ z in Ioi (√lam), f z ≤ 1 := by
      let g : ℝ → ℝ := fun z => Real.exp (-(z - √lam))
      have hg_int : IntegrableOn g (Ioi (√lam)) := by
        have h0 : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi (0 : ℝ)) :=
          integrableOn_exp_neg_Ioi 0
        have h1 : ∀ z : ℝ, (Ioi (√lam)).indicator g z =
            (Ioi (0 : ℝ)).indicator (fun u => Real.exp (-u)) (z - √lam) := fun z => by
          by_cases hz : √lam < z
          · have hz' : 0 < z - √lam := sub_pos.mpr hz
            simp [g, hz, hz']
          · have hz' : ¬ (0 < z - √lam) := by linarith
            simp [hz, hz']
        refine (integrable_indicator_iff measurableSet_Ioi).mp ?_
        rw [funext h1]
        have hcomp := (integrable_indicator_iff measurableSet_Ioi).mpr h0
        exact hcomp.comp_sub_right (√lam)
      have hg_val : ∫ z in Ioi (√lam), g z = 1 := by
        have h1 : ∀ z : ℝ, (Ioi (√lam)).indicator g z =
            (Ioi (0 : ℝ)).indicator (fun u => Real.exp (-u)) (z - √lam) := fun z => by
          by_cases hz : √lam < z
          · have hz' : 0 < z - √lam := sub_pos.mpr hz
            simp [g, hz, hz']
          · have hz' : ¬ (0 < z - √lam) := by linarith
            simp [hz, hz']
        rw [← integral_indicator measurableSet_Ioi]
        simp_rw [h1]
        rw [integral_sub_right_eq_self (fun u => (Ioi (0 : ℝ)).indicator (fun v => Real.exp (-v)) u)
          (√lam), integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi]
        simp
      rw [← hg_val]
      refine setIntegral_mono_on hf_Ioi_s hg_int measurableSet_Ioi fun z hz => ?_
      change √lam < z at hz
      dsimp only [f, g]
      have hlog1 := Real.log_le_sub_one_of_pos (one_add_half_erfc_pos lam z)
      have herfc := erfc_le_exp_neg_sq (hsqrt_pos.trans hz).le
      have hquad_ge : lam + (z - √lam) ≤ z ^ 2 := by
        have hsq : √lam ^ 2 = lam := Real.sq_sqrt hlam_pos.le
        nlinarith [hsqrt1, sq_nonneg (z - √lam)]
      calc Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc z)
          ≤ (Real.exp lam - 1) / 2 * TauCeti.Real.erfc z := by linarith
        _ ≤ Real.exp lam * Real.exp (-z ^ 2) := by
            calc (Real.exp lam - 1) / 2 * TauCeti.Real.erfc z
                ≤ Real.exp lam * TauCeti.Real.erfc z :=
                  mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos lam])
                    (TauCeti.Real.erfc_pos z).le
              _ ≤ Real.exp lam * Real.exp (-z ^ 2) :=
                  mul_le_mul_of_nonneg_left herfc (Real.exp_pos lam).le
        _ = Real.exp (lam - z ^ 2) := by rw [sub_eq_add_neg, Real.exp_add]
        _ ≤ Real.exp (-(z - √lam)) := Real.exp_le_exp.mpr (by linarith)
    linarith

private lemma tendsto_quenched_log_integral_div_rpow :
    Tendsto (fun lam : ℝ =>
      (∫ z in Ioi (0 : ℝ), Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc z)) /
        lam ^ (3 / 2 : ℝ)) atTop (𝓝 (2 / 3)) := by
  have hlog_div : Tendsto (fun lam : ℝ => Real.log lam / lam) atTop (𝓝 0) := by
    refine (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [Real.rpow_one]
  have hinv : Tendsto (fun lam : ℝ => 1 / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hinv32 : Tendsto (fun lam : ℝ => lam ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  let lowFn : ℝ → ℝ := fun lam =>
    2 / 3 - Real.log 16 * (1 / lam) - (1 / 2) * (Real.log lam / lam)
  let uppFn : ℝ → ℝ := fun lam =>
    2 / 3 + Real.log 2 * (1 / lam) + lam ^ (-(3 / 2 : ℝ))
  have hlow_lim : Tendsto lowFn atTop (𝓝 (2 / 3)) := by
    dsimp only [lowFn]
    simpa using ((tendsto_const_nhds (x := (2 / 3 : ℝ))).sub (hinv.const_mul _)).sub
      (hlog_div.const_mul _)
  have hupp_lim : Tendsto uppFn atTop (𝓝 (2 / 3)) := by
    dsimp only [uppFn]
    simpa using ((tendsto_const_nhds (x := (2 / 3 : ℝ))).add (hinv.const_mul _)).add hinv32
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hupp_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam
    have h32_pos : 0 < lam ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
    obtain ⟨hL, _⟩ := quenched_log_integral_sandwich hlam
    rw [le_div_iff₀ h32_pos]
    have hsqrt_mul : (1 / lam) * lam ^ (3 / 2 : ℝ) = √lam := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg_one, ← Real.rpow_add hlam_pos]
      congr 1; norm_num
    have hlog16 : Real.log (16 * √lam) = Real.log 16 + (1 / 2) * Real.log lam := by
      rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hlam_pos).ne',
        Real.log_sqrt hlam_pos.le]
      ring
    have hid : lowFn lam * lam ^ (3 / 2 : ℝ) =
        (2 / 3) * lam ^ (3 / 2 : ℝ) - √lam * Real.log (16 * √lam) := by
      dsimp only [lowFn]
      rw [hlog16, sub_mul, sub_mul, mul_assoc (Real.log 16), hsqrt_mul,
        show (1 / 2) * (Real.log lam / lam) * lam ^ (3 / 2 : ℝ) =
          (1 / 2) * Real.log lam * ((1 / lam) * lam ^ (3 / 2 : ℝ)) by ring, hsqrt_mul]
      ring
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam
    have h32_pos : 0 < lam ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
    obtain ⟨_, hU⟩ := quenched_log_integral_sandwich hlam
    rw [div_le_iff₀ h32_pos]
    have hsqrt_mul : (1 / lam) * lam ^ (3 / 2 : ℝ) = √lam := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg_one, ← Real.rpow_add hlam_pos]
      congr 1; norm_num
    have hneg_mul : lam ^ (-(3 / 2 : ℝ)) * lam ^ (3 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hlam_pos]; norm_num
    have hid : uppFn lam * lam ^ (3 / 2 : ℝ) =
        (2 / 3) * lam ^ (3 / 2 : ℝ) + Real.log 2 * √lam + 1 := by
      dsimp only [uppFn]
      rw [add_mul, add_mul, mul_assoc (Real.log 2), hsqrt_mul, hneg_mul]
    linarith

/-- Large-`\lambda` asymptotic `\tilde{\mu}_{\mathrm{qu},\mathrm{an}}(\lambda) / \lambda^{3/2} \to
(2\sqrt{2}/3)\,\rho_a` as `\lambda \to +\infty` (`Main.tex` line 151). -/
theorem tendsto_scaledCgfQuAn_div_rpow (ρa ρb : ℝ) :
    Tendsto (fun lam : ℝ => scaledCgfQuAn ρa ρb lam / lam ^ (3 / 2 : ℝ))
      atTop (𝓝 (2 * √2 / 3 * ρa)) := by
  have hb_zero : Tendsto (fun lam : ℝ =>
      (∫ z in Ioi (0 : ℝ), Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc z)) /
        lam ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
    have hdom : Tendsto (fun lam : ℝ => (1 / √π) * lam ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul (1 / √π)
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam
    have h32_pos : 0 < lam ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h32_pos]
    have hexp_le1 : |Real.exp (-lam) - 1| ≤ 1 := by
      have h0 := (Real.exp_pos (-lam)).le
      have h1 : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [abs_le]; constructor <;> linarith
    have hint_le : |∫ z in Ioi (0 : ℝ),
        Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc z)| ≤ 1 / √π := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ z in Ioi (0 : ℝ), Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc z)‖
          ≤ ∫ z in Ioi (0 : ℝ),
              ‖Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc z)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ z in Ioi (0 : ℝ), TauCeti.Real.erfc z := by
            refine setIntegral_mono_on (integrableOn_log_half_erfc_Ioi (-lam)).norm
              integrableOn_erfc_Ioi measurableSet_Ioi fun z hz => ?_
            rw [Real.norm_eq_abs]
            calc |Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc z)|
                ≤ |Real.exp (-lam) - 1| * TauCeti.Real.erfc z :=
                  abs_log_one_add_half_erfc_le_erfc (-lam) (le_of_lt hz)
              _ ≤ 1 * TauCeti.Real.erfc z :=
                  mul_le_mul_of_nonneg_right hexp_le1 (TauCeti.Real.erfc_pos z).le
              _ = TauCeti.Real.erfc z := one_mul _
        _ = 1 / √π := integral_Ioi_erfc
    rw [Real.rpow_neg hlam_pos.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hint_le h32_pos.le
  have hcomb := ((tendsto_quenched_log_integral_div_rpow.const_mul ρa).add
    (hb_zero.const_mul ρb)).const_mul √2
  have hlim : √2 * (ρa * (2 / 3) + ρb * 0) = 2 * √2 / 3 * ρa := by ring
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam _
  rw [scaledCgfQuAn_apply, integral_add ((integrableOn_log_half_erfc_Ioi lam).const_mul ρa)
    ((integrableOn_log_half_erfc_Ioi (-lam)).const_mul ρb), integral_const_mul, integral_const_mul]
  ring

/-- Large-`\lambda` asymptotic `\tilde{\mu}_{\mathrm{qu},\mathrm{qu}}(x, \lambda) / \lambda^{3/2}
\to (2\sqrt{2}/3)\,\rho_a` for every `x > 0` as `\lambda \to +\infty` (`Main.tex` line 151). -/
theorem tendsto_scaledCgfQuQu_div_rpow {x : ℝ} (hx : 0 < x) (ρa ρb : ℝ) :
    Tendsto (fun lam : ℝ => scaledCgfQuQu ρa ρb x lam / lam ^ (3 / 2 : ℝ))
      atTop (𝓝 (2 * √2 / 3 * ρa)) := by
  have herfc_x_Ioi : IntegrableOn (fun w : ℝ => TauCeti.Real.erfc (x * w)) (Ioi (0 : ℝ)) := by
    refine ((integrable_exp_neg_mul_sq (sq_pos_of_pos hx)).integrableOn).mono'
      (TauCeti.Real.continuous_erfc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    rw [Real.norm_of_nonneg (TauCeti.Real.erfc_pos _).le]
    calc TauCeti.Real.erfc (x * w) ≤ Real.exp (-(x * w) ^ 2) :=
          erfc_le_exp_neg_sq (mul_nonneg hx.le (le_of_lt hw))
      _ = Real.exp (-x ^ 2 * w ^ 2) := by congr 1; ring
  have herfc_x_val : ∫ w in Ioi (0 : ℝ), TauCeti.Real.erfc (x * w) = 1 / (x * √π) := by
    rw [MeasureTheory.integral_comp_mul_left_Ioi TauCeti.Real.erfc 0 hx, mul_zero,
      integral_Ioi_erfc, smul_eq_mul]
    field_simp [hx.ne']
  have ha_lim : Tendsto (fun lam : ℝ =>
      (∫ z : ℝ, Real.log (Real.exp lam + (1 - Real.exp lam) / 2 * TauCeti.Real.erfc z) *
        TauCeti.Real.erfc (x * z)) / lam ^ (3 / 2 : ℝ)) atTop (𝓝 (4 / 3)) := by
    have hsub_zero : Tendsto (fun lam : ℝ =>
        ((∫ z : ℝ, Real.log (Real.exp lam + (1 - Real.exp lam) / 2 * TauCeti.Real.erfc z) *
          TauCeti.Real.erfc (x * z)) -
          2 * ∫ w in Ioi (0 : ℝ),
            Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc w)) /
          lam ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
      have hdom : Tendsto (fun lam : ℝ => (1 / (x * √π)) * lam ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
          (1 / (x * √π))
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
      have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam
      have h32_pos : 0 < lam ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
      let g : ℝ → ℝ := fun w =>
        Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc w) * TauCeti.Real.erfc (-x * w)
      have hg_eq : ∫ z : ℝ,
          Real.log (Real.exp lam + (1 - Real.exp lam) / 2 * TauCeti.Real.erfc z) *
            TauCeti.Real.erfc (x * z) = ∫ w : ℝ, g w := by
        have hneg := Measure.integral_comp_mul_left
          (fun z : ℝ => Real.log (Real.exp lam + (1 - Real.exp lam) / 2 * TauCeti.Real.erfc z) *
            TauCeti.Real.erfc (x * z)) (-1)
        simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hneg
        rw [← hneg]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        dsimp only [g]
        rw [TauCeti.Real.erfc_neg]
        congr 2 <;> ring
      have hg_int : Integrable g volume := by
        have hi := (integrable_log_erfc_mul_erfc hx lam).comp_mul_left' (by norm_num : (-1 : ℝ) ≠ 0)
        refine hi.congr (ae_of_all _ fun w => ?_)
        dsimp only [g, Function.comp_def]
        rw [neg_one_mul, TauCeti.Real.erfc_neg]
        congr 2 <;> ring
      have hlog_bounds : ∀ w : ℝ,
          0 ≤ Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc w) ∧
            Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc w) ≤ lam := fun w => by
        have hexp1 : 1 ≤ Real.exp lam := Real.one_le_exp hlam_pos.le
        have herfc_nn := (TauCeti.Real.erfc_pos w).le
        have herfc_2 := (TauCeti.Real.erfc_lt_two w).le
        refine ⟨Real.log_nonneg (by nlinarith), ?_⟩
        have hle : 1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc w ≤ Real.exp lam := by nlinarith
        simpa using Real.log_le_log (one_add_half_erfc_pos lam w) hle
      have hIoi_split : ∫ w in Ioi (0 : ℝ), g w =
          2 * (∫ w in Ioi (0 : ℝ), Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc w)) -
            ∫ w in Ioi (0 : ℝ),
              Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc w) *
                TauCeti.Real.erfc (x * w) := by
        have hi1 := (integrableOn_log_half_erfc_Ioi lam).const_mul 2
        have hi2 : IntegrableOn (fun w : ℝ =>
            Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc w) *
              TauCeti.Real.erfc (x * w)) (Ioi (0 : ℝ)) := by
          refine (herfc_x_Ioi.const_mul lam).mono'
            ((Continuous.log (continuous_const.add (continuous_const.mul
              TauCeti.Real.continuous_erfc)) fun w => (one_add_half_erfc_pos lam w).ne').mul
              (TauCeti.Real.continuous_erfc.comp
                (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with w _
          obtain ⟨h0, hl⟩ := hlog_bounds w
          rw [Real.norm_of_nonneg (mul_nonneg h0 (TauCeti.Real.erfc_pos _).le)]
          exact mul_le_mul_of_nonneg_right hl (TauCeti.Real.erfc_pos _).le
        rw [← integral_const_mul, ← integral_sub hi1 hi2]
        refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
        dsimp only [g]
        rw [show -x * w = -(x * w) by ring, TauCeti.Real.erfc_neg]
        ring
      rw [hg_eq, ← intervalIntegral.integral_Iic_add_Ioi hg_int.integrableOn hg_int.integrableOn,
        hIoi_split]
      have hrem_eq : (∫ w in Iic (0 : ℝ), g w) +
          (2 * (∫ w in Ioi (0 : ℝ), Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc w)) -
            ∫ w in Ioi (0 : ℝ),
              Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc w) *
                TauCeti.Real.erfc (x * w)) -
          2 * ∫ w in Ioi (0 : ℝ), Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc w) =
          (∫ w in Iic (0 : ℝ), g w) -
            ∫ w in Ioi (0 : ℝ),
              Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc w) *
                TauCeti.Real.erfc (x * w) := by ring
      rw [hrem_eq]
      have hleft_nn : 0 ≤ ∫ w in Iic (0 : ℝ), g w :=
        setIntegral_nonneg measurableSet_Iic fun w _ =>
          mul_nonneg (hlog_bounds w).1 (TauCeti.Real.erfc_pos _).le
      have hleft_le : ∫ w in Iic (0 : ℝ), g w ≤ lam / (x * √π) := by
        have hi_erfc_Iic : IntegrableOn (fun w : ℝ => lam * TauCeti.Real.erfc (-x * w))
            (Iic (0 : ℝ)) := by
          have hme : MeasurableEmbedding (fun w : ℝ => -w) :=
            (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
          have h1 := herfc_x_Ioi.const_mul lam
          have h2 : IntegrableOn (fun w : ℝ => lam * TauCeti.Real.erfc (x * w)) (Ici (0 : ℝ)) :=
            Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h1
          rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hme.integrableOn_map_iff]
          simp only [Function.comp_def, neg_preimage, neg_Iic, neg_zero]
          exact h2.congr_fun
            (fun w _ => by dsimp only; rw [mul_neg, neg_mul, neg_neg]) measurableSet_Ici
        have hval_Iic : ∫ w in Iic (0 : ℝ), lam * TauCeti.Real.erfc (-x * w) =
            lam / (x * √π) := by
          have hc := integral_comp_neg_Iic (0 : ℝ)
            (fun w : ℝ => lam * TauCeti.Real.erfc (x * w))
          simp only [neg_zero, mul_neg] at hc
          have hcongr : ∫ w in Iic (0 : ℝ), lam * TauCeti.Real.erfc (-x * w) =
              ∫ w in Iic (0 : ℝ), lam * TauCeti.Real.erfc (-(x * w)) :=
            setIntegral_congr_fun measurableSet_Iic fun w _ => by rw [neg_mul]
          rw [hcongr, hc, integral_const_mul, herfc_x_val]; ring
        rw [← hval_Iic]
        exact setIntegral_mono_on hg_int.integrableOn hi_erfc_Iic measurableSet_Iic fun w _ =>
          mul_le_mul_of_nonneg_right (hlog_bounds w).2 (TauCeti.Real.erfc_pos _).le
      have hright_nn : 0 ≤ ∫ w in Ioi (0 : ℝ),
          Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc w) *
            TauCeti.Real.erfc (x * w) :=
        setIntegral_nonneg measurableSet_Ioi fun w _ =>
          mul_nonneg (hlog_bounds w).1 (TauCeti.Real.erfc_pos _).le
      have hright_le : ∫ w in Ioi (0 : ℝ),
          Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc w) *
            TauCeti.Real.erfc (x * w) ≤ lam / (x * √π) := by
        have hval_Ioi : ∫ w in Ioi (0 : ℝ), lam * TauCeti.Real.erfc (x * w) = lam / (x * √π) := by
          rw [integral_const_mul, herfc_x_val]; ring
        rw [← hval_Ioi]
        have hi2 : IntegrableOn (fun w : ℝ =>
            Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc w) *
              TauCeti.Real.erfc (x * w)) (Ioi (0 : ℝ)) := by
          refine (herfc_x_Ioi.const_mul lam).mono'
            ((Continuous.log (continuous_const.add (continuous_const.mul
              TauCeti.Real.continuous_erfc)) fun w => (one_add_half_erfc_pos lam w).ne').mul
              (TauCeti.Real.continuous_erfc.comp
                (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with w _
          obtain ⟨h0, hl⟩ := hlog_bounds w
          rw [Real.norm_of_nonneg (mul_nonneg h0 (TauCeti.Real.erfc_pos _).le)]
          exact mul_le_mul_of_nonneg_right hl (TauCeti.Real.erfc_pos _).le
        exact setIntegral_mono_on hi2 (herfc_x_Ioi.const_mul lam) measurableSet_Ioi fun w _ =>
          mul_le_mul_of_nonneg_right (hlog_bounds w).2 (TauCeti.Real.erfc_pos _).le
      have hdiff_abs : |(∫ w in Iic (0 : ℝ), g w) -
          ∫ w in Ioi (0 : ℝ),
            Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc w) *
              TauCeti.Real.erfc (x * w)| ≤ lam / (x * √π) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs, abs_div, abs_of_pos h32_pos]
      have hrpow_div : lam / lam ^ (3 / 2 : ℝ) = lam ^ (-(1 / 2 : ℝ)) := by
        nth_rw 1 [← Real.rpow_one lam]
        rw [← Real.rpow_sub hlam_pos]
        congr 1; norm_num
      calc |(∫ w in Iic (0 : ℝ), g w) -
            ∫ w in Ioi (0 : ℝ),
              Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc w) *
                TauCeti.Real.erfc (x * w)| / lam ^ (3 / 2 : ℝ)
          ≤ (lam / (x * √π)) / lam ^ (3 / 2 : ℝ) :=
            div_le_div_of_nonneg_right hdiff_abs h32_pos.le
        _ = (1 / (x * √π)) * (lam / lam ^ (3 / 2 : ℝ)) := by ring
        _ = (1 / (x * √π)) * lam ^ (-(1 / 2 : ℝ)) := by rw [hrpow_div]
    have hmain := hsub_zero.add (tendsto_quenched_log_integral_div_rpow.const_mul 2)
    have h43 : 0 + 2 * (2 / 3 : ℝ) = 4 / 3 := by ring
    rw [h43] at hmain
    exact hmain.congr fun lam => by ring
  have hb_zero : Tendsto (fun lam : ℝ =>
      (∫ z : ℝ, Real.log (Real.exp (-lam) + (1 - Real.exp (-lam)) / 2 * TauCeti.Real.erfc z) *
        TauCeti.Real.erfc (x * z)) / lam ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
    let C : ℝ := 1 / (x * √π) + 2 / √π
    have hdom : Tendsto (fun lam : ℝ => C * lam ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam
    have h32_pos : 0 < lam ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
    let h : ℝ → ℝ := fun z =>
      Real.log (Real.exp (-lam) + (1 - Real.exp (-lam)) / 2 * TauCeti.Real.erfc z) *
        TauCeti.Real.erfc (x * z)
    have hh_int : Integrable h volume := integrable_log_erfc_mul_erfc hx (-lam)
    have hint_le : |∫ z : ℝ, h z| ≤ C * lam := by
      have hrew : ∀ z : ℝ,
          Real.exp (-lam) + (1 - Real.exp (-lam)) / 2 * TauCeti.Real.erfc z =
            1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc (-z) := fun z => by
        rw [TauCeti.Real.erfc_neg]; ring
      let env : ℝ → ℝ := fun z =>
        if 0 < z then lam * TauCeti.Real.erfc (x * z) else 2 * TauCeti.Real.erfc (-z)
      have henv_Ioi : IntegrableOn env (Ioi (0 : ℝ)) :=
        IntegrableOn.congr_fun (herfc_x_Ioi.const_mul lam)
          (fun z hz => by dsimp only [env]; rw [ite_eq_left (mem_Ioi.mp hz)]) measurableSet_Ioi
      have henv_Iic : IntegrableOn env (Iic (0 : ℝ)) := by
        have hme : MeasurableEmbedding (fun z : ℝ => -z) :=
          (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
        have h2 : IntegrableOn (fun z : ℝ => 2 * TauCeti.Real.erfc z) (Ici (0 : ℝ)) :=
          Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_erfc_Ioi.const_mul 2)
        have hmap : IntegrableOn (fun z : ℝ => 2 * TauCeti.Real.erfc (-z)) (Iic (0 : ℝ)) := by
          rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hme.integrableOn_map_iff]
          simpa only [Function.comp_def, neg_preimage, neg_Iic, neg_zero, neg_neg] using h2
        exact hmap.congr_fun (fun z hz => by
          dsimp only [env]; rw [ite_eq_right (not_lt.mpr (mem_Iic.mp hz))]) measurableSet_Iic
      have henv_int : Integrable env volume := by
        rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
        exact henv_Iic.union henv_Ioi
      have hpbound : ∀ z : ℝ, ‖h z‖ ≤ env z := fun z => by
        dsimp only [h, env]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.Real.erfc_pos _).le]
        by_cases hz : 0 < z
        · rw [ite_eq_left hz]
          have h1 : Real.exp (-lam) ≤
              Real.exp (-lam) + (1 - Real.exp (-lam)) / 2 * TauCeti.Real.erfc z := by
            have he1 : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have her := (TauCeti.Real.erfc_pos z).le
            nlinarith
          have h2 : Real.exp (-lam) + (1 - Real.exp (-lam)) / 2 * TauCeti.Real.erfc z ≤ 1 := by
            have he1 : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have her := (TauCeti.Real.erfc_lt_two z).le
            nlinarith
          have hlog_abs : |Real.log (Real.exp (-lam) +
              (1 - Real.exp (-lam)) / 2 * TauCeti.Real.erfc z)| ≤ lam := by
            rw [abs_le]
            refine ⟨?_, ?_⟩
            · have hl := Real.log_le_log (Real.exp_pos _) h1
              rwa [Real.log_exp] at hl
            · have hl := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) h1) h2
              rw [Real.log_one] at hl; linarith
          exact mul_le_mul_of_nonneg_right hlog_abs (TauCeti.Real.erfc_pos _).le
        · rw [ite_eq_right hz, hrew z]
          have hz_nn : 0 ≤ -z := by linarith [not_lt.mp hz]
          have hexp_le1 : |Real.exp (-lam) - 1| ≤ 1 := by
            have h0 := (Real.exp_pos (-lam)).le
            have h1 : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            rw [abs_le]; constructor <;> linarith
          have hl := abs_log_one_add_half_erfc_le_erfc (-lam) hz_nn
          have hl1 : |Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc (-z))| ≤
              TauCeti.Real.erfc (-z) := by
            calc |Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc (-z))|
                ≤ |Real.exp (-lam) - 1| * TauCeti.Real.erfc (-z) := hl
              _ ≤ 1 * TauCeti.Real.erfc (-z) :=
                  mul_le_mul_of_nonneg_right hexp_le1 (TauCeti.Real.erfc_pos _).le
              _ = TauCeti.Real.erfc (-z) := one_mul _
          calc |Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc (-z))| *
                TauCeti.Real.erfc (x * z)
              ≤ TauCeti.Real.erfc (-z) * 2 :=
                mul_le_mul hl1 (TauCeti.Real.erfc_lt_two _).le
                  (TauCeti.Real.erfc_pos _).le (TauCeti.Real.erfc_pos _).le
            _ = 2 * TauCeti.Real.erfc (-z) := by ring
      have henv_val : ∫ z : ℝ, env z = (2 / √π) + lam / (x * √π) := by
        rw [← intervalIntegral.integral_Iic_add_Ioi henv_Iic henv_Ioi]
        have hv1 : ∫ z in Iic (0 : ℝ), env z = 2 / √π := by
          have hc1 : ∫ z in Iic (0 : ℝ), env z =
              ∫ z in Iic (0 : ℝ), 2 * TauCeti.Real.erfc (-z) :=
            setIntegral_congr_fun measurableSet_Iic fun z hz => by
              dsimp [env]; rw [ite_eq_right (not_lt.mpr hz)]
          have hc2 := integral_comp_neg_Iic (0 : ℝ) (fun z : ℝ => 2 * TauCeti.Real.erfc z)
          simp only [neg_zero] at hc2
          rw [hc1, hc2, integral_const_mul, integral_Ioi_erfc]; ring
        have hv2 : ∫ z in Ioi (0 : ℝ), env z = lam / (x * √π) := by
          have hc1 : ∫ z in Ioi (0 : ℝ), env z =
              ∫ z in Ioi (0 : ℝ), lam * TauCeti.Real.erfc (x * z) :=
            setIntegral_congr_fun measurableSet_Ioi fun z hz => by
              dsimp only [env]; rw [ite_eq_left (mem_Ioi.mp hz)]
          rw [hc1, integral_const_mul, herfc_x_val]; ring
        rw [hv1, hv2]
      rw [← Real.norm_eq_abs]
      calc ‖∫ z : ℝ, h z‖ ≤ ∫ z : ℝ, ‖h z‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ z : ℝ, env z := integral_mono hh_int.norm henv_int hpbound
        _ = (2 / √π) + lam / (x * √π) := henv_val
        _ ≤ (2 / √π) * lam + (1 / (x * √π)) * lam := by
            have h2l : 2 / √π ≤ (2 / √π) * lam :=
              le_mul_of_one_le_right (by positivity) hlam
            have hxl : lam / (x * √π) = (1 / (x * √π)) * lam := by ring
            linarith
        _ = C * lam := by dsimp [C]; ring
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h32_pos]
    have hrpow_div : lam / lam ^ (3 / 2 : ℝ) = lam ^ (-(1 / 2 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one lam]
      rw [← Real.rpow_sub hlam_pos]
      congr 1; norm_num
    calc |∫ z : ℝ, h z| / lam ^ (3 / 2 : ℝ)
        ≤ (C * lam) / lam ^ (3 / 2 : ℝ) := div_le_div_of_nonneg_right hint_le h32_pos.le
      _ = C * (lam / lam ^ (3 / 2 : ℝ)) := by ring
      _ = C * lam ^ (-(1 / 2 : ℝ)) := by rw [hrpow_div]
  have hcomb := ((ha_lim.const_mul ρa).add (hb_zero.const_mul ρb)).const_mul (1 / √2)
  have hlim : (1 / √2) * (ρa * (4 / 3) + ρb * 0) = 2 * √2 / 3 * ρa := by
    have hsq2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt two_pos.le
    field_simp [(Real.sqrt_pos.mpr two_pos).ne']
    rw [hsq2]
    ring
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam _
  rw [scaledCgfQuQu_apply]
  have hia := integrable_log_erfc_mul_erfc hx lam
  have hib := integrable_log_erfc_mul_erfc hx (-lam)
  have hsplit : ∫ z : ℝ,
      (ρa * Real.log (Real.exp lam + (1 - Real.exp lam) / 2 * TauCeti.Real.erfc z) +
        ρb * Real.log (Real.exp (-lam) + (1 - Real.exp (-lam)) / 2 * TauCeti.Real.erfc z)) *
        TauCeti.Real.erfc (x * z) =
      ρa * (∫ z : ℝ, Real.log (Real.exp lam + (1 - Real.exp lam) / 2 * TauCeti.Real.erfc z) *
          TauCeti.Real.erfc (x * z)) +
        ρb * (∫ z : ℝ,
          Real.log (Real.exp (-lam) + (1 - Real.exp (-lam)) / 2 * TauCeti.Real.erfc z) *
            TauCeti.Real.erfc (x * z)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hia.const_mul ρa)
      (hib.const_mul ρb)]
    exact integral_congr_ae (ae_of_all _ fun z => by dsimp only; ring)
  rw [hsplit]; ring

/-- Abelian/Tauberian Legendre–Fenchel cube-tail theorem: if `\psi(\lambda) / \lambda^{3/2} \to A
> 0` as `\lambda \to +\infty` and `\psi` satisfies an affine lower bound on `(-\infty, 0]` and on
`[0, \infty)`, then `largeDeviationRate ψ q / q ^ 3 → 4 / (27 * A ^ 2)` as `q \to +\infty`. -/
private lemma tendsto_largeDeviationRate_div_cube_of_rpow_three_halves
    {ψ : ℝ → ℝ} {A C0 B0 C1 : ℝ} (hA : 0 < A) (hC0 : 0 ≤ C0) (_hB0 : 0 ≤ B0) (hC1 : 0 ≤ C1)
    (hneg_low : ∀ lam ≤ 0, -C0 + B0 * lam ≤ ψ lam)
    (hpos_low : ∀ lam ≥ 0, -C1 ≤ ψ lam)
    (htend : Tendsto (fun lam : ℝ => ψ lam / lam ^ (3 / 2 : ℝ)) atTop (𝓝 A)) :
    Tendsto (fun q : ℝ => largeDeviationRate ψ q / q ^ 3) atTop (𝓝 (4 / (27 * A ^ 2))) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  -- Choose a small relative tolerance `η > 0` so both `4/(27(A+η)^2)` and `4/(27(A-η)^2)` lie
  -- within `δ / 2` of `4 / (27 A^2)`.
  have hcont_inv : ContinuousAt (fun c : ℝ => 4 / (27 * c ^ 2)) A :=
    continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) (by positivity)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hcont_inv (δ / 2) (half_pos hδ)
  set η : ℝ := min (A / 2) (r / 2)
  have hη_pos : 0 < η := lt_min (half_pos hA) (half_pos hr_pos)
  have hA_sub_pos : 0 < A - η := by dsimp [η]; linarith [min_le_left (A / 2) (r / 2)]
  have hA_add_pos : 0 < A + η := by linarith
  have hclose_sub : |4 / (27 * (A - η) ^ 2) - 4 / (27 * A ^ 2)| < δ / 2 := by
    have hd : dist (A - η) A < r := by
      rw [Real.dist_eq, show A - η - A = -η by ring, abs_neg, abs_of_pos hη_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
    simpa [Real.dist_eq] using hr_ball hd
  have hclose_add : |4 / (27 * (A + η) ^ 2) - 4 / (27 * A ^ 2)| < δ / 2 := by
    have hd : dist (A + η) A < r := by
      rw [Real.dist_eq, show A + η - A = η by ring, abs_of_pos hη_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
    simpa [Real.dist_eq] using hr_ball hd
  obtain ⟨L0, hL0⟩ := Metric.tendsto_atTop.mp htend η hη_pos
  set L : ℝ := max 1 L0
  have hL1 : 1 ≤ L := le_max_left 1 L0
  have hL_asymp : ∀ lam ≥ L, (A - η) * lam ^ (3 / 2 : ℝ) ≤ ψ lam ∧
      ψ lam ≤ (A + η) * lam ^ (3 / 2 : ℝ) := by
    intro lam hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos (hL1.trans hlam)
    have h32_pos : 0 < lam ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
    have hb := hL0 lam ((le_max_right 1 L0).trans hlam)
    rw [Real.dist_eq, abs_lt] at hb
    exact ⟨(le_div_iff₀ h32_pos).mp (by linarith), (div_le_iff₀ h32_pos).mp (by linarith)⟩
  -- Cubic Young polynomial bound for all `lam ≥ 0` and `c > 0`:
  have hyoung : ∀ {c q lam : ℝ}, 0 < c → 0 ≤ q → 0 ≤ lam →
      lam * q - c * lam ^ (3 / 2 : ℝ) ≤ 4 * q ^ 3 / (27 * c ^ 2) := by
    intro c q lam hc hq hlam
    set t : ℝ := √lam
    have ht : 0 ≤ t := Real.sqrt_nonneg lam
    have ht2 : t ^ 2 = lam := Real.sq_sqrt hlam
    have ht3 : t ^ 3 = lam ^ (3 / 2 : ℝ) := by
      dsimp only [t]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (lam ^ (1 / 2 : ℝ)) 3,
        ← Real.rpow_mul hlam]
      congr 1; norm_num
    rw [← ht3, ← ht2]
    have hident : 4 * q ^ 3 / (27 * c ^ 2) - (t ^ 2 * q - c * t ^ 3) =
        c * (t - 2 * q / (3 * c)) ^ 2 * (t + q / (3 * c)) := by
      field_simp [hc.ne']; ring
    have hnn : 0 ≤ c * (t - 2 * q / (3 * c)) ^ 2 * (t + q / (3 * c)) := by positivity
    linarith
  set Q1 : ℝ := max (B0 + 1) ((3 * (A + η) / 2) * √L)
  -- Choose `Q` large enough that `(L q + C1 + C0) / q^3 < δ / 2` as well.
  set M_lin : ℝ := L + C1 + C0 + 1
  have hM_pos : 0 < M_lin := by positivity
  set Q : ℝ := max Q1 (max 1 (√(2 * M_lin / δ)))
  refine ⟨Q, fun q hq => ?_⟩
  have hq_Q1 : Q1 ≤ q := le_trans (le_max_left _ _) hq
  have hq1 : 1 ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq
  have hq_pos : 0 < q := lt_of_lt_of_le one_pos hq1
  have hq_rad : √(2 * M_lin / δ) ≤ q :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq
  have hq_B0 : B0 < q := by
    have : B0 + 1 ≤ Q1 := le_max_left _ _
    linarith
  -- Upper bound on every element of `range (fun lam => lam * q - ψ lam)`:
  have hub_all : ∀ lam : ℝ, lam * q - ψ lam ≤
      max (4 * q ^ 3 / (27 * (A - η) ^ 2)) (L * q + C1 + C0) := fun lam => by
    rcases lt_or_ge lam 0 with hlam | hlam
    · have hl := hneg_low lam hlam.le
      have h1 : lam * q - ψ lam ≤ C0 := by nlinarith
      have h2 : C0 ≤ L * q + C1 + C0 := by nlinarith [hL1, hq1]
      exact (h1.trans h2).trans (le_max_right _ _)
    · rcases lt_or_ge lam L with hlamL | hlamL
      · have hl := hpos_low lam hlam
        have h1 : lam * q - ψ lam ≤ L * q + C1 + C0 := by nlinarith
        exact h1.trans (le_max_right _ _)
      · have hl := (hL_asymp lam hlamL).1
        have hy := hyoung hA_sub_pos hq_pos.le hlam
        exact (by linarith : lam * q - ψ lam ≤ 4 * q ^ 3 / (27 * (A - η) ^ 2)).trans
          (le_max_left _ _)
  have hbdd : BddAbove (Set.range fun lam : ℝ => lam * q - ψ lam) :=
    ⟨_, by rintro _ ⟨lam, rfl⟩; exact hub_all lam⟩
  have hsup_le : largeDeviationRate ψ q ≤
      max (4 * q ^ 3 / (27 * (A - η) ^ 2)) (L * q + C1 + C0) := by
    rw [largeDeviationRate_apply]
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨lam, rfl⟩; exact hub_all lam)
  -- Lower bound via trial point `lam_q = (2 q / (3 (A + η))) ^ 2 ≥ L`:
  set lam_q : ℝ := (2 * q / (3 * (A + η))) ^ 2
  have hlam_q_ge : L ≤ lam_q := by
    have h1 : (3 * (A + η) / 2) * √L ≤ q := le_trans (le_max_right _ _) hq_Q1
    have h2 : √L ≤ 2 * q / (3 * (A + η)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc L = √L ^ 2 := (Real.sq_sqrt (zero_le_one.trans hL1)).symm
      _ ≤ lam_q := pow_le_pow_left₀ (Real.sqrt_nonneg L) h2 2
  have hlam_q_rpow : lam_q ^ (3 / 2 : ℝ) = (2 * q / (3 * (A + η))) ^ 3 := by
    dsimp only [lam_q]
    have hbase : 0 ≤ 2 * q / (3 * (A + η)) := by positivity
    rw [← Real.rpow_natCast (2 * q / (3 * (A + η))) 2, ← Real.rpow_mul hbase]
    rw [show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have hsup_ge : 4 * q ^ 3 / (27 * (A + η) ^ 2) ≤ largeDeviationRate ψ q := by
    have hu := (hL_asymp lam_q hlam_q_ge).2
    have hval : 4 * q ^ 3 / (27 * (A + η) ^ 2) ≤ lam_q * q - ψ lam_q := by
      have hid : lam_q * q - (A + η) * lam_q ^ (3 / 2 : ℝ) =
          4 * q ^ 3 / (27 * (A + η) ^ 2) := by
        rw [hlam_q_rpow]; dsimp only [lam_q]
        field_simp [hA_add_pos.ne']; ring
      linarith
    exact hval.trans (le_csSup hbdd ⟨lam_q, rfl⟩)
  -- Bound `(L q + C1 + C0) / q ^ 3 < δ / 2`:
  have hlin_small : (L * q + C1 + C0) / q ^ 3 < δ / 2 := by
    have hnum : L * q + C1 + C0 < M_lin * q := by
      dsimp only [M_lin]; nlinarith [hq1]
    have hq2 : 2 * M_lin / δ ≤ q ^ 2 := by
      calc 2 * M_lin / δ = √(2 * M_lin / δ) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ q ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hq_rad 2
    rw [div_lt_iff₀ (by positivity)]
    have h1 : M_lin * q ≤ (δ / 2) * q ^ 3 := by
      have h2 : M_lin ≤ (δ / 2) * q ^ 2 := by
        have := (div_le_iff₀ hδ).mp hq2
        linarith
      calc M_lin * q ≤ ((δ / 2) * q ^ 2) * q := mul_le_mul_of_nonneg_right h2 hq_pos.le
        _ = (δ / 2) * q ^ 3 := by ring
    linarith
  have hq3_pos : 0 < q ^ 3 := by positivity
  have hdiv_ge : 4 / (27 * (A + η) ^ 2) ≤ largeDeviationRate ψ q / q ^ 3 := by
    rw [le_div_iff₀ hq3_pos]
    calc 4 / (27 * (A + η) ^ 2) * q ^ 3 = 4 * q ^ 3 / (27 * (A + η) ^ 2) := by ring
      _ ≤ largeDeviationRate ψ q := hsup_ge
  have hdiv_le : largeDeviationRate ψ q / q ^ 3 ≤ 4 / (27 * A ^ 2) + δ / 2 := by
    rw [div_le_iff₀ hq3_pos]
    refine hsup_le.trans (max_le ?_ ?_)
    · have hu : 4 / (27 * (A - η) ^ 2) ≤ 4 / (27 * A ^ 2) + δ / 2 := by
        linarith [(abs_lt.mp hclose_sub).2]
      calc 4 * q ^ 3 / (27 * (A - η) ^ 2) = (4 / (27 * (A - η) ^ 2)) * q ^ 3 := by ring
        _ ≤ (4 / (27 * A ^ 2) + δ / 2) * q ^ 3 := mul_le_mul_of_nonneg_right hu hq3_pos.le
    · have hl : (L * q + C1 + C0) / q ^ 3 ≤ 4 / (27 * A ^ 2) + δ / 2 := by
        have hpos_term : 0 ≤ 4 / (27 * A ^ 2) := by positivity
        linarith [hlin_small]
      exact (div_le_iff₀ hq3_pos).mp hl
  have hdiv_low : 4 / (27 * A ^ 2) - δ / 2 < largeDeviationRate ψ q / q ^ 3 := by
    have hl : 4 / (27 * A ^ 2) - δ / 2 < 4 / (27 * (A + η) ^ 2) := by
      linarith [(abs_lt.mp hclose_add).1]
    exact hl.trans_le hdiv_ge
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith [half_lt_self hδ]⟩

/-- Cubic `q^3 / (6 \rho_a^2)` large-deviation tail for `scaledCgfQuAn ρa ρb` when `\rho_a > 0`
and `\rho_b \ge 0` (`Main.tex` line 151). -/
theorem tendsto_largeDeviationRate_scaledCgfQuAn_div_cube {ρa ρb : ℝ}
    (hρa : 0 < ρa) (hρb : 0 ≤ ρb) :
    Tendsto (fun q : ℝ => largeDeviationRate (scaledCgfQuAn ρa ρb) q / q ^ 3)
      atTop (𝓝 (1 / (6 * ρa ^ 2))) := by
  let A : ℝ := 2 * √2 / 3 * ρa
  have hA : 0 < A := by dsimp [A]; positivity
  have hconst_bound : ∀ {c l : ℝ}, 0 ≤ c → l ≤ 0 →
      -(c / √π) ≤ ∫ z in Ioi (0 : ℝ),
        c * Real.log (1 + (Real.exp l - 1) / 2 * TauCeti.Real.erfc z) := by
    intro c l hc hl
    have hexp_le1 : |Real.exp l - 1| ≤ 1 := by
      have h0 := (Real.exp_pos l).le
      have h1 : Real.exp l ≤ 1 := Real.exp_le_one_iff.mpr hl
      rw [abs_le]; constructor <;> linarith
    have hdom : ∫ z in Ioi (0 : ℝ), -(c * TauCeti.Real.erfc z) = -(c / √π) := by
      rw [integral_neg, integral_const_mul, integral_Ioi_erfc]; ring
    rw [← hdom]
    refine setIntegral_mono_on (integrableOn_erfc_Ioi.const_mul c).neg
      ((integrableOn_log_half_erfc_Ioi l).const_mul c) measurableSet_Ioi fun z hz => ?_
    have habs := abs_log_one_add_half_erfc_le_erfc l (le_of_lt hz)
    have hlow : -TauCeti.Real.erfc z ≤
        Real.log (1 + (Real.exp l - 1) / 2 * TauCeti.Real.erfc z) := by
      have h1 : |Real.log (1 + (Real.exp l - 1) / 2 * TauCeti.Real.erfc z)| ≤
          TauCeti.Real.erfc z :=
        habs.trans (by
          calc |Real.exp l - 1| * TauCeti.Real.erfc z ≤ 1 * TauCeti.Real.erfc z :=
                mul_le_mul_of_nonneg_right hexp_le1 (TauCeti.Real.erfc_pos z).le
            _ = TauCeti.Real.erfc z := one_mul _)
      linarith [(abs_le.mp h1).1]
    nlinarith
  have hnonneg_part : ∀ {c l : ℝ}, 0 ≤ c → 0 ≤ l →
      0 ≤ ∫ z in Ioi (0 : ℝ),
        c * Real.log (1 + (Real.exp l - 1) / 2 * TauCeti.Real.erfc z) := by
    intro c l hc hl
    refine setIntegral_nonneg measurableSet_Ioi fun z _ => mul_nonneg hc (Real.log_nonneg ?_)
    have hexp1 : 1 ≤ Real.exp l := Real.one_le_exp hl
    have her := (TauCeti.Real.erfc_pos z).le
    nlinarith
  have hneg_low : ∀ lam ≤ 0, -(√2 * (ρa / √π)) + 0 * lam ≤ scaledCgfQuAn ρa ρb lam := by
    intro lam hlam
    rw [scaledCgfQuAn_apply, integral_add ((integrableOn_log_half_erfc_Ioi lam).const_mul ρa)
      ((integrableOn_log_half_erfc_Ioi (-lam)).const_mul ρb), zero_mul, add_zero]
    have ha := hconst_bound hρa.le hlam
    have hb := hnonneg_part hρb (neg_nonneg.mpr hlam)
    have hsq2 : 0 ≤ (√2 : ℝ) := Real.sqrt_nonneg 2
    nlinarith
  have hpos_low : ∀ lam ≥ 0, -(√2 * (ρb / √π)) ≤ scaledCgfQuAn ρa ρb lam := by
    intro lam hlam
    rw [scaledCgfQuAn_apply, integral_add ((integrableOn_log_half_erfc_Ioi lam).const_mul ρa)
      ((integrableOn_log_half_erfc_Ioi (-lam)).const_mul ρb)]
    have ha := hnonneg_part hρa.le hlam
    have hb := hconst_bound hρb (neg_nonpos.mpr hlam)
    have hsq2 : 0 ≤ (√2 : ℝ) := Real.sqrt_nonneg 2
    nlinarith
  have hlim := tendsto_largeDeviationRate_div_cube_of_rpow_three_halves hA
    (by positivity) le_rfl (by positivity) hneg_low hpos_low (tendsto_scaledCgfQuAn_div_rpow ρa ρb)
  have hval : 4 / (27 * A ^ 2) = 1 / (6 * ρa ^ 2) := by
    dsimp only [A]
    have hsq2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt two_pos.le
    field_simp [hρa.ne']
    rw [hsq2]
    ring
  rwa [hval] at hlim

/-- Cubic `q^3 / (6 \rho_a^2)` large-deviation tail for `scaledCgfQuQu ρa ρb x` when `x > 0`,
`\rho_a > 0`, and `\rho_b \ge 0` (`Main.tex` line 151). -/
theorem tendsto_largeDeviationRate_scaledCgfQuQu_div_cube {x ρa ρb : ℝ}
    (hx : 0 < x) (hρa : 0 < ρa) (hρb : 0 ≤ ρb) :
    Tendsto (fun q : ℝ => largeDeviationRate (scaledCgfQuQu ρa ρb x) q / q ^ 3)
      atTop (𝓝 (1 / (6 * ρa ^ 2))) := by
  let A : ℝ := 2 * √2 / 3 * ρa
  have hA : 0 < A := by dsimp [A]; positivity
  have herfc_x_Ioi : IntegrableOn (fun z : ℝ => TauCeti.Real.erfc (x * z)) (Ioi (0 : ℝ)) := by
    refine ((integrable_exp_neg_mul_sq (sq_pos_of_pos hx)).integrableOn).mono'
      (TauCeti.Real.continuous_erfc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [Real.norm_of_nonneg (TauCeti.Real.erfc_pos _).le]
    calc TauCeti.Real.erfc (x * z) ≤ Real.exp (-(x * z) ^ 2) :=
          erfc_le_exp_neg_sq (mul_nonneg hx.le (le_of_lt hz))
      _ = Real.exp (-x ^ 2 * z ^ 2) := by congr 1; ring
  have herfc_x_val : ∫ z in Ioi (0 : ℝ), TauCeti.Real.erfc (x * z) = 1 / (x * √π) := by
    rw [MeasureTheory.integral_comp_mul_left_Ioi TauCeti.Real.erfc 0 hx, mul_zero,
      integral_Ioi_erfc, smul_eq_mul]
    field_simp [hx.ne']
  -- Single-branch lower bound when `l ≤ 0`:
  have hbranch_neg : ∀ {c l : ℝ}, 0 ≤ c → l ≤ 0 →
      -(c * (2 / √π)) + (c / (x * √π)) * l ≤
        ∫ z : ℝ, c * (Real.log (Real.exp l + (1 - Real.exp l) / 2 * TauCeti.Real.erfc z) *
          TauCeti.Real.erfc (x * z)) := by
    intro c l hc hl
    let g : ℝ → ℝ := fun z =>
      c * (Real.log (Real.exp l + (1 - Real.exp l) / 2 * TauCeti.Real.erfc z) *
        TauCeti.Real.erfc (x * z))
    have hg_int : Integrable g volume := (integrable_log_erfc_mul_erfc hx l).const_mul c
    rw [← intervalIntegral.integral_Iic_add_Ioi
      (hg_int.integrableOn (s := Iic (0 : ℝ))) (hg_int.integrableOn (s := Ioi (0 : ℝ)))]
    have hIic : -(c * (2 / √π)) ≤ ∫ z in Iic (0 : ℝ), g z := by
      have hme : MeasurableEmbedding (fun z : ℝ => -z) :=
        (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
      have h2 : IntegrableOn (fun z : ℝ => -(c * 2 * TauCeti.Real.erfc z)) (Ici (0 : ℝ)) :=
        Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
          ((integrableOn_erfc_Ioi.const_mul (c * 2)).neg)
      have hdom_Iic : IntegrableOn (fun z : ℝ => -(c * 2 * TauCeti.Real.erfc (-z)))
          (Iic (0 : ℝ)) := by
        rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hme.integrableOn_map_iff]
        simpa only [Function.comp_def, neg_preimage, neg_Iic, neg_zero, neg_neg] using h2
      have hdom_val : ∫ z in Iic (0 : ℝ), -(c * 2 * TauCeti.Real.erfc (-z)) = -(c * (2 / √π)) := by
        have hc2 := integral_comp_neg_Iic (0 : ℝ) (fun z : ℝ => -(c * 2 * TauCeti.Real.erfc z))
        simp only [neg_zero] at hc2
        rw [hc2, integral_neg, integral_const_mul, integral_Ioi_erfc]; ring
      rw [← hdom_val]
      refine setIntegral_mono_on hdom_Iic hg_int.integrableOn measurableSet_Iic fun z hz => ?_
      change z ≤ 0 at hz
      have hrew : Real.exp l + (1 - Real.exp l) / 2 * TauCeti.Real.erfc z =
          1 + (Real.exp l - 1) / 2 * TauCeti.Real.erfc (-z) := by
        rw [TauCeti.Real.erfc_neg]; ring
      dsimp only [g]
      rw [hrew]
      have hexp_le1 : |Real.exp l - 1| ≤ 1 := by
        have h0 := (Real.exp_pos l).le
        have h1 : Real.exp l ≤ 1 := Real.exp_le_one_iff.mpr hl
        rw [abs_le]; constructor <;> linarith
      have habs := abs_log_one_add_half_erfc_le_erfc l (neg_nonneg.mpr hz)
      have hl1 : -TauCeti.Real.erfc (-z) ≤
          Real.log (1 + (Real.exp l - 1) / 2 * TauCeti.Real.erfc (-z)) := by
        have h1 : |Real.log (1 + (Real.exp l - 1) / 2 * TauCeti.Real.erfc (-z))| ≤
            TauCeti.Real.erfc (-z) :=
          habs.trans (by
            calc |Real.exp l - 1| * TauCeti.Real.erfc (-z) ≤ 1 * TauCeti.Real.erfc (-z) :=
                  mul_le_mul_of_nonneg_right hexp_le1 (TauCeti.Real.erfc_pos _).le
              _ = TauCeti.Real.erfc (-z) := one_mul _)
        linarith [(abs_le.mp h1).1]
      have hprod : -(2 * TauCeti.Real.erfc (-z)) ≤
          Real.log (1 + (Real.exp l - 1) / 2 * TauCeti.Real.erfc (-z)) *
            TauCeti.Real.erfc (x * z) := by
        by_cases hneg_log :
            Real.log (1 + (Real.exp l - 1) / 2 * TauCeti.Real.erfc (-z)) ≤ 0
        · have hm := mul_le_mul_of_nonpos_left (TauCeti.Real.erfc_lt_two (x * z)).le hneg_log
          have hm2 := mul_le_mul_of_nonneg_right hl1 zero_le_two
          linarith
        · have hpos_prod : 0 ≤ Real.log (1 + (Real.exp l - 1) / 2 * TauCeti.Real.erfc (-z)) *
              TauCeti.Real.erfc (x * z) :=
            mul_nonneg (by linarith) (TauCeti.Real.erfc_pos _).le
          linarith [TauCeti.Real.erfc_pos (-z)]
      have hcm := mul_le_mul_of_nonneg_left hprod hc
      linarith
    have hIoi : (c / (x * √π)) * l ≤ ∫ z in Ioi (0 : ℝ), g z := by
      have hdom_val : ∫ z in Ioi (0 : ℝ), (c * l) * TauCeti.Real.erfc (x * z) =
          (c / (x * √π)) * l := by
        rw [integral_const_mul, herfc_x_val]; ring
      rw [← hdom_val]
      refine setIntegral_mono_on (herfc_x_Ioi.const_mul (c * l)) hg_int.integrableOn
        measurableSet_Ioi fun z _ => ?_
      dsimp only [g]
      have h1 : Real.exp l ≤ Real.exp l + (1 - Real.exp l) / 2 * TauCeti.Real.erfc z := by
        have he1 : Real.exp l ≤ 1 := Real.exp_le_one_iff.mpr hl
        have her := (TauCeti.Real.erfc_pos z).le
        nlinarith
      have hlog_ge : l ≤ Real.log (Real.exp l + (1 - Real.exp l) / 2 * TauCeti.Real.erfc z) := by
        have h := Real.log_le_log (Real.exp_pos l) h1
        rwa [Real.log_exp] at h
      have her_nn := (TauCeti.Real.erfc_pos (x * z)).le
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog_ge her_nn) hc
    linarith
  have hbranch_pos : ∀ {c l : ℝ}, 0 ≤ c → 0 ≤ l →
      0 ≤ ∫ z : ℝ, c * (Real.log (Real.exp l + (1 - Real.exp l) / 2 * TauCeti.Real.erfc z) *
        TauCeti.Real.erfc (x * z)) := by
    intro c l hc hl
    refine integral_nonneg fun z => mul_nonneg hc (mul_nonneg (Real.log_nonneg ?_)
      (TauCeti.Real.erfc_pos _).le)
    have hrew : Real.exp l + (1 - Real.exp l) / 2 * TauCeti.Real.erfc z =
        1 + (Real.exp l - 1) / 2 * TauCeti.Real.erfc (-z) := by
      rw [TauCeti.Real.erfc_neg]; ring
    rw [hrew]
    have hexp1 : 1 ≤ Real.exp l := Real.one_le_exp hl
    have her := (TauCeti.Real.erfc_pos (-z)).le
    nlinarith
  have hsplit_qq : ∀ l : ℝ, scaledCgfQuQu ρa ρb x l =
      (1 / √2) * ((∫ z : ℝ, ρa *
          (Real.log (Real.exp l + (1 - Real.exp l) / 2 * TauCeti.Real.erfc z) *
            TauCeti.Real.erfc (x * z))) +
        ∫ z : ℝ, ρb *
          (Real.log (Real.exp (-l) + (1 - Real.exp (-l)) / 2 * TauCeti.Real.erfc z) *
            TauCeti.Real.erfc (x * z))) := fun l => by
    rw [scaledCgfQuQu_apply]
    congr 1
    rw [← integral_add ((integrable_log_erfc_mul_erfc hx l).const_mul ρa)
      ((integrable_log_erfc_mul_erfc hx (-l)).const_mul ρb)]
    exact integral_congr_ae (ae_of_all _ fun z => by dsimp only; ring)
  set C0 : ℝ := (1 / √2) * (ρa * (2 / √π))
  set B0 : ℝ := (1 / √2) * (ρa / (x * √π))
  set C1 : ℝ := (1 / √2) * (ρb * (2 / √π))
  have hneg_low : ∀ lam ≤ 0, -C0 + B0 * lam ≤ scaledCgfQuQu ρa ρb x lam := by
    intro lam hlam
    rw [hsplit_qq lam]
    have ha := hbranch_neg hρa.le hlam
    have hb := hbranch_pos hρb (neg_nonneg.mpr hlam)
    have hc : 0 ≤ (1 / √2 : ℝ) := by positivity
    have hsum := mul_le_mul_of_nonneg_left (add_le_add ha hb) hc
    have hlhs : -C0 + B0 * lam =
        (1 / √2) * ((-(ρa * (2 / √π)) + ρa / (x * √π) * lam) + 0) := by
      dsimp only [C0, B0]; ring
    rw [hlhs]
    exact hsum
  -- Since `scaledCgfQuQu ρa ρb x lam / lam^{3/2} → A > 0`, it is bounded below on `[0, ∞)`:
  have hpos_global : ∃ C1_eff : ℝ, 0 ≤ C1_eff ∧
      ∀ lam ≥ 0, -C1_eff ≤ scaledCgfQuQu ρa ρb x lam := by
    obtain ⟨L1, hL1⟩ := Metric.tendsto_atTop.mp (tendsto_scaledCgfQuQu_div_rpow hx ρa ρb)
      (A / 2) (half_pos hA)
    set M : ℝ := max 1 L1
    have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
    set B1 : ℝ := (1 / √2) * (ρb / (x * √π))
    refine ⟨C1 + B1 * M, by positivity, fun lam hlam => ?_⟩
    rcases le_or_gt lam M with hleM | hgtM
    · rw [hsplit_qq lam]
      have ha := hbranch_pos hρa.le hlam
      have hb := hbranch_neg hρb (neg_nonpos.mpr hlam)
      have hc : 0 ≤ (1 / √2 : ℝ) := by positivity
      have hb_lin : (ρb / (x * √π)) * (-M) ≤ (ρb / (x * √π)) * (-lam) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hb' : -(ρb * (2 / √π)) + (ρb / (x * √π)) * (-M) ≤
          ∫ z : ℝ, ρb * (Real.log (Real.exp (-lam) +
            (1 - Real.exp (-lam)) / 2 * TauCeti.Real.erfc z) * TauCeti.Real.erfc (x * z)) :=
        (add_le_add le_rfl hb_lin).trans hb
      have hsum := mul_le_mul_of_nonneg_left (add_le_add ha hb') hc
      have hlhs : -(C1 + B1 * M) =
          (1 / √2) * (0 + (-(ρb * (2 / √π)) + (ρb / (x * √π)) * (-M))) := by
        dsimp only [C1, B1]; ring
      rw [hlhs]
      exact hsum
    · have hm1 : 1 ≤ lam := le_trans (le_max_left 1 L1) hgtM.le
      have h32_pos : 0 < lam ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hm1) _
      have hb := hL1 lam (le_trans (le_max_right 1 L1) hgtM.le)
      rw [Real.dist_eq, abs_lt] at hb
      have hnn : 0 ≤ scaledCgfQuQu ρa ρb x lam := by
        have h1 : A / 2 ≤ scaledCgfQuQu ρa ρb x lam / lam ^ (3 / 2 : ℝ) := by
          dsimp only [A] at hb ⊢
          linarith
        exact le_trans (by positivity) ((le_div_iff₀ h32_pos).mp h1)
      have hC_nn : 0 ≤ C1 + B1 * M := by positivity
      linarith
  obtain ⟨C1_eff, hC1_nn, hpos_low⟩ := hpos_global
  have hlim := tendsto_largeDeviationRate_div_cube_of_rpow_three_halves hA
    (by positivity) (by positivity) hC1_nn hneg_low hpos_low
    (tendsto_scaledCgfQuQu_div_rpow hx ρa ρb)
  have hval : 4 / (27 * A ^ 2) = 1 / (6 * ρa ^ 2) := by
    dsimp only [A]
    have hsq2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt two_pos.le
    field_simp [hρa.ne']
    rw [hsq2]
    ring
  rwa [hval] at hlim

end Papers.arxiv_2608_25916
