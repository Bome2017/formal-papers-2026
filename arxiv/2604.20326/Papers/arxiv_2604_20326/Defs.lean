/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, "Sharp multiplier estimates
   for the higher-order Schwarzian derivatives of the Koebe function", arXiv:2604.20326,
   https://arxiv.org/abs/2604.20326. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PowerSeriesAbelian
public import PaperLib.Analysis.Complex.UnivalentDistortion.GrunskyBilinear
public import PaperLib.Analysis.Complex.UnivalentDistortion.HigherSchwarzian
public import PaperLib.Analysis.Complex.WeightedBanach.BergmanModelMultiplier
public import PaperLib.Analysis.Complex.WeightedBanach.BergmanMultiplier
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Definitions and Introductory Results for `arXiv:2604.20326`

This module defines the paper-specific objects from Section 1 and Section 2 of Jianjun Jin,
*Sharp multiplier estimates for the higher-order Schwarzian derivatives of the Koebe function*
(`arXiv:2604.20326`), on top of the canonical carriers in `Mathlib`, `TauCeti`, and
`PaperLib`:

* `integralMeansSpectrum`, `universalIntegralMeansSpectrum`, and `brennanConjecture` (`\eqref{defi}`
  and Remark after `\ref{th-sh}`),
* `NConst`, the constant $\mathcal{N}_{\alpha,p,q}$ appearing in Theorem `\ref{th-m}`, together
  with its symmetry, nonnegativity, link to `Complex.bergmanModelMultiplierExponent`, and `(1, 1)`
  specialization,
* `koebeSchwarzianCoeff`, the coefficients $C_d$ from Lemma `\ref{key-l}`,
* Zhao's multiplier characterization `prop_th_1` (`Proposition \ref{th-1}`) and the symmetry and
  `(1, 1)` reduction of higher-order Schwarzian derivatives (`higherSchwarzian_comm`,
  `higherSchwarzian_one_one`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2604_20326

/-- Integral means spectrum $\beta_f(t)$ of $f$ at $t \in \mathbb{R}$ (`\eqref{defi}`):
$$\beta_f(t) := \limsup_{r \to 1^-}
  \frac{\log \int_{-\pi}^{\pi} |f'(r e^{i\theta})|^t \, d\theta}{|\log(1 - r)|}.$$ -/
def integralMeansSpectrum (f : ℂ → ℂ) (t : ℝ) : ℝ :=
  Filter.limsup
    (fun r : ℝ ↦ Real.log (∫ θ in (-Real.pi)..Real.pi,
      ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ t) / |Real.log (1 - r)|)
    (𝓝[<] 1)

/-- Definitional formula for `integralMeansSpectrum`. -/
theorem integralMeansSpectrum_def (f : ℂ → ℂ) (t : ℝ) :
    integralMeansSpectrum f t = Filter.limsup
      (fun r : ℝ ↦ Real.log (∫ θ in (-Real.pi)..Real.pi,
        ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ t) / |Real.log (1 - r)|)
      (𝓝[<] 1) := by
  rw [integralMeansSpectrum]

/-- Universal integral means spectrum $B(t) := \sup_{f \in \mathcal{S}} \beta_f(t)$ for
$t \in \mathbb{R}$ (Section 1). -/
def universalIntegralMeansSpectrum (t : ℝ) : ℝ :=
  ⨆ f : {f : ℂ → ℂ // Complex.IsSchlicht f}, integralMeansSpectrum f.1 t

/-- Definitional formula for `universalIntegralMeansSpectrum`. -/
theorem universalIntegralMeansSpectrum_def (t : ℝ) :
    universalIntegralMeansSpectrum t =
      ⨆ f : {f : ℂ → ℂ // Complex.IsSchlicht f}, integralMeansSpectrum f.1 t := by
  rw [universalIntegralMeansSpectrum]

/-- Brennan's conjecture $B(-2) = 1$, mentioned in the remark following Theorem `\ref{th-sh}`. -/
def brennanConjecture : Prop :=
  universalIntegralMeansSpectrum (-2) = 1

/-- Definitional unfolding of `brennanConjecture`. -/
theorem brennanConjecture_def :
    brennanConjecture ↔ universalIntegralMeansSpectrum (-2) = 1 := by
  rw [brennanConjecture]

/-- **Proposition 1.1 (`Proposition \ref{th-1}`, Zhao 2004)**: for `-1 < α < β`, a holomorphic
function `g` on the unit disk induces a bounded multiplication operator `M_g` from
`A_α^2(Δ)` into `A_β^2(Δ)` if and only if `g` belongs to the growth space
`B_{(β - α)/2}(Δ)`. -/
theorem prop_th_1 {α β : ℝ} (hα : -1 < α) (hαβ : α < β) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    Complex.IsBergmanMultiplier α β g ↔
      ∃ G : Complex.DiskGrowthSpace ((β - α) / 2), ∀ z ∈ ball (0 : ℂ) 1, G z = g z :=
  Complex.isBergmanMultiplier_iff_mem_diskGrowthSpace hα (hα.trans hαβ) hg

/-- Symmetry of higher-order Schwarzian derivatives (`Section 1`):
`S_f^{[p,q]}(z) = S_f^{[q,p]}(z)` for `f ∈ S` and `z ∈ Δ`. -/
theorem higherSchwarzian_comm {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) (p q : ℕ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.higherSchwarzian f p q z = Complex.higherSchwarzian f q p z :=
  Complex.higherSchwarzian_comm hf p q hz

/-- Reduction of the order `(1, 1)` higher-order Schwarzian derivative to the classical
Schwarzian derivative (`Section 1`): `S_f^{[1,1]}(z) = (1 / 6) * S_f(z)` for `f ∈ S` and
`z ∈ Δ`. -/
theorem higherSchwarzian_one_one {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.higherSchwarzian f 1 1 z = (1 / 6 : ℂ) * TauCeti.schwarzian f z :=
  Complex.higherSchwarzian_one_one hf hz

/-- The sharp squared multiplier-norm constant $\mathcal{N}_{\alpha,p,q}$ from Theorem
`\ref{th-m}`:
$$\mathcal{N}_{\alpha,p,q} =
  \frac{[(p + q - 1)!]^2}{2^{2p + 2q}}
  \frac{\Gamma(\alpha + 2 + 2p + 2q)}{\Gamma(\alpha + 2)}
  \left[\frac{\Gamma(\alpha/2 + 1)}{\Gamma(\alpha/2 + 1 + p + q)}\right]^2.$$ -/
def NConst (α : ℝ) (p q : ℕ) : ℝ :=
  (((p + q - 1).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (2 * p + 2 * q)) *
    (Real.Gamma (α + 2 + 2 * (p : ℝ) + 2 * (q : ℝ)) / Real.Gamma (α + 2)) *
    (Real.Gamma (α / 2 + 1) / Real.Gamma (α / 2 + 1 + (p : ℝ) + (q : ℝ))) ^ 2

/-- Definitional formula for `NConst`. -/
theorem NConst_def (α : ℝ) (p q : ℕ) :
    NConst α p q =
      (((p + q - 1).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (2 * p + 2 * q)) *
        (Real.Gamma (α + 2 + 2 * (p : ℝ) + 2 * (q : ℝ)) / Real.Gamma (α + 2)) *
        (Real.Gamma (α / 2 + 1) / Real.Gamma (α / 2 + 1 + (p : ℝ) + (q : ℝ))) ^ 2 := by
  rw [NConst]

/-- Symmetry `NConst α p q = NConst α q p`. -/
theorem NConst_comm (α : ℝ) (p q : ℕ) : NConst α p q = NConst α q p := by
  simp only [NConst_def]
  rw [add_comm p q, add_comm (2 * p) (2 * q)]
  ring_nf

/-- Nonnegativity of `NConst α p q` for `-1 < α`. -/
theorem NConst_nonneg {α : ℝ} (hα : -1 < α) (p q : ℕ) : 0 ≤ NConst α p q := by
  rw [NConst_def]
  have h1 : 0 < Real.Gamma (α + 2 + 2 * (p : ℝ) + 2 * (q : ℝ)) :=
    Real.Gamma_pos_of_pos (by positivity [show 0 < α + 2 by linarith])
  have h2 : 0 < Real.Gamma (α + 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Identity expressing `NConst α p q` in terms of `Complex.bergmanModelMultiplierExponent`:
`NConst α p q = ((p + q - 1).factorial : ℝ) ^ 2 * bergmanModelMultiplierExponent α (α + 2p + 2q)`.
-/
theorem NConst_eq_factorial_mul_bergmanModelMultiplierExponent (α : ℝ) (p q : ℕ) :
    NConst α p q =
      ((p + q - 1).factorial : ℝ) ^ 2 *
        Complex.bergmanModelMultiplierExponent α (α + 2 * (p : ℝ) + 2 * (q : ℝ)) := by
  rw [NConst_def, Complex.bergmanModelMultiplierExponent_def]
  have hpow : (2 : ℝ) ^ (α + 2 * (p : ℝ) + 2 * (q : ℝ) - α) = (2 : ℝ) ^ (2 * p + 2 * q) := by
    rw [show α + 2 * (p : ℝ) + 2 * (q : ℝ) - α = ((2 * p + 2 * q : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [hpow, show α + 2 * (p : ℝ) + 2 * (q : ℝ) + 2 = α + 2 + 2 * (p : ℝ) + 2 * (q : ℝ) by ring,
    show 1 + α / 2 = α / 2 + 1 by ring,
    show 1 + (α + 2 * (p : ℝ) + 2 * (q : ℝ)) / 2 = α / 2 + 1 + (p : ℝ) + (q : ℝ) by ring]
  ring

/-- Closed-form specialization of `NConst` at `p = q = 1` for `-1 < α`:
`NConst α 1 1 = ((α + 3) * (α + 5)) / ((α + 2) * (α + 4))`. -/
theorem NConst_one_one {α : ℝ} (hα : -1 < α) :
    NConst α 1 1 = ((α + 3) * (α + 5)) / ((α + 2) * (α + 4)) := by
  rw [NConst_def]
  norm_num
  have ha2 : 0 < α + 2 := by linarith
  have ha3 : 0 < α + 3 := by linarith
  have ha4 : 0 < α + 4 := by linarith
  have ha5 : 0 < α + 5 := by linarith
  have hb1 : 0 < α / 2 + 1 := by linarith
  have hb2 : 0 < α / 2 + 2 := by linarith
  have hG1 : Real.Gamma (α + 2 + 2 + 2) =
      (α + 5) * (α + 4) * (α + 3) * (α + 2) * Real.Gamma (α + 2) := by
    calc Real.Gamma (α + 2 + 2 + 2)
        = Real.Gamma ((α + 5) + 1) := by ring_nf
      _ = (α + 5) * Real.Gamma (α + 5) := Real.Gamma_add_one ha5.ne'
      _ = (α + 5) * Real.Gamma ((α + 4) + 1) := by ring_nf
      _ = (α + 5) * ((α + 4) * Real.Gamma (α + 4)) := by rw [Real.Gamma_add_one ha4.ne']
      _ = (α + 5) * ((α + 4) * Real.Gamma ((α + 3) + 1)) := by ring_nf
      _ = (α + 5) * ((α + 4) * ((α + 3) * Real.Gamma (α + 3))) := by rw [Real.Gamma_add_one ha3.ne']
      _ = (α + 5) * ((α + 4) * ((α + 3) * Real.Gamma ((α + 2) + 1))) := by ring_nf
      _ = (α + 5) * (α + 4) * (α + 3) * (α + 2) * Real.Gamma (α + 2) := by
          rw [Real.Gamma_add_one ha2.ne']; ring
  have hG2 : Real.Gamma (α / 2 + 1 + 1 + 1) =
      (α / 2 + 2) * (α / 2 + 1) * Real.Gamma (α / 2 + 1) := by
    calc Real.Gamma (α / 2 + 1 + 1 + 1)
        = Real.Gamma ((α / 2 + 2) + 1) := by ring_nf
      _ = (α / 2 + 2) * Real.Gamma (α / 2 + 2) := Real.Gamma_add_one hb2.ne'
      _ = (α / 2 + 2) * Real.Gamma ((α / 2 + 1) + 1) := by ring_nf
      _ = (α / 2 + 2) * (α / 2 + 1) * Real.Gamma (α / 2 + 1) := by
          rw [Real.Gamma_add_one hb1.ne']; ring
  have hGa : Real.Gamma (α + 2) ≠ 0 := (Real.Gamma_pos_of_pos ha2).ne'
  have hGb : Real.Gamma (α / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos hb1).ne'
  have hhalf2 : α / 2 + 2 = (α + 4) / 2 := by ring
  have hhalf1 : α / 2 + 1 = (α + 2) / 2 := by ring
  rw [hG1, hG2, hhalf2, hhalf1]
  field_simp [hGa, hGb, ha2.ne', ha4.ne']
  ring

/-- The polynomial coefficients $C_d$ appearing in Lemma `\ref{key-l}` (`\eqref{m-lemma-eq-1}`):
$$C_d := \frac{(p - 1)!}{(p - q)!} \frac{(-q)_d (1 - q)_d}{d! (p - q + 1)_d}.$$ -/
def koebeSchwarzianCoeff (p q d : ℕ) : ℝ :=
  (((p - 1).factorial : ℝ) / ((p - q).factorial : ℝ)) *
    ((ascPochhammer ℝ d).eval (-(q : ℝ)) *
      (ascPochhammer ℝ d).eval (1 - (q : ℝ)) /
      ((d.factorial : ℝ) * (ascPochhammer ℝ d).eval ((p : ℝ) - (q : ℝ) + 1)))

/-- Definitional formula for `koebeSchwarzianCoeff`. -/
theorem koebeSchwarzianCoeff_def (p q d : ℕ) :
    koebeSchwarzianCoeff p q d =
      (((p - 1).factorial : ℝ) / ((p - q).factorial : ℝ)) *
        ((ascPochhammer ℝ d).eval (-(q : ℝ)) *
          (ascPochhammer ℝ d).eval (1 - (q : ℝ)) /
          ((d.factorial : ℝ) * (ascPochhammer ℝ d).eval ((p : ℝ) - (q : ℝ) + 1))) := by
  rw [koebeSchwarzianCoeff]

end Papers.arxiv_2604_20326
