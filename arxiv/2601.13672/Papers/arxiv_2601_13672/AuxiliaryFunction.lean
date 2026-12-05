/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlong Bao, Liu Tian, Hasi Wulan, "The
   norm of the Hilbert matrix operator on Bergman spaces", arXiv:2601.13672,
   https://arxiv.org/abs/2601.13672, DOI: https://doi.org/10.4153/S0008439526101751. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13672.Curves
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Auxiliary Integral Function and Monotonicity Bounds

This module formalizes the Hilbert-kernel Beta integral identity, the auxiliary integral function
`auxF p α r` ($F_{p,\alpha}(r)$), its derivative factor `auxG p α r` ($g(r)$), and the
nonpositivity theorems `auxF p α r ≤ 0` on `(0, 1]` under both the $\alpha(p)$-band condition
and the $p(\alpha)$-curve condition, using only standard Lean axioms.

## Main declarations

* `integrableOn_hilbertKernel`, `betaIntegral_compl_eq_pi_div_sin`: integrability of the kernel
  $t^{s - 1} / (1 - t)^s$ on $(0, 1)$ and evaluation of its integral as $\pi / \sin(\pi s)$
  for $0 < s < 1$.
* `auxF`, `auxF_def`, `auxF_one`: the auxiliary function $F_{p,\alpha}(r)$ and its vanishing at
  $r = 1$.
* `auxG`, `auxG_def`: the derivative factor $g(r)$ of $F_{p,\alpha}$ on $(0, 1)$.
* `hasDerivAt_auxF`, `hasDerivAt_auxG`: explicit derivative formulas for `auxF` and `auxG` on
  $(0, 1)$, relating $g'(r)$ to `kPoly p α r`.
* `tendsto_auxG_nhdsGT_zero`, `tendsto_auxF_nhdsLT_one`: one-sided endpoint limits
  $\lim_{r \to 0^+} g(r) = 0$ and $\lim_{r \to 1^-} F_{p,\alpha}(r) = 0$.
* `auxF_nonpos_of_kPoly_nonneg`, `auxF_nonpos_of_alphaLow_le_le_alphaUp`,
  `auxF_nonpos_of_pCurve_le`: monotonicity-based nonpositivity of `auxF p α r` on $(0, 1]$.

## Source correspondence

* `BTW2026arXiv.tex` (`arXiv:2601.13672v1`):
  - Eq. (2.4): `integrableOn_hilbertKernel`, `betaIntegral_compl_eq_pi_div_sin`.
  - Eq. (2.5): `auxF`, `auxF_def`, `auxF_one`.
  - Lemma 2.3 proof: `auxG`, `auxG_def`, `hasDerivAt_auxF`, `hasDerivAt_auxG`,
    `tendsto_auxG_nhdsGT_zero`, `tendsto_auxF_nhdsLT_one`, `auxF_nonpos_of_kPoly_nonneg`,
    `auxF_nonpos_of_alphaLow_le_le_alphaUp`.
  - Proposition 3.1 proof: `auxF_nonpos_of_pCurve_le`.
-/

public section

noncomputable section

open MeasureTheory
open scoped Topology

namespace Papers.arxiv_2601_13672

/-! ### Beta Integral of the Hilbert Kernel -/

private lemma hilbertKernel_eq_betaIntegrand {s t : ℝ} (ht : t ≤ 1) :
    t ^ (s - 1) / (1 - t) ^ s = t ^ (s - 1) * (1 - t) ^ ((1 - s) - 1) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg (sub_nonneg.mpr ht)]
  congr 2
  ring

/-- Integrability of the Beta-type kernel $t^{s - 1} / (1 - t)^s$ on `(0, 1)` for `0 < s < 1`. -/
theorem integrableOn_hilbertKernel {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) / (1 - t) ^ s) (Set.Ioo (0 : ℝ) 1) := by
  have hint :
      IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * (1 - t) ^ ((1 - s) - 1)) (Set.Ioo (0 : ℝ) 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hs0, sub_pos.mpr hs1⟩
  exact hint.congr_fun
    (fun t ht ↦ (hilbertKernel_eq_betaIntegrand ht.2.le).symm) measurableSet_Ioo

/-- Euler reflection evaluation of the Hilbert kernel Beta integral on `(0, 1)`:
`∫ t in Ioo 0 1, t ^ (s - 1) / (1 - t) ^ s = π / sin (π * s)` for `0 < s < 1`. -/
theorem betaIntegral_compl_eq_pi_div_sin {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (s - 1) / (1 - t) ^ s =
      Real.pi / Real.sin (Real.pi * s) := by
  have hcongr :
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (s - 1) / (1 - t) ^ s =
        ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (s - 1) * (1 - t) ^ ((1 - s) - 1) :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      hilbertKernel_eq_betaIntegrand ht.2.le
  rw [hcongr, Real.betaIntegral_eq_gamma_div hs0 (sub_pos.mpr hs1)]
  have hs_sum : s + (1 - s) = 1 := by ring
  rw [hs_sum, Real.Gamma_one, div_one, Real.Gamma_mul_Gamma_one_sub]

/-! ### Auxiliary Functions `auxF` and `auxG` -/

/-- Auxiliary integral function $F_{p,\alpha}(r)$. -/
def auxF (p α r : ℝ) : ℝ :=
  r ^ (p - 4 - 3 * α / 2) *
      (∫ t in Set.Ioo (0 : ℝ) (2 * r / (1 + r)),
        t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p)) -
    ∫ t in Set.Ioo (0 : ℝ) 1,
      t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p)

/-- Definitional expansion of `auxF`. -/
theorem auxF_def (p α r : ℝ) :
    auxF p α r =
      r ^ (p - 4 - 3 * α / 2) *
          (∫ t in Set.Ioo (0 : ℝ) (2 * r / (1 + r)),
            t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p)) -
        ∫ t in Set.Ioo (0 : ℝ) 1,
          t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p) := by
  rfl

/-- Evaluation of `auxF p α` at the right endpoint $r = 1$. -/
@[simp]
theorem auxF_one (p α : ℝ) : auxF p α 1 = 0 := by
  rw [auxF_def, Real.one_rpow, one_mul]
  norm_num

/-- Auxiliary function $g(r)$ appearing in $F'_{p,\alpha}(r) = r^{p - 5 - 3\alpha/2} g(r)$. -/
def auxG (p α r : ℝ) : ℝ :=
  (p - 4 - 3 * α / 2) *
      (∫ t in Set.Ioo (0 : ℝ) (2 * r / (1 + r)),
        t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p)) +
    (2 * r) ^ ((α + 2) / p) / ((1 + r) * (1 - r) ^ ((α + 2) / p))

/-- Definitional expansion of `auxG`. -/
theorem auxG_def (p α r : ℝ) :
    auxG p α r =
      (p - 4 - 3 * α / 2) *
          (∫ t in Set.Ioo (0 : ℝ) (2 * r / (1 + r)),
            t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p)) +
        (2 * r) ^ ((α + 2) / p) / ((1 + r) * (1 - r) ^ ((α + 2) / p)) := by
  rfl

/-! ### Derivatives and Endpoint Limits -/

private lemma integrableOn_hilbertKernel_Icc {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) / (1 - t) ^ s) (Set.Icc (0 : ℝ) 1) :=
  (integrableOn_Icc_iff_integrableOn_Ioo).mpr (integrableOn_hilbertKernel hs0 hs1)

private lemma continuousOn_integral_hilbertKernel {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ContinuousOn (fun u : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) u, t ^ (s - 1) / (1 - t) ^ s)
      (Set.Icc (0 : ℝ) 1) := by
  simpa only [integral_Ioc_eq_integral_Ioo] using
    intervalIntegral.continuousOn_primitive (integrableOn_hilbertKernel_Icc hs0 hs1)

private lemma hasDerivAt_integral_hilbertKernel {s u : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun x : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) x, t ^ (s - 1) / (1 - t) ^ s)
      (u ^ (s - 1) / (1 - u) ^ s) u := by
  let f : ℝ → ℝ := fun t ↦ t ^ (s - 1) / (1 - t) ^ s
  have hf_int : IntervalIntegrable f volume 0 u :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hu0.le).mpr
      ((integrableOn_hilbertKernel hs0 hs1).mono_set (Set.Ioo_subset_Ioo_right hu1.le))
  have hf_meas : StronglyMeasurableAtFilter f (𝓝 u) := by
    have hm : Measurable f :=
      (measurable_id.pow_const (s - 1)).div ((measurable_const.sub measurable_id).pow_const s)
    exact hm.stronglyMeasurable.stronglyMeasurableAtFilter
  have hf_cont : ContinuousAt f u := by
    have h1u : 0 < 1 - u := sub_pos.mpr hu1
    have hden : (1 - u) ^ s ≠ 0 := (Real.rpow_pos_of_pos h1u s).ne'
    exact (continuousAt_id.rpow_const (Or.inl hu0.ne')).div
      ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl h1u.ne')) hden
  have hderiv := intervalIntegral.integral_hasDerivAt_right hf_int hf_meas hf_cont
  have hev : (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, f t) =ᶠ[𝓝 u]
      (fun x : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) x, f t) := by
    filter_upwards [Ioi_mem_nhds hu0] with x hx
    rw [intervalIntegral.integral_of_le (le_of_lt hx), integral_Ioc_eq_integral_Ioo]
  exact hderiv.congr_of_eventuallyEq hev.symm

private lemma hasDerivAt_hilbertRatio {r : ℝ} (hr0 : 0 < r) :
    HasDerivAt (fun x : ℝ ↦ 2 * x / (1 + x)) (2 / (1 + r) ^ 2) r := by
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 r := by
    simpa using (hasDerivAt_id r).const_mul 2
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add 1
  have hdiv := hnum.div hden (by linarith : 1 + r ≠ 0)
  convert hdiv using 1
  ring

private lemma hilbertRatio_mem_Ioo {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    2 * r / (1 + r) ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1r : 0 < 1 + r := by linarith
  exact ⟨div_pos (by linarith) h1r, (div_lt_one h1r).mpr (by linarith)⟩

private lemma rpow_eq_rpow_sub_one_mul {a : ℝ} (ha : 0 < a) (e : ℝ) :
    a ^ e = a ^ (e - 1) * a := by
  conv_lhs => rw [show e = (e - 1) + 1 by ring]
  rw [Real.rpow_add ha, Real.rpow_one]

private lemma rpow_add_one_eq_rpow_sub_one_mul_sq {a : ℝ} (ha : 0 < a) (e : ℝ) :
    a ^ (e + 1) = a ^ (e - 1) * a ^ 2 := by
  conv_lhs => rw [show e + 1 = (e - 1) + 2 by ring]
  rw [Real.rpow_add ha, Real.rpow_two]

private lemma hasDerivAt_integral_hilbertRatio {s r : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt
      (fun x : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) (2 * x / (1 + x)), t ^ (s - 1) / (1 - t) ^ s)
      (2 ^ s * r ^ (s - 1) / ((1 + r) * (1 - r) ^ s)) r := by
  have hmem := hilbertRatio_mem_Ioo hr0 hr1
  have hI := hasDerivAt_integral_hilbertKernel hs0 hs1 hmem.1 hmem.2
  have hcomp :
      HasDerivAt
        ((fun x : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) x, t ^ (s - 1) / (1 - t) ^ s) ∘
          fun x : ℝ ↦ 2 * x / (1 + x))
        (((2 * r / (1 + r)) ^ (s - 1) / (1 - 2 * r / (1 + r)) ^ s) * (2 / (1 + r) ^ 2)) r :=
    hI.comp r (hasDerivAt_hilbertRatio hr0)
  dsimp only [Function.comp_def] at hcomp
  convert hcomp using 1
  have h1r : 0 < 1 + r := by linarith
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hsub : 1 - 2 * r / (1 + r) = (1 - r) / (1 + r) := by
    field_simp [h1r.ne']
    ring
  rw [hsub, Real.div_rpow (by positivity) h1r.le, Real.div_rpow h1mr.le h1r.le,
    Real.mul_rpow zero_le_two hr0.le]
  have h2s : (2 : ℝ) ^ s = 2 ^ (s - 1) * 2 := rpow_eq_rpow_sub_one_mul two_pos s
  have h1s : (1 + r) ^ s = (1 + r) ^ (s - 1) * (1 + r) := rpow_eq_rpow_sub_one_mul h1r s
  have h2ne : (2 : ℝ) ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hrne : r ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hr0 _).ne'
  have h1sne : (1 + r) ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos h1r _).ne'
  have h1mrne : (1 - r) ^ s ≠ 0 := (Real.rpow_pos_of_pos h1mr _).ne'
  rw [h2s, h1s]
  field_simp [h1r.ne', h2ne, hrne, h1sne, h1mrne]

/-- Derivative of `auxF p α` on `(0, 1)`:
`F'_{p,\alpha}(r) = r^{p - 5 - 3\alpha/2} g(r)`. -/
theorem hasDerivAt_auxF {p α r : ℝ} (hα2 : 0 < α + 2) (hpα : α + 2 < p)
    (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (auxF p α) (r ^ (p - 5 - 3 * α / 2) * auxG p α r) r := by
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < (α + 2) / p := div_pos hα2 hp0
  have hs1 : (α + 2) / p < 1 := (div_lt_one hp0).mpr hpα
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (p - 4 - 3 * α / 2))
      ((p - 4 - 3 * α / 2) * r ^ (p - 4 - 3 * α / 2 - 1)) r := by
    simpa using (hasDerivAt_id r).rpow_const (Or.inl hr0.ne')
  have hI := hasDerivAt_integral_hilbertRatio hs0 hs1 hr0 hr1
  have hprod :
      HasDerivAt
        (fun x : ℝ ↦ x ^ (p - 4 - 3 * α / 2) *
          (∫ t in Set.Ioo (0 : ℝ) (2 * x / (1 + x)),
            t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p)))
        ((p - 4 - 3 * α / 2) * r ^ (p - 4 - 3 * α / 2 - 1) *
            (∫ t in Set.Ioo (0 : ℝ) (2 * r / (1 + r)),
              t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p)) +
          r ^ (p - 4 - 3 * α / 2) *
            (2 ^ ((α + 2) / p) * r ^ ((α + 2) / p - 1) /
              ((1 + r) * (1 - r) ^ ((α + 2) / p)))) r :=
    hpow.mul hI
  have hsub := hprod.sub_const
    (∫ t in Set.Ioo (0 : ℝ) 1, t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p))
  have hmain :
      HasDerivAt (auxF p α)
        ((p - 4 - 3 * α / 2) * r ^ (p - 4 - 3 * α / 2 - 1) *
            (∫ t in Set.Ioo (0 : ℝ) (2 * r / (1 + r)),
              t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p)) +
          r ^ (p - 4 - 3 * α / 2) *
            (2 ^ ((α + 2) / p) * r ^ ((α + 2) / p - 1) /
              ((1 + r) * (1 - r) ^ ((α + 2) / p)))) r := by
    have hfun :
        (fun x : ℝ ↦ x ^ (p - 4 - 3 * α / 2) *
            (∫ t in Set.Ioo (0 : ℝ) (2 * x / (1 + x)),
              t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p)) -
          ∫ t in Set.Ioo (0 : ℝ) 1,
            t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p)) = auxF p α := by
      ext x
      exact (auxF_def p α x).symm
    rwa [hfun] at hsub
  convert hmain using 1
  rw [auxG_def]
  have h1r : 0 < 1 + r := by linarith
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hexp : p - 4 - 3 * α / 2 - 1 = p - 5 - 3 * α / 2 := by ring
  have hrq : r ^ (p - 4 - 3 * α / 2) = r ^ (p - 5 - 3 * α / 2) * r := by
    rw [rpow_eq_rpow_sub_one_mul hr0 (p - 4 - 3 * α / 2), hexp]
  have hrs : (2 * r) ^ ((α + 2) / p) =
      (2 ^ ((α + 2) / p) * r ^ ((α + 2) / p - 1)) * r := by
    rw [Real.mul_rpow zero_le_two hr0.le, rpow_eq_rpow_sub_one_mul hr0 ((α + 2) / p)]
    ring
  have h1mr_ne : (1 - r) ^ ((α + 2) / p) ≠ 0 := (Real.rpow_pos_of_pos h1mr _).ne'
  rw [hexp, hrq, hrs]
  field_simp [hr0.ne', h1r.ne', h1mr_ne]

/-- Derivative of `auxG p α` on `(0, 1)`:
`g'(r) = 2^{(α+2)/p} r^{(α+2)/p - 1} / ((1 + r)^2 (1 - r)^{(α+2)/p + 1}) * k(r)`. -/
theorem hasDerivAt_auxG {p α r : ℝ} (hα2 : 0 < α + 2) (hpα : α + 2 < p)
    (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (auxG p α)
      ((2 ^ ((α + 2) / p) * r ^ ((α + 2) / p - 1) /
        ((1 + r) ^ 2 * (1 - r) ^ ((α + 2) / p + 1))) * kPoly p α r) r := by
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < (α + 2) / p := div_pos hα2 hp0
  have hs1 : (α + 2) / p < 1 := (div_lt_one hp0).mpr hpα
  have h1r : 0 < 1 + r := by linarith
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hI := (hasDerivAt_integral_hilbertRatio hs0 hs1 hr0 hr1).const_mul (p - 4 - 3 * α / 2)
  have h2x : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 r := by
    simpa using (hasDerivAt_id r).const_mul 2
  have hnum : HasDerivAt (fun x : ℝ ↦ (2 * x) ^ ((α + 2) / p))
      (2 * ((α + 2) / p) * (2 * r) ^ ((α + 2) / p - 1)) r :=
    h2x.rpow_const (Or.inl (by linarith))
  have hden1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add 1
  have hsub1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r := by
    simpa using (hasDerivAt_id r).const_sub 1
  have hden2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ ((α + 2) / p))
      ((-1) * ((α + 2) / p) * (1 - r) ^ ((α + 2) / p - 1)) r :=
    hsub1.rpow_const (Or.inl h1mr.ne')
  have hden :
      HasDerivAt (fun x : ℝ ↦ (1 + x) * (1 - x) ^ ((α + 2) / p))
        (1 * (1 - r) ^ ((α + 2) / p) +
          (1 + r) * ((-1) * ((α + 2) / p) * (1 - r) ^ ((α + 2) / p - 1))) r :=
    hden1.mul hden2
  have hden_ne : (1 + r) * (1 - r) ^ ((α + 2) / p) ≠ 0 :=
    mul_ne_zero h1r.ne' (Real.rpow_pos_of_pos h1mr _).ne'
  have hquot :
      HasDerivAt (fun x : ℝ ↦ (2 * x) ^ ((α + 2) / p) / ((1 + x) * (1 - x) ^ ((α + 2) / p)))
        ((2 * ((α + 2) / p) * (2 * r) ^ ((α + 2) / p - 1) *
            ((1 + r) * (1 - r) ^ ((α + 2) / p)) -
          (2 * r) ^ ((α + 2) / p) *
            (1 * (1 - r) ^ ((α + 2) / p) +
              (1 + r) * ((-1) * ((α + 2) / p) * (1 - r) ^ ((α + 2) / p - 1)))) /
          ((1 + r) * (1 - r) ^ ((α + 2) / p)) ^ 2) r :=
    hnum.div hden hden_ne
  have hadd :
      HasDerivAt
        (fun x : ℝ ↦ (p - 4 - 3 * α / 2) *
            (∫ t in Set.Ioo (0 : ℝ) (2 * x / (1 + x)),
              t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p)) +
          (2 * x) ^ ((α + 2) / p) / ((1 + x) * (1 - x) ^ ((α + 2) / p)))
        ((p - 4 - 3 * α / 2) *
            (2 ^ ((α + 2) / p) * r ^ ((α + 2) / p - 1) / ((1 + r) * (1 - r) ^ ((α + 2) / p))) +
          (2 * ((α + 2) / p) * (2 * r) ^ ((α + 2) / p - 1) *
              ((1 + r) * (1 - r) ^ ((α + 2) / p)) -
            (2 * r) ^ ((α + 2) / p) *
              (1 * (1 - r) ^ ((α + 2) / p) +
                (1 + r) * ((-1) * ((α + 2) / p) * (1 - r) ^ ((α + 2) / p - 1)))) /
            ((1 + r) * (1 - r) ^ ((α + 2) / p)) ^ 2) r :=
    hI.add hquot
  have hmain :
      HasDerivAt (auxG p α)
        ((p - 4 - 3 * α / 2) *
            (2 ^ ((α + 2) / p) * r ^ ((α + 2) / p - 1) / ((1 + r) * (1 - r) ^ ((α + 2) / p))) +
          (2 * ((α + 2) / p) * (2 * r) ^ ((α + 2) / p - 1) *
              ((1 + r) * (1 - r) ^ ((α + 2) / p)) -
            (2 * r) ^ ((α + 2) / p) *
              (1 * (1 - r) ^ ((α + 2) / p) +
                (1 + r) * ((-1) * ((α + 2) / p) * (1 - r) ^ ((α + 2) / p - 1)))) /
            ((1 + r) * (1 - r) ^ ((α + 2) / p)) ^ 2) r := by
    have hfun :
        (fun x : ℝ ↦ (p - 4 - 3 * α / 2) *
            (∫ t in Set.Ioo (0 : ℝ) (2 * x / (1 + x)),
              t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p)) +
          (2 * x) ^ ((α + 2) / p) / ((1 + x) * (1 - x) ^ ((α + 2) / p))) = auxG p α := by
      ext x
      exact (auxG_def p α x).symm
    rwa [hfun] at hadd
  convert hmain using 1
  rw [kPoly_def]
  have h2r_s : (2 * r) ^ ((α + 2) / p) =
      2 ^ ((α + 2) / p - 1) * 2 * (r ^ ((α + 2) / p - 1) * r) := by
    rw [Real.mul_rpow zero_le_two hr0.le, rpow_eq_rpow_sub_one_mul two_pos ((α + 2) / p),
      rpow_eq_rpow_sub_one_mul hr0 ((α + 2) / p)]
  have h2r_sm1 : (2 * r) ^ ((α + 2) / p - 1) =
      2 ^ ((α + 2) / p - 1) * r ^ ((α + 2) / p - 1) :=
    Real.mul_rpow zero_le_two hr0.le
  have h2_s : (2 : ℝ) ^ ((α + 2) / p) = 2 ^ ((α + 2) / p - 1) * 2 :=
    rpow_eq_rpow_sub_one_mul two_pos ((α + 2) / p)
  have h1mr_s : (1 - r) ^ ((α + 2) / p) =
      (1 - r) ^ ((α + 2) / p - 1) * (1 - r) :=
    rpow_eq_rpow_sub_one_mul h1mr ((α + 2) / p)
  have h1mr_sp1 : (1 - r) ^ ((α + 2) / p + 1) =
      (1 - r) ^ ((α + 2) / p - 1) * (1 - r) ^ 2 :=
    rpow_add_one_eq_rpow_sub_one_mul_sq h1mr ((α + 2) / p)
  have h1mr_sm1_ne : (1 - r) ^ ((α + 2) / p - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos h1mr _).ne'
  rw [h2r_s, h2r_sm1, h2_s, h1mr_s, h1mr_sp1]
  field_simp [hp0.ne', h1r.ne', h1mr.ne', h1mr_sm1_ne]
  ring

private lemma tendsto_hilbertRatio_zero :
    Filter.Tendsto (fun r : ℝ ↦ 2 * r / (1 + r)) (𝓝[>] (0 : ℝ)) (𝓝[Set.Icc (0 : ℝ) 1] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have ht : Filter.Tendsto (fun r : ℝ ↦ 2 * r / (1 + r)) (𝓝 (0 : ℝ)) (𝓝 (2 * 0 / (1 + 0))) :=
      (continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.add continuousAt_id) (by norm_num)
    simpa using ht.mono_left nhdsWithin_le_nhds
  · have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds zero_lt_one)
    refine Filter.mem_of_superset hmem fun r hr ↦ ?_
    have hm := hilbertRatio_mem_Ioo hr.1 hr.2
    exact ⟨hm.1.le, hm.2.le⟩

private lemma tendsto_hilbertRatio_one :
    Filter.Tendsto (fun r : ℝ ↦ 2 * r / (1 + r)) (𝓝[<] (1 : ℝ)) (𝓝[Set.Icc (0 : ℝ) 1] 1) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have ht : Filter.Tendsto (fun r : ℝ ↦ 2 * r / (1 + r)) (𝓝 (1 : ℝ)) (𝓝 (2 * 1 / (1 + 1))) :=
      (continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.add continuousAt_id) (by norm_num)
    rw [show (2 * 1 / (1 + 1) : ℝ) = 1 by norm_num] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  · have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      Filter.mem_of_superset
        (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin)
        fun _ hx ↦ hx
    refine Filter.mem_of_superset hmem fun r hr ↦ ?_
    have hm := hilbertRatio_mem_Ioo hr.1 hr.2
    exact ⟨hm.1.le, hm.2.le⟩

/-- Right-hand limit of `auxG p α` at `0`: $\lim_{r \to 0^+} g(r) = 0$. -/
theorem tendsto_auxG_nhdsGT_zero {p α : ℝ} (hα2 : 0 < α + 2) (hpα : α + 2 < p) :
    Filter.Tendsto (auxG p α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < (α + 2) / p := div_pos hα2 hp0
  have hs1 : (α + 2) / p < 1 := (div_lt_one hp0).mpr hpα
  have hcont :
      ContinuousWithinAt
        (fun u : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) u, t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p))
        (Set.Icc (0 : ℝ) 1) 0 :=
    continuousOn_integral_hilbertKernel hs0 hs1 0 ⟨le_rfl, zero_le_one⟩
  have hI0 :
      Filter.Tendsto
        (fun r : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) (2 * r / (1 + r)),
          t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hcomp :
        Filter.Tendsto
          (fun r : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) (2 * r / (1 + r)),
            t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p))
          (𝓝[>] (0 : ℝ))
          (𝓝 (∫ t in Set.Ioo (0 : ℝ) 0,
            t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p))) :=
      hcont.tendsto.comp tendsto_hilbertRatio_zero
    simpa only [Set.Ioo_self, setIntegral_empty] using hcomp
  have hterm1 :
      Filter.Tendsto
        (fun r : ℝ ↦ (p - 4 - 3 * α / 2) *
          (∫ t in Set.Ioo (0 : ℝ) (2 * r / (1 + r)),
            t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p)))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using hI0.const_mul (p - 4 - 3 * α / 2)
  have h2r : Filter.Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have ht : Filter.Tendsto (fun r : ℝ ↦ 2 * r) (𝓝 (0 : ℝ)) (𝓝 (2 * 0)) :=
      continuousAt_const.mul continuousAt_id
    simpa using ht.mono_left nhdsWithin_le_nhds
  have hnum : Filter.Tendsto (fun r : ℝ ↦ (2 * r) ^ ((α + 2) / p)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    h2r.rpow_const_nhds_zero hs0
  have h1pr : Filter.Tendsto (fun r : ℝ ↦ 1 + r) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have ht : Filter.Tendsto (fun r : ℝ ↦ 1 + r) (𝓝 (0 : ℝ)) (𝓝 (1 + 0)) :=
      continuousAt_const.add continuousAt_id
    simpa using ht.mono_left nhdsWithin_le_nhds
  have h1mr : Filter.Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have ht : Filter.Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 (0 : ℝ)) (𝓝 (1 - 0)) :=
      continuousAt_const.sub continuousAt_id
    simpa using ht.mono_left nhdsWithin_le_nhds
  have hden :
      Filter.Tendsto (fun r : ℝ ↦ (1 + r) * (1 - r) ^ ((α + 2) / p))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hrp :
        Filter.Tendsto (fun r : ℝ ↦ (1 - r) ^ ((α + 2) / p)) (𝓝[>] (0 : ℝ))
          (𝓝 ((1 : ℝ) ^ ((α + 2) / p))) :=
      h1mr.rpow_const (Or.inl one_ne_zero)
    rw [Real.one_rpow] at hrp
    simpa using h1pr.mul hrp
  have hterm2 :
      Filter.Tendsto
        (fun r : ℝ ↦ (2 * r) ^ ((α + 2) / p) / ((1 + r) * (1 - r) ^ ((α + 2) / p)))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hdiv :
        Filter.Tendsto
          (fun r : ℝ ↦ (2 * r) ^ ((α + 2) / p) / ((1 + r) * (1 - r) ^ ((α + 2) / p)))
          (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) / 1)) :=
      hnum.div hden one_ne_zero
    simpa only [zero_div] using hdiv
  have hsum :
      Filter.Tendsto
        (fun r : ℝ ↦ (p - 4 - 3 * α / 2) *
            (∫ t in Set.Ioo (0 : ℝ) (2 * r / (1 + r)),
              t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p)) +
          (2 * r) ^ ((α + 2) / p) / ((1 + r) * (1 - r) ^ ((α + 2) / p)))
        (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) + 0)) :=
    hterm1.add hterm2
  rw [add_zero] at hsum
  refine hsum.congr fun r ↦ (auxG_def p α r).symm

/-- Left-hand limit of `auxF p α` at `1`: $\lim_{r \to 1^-} F_{p,\alpha}(r) = 0$. -/
theorem tendsto_auxF_nhdsLT_one {p α : ℝ} (hα2 : 0 < α + 2) (hpα : α + 2 < p) :
    Filter.Tendsto (auxF p α) (𝓝[<] 1) (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < (α + 2) / p := div_pos hα2 hp0
  have hs1 : (α + 2) / p < 1 := (div_lt_one hp0).mpr hpα
  have hcont :
      ContinuousWithinAt
        (fun u : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) u, t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p))
        (Set.Icc (0 : ℝ) 1) 1 :=
    continuousOn_integral_hilbertKernel hs0 hs1 1 ⟨zero_le_one, le_rfl⟩
  have hI1 :
      Filter.Tendsto
        (fun r : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) (2 * r / (1 + r)),
          t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p))
        (𝓝[<] (1 : ℝ))
        (𝓝 (∫ t in Set.Ioo (0 : ℝ) 1, t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p))) :=
    hcont.tendsto.comp tendsto_hilbertRatio_one
  have hrp :
      Filter.Tendsto (fun r : ℝ ↦ r ^ (p - 4 - 3 * α / 2)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
    have ht :
        Filter.Tendsto (fun r : ℝ ↦ r ^ (p - 4 - 3 * α / 2)) (𝓝 (1 : ℝ))
          (𝓝 ((1 : ℝ) ^ (p - 4 - 3 * α / 2))) :=
      (continuousAt_id.rpow_const (Or.inl one_ne_zero)).tendsto
    rw [Real.one_rpow] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hmul :
      Filter.Tendsto
        (fun r : ℝ ↦ r ^ (p - 4 - 3 * α / 2) *
            (∫ t in Set.Ioo (0 : ℝ) (2 * r / (1 + r)),
              t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p)) -
          ∫ t in Set.Ioo (0 : ℝ) 1,
            t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p))
        (𝓝[<] (1 : ℝ))
        (𝓝 (1 * (∫ t in Set.Ioo (0 : ℝ) 1,
            t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p)) -
          ∫ t in Set.Ioo (0 : ℝ) 1,
            t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p))) :=
    (hrp.mul hI1).sub_const
      (∫ t in Set.Ioo (0 : ℝ) 1, t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p))
  rw [one_mul, sub_self] at hmul
  refine hmul.congr fun r ↦ (auxF_def p α r).symm

/-! ### Nonpositivity of `auxF` on `(0, 1]` -/

/-- Monotonicity argument from $k(r) \ge 0$ on $[0, 1]$ to $F_{p,\alpha}(r) \le 0$ on $(0, 1]$. -/
theorem auxF_nonpos_of_kPoly_nonneg {p α : ℝ} (hα2 : 0 < α + 2) (hpα : α + 2 < p)
    (hk : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ kPoly p α r) :
    ∀ r ∈ Set.Ioc (0 : ℝ) 1, auxF p α r ≤ 0 := by
  have hG_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (auxG p α)
        ((2 ^ ((α + 2) / p) * r ^ ((α + 2) / p - 1) /
          ((1 + r) ^ 2 * (1 - r) ^ ((α + 2) / p + 1))) * kPoly p α r) r :=
    fun r hr ↦ hasDerivAt_auxG hα2 hpα hr.1 hr.2
  have hG_mono : MonotoneOn (auxG p α) (Set.Ioo (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1)
      (fun r hr ↦ (hG_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hG_deriv r (interior_subset hr)).hasDerivWithinAt) fun r hr ↦ ?_
    have hr' : r ∈ Set.Ioo (0 : ℝ) 1 := interior_subset hr
    have hr0 : 0 < r := hr'.1
    have h1r : 0 < 1 + r := by linarith
    have h1mr : 0 < 1 - r := sub_pos.mpr hr'.2
    have hk_r : 0 ≤ kPoly p α r := hk r ⟨hr0.le, hr'.2.le⟩
    positivity
  have hG_nonneg : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ auxG p α r := by
    intro r hr
    have hmem : Set.Ioo (0 : ℝ) r ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds hr.1)
    have hle : ∀ᶠ x in 𝓝[>] (0 : ℝ), auxG p α x ≤ auxG p α r := by
      filter_upwards [hmem] with x hx
      exact hG_mono ⟨hx.1, hx.2.trans hr.2⟩ hr hx.2.le
    exact le_of_tendsto (tendsto_auxG_nhdsGT_zero hα2 hpα) hle
  have hF_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (auxF p α) (r ^ (p - 5 - 3 * α / 2) * auxG p α r) r :=
    fun r hr ↦ hasDerivAt_auxF hα2 hpα hr.1 hr.2
  have hF_mono : MonotoneOn (auxF p α) (Set.Ioo (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1)
      (fun r hr ↦ (hF_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hF_deriv r (interior_subset hr)).hasDerivWithinAt) fun r hr ↦ ?_
    have hr' : r ∈ Set.Ioo (0 : ℝ) 1 := interior_subset hr
    exact mul_nonneg (Real.rpow_nonneg hr'.1.le _) (hG_nonneg r hr')
  intro r hr
  rcases eq_or_lt_of_le hr.2 with rfl | hr1
  · rw [auxF_one]
  · have hr' : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr1⟩
    have hmem : Set.Ioo r 1 ∈ 𝓝[<] (1 : ℝ) :=
      Filter.mem_of_superset
        (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hr1)) self_mem_nhdsWithin)
        fun _ hx ↦ hx
    have hle : ∀ᶠ x in 𝓝[<] (1 : ℝ), auxF p α r ≤ auxF p α x := by
      filter_upwards [hmem] with x hx
      exact hF_mono hr' ⟨hr.1.trans hx.1, hx.2⟩ hx.1.le
    exact ge_of_tendsto (tendsto_auxF_nhdsLT_one hα2 hpα) hle

/-- Under $p > \alpha + 2 > 0$, $6 p^2 - 11 p + 4 \ge 0$, $p \neq 1/3$, and
$\alpha_{\mathrm{low}}(p) \le \alpha \le \alpha_{\mathrm{up}}(p)$, we have
$F_{p,\alpha}(r) \le 0$ for all $r \in (0, 1]$. -/
theorem auxF_nonpos_of_alphaLow_le_le_alphaUp {p α : ℝ} (hα2 : 0 < α + 2) (hpα : α + 2 < p)
    (hdisc : 0 ≤ alphaDiscriminant p) (hp13 : p ≠ 1 / 3) (hlow : alphaLow p ≤ α)
    (hup : α ≤ alphaUp p) : ∀ r ∈ Set.Ioc (0 : ℝ) 1, auxF p α r ≤ 0 :=
  auxF_nonpos_of_kPoly_nonneg hα2 hpα
    (kPoly_nonneg_of_alphaLow_le_le_alphaUp hα2 hpα hdisc hp13 hlow hup)

/-- Nonpositivity of $F_{p,\alpha}(r)$ on $(0, 1]$ along the $p(\alpha)$-curve: for
$\alpha \ge 0$ and $p \ge p_3(\alpha)$, we have $F_{p,\alpha}(r) \le 0$ for all
$r \in (0, 1]$. -/
theorem auxF_nonpos_of_pCurve_le {p α : ℝ} (hα : 0 ≤ α) (hp : pCurve α ≤ p) :
    ∀ r ∈ Set.Ioc (0 : ℝ) 1, auxF p α r ≤ 0 := by
  have hα2 : 0 < α + 2 := by linarith
  have hcrit := pCurveCritical_lt_pCurve hα
  rw [pCurveCritical_def] at hcrit
  have hpα : α + 2 < p := lt_of_lt_of_le hcrit hp
  exact auxF_nonpos_of_kPoly_nonneg hα2 hpα (kPoly_nonneg_of_pCurve_le hα hp)

end Papers.arxiv_2601_13672

end
