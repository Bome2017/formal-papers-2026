module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximiliano Larrain Silva, Amit Acharya,
   "Solving the Dissipation Inequality not as a constitutive restriction", arXiv:2608.02215
   (v1), https://arxiv.org/abs/2608.02215v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2608_02215.PrimalProblem

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Convex Dual Variational Principle and Euler–Lagrange Recovery

This module formalizes the continuous convex dual variational formulation of the augmented
one-dimensional rate-dependent elastoplastic bar problem, including the auxiliary quadratic
potential, pre-dual action functional, dual-to-primal (DtP) map, concavity in the primal variables
and convexity of the reduced dual functional on the DtP zone, integration by parts and recovery of
the augmented Euler–Lagrange governing equations and initial condition, and base-state trapping at
zero slack base state.

## Main declarations

* `auxPotential`, `preDualLagrangian`, `preDualFunctional`: Quadratic auxiliary potential and
  pre-dual Lagrangian / integral action functional.
* `dtpP`, `dtpS`, `dtpA`, `InDtPZone`: Dual-to-primal map components and pointwise DtP convexity
  zone `-cs < α`.
* `dtp_stationarity_iff` and `neg_hessian_diag_pos_iff`: Equivalence of vanishing primal partial
  derivatives with the DtP map, and positivity of the negative primal Hessian diagonal with the
  DtP zone condition.
* `preDualLagrangian_dtp_sub` and `preDualLagrangian_le_dtp`: Exact quadratic completion of
  squares and strict global maximization of the pre-dual Lagrangian in `(p, s, a)` on the DtP
  zone.
* `reducedDualLagrangian`, `dualFunctional`, `reducedDualLagrangian_convexOn`, and
  `dualFunctional_convexOn`: Algebraic normal form and convexity of the reduced dual Lagrangian
  and integral dual functional on the DtP zone.
* `dtpS_zero_sbar`, `dtpS_iterate_zero_sbar`, and `dtpS_stage_zero_sbar`: Fixed-point trapping of
  the slack DtP update at zero base state `sbar = 0`.
* `dualFirstVariation`, `dualFirstVariationIBP`, `dualFirstVariation_eq_ibp`, and
  `euler_lagrange_of_stationary_dual`: First variation, integration-by-parts identity under
  terminal Dirichlet variations `δβ(T) = 0`, and exact Euler–Lagrange recovery of
  `SatisfiesGoverningEquations` on `[0, T]` together with `p_H(0) = p₀`.

## Source correspondence

Formalizes Section 3 (equations `\eqref{eq:predual2}` through `\eqref{eq:dtp_zone}`) together with
the zero-base-state trapping remark in Subsection 3.1 of
`main.tex` (`arXiv:2608.02215v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_02215

open Filter MeasureTheory Set Topology

noncomputable section

private lemma hasDerivAt_quad (a₂ a₁ a₀ x : ℝ) :
    HasDerivAt (fun y ↦ a₂ * y ^ 2 + a₁ * y + a₀) (2 * a₂ * x + a₁) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    have hmul := (hasDerivAt_id x).mul (hasDerivAt_id x)
    have hfun : (id * id : ℝ → ℝ) = fun y ↦ y ^ 2 := by ext y; simp [sq]
    have hval : (1 : ℝ) * id x + id x * 1 = 2 * x := by simp; ring
    rwa [hfun, hval] at hmul
  have hq : HasDerivAt (fun y : ℝ ↦ a₂ * y ^ 2) (2 * a₂ * x) x := by
    have h := hsq.const_mul a₂
    have hval : a₂ * (2 * x) = 2 * a₂ * x := by ring
    rwa [hval] at h
  have hl : HasDerivAt (fun y : ℝ ↦ a₁ * y) a₁ x := by
    simpa using (hasDerivAt_id x).const_mul a₁
  have hsum := (hq.add hl).add_const a₀
  simpa [Pi.add_def] using hsum

/-- Quadratic auxiliary potential penalizing deviations of the primal fields `(p, s, a)` from
prescribed base states `(pbar, sbar, abar)` with weights `(cp, cs, ca)`. -/
@[expose] def auxPotential (cp cs ca p s a pbar sbar abar : ℝ) : ℝ :=
  (cp / 2) * (p - pbar) ^ 2 + (cs / 2) * (s - sbar) ^ 2 + (ca / 2) * (a - abar) ^ 2

@[simp]
theorem auxPotential_apply (cp cs ca p s a pbar sbar abar : ℝ) :
    auxPotential cp cs ca p s a pbar sbar abar =
      (cp / 2) * (p - pbar) ^ 2 + (cs / 2) * (s - sbar) ^ 2 + (ca / 2) * (a - abar) ^ 2 :=
  rfl

/-- At zero plastic weight and zero base states `(sbar, abar) = (0, 0)`, the auxiliary potential
coincides with the quadratic primal dissipation-and-control objective. -/
theorem auxPotential_zero_base_eq (cs ca p s a pbar : ℝ) :
    auxPotential 0 cs ca p s a pbar 0 0 = dissipationObjective ca cs a s := by
  simp only [auxPotential_apply, dissipationObjective_apply]
  ring

/-- Pointwise pre-dual Lagrangian coupling the augmented governing system with dual variables
`(α, β, βt)` and subtracting the quadratic auxiliary potential. -/
@[expose] def preDualLagrangian
    (cp cs ca l fc pbar sbar abar p s a α β βt : ℝ) : ℝ :=
  (l * (fc + a) - (1 / 2) * s ^ 2) * α - p * βt - fc * β - a * β -
    auxPotential cp cs ca p s a pbar sbar abar

@[simp]
theorem preDualLagrangian_apply
    (cp cs ca l fc pbar sbar abar p s a α β βt : ℝ) :
    preDualLagrangian cp cs ca l fc pbar sbar abar p s a α β βt =
      (l * (fc + a) - (1 / 2) * s ^ 2) * α - p * βt - fc * β - a * β -
        auxPotential cp cs ca p s a pbar sbar abar :=
  rfl

/-- Integral pre-dual action functional over `[0, T]` with initial plastic strain datum `p₀`. -/
@[expose] def preDualFunctional (T p₀ cp cs ca : ℝ)
    (l fc pbar sbar abar p s a α β βt : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T,
    preDualLagrangian cp cs ca (l t) (fc t) (pbar t) (sbar t) (abar t)
      (p t) (s t) (a t) (α t) (β t) (βt t)) - p₀ * β 0

@[simp]
theorem preDualFunctional_apply (T p₀ cp cs ca : ℝ)
    (l fc pbar sbar abar p s a α β βt : ℝ → ℝ) :
    preDualFunctional T p₀ cp cs ca l fc pbar sbar abar p s a α β βt =
      (∫ t in (0 : ℝ)..T,
        preDualLagrangian cp cs ca (l t) (fc t) (pbar t) (sbar t) (abar t)
          (p t) (s t) (a t) (α t) (β t) (βt t)) - p₀ * β 0 :=
  rfl

/-- Dual-to-primal plastic strain component `p_H = pbar - βt / cp`. -/
@[expose] def dtpP (cp pbar βt : ℝ) : ℝ :=
  pbar - βt / cp

@[simp]
theorem dtpP_apply (cp pbar βt : ℝ) :
    dtpP cp pbar βt = pbar - βt / cp :=
  rfl

/-- Dual-to-primal slack component `s_H = cs * sbar / (α + cs)`. -/
@[expose] def dtpS (cs sbar α : ℝ) : ℝ :=
  cs * sbar / (α + cs)

@[simp]
theorem dtpS_apply (cs sbar α : ℝ) :
    dtpS cs sbar α = cs * sbar / (α + cs) :=
  rfl

/-- Dual-to-primal corrective rate component `a_H = abar + (l * α - β) / ca`. -/
@[expose] def dtpA (ca l abar α β : ℝ) : ℝ :=
  abar + (l * α - β) / ca

@[simp]
theorem dtpA_apply (ca l abar α β : ℝ) :
    dtpA ca l abar α β = abar + (l * α - β) / ca :=
  rfl

/-- Pointwise membership in the dual-to-primal convexity zone `-cs < α`. -/
@[expose] def InDtPZone (cs α : ℝ) : Prop :=
  -cs < α

@[simp]
theorem inDtPZone_iff (cs α : ℝ) :
    InDtPZone cs α ↔ -cs < α :=
  Iff.rfl

/-- On the DtP zone, the shifted dual denominator `α + cs` is strictly positive. -/
theorem add_pos_of_inDtPZone {cs α : ℝ} (h : InDtPZone cs α) : 0 < α + cs := by
  rw [inDtPZone_iff] at h
  linarith

/-- The zero dual multiplier `α = 0` belongs to the DtP zone if and only if `0 < cs`. -/
theorem zero_inDtPZone_iff (cs : ℝ) : InDtPZone cs 0 ↔ 0 < cs := by
  simp [inDtPZone_iff]

/-- Partial derivative of the pre-dual Lagrangian with respect to plastic strain `p`. -/
theorem hasDerivAt_preDualLagrangian_p
    (cp cs ca l fc pbar sbar abar p s a α β βt : ℝ) :
    HasDerivAt (fun q ↦ preDualLagrangian cp cs ca l fc pbar sbar abar q s a α β βt)
      (-βt - cp * (p - pbar)) p := by
  have hfun : (fun q ↦ preDualLagrangian cp cs ca l fc pbar sbar abar q s a α β βt) =
      fun q ↦ (-cp / 2) * q ^ 2 + (cp * pbar - βt) * q +
        ((l * (fc + a) - (1 / 2) * s ^ 2) * α - fc * β - a * β -
          (cp / 2) * pbar ^ 2 - (cs / 2) * (s - sbar) ^ 2 - (ca / 2) * (a - abar) ^ 2) := by
    ext q; simp only [preDualLagrangian_apply, auxPotential_apply]; ring
  have hval : 2 * (-cp / 2) * p + (cp * pbar - βt) = -βt - cp * (p - pbar) := by ring
  rw [hfun, ← hval]
  exact hasDerivAt_quad _ _ _ p

/-- Partial derivative of the pre-dual Lagrangian with respect to the slack field `s`. -/
theorem hasDerivAt_preDualLagrangian_s
    (cp cs ca l fc pbar sbar abar p s a α β βt : ℝ) :
    HasDerivAt (fun r ↦ preDualLagrangian cp cs ca l fc pbar sbar abar p r a α β βt)
      (cs * sbar - (α + cs) * s) s := by
  have hfun : (fun r ↦ preDualLagrangian cp cs ca l fc pbar sbar abar p r a α β βt) =
      fun r ↦ (-(α + cs) / 2) * r ^ 2 + (cs * sbar) * r +
        (l * (fc + a) * α - p * βt - fc * β - a * β -
          (cp / 2) * (p - pbar) ^ 2 - (cs / 2) * sbar ^ 2 - (ca / 2) * (a - abar) ^ 2) := by
    ext r; simp only [preDualLagrangian_apply, auxPotential_apply]; ring
  have hval : 2 * (-(α + cs) / 2) * s + cs * sbar = cs * sbar - (α + cs) * s := by ring
  rw [hfun, ← hval]
  exact hasDerivAt_quad _ _ _ s

/-- Partial derivative of the pre-dual Lagrangian with respect to the corrective field `a`. -/
theorem hasDerivAt_preDualLagrangian_a
    (cp cs ca l fc pbar sbar abar p s a α β βt : ℝ) :
    HasDerivAt (fun b ↦ preDualLagrangian cp cs ca l fc pbar sbar abar p s b α β βt)
      (l * α - β - ca * (a - abar)) a := by
  have hfun : (fun b ↦ preDualLagrangian cp cs ca l fc pbar sbar abar p s b α β βt) =
      fun b ↦ (-ca / 2) * b ^ 2 + (l * α - β + ca * abar) * b +
        ((l * fc - (1 / 2) * s ^ 2) * α - p * βt - fc * β -
          (cp / 2) * (p - pbar) ^ 2 - (cs / 2) * (s - sbar) ^ 2 - (ca / 2) * abar ^ 2) := by
    ext b; simp only [preDualLagrangian_apply, auxPotential_apply]; ring
  have hval : 2 * (-ca / 2) * a + (l * α - β + ca * abar) = l * α - β - ca * (a - abar) := by
    ring
  rw [hfun, ← hval]
  exact hasDerivAt_quad _ _ _ a

/-- Stationarity of the pre-dual Lagrangian with respect to `(p, s, a)` holds if and only if
`(p, s, a)` is given by the dual-to-primal map `(dtpP, dtpS, dtpA)`. -/
theorem dtp_stationarity_iff {cp cs ca l fc pbar sbar abar p s a α β βt : ℝ}
    (hcp : cp ≠ 0) (hca : ca ≠ 0) (hαcs : α + cs ≠ 0) :
    (deriv (fun q ↦ preDualLagrangian cp cs ca l fc pbar sbar abar q s a α β βt) p = 0 ∧
      deriv (fun r ↦ preDualLagrangian cp cs ca l fc pbar sbar abar p r a α β βt) s = 0 ∧
      deriv (fun b ↦ preDualLagrangian cp cs ca l fc pbar sbar abar p s b α β βt) a = 0) ↔
      p = dtpP cp pbar βt ∧ s = dtpS cs sbar α ∧ a = dtpA ca l abar α β := by
  rw [(hasDerivAt_preDualLagrangian_p cp cs ca l fc pbar sbar abar p s a α β βt).deriv,
    (hasDerivAt_preDualLagrangian_s cp cs ca l fc pbar sbar abar p s a α β βt).deriv,
    (hasDerivAt_preDualLagrangian_a cp cs ca l fc pbar sbar abar p s a α β βt).deriv]
  simp only [dtpP_apply, dtpS_apply, dtpA_apply]
  constructor
  · rintro ⟨hp, hs, ha⟩
    refine ⟨?_, ?_, ?_⟩
    · have hp' : cp * (p - pbar) = -βt := by linarith
      calc
        p = pbar + cp * (p - pbar) / cp := by field_simp [hcp]; ring
        _ = pbar + -βt / cp := by rw [hp']
        _ = pbar - βt / cp := by ring
    · have hs' : (α + cs) * s = cs * sbar := by linarith
      calc
        s = (α + cs) * s / (α + cs) := by field_simp [hαcs]
        _ = cs * sbar / (α + cs) := by rw [hs']
    · have ha' : ca * (a - abar) = l * α - β := by linarith
      calc
        a = abar + ca * (a - abar) / ca := by field_simp [hca]; ring
        _ = abar + (l * α - β) / ca := by rw [ha']
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨by field_simp [hcp]; ring, by field_simp [hαcs]; ring, by field_simp [hca]; ring⟩

/-- Diagonal entries of the negative second primal derivative of `preDualLagrangian` equal
`(cp, α + cs, ca)`. -/
theorem neg_second_deriv_preDualLagrangian
    (cp cs ca l fc pbar sbar abar p s a α β βt : ℝ) :
    -deriv (fun q ↦
        deriv (fun q' ↦ preDualLagrangian cp cs ca l fc pbar sbar abar q' s a α β βt) q) p = cp ∧
      -deriv (fun r ↦
        deriv (fun r' ↦ preDualLagrangian cp cs ca l fc pbar sbar abar p r' a α β βt) r) s =
          α + cs ∧
      -deriv (fun b ↦
        deriv (fun b' ↦ preDualLagrangian cp cs ca l fc pbar sbar abar p s b' α β βt) b) a =
          ca := by
  have hp_eq : (fun q ↦
      deriv (fun q' ↦ preDualLagrangian cp cs ca l fc pbar sbar abar q' s a α β βt) q) =
      fun q ↦ 0 * q ^ 2 + (-cp) * q + (cp * pbar - βt) := by
    ext q
    rw [(hasDerivAt_preDualLagrangian_p cp cs ca l fc pbar sbar abar q s a α β βt).deriv]
    ring
  have hs_eq : (fun r ↦
      deriv (fun r' ↦ preDualLagrangian cp cs ca l fc pbar sbar abar p r' a α β βt) r) =
      fun r ↦ 0 * r ^ 2 + (-(α + cs)) * r + cs * sbar := by
    ext r
    rw [(hasDerivAt_preDualLagrangian_s cp cs ca l fc pbar sbar abar p r a α β βt).deriv]
    ring
  have ha_eq : (fun b ↦
      deriv (fun b' ↦ preDualLagrangian cp cs ca l fc pbar sbar abar p s b' α β βt) b) =
      fun b ↦ 0 * b ^ 2 + (-ca) * b + (l * α - β + ca * abar) := by
    ext b
    rw [(hasDerivAt_preDualLagrangian_a cp cs ca l fc pbar sbar abar p s b α β βt).deriv]
    ring
  rw [hp_eq, hs_eq, ha_eq, (hasDerivAt_quad 0 (-cp) _ p).deriv,
    (hasDerivAt_quad 0 (-(α + cs)) _ s).deriv, (hasDerivAt_quad 0 (-ca) _ a).deriv]
  exact ⟨by ring, by ring, by ring⟩

/-- Strict positivity of the negative primal Hessian diagonal `(cp, α + cs, ca)` is equivalent to
positivity of `cp` and `ca` together with membership `InDtPZone cs α`. -/
theorem neg_hessian_diag_pos_iff (cp cs ca α : ℝ) :
    0 < cp ∧ 0 < α + cs ∧ 0 < ca ↔ 0 < cp ∧ 0 < ca ∧ InDtPZone cs α := by
  rw [inDtPZone_iff]
  constructor <;> (rintro ⟨h1, h2, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith)

/-- Exact quadratic excess of `preDualLagrangian` at the DtP point `(dtpP, dtpS, dtpA)` over any
primal triple `(p, s, a)`. -/
theorem preDualLagrangian_dtp_sub {cp cs ca l fc pbar sbar abar p s a α β βt : ℝ}
    (hcp : cp ≠ 0) (hca : ca ≠ 0) (hαcs : α + cs ≠ 0) :
    preDualLagrangian cp cs ca l fc pbar sbar abar
        (dtpP cp pbar βt) (dtpS cs sbar α) (dtpA ca l abar α β) α β βt -
      preDualLagrangian cp cs ca l fc pbar sbar abar p s a α β βt =
      (cp / 2) * (p - dtpP cp pbar βt) ^ 2 +
        ((α + cs) / 2) * (s - dtpS cs sbar α) ^ 2 +
        (ca / 2) * (a - dtpA ca l abar α β) ^ 2 := by
  simp only [preDualLagrangian_apply, auxPotential_apply, dtpP_apply, dtpS_apply, dtpA_apply]
  field_simp [hcp, hca, hαcs]
  ring

/-- On the DtP zone with `0 < cp` and `0 < ca`, the DtP point uniquely maximizes
`preDualLagrangian` over all primal states `(p, s, a)`. -/
theorem preDualLagrangian_le_dtp {cp cs ca l fc pbar sbar abar p s a α β βt : ℝ}
    (hcp : 0 < cp) (hca : 0 < ca) (hzone : InDtPZone cs α) :
    preDualLagrangian cp cs ca l fc pbar sbar abar p s a α β βt ≤
      preDualLagrangian cp cs ca l fc pbar sbar abar
        (dtpP cp pbar βt) (dtpS cs sbar α) (dtpA ca l abar α β) α β βt ∧
      (preDualLagrangian cp cs ca l fc pbar sbar abar p s a α β βt =
        preDualLagrangian cp cs ca l fc pbar sbar abar
          (dtpP cp pbar βt) (dtpS cs sbar α) (dtpA ca l abar α β) α β βt ↔
        p = dtpP cp pbar βt ∧ s = dtpS cs sbar α ∧ a = dtpA ca l abar α β) := by
  have hαcs : 0 < α + cs := add_pos_of_inDtPZone hzone
  have hdiff := preDualLagrangian_dtp_sub (l := l) (fc := fc) (pbar := pbar) (sbar := sbar)
    (abar := abar) (p := p) (s := s) (a := a) (β := β) (βt := βt) hcp.ne' hca.ne' hαcs.ne'
  have h1 : 0 ≤ (cp / 2) * (p - dtpP cp pbar βt) ^ 2 := by positivity
  have h2 : 0 ≤ ((α + cs) / 2) * (s - dtpS cs sbar α) ^ 2 := by positivity
  have h3 : 0 ≤ (ca / 2) * (a - dtpA ca l abar α β) ^ 2 := by positivity
  refine ⟨by linarith, ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩⟩
  have hp0' : (cp / 2) * (p - dtpP cp pbar βt) ^ 2 ≤ 0 := by linarith
  have hs0' : ((α + cs) / 2) * (s - dtpS cs sbar α) ^ 2 ≤ 0 := by linarith
  have ha0' : (ca / 2) * (a - dtpA ca l abar α β) ^ 2 ≤ 0 := by linarith
  have hp0 : (p - dtpP cp pbar βt) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hp0' (by positivity)
  have hs0 : (s - dtpS cs sbar α) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hs0' (by positivity)
  have ha0 : (a - dtpA ca l abar α β) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right ha0' (by positivity)
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hp0 (sq_nonneg _))),
    sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs0 (sq_nonneg _))),
    sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ha0 (sq_nonneg _)))⟩

/-- Reduced dual Lagrangian obtained by substituting the dual-to-primal map into the pre-dual
Lagrangian. -/
@[expose] def reducedDualLagrangian
    (cp cs ca l fc pbar sbar abar α β βt : ℝ) : ℝ :=
  preDualLagrangian cp cs ca l fc pbar sbar abar
    (dtpP cp pbar βt) (dtpS cs sbar α) (dtpA ca l abar α β) α β βt

@[simp]
theorem reducedDualLagrangian_apply
    (cp cs ca l fc pbar sbar abar α β βt : ℝ) :
    reducedDualLagrangian cp cs ca l fc pbar sbar abar α β βt =
      preDualLagrangian cp cs ca l fc pbar sbar abar
        (dtpP cp pbar βt) (dtpS cs sbar α) (dtpA ca l abar α β) α β βt :=
  rfl

/-- Algebraic normal form of `reducedDualLagrangian` separating affine terms, positive quadratic
forms in `βt` and `l * α - β`, and the rational convex term in `α`. -/
theorem reducedDualLagrangian_eq_normal_form {cp cs ca l fc pbar sbar abar α β βt : ℝ}
    (hcp : cp ≠ 0) (hca : ca ≠ 0) (hαcs : α + cs ≠ 0) :
    reducedDualLagrangian cp cs ca l fc pbar sbar abar α β βt =
      l * (fc + abar) * α - (fc + abar) * β - pbar * βt +
        βt ^ 2 / (2 * cp) + (l * α - β) ^ 2 / (2 * ca) -
        cs * sbar ^ 2 * α / (2 * (α + cs)) := by
  simp only [reducedDualLagrangian_apply, preDualLagrangian_apply, auxPotential_apply,
    dtpP_apply, dtpS_apply, dtpA_apply]
  field_simp [hcp, hca, hαcs]
  ring

/-- Convexity of the pointwise DtP domain `{d : ℝ × ℝ × ℝ | InDtPZone cs d.1}`. -/
theorem convex_dtpZoneSet (cs : ℝ) :
    Convex ℝ {d : ℝ × ℝ × ℝ | InDtPZone cs d.1} := by
  intro d₁ hd₁ d₂ hd₂ u v hu hv huv
  simp only [Set.mem_ofPred_eq, inDtPZone_iff, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    at hd₁ hd₂ ⊢
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hv1 : v = 1 := by linarith
    simpa [hv1] using hd₂
  · have h1 : u * (-cs) < u * d₁.1 := mul_lt_mul_of_pos_left hd₁ hu_pos
    have h2 : v * (-cs) ≤ v * d₂.1 := mul_le_mul_of_nonneg_left hd₂.le hv
    calc
      -cs = (u + v) * (-cs) := by rw [huv, one_mul]
      _ = u * (-cs) + v * (-cs) := by ring
      _ < u * d₁.1 + v * d₂.1 := add_lt_add_of_lt_of_le h1 h2

/-- Exact secant excess of `reducedDualLagrangian` along any convex combination `u • d₁ + v • d₂`
in the DtP zone (`u + v = 1`). -/
theorem reducedDualLagrangian_secant_sub {cp cs ca l fc pbar sbar abar : ℝ}
    {d₁ d₂ : ℝ × ℝ × ℝ} {u v : ℝ}
    (hcp : cp ≠ 0) (hca : ca ≠ 0)
    (hd₁ : InDtPZone cs d₁.1) (hd₂ : InDtPZone cs d₂.1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    let d := u • d₁ + v • d₂
    u * reducedDualLagrangian cp cs ca l fc pbar sbar abar d₁.1 d₁.2.1 d₁.2.2 +
      v * reducedDualLagrangian cp cs ca l fc pbar sbar abar d₂.1 d₂.2.1 d₂.2.2 -
      reducedDualLagrangian cp cs ca l fc pbar sbar abar d.1 d.2.1 d.2.2 =
      u * v * (d₁.2.2 - d₂.2.2) ^ 2 / (2 * cp) +
        u * v * ((l * d₁.1 - d₁.2.1) - (l * d₂.1 - d₂.2.1)) ^ 2 / (2 * ca) +
        u * v * cs ^ 2 * sbar ^ 2 * (d₁.1 - d₂.1) ^ 2 /
          (2 * (d₁.1 + cs) * (d₂.1 + cs) * (d.1 + cs)) := by
  intro d
  have hd : InDtPZone cs d.1 := convex_dtpZoneSet cs hd₁ hd₂ hu hv huv
  have hq₁ : d₁.1 + cs ≠ 0 := (add_pos_of_inDtPZone hd₁).ne'
  have hq₂ : d₂.1 + cs ≠ 0 := (add_pos_of_inDtPZone hd₂).ne'
  have hqd : d.1 + cs ≠ 0 := (add_pos_of_inDtPZone hd).ne'
  rw [reducedDualLagrangian_eq_normal_form hcp hca hq₁,
    reducedDualLagrangian_eq_normal_form hcp hca hq₂,
    reducedDualLagrangian_eq_normal_form hcp hca hqd]
  have hv_eq : v = 1 - u := eq_sub_of_add_eq' huv
  have hd1 : d.1 = u * d₁.1 + (1 - u) * d₂.1 := by simp [d, hv_eq]
  have hd21 : d.2.1 = u * d₁.2.1 + (1 - u) * d₂.2.1 := by simp [d, hv_eq]
  have hd22 : d.2.2 = u * d₁.2.2 + (1 - u) * d₂.2.2 := by simp [d, hv_eq]
  have hqd' : u * d₁.1 + (1 - u) * d₂.1 + cs ≠ 0 := hd1 ▸ hqd
  rw [hd1, hd21, hd22, hv_eq]
  field_simp [hcp, hca, hq₁, hq₂, hqd']
  ring

/-- Pointwise convexity of `reducedDualLagrangian` on `{d : ℝ × ℝ × ℝ | InDtPZone cs d.1}` for
positive penalty weights `0 < cp` and `0 < ca`. -/
theorem reducedDualLagrangian_convexOn {cp cs ca l fc pbar sbar abar : ℝ}
    (hcp : 0 < cp) (hca : 0 < ca) :
    ConvexOn ℝ {d : ℝ × ℝ × ℝ | InDtPZone cs d.1}
      (fun d ↦ reducedDualLagrangian cp cs ca l fc pbar sbar abar d.1 d.2.1 d.2.2) := by
  refine ⟨convex_dtpZoneSet cs, fun d₁ hd₁ d₂ hd₂ u v hu hv huv ↦ ?_⟩
  have hd : InDtPZone cs (u • d₁ + v • d₂).1 := convex_dtpZoneSet cs hd₁ hd₂ hu hv huv
  have hq₁ : 0 < d₁.1 + cs := add_pos_of_inDtPZone hd₁
  have hq₂ : 0 < d₂.1 + cs := add_pos_of_inDtPZone hd₂
  have hqd : 0 < (u • d₁ + v • d₂).1 + cs := add_pos_of_inDtPZone hd
  have hsec := reducedDualLagrangian_secant_sub (l := l) (fc := fc) (pbar := pbar) (sbar := sbar)
    (abar := abar) hcp.ne' hca.ne' hd₁ hd₂ hu hv huv
  have hnonneg : 0 ≤
      u * v * (d₁.2.2 - d₂.2.2) ^ 2 / (2 * cp) +
        u * v * ((l * d₁.1 - d₁.2.1) - (l * d₂.1 - d₂.2.1)) ^ 2 / (2 * ca) +
        u * v * cs ^ 2 * sbar ^ 2 * (d₁.1 - d₂.1) ^ 2 /
          (2 * (d₁.1 + cs) * (d₂.1 + cs) * ((u • d₁ + v • d₂).1 + cs)) := by positivity
  simp only [smul_eq_mul]
  linarith

/-- Integral reduced dual action functional `S_H[D]` obtained by substituting the DtP map into
`preDualFunctional`. -/
@[expose] def dualFunctional (T p₀ cp cs ca : ℝ)
    (l fc pbar sbar abar α β βt : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T,
    reducedDualLagrangian cp cs ca (l t) (fc t) (pbar t) (sbar t) (abar t)
      (α t) (β t) (βt t)) - p₀ * β 0

@[simp]
theorem dualFunctional_apply (T p₀ cp cs ca : ℝ)
    (l fc pbar sbar abar α β βt : ℝ → ℝ) :
    dualFunctional T p₀ cp cs ca l fc pbar sbar abar α β βt =
      (∫ t in (0 : ℝ)..T,
        reducedDualLagrangian cp cs ca (l t) (fc t) (pbar t) (sbar t) (abar t)
          (α t) (β t) (βt t)) - p₀ * β 0 :=
  rfl

/-- Substituting the DtP trajectories into `preDualFunctional` yields `dualFunctional`. -/
theorem dualFunctional_eq_preDualFunctional (T p₀ cp cs ca : ℝ)
    (l fc pbar sbar abar α β βt : ℝ → ℝ) :
    dualFunctional T p₀ cp cs ca l fc pbar sbar abar α β βt =
      preDualFunctional T p₀ cp cs ca l fc pbar sbar abar
        (fun t ↦ dtpP cp (pbar t) (βt t))
        (fun t ↦ dtpS cs (sbar t) (α t))
        (fun t ↦ dtpA ca (l t) (abar t) (α t) (β t)) α β βt :=
  rfl

private lemma continuousOn_reducedDualLagrangian_of_inDtPZone {T cp cs ca : ℝ}
    {l fc pbar sbar abar α β βt : ℝ → ℝ}
    (hl : ContinuousOn l (Icc 0 T)) (hfc : ContinuousOn fc (Icc 0 T))
    (hpbar : ContinuousOn pbar (Icc 0 T)) (hsbar : ContinuousOn sbar (Icc 0 T))
    (habar : ContinuousOn abar (Icc 0 T))
    (hα : ContinuousOn α (Icc 0 T)) (hβ : ContinuousOn β (Icc 0 T))
    (hβt : ContinuousOn βt (Icc 0 T))
    (hzone : ∀ t ∈ Icc 0 T, InDtPZone cs (α t)) :
    ContinuousOn (fun t ↦ reducedDualLagrangian cp cs ca (l t) (fc t) (pbar t) (sbar t) (abar t)
      (α t) (β t) (βt t)) (Icc 0 T) := by
  have hpH : ContinuousOn (fun t ↦ dtpP cp (pbar t) (βt t)) (Icc 0 T) :=
    hpbar.sub (hβt.div_const cp)
  have hsH : ContinuousOn (fun t ↦ dtpS cs (sbar t) (α t)) (Icc 0 T) :=
    (continuousOn_const.mul hsbar).div (hα.add continuousOn_const)
      fun t ht ↦ (add_pos_of_inDtPZone (hzone t ht)).ne'
  have haH : ContinuousOn (fun t ↦ dtpA ca (l t) (abar t) (α t) (β t)) (Icc 0 T) :=
    habar.add (((hl.mul hα).sub hβ).div_const ca)
  have haux : ContinuousOn (fun t ↦ auxPotential cp cs ca (dtpP cp (pbar t) (βt t))
      (dtpS cs (sbar t) (α t)) (dtpA ca (l t) (abar t) (α t) (β t))
      (pbar t) (sbar t) (abar t)) (Icc 0 T) :=
    ((continuousOn_const.mul ((hpH.sub hpbar).pow 2)).add
      (continuousOn_const.mul ((hsH.sub hsbar).pow 2))).add
      (continuousOn_const.mul ((haH.sub habar).pow 2))
  exact (((((hl.mul (hfc.add haH)).sub (continuousOn_const.mul (hsH.pow 2))).mul hα).sub
    (hpH.mul hβt)).sub (hfc.mul hβ)).sub (haH.mul hβ) |>.sub haux

/-- Convexity of the integral dual functional `S_H[D]` on the space of `C^1` dual trajectories
`(α, β)` satisfying `InDtPZone cs (α t)` for all `t ∈ [0, T]`. -/
theorem dualFunctional_convexOn {T p₀ cp cs ca : ℝ} (hT : 0 ≤ T)
    (hcp : 0 < cp) (hca : 0 < ca)
    {l fc pbar sbar abar : ℝ → ℝ}
    (hl : ContinuousOn l (Icc 0 T)) (hfc : ContinuousOn fc (Icc 0 T))
    (hpbar : ContinuousOn pbar (Icc 0 T)) (hsbar : ContinuousOn sbar (Icc 0 T))
    (habar : ContinuousOn abar (Icc 0 T)) :
    ConvexOn ℝ
      {D : (ℝ → ℝ) × (ℝ → ℝ) |
        ContinuousOn D.1 (Icc 0 T) ∧ Differentiable ℝ D.2 ∧
          ContinuousOn (deriv D.2) (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, InDtPZone cs (D.1 t)}
      (fun D ↦ dualFunctional T p₀ cp cs ca l fc pbar sbar abar D.1 D.2 (deriv D.2)) := by
  have hconv_dom : Convex ℝ
      {D : (ℝ → ℝ) × (ℝ → ℝ) |
        ContinuousOn D.1 (Icc 0 T) ∧ Differentiable ℝ D.2 ∧
          ContinuousOn (deriv D.2) (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, InDtPZone cs (D.1 t)} := by
    intro D₁ hD₁ D₂ hD₂ u v hu hv huv
    rcases hD₁ with ⟨hα₁, hdiff₁, hβt₁, hz₁⟩
    rcases hD₂ with ⟨hα₂, hdiff₂, hβt₂, hz₂⟩
    have hderiv_eq : deriv (u • D₁.2 + v • D₂.2) = u • deriv D₁.2 + v • deriv D₂.2 := by
      ext t
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        (((hdiff₁ t).hasDerivAt.const_smul u).add ((hdiff₂ t).hasDerivAt.const_smul v)).deriv
    refine ⟨(hα₁.const_smul u).add (hα₂.const_smul v),
      (hdiff₁.const_smul u).add (hdiff₂.const_smul v),
      hderiv_eq ▸ (hβt₁.const_smul u).add (hβt₂.const_smul v), fun t ht ↦ ?_⟩
    have hz1' : (D₁.1 t, (0 : ℝ), (0 : ℝ)) ∈ {d : ℝ × ℝ × ℝ | InDtPZone cs d.1} := hz₁ t ht
    have hz2' : (D₂.1 t, (0 : ℝ), (0 : ℝ)) ∈ {d : ℝ × ℝ × ℝ | InDtPZone cs d.1} := hz₂ t ht
    simpa [Prod.fst_add, Prod.smul_fst] using convex_dtpZoneSet cs hz1' hz2' hu hv huv
  refine ⟨hconv_dom, fun D₁ hD₁ D₂ hD₂ u v hu hv huv ↦ ?_⟩
  have hD := hconv_dom hD₁ hD₂ hu hv huv
  rcases hD₁ with ⟨hα₁, hdiff₁, hβt₁, hz₁⟩
  rcases hD₂ with ⟨hα₂, hdiff₂, hβt₂, hz₂⟩
  rcases hD with ⟨hα, hdiff, hβt, hz⟩
  have hderiv_comb : ∀ t, deriv (u • D₁ + v • D₂).2 t =
      u * deriv D₁.2 t + v * deriv D₂.2 t := fun t ↦ by
    simpa [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (((hdiff₁ t).hasDerivAt.const_smul u).add ((hdiff₂ t).hasDerivAt.const_smul v)).deriv
  have hint₁ := (continuousOn_reducedDualLagrangian_of_inDtPZone (cp := cp) (ca := ca)
    hl hfc hpbar hsbar habar hα₁ hdiff₁.continuous.continuousOn hβt₁
    hz₁).intervalIntegrable_of_Icc (μ := volume) hT
  have hint₂ := (continuousOn_reducedDualLagrangian_of_inDtPZone (cp := cp) (ca := ca)
    hl hfc hpbar hsbar habar hα₂ hdiff₂.continuous.continuousOn hβt₂
    hz₂).intervalIntegrable_of_Icc (μ := volume) hT
  have hint_comb := (continuousOn_reducedDualLagrangian_of_inDtPZone (cp := cp) (ca := ca)
    hl hfc hpbar hsbar habar hα hdiff.continuous.continuousOn hβt
    hz).intervalIntegrable_of_Icc (μ := volume) hT
  have hle_int : (∫ t in (0 : ℝ)..T,
      reducedDualLagrangian cp cs ca (l t) (fc t) (pbar t) (sbar t) (abar t)
        ((u • D₁ + v • D₂).1 t) ((u • D₁ + v • D₂).2 t) (deriv (u • D₁ + v • D₂).2 t)) ≤
      ∫ t in (0 : ℝ)..T,
        (u * reducedDualLagrangian cp cs ca (l t) (fc t) (pbar t) (sbar t) (abar t)
          (D₁.1 t) (D₁.2 t) (deriv D₁.2 t) +
        v * reducedDualLagrangian cp cs ca (l t) (fc t) (pbar t) (sbar t) (abar t)
          (D₂.1 t) (D₂.2 t) (deriv D₂.2 t)) := by
    refine intervalIntegral.integral_mono_on hT hint_comb
      ((hint₁.const_mul u).add (hint₂.const_mul v)) fun t ht ↦ ?_
    rw [hderiv_comb t]
    exact (reducedDualLagrangian_convexOn (l := l t) (fc := fc t) (pbar := pbar t)
      (sbar := sbar t) (abar := abar t) hcp hca).2
      (x := (D₁.1 t, D₁.2 t, deriv D₁.2 t)) (hz₁ t ht)
      (y := (D₂.1 t, D₂.2 t, deriv D₂.2 t)) (hz₂ t ht) hu hv huv
  rw [intervalIntegral.integral_add (hint₁.const_mul u) (hint₂.const_mul v),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle_int
  have hbc : p₀ * (u • D₁ + v • D₂).2 0 = u * (p₀ * D₁.2 0) + v * (p₀ * D₂.2 0) := by
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [dualFunctional_apply, smul_eq_mul]
  linarith

/-- Vanishing of the slack DtP map whenever the slack base state is zero. -/
theorem dtpS_zero_sbar (cs α : ℝ) : dtpS cs 0 α = 0 := by
  simp [dtpS]

/-- Base-state trapping at `sbar = 0`: iterating the slack DtP update across `k` stages starting
from `sbar = 0` remains identically zero for all `k`. -/
theorem dtpS_iterate_zero_sbar (cs α : ℝ) (k : ℕ) :
    (fun sb ↦ dtpS cs sb α)^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, dtpS_zero_sbar]

/-- Stage-varying base-state trapping: for any sequence `α : ℕ → ℝ` of dual multipliers across
stages, updating `sbar (j + 1) = dtpS cs (sbar j) (α j)` from `sbar 0 = 0` stays zero. -/
theorem dtpS_stage_zero_sbar {cs : ℝ} {α sbar : ℕ → ℝ} (h0 : sbar 0 = 0)
    (hstep : ∀ j, sbar (j + 1) = dtpS cs (sbar j) (α j)) (k : ℕ) :
    sbar k = 0 := by
  induction k with
  | zero => exact h0
  | succ k ih => rw [hstep k, ih, dtpS_zero_sbar]

/-- First variation of the dual action functional at `(α, β, βt)` in direction `(δα, δβ, δβt)`. -/
@[expose] def dualFirstVariation (T p₀ cp cs ca : ℝ)
    (l fc pbar sbar abar α β βt δα δβ δβt : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T,
    ((l t * (fc t + dtpA ca (l t) (abar t) (α t) (β t)) -
        (1 / 2) * dtpS cs (sbar t) (α t) ^ 2) * δα t -
      dtpP cp (pbar t) (βt t) * δβt t -
      fc t * δβ t -
      dtpA ca (l t) (abar t) (α t) (β t) * δβ t)) -
    p₀ * δβ 0

@[simp]
theorem dualFirstVariation_apply (T p₀ cp cs ca : ℝ)
    (l fc pbar sbar abar α β βt δα δβ δβt : ℝ → ℝ) :
    dualFirstVariation T p₀ cp cs ca l fc pbar sbar abar α β βt δα δβ δβt =
      (∫ t in (0 : ℝ)..T,
        ((l t * (fc t + dtpA ca (l t) (abar t) (α t) (β t)) -
            (1 / 2) * dtpS cs (sbar t) (α t) ^ 2) * δα t -
          dtpP cp (pbar t) (βt t) * δβt t -
          fc t * δβ t -
          dtpA ca (l t) (abar t) (α t) (β t) * δβ t)) -
        p₀ * δβ 0 :=
  rfl

/-- Integrated-by-parts form of the dual first variation under terminal Dirichlet variations
`δβ(T) = 0`, isolating the augmented governing residuals and the initial condition residual. -/
@[expose] def dualFirstVariationIBP (T p₀ cp cs ca : ℝ)
    (l fc pbar sbar abar α β βt pH' δα δβ : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T,
    ((l t * (fc t + dtpA ca (l t) (abar t) (α t) (β t)) -
        (1 / 2) * dtpS cs (sbar t) (α t) ^ 2) * δα t +
      (pH' t - fc t - dtpA ca (l t) (abar t) (α t) (β t)) * δβ t)) +
    (dtpP cp (pbar 0) (βt 0) - p₀) * δβ 0

@[simp]
theorem dualFirstVariationIBP_apply (T p₀ cp cs ca : ℝ)
    (l fc pbar sbar abar α β βt pH' δα δβ : ℝ → ℝ) :
    dualFirstVariationIBP T p₀ cp cs ca l fc pbar sbar abar α β βt pH' δα δβ =
      (∫ t in (0 : ℝ)..T,
        ((l t * (fc t + dtpA ca (l t) (abar t) (α t) (β t)) -
            (1 / 2) * dtpS cs (sbar t) (α t) ^ 2) * δα t +
          (pH' t - fc t - dtpA ca (l t) (abar t) (α t) (β t)) * δβ t)) +
        (dtpP cp (pbar 0) (βt 0) - p₀) * δβ 0 :=
  rfl

/-- Integration-by-parts identity equating `dualFirstVariation` and `dualFirstVariationIBP`
whenever `δβ(T) = 0`. -/
theorem dualFirstVariation_eq_ibp {T p₀ cp cs ca : ℝ} (hT : 0 ≤ T)
    {l fc pbar sbar abar α β βt pH' δα δβ δβt : ℝ → ℝ}
    (hl : ContinuousOn l (Icc 0 T)) (hfc : ContinuousOn fc (Icc 0 T))
    (hsbar : ContinuousOn sbar (Icc 0 T)) (habar : ContinuousOn abar (Icc 0 T))
    (hα : ContinuousOn α (Icc 0 T)) (hβ : ContinuousOn β (Icc 0 T))
    (hzone : ∀ t ∈ Icc 0 T, InDtPZone cs (α t))
    (hpH_deriv : ∀ t ∈ Icc 0 T, HasDerivAt (fun τ ↦ dtpP cp (pbar τ) (βt τ)) (pH' t) t)
    (hpH' : ContinuousOn pH' (Icc 0 T))
    (hδα : ContinuousOn δα (Icc 0 T))
    (hδβ_deriv : ∀ t ∈ Icc 0 T, HasDerivAt δβ (δβt t) t)
    (hδβt : ContinuousOn δβt (Icc 0 T))
    (hδβT : δβ T = 0) :
    dualFirstVariation T p₀ cp cs ca l fc pbar sbar abar α β βt δα δβ δβt =
      dualFirstVariationIBP T p₀ cp cs ca l fc pbar sbar abar α β βt pH' δα δβ := by
  let pH : ℝ → ℝ := fun τ ↦ dtpP cp (pbar τ) (βt τ)
  let sH : ℝ → ℝ := fun τ ↦ dtpS cs (sbar τ) (α τ)
  let aH : ℝ → ℝ := fun τ ↦ dtpA ca (l τ) (abar τ) (α τ) (β τ)
  have hpH_cont : ContinuousOn pH (Icc 0 T) := fun t ht ↦
    (hpH_deriv t ht).continuousAt.continuousWithinAt
  have hδβ_cont : ContinuousOn δβ (Icc 0 T) := fun t ht ↦
    (hδβ_deriv t ht).continuousAt.continuousWithinAt
  have hsH_cont : ContinuousOn sH (Icc 0 T) :=
    (continuousOn_const.mul hsbar).div (hα.add continuousOn_const)
      fun t ht ↦ (add_pos_of_inDtPZone (hzone t ht)).ne'
  have haH_cont : ContinuousOn aH (Icc 0 T) :=
    habar.add (((hl.mul hα).sub hβ).div_const ca)
  have hibp : ∫ t in (0 : ℝ)..T, pH t * δβt t =
      pH T * δβ T - pH 0 * δβ 0 - ∫ t in (0 : ℝ)..T, pH' t * δβ t :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t ht ↦ hpH_deriv t (uIcc_of_le hT ▸ ht))
      (fun t ht ↦ hδβ_deriv t (uIcc_of_le hT ▸ ht))
      (hpH'.intervalIntegrable_of_Icc hT) (hδβt.intervalIntegrable_of_Icc hT)
  have hint_bulk : IntervalIntegrable
      (fun t ↦ (l t * (fc t + aH t) - (1 / 2) * sH t ^ 2) * δα t - fc t * δβ t - aH t * δβ t)
      volume 0 T :=
    (((((hl.mul (hfc.add haH_cont)).sub
      (continuousOn_const.mul (hsH_cont.pow 2))).mul hδα).sub
      (hfc.mul hδβ_cont)).sub (haH_cont.mul hδβ_cont)).intervalIntegrable_of_Icc hT
  have hint_pδβt : IntervalIntegrable (fun t ↦ pH t * δβt t) volume 0 T :=
    (hpH_cont.mul hδβt).intervalIntegrable_of_Icc hT
  have hint_p'δβ : IntervalIntegrable (fun t ↦ pH' t * δβ t) volume 0 T :=
    (hpH'.mul hδβ_cont).intervalIntegrable_of_Icc hT
  have hsplit1 : (∫ t in (0 : ℝ)..T,
      ((l t * (fc t + aH t) - (1 / 2) * sH t ^ 2) * δα t -
        pH t * δβt t - fc t * δβ t - aH t * δβ t)) =
      (∫ t in (0 : ℝ)..T,
        ((l t * (fc t + aH t) - (1 / 2) * sH t ^ 2) * δα t - fc t * δβ t - aH t * δβ t)) -
      (∫ t in (0 : ℝ)..T, pH t * δβt t) := by
    rw [← intervalIntegral.integral_sub hint_bulk hint_pδβt]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hsplit2 : (∫ t in (0 : ℝ)..T,
      ((l t * (fc t + aH t) - (1 / 2) * sH t ^ 2) * δα t +
        (pH' t - fc t - aH t) * δβ t)) =
      (∫ t in (0 : ℝ)..T,
        ((l t * (fc t + aH t) - (1 / 2) * sH t ^ 2) * δα t - fc t * δβ t - aH t * δβ t)) +
      (∫ t in (0 : ℝ)..T, pH' t * δβ t) := by
    rw [← intervalIntegral.integral_add hint_bulk hint_p'δβ]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  simp only [dualFirstVariation_apply, dualFirstVariationIBP_apply]
  change (∫ t in (0 : ℝ)..T,
      ((l t * (fc t + aH t) - (1 / 2) * sH t ^ 2) * δα t -
        pH t * δβt t - fc t * δβ t - aH t * δβ t)) - p₀ * δβ 0 =
    (∫ t in (0 : ℝ)..T,
      ((l t * (fc t + aH t) - (1 / 2) * sH t ^ 2) * δα t +
        (pH' t - fc t - aH t) * δβ t)) + (pH 0 - p₀) * δβ 0
  rw [hsplit1, hsplit2, hibp, hδβT]
  ring

private lemma eq_zero_on_Icc_of_integral_eq_zero {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hint_zero : ∫ t in (0 : ℝ)..T, f t = 0) :
    ∀ t ∈ Icc 0 T, f t = 0 := by
  intro t₀ ht₀
  by_contra hne
  have hpos : 0 < f t₀ := lt_of_le_of_ne (hf_nonneg t₀ ht₀) (Ne.symm hne)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hf_cont t₀ ht₀ (f t₀ / 2) (by linarith)
  let a : ℝ := max 0 (t₀ - δ / 2)
  let b : ℝ := min T (t₀ + δ / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have hat₀ : a ≤ t₀ := max_le ht₀.1 (by linarith)
  have hbT : b ≤ T := min_le_left _ _
  have hab : a < b := by
    by_cases h1 : t₀ - δ / 2 ≤ 0
    · rw [show a = 0 from max_eq_left h1]
      exact lt_min hT (by linarith [ht₀.1])
    · push Not at h1
      rw [show a = t₀ - δ / 2 from max_eq_right h1.le]
      exact lt_min (by linarith [ht₀.2]) (by linarith)
  have hf_lb : ∀ t ∈ Icc a b, f t₀ / 2 ≤ f t := fun t ht ↦ by
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, le_max_right 0 (t₀ - δ / 2),
        min_le_right T (t₀ + δ / 2)]
    have hclose := hδ t ⟨ha0.trans ht.1, ht.2.trans hbT⟩ hdist
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  have hint_all : ∀ u v, 0 ≤ u → u ≤ v → v ≤ T → IntervalIntegrable f volume u v :=
    fun u v hu huv hv ↦ (hf_cont.mono fun x (hx : x ∈ Icc u v) ↦
      ⟨hu.trans hx.1, hx.2.trans hv⟩).intervalIntegrable_of_Icc huv
  have h0a_nonneg : 0 ≤ ∫ t in (0 : ℝ)..a, f t :=
    intervalIntegral.integral_nonneg ha0 fun t ht ↦
      hf_nonneg t ⟨ht.1, ht.2.trans (hat₀.trans ht₀.2)⟩
  have hbT_nonneg : 0 ≤ ∫ t in b..T, f t :=
    intervalIntegral.integral_nonneg hbT fun t ht ↦
      hf_nonneg t ⟨ha0.trans (hab.le.trans ht.1), ht.2⟩
  have hab_pos : 0 < ∫ t in a..b, f t := by
    have hconst_int : ∫ _ in a..b, (f t₀ / 2) = (b - a) * (f t₀ / 2) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hmono := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      (hint_all a b ha0 hab.le hbT) hf_lb
    have hprod_pos : 0 < (b - a) * (f t₀ / 2) := mul_pos (sub_pos.mpr hab) (by linarith)
    linarith
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_all 0 a le_rfl ha0 (hat₀.trans ht₀.2)) (hint_all a b ha0 hab.le hbT)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hint_all 0 b le_rfl (ha0.trans hab.le) hbT) (hint_all b T (ha0.trans hab.le) hbT le_rfl)
  linarith

/-- Euler–Lagrange recovery for the dual functional: if the integrated-by-parts first variation
vanishes for all continuous variations `(δα, δβ)` on `[0, T]` (`0 < T`) satisfying `δβ(T) = 0`,
then the DtP fields `(dtpP, dtpS, dtpA)` satisfy `SatisfiesGoverningEquations` pointwise on
`[0, T]` together with the initial condition `p_H(0) = p₀`. -/
theorem euler_lagrange_of_stationary_dual {T p₀ cp cs ca : ℝ} (hT : 0 < T)
    {l fc pbar sbar abar α β βt pH' : ℝ → ℝ}
    (hl : ContinuousOn l (Icc 0 T)) (hfc : ContinuousOn fc (Icc 0 T))
    (hsbar : ContinuousOn sbar (Icc 0 T)) (habar : ContinuousOn abar (Icc 0 T))
    (hα : ContinuousOn α (Icc 0 T)) (hβ : ContinuousOn β (Icc 0 T))
    (hpH' : ContinuousOn pH' (Icc 0 T))
    (hzone : ∀ t ∈ Icc 0 T, InDtPZone cs (α t))
    (hstat : ∀ δα δβ : ℝ → ℝ,
      ContinuousOn δα (Icc 0 T) → ContinuousOn δβ (Icc 0 T) → δβ T = 0 →
        dualFirstVariationIBP T p₀ cp cs ca l fc pbar sbar abar α β βt pH' δα δβ = 0) :
    (∀ t ∈ Icc 0 T,
      SatisfiesGoverningEquations (l t) (fc t) (pH' t)
        (dtpS cs (sbar t) (α t)) (dtpA ca (l t) (abar t) (α t) (β t))) ∧
      dtpP cp (pbar 0) (βt 0) = p₀ := by
  let sH : ℝ → ℝ := fun t ↦ dtpS cs (sbar t) (α t)
  let aH : ℝ → ℝ := fun t ↦ dtpA ca (l t) (abar t) (α t) (β t)
  let r₁ : ℝ → ℝ := fun t ↦ l t * (fc t + aH t) - (1 / 2) * sH t ^ 2
  let r₂ : ℝ → ℝ := fun t ↦ pH' t - fc t - aH t
  have hsH_cont : ContinuousOn sH (Icc 0 T) :=
    (continuousOn_const.mul hsbar).div (hα.add continuousOn_const)
      fun t ht ↦ (add_pos_of_inDtPZone (hzone t ht)).ne'
  have haH_cont : ContinuousOn aH (Icc 0 T) :=
    habar.add (((hl.mul hα).sub hβ).div_const ca)
  have hr₁_cont : ContinuousOn r₁ (Icc 0 T) :=
    (hl.mul (hfc.add haH_cont)).sub (continuousOn_const.mul (hsH_cont.pow 2))
  have hr₂_cont : ContinuousOn r₂ (Icc 0 T) := (hpH'.sub hfc).sub haH_cont
  have hr₁_zero : ∀ t ∈ Icc 0 T, r₁ t = 0 := by
    have htest := hstat r₁ (fun _ ↦ 0) hr₁_cont continuousOn_const rfl
    simp only [dualFirstVariationIBP_apply, mul_zero, add_zero] at htest
    have hsq := eq_zero_on_Icc_of_integral_eq_zero hT (hr₁_cont.mul hr₁_cont)
      (fun t _ ↦ mul_self_nonneg (r₁ t)) htest
    exact fun t ht ↦ mul_self_eq_zero.mp (hsq t ht)
  have hr₂_zero : ∀ t ∈ Icc 0 T, r₂ t = 0 := by
    let δβ₂ : ℝ → ℝ := fun t ↦ t * (T - t) * r₂ t
    have hδβ₂_cont : ContinuousOn δβ₂ (Icc 0 T) :=
      (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul hr₂_cont
    have htest := hstat (fun _ ↦ 0) δβ₂ continuousOn_const hδβ₂_cont (by simp [δβ₂])
    simp only [dualFirstVariationIBP_apply, δβ₂, mul_zero, zero_add, sub_zero] at htest
    have hint_eq : ∫ t in (0 : ℝ)..T, r₂ t * (t * (T - t) * r₂ t) = 0 := by linarith
    have hw_zero := eq_zero_on_Icc_of_integral_eq_zero hT
      (f := fun t ↦ r₂ t * (t * (T - t) * r₂ t))
      (hr₂_cont.mul hδβ₂_cont)
      (fun t ht ↦ by
        have h1 : 0 ≤ t * (T - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
        have h2 : 0 ≤ r₂ t * r₂ t := mul_self_nonneg (r₂ t)
        have heq : r₂ t * (t * (T - t) * r₂ t) = (t * (T - t)) * (r₂ t * r₂ t) := by ring
        rw [heq]
        exact mul_nonneg h1 h2)
      hint_eq
    have hopen : ∀ t ∈ Ioo 0 T, r₂ t = 0 := fun t ht ↦ by
      have hz : r₂ t * (t * (T - t) * r₂ t) = 0 := hw_zero t (Ioo_subset_Icc_self ht)
      have hprod : (t * (T - t)) * (r₂ t * r₂ t) = 0 := by linear_combination hz
      rcases mul_eq_zero.mp hprod with hbad | hsq
      · exact absurd hbad (mul_ne_zero ht.1.ne' (sub_pos.mpr ht.2).ne')
      · exact mul_self_eq_zero.mp hsq
    have hcl : closure (Ioo (0 : ℝ) T) = Icc 0 T := closure_Ioo hT.ne
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · have hne : (𝓝[Ioo (0 : ℝ) T] 0).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (hcl ▸ left_mem_Icc.mpr hT.le)
      have hlim : Tendsto r₂ (𝓝[Ioo 0 T] 0) (𝓝 (r₂ 0)) :=
        (hr₂_cont 0 (left_mem_Icc.mpr hT.le)).mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
      have hev : ∀ᶠ ξ in 𝓝[Ioo (0 : ℝ) T] 0, r₂ ξ = 0 := by
        filter_upwards [self_mem_nhdsWithin] with ξ hξ using hopen ξ hξ
      exact (tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hev)).symm
    · rcases eq_or_lt_of_le ht.2 with ht_eq | htT
      · rw [ht_eq]
        have hne : (𝓝[Ioo (0 : ℝ) T] T).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (hcl ▸ right_mem_Icc.mpr hT.le)
        have hlim : Tendsto r₂ (𝓝[Ioo 0 T] T) (𝓝 (r₂ T)) :=
          (hr₂_cont T (right_mem_Icc.mpr hT.le)).mono_left (nhdsWithin_mono T Ioo_subset_Icc_self)
        have hev : ∀ᶠ ξ in 𝓝[Ioo (0 : ℝ) T] T, r₂ ξ = 0 := by
          filter_upwards [self_mem_nhdsWithin] with ξ hξ using hopen ξ hξ
        exact (tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hev)).symm
      · exact hopen t ⟨ht0, htT⟩
  refine ⟨fun t ht ↦ ⟨hr₁_zero t ht, hr₂_zero t ht⟩, ?_⟩
  have htest3 := hstat (fun _ ↦ 0) (fun t ↦ T - t) continuousOn_const
    (continuousOn_const.sub continuousOn_id) (sub_self T)
  simp only [dualFirstVariationIBP_apply, mul_zero, zero_add, sub_zero] at htest3
  have hint3 : (∫ t in (0 : ℝ)..T,
      (pH' t - fc t - dtpA ca (l t) (abar t) (α t) (β t)) * (T - t)) = 0 := by
    have hcongr : EqOn
        (fun t ↦ (pH' t - fc t - dtpA ca (l t) (abar t) (α t) (β t)) * (T - t))
        (fun _ ↦ (0 : ℝ)) (uIcc 0 T) := fun t ht ↦ by
      rw [uIcc_of_le hT.le] at ht
      change r₂ t * (T - t) = 0
      rw [hr₂_zero t ht, zero_mul]
    rw [intervalIntegral.integral_congr hcongr]
    simp
  rw [hint3, zero_add, mul_eq_zero] at htest3
  exact sub_eq_zero.mp (htest3.resolve_right hT.ne')


end

end Papers.arxiv_2608_02215
