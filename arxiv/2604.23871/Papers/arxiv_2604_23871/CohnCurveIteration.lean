module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikolaj M. Glazunov, "On optimization on ravine functions. Minkowski-Cohn moduli surface in Cohn
parameterization", arXiv:2604.23871, https://arxiv.org/abs/2604.23871. Original paper copyright
(c) 2026 Nikolaj M. Glazunov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2604_23871.MinkowskiCohnSurface

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Cohn Constraint Curve and Iterative Level-Curve Computation (`arXiv:2604.23871`, §2)

Formalization of the Cohn constraint $A^p + B^p = 1$, implicit curve $\sigma_\tau$, iterative
fixed-point formulas (Lemmas 2–3), global monotone convergence of the iteration, and the
quadratic/hexagonal benchmark $p = 2$ from Section 2 of Nikolaj M. Glazunov, *"On optimization on
ravine functions. Minkowski-Cohn moduli surface in Cohn parameterization"*, `arXiv:2604.23871`
(lines 297–333).

## Main declarations

- **Constraint coordinates**: `cohnCoordA`, `cohnCoordA_def`, `cohnCoordB`, `cohnCoordB_def`,
  `cohnConstraint`, `cohnConstraint_def`, `cohnConstraint_iff_add_mem_minkowskiCircle`.
- **Implicit Cohn curve $\sigma_\tau$**: `existsUnique_cohnCurve`, `cohnCurve`,
  `cohnCurve_mem_Icc`, `cohnConstraint_cohnCurve`, `cohnCurve_eq_of_mem_Icc`, `cohnCurve_zero`,
  `cohnCurve_tauEndpoint`, `cohnCurve_mem_minkowskiCohnDomain`, `strictAntiOn_cohnCurve`.
- **Iterative formulas and global convergence (Lemmas 2–3)**: `cohnIterStep`, `cohnIterStep_def`,
  `cohnIterStep_eq_self_iff`, `cohnCurve_fixedPoint`, `cohnIterStep_strictMonoOn`,
  `cohnIterSeq`, `cohnIterSeq_succ`, `cohnIterSeq_const_of_cohnCurve`, `tendsto_cohnIterSeq`.
- **Quadratic / hexagonal benchmark ($p = 2$)**: `tauEndpoint_two`, `sigmaEndpoint_two`,
  `minkowskiCohnModuli_two_endpoints`.

## Source correspondence

All references are to Section 2 of
`Revine_Functions_Preprint1_v2.tex` (`arXiv:2604.23871`):
- Constraint `\label{sigma(tau)}` and `\label{A}`–`\label{AB}` (lines 297–317):
  `cohnCoordA`, `cohnCoordB`, `cohnConstraint`, `cohnConstraint_iff_add_mem_minkowskiCircle`,
  `existsUnique_cohnCurve`, `cohnCurve`, `strictAntiOn_cohnCurve`.
- Lemma 2 (lines 319–325): `cohnIterStep`, `cohnIterStep_eq_self_iff`, `cohnCurve_fixedPoint`.
- Lemma 3 (lines 326–332): `cohnIterSeq`, `cohnIterSeq_succ`, `cohnIterSeq_const_of_cohnCurve`,
  `tendsto_cohnIterSeq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2604_23871

/-! ### Constraint Coordinates $A, B$ and Implicit Curve $\sigma_\tau$ (§2) -/

section CohnCurve

/-- Coordinate $A(\tau, \sigma) = (1 + \tau^p)^{-1/p} - (1 + \sigma^p)^{-1/p}$. -/
def cohnCoordA (p τ σ : ℝ) : ℝ :=
  (1 + τ ^ p) ^ (-(1 / p)) - (1 + σ ^ p) ^ (-(1 / p))

/-- Definitional unfolding of `cohnCoordA`. -/
lemma cohnCoordA_def (p τ σ : ℝ) :
    cohnCoordA p τ σ = (1 + τ ^ p) ^ (-(1 / p)) - (1 + σ ^ p) ^ (-(1 / p)) := rfl

/-- Coordinate $B(\tau, \sigma) = \tau(1 + \tau^p)^{-1/p} + \sigma(1 + \sigma^p)^{-1/p}$. -/
def cohnCoordB (p τ σ : ℝ) : ℝ :=
  τ * (1 + τ ^ p) ^ (-(1 / p)) + σ * (1 + σ ^ p) ^ (-(1 / p))

/-- Definitional unfolding of `cohnCoordB`. -/
lemma cohnCoordB_def (p τ σ : ℝ) :
    cohnCoordB p τ σ = τ * (1 + τ ^ p) ^ (-(1 / p)) + σ * (1 + σ ^ p) ^ (-(1 / p)) := rfl

/-- The Cohn curve constraint $A^p + B^p = 1$. -/
def cohnConstraint (p τ σ : ℝ) : Prop :=
  (cohnCoordA p τ σ) ^ p + (cohnCoordB p τ σ) ^ p = 1

/-- Definitional unfolding of `cohnConstraint`. -/
lemma cohnConstraint_def (p τ σ : ℝ) :
    cohnConstraint p τ σ = ((cohnCoordA p τ σ) ^ p + (cohnCoordB p τ σ) ^ p = 1) := rfl

private lemma rpow_neg_inv_rpow_aux {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    (x ^ (-(1 / p))) ^ p = x⁻¹ := by
  rw [← Real.rpow_mul hx.le, show -(1 / p) * p = -1 by field_simp [hp.ne'], Real.rpow_neg_one]

private lemma cohnCoordA_pos {p τ σ : ℝ} (hp : 0 < p) (hτ : 0 ≤ τ) (hτσ : τ < σ) :
    0 < cohnCoordA p τ σ := by
  have h1 : 0 < 1 + τ ^ p := by linarith [Real.rpow_nonneg hτ p]
  have hlt : 1 + τ ^ p < 1 + σ ^ p := by linarith [Real.rpow_lt_rpow hτ hτσ hp]
  have hrlt : (1 + σ ^ p) ^ (-(1 / p)) < (1 + τ ^ p) ^ (-(1 / p)) :=
    Real.rpow_lt_rpow_of_neg h1 hlt (neg_lt_zero.mpr (one_div_pos.mpr hp))
  exact sub_pos.mpr hrlt

private lemma cohnCoordB_pos {p τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 < σ) :
    0 < cohnCoordB p τ σ := by
  have h1 : 0 < 1 + τ ^ p := by linarith [Real.rpow_nonneg hτ p]
  have h2 : 0 < 1 + σ ^ p := by linarith [Real.rpow_nonneg hσ.le p]
  have hterm1 : 0 ≤ τ * (1 + τ ^ p) ^ (-(1 / p)) :=
    mul_nonneg hτ (Real.rpow_nonneg h1.le _)
  have hterm2 : 0 < σ * (1 + σ ^ p) ^ (-(1 / p)) :=
    mul_pos hσ (Real.rpow_pos_of_pos h2 _)
  exact add_pos_of_nonneg_of_pos hterm1 hterm2

/-- Geometric interpretation of `cohnConstraint`: for $p > 0$ and $0 \le \tau < \sigma$, the
equation $A^p + B^p = 1$ holds if and only if the third lattice point
$(x_1, y_1) + (-x_2, y_2)$ lies on the Minkowski circle $\partial D_p$. -/
theorem cohnConstraint_iff_add_mem_minkowskiCircle {p τ σ : ℝ} (hp : 0 < p) (hτ : 0 ≤ τ)
    (hτσ : τ < σ) :
    cohnConstraint p τ σ ↔
      cohnFirstPoint p τ + cohnSecondPoint p σ ∈ minkowskiCircle p := by
  have hA : 0 < cohnCoordA p τ σ := cohnCoordA_pos hp hτ hτσ
  have hB : 0 < cohnCoordB p τ σ := cohnCoordB_pos hτ (hτ.trans_lt hτσ)
  rw [cohnConstraint_def, mem_minkowskiCircle_iff]
  have h0 : (cohnFirstPoint p τ + cohnSecondPoint p σ) 0 = cohnCoordA p τ σ := by
    simp [cohnCoordA_def, sub_eq_add_neg]
  have h1 : (cohnFirstPoint p τ + cohnSecondPoint p σ) 1 = cohnCoordB p τ σ := by
    simp [cohnCoordB_def]
  rw [h0, h1, abs_of_pos hA, abs_of_pos hB]

private lemma continuousOn_one_add_rpow_neg_inv {p a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a) :
    ContinuousOn (fun x : ℝ ↦ (1 + x ^ p) ^ (-(1 / p))) (Set.Icc a b) := by
  have hinner : ContinuousOn (fun x : ℝ ↦ 1 + x ^ p) (Set.Icc a b) :=
    continuousOn_const.add (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp.le)
  exact hinner.rpow_const fun x hx ↦ Or.inl (by
    have hx0 : 0 ≤ x := ha.trans hx.1
    linarith [Real.rpow_nonneg hx0 p])

private lemma cohnConstraint_zero_sigmaEndpoint {p : ℝ} (hp : 1 < p) :
    cohnConstraint p 0 (sigmaEndpoint p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h2p : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp
  have hbase : (0 : ℝ) ≤ (2 : ℝ) ^ p - 1 := by linarith
  rw [cohnConstraint_def, cohnCoordA_def, cohnCoordB_def, Real.zero_rpow hp0.ne', add_zero,
    Real.one_rpow, zero_mul, zero_add, rpow_neg_inv_one_add_sigmaEndpoint hp, sigmaEndpoint_def]
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, Real.mul_rpow (Real.rpow_nonneg hbase _) (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← Real.rpow_mul hbase, one_div_mul_cancel hp0.ne', Real.rpow_one, ← one_add_mul,
    add_sub_cancel, one_div, Real.inv_rpow zero_le_two,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos zero_lt_two p).ne']

private lemma cohnConstraint_tauEndpoint_one {p : ℝ} (hp : 1 < p) :
    cohnConstraint p (tauEndpoint p) 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hτ0 : 0 < tauEndpoint p := tauEndpoint_pos hp
  have hbase : 0 < 1 + (tauEndpoint p) ^ p := by linarith [Real.rpow_nonneg hτ0.le p]
  rw [cohnConstraint_def, cohnCoordA_def, cohnCoordB_def, Real.one_rpow,
    show (1 : ℝ) + 1 = 2 by norm_num, one_mul, two_rpow_neg_inv_eq_tauEndpoint hp]
  have hA : (1 + (tauEndpoint p) ^ p) ^ (-(1 / p)) -
      (1 - tauEndpoint p) * (1 + (tauEndpoint p) ^ p) ^ (-(1 / p)) =
      tauEndpoint p * (1 + (tauEndpoint p) ^ p) ^ (-(1 / p)) := by ring
  have hB : tauEndpoint p * (1 + (tauEndpoint p) ^ p) ^ (-(1 / p)) +
      (1 - tauEndpoint p) * (1 + (tauEndpoint p) ^ p) ^ (-(1 / p)) =
      (1 + (tauEndpoint p) ^ p) ^ (-(1 / p)) := by ring
  rw [hA, hB, Real.mul_rpow hτ0.le (Real.rpow_nonneg hbase.le _),
    rpow_neg_inv_rpow_aux hbase hp0, ← add_one_mul, add_comm ((tauEndpoint p) ^ p) 1,
    mul_inv_cancel₀ hbase.ne']

private lemma hasDerivAt_one_add_rpow_neg_inv {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ (1 + x ^ p) ^ (-(1 / p)))
      (-(t ^ (p - 1)) * (1 + t ^ p) ^ (-(1 / p) - 1)) t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hbase : 0 < 1 + t ^ p := by linarith [Real.rpow_pos_of_pos ht p]
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 + x ^ p) (p * t ^ (p - 1)) t :=
    ((Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).const_add 1).congr_deriv (by ring)
  have houter := (Real.hasDerivAt_rpow_const (p := -(1 / p)) (Or.inl hbase.ne')).comp t hinner
  refine houter.congr_deriv ?_
  calc -(1 / p) * (1 + t ^ p) ^ (-(1 / p) - 1) * (p * t ^ (p - 1))
      = -((p * (1 / p)) * t ^ (p - 1) * (1 + t ^ p) ^ (-(1 / p) - 1)) := by ring
    _ = -(t ^ (p - 1)) * (1 + t ^ p) ^ (-(1 / p) - 1) := by
        rw [mul_one_div_cancel hp0.ne', one_mul, neg_mul]

private lemma hasDerivAt_mul_one_add_rpow_neg_inv {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ x * (1 + x ^ p) ^ (-(1 / p)))
      ((1 + t ^ p) ^ (-(1 / p) - 1)) t := by
  have hbase : 0 < 1 + t ^ p := by linarith [Real.rpow_pos_of_pos ht p]
  have hprod := (hasDerivAt_id t).mul (hasDerivAt_one_add_rpow_neg_inv hp ht)
  refine hprod.congr_deriv ?_
  have hpow : t * t ^ (p - 1) = t ^ p := by
    calc t * t ^ (p - 1) = t ^ (1 : ℝ) * t ^ (p - 1) := by rw [Real.rpow_one]
      _ = t ^ (1 + (p - 1)) := (Real.rpow_add ht 1 (p - 1)).symm
      _ = t ^ p := by congr 1; ring
  have hsplit : (1 + t ^ p) ^ (-(1 / p)) = (1 + t ^ p) * (1 + t ^ p) ^ (-(1 / p) - 1) := by
    conv_lhs => rw [show -(1 / p) = 1 + (-(1 / p) - 1) by ring, Real.rpow_add hbase,
      Real.rpow_one]
  calc 1 * (1 + t ^ p) ^ (-(1 / p)) + t * (-(t ^ (p - 1)) * (1 + t ^ p) ^ (-(1 / p) - 1))
      = (1 + t ^ p) * (1 + t ^ p) ^ (-(1 / p) - 1) -
          (t * t ^ (p - 1)) * (1 + t ^ p) ^ (-(1 / p) - 1) := by rw [← hsplit]; ring
    _ = ((1 + t ^ p) - t ^ p) * (1 + t ^ p) ^ (-(1 / p) - 1) := by rw [hpow]; ring
    _ = (1 + t ^ p) ^ (-(1 / p) - 1) := by ring

private lemma strictMonoOn_cohn_left {p σ : ℝ} (hp : 1 < p) (hσ : 1 ≤ σ) :
    StrictMonoOn (fun τ : ℝ ↦ (cohnCoordA p τ σ) ^ p + (cohnCoordB p τ σ) ^ p)
      (Set.Icc 0 (tauEndpoint p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hτ1 : tauEndpoint p < 1 := tauEndpoint_lt_one hp
  have hcont : ContinuousOn
      (fun τ : ℝ ↦ (cohnCoordA p τ σ) ^ p + (cohnCoordB p τ σ) ^ p)
      (Set.Icc 0 (tauEndpoint p)) := by
    have hA_cont : ContinuousOn (fun τ : ℝ ↦ cohnCoordA p τ σ) (Set.Icc 0 (tauEndpoint p)) :=
      (continuousOn_one_add_rpow_neg_inv hp0 le_rfl).sub continuousOn_const
    have hB_cont : ContinuousOn (fun τ : ℝ ↦ cohnCoordB p τ σ) (Set.Icc 0 (tauEndpoint p)) :=
      (continuousOn_id.mul (continuousOn_one_add_rpow_neg_inv hp0 le_rfl)).add continuousOn_const
    exact (hA_cont.rpow_const fun _ _ ↦ Or.inr hp0.le).add
      (hB_cont.rpow_const fun _ _ ↦ Or.inr hp0.le)
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (tauEndpoint p)) hcont fun τ hτ ↦ ?_
  rw [interior_Icc] at hτ
  have hA_pos : 0 < cohnCoordA p τ σ := cohnCoordA_pos hp0 hτ.1.le (by linarith [hτ.2, hτ1, hσ])
  have hB_pos : 0 < cohnCoordB p τ σ := cohnCoordB_pos hτ.1.le (by linarith)
  have hbase : 0 < 1 + τ ^ p := by linarith [Real.rpow_pos_of_pos hτ.1 p]
  have hA_in : HasDerivAt (fun x : ℝ ↦ cohnCoordA p x σ)
      (-(τ ^ (p - 1)) * (1 + τ ^ p) ^ (-(1 / p) - 1)) τ :=
    (hasDerivAt_one_add_rpow_neg_inv hp hτ.1).sub_const _
  have hB_in : HasDerivAt (fun x : ℝ ↦ cohnCoordB p x σ) ((1 + τ ^ p) ^ (-(1 / p) - 1)) τ :=
    (hasDerivAt_mul_one_add_rpow_neg_inv hp hτ.1).add_const _
  have hA_d : HasDerivAt (fun x : ℝ ↦ (cohnCoordA p x σ) ^ p)
      (p * (cohnCoordA p τ σ) ^ (p - 1) *
        (-(τ ^ (p - 1)) * (1 + τ ^ p) ^ (-(1 / p) - 1))) τ := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (x := cohnCoordA p τ σ) (p := p)
        (Or.inl hA_pos.ne')).comp τ hA_in
  have hB_d : HasDerivAt (fun x : ℝ ↦ (cohnCoordB p x σ) ^ p)
      (p * (cohnCoordB p τ σ) ^ (p - 1) * (1 + τ ^ p) ^ (-(1 / p) - 1)) τ := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (x := cohnCoordB p τ σ) (p := p)
        (Or.inl hB_pos.ne')).comp τ hB_in
  have hsum : HasDerivAt (fun x : ℝ ↦ (cohnCoordA p x σ) ^ p + (cohnCoordB p x σ) ^ p)
      (p * (cohnCoordA p τ σ) ^ (p - 1) *
          (-(τ ^ (p - 1)) * (1 + τ ^ p) ^ (-(1 / p) - 1)) +
        p * (cohnCoordB p τ σ) ^ (p - 1) * (1 + τ ^ p) ^ (-(1 / p) - 1)) τ := hA_d.add hB_d
  rw [hsum.deriv]
  have hfac : 0 < p * (1 + τ ^ p) ^ (-(1 / p) - 1) :=
    mul_pos hp0 (Real.rpow_pos_of_pos hbase _)
  have hcmp : τ * cohnCoordA p τ σ < cohnCoordB p τ σ := by
    have hc : 0 < (1 + σ ^ p) ^ (-(1 / p)) :=
      Real.rpow_pos_of_pos (by linarith [Real.rpow_pos_of_pos (by linarith : 0 < σ) p]) _
    have hdiff : cohnCoordB p τ σ - τ * cohnCoordA p τ σ =
        (σ + τ) * (1 + σ ^ p) ^ (-(1 / p)) := by
      dsimp only [cohnCoordA, cohnCoordB]; ring
    have hpos : 0 < (σ + τ) * (1 + σ ^ p) ^ (-(1 / p)) := mul_pos (by linarith [hτ.1, hσ]) hc
    linarith
  have hpow_cmp : (τ * cohnCoordA p τ σ) ^ (p - 1) < (cohnCoordB p τ σ) ^ (p - 1) :=
    Real.rpow_lt_rpow (mul_nonneg hτ.1.le hA_pos.le) hcmp (sub_pos.mpr hp)
  rw [Real.mul_rpow hτ.1.le hA_pos.le] at hpow_cmp
  have hbr : 0 < (cohnCoordB p τ σ) ^ (p - 1) - τ ^ (p - 1) * (cohnCoordA p τ σ) ^ (p - 1) :=
    sub_pos.mpr hpow_cmp
  calc 0 < p * (1 + τ ^ p) ^ (-(1 / p) - 1) *
          ((cohnCoordB p τ σ) ^ (p - 1) - τ ^ (p - 1) * (cohnCoordA p τ σ) ^ (p - 1)) :=
        mul_pos hfac hbr
    _ = p * (cohnCoordA p τ σ) ^ (p - 1) *
          (-(τ ^ (p - 1)) * (1 + τ ^ p) ^ (-(1 / p) - 1)) +
        p * (cohnCoordB p τ σ) ^ (p - 1) * (1 + τ ^ p) ^ (-(1 / p) - 1) := by ring

private lemma strictMonoOn_cohn_right {p τ : ℝ} (hp : 1 < p) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ tauEndpoint p) :
    StrictMonoOn (fun σ : ℝ ↦ (cohnCoordA p τ σ) ^ p + (cohnCoordB p τ σ) ^ p)
      (Set.Icc 1 (sigmaEndpoint p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hτ_lt1 : τ < 1 := hτ1.trans_lt (tauEndpoint_lt_one hp)
  have hcont : ContinuousOn
      (fun σ : ℝ ↦ (cohnCoordA p τ σ) ^ p + (cohnCoordB p τ σ) ^ p)
      (Set.Icc 1 (sigmaEndpoint p)) := by
    have hA_cont : ContinuousOn (fun σ : ℝ ↦ cohnCoordA p τ σ)
        (Set.Icc 1 (sigmaEndpoint p)) :=
      continuousOn_const.sub (continuousOn_one_add_rpow_neg_inv hp0 zero_le_one)
    have hB_cont : ContinuousOn (fun σ : ℝ ↦ cohnCoordB p τ σ)
        (Set.Icc 1 (sigmaEndpoint p)) :=
      continuousOn_const.add
        (continuousOn_id.mul (continuousOn_one_add_rpow_neg_inv hp0 zero_le_one))
    exact (hA_cont.rpow_const fun _ _ ↦ Or.inr hp0.le).add
      (hB_cont.rpow_const fun _ _ ↦ Or.inr hp0.le)
  refine strictMonoOn_of_deriv_pos (convex_Icc 1 (sigmaEndpoint p)) hcont fun σ hσ ↦ ?_
  rw [interior_Icc] at hσ
  have hσ_pos : 0 < σ := by linarith [hσ.1]
  have hA_pos : 0 < cohnCoordA p τ σ := cohnCoordA_pos hp0 hτ0 (by linarith [hτ_lt1, hσ.1])
  have hB_pos : 0 < cohnCoordB p τ σ := cohnCoordB_pos hτ0 hσ_pos
  have hbase : 0 < 1 + σ ^ p := by linarith [Real.rpow_pos_of_pos hσ_pos p]
  have hA_d : HasDerivAt (fun x : ℝ ↦ (cohnCoordA p τ x) ^ p)
      (p * (cohnCoordA p τ σ) ^ (p - 1) *
        (σ ^ (p - 1) * (1 + σ ^ p) ^ (-(1 / p) - 1))) σ := by
    have hd := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hA_pos.ne')).comp σ
      ((hasDerivAt_one_add_rpow_neg_inv hp hσ_pos).const_sub _)
    refine hd.congr_deriv ?_; ring
  have hB_d : HasDerivAt (fun x : ℝ ↦ (cohnCoordB p τ x) ^ p)
      (p * (cohnCoordB p τ σ) ^ (p - 1) * (1 + σ ^ p) ^ (-(1 / p) - 1)) σ :=
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl hB_pos.ne')).comp σ
      ((hasDerivAt_mul_one_add_rpow_neg_inv hp hσ_pos).const_add _)
  have hsum : HasDerivAt (fun x : ℝ ↦ (cohnCoordA p τ x) ^ p + (cohnCoordB p τ x) ^ p)
      (p * (cohnCoordA p τ σ) ^ (p - 1) *
          (σ ^ (p - 1) * (1 + σ ^ p) ^ (-(1 / p) - 1)) +
        p * (cohnCoordB p τ σ) ^ (p - 1) * (1 + σ ^ p) ^ (-(1 / p) - 1)) σ := hA_d.add hB_d
  rw [hsum.deriv]
  have ht1 : 0 < p * (cohnCoordA p τ σ) ^ (p - 1) *
      (σ ^ (p - 1) * (1 + σ ^ p) ^ (-(1 / p) - 1)) :=
    mul_pos (mul_pos hp0 (Real.rpow_pos_of_pos hA_pos _))
      (mul_pos (Real.rpow_pos_of_pos hσ_pos _) (Real.rpow_pos_of_pos hbase _))
  have ht2 : 0 < p * (cohnCoordB p τ σ) ^ (p - 1) * (1 + σ ^ p) ^ (-(1 / p) - 1) :=
    mul_pos (mul_pos hp0 (Real.rpow_pos_of_pos hB_pos _)) (Real.rpow_pos_of_pos hbase _)
  exact add_pos ht1 ht2

/-- For every $p > 1$ and $\tau \in [0, \tau_p]$, there exists a unique
$\sigma_\tau \in [1, \sigma_p]$ satisfying `cohnConstraint p τ σ_τ`. -/
theorem existsUnique_cohnCurve {p τ : ℝ} (hp : 1 < p) (hτ : τ ∈ Set.Icc 0 (tauEndpoint p)) :
    ∃! σ : ℝ, σ ∈ Set.Icc 1 (sigmaEndpoint p) ∧ cohnConstraint p τ σ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hσ_le : 1 ≤ sigmaEndpoint p := (one_lt_sigmaEndpoint hp).le
  let f : ℝ → ℝ := fun σ ↦ (cohnCoordA p τ σ) ^ p + (cohnCoordB p τ σ) ^ p
  have hf_cont : ContinuousOn f (Set.Icc 1 (sigmaEndpoint p)) := by
    have hA_cont : ContinuousOn (fun σ : ℝ ↦ cohnCoordA p τ σ)
        (Set.Icc 1 (sigmaEndpoint p)) :=
      continuousOn_const.sub (continuousOn_one_add_rpow_neg_inv hp0 zero_le_one)
    have hB_cont : ContinuousOn (fun σ : ℝ ↦ cohnCoordB p τ σ)
        (Set.Icc 1 (sigmaEndpoint p)) :=
      continuousOn_const.add
        (continuousOn_id.mul (continuousOn_one_add_rpow_neg_inv hp0 zero_le_one))
    exact (hA_cont.rpow_const fun _ _ ↦ Or.inr hp0.le).add
      (hB_cont.rpow_const fun _ _ ↦ Or.inr hp0.le)
  have hf1 : f 1 ≤ 1 := by
    calc f 1 ≤ (cohnCoordA p (tauEndpoint p) 1) ^ p + (cohnCoordB p (tauEndpoint p) 1) ^ p :=
          (strictMonoOn_cohn_left hp le_rfl).monotoneOn hτ
            ⟨(tauEndpoint_pos hp).le, le_rfl⟩ hτ.2
      _ = 1 := cohnConstraint_tauEndpoint_one hp
  have hf2 : 1 ≤ f (sigmaEndpoint p) := by
    calc 1 = (cohnCoordA p 0 (sigmaEndpoint p)) ^ p + (cohnCoordB p 0 (sigmaEndpoint p)) ^ p :=
          (cohnConstraint_zero_sigmaEndpoint hp).symm
      _ ≤ f (sigmaEndpoint p) :=
          (strictMonoOn_cohn_left hp hσ_le).monotoneOn ⟨le_rfl, (tauEndpoint_pos hp).le⟩ hτ hτ.1
  obtain ⟨σ, hσ_mem, hfσ⟩ := intermediate_value_Icc hσ_le hf_cont ⟨hf1, hf2⟩
  refine ⟨σ, ⟨hσ_mem, hfσ⟩, ?_⟩
  rintro σ' ⟨hσ'_mem, hfσ'⟩
  exact (strictMonoOn_cohn_right hp hτ.1 hτ.2).injOn hσ'_mem hσ_mem (hfσ'.trans hfσ.symm)

/-- The Cohn curve $\sigma(\tau) = \sigma_\tau \in [1, \sigma_p]$ defined implicitly by
`cohnConstraint p τ σ_τ` for $p > 1$ and $\tau \in [0, \tau_p]$ (and $1$ otherwise). -/
def cohnCurve (p τ : ℝ) : ℝ :=
  if h : 1 < p ∧ τ ∈ Set.Icc 0 (tauEndpoint p) then
    Classical.choose (existsUnique_cohnCurve h.1 h.2)
  else 1

/-- For $p > 1$ and $\tau \in [0, \tau_p]$, `cohnCurve p τ` lies in $[1, \sigma_p]$. -/
lemma cohnCurve_mem_Icc {p τ : ℝ} (hp : 1 < p) (hτ : τ ∈ Set.Icc 0 (tauEndpoint p)) :
    cohnCurve p τ ∈ Set.Icc 1 (sigmaEndpoint p) := by
  have h : 1 < p ∧ τ ∈ Set.Icc 0 (tauEndpoint p) := ⟨hp, hτ⟩
  simp only [cohnCurve, h]
  exact (Classical.choose_spec (existsUnique_cohnCurve hp hτ)).1.1

/-- For $p > 1$ and $\tau \in [0, \tau_p]$, `cohnCurve p τ` solves `cohnConstraint p τ`. -/
lemma cohnConstraint_cohnCurve {p τ : ℝ} (hp : 1 < p) (hτ : τ ∈ Set.Icc 0 (tauEndpoint p)) :
    cohnConstraint p τ (cohnCurve p τ) := by
  have h : 1 < p ∧ τ ∈ Set.Icc 0 (tauEndpoint p) := ⟨hp, hτ⟩
  simp only [cohnCurve, h]
  exact (Classical.choose_spec (existsUnique_cohnCurve hp hτ)).1.2

/-- Uniqueness of `cohnCurve p τ` on $[1, \sigma_p]$. -/
lemma cohnCurve_eq_of_mem_Icc {p τ σ : ℝ} (hp : 1 < p) (hτ : τ ∈ Set.Icc 0 (tauEndpoint p))
    (hσ : σ ∈ Set.Icc 1 (sigmaEndpoint p)) (hc : cohnConstraint p τ σ) :
    σ = cohnCurve p τ := by
  have h : 1 < p ∧ τ ∈ Set.Icc 0 (tauEndpoint p) := ⟨hp, hτ⟩
  simp only [cohnCurve, h]
  exact (Classical.choose_spec (existsUnique_cohnCurve hp hτ)).2 σ ⟨hσ, hc⟩

/-- Endpoint value $\sigma(0) = \sigma_p$ for $p > 1$. -/
theorem cohnCurve_zero {p : ℝ} (hp : 1 < p) : cohnCurve p 0 = sigmaEndpoint p :=
  (cohnCurve_eq_of_mem_Icc hp ⟨le_rfl, (tauEndpoint_pos hp).le⟩
    ⟨(one_lt_sigmaEndpoint hp).le, le_rfl⟩ (cohnConstraint_zero_sigmaEndpoint hp)).symm

/-- Endpoint value $\sigma(\tau_p) = 1$ for $p > 1$. -/
theorem cohnCurve_tauEndpoint {p : ℝ} (hp : 1 < p) : cohnCurve p (tauEndpoint p) = 1 :=
  (cohnCurve_eq_of_mem_Icc hp ⟨(tauEndpoint_pos hp).le, le_rfl⟩
    ⟨le_rfl, (one_lt_sigmaEndpoint hp).le⟩ (cohnConstraint_tauEndpoint_one hp)).symm

/-- Every point $(\tau, \sigma_\tau)$ along the Cohn curve lies in the Minkowski-Cohn domain
$\mathcal{M}_p = R_p$ for $\tau \in [0, \tau_p]$. -/
theorem cohnCurve_mem_minkowskiCohnDomain {p τ : ℝ} (hp : 1 < p)
    (hτ : τ ∈ Set.Icc 0 (tauEndpoint p)) :
    WithLp.toLp 2 ![τ, cohnCurve p τ] ∈ minkowskiCohnDomain p := by
  rw [mem_minkowskiCohnDomain_iff]
  have hσ := cohnCurve_mem_Icc hp hτ
  exact ⟨hτ.1, hτ.2, hσ.1, hσ.2⟩

/-- The Cohn curve $\tau \mapsto \sigma_\tau$ is strictly antitone (strictly decreasing) on
$[0, \tau_p]$ for every $p > 1$. -/
theorem strictAntiOn_cohnCurve {p : ℝ} (hp : 1 < p) :
    StrictAntiOn (cohnCurve p) (Set.Icc 0 (tauEndpoint p)) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  by_contra! hle
  have hlt_l := strictMonoOn_cohn_left hp (cohnCurve_mem_Icc hp hτ₂).1 hτ₁ hτ₂ hlt
  have hle_r := (strictMonoOn_cohn_right hp hτ₁.1 hτ₁.2).monotoneOn
    (cohnCurve_mem_Icc hp hτ₁) (cohnCurve_mem_Icc hp hτ₂) hle
  have hc1 : (cohnCoordA p τ₁ (cohnCurve p τ₁)) ^ p +
      (cohnCoordB p τ₁ (cohnCurve p τ₁)) ^ p = 1 := cohnConstraint_cohnCurve hp hτ₁
  have hc2 : (cohnCoordA p τ₂ (cohnCurve p τ₂)) ^ p +
      (cohnCoordB p τ₂ (cohnCurve p τ₂)) ^ p = 1 := cohnConstraint_cohnCurve hp hτ₂
  linarith

end CohnCurve

/-! ### Iterative Fixed-Point Formulas and Global Convergence (Lemmas 2–3, §2) -/

section CohnIteration

/-- The fixed-point iteration step for $\sigma_\tau$:
$$T_{p, \tau}(\sigma) = (1 + \sigma^p)^{1/p}
  \bigl((1 - A^p)^{1/p} - \tau(1 + \tau^p)^{-1/p}\bigr).$$ -/
def cohnIterStep (p τ σ : ℝ) : ℝ :=
  (1 + σ ^ p) ^ (1 / p) *
    ((1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p) - τ * (1 + τ ^ p) ^ (-(1 / p)))

/-- Definitional unfolding of `cohnIterStep`. -/
lemma cohnIterStep_def (p τ σ : ℝ) :
    cohnIterStep p τ σ =
      (1 + σ ^ p) ^ (1 / p) *
        ((1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p) - τ * (1 + τ ^ p) ^ (-(1 / p))) := rfl

/-- Fixed-point equivalence for `cohnIterStep`: for $p > 0$, $0 \le \tau \le \sigma$, and
$\sigma > 0$, $\sigma$ is a fixed point of $T_{p, \tau}$ if and only if
`cohnConstraint p τ σ` holds. -/
theorem cohnIterStep_eq_self_iff {p τ σ : ℝ} (hp : 0 < p) (hτ : 0 ≤ τ) (hσ : 0 < σ)
    (hτσ : τ ≤ σ) :
    cohnIterStep p τ σ = σ ↔ cohnConstraint p τ σ := by
  have hbase_τ : 0 < 1 + τ ^ p := by linarith [Real.rpow_nonneg hτ p]
  have hbase_σ : 0 < 1 + σ ^ p := by linarith [Real.rpow_pos_of_pos hσ p]
  have hB_pos : 0 < cohnCoordB p τ σ := cohnCoordB_pos hτ hσ
  have hA0 : 0 ≤ cohnCoordA p τ σ := by
    have hle : 1 + τ ^ p ≤ 1 + σ ^ p := by linarith [Real.rpow_le_rpow hτ hτσ hp.le]
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hbase_τ hle
      (neg_nonpos.mpr (one_div_nonneg.mpr hp.le)))
  have hA1 : cohnCoordA p τ σ ≤ 1 := by
    have h1 : (1 + τ ^ p) ^ (-(1 / p)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.rpow_nonneg hτ p])
        (neg_nonpos.mpr (one_div_nonneg.mpr hp.le))
    have h2 : 0 ≤ (1 + σ ^ p) ^ (-(1 / p)) := Real.rpow_nonneg hbase_σ.le _
    dsimp only [cohnCoordA]; linarith
  have hinv_prod : (1 + σ ^ p) ^ (1 / p) * (1 + σ ^ p) ^ (-(1 / p)) = 1 := by
    rw [← Real.rpow_add hbase_σ, add_neg_cancel, Real.rpow_zero]
  constructor
  · intro hfix
    rw [cohnIterStep_def] at hfix
    have hmul : (1 + σ ^ p) ^ (-(1 / p)) *
        ((1 + σ ^ p) ^ (1 / p) *
          ((1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p) - τ * (1 + τ ^ p) ^ (-(1 / p)))) =
        (1 + σ ^ p) ^ (-(1 / p)) * σ := congrArg _ hfix
    rw [← mul_assoc, mul_comm ((1 + σ ^ p) ^ (-(1 / p))) _, hinv_prod, one_mul,
      sub_eq_iff_eq_add, add_comm, mul_comm ((1 + σ ^ p) ^ (-(1 / p))) σ] at hmul
    have hmul' : (1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p) = cohnCoordB p τ σ := hmul
    have hnonneg : 0 ≤ 1 - (cohnCoordA p τ σ) ^ p :=
      sub_nonneg.mpr (Real.rpow_le_one hA0 hA1 hp.le)
    have hpow := congrArg (fun x : ℝ ↦ x ^ p) hmul'
    rw [← Real.rpow_mul hnonneg, one_div_mul_cancel hp.ne', Real.rpow_one] at hpow
    rw [cohnConstraint_def]
    linarith
  · intro hc
    rw [cohnConstraint_def] at hc
    have h1m : 1 - (cohnCoordA p τ σ) ^ p = (cohnCoordB p τ σ) ^ p := by linarith
    rw [cohnIterStep_def, h1m, ← Real.rpow_mul hB_pos.le, mul_one_div_cancel hp.ne',
      Real.rpow_one]
    have hsub : cohnCoordB p τ σ - τ * (1 + τ ^ p) ^ (-(1 / p)) =
        σ * (1 + σ ^ p) ^ (-(1 / p)) := by
      dsimp only [cohnCoordB]; ring
    rw [hsub]
    calc (1 + σ ^ p) ^ (1 / p) * (σ * (1 + σ ^ p) ^ (-(1 / p)))
        = ((1 + σ ^ p) ^ (1 / p) * (1 + σ ^ p) ^ (-(1 / p))) * σ := by ring
      _ = σ := by rw [hinv_prod, one_mul]

/-- For every $p > 1$ and $\tau \in [0, \tau_p]$, the Cohn curve value
$\sigma_\tau = \mathrm{cohnCurve}\; p\; \tau$ satisfies the fixed-point equation
$$\sigma_\tau = (1 + \sigma_\tau^p)^{1/p}\bigl((1 - A^p)^{1/p} - \tau(1 + \tau^p)^{-1/p}\bigr).$$ -/
theorem cohnCurve_fixedPoint {p τ : ℝ} (hp : 1 < p) (hτ : τ ∈ Set.Icc 0 (tauEndpoint p)) :
    cohnCurve p τ =
      (1 + (cohnCurve p τ) ^ p) ^ (1 / p) *
        ((1 - (cohnCoordA p τ (cohnCurve p τ)) ^ p) ^ (1 / p) -
          τ * (1 + τ ^ p) ^ (-(1 / p))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hσ_mem := cohnCurve_mem_Icc hp hτ
  have hσ_pos : 0 < cohnCurve p τ := by linarith [hσ_mem.1]
  have hτσ : τ ≤ cohnCurve p τ :=
    (hτ.2.trans (tauEndpoint_lt_one hp).le).trans hσ_mem.1
  exact ((cohnIterStep_eq_self_iff hp0 hτ.1 hσ_pos hτσ).mpr
    (cohnConstraint_cohnCurve hp hτ)).symm

private lemma cohnCoordA_le_half {p τ σ : ℝ} (hp : 1 < p)
    (hτ : τ ∈ Set.Icc 0 (tauEndpoint p)) (hσ : σ ∈ Set.Icc 1 (sigmaEndpoint p)) :
    cohnCoordA p τ σ ≤ 1 / 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hu : (1 + τ ^ p) ^ (-(1 / p)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.rpow_nonneg hτ.1 p])
      (neg_nonpos.mpr (one_div_nonneg.mpr hp0.le))
  have hv_base : 1 + σ ^ p ≤ 1 + (sigmaEndpoint p) ^ p := by
    linarith [Real.rpow_le_rpow (by linarith [hσ.1]) hσ.2 hp0.le]
  have hv_pos : 0 < 1 + σ ^ p := by linarith [Real.rpow_nonneg (by linarith [hσ.1] : 0 ≤ σ) p]
  have hv : 1 / 2 ≤ (1 + σ ^ p) ^ (-(1 / p)) := by
    rw [← rpow_neg_inv_one_add_sigmaEndpoint hp]
    exact Real.rpow_le_rpow_of_nonpos hv_pos hv_base
      (neg_nonpos.mpr (one_div_nonneg.mpr hp0.le))
  dsimp only [cohnCoordA]; linarith

private lemma one_sub_cohnCoordA_rpow_gt_rpow {p τ σ : ℝ} (hp : 1 < p)
    (hτ : τ ∈ Set.Icc 0 (tauEndpoint p)) (hσ : σ ∈ Set.Icc 1 (sigmaEndpoint p)) :
    (cohnCoordA p τ σ) ^ p < 1 - (cohnCoordA p τ σ) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hA_pos : 0 < cohnCoordA p τ σ :=
    cohnCoordA_pos hp0 hτ.1 (hτ.2.trans_lt ((tauEndpoint_lt_one hp).trans_le hσ.1))
  have hA_half : cohnCoordA p τ σ ≤ 1 / 2 := cohnCoordA_le_half hp hτ hσ
  have hAp : (cohnCoordA p τ σ) ^ p ≤ (1 / 2 : ℝ) ^ p :=
    Real.rpow_le_rpow hA_pos.le hA_half hp0.le
  have h2p : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp
  have hhalf_p : (1 / 2 : ℝ) ^ p < 1 / 2 := by
    rw [one_div, Real.inv_rpow zero_le_two]
    exact inv_strictAnti₀ zero_lt_two h2p
  linarith

private lemma hasDerivAt_bStar {p τ σ : ℝ} (hp : 1 < p)
    (hτ : τ ∈ Set.Icc 0 (tauEndpoint p)) (hσ : σ ∈ Set.Ioo 1 (sigmaEndpoint p)) :
    let v' := -(σ ^ (p - 1)) * (1 + σ ^ p) ^ (-(1 / p) - 1)
    let bStar := (1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p)
    HasDerivAt (fun x : ℝ ↦ (1 - (cohnCoordA p τ x) ^ p) ^ (1 / p))
      ((cohnCoordA p τ σ / bStar) ^ (p - 1) * v') σ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hσ_mem : σ ∈ Set.Icc 1 (sigmaEndpoint p) := Set.Ioo_subset_Icc_self hσ
  have hσ_pos : 0 < σ := by linarith [hσ.1]
  have hA_pos : 0 < cohnCoordA p τ σ :=
    cohnCoordA_pos hp0 hτ.1 (hτ.2.trans_lt ((tauEndpoint_lt_one hp).trans_le hσ_mem.1))
  have hlt_Ap : (cohnCoordA p τ σ) ^ p < 1 - (cohnCoordA p τ σ) ^ p :=
    one_sub_cohnCoordA_rpow_gt_rpow hp hτ hσ_mem
  have h1m_pos : 0 < 1 - (cohnCoordA p τ σ) ^ p :=
    lt_trans (Real.rpow_pos_of_pos hA_pos p) hlt_Ap
  have hA_d : HasDerivAt (fun x : ℝ ↦ cohnCoordA p τ x)
      (-(-(σ ^ (p - 1)) * (1 + σ ^ p) ^ (-(1 / p) - 1))) σ :=
    (hasDerivAt_one_add_rpow_neg_inv hp hσ_pos).const_sub _
  have hAp_d := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hA_pos.ne')).comp σ hA_d
  have h1m_d := hAp_d.const_sub 1
  have houter := (Real.hasDerivAt_rpow_const (p := 1 / p) (Or.inl h1m_pos.ne')).comp σ h1m_d
  refine houter.congr_deriv ?_
  have hb_pos : 0 < (1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p) := Real.rpow_pos_of_pos h1m_pos _
  have hb_pow : ((1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p)) ^ (p - 1) =
      ((1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p - 1))⁻¹ := by
    rw [← Real.rpow_mul h1m_pos.le, ← Real.rpow_neg h1m_pos.le]
    congr 1; field_simp [hp0.ne']; ring
  rw [Real.div_rpow hA_pos.le hb_pos.le, hb_pow, div_inv_eq_mul]
  field_simp [hp0.ne']

private lemma one_le_cohnIterStep {p τ σ : ℝ} (hp : 1 < p)
    (hτ : τ ∈ Set.Icc 0 (tauEndpoint p)) (hσ : σ ∈ Set.Icc 1 (sigmaEndpoint p)) :
    1 ≤ cohnIterStep p τ σ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let h : ℝ → ℝ := fun x ↦
    (1 - (cohnCoordA p τ x) ^ p) ^ (1 / p) - τ * (1 + τ ^ p) ^ (-(1 / p)) -
      (1 + x ^ p) ^ (-(1 / p))
  have hh_cont : ContinuousOn h (Set.Icc 1 (sigmaEndpoint p)) := by
    have hA_cont : ContinuousOn (fun x : ℝ ↦ cohnCoordA p τ x) (Set.Icc 1 (sigmaEndpoint p)) :=
      continuousOn_const.sub (continuousOn_one_add_rpow_neg_inv hp0 zero_le_one)
    have h1m_cont : ContinuousOn (fun x : ℝ ↦ 1 - (cohnCoordA p τ x) ^ p)
        (Set.Icc 1 (sigmaEndpoint p)) :=
      continuousOn_const.sub (hA_cont.rpow_const fun _ _ ↦ Or.inr hp0.le)
    have hb_cont : ContinuousOn (fun x : ℝ ↦ (1 - (cohnCoordA p τ x) ^ p) ^ (1 / p))
        (Set.Icc 1 (sigmaEndpoint p)) :=
      h1m_cont.rpow_const fun _ _ ↦ Or.inr (one_div_nonneg.mpr hp0.le)
    exact (hb_cont.sub continuousOn_const).sub (continuousOn_one_add_rpow_neg_inv hp0 zero_le_one)
  have hh_mono : StrictMonoOn h (Set.Icc 1 (sigmaEndpoint p)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 1 (sigmaEndpoint p)) hh_cont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx_mem : x ∈ Set.Icc 1 (sigmaEndpoint p) := Set.Ioo_subset_Icc_self hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hA_pos : 0 < cohnCoordA p τ x :=
      cohnCoordA_pos hp0 hτ.1 (hτ.2.trans_lt ((tauEndpoint_lt_one hp).trans_le hx_mem.1))
    have hlt_Ap : (cohnCoordA p τ x) ^ p < 1 - (cohnCoordA p τ x) ^ p :=
      one_sub_cohnCoordA_rpow_gt_rpow hp hτ hx_mem
    have h1m_pos : 0 < 1 - (cohnCoordA p τ x) ^ p :=
      lt_trans (Real.rpow_pos_of_pos hA_pos p) hlt_Ap
    have hb_pos : 0 < (1 - (cohnCoordA p τ x) ^ p) ^ (1 / p) := Real.rpow_pos_of_pos h1m_pos _
    have hA_lt_b : cohnCoordA p τ x < (1 - (cohnCoordA p τ x) ^ p) ^ (1 / p) := by
      have h1 : ((cohnCoordA p τ x) ^ p) ^ (1 / p) < (1 - (cohnCoordA p τ x) ^ p) ^ (1 / p) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hA_pos.le p) hlt_Ap (one_div_pos.mpr hp0)
      rwa [← Real.rpow_mul hA_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
    have hratio : (cohnCoordA p τ x / (1 - (cohnCoordA p τ x) ^ p) ^ (1 / p)) ^ (p - 1) < 1 := by
      have hlt1 : cohnCoordA p τ x / (1 - (cohnCoordA p τ x) ^ p) ^ (1 / p) < 1 :=
        (div_lt_one hb_pos).mpr hA_lt_b
      exact Real.rpow_lt_one (div_nonneg hA_pos.le hb_pos.le) hlt1 (sub_pos.mpr hp)
    have hv'_neg : -(x ^ (p - 1)) * (1 + x ^ p) ^ (-(1 / p) - 1) < 0 := by
      have h1 : 0 < x ^ (p - 1) := Real.rpow_pos_of_pos hx_pos _
      have h2 : 0 < (1 + x ^ p) ^ (-(1 / p) - 1) :=
        Real.rpow_pos_of_pos (by linarith [Real.rpow_pos_of_pos hx_pos p]) _
      nlinarith
    have hd : HasDerivAt h
        (((cohnCoordA p τ x / (1 - (cohnCoordA p τ x) ^ p) ^ (1 / p)) ^ (p - 1) - 1) *
          (-(x ^ (p - 1)) * (1 + x ^ p) ^ (-(1 / p) - 1))) x := by
      have hd1 := ((hasDerivAt_bStar hp hτ hx).sub_const (τ * (1 + τ ^ p) ^ (-(1 / p)))).sub
        (hasDerivAt_one_add_rpow_neg_inv hp hx_pos)
      exact hd1.congr_deriv (by ring)
    rw [hd.deriv]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hratio) hv'_neg
  have hh1 : 0 ≤ h 1 := by
    have hle1 : (cohnCoordA p τ 1) ^ p + (cohnCoordB p τ 1) ^ p ≤ 1 := by
      calc (cohnCoordA p τ 1) ^ p + (cohnCoordB p τ 1) ^ p
          ≤ (cohnCoordA p (tauEndpoint p) 1) ^ p + (cohnCoordB p (tauEndpoint p) 1) ^ p :=
            (strictMonoOn_cohn_left hp le_rfl).monotoneOn hτ
              ⟨(tauEndpoint_pos hp).le, le_rfl⟩ hτ.2
        _ = 1 := cohnConstraint_tauEndpoint_one hp
    have hB_pos : 0 < cohnCoordB p τ 1 := cohnCoordB_pos hτ.1 zero_lt_one
    have hBp : (cohnCoordB p τ 1) ^ p ≤ 1 - (cohnCoordA p τ 1) ^ p := by linarith
    have hBle : cohnCoordB p τ 1 ≤ (1 - (cohnCoordA p τ 1) ^ p) ^ (1 / p) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le p) hBp (one_div_nonneg.mpr hp0.le)
      rwa [← Real.rpow_mul hB_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
    dsimp only [h]
    dsimp only [cohnCoordB] at hBle
    rw [one_mul] at hBle
    linarith
  have hhσ : 0 ≤ h σ := hh1.trans (hh_mono.monotoneOn
    ⟨le_rfl, (one_lt_sigmaEndpoint hp).le⟩ hσ hσ.1)
  have hbase_σ : 0 < 1 + σ ^ p := by linarith [Real.rpow_nonneg (by linarith [hσ.1] : 0 ≤ σ) p]
  have hinv_prod : (1 + σ ^ p) ^ (1 / p) * (1 + σ ^ p) ^ (-(1 / p)) = 1 := by
    rw [← Real.rpow_add hbase_σ, add_neg_cancel, Real.rpow_zero]
  have hpos_fac : 0 < (1 + σ ^ p) ^ (1 / p) := Real.rpow_pos_of_pos hbase_σ _
  have hmul : (1 + σ ^ p) ^ (1 / p) * (1 + σ ^ p) ^ (-(1 / p)) ≤
      (1 + σ ^ p) ^ (1 / p) *
        ((1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p) - τ * (1 + τ ^ p) ^ (-(1 / p))) :=
    mul_le_mul_of_nonneg_left (by dsimp only [h] at hhσ; linarith) hpos_fac.le
  rw [hinv_prod] at hmul
  exact hmul

private lemma continuousOn_cohnIterStep {p τ : ℝ} (hp : 1 < p) :
    ContinuousOn (cohnIterStep p τ) (Set.Icc 1 (sigmaEndpoint p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1 : ContinuousOn (fun σ : ℝ ↦ (1 + σ ^ p) ^ (1 / p)) (Set.Icc 1 (sigmaEndpoint p)) :=
    (continuousOn_const.add (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le)).rpow_const
      fun _ _ ↦ Or.inr (one_div_nonneg.mpr hp0.le)
  have hA : ContinuousOn (fun σ : ℝ ↦ cohnCoordA p τ σ) (Set.Icc 1 (sigmaEndpoint p)) :=
    continuousOn_const.sub (continuousOn_one_add_rpow_neg_inv hp0 zero_le_one)
  have hb : ContinuousOn (fun σ : ℝ ↦ (1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p))
      (Set.Icc 1 (sigmaEndpoint p)) :=
    (continuousOn_const.sub (hA.rpow_const fun _ _ ↦ Or.inr hp0.le)).rpow_const
      fun _ _ ↦ Or.inr (one_div_nonneg.mpr hp0.le)
  exact h1.mul (hb.sub continuousOn_const)

/-- For every $p > 1$ and $\tau \in [0, \tau_p]$, the iteration operator $\sigma \mapsto
T_{p, \tau}(\sigma)$ is strictly increasing on $[1, \sigma_p]$. -/
theorem cohnIterStep_strictMonoOn {p τ : ℝ} (hp : 1 < p)
    (hτ : τ ∈ Set.Icc 0 (tauEndpoint p)) :
    StrictMonoOn (cohnIterStep p τ) (Set.Icc 1 (sigmaEndpoint p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine strictMonoOn_of_deriv_pos (convex_Icc 1 (sigmaEndpoint p))
    (continuousOn_cohnIterStep hp) fun σ hσ ↦ ?_
  rw [interior_Icc] at hσ
  have hσ_mem : σ ∈ Set.Icc 1 (sigmaEndpoint p) := Set.Ioo_subset_Icc_self hσ
  have hσ_pos : 0 < σ := by linarith [hσ.1]
  have hbase : 0 < 1 + σ ^ p := by linarith [Real.rpow_pos_of_pos hσ_pos p]
  have hv_pos : 0 < (1 + σ ^ p) ^ (-(1 / p)) := Real.rpow_pos_of_pos hbase _
  have hA_pos : 0 < cohnCoordA p τ σ :=
    cohnCoordA_pos hp0 hτ.1 (hτ.2.trans_lt ((tauEndpoint_lt_one hp).trans_le hσ_mem.1))
  have hlt_Ap : (cohnCoordA p τ σ) ^ p < 1 - (cohnCoordA p τ σ) ^ p :=
    one_sub_cohnCoordA_rpow_gt_rpow hp hτ hσ_mem
  have h1m_pos : 0 < 1 - (cohnCoordA p τ σ) ^ p :=
    lt_trans (Real.rpow_pos_of_pos hA_pos p) hlt_Ap
  have hb_pos : 0 < (1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p) := Real.rpow_pos_of_pos h1m_pos _
  have hA_lt_b : cohnCoordA p τ σ < (1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p) := by
    have h1 : ((cohnCoordA p τ σ) ^ p) ^ (1 / p) < (1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg hA_pos.le p) hlt_Ap (one_div_pos.mpr hp0)
    rwa [← Real.rpow_mul hA_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
  have hratio : (cohnCoordA p τ σ / (1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p)) ^ (p - 1) < 1 :=
    Real.rpow_lt_one (div_nonneg hA_pos.le hb_pos.le) ((div_lt_one hb_pos).mpr hA_lt_b)
      (sub_pos.mpr hp)
  have hT_ge1 : 1 ≤ cohnIterStep p τ σ := one_le_cohnIterStep hp hτ hσ_mem
  have hv'_neg : -(σ ^ (p - 1)) * (1 + σ ^ p) ^ (-(1 / p) - 1) < 0 := by
    have h1 : 0 < σ ^ (p - 1) := Real.rpow_pos_of_pos hσ_pos _
    have h2 : 0 < (1 + σ ^ p) ^ (-(1 / p) - 1) := Real.rpow_pos_of_pos hbase _
    nlinarith
  have hdiv_eq : ∀ᶠ x in 𝓝 σ, cohnIterStep p τ x =
      ((1 - (cohnCoordA p τ x) ^ p) ^ (1 / p) - τ * (1 + τ ^ p) ^ (-(1 / p))) /
        (1 + x ^ p) ^ (-(1 / p)) := by
    filter_upwards [Ioi_mem_nhds hσ_pos] with x hx
    have hbx : 0 < 1 + x ^ p := by linarith [Real.rpow_pos_of_pos hx p]
    rw [cohnIterStep_def, Real.rpow_neg hbx.le, div_inv_eq_mul, mul_comm]
  have hdiv_d := ((hasDerivAt_bStar hp hτ hσ).sub_const (τ * (1 + τ ^ p) ^ (-(1 / p)))).div
    (hasDerivAt_one_add_rpow_neg_inv hp hσ_pos) hv_pos.ne'
  have hT_d := hdiv_d.congr_of_eventuallyEq hdiv_eq
  rw [hT_d.deriv]
  have hT_div : ((1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p) - τ * (1 + τ ^ p) ^ (-(1 / p))) /
      (1 + σ ^ p) ^ (-(1 / p)) = cohnIterStep p τ σ := by
    rw [cohnIterStep_def, Real.rpow_neg hbase.le, div_inv_eq_mul, mul_comm]
  have hnum_eq :
      ((cohnCoordA p τ σ / (1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p)) ^ (p - 1) *
          (-(σ ^ (p - 1)) * (1 + σ ^ p) ^ (-(1 / p) - 1)) * (1 + σ ^ p) ^ (-(1 / p)) -
        ((1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p) - τ * (1 + τ ^ p) ^ (-(1 / p))) *
          (-(σ ^ (p - 1)) * (1 + σ ^ p) ^ (-(1 / p) - 1))) /
        ((1 + σ ^ p) ^ (-(1 / p))) ^ 2 =
      ((-(σ ^ (p - 1)) * (1 + σ ^ p) ^ (-(1 / p) - 1)) / (1 + σ ^ p) ^ (-(1 / p))) *
        ((cohnCoordA p τ σ / (1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p)) ^ (p - 1) -
          cohnIterStep p τ σ) := by
    rw [← hT_div]
    field_simp [hv_pos.ne']
    ring
  rw [hnum_eq]
  exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos hv'_neg hv_pos) (by linarith)

/-- The iterative sequence $(\sigma_\tau)_i$ defined recursively from initial guess $\sigma_0$
by iterating `cohnIterStep p τ`. -/
def cohnIterSeq (p τ σ₀ : ℝ) : ℕ → ℝ
  | 0 => σ₀
  | i + 1 => cohnIterStep p τ (cohnIterSeq p τ σ₀ i)

/-- The iterates $(\sigma_\tau)_i$ satisfy the level-curve recurrence
$$(\sigma_\tau)_{i+1} = (1 + ((\sigma_\tau)_i)^p)^{1/p}
  \bigl((1 - A^p)^{1/p} - \tau(1 + \tau^p)^{-1/p}\bigr).$$ -/
theorem cohnIterSeq_succ (p τ σ₀ : ℝ) (i : ℕ) :
    cohnIterSeq p τ σ₀ (i + 1) =
      (1 + (cohnIterSeq p τ σ₀ i) ^ p) ^ (1 / p) *
        ((1 - (cohnCoordA p τ (cohnIterSeq p τ σ₀ i)) ^ p) ^ (1 / p) -
          τ * (1 + τ ^ p) ^ (-(1 / p))) := rfl

/-- Starting at $\sigma_0 = \sigma_\tau$, the iterative sequence is stationary at $\sigma_\tau$. -/
theorem cohnIterSeq_const_of_cohnCurve {p τ : ℝ} (hp : 1 < p)
    (hτ : τ ∈ Set.Icc 0 (tauEndpoint p)) (i : ℕ) :
    cohnIterSeq p τ (cohnCurve p τ) i = cohnCurve p τ := by
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [cohnIterSeq_succ, ih]
      exact (cohnCurve_fixedPoint hp hτ).symm

private lemma self_le_cohnIterStep_of_le {p τ σ : ℝ} (hp : 1 < p)
    (hτ : τ ∈ Set.Icc 0 (tauEndpoint p)) (hσ : σ ∈ Set.Icc 1 (sigmaEndpoint p))
    (hle : σ ≤ cohnCurve p τ) : σ ≤ cohnIterStep p τ σ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hσ_pos : 0 < σ := by linarith [hσ.1]
  have hF : (cohnCoordA p τ σ) ^ p + (cohnCoordB p τ σ) ^ p ≤ 1 := by
    calc (cohnCoordA p τ σ) ^ p + (cohnCoordB p τ σ) ^ p
        ≤ (cohnCoordA p τ (cohnCurve p τ)) ^ p + (cohnCoordB p τ (cohnCurve p τ)) ^ p :=
          (strictMonoOn_cohn_right hp hτ.1 hτ.2).monotoneOn hσ (cohnCurve_mem_Icc hp hτ) hle
      _ = 1 := cohnConstraint_cohnCurve hp hτ
  have hB_pos : 0 < cohnCoordB p τ σ := cohnCoordB_pos hτ.1 hσ_pos
  have hBle : cohnCoordB p τ σ ≤ (1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le p) (by linarith :
      (cohnCoordB p τ σ) ^ p ≤ 1 - (cohnCoordA p τ σ) ^ p) (one_div_nonneg.mpr hp0.le)
    rwa [← Real.rpow_mul hB_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
  have hbase_σ : 0 < 1 + σ ^ p := by linarith [Real.rpow_pos_of_pos hσ_pos p]
  have hinv_prod : (1 + σ ^ p) ^ (1 / p) * (1 + σ ^ p) ^ (-(1 / p)) = 1 := by
    rw [← Real.rpow_add hbase_σ, add_neg_cancel, Real.rpow_zero]
  have hpos_fac : 0 < (1 + σ ^ p) ^ (1 / p) := Real.rpow_pos_of_pos hbase_σ _
  have hsub : σ * (1 + σ ^ p) ^ (-(1 / p)) ≤
      (1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p) - τ * (1 + τ ^ p) ^ (-(1 / p)) := by
    dsimp only [cohnCoordB] at hBle; linarith
  have hmul := mul_le_mul_of_nonneg_left hsub hpos_fac.le
  rw [cohnIterStep_def]
  calc σ = ((1 + σ ^ p) ^ (1 / p) * (1 + σ ^ p) ^ (-(1 / p))) * σ := by rw [hinv_prod, one_mul]
    _ = (1 + σ ^ p) ^ (1 / p) * (σ * (1 + σ ^ p) ^ (-(1 / p))) := by ring
    _ ≤ (1 + σ ^ p) ^ (1 / p) *
          ((1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p) - τ * (1 + τ ^ p) ^ (-(1 / p))) := hmul

private lemma cohnIterStep_le_self_of_ge {p τ σ : ℝ} (hp : 1 < p)
    (hτ : τ ∈ Set.Icc 0 (tauEndpoint p)) (hσ : σ ∈ Set.Icc 1 (sigmaEndpoint p))
    (hge : cohnCurve p τ ≤ σ) : cohnIterStep p τ σ ≤ σ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hσ_pos : 0 < σ := by linarith [hσ.1]
  have hF : 1 ≤ (cohnCoordA p τ σ) ^ p + (cohnCoordB p τ σ) ^ p := by
    calc 1 = (cohnCoordA p τ (cohnCurve p τ)) ^ p + (cohnCoordB p τ (cohnCurve p τ)) ^ p :=
          (cohnConstraint_cohnCurve hp hτ).symm
      _ ≤ (cohnCoordA p τ σ) ^ p + (cohnCoordB p τ σ) ^ p :=
          (strictMonoOn_cohn_right hp hτ.1 hτ.2).monotoneOn (cohnCurve_mem_Icc hp hτ) hσ hge
  have hB_pos : 0 < cohnCoordB p τ σ := cohnCoordB_pos hτ.1 hσ_pos
  have h1m_nonneg : 0 ≤ 1 - (cohnCoordA p τ σ) ^ p := by
    have hA_pos : 0 < cohnCoordA p τ σ :=
      cohnCoordA_pos hp0 hτ.1 (hτ.2.trans_lt ((tauEndpoint_lt_one hp).trans_le hσ.1))
    exact (lt_trans (Real.rpow_pos_of_pos hA_pos p)
      (one_sub_cohnCoordA_rpow_gt_rpow hp hτ hσ)).le
  have hBge : (1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p) ≤ cohnCoordB p τ σ := by
    have h1 := Real.rpow_le_rpow h1m_nonneg (by linarith :
      1 - (cohnCoordA p τ σ) ^ p ≤ (cohnCoordB p τ σ) ^ p) (one_div_nonneg.mpr hp0.le)
    rwa [← Real.rpow_mul hB_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
  have hbase_σ : 0 < 1 + σ ^ p := by linarith [Real.rpow_pos_of_pos hσ_pos p]
  have hinv_prod : (1 + σ ^ p) ^ (1 / p) * (1 + σ ^ p) ^ (-(1 / p)) = 1 := by
    rw [← Real.rpow_add hbase_σ, add_neg_cancel, Real.rpow_zero]
  have hpos_fac : 0 < (1 + σ ^ p) ^ (1 / p) := Real.rpow_pos_of_pos hbase_σ _
  have hsub : (1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p) - τ * (1 + τ ^ p) ^ (-(1 / p)) ≤
      σ * (1 + σ ^ p) ^ (-(1 / p)) := by
    dsimp only [cohnCoordB] at hBge; linarith
  have hmul := mul_le_mul_of_nonneg_left hsub hpos_fac.le
  rw [cohnIterStep_def]
  calc (1 + σ ^ p) ^ (1 / p) *
          ((1 - (cohnCoordA p τ σ) ^ p) ^ (1 / p) - τ * (1 + τ ^ p) ^ (-(1 / p)))
      ≤ (1 + σ ^ p) ^ (1 / p) * (σ * (1 + σ ^ p) ^ (-(1 / p))) := hmul
    _ = ((1 + σ ^ p) ^ (1 / p) * (1 + σ ^ p) ^ (-(1 / p))) * σ := by ring
    _ = σ := by rw [hinv_prod, one_mul]

/-- For every $p > 1$, $\tau \in [0, \tau_p]$, and initial guess $\sigma_0 \in [1, \sigma_p]$,
the iterative sequence $(\sigma_\tau)_i$ converges monotonically to the exact Cohn level-curve
value $\sigma_\tau = \mathrm{cohnCurve}\; p\; \tau$. -/
theorem tendsto_cohnIterSeq {p τ σ₀ : ℝ} (hp : 1 < p)
    (hτ : τ ∈ Set.Icc 0 (tauEndpoint p)) (hσ₀ : σ₀ ∈ Set.Icc 1 (sigmaEndpoint p)) :
    Tendsto (cohnIterSeq p τ σ₀) atTop (𝓝 (cohnCurve p τ)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hfix : cohnIterStep p τ (cohnCurve p τ) = cohnCurve p τ :=
    (cohnCurve_fixedPoint hp hτ).symm
  have hcurve_mem : cohnCurve p τ ∈ Set.Icc 1 (sigmaEndpoint p) := cohnCurve_mem_Icc hp hτ
  have hT_mono : MonotoneOn (cohnIterStep p τ) (Set.Icc 1 (sigmaEndpoint p)) :=
    (cohnIterStep_strictMonoOn hp hτ).monotoneOn
  have hT_cont : ContinuousOn (cohnIterStep p τ) (Set.Icc 1 (sigmaEndpoint p)) :=
    continuousOn_cohnIterStep hp
  have hfinish : ∀ L ∈ Set.Icc 1 (sigmaEndpoint p),
      (∀ i, cohnIterSeq p τ σ₀ i ∈ Set.Icc 1 (sigmaEndpoint p)) →
      Tendsto (cohnIterSeq p τ σ₀) atTop (𝓝 L) → L = cohnCurve p τ := by
    intro L hL hmem hlim
    have hlim_within : Tendsto (cohnIterSeq p τ σ₀) atTop (𝓝[Set.Icc 1 (sigmaEndpoint p)] L) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim (Eventually.of_forall hmem)
    have hTlim : Tendsto (fun i ↦ cohnIterStep p τ (cohnIterSeq p τ σ₀ i)) atTop
        (𝓝 (cohnIterStep p τ L)) := (hT_cont L hL).tendsto.comp hlim_within
    have hsucc : Tendsto (fun i ↦ cohnIterSeq p τ σ₀ (i + 1)) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat 1).mpr hlim
    have hTL : cohnIterStep p τ L = L := tendsto_nhds_unique hTlim hsucc
    have hτL : τ ≤ L := (hτ.2.trans (tauEndpoint_lt_one hp).le).trans hL.1
    have hcon : cohnConstraint p τ L :=
      (cohnIterStep_eq_self_iff hp0 hτ.1 (by linarith [hL.1]) hτL).mp hTL
    exact cohnCurve_eq_of_mem_Icc hp hτ hL hcon
  rcases le_total σ₀ (cohnCurve p τ) with hle | hge
  · have hmem_le : ∀ i, cohnIterSeq p τ σ₀ i ∈ Set.Icc 1 (sigmaEndpoint p) ∧
        cohnIterSeq p τ σ₀ i ≤ cohnCurve p τ := by
      intro i
      induction i with
      | zero => exact ⟨hσ₀, hle⟩
      | succ i ih =>
          have hge_prev : cohnIterSeq p τ σ₀ i ≤ cohnIterSeq p τ σ₀ (i + 1) :=
            self_le_cohnIterStep_of_le hp hτ ih.1 ih.2
          have hle_c : cohnIterSeq p τ σ₀ (i + 1) ≤ cohnCurve p τ := by
            rw [← hfix]; exact hT_mono ih.1 hcurve_mem ih.2
          exact ⟨⟨ih.1.1.trans hge_prev, hle_c.trans hcurve_mem.2⟩, hle_c⟩
    have hmono : Monotone (cohnIterSeq p τ σ₀) :=
      monotone_nat_of_le_succ fun i ↦ self_le_cohnIterStep_of_le hp hτ (hmem_le i).1 (hmem_le i).2
    have hbdd : BddAbove (Set.range (cohnIterSeq p τ σ₀)) :=
      ⟨cohnCurve p τ, by rintro _ ⟨i, rfl⟩; exact (hmem_le i).2⟩
    have hlim := tendsto_atTop_ciSup hmono hbdd
    have hL_mem : (⨆ i, cohnIterSeq p τ σ₀ i) ∈ Set.Icc 1 (sigmaEndpoint p) :=
      ⟨hσ₀.1.trans (le_ciSup hbdd 0),
        (ciSup_le fun i ↦ (hmem_le i).2).trans hcurve_mem.2⟩
    have hLeq := hfinish _ hL_mem (fun i ↦ (hmem_le i).1) hlim
    rwa [hLeq] at hlim
  · have hmem_ge : ∀ i, cohnIterSeq p τ σ₀ i ∈ Set.Icc 1 (sigmaEndpoint p) ∧
        cohnCurve p τ ≤ cohnIterSeq p τ σ₀ i := by
      intro i
      induction i with
      | zero => exact ⟨hσ₀, hge⟩
      | succ i ih =>
          have hle_prev : cohnIterSeq p τ σ₀ (i + 1) ≤ cohnIterSeq p τ σ₀ i :=
            cohnIterStep_le_self_of_ge hp hτ ih.1 ih.2
          have hge_c : cohnCurve p τ ≤ cohnIterSeq p τ σ₀ (i + 1) := by
            rw [← hfix]; exact hT_mono hcurve_mem ih.1 ih.2
          exact ⟨⟨hcurve_mem.1.trans hge_c, hle_prev.trans ih.1.2⟩, hge_c⟩
    have hanti : Antitone (cohnIterSeq p τ σ₀) :=
      antitone_nat_of_succ_le fun i ↦ cohnIterStep_le_self_of_ge hp hτ (hmem_ge i).1 (hmem_ge i).2
    have hbdd : BddBelow (Set.range (cohnIterSeq p τ σ₀)) :=
      ⟨cohnCurve p τ, by rintro _ ⟨i, rfl⟩; exact (hmem_ge i).2⟩
    have hlim := tendsto_atTop_ciInf hanti hbdd
    have hL_mem : (⨅ i, cohnIterSeq p τ σ₀ i) ∈ Set.Icc 1 (sigmaEndpoint p) :=
      ⟨hcurve_mem.1.trans (le_ciInf fun i ↦ (hmem_ge i).2),
        (ciInf_le hbdd 0).trans hσ₀.2⟩
    have hLeq := hfinish _ hL_mem (fun i ↦ (hmem_ge i).1) hlim
    rwa [hLeq] at hlim

end CohnIteration

/-! ### Quadratic / Hexagonal Benchmark ($p = 2$) -/

section QuadraticBenchmark

/-- At $p = 2$, the upper $\tau$-endpoint is $\tau_2 = 2 - \sqrt{3}$. -/
theorem tauEndpoint_two : tauEndpoint 2 = 2 - Real.sqrt 3 := by
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt2 : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hgt1 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have heq : 2 * (1 - (2 - Real.sqrt 3)) ^ (2 : ℝ) = 1 + (2 - Real.sqrt 3) ^ (2 : ℝ) := by
    norm_cast
    nlinarith [hsqrt]
  exact (tauEndpoint_eq_of_mem_Ico one_lt_two ⟨by linarith, by linarith⟩ heq).symm

/-- At $p = 2$, the upper $\sigma$-endpoint is $\sigma_2 = \sqrt{3}$. -/
theorem sigmaEndpoint_two : sigmaEndpoint 2 = Real.sqrt 3 := by
  rw [sigmaEndpoint_def, show (2 : ℝ) ^ (2 : ℝ) - 1 = 3 by norm_num, Real.sqrt_eq_rpow]

/-- At $p = 2$, the Minkowski-Cohn moduli function attains the hexagonal critical lattice value
$\sqrt{3} / 2$ at both endpoints $(0, \sigma_2)$ and $(\tau_2, 1)$ of the Cohn curve. -/
theorem minkowskiCohnModuli_two_endpoints :
    minkowskiCohnModuli 2 0 (sigmaEndpoint 2) = Real.sqrt 3 / 2 ∧
      minkowskiCohnModuli 2 (tauEndpoint 2) 1 = Real.sqrt 3 / 2 := by
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : minkowskiCohnModuli 2 0 (sigmaEndpoint 2) = Real.sqrt 3 / 2 := by
    rw [minkowskiCohnModuli_zero_sigmaEndpoint one_lt_two,
      show (2 : ℝ) ^ (2 : ℝ) - 1 = 3 by norm_num, ← Real.sqrt_eq_rpow]
    ring
  have h2 : minkowskiCohnModuli 2 (tauEndpoint 2) 1 = Real.sqrt 3 / 2 := by
    rw [minkowskiCohnModuli_tauEndpoint_one one_lt_two, tauEndpoint_two]
    have hnum : 1 - (2 - Real.sqrt 3) ^ 2 = 4 * Real.sqrt 3 - 6 := by nlinarith [hsqrt]
    have hden_base : 1 + (2 - Real.sqrt 3) ^ (2 : ℝ) = 4 * (2 - Real.sqrt 3) := by
      norm_cast; nlinarith [hsqrt]
    have hlt2 : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hb_pos : 0 < 4 * (2 - Real.sqrt 3) := by linarith
    have hrpow_inv : (4 * (2 - Real.sqrt 3)) ^ (-(2 / (2 : ℝ))) = (4 * (2 - Real.sqrt 3))⁻¹ := by
      rw [div_self two_ne_zero, Real.rpow_neg_one]
    rw [hnum, hden_base, hrpow_inv]
    rw [mul_inv_eq_iff_eq_mul₀ hb_pos.ne']
    nlinarith [hsqrt]
  exact ⟨h1, h2⟩

end QuadraticBenchmark

end Papers.arxiv_2604_23871
