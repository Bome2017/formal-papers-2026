module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Basti, D. Ferretti, A. Teta, "A
   Zero-Range Model for the Efimov Effect in the Born-Oppenheimer Approximation",
   arXiv:2601.20762 (v1), https://arxiv.org/abs/2601.20762. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20762.SlowInnerODE

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Unperturbed and Nonhomogeneous Quantization Sequences (Proposition 3.1)

This module formalizes the unperturbed geometric quantization sequence $\lambda_n^0$ and the
nonhomogeneous phase equation (`\eqref{eq:homogeneousEquation}`, `\eqref{eq:homogeneousSolution}`,
`\eqref{eq:toBeSolved2}`, and Proposition 3.1 `\label{pro:nonhomogeneousSolutions}`, lines 844–887)
of G. Basti, D. Ferretti, and A. Teta, *A Zero-Range Model for the Efimov Effect in the
Born-Oppenheimer Approximation* (`arXiv:2601.20762v1`):

1. **Boundary phase angle $\alpha = \arg(a + ib)$**: definition `boundaryPhaseAngle` resolving
   the sign ambiguity of $\arctan(b/a)$ when $a < 0$, trigonometric identities
   `cos_boundaryPhaseAngle`, `sin_boundaryPhaseAngle`, and `innerBoundaryA_mul_cos_add_sin`, and
   the square-well counterexamples `arctan_ratio_sign_flip_counterexample` and
   `arctan_phaseEq_sign_flip_counterexample`.
2. **Unperturbed geometric sequence**: `homogeneousQuantizationSol` ($\lambda_n^0$), positivity
   `homogeneousQuantizationSol_pos`, decay `tendsto_homogeneousQuantizationSol_atTop`, and
   exact solution of the unperturbed equation `homogeneousQuantizationSol_solves_unperturbed`.
3. **Proposition 3.1 (`prop_nonhomogeneousSolutions`)**: existence and uniqueness of phase
   corrections $\eta_n \in (-\pi/2, \pi/2)$ solving `\eqref{eq:toBeSolved2}` for all $n \ge n_0$,
   convergence $\eta_n \to 0$, and exact solution $\lambda_n = \lambda_n^0 e^{\eta_n/\beta}$ of
   the secular determinant equation `\eqref{eq:vanishingDeterminant}`.

## Main declarations

* `boundaryPhaseAngle`, `cos_boundaryPhaseAngle`, `sin_boundaryPhaseAngle`,
  `innerBoundaryA_mul_cos_add_sin`, `arctan_ratio_sign_flip_counterexample`,
  `arctan_phaseEq_sign_flip_counterexample`: two-argument boundary phase angle
  $\alpha = \arg(a + ib)$ and square-well sign-flip witnesses.
* `homogeneousQuantizationSol`, `homogeneousQuantizationSol_pos`,
  `tendsto_homogeneousQuantizationSol_atTop`, `homogeneousQuantizationSol_solves_unperturbed`:
  unperturbed geometric quantization sequence $\lambda_n^0$.
* `nonhomogeneousPhaseEq`, `prop_nonhomogeneousSolutions`: nonhomogeneous phase equation
  `\eqref{eq:toBeSolved2}` and Proposition 3.1.

## Source correspondence

* `Proceeding_28-1-2026.tex` (`arXiv:2601.20762v1`, Section 3):
  - Eqs. `\eqref{eq:homogeneousEquation}`–`\eqref{eq:homogeneousSolution}` (lines 845–852):
    `boundaryPhaseAngle`, `homogeneousQuantizationSol`, `homogeneousQuantizationSol_pos`,
    `tendsto_homogeneousQuantizationSol_atTop`, `homogeneousQuantizationSol_solves_unperturbed`.
  - Eq. `\eqref{eq:toBeSolved2}` and Proposition 3.1, `\label{pro:nonhomogeneousSolutions}`
    (lines 855–887): `nonhomogeneousPhaseEq`, `prop_nonhomogeneousSolutions`.

## Formalization notes

* In `arXiv:2601.20762v1`, Eq. `\eqref{eq:homogeneousSolution}` (line 850) defines
  $\alpha := \arctan(b/a)$ (with $\alpha = \pi/2$ for $a = 0$), and line 881 writes
  $\cos\alpha = a / \sqrt{a^2 + b^2}$ and $\sin\alpha = b / \sqrt{a^2 + b^2}$. When $a < 0$,
  $\arctan(b/a) \in (-\pi/2, \pi/2)$ has $\cos(\arctan(b/a)) = -a / \sqrt{a^2 + b^2} > 0$,
  reversing the sign of Eq. `\eqref{eq:toBeSolved2}`. Using $\alpha = \arg(a + ib) \in (-\pi, \pi]$
  (`boundaryPhaseAngle`) restores line 881 for all $(a, b) \neq (0, 0)$; see
  `arctan_ratio_sign_flip_counterexample` and `arctan_phaseEq_sign_flip_counterexample`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Real Topology

namespace Papers.arxiv_2601_20762

/-! ### Boundary Phase Angle $\alpha = \arg(a + ib)$ and Unperturbed Solutions -/

/-- Two-argument boundary phase angle $\alpha = \arg(a + i b) \in (-\pi, \pi]$ associated with
the zero-energy boundary parameters $a = \mathrm{innerBoundaryA}\;v\;r_0$ and
$b = \mathrm{innerBoundaryB}\;v\;r_0\;\beta$. -/
def boundaryPhaseAngle (v : ℝ → ℝ) (r₀ β : ℝ) : ℝ :=
  ((innerBoundaryA v r₀ : ℂ) + (innerBoundaryB v r₀ β : ℂ) * Complex.I).arg

/-- Unfolding formula for `boundaryPhaseAngle`. -/
theorem boundaryPhaseAngle_def (v : ℝ → ℝ) (r₀ β : ℝ) :
    boundaryPhaseAngle v r₀ β =
      ((innerBoundaryA v r₀ : ℂ) + (innerBoundaryB v r₀ β : ℂ) * Complex.I).arg := rfl

private lemma boundaryComplex_ne_zero {v : ℝ → ℝ} {r₀ β : ℝ}
    (hpos : 0 < innerBoundaryA v r₀ ^ 2 + innerBoundaryB v r₀ β ^ 2) :
    (innerBoundaryA v r₀ : ℂ) + (innerBoundaryB v r₀ β : ℂ) * Complex.I ≠ 0 := by
  intro hzero
  have hre : innerBoundaryA v r₀ = 0 := by
    simpa using congrArg Complex.re hzero
  have him : innerBoundaryB v r₀ β = 0 := by
    simpa using congrArg Complex.im hzero
  rw [hre, him] at hpos
  norm_num at hpos

private lemma norm_boundaryComplex {v : ℝ → ℝ} {r₀ β : ℝ} :
    ‖(innerBoundaryA v r₀ : ℂ) + (innerBoundaryB v r₀ β : ℂ) * Complex.I‖ =
      Real.sqrt (innerBoundaryA v r₀ ^ 2 + innerBoundaryB v r₀ β ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm]
  congr 1
  simp [Complex.normSq_apply, sq]

/-- Exact cosine formula $\cos \alpha = \frac{a}{\sqrt{a^2 + b^2}}$ for the two-argument boundary
phase angle $\alpha = \arg(a + ib)$ whenever $a^2 + b^2 > 0$ (line 881). -/
theorem cos_boundaryPhaseAngle {v : ℝ → ℝ} {r₀ β : ℝ}
    (hpos : 0 < innerBoundaryA v r₀ ^ 2 + innerBoundaryB v r₀ β ^ 2) :
    Real.cos (boundaryPhaseAngle v r₀ β) =
      innerBoundaryA v r₀ / Real.sqrt (innerBoundaryA v r₀ ^ 2 + innerBoundaryB v r₀ β ^ 2) := by
  rw [boundaryPhaseAngle_def, Complex.cos_arg (boundaryComplex_ne_zero hpos),
    norm_boundaryComplex]
  simp

/-- Exact sine formula $\sin \alpha = \frac{b}{\sqrt{a^2 + b^2}}$ for the two-argument boundary
phase angle $\alpha = \arg(a + ib)$ whenever $a^2 + b^2 > 0$ (line 881). -/
theorem sin_boundaryPhaseAngle {v : ℝ → ℝ} {r₀ β : ℝ}
    (_hpos : 0 < innerBoundaryA v r₀ ^ 2 + innerBoundaryB v r₀ β ^ 2) :
    Real.sin (boundaryPhaseAngle v r₀ β) =
      innerBoundaryB v r₀ β / Real.sqrt (innerBoundaryA v r₀ ^ 2 + innerBoundaryB v r₀ β ^ 2) := by
  rw [boundaryPhaseAngle_def, Complex.sin_arg, norm_boundaryComplex]
  simp

/-- Fundamental phase rotation identities $a \cos \alpha + b \sin \alpha = \sqrt{a^2 + b^2}$ and
$-a \sin \alpha + b \cos \alpha = 0$ for $\alpha = \arg(a + ib)$ (lines 875–882). -/
theorem innerBoundaryA_mul_cos_add_sin {v : ℝ → ℝ} {r₀ β : ℝ}
    (hpos : 0 < innerBoundaryA v r₀ ^ 2 + innerBoundaryB v r₀ β ^ 2) :
    innerBoundaryA v r₀ * Real.cos (boundaryPhaseAngle v r₀ β) +
        innerBoundaryB v r₀ β * Real.sin (boundaryPhaseAngle v r₀ β) =
      Real.sqrt (innerBoundaryA v r₀ ^ 2 + innerBoundaryB v r₀ β ^ 2) ∧
    -innerBoundaryA v r₀ * Real.sin (boundaryPhaseAngle v r₀ β) +
        innerBoundaryB v r₀ β * Real.cos (boundaryPhaseAngle v r₀ β) = 0 := by
  have hR_pos : 0 < Real.sqrt (innerBoundaryA v r₀ ^ 2 + innerBoundaryB v r₀ β ^ 2) :=
    Real.sqrt_pos.mpr hpos
  have hR_sq := Real.sq_sqrt hpos.le
  rw [cos_boundaryPhaseAngle hpos, sin_boundaryPhaseAngle hpos]
  refine ⟨?_, ?_⟩
  · field_simp [hR_pos.ne']
    linarith [hR_sq]
  · field_simp [hR_pos.ne']
    ring

/-- Concrete square-well counterexample for Eq. `\eqref{eq:homogeneousSolution}`: for
$v \equiv -(1/2)^2$, $r_0 = 1$, and $\beta = 1$, we have $a = \sin(1/2) - \cos(1/2) < 0$ and
$b = 2\sin(1/2) > 0$, so $\cos(\arctan(b/a)) = -a / \sqrt{a^2 + b^2} > 0$, opposite in sign to
Eq. line 881 $\cos\alpha = a / \sqrt{a^2 + b^2} < 0$. -/
theorem arctan_ratio_sign_flip_counterexample :
    let v : ℝ → ℝ := fun _ ↦ -(1 / 2 : ℝ) ^ 2
    let a : ℝ := innerBoundaryA v 1
    let b : ℝ := innerBoundaryB v 1 1
    a < 0 ∧ 0 < b ∧
      Real.cos (Real.arctan (b / a)) = -a / Real.sqrt (a ^ 2 + b ^ 2) ∧
      Real.cos (Real.arctan (b / a)) ≠ a / Real.sqrt (a ^ 2 + b ^ 2) := by
  dsimp only
  set v : ℝ → ℝ := fun _ ↦ -(1 / 2 : ℝ) ^ 2
  have hv : ContinuousOn v (Icc 0 1) := continuousOn_const
  let f : ℝ → ℝ := fun r ↦ innerSolution v 1 0 r - 2 * Real.sin (r / 2)
  let g : ℝ → ℝ := fun r ↦ innerSolutionDeriv v 1 0 r - Real.cos (r / 2)
  have hf_deriv : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt f (g r) r := by
    intro r hr
    have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) r := by
      simpa using (hasDerivAt_id r).div_const 2
    have hsin : HasDerivAt (fun s : ℝ ↦ 2 * Real.sin (s / 2)) (Real.cos (r / 2)) r :=
      (hhalf.sin.const_mul 2).congr_deriv (by ring)
    exact (hasDerivAt_innerSolution zero_lt_one hv 0 hr).sub hsin
  have hg_deriv : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt g (-(1 / 4) * f r) r := by
    intro r hr
    have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) r := by
      simpa using (hasDerivAt_id r).div_const 2
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (s / 2)) (-(1 / 2) * Real.sin (r / 2)) r :=
      hhalf.cos.congr_deriv (by ring)
    refine ((hasDerivAt_innerSolutionDeriv zero_lt_one hv 0 hr).sub hcos).congr_deriv ?_
    dsimp [f, v]; ring
  let E : ℝ → ℝ := fun r ↦ (1 / 4) * (f r) ^ 2 + (g r) ^ 2
  have hE_deriv : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt E 0 r := by
    intro r hr
    refine ((((hf_deriv r hr).pow 2).const_mul (1 / 4)).add ((hg_deriv r hr).pow 2)).congr_deriv ?_
    ring
  have hE_const : E 1 = E 0 := by
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope E zero_lt_one
      (fun r hr ↦ (hE_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hE_deriv r ⟨hr.1.le, hr.2.le⟩).differentiableAt.differentiableWithinAt)
    have hdc := (hE_deriv c ⟨hc.1.le, hc.2.le⟩).deriv
    linarith
  have hE0 : E 0 = 0 := by simp [E, f, g, innerSolution_zero, innerSolutionDeriv_zero]
  rw [hE0] at hE_const
  have hf1 : f 1 = 0 := by
    have : (f 1) ^ 2 ≤ 0 := by dsimp [E] at hE_const; nlinarith [sq_nonneg (g 1)]
    exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
  have hg1 : g 1 = 0 := by
    have : (g 1) ^ 2 ≤ 0 := by dsimp [E] at hE_const; nlinarith [sq_nonneg (f 1)]
    exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
  have hw0 : innerSolution v 1 0 1 = 2 * Real.sin (1 / 2) := by
    have := sub_eq_zero.mp hf1; simpa [f] using this
  have hw'0 : innerSolutionDeriv v 1 0 1 = Real.cos (1 / 2) := by
    have := sub_eq_zero.mp hg1; simpa [g] using this
  have ha_eq : innerBoundaryA v 1 = Real.sin (1 / 2) - Real.cos (1 / 2) := by
    rw [innerBoundaryA_def, hw0, hw'0]; ring
  have hb_eq : innerBoundaryB v 1 1 = 2 * Real.sin (1 / 2) := by
    rw [innerBoundaryB_def, hw0]; ring
  have hpi_gt_two : 2 < Real.pi := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.cos (fun x ↦ -Real.sin x)
      (half_pos Real.pi_pos) Real.continuous_cos.continuousOn
      (fun x _ ↦ Real.hasDerivAt_cos x)
    rw [Real.cos_pi_div_two, Real.cos_zero, sub_zero] at hslope
    norm_num at hslope
    have hsin_c : Real.sin c = 2 / Real.pi := by
      have h2 : (-1 : ℝ) / (Real.pi / 2) = -(2 / Real.pi) := by field_simp [Real.pi_pos.ne']
      linarith
    have hcos_pos : 0 < Real.cos c :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hc.1, Real.pi_pos], hc.2⟩
    have hsin_lt : Real.sin c < 1 := by
      nlinarith [Real.sin_sq_add_cos_sq c, sq_pos_of_pos hcos_pos]
    rwa [hsin_c, div_lt_one Real.pi_pos] at hsin_lt
  have hsin_pos : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
  have hsin_lt_cos : Real.sin (1 / 2) < Real.cos (1 / 2) := by
    have hlt : (1 / 2 : ℝ) < Real.pi / 4 := by linarith
    have h1 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith [Real.pi_pos]) hlt
    have h2 : Real.cos (Real.pi / 4) < Real.cos (1 / 2) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_pos]) hlt
    rw [Real.sin_pi_div_four] at h1
    rw [Real.cos_pi_div_four] at h2
    linarith
  have ha_neg : innerBoundaryA v 1 < 0 := by linarith
  have hb_pos : 0 < innerBoundaryB v 1 1 := by linarith
  have hcos_arctan :
      Real.cos (Real.arctan (innerBoundaryB v 1 1 / innerBoundaryA v 1)) =
        -innerBoundaryA v 1 / Real.sqrt (innerBoundaryA v 1 ^ 2 + innerBoundaryB v 1 1 ^ 2) := by
    rw [Real.cos_arctan]
    set a : ℝ := innerBoundaryA v 1
    set b : ℝ := innerBoundaryB v 1 1
    have hsq_eq : 1 + (b / a) ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 := by field_simp [ha_neg.ne]
    rw [hsq_eq, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, abs_of_neg ha_neg]
    have hR_ne : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
    field_simp [ha_neg.ne, hR_ne]
  refine ⟨ha_neg, hb_pos, hcos_arctan, ?_⟩
  rw [hcos_arctan]
  intro heq
  have hR_pos : 0 < Real.sqrt (innerBoundaryA v 1 ^ 2 + innerBoundaryB v 1 1 ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith)
  have hnum := (div_eq_div_iff hR_pos.ne' hR_pos.ne').mp heq
  linarith [mul_lt_mul_of_pos_right ha_neg hR_pos]

/-- Concrete square-well counterexample for Eqs. `\eqref{eq:homogeneousSolution}` and
`\eqref{eq:toBeSolved2}`: for $v \equiv -(1/2)^2$, $r_0 = 1$, and $\beta = 1$, using
$\alpha_{\mathrm{naive}} = \arctan(b/a)$ gives $a \cos \alpha_{\mathrm{naive}} +
b \sin \alpha_{\mathrm{naive}} = -\sqrt{a^2 + b^2} < 0$, reversing the sign of Eq.
`\eqref{eq:toBeSolved2}` relative to `\eqref{eq:vanishingDeterminant}`. -/
theorem arctan_phaseEq_sign_flip_counterexample :
    let v : ℝ → ℝ := fun _ ↦ -(1 / 2 : ℝ) ^ 2
    let r₀ : ℝ := 1
    let β : ℝ := 1
    let a : ℝ := innerBoundaryA v r₀
    let b : ℝ := innerBoundaryB v r₀ β
    let α_naive : ℝ := Real.arctan (b / a)
    let R : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    let lam_naive : ℕ → ℝ → ℝ := fun n η ↦
      (2 / r₀) * Real.exp ((efimovGammaPhase β - α_naive) / β) *
        Real.exp (-(n : ℝ) * Real.pi / β) * Real.exp (η / β)
    a * Real.cos α_naive + b * Real.sin α_naive = -R ∧
    0 < R ∧
    (∀ (n : ℕ) (η : ℝ),
      -a * Real.sin (efimovGammaPhase β - β * Real.log (lam_naive n η * r₀ / 2)) +
        b * Real.cos (efimovGammaPhase β - β * Real.log (lam_naive n η * r₀ / 2)) =
          -((-1 : ℝ) ^ n * R * Real.sin η)) ∧
    (∀ (n : ℕ) (η : ℝ),
      Real.sin η = (-1 : ℝ) ^ n / R * quantizationRemainder v r₀ β (lam_naive n η) →
      (vanishingDeterminantLHS v r₀ β (lam_naive n η) = 0 ↔
        quantizationRemainder v r₀ β (lam_naive n η) = 0)) := by
  dsimp only
  obtain ⟨ha_neg, _, hcos, _⟩ := arctan_ratio_sign_flip_counterexample
  set v : ℝ → ℝ := fun _ ↦ -(1 / 2 : ℝ) ^ 2
  set a : ℝ := innerBoundaryA v 1
  set b : ℝ := innerBoundaryB v 1 1
  set α_naive : ℝ := Real.arctan (b / a)
  set R : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  set lam_naive : ℕ → ℝ → ℝ := fun n η ↦
    (2 / (1 : ℝ)) * Real.exp ((efimovGammaPhase 1 - α_naive) / 1) *
      Real.exp (-(n : ℝ) * Real.pi / 1) * Real.exp (η / 1)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by nlinarith)
  have hR_sq : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hsin : Real.sin α_naive = -b / R := by
    have htan : Real.tan α_naive = b / a := Real.tan_arctan (b / a)
    rw [Real.tan_eq_sin_div_cos, hcos] at htan
    have hcos_ne : -a / R ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha_neg.ne) hR_pos.ne'
    have hsin' := (div_eq_iff hcos_ne).mp htan
    rw [hsin']; field_simp [ha_neg.ne, hR_pos.ne']
  have hdot : a * Real.cos α_naive + b * Real.sin α_naive = -R := by
    rw [hcos, hsin]; field_simp [hR_pos.ne']; linarith [hR_sq]
  have horth : -a * Real.sin α_naive + b * Real.cos α_naive = 0 := by
    rw [hcos, hsin]; field_simp [hR_pos.ne']; ring
  have htrig : ∀ (n : ℕ) (η : ℝ),
      -a * Real.sin (efimovGammaPhase 1 - 1 * Real.log (lam_naive n η * 1 / 2)) +
        b * Real.cos (efimovGammaPhase 1 - 1 * Real.log (lam_naive n η * 1 / 2)) =
          -((-1 : ℝ) ^ n * R * Real.sin η) := by
    intro n η
    have hprod : lam_naive n η * 1 / 2 =
        Real.exp (efimovGammaPhase 1 - α_naive - (n : ℝ) * Real.pi + η) := by
      dsimp [lam_naive]
      calc (2 / (1 : ℝ)) * Real.exp ((efimovGammaPhase 1 - α_naive) / 1) *
              Real.exp (-(n : ℝ) * Real.pi / 1) * Real.exp (η / 1) * 1 / 2
          = Real.exp ((efimovGammaPhase 1 - α_naive) / 1) *
              Real.exp (-(n : ℝ) * Real.pi / 1) * Real.exp (η / 1) := by ring
        _ = Real.exp (efimovGammaPhase 1 - α_naive - (n : ℝ) * Real.pi + η) := by
            simp only [div_one, ← Real.exp_add]; ring_nf
    have harg : efimovGammaPhase 1 - 1 * Real.log (lam_naive n η * 1 / 2) =
        α_naive + (n : ℝ) * Real.pi - η := by
      rw [hprod, Real.log_exp]; ring
    rw [harg, Real.sin_sub, Real.cos_sub, Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi]
    linear_combination (-1 : ℝ) ^ n * Real.cos η * horth + (-1 : ℝ) ^ n * Real.sin η * hdot
  refine ⟨hdot, hR_pos, htrig, ?_⟩
  intro n η hη
  change Real.sin η = (-1 : ℝ) ^ n / R * quantizationRemainder v 1 1 (lam_naive n η) at hη
  change vanishingDeterminantLHS v 1 1 (lam_naive n η) = 0 ↔
    quantizationRemainder v 1 1 (lam_naive n η) = 0
  have hlam_pos : 0 < lam_naive n η := by dsimp [lam_naive]; positivity
  rw [vanishingDeterminantLHS_eq_zero_iff zero_lt_one zero_lt_one hlam_pos, htrig n η, hη]
  have hsign_sq : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
    rw [← pow_two, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
  have hneg :
      -((-1 : ℝ) ^ n * R * ((-1 : ℝ) ^ n / R * quantizationRemainder v 1 1 (lam_naive n η))) =
        -quantizationRemainder v 1 1 (lam_naive n η) := by
    calc -((-1 : ℝ) ^ n * R * ((-1 : ℝ) ^ n / R * quantizationRemainder v 1 1 (lam_naive n η)))
        = -(((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (R / R) *
            quantizationRemainder v 1 1 (lam_naive n η)) := by ring
      _ = -quantizationRemainder v 1 1 (lam_naive n η) := by
          rw [hsign_sq, div_self hR_pos.ne']; ring
  rw [hneg]
  constructor <;> intro h <;> linarith


/-- Unperturbed asymptotic quantization sequence
$\lambda_n^0 = \frac{2}{r_0} \exp\big(\frac{\vartheta_\beta - \alpha}{\beta}\big)
e^{-n \pi / \beta}$ solving the homogeneous trigonometric equation
`-a sin(ϑ_β - β log(λ r₀ / 2)) + b cos(ϑ_β - β log(λ r₀ / 2)) = 0`
(Eq. `\eqref{eq:homogeneousSolution}`). -/
def homogeneousQuantizationSol (v : ℝ → ℝ) (r₀ β : ℝ) (n : ℕ) : ℝ :=
  (2 / r₀) * Real.exp ((efimovGammaPhase β - boundaryPhaseAngle v r₀ β) / β) *
    Real.exp (-(n : ℝ) * Real.pi / β)

/-- Unfolding formula for `homogeneousQuantizationSol`. -/
theorem homogeneousQuantizationSol_def (v : ℝ → ℝ) (r₀ β : ℝ) (n : ℕ) :
    homogeneousQuantizationSol v r₀ β n =
      (2 / r₀) * Real.exp ((efimovGammaPhase β - boundaryPhaseAngle v r₀ β) / β) *
        Real.exp (-(n : ℝ) * Real.pi / β) := rfl

/-- Positivity $\lambda_n^0 > 0$ for all $n \in \mathbb{N}$ whenever $r_0 > 0$. -/
theorem homogeneousQuantizationSol_pos (v : ℝ → ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) (β : ℝ) (n : ℕ) :
    0 < homogeneousQuantizationSol v r₀ β n := by
  rw [homogeneousQuantizationSol_def]; positivity

/-- Geometric convergence $\lambda_n^0 \to 0$ as $n \to \infty$ for $\beta > 0$ and $r_0 > 0$. -/
theorem tendsto_homogeneousQuantizationSol_atTop (v : ℝ → ℝ) {r₀ β : ℝ}
    (_hr₀ : 0 < r₀) (hβ : 0 < β) :
    Tendsto (homogeneousQuantizationSol v r₀ β) atTop (𝓝 0) := by
  set C : ℝ := (2 / r₀) * Real.exp ((efimovGammaPhase β - boundaryPhaseAngle v r₀ β) / β)
  have harg : Tendsto (fun n : ℕ ↦ -(n : ℝ) * Real.pi / β) atTop atBot := by
    have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.pi / β)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (div_pos Real.pi_pos hβ)
    exact (tendsto_neg_atTop_atBot.comp hmul).congr fun n ↦ by dsimp; ring
  have h0 : Tendsto (fun n : ℕ ↦ C * Real.exp (-(n : ℝ) * Real.pi / β)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul C
  exact h0.congr fun n ↦ by simp [homogeneousQuantizationSol_def, C]

private lemma efimovGammaPhase_sub_beta_log_homogeneous (v : ℝ → ℝ) {r₀ β : ℝ}
    (hr₀ : 0 < r₀) (hβ : 0 < β) (n : ℕ) :
    efimovGammaPhase β - β * Real.log (homogeneousQuantizationSol v r₀ β n * r₀ / 2) =
      boundaryPhaseAngle v r₀ β + (n : ℝ) * Real.pi := by
  have hprod : homogeneousQuantizationSol v r₀ β n * r₀ / 2 =
      Real.exp ((efimovGammaPhase β - boundaryPhaseAngle v r₀ β - (n : ℝ) * Real.pi) / β) := by
    rw [homogeneousQuantizationSol_def]
    calc (2 / r₀) * Real.exp ((efimovGammaPhase β - boundaryPhaseAngle v r₀ β) / β) *
            Real.exp (-(n : ℝ) * Real.pi / β) * r₀ / 2
        = ((2 / r₀) * r₀ / 2) * (Real.exp ((efimovGammaPhase β - boundaryPhaseAngle v r₀ β) / β) *
            Real.exp (-(n : ℝ) * Real.pi / β)) := by ring
      _ = Real.exp ((efimovGammaPhase β - boundaryPhaseAngle v r₀ β - (n : ℝ) * Real.pi) / β) := by
          have hcancel : (2 / r₀) * r₀ / 2 = 1 := by field_simp [hr₀.ne']
          rw [hcancel, one_mul, ← Real.exp_add]
          congr 1; ring
  rw [hprod, Real.log_exp]; field_simp [hβ.ne']; ring

/-- Verification that $\lambda_n^0$ solves the unperturbed homogeneous quantization equation
`-a sin(ϑ_β - β log(λ_n^0 r₀ / 2)) + b cos(ϑ_β - β log(λ_n^0 r₀ / 2)) = 0`
(Eq. `\eqref{eq:homogeneousEquation}`). -/
theorem homogeneousQuantizationSol_solves_unperturbed {v : ℝ → ℝ} {r₀ β : ℝ}
    (hr₀ : 0 < r₀) (hβ : 0 < β) (hv : ContinuousOn v (Icc 0 r₀)) (n : ℕ) :
    -innerBoundaryA v r₀ *
        Real.sin (efimovGammaPhase β -
          β * Real.log (homogeneousQuantizationSol v r₀ β n * r₀ / 2)) +
      innerBoundaryB v r₀ β *
        Real.cos (efimovGammaPhase β -
          β * Real.log (homogeneousQuantizationSol v r₀ β n * r₀ / 2)) = 0 := by
  have hpos := innerBoundaryA_sq_add_innerBoundaryB_sq_pos hr₀ hβ hv
  rw [efimovGammaPhase_sub_beta_log_homogeneous v hr₀ hβ n,
    Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi]
  linear_combination (-1 : ℝ) ^ n * (innerBoundaryA_mul_cos_add_sin hpos).2

/-! ### Nonhomogeneous Phase Equation and Proposition 3.1 -/

/-- Nonhomogeneous trigonometric phase equation
$\sin \eta = \frac{(-1)^n}{\sqrt{a^2 + b^2}} F_{r_0}(\lambda_n^0 e^{\eta / \beta})$
for the phase correction $\eta \in (-\pi/2, \pi/2)$ (Eq. `\eqref{eq:toBeSolved2}`). -/
def nonhomogeneousPhaseEq (v : ℝ → ℝ) (r₀ β : ℝ) (n : ℕ) (η : ℝ) : Prop :=
  Real.sin η =
    (-1 : ℝ) ^ n / Real.sqrt (innerBoundaryA v r₀ ^ 2 + innerBoundaryB v r₀ β ^ 2) *
      quantizationRemainder v r₀ β (homogeneousQuantizationSol v r₀ β n * Real.exp (η / β))

/-- Unfolding characterization of `nonhomogeneousPhaseEq`. -/
theorem nonhomogeneousPhaseEq_iff (v : ℝ → ℝ) (r₀ β : ℝ) (n : ℕ) (η : ℝ) :
    nonhomogeneousPhaseEq v r₀ β n η ↔
      Real.sin η =
        (-1 : ℝ) ^ n / Real.sqrt (innerBoundaryA v r₀ ^ 2 + innerBoundaryB v r₀ β ^ 2) *
          quantizationRemainder v r₀ β (homogeneousQuantizationSol v r₀ β n * Real.exp (η / β)) :=
  Iff.rfl

private lemma abs_le_pi_div_six_of_abs_sin_le_half {η : ℝ}
    (hIoo : η ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) (hsin : |Real.sin η| ≤ 1 / 2) :
    η ∈ Icc (-Real.pi / 6) (Real.pi / 6) := by
  rw [abs_le] at hsin
  refine ⟨?_, ?_⟩
  · by_contra hlt; push Not at hlt
    have h1 := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [hIoo.1]) (by linarith [Real.pi_pos]) hlt
    rw [show -Real.pi / 6 = -(Real.pi / 6) by ring, Real.sin_neg, Real.sin_pi_div_six] at h1
    linarith [hsin.1]
  · by_contra hgt; push Not at hgt
    have h1 := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [hIoo.2]) hgt
    rw [Real.sin_pi_div_six] at h1
    linarith [hsin.2]

private lemma phase_angle_perturbed (v : ℝ → ℝ) {r₀ β : ℝ}
    (hr₀ : 0 < r₀) (hβ : 0 < β) (n : ℕ) (η : ℝ) :
    efimovGammaPhase β -
        β * Real.log (homogeneousQuantizationSol v r₀ β n * Real.exp (η / β) * r₀ / 2) =
      boundaryPhaseAngle v r₀ β + (n : ℝ) * Real.pi - η := by
  have hlam₀_pos := homogeneousQuantizationSol_pos v hr₀ β n
  have hexp_pos := Real.exp_pos (η / β)
  have hsplit : homogeneousQuantizationSol v r₀ β n * Real.exp (η / β) * r₀ / 2 =
      (homogeneousQuantizationSol v r₀ β n * r₀ / 2) * Real.exp (η / β) := by ring
  rw [hsplit, Real.log_mul (by positivity) hexp_pos.ne', Real.log_exp]
  linear_combination efimovGammaPhase_sub_beta_log_homogeneous v hr₀ hβ n -
    mul_div_cancel₀ η hβ.ne'

/-- **Proposition 3.1**: for $\beta > 0$, $r_0 > 0$, and
$v \in C^0([0, r_0])$, there exist $n_0 \in \mathbb{N}$ and $\eta : \mathbb{N} \to \mathbb{R}$
such that for all $n \ge n_0$:
1. $\eta_n \in (-\pi/2, \pi/2)$ solves the nonhomogeneous phase equation
   `\eqref{eq:toBeSolved2}`,
2. $\eta_n$ is the unique solution in $(-\pi/2, \pi/2)$,
3. $\lim_{n \to \infty} \eta_n = 0$, and
4. $\lambda_n = \lambda_n^0 e^{\eta_n / \beta} > 0$ solves the secular determinant equation
   `\eqref{eq:vanishingDeterminant}`. -/
theorem prop_nonhomogeneousSolutions {v : ℝ → ℝ} {r₀ β : ℝ}
    (hβ : 0 < β) (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) :
    ∃ (n₀ : ℕ) (η : ℕ → ℝ),
      (∀ n ≥ n₀, η n ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) ∧
      (∀ n ≥ n₀, nonhomogeneousPhaseEq v r₀ β n (η n)) ∧
      (∀ n ≥ n₀, ∀ η' ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
        nonhomogeneousPhaseEq v r₀ β n η' → η' = η n) ∧
      Tendsto η atTop (𝓝 0) ∧
      (∀ n ≥ n₀,
        let lam := homogeneousQuantizationSol v r₀ β n * Real.exp (η n / β)
        0 < lam ∧ vanishingDeterminantLHS v r₀ β lam = 0) := by
  have hab_pos := innerBoundaryA_sq_add_innerBoundaryB_sq_pos hr₀ hβ hv
  set R : ℝ := Real.sqrt (innerBoundaryA v r₀ ^ 2 + innerBoundaryB v r₀ β ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hab_pos
  obtain ⟨δ₁, hδ₁, C₁, _, hF_bound⟩ := exists_quantizationRemainder_bound hr₀ hβ hv
  obtain ⟨δ₂, hδ₂, C₂, _, hdF_bound⟩ := exists_deriv_quantizationRemainder_bound hr₀ hβ hv
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set E_max : ℝ := Real.exp (Real.pi / (2 * β))
  set K₁ : ℝ := C₁ * E_max / R
  set K₂ : ℝ := C₂ * E_max / (R * β)
  have hlim0 := tendsto_homogeneousQuantizationSol_atTop v hr₀ hβ
  have hev_δ : ∀ᶠ n : ℕ in atTop, homogeneousQuantizationSol v r₀ β n * E_max ≤ δ :=
    (by simpa using hlim0.mul_const E_max :
      Tendsto (fun n ↦ homogeneousQuantizationSol v r₀ β n * E_max) atTop (𝓝 0)).eventually
      (Iic_mem_nhds hδ)
  have hev_K₁ : ∀ᶠ n : ℕ in atTop, K₁ * homogeneousQuantizationSol v r₀ β n ≤ 1 / 2 :=
    (by simpa using hlim0.const_mul K₁ :
      Tendsto (fun n ↦ K₁ * homogeneousQuantizationSol v r₀ β n) atTop (𝓝 0)).eventually
      (Iic_mem_nhds (by norm_num))
  have hev_K₂ : ∀ᶠ n : ℕ in atTop, K₂ * homogeneousQuantizationSol v r₀ β n ≤ 1 / 4 :=
    (by simpa using hlim0.const_mul K₂ :
      Tendsto (fun n ↦ K₂ * homogeneousQuantizationSol v r₀ β n) atTop (𝓝 0)).eventually
      (Iic_mem_nhds (by norm_num))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hev_δ.and (hev_K₁.and hev_K₂))
  let g : ℕ → ℝ → ℝ := fun n t ↦
    (-1 : ℝ) ^ n / R *
      quantizationRemainder v r₀ β (homogeneousQuantizationSol v r₀ β n * Real.exp (t / β))
  let f : ℕ → ℝ → ℝ := fun n t ↦ Real.sin t - g n t
  have hexp_le_max : ∀ {t : ℝ}, t ≤ Real.pi / 2 → Real.exp (t / β) ≤ E_max := fun {t} ht ↦
    Real.exp_le_exp.mpr (by
      have hdiv : t / β ≤ (Real.pi / 2) / β := div_le_div_of_nonneg_right ht hβ.le
      have heq : (Real.pi / 2) / β = Real.pi / (2 * β) := by ring
      linarith)
  have hlam_Ioc : ∀ n ≥ n₀, ∀ t ∈ Icc (-Real.pi / 2) (Real.pi / 2),
      homogeneousQuantizationSol v r₀ β n * Real.exp (t / β) ∈ Ioc 0 δ := by
    intro n hn t ht
    have hlam₀_pos := homogeneousQuantizationSol_pos v hr₀ β n
    refine ⟨mul_pos hlam₀_pos (Real.exp_pos _), ?_⟩
    exact (mul_le_mul_of_nonneg_left (hexp_le_max ht.2) hlam₀_pos.le).trans (hn₀ n hn).1
  have hg_bound : ∀ n ≥ n₀, ∀ t ∈ Icc (-Real.pi / 2) (Real.pi / 2),
      |g n t| ≤ K₁ * homogeneousQuantizationSol v r₀ β n := by
    intro n hn t ht
    have hl := hlam_Ioc n hn t ht
    have hl₁ : homogeneousQuantizationSol v r₀ β n * Real.exp (t / β) ∈ Ioc 0 δ₁ :=
      ⟨hl.1, hl.2.trans (min_le_left _ _)⟩
    have hlam₀_pos := homogeneousQuantizationSol_pos v hr₀ β n
    have hexp_le := hexp_le_max ht.2
    dsimp [g]
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hR_pos]
    calc (1 / R) *
          |quantizationRemainder v r₀ β (homogeneousQuantizationSol v r₀ β n * Real.exp (t / β))|
        ≤ (1 / R) * (C₁ * (homogeneousQuantizationSol v r₀ β n * Real.exp (t / β))) :=
          mul_le_mul_of_nonneg_left (hF_bound _ hl₁) (by positivity)
      _ ≤ (1 / R) * (C₁ * (homogeneousQuantizationSol v r₀ β n * E_max)) := by gcongr
      _ = K₁ * homogeneousQuantizationSol v r₀ β n := by dsimp [K₁]; ring
  have hg_deriv : ∀ n ≥ n₀, ∀ t ∈ Icc (-Real.pi / 2) (Real.pi / 2),
      DifferentiableAt ℝ (g n) t ∧ |deriv (g n) t| ≤ K₂ * homogeneousQuantizationSol v r₀ β n := by
    intro n hn t ht
    have hl := hlam_Ioc n hn t ht
    have hl₂ : homogeneousQuantizationSol v r₀ β n * Real.exp (t / β) ∈ Ioc 0 δ₂ :=
      ⟨hl.1, hl.2.trans (min_le_right _ _)⟩
    obtain ⟨hF_diff, hdF_le⟩ := hdF_bound _ hl₂
    have hlam₀_pos := homogeneousQuantizationSol_pos v hr₀ β n
    have hexp_le := hexp_le_max ht.2
    set lam_t : ℝ := homogeneousQuantizationSol v r₀ β n * Real.exp (t / β)
    have hinner : HasDerivAt (fun s : ℝ ↦ homogeneousQuantizationSol v r₀ β n * Real.exp (s / β))
        (lam_t / β) t := by
      have hdiv : HasDerivAt (fun s : ℝ ↦ s / β) (1 / β) t := by
        simpa using (hasDerivAt_id t).div_const β
      have h1 : HasDerivAt (fun s : ℝ ↦ homogeneousQuantizationSol v r₀ β n * Real.exp (s / β))
          (homogeneousQuantizationSol v r₀ β n * (Real.exp (t / β) * (1 / β))) t :=
        hdiv.exp.const_mul (homogeneousQuantizationSol v r₀ β n)
      exact h1.congr_deriv (by dsimp [lam_t]; ring)
    have hcomp : HasDerivAt (g n)
        (((-1 : ℝ) ^ n / R) * (deriv (quantizationRemainder v r₀ β) lam_t * (lam_t / β))) t :=
      (hF_diff.hasDerivAt.comp t hinner).const_mul ((-1 : ℝ) ^ n / R)
    refine ⟨hcomp.differentiableAt, ?_⟩
    rw [hcomp.deriv, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos hR_pos, abs_div, abs_of_pos hl.1, abs_of_pos hβ]
    calc (1 / R) * (|deriv (quantizationRemainder v r₀ β) lam_t| * (lam_t / β))
        ≤ (1 / R) * (C₂ * (lam_t / β)) := by gcongr
      _ ≤ (1 / R) * (C₂ * (homogeneousQuantizationSol v r₀ β n * E_max / β)) := by
          dsimp [lam_t]; gcongr
      _ = K₂ * homogeneousQuantizationSol v r₀ β n := by dsimp [K₂]; ring
  have hf_cont : ∀ n ≥ n₀, ContinuousOn (f n) (Icc (-Real.pi / 6) (Real.pi / 6)) := fun n hn ↦
    Real.continuous_sin.continuousOn.sub fun t ht ↦
      (hg_deriv n hn t ⟨by linarith [ht.1, Real.pi_pos],
        by linarith [ht.2, Real.pi_pos]⟩).1.continuousAt.continuousWithinAt
  have hf_mono : ∀ n ≥ n₀, StrictMonoOn (f n) (Icc (-Real.pi / 6) (Real.pi / 6)) := by
    intro n hn
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hf_cont n hn) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    obtain ⟨hg_diff, hdg_le⟩ := hg_deriv n hn t ⟨by linarith [ht.1, Real.pi_pos],
      by linarith [ht.2, Real.pi_pos]⟩
    have hfd : HasDerivAt (f n) (Real.cos t - deriv (g n) t) t :=
      (Real.hasDerivAt_sin t).sub hg_diff.hasDerivAt
    rw [hfd.deriv]
    have hcos_ge : Real.sqrt 3 / 2 ≤ Real.cos t := by
      have h1 : Real.cos (Real.pi / 6) ≤ Real.cos t := by
        rcases le_total 0 t with ht0 | ht0
        · exact Real.cos_le_cos_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos]) ht.2.le
        · rw [← Real.cos_neg t]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr ht0)
            (by linarith [Real.pi_pos]) (by linarith [ht.1])
      rwa [Real.cos_pi_div_six] at h1
    have hsqrt3 : 1 / 2 < Real.sqrt 3 / 2 := by
      have : (1 : ℝ) < Real.sqrt 3 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      linarith
    have hdg_half : deriv (g n) t ≤ 1 / 4 := (le_abs_self _).trans (hdg_le.trans (hn₀ n hn).2.2)
    linarith
  have hex : ∀ n ≥ n₀, ∃ t ∈ Icc (-Real.pi / 6) (Real.pi / 6), f n t = 0 := by
    intro n hn
    have h1 : -Real.pi / 6 ∈ Icc (-Real.pi / 2) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h2 : Real.pi / 6 ∈ Icc (-Real.pi / 2) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hg1 := abs_le.mp ((hg_bound n hn (-Real.pi / 6) h1).trans (hn₀ n hn).2.1)
    have hg2 := abs_le.mp ((hg_bound n hn (Real.pi / 6) h2).trans (hn₀ n hn).2.1)
    have hsin_neg : Real.sin (-Real.pi / 6) = -(1 / 2) := by
      rw [show -Real.pi / 6 = -(Real.pi / 6) by ring, Real.sin_neg, Real.sin_pi_div_six]
    exact intermediate_value_Icc (by linarith [Real.pi_pos]) (hf_cont n hn)
      ⟨by dsimp [f]; linarith [hsin_neg, hg1.1],
       by dsimp [f]; linarith [Real.sin_pi_div_six, hg2.2]⟩
  choose η_raw hη_raw_mem hη_raw_eq using hex
  let η : ℕ → ℝ := fun n ↦ if hn : n ≥ n₀ then η_raw n hn else 0
  have hη_Icc : ∀ n ≥ n₀, η n ∈ Icc (-Real.pi / 6) (Real.pi / 6) := fun n hn ↦ by
    simpa [η, hn] using hη_raw_mem n hn
  have hη_Ioo : ∀ n ≥ n₀, η n ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := fun n hn ↦
    ⟨by linarith [(hη_Icc n hn).1, Real.pi_pos], by linarith [(hη_Icc n hn).2, Real.pi_pos]⟩
  have hη_eq : ∀ n ≥ n₀, nonhomogeneousPhaseEq v r₀ β n (η n) := fun n hn ↦ by
    rw [nonhomogeneousPhaseEq_iff]
    exact sub_eq_zero.mp (by simpa [η, hn] using hη_raw_eq n hn)
  have hη_uniq : ∀ n ≥ n₀, ∀ η' ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
      nonhomogeneousPhaseEq v r₀ β n η' → η' = η n := by
    intro n hn η' hη'Ioo hη'eq
    have hsin_le : |Real.sin η'| ≤ 1 / 2 := by
      rw [nonhomogeneousPhaseEq_iff] at hη'eq; rw [hη'eq]
      exact (hg_bound n hn η' ⟨hη'Ioo.1.le, hη'Ioo.2.le⟩).trans (hn₀ n hn).2.1
    have h1 : Real.sin η' = g n η' := hη'eq
    have h2 : Real.sin (η n) = g n (η n) := hη_eq n hn
    have hf0 : f n η' = f n (η n) := by
      change Real.sin η' - g n η' = Real.sin (η n) - g n (η n); rw [h1, h2]; simp
    exact (hf_mono n hn).injOn (abs_le_pi_div_six_of_abs_sin_le_half hη'Ioo hsin_le)
      (hη_Icc n hn) hf0
  have hη_tendsto : Tendsto η atTop (𝓝 0) := by
    have hsin_tendsto : Tendsto (fun n : ℕ ↦ Real.sin (η n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hlim0.const_mul K₁)
      filter_upwards [eventually_ge_atTop n₀] with n hn
      rw [Real.norm_eq_abs, hη_eq n hn]
      have hIcc := hη_Icc n hn
      exact hg_bound n hn (η n)
        ⟨by linarith [hIcc.1, Real.pi_pos], by linarith [hIcc.2, Real.pi_pos]⟩
    have harcsin : Tendsto (fun n : ℕ ↦ Real.arcsin (Real.sin (η n))) atTop (𝓝 0) := by
      have hcomp := Real.continuous_arcsin.continuousAt.tendsto.comp hsin_tendsto
      rwa [Real.arcsin_zero] at hcomp
    refine harcsin.congr' ?_
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hIcc := hη_Icc n hn
    exact Real.arcsin_sin (by linarith [hIcc.1, Real.pi_pos]) (by linarith [hIcc.2, Real.pi_pos])
  refine ⟨n₀, η, hη_Ioo, hη_eq, hη_uniq, hη_tendsto, fun n hn ↦ ?_⟩
  dsimp only
  set lam : ℝ := homogeneousQuantizationSol v r₀ β n * Real.exp (η n / β)
  have hlam_pos : 0 < lam := mul_pos (homogeneousQuantizationSol_pos v hr₀ β n) (Real.exp_pos _)
  refine ⟨hlam_pos, ?_⟩
  rw [vanishingDeterminantLHS_eq_zero_iff hβ hr₀ hlam_pos,
    phase_angle_perturbed v hr₀ hβ n (η n)]
  set α : ℝ := boundaryPhaseAngle v r₀ β
  have hsin_exp : Real.sin (α + (n : ℝ) * Real.pi - η n) =
      (-1 : ℝ) ^ n * (Real.sin α * Real.cos (η n) - Real.cos α * Real.sin (η n)) := by
    rw [Real.sin_sub, Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi]; ring
  have hcos_exp : Real.cos (α + (n : ℝ) * Real.pi - η n) =
      (-1 : ℝ) ^ n * (Real.cos α * Real.cos (η n) + Real.sin α * Real.sin (η n)) := by
    rw [Real.cos_sub, Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi]; ring
  rw [hsin_exp, hcos_exp]
  obtain ⟨hdot, horth⟩ := innerBoundaryA_mul_cos_add_sin hab_pos
  have hcomb : -innerBoundaryA v r₀ *
        ((-1 : ℝ) ^ n * (Real.sin α * Real.cos (η n) - Real.cos α * Real.sin (η n))) +
      innerBoundaryB v r₀ β *
        ((-1 : ℝ) ^ n * (Real.cos α * Real.cos (η n) + Real.sin α * Real.sin (η n))) =
      (-1 : ℝ) ^ n * (R * Real.sin (η n)) := by
    dsimp [R, α]
    linear_combination (-1 : ℝ) ^ n * Real.cos (η n) * horth +
      (-1 : ℝ) ^ n * Real.sin (η n) * hdot
  rw [hcomb, hη_eq n hn]
  have hsign_sq : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
    rw [← pow_two, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
  calc (-1 : ℝ) ^ n * (R * ((-1 : ℝ) ^ n / R * quantizationRemainder v r₀ β lam))
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (R / R) * quantizationRemainder v r₀ β lam := by ring
    _ = quantizationRemainder v r₀ β lam := by rw [hsign_sq, div_self hR_pos.ne']; ring


end Papers.arxiv_2601_20762

end
