module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yekini Shehu, "The sharp step-size constant for
one-call reflection splittings on monotone inclusions", arXiv:2609.18373 (v1),
https://arxiv.org/abs/2609.18373. Original paper copyright (c) 2026 Yekini Shehu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Optimization.MonotoneOperator.ReflectedSplitting
public import Papers.arxiv_2609_18373.PlaneOperators

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sharp Step-Size Constant and Skew-Rotation Stability Curve for Reflection Splittings

This module formalizes Section 1 of Yekini Shehu, *"The sharp step-size constant for one-call
reflection splittings on monotone inclusions"* (`arXiv:2609.18373v1`), establishing the sharpness
of the Malitsky–Tam step-size bound $\lambda < \frac{1}{2L}$ for forward-reflected-backward (FRB)
and reflected-forward-backward (RFB) splittings over all real Hilbert spaces, together with the
exact stability threshold $\lambda^\star(\gamma) = \frac{1}{\sqrt{(1 + \gamma)(3 - \gamma)}}$ for
the planar skew-rotation family $A = \gamma J$, $B = J$ ($\gamma \ge 0$):

1. **Planar skew-rotation complex recurrence bridge**:
   exact coincidence of RFB and FRB on $A = b_A J$, $B = b_B J$ on `EuclideanSpace ℝ (Fin 2)` and
   conjugacy under `planeComplexEquiv` to `Complex.twoStepRec`.
2. **Sharpness of the uniform step-size constant $\frac{1}{2L}$**:
   explicit characteristic root branches `matchedSkewRoot1` and `matchedSkewRoot2` of
   $(1 + i\mu) r^2 - (1 - 2i\mu) r - i\mu = 0$ for $\mu \ge \frac{1}{2}$, boundary evaluations
   $r_1(\frac{1}{2}) = -i$ and $r_2(\frac{1}{2}) = \frac{2 - i}{5}$, transversal crossing
   derivative $\frac{d}{d\mu}\|r_1(\mu)\|^2\big|_{\mu = 1/2} = 4$, generic non-convergence for
   $\lambda \ge \frac{1}{2L}$ and geometric norm divergence for $\lambda > \frac{1}{2L}$ on
   $A = L J$, $B = L J$, and exact characterization
   `IsUniformFRBStepConstant L lamBar ↔ lamBar ≤ 1 / (2 * L)` (with supremum $\frac{1}{2L}$ and
   matching RFB upper bound) across all real Hilbert spaces.
3. **Exact threshold curve $\lambda^\star(\gamma)$ for $A = \gamma J$, $B = J$ ($\gamma \ge 0$)**:
   Schur–Cohn Bezoutian factorization
   $\Delta_{\mathrm{SC}} = \lambda^2 (1 + \gamma)^2 (1 - (1 + \gamma)(3 - \gamma)\lambda^2)$,
   universal convergence to $0$ for $0 < \lambda < \lambda^\star(\gamma)$ (including all
   $\lambda > 0$ when $\gamma \ge 3$), generic geometric divergence for
   $\lambda > \lambda^\star(\gamma)$, boundary unit-circle oscillation at
   $\lambda = \lambda^\star(\gamma)$ for $0 \le \gamma < 3$, and exact special values
   $\lambda^\star(0) = \lambda^\star(2) = \frac{1}{\sqrt{3}}$ and unique global minimum
   $\inf_{\gamma \ge 0} \lambda^\star(\gamma) = \lambda^\star(1) = \frac{1}{2}$.

## Main declarations

- Planar complex recurrence bridge: `rfbStateStep_smul_planeRotJ_eq_frbStateStep`,
  `rfbIter_smul_planeRotJ_eq_frbIter`, `planeComplexEquiv_frbIter_smul_planeRotJ`,
  `planeComplexEquiv_rfbIter_smul_planeRotJ`.
- Matched-skew spectral branches & sharpness: `matchedSkewRoot1`, `matchedSkewRoot2`,
  `norm_matchedSkewRoot1_sq`, `norm_matchedSkewRoot2_sq`, `matchedSkewRoot1_half`,
  `matchedSkewRoot2_half`, `norm_matchedSkewRoot1_half`, `norm_matchedSkewRoot2_half`,
  `inv_sqrt_five_lt_one`, `deriv_norm_matchedSkewRoot1_sq_half`,
  `matchedSkewRoot1_add_matchedSkewRoot2`, `matchedSkewRoot1_mul_matchedSkewRoot2`,
  `matchedSkew_quadratic_factor`, `matchedSkewRoot1_ne_matchedSkewRoot2`,
  `one_le_norm_matchedSkewRoot1`, `one_lt_norm_matchedSkewRoot1`, `norm_matchedSkewRoot2_lt_one`,
  `matchedSkewRoot1_ne_one`, `matchedSkewRoot2_ne_one`, `matchedSkew_instance_props`,
  `matchedSkew_not_converge_of_ge_inv_two_mul`, `matchedSkew_geom_diverge_of_gt_inv_two_mul`.
- Uniform step-size constant over all real Hilbert spaces: `IsUniformFRBStepConstant`,
  `IsUniformRFBStepConstant`, `isUniformFRBStepConstant_iff`, `sSup_isUniformFRBStepConstant`,
  `le_inv_two_mul_of_isUniformRFBStepConstant`, `not_isUniformRFBStepConstant_of_gt`.
- Skew-rotation threshold curve: `skewRotThreshold`, `skewRotThreshold_of_lt_three`,
  `skewRotThreshold_of_three_le`, `schurCohnBezoutian_skewRot`,
  `zeroSet_opAdd_skewRot_eq_singleton_zero`, `tendsto_frbIter_skewRot_zero_of_lt`,
  `tendsto_rfbIter_skewRot_zero_of_lt`, `geom_diverge_frbIter_skewRot_of_gt`,
  `skewRotBoundaryRoot1`, `not_converge_frbIter_skewRot_at_threshold`,
  `skewRotThreshold_zero`, `skewRotThreshold_one`, `skewRotThreshold_two`,
  `half_le_skewRotThreshold`, `skewRotThreshold_eq_half_iff`, `sInf_skewRotThreshold_Ici`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.18373v1`, Section 1):
- `\eqref{eq:frb}`, `\eqref{eq:rfb}`, `\eqref{eq:char}`:
  `rfbStateStep_smul_planeRotJ_eq_frbStateStep`, `rfbIter_smul_planeRotJ_eq_frbIter`,
  `planeComplexEquiv_frbIter_smul_planeRotJ`, `planeComplexEquiv_rfbIter_smul_planeRotJ`.
- `\label{thm:main}`: `matchedSkewRoot1`, `matchedSkewRoot2`, `matchedSkewRoot1_half`,
  `matchedSkewRoot2_half`, `norm_matchedSkewRoot1_half`, `norm_matchedSkewRoot2_half`,
  `inv_sqrt_five_lt_one`, `deriv_norm_matchedSkewRoot1_sq_half`, `matchedSkew_instance_props`,
  `matchedSkew_not_converge_of_ge_inv_two_mul`, `matchedSkew_geom_diverge_of_gt_inv_two_mul`,
  `IsUniformFRBStepConstant`, `IsUniformRFBStepConstant`, `isUniformFRBStepConstant_iff`,
  `sSup_isUniformFRBStepConstant`, `le_inv_two_mul_of_isUniformRFBStepConstant`,
  `not_isUniformRFBStepConstant_of_gt`.
- `\eqref{eq:curve}`, `\label{thm:curve}`: `skewRotThreshold`, `schurCohnBezoutian_skewRot`,
  `zeroSet_opAdd_skewRot_eq_singleton_zero`, `tendsto_frbIter_skewRot_zero_of_lt`,
  `tendsto_rfbIter_skewRot_zero_of_lt`, `geom_diverge_frbIter_skewRot_of_gt`,
  `skewRotBoundaryRoot1`, `not_converge_frbIter_skewRot_at_threshold`, `skewRotThreshold_zero`,
  `skewRotThreshold_one`, `skewRotThreshold_two`, `half_le_skewRotThreshold`,
  `skewRotThreshold_eq_half_iff`, `sInf_skewRotThreshold_Ici`.

-/

@[expose] public section

open Filter MonotoneOperator Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2609_18373

/-! ### 1. Planar Skew-Rotation Complex Recurrence Bridge -/

section PlanarBridge

/-- On planar skew-rotations $A = b_A J$, $B = b_B J$, the RFB and FRB state-space step operators
coincide identically. -/
theorem rfbStateStep_smul_planeRotJ_eq_frbStateStep (bA bB lam : ℝ) :
    rfbStateStep (ofFun ⇑(bA • planeRotJ)) ⇑(bB • planeRotJ) lam =
      frbStateStep (ofFun ⇑(bA • planeRotJ)) ⇑(bB • planeRotJ) lam :=
  rfbStateStep_eq_frbStateStep_continuousLinearMap (ofFun ⇑(bA • planeRotJ)) (bB • planeRotJ) lam

/-- On planar skew-rotations $A = b_A J$, $B = b_B J$, the RFB and FRB iterate sequences coincide
for all initial pairs `(x₀, xPrev)` and step sizes `lam`. -/
theorem rfbIter_smul_planeRotJ_eq_frbIter (bA bB lam : ℝ)
    (x₀ xPrev : EuclideanSpace ℝ (Fin 2)) :
    rfbIter (ofFun ⇑(bA • planeRotJ)) ⇑(bB • planeRotJ) lam x₀ xPrev =
      frbIter (ofFun ⇑(bA • planeRotJ)) ⇑(bB • planeRotJ) lam x₀ xPrev := by
  funext k
  exact rfbIter_eq_frbIter_continuousLinearMap
    (ofFun ⇑(bA • planeRotJ)) (bB • planeRotJ) lam x₀ xPrev k

private lemma planeComplexEquiv_frbStateStep_smul_planeRotJ (bA bB : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    let α : ℂ := (1 - 2 * Complex.I * (lam * bB : ℂ)) / (1 + Complex.I * (lam * bA : ℂ))
    let β : ℂ := (Complex.I * (lam * bB : ℂ)) / (1 + Complex.I * (lam * bA : ℂ))
    (planeComplexEquiv ((frbStateStep (ofFun ⇑(bA • planeRotJ)) ⇑(bB • planeRotJ) lam p).1),
      planeComplexEquiv ((frbStateStep (ofFun ⇑(bA • planeRotJ)) ⇑(bB • planeRotJ) lam p).2)) =
      Complex.twoStepState α β (planeComplexEquiv p.1, planeComplexEquiv p.2) := by
  ext
  · rw [frbStateStep_apply, Complex.twoStepState_apply]
    dsimp only
    rw [FunLike.coe_smul, planeComplexEquiv_resolvent_smul_planeRotJ bA hlam]
    simp only [FunLike.coe_smul, Pi.smul_apply, map_add, map_sub, map_smul,
      planeComplexEquiv_planeRotJ, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  · rfl

/-- **Planar skew-rotation complex recurrence formula for FRB**: for $b_A, b_B \in \mathbb{R}$ and
$\lambda > 0$, `planeComplexEquiv` conjugates `frbIter (ofFun ⇑(bA • planeRotJ)) ⇑(bB • planeRotJ)`
to `Complex.twoStepRec` with coefficients
$\alpha = \frac{1 - 2 i \lambda b_B}{1 + i \lambda b_A}$ and
$\beta = \frac{i \lambda b_B}{1 + i \lambda b_A}$. -/
theorem planeComplexEquiv_frbIter_smul_planeRotJ (bA bB : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x₀ xPrev : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    planeComplexEquiv
        (frbIter (ofFun ⇑(bA • planeRotJ)) ⇑(bB • planeRotJ) lam x₀ xPrev k) =
      Complex.twoStepRec
        ((1 - 2 * Complex.I * (lam * bB : ℂ)) / (1 + Complex.I * (lam * bA : ℂ)))
        ((Complex.I * (lam * bB : ℂ)) / (1 + Complex.I * (lam * bA : ℂ)))
        (planeComplexEquiv x₀) (planeComplexEquiv xPrev) k := by
  let α : ℂ := (1 - 2 * Complex.I * (lam * bB : ℂ)) / (1 + Complex.I * (lam * bA : ℂ))
  let β : ℂ := (Complex.I * (lam * bB : ℂ)) / (1 + Complex.I * (lam * bA : ℂ))
  let Φ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℂ × ℂ :=
    fun p ↦ (planeComplexEquiv p.1, planeComplexEquiv p.2)
  have hsemi : Function.Semiconj Φ
      (frbStateStep (ofFun ⇑(bA • planeRotJ)) ⇑(bB • planeRotJ) lam)
      (Complex.twoStepState α β) :=
    fun p ↦ planeComplexEquiv_frbStateStep_smul_planeRotJ bA bB hlam p
  simpa only [Φ, frbIter_def, Complex.twoStepRec_def] using
    congrArg Prod.fst ((hsemi.iterate_right k) (x₀, xPrev))

/-- **Planar skew-rotation complex recurrence formula for RFB**: for $b_A, b_B \in \mathbb{R}$ and
$\lambda > 0$, `planeComplexEquiv` conjugates `rfbIter (ofFun ⇑(bA • planeRotJ)) ⇑(bB • planeRotJ)`
to the same `Complex.twoStepRec` recurrence as FRB. -/
theorem planeComplexEquiv_rfbIter_smul_planeRotJ (bA bB : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x₀ xPrev : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    planeComplexEquiv
        (rfbIter (ofFun ⇑(bA • planeRotJ)) ⇑(bB • planeRotJ) lam x₀ xPrev k) =
      Complex.twoStepRec
        ((1 - 2 * Complex.I * (lam * bB : ℂ)) / (1 + Complex.I * (lam * bA : ℂ)))
        ((Complex.I * (lam * bB : ℂ)) / (1 + Complex.I * (lam * bA : ℂ)))
        (planeComplexEquiv x₀) (planeComplexEquiv xPrev) k := by
  rw [congrFun (rfbIter_smul_planeRotJ_eq_frbIter bA bB lam x₀ xPrev) k]
  exact planeComplexEquiv_frbIter_smul_planeRotJ bA bB hlam x₀ xPrev k

end PlanarBridge

/-! ### 2. Matched-Skew Characteristic Roots and Sharp Step-Size Constant `1 / (2 * L)` -/

section MatchedSkewRoots

/-- Leading characteristic root branch
$r_1(\mu) = \frac{1 - i(2\mu + \sqrt{8\mu^2 - 1})}{2(1 + i\mu)}$ of the matched-skew characteristic
equation $(1 + i\mu) r^2 - (1 - 2i\mu) r - i\mu = 0$ for $\mu \ge \frac{1}{2}$. -/
noncomputable def matchedSkewRoot1 (μ : ℝ) : ℂ :=
  (1 - Complex.I * (2 * (μ : ℂ) + (Real.sqrt (8 * μ ^ 2 - 1) : ℂ))) /
    (2 * (1 + Complex.I * (μ : ℂ)))

/-- Definitional unfolding of `MonotoneOperator.matchedSkewRoot1`. -/
theorem matchedSkewRoot1_def (μ : ℝ) :
    matchedSkewRoot1 μ =
      (1 - Complex.I * (2 * (μ : ℂ) + (Real.sqrt (8 * μ ^ 2 - 1) : ℂ))) /
        (2 * (1 + Complex.I * (μ : ℂ))) := rfl

/-- Subleading characteristic root branch
$r_2(\mu) = \frac{1 - i(2\mu - \sqrt{8\mu^2 - 1})}{2(1 + i\mu)}$ of the matched-skew characteristic
equation $(1 + i\mu) r^2 - (1 - 2i\mu) r - i\mu = 0$ for $\mu \ge \frac{1}{2}$. -/
noncomputable def matchedSkewRoot2 (μ : ℝ) : ℂ :=
  (1 - Complex.I * (2 * (μ : ℂ) - (Real.sqrt (8 * μ ^ 2 - 1) : ℂ))) /
    (2 * (1 + Complex.I * (μ : ℂ)))

/-- Definitional unfolding of `MonotoneOperator.matchedSkewRoot2`. -/
theorem matchedSkewRoot2_def (μ : ℝ) :
    matchedSkewRoot2 μ =
      (1 - Complex.I * (2 * (μ : ℂ) - (Real.sqrt (8 * μ ^ 2 - 1) : ℂ))) /
        (2 * (1 + Complex.I * (μ : ℂ))) := rfl

private lemma one_add_I_mul_ofReal_ne_zero (t : ℝ) : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 0 := by
  intro h
  have hre : ((1 : ℂ) + Complex.I * (t : ℂ)).re = 1 := by simp
  have h0 : (0 : ℝ) = 1 := by simpa [hre] using (congrArg Complex.re h).symm
  norm_num at h0

/-- Exact squared modulus of `matchedSkewRoot1 μ` whenever $8\mu^2 \ge 1$:
$\|r_1(\mu)\|^2 = \frac{3\mu^2 + \mu\sqrt{8\mu^2 - 1}}{1 + \mu^2}$. -/
theorem norm_matchedSkewRoot1_sq {μ : ℝ} (hμ : 1 ≤ 8 * μ ^ 2) :
    ‖matchedSkewRoot1 μ‖ ^ 2 = (3 * μ ^ 2 + μ * Real.sqrt (8 * μ ^ 2 - 1)) / (1 + μ ^ 2) := by
  have hs2 : (Real.sqrt (8 * μ ^ 2 - 1)) ^ 2 = 8 * μ ^ 2 - 1 := Real.sq_sqrt (by linarith)
  rw [matchedSkewRoot1_def, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.re_ofNat,
    Complex.im_ofNat, add_zero, Complex.I_im, Complex.add_im, one_mul, sub_zero,
    Complex.sub_im, Complex.one_im, zero_sub]
  rw [div_eq_div_iff (by nlinarith) (by positivity)]
  nlinarith [hs2]

/-- Exact squared modulus of `matchedSkewRoot2 μ` whenever $8\mu^2 \ge 1$:
$\|r_2(\mu)\|^2 = \frac{3\mu^2 - \mu\sqrt{8\mu^2 - 1}}{1 + \mu^2}$. -/
theorem norm_matchedSkewRoot2_sq {μ : ℝ} (hμ : 1 ≤ 8 * μ ^ 2) :
    ‖matchedSkewRoot2 μ‖ ^ 2 = (3 * μ ^ 2 - μ * Real.sqrt (8 * μ ^ 2 - 1)) / (1 + μ ^ 2) := by
  have hs2 : (Real.sqrt (8 * μ ^ 2 - 1)) ^ 2 = 8 * μ ^ 2 - 1 := Real.sq_sqrt (by linarith)
  rw [matchedSkewRoot2_def, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.re_ofNat,
    Complex.im_ofNat, add_zero, Complex.I_im, one_mul, sub_zero, Complex.add_re,
    Complex.add_im, Complex.sub_im, Complex.one_im, zero_sub]
  rw [div_eq_div_iff (by nlinarith) (by positivity)]
  nlinarith [hs2]

/-- At the critical parameter $\mu = \frac{1}{2}$, `matchedSkewRoot1 (1 / 2) = -Complex.I`. -/
theorem matchedSkewRoot1_half : matchedSkewRoot1 (1 / 2) = -Complex.I := by
  rw [matchedSkewRoot1_def, show (8 : ℝ) * (1 / 2) ^ 2 - 1 = 1 by norm_num, Real.sqrt_one]
  push_cast
  have hden : (2 : ℂ) * (1 + Complex.I * (1 / 2 : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (by simpa using one_add_I_mul_ofReal_ne_zero (1 / 2))
  rw [div_eq_iff hden]
  linear_combination Complex.I_sq

/-- At the critical parameter $\mu = \frac{1}{2}$,
`matchedSkewRoot2 (1 / 2) = (2 - Complex.I) / 5`. -/
theorem matchedSkewRoot2_half : matchedSkewRoot2 (1 / 2) = (2 - Complex.I) / 5 := by
  rw [matchedSkewRoot2_def, show (8 : ℝ) * (1 / 2) ^ 2 - 1 = 1 by norm_num, Real.sqrt_one]
  push_cast
  have hden : (2 : ℂ) * (1 + Complex.I * (1 / 2 : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (by simpa using one_add_I_mul_ofReal_ne_zero (1 / 2))
  rw [div_eq_iff hden]
  linear_combination (1 / 5) * Complex.I_sq

/-- At $\mu = \frac{1}{2}$, `‖matchedSkewRoot1 (1 / 2)‖ = 1`. -/
theorem norm_matchedSkewRoot1_half : ‖matchedSkewRoot1 (1 / 2)‖ = 1 := by
  rw [matchedSkewRoot1_half, norm_neg, Complex.norm_I]

/-- At $\mu = \frac{1}{2}$, `‖matchedSkewRoot2 (1 / 2)‖ = 1 / Real.sqrt 5`. -/
theorem norm_matchedSkewRoot2_half : ‖matchedSkewRoot2 (1 / 2)‖ = 1 / Real.sqrt 5 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_matchedSkewRoot2_sq (by norm_num),
    show (8 : ℝ) * (1 / 2) ^ 2 - 1 = 1 by norm_num, Real.sqrt_one,
    div_pow (1 : ℝ) (Real.sqrt 5) 2, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

/-- Numeric confirmation that `1 / Real.sqrt 5 < 1`. -/
theorem inv_sqrt_five_lt_one : 1 / Real.sqrt 5 < 1 := by
  rw [div_lt_one (by positivity)]
  simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)

/-- Transversal stability-boundary crossing derivative:
$\frac{d}{d\mu}\|r_1(\mu)\|^2\big|_{\mu = 1/2} = 4$. -/
theorem deriv_norm_matchedSkewRoot1_sq_half :
    deriv (fun μ : ℝ ↦ ‖matchedSkewRoot1 μ‖ ^ 2) (1 / 2) = 4 := by
  let f : ℝ → ℝ := fun μ ↦ (3 * μ ^ 2 + μ * Real.sqrt (8 * μ ^ 2 - 1)) / (1 + μ ^ 2)
  have hev : (fun μ : ℝ ↦ ‖matchedSkewRoot1 μ‖ ^ 2) =ᶠ[𝓝 (1 / 2)] f := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (2 / 5 : ℝ) < 1 / 2)] with μ hμ
    have hgt : (2 / 5 : ℝ) < μ := hμ
    exact norm_matchedSkewRoot1_sq (by nlinarith)
  have hg : HasDerivAt (fun μ : ℝ ↦ 8 * μ ^ 2 - 1)
      (8 * ((2 : ℝ) * (1 / 2 : ℝ) ^ (2 - 1) * 1)) (1 / 2) := by
    simpa using (((hasDerivAt_id (1 / 2 : ℝ)).pow 2).const_mul 8).sub_const 1
  have hsqrt := hg.sqrt (by norm_num : (8 : ℝ) * (1 / 2) ^ 2 - 1 ≠ 0)
  have hnum := (((hasDerivAt_id (1 / 2 : ℝ)).pow 2).const_mul 3).add
    ((hasDerivAt_id (1 / 2 : ℝ)).mul hsqrt)
  have hden := ((hasDerivAt_id (1 / 2 : ℝ)).pow 2).const_add 1
  have hquot := hnum.div hden (by norm_num : (1 : ℝ) + (1 / 2) ^ 2 ≠ 0)
  have hquot4 : HasDerivAt f 4 (1 / 2) := by
    convert hquot using 1
    · ext y; rfl
    · rw [show (8 : ℝ) * (1 / 2) ^ 2 - 1 = 1 by norm_num, Real.sqrt_one]
      simp only [id_eq, Pi.pow_apply]
      norm_num
  exact (hquot4.congr_of_eventuallyEq hev).deriv

/-- Vieta sum relation for `matchedSkewRoot1 μ` and `matchedSkewRoot2 μ`. -/
theorem matchedSkewRoot1_add_matchedSkewRoot2 (μ : ℝ) :
    matchedSkewRoot1 μ + matchedSkewRoot2 μ =
      (1 - 2 * Complex.I * (μ : ℂ)) / (1 + Complex.I * (μ : ℂ)) := by
  have hden : (1 : ℂ) + Complex.I * (μ : ℂ) ≠ 0 := one_add_I_mul_ofReal_ne_zero μ
  rw [matchedSkewRoot1_def, matchedSkewRoot2_def]
  field_simp [hden]; ring

/-- Vieta product relation for `matchedSkewRoot1 μ` and `matchedSkewRoot2 μ` when $8\mu^2 \ge 1$. -/
theorem matchedSkewRoot1_mul_matchedSkewRoot2 {μ : ℝ} (hμ : 1 ≤ 8 * μ ^ 2) :
    matchedSkewRoot1 μ * matchedSkewRoot2 μ =
      -(Complex.I * (μ : ℂ)) / (1 + Complex.I * (μ : ℂ)) := by
  set s : ℝ := Real.sqrt (8 * μ ^ 2 - 1)
  have hs2 : (s : ℂ) ^ 2 = 8 * (μ : ℂ) ^ 2 - 1 := by
    exact_mod_cast Real.sq_sqrt (by linarith : 0 ≤ 8 * μ ^ 2 - 1)
  have hden : (1 : ℂ) + Complex.I * (μ : ℂ) ≠ 0 := one_add_I_mul_ofReal_ne_zero μ
  rw [matchedSkewRoot1_def, matchedSkewRoot2_def]
  field_simp [hden]
  have hprod : (1 - Complex.I * (2 * (μ : ℂ) + (s : ℂ))) *
      (1 - Complex.I * (2 * (μ : ℂ) - (s : ℂ))) =
      1 - 4 * Complex.I * (μ : ℂ) + Complex.I ^ 2 * (4 * (μ : ℂ) ^ 2 - (s : ℂ) ^ 2) := by ring
  rw [hprod, hs2, Complex.I_sq]
  linear_combination 4 * (μ : ℂ) ^ 2 * Complex.I_sq

/-- Linear factorization of the matched-skew characteristic quadratic
$(1 + i\mu) r^2 - (1 - 2i\mu) r - i\mu$ when $8\mu^2 \ge 1$. -/
theorem matchedSkew_quadratic_factor {μ : ℝ} (hμ : 1 ≤ 8 * μ ^ 2) (r : ℂ) :
    (1 + Complex.I * (μ : ℂ)) * r ^ 2 - (1 - 2 * Complex.I * (μ : ℂ)) * r -
        Complex.I * (μ : ℂ) =
      (1 + Complex.I * (μ : ℂ)) * (r - matchedSkewRoot1 μ) * (r - matchedSkewRoot2 μ) := by
  have hden : (1 : ℂ) + Complex.I * (μ : ℂ) ≠ 0 := one_add_I_mul_ofReal_ne_zero μ
  have hsum : (1 + Complex.I * (μ : ℂ)) * (matchedSkewRoot1 μ + matchedSkewRoot2 μ) =
      1 - 2 * Complex.I * (μ : ℂ) := by
    rw [matchedSkewRoot1_add_matchedSkewRoot2, mul_div_cancel₀ _ hden]
  have hprod : (1 + Complex.I * (μ : ℂ)) * (matchedSkewRoot1 μ * matchedSkewRoot2 μ) =
      -(Complex.I * (μ : ℂ)) := by
    rw [matchedSkewRoot1_mul_matchedSkewRoot2 hμ, mul_div_cancel₀ _ hden]
  calc (1 + Complex.I * (μ : ℂ)) * r ^ 2 - (1 - 2 * Complex.I * (μ : ℂ)) * r -
        Complex.I * (μ : ℂ)
      = (1 + Complex.I * (μ : ℂ)) * r ^ 2 -
          ((1 + Complex.I * (μ : ℂ)) * (matchedSkewRoot1 μ + matchedSkewRoot2 μ)) * r +
          (1 + Complex.I * (μ : ℂ)) * (matchedSkewRoot1 μ * matchedSkewRoot2 μ) := by
        rw [hsum, hprod]; ring
    _ = (1 + Complex.I * (μ : ℂ)) * (r - matchedSkewRoot1 μ) * (r - matchedSkewRoot2 μ) := by ring

/-- For all $\mu \ge \frac{1}{2}$, the matched-skew characteristic roots are distinct. -/
theorem matchedSkewRoot1_ne_matchedSkewRoot2 {μ : ℝ} (hμ : 1 / 2 ≤ μ) :
    matchedSkewRoot1 μ ≠ matchedSkewRoot2 μ := by
  have hs_ne : (Real.sqrt (8 * μ ^ 2 - 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hden : (2 : ℂ) * (1 + Complex.I * (μ : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (one_add_I_mul_ofReal_ne_zero μ)
  intro heq
  have hsub : matchedSkewRoot1 μ - matchedSkewRoot2 μ = 0 := sub_eq_zero.mpr heq
  rw [matchedSkewRoot1_def, matchedSkewRoot2_def] at hsub
  have hfrac : (-2 * Complex.I * (Real.sqrt (8 * μ ^ 2 - 1) : ℂ)) /
      (2 * (1 + Complex.I * (μ : ℂ))) = 0 := by rw [← hsub]; ring
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero) hs_ne
    ((div_eq_zero_iff.mp hfrac).resolve_right hden)

/-- For all $\mu \ge \frac{1}{2}$, `1 ≤ ‖matchedSkewRoot1 μ‖`. -/
theorem one_le_norm_matchedSkewRoot1 {μ : ℝ} (hμ : 1 / 2 ≤ μ) :
    1 ≤ ‖matchedSkewRoot1 μ‖ := by
  have h2 : 2 ≤ 8 * μ ^ 2 := by nlinarith
  have hs1 : 1 ≤ Real.sqrt (8 * μ ^ 2 - 1) := by
    nth_rw 1 [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hsq : 1 ≤ ‖matchedSkewRoot1 μ‖ ^ 2 := by
    rw [norm_matchedSkewRoot1_sq (by linarith), le_div_iff₀ (by positivity)]; nlinarith
  nlinarith [norm_nonneg (matchedSkewRoot1 μ)]

/-- For all $\mu > \frac{1}{2}$, `1 < ‖matchedSkewRoot1 μ‖`. -/
theorem one_lt_norm_matchedSkewRoot1 {μ : ℝ} (hμ : 1 / 2 < μ) :
    1 < ‖matchedSkewRoot1 μ‖ := by
  have h2 : 2 < 8 * μ ^ 2 := by nlinarith
  have hs1 : 1 < Real.sqrt (8 * μ ^ 2 - 1) := by
    nth_rw 1 [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hsq : 1 < ‖matchedSkewRoot1 μ‖ ^ 2 := by
    rw [norm_matchedSkewRoot1_sq (by linarith), lt_div_iff₀ (by positivity)]; nlinarith
  nlinarith [norm_nonneg (matchedSkewRoot1 μ)]

/-- For all $\mu \ge \frac{1}{2}$, `‖matchedSkewRoot2 μ‖ < 1`. -/
theorem norm_matchedSkewRoot2_lt_one {μ : ℝ} (hμ : 1 / 2 ≤ μ) :
    ‖matchedSkewRoot2 μ‖ < 1 := by
  have h8 : 1 ≤ 8 * μ ^ 2 := by nlinarith
  have hprod : ‖matchedSkewRoot1 μ‖ * ‖matchedSkewRoot2 μ‖ < 1 := by
    rw [← norm_mul, matchedSkewRoot1_mul_matchedSkewRoot2 h8, norm_div, norm_neg, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      div_lt_one (norm_pos_iff.mpr (one_add_I_mul_ofReal_ne_zero μ))]
    have hsq : μ ^ 2 < ‖(1 : ℂ) + Complex.I * (μ : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
        zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
        Complex.one_im, Complex.mul_im, one_mul, zero_add]
      linarith
    nlinarith [norm_nonneg ((1 : ℂ) + Complex.I * (μ : ℂ))]
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_norm_matchedSkewRoot1 hμ)).trans_lt hprod

/-- For all $\mu \ge \frac{1}{2}$, `matchedSkewRoot1 μ ≠ 1`. -/
theorem matchedSkewRoot1_ne_one {μ : ℝ} (hμ : 1 / 2 ≤ μ) : matchedSkewRoot1 μ ≠ 1 := by
  intro heq
  have hroot := matchedSkew_quadratic_factor (μ := μ) (by nlinarith) 1
  rw [heq, sub_self, mul_zero, zero_mul] at hroot
  have h2mu : 2 * Complex.I * (μ : ℂ) = 0 := by linear_combination hroot
  have hmu0 : μ = 0 := Complex.ofReal_eq_zero.mp <|
    (mul_eq_zero.mp h2mu).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  linarith

/-- For all $\mu \ge \frac{1}{2}$, `matchedSkewRoot2 μ ≠ 1`. -/
theorem matchedSkewRoot2_ne_one {μ : ℝ} (hμ : 1 / 2 ≤ μ) : matchedSkewRoot2 μ ≠ 1 := by
  intro heq
  have hlt := norm_matchedSkewRoot2_lt_one hμ
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

end MatchedSkewRoots

section MatchedSkewDynamicsAndSharpness

/-- For every $L > 0$, the matched-skew planar instance $A = L J$, $B = L J$ satisfies maximal
monotonicity of $A$, monotonicity and $L$-Lipschitz continuity of $B$, and $\mathrm{zer}(A + B) =
\{0\}$. -/
theorem matchedSkew_instance_props {L : ℝ} (hL : 0 < L) :
    IsMaximalMonotone (ofFun ⇑(L • planeRotJ)) ∧
      IsMonotoneOperator ⇑(L • planeRotJ) ∧
      LipschitzWith L.toNNReal ⇑(L • planeRotJ) ∧
      zeroSet (opAdd (ofFun ⇑(L • planeRotJ)) (ofFun ⇑(L • planeRotJ))) = {0} :=
  ⟨isMaximalMonotone_ofFun_smul_planeRotJ L, isMonotoneOperator_smul_planeRotJ L,
    lipschitzWith_smul_planeRotJ hL.le, zeroSet_opAdd_smul_planeRotJ_self hL⟩

/-- **Matched-skew non-convergence for $\lambda \ge \frac{1}{2L}$**: for every $L > 0$ and
$\lambda \ge \frac{1}{2L}$, on the open dense initial-data set
`planeGenericPairSet (matchedSkewRoot2 (lam * L))` (containing `(x₀, 0)` and `(x₀, x₀)` for every
`x₀ ≠ 0`), neither `frbIter` nor `rfbIter` converges to `0` (or to any limit in $\mathbb{R}^2$). -/
theorem matchedSkew_not_converge_of_ge_inv_two_mul {L : ℝ} (hL : 0 < L) {lam : ℝ}
    (hlam : 1 / (2 * L) ≤ lam) :
    let U := planeGenericPairSet (matchedSkewRoot2 (lam * L))
    IsOpen U ∧ Dense U ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 2), x₀ ≠ 0 → (x₀, 0) ∈ U ∧ (x₀, x₀) ∈ U) ∧
      ∀ ⦃x₀ xPrev : EuclideanSpace ℝ (Fin 2)⦄, (x₀, xPrev) ∈ U →
        (¬ ∃ xStar, Tendsto (frbIter (ofFun ⇑(L • planeRotJ)) ⇑(L • planeRotJ) lam x₀ xPrev)
          atTop (𝓝 xStar)) ∧
        (¬ ∃ xStar, Tendsto (rfbIter (ofFun ⇑(L • planeRotJ)) ⇑(L • planeRotJ) lam x₀ xPrev)
          atTop (𝓝 xStar)) ∧
        ¬ Tendsto (frbIter (ofFun ⇑(L • planeRotJ)) ⇑(L • planeRotJ) lam x₀ xPrev) atTop (𝓝 0) ∧
        ¬ Tendsto (rfbIter (ofFun ⇑(L • planeRotJ)) ⇑(L • planeRotJ) lam x₀ xPrev) atTop (𝓝 0) := by
  let μ : ℝ := lam * L
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hμ : 1 / 2 ≤ μ := by
    dsimp only [μ]
    have hmul := mul_le_mul_of_nonneg_right hlam hL.le
    have hcancel : 1 / (2 * L) * L = 1 / 2 := by field_simp [hL.ne']
    linarith
  let r₁ := matchedSkewRoot1 μ
  let r₂ := matchedSkewRoot2 μ
  let α : ℂ := (1 - 2 * Complex.I * (lam * L : ℂ)) / (1 + Complex.I * (lam * L : ℂ))
  let β : ℂ := (Complex.I * (lam * L : ℂ)) / (1 + Complex.I * (lam * L : ℂ))
  have hα : α = r₁ + r₂ := by
    dsimp only [α, r₁, r₂, μ]; rw [matchedSkewRoot1_add_matchedSkewRoot2, Complex.ofReal_mul]
  have hβ : β = -(r₁ * r₂) := by
    dsimp only [β, r₁, r₂, μ]
    rw [matchedSkewRoot1_mul_matchedSkewRoot2 (by nlinarith), Complex.ofReal_mul, neg_div, neg_neg]
  refine ⟨isOpen_planeGenericPairSet r₂, dense_planeGenericPairSet r₂,
    fun x₀ hx₀ ↦ ⟨mem_planeGenericPairSet_zero_right hx₀ r₂,
      mem_planeGenericPairSet_diag hx₀ (matchedSkewRoot2_ne_one hμ)⟩,
    fun x₀ xPrev hp ↦ ?_⟩
  have hpC : (planeComplexEquiv x₀, planeComplexEquiv xPrev) ∈ Complex.genericTwoStepSet r₂ :=
    mem_planeGenericPairSet_iff.mp hp
  have hno_rec : ¬ ∃ w : ℂ,
      Tendsto (Complex.twoStepRec α β (planeComplexEquiv x₀) (planeComplexEquiv xPrev))
        atTop (𝓝 w) := by
    rcases eq_or_lt_of_le hμ with hμ_eq | hμ_gt
    · have hr₁_norm : ‖r₁‖ = 1 := by dsimp only [r₁]; rw [← hμ_eq]; exact norm_matchedSkewRoot1_half
      exact Complex.not_exists_tendsto_twoStepRec_of_unitCircle hr₁_norm
        (matchedSkewRoot1_ne_one hμ) (norm_matchedSkewRoot2_lt_one hμ) hα hβ hpC
    · exact Complex.not_exists_tendsto_twoStepRec_of_saddle
        (one_lt_norm_matchedSkewRoot1 hμ_gt) (norm_matchedSkewRoot2_lt_one hμ) hα hβ hpC
  have hno_frb : ¬ ∃ xStar,
      Tendsto (frbIter (ofFun ⇑(L • planeRotJ)) ⇑(L • planeRotJ) lam x₀ xPrev)
        atTop (𝓝 xStar) := by
    rw [exists_tendsto_plane_iff]
    simpa only [planeComplexEquiv_frbIter_smul_planeRotJ L L hlam_pos x₀ xPrev] using hno_rec
  have hno_rfb : ¬ ∃ xStar,
      Tendsto (rfbIter (ofFun ⇑(L • planeRotJ)) ⇑(L • planeRotJ) lam x₀ xPrev)
        atTop (𝓝 xStar) := by rwa [rfbIter_smul_planeRotJ_eq_frbIter]
  exact ⟨hno_frb, hno_rfb, fun h0 ↦ hno_frb ⟨0, h0⟩, fun h0 ↦ hno_rfb ⟨0, h0⟩⟩

/-- **Matched-skew geometric divergence for $\lambda > \frac{1}{2L}$**: for every $L > 0$ and
$\lambda > \frac{1}{2L}$, setting $\rho := \|r_1(\lambda L)\| > 1$, on the open dense initial-data
set `planeGenericPairSet (matchedSkewRoot2 (lam * L))`, both `frbIter` and `rfbIter` grow bounded
below by $c \rho^k$ and satisfy $\|x_k\| \to +\infty$. -/
theorem matchedSkew_geom_diverge_of_gt_inv_two_mul {L : ℝ} (hL : 0 < L) {lam : ℝ}
    (hlam : 1 / (2 * L) < lam) :
    let ρ := ‖matchedSkewRoot1 (lam * L)‖
    let U := planeGenericPairSet (matchedSkewRoot2 (lam * L))
    1 < ρ ∧ IsOpen U ∧ Dense U ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 2), x₀ ≠ 0 → (x₀, 0) ∈ U ∧ (x₀, x₀) ∈ U) ∧
      ∀ ⦃x₀ xPrev : EuclideanSpace ℝ (Fin 2)⦄, (x₀, xPrev) ∈ U →
        (∃ c > 0, ∃ N : ℕ, ∀ k ≥ N,
          c * ρ ^ k ≤ ‖frbIter (ofFun ⇑(L • planeRotJ)) ⇑(L • planeRotJ) lam x₀ xPrev k‖) ∧
        (∃ c > 0, ∃ N : ℕ, ∀ k ≥ N,
          c * ρ ^ k ≤ ‖rfbIter (ofFun ⇑(L • planeRotJ)) ⇑(L • planeRotJ) lam x₀ xPrev k‖) ∧
        Tendsto (fun k ↦ ‖frbIter (ofFun ⇑(L • planeRotJ)) ⇑(L • planeRotJ) lam x₀ xPrev k‖)
          atTop atTop ∧
        Tendsto (fun k ↦ ‖rfbIter (ofFun ⇑(L • planeRotJ)) ⇑(L • planeRotJ) lam x₀ xPrev k‖)
          atTop atTop := by
  let μ : ℝ := lam * L
  have hlam_pos : 0 < lam := lt_trans (by positivity) hlam
  have hμ_gt : 1 / 2 < μ := by
    dsimp only [μ]
    have hmul := mul_lt_mul_of_pos_right hlam hL
    have hcancel : 1 / (2 * L) * L = 1 / 2 := by field_simp [hL.ne']
    linarith
  let r₁ := matchedSkewRoot1 μ
  let r₂ := matchedSkewRoot2 μ
  let α : ℂ := (1 - 2 * Complex.I * (lam * L : ℂ)) / (1 + Complex.I * (lam * L : ℂ))
  let β : ℂ := (Complex.I * (lam * L : ℂ)) / (1 + Complex.I * (lam * L : ℂ))
  have hα : α = r₁ + r₂ := by
    dsimp only [α, r₁, r₂, μ]; rw [matchedSkewRoot1_add_matchedSkewRoot2, Complex.ofReal_mul]
  have hβ : β = -(r₁ * r₂) := by
    dsimp only [β, r₁, r₂, μ]
    rw [matchedSkewRoot1_mul_matchedSkewRoot2 (by nlinarith), Complex.ofReal_mul, neg_div, neg_neg]
  have hr₁_gt : 1 < ‖r₁‖ := one_lt_norm_matchedSkewRoot1 hμ_gt
  have hr₂_lt : ‖r₂‖ < 1 := norm_matchedSkewRoot2_lt_one hμ_gt.le
  refine ⟨hr₁_gt, isOpen_planeGenericPairSet r₂, dense_planeGenericPairSet r₂,
    fun x₀ hx₀ ↦ ⟨mem_planeGenericPairSet_zero_right hx₀ r₂,
      mem_planeGenericPairSet_diag hx₀ (matchedSkewRoot2_ne_one hμ_gt.le)⟩,
    fun x₀ xPrev hp ↦ ?_⟩
  have hpC : (planeComplexEquiv x₀, planeComplexEquiv xPrev) ∈ Complex.genericTwoStepSet r₂ :=
    mem_planeGenericPairSet_iff.mp hp
  have hnorm_eq : ∀ k : ℕ,
      ‖frbIter (ofFun ⇑(L • planeRotJ)) ⇑(L • planeRotJ) lam x₀ xPrev k‖ =
        ‖Complex.twoStepRec α β (planeComplexEquiv x₀) (planeComplexEquiv xPrev) k‖ := fun k ↦ by
    rw [← norm_planeComplexEquiv, planeComplexEquiv_frbIter_smul_planeRotJ L L hlam_pos x₀ xPrev k]
  obtain ⟨c, hc, N, hN⟩ :=
    Complex.exists_geom_lower_bound_twoStepRec_of_saddle hr₁_gt hr₂_lt hα hβ hpC
  have hgeom_frb : ∃ c > 0, ∃ N : ℕ, ∀ k ≥ N,
      c * ‖r₁‖ ^ k ≤ ‖frbIter (ofFun ⇑(L • planeRotJ)) ⇑(L • planeRotJ) lam x₀ xPrev k‖ :=
    ⟨c, hc, N, fun k hk ↦ (hnorm_eq k).symm ▸ hN k hk⟩
  have hatTop_frb :
      Tendsto (fun k ↦ ‖frbIter (ofFun ⇑(L • planeRotJ)) ⇑(L • planeRotJ) lam x₀ xPrev k‖)
        atTop atTop :=
    (Complex.tendsto_norm_twoStepRec_atTop_of_saddle hr₁_gt hr₂_lt hα hβ hpC).congr
      fun k ↦ (hnorm_eq k).symm
  have hrfb_eq := rfbIter_smul_planeRotJ_eq_frbIter L L lam x₀ xPrev
  exact ⟨hgeom_frb, hrfb_eq.symm ▸ hgeom_frb, hatTop_frb, hrfb_eq.symm ▸ hatTop_frb⟩

/-- Predicate stating that $\bar{\lambda} \in \mathbb{R}$ is a valid uniform weak-convergence
step-size upper bound for FRB across all real Hilbert spaces $H$, maximally monotone operators $A$,
and monotone $L$-Lipschitz operators $B$ with $\mathrm{zer}(A + B) \neq \varnothing$. -/
def IsUniformFRBStepConstant (L lamBar : ℝ) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H → Set H) (B : H → H),
    IsMaximalMonotone A → IsMonotoneOperator B → LipschitzWith L.toNNReal B →
    (zeroSet (opAdd A (ofFun B))).Nonempty →
    ∀ lam ∈ Set.Ioo 0 lamBar, ∀ x₀ xPrev : H,
      ∃ xStar ∈ zeroSet (opAdd A (ofFun B)),
        Tendsto (fun k ↦ toWeakSpace ℝ H (frbIter A B lam x₀ xPrev k)) atTop
          (𝓝 (toWeakSpace ℝ H xStar))

/-- Definitional unfolding of `MonotoneOperator.IsUniformFRBStepConstant`. -/
theorem isUniformFRBStepConstant_def (L lamBar : ℝ) :
    IsUniformFRBStepConstant L lamBar =
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (A : H → Set H) (B : H → H),
        IsMaximalMonotone A → IsMonotoneOperator B → LipschitzWith L.toNNReal B →
        (zeroSet (opAdd A (ofFun B))).Nonempty →
        ∀ lam ∈ Set.Ioo 0 lamBar, ∀ x₀ xPrev : H,
          ∃ xStar ∈ zeroSet (opAdd A (ofFun B)),
            Tendsto (fun k ↦ toWeakSpace ℝ H (frbIter A B lam x₀ xPrev k)) atTop
              (𝓝 (toWeakSpace ℝ H xStar)) := rfl

/-- Quantified characterization of `MonotoneOperator.IsUniformFRBStepConstant`. -/
@[simp, grind =]
theorem isUniformFRBStepConstant_iff_forall {L lamBar : ℝ} :
    IsUniformFRBStepConstant L lamBar ↔
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (A : H → Set H) (B : H → H),
        IsMaximalMonotone A → IsMonotoneOperator B → LipschitzWith L.toNNReal B →
        (zeroSet (opAdd A (ofFun B))).Nonempty →
        ∀ lam ∈ Set.Ioo 0 lamBar, ∀ x₀ xPrev : H,
          ∃ xStar ∈ zeroSet (opAdd A (ofFun B)),
            Tendsto (fun k ↦ toWeakSpace ℝ H (frbIter A B lam x₀ xPrev k)) atTop
              (𝓝 (toWeakSpace ℝ H xStar)) := Iff.rfl

/-- Predicate stating that $\bar{\lambda} \in \mathbb{R}$ is a valid uniform weak-convergence
step-size upper bound for RFB across all real Hilbert spaces $H$, maximally monotone operators $A$,
and monotone $L$-Lipschitz operators $B$ with $\mathrm{zer}(A + B) \neq \varnothing$. -/
def IsUniformRFBStepConstant (L lamBar : ℝ) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H → Set H) (B : H → H),
    IsMaximalMonotone A → IsMonotoneOperator B → LipschitzWith L.toNNReal B →
    (zeroSet (opAdd A (ofFun B))).Nonempty →
    ∀ lam ∈ Set.Ioo 0 lamBar, ∀ x₀ xPrev : H,
      ∃ xStar ∈ zeroSet (opAdd A (ofFun B)),
        Tendsto (fun k ↦ toWeakSpace ℝ H (rfbIter A B lam x₀ xPrev k)) atTop
          (𝓝 (toWeakSpace ℝ H xStar))

/-- Definitional unfolding of `MonotoneOperator.IsUniformRFBStepConstant`. -/
theorem isUniformRFBStepConstant_def (L lamBar : ℝ) :
    IsUniformRFBStepConstant L lamBar =
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (A : H → Set H) (B : H → H),
        IsMaximalMonotone A → IsMonotoneOperator B → LipschitzWith L.toNNReal B →
        (zeroSet (opAdd A (ofFun B))).Nonempty →
        ∀ lam ∈ Set.Ioo 0 lamBar, ∀ x₀ xPrev : H,
          ∃ xStar ∈ zeroSet (opAdd A (ofFun B)),
            Tendsto (fun k ↦ toWeakSpace ℝ H (rfbIter A B lam x₀ xPrev k)) atTop
              (𝓝 (toWeakSpace ℝ H xStar)) := rfl

/-- Quantified characterization of `MonotoneOperator.IsUniformRFBStepConstant`. -/
@[simp, grind =]
theorem isUniformRFBStepConstant_iff {L lamBar : ℝ} :
    IsUniformRFBStepConstant L lamBar ↔
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (A : H → Set H) (B : H → H),
        IsMaximalMonotone A → IsMonotoneOperator B → LipschitzWith L.toNNReal B →
        (zeroSet (opAdd A (ofFun B))).Nonempty →
        ∀ lam ∈ Set.Ioo 0 lamBar, ∀ x₀ xPrev : H,
          ∃ xStar ∈ zeroSet (opAdd A (ofFun B)),
            Tendsto (fun k ↦ toWeakSpace ℝ H (rfbIter A B lam x₀ xPrev k)) atTop
              (𝓝 (toWeakSpace ℝ H xStar)) := Iff.rfl

/-- **Exact characterization of uniform FRB step-size constants**: for $L > 0$, a step-size bound
$\bar{\lambda} \in \mathbb{R}$ certifies weak convergence of FRB across all real Hilbert spaces,
maximally monotone $A$, and monotone $L$-Lipschitz $B$ if and only if
$\bar{\lambda} \le \frac{1}{2L}$. -/
theorem isUniformFRBStepConstant_iff {L : ℝ} (hL : 0 < L) {lamBar : ℝ} :
    IsUniformFRBStepConstant L lamBar ↔ lamBar ≤ 1 / (2 * L) := by
  constructor
  · intro hunif
    by_contra hgt
    push Not at hgt
    obtain ⟨hA, hB_mono, hB_lip, hzer_eq⟩ := matchedSkew_instance_props hL
    let x₀ : EuclideanSpace ℝ (Fin 2) := planeComplexEquiv.symm 1
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦
      (one_ne_zero (α := ℂ)) (by simpa [x₀] using congrArg planeComplexEquiv h0)
    obtain ⟨xStar, hxStar_mem, hx_weak⟩ :=
      hunif (EuclideanSpace ℝ (Fin 2)) (ofFun ⇑(L • planeRotJ)) ⇑(L • planeRotJ)
        hA hB_mono hB_lip (hzer_eq ▸ Set.singleton_nonempty 0)
        (1 / (2 * L)) ⟨by positivity, hgt⟩ x₀ 0
    rw [hzer_eq, Set.mem_singleton_iff] at hxStar_mem; subst hxStar_mem
    have hnot := matchedSkew_not_converge_of_ge_inv_two_mul hL (le_refl (1 / (2 * L)))
    exact ((hnot.2.2.2 (hnot.2.2.1 x₀ hx₀_ne).1).2.2.1)
      (tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_weak)
  · intro hle H _ _ _ A B hA hB_mono hB_lip hzer lam hlam x₀ xPrev
    obtain ⟨xStar, ⟨hx_mem, hx_weak⟩, _⟩ :=
      hA.existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_frbIter
        hL hB_mono hB_lip hzer ⟨hlam.1, hlam.2.trans_le hle⟩ x₀ xPrev
    exact ⟨xStar, hx_mem, hx_weak⟩

/-- **Exact supremum of uniform FRB step-size constants**: for $L > 0$,
$\sup\{\bar{\lambda} \in \mathbb{R} \mid \mathrm{IsUniformFRBStepConstant}(L, \bar{\lambda})\}
= \frac{1}{2L}$. -/
theorem sSup_isUniformFRBStepConstant {L : ℝ} (hL : 0 < L) :
    sSup {lamBar : ℝ | IsUniformFRBStepConstant L lamBar} = 1 / (2 * L) := by
  rw [show {lamBar : ℝ | IsUniformFRBStepConstant L lamBar} = Set.Iic (1 / (2 * L)) from
    Set.ext fun _ ↦ isUniformFRBStepConstant_iff hL]
  exact csSup_Iic

/-- **Sharp uniform upper bound for RFB**: for $L > 0$, every uniform RFB step-size constant
$\bar{\lambda}$ across all real Hilbert spaces satisfies $\bar{\lambda} \le \frac{1}{2L}$. -/
theorem le_inv_two_mul_of_isUniformRFBStepConstant {L : ℝ} (hL : 0 < L) {lamBar : ℝ}
    (hunif : IsUniformRFBStepConstant L lamBar) :
    lamBar ≤ 1 / (2 * L) := by
  by_contra hgt
  push Not at hgt
  obtain ⟨hA, hB_mono, hB_lip, hzer_eq⟩ := matchedSkew_instance_props hL
  let x₀ : EuclideanSpace ℝ (Fin 2) := planeComplexEquiv.symm 1
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦
    (one_ne_zero (α := ℂ)) (by simpa [x₀] using congrArg planeComplexEquiv h0)
  obtain ⟨xStar, hxStar_mem, hx_weak⟩ :=
    hunif (EuclideanSpace ℝ (Fin 2)) (ofFun ⇑(L • planeRotJ)) ⇑(L • planeRotJ)
      hA hB_mono hB_lip (hzer_eq ▸ Set.singleton_nonempty 0)
      (1 / (2 * L)) ⟨by positivity, hgt⟩ x₀ 0
  rw [hzer_eq, Set.mem_singleton_iff] at hxStar_mem; subst hxStar_mem
  have hnot := matchedSkew_not_converge_of_ge_inv_two_mul hL (le_refl (1 / (2 * L)))
  exact ((hnot.2.2.2 (hnot.2.2.1 x₀ hx₀_ne).1).2.2.2)
    (tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_weak)

/-- No constant $\bar{\lambda} > \frac{1}{2L}$ can be certified uniformly for RFB across all real
Hilbert spaces. -/
theorem not_isUniformRFBStepConstant_of_gt {L : ℝ} (hL : 0 < L) {lamBar : ℝ}
    (hgt : 1 / (2 * L) < lamBar) :
    ¬ IsUniformRFBStepConstant L lamBar :=
  fun h ↦ not_lt_of_ge (le_inv_two_mul_of_isUniformRFBStepConstant hL h) hgt

end MatchedSkewDynamicsAndSharpness

/-! ### 3. Exact Threshold Curve for the Skew-Rotation Family `A = γ J`, `B = J` (`γ ≥ 0`) -/

section SkewRotationFamily

/-- Exact step-size stability threshold $\lambda^\star(\gamma) \in [0, +\infty]$ for the planar
skew-rotation family $A = \gamma J$, $B = J$:
$\lambda^\star(\gamma) = \frac{1}{\sqrt{(1 + \gamma)(3 - \gamma)}}$ for $\gamma < 3$ and $+\infty$
(`⊤`) for $\gamma \ge 3$. -/
noncomputable def skewRotThreshold (γ : ℝ) : ℝ≥0∞ :=
  if γ < 3 then ENNReal.ofReal (1 / Real.sqrt ((1 + γ) * (3 - γ))) else ⊤

/-- Definitional unfolding of `MonotoneOperator.skewRotThreshold`. -/
theorem skewRotThreshold_def (γ : ℝ) :
    skewRotThreshold γ =
      if γ < 3 then ENNReal.ofReal (1 / Real.sqrt ((1 + γ) * (3 - γ))) else ⊤ := rfl

/-- Evaluation of `skewRotThreshold γ` in the finite-threshold regime $\gamma < 3$. -/
theorem skewRotThreshold_of_lt_three {γ : ℝ} (hγ : γ < 3) :
    skewRotThreshold γ = ENNReal.ofReal (1 / Real.sqrt ((1 + γ) * (3 - γ))) := by
  simp [skewRotThreshold_def, hγ]

/-- Evaluation of `skewRotThreshold γ` in the unconditional-stability regime $\gamma \ge 3$. -/
theorem skewRotThreshold_of_three_le {γ : ℝ} (hγ : 3 ≤ γ) :
    skewRotThreshold γ = ⊤ := by
  simp [skewRotThreshold_def, not_lt_of_ge hγ]

/-- **Schur–Cohn Bezoutian identity for $A = \gamma J$, $B = J$**: the Bezoutian of
$(1 + i \gamma \lambda) r^2 - (1 - 2 i \lambda) r - i \lambda$ factors as
$\lambda^2 (1 + \gamma)^2 (1 - (1 + \gamma)(3 - \gamma)\lambda^2)$. -/
theorem schurCohnBezoutian_skewRot (γ lam : ℝ) :
    Complex.schurCohnBezoutian (1 + Complex.I * (γ * lam : ℂ))
        (-(1 - 2 * Complex.I * (lam : ℂ))) (-Complex.I * (lam : ℂ)) =
      lam ^ 2 * (1 + γ) ^ 2 * (1 - (1 + γ) * (3 - γ) * lam ^ 2) := by
  rw [Complex.schurCohnBezoutian_def]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.add_re,
    Complex.one_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_self, sub_zero, add_zero,
    Complex.add_im, Complex.one_im, Complex.mul_im, zero_add, Complex.neg_re, Complex.neg_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
    Complex.im_ofNat]
  ring

/-- For every $\gamma \ge 0$, the skew-rotation sum $A + B = \gamma J + J$ has unique zero $\{0\}$.
-/
theorem zeroSet_opAdd_skewRot_eq_singleton_zero {γ : ℝ} (hγ : 0 ≤ γ) :
    zeroSet (opAdd (ofFun ⇑(γ • planeRotJ)) (ofFun ⇑planeRotJ)) = {0} :=
  zeroSet_opAdd_smul_planeRotJ_planeRotJ (by linarith)

private def skewRotP2 (γ lam : ℝ) : ℂ := 1 + Complex.I * (γ * lam : ℂ)
private def skewRotP1 (lam : ℝ) : ℂ := -(1 - 2 * Complex.I * (lam : ℂ))
private def skewRotP0 (lam : ℝ) : ℂ := -Complex.I * (lam : ℂ)

private lemma skewRotP2_ne_zero (γ lam : ℝ) : skewRotP2 γ lam ≠ 0 := by
  simpa [skewRotP2, Complex.ofReal_mul] using one_add_I_mul_ofReal_ne_zero (γ * lam)

private lemma planeComplexEquiv_frbIter_skewRot (γ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x₀ xPrev : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    planeComplexEquiv (frbIter (ofFun ⇑(γ • planeRotJ)) ⇑planeRotJ lam x₀ xPrev k) =
      Complex.twoStepRec (-skewRotP1 lam / skewRotP2 γ lam)
        (-skewRotP0 lam / skewRotP2 γ lam)
        (planeComplexEquiv x₀) (planeComplexEquiv xPrev) k := by
  have h1 : (⇑planeRotJ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      ⇑((1 : ℝ) • planeRotJ) := by rw [one_smul]
  rw [h1, planeComplexEquiv_frbIter_smul_planeRotJ γ 1 hlam x₀ xPrev k]
  simp only [skewRotP2, skewRotP1, skewRotP0, Complex.ofReal_one, mul_one,
    mul_comm (lam : ℂ) (γ : ℂ), neg_mul, neg_neg]

/-- **Subcritical universal convergence of FRB for $A = \gamma J$, $B = J$**: for every
$\gamma \ge 0$, every $\lambda > 0$ with `ENNReal.ofReal lam < skewRotThreshold γ` (including all
$\lambda > 0$ when $\gamma \ge 3$), and all initial pairs `(x₀, xPrev)`, the FRB iterates converge
to `0`. -/
theorem tendsto_frbIter_skewRot_zero_of_lt {γ : ℝ} (hγ : 0 ≤ γ) {lam : ℝ} (hlam : 0 < lam)
    (hlt : ENNReal.ofReal lam < skewRotThreshold γ)
    (x₀ xPrev : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (frbIter (ofFun ⇑(γ • planeRotJ)) ⇑planeRotJ lam x₀ xPrev) atTop (𝓝 0) := by
  have hprod_lt : (1 + γ) * (3 - γ) * lam ^ 2 < 1 := by
    by_cases hγ3 : γ < 3
    · rw [skewRotThreshold_of_lt_three hγ3] at hlt
      have hrad_pos : 0 < (1 + γ) * (3 - γ) := by nlinarith
      have hlam_lt : lam < 1 / Real.sqrt ((1 + γ) * (3 - γ)) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt
      have hmul : lam * Real.sqrt ((1 + γ) * (3 - γ)) < 1 :=
        (lt_div_iff₀ (Real.sqrt_pos.mpr hrad_pos)).mp hlam_lt
      have hsq : (lam * Real.sqrt ((1 + γ) * (3 - γ))) ^ 2 < 1 ^ 2 :=
        pow_lt_pow_left₀ hmul (by positivity) two_ne_zero
      rw [mul_pow, Real.sq_sqrt hrad_pos.le] at hsq; linarith
    · push Not at hγ3
      have hnonpos : (1 + γ) * (3 - γ) * lam ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
          (sq_nonneg lam)
      linarith
  have h02 : ‖skewRotP0 lam‖ < ‖skewRotP2 γ lam‖ := by
    refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [skewRotP0, skewRotP2, Complex.mul_re, Complex.neg_re, Complex.I_re, zero_mul,
      Complex.ofReal_re, Complex.neg_im, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self,
      Complex.mul_im, neg_one_mul, add_zero, Complex.add_re, Complex.one_re, sub_zero,
      Complex.add_im, Complex.one_im, one_mul, zero_add]
    have hineq : (1 - γ ^ 2) * lam ^ 2 ≤ (1 + γ) * (3 - γ) * lam ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg lam)
    nlinarith
  have hsc : 0 < Complex.schurCohnBezoutian (skewRotP2 γ lam) (skewRotP1 lam) (skewRotP0 lam) := by
    dsimp only [skewRotP2, skewRotP1, skewRotP0]
    rw [schurCohnBezoutian_skewRot]
    exact mul_pos (by positivity) (sub_pos.mpr hprod_lt)
  have hrec := Complex.tendsto_twoStepRec_zero_of_schurCohn (skewRotP2_ne_zero γ lam) h02 hsc
    (planeComplexEquiv x₀) (planeComplexEquiv xPrev)
  rw [tendsto_plane_iff_tendsto_planeComplexEquiv, map_zero]
  exact hrec.congr fun k ↦ (planeComplexEquiv_frbIter_skewRot γ hlam x₀ xPrev k).symm

/-- **Subcritical universal convergence of RFB for $A = \gamma J$, $B = J$**: identical to FRB for
all $\gamma \ge 0$ and $0 < \lambda < \lambda^\star(\gamma)$. -/
theorem tendsto_rfbIter_skewRot_zero_of_lt {γ : ℝ} (hγ : 0 ≤ γ) {lam : ℝ} (hlam : 0 < lam)
    (hlt : ENNReal.ofReal lam < skewRotThreshold γ)
    (x₀ xPrev : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (rfbIter (ofFun ⇑(γ • planeRotJ)) ⇑planeRotJ lam x₀ xPrev) atTop (𝓝 0) := by
  have h1 : (⇑planeRotJ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      ⇑((1 : ℝ) • planeRotJ) := by rw [one_smul]
  rw [h1, rfbIter_smul_planeRotJ_eq_frbIter, ← h1]
  exact tendsto_frbIter_skewRot_zero_of_lt hγ hlam hlt x₀ xPrev

/-- **Supercritical geometric divergence for $A = \gamma J$, $B = J$**: for $\gamma \ge 0$ and
`skewRotThreshold γ < ENNReal.ofReal lam`, there exist a growth factor $\rho > 1$ and an open dense
initial-data set $U \subseteq \mathbb{R}^2 \times \mathbb{R}^2$ (containing `(x₀, 0)` and `(x₀, x₀)`
for all `x₀ ≠ 0`) on which both FRB and RFB grow geometrically at rate $\rho^k$, diverge in norm to
$+\infty$, and fail to converge to `0`. -/
theorem geom_diverge_frbIter_skewRot_of_gt {γ : ℝ} (hγ : 0 ≤ γ) {lam : ℝ}
    (hgt : skewRotThreshold γ < ENNReal.ofReal lam) :
    ∃ (ρ : ℝ) (U : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
      1 < ρ ∧ IsOpen U ∧ Dense U ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 2), x₀ ≠ 0 → (x₀, 0) ∈ U ∧ (x₀, x₀) ∈ U) ∧
      ∀ ⦃x₀ xPrev : EuclideanSpace ℝ (Fin 2)⦄, (x₀, xPrev) ∈ U →
        (∃ c > 0, ∃ N : ℕ, ∀ k ≥ N,
          c * ρ ^ k ≤ ‖frbIter (ofFun ⇑(γ • planeRotJ)) ⇑planeRotJ lam x₀ xPrev k‖) ∧
        Tendsto (fun k ↦ ‖frbIter (ofFun ⇑(γ • planeRotJ)) ⇑planeRotJ lam x₀ xPrev k‖)
          atTop atTop ∧
        ¬ Tendsto (frbIter (ofFun ⇑(γ • planeRotJ)) ⇑planeRotJ lam x₀ xPrev) atTop (𝓝 0) ∧
        ¬ Tendsto (rfbIter (ofFun ⇑(γ • planeRotJ)) ⇑planeRotJ lam x₀ xPrev) atTop (𝓝 0) := by
  have hγ3 : γ < 3 := by
    by_contra hge; push Not at hge
    rw [skewRotThreshold_of_three_le hge] at hgt; exact not_top_lt hgt
  rw [skewRotThreshold_of_lt_three hγ3] at hgt
  have hrad_pos : 0 < (1 + γ) * (3 - γ) := by nlinarith
  have hlam_pos : 0 < lam := by
    by_contra hle; push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at hgt; exact not_lt_zero hgt
  have hprod_gt : 1 < (1 + γ) * (3 - γ) * lam ^ 2 := by
    have hlam_gt := (ENNReal.ofReal_lt_ofReal_iff hlam_pos).mp hgt
    have hmul : 1 < lam * Real.sqrt ((1 + γ) * (3 - γ)) :=
      (div_lt_iff₀ (Real.sqrt_pos.mpr hrad_pos)).mp hlam_gt
    have hsq : 1 ^ 2 < (lam * Real.sqrt ((1 + γ) * (3 - γ))) ^ 2 :=
      pow_lt_pow_left₀ hmul zero_le_one two_ne_zero
    rw [mul_pow, Real.sq_sqrt hrad_pos.le] at hsq; linarith
  have hp₂_ne := skewRotP2_ne_zero γ lam
  have hsc_neg : Complex.schurCohnBezoutian (skewRotP2 γ lam) (skewRotP1 lam) (skewRotP0 lam) <
      0 := by
    dsimp only [skewRotP2, skewRotP1, skewRotP0]
    rw [schurCohnBezoutian_skewRot]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hprod_gt)
  obtain ⟨r₁, r₂, _, hfac, hr₁_gt, hr₂_lt⟩ :=
    Complex.exists_distinct_roots_saddle_of_schurCohnBezoutian_neg hp₂_ne hsc_neg
  have hvieta_sum : -skewRotP1 lam / skewRotP2 γ lam = r₁ + r₂ := by
    have h0 := hfac 0; have h1 := hfac 1
    have hp₁_eq : skewRotP1 lam = -skewRotP2 γ lam * (r₁ + r₂) := by linear_combination h1 - h0
    rw [hp₁_eq]; field_simp [hp₂_ne]
  have hvieta_prod : -skewRotP0 lam / skewRotP2 γ lam = -(r₁ * r₂) := by
    have h0 := hfac 0
    have hp₀_eq : skewRotP0 lam = skewRotP2 γ lam * (r₁ * r₂) := by linear_combination h0
    rw [hp₀_eq]; field_simp [hp₂_ne]
  have hr₂_ne_one : r₂ ≠ 1 := fun heq ↦ by simp [heq] at hr₂_lt
  refine ⟨‖r₁‖, planeGenericPairSet r₂, hr₁_gt, isOpen_planeGenericPairSet r₂,
    dense_planeGenericPairSet r₂,
    fun x₀ hx₀ ↦ ⟨mem_planeGenericPairSet_zero_right hx₀ r₂,
      mem_planeGenericPairSet_diag hx₀ hr₂_ne_one⟩,
    fun x₀ xPrev hp ↦ ?_⟩
  have hpC : (planeComplexEquiv x₀, planeComplexEquiv xPrev) ∈ Complex.genericTwoStepSet r₂ :=
    mem_planeGenericPairSet_iff.mp hp
  have hnorm_eq : ∀ k : ℕ,
      ‖frbIter (ofFun ⇑(γ • planeRotJ)) ⇑planeRotJ lam x₀ xPrev k‖ =
        ‖Complex.twoStepRec (-skewRotP1 lam / skewRotP2 γ lam)
          (-skewRotP0 lam / skewRotP2 γ lam) (planeComplexEquiv x₀) (planeComplexEquiv xPrev) k‖ :=
    fun k ↦ by
      rw [← norm_planeComplexEquiv, planeComplexEquiv_frbIter_skewRot γ hlam_pos x₀ xPrev k]
  obtain ⟨c, hc, N, hN⟩ :=
    Complex.exists_geom_lower_bound_twoStepRec_of_saddle hr₁_gt hr₂_lt hvieta_sum hvieta_prod hpC
  have hatTop :
      Tendsto (fun k ↦ ‖frbIter (ofFun ⇑(γ • planeRotJ)) ⇑planeRotJ lam x₀ xPrev k‖)
        atTop atTop :=
    (Complex.tendsto_norm_twoStepRec_atTop_of_saddle hr₁_gt hr₂_lt hvieta_sum hvieta_prod hpC).congr
      fun k ↦ (hnorm_eq k).symm
  have hno_frb : ¬ Tendsto (frbIter (ofFun ⇑(γ • planeRotJ)) ⇑planeRotJ lam x₀ xPrev)
      atTop (𝓝 0) :=
    fun h0 ↦ not_tendsto_nhds_of_tendsto_atTop hatTop _ h0.norm
  have hno_rfb : ¬ Tendsto (rfbIter (ofFun ⇑(γ • planeRotJ)) ⇑planeRotJ lam x₀ xPrev)
      atTop (𝓝 0) := by
    have h1 : (⇑planeRotJ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
        ⇑((1 : ℝ) • planeRotJ) := by rw [one_smul]
    rw [h1, rfbIter_smul_planeRotJ_eq_frbIter, ← h1]; exact hno_frb
  exact ⟨⟨c, hc, N, fun k hk ↦ (hnorm_eq k).symm ▸ hN k hk⟩, hatTop, hno_frb, hno_rfb⟩

/-- Explicit on-circle characteristic root
$r_1^\star(\gamma) = \frac{1 - \gamma}{2} - i \frac{\sqrt{(1 + \gamma)(3 - \gamma)}}{2}$ at the
stability boundary $\lambda = \lambda^\star(\gamma)$ for $0 \le \gamma < 3$. -/
noncomputable def skewRotBoundaryRoot1 (γ : ℝ) : ℂ :=
  (((1 - γ) / 2 : ℝ) : ℂ) - Complex.I * ((Real.sqrt ((1 + γ) * (3 - γ)) / 2 : ℝ) : ℂ)

/-- Definitional unfolding of `MonotoneOperator.skewRotBoundaryRoot1`. -/
theorem skewRotBoundaryRoot1_def (γ : ℝ) :
    skewRotBoundaryRoot1 γ =
      (((1 - γ) / 2 : ℝ) : ℂ) - Complex.I * ((Real.sqrt ((1 + γ) * (3 - γ)) / 2 : ℝ) : ℂ) := rfl

/-- **Boundary unit-circle oscillation at $\lambda = \lambda^\star(\gamma)$**: for
$0 \le \gamma < 3$ and $\lambda = \frac{1}{\sqrt{(1 + \gamma)(3 - \gamma)}}$, the characteristic
equation has explicit unit-circle root `r₁ = skewRotBoundaryRoot1 γ` (`‖r₁‖ = 1`, `r₁ ≠ 1`) and
interior root `r₂` with `‖r₂‖ = lam / Real.sqrt (1 + γ ^ 2 * lam ^ 2) < 1`, and on the open dense
generic initial-data set `planeGenericPairSet r₂` neither FRB nor RFB converges. -/
theorem not_converge_frbIter_skewRot_at_threshold {γ : ℝ} (hγ : 0 ≤ γ) (hγ3 : γ < 3) :
    let lam : ℝ := 1 / Real.sqrt ((1 + γ) * (3 - γ))
    let r₁ : ℂ := skewRotBoundaryRoot1 γ
    ‖r₁‖ = 1 ∧ r₁ ≠ 1 ∧
      ∃ r₂ : ℂ,
        ‖r₂‖ = lam / Real.sqrt (1 + γ ^ 2 * lam ^ 2) ∧
        ‖r₂‖ < 1 ∧
        IsOpen (planeGenericPairSet r₂) ∧
        Dense (planeGenericPairSet r₂) ∧
        (∀ x₀ : EuclideanSpace ℝ (Fin 2), x₀ ≠ 0 →
          (x₀, 0) ∈ planeGenericPairSet r₂ ∧ (x₀, x₀) ∈ planeGenericPairSet r₂) ∧
        ∀ ⦃x₀ xPrev : EuclideanSpace ℝ (Fin 2)⦄, (x₀, xPrev) ∈ planeGenericPairSet r₂ →
          (¬ ∃ xStar, Tendsto (frbIter (ofFun ⇑(γ • planeRotJ)) ⇑planeRotJ lam x₀ xPrev)
            atTop (𝓝 xStar)) ∧
          ¬ Tendsto (frbIter (ofFun ⇑(γ • planeRotJ)) ⇑planeRotJ lam x₀ xPrev) atTop (𝓝 0) ∧
          ¬ Tendsto (rfbIter (ofFun ⇑(γ • planeRotJ)) ⇑planeRotJ lam x₀ xPrev) atTop (𝓝 0) := by
  let s : ℝ := Real.sqrt ((1 + γ) * (3 - γ))
  have hrad_pos : 0 < (1 + γ) * (3 - γ) := by nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
  have hs2 : s ^ 2 = (1 + γ) * (3 - γ) := Real.sq_sqrt hrad_pos.le
  let lam : ℝ := 1 / s
  have hlam_pos : 0 < lam := div_pos zero_lt_one hs_pos
  let r₁ : ℂ := skewRotBoundaryRoot1 γ
  have hr₁_norm : ‖r₁‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg r₁) zero_le_one).mp ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp only [r₁, skewRotBoundaryRoot1]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.sub_im,
      Complex.mul_im, one_mul]
    nlinarith [hs2]
  have hr₁_ne_one : r₁ ≠ 1 := by
    intro heq
    have him : r₁.im = -s / 2 := by dsimp only [r₁, skewRotBoundaryRoot1]; simp [neg_div]; rfl
    have h0 : r₁.im = 0 := by rw [heq]; simp
    linarith
  have hr₁_ne_zero : r₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hr₁_norm; norm_num at hr₁_norm
  have hp₂_ne := skewRotP2_ne_zero γ lam
  have hr₁_root : skewRotP2 γ lam * r₁ ^ 2 + skewRotP1 lam * r₁ + skewRotP0 lam = 0 := by
    apply Complex.ext
    · dsimp only [skewRotP2, skewRotP1, skewRotP0, r₁, skewRotBoundaryRoot1]
      simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.I_re, zero_mul,
        Complex.I_im, one_mul, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_self,
        add_zero, Complex.sub_re, sub_zero, Complex.sub_im, Complex.mul_im, Complex.add_im,
        Complex.one_im, zero_add, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
        Complex.im_ofNat, Complex.zero_re]
      dsimp only [lam]; field_simp [hs_pos.ne']; nlinarith [hs2]
    · dsimp only [skewRotP2, skewRotP1, skewRotP0, r₁, skewRotBoundaryRoot1]
      simp only [sq, Complex.add_im, Complex.mul_im, Complex.add_re, Complex.one_re,
        Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.sub_re, sub_zero,
        Complex.sub_im, Complex.one_im, zero_add, Complex.neg_re, Complex.neg_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.zero_im]
      dsimp only [lam]; field_simp [hs_pos.ne']; nlinarith [hs2]
  let r₂ : ℂ := skewRotP0 lam / (skewRotP2 γ lam * r₁)
  have hα : -skewRotP1 lam / skewRotP2 γ lam = r₁ + r₂ := by
    dsimp only [r₂]
    have hp₀_eq : skewRotP0 lam = -(skewRotP2 γ lam * r₁ ^ 2 + skewRotP1 lam * r₁) := by
      linear_combination hr₁_root
    rw [hp₀_eq]; field_simp [hp₂_ne, hr₁_ne_zero]; ring
  have hβ : -skewRotP0 lam / skewRotP2 γ lam = -(r₁ * r₂) := by
    dsimp only [r₂]; field_simp [hp₂_ne, hr₁_ne_zero]
  have hp₂_norm : ‖skewRotP2 γ lam‖ = Real.sqrt (1 + γ ^ 2 * lam ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    dsimp only [skewRotP2]; congr 1
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_self,
      add_zero, Complex.add_im, Complex.one_im, Complex.mul_im, zero_add]
    ring
  have hp₀_norm : ‖skewRotP0 lam‖ = lam := by
    dsimp only [skewRotP0]
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hlam_pos]
  have hr₂_norm : ‖r₂‖ = lam / Real.sqrt (1 + γ ^ 2 * lam ^ 2) := by
    dsimp only [r₂]; rw [norm_div, norm_mul, hp₀_norm, hp₂_norm, hr₁_norm, mul_one]
  have hr₂_lt : ‖r₂‖ < 1 := by
    rw [hr₂_norm, div_lt_one (by positivity)]
    have hlam2 : lam ^ 2 = 1 / ((1 + γ) * (3 - γ)) := by
      dsimp only [lam]; rw [div_pow, one_pow, hs2]
    have hsq : lam ^ 2 < 1 + γ ^ 2 * lam ^ 2 := by
      have hdiff : 1 + γ ^ 2 * lam ^ 2 - lam ^ 2 = 2 / (3 - γ) := by
        rw [hlam2]; field_simp [(by linarith : 1 + γ ≠ 0), (by linarith : 3 - γ ≠ 0)]; ring
      have hpos_diff : 0 < 2 / (3 - γ) := div_pos zero_lt_two (by linarith)
      linarith
    calc lam = Real.sqrt (lam ^ 2) := (Real.sqrt_sq hlam_pos.le).symm
      _ < Real.sqrt (1 + γ ^ 2 * lam ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg lam) hsq
  have hr₂_ne_one : r₂ ≠ 1 := fun heq ↦ by simp [heq] at hr₂_lt
  refine ⟨hr₁_norm, hr₁_ne_one, r₂, hr₂_norm, hr₂_lt, isOpen_planeGenericPairSet r₂,
    dense_planeGenericPairSet r₂,
    fun x₀ hx₀ ↦ ⟨mem_planeGenericPairSet_zero_right hx₀ r₂,
      mem_planeGenericPairSet_diag hx₀ hr₂_ne_one⟩,
    fun x₀ xPrev hp ↦ ?_⟩
  have hpC : (planeComplexEquiv x₀, planeComplexEquiv xPrev) ∈ Complex.genericTwoStepSet r₂ :=
    mem_planeGenericPairSet_iff.mp hp
  have hno_rec := Complex.not_exists_tendsto_twoStepRec_of_unitCircle
    hr₁_norm hr₁_ne_one hr₂_lt hα hβ hpC
  have hno_frb : ¬ ∃ xStar,
      Tendsto (frbIter (ofFun ⇑(γ • planeRotJ)) ⇑planeRotJ lam x₀ xPrev) atTop (𝓝 xStar) := by
    rw [exists_tendsto_plane_iff]
    simpa only [planeComplexEquiv_frbIter_skewRot γ hlam_pos x₀ xPrev] using hno_rec
  have hno_rfb0 : ¬ Tendsto (rfbIter (ofFun ⇑(γ • planeRotJ)) ⇑planeRotJ lam x₀ xPrev)
      atTop (𝓝 0) := by
    have h1 : (⇑planeRotJ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
        ⇑((1 : ℝ) • planeRotJ) := by rw [one_smul]
    rw [h1, rfbIter_smul_planeRotJ_eq_frbIter, ← h1]
    exact fun h0 ↦ hno_frb ⟨0, h0⟩
  exact ⟨hno_frb, fun h0 ↦ hno_frb ⟨0, h0⟩, hno_rfb0⟩

/-- At $\gamma = 0$ ($A = 0$, $B = J$), `skewRotThreshold 0 = ENNReal.ofReal (1 / Real.sqrt 3)`
(the Malitsky reflected-gradient constant). -/
@[simp]
theorem skewRotThreshold_zero : skewRotThreshold 0 = ENNReal.ofReal (1 / Real.sqrt 3) := by
  rw [skewRotThreshold_of_lt_three (by norm_num)]; norm_num

/-- At the matched skew $\gamma = 1$ ($A = J$, $B = J$),
`skewRotThreshold 1 = ENNReal.ofReal (1 / 2)`. -/
@[simp]
theorem skewRotThreshold_one : skewRotThreshold 1 = ENNReal.ofReal (1 / 2) := by
  rw [skewRotThreshold_of_lt_three (by norm_num), show (1 + (1 : ℝ)) * (3 - 1) = 4 by norm_num,
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]

/-- At $\gamma = 2$ ($A = 2 J$, $B = J$),
`skewRotThreshold 2 = ENNReal.ofReal (1 / Real.sqrt 3)`. -/
@[simp]
theorem skewRotThreshold_two : skewRotThreshold 2 = ENNReal.ofReal (1 / Real.sqrt 3) := by
  rw [skewRotThreshold_of_lt_three (by norm_num)]; norm_num

/-- Global lower bound over $\gamma \ge 0$: `ENNReal.ofReal (1 / 2) ≤ skewRotThreshold γ`. -/
theorem half_le_skewRotThreshold {γ : ℝ} (hγ : 0 ≤ γ) :
    ENNReal.ofReal (1 / 2) ≤ skewRotThreshold γ := by
  by_cases hγ3 : γ < 3
  · rw [skewRotThreshold_of_lt_three hγ3]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrad_pos : 0 < (1 + γ) * (3 - γ) := by nlinarith
    have hsqrt_le : Real.sqrt ((1 + γ) * (3 - γ)) ≤ 2 := by
      calc Real.sqrt ((1 + γ) * (3 - γ))
          ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (γ - 1)])
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hrad_pos) hsqrt_le
  · push Not at hγ3; rw [skewRotThreshold_of_three_le hγ3]; exact le_top

/-- For $\gamma \ge 0$, `skewRotThreshold γ = ENNReal.ofReal (1 / 2)` holds if and only if
$\gamma = 1$. -/
theorem skewRotThreshold_eq_half_iff {γ : ℝ} (hγ : 0 ≤ γ) :
    skewRotThreshold γ = ENNReal.ofReal (1 / 2) ↔ γ = 1 := by
  refine ⟨fun heq ↦ ?_, fun h1 ↦ h1 ▸ skewRotThreshold_one⟩
  by_cases hγ3 : γ < 3
  · rw [skewRotThreshold_of_lt_three hγ3] at heq
    have hrad_pos : 0 < (1 + γ) * (3 - γ) := by nlinarith
    have hreal : 1 / Real.sqrt ((1 + γ) * (3 - γ)) = 1 / 2 :=
      (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by norm_num)).mp heq
    have hsqrt_eq : Real.sqrt ((1 + γ) * (3 - γ)) = 2 := by
      have hpos := Real.sqrt_pos.mpr hrad_pos
      field_simp [hpos.ne'] at hreal; linarith
    have hprod_eq : (1 + γ) * (3 - γ) = 4 := by
      calc (1 + γ) * (3 - γ)
          = (Real.sqrt ((1 + γ) * (3 - γ))) ^ 2 := (Real.sq_sqrt hrad_pos.le).symm
        _ = 4 := by rw [hsqrt_eq]; norm_num
    nlinarith [show (γ - 1) ^ 2 = 0 by linarith]
  · push Not at hγ3
    rw [skewRotThreshold_of_three_le hγ3] at heq
    exact absurd heq.symm ENNReal.ofReal_ne_top

/-- Exact infimum of `skewRotThreshold` over $\gamma \ge 0$:
$\inf_{\gamma \ge 0} \lambda^\star(\gamma) = \frac{1}{2}$. -/
theorem sInf_skewRotThreshold_Ici :
    sInf (skewRotThreshold '' Set.Ici 0) = ENNReal.ofReal (1 / 2) := by
  refine le_antisymm ?_ ?_
  · rw [← skewRotThreshold_one]
    exact sInf_le ⟨1, Set.mem_Ici.mpr zero_le_one, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨γ, hγ, rfl⟩
    exact half_le_skewRotThreshold hγ

end SkewRotationFamily

end Papers.arxiv_2609_18373
