module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "The Domb Ap'ery-limit and a
   proof of the Ramanujan Machine conjecture Z2", arXiv:2604.06239,
   https://arxiv.org/abs/2604.06239. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.LevelRaise
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
public import TauCeti.NumberTheory.ModularForms.SturmBound

import PaperLib.NumberTheory.ModularForms.EtaPartition
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Level-6 Modular Parametrization and Weight-2 / Weight-4 $\Gamma_0(6)$ Identities

Formalizes the modular parametrization on $\Gamma_0(6)$ and the weight-$2$/weight-$4$ Eisenstein
identities from Section 3 of Alex Shvets's preprint *"The Domb Apéry-limit and a proof of the
Ramanujan Machine conjecture Z2"* (`arXiv:2604.06239`) under standard Lean axioms:

1. **Eta quotients $\xi(\tau)$ and $A(\tau)$**: `dombXi`, `dombA`, nonvanishing and holomorphy on
   $\mathbb{H}$, `1`-periodicity, cusp-function analyticity at $q = 0$, and $i\infty$ limits.
2. **Weight-$2$ and weight-$4$ forms on $\Gamma_0(6)$**: corrected Eisenstein differences
   `dombC2`, `dombC3`, `dombC6`, weight-$2$ combinations `dombA0`, `dombX0`, `dombD0`, `dombM0`,
   the weight-$4$ Eisenstein combination `dombG` / `dombGModularForm`, and weight-$4$ Sturm-bound
   identities (`dombD0_sq`, `dombD0_mul_dombX0`, Serre derivatives).
3. **Global identifications and differential relations**: `dombA_eq_dombA0`, `dombAModularForm`,
   `dombA_mul_dombXi_eq_dombX0`, $\Gamma_0(6)$-invariance of $\xi$ (`dombXi_Gamma0_invariant`),
   $(D\xi / \xi)^2 = A^2(1 - 4\xi)(1 - 16\xi)$, $(D\xi / \xi) A \xi = -g$, and the
   normalized-derivative system for $D_0$ and $\frac{1}{6}E_2 + M_0$.

## Main declarations

- `dombXi`, `dombXi_def`, `dombXi_apply`, `dombXi_ne_zero`, `mdifferentiable_dombXi`,
  `periodic_dombXi`, `analyticAt_cuspFunction_dombXi`, `cuspFunction_dombXi_zero`,
  `deriv_cuspFunction_dombXi_zero`, `tendsto_dombXi_atImInfty`,
  `tendsto_dombXi_div_qParam_atImInfty`.
- `dombA`, `dombA_def`, `dombA_apply`, `dombA_ne_zero`, `mdifferentiable_dombA`,
  `periodic_dombA`, `analyticAt_cuspFunction_dombA`, `cuspFunction_dombA_zero`,
  `tendsto_dombA_atImInfty`.
- `dombGamma06`, `dombC2`, `dombC3`, `dombC6`, `dombA0`, `dombX0`, `dombD0`, `dombM0`,
  `dombGModularForm`, `dombG`, `dombG_def`, `dombG_apply`.
- `normalizedDerivOfComplex_dombA`, `normalizedDerivOfComplex_dombXi`, `dombA_eq_dombA0`,
  `dombAModularForm`, `coe_dombAModularForm`, `dombAModularForm_apply`,
  `dombA_mul_dombXi_eq_dombX0`, `dombXi_eq_dombX0_div_dombA`, `dombXi_Gamma0_invariant`,
  `normalizedDerivOfComplex_dombXi_div_sq`,
  `normalizedDerivOfComplex_dombXi_div_mul_dombA_mul_dombXi`,
  `normalizedDerivOfComplex_dombD0`, `normalizedDerivOfComplex_dombLogDeriv`,
  `dombG_eq_neg_dombD0_mul_dombA_mul_dombXi`, `periodic_dombG`, `qExpansion_coeff_dombG`.

## Source correspondence

- `\eqref{eq:xi-def}`: `dombXi`, `dombA`.
- `\eqref{eq:g-def}`: `dombGModularForm`, `dombG`.
- `\eqref{eq:phi-def}` (modular relations for `\xi`, `D\xi / \xi`, `A`, and `g`):
  `dombA_eq_dombA0`, `dombA_mul_dombXi_eq_dombX0`, `dombXi_Gamma0_invariant`,
  `normalizedDerivOfComplex_dombXi_div_sq`,
  `normalizedDerivOfComplex_dombXi_div_mul_dombA_mul_dombXi`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2604_06239

open UpperHalfPlane hiding I
open Complex Real Filter Matrix Matrix.SpecialLinearGroup CongruenceSubgroup ModularForm
open EisensteinSeries Derivative TauCeti
open scoped Manifold MatrixGroups ModularForm Topology ArithmeticFunction.sigma Pointwise

local notation "𝕢" => Function.Periodic.qParam

/-! ### 1. The Eta Quotients $\xi(\tau)$ and $A(\tau)$ and Their Cusp Functions -/

section EtaQuotients

private lemma natCast_mul_mem_upperHalfPlaneSet {d : ℕ} (hd : 0 < d) (τ : ℍ) :
    (d : ℂ) * (τ : ℂ) ∈ upperHalfPlaneSet := by
  change 0 < ((d : ℂ) * (τ : ℂ)).im
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  simpa [Complex.mul_im] using mul_pos hd' τ.im_pos

private lemma eta_nat_mul_ne_zero {d : ℕ} (hd : 0 < d) (τ : ℍ) :
    η ((d : ℂ) * (τ : ℂ)) ≠ 0 :=
  eta_ne_zero (natCast_mul_mem_upperHalfPlaneSet hd τ)

private lemma eta_nat_mul_mdifferentiable {d : ℕ} (hd : 0 < d) :
    MDiff (fun τ : ℍ ↦ η ((d : ℂ) * (τ : ℂ))) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have hmem := natCast_mul_mem_upperHalfPlaneSet hd ⟨z, hz⟩
  have hcomp : HasDerivAt (fun w : ℂ ↦ η ((d : ℂ) * w))
      (deriv η ((d : ℂ) * z) * (d : ℂ)) z :=
    (differentiableAt_eta_of_mem_upperHalfPlaneSet hmem).hasDerivAt.comp z
      ((hasDerivAt_id z).const_mul (d : ℂ) |>.congr_deriv (mul_one _))
  exact (hcomp.differentiableAt.differentiableWithinAt).congr
    (fun w hw ↦ by simp [ofComplex_apply_of_im_pos hw])
    (by simp [ofComplex_apply_of_im_pos hz])

/-- The Hauptmodul parameter $\xi(\tau) = -\frac{\eta(2\tau)^6 \eta(6\tau)^6}
{\eta(\tau)^6 \eta(3\tau)^6}$ on $\mathbb{H}$. -/
@[expose] def dombXi (τ : ℍ) : ℂ :=
  -(η (2 * (τ : ℂ)) ^ 6 * η (6 * (τ : ℂ)) ^ 6) /
    (η (τ : ℂ) ^ 6 * η (3 * (τ : ℂ)) ^ 6)

/-- Definitional unfolding of `dombXi`. -/
theorem dombXi_def :
    dombXi = fun τ : ℍ ↦
      -(η (2 * (τ : ℂ)) ^ 6 * η (6 * (τ : ℂ)) ^ 6) /
        (η (τ : ℂ) ^ 6 * η (3 * (τ : ℂ)) ^ 6) :=
  rfl

/-- Pointwise evaluation formula for `dombXi`. -/
@[simp, grind =]
theorem dombXi_apply (τ : ℍ) :
    dombXi τ =
      -(η (2 * (τ : ℂ)) ^ 6 * η (6 * (τ : ℂ)) ^ 6) /
        (η (τ : ℂ) ^ 6 * η (3 * (τ : ℂ)) ^ 6) :=
  rfl

/-- The weight-$2$ eta quotient $A(\tau) = \frac{\eta(\tau)^4 \eta(3\tau)^4}
{\eta(2\tau)^2 \eta(6\tau)^2}$ on $\mathbb{H}$. -/
@[expose] def dombA (τ : ℍ) : ℂ :=
  (η (τ : ℂ) ^ 4 * η (3 * (τ : ℂ)) ^ 4) /
    (η (2 * (τ : ℂ)) ^ 2 * η (6 * (τ : ℂ)) ^ 2)

/-- Definitional unfolding of `dombA`. -/
theorem dombA_def :
    dombA = fun τ : ℍ ↦
      (η (τ : ℂ) ^ 4 * η (3 * (τ : ℂ)) ^ 4) /
        (η (2 * (τ : ℂ)) ^ 2 * η (6 * (τ : ℂ)) ^ 2) :=
  rfl

/-- Pointwise evaluation formula for `dombA`. -/
@[simp, grind =]
theorem dombA_apply (τ : ℍ) :
    dombA τ =
      (η (τ : ℂ) ^ 4 * η (3 * (τ : ℂ)) ^ 4) /
        (η (2 * (τ : ℂ)) ^ 2 * η (6 * (τ : ℂ)) ^ 2) :=
  rfl

/-- `dombXi` is nonvanishing throughout $\mathbb{H}$. -/
theorem dombXi_ne_zero (τ : ℍ) : dombXi τ ≠ 0 := by
  have h1 : η (τ : ℂ) ≠ 0 := by simpa using eta_nat_mul_ne_zero (d := 1) (by decide) τ
  have h2 : η (2 * (τ : ℂ)) ≠ 0 := by simpa using eta_nat_mul_ne_zero (d := 2) (by decide) τ
  have h3 : η (3 * (τ : ℂ)) ≠ 0 := by simpa using eta_nat_mul_ne_zero (d := 3) (by decide) τ
  have h6 : η (6 * (τ : ℂ)) ≠ 0 := by simpa using eta_nat_mul_ne_zero (d := 6) (by decide) τ
  rw [dombXi_apply]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 6 h6)))
    (mul_ne_zero (pow_ne_zero 6 h1) (pow_ne_zero 6 h3))

/-- `dombA` is nonvanishing throughout $\mathbb{H}$. -/
theorem dombA_ne_zero (τ : ℍ) : dombA τ ≠ 0 := by
  have h1 : η (τ : ℂ) ≠ 0 := by simpa using eta_nat_mul_ne_zero (d := 1) (by decide) τ
  have h2 : η (2 * (τ : ℂ)) ≠ 0 := by simpa using eta_nat_mul_ne_zero (d := 2) (by decide) τ
  have h3 : η (3 * (τ : ℂ)) ≠ 0 := by simpa using eta_nat_mul_ne_zero (d := 3) (by decide) τ
  have h6 : η (6 * (τ : ℂ)) ≠ 0 := by simpa using eta_nat_mul_ne_zero (d := 6) (by decide) τ
  rw [dombA_apply]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero 4 h1) (pow_ne_zero 4 h3))
    (mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 2 h6))

/-- `dombXi` is holomorphic on $\mathbb{H}$. -/
theorem mdifferentiable_dombXi : MDiff dombXi := by
  have h1 : MDiff (fun τ : ℍ ↦ η (τ : ℂ)) := by
    simpa using eta_nat_mul_mdifferentiable (d := 1) (by decide)
  have h2 : MDiff (fun τ : ℍ ↦ η (2 * (τ : ℂ))) := by
    simpa using eta_nat_mul_mdifferentiable (d := 2) (by decide)
  have h3 : MDiff (fun τ : ℍ ↦ η (3 * (τ : ℂ))) := by
    simpa using eta_nat_mul_mdifferentiable (d := 3) (by decide)
  have h6 : MDiff (fun τ : ℍ ↦ η (6 * (τ : ℂ))) := by
    simpa using eta_nat_mul_mdifferentiable (d := 6) (by decide)
  refine (((h2.pow 6).mul (h6.pow 6)).neg).div ((h1.pow 6).mul (h3.pow 6)) fun τ ↦ ?_
  have h1z : η (τ : ℂ) ≠ 0 := by simpa using eta_nat_mul_ne_zero (d := 1) (by decide) τ
  have h3z : η (3 * (τ : ℂ)) ≠ 0 := by simpa using eta_nat_mul_ne_zero (d := 3) (by decide) τ
  exact mul_ne_zero (pow_ne_zero 6 h1z) (pow_ne_zero 6 h3z)

/-- `dombA` is holomorphic on $\mathbb{H}$. -/
theorem mdifferentiable_dombA : MDiff dombA := by
  have h1 : MDiff (fun τ : ℍ ↦ η (τ : ℂ)) := by
    simpa using eta_nat_mul_mdifferentiable (d := 1) (by decide)
  have h2 : MDiff (fun τ : ℍ ↦ η (2 * (τ : ℂ))) := by
    simpa using eta_nat_mul_mdifferentiable (d := 2) (by decide)
  have h3 : MDiff (fun τ : ℍ ↦ η (3 * (τ : ℂ))) := by
    simpa using eta_nat_mul_mdifferentiable (d := 3) (by decide)
  have h6 : MDiff (fun τ : ℍ ↦ η (6 * (τ : ℂ))) := by
    simpa using eta_nat_mul_mdifferentiable (d := 6) (by decide)
  refine ((h1.pow 4).mul (h3.pow 4)).div ((h2.pow 2).mul (h6.pow 2)) fun τ ↦ ?_
  have h2z : η (2 * (τ : ℂ)) ≠ 0 := by simpa using eta_nat_mul_ne_zero (d := 2) (by decide) τ
  have h6z : η (6 * (τ : ℂ)) ≠ 0 := by simpa using eta_nat_mul_ne_zero (d := 6) (by decide) τ
  exact mul_ne_zero (pow_ne_zero 2 h2z) (pow_ne_zero 2 h6z)

private noncomputable def etaProd (q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - q ^ (n + 1))

private lemma etaProd_zero : etaProd 0 = 1 := by
  simp [etaProd]

private lemma etaProd_ne_zero {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) :
    etaProd q ≠ 0 := by
  have hq' : ‖q‖ < 1 := by simpa using hq
  refine tprod_one_add_ne_zero_of_summable (f := fun n : ℕ ↦ -q ^ (n + 1)) ?_ ?_
  · intro n h0
    have hq1 : ‖q ^ (n + 1)‖ = ‖q‖ ^ (n + 1) := norm_pow q (n + 1)
    have hlt : ‖q‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq' (Nat.succ_ne_zero n)
    have heq : q ^ (n + 1) = 1 := by linear_combination -h0
    rw [← hq1, heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  · simpa [norm_neg, summable_nat_add_iff 1] using
      summable_geometric_of_lt_one (norm_nonneg q) hq'

private lemma differentiableOn_etaProd :
    DifferentiableOn ℂ etaProd (Metric.ball (0 : ℂ) 1) :=
  differentiableOn_tprod_one_sub_pow

private lemma analyticOnNhd_etaProd :
    AnalyticOnNhd ℂ etaProd (Metric.ball (0 : ℂ) 1) :=
  differentiableOn_etaProd.analyticOnNhd Metric.isOpen_ball

private lemma qParam_one_nat_mul (d : ℕ) (z : ℂ) :
    𝕢 1 ((d : ℂ) * z) = 𝕢 1 z ^ d := by
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma eta_nat_mul_eq (d : ℕ) (τ : ℍ) :
    ModularForm.eta ((d : ℂ) * (τ : ℂ)) =
      𝕢 24 ((d : ℂ) * (τ : ℂ)) * etaProd (𝕢 1 (τ : ℂ) ^ d) := by
  simp only [ModularForm.eta, etaProd, eta_q_eq_pow, ← qParam_one_nat_mul]

private noncomputable def cuspXiModel (q : ℂ) : ℂ :=
  -q * (etaProd (q ^ 2) ^ 6 * etaProd (q ^ 6) ^ 6) /
    (etaProd q ^ 6 * etaProd (q ^ 3) ^ 6)

private noncomputable def cuspAModel (q : ℂ) : ℂ :=
  (etaProd q ^ 4 * etaProd (q ^ 3) ^ 4) /
    (etaProd (q ^ 2) ^ 2 * etaProd (q ^ 6) ^ 2)

private lemma pow_mem_ball_one {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) {d : ℕ} (hd : 0 < d) :
    q ^ d ∈ Metric.ball (0 : ℂ) 1 := by
  have hq' : ‖q‖ < 1 := by simpa using hq
  simpa [Metric.mem_ball, dist_zero_right, norm_pow] using
    pow_lt_one₀ (norm_nonneg q) hq' hd.ne'

private lemma analyticOnNhd_etaProd_pow {d : ℕ} (hd : 0 < d) :
    AnalyticOnNhd ℂ (fun q : ℂ ↦ etaProd (q ^ d)) (Metric.ball (0 : ℂ) 1) :=
  DifferentiableOn.analyticOnNhd (fun q hq ↦ ((differentiableOn_etaProd.differentiableAt
    (Metric.isOpen_ball.mem_nhds (pow_mem_ball_one hq hd))).comp q
    (differentiableAt_id.pow d)).differentiableWithinAt) Metric.isOpen_ball

private lemma analyticOnNhd_cuspXiModel :
    AnalyticOnNhd ℂ cuspXiModel (Metric.ball (0 : ℂ) 1) := by
  have h1 : AnalyticOnNhd ℂ etaProd (Metric.ball (0 : ℂ) 1) := analyticOnNhd_etaProd
  have h2 := analyticOnNhd_etaProd_pow (d := 2) (by decide)
  have h3 := analyticOnNhd_etaProd_pow (d := 3) (by decide)
  have h6 := analyticOnNhd_etaProd_pow (d := 6) (by decide)
  exact ((analyticOnNhd_id.neg.mul ((h2.pow 6).mul (h6.pow 6))).div
    ((h1.pow 6).mul (h3.pow 6)) fun q hq ↦
      mul_ne_zero (pow_ne_zero 6 (etaProd_ne_zero hq))
        (pow_ne_zero 6 (etaProd_ne_zero (pow_mem_ball_one hq (by decide)))))

private lemma analyticOnNhd_cuspAModel :
    AnalyticOnNhd ℂ cuspAModel (Metric.ball (0 : ℂ) 1) := by
  have h1 : AnalyticOnNhd ℂ etaProd (Metric.ball (0 : ℂ) 1) := analyticOnNhd_etaProd
  have h2 := analyticOnNhd_etaProd_pow (d := 2) (by decide)
  have h3 := analyticOnNhd_etaProd_pow (d := 3) (by decide)
  have h6 := analyticOnNhd_etaProd_pow (d := 6) (by decide)
  exact (((h1.pow 4).mul (h3.pow 4)).div ((h2.pow 2).mul (h6.pow 2)) fun q hq ↦
    mul_ne_zero (pow_ne_zero 2 (etaProd_ne_zero (pow_mem_ball_one hq (by decide))))
      (pow_ne_zero 2 (etaProd_ne_zero (pow_mem_ball_one hq (by decide)))))

private lemma dombXi_eq_cuspXiModel (τ : ℍ) :
    dombXi τ = cuspXiModel (𝕢 1 (τ : ℂ)) := by
  rw [dombXi_apply, cuspXiModel]
  have h1 := eta_nat_mul_eq 1 τ; have h2 := eta_nat_mul_eq 2 τ
  have h3 := eta_nat_mul_eq 3 τ; have h6 := eta_nat_mul_eq 6 τ
  simp only [Nat.cast_one, one_mul, pow_one] at h1
  push_cast at h2 h3 h6
  have hq : (𝕢 24 (2 * (τ : ℂ)) ^ 6 * 𝕢 24 (6 * (τ : ℂ)) ^ 6) /
      (𝕢 24 (τ : ℂ) ^ 6 * 𝕢 24 (3 * (τ : ℂ)) ^ 6) = 𝕢 1 (τ : ℂ) := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul,
      ← Complex.exp_add, ← Complex.exp_sub]
    congr 1; push_cast; ring
  have hd1 : 𝕢 24 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hd3 : 𝕢 24 (3 * (τ : ℂ)) ≠ 0 := Function.Periodic.qParam_ne_zero _
  rw [h1, h2, h3, h6, ← hq]; field_simp [hd1, hd3]

private lemma dombA_eq_cuspAModel (τ : ℍ) :
    dombA τ = cuspAModel (𝕢 1 (τ : ℂ)) := by
  rw [dombA_apply, cuspAModel]
  have h1 := eta_nat_mul_eq 1 τ; have h2 := eta_nat_mul_eq 2 τ
  have h3 := eta_nat_mul_eq 3 τ; have h6 := eta_nat_mul_eq 6 τ
  simp only [Nat.cast_one, one_mul, pow_one] at h1
  push_cast at h2 h3 h6
  have hq : (𝕢 24 (τ : ℂ) ^ 4 * 𝕢 24 (3 * (τ : ℂ)) ^ 4) =
      (𝕢 24 (2 * (τ : ℂ)) ^ 2 * 𝕢 24 (6 * (τ : ℂ)) ^ 2) := by
    apply eq_of_div_eq_one
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add,
      ← Complex.exp_sub, ← Complex.exp_zero]
    congr 1; push_cast; ring
  have hd2 : 𝕢 24 (2 * (τ : ℂ)) ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hd6 : 𝕢 24 (6 * (τ : ℂ)) ≠ 0 := Function.Periodic.qParam_ne_zero _
  rw [h1, h2, h3, h6]
  calc ((𝕢 24 (τ : ℂ) * etaProd (𝕢 1 (τ : ℂ))) ^ 4 *
        (𝕢 24 (3 * (τ : ℂ)) * etaProd (𝕢 1 (τ : ℂ) ^ 3)) ^ 4) /
      ((𝕢 24 (2 * (τ : ℂ)) * etaProd (𝕢 1 (τ : ℂ) ^ 2)) ^ 2 *
        (𝕢 24 (6 * (τ : ℂ)) * etaProd (𝕢 1 (τ : ℂ) ^ 6)) ^ 2)
      = (𝕢 24 (τ : ℂ) ^ 4 * 𝕢 24 (3 * (τ : ℂ)) ^ 4) *
          (etaProd (𝕢 1 (τ : ℂ)) ^ 4 * etaProd (𝕢 1 (τ : ℂ) ^ 3) ^ 4) /
          ((𝕢 24 (2 * (τ : ℂ)) ^ 2 * 𝕢 24 (6 * (τ : ℂ)) ^ 2) *
            (etaProd (𝕢 1 (τ : ℂ) ^ 2) ^ 2 * etaProd (𝕢 1 (τ : ℂ) ^ 6) ^ 2)) := by ring
    _ = _ := by
          rw [hq]; field_simp [hd2, hd6]
          have hq6 : 𝕢 24 ((τ : ℂ) * 6) ≠ 0 := Function.Periodic.qParam_ne_zero _
          field_simp [hq6]

private lemma qParam_one_vadd_one (τ : ℍ) :
    𝕢 1 (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) = 𝕢 1 (τ : ℂ) := by
  simp [Function.Periodic.qParam, mul_add, Complex.exp_add, Complex.exp_two_pi_mul_I]

/-- `dombXi` is `1`-periodic through `ofComplex`. -/
theorem periodic_dombXi : Function.Periodic (dombXi ∘ ofComplex) 1 := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  rw [dombXi_eq_cuspXiModel, dombXi_eq_cuspXiModel, qParam_one_vadd_one]

/-- `dombA` is `1`-periodic through `ofComplex`. -/
theorem periodic_dombA : Function.Periodic (dombA ∘ ofComplex) 1 := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  rw [dombA_eq_cuspAModel, dombA_eq_cuspAModel, qParam_one_vadd_one]

private lemma cuspFunction_eventuallyEq_of_model {f : ℍ → ℂ} {m : ℂ → ℂ}
    (hmodel : ∀ τ : ℍ, f τ = m (𝕢 1 (τ : ℂ))) (hcont : ContinuousAt m 0) :
    cuspFunction 1 f =ᶠ[𝓝 0] m := by
  have hev_ne : cuspFunction 1 f =ᶠ[𝓝[≠] 0] m := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq0 hq
    have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (mem_ball_zero_iff.mp hq) hq0
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq0, ofComplex_apply_of_im_pos him,
      hmodel, Function.Periodic.qParam_right_inv one_ne_zero hq0]
  have h0 : cuspFunction 1 f 0 = m 0 := by
    rw [cuspFunction, Function.Periodic.cuspFunction_zero_eq_limUnder_nhds_ne]
    exact ((hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_ne.symm).limUnder_eq
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
  by_cases hq0 : q = 0
  · subst hq0; exact h0
  · have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (mem_ball_zero_iff.mp hq) hq0
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq0, ofComplex_apply_of_im_pos him,
      hmodel, Function.Periodic.qParam_right_inv one_ne_zero hq0]

private lemma cuspFunction_dombXi_eventuallyEq :
    cuspFunction 1 dombXi =ᶠ[𝓝 0] cuspXiModel :=
  cuspFunction_eventuallyEq_of_model dombXi_eq_cuspXiModel
    (analyticOnNhd_cuspXiModel 0 (Metric.mem_ball_self one_pos)).continuousAt

private lemma cuspFunction_dombA_eventuallyEq :
    cuspFunction 1 dombA =ᶠ[𝓝 0] cuspAModel :=
  cuspFunction_eventuallyEq_of_model dombA_eq_cuspAModel
    (analyticOnNhd_cuspAModel 0 (Metric.mem_ball_self one_pos)).continuousAt

/-- `cuspFunction 1 dombXi` is complex-analytic at `0`. -/
theorem analyticAt_cuspFunction_dombXi : AnalyticAt ℂ (cuspFunction 1 dombXi) 0 :=
  (analyticOnNhd_cuspXiModel 0 (Metric.mem_ball_self one_pos)).congr
    cuspFunction_dombXi_eventuallyEq.symm

/-- `cuspFunction 1 dombA` is complex-analytic at `0`. -/
theorem analyticAt_cuspFunction_dombA : AnalyticAt ℂ (cuspFunction 1 dombA) 0 :=
  (analyticOnNhd_cuspAModel 0 (Metric.mem_ball_self one_pos)).congr
    cuspFunction_dombA_eventuallyEq.symm

/-- `cuspFunction 1 dombXi 0 = 0`. -/
@[simp]
theorem cuspFunction_dombXi_zero : cuspFunction 1 dombXi 0 = 0 := by
  rw [cuspFunction_dombXi_eventuallyEq.eq_of_nhds, cuspXiModel]
  simp [etaProd_zero]

/-- `deriv (cuspFunction 1 dombXi) 0 = -1`. -/
@[simp]
theorem deriv_cuspFunction_dombXi_zero : deriv (cuspFunction 1 dombXi) 0 = -1 := by
  rw [cuspFunction_dombXi_eventuallyEq.deriv_eq]
  let g : ℂ → ℂ := fun q ↦
    -(etaProd (q ^ 2) ^ 6 * etaProd (q ^ 6) ^ 6) /
      (etaProd q ^ 6 * etaProd (q ^ 3) ^ 6)
  have hg_an : AnalyticAt ℂ g 0 := by
    have h1 := analyticOnNhd_etaProd 0 (Metric.mem_ball_self one_pos)
    have h2 := analyticOnNhd_etaProd_pow (d := 2) (by decide) 0 (Metric.mem_ball_self one_pos)
    have h3 := analyticOnNhd_etaProd_pow (d := 3) (by decide) 0 (Metric.mem_ball_self one_pos)
    have h6 := analyticOnNhd_etaProd_pow (d := 6) (by decide) 0 (Metric.mem_ball_self one_pos)
    exact ((h2.pow 6).mul (h6.pow 6)).neg.div ((h1.pow 6).mul (h3.pow 6))
      (by simp [etaProd_zero])
  have hmul : cuspXiModel = fun q ↦ q * g q := by
    ext q
    simp [cuspXiModel, g]
    ring
  have hd : HasDerivAt (fun q ↦ q * g q) (1 * g 0 + 0 * deriv g 0) 0 :=
    (hasDerivAt_id (0 : ℂ)).mul hg_an.differentiableAt.hasDerivAt
  rw [hmul, hd.deriv]
  simp [g, etaProd_zero]

/-- `cuspFunction 1 dombA 0 = 1`. -/
@[simp]
theorem cuspFunction_dombA_zero : cuspFunction 1 dombA 0 = 1 := by
  rw [cuspFunction_dombA_eventuallyEq.eq_of_nhds, cuspAModel]
  simp [etaProd_zero]

/-- `dombXi τ → 0` as `Im τ → ∞`. -/
theorem tendsto_dombXi_atImInfty : Tendsto dombXi atImInfty (𝓝 0) := by
  have hq := UpperHalfPlane.qParam_tendsto_atImInfty one_pos
  have hcont : ContinuousAt cuspXiModel 0 :=
    (analyticOnNhd_cuspXiModel 0 (Metric.mem_ball_self one_pos)).continuousAt
  have h0 : cuspXiModel 0 = 0 := by simp [cuspXiModel]
  rw [← h0]
  exact (hcont.tendsto.comp hq).congr fun τ ↦ (dombXi_eq_cuspXiModel τ).symm

/-- `dombA τ → 1` as `Im τ → ∞`. -/
theorem tendsto_dombA_atImInfty : Tendsto dombA atImInfty (𝓝 1) := by
  have hq := UpperHalfPlane.qParam_tendsto_atImInfty one_pos
  have hcont : ContinuousAt cuspAModel 0 :=
    (analyticOnNhd_cuspAModel 0 (Metric.mem_ball_self one_pos)).continuousAt
  have h0 : cuspAModel 0 = 1 := by simp [cuspAModel, etaProd_zero]
  rw [← h0]
  exact (hcont.tendsto.comp hq).congr fun τ ↦ (dombA_eq_cuspAModel τ).symm

/-- `dombXi τ / q(τ) → -1` as `Im τ → ∞`. -/
theorem tendsto_dombXi_div_qParam_atImInfty :
    Tendsto (fun τ : ℍ ↦ dombXi τ / 𝕢 1 (τ : ℂ)) atImInfty (𝓝 (-1)) := by
  have hq := UpperHalfPlane.qParam_tendsto_atImInfty one_pos
  let g : ℂ → ℂ := fun q ↦
    -(etaProd (q ^ 2) ^ 6 * etaProd (q ^ 6) ^ 6) /
      (etaProd q ^ 6 * etaProd (q ^ 3) ^ 6)
  have hcont : ContinuousAt g 0 := by
    have h1 := analyticOnNhd_etaProd 0 (Metric.mem_ball_self one_pos)
    have h2 := analyticOnNhd_etaProd_pow (d := 2) (by decide) 0 (Metric.mem_ball_self one_pos)
    have h3 := analyticOnNhd_etaProd_pow (d := 3) (by decide) 0 (Metric.mem_ball_self one_pos)
    have h6 := analyticOnNhd_etaProd_pow (d := 6) (by decide) 0 (Metric.mem_ball_self one_pos)
    exact (((h2.pow 6).mul (h6.pow 6)).neg.div ((h1.pow 6).mul (h3.pow 6))
      (by simp [etaProd_zero])).continuousAt
  have hg0 : g 0 = -1 := by simp [g, etaProd_zero]
  rw [← hg0]
  refine (hcont.tendsto.comp hq).congr fun τ ↦ ?_
  rw [dombXi_eq_cuspXiModel, cuspXiModel]
  have hq0 : 𝕢 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  dsimp only [Function.comp_apply, g]
  field_simp [hq0]

end EtaQuotients

/-! ### 2. Weight-2 and Weight-4 Modular Forms on $\Gamma_0(6)$ and Sturm Identities -/

section Gamma0Six

/-- The subgroup image of $\Gamma_0(6)$ in $\mathrm{GL}_2(\mathbb{R})$. -/
abbrev dombGamma06 : Subgroup (GL (Fin 2) ℝ) :=
  (CongruenceSubgroup.Gamma0 6).map (mapGL ℝ)

private lemma dombGamma06_le_SL : dombGamma06 ≤ 𝒮ℒ := by
  rintro _ ⟨γ, -, rfl⟩
  exact ⟨γ, rfl⟩

private lemma one_mem_strictPeriods_dombGamma06 :
    (1 : ℝ) ∈ dombGamma06.strictPeriods :=
  one_mem_strictPeriods_Gamma0_map 6

private lemma strictWidthInfty_dombGamma06 :
    dombGamma06.strictWidthInfty = 1 :=
  CongruenceSubgroup.strictWidthInfty_Gamma0 6

private lemma index_Gamma0_six : (CongruenceSubgroup.Gamma0 6).index = 12 := by
  have h23 : Nat.Coprime 2 3 := by decide
  have hmul := CongruenceSubgroup.Gamma0_index_mul_of_coprime h23
  rw [show (2 * 3 : ℕ) = 6 by norm_num,
    CongruenceSubgroup.Gamma0_prime_index 2 Nat.prime_two,
    CongruenceSubgroup.Gamma0_prime_index 3 (by decide : Nat.Prime 3)] at hmul
  norm_num at hmul
  exact hmul

private lemma card_quotient_dombGamma06 :
    Nat.card (𝒮ℒ ⧸ dombGamma06.subgroupOf 𝒮ℒ) = 12 := by
  have h := Subgroup.index_eq_card (H := dombGamma06.subgroupOf 𝒮ℒ)
  rw [← h, ← Subgroup.relIndex,
    MonoidHom.range_eq_map (Matrix.SpecialLinearGroup.mapGL ℝ), ← Subgroup.relIndex_comap,
    Subgroup.comap_map_eq_self_of_injective Matrix.SpecialLinearGroup.mapGL_injective,
    Subgroup.relIndex_top_right]
  exact index_Gamma0_six

private lemma eq_of_sturm_bound_weight4
    (f g : ModularForm dombGamma06 4)
    (h : ∀ i ≤ 4, (qExpansion 1 f).coeff i = (qExpansion 1 g).coeff i) : f = g := by
  refine ModularForm.eq_of_sturm_bound f g fun i hi ↦ ?_
  rw [strictWidthInfty_dombGamma06]
  rw [card_quotient_dombGamma06] at hi
  exact h i (by norm_num at hi; exact hi)

private lemma Gamma0_six_le_Gamma0 (t : ℕ) (ht : t ∣ 6) :
    dombGamma06 ≤ (CongruenceSubgroup.Gamma0 t).map (mapGL ℝ) :=
  Subgroup.map_mono (CongruenceSubgroup.Gamma0_le_Gamma0_of_dvd ht)

/-- Corrected weight-$2$ Eisenstein series $E_2(\tau) - 2 E_2(2\tau)$ on $\Gamma_0(6)$. -/
def dombC2 : ModularForm dombGamma06 2 :=
  ModularForm.restrict (Gamma0_six_le_Gamma0 2 (by decide))
    (TauCeti.EisensteinSeries.correctedE2 2)

/-- Corrected weight-$2$ Eisenstein series $E_2(\tau) - 3 E_2(3\tau)$ on $\Gamma_0(6)$. -/
def dombC3 : ModularForm dombGamma06 2 :=
  ModularForm.restrict (Gamma0_six_le_Gamma0 3 (by decide))
    (TauCeti.EisensteinSeries.correctedE2 3)

/-- Corrected weight-$2$ Eisenstein series $E_2(\tau) - 6 E_2(6\tau)$ on $\Gamma_0(6)$. -/
def dombC6 : ModularForm dombGamma06 2 :=
  ModularForm.restrict (Gamma0_six_le_Gamma0 6 (by decide))
    (TauCeti.EisensteinSeries.correctedE2 6)

@[simp]
theorem dombC2_apply (τ : ℍ) :
    dombC2 τ = TauCeti.EisensteinSeries.correctedE2 2 τ := by
  rw [dombC2]
  rfl

@[simp]
theorem dombC3_apply (τ : ℍ) :
    dombC3 τ = TauCeti.EisensteinSeries.correctedE2 3 τ := by
  rw [dombC3]
  rfl

@[simp]
theorem dombC6_apply (τ : ℍ) :
    dombC6 τ = TauCeti.EisensteinSeries.correctedE2 6 τ := by
  rw [dombC6]
  rfl

private lemma qExpansion_restrict_eq {𝒢 𝒢' : Subgroup (GL (Fin 2) ℝ)} (h : 𝒢 ≤ 𝒢') {k : ℤ}
    (f : ModularForm 𝒢' k) : qExpansion 1 (ModularForm.restrict h f) = qExpansion 1 f :=
  rfl

private lemma qExpansion_coeff_dombC2 (n : ℕ) :
    (qExpansion 1 dombC2).coeff n =
      if n = 0 then -1
      else -24 * ((σ 1 n : ℂ) - if 2 ∣ n then 2 * (σ 1 (n / 2) : ℂ) else 0) := by
  rw [dombC2, qExpansion_restrict_eq, TauCeti.EisensteinSeries.qExpansion_coeff_correctedE2]
  norm_num

private lemma qExpansion_coeff_dombC3 (n : ℕ) :
    (qExpansion 1 dombC3).coeff n =
      if n = 0 then -2
      else -24 * ((σ 1 n : ℂ) - if 3 ∣ n then 3 * (σ 1 (n / 3) : ℂ) else 0) := by
  rw [dombC3, qExpansion_restrict_eq, TauCeti.EisensteinSeries.qExpansion_coeff_correctedE2]
  norm_num

private lemma qExpansion_coeff_dombC6 (n : ℕ) :
    (qExpansion 1 dombC6).coeff n =
      if n = 0 then -5
      else -24 * ((σ 1 n : ℂ) - if 6 ∣ n then 6 * (σ 1 (n / 6) : ℂ) else 0) := by
  rw [dombC6, qExpansion_restrict_eq, TauCeti.EisensteinSeries.qExpansion_coeff_correctedE2]
  norm_num

/-- The weight-$2$ modular form $A_0 = \frac{1}{3} c_2 + \frac{1}{6} c_3 - \frac{1}{3} c_6$
on $\Gamma_0(6)$ (later shown equal to `dombA`). -/
def dombA0 : ModularForm dombGamma06 2 :=
  (1 / 3 : ℂ) • dombC2 + (1 / 6 : ℂ) • dombC3 - (1 / 3 : ℂ) • dombC6

/-- Pointwise evaluation formula for `dombA0`. -/
theorem dombA0_apply (τ : ℍ) :
    dombA0 τ = (1 / 3 : ℂ) * dombC2 τ + (1 / 6 : ℂ) * dombC3 τ - (1 / 3 : ℂ) * dombC6 τ := by
  rw [dombA0]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]

/-- The weight-$2$ modular form $X_0 = \frac{1}{48}(c_2 + 2 c_3 - c_6)$ on $\Gamma_0(6)$
(later shown equal to `dombA * dombXi`). -/
def dombX0 : ModularForm dombGamma06 2 :=
  (1 / 48 : ℂ) • (dombC2 + (2 : ℂ) • dombC3 - dombC6)

/-- Pointwise evaluation formula for `dombX0`. -/
theorem dombX0_apply (τ : ℍ) :
    dombX0 τ = (1 / 48 : ℂ) * (dombC2 τ + 2 * dombC3 τ - dombC6 τ) := by
  rw [dombX0]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]

/-- The weight-$2$ modular form $D_0 = \frac{1}{4}(-c_2 + c_3 - c_6)$ on $\Gamma_0(6)$
(later shown equal to $D\xi / \xi$). -/
def dombD0 : ModularForm dombGamma06 2 :=
  (1 / 4 : ℂ) • (-dombC2 + dombC3 - dombC6)

/-- Pointwise evaluation formula for `dombD0`. -/
theorem dombD0_apply (τ : ℍ) :
    dombD0 τ = (1 / 4 : ℂ) * (-dombC2 τ + dombC3 τ - dombC6 τ) := by
  rw [dombD0]
  simp only [sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul]

/-- The weight-$2$ modular form $M_0 = \frac{1}{12}(c_2 - 2 c_3 + c_6)$ on $\Gamma_0(6)$
(matching the Serre-derivative multiplier $\partial_2 A_0 / A_0$). -/
def dombM0 : ModularForm dombGamma06 2 :=
  (1 / 12 : ℂ) • (dombC2 - (2 : ℂ) • dombC3 + dombC6)

/-- Pointwise evaluation formula for `dombM0`. -/
theorem dombM0_apply (τ : ℍ) :
    dombM0 τ = (1 / 12 : ℂ) * (dombC2 τ - 2 * dombC3 τ + dombC6 τ) := by
  rw [dombM0]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]

private lemma coe_E4_lift_hle (d : ℕ) [NeZero d] (hd : d ∣ 6) :
    dombGamma06 ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒮ℒ := by
  have hdvd : d * 1 ∣ 6 := by simpa using hd
  have h := Gamma0_map_le_conjAct_scaleGL_of_dvd hdvd
  simpa [TauCeti.Gamma1_one_map_eq_SL, CongruenceSubgroup.Gamma0_one_top,
    MonoidHom.range_eq_map] using h

/-- Level-raised $E_4(d\tau)$ as a weight-$4$ modular form on $\Gamma_0(6)$ for $d \mid 6$. -/
private noncomputable def dombE4Lift (d : ℕ) [NeZero d] (hd : d ∣ 6) :
    ModularForm dombGamma06 4 :=
  TauCeti.ModularForm.levelRaise d (coe_E4_lift_hle d hd) E₄

private lemma dombE4Lift_apply (d : ℕ) [NeZero d] (hd : d ∣ 6) (τ : ℍ) :
    dombE4Lift d hd τ = E₄ (scaleGL d • τ) :=
  TauCeti.ModularForm.levelRaise_apply (coe_E4_lift_hle d hd) E₄ τ

private lemma qExpansion_coeff_dombE4Lift (d : ℕ) [NeZero d] (hd : d ∣ 6) (n : ℕ) :
    (qExpansion 1 (dombE4Lift d hd)).coeff n =
      if d ∣ n then (qExpansion 1 E₄).coeff (n / d) else 0 :=
  TauCeti.ModularForm.qExpansion_levelRaise_coeff one_mem_strictPeriods_SL
    (coe_E4_lift_hle d hd) E₄ n

/-- The weight-$4$ modular form
$g = \frac{1}{240}(E_4(\tau) - E_4(2\tau) - 9 E_4(3\tau) + 9 E_4(6\tau))$ on $\Gamma_0(6)$. -/
def dombGModularForm : ModularForm dombGamma06 4 :=
  (240 : ℂ)⁻¹ • (dombE4Lift 1 (by decide) - dombE4Lift 2 (by decide) -
    (9 : ℂ) • dombE4Lift 3 (by decide) + (9 : ℂ) • dombE4Lift 6 (by decide))

/-- Underlying function $g(\tau)$ of `dombGModularForm` on $\mathbb{H}$. -/
@[expose] def dombG (τ : ℍ) : ℂ :=
  dombGModularForm τ

/-- Definitional unfolding of `dombG`. -/
theorem dombG_def : dombG = fun τ : ℍ ↦ dombGModularForm τ := rfl

/-- Explicit Eisenstein combination formula for `dombG`. -/
theorem dombG_apply (τ : ℍ) :
    dombG τ = (E₄ τ - E₄ (scaleGL 2 • τ) - 9 * E₄ (scaleGL 3 • τ) +
      9 * E₄ (scaleGL 6 • τ)) / 240 := by
  simp only [dombG, dombGModularForm, smul_apply, add_apply, sub_apply, dombE4Lift_apply,
    smul_eq_mul, div_eq_inv_mul]
  congr 1
  simp [scaleGL_one, one_smul]

private lemma qExpansion_coeff_E4 (n : ℕ) :
    (qExpansion 1 E₄).coeff n = if n = 0 then 1 else 240 * (σ 3 n : ℂ) := by
  rw [E_qExpansion_coeff (by decide) ⟨2, rfl⟩ n]
  split_ifs with hn
  · rfl
  · have hb : bernoulli 4 = -1 / 30 := by decide +kernel
    rw [hb]
    push_cast
    ring

private lemma qExpansion_coeff_dombGModularForm (n : ℕ) :
    (qExpansion 1 dombGModularForm).coeff n =
      ((σ 3 n : ℤ) - (if 2 ∣ n then (σ 3 (n / 2) : ℤ) else 0) -
        9 * (if 3 ∣ n then (σ 3 (n / 3) : ℤ) else 0) +
        9 * (if 6 ∣ n then (σ 3 (n / 6) : ℤ) else 0) : ℤ) := by
  rw [dombGModularForm, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_dombGamma06]
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_dombGamma06]
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_dombGamma06]
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_dombGamma06]
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_dombGamma06]
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_dombGamma06]
  simp only [PowerSeries.coeff_smul, map_add, map_sub, smul_eq_mul,
    qExpansion_coeff_dombE4Lift, qExpansion_coeff_E4]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hnz (d : ℕ) (hd : d ∣ n) : n / d ≠ 0 := by
      intro h0
      exact hn (by have := Nat.div_mul_cancel hd; simp [h0] at this; exact this.symm)
    have h1 : (1 : ℕ) ∣ n := one_dvd n
    simp only [h1, ↓reduceIte, Nat.div_one, hn]
    by_cases h2 : 2 ∣ n <;> by_cases h3 : 3 ∣ n
    · have h6 : 6 ∣ n := (by decide : 6 ∣ Nat.lcm 2 3).trans (Nat.lcm_dvd h2 h3)
      simp [h2, h3, h6, hnz 2 h2, hnz 3 h3, hnz 6 h6]
      ring
    · have h6 : ¬ 6 ∣ n := fun h ↦ h3 ((by decide : 3 ∣ 6).trans h)
      simp [h2, h3, h6, hnz 2 h2]
      ring
    · have h6 : ¬ 6 ∣ n := fun h ↦ h2 ((by decide : 2 ∣ 6).trans h)
      simp [h2, h3, h6, hnz 3 h3]
      ring
    · have h6 : ¬ 6 ∣ n := fun h ↦ h2 ((by decide : 2 ∣ 6).trans h)
      simp [h2, h3, h6]

private lemma sigma_prime_pow {k p i : ℕ} (hp : Nat.Prime p) :
    σ k (p ^ i) = ∑ j ∈ Finset.range (i + 1), p ^ (j * k) :=
  ArithmeticFunction.sigma_apply_prime_pow hp
private lemma sigma_one_two : σ 1 2 = 3 := by
  have h := sigma_prime_pow (k := 1) (i := 1) Nat.prime_two
  norm_num [Finset.sum_range_succ] at h; exact h
private lemma sigma_one_three : σ 1 3 = 4 := by
  have h := sigma_prime_pow (k := 1) (i := 1) (by decide : Nat.Prime 3)
  norm_num [Finset.sum_range_succ] at h; exact h
private lemma sigma_one_four : σ 1 4 = 7 := by
  have h := sigma_prime_pow (k := 1) (i := 2) Nat.prime_two
  norm_num [Finset.sum_range_succ] at h; exact h
private lemma sigma_three_two : σ 3 2 = 9 := by
  have h := sigma_prime_pow (k := 3) (i := 1) Nat.prime_two
  norm_num [Finset.sum_range_succ] at h; exact h
private lemma sigma_three_three : σ 3 3 = 28 := by
  have h := sigma_prime_pow (k := 3) (i := 1) (by decide : Nat.Prime 3)
  norm_num [Finset.sum_range_succ] at h; exact h
private lemma sigma_three_four : σ 3 4 = 73 := by
  have h := sigma_prime_pow (k := 3) (i := 2) Nat.prime_two
  norm_num [Finset.sum_range_succ] at h; exact h

private lemma analyticAt_cuspFunction_E2_one : AnalyticAt ℂ (cuspFunction 1 E2) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos E2_periodic E2_mdifferentiable
    isBoundedAtImInfty_E2

private lemma qExpansion_E2_coeff_direct (m : ℕ) :
    (qExpansion 1 E2).coeff m = if m = 0 then (1 : ℂ) else -24 * (σ 1 m : ℂ) := by
  have hsum : ∀ τ : ℍ, HasSum (fun n : ℕ ↦
      (if n = 0 then (1 : ℂ) else -24 * (σ 1 n : ℂ)) • 𝕢 1 (τ : ℂ) ^ n) (E2 τ) := fun τ ↦ by
    simpa [Function.Periodic.qParam, Complex.ofReal_one, div_one] using
      EisensteinSeries.hasSum_qExpansion_E2 (z := τ)
  exact (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos analyticAt_cuspFunction_E2_one
    hsum m).symm

private lemma qExpansion_normalizedDerivOfComplex_direct {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) :
    qExpansion 1 (D f) = PowerSeries.X * PowerSeries.derivative (qExpansion 1 f) := by
  have hanF := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hfper hfhol hfbdd
  have hdiff := UpperHalfPlane.differentiableOn_cuspFunction_ball one_pos hfper hfhol hfbdd
  have hcusp : cuspFunction 1 (D f) =ᶠ[𝓝[≠] 0] fun q ↦ q * deriv (cuspFunction 1 f) q := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hqb
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hq
    have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (mem_ball_zero_iff.mp hqb) hq
    set τ : ℍ := ⟨Function.Periodic.invQParam 1 q, him⟩
    have hqτ : 𝕢 1 (τ : ℂ) = q := Function.Periodic.qParam_right_inv one_ne_zero hq
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq, ofComplex_apply_of_im_pos him]
    have hev : f ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)] (cuspFunction 1 f) ∘ (𝕢 1) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
      rw [Function.comp_apply, Function.comp_apply, ofComplex_apply_of_im_pos hw,
        ← UpperHalfPlane.eq_cuspFunction ⟨w, hw⟩ one_ne_zero hfper]
    have hd1 : DifferentiableAt ℂ (cuspFunction 1 f) (𝕢 1 (τ : ℂ)) :=
      hqτ ▸ hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hqb)
    have hd2 : HasDerivAt (𝕢 1) (2 * ↑π * I * 𝕢 1 (τ : ℂ)) (τ : ℂ) := by
      simpa [mul_comm, Complex.ofReal_one, div_one] using
        TauCeti.Periodic.hasDerivAt_qParam 1 (τ : ℂ)
    rw [normalizedDerivOfComplex, hev.deriv_eq, (hd1.hasDerivAt.comp (τ : ℂ) hd2).deriv, hqτ]
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcusp0 := TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt hcusp
    (continuousAt_id.mul hanF.deriv.continuousAt)
  ext m
  rcases m with _ | m
  · simp [UpperHalfPlane.qExpansion_coeff, hcusp0.eq_of_nhds]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      UpperHalfPlane.qExpansion_coeff, UpperHalfPlane.qExpansion_coeff, hcusp0.iteratedDeriv_eq,
      iteratedDeriv_fun_mul (f := fun q ↦ q) contDiffAt_id hanF.deriv.contDiffAt,
      Finset.sum_eq_single 1]
    · simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, iteratedDeriv_fun_id_zero,
        ite_true, mul_one, Nat.add_sub_cancel, ← iteratedDeriv_succ', Nat.factorial_succ,
        Nat.cast_mul]
      have hfac : ((m.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hm1 : (m : ℂ) + 1 ≠ 0 := mod_cast m.succ_ne_zero
      field_simp [hfac, hm1]
    · intro i _ hi
      rw [iteratedDeriv_fun_id_zero, ite_eq_right hi, mul_zero, zero_mul]
    · exact absurd (Finset.mem_range.mpr (by omega))

private lemma qExpansion_serreDerivativeMF_two (f : ModularForm dombGamma06 2) :
    qExpansion 1 (serreDerivativeMF 2 f dombGamma06_le_SL) =
      PowerSeries.X * PowerSeries.derivative (qExpansion 1 f) -
        (1 / 6 : ℂ) • (qExpansion 1 E2 * qExpansion 1 f) := by
  have hf_per : Function.Periodic (⇑f ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_dombGamma06
  have hf_an : AnalyticAt ℂ (cuspFunction 1 (⇑f)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_strictPeriods_dombGamma06
  have hD := qExpansion_normalizedDerivOfComplex_direct hf_per f.holo'
    (ModularFormClass.bdd_at_infty f)
  have hcoe : ⇑(serreDerivativeMF 2 f dombGamma06_le_SL) =
      D (⇑f) - ((1 / 6 : ℂ) • E2) * ⇑f := by
    ext τ
    simp only [coe_serreDerivativeMF, serreDerivative_apply, Pi.sub_apply, Pi.mul_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hDf_an : AnalyticAt ℂ (cuspFunction 1 (D ⇑f)) 0 := by
    have hperD : Function.Periodic (D ⇑f ∘ ofComplex) 1 := by
      refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
      have hT : mapGL ℝ ModularGroup.T ∈ dombGamma06 :=
        Subgroup.mem_map_of_mem _ (by rw [CongruenceSubgroup.Gamma0_mem]; simp [ModularGroup.T])
      have hfT : (⇑f ∣[(2 : ℤ)] ModularGroup.T) = ⇑f := by
        change (⇑f ∣[(2 : ℤ)] mapGL ℝ ModularGroup.T) = ⇑f
        exact f.slash_action_eq' _ hT
      have hDT : D (⇑f ∣[(2 : ℤ)] ModularGroup.T) = (D ⇑f ∣[(4 : ℤ)] ModularGroup.T) := by
        ext u
        have h := congrFun (normalizedDerivOfComplex_SL_slash (k := (2 : ℤ)) f.holo'
          (γ := ModularGroup.T)) u
        simpa [ModularGroup.T] using h
      have hinv : (D ⇑f ∣[(4 : ℤ)] ModularGroup.T) = D ⇑f := by
        rw [← hDT, hfT]
      have hpt := congrFun hinv τ
      rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_smul] at hpt
      have hden' : denom (toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.T))
          (τ : ℂ) = 1 := by
        change ((ModularGroup.T 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((ModularGroup.T 1 1 : ℤ) : ℂ) = 1
        simp [ModularGroup.T]
      simpa [hden'] using hpt
    exact UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hperD
      (normalizedDerivOfComplex_mdifferentiable f.holo')
      (isBoundedAtImInfty_normalizedDerivOfComplex f.holo' (ModularFormClass.bdd_at_infty f))
  have hE2smul_an : AnalyticAt ℂ (cuspFunction 1 ((1 / 6 : ℂ) • E2)) 0 := by
    rw [UpperHalfPlane.cuspFunction_smul analyticAt_cuspFunction_E2_one.continuousAt (1 / 6 : ℂ)]
    exact analyticAt_const.mul analyticAt_cuspFunction_E2_one
  have hE2f_an : AnalyticAt ℂ (cuspFunction 1 (((1 / 6 : ℂ) • E2) * ⇑f)) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul hE2smul_an.continuousAt hf_an.continuousAt]
    exact hE2smul_an.mul hf_an
  rw [hcoe, UpperHalfPlane.qExpansion_sub hDf_an hE2f_an,
    UpperHalfPlane.qExpansion_mul hE2smul_an hf_an,
    UpperHalfPlane.qExpansion_smul analyticAt_cuspFunction_E2_one, hD, smul_mul_assoc]

private lemma coeff_X_mul_derivative (P : PowerSeries ℂ) (i : ℕ) :
    (PowerSeries.X * PowerSeries.derivative P).coeff i = (i : ℂ) * P.coeff i := by
  rcases i with _ | i
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

private lemma coeff_mul_range (P Q : PowerSeries ℂ) (i : ℕ) :
    (P * Q).coeff i = ∑ k ∈ Finset.range (i + 1), P.coeff k * Q.coeff (i - k) := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ P.coeff a * Q.coeff b) i

private lemma coeff_serreDerivativeMF_two (f : ModularForm dombGamma06 2) (i : ℕ) :
    (qExpansion 1 (serreDerivativeMF 2 f dombGamma06_le_SL)).coeff i =
      (i : ℂ) * (qExpansion 1 f).coeff i -
        (1 / 6 : ℂ) * ∑ k ∈ Finset.range (i + 1),
          (qExpansion 1 E2).coeff k * (qExpansion 1 f).coeff (i - k) := by
  rw [qExpansion_serreDerivativeMF_two, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
    coeff_X_mul_derivative, coeff_mul_range]

private lemma coeff_mul_mf {k₁ k₂ : ℤ} (f : ModularForm dombGamma06 k₁)
    (g : ModularForm dombGamma06 k₂) (i : ℕ) :
    (qExpansion 1 ⇑(f.mul g)).coeff i =
      ∑ k ∈ Finset.range (i + 1), (qExpansion 1 f).coeff k * (qExpansion 1 g).coeff (i - k) := by
  rw [ModularForm.coe_mul, UpperHalfPlane.qExpansion_mul
    (ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_strictPeriods_dombGamma06)
    (ModularFormClass.analyticAt_cuspFunction_zero g one_pos one_mem_strictPeriods_dombGamma06),
    coeff_mul_range]

private lemma coeff_mul_mf' {k₁ k₂ : ℤ} (f : ModularForm dombGamma06 k₁)
    (g : ModularForm dombGamma06 k₂) (i : ℕ) :
    (qExpansion 1 (f.mul g)).coeff i =
      ∑ k ∈ Finset.range (i + 1), (qExpansion 1 f).coeff k * (qExpansion 1 g).coeff (i - k) :=
  coeff_mul_mf f g i

private lemma qExpansion_coeff_E2_small (i : ℕ) (hi : i ≤ 4) :
    (qExpansion 1 E2).coeff i =
      match i with | 0 => 1 | 1 => -24 | 2 => -72 | 3 => -96 | 4 => -168 | _ => 0 := by
  rcases i with _ | _ | _ | _ | _ | i
  · simp [qExpansion_E2_coeff_direct]
  · simp [qExpansion_E2_coeff_direct]
  · simp [qExpansion_E2_coeff_direct, sigma_one_two]; norm_num
  · simp [qExpansion_E2_coeff_direct, sigma_one_three]; norm_num
  · simp [qExpansion_E2_coeff_direct, sigma_one_four]; norm_num
  · omega

private lemma qExpansion_coeff_dombA0 (n : ℕ) :
    (qExpansion 1 dombA0).coeff n =
      (1 / 3 : ℂ) * (qExpansion 1 dombC2).coeff n +
        (1 / 6 : ℂ) * (qExpansion 1 dombC3).coeff n -
        (1 / 3 : ℂ) * (qExpansion 1 dombC6).coeff n := by
  rw [dombA0, FunLike.coe_sub,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_dombGamma06,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_dombGamma06,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_dombGamma06]
  simp [smul_eq_mul]

private lemma qExpansion_coeff_dombX0 (n : ℕ) :
    (qExpansion 1 dombX0).coeff n =
      (1 / 48 : ℂ) * ((qExpansion 1 dombC2).coeff n +
        2 * (qExpansion 1 dombC3).coeff n - (qExpansion 1 dombC6).coeff n) := by
  rw [dombX0, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_dombGamma06]
  simp [smul_eq_mul]

private lemma qExpansion_coeff_dombD0 (n : ℕ) :
    (qExpansion 1 dombD0).coeff n =
      (1 / 4 : ℂ) * (-(qExpansion 1 dombC2).coeff n +
        (qExpansion 1 dombC3).coeff n - (qExpansion 1 dombC6).coeff n) := by
  rw [dombD0, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_neg, ModularForm.qExpansion_neg one_pos one_mem_strictPeriods_dombGamma06]
  simp [smul_eq_mul]

private lemma qExpansion_coeff_dombM0 (n : ℕ) :
    (qExpansion 1 dombM0).coeff n =
      (1 / 12 : ℂ) * ((qExpansion 1 dombC2).coeff n -
        2 * (qExpansion 1 dombC3).coeff n + (qExpansion 1 dombC6).coeff n) := by
  rw [dombM0, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_dombGamma06]
  simp [smul_eq_mul]; ring

private lemma qExpansion_coeff_dombC2_small (i : ℕ) (hi : i ≤ 4) :
    (qExpansion 1 dombC2).coeff i =
      match i with | 0 => -1 | 1 => -24 | 2 => -24 | 3 => -96 | 4 => -24 | _ => 0 := by
  rcases i with _ | _ | _ | _ | _ | i
  · simp [qExpansion_coeff_dombC2]
  · simp [qExpansion_coeff_dombC2]
  all_goals first | omega |
    (simp [qExpansion_coeff_dombC2, sigma_one_two, sigma_one_three, sigma_one_four]; norm_num)

private lemma qExpansion_coeff_dombC3_small (i : ℕ) (hi : i ≤ 4) :
    (qExpansion 1 dombC3).coeff i =
      match i with | 0 => -2 | 1 => -24 | 2 => -72 | 3 => -24 | 4 => -168 | _ => 0 := by
  rcases i with _ | _ | _ | _ | _ | i
  · simp [qExpansion_coeff_dombC3]
  · simp [qExpansion_coeff_dombC3]
  all_goals first | omega |
    (simp [qExpansion_coeff_dombC3, sigma_one_two, sigma_one_three, sigma_one_four]; norm_num)

private lemma qExpansion_coeff_dombC6_small (i : ℕ) (hi : i ≤ 4) :
    (qExpansion 1 dombC6).coeff i =
      match i with | 0 => -5 | 1 => -24 | 2 => -72 | 3 => -96 | 4 => -168 | _ => 0 := by
  rcases i with _ | _ | _ | _ | _ | i
  · simp [qExpansion_coeff_dombC6]
  · simp [qExpansion_coeff_dombC6]
  all_goals first | omega |
    (simp [qExpansion_coeff_dombC6, sigma_one_two, sigma_one_three, sigma_one_four]; norm_num)

private lemma qExpansion_coeff_dombA0_small (i : ℕ) (hi : i ≤ 4) :
    (qExpansion 1 dombA0).coeff i =
      match i with | 0 => 1 | 1 => -4 | 2 => 4 | 3 => -4 | 4 => 20 | _ => 0 := by
  rw [qExpansion_coeff_dombA0, qExpansion_coeff_dombC2_small i hi,
    qExpansion_coeff_dombC3_small i hi, qExpansion_coeff_dombC6_small i hi]
  rcases i with _ | _ | _ | _ | _ | i <;> first | omega | norm_num

private lemma qExpansion_coeff_dombX0_small (i : ℕ) (hi : i ≤ 4) :
    (qExpansion 1 dombX0).coeff i =
      match i with | 0 => 0 | 1 => -1 | 2 => -2 | 3 => -1 | 4 => -4 | _ => 0 := by
  rw [qExpansion_coeff_dombX0, qExpansion_coeff_dombC2_small i hi,
    qExpansion_coeff_dombC3_small i hi, qExpansion_coeff_dombC6_small i hi]
  rcases i with _ | _ | _ | _ | _ | i <;> first | omega | norm_num

private lemma qExpansion_coeff_dombD0_small (i : ℕ) (hi : i ≤ 4) :
    (qExpansion 1 dombD0).coeff i =
      match i with | 0 => 1 | 1 => 6 | 2 => 6 | 3 => 42 | 4 => 6 | _ => 0 := by
  rw [qExpansion_coeff_dombD0, qExpansion_coeff_dombC2_small i hi,
    qExpansion_coeff_dombC3_small i hi, qExpansion_coeff_dombC6_small i hi]
  rcases i with _ | _ | _ | _ | _ | i <;> first | omega | norm_num

private lemma qExpansion_coeff_dombM0_small (i : ℕ) (hi : i ≤ 4) :
    (qExpansion 1 dombM0).coeff i =
      match i with | 0 => -1 / 6 | 1 => 0 | 2 => 4 | 3 => -12 | 4 => 12 | _ => 0 := by
  rw [qExpansion_coeff_dombM0, qExpansion_coeff_dombC2_small i hi,
    qExpansion_coeff_dombC3_small i hi, qExpansion_coeff_dombC6_small i hi]
  rcases i with _ | _ | _ | _ | _ | i <;> first | omega | norm_num

private lemma qExpansion_coeff_dombG_small (i : ℕ) (hi : i ≤ 4) :
    (qExpansion 1 dombGModularForm).coeff i =
      match i with | 0 => 0 | 1 => 1 | 2 => 8 | 3 => 19 | 4 => 64 | _ => 0 := by
  rcases i with _ | _ | _ | _ | _ | i <;> first | omega |
    simp [qExpansion_coeff_dombGModularForm, sigma_three_two, sigma_three_three, sigma_three_four]

private lemma qExpansion_coeff_E4_small (i : ℕ) (hi : i ≤ 4) :
    (qExpansion 1 (dombE4Lift 1 (by decide))).coeff i =
      match i with | 0 => 1 | 1 => 240 | 2 => 2160 | 3 => 6720 | 4 => 17520 | _ => 0 := by
  rw [qExpansion_coeff_dombE4Lift]
  simp only [one_dvd, ↓reduceIte, Nat.div_one, qExpansion_coeff_E4]
  rcases i with _ | _ | _ | _ | _ | i
  · norm_num
  · simp
  all_goals first | omega |
    (simp [sigma_three_two, sigma_three_three, sigma_three_four]; norm_num)

private lemma serreDerivativeMF_dombA0 :
    serreDerivativeMF 2 dombA0 dombGamma06_le_SL = dombM0.mul dombA0 := by
  refine eq_of_sturm_bound_weight4 _ _ fun i hi ↦ ?_
  rw [coeff_serreDerivativeMF_two, coeff_mul_mf']
  rcases i with _ | _ | _ | _ | _ | i <;>
    first | omega | (simp [Finset.sum_range_succ, qExpansion_coeff_dombA0_small,
      qExpansion_coeff_dombM0_small, qExpansion_coeff_E2_small]; norm_num)

private lemma serreDerivativeMF_dombX0 :
    serreDerivativeMF 2 dombX0 dombGamma06_le_SL = (dombD0 + dombM0).mul dombX0 := by
  refine eq_of_sturm_bound_weight4 _ _ fun i hi ↦ ?_
  rw [coeff_serreDerivativeMF_two, coeff_mul_mf', FunLike.coe_add,
    ModularForm.qExpansion_add one_pos one_mem_strictPeriods_dombGamma06]
  simp only [map_add]
  rcases i with _ | _ | _ | _ | _ | i
  · simp [qExpansion_coeff_dombX0_small]
  all_goals first | omega | (simp [Finset.sum_range_succ, qExpansion_coeff_dombX0_small,
    qExpansion_coeff_dombD0_small, qExpansion_coeff_dombM0_small,
    qExpansion_coeff_E2_small]; norm_num)

private lemma dombD0_sq :
    dombD0.mul dombD0 =
      dombA0.mul dombA0 - (20 : ℂ) • dombA0.mul dombX0 + (64 : ℂ) • dombX0.mul dombX0 := by
  refine eq_of_sturm_bound_weight4 _ _ fun i hi ↦ ?_
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_dombGamma06]
  simp only [map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
  rw [coeff_mul_mf, coeff_mul_mf, coeff_mul_mf, coeff_mul_mf]
  rcases i with _ | _ | _ | _ | _ | i
  · simp [qExpansion_coeff_dombA0_small, qExpansion_coeff_dombX0_small,
      qExpansion_coeff_dombD0_small]
  all_goals first | omega | (simp [Finset.sum_range_succ, qExpansion_coeff_dombA0_small,
    qExpansion_coeff_dombX0_small, qExpansion_coeff_dombD0_small]; norm_num)

private lemma dombD0_mul_dombX0 :
    dombD0.mul dombX0 = -dombGModularForm := by
  refine eq_of_sturm_bound_weight4 _ _ fun i hi ↦ ?_
  rw [FunLike.coe_neg, ModularForm.qExpansion_neg one_pos one_mem_strictPeriods_dombGamma06,
    map_neg, coeff_mul_mf']
  rcases i with _ | _ | _ | _ | _ | i
  · simp [qExpansion_coeff_dombX0_small, qExpansion_coeff_dombG_small]
  · simp [Finset.sum_range_succ, qExpansion_coeff_dombD0_small, qExpansion_coeff_dombX0_small,
      qExpansion_coeff_dombG_small]
  all_goals first | omega | (simp [Finset.sum_range_succ, qExpansion_coeff_dombD0_small,
    qExpansion_coeff_dombX0_small, qExpansion_coeff_dombG_small]; norm_num)

private lemma serreDerivativeMF_dombD0 :
    serreDerivativeMF 2 dombD0 dombGamma06_le_SL =
      dombM0.mul dombD0 - (10 : ℂ) • dombA0.mul dombX0 + (64 : ℂ) • dombX0.mul dombX0 := by
  refine eq_of_sturm_bound_weight4 _ _ fun i hi ↦ ?_
  rw [coeff_serreDerivativeMF_two,
    FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_dombGamma06]
  simp only [map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
  rw [coeff_mul_mf, coeff_mul_mf, coeff_mul_mf]
  rcases i with _ | _ | _ | _ | _ | i <;>
    first | omega | (simp [Finset.sum_range_succ, qExpansion_coeff_dombD0_small,
      qExpansion_coeff_dombM0_small, qExpansion_coeff_dombA0_small,
      qExpansion_coeff_dombX0_small, qExpansion_coeff_E2_small]; norm_num)

private noncomputable def dombE4One : ModularForm dombGamma06 (2 + 2) :=
  dombE4Lift 1 (by decide)

private lemma dombE4One_apply (τ : ℍ) : dombE4One τ = E₄ τ := by
  change dombE4Lift 1 (by decide) τ = E₄ τ
  rw [dombE4Lift_apply, scaleGL_one, one_smul]

private lemma serreDerivativeMF_dombM0 :
    serreDerivativeMF 2 dombM0 dombGamma06_le_SL =
      (1 / 2 : ℂ) • dombM0.mul dombM0 + (1 / 72 : ℂ) • dombE4One +
        (4 : ℂ) • dombA0.mul dombX0 - (32 : ℂ) • dombX0.mul dombX0 := by
  refine eq_of_sturm_bound_weight4 _ _ fun i hi ↦ ?_
  rw [coeff_serreDerivativeMF_two,
    FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_dombGamma06,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_dombGamma06]
  simp only [map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
  rw [coeff_mul_mf, coeff_mul_mf, coeff_mul_mf]
  change _ = (1 / 2 : ℂ) * _ + (1 / 72 : ℂ) * (qExpansion 1 (dombE4Lift 1 (by decide))).coeff i +
    (4 : ℂ) * _ - (32 : ℂ) * _
  rcases i with _ | _ | _ | _ | _ | i <;>
    first | omega | (simp [Finset.sum_range_succ, qExpansion_coeff_dombM0_small,
      qExpansion_coeff_dombA0_small, qExpansion_coeff_dombX0_small,
      qExpansion_coeff_E4_small, qExpansion_coeff_E2_small]; norm_num)

end Gamma0Six

/-! ### 3. Identification of $A(\tau)$ and $A(\tau)\,\xi(\tau)$ with Weight-$2$ Forms on
$\Gamma_0(6)$ -/

section Identification

private lemma differentiableAt_eta_nat_mul {d : ℕ} (hd : 0 < d) (τ : ℍ) :
    DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta ((d : ℂ) * w)) (τ : ℂ) :=
  (differentiableAt_eta_of_mem_upperHalfPlaneSet
    (natCast_mul_mem_upperHalfPlaneSet hd τ)).comp (τ : ℂ)
    (((hasDerivAt_id (τ : ℂ)).const_mul (d : ℂ)).differentiableAt)

private lemma logDeriv_eta_nat_mul {d : ℕ} (hd : 0 < d) (τ : ℍ) :
    logDeriv (fun w : ℂ ↦ ModularForm.eta ((d : ℂ) * w)) (τ : ℂ) =
      (2 * ↑π * I) * (((d : ℂ) / 24) * E2 (⟨(d : ℂ) * (τ : ℂ),
        natCast_mul_mem_upperHalfPlaneSet hd τ⟩)) := by
  have hmem := natCast_mul_mem_upperHalfPlaneSet hd τ
  let τd : ℍ := ⟨(d : ℂ) * (τ : ℂ), hmem⟩
  have heta := differentiableAt_eta_of_mem_upperHalfPlaneSet hmem
  have hld := ModularForm.logDeriv_eta_eq_E2 τd
  have hd_mul : HasDerivAt (fun w : ℂ ↦ (d : ℂ) * w) (d : ℂ) (τ : ℂ) := by
    simpa using (hasDerivAt_id (τ : ℂ)).const_mul (d : ℂ)
  rw [show (fun w : ℂ ↦ ModularForm.eta ((d : ℂ) * w)) =
      ModularForm.eta ∘ (fun w : ℂ ↦ (d : ℂ) * w) from rfl,
    logDeriv_comp heta hd_mul.differentiableAt, hd_mul.deriv]
  change logDeriv ModularForm.eta (τd : ℂ) * (d : ℂ) = _
  rw [hld]
  ring

private lemma normalizedDerivOfComplex_eq_logDeriv_mul {f : ℍ → ℂ} (τ : ℍ) (hf : f τ ≠ 0) :
    D f τ = (2 * ↑π * I)⁻¹ * logDeriv (f ∘ ofComplex) (τ : ℂ) * f τ := by
  simp only [normalizedDerivOfComplex, logDeriv_apply, Function.comp_apply, ofComplex_apply]
  field_simp [hf]

private lemma E2_nat_mul_eq_scaleGL {d : ℕ} [NeZero d] (hd : 0 < d) (τ : ℍ) :
    E2 ⟨(d : ℂ) * (τ : ℂ), natCast_mul_mem_upperHalfPlaneSet hd τ⟩ = E2 (scaleGL d • τ) := by
  congr 1
  ext
  simp [TauCeti.coe_scaleGL_smul]

/-- Normalized derivative formula for `dombA`: $D A = (\tfrac{1}{6} E_2 + M_0) A$. -/
theorem normalizedDerivOfComplex_dombA (τ : ℍ) :
    D dombA τ = ((1 / 6 : ℂ) * E2 τ + dombM0 τ) * dombA τ := by
  have hev : (dombA ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      fun w : ℂ ↦ (ModularForm.eta ((1 : ℕ) * w) ^ 4 * ModularForm.eta ((3 : ℕ) * w) ^ 4) /
        (ModularForm.eta ((2 : ℕ) * w) ^ 2 * ModularForm.eta ((6 : ℕ) * w) ^ 2) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    simp [Function.comp_apply, ofComplex_apply_of_im_pos hw, dombA_apply]
  have hd1 := differentiableAt_eta_nat_mul (d := 1) (by decide) τ
  have hd2 := differentiableAt_eta_nat_mul (d := 2) (by decide) τ
  have hd3 := differentiableAt_eta_nat_mul (d := 3) (by decide) τ
  have hd6 := differentiableAt_eta_nat_mul (d := 6) (by decide) τ
  have hn1 : ModularForm.eta (((1 : ℕ) : ℂ) * (τ : ℂ)) ≠ 0 := eta_nat_mul_ne_zero (by decide) τ
  have hn2 : ModularForm.eta (((2 : ℕ) : ℂ) * (τ : ℂ)) ≠ 0 := eta_nat_mul_ne_zero (by decide) τ
  have hn3 : ModularForm.eta (((3 : ℕ) : ℂ) * (τ : ℂ)) ≠ 0 := eta_nat_mul_ne_zero (by decide) τ
  have hn6 : ModularForm.eta (((6 : ℕ) : ℂ) * (τ : ℂ)) ≠ 0 := eta_nat_mul_ne_zero (by decide) τ
  have hlog : logDeriv (dombA ∘ ofComplex) (τ : ℂ) =
      (2 * ↑π * I) * ((1 / 6 : ℂ) * E2 τ + dombM0 τ) := by
    rw [(logDeriv_congr_nhds hev).eq_of_nhds,
      logDeriv_fun_div, logDeriv_fun_mul, logDeriv_fun_mul,
      logDeriv_fun_pow hd1 4, logDeriv_fun_pow hd3 4,
      logDeriv_fun_pow hd2 2, logDeriv_fun_pow hd6 2,
      logDeriv_eta_nat_mul (d := 1) (by decide) τ,
      logDeriv_eta_nat_mul (d := 2) (by decide) τ,
      logDeriv_eta_nat_mul (d := 3) (by decide) τ,
      logDeriv_eta_nat_mul (d := 6) (by decide) τ,
      E2_nat_mul_eq_scaleGL (d := 1) (by decide) τ,
      E2_nat_mul_eq_scaleGL (d := 2) (by decide) τ,
      E2_nat_mul_eq_scaleGL (d := 3) (by decide) τ,
      E2_nat_mul_eq_scaleGL (d := 6) (by decide) τ]
    · simp only [dombM0, add_apply, sub_apply, smul_apply, dombC2_apply, dombC3_apply,
        dombC6_apply, TauCeti.EisensteinSeries.correctedE2_apply, scaleGL_one, one_smul,
        smul_eq_mul]
      push_cast; ring
    · exact pow_ne_zero 2 hn2
    · exact pow_ne_zero 2 hn6
    · exact hd2.pow 2
    · exact hd6.pow 2
    · exact pow_ne_zero 4 hn1
    · exact pow_ne_zero 4 hn3
    · exact hd1.pow 4
    · exact hd3.pow 4
    · exact mul_ne_zero (pow_ne_zero 4 hn1) (pow_ne_zero 4 hn3)
    · exact mul_ne_zero (pow_ne_zero 2 hn2) (pow_ne_zero 2 hn6)
    · exact (hd1.pow 4).mul (hd3.pow 4)
    · exact (hd2.pow 2).mul (hd6.pow 2)
  rw [normalizedDerivOfComplex_eq_logDeriv_mul τ (dombA_ne_zero τ), hlog]
  have h2piI : (2 : ℂ) * ↑π * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  field_simp [h2piI]

/-- Normalized derivative formula for `dombXi`: $D\xi = D_0\,\xi$. -/
theorem normalizedDerivOfComplex_dombXi (τ : ℍ) :
    D dombXi τ = dombD0 τ * dombXi τ := by
  have hev : (dombXi ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      fun w : ℂ ↦ -(ModularForm.eta ((2 : ℕ) * w) ^ 6 * ModularForm.eta ((6 : ℕ) * w) ^ 6) /
        (ModularForm.eta ((1 : ℕ) * w) ^ 6 * ModularForm.eta ((3 : ℕ) * w) ^ 6) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    simp [Function.comp_apply, ofComplex_apply_of_im_pos hw, dombXi_apply]
  have hd1 := differentiableAt_eta_nat_mul (d := 1) (by decide) τ
  have hd2 := differentiableAt_eta_nat_mul (d := 2) (by decide) τ
  have hd3 := differentiableAt_eta_nat_mul (d := 3) (by decide) τ
  have hd6 := differentiableAt_eta_nat_mul (d := 6) (by decide) τ
  have hn1 : ModularForm.eta (((1 : ℕ) : ℂ) * (τ : ℂ)) ≠ 0 := eta_nat_mul_ne_zero (by decide) τ
  have hn2 : ModularForm.eta (((2 : ℕ) : ℂ) * (τ : ℂ)) ≠ 0 := eta_nat_mul_ne_zero (by decide) τ
  have hn3 : ModularForm.eta (((3 : ℕ) : ℂ) * (τ : ℂ)) ≠ 0 := eta_nat_mul_ne_zero (by decide) τ
  have hn6 : ModularForm.eta (((6 : ℕ) : ℂ) * (τ : ℂ)) ≠ 0 := eta_nat_mul_ne_zero (by decide) τ
  have hlog : logDeriv (dombXi ∘ ofComplex) (τ : ℂ) = (2 * ↑π * I) * dombD0 τ := by
    rw [(logDeriv_congr_nhds hev).eq_of_nhds,
      logDeriv_fun_div, logDeriv_neg, logDeriv_fun_mul, logDeriv_fun_mul,
      logDeriv_fun_pow hd2 6, logDeriv_fun_pow hd6 6,
      logDeriv_fun_pow hd1 6, logDeriv_fun_pow hd3 6,
      logDeriv_eta_nat_mul (d := 1) (by decide) τ,
      logDeriv_eta_nat_mul (d := 2) (by decide) τ,
      logDeriv_eta_nat_mul (d := 3) (by decide) τ,
      logDeriv_eta_nat_mul (d := 6) (by decide) τ,
      E2_nat_mul_eq_scaleGL (d := 1) (by decide) τ,
      E2_nat_mul_eq_scaleGL (d := 2) (by decide) τ,
      E2_nat_mul_eq_scaleGL (d := 3) (by decide) τ,
      E2_nat_mul_eq_scaleGL (d := 6) (by decide) τ]
    · simp only [dombD0, add_apply, sub_apply, neg_apply, smul_apply, dombC2_apply, dombC3_apply,
        dombC6_apply, TauCeti.EisensteinSeries.correctedE2_apply, scaleGL_one, one_smul,
        smul_eq_mul]
      push_cast; ring
    · exact pow_ne_zero 6 hn1
    · exact pow_ne_zero 6 hn3
    · exact hd1.pow 6
    · exact hd3.pow 6
    · exact pow_ne_zero 6 hn2
    · exact pow_ne_zero 6 hn6
    · exact hd2.pow 6
    · exact hd6.pow 6
    · exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 6 hn2) (pow_ne_zero 6 hn6))
    · exact mul_ne_zero (pow_ne_zero 6 hn1) (pow_ne_zero 6 hn3)
    · exact ((hd2.pow 6).mul (hd6.pow 6)).neg
    · exact (hd1.pow 6).mul (hd3.pow 6)
  rw [normalizedDerivOfComplex_eq_logDeriv_mul τ (dombXi_ne_zero τ), hlog]
  have h2piI : (2 : ℂ) * ↑π * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  field_simp [h2piI]

private lemma tendsto_modularForm_atImInfty {k : ℤ} (f : ModularForm dombGamma06 k) :
    Tendsto (fun τ : ℍ ↦ f τ) atImInfty (𝓝 ((qExpansion 1 f).coeff 0)) := by
  have hf_per : Function.Periodic (⇑f ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_dombGamma06
  have hf_an : AnalyticAt ℂ (cuspFunction 1 (⇑f)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_strictPeriods_dombGamma06
  have h0 : cuspFunction 1 (⇑f) 0 = (qExpansion 1 f).coeff 0 := by
    simp [UpperHalfPlane.qExpansion_coeff]
  rw [← h0]
  refine (hf_an.continuousAt.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)).congr
    fun τ ↦ ?_
  exact UpperHalfPlane.eq_cuspFunction τ one_ne_zero hf_per

private lemma exists_const_eq_of_normalizedDeriv_div_zero {f g : ℍ → ℂ} (hf : MDiff f)
    (hg : MDiff g) (hg0 : ∀ τ : ℍ, g τ ≠ 0)
    (hD : ∀ τ : ℍ, D f τ * g τ - f τ * D g τ = 0) :
    ∃ c : ℂ, ∀ τ : ℍ, f τ = c * g τ := by
  let q : ℂ → ℂ := fun z ↦ (f ∘ ofComplex) z / (g ∘ ofComplex) z
  have hq_diff : DifferentiableOn ℂ q upperHalfPlaneSet := fun z hz ↦ by
    have hf' := (UpperHalfPlane.mdifferentiable_iff.mp hf) z hz
    have hg' := (UpperHalfPlane.mdifferentiable_iff.mp hg) z hz
    have hg_ne : (g ∘ ofComplex) z ≠ 0 := by
      rw [Function.comp_apply, ofComplex_apply_of_im_pos hz]; exact hg0 _
    exact (hf'.div hg' hg_ne)
  have hq_deriv : ∀ z ∈ upperHalfPlaneSet, deriv q z = 0 := fun z hz ↦ by
    set τ : ℍ := ⟨z, hz⟩
    have hzτ : (τ : ℂ) = z := rfl
    have hf' : DifferentiableAt ℂ (f ∘ ofComplex) z :=
      ((UpperHalfPlane.mdifferentiable_iff.mp hf) z hz).differentiableAt
        (isOpen_upperHalfPlaneSet.mem_nhds hz)
    have hg' : DifferentiableAt ℂ (g ∘ ofComplex) z :=
      ((UpperHalfPlane.mdifferentiable_iff.mp hg) z hz).differentiableAt
        (isOpen_upperHalfPlaneSet.mem_nhds hz)
    have hg_ne : (g ∘ ofComplex) z ≠ 0 := by
      rw [Function.comp_apply, ofComplex_apply_of_im_pos hz]; exact hg0 τ
    have hq_eq : deriv q z =
        (deriv (f ∘ ofComplex) z * (g ∘ ofComplex) z -
          (f ∘ ofComplex) z * deriv (g ∘ ofComplex) z) / (g ∘ ofComplex) z ^ 2 :=
      deriv_fun_div hf' hg' hg_ne
    rw [hq_eq]
    have h2piI : (2 : ℂ) * ↑π * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hDf : deriv (f ∘ ofComplex) z = (2 * ↑π * I) * D f τ := by
      change deriv (f ∘ ofComplex) z =
        (2 * ↑π * I) * ((2 * ↑π * I)⁻¹ * deriv (f ∘ ofComplex) (τ : ℂ))
      rw [hzτ, mul_inv_cancel_left₀ h2piI]
    have hDg : deriv (g ∘ ofComplex) z = (2 * ↑π * I) * D g τ := by
      change deriv (g ∘ ofComplex) z =
        (2 * ↑π * I) * ((2 * ↑π * I)⁻¹ * deriv (g ∘ ofComplex) (τ : ℂ))
      rw [hzτ, mul_inv_cancel_left₀ h2piI]
    have hfτ : (f ∘ ofComplex) z = f τ := by simp [ofComplex_apply_of_im_pos hz, τ]
    have hgτ : (g ∘ ofComplex) z = g τ := by simp [ofComplex_apply_of_im_pos hz, τ]
    rw [hDf, hDg, hfτ, hgτ]
    have := hD τ
    calc ((2 * ↑π * I) * D f τ * g τ - f τ * ((2 * ↑π * I) * D g τ)) / g τ ^ 2
        = (2 * ↑π * I) * (D f τ * g τ - f τ * D g τ) / g τ ^ 2 := by ring
      _ = 0 := by rw [this]; ring
  obtain ⟨c, hc⟩ := isOpen_upperHalfPlaneSet.exists_is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hq_diff hq_deriv
  refine ⟨c, fun τ ↦ ?_⟩
  have hmem : (τ : ℂ) ∈ upperHalfPlaneSet := τ.im_pos
  have hval := hc (τ : ℂ) hmem
  simp only [q, Function.comp_apply, ofComplex_apply] at hval
  exact (div_eq_iff (hg0 τ)).mp hval

/-- Identification `dombA = ⇑dombA0` on $\mathbb{H}$. -/
theorem dombA_eq_dombA0 (τ : ℍ) : dombA τ = dombA0 τ := by
  have hD : ∀ u : ℍ, D (⇑dombA0) u * dombA u - dombA0 u * D dombA u = 0 := fun u ↦ by
    have hS := congrFun (congrArg DFunLike.coe serreDerivativeMF_dombA0) u
    simp only [coe_serreDerivativeMF, serreDerivative_apply, ModularForm.coe_mul,
      Pi.mul_apply] at hS
    have hDA0 : D (⇑dombA0) u = ((1 / 6 : ℂ) * E2 u + dombM0 u) * dombA0 u := by
      linear_combination hS
    rw [hDA0, normalizedDerivOfComplex_dombA]
    ring
  obtain ⟨c, hc⟩ := exists_const_eq_of_normalizedDeriv_div_zero dombA0.holo'
    mdifferentiable_dombA dombA_ne_zero hD
  have hlimA0 : Tendsto (fun u : ℍ ↦ dombA0 u) atImInfty (𝓝 1) := by
    simpa [qExpansion_coeff_dombA0_small] using tendsto_modularForm_atImInfty dombA0
  have hlim_c : Tendsto (fun u : ℍ ↦ c * dombA u) atImInfty (𝓝 (c * 1)) :=
    tendsto_const_nhds.mul tendsto_dombA_atImInfty
  have hlim_eq : Tendsto (fun u : ℍ ↦ dombA0 u) atImInfty (𝓝 (c * 1)) :=
    hlim_c.congr fun u ↦ (hc u).symm
  have hc1 : c = 1 := by
    have := tendsto_nhds_unique hlimA0 hlim_eq
    simpa using this.symm
  have hτ : dombA0 τ = c * dombA τ := hc τ
  rw [hτ, hc1, one_mul]

/-- The weight-$2$ modular form $A$ on $\Gamma_0(6)$ (`dombA0`, with `⇑dombAModularForm = dombA`).
-/
def dombAModularForm : ModularForm dombGamma06 2 := dombA0

/-- Coercion of `dombAModularForm` equals `dombA`. -/
@[simp, grind =]
theorem coe_dombAModularForm : ⇑dombAModularForm = dombA :=
  funext fun τ ↦ (dombA_eq_dombA0 τ).symm

/-- Pointwise evaluation of `dombAModularForm` equals `dombA`. -/
@[simp, grind =]
theorem dombAModularForm_apply (τ : ℍ) : dombAModularForm τ = dombA τ :=
  (dombA_eq_dombA0 τ).symm

/-- Identification `dombA * dombXi = ⇑dombX0` on $\mathbb{H}$. -/
theorem dombA_mul_dombXi_eq_dombX0 (τ : ℍ) : dombA τ * dombXi τ = dombX0 τ := by
  have hprod_ne : ∀ u : ℍ, dombA u * dombXi u ≠ 0 := fun u ↦
    mul_ne_zero (dombA_ne_zero u) (dombXi_ne_zero u)
  have hD : ∀ u : ℍ,
      D (⇑dombX0) u * (dombA u * dombXi u) -
        dombX0 u * D (fun v ↦ dombA v * dombXi v) u = 0 := fun u ↦ by
    have hS := congrFun (congrArg DFunLike.coe serreDerivativeMF_dombX0) u
    simp only [coe_serreDerivativeMF, serreDerivative_apply, ModularForm.coe_mul, Pi.mul_apply,
      add_apply] at hS
    have hDX0 : D (⇑dombX0) u = (dombD0 u + (1 / 6 : ℂ) * E2 u + dombM0 u) * dombX0 u := by
      linear_combination hS
    have hDprod : D (fun v ↦ dombA v * dombXi v) u =
        (dombD0 u + (1 / 6 : ℂ) * E2 u + dombM0 u) * (dombA u * dombXi u) := by
      have hpm := congrFun (normalizedDerivOfComplex_mul dombA dombXi
        mdifferentiable_dombA mdifferentiable_dombXi) u
      change D (fun v ↦ dombA v * dombXi v) u = D dombA u * dombXi u + dombA u * D dombXi u at hpm
      rw [hpm, normalizedDerivOfComplex_dombA, normalizedDerivOfComplex_dombXi]
      ring
    rw [hDX0, hDprod]
    ring
  obtain ⟨c, hc⟩ := exists_const_eq_of_normalizedDeriv_div_zero dombX0.holo'
    (mdifferentiable_dombA.mul mdifferentiable_dombXi) hprod_ne hD
  have hlimX0 : Tendsto (fun u : ℍ ↦ dombX0 u / 𝕢 1 (u : ℂ)) atImInfty (𝓝 (-1)) := by
    have h0 : (qExpansion 1 dombX0).coeff 0 = 0 := by simp [qExpansion_coeff_dombX0_small]
    have h1 : (qExpansion 1 dombX0).coeff 1 = -1 := by simp [qExpansion_coeff_dombX0_small]
    simpa [h1] using TauCeti.UpperHalfPlane.tendsto_div_qParam_atImInfty one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex dombX0 one_mem_strictPeriods_dombGamma06)
      (ModularFormClass.analyticAt_cuspFunction_zero dombX0 one_pos
        one_mem_strictPeriods_dombGamma06).differentiableAt h0
  have hlim_rhs : Tendsto (fun u : ℍ ↦ c * (dombA u * (dombXi u / 𝕢 1 (u : ℂ)))) atImInfty
      (𝓝 (c * (1 * (-1)))) :=
    tendsto_const_nhds.mul (tendsto_dombA_atImInfty.mul tendsto_dombXi_div_qParam_atImInfty)
  have hlim_lhs : Tendsto (fun u : ℍ ↦ dombX0 u / 𝕢 1 (u : ℂ)) atImInfty (𝓝 (c * (1 * (-1)))) :=
    hlim_rhs.congr fun u ↦ by
      have hu : dombX0 u = c * (dombA u * dombXi u) := hc u
      rw [hu]; ring
  have hc1 : c = 1 := by
    have h := tendsto_nhds_unique hlimX0 hlim_lhs
    linear_combination h
  have hτ : dombX0 τ = c * (dombA τ * dombXi τ) := hc τ
  rw [hτ, hc1, one_mul]

/-- Expression $\xi(\tau) = X_0(\tau) / A(\tau)$ on $\mathbb{H}$. -/
theorem dombXi_eq_dombX0_div_dombA (τ : ℍ) : dombXi τ = dombX0 τ / dombA τ :=
  eq_div_of_mul_eq (dombA_ne_zero τ) (by rw [mul_comm]; exact dombA_mul_dombXi_eq_dombX0 τ)

/-- Modular invariance of $\xi(\tau)$ under $\Gamma_0(6)$. -/
theorem dombXi_Gamma0_invariant {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 6) (τ : ℍ) :
    dombXi (γ • τ) = dombXi τ := by
  have hg : mapGL ℝ γ ∈ dombGamma06 := Subgroup.mem_map_of_mem _ hγ
  have hdet : 0 < (mapGL ℝ γ : GL (Fin 2) ℝ).val.det := by
    change 0 < (γ.map (Int.castRingHom ℝ) : SL(2, ℝ)).1.det
    rw [Matrix.SpecialLinearGroup.det_coe]
    norm_num
  have hAτ := SlashInvariantForm.slash_action_eqn_of_det_pos dombAModularForm hg hdet τ
  have hXτ := SlashInvariantForm.slash_action_eqn_of_det_pos dombX0 hg hdet τ
  have hsmul : (mapGL ℝ γ : GL (Fin 2) ℝ) • τ = γ • τ := rfl
  rw [hsmul] at hAτ hXτ
  rw [dombXi_eq_dombX0_div_dombA, dombXi_eq_dombX0_div_dombA, ← dombAModularForm_apply (γ • τ),
    ← dombAModularForm_apply τ, hXτ, hAτ, dombAModularForm_apply]
  have hden : denom (mapGL ℝ γ) (τ : ℂ) ^ (2 : ℤ) ≠ 0 := zpow_ne_zero 2 (denom_ne_zero _ _)
  have hdet_ne : ((|(mapGL ℝ γ).det.val| : ℝ) : ℂ) ^ (1 - (2 : ℤ)) ≠ 0 := by simp
  field_simp [hden, hdet_ne, dombA_ne_zero τ]

/-- Differential equation $(D\xi / \xi)^2 = A^2 (1 - 4\xi)(1 - 16\xi)$ on $\mathbb{H}$. -/
theorem normalizedDerivOfComplex_dombXi_div_sq (τ : ℍ) :
    (D dombXi τ / dombXi τ) ^ 2 =
      dombA τ ^ 2 * (1 - 4 * dombXi τ) * (1 - 16 * dombXi τ) := by
  have hD : D dombXi τ / dombXi τ = dombD0 τ := by
    rw [normalizedDerivOfComplex_dombXi, mul_div_cancel_right₀ _ (dombXi_ne_zero τ)]
  have hsq := congrFun (congrArg DFunLike.coe dombD0_sq) τ
  simp only [add_apply, sub_apply, smul_apply, ModularForm.coe_mul, Pi.mul_apply,
    smul_eq_mul] at hsq
  rw [sq, hD, hsq, ← dombA_eq_dombA0 τ, ← dombA_mul_dombXi_eq_dombX0 τ]
  ring

/-- Identity $(D\xi / \xi) \cdot A \cdot \xi = -g(\tau)$ on $\mathbb{H}$. -/
theorem normalizedDerivOfComplex_dombXi_div_mul_dombA_mul_dombXi (τ : ℍ) :
    (D dombXi τ / dombXi τ) * dombA τ * dombXi τ = -dombG τ := by
  have hD : D dombXi τ / dombXi τ = dombD0 τ := by
    rw [normalizedDerivOfComplex_dombXi, mul_div_cancel_right₀ _ (dombXi_ne_zero τ)]
  have hmul := congrFun (congrArg DFunLike.coe dombD0_mul_dombX0) τ
  simp only [ModularForm.coe_mul, Pi.mul_apply, neg_apply] at hmul
  rw [hD, mul_assoc, dombA_mul_dombXi_eq_dombX0 τ, hmul, dombG]

/-- Pointwise derivative identity for `D dombD0`:
$D D_0 = (\frac{1}{6} E_2 + M_0) D_0 - 10 A^2 \xi + 64 A^2 \xi^2$. -/
theorem normalizedDerivOfComplex_dombD0 (τ : ℍ) :
    D (⇑dombD0) τ = ((1 / 6 : ℂ) * E2 τ + dombM0 τ) * dombD0 τ -
      10 * dombA τ ^ 2 * dombXi τ + 64 * dombA τ ^ 2 * dombXi τ ^ 2 := by
  have hS := congrFun (congrArg DFunLike.coe serreDerivativeMF_dombD0) τ
  simp only [coe_serreDerivativeMF, serreDerivative_apply, sub_apply, add_apply, smul_apply,
    ModularForm.coe_mul, Pi.mul_apply, smul_eq_mul] at hS
  rw [← dombA_eq_dombA0 τ, ← dombA_mul_dombXi_eq_dombX0 τ] at hS
  linear_combination hS

/-- Pointwise derivative identity for the logarithmic-derivative weight-$2$ quasi-modular factor
$\frac{1}{6} E_2 + M_0 = (D A) / A$:
$D(\frac{1}{6} E_2 + M_0) = \frac{1}{2}(\frac{1}{6} E_2 + M_0)^2 + 4 A^2 \xi - 32 A^2 \xi^2$. -/
theorem normalizedDerivOfComplex_dombLogDeriv (τ : ℍ) :
    D (fun u : ℍ ↦ (1 / 6 : ℂ) * E2 u + dombM0 u) τ =
      (1 / 2 : ℂ) * ((1 / 6 : ℂ) * E2 τ + dombM0 τ) ^ 2 +
        4 * dombA τ ^ 2 * dombXi τ - 32 * dombA τ ^ 2 * dombXi τ ^ 2 := by
  have hS := congrArg (fun f : ModularForm dombGamma06 (2 + 2) ↦ f τ) serreDerivativeMF_dombM0
  simp only [coe_serreDerivativeMF, serreDerivative_apply, sub_apply, add_apply, smul_apply,
    ModularForm.coe_mul, Pi.mul_apply, smul_eq_mul] at hS
  rw [dombE4One_apply, ← dombA_eq_dombA0 τ, ← dombA_mul_dombXi_eq_dombX0 τ] at hS
  have hE2 := congrFun Derivative.normalizedDerivOfComplex_E₂ τ
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.pow_apply] at hE2
  have hsum : D (fun u : ℍ ↦ (1 / 6 : ℂ) * E2 u + dombM0 u) τ =
      (1 / 6 : ℂ) * D E2 τ + D (⇑dombM0) τ := by
    have ha := congrFun (normalizedDerivOfComplex_add ((1 / 6 : ℂ) • E2) (⇑dombM0)
      (E2_mdifferentiable.const_smul _) dombM0.holo') τ
    have hs := congrFun (normalizedDerivOfComplex_smul (1 / 6 : ℂ) E2 E2_mdifferentiable) τ
    change D (fun u : ℍ ↦ (1 / 6 : ℂ) * E2 u + dombM0 u) τ =
      D ((1 / 6 : ℂ) • E2) τ + D (⇑dombM0) τ at ha
    rw [ha, hs]; rfl
  rw [hsum, hE2]
  linear_combination hS

/-- Pointwise identity for `dombG` in terms of `dombD0`, `dombA`, and `dombXi`:
$g(\tau) = -D_0(\tau) A(\tau) \xi(\tau)$. -/
theorem dombG_eq_neg_dombD0_mul_dombA_mul_dombXi (τ : ℍ) :
    dombG τ = -(dombD0 τ * (dombA τ * dombXi τ)) := by
  have hmul := congrFun (congrArg DFunLike.coe dombD0_mul_dombX0) τ
  simp only [ModularForm.coe_mul, Pi.mul_apply, neg_apply] at hmul
  rw [dombG, dombA_mul_dombXi_eq_dombX0 τ, ← neg_inj, neg_neg]
  exact hmul.symm

/-- Periodicity of `dombG`: `dombG ∘ ofComplex` has period `1`. -/
theorem periodic_dombG : Function.Periodic (dombG ∘ ofComplex) 1 :=
  SlashInvariantFormClass.periodic_comp_ofComplex dombGModularForm one_mem_strictPeriods_dombGamma06

/-- Fourier coefficients of `dombG`: `(qExpansion 1 dombG).coeff n` equals
$\sigma_3(n) - \sigma_3(n/2) - 9\sigma_3(n/3) + 9\sigma_3(n/6)$. -/
theorem qExpansion_coeff_dombG (n : ℕ) :
    (qExpansion 1 dombG).coeff n =
      ((σ 3 n : ℤ) - (if 2 ∣ n then (σ 3 (n / 2) : ℤ) else 0) -
        9 * (if 3 ∣ n then (σ 3 (n / 3) : ℤ) else 0) +
        9 * (if 6 ∣ n then (σ 3 (n / 6) : ℤ) else 0) : ℤ) :=
  qExpansion_coeff_dombGModularForm n

end Identification

end Papers.arxiv_2604_06239

end
