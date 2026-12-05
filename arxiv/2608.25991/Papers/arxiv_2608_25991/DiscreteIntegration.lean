module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huilong Ren, "Plasticity as Directional
   Stationarity: Yielding, Flow, and Hardening from One Functional", arXiv:2608.25991 (v1),
   https://arxiv.org/abs/2608.25991v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Optimization.Complementarity.FischerBurmeister
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2608_25991.Defs
public import Papers.arxiv_2608_25991.HardeningAndGradient
public import Papers.arxiv_2608_25991.TensorialJ2
public import Papers.arxiv_2608_25991.VariationalFoundation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Time-Discrete Constitutive Integration: Radial Return, Viscous Residuals, and Chaboche Update

Formalization of Appendices A.1, A.2, and A.6 (`\label{app:ss_discrete}`, lines 2207--2306 and
2480--2493) of Huilong Ren (`arXiv:2608.25991v1`) under standard Lean axioms: backward-Euler radial
return for mixed-hardening $J_2$ plasticity, Perzyna viscous discrete residuals, closed-form
$m = 1$ / general-$m$ unique solvability and rate-independent limit, backward-Euler Chaboche dynamic
recovery update, and a joint `Fin 3` discrete integration witness.

## Main declarations

- `j2TrialStress`, `j2TrialRelativeStress`, `j2TrialYieldForce`, `j2ClosedReturnDeltaP`,
  `j2ReturnDevStress`, `j2ReturnBackstress`, `j2ReturnBackstress_eq_j2Backstress`,
  `j2ReturnDevStress_eq_deviatoric_isotropicElasticity`, `j2ReturnRelativeStress_collinear`,
  `vonMisesStress_smul_sub_eq_abs`, `vonMisesStress_j2Return_eq`, `vonMisesNormal_j2Return_eq`,
  `j2RadialBranchYield`, `j2ClosedReturnDeltaP_eq_zero_of_trial_le`, `j2RadialBranchYield_kkt_iff`,
  `j2RadialReturn_state_update_kkt`: backward-Euler $J_2$ radial return and discrete KKT theorem
  (`eq:ss_example_trial`--`eq:ss_example_state_update`).
- `perzynaDiscreteResidual`, `perzynaDiscreteResidual_eq`, `perzynaDiscreteResidual_eq_zero_iff`,
  `perzynaDiscreteResidual_eq_zero_nonneg`, `hasDerivAt_perzynaDiscreteResidual_pos`,
  `j2PerzynaDiscreteResidual`, `j2PerzynaClosedDeltaP`,
  `j2PerzynaDiscreteResidual_m_one_eq_zero_iff`, `strictMono_j2PerzynaDiscreteResidual`,
  `existsUnique_j2PerzynaDiscreteResidual`, `tendsto_j2PerzynaClosedDeltaP_eta_zero`: backward-Euler
  Perzyna residual derivative, closed-form $m = 1$ update, general-$m$ unique solvability, and
  $\eta \to 0^+$ rate-independent limit (`eq:ss_vp_discrete_residual`--`eq:ss_vp_j2_closed`).
- `chabocheBackwardEulerResidual`, `chabocheBackwardEulerUpdate`,
  `chabocheBackwardEulerResidual_eq_zero_iff`, `trace_chabocheBackwardEulerUpdate`,
  `appendixA_discrete_witness_fin_three`: backward-Euler Chaboche dynamic recovery update
  (`eq:chaboche_update`) and non-vacuous `Fin 3` witness.

## Source correspondence

- `main.tex` (`arXiv:2608.25991v1`, Appendices A.1, A.2, A.6):
  `\label{app:ss_discrete}`, `\label{eq:chaboche_update}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_25991

open Filter Matrix Elasticity
open scoped Matrix.Norms.Frobenius InnerProductSpace Topology

/-! ### 1. Radial Return for Mixed-Hardening J2 Plasticity (Appendix A.1) -/

section RadialReturn

/-- Trial elastic stress $\sigma^{\mathrm{tr}} = \mathbb{C} : (\varepsilon_{n+1} -
\varepsilon_n^p)$. -/
noncomputable def j2TrialStress {ι : Type*} [Fintype ι] (C : FourthOrderTensor ι)
    (εNext εpN : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  applyMatrix C (εNext - εpN)

theorem j2TrialStress_def {ι : Type*} [Fintype ι] (C : FourthOrderTensor ι) :
    j2TrialStress C = fun εNext εpN ↦ applyMatrix C (εNext - εpN) := by rfl

@[simp, grind =]
theorem j2TrialStress_apply {ι : Type*} [Fintype ι] (C : FourthOrderTensor ι)
    (εNext εpN : Matrix ι ι ℝ) :
    j2TrialStress C εNext εpN = applyMatrix C (εNext - εpN) := by rfl

/-- Trial deviatoric relative stress $\xi^{\mathrm{tr}} = \mathrm{dev}\,\sigma^{\mathrm{tr}} -
\beta_n$. -/
noncomputable def j2TrialRelativeStress {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : FourthOrderTensor ι) (Ck : ℝ) (εNext εpN : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  j2RelativeForce (j2TrialStress C εNext εpN) εpN Ck

theorem j2TrialRelativeStress_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : FourthOrderTensor ι) (Ck : ℝ) :
    j2TrialRelativeStress C Ck = fun εNext εpN ↦
      j2RelativeForce (j2TrialStress C εNext εpN) εpN Ck := by rfl

@[simp, grind =]
theorem j2TrialRelativeStress_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : FourthOrderTensor ι) (Ck : ℝ) (εNext εpN : Matrix ι ι ℝ) :
    j2TrialRelativeStress C Ck εNext εpN =
      j2RelativeForce (j2TrialStress C εNext εpN) εpN Ck := by rfl

/-- Trial directional yield force $F^{\mathrm{tr}} = q^{\mathrm{tr}} - \sigma_y - H_i p_n$. -/
noncomputable def j2TrialYieldForce {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : FourthOrderTensor ι) (Ck σy Hi : ℝ) (εNext εpN : Matrix ι ι ℝ) (pN : ℝ) : ℝ :=
  j2YieldForce (j2TrialRelativeStress C Ck εNext εpN) σy Hi pN

theorem j2TrialYieldForce_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : FourthOrderTensor ι) (Ck σy Hi : ℝ) :
    j2TrialYieldForce C Ck σy Hi = fun εNext εpN pN ↦
      j2YieldForce (j2TrialRelativeStress C Ck εNext εpN) σy Hi pN := by rfl

@[simp, grind =]
theorem j2TrialYieldForce_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : FourthOrderTensor ι) (Ck σy Hi : ℝ) (εNext εpN : Matrix ι ι ℝ) (pN : ℝ) :
    j2TrialYieldForce C Ck σy Hi εNext εpN pN =
      j2YieldForce (j2TrialRelativeStress C Ck εNext εpN) σy Hi pN := by rfl

/-- Closed-form backward-Euler radial-return plastic multiplier
$\Delta p = \langle q^{\mathrm{tr}} - \sigma_y - H_i p_n \rangle_+ / (3 G_s + C_k + H_i)$. -/
noncomputable def j2ClosedReturnDeltaP (Gs Ck σy Hi qTr pN : ℝ) : ℝ :=
  max (qTr - σy - Hi * pN) 0 / (3 * Gs + Ck + Hi)

theorem j2ClosedReturnDeltaP_def :
    j2ClosedReturnDeltaP = fun Gs Ck σy Hi qTr pN ↦
      max (qTr - σy - Hi * pN) 0 / (3 * Gs + Ck + Hi) := by rfl

@[simp, grind =]
theorem j2ClosedReturnDeltaP_apply (Gs Ck σy Hi qTr pN : ℝ) :
    j2ClosedReturnDeltaP Gs Ck σy Hi qTr pN =
      max (qTr - σy - Hi * pN) 0 / (3 * Gs + Ck + Hi) := by rfl

/-- Deviatoric stress return update
$\mathrm{dev}\,\sigma_{n+1} = \mathrm{dev}\,\sigma^{\mathrm{tr}} - 2 G_s \Delta p\,N$. -/
noncomputable def j2ReturnDevStress {ι : Type*} (devσTr : Matrix ι ι ℝ) (Gs Δp : ℝ)
    (N : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  devσTr - (2 * Gs * Δp) • N

theorem j2ReturnDevStress_def {ι : Type*} :
    (j2ReturnDevStress : Matrix ι ι ℝ → ℝ → ℝ → Matrix ι ι ℝ → Matrix ι ι ℝ) =
      fun devσTr Gs Δp N ↦ devσTr - (2 * Gs * Δp) • N := by rfl

@[simp, grind =]
theorem j2ReturnDevStress_apply {ι : Type*} (devσTr : Matrix ι ι ℝ) (Gs Δp : ℝ)
    (N : Matrix ι ι ℝ) :
    j2ReturnDevStress devσTr Gs Δp N = devσTr - (2 * Gs * Δp) • N := by rfl

/-- Backstress return update
$\beta_{n+1} = \beta_n + \frac{2}{3} C_k \Delta p\,N$. -/
noncomputable def j2ReturnBackstress {ι : Type*} (βN : Matrix ι ι ℝ) (Ck Δp : ℝ)
    (N : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  βN + ((2 / 3 : ℝ) * Ck * Δp) • N

theorem j2ReturnBackstress_def {ι : Type*} :
    (j2ReturnBackstress : Matrix ι ι ℝ → ℝ → ℝ → Matrix ι ι ℝ → Matrix ι ι ℝ) =
      fun βN Ck Δp N ↦ βN + ((2 / 3 : ℝ) * Ck * Δp) • N := by rfl

@[simp, grind =]
theorem j2ReturnBackstress_apply {ι : Type*} (βN : Matrix ι ι ℝ) (Ck Δp : ℝ)
    (N : Matrix ι ι ℝ) :
    j2ReturnBackstress βN Ck Δp N = βN + ((2 / 3 : ℝ) * Ck * Δp) • N := by rfl

/-- Consistency of `j2ReturnBackstress` with the Prager backstress of
$\varepsilon_{n+1}^p = \varepsilon_n^p + \Delta p\,N$. -/
theorem j2ReturnBackstress_eq_j2Backstress {ι : Type*} (Ck Δp : ℝ) (εpN N : Matrix ι ι ℝ) :
    j2ReturnBackstress (j2Backstress Ck εpN) Ck Δp N = j2Backstress Ck (εpN + Δp • N) := by
  ext i j
  simp only [j2ReturnBackstress_apply, j2Backstress_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- Consistency of `j2ReturnDevStress` with isotropic elasticity applied to
$\varepsilon_{n+1} - (\varepsilon_n^p + \Delta p\,N)$. -/
theorem j2ReturnDevStress_eq_deviatoric_isotropicElasticity {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (κ Gs Δp : ℝ) {εNext εpN N : Matrix ι ι ℝ}
    (hε : (εNext - εpN).IsSymm) (hNsymm : N.IsSymm) (hNtr : N.trace = 0) :
    deviatoric (applyMatrix (isotropicElasticity κ Gs) (εNext - (εpN + Δp • N))) =
      j2ReturnDevStress (deviatoric (j2TrialStress (isotropicElasticity κ Gs) εNext εpN))
        Gs Δp N := by
  have hsub : εNext - (εpN + Δp • N) = (εNext - εpN) - Δp • N := by abel
  rw [hsub, deviatoric_applyMatrix_isotropicElasticity κ Gs (hε.sub (hNsymm.smul Δp)),
    deviatoric_sub, deviatoric_smul, deviatoric_eq_self_iff.mpr hNtr, smul_sub,
    j2ReturnDevStress_apply, j2TrialStress_apply,
    deviatoric_applyMatrix_isotropicElasticity κ Gs hε, smul_smul]

/-- Relative stress along the radial return update:
$\xi_{n+1} = (1 - \frac{3 G_s + C_k}{q^{\mathrm{tr}}} \Delta p)\,\xi^{\mathrm{tr}}$ when
$N = N(\xi^{\mathrm{tr}})$ and $q^{\mathrm{tr}} > 0$. -/
theorem j2ReturnRelativeStress_collinear {ι : Type*} [Fintype ι]
    (devσTr βN : Matrix ι ι ℝ) (Gs Ck Δp : ℝ)
    (hq : 0 < vonMisesStress (devσTr - βN)) :
    let ξTr := devσTr - βN
    j2ReturnDevStress devσTr Gs Δp (vonMisesNormal ξTr) -
        j2ReturnBackstress βN Ck Δp (vonMisesNormal ξTr) =
      (1 - (3 * Gs + Ck) * Δp / vonMisesStress ξTr) • ξTr := by
  intro ξTr
  ext i j
  simp only [j2ReturnDevStress_apply, j2ReturnBackstress_apply, vonMisesNormal_apply,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ξTr]
  have hq0 : vonMisesStress (devσTr - βN) ≠ 0 := hq.ne'
  field_simp
  ring

/-- Scalar norm formula `q_{n+1} = |q^{tr} - (3 G_s + C_k) Δp|` (`eq:ss_example_q_return`). -/
theorem vonMisesStress_smul_sub_eq_abs {ι : Type*} [Fintype ι] (ξTr : Matrix ι ι ℝ)
    (Gs Ck Δp : ℝ) (hq : 0 < vonMisesStress ξTr) :
    vonMisesStress ((1 - (3 * Gs + Ck) * Δp / vonMisesStress ξTr) • ξTr) =
      |vonMisesStress ξTr - (3 * Gs + Ck) * Δp| := by
  rw [vonMisesStress_apply, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
    real_inner_comm ((1 - (3 * Gs + Ck) * Δp / vonMisesStress ξTr) • ξTr) ξTr,
    Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]
  have hsq : vonMisesStress ξTr ^ 2 = (3 / 2 : ℝ) * ⟪ξTr, ξTr⟫_ℝ := by
    rw [vonMisesStress_apply, Real.sq_sqrt (mul_nonneg (by norm_num) real_inner_self_nonneg)]
  have hmul : (3 / 2 : ℝ) *
      ((1 - (3 * Gs + Ck) * Δp / vonMisesStress ξTr) *
        ((1 - (3 * Gs + Ck) * Δp / vonMisesStress ξTr) * ⟪ξTr, ξTr⟫_ℝ)) =
      (vonMisesStress ξTr - (3 * Gs + Ck) * Δp) ^ 2 := by
    have hq0 : vonMisesStress ξTr ≠ 0 := hq.ne'
    have hxx : ⟪ξTr, ξTr⟫_ℝ = (2 / 3 : ℝ) * vonMisesStress ξTr ^ 2 := by linarith
    rw [hxx]
    field_simp
  rw [hmul, Real.sqrt_sq_eq_abs]

/-- On the non-overshooting branch $(3 G_s + C_k)\Delta p \le q^{\mathrm{tr}}$,
$q_{n+1} = q^{\mathrm{tr}} - (3 G_s + C_k)\Delta p$ (`eq:ss_example_q_return`). -/
theorem vonMisesStress_j2Return_eq {ι : Type*} [Fintype ι] (devσTr βN : Matrix ι ι ℝ)
    (Gs Ck Δp : ℝ) (hq : 0 < vonMisesStress (devσTr - βN))
    (hle : (3 * Gs + Ck) * Δp ≤ vonMisesStress (devσTr - βN)) :
    let ξTr := devσTr - βN
    vonMisesStress (j2ReturnDevStress devσTr Gs Δp (vonMisesNormal ξTr) -
        j2ReturnBackstress βN Ck Δp (vonMisesNormal ξTr)) =
      vonMisesStress ξTr - (3 * Gs + Ck) * Δp := by
  intro ξTr
  rw [j2ReturnRelativeStress_collinear devσTr βN Gs Ck Δp hq,
    vonMisesStress_smul_sub_eq_abs ξTr Gs Ck Δp hq, abs_of_nonneg (sub_nonneg.mpr hle)]

/-- Strictly before apex collapse ($(3 G_s + C_k)\Delta p < q^{\mathrm{tr}}$), the updated normal
coincides with the trial normal: $N(\xi_{n+1}) = N(\xi^{\mathrm{tr}})$. -/
theorem vonMisesNormal_j2Return_eq {ι : Type*} [Fintype ι] (devσTr βN : Matrix ι ι ℝ)
    (Gs Ck Δp : ℝ) (hlt : (3 * Gs + Ck) * Δp < vonMisesStress (devσTr - βN)) :
    let ξTr := devσTr - βN
    let ξNext := j2ReturnDevStress devσTr Gs Δp (vonMisesNormal ξTr) -
      j2ReturnBackstress βN Ck Δp (vonMisesNormal ξTr)
    vonMisesNormal ξNext = vonMisesNormal ξTr := by
  intro ξTr ξNext
  have hnn : 0 ≤ vonMisesStress ξTr := by
    rw [vonMisesStress_apply]
    exact Real.sqrt_nonneg _
  by_cases hq0 : vonMisesStress ξTr = 0
  · have hxx : ⟪ξTr, ξTr⟫_ℝ = 0 := by
      have hsq := hq0
      rw [vonMisesStress_apply, Real.sqrt_eq_zero (mul_nonneg (by norm_num) real_inner_self_nonneg)]
        at hsq
      linarith
    have hξ0 : ξTr = 0 := inner_self_eq_zero.mp hxx
    have hN0 : vonMisesNormal ξTr = 0 := by rw [vonMisesNormal_apply, hξ0, smul_zero]
    have hnext : ξNext = ξTr := by
      ext i j
      simp only [ξNext, j2ReturnDevStress_apply, j2ReturnBackstress_apply, hN0,
        smul_zero, sub_zero, add_zero, ξTr, Matrix.sub_apply]
    rw [hnext]
  · have hq : 0 < vonMisesStress ξTr := lt_of_le_of_ne hnn (Ne.symm hq0)
    have hc : 0 < 1 - (3 * Gs + Ck) * Δp / vonMisesStress ξTr := by
      rw [sub_pos, div_lt_one hq]
      exact hlt
    have hnext : ξNext = (1 - (3 * Gs + Ck) * Δp / vonMisesStress ξTr) • ξTr :=
      j2ReturnRelativeStress_collinear devσTr βN Gs Ck Δp hq
    have hqnext : vonMisesStress ξNext =
        (1 - (3 * Gs + Ck) * Δp / vonMisesStress ξTr) * vonMisesStress ξTr := by
      rw [hnext, vonMisesStress_smul_sub_eq_abs ξTr Gs Ck Δp hq, abs_of_pos (sub_pos.mpr hlt)]
      field_simp [hq.ne']
      ring
    conv_lhs => rw [vonMisesNormal_apply, hqnext, hnext]
    rw [vonMisesNormal_apply]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    have h1 : (1 - (3 * Gs + Ck) * Δp / vonMisesStress ξTr) ≠ 0 := hc.ne'
    have h2 : vonMisesStress ξTr ≠ 0 := hq.ne'
    have h3 : vonMisesStress ξTr - (3 * Gs + Ck) * Δp ≠ 0 := (sub_pos.mpr hlt).ne'
    field_simp [h1, h2, h3]

/-- Radial-branch updated scalar yield force
$F_{n+1} = q^{\mathrm{tr}} - (3 G_s + C_k) \Delta p - \sigma_y - H_i (p_n + \Delta p)$
(`eq:ss_example_q_return`). -/
def j2RadialBranchYield (Gs Ck σy Hi qTr pN Δp : ℝ) : ℝ :=
  (qTr - (3 * Gs + Ck) * Δp) - σy - Hi * (pN + Δp)

theorem j2RadialBranchYield_def :
    j2RadialBranchYield = fun Gs Ck σy Hi qTr pN Δp ↦
      (qTr - (3 * Gs + Ck) * Δp) - σy - Hi * (pN + Δp) := by rfl

@[simp, grind =]
theorem j2RadialBranchYield_apply (Gs Ck σy Hi qTr pN Δp : ℝ) :
    j2RadialBranchYield Gs Ck σy Hi qTr pN Δp =
      (qTr - (3 * Gs + Ck) * Δp) - σy - Hi * (pN + Δp) := by rfl

/-- Elastic trial step: if $F^{\mathrm{tr}} = q^{\mathrm{tr}} - \sigma_y - H_i p_n \le 0$, the
closed-form radial-return increment vanishes (`eq:ss_example_closed_return`). -/
theorem j2ClosedReturnDeltaP_eq_zero_of_trial_le {Gs Ck σy Hi qTr pN : ℝ}
    (htr : qTr - σy - Hi * pN ≤ 0) :
    j2ClosedReturnDeltaP Gs Ck σy Hi qTr pN = 0 := by
  rw [j2ClosedReturnDeltaP_apply, max_eq_right htr, zero_div]

/-- Radial-branch discrete KKT characterization: when $3 G_s + C_k + H_i > 0$, the discrete KKT
system holds on the radial branch if and only if $\Delta p$ equals the closed-form radial-return
multiplier (`eq:ss_example_closed_return`). -/
theorem j2RadialBranchYield_kkt_iff {Gs Ck σy Hi qTr pN Δp : ℝ}
    (hden : 0 < 3 * Gs + Ck + Hi) :
    (j2RadialBranchYield Gs Ck σy Hi qTr pN Δp ≤ 0 ∧
        0 ≤ Δp ∧ j2RadialBranchYield Gs Ck σy Hi qTr pN Δp * Δp = 0) ↔
      Δp = j2ClosedReturnDeltaP Gs Ck σy Hi qTr pN := by
  rw [j2RadialBranchYield_apply, j2ClosedReturnDeltaP_apply]
  have hexp : (qTr - (3 * Gs + Ck) * Δp) - σy - Hi * (pN + Δp) =
      (qTr - σy - Hi * pN) - (3 * Gs + Ck + Hi) * Δp := by ring
  rw [hexp]
  rcases le_or_gt (qTr - σy - Hi * pN) 0 with htr | htr
  · rw [max_eq_right htr, zero_div]
    constructor
    · rintro ⟨_, hd0, hcomp⟩
      by_contra hne
      have hdpos : 0 < Δp := lt_of_le_of_ne hd0 (Ne.symm hne)
      have hz := (mul_eq_zero.mp hcomp).resolve_right hdpos.ne'
      nlinarith [mul_pos hden hdpos]
    · rintro rfl
      refine ⟨by linarith, le_rfl, mul_zero _⟩
  · rw [max_eq_left htr.le]
    constructor
    · rintro ⟨hle, _, hcomp⟩
      rcases mul_eq_zero.mp hcomp with hz | rfl
      · exact (eq_div_iff hden.ne').mpr (by linarith)
      · linarith
    · rintro rfl
      have hz : (qTr - σy - Hi * pN) -
          (3 * Gs + Ck + Hi) * ((qTr - σy - Hi * pN) / (3 * Gs + Ck + Hi)) = 0 := by
        rw [mul_div_cancel₀ _ hden.ne', sub_self]
      exact ⟨hz.le, div_nonneg htr.le hden.le, by rw [hz, zero_mul]⟩

/-- Full tensorial radial-return state update (`eq:ss_example_trial`, `eq:ss_example_trial_F`,
`eq:ss_example_closed_return`, `eq:ss_example_state_update`): under isotropic elasticity and Prager
kinematic hardening, the closed-form multiplier $\Delta p$ stays on the non-overshooting radial
branch, updates $\mathrm{dev}\,\sigma_{n+1}$, $\beta_{n+1}$, $p_{n+1}$ consistently with
$\varepsilon_{n+1}^p = \varepsilon_n^p + \Delta p\,N$, preserves $\mathrm{tr}\,\varepsilon_{n+1}^p =
0$, and satisfies the full tensorial discrete KKT conditions. -/
theorem j2RadialReturn_state_update_kkt {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (κ Gs Ck σy Hi pN : ℝ) {εNext εpN : Matrix ι ι ℝ}
    (hε_symm : (εNext - εpN).IsSymm) (hεp_symm : εpN.IsSymm) (hεp_tr : εpN.trace = 0)
    (hHi : 0 ≤ Hi) (hden : 0 < 3 * Gs + Ck + Hi)
    (hR0 : 0 ≤ σy + Hi * pN) :
    let σTr := j2TrialStress (isotropicElasticity κ Gs) εNext εpN
    let ξTr := j2TrialRelativeStress (isotropicElasticity κ Gs) Ck εNext εpN
    let qTr := vonMisesStress ξTr
    let Δp := j2ClosedReturnDeltaP Gs Ck σy Hi qTr pN
    let N := vonMisesNormal ξTr
    let devσNext := j2ReturnDevStress (deviatoric σTr) Gs Δp N
    let βNext := j2ReturnBackstress (j2Backstress Ck εpN) Ck Δp N
    let pNext := pN + Δp
    (3 * Gs + Ck) * Δp ≤ qTr ∧
      (j2YieldForce (devσNext - βNext) σy Hi pNext ≤ 0 ∧
        0 ≤ Δp ∧
        j2YieldForce (devσNext - βNext) σy Hi pNext * Δp = 0) ∧
      devσNext = deviatoric (applyMatrix (isotropicElasticity κ Gs) (εNext - (εpN + Δp • N))) ∧
      βNext = j2Backstress Ck (εpN + Δp • N) ∧
      (εpN + Δp • N).trace = 0 := by
  intro σTr ξTr qTr Δp N devσNext βNext pNext
  have hqnn : 0 ≤ qTr := by
    rw [show qTr = vonMisesStress ξTr from rfl, vonMisesStress_apply]
    positivity
  have hξ_tr : ξTr.trace = 0 := trace_j2RelativeForce σTr Ck hεp_tr
  have hN_tr : N.trace = 0 := by
    change (vonMisesNormal ξTr).trace = 0
    rw [trace_vonMisesNormal, hξ_tr, mul_zero]
  have hσ_symm : σTr.IsSymm := by
    have h := isotropicElasticity_apply_symm_eq κ Gs hε_symm
    change (applyMatrix (isotropicElasticity κ Gs) (εNext - εpN)).IsSymm
    rw [h]
    exact (isSymm_one.smul _).add ((isSymm_deviatoric hε_symm).smul _)
  have hξ_symm : ξTr.IsSymm := by
    simp only [ξTr, j2TrialRelativeStress_apply, j2RelativeForce_apply, j2Backstress_apply]
    exact (isSymm_deviatoric hσ_symm).sub (hεp_symm.smul _)
  have hN_symm : N.IsSymm := isSymm_vonMisesNormal hξ_symm
  have hdev_eq : devσNext =
      deviatoric (applyMatrix (isotropicElasticity κ Gs) (εNext - (εpN + Δp • N))) :=
    (j2ReturnDevStress_eq_deviatoric_isotropicElasticity κ Gs Δp hε_symm hN_symm hN_tr).symm
  have hβ_eq : βNext = j2Backstress Ck (εpN + Δp • N) :=
    j2ReturnBackstress_eq_j2Backstress Ck Δp εpN N
  have htr_next : (εpN + Δp • N).trace = 0 := by
    rw [trace_add, trace_smul, smul_eq_mul, hεp_tr, hN_tr, mul_zero, add_zero]
  have hnonover : (3 * Gs + Ck) * Δp ≤ qTr := by
    rw [show Δp = j2ClosedReturnDeltaP Gs Ck σy Hi qTr pN from rfl, j2ClosedReturnDeltaP_apply]
    rcases le_or_gt (qTr - σy - Hi * pN) 0 with htr | htr
    · rw [max_eq_right htr, zero_div, mul_zero]; exact hqnn
    · rw [max_eq_left htr.le]
      have hdp_nn : 0 ≤ (qTr - σy - Hi * pN) / (3 * Gs + Ck + Hi) := div_nonneg htr.le hden.le
      calc (3 * Gs + Ck) * ((qTr - σy - Hi * pN) / (3 * Gs + Ck + Hi))
          ≤ (3 * Gs + Ck + Hi) * ((qTr - σy - Hi * pN) / (3 * Gs + Ck + Hi)) :=
            mul_le_mul_of_nonneg_right (by linarith) hdp_nn
        _ = qTr - (σy + Hi * pN) := by rw [mul_div_cancel₀ _ hden.ne']; ring
        _ ≤ qTr := by linarith
  have hkkt_rad := (j2RadialBranchYield_kkt_iff (Gs := Gs) (Ck := Ck) (σy := σy) (Hi := Hi)
    (qTr := qTr) (pN := pN) (Δp := Δp) hden).mpr rfl
  have hF_eq : j2YieldForce (devσNext - βNext) σy Hi pNext =
      j2RadialBranchYield Gs Ck σy Hi qTr pN Δp := by
    rw [j2YieldForce_apply, j2RadialBranchYield_apply]
    have hq_next : vonMisesStress (devσNext - βNext) = qTr - (3 * Gs + Ck) * Δp := by
      by_cases hq0 : qTr = 0
      · have hqle : qTr - σy - Hi * pN ≤ 0 := by linarith
        have hΔ0 : Δp = 0 := j2ClosedReturnDeltaP_eq_zero_of_trial_le hqle
        have hξ_id : devσNext - βNext = ξTr := by
          ext i j
          simp only [devσNext, βNext, hΔ0, j2ReturnDevStress_apply, j2ReturnBackstress_apply,
            mul_zero, zero_smul, sub_zero, add_zero, ξTr, j2TrialRelativeStress_apply,
            j2RelativeForce_apply, σTr]
        rw [hξ_id, ← show qTr = vonMisesStress ξTr from rfl, hΔ0, mul_zero, sub_zero]
      · have hqpos : 0 < vonMisesStress ξTr := lt_of_le_of_ne hqnn (Ne.symm hq0)
        have hξ_eq : ξTr = deviatoric σTr - j2Backstress Ck εpN := by
          simp only [ξTr, j2TrialRelativeStress_apply, j2RelativeForce_apply, σTr]
        have hqpos' : 0 < vonMisesStress (deviatoric σTr - j2Backstress Ck εpN) := by
          rwa [← hξ_eq]
        have hnonover' : (3 * Gs + Ck) * Δp ≤
            vonMisesStress (deviatoric σTr - j2Backstress Ck εpN) := by
          rwa [← hξ_eq]
        dsimp only [devσNext, βNext, N]
        rw [hξ_eq, vonMisesStress_j2Return_eq (deviatoric σTr) (j2Backstress Ck εpN) Gs Ck Δp
          hqpos' hnonover', ← hξ_eq]
    rw [hq_next]
  rw [hF_eq]
  exact ⟨hnonover, hkkt_rad, hdev_eq, hβ_eq, htr_next⟩

end RadialReturn

/-! ### 2. Backward-Euler Residual for Viscous Evolution (Appendix A.2) -/

section ViscousDiscreteResidual

/-- Backward-Euler Perzyna viscous residual
$r_a^{\mathrm{vp}} = \Delta\lambda_a - \Delta t\,\dot\lambda_{0a}
\langle F_{a,n+1} / \eta_a \rangle_+^{1/m_a}$ (`eq:ss_vp_discrete_residual`). -/
noncomputable def perzynaDiscreteResidual (Δt dlam₀ η m F Δlam : ℝ) : ℝ :=
  Δlam - Δt * perzynaRate η dlam₀ m F

theorem perzynaDiscreteResidual_def :
    perzynaDiscreteResidual = fun Δt dlam₀ η m F Δlam ↦
      Δlam - Δt * perzynaRate η dlam₀ m F := by rfl

@[simp, grind =]
theorem perzynaDiscreteResidual_apply (Δt dlam₀ η m F Δlam : ℝ) :
    perzynaDiscreteResidual Δt dlam₀ η m F Δlam =
      Δlam - Δt * perzynaRate η dlam₀ m F := by rfl

/-- Expanded overstress form of `perzynaDiscreteResidual`. -/
theorem perzynaDiscreteResidual_eq (Δt dlam₀ η m F Δlam : ℝ) :
    perzynaDiscreteResidual Δt dlam₀ η m F Δlam =
      Δlam - Δt * dlam₀ * (max (F / η) 0) ^ (1 / m) := by
  rw [perzynaDiscreteResidual_apply, perzynaRate_apply, mul_assoc]

/-- Vanishing of the Perzyna discrete residual is equivalent to the backward-Euler rate update
$\Delta\lambda_a = \Delta t\,\dot\lambda_{0a}\langle F_{a,n+1}/\eta_a\rangle_+^{1/m_a}$. -/
theorem perzynaDiscreteResidual_eq_zero_iff (Δt dlam₀ η m F Δlam : ℝ) :
    perzynaDiscreteResidual Δt dlam₀ η m F Δlam = 0 ↔
      Δlam = Δt * perzynaRate η dlam₀ m F := by
  rw [perzynaDiscreteResidual_apply, sub_eq_zero]

/-- Any solution of $r_a^{\mathrm{vp}} = 0$ with $\Delta t \ge 0$ and $\dot\lambda_{0a} \ge 0$
satisfies $\Delta\lambda_a \ge 0$. -/
theorem perzynaDiscreteResidual_eq_zero_nonneg {Δt dlam₀ η m F Δlam : ℝ}
    (hΔt : 0 ≤ Δt) (hdlam₀ : 0 ≤ dlam₀)
    (hres : perzynaDiscreteResidual Δt dlam₀ η m F Δlam = 0) :
    0 ≤ Δlam := by
  rw [perzynaDiscreteResidual_eq_zero_iff] at hres
  rw [hres, perzynaRate_apply]
  exact mul_nonneg hΔt (mul_nonneg hdlam₀ (Real.rpow_nonneg (le_max_right _ _) _))

/-- Positive-overstress derivative of the backward-Euler Perzyna residual
(`eq:ss_vp_residual_derivative`):
$\frac{\partial r_a^{\mathrm{vp}}}{\partial y} = \frac{\partial\Delta\lambda_a}{\partial y} -
\frac{\Delta t\,\dot\lambda_{0a}}{m_a \eta_a} \left(\frac{F_{a,n+1}}{\eta_a}\right)^{1/m_a - 1}
\frac{\partial F_{a,n+1}}{\partial y}$. -/
theorem hasDerivAt_perzynaDiscreteResidual_pos {Δt dlam₀ η m y Δlam' F' : ℝ}
    {Δlam F : ℝ → ℝ} (hη : 0 < η) (hm : m ≠ 0) (hFy : 0 < F y)
    (hΔlam : HasDerivAt Δlam Δlam' y) (hF : HasDerivAt F F' y) :
    HasDerivAt (fun t ↦ perzynaDiscreteResidual Δt dlam₀ η m (F t) (Δlam t))
      (Δlam' - (Δt * dlam₀ / (m * η)) * (F y / η) ^ (1 / m - 1) * F') y := by
  have hev : (fun t ↦ perzynaDiscreteResidual Δt dlam₀ η m (F t) (Δlam t)) =ᶠ[nhds y]
      fun t ↦ Δlam t - Δt * dlam₀ * (F t / η) ^ (1 / m) := by
    filter_upwards [hF.continuousAt.eventually (lt_mem_nhds hFy)] with t ht
    rw [perzynaDiscreteResidual_eq, max_eq_left (div_pos ht hη).le]
  have hrpow : HasDerivAt (fun t ↦ (F t / η) ^ (1 / m))
      ((1 / m) * (F y / η) ^ (1 / m - 1) * (F' / η)) y :=
    ((hF.div_const η).rpow_const (Or.inl (div_pos hFy hη).ne')).congr_deriv (by ring)
  have hsub := hΔlam.sub (hrpow.const_mul (Δt * dlam₀))
  refine (hsub.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hm, hη.ne']

/-- Mixed-hardening $J_2$ Perzyna backward-Euler scalar residual
(`eq:ss_vp_j2_residual`). -/
noncomputable def j2PerzynaDiscreteResidual (Δt pDot₀ η m Gs Ck σy Hi qTr pN Δp : ℝ) : ℝ :=
  perzynaDiscreteResidual Δt pDot₀ η m (j2RadialBranchYield Gs Ck σy Hi qTr pN Δp) Δp

theorem j2PerzynaDiscreteResidual_def :
    j2PerzynaDiscreteResidual = fun Δt pDot₀ η m Gs Ck σy Hi qTr pN Δp ↦
      perzynaDiscreteResidual Δt pDot₀ η m (j2RadialBranchYield Gs Ck σy Hi qTr pN Δp) Δp := by
  rfl

@[simp, grind =]
theorem j2PerzynaDiscreteResidual_apply (Δt pDot₀ η m Gs Ck σy Hi qTr pN Δp : ℝ) :
    j2PerzynaDiscreteResidual Δt pDot₀ η m Gs Ck σy Hi qTr pN Δp =
      perzynaDiscreteResidual Δt pDot₀ η m (j2RadialBranchYield Gs Ck σy Hi qTr pN Δp) Δp := by
  rfl

/-- Closed-form backward-Euler $J_2$ Perzyna increment for $m = 1$
(`eq:ss_vp_j2_closed`). -/
noncomputable def j2PerzynaClosedDeltaP (Δt pDot₀ η Gs Ck σy Hi qTr pN : ℝ) : ℝ :=
  ((Δt * pDot₀ / η) * max (qTr - σy - Hi * pN) 0) /
    (1 + (Δt * pDot₀ / η) * (3 * Gs + Ck + Hi))

theorem j2PerzynaClosedDeltaP_def :
    j2PerzynaClosedDeltaP = fun Δt pDot₀ η Gs Ck σy Hi qTr pN ↦
      ((Δt * pDot₀ / η) * max (qTr - σy - Hi * pN) 0) /
        (1 + (Δt * pDot₀ / η) * (3 * Gs + Ck + Hi)) := by rfl

@[simp, grind =]
theorem j2PerzynaClosedDeltaP_apply (Δt pDot₀ η Gs Ck σy Hi qTr pN : ℝ) :
    j2PerzynaClosedDeltaP Δt pDot₀ η Gs Ck σy Hi qTr pN =
      ((Δt * pDot₀ / η) * max (qTr - σy - Hi * pN) 0) /
        (1 + (Δt * pDot₀ / η) * (3 * Gs + Ck + Hi)) := by rfl

/-- Exact closed-form $m = 1$ Perzyna solution equivalence (`eq:ss_vp_j2_closed`). -/
theorem j2PerzynaDiscreteResidual_m_one_eq_zero_iff
    {Δt pDot₀ η Gs Ck σy Hi qTr pN Δp : ℝ}
    (hα : 0 ≤ Δt * pDot₀) (hη : 0 < η) (hk : 0 ≤ 3 * Gs + Ck + Hi) :
    j2PerzynaDiscreteResidual Δt pDot₀ η 1 Gs Ck σy Hi qTr pN Δp = 0 ↔
      Δp = j2PerzynaClosedDeltaP Δt pDot₀ η Gs Ck σy Hi qTr pN := by
  rw [j2PerzynaDiscreteResidual_apply, perzynaDiscreteResidual_eq, j2RadialBranchYield_apply,
    j2PerzynaClosedDeltaP_apply, div_one, Real.rpow_one, sub_eq_zero]
  set c : ℝ := Δt * pDot₀ / η
  set a : ℝ := qTr - σy - Hi * pN
  set k : ℝ := 3 * Gs + Ck + Hi
  have hc : 0 ≤ c := div_nonneg hα hη.le
  have hden : 0 < 1 + c * k := by positivity
  have hrew : (qTr - (3 * Gs + Ck) * Δp - σy - Hi * (pN + Δp)) / η = (a - k * Δp) / η := by
    simp only [a, k]; ring
  have hmax : Δt * pDot₀ * max ((a - k * Δp) / η) 0 = c * max (a - k * Δp) 0 := by
    rcases le_or_gt (a - k * Δp) 0 with h | h
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h hη.le), max_eq_right h, mul_zero,
        mul_zero]
    · rw [max_eq_left (div_pos h hη).le, max_eq_left h.le]
      simp only [c]; ring
  rw [hrew, hmax]
  rcases le_or_gt a 0 with ha | ha
  · rw [max_eq_right ha, mul_zero, zero_div]
    constructor
    · intro hΔ
      have hΔnn : 0 ≤ Δp := hΔ ▸ mul_nonneg hc (le_max_right _ _)
      have hle0 : a - k * Δp ≤ 0 := by nlinarith [mul_nonneg hk hΔnn]
      rw [max_eq_right hle0, mul_zero] at hΔ
      exact hΔ
    · rintro rfl
      rw [mul_zero, sub_zero, max_eq_right ha, mul_zero]
  · rw [max_eq_left ha.le]
    constructor
    · intro hΔ
      have hΔnn : 0 ≤ Δp := hΔ ▸ mul_nonneg hc (le_max_right _ _)
      have hpos : 0 < a - k * Δp := by
        by_contra hle
        have hm0 : max (a - k * Δp) 0 = 0 := max_eq_right (not_lt.mp hle)
        rw [hm0, mul_zero] at hΔ
        subst hΔ
        linarith [mul_zero k]
      rw [max_eq_left hpos.le] at hΔ
      have h1 : (1 + c * k) * Δp = c * a := by linarith
      exact (eq_div_iff hden.ne').mpr (by linarith)
    · rintro rfl
      have hpos : 0 ≤ a - k * (c * a / (1 + c * k)) := by
        have heq : a - k * (c * a / (1 + c * k)) = a / (1 + c * k) := by
          field_simp [hden.ne']; ring
        rw [heq]
        exact div_nonneg ha.le hden.le
      rw [max_eq_left hpos]
      field_simp [hden.ne']
      ring

/-- Strict monotonicity of the $J_2$ Perzyna backward-Euler residual $\Delta p \mapsto
r^{\mathrm{vp}}(\Delta p)$ for all $m > 0$, $\eta > 0$, $\Delta t\,\dot p_0 \ge 0$, and
$3 G_s + C_k + H_i \ge 0$. -/
theorem strictMono_j2PerzynaDiscreteResidual {Δt pDot₀ η m Gs Ck σy Hi qTr pN : ℝ}
    (hα : 0 ≤ Δt * pDot₀) (hη : 0 < η) (hm : 0 < m) (hk : 0 ≤ 3 * Gs + Ck + Hi) :
    StrictMono (j2PerzynaDiscreteResidual Δt pDot₀ η m Gs Ck σy Hi qTr pN) := by
  intro x y hxy
  simp only [j2PerzynaDiscreteResidual_apply, perzynaDiscreteResidual_eq, j2RadialBranchYield_apply]
  have hFy : (qTr - (3 * Gs + Ck) * y - σy - Hi * (pN + y)) / η ≤
      (qTr - (3 * Gs + Ck) * x - σy - Hi * (pN + x)) / η := by
    refine div_le_div_of_nonneg_right ?_ hη.le
    nlinarith [mul_le_mul_of_nonneg_left hxy.le hk]
  have hmax : max ((qTr - (3 * Gs + Ck) * y - σy - Hi * (pN + y)) / η) 0 ≤
      max ((qTr - (3 * Gs + Ck) * x - σy - Hi * (pN + x)) / η) 0 :=
    max_le_max_right 0 hFy
  have hrpow :
      (max ((qTr - (3 * Gs + Ck) * y - σy - Hi * (pN + y)) / η) 0) ^ (1 / m) ≤
        (max ((qTr - (3 * Gs + Ck) * x - σy - Hi * (pN + x)) / η) 0) ^ (1 / m) :=
    Real.rpow_le_rpow (le_max_right _ _) hmax (by positivity)
  have hterm :
      Δt * pDot₀ * (max ((qTr - (3 * Gs + Ck) * y - σy - Hi * (pN + y)) / η) 0) ^ (1 / m) ≤
        Δt * pDot₀ * (max ((qTr - (3 * Gs + Ck) * x - σy - Hi * (pN + x)) / η) 0) ^ (1 / m) :=
    mul_le_mul_of_nonneg_left hrpow hα
  linarith

/-- Unique solvability of the general-$m > 0$ $J_2$ Perzyna backward-Euler residual equation
(`eq:ss_vp_j2_residual`). -/
theorem existsUnique_j2PerzynaDiscreteResidual {Δt pDot₀ η m Gs Ck σy Hi qTr pN : ℝ}
    (hα : 0 ≤ Δt * pDot₀) (hη : 0 < η) (hm : 0 < m) (hk : 0 ≤ 3 * Gs + Ck + Hi) :
    ∃! Δp : ℝ, 0 ≤ Δp ∧ j2PerzynaDiscreteResidual Δt pDot₀ η m Gs Ck σy Hi qTr pN Δp = 0 := by
  have hmono := strictMono_j2PerzynaDiscreteResidual (σy := σy) (qTr := qTr) (pN := pN) hα hη hm hk
  set r := j2PerzynaDiscreteResidual Δt pDot₀ η m Gs Ck σy Hi qTr pN
  set a : ℝ := qTr - σy - Hi * pN
  set k : ℝ := 3 * Gs + Ck + Hi
  have hex_uniq : ∀ x y, (0 ≤ x ∧ r x = 0) → (0 ≤ y ∧ r y = 0) → x = y := fun x y hx hy ↦
    hmono.injective (hx.2.trans hy.2.symm)
  rcases le_or_gt a 0 with ha | ha
  · refine ⟨0, ⟨le_rfl, ?_⟩, fun y hy ↦ hex_uniq y 0 hy ⟨le_rfl, ?_⟩⟩
    · simp only [r, j2PerzynaDiscreteResidual_apply, perzynaDiscreteResidual_eq,
        j2RadialBranchYield_apply, mul_zero, sub_zero, add_zero]
      have hdiv : (qTr - σy - Hi * pN) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha hη.le
      rw [max_eq_right hdiv, Real.zero_rpow (one_div_ne_zero hm.ne'), mul_zero, sub_zero]
    · simp only [r, j2PerzynaDiscreteResidual_apply, perzynaDiscreteResidual_eq,
        j2RadialBranchYield_apply, mul_zero, sub_zero, add_zero]
      have hdiv : (qTr - σy - Hi * pN) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha hη.le
      rw [max_eq_right hdiv, Real.zero_rpow (one_div_ne_zero hm.ne'), mul_zero, sub_zero]
  · rcases eq_or_lt_of_le hk with hk0 | hkpos
    · set Δp₀ : ℝ := Δt * pDot₀ * (a / η) ^ (1 / m)
      have hΔp₀_nn : 0 ≤ Δp₀ := mul_nonneg hα (Real.rpow_nonneg (div_pos ha hη).le _)
      have hr0 : r Δp₀ = 0 := by
        simp only [r, j2PerzynaDiscreteResidual_apply, perzynaDiscreteResidual_eq,
          j2RadialBranchYield_apply]
        have hlin : qTr - (3 * Gs + Ck) * Δp₀ - σy - Hi * (pN + Δp₀) = a - k * Δp₀ := by
          simp only [a, k]; ring
        rw [hlin, ← hk0, zero_mul, sub_zero, max_eq_left (div_pos ha hη).le]
        simp [Δp₀]
      exact ⟨Δp₀, ⟨hΔp₀_nn, hr0⟩, fun y hy ↦ hex_uniq y Δp₀ hy ⟨hΔp₀_nn, hr0⟩⟩
    · have hr_eq : r = fun Δp ↦ Δp - Δt * pDot₀ *
          (max ((qTr - (3 * Gs + Ck) * Δp - σy - Hi * (pN + Δp)) / η) 0) ^ (1 / m) :=
        funext fun Δp ↦ by
          simp only [r, j2PerzynaDiscreteResidual_apply, perzynaDiscreteResidual_eq,
            j2RadialBranchYield_apply]
      have hcont : Continuous r := by
        rw [hr_eq]
        have hlin : Continuous fun Δp : ℝ ↦
            (qTr - (3 * Gs + Ck) * Δp - σy - Hi * (pN + Δp)) / η := by
          refine Continuous.div_const ?_ η
          exact (((continuous_const.sub (continuous_const.mul continuous_id)).sub
            continuous_const).sub (continuous_const.mul (continuous_const.add continuous_id)))
        have hmax : Continuous fun Δp : ℝ ↦
            max ((qTr - (3 * Gs + Ck) * Δp - σy - Hi * (pN + Δp)) / η) 0 :=
          hlin.max continuous_const
        have hrpow : Continuous fun Δp : ℝ ↦
            (max ((qTr - (3 * Gs + Ck) * Δp - σy - Hi * (pN + Δp)) / η) 0) ^ (1 / m) :=
          hmax.rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hm).le
        exact continuous_id.sub (continuous_const.mul hrpow)
      have hr0_le : r 0 ≤ 0 := by
        simp only [r, j2PerzynaDiscreteResidual_apply, perzynaDiscreteResidual_eq,
          j2RadialBranchYield_apply, mul_zero, sub_zero, add_zero]
        have hpow_nn : 0 ≤ (max ((qTr - σy - Hi * pN) / η) 0) ^ (1 / m) :=
          Real.rpow_nonneg (le_max_right _ _) _
        nlinarith [mul_nonneg hα hpow_nn]
      have htop_nn : 0 ≤ r (a / k) := by
        simp only [r, j2PerzynaDiscreteResidual_apply, perzynaDiscreteResidual_eq,
          j2RadialBranchYield_apply]
        have hlin : qTr - (3 * Gs + Ck) * (a / k) - σy - Hi * (pN + a / k) = 0 := by
          have hk' : 3 * Gs + Ck + Hi ≠ 0 := hkpos.ne'
          simp only [a, k]
          field_simp [hk']
          ring
        rw [hlin, zero_div, max_self, Real.zero_rpow (one_div_ne_zero hm.ne'), mul_zero, sub_zero]
        exact div_nonneg ha.le hkpos.le
      obtain ⟨Δp₀, hmem, hrΔp₀⟩ := intermediate_value_Icc (div_nonneg ha.le hkpos.le)
        hcont.continuousOn ⟨hr0_le, htop_nn⟩
      exact ⟨Δp₀, ⟨hmem.1, hrΔp₀⟩, fun y hy ↦ hex_uniq y Δp₀ hy ⟨hmem.1, hrΔp₀⟩⟩

/-- Rate-independent limit of the $m = 1$ Perzyna update as viscosity $\eta \to 0^+$:
$\Delta p(\eta) \to \Delta p_{\mathrm{RI}} =
\langle q^{\mathrm{tr}} - \sigma_y - H_i p_n \rangle_+ / (3 G_s + C_k + H_i)$
(`eq:ss_vp_j2_closed` → `eq:ss_example_closed_return`). -/
theorem tendsto_j2PerzynaClosedDeltaP_eta_zero {Δt pDot₀ Gs Ck σy Hi qTr pN : ℝ}
    (hα : 0 < Δt * pDot₀) (hden : 0 < 3 * Gs + Ck + Hi) :
    Tendsto (fun η ↦ j2PerzynaClosedDeltaP Δt pDot₀ η Gs Ck σy Hi qTr pN)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (j2ClosedReturnDeltaP Gs Ck σy Hi qTr pN)) := by
  let g : ℝ → ℝ := fun η ↦
    ((Δt * pDot₀) * max (qTr - σy - Hi * pN) 0) / (η + (Δt * pDot₀) * (3 * Gs + Ck + Hi))
  have hev : (fun η ↦ j2PerzynaClosedDeltaP Δt pDot₀ η Gs Ck σy Hi qTr pN) =ᶠ[nhdsWithin 0
      (Set.Ioi 0)] g := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    simp only [g, j2PerzynaClosedDeltaP_apply]
    field_simp [hη.ne']
  have hden0 : (0 : ℝ) + (Δt * pDot₀) * (3 * Gs + Ck + Hi) ≠ 0 := by positivity
  have hg : ContinuousAt g 0 :=
    continuousAt_const.div (continuousAt_id.add continuousAt_const) hden0
  have hval : g 0 = j2ClosedReturnDeltaP Gs Ck σy Hi qTr pN := by
    simp only [g, zero_add]
    rw [j2ClosedReturnDeltaP_apply, mul_div_mul_left _ _ hα.ne']
  have ht : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
    (hg.continuousWithinAt (s := Set.Ioi 0)).tendsto
  rw [hval] at ht
  exact (Filter.tendsto_congr' hev).mpr ht

end ViscousDiscreteResidual

/-! ### 3. Backward-Euler Dynamic Recovery and Appendix A Witness (Appendix A.6) -/

section ChabocheUpdate

/-- Backward-Euler dynamic recovery residual:
$\alpha_{i,n+1} - \alpha_{i,n} - \Delta\lambda\,(\frac{2}{3} C_i N_{n+1} - \gamma_i
\alpha_{i,n+1})$. -/
noncomputable def chabocheBackwardEulerResidual {ιB ι : Type*}
    (C γ : ιB → ℝ) (αN αNext : ιB → Matrix ι ι ℝ) (NNext : Matrix ι ι ℝ) (Δlam : ℝ)
    (i : ιB) : Matrix ι ι ℝ :=
  αNext i - αN i - Δlam • armstrongFrederickTangent (C i) (γ i) NNext (αNext i)

theorem chabocheBackwardEulerResidual_def {ιB ι : Type*}
    (C γ : ιB → ℝ) (αN αNext : ιB → Matrix ι ι ℝ) (NNext : Matrix ι ι ℝ) (Δlam : ℝ) :
    chabocheBackwardEulerResidual C γ αN αNext NNext Δlam = fun i ↦
      αNext i - αN i - Δlam • armstrongFrederickTangent (C i) (γ i) NNext (αNext i) := by rfl

@[simp, grind =]
theorem chabocheBackwardEulerResidual_apply {ιB ι : Type*}
    (C γ : ιB → ℝ) (αN αNext : ιB → Matrix ι ι ℝ) (NNext : Matrix ι ι ℝ) (Δlam : ℝ) (i : ιB) :
    chabocheBackwardEulerResidual C γ αN αNext NNext Δlam i =
      αNext i - αN i - Δlam • armstrongFrederickTangent (C i) (γ i) NNext (αNext i) := by rfl

/-- Closed-form backward-Euler Chaboche dynamic-recovery backstress update (`eq:chaboche_update`):
$\alpha_{i,n+1} = \frac{\alpha_{i,n} + \frac{2}{3} C_i \Delta\lambda N_{n+1}}
{1 + \gamma_i \Delta\lambda}$. -/
noncomputable def chabocheBackwardEulerUpdate {ιB ι : Type*}
    (C γ : ιB → ℝ) (αN : ιB → Matrix ι ι ℝ) (NNext : Matrix ι ι ℝ) (Δlam : ℝ)
    (i : ιB) : Matrix ι ι ℝ :=
  (1 + γ i * Δlam)⁻¹ • (αN i + ((2 / 3 : ℝ) * C i * Δlam) • NNext)

theorem chabocheBackwardEulerUpdate_def {ιB ι : Type*}
    (C γ : ιB → ℝ) (αN : ιB → Matrix ι ι ℝ) (NNext : Matrix ι ι ℝ) (Δlam : ℝ) :
    chabocheBackwardEulerUpdate C γ αN NNext Δlam = fun i ↦
      (1 + γ i * Δlam)⁻¹ • (αN i + ((2 / 3 : ℝ) * C i * Δlam) • NNext) := by rfl

@[simp, grind =]
theorem chabocheBackwardEulerUpdate_apply {ιB ι : Type*}
    (C γ : ιB → ℝ) (αN : ιB → Matrix ι ι ℝ) (NNext : Matrix ι ι ℝ) (Δlam : ℝ) (i : ιB) :
    chabocheBackwardEulerUpdate C γ αN NNext Δlam i =
      (1 + γ i * Δlam)⁻¹ • (αN i + ((2 / 3 : ℝ) * C i * Δlam) • NNext) := by rfl

/-- Exact equivalence between vanishing of the backward-Euler Armstrong--Frederick residual and the
closed-form Chaboche backstress update (`eq:chaboche_update`) whenever $1 + \gamma_i \Delta\lambda
\ne 0$. -/
theorem chabocheBackwardEulerResidual_eq_zero_iff {ιB ι : Type*}
    (C γ : ιB → ℝ) (αN αNext : ιB → Matrix ι ι ℝ) (NNext : Matrix ι ι ℝ) (Δlam : ℝ) (i : ιB)
    (hden : 1 + γ i * Δlam ≠ 0) :
    chabocheBackwardEulerResidual C γ αN αNext NNext Δlam i = 0 ↔
      αNext i = chabocheBackwardEulerUpdate C γ αN NNext Δlam i := by
  rw [chabocheBackwardEulerResidual_apply, chabocheBackwardEulerUpdate_apply,
    armstrongFrederickTangent_apply]
  constructor
  · intro h0
    ext p q
    have hpq := congrFun (congrFun h0 p) q
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hpq
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    field_simp [hden]
    linarith
  · intro heq
    rw [heq]
    ext p q
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Matrix.zero_apply]
    field_simp [hden]
    ring

/-- The backward-Euler Chaboche update preserves tracelessness when $\mathrm{tr}\,\alpha_{i,n} = 0$
and $\mathrm{tr}\,N_{n+1} = 0$. -/
theorem trace_chabocheBackwardEulerUpdate {ιB ι : Type*} [Fintype ι]
    (C γ : ιB → ℝ) (αN : ιB → Matrix ι ι ℝ) (NNext : Matrix ι ι ℝ) (Δlam : ℝ) (i : ιB)
    (hα : (αN i).trace = 0) (hN : NNext.trace = 0) :
    (chabocheBackwardEulerUpdate C γ αN NNext Δlam i).trace = 0 := by
  rw [chabocheBackwardEulerUpdate_apply, trace_smul, trace_add, trace_smul, smul_eq_mul,
    smul_eq_mul, hα, hN, mul_zero, add_zero, mul_zero]

/-- Non-vacuous `Fin 3` discrete integration witness exhibiting: (1) active $J_2$ radial return
with $\Delta p > 0$, exact KKT verification, and traceless updated plastic strain, (2) closed-form
$m = 1$ Perzyna viscous increment solving `j2PerzynaDiscreteResidual`, (3) vanishing
Fischer--Burmeister and min complementarity residuals, and (4) traceless backward-Euler Chaboche
backstress update solving `chabocheBackwardEulerResidual`. -/
theorem appendixA_discrete_witness_fin_three :
    ∃ (εNext : Matrix (Fin 3) (Fin 3) ℝ) (C γ : Fin 1 → ℝ) (αN : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ),
      let σTr := j2TrialStress (isotropicElasticity 2 1) εNext 0
      let ξTr := j2TrialRelativeStress (isotropicElasticity 2 1) 1 εNext 0
      let qTr := vonMisesStress ξTr
      let Δp := j2ClosedReturnDeltaP 1 1 1 1 qTr 0
      let N := vonMisesNormal ξTr
      let devσNext := j2ReturnDevStress (deviatoric σTr) 1 Δp N
      let βNext := j2ReturnBackstress (j2Backstress 1 0) 1 Δp N
      0 < Δp ∧
      (j2YieldForce (devσNext - βNext) 1 1 Δp ≤ 0 ∧
        j2YieldForce (devσNext - βNext) 1 1 Δp * Δp = 0) ∧
      (Δp • N).trace = 0 ∧
      (∃ Δp_vp : ℝ, 0 < Δp_vp ∧
        j2PerzynaDiscreteResidual 1 1 1 1 1 1 1 1 qTr 0 Δp_vp = 0) ∧
      Complementarity.fischerBurmeisterVec (fun _ : Unit ↦ Δp)
        (fun _ ↦ -j2YieldForce (devσNext - βNext) 1 1 Δp) = 0 ∧
      Complementarity.natResidualVec (fun (_ : Unit → ℝ) (_ : Unit) ↦
        -j2YieldForce (devσNext - βNext) 1 1 Δp) (fun _ ↦ Δp) = 0 ∧
      chabocheBackwardEulerResidual C γ αN (chabocheBackwardEulerUpdate C γ αN N Δp) N Δp 0 = 0 ∧
      (chabocheBackwardEulerUpdate C γ αN N Δp 0).trace = 0 := by
  let εNext : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, 0]
  let C : Fin 1 → ℝ := ![3]
  let γ : Fin 1 → ℝ := ![1]
  let αN : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 0
  have hε_symm : (εNext - 0).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [εNext]
  have hrad := j2RadialReturn_state_update_kkt 2 1 1 1 1 0 hε_symm isSymm_zero
    (Matrix.trace_zero (Fin 3) ℝ) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hrad
  rcases hrad with ⟨_, ⟨hF_le, hΔ_nn, hF_comp⟩, _, _, htr_next⟩
  rw [zero_add] at hF_le hF_comp htr_next
  have hdev_ε : deviatoric εNext = Matrix.diagonal ![(2 / 3 : ℝ), -(1 / 3), -(1 / 3)] := by
    ext i j; rw [deviatoric_apply]
    have htr : εNext.trace = 1 := by simp [εNext, Matrix.trace, Matrix.diagonal, Fin.sum_univ_three]
    rw [htr]; fin_cases i <;> fin_cases j <;> simp [εNext, Matrix.diagonal]; norm_num
  have hξ_eq : j2TrialRelativeStress (isotropicElasticity 2 1) 1 εNext 0 =
      (2 : ℝ) • deviatoric εNext := by
    rw [j2TrialRelativeStress_apply, j2RelativeForce_apply, j2Backstress_apply, smul_zero, sub_zero,
      j2TrialStress_apply, sub_zero, deviatoric_applyMatrix_isotropicElasticity 2 1]
    · norm_num
    · simpa using hε_symm
  have hq_eq : vonMisesStress (j2TrialRelativeStress (isotropicElasticity 2 1) 1 εNext 0) = 2 := by
    rw [hξ_eq, vonMisesStress_apply, hdev_ε, frobenius_real_inner_eq_sum_mul]
    have hsum : ∑ i : Fin 3, ∑ j : Fin 3,
        (((2 : ℝ) • Matrix.diagonal ![(2 / 3 : ℝ), -(1 / 3), -(1 / 3)]) i j) *
          (((2 : ℝ) • Matrix.diagonal ![(2 / 3 : ℝ), -(1 / 3), -(1 / 3)]) i j) = 8 / 3 := by
      simp [Fin.sum_univ_three, Matrix.diagonal]; norm_num
    rw [hsum, show (3 / 2 : ℝ) * (8 / 3) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hΔ_pos : 0 < j2ClosedReturnDeltaP 1 1 1 1
      (vonMisesStress (j2TrialRelativeStress (isotropicElasticity 2 1) 1 εNext 0)) 0 := by
    rw [j2ClosedReturnDeltaP_apply, hq_eq]
    norm_num
  have hkkt : IsDirectionalKKT
      (fun _ : Unit ↦ j2YieldForce
        (j2ReturnDevStress (deviatoric (j2TrialStress (isotropicElasticity 2 1) εNext 0)) 1
          (j2ClosedReturnDeltaP 1 1 1 1
            (vonMisesStress (j2TrialRelativeStress (isotropicElasticity 2 1) 1 εNext 0)) 0)
          (vonMisesNormal (j2TrialRelativeStress (isotropicElasticity 2 1) 1 εNext 0)) -
        j2ReturnBackstress (j2Backstress 1 0) 1
          (j2ClosedReturnDeltaP 1 1 1 1
            (vonMisesStress (j2TrialRelativeStress (isotropicElasticity 2 1) 1 εNext 0)) 0)
          (vonMisesNormal (j2TrialRelativeStress (isotropicElasticity 2 1) 1 εNext 0))) 1 1
        (j2ClosedReturnDeltaP 1 1 1 1
          (vonMisesStress (j2TrialRelativeStress (isotropicElasticity 2 1) 1 εNext 0)) 0))
      (fun _ ↦ j2ClosedReturnDeltaP 1 1 1 1
        (vonMisesStress (j2TrialRelativeStress (isotropicElasticity 2 1) 1 εNext 0)) 0) := by
    rw [isDirectionalKKT_iff]
    exact ⟨fun _ ↦ hF_le, fun _ ↦ hΔ_nn, fun _ ↦ hF_comp⟩
  have hvp_pos : 0 < j2PerzynaClosedDeltaP 1 1 1 1 1 1 1
      (vonMisesStress (j2TrialRelativeStress (isotropicElasticity 2 1) 1 εNext 0)) 0 := by
    rw [j2PerzynaClosedDeltaP_apply, hq_eq]
    norm_num
  have hvp_res := (j2PerzynaDiscreteResidual_m_one_eq_zero_iff
    (Δt := 1) (pDot₀ := 1) (η := 1) (Gs := 1) (Ck := 1) (σy := 1) (Hi := 1)
    (qTr := vonMisesStress (j2TrialRelativeStress (isotropicElasticity 2 1) 1 εNext 0))
    (pN := 0)
    (Δp := j2PerzynaClosedDeltaP 1 1 1 1 1 1 1
      (vonMisesStress (j2TrialRelativeStress (isotropicElasticity 2 1) 1 εNext 0)) 0)
    (by norm_num) one_pos (by norm_num)).mpr rfl
  have hden_ch : 1 + γ 0 * j2ClosedReturnDeltaP 1 1 1 1
      (vonMisesStress (j2TrialRelativeStress (isotropicElasticity 2 1) 1 εNext 0)) 0 ≠ 0 := by
    have hγ0 : γ 0 = 1 := rfl
    rw [hγ0, one_mul]
    linarith
  have hNtr : (vonMisesNormal (j2TrialRelativeStress (isotropicElasticity 2 1) 1 εNext 0)).trace =
      0 := by
    rw [trace_vonMisesNormal, j2TrialRelativeStress_apply,
      trace_j2RelativeForce _ 1 (Matrix.trace_zero (Fin 3) ℝ), mul_zero]
  refine ⟨εNext, C, γ, αN, hΔ_pos, ⟨hF_le, hF_comp⟩, htr_next,
    ⟨_, hvp_pos, hvp_res⟩,
    Complementarity.isNCPSolution_iff_fischerBurmeisterVec_eq_zero.mp
      ((isDirectionalKKT_iff_isNCPSolution _ _).mp hkkt),
    Complementarity.natResidualVec_eq_zero_iff_isNCPSolution.mpr
      ((isDirectionalKKT_iff_isNCPSolution _ _).mp hkkt),
    (chabocheBackwardEulerResidual_eq_zero_iff C γ αN _ _ _ 0 hden_ch).mpr rfl,
    trace_chabocheBackwardEulerUpdate C γ αN _ _ 0 (Matrix.trace_zero (Fin 3) ℝ) hNtr⟩

end ChabocheUpdate

end Papers.arxiv_2608_25991
