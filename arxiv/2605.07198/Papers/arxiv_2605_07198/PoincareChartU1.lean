module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Ichida, "Minimal speed of unbounded
   traveling wave solutions for a 1D reaction-diffusion equation and their relationship with the
   dynamics at infinity", arXiv:2605.07198v1, https://arxiv.org/abs/2605.07198v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_07198/README.md.
-/

public import PaperLib.Analysis.ODE.Bendixson
public import PaperLib.Analysis.ODE.DampedOscillation
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Papers.arxiv_2605_07198.CompactificationGeometry
public import Papers.arxiv_2605_07198.PlanarODE

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Push

/-!
# Poincaré Chart $\overline{U}_1$ and $\overline{V}_1$ Dynamics (`arXiv:2605.07198v1`)

Formalizes the Poincaré-type compactification dynamics on the local charts $\overline{U}_1$
and $\overline{V}_1$, equilibrium classifications ($E_1, E_2, E_3$) at infinity, linearizations,
local invariant manifolds, center-manifold reduction along $\{\lambda_1 = 0\}$, and bridges to
`ODE.dampedRoot1` and `ODE.dampedRoot2` from Subsection 3.3 of Yu Ichida's preprint
`arXiv:2605.07198v1` under standard Lean axioms.

## Main declarations

* `poincareU1RawField`, `poincareU1Field`, `eval_poincareChartU1_desing`,
  `hasDerivAt_u1ChartRaw_of_desing`, `hasDerivAt_u1Chart_of_desing`,
  `hasDerivAt_u1Chart_of_desing_inverse`, `hasDerivAt_desing_of_u1Chart`,
  `hasDerivAt_v1Chart_of_desing`, `hasDerivAt_desing_of_v1Chart`: chart $\overline{U}_1$ and
  $\overline{V}_1$ vector fields and orbit pullbacks.
* `criticalSpeed`, `asympSlopePlus`, `asympSlopeMinus`, `criticalSpeed_eq`,
  `asympSlopePlus_eq_dampedRoot1`, `asympSlopeMinus_eq_dampedRoot2`: critical wave speed
  $c_* = 2/\sqrt{s}$, asymptotic slopes $M_\pm$, and canonical bridges to `ODE.dampedRoot1` /
  `ODE.dampedRoot2`.
* `u1Equilibrium1`, `u1Equilibrium2`, `u1Equilibrium3`, `poincareU1Field_eq_zero_at_inf_iff`,
  `poincareU1Field_inf_equilibria_cases`, `u1InfJacobian`, `hasFDerivAt_poincareU1Field_inf`,
  `u1Equilibrium1_isSource`, `u1Equilibrium2_localManifolds`, `u1Equilibrium3_charRoots`,
  `u1CenterReducedField`: equilibria at infinity, hyperbolicity, and center reduction.
* `sourceU1JacobianErratum_witness`, `sourceV1SignDiscrepancy_witness`: witnesses for the
  compiled Jacobian and sign discrepancies in Subsections 3.2–3.3.

## Source correspondence

Corresponds to `arXiv-ichidayu.tex`, Subsection 3.3
(`\label{sub:UBTW-dyn3}`, `\label{eq:UBTW-dyn9}`–`\label{eq:UBTW-dyn14}`).

## Formalization Notes

1. In Subsection 3.3, the $(1, 1)$-entries of $J_1, J_2$ at $E_1, E_2$ are written as $-M_\mp$
   omitting $s$; the true entries are $-s M_\mp$ (`sourceU1JacobianErratum_witness`).
2. In Subsection 3.2, $g_k^-(y_1, y_2, y_3) = -(y_m/y_k, y_n/y_k)$ gives
   $(g_1^- \circ f^+)(\phi, \psi) = (-\psi/\phi, -1/\phi)$ with inverse
   $(\phi, \psi) = (-1/\lambda_1, +\lambda_2/\lambda_1)$, whereas Subsection 3.3 uses
   $(\phi, \psi) = (-1/\lambda_1, -\lambda_2/\lambda_1)$ (`sourceV1SignDiscrepancy_witness`).
-/

public section

open Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2605_07198

private lemma fderiv_fst_at (p : ℝ × ℝ) :
    HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst

private lemma fderiv_snd_at (p : ℝ × ℝ) :
    HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd

/-! ### 1. Vector Fields and Orbit Pullbacks on Charts $\overline{U}_1$ and $\overline{V}_1$ -/

section ChartU1AndV1Fields

/-- Unrescaled `U_1` vector field in `(λ₁, λ₂)` coordinates under parameter `s̃`. -/
noncomputable def poincareU1RawField (c s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.1 * p.2 - s * p.1⁻¹ * p.2,
    -c * p.2 - c * s * p.1 ^ (-2 : ℤ) * p.2 - p.1 ^ (-2 : ℤ) - p.2 ^ 2 -
      s * p.1 ^ (-2 : ℤ) * p.2 ^ 2)

theorem poincareU1RawField_def (c s : ℝ) (p : ℝ × ℝ) : poincareU1RawField c s p =
    (-p.1 * p.2 - s * p.1⁻¹ * p.2, -c * p.2 - c * s * p.1 ^ (-2 : ℤ) * p.2 - p.1 ^ (-2 : ℤ) -
      p.2 ^ 2 - s * p.1 ^ (-2 : ℤ) * p.2 ^ 2) := (rfl)

@[simp, grind =] theorem poincareU1RawField_fst (c s : ℝ) (p : ℝ × ℝ) :
    (poincareU1RawField c s p).1 = -p.1 * p.2 - s * p.1⁻¹ * p.2 := (rfl)

@[simp, grind =] theorem poincareU1RawField_snd (c s : ℝ) (p : ℝ × ℝ) :
    (poincareU1RawField c s p).2 = -c * p.2 - c * s * p.1 ^ (-2 : ℤ) * p.2 -
      p.1 ^ (-2 : ℤ) - p.2 ^ 2 - s * p.1 ^ (-2 : ℤ) * p.2 ^ 2 := (rfl)

/-- Desingularized `\overline{U}_1` vector field in `(λ₁, λ₂)` coordinates under
`dτ / ds̃ = λ₁⁻²`. -/
def poincareU1Field (c s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.1 ^ 3 * p.2 - s * p.1 * p.2,
    -c * p.1 ^ 2 * p.2 - c * s * p.2 - 1 - p.1 ^ 2 * p.2 ^ 2 - s * p.2 ^ 2)

theorem poincareU1Field_def (c s : ℝ) (p : ℝ × ℝ) : poincareU1Field c s p =
    (-p.1 ^ 3 * p.2 - s * p.1 * p.2,
      -c * p.1 ^ 2 * p.2 - c * s * p.2 - 1 - p.1 ^ 2 * p.2 ^ 2 - s * p.2 ^ 2) := (rfl)

@[simp, grind =] theorem poincareU1Field_fst (c s : ℝ) (p : ℝ × ℝ) :
    (poincareU1Field c s p).1 = -p.1 ^ 3 * p.2 - s * p.1 * p.2 := (rfl)

@[simp, grind =] theorem poincareU1Field_snd (c s : ℝ) (p : ℝ × ℝ) :
    (poincareU1Field c s p).2 =
      -c * p.1 ^ 2 * p.2 - c * s * p.2 - 1 - p.1 ^ 2 * p.2 ^ 2 - s * p.2 ^ 2 := (rfl)

/-- Time-rescaling relation `poincareU1Field c s p = p.1 ^ 2 • poincareU1RawField c s p` off
`{λ₁ = 0}`. -/
theorem poincareU1Field_eq_sq_smul_raw (c s : ℝ) {p : ℝ × ℝ} (hp : p.1 ≠ 0) :
    poincareU1Field c s p = p.1 ^ 2 • poincareU1RawField c s p := by
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, poincareU1Field_fst,
    poincareU1Field_snd, poincareU1RawField_fst, poincareU1RawField_snd, _root_.zpow_neg] <;>
    field_simp [hp]

/-- Smoothness (`C^∞`) of the desingularized `\overline{U}_1` vector field `poincareU1Field`. -/
theorem poincareU1Field_contDiff (c s : ℝ) : ContDiff ℝ ⊤ (poincareU1Field c s) := by
  refine ContDiff.prodMk ?_ ?_
  · exact (((contDiff_fst.pow 3).neg).mul contDiff_snd).sub
      ((contDiff_const.mul contDiff_fst).mul contDiff_snd)
  · exact (((((contDiff_const.mul (contDiff_fst.pow 2)).mul contDiff_snd).sub
      (contDiff_const.mul contDiff_snd)).sub contDiff_const).sub
      ((contDiff_fst.pow 2).mul (contDiff_snd.pow 2))).sub
      (contDiff_const.mul (contDiff_snd.pow 2))

private lemma continuous_mvEval_fin2 (P : MvPolynomial (Fin 2) ℝ) (w : ℝ) :
    Continuous (fun z : ℝ ↦ MvPolynomial.eval ![w, z] P) := by
  have heq : (fun z : ℝ ↦ MvPolynomial.eval ![w, z] P) =
      fun z ↦ ∑ m ∈ P.support, P.coeff m * (w ^ m 0 * z ^ m 1) := by
    ext z; simp [MvPolynomial.eval_eq', Fin.prod_univ_two]
  rw [heq]; fun_prop

private lemma eq_of_eq_nonzero_real {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z : ℝ, z ≠ 0 → f z = g z) (z : ℝ) : f z = g z := by
  by_cases hz : z = 0
  · subst hz; let u : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
    have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hfu : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f 0)) := hf.continuousAt.tendsto.comp hu
    have hgu : Tendsto (fun n ↦ g (u n)) atTop (𝓝 (g 0)) := hg.continuousAt.tendsto.comp hu
    have heq : (fun n ↦ f (u n)) = (fun n ↦ g (u n)) := funext fun n ↦ h (u n) (by positivity)
    rw [heq] at hfu; exact tendsto_nhds_unique hfu hgu
  · exact h z hz

/-- Evaluation of `(desingPolyP s, desingPolyQ c s)` reproduces `desingField c s`. -/
theorem eval_desingPoly_eq_desingField (c s : ℝ) (p : ℝ × ℝ) :
    (MvPolynomial.eval ![p.1, p.2] (desingPolyP s),
      MvPolynomial.eval ![p.1, p.2] (desingPolyQ c s)) = desingField c s p := by
  ext <;> simp [desingField_fst, desingField_snd]

/-- Polynomial connection to `MvPolynomial.poincareChartU1` (in `(w, z) = (λ₂, λ₁)` order). -/
theorem eval_poincareChartU1_desing (c s : ℝ) (p : ℝ × ℝ) :
    (MvPolynomial.eval ![p.2, p.1]
        (MvPolynomial.poincareChartU1 3 (desingPolyP s) (desingPolyQ c s)).2,
      MvPolynomial.eval ![p.2, p.1]
        (MvPolynomial.poincareChartU1 3 (desingPolyP s) (desingPolyQ c s)).1) =
      poincareU1Field c s p := by
  let w := p.2
  have h1 : ∀ z : ℝ, MvPolynomial.eval ![w, z]
      (MvPolynomial.poincareChartU1 3 (desingPolyP s) (desingPolyQ c s)).2 =
      (poincareU1Field c s (z, w)).1 :=
    eq_of_eq_nonzero_real (continuous_mvEval_fin2 _ w)
      (by simp only [poincareU1Field_fst]; fun_prop) fun z hz ↦ by
        simp only [MvPolynomial.poincareChartU1_snd, map_neg, map_mul, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.eval_homogU1_of_totalDegree_le
            (totalDegree_desingPolyP_le s) w hz, eval_desingPolyP, poincareU1Field_fst]
        field_simp [hz]; ring
  have h2 : ∀ z : ℝ, MvPolynomial.eval ![w, z]
      (MvPolynomial.poincareChartU1 3 (desingPolyP s) (desingPolyQ c s)).1 =
      (poincareU1Field c s (z, w)).2 :=
    eq_of_eq_nonzero_real (continuous_mvEval_fin2 _ w)
      (by simp only [poincareU1Field_snd]; fun_prop) fun z hz ↦ by
        simp only [MvPolynomial.poincareChartU1_fst, map_sub, map_mul, MvPolynomial.eval_X,
          Matrix.cons_val_zero,
          MvPolynomial.eval_homogU1_of_totalDegree_le (totalDegree_desingPolyP_le s) w hz,
          MvPolynomial.eval_homogU1_of_totalDegree_le (totalDegree_desingPolyQ_le c s) w hz,
          eval_desingPolyP, eval_desingPolyQ, poincareU1Field_snd]
        field_simp [hz]; ring
  exact Prod.ext (h1 p.1) (h2 p.1)

/-- Forward `U_1` pullback in parameter `s̃`. -/
theorem hasDerivAt_u1ChartRaw_of_desing {c s : ℝ} {φ ψ : ℝ → ℝ} {t : ℝ}
    (hφ : HasDerivAt φ (desingField c s (φ t, ψ t)).1 t)
    (hψ : HasDerivAt ψ (desingField c s (φ t, ψ t)).2 t) (hφ_ne : φ t ≠ 0) :
    HasDerivAt (fun u ↦ (1 / φ u, ψ u / φ u)) (poincareU1RawField c s (1 / φ t, ψ t / φ t)) t :=
  (((hasDerivAt_const t (1 : ℝ)).div hφ hφ_ne).congr_deriv (by
    simp only [desingField_fst, poincareU1RawField_fst]; field_simp [hφ_ne]; ring)).prodMk
    ((hψ.div hφ hφ_ne).congr_deriv (by
      simp only [desingField_fst, desingField_snd, poincareU1RawField_snd, _root_.zpow_neg]
      field_simp [hφ_ne]; ring))

/-- Forward `U_1` pullback under time reparametrization `ds̃ / dτ = λ₁²`. -/
theorem hasDerivAt_u1Chart_of_desing {c s : ℝ} {φ ψ sMap : ℝ → ℝ} {τ : ℝ}
    (hφ : HasDerivAt φ (desingField c s (φ (sMap τ), ψ (sMap τ))).1 (sMap τ))
    (hψ : HasDerivAt ψ (desingField c s (φ (sMap τ), ψ (sMap τ))).2 (sMap τ))
    (hsMap : HasDerivAt sMap ((1 / φ (sMap τ)) ^ 2) τ) (hφ_ne : φ (sMap τ) ≠ 0) :
    HasDerivAt (fun u ↦ (1 / φ (sMap u), ψ (sMap u) / φ (sMap u)))
      (poincareU1Field c s (1 / φ (sMap τ), ψ (sMap τ) / φ (sMap τ))) τ :=
  (((hasDerivAt_const τ (1 : ℝ)).div (hφ.comp τ hsMap) hφ_ne).congr_deriv (by
    simp only [Function.comp_apply, desingField_fst, poincareU1Field_fst]
    field_simp [hφ_ne]; ring)).prodMk
    (((hψ.comp τ hsMap).div (hφ.comp τ hsMap) hφ_ne).congr_deriv (by
      simp only [Function.comp_apply, desingField_fst, desingField_snd, poincareU1Field_snd]
      field_simp [hφ_ne]; ring))

/-- Local-inverse version of `U_1` time reparametrization from `dτ / ds̃ = λ₁⁻² = φ²`. -/
theorem hasDerivAt_u1Chart_of_desing_inverse {c s : ℝ} {φ ψ τmap : ℝ → ℝ} {t : ℝ}
    (hφ : HasDerivAt φ (desingField c s (φ t, ψ t)).1 t)
    (hψ : HasDerivAt ψ (desingField c s (φ t, ψ t)).2 t)
    (hτ : HasStrictDerivAt τmap (φ t ^ 2) t) (hφ_ne : φ t ≠ 0) :
    let sMap := HasStrictDerivAt.localInverse τmap (φ t ^ 2) t hτ (pow_ne_zero 2 hφ_ne)
    HasDerivAt (fun u ↦ (1 / φ (sMap u), ψ (sMap u) / φ (sMap u)))
      (poincareU1Field c s (1 / φ t, ψ t / φ t)) (τmap t) := by
  intro sMap
  have hs_at : sMap (τmap t) = t :=
    (hτ.hasStrictFDerivAt_equiv (pow_ne_zero 2 hφ_ne)).localInverse_apply_image
  have hs_deriv : HasDerivAt sMap ((1 / φ (sMap (τmap t))) ^ 2) (τmap t) := by
    rw [hs_at]; exact (hτ.to_localInverse (pow_ne_zero 2 hφ_ne)).hasDerivAt.congr_deriv
      (by simp [one_div, inv_pow])
  rw [← hs_at] at hφ hψ hφ_ne
  have hres := hasDerivAt_u1Chart_of_desing hφ hψ hs_deriv hφ_ne; rwa [hs_at] at hres

/-- Backward `U_1` pullback from `poincareU1Field` to `desingField`. -/
theorem hasDerivAt_desing_of_u1Chart {c s : ℝ} {lam1 lam2 : ℝ → ℝ} {τ : ℝ}
    (h1 : HasDerivAt lam1 (poincareU1Field c s (lam1 τ, lam2 τ)).1 τ)
    (h2 : HasDerivAt lam2 (poincareU1Field c s (lam1 τ, lam2 τ)).2 τ) (h1_ne : lam1 τ ≠ 0) :
    HasDerivAt (fun u ↦ (1 / lam1 u, lam2 u / lam1 u))
      (lam1 τ ^ 2 • desingField c s (1 / lam1 τ, lam2 τ / lam1 τ)) τ :=
  (((hasDerivAt_const τ (1 : ℝ)).div h1 h1_ne).congr_deriv (by
    simp only [Prod.smul_fst, smul_eq_mul, poincareU1Field_fst, desingField_fst]
    field_simp [h1_ne]; ring)).prodMk
    ((h2.div h1 h1_ne).congr_deriv (by
      simp only [Prod.smul_snd, smul_eq_mul, poincareU1Field_fst, poincareU1Field_snd,
        desingField_snd]; field_simp [h1_ne]; ring))

/-- Forward `V_1` pullback via central-inversion symmetry (`φ = -1/λ₁, ψ = -λ₂/λ₁`). -/
theorem hasDerivAt_v1Chart_of_desing {c s : ℝ} {φ ψ sMap : ℝ → ℝ} {τ : ℝ}
    (hφ : HasDerivAt φ (desingField c s (φ (sMap τ), ψ (sMap τ))).1 (sMap τ))
    (hψ : HasDerivAt ψ (desingField c s (φ (sMap τ), ψ (sMap τ))).2 (sMap τ))
    (hsMap : HasDerivAt sMap ((-1 / φ (sMap τ)) ^ 2) τ) (hφ_ne : φ (sMap τ) ≠ 0) :
    HasDerivAt (fun u ↦ (-1 / φ (sMap u), ψ (sMap u) / φ (sMap u)))
      (poincareU1Field c s (-1 / φ (sMap τ), ψ (sMap τ) / φ (sMap τ))) τ :=
  (((hasDerivAt_const τ (-1 : ℝ)).div (hφ.comp τ hsMap) hφ_ne).congr_deriv (by
    simp only [Function.comp_apply, desingField_fst, poincareU1Field_fst]
    field_simp [hφ_ne]; ring)).prodMk
    (((hψ.comp τ hsMap).div (hφ.comp τ hsMap) hφ_ne).congr_deriv (by
      simp only [Function.comp_apply, desingField_fst, desingField_snd, poincareU1Field_snd]
      field_simp [hφ_ne]; ring))

/-- Backward `V_1` pullback from `poincareU1Field` to `desingField`. -/
theorem hasDerivAt_desing_of_v1Chart {c s : ℝ} {lam1 lam2 : ℝ → ℝ} {τ : ℝ}
    (h1 : HasDerivAt lam1 (poincareU1Field c s (lam1 τ, lam2 τ)).1 τ)
    (h2 : HasDerivAt lam2 (poincareU1Field c s (lam1 τ, lam2 τ)).2 τ) (h1_ne : lam1 τ ≠ 0) :
    HasDerivAt (fun u ↦ (-1 / lam1 u, -lam2 u / lam1 u))
      (lam1 τ ^ 2 • desingField c s (-1 / lam1 τ, -lam2 τ / lam1 τ)) τ :=
  (((hasDerivAt_const τ (-1 : ℝ)).div h1 h1_ne).congr_deriv (by
    simp only [Prod.smul_fst, smul_eq_mul, poincareU1Field_fst, desingField_fst]
    field_simp [h1_ne]; ring)).prodMk
    ((h2.neg.div h1 h1_ne).congr_deriv (by
      simp only [Pi.neg_apply, Prod.smul_snd, smul_eq_mul, poincareU1Field_fst,
        poincareU1Field_snd, desingField_snd]; field_simp [h1_ne]; ring))

end ChartU1AndV1Fields

/-! ### 2. Critical Speed, Asymptotic Slopes, and Damped-Oscillation Bridges -/

section CriticalSpeedAndSlopes

/-- Critical minimal wave speed `c_* = 2 / √s`. -/
noncomputable def criticalSpeed (s : ℝ) : ℝ := 2 / Real.sqrt s

/-- Upper asymptotic slope `M_+ = (-c s + √(c² s² - 4 s)) / (2 s)` at infinity. -/
noncomputable def asympSlopePlus (c s : ℝ) : ℝ :=
  (-c * s + Real.sqrt (c ^ 2 * s ^ 2 - 4 * s)) / (2 * s)

/-- Lower asymptotic slope `M_- = (-c s - √(c² s² - 4 s)) / (2 s)` at infinity. -/
noncomputable def asympSlopeMinus (c s : ℝ) : ℝ :=
  (-c * s - Real.sqrt (c ^ 2 * s ^ 2 - 4 * s)) / (2 * s)

theorem criticalSpeed_def (s : ℝ) : criticalSpeed s = 2 / Real.sqrt s := (rfl)

theorem asympSlopePlus_def (c s : ℝ) :
    asympSlopePlus c s = (-c * s + Real.sqrt (c ^ 2 * s ^ 2 - 4 * s)) / (2 * s) := (rfl)

theorem asympSlopeMinus_def (c s : ℝ) :
    asympSlopeMinus c s = (-c * s - Real.sqrt (c ^ 2 * s ^ 2 - 4 * s)) / (2 * s) := (rfl)

/-- Exact identity `criticalSpeed s = 2 * √(1 / s)` for `0 < s`. -/
theorem criticalSpeed_eq {s : ℝ} (hs : 0 < s) : criticalSpeed s = 2 * Real.sqrt (1 / s) := by
  rw [criticalSpeed_def]
  refine (sq_eq_sq₀ (div_nonneg zero_le_two (Real.sqrt_nonneg s)) (by positivity)).mp ?_
  rw [div_pow, mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt (div_nonneg zero_le_one hs.le)]
  ring

/-- For `0 < s`, `criticalSpeed s ^ 2 = 4 * (1 / s)`. -/
theorem criticalSpeed_sq {s : ℝ} (hs : 0 < s) :
    criticalSpeed s ^ 2 = 4 * (1 / s) := by
  rw [criticalSpeed_eq hs, mul_pow, Real.sq_sqrt (div_nonneg zero_le_one hs.le)]
  norm_num

/-- For `0 ≤ c` and `0 < s`, `c = criticalSpeed s ↔ c ^ 2 = 4 * (1 / s)`. -/
theorem eq_criticalSpeed_iff {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) :
    c = criticalSpeed s ↔ c ^ 2 = 4 * (1 / s) := by
  rw [← criticalSpeed_sq hs]
  have hcrit_nn : 0 ≤ criticalSpeed s := div_nonneg zero_le_two (Real.sqrt_nonneg s)
  exact ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith⟩

/-- For `0 < s`, the chart discriminant equals `s ^ 2 * ODE.dampedDiscriminant c (1 / s)`. -/
theorem discriminant_eq_sq_mul_dampedDiscriminant (c : ℝ) {s : ℝ} (hs : 0 < s) :
    c ^ 2 * s ^ 2 - 4 * s = s ^ 2 * ODE.dampedDiscriminant c (1 / s) := by
  rw [ODE.dampedDiscriminant_apply]; field_simp [hs.ne']

/-- Canonical bridge: for `0 < s`, `asympSlopePlus c s = ODE.dampedRoot1 c (1 / s)`. -/
theorem asympSlopePlus_eq_dampedRoot1 (c : ℝ) {s : ℝ} (hs : 0 < s) :
    asympSlopePlus c s = ODE.dampedRoot1 c (1 / s) := by
  have hsqrt : Real.sqrt (c ^ 2 * s ^ 2 - 4 * s) = s * Real.sqrt (c ^ 2 - 4 * (1 / s)) := by
    rw [show c ^ 2 * s ^ 2 - 4 * s = s ^ 2 * (c ^ 2 - 4 * (1 / s)) by field_simp [hs.ne'],
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  rw [asympSlopePlus_def, ODE.dampedRoot1_apply, hsqrt]; field_simp [hs.ne']

/-- Canonical bridge: for `0 < s`, `asympSlopeMinus c s = ODE.dampedRoot2 c (1 / s)`. -/
theorem asympSlopeMinus_eq_dampedRoot2 (c : ℝ) {s : ℝ} (hs : 0 < s) :
    asympSlopeMinus c s = ODE.dampedRoot2 c (1 / s) := by
  have hsqrt : Real.sqrt (c ^ 2 * s ^ 2 - 4 * s) = s * Real.sqrt (c ^ 2 - 4 * (1 / s)) := by
    rw [show c ^ 2 * s ^ 2 - 4 * s = s ^ 2 * (c ^ 2 - 4 * (1 / s)) by field_simp [hs.ne'],
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  rw [asympSlopeMinus_def, ODE.dampedRoot2_apply, hsqrt]; field_simp [hs.ne']

/-- Strict positivity `0 < criticalSpeed s` for `0 < s`. -/
theorem criticalSpeed_pos {s : ℝ} (hs : 0 < s) : 0 < criticalSpeed s :=
  div_pos two_pos (Real.sqrt_pos.mpr hs)

/-- Factorization `c² s² - 4 s = s (c √s - 2) (c √s + 2)` for `0 < s`. -/
theorem discriminant_factor {c s : ℝ} (hs : 0 < s) :
    c ^ 2 * s ^ 2 - 4 * s = s * (c * Real.sqrt s - 2) * (c * Real.sqrt s + 2) := by
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le; linear_combination -(c ^ 2 * s) * hsq

/-- Characterization of positive discriminant `0 < c² s² - 4 s` as `criticalSpeed s < c`. -/
theorem discriminant_pos_iff {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    0 < c ^ 2 * s ^ 2 - 4 * s ↔ criticalSpeed s < c := by
  rw [discriminant_factor hs, criticalSpeed_def, mul_assoc, mul_pos_iff_of_pos_left hs,
    mul_pos_iff_of_pos_right (by positivity), sub_pos, div_lt_iff₀ (Real.sqrt_pos.mpr hs)]

/-- Characterization of zero discriminant `c² s² - 4 s = 0` as `c = criticalSpeed s`. -/
theorem discriminant_eq_zero_iff {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    c ^ 2 * s ^ 2 - 4 * s = 0 ↔ c = criticalSpeed s := by
  rw [discriminant_factor hs, criticalSpeed_def]
  have hsqrt := Real.sqrt_pos.mpr hs; have hne2 : c * Real.sqrt s + 2 ≠ 0 := by positivity
  simp only [mul_eq_zero, hs.ne', false_or, hne2, or_false, sub_eq_zero, eq_div_iff hsqrt.ne']

/-- Characterization of negative discriminant `c² s² - 4 s < 0` as `c < criticalSpeed s`. -/
theorem discriminant_neg_iff {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    c ^ 2 * s ^ 2 - 4 * s < 0 ↔ c < criticalSpeed s := by
  rw [discriminant_factor hs, criticalSpeed_def, mul_assoc, lt_div_iff₀ (Real.sqrt_pos.mpr hs)]
  have hpos : 0 < s * (c * Real.sqrt s + 2) := by positivity
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Nonnegativity `0 ≤ c² s² - 4 s` whenever `criticalSpeed s ≤ c`. -/
theorem discriminant_nonneg_of_le {c s : ℝ} (hs : 0 < s) (hc : criticalSpeed s ≤ c) :
    0 ≤ c ^ 2 * s ^ 2 - 4 * s := by
  have hpos := (criticalSpeed_pos hs).trans_le hc
  rcases eq_or_lt_of_le hc with rfl | hlt
  · exact ((discriminant_eq_zero_iff hpos hs).mpr rfl).ge
  · exact ((discriminant_pos_iff hpos hs).mpr hlt).le

/-- Strict ordering `asympSlopeMinus c s < asympSlopePlus c s` in the supercritical regime. -/
theorem asympSlopeMinus_lt_asympSlopePlus {c s : ℝ} (hs : 0 < s) (hc : criticalSpeed s < c) :
    asympSlopeMinus c s < asympSlopePlus c s := by
  have hsqrt :=
    Real.sqrt_pos.mpr ((discriminant_pos_iff ((criticalSpeed_pos hs).trans hc) hs).mpr hc)
  rw [asympSlopeMinus_def, asympSlopePlus_def]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- Strict negativity `asympSlopePlus c s < 0` for `criticalSpeed s ≤ c`. -/
theorem asympSlopePlus_neg {c s : ℝ} (hs : 0 < s) (hc : criticalSpeed s ≤ c) :
    asympSlopePlus c s < 0 := by
  have hcs := mul_pos ((criticalSpeed_pos hs).trans_le hc) hs
  have hlt : Real.sqrt (c ^ 2 * s ^ 2 - 4 * s) < c * s := by
    rw [← Real.sqrt_sq hcs.le]
    exact Real.sqrt_lt_sqrt (discriminant_nonneg_of_le hs hc) (by linarith)
  rw [asympSlopePlus_def]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Strict negativity `asympSlopeMinus c s < 0` for `criticalSpeed s ≤ c`. -/
theorem asympSlopeMinus_neg {c s : ℝ} (hs : 0 < s) (hc : criticalSpeed s ≤ c) :
    asympSlopeMinus c s < 0 := by
  have hcs := mul_pos ((criticalSpeed_pos hs).trans_le hc) hs
  have hnn := Real.sqrt_nonneg (c ^ 2 * s ^ 2 - 4 * s)
  rw [asympSlopeMinus_def]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Vieta sum `asympSlopePlus c s + asympSlopeMinus c s = -c` for `0 < s`. -/
theorem asympSlopePlus_add_asympSlopeMinus {c s : ℝ} (hs : 0 < s) :
    asympSlopePlus c s + asympSlopeMinus c s = -c := by
  rw [asympSlopePlus_def, asympSlopeMinus_def]; field_simp [hs.ne']; ring

/-- Vieta product `asympSlopePlus c s * asympSlopeMinus c s = 1 / s` for `criticalSpeed s ≤ c`. -/
theorem asympSlopePlus_mul_asympSlopeMinus {c s : ℝ} (hs : 0 < s) (hc : criticalSpeed s ≤ c) :
    asympSlopePlus c s * asympSlopeMinus c s = 1 / s := by
  set d := Real.sqrt (c ^ 2 * s ^ 2 - 4 * s)
  have hsq : d ^ 2 = c ^ 2 * s ^ 2 - 4 * s := Real.sq_sqrt (discriminant_nonneg_of_le hs hc)
  rw [asympSlopePlus_def, asympSlopeMinus_def]
  change (-c * s + d) / (2 * s) * ((-c * s - d) / (2 * s)) = 1 / s
  field_simp [hs.ne']; linear_combination -hsq

/-- Characteristic quadratic equation `s M_+^2 + c s M_+ + 1 = 0`. -/
theorem asympSlopePlus_sq_eq {c s : ℝ} (hs : 0 < s) (hc : criticalSpeed s ≤ c) :
    s * asympSlopePlus c s ^ 2 + c * s * asympSlopePlus c s + 1 = 0 := by
  set d := Real.sqrt (c ^ 2 * s ^ 2 - 4 * s)
  have hsq : d ^ 2 = c ^ 2 * s ^ 2 - 4 * s := Real.sq_sqrt (discriminant_nonneg_of_le hs hc)
  rw [asympSlopePlus_def]
  change s * ((-c * s + d) / (2 * s)) ^ 2 + c * s * ((-c * s + d) / (2 * s)) + 1 = 0
  field_simp [hs.ne']; linear_combination hsq

/-- Characteristic quadratic equation `s M_-^2 + c s M_- + 1 = 0`. -/
theorem asympSlopeMinus_sq_eq {c s : ℝ} (hs : 0 < s) (hc : criticalSpeed s ≤ c) :
    s * asympSlopeMinus c s ^ 2 + c * s * asympSlopeMinus c s + 1 = 0 := by
  set d := Real.sqrt (c ^ 2 * s ^ 2 - 4 * s)
  have hsq : d ^ 2 = c ^ 2 * s ^ 2 - 4 * s := Real.sq_sqrt (discriminant_nonneg_of_le hs hc)
  rw [asympSlopeMinus_def]
  change s * ((-c * s - d) / (2 * s)) ^ 2 + c * s * ((-c * s - d) / (2 * s)) + 1 = 0
  field_simp [hs.ne']; linear_combination hsq

/-- At the critical speed `c_*`, `asympSlopePlus (criticalSpeed s) s = -1 / √s`. -/
theorem asympSlopePlus_eq_at_critical {s : ℝ} (hs : 0 < s) :
    asympSlopePlus (criticalSpeed s) s = -1 / Real.sqrt s := by
  have hdisc := (discriminant_eq_zero_iff (criticalSpeed_pos hs) hs).mpr rfl
  set q := Real.sqrt s; have hq : q ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  rw [asympSlopePlus_def, hdisc, Real.sqrt_zero, add_zero, criticalSpeed_def]
  change (-(2 / q) * s) / (2 * s) = -1 / q; field_simp [hs.ne', hq]

/-- At the critical speed `c_*`, `asympSlopeMinus (criticalSpeed s) s = -1 / √s`. -/
theorem asympSlopeMinus_eq_at_critical {s : ℝ} (hs : 0 < s) :
    asympSlopeMinus (criticalSpeed s) s = -1 / Real.sqrt s := by
  have hdisc := (discriminant_eq_zero_iff (criticalSpeed_pos hs) hs).mpr rfl
  set q := Real.sqrt s; have hq : q ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  rw [asympSlopeMinus_def, hdisc, Real.sqrt_zero, sub_zero, criticalSpeed_def]
  change (-(2 / q) * s) / (2 * s) = -1 / q; field_simp [hs.ne', hq]

/-- Quadratic factorization of the infinite equilibrium equation along `{λ₁ = 0}` in
`\overline{U}_1`. -/
theorem u1InfEq_factor {c s : ℝ} (hs : 0 < s) (hc : criticalSpeed s ≤ c) (lam2 : ℝ) :
    -s * lam2 ^ 2 - c * s * lam2 - 1 =
      -s * (lam2 - asympSlopeMinus c s) * (lam2 - asympSlopePlus c s) := by
  have hsum := asympSlopePlus_add_asympSlopeMinus (c := c) hs
  have hsmul : s * (asympSlopePlus c s * asympSlopeMinus c s) = 1 := by
    rw [asympSlopePlus_mul_asympSlopeMinus hs hc]; field_simp [hs.ne']
  linear_combination (-s * lam2) * hsum + hsmul

end CriticalSpeedAndSlopes

/-! ### 3. Equilibria at Infinity, Linearizations, and Center Reduction in $\overline{U}_1$ -/

section EquilibriaAndManifolds

/-- Equilibrium `E_1 = (0, M_-)` on `{λ₁ = 0}` in chart `\overline{U}_1`. -/
noncomputable def u1Equilibrium1 (c s : ℝ) : ℝ × ℝ := (0, asympSlopeMinus c s)

/-- Equilibrium `E_2 = (0, M_+)` on `{λ₁ = 0}` in chart `\overline{U}_1`. -/
noncomputable def u1Equilibrium2 (c s : ℝ) : ℝ × ℝ := (0, asympSlopePlus c s)

/-- Degenerate equilibrium `E_3 = (0, -s^{-1/2})` on `{λ₁ = 0}` at critical speed `c = c_*`. -/
noncomputable def u1Equilibrium3 (s : ℝ) : ℝ × ℝ := (0, -1 / Real.sqrt s)

theorem u1Equilibrium1_def (c s : ℝ) : u1Equilibrium1 c s = (0, asympSlopeMinus c s) := (rfl)

theorem u1Equilibrium2_def (c s : ℝ) : u1Equilibrium2 c s = (0, asympSlopePlus c s) := (rfl)

theorem u1Equilibrium3_def (s : ℝ) : u1Equilibrium3 s = (0, -1 / Real.sqrt s) := (rfl)

/-- Invariance of `{λ₁ = 0}`: the first component of `poincareU1Field c s (0, lam2)` vanishes. -/
@[grind =] theorem poincareU1Field_fst_eq_zero_at_inf (c s lam2 : ℝ) :
    (poincareU1Field c s (0, lam2)).1 = 0 := by simp

/-- Equilibrium condition on `{λ₁ = 0}` in chart `\overline{U}_1`. -/
theorem poincareU1Field_eq_zero_at_inf_iff {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (lam2 : ℝ) :
    poincareU1Field c s (0, lam2) = (0, 0) ↔
      criticalSpeed s ≤ c ∧ (lam2 = asympSlopeMinus c s ∨ lam2 = asympSlopePlus c s) := by
  have heq : (poincareU1Field c s (0, lam2) = (0, 0)) ↔ -s * lam2 ^ 2 - c * s * lam2 - 1 = 0 := by
    rw [Prod.ext_iff, poincareU1Field_fst, poincareU1Field_snd]
    exact ⟨fun ⟨_, h2⟩ ↦ by linear_combination h2, fun h2 ↦ ⟨by ring, by linear_combination h2⟩⟩
  rw [heq]
  constructor
  · intro hroot
    have hcomp : (s * lam2 + c * s / 2) ^ 2 = (c ^ 2 * s ^ 2 - 4 * s) / 4 := by
      linear_combination -s * hroot
    have hdisc_nn : 0 ≤ c ^ 2 * s ^ 2 - 4 * s := by linarith [sq_nonneg (s * lam2 + c * s / 2)]
    have hcrit : criticalSpeed s ≤ c := by
      by_contra hlt; rw [not_le] at hlt; linarith [(discriminant_neg_iff hc hs).mpr hlt]
    rw [u1InfEq_factor hs hcrit lam2] at hroot
    have hprod : (lam2 - asympSlopeMinus c s) * (lam2 - asympSlopePlus c s) = 0 := by
      rcases mul_eq_zero.mp hroot with h1 | h2
      · rcases mul_eq_zero.mp h1 with hneg | hsub
        · exfalso; linarith
        · exact mul_eq_zero_of_left hsub _
      · exact mul_eq_zero_of_right _ h2
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact ⟨hcrit, Or.inl (sub_eq_zero.mp h1)⟩
    · exact ⟨hcrit, Or.inr (sub_eq_zero.mp h2)⟩
  · rintro ⟨hcrit, rfl | rfl⟩
    · linear_combination -asympSlopeMinus_sq_eq hs hcrit
    · linear_combination -asympSlopePlus_sq_eq hs hcrit

/-- Three-regime equilibrium classification at infinity in `\overline{U}_1`. -/
theorem poincareU1Field_inf_equilibria_cases {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    (criticalSpeed s < c → u1Equilibrium1 c s ≠ u1Equilibrium2 c s ∧ ∀ p : ℝ × ℝ, p.1 = 0 →
      (poincareU1Field c s p = (0, 0) ↔ p = u1Equilibrium1 c s ∨ p = u1Equilibrium2 c s)) ∧
    (c = criticalSpeed s →
      ∀ p : ℝ × ℝ, p.1 = 0 → (poincareU1Field c s p = (0, 0) ↔ p = u1Equilibrium3 s)) ∧
    (c < criticalSpeed s → ∀ p : ℝ × ℝ, p.1 = 0 → poincareU1Field c s p ≠ (0, 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hgt
    refine ⟨fun heq ↦ (asympSlopeMinus_lt_asympSlopePlus hs hgt).ne (congrArg Prod.snd heq),
      fun ⟨p1, p2⟩ hp1 ↦ ?_⟩
    dsimp only at hp1; subst hp1; rw [poincareU1Field_eq_zero_at_inf_iff hc hs p2]
    simp only [u1Equilibrium1_def, u1Equilibrium2_def, Prod.ext_iff, true_and, hgt.le]
  · rintro rfl ⟨p1, p2⟩ hp1; dsimp only at hp1; subst hp1
    rw [poincareU1Field_eq_zero_at_inf_iff (criticalSpeed_pos hs) hs p2,
      asympSlopeMinus_eq_at_critical hs, asympSlopePlus_eq_at_critical hs]
    simp only [le_refl, true_and, or_self, u1Equilibrium3_def, Prod.ext_iff]
  · intro hlt ⟨p1, p2⟩ hp1 hzero; dsimp only at hp1; subst hp1
    linarith [((poincareU1Field_eq_zero_at_inf_iff hc hs p2).mp hzero).1]

/-- Diagonal Fréchet map `diag(-s λ₂, -c s - 2 s λ₂)` of `poincareU1Field c s` at `(0, λ₂)`. -/
noncomputable def u1InfJacobian (c s lam2 : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((-s * lam2) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((-c * s - 2 * s * lam2) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem u1InfJacobian_def (c s lam2 : ℝ) : u1InfJacobian c s lam2 =
    ((-s * lam2) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((-c * s - 2 * s * lam2) • ContinuousLinearMap.snd ℝ ℝ ℝ) := (rfl)

@[simp, grind =] theorem u1InfJacobian_apply (c s lam2 : ℝ) (v : ℝ × ℝ) :
    u1InfJacobian c s lam2 v = ((-s * lam2) * v.1, (-c * s - 2 * s * lam2) * v.2) := by
  simp [u1InfJacobian_def]

/-- Fréchet derivative of `poincareU1Field c s` at an arbitrary point `(0, lam2)` on
`{λ₁ = 0}`. -/
theorem hasFDerivAt_poincareU1Field_inf (c s lam2 : ℝ) :
    HasFDerivAt (poincareU1Field c s) (u1InfJacobian c s lam2) (0, lam2) := by
  let fx := fderiv_fst_at (0, lam2); let fy := fderiv_snd_at (0, lam2)
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.1 ^ 3 * p.2 - s * p.1 * p.2)
      ((-s * lam2) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, lam2) :=
    ((((fx.pow 3).neg).mul fy).sub ((fx.const_mul s).mul fy)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp; ring)
  have h2 : HasFDerivAt
      (fun p : ℝ × ℝ ↦ -c * p.1 ^ 2 * p.2 - c * s * p.2 - 1 - p.1 ^ 2 * p.2 ^ 2 - s * p.2 ^ 2)
      ((-c * s - 2 * s * lam2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, lam2) :=
    (((((((fx.pow 2).const_mul (-c)).mul fy).sub (fy.const_mul (c * s))).sub_const 1).sub
      ((fx.pow 2).mul (fy.pow 2))).sub ((fy.pow 2).const_mul s)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp; ring)
  exact h1.prodMk h2

/-- Second eigenvalue `-c s - 2 s M_- = √(c² s² - 4 s)` of `u1InfJacobian` at `E_1`
for `criticalSpeed s ≤ c`. -/
theorem u1InfJacobian_snd_at_M_minus {c s : ℝ} (hs : 0 < s) (hc : criticalSpeed s ≤ c) :
    -c * s - 2 * s * asympSlopeMinus c s = Real.sqrt (c ^ 2 * s ^ 2 - 4 * s) := by
  set d := Real.sqrt (c ^ 2 * s ^ 2 - 4 * s)
  have hd : 0 ≤ d := by
    simpa only [d, Real.sqrt_zero] using Real.sqrt_le_sqrt (discriminant_nonneg_of_le hs hc)
  have hlhs : 0 ≤ -c * s - 2 * s * asympSlopeMinus c s := by
    rw [asympSlopeMinus_def]; change 0 ≤ -c * s - 2 * s * ((-c * s - d) / (2 * s))
    field_simp [hs.ne']; linarith
  refine (sq_eq_sq₀ hlhs hd).mp ?_
  have hq := asympSlopeMinus_sq_eq hs hc
  have hdsq : d ^ 2 = c ^ 2 * s ^ 2 - 4 * s := Real.sq_sqrt (discriminant_nonneg_of_le hs hc)
  linear_combination -hdsq + 4 * s * hq

/-- Second eigenvalue `-c s - 2 s M_+ = -√(c² s² - 4 s)` of `u1InfJacobian` at `E_2`
for `criticalSpeed s ≤ c`. -/
theorem u1InfJacobian_snd_at_M_plus {c s : ℝ} (hs : 0 < s) (hc : criticalSpeed s ≤ c) :
    -c * s - 2 * s * asympSlopePlus c s = -Real.sqrt (c ^ 2 * s ^ 2 - 4 * s) := by
  set d := Real.sqrt (c ^ 2 * s ^ 2 - 4 * s)
  have hd : 0 ≤ d := by
    simpa only [d, Real.sqrt_zero] using Real.sqrt_le_sqrt (discriminant_nonneg_of_le hs hc)
  have h1 : c * s + 2 * s * asympSlopePlus c s = d := by
    have hlhs : 0 ≤ c * s + 2 * s * asympSlopePlus c s := by
      rw [asympSlopePlus_def]; change 0 ≤ c * s + 2 * s * ((-c * s + d) / (2 * s))
      field_simp [hs.ne']; linarith
    refine (sq_eq_sq₀ hlhs hd).mp ?_
    have hq := asympSlopePlus_sq_eq hs hc
    have hdsq : d ^ 2 = c ^ 2 * s ^ 2 - 4 * s := Real.sq_sqrt (discriminant_nonneg_of_le hs hc)
    linear_combination -hdsq + 4 * s * hq
  linarith

/-- Fréchet derivative of `poincareU1Field c s` at the equilibrium `E_1 = (0, M_-)`
for `criticalSpeed s ≤ c`. -/
theorem hasFDerivAt_poincareU1Field_E1 {c s : ℝ} (hs : 0 < s) (hc : criticalSpeed s ≤ c) :
    HasFDerivAt (poincareU1Field c s)
      (((-s * asympSlopeMinus c s) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (Real.sqrt (c ^ 2 * s ^ 2 - 4 * s) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (u1Equilibrium1 c s) := by
  simpa only [u1Equilibrium1_def, u1InfJacobian_def, u1InfJacobian_snd_at_M_minus hs hc] using
    hasFDerivAt_poincareU1Field_inf c s (asympSlopeMinus c s)

/-- Fréchet derivative of `poincareU1Field c s` at the equilibrium `E_2 = (0, M_+)`
for `criticalSpeed s ≤ c`. -/
theorem hasFDerivAt_poincareU1Field_E2 {c s : ℝ} (hs : 0 < s) (hc : criticalSpeed s ≤ c) :
    HasFDerivAt (poincareU1Field c s)
      (((-s * asympSlopePlus c s) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((-Real.sqrt (c ^ 2 * s ^ 2 - 4 * s)) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (u1Equilibrium2 c s) := by
  simpa only [u1Equilibrium2_def, u1InfJacobian_def, u1InfJacobian_snd_at_M_plus hs hc] using
    hasFDerivAt_poincareU1Field_inf c s (asympSlopePlus c s)

/-- Fréchet derivative of `poincareU1Field (criticalSpeed s) s` at `E_3 = (0, -1 / √s)`. -/
theorem hasFDerivAt_poincareU1Field_E3 {s : ℝ} (hs : 0 < s) :
    HasFDerivAt (poincareU1Field (criticalSpeed s) s)
      ((Real.sqrt s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (u1Equilibrium3 s) := by
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have hq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have h1 : -s * (-1 / Real.sqrt s) = Real.sqrt s := by field_simp [hq]; linear_combination -hsq
  have h2 : -criticalSpeed s * s - 2 * s * (-1 / Real.sqrt s) = 0 := by
    rw [criticalSpeed_def]; field_simp [hq]; ring
  simpa only [u1Equilibrium3_def, u1InfJacobian_def, h1, h2] using
    hasFDerivAt_poincareU1Field_inf (criticalSpeed s) s (-1 / Real.sqrt s)

/-- Hyperbolic source stability at `E_1` (`c > 2 / √s`). -/
theorem u1Equilibrium1_isSource {c s : ℝ} (hs : 0 < s) (hc : criticalSpeed s < c) :
    0 < -s * asympSlopeMinus c s ∧ 0 < Real.sqrt (c ^ 2 * s ^ 2 - 4 * s) ∧
    (∀ μ : ℂ, ODE.IsPlanarCharRoot (-s * asympSlopeMinus c s) 0 0
      (Real.sqrt (c ^ 2 * s ^ 2 - 4 * s)) μ → 0 < μ.re) := by
  have h1 := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hs) (asympSlopeMinus_neg hs hc.le)
  have h2 := Real.sqrt_pos.mpr
    ((discriminant_pos_iff ((criticalSpeed_pos hs).trans hc) hs).mpr hc)
  exact ⟨h1, h2,
    (ODE.forall_re_pos_of_isPlanarCharRoot_iff _ _ _ _).mpr ⟨by linarith, by nlinarith⟩⟩

/-- Saddle eigenvalue signs and negative Jacobian determinant at `E_2` (`c > 2 / √s`). -/
theorem u1Equilibrium2_saddle_det_neg {c s : ℝ} (hs : 0 < s) (hc : criticalSpeed s < c) :
    0 < -s * asympSlopePlus c s ∧ -Real.sqrt (c ^ 2 * s ^ 2 - 4 * s) < 0 ∧
    (-s * asympSlopePlus c s) * (-Real.sqrt (c ^ 2 * s ^ 2 - 4 * s)) - 0 * 0 < 0 := by
  have h1 := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hs) (asympSlopePlus_neg hs hc.le)
  have h2 := neg_lt_zero.mpr
    (Real.sqrt_pos.mpr ((discriminant_pos_iff ((criticalSpeed_pos hs).trans hc) hs).mpr hc))
  exact ⟨h1, h2, by nlinarith⟩

/-- Local `C^n` (`1 ≤ n`) stable/unstable manifolds and converging orbits at `E_2`. -/
theorem u1Equilibrium2_localManifolds {c s : ℝ} (hs : 0 < s) (hc : criticalSpeed s < c)
    {n : ℕ} (hn : 1 ≤ n) :
    let A := ((-s * asympSlopePlus c s) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((-Real.sqrt (c ^ 2 * s ^ 2 - 4 * s)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    ∃ P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), IsIdempotentElem P ∧ Commute A P ∧ P ≠ 0 ∧
      ContinuousLinearMap.id ℝ (ℝ × ℝ) - P ≠ 0 ∧
      (∃ r > 0, ∃ ρ > 0, ∃ g : (ℝ × ℝ) → (ℝ × ℝ), ∃ C : ℝ≥0,
        LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
        (∀ z ∈ Metric.closedBall (0 : ℝ × ℝ) ρ, ContDiffAt ℝ n g z) ∧
        (∀ z, P (g z) = 0) ∧ (∀ z, g (P z) = g z) ∧
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ,
          IsIntegralCurveOn y (fun _ w ↦ poincareU1Field c s (u1Equilibrium2 c s + w)) (Ici 0) ∧
          y 0 = z ∧ MapsTo y (Ici 0) (Metric.closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} =
            (fun z ↦ z + g z) '' (Set.range P ∩ Metric.closedBall 0 ρ)) ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ poincareU1Field c s w) (Ici 0) ∧
        y 0 ≠ u1Equilibrium2 c s ∧ Tendsto y atTop (𝓝 (u1Equilibrium2 c s))) ∧
      (∃ r > 0, ∃ ρ > 0, ∃ g : (ℝ × ℝ) → (ℝ × ℝ), ∃ C : ℝ≥0,
        LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
        (∀ z ∈ Metric.closedBall (0 : ℝ × ℝ) ρ, ContDiffAt ℝ n g z) ∧
        (∀ z, (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) (g z) = 0) ∧
        (∀ z, g ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) z) = g z) ∧
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ,
          IsIntegralCurveOn y (fun _ w ↦ poincareU1Field c s (u1Equilibrium2 c s + w)) (Iic 0) ∧
          y 0 = z ∧ MapsTo y (Iic 0) (Metric.closedBall 0 r)) ∧ ‖z - P z‖ ≤ ρ} =
            (fun z ↦ z + g z) ''
              (Set.range (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) ∩ Metric.closedBall 0 ρ)) ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ poincareU1Field c s w) (Iic 0) ∧
        y 0 ≠ u1Equilibrium2 c s ∧ Tendsto y atBot (𝓝 (u1Equilibrium2 c s))) := by
  intro A
  have hx : poincareU1Field c s (u1Equilibrium2 c s) = (0, 0) :=
    (poincareU1Field_eq_zero_at_inf_iff ((criticalSpeed_pos hs).trans hc) hs
      (asympSlopePlus c s)).mpr ⟨hc.le, Or.inr rfl⟩
  have hdet : (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2 < 0 := by
    simpa [A] using (u1Equilibrium2_saddle_det_neg hs hc).2.2
  obtain ⟨P, hP, hAP, hP_ne, hQ_ne, _, hstab, hfwd, hunst, hbwd⟩ :=
    ODE.exists_planar_saddle_localManifolds_of_det_neg hn
      ((poincareU1Field_contDiff c s).contDiffAt.of_le le_top) hx
      (hasFDerivAt_poincareU1Field_E2 hs hc.le) hdet
  exact ⟨P, hP, hAP, hP_ne, hQ_ne, hstab, hfwd, hunst, hbwd⟩

/-- For `0 < s`, the unstable root `√s` at `E_3` is strictly positive and the characteristic
roots of the linearization are `√s` and `0`. -/
theorem u1Equilibrium3_charRoots {s : ℝ} (hs : 0 < s) :
    0 < Real.sqrt s ∧ ∀ μ : ℂ,
      ODE.IsPlanarCharRoot (Real.sqrt s) 0 0 0 μ ↔ μ = (Real.sqrt s : ℂ) ∨ μ = 0 := by
  refine ⟨Real.sqrt_pos.mpr hs, fun μ ↦ ?_⟩
  rw [ODE.isPlanarCharRoot_iff]
  have hfac : μ ^ 2 - ((Real.sqrt s + 0 : ℝ) : ℂ) * μ + ((Real.sqrt s * 0 - 0 * 0 : ℝ) : ℂ) =
      (μ - (Real.sqrt s : ℂ)) * μ := by push_cast; ring
  rw [hfac, mul_eq_zero, sub_eq_zero]

/-- Reduced scalar ODE field `-s λ₂² - c s λ₂ - 1` along `{λ₁ = 0}`. -/
def u1CenterReducedField (c s lam2 : ℝ) : ℝ := -s * lam2 ^ 2 - c * s * lam2 - 1

theorem u1CenterReducedField_def (c s lam2 : ℝ) :
    u1CenterReducedField c s lam2 = -s * lam2 ^ 2 - c * s * lam2 - 1 := (rfl)

/-- Second component of `poincareU1Field c s` on `{λ₁ = 0}` equals `u1CenterReducedField`. -/
@[grind =] theorem poincareU1Field_snd_at_inf (c s lam2 : ℝ) :
    (poincareU1Field c s (0, lam2)).2 = u1CenterReducedField c s lam2 := by
  simp only [poincareU1Field_snd, u1CenterReducedField_def]; ring

/-- Reduction of `poincareU1Field` trajectories along `{λ₁ = 0}` to `u1CenterReducedField`. -/
theorem hasDerivAt_u1Chart_on_centerLine (c s : ℝ) {lam2 : ℝ → ℝ} {τ : ℝ} :
    HasDerivAt (fun u ↦ (0, lam2 u)) (poincareU1Field c s (0, lam2 τ)) τ ↔
      HasDerivAt lam2 (u1CenterReducedField c s (lam2 τ)) τ := by
  constructor
  · intro h
    simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', poincareU1Field_snd_at_inf] using
      (fderiv_snd_at _).comp_hasDerivAt τ h
  · intro h
    have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (poincareU1Field c s (0, lam2 τ)).1 τ := by
      simpa using hasDerivAt_const τ (0 : ℝ)
    have h2 : HasDerivAt lam2 (poincareU1Field c s (0, lam2 τ)).2 τ := by
      simpa only [poincareU1Field_snd_at_inf] using h
    exact h0.prodMk h2

/-- Complete-square form `-s (λ₂ + 1/√s)²` of `u1CenterReducedField` at `c = criticalSpeed s`. -/
theorem u1CenterReducedField_eq_sq_at_critical {s : ℝ} (hs : 0 < s) (lam2 : ℝ) :
    u1CenterReducedField (criticalSpeed s) s lam2 = -s * (lam2 + 1 / Real.sqrt s) ^ 2 := by
  set q := Real.sqrt s; have hsq : q ^ 2 = s := Real.sq_sqrt hs.le
  have hq : q ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  rw [u1CenterReducedField_def, criticalSpeed_def]
  change -s * lam2 ^ 2 - (2 / q) * s * lam2 - 1 = -s * (lam2 + 1 / q) ^ 2
  field_simp [hq]; linear_combination -hsq

end EquilibriaAndManifolds

/-! ### 4. Source Discrepancy Witnesses for Subsections 3.2–3.3 -/

section ErrataWitnesses

/-- Erratum witness for `J_1, J_2`: at `(s, c) = (4, 5/2)`, the true `(1,1)` Jacobian entries
`-s M_-` and `-s M_+` differ strictly from `-M_-` and `-M_+`. -/
theorem sourceU1JacobianErratum_witness :
    let s : ℝ := 4; let c : ℝ := 5 / 2
    0 < s ∧ 0 < c ∧ criticalSpeed s < c ∧ ∃ A1 A2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      HasFDerivAt (poincareU1Field c s) A1 (u1Equilibrium1 c s) ∧
      HasFDerivAt (poincareU1Field c s) A2 (u1Equilibrium2 c s) ∧
      (A1 (1, 0)).1 = -s * asympSlopeMinus c s ∧ (A1 (1, 0)).1 ≠ -asympSlopeMinus c s ∧
      (A2 (1, 0)).1 = -s * asympSlopePlus c s ∧ (A2 (1, 0)).1 ≠ -asympSlopePlus c s := by
  intro s c; have hs : 0 < s := by norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcrit : criticalSpeed s < c := by
    rw [criticalSpeed_def]; dsimp [s, c]; rw [hsqrt4]; norm_num
  refine ⟨hs, by norm_num, hcrit, ?_⟩
  let A1 := ((-s * asympSlopeMinus c s) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (Real.sqrt (c ^ 2 * s ^ 2 - 4 * s) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let A2 := ((-s * asympSlopePlus c s) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((-Real.sqrt (c ^ 2 * s ^ 2 - 4 * s)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine ⟨A1, A2, hasFDerivAt_poincareU1Field_E1 hs hcrit.le,
    hasFDerivAt_poincareU1Field_E2 hs hcrit.le,
    by simp [A1], fun heq ↦ ?_, by simp [A2], fun heq ↦ ?_⟩
  · simp only [A1, ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
      smul_eq_mul, mul_one] at heq
    exact (asympSlopeMinus_neg hs hcrit.le).ne ((mul_eq_zero.mp (by linarith :
      (s - 1) * asympSlopeMinus c s = 0)).resolve_left (by dsimp [s]; norm_num))
  · simp only [A2, ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
      smul_eq_mul, mul_one] at heq
    exact (asympSlopePlus_neg hs hcrit.le).ne ((mul_eq_zero.mp (by linarith :
      (s - 1) * asympSlopePlus c s = 0)).resolve_left (by dsimp [s]; norm_num))

/-- Sign-discrepancy witness between `poincareProjMinus 0` and `(φ, ψ) = (-1/λ₁, -λ₂/λ₁)`. -/
theorem sourceV1SignDiscrepancy_witness {φ ψ : ℝ} (hφ : φ ≠ 0) :
    (poincareProjMinus 0 ∘ poincareLiftPlus) (φ, ψ) = (-(ψ / φ), -(1 / φ)) ∧
    ∀ {c s : ℝ} {φf ψf sMap : ℝ → ℝ} {τ : ℝ},
      HasDerivAt φf (desingField c s (φf (sMap τ), ψf (sMap τ))).1 (sMap τ) →
      HasDerivAt ψf (desingField c s (φf (sMap τ), ψf (sMap τ))).2 (sMap τ) →
      HasDerivAt sMap ((-1 / φf (sMap τ)) ^ 2) τ → φf (sMap τ) ≠ 0 →
      HasDerivAt (fun u ↦ (-1 / φf (sMap u), -(ψf (sMap u) / φf (sMap u))))
        (let p := (-1 / φf (sMap τ), -(ψf (sMap τ) / φf (sMap τ)))
         ((poincareU1Field c s (p.1, -p.2)).1, -(poincareU1Field c s (p.1, -p.2)).2)) τ := by
  refine ⟨?_, ?_⟩
  · rw [Function.comp_apply, poincareProjMinus_eq_neg]
    change -(poincareProjPlus 0 ∘ poincareLiftPlus) (φ, ψ) = _
    rw [poincareProjPlus_zero_comp_liftPlus hφ]; rfl
  · intro c s φf ψf sMap τ h1 h2 hsMap hne
    have hv := hasDerivAt_v1Chart_of_desing h1 h2 hsMap hne
    have hfst : HasDerivAt (fun u ↦ -1 / φf (sMap u))
        (poincareU1Field c s (-1 / φf (sMap τ), -(-(ψf (sMap τ) / φf (sMap τ))))).1 τ := by
      simpa [Function.comp_def] using (fderiv_fst_at _).comp_hasDerivAt τ hv
    have hsnd : HasDerivAt (fun u ↦ -(ψf (sMap u) / φf (sMap u)))
        (-(poincareU1Field c s (-1 / φf (sMap τ), -(-(ψf (sMap τ) / φf (sMap τ))))).2) τ := by
      simpa [Function.comp_def] using
        ((-ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt τ hv
    exact hfst.prodMk hsnd

end ErrataWitnesses

end Papers.arxiv_2605_07198
