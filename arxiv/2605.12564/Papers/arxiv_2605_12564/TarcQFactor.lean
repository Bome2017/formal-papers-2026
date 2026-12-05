module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Neuman, Miloslav Capek, Lukas
   Jelinek, "Multiport Antenna Q-factor", arXiv:2605.12564 (v1),
   https://arxiv.org/abs/2605.12564v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_12564/README.md.
-/

public import Papers.arxiv_2605_12564.PortFormulas
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Norm

/-!
# TARC Q-Factor and Second Frequency Derivative of Total Efficiency

This module formalizes entrywise matrix calculus and the exact derivation of the multiport TARC
Q-factor $Q_{\Gamma^{\mathrm{t}}}$ from the second frequency derivative of total antenna
efficiency at a matched resonant frequency $\omega_0$.

## Main declarations

* `Papers.arxiv_2605_12564.HasMatrixDerivAt`: entrywise frequency differentiability of a
  complex matrix-valued function.
* `Papers.arxiv_2605_12564.tarcQFactor`: multiport TARC Q-factor
  $Q_{\Gamma^{\mathrm{t}}} = \frac{\omega_0}{2}
  \frac{\Vert \mathbf{\Lambda}\mathbf{y}'(\omega_0)\mathbf{v}\Vert}
  {\Vert \mathbf{k}_{\mathrm{i}}(\omega_0)\mathbf{v}\Vert}$.
* `Papers.arxiv_2605_12564.efficiency_second_deriv_full`: exact second frequency derivative
  $\eta''(\omega_0)$ of total efficiency at a lossless extremal point.
* `Papers.arxiv_2605_12564.tarcQFactor_eq_sqrt_neg_second_deriv`: equivalence
  $\sqrt{-(\omega_0^2 / 2)\eta''(\omega_0)} = Q_{\Gamma^{\mathrm{t}}}$ under port matching.

## Source correspondence

* Section IV (`sec:TARCApproximation`, `eq:TARCQ`, `eq:EtaSecDerivative`, `eq:TotEffDDFull`,
  `eq:QfactorTARCAdmittance`) of `main.tex` (`arXiv:2605.12564v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12564

open scoped Matrix ComplexConjugate Topology
open Filter

/-- Entrywise frequency differentiability of a complex matrix-valued function $M(\omega)$ at
$\omega_0$ with derivative matrix $M'$. -/
def HasMatrixDerivAt {m n : ℕ} (M : ℝ → Matrix (Fin m) (Fin n) ℂ)
    (M' : Matrix (Fin m) (Fin n) ℂ) (ω₀ : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun ω => M ω i j) (M' i j) ω₀

theorem hasMatrixDerivAt_def {m n : ℕ} (M : ℝ → Matrix (Fin m) (Fin n) ℂ)
    (M' : Matrix (Fin m) (Fin n) ℂ) (ω₀ : ℝ) :
    HasMatrixDerivAt M M' ω₀ = ∀ i j, HasDerivAt (fun ω => M ω i j) (M' i j) ω₀ := rfl

/-- Multiport TARC Q-factor
$Q_{\Gamma^{\mathrm{t}}} = \frac{\omega_0}{2}
\frac{\Vert \mathbf{\Lambda}\mathbf{y}'(\omega_0)\mathbf{v}\Vert}
{\Vert \mathbf{k}_{\mathrm{i}}(\omega_0)\mathbf{v}\Vert}$. -/
noncomputable def tarcQFactor {P : ℕ} (ω₀ : ℝ) (R₀ : Fin P → ℝ)
    (y y' : Matrix (Fin P) (Fin P) ℂ) (v : EuclideanSpace ℂ (Fin P)) : ℝ :=
  (ω₀ / 2) *
    (‖applyPortMatrix (diagSqrtMatrix R₀ * y') v‖ /
      ‖applyPortMatrix (incidentWaveMatrix R₀ y) v‖)

theorem tarcQFactor_def {P : ℕ} (ω₀ : ℝ) (R₀ : Fin P → ℝ)
    (y y' : Matrix (Fin P) (Fin P) ℂ) (v : EuclideanSpace ℂ (Fin P)) :
    tarcQFactor ω₀ R₀ y y' v =
      (ω₀ / 2) *
        (‖applyPortMatrix (diagSqrtMatrix R₀ * y') v‖ /
          ‖applyPortMatrix (incidentWaveMatrix R₀ y) v‖) := rfl

/-! ### Matrix-Valued Calculus and Quadratic Form Helpers -/

private theorem hermQuadForm_add_mat {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    hermQuadForm (A + B) x = hermQuadForm A x + hermQuadForm B x := by
  simp [hermQuadForm_def, Matrix.add_mulVec, dotProduct_add]

private theorem hermQuadForm_sub_mat {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    hermQuadForm (A - B) x = hermQuadForm A x - hermQuadForm B x := by
  simp [hermQuadForm_def, Matrix.sub_mulVec, dotProduct_sub]

private theorem hermQuadForm_smul_mat {N : ℕ} (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    hermQuadForm (c • A) x = c * hermQuadForm A x := by
  simp [hermQuadForm_def, Matrix.smul_mulVec, dotProduct_smul]

/-- Constant matrices have zero entrywise frequency derivative. -/
theorem hasMatrixDerivAt_const {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℂ) (ω : ℝ) :
    HasMatrixDerivAt (fun _ => C) 0 ω :=
  fun i j => hasDerivAt_const ω (C i j)

/-- Entrywise derivative of a matrix sum. -/
theorem hasMatrixDerivAt_add {m n : ℕ}
    {A B : ℝ → Matrix (Fin m) (Fin n) ℂ} {A' B' : Matrix (Fin m) (Fin n) ℂ} {ω : ℝ}
    (hA : HasMatrixDerivAt A A' ω) (hB : HasMatrixDerivAt B B' ω) :
    HasMatrixDerivAt (fun t => A t + B t) (A' + B') ω :=
  fun i j => (hA i j).add (hB i j)

private theorem hasMatrixDerivAt_const_add {m n : ℕ}
    (C : Matrix (Fin m) (Fin n) ℂ)
    {M : ℝ → Matrix (Fin m) (Fin n) ℂ} {M' : Matrix (Fin m) (Fin n) ℂ} {ω : ℝ}
    (hM : HasMatrixDerivAt M M' ω) :
    HasMatrixDerivAt (fun t => C + M t) M' ω :=
  fun i j => (hM i j).const_add (C i j)

private theorem hasMatrixDerivAt_const_smul {m n : ℕ}
    (c : ℂ) {M : ℝ → Matrix (Fin m) (Fin n) ℂ} {M' : Matrix (Fin m) (Fin n) ℂ} {ω : ℝ}
    (hM : HasMatrixDerivAt M M' ω) :
    HasMatrixDerivAt (fun t => c • M t) (c • M') ω :=
  fun i j => (hM i j).const_smul c

/-- Uniqueness of the entrywise matrix derivative at a frequency $\omega$. -/
theorem hasMatrixDerivAt_unique {m n : ℕ}
    {M : ℝ → Matrix (Fin m) (Fin n) ℂ} {M₁' M₂' : Matrix (Fin m) (Fin n) ℂ} {ω : ℝ}
    (h₁ : HasMatrixDerivAt M M₁' ω) (h₂ : HasMatrixDerivAt M M₂' ω) :
    M₁' = M₂' := by
  ext i j
  exact (h₁ i j).unique (h₂ i j)

/-- Entrywise derivative of the conjugate transpose of a matrix-valued function. -/
theorem hasMatrixDerivAt_conjTranspose {m n : ℕ}
    {M : ℝ → Matrix (Fin m) (Fin n) ℂ} {M' : Matrix (Fin m) (Fin n) ℂ} {ω : ℝ}
    (hM : HasMatrixDerivAt M M' ω) :
    HasMatrixDerivAt (fun t => (M t)ᴴ) M'ᴴ ω := by
  intro i j
  simpa [Matrix.conjTranspose_apply] using HasDerivAt.star (hM j i)

/-- Product rule for entrywise differentiable matrix-valued functions. -/
theorem hasMatrixDerivAt_mul {m k n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin k) ℂ} {A' : Matrix (Fin m) (Fin k) ℂ}
    {B : ℝ → Matrix (Fin k) (Fin n) ℂ} {B' : Matrix (Fin k) (Fin n) ℂ} {ω : ℝ}
    (hA : HasMatrixDerivAt A A' ω) (hB : HasMatrixDerivAt B B' ω) :
    HasMatrixDerivAt (fun t => A t * B t) (A' * B ω + A ω * B') ω := by
  intro i j
  have hsum : HasDerivAt (fun t => ∑ r : Fin k, A t i r * B t r j)
      (∑ r : Fin k, (A' i r * B ω r j + A ω i r * B' r j)) ω :=
    HasDerivAt.fun_sum fun r _ => (hA i r).mul (hB r j)
  convert hsum using 1
  · ext t
    simp [Matrix.mul_apply]
  · simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

/-- Left multiplication by a constant matrix preserves `HasMatrixDerivAt`. -/
theorem hasMatrixDerivAt_const_mul {m k n : ℕ}
    (C : Matrix (Fin m) (Fin k) ℂ)
    {B : ℝ → Matrix (Fin k) (Fin n) ℂ} {B' : Matrix (Fin k) (Fin n) ℂ} {ω : ℝ}
    (hB : HasMatrixDerivAt B B' ω) :
    HasMatrixDerivAt (fun t => C * B t) (C * B') ω := by
  simpa using hasMatrixDerivAt_mul (hasMatrixDerivAt_const C ω) hB

/-- Right multiplication by a constant matrix preserves `HasMatrixDerivAt`. -/
theorem hasMatrixDerivAt_mul_const {m k n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin k) ℂ} {A' : Matrix (Fin m) (Fin k) ℂ}
    (C : Matrix (Fin k) (Fin n) ℂ) {ω : ℝ}
    (hA : HasMatrixDerivAt A A' ω) :
    HasMatrixDerivAt (fun t => A t * C) (A' * C) ω := by
  simpa using hasMatrixDerivAt_mul hA (hasMatrixDerivAt_const C ω)

private theorem hasDerivAt_hermQuadForm {P : ℕ}
    {M : ℝ → Matrix (Fin P) (Fin P) ℂ} {M' : Matrix (Fin P) (Fin P) ℂ} {ω : ℝ}
    (hM : HasMatrixDerivAt M M' ω) (v : EuclideanSpace ℂ (Fin P)) :
    HasDerivAt (fun t => hermQuadForm (M t) v) (hermQuadForm M' v) ω := by
  have hsum : HasDerivAt
      (fun t => ∑ i : Fin P, ∑ j : Fin P,
        star (WithLp.ofLp v i) * (M t i j * WithLp.ofLp v j))
      (∑ i : Fin P, ∑ j : Fin P,
        star (WithLp.ofLp v i) * (M' i j * WithLp.ofLp v j)) ω :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      ((hM i j).mul_const _).const_mul _
  convert hsum using 1 <;>
    simp [hermQuadForm_def, dotProduct, Matrix.mulVec, Finset.mul_sum]

private theorem hasDerivAt_re_hermQuadForm {P : ℕ}
    {M : ℝ → Matrix (Fin P) (Fin P) ℂ} {M' : Matrix (Fin P) (Fin P) ℂ} {ω : ℝ}
    (hM : HasMatrixDerivAt M M' ω) (v : EuclideanSpace ℂ (Fin P)) :
    HasDerivAt (fun t => (hermQuadForm (M t) v).re) (hermQuadForm M' v).re ω :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt ω (hasDerivAt_hermQuadForm hM v)

/-! ### Second Derivative of Total Efficiency and TARC Q-Factor -/

/-- Second derivative of the ratio
$\eta(\omega) = P_{\mathrm{rad}}(\omega) / P_{\mathrm{in}}(\omega)$
at an extremal point where $P_{\mathrm{rad}}(\omega_0) = P_{\mathrm{in}}(\omega_0) \ne 0$ and
$P_{\mathrm{rad}}'(\omega_0) = P_{\mathrm{in}}'(\omega_0)$:
$$\eta'(\omega_0) = 0, \qquad \eta''(\omega_0) =
\frac{P_{\mathrm{rad}}''(\omega_0) - P_{\mathrm{in}}''(\omega_0)}{P_{\mathrm{in}}(\omega_0)}.$$ -/
theorem hasDerivAt_quotient_second_of_extremum {Prad Pin Prad' Pin' : ℝ → ℝ}
    {Prad'' Pin'' ω₀ : ℝ}
    (hPrad : ∀ᶠ ω in 𝓝 ω₀, HasDerivAt Prad (Prad' ω) ω)
    (hPin : ∀ᶠ ω in 𝓝 ω₀, HasDerivAt Pin (Pin' ω) ω)
    (hPrad' : HasDerivAt Prad' Prad'' ω₀)
    (hPin' : HasDerivAt Pin' Pin'' ω₀)
    (hPin_ne : Pin ω₀ ≠ 0)
    (hval : Prad ω₀ = Pin ω₀)
    (hder : Prad' ω₀ = Pin' ω₀) :
    HasDerivAt (fun ω => Prad ω / Pin ω) 0 ω₀ ∧
      HasDerivAt (deriv (fun ω => Prad ω / Pin ω))
        ((Prad'' - Pin'') / Pin ω₀) ω₀ := by
  have hPin_cont : ContinuousAt Pin ω₀ := hPin.self_of_nhds.continuousAt
  have hPin_nz : ∀ᶠ ω in 𝓝 ω₀, Pin ω ≠ 0 := hPin_cont.eventually_ne hPin_ne
  have hη_deriv : ∀ᶠ ω in 𝓝 ω₀,
      HasDerivAt (fun t => Prad t / Pin t)
        ((Prad' ω * Pin ω - Prad ω * Pin' ω) / Pin ω ^ 2) ω := by
    filter_upwards [hPrad, hPin, hPin_nz] with ω h1 h2 h3
    exact h1.div h2 h3
  have hη₀ : HasDerivAt (fun ω => Prad ω / Pin ω) 0 ω₀ := by
    have h0 := hη_deriv.self_of_nhds
    have hnum : (Prad' ω₀ * Pin ω₀ - Prad ω₀ * Pin' ω₀) / Pin ω₀ ^ 2 = 0 := by
      rw [hval, hder]
      ring
    rwa [hnum] at h0
  refine ⟨hη₀, ?_⟩
  have hev : deriv (fun ω => Prad ω / Pin ω) =ᶠ[𝓝 ω₀]
      fun ω => (Prad' ω * Pin ω - Prad ω * Pin' ω) / Pin ω ^ 2 := by
    filter_upwards [hη_deriv] with ω hω
    exact hω.deriv
  have hnum_deriv : HasDerivAt (fun ω => Prad' ω * Pin ω - Prad ω * Pin' ω)
      ((Prad'' * Pin ω₀ + Prad' ω₀ * Pin' ω₀) -
        (Prad' ω₀ * Pin' ω₀ + Prad ω₀ * Pin'')) ω₀ :=
    (hPrad'.mul hPin.self_of_nhds).sub (hPrad.self_of_nhds.mul hPin')
  have hden_deriv : HasDerivAt (fun ω => Pin ω ^ 2)
      (2 * Pin ω₀ * Pin' ω₀) ω₀ := by
    have hmul : HasDerivAt (fun ω => Pin ω * Pin ω) (Pin' ω₀ * Pin ω₀ + Pin ω₀ * Pin' ω₀) ω₀ :=
      hPin.self_of_nhds.mul hPin.self_of_nhds
    convert hmul using 1
    · ext ω; ring
    · ring
  have hquot := (hnum_deriv.div hden_deriv (pow_ne_zero 2 hPin_ne)).congr_of_eventuallyEq hev
  convert hquot using 1
  rw [hval, hder]
  field_simp [hPin_ne]
  ring

/-- Exact second frequency derivative of total efficiency
$\eta(\omega) = P_{\mathrm{rad}}(\omega) / P_{\mathrm{in}}(\omega)$ for a lossless multiport
antenna with $C^2$ admittance matrix
$\mathbf{y}(\omega) = \mathbf{y}_0(\omega) + \mathrm{i}\mathbf{b}_{\mathrm{L}}(\omega)$:
$$\eta''(\omega_0) = -\frac{1}{2}\frac{\Vert \mathbf{\Lambda}\mathbf{y}'(\omega_0)\mathbf{v}\Vert^2}
{\Vert \mathbf{k}_{\mathrm{i}}(\omega_0)\mathbf{v}\Vert^2} +
\frac{1}{2}\frac{\mathrm{Re}\bigl(\mathbf{v}^{\mathrm{H}}\mathbf{y}''^{\mathrm{H}}
\mathbf{\Lambda}(\mathbf{\Lambda}^{-1} - \mathbf{\Lambda}\mathbf{y}(\omega_0))\mathbf{v}\bigr)}
{\Vert \mathbf{k}_{\mathrm{i}}(\omega_0)\mathbf{v}\Vert^2}.$$ -/
theorem efficiency_second_deriv_full {P : ℕ} {R₀ : Fin P → ℝ} (hR₀ : ∀ p, 0 < R₀ p)
    {y y' : ℝ → Matrix (Fin P) (Fin P) ℂ} {y'' : Matrix (Fin P) (Fin P) ℂ} {ω₀ : ℝ}
    (hy : ∀ᶠ ω in 𝓝 ω₀, HasMatrixDerivAt y (y' ω) ω)
    (hy' : HasMatrixDerivAt y' y'' ω₀)
    (v : EuclideanSpace ℂ (Fin P))
    (hki : applyPortMatrix (incidentWaveMatrix R₀ (y ω₀)) v ≠ 0)
    (h_unit : radiatedPower (y ω₀) v =
      (1 / 2 : ℝ) * ‖applyPortMatrix (incidentWaveMatrix R₀ (y ω₀)) v‖ ^ 2)
    (h_stat : (hermQuadForm (y' ω₀) v).re =
      (hermQuadForm
        (((1 / 2 : ℂ) • (diagSqrtMatrix R₀ * y' ω₀))ᴴ * incidentWaveMatrix R₀ (y ω₀) +
          (incidentWaveMatrix R₀ (y ω₀))ᴴ * ((1 / 2 : ℂ) • (diagSqrtMatrix R₀ * y' ω₀)))
        v).re) :
    let Prad := fun ω => radiatedPower (y ω) v
    let Pin := fun ω => (1 / 2 : ℝ) * ‖applyPortMatrix (incidentWaveMatrix R₀ (y ω)) v‖ ^ 2
    let η := fun ω => Prad ω / Pin ω
    HasDerivAt η 0 ω₀ ∧
      HasDerivAt (deriv η)
        (-(1 / 2 : ℝ) *
            (‖applyPortMatrix (diagSqrtMatrix R₀ * y' ω₀) v‖ ^ 2 /
              ‖applyPortMatrix (incidentWaveMatrix R₀ (y ω₀)) v‖ ^ 2) +
          (1 / 2 : ℝ) *
            ((hermQuadForm
                (y''ᴴ * diagSqrtMatrix R₀ *
                  (diagInvSqrtMatrix R₀ - diagSqrtMatrix R₀ * y ω₀)) v).re /
              ‖applyPortMatrix (incidentWaveMatrix R₀ (y ω₀)) v‖ ^ 2)) ω₀ := by
  intro Prad Pin η
  let Λ := diagSqrtMatrix R₀
  let Λinv := diagInvSqrtMatrix R₀
  let ki := fun ω => incidentWaveMatrix R₀ (y ω)
  let ki' := fun ω => ((1 / 2 : ℂ)) • (Λ * y' ω)
  let ki'' := ((1 / 2 : ℂ)) • (Λ * y'')
  have hΛ_herm : Λᴴ = Λ := by
    dsimp only [Λ]
    rw [diagSqrtMatrix_def, Matrix.diagonal_conjTranspose]
    ext i j
    simp [Matrix.diagonal_apply]
  have hΛ_mul_inv : Λ * Λinv = 1 := by
    dsimp only [Λ, Λinv]
    rw [diagSqrtMatrix_def, diagInvSqrtMatrix_def, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h
      have hne : Real.sqrt (R₀ i) ≠ 0 := (Real.sqrt_pos.mpr (hR₀ i)).ne'
      exact_mod_cast mul_inv_cancel₀ hne
    · rfl
  have hki_deriv : ∀ᶠ ω in 𝓝 ω₀, HasMatrixDerivAt ki (ki' ω) ω := by
    filter_upwards [hy] with ω hω
    have h1 : HasMatrixDerivAt (fun t => Λinv + Λ * y t) (Λ * y' ω) ω :=
      hasMatrixDerivAt_const_add Λinv (hasMatrixDerivAt_const_mul Λ hω)
    exact hasMatrixDerivAt_const_smul ((1 / 2 : ℂ)) h1
  have hki'_deriv : HasMatrixDerivAt ki' ki'' ω₀ :=
    hasMatrixDerivAt_const_smul ((1 / 2 : ℂ)) (hasMatrixDerivAt_const_mul Λ hy')
  let M_Pin := fun ω => (ki ω)ᴴ * ki ω
  let M_Pin' := fun ω => (ki' ω)ᴴ * ki ω + (ki ω)ᴴ * ki' ω
  let M_Pin'' := ki''ᴴ * ki ω₀ + (ki' ω₀)ᴴ * ki' ω₀ + (ki' ω₀)ᴴ * ki' ω₀ + (ki ω₀)ᴴ * ki''
  have hMPin_deriv : ∀ᶠ ω in 𝓝 ω₀, HasMatrixDerivAt M_Pin (M_Pin' ω) ω := by
    filter_upwards [hki_deriv] with ω hω
    exact hasMatrixDerivAt_mul (hasMatrixDerivAt_conjTranspose hω) hω
  have hMPin'_deriv : HasMatrixDerivAt M_Pin' M_Pin'' ω₀ := by
    have h1 := hasMatrixDerivAt_mul
      (hasMatrixDerivAt_conjTranspose hki'_deriv) hki_deriv.self_of_nhds
    have h2 := hasMatrixDerivAt_mul
      (hasMatrixDerivAt_conjTranspose hki_deriv.self_of_nhds) hki'_deriv
    simpa [M_Pin', M_Pin'', add_assoc] using hasMatrixDerivAt_add h1 h2
  let Prad' := fun ω => (1 / 2 : ℝ) * (hermQuadForm (y' ω) v).re
  let Pin' := fun ω => (1 / 2 : ℝ) * (hermQuadForm (M_Pin' ω) v).re
  let Prad'' := (1 / 2 : ℝ) * (hermQuadForm y'' v).re
  let Pin'' := (1 / 2 : ℝ) * (hermQuadForm M_Pin'' v).re
  have hPrad_ev : ∀ᶠ ω in 𝓝 ω₀, HasDerivAt Prad (Prad' ω) ω := by
    filter_upwards [hy] with ω hω
    simpa [Prad, Prad', radiatedPower_def] using
      (hasDerivAt_re_hermQuadForm hω v).const_mul (1 / 2 : ℝ)
  have hPin_ev : ∀ᶠ ω in 𝓝 ω₀, HasDerivAt Pin (Pin' ω) ω := by
    filter_upwards [hMPin_deriv] with ω hω
    have heq : Pin = fun t => (1 / 2 : ℝ) * (hermQuadForm (M_Pin t) v).re := by
      ext t
      simp [Pin, M_Pin, ki, norm_sq_applyPortMatrix]
    rw [heq]
    simpa [Pin'] using (hasDerivAt_re_hermQuadForm hω v).const_mul (1 / 2 : ℝ)
  have hPrad'_at : HasDerivAt Prad' Prad'' ω₀ := by
    simpa [Prad', Prad''] using (hasDerivAt_re_hermQuadForm hy' v).const_mul (1 / 2 : ℝ)
  have hPin'_at : HasDerivAt Pin' Pin'' ω₀ := by
    simpa [Pin', Pin''] using (hasDerivAt_re_hermQuadForm hMPin'_deriv v).const_mul (1 / 2 : ℝ)
  have ha_pos : 0 < ‖applyPortMatrix (incidentWaveMatrix R₀ (y ω₀)) v‖ :=
    norm_pos_iff.mpr hki
  have hPin_ne : Pin ω₀ ≠ 0 := by
    dsimp only [Pin]
    positivity
  have hq := hasDerivAt_quotient_second_of_extremum hPrad_ev hPin_ev hPrad'_at hPin'_at
    hPin_ne h_unit
    (by simpa [Prad', Pin', M_Pin', ki, ki', Λ] using congrArg ((1 / 2 : ℝ) * ·) h_stat)
  refine ⟨hq.1, ?_⟩
  convert hq.2 using 1
  have hM_expand : M_Pin'' =
      ((1 / 2 : ℂ)) • ((y' ω₀)ᴴ * Λᴴ * Λ * y' ω₀) +
        ((1 / 2 : ℂ)) • (y''ᴴ * Λᴴ * ki ω₀ + (ki ω₀)ᴴ * Λ * y'') := by
    simp only [M_Pin'', ki', ki'', Matrix.conjTranspose_smul, star_div₀, star_one, star_ofNat,
      Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h14 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
    rw [h14]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
    ring
  have hquad_M : (hermQuadForm M_Pin'' v).re =
      (1 / 2 : ℝ) * ‖applyPortMatrix (Λ * y' ω₀) v‖ ^ 2 +
        (1 / 2 : ℝ) * (hermQuadForm (y''ᴴ * Λ * ki ω₀ + (ki ω₀)ᴴ * Λ * y'') v).re := by
    rw [hM_expand, hermQuadForm_add_mat, Complex.add_re,
      hermQuadForm_smul_mat, hermQuadForm_smul_mat]
    have hhalf_re : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
    have hhalf_im : ((1 / 2 : ℂ)).im = 0 := by norm_num
    have hterm1 : (((1 / 2 : ℂ)) * hermQuadForm ((y' ω₀)ᴴ * Λᴴ * Λ * y' ω₀) v).re =
        (1 / 2 : ℝ) * ‖applyPortMatrix (Λ * y' ω₀) v‖ ^ 2 := by
      rw [norm_sq_applyPortMatrix, Matrix.conjTranspose_mul]
      simp only [Complex.mul_re, hhalf_re, hhalf_im, zero_mul, sub_zero, Matrix.mul_assoc]
    rw [hterm1, hΛ_herm]
    simp only [Complex.mul_re, hhalf_re, hhalf_im, zero_mul, sub_zero]
  have hki_expand : y''ᴴ * Λ * ki ω₀ + (ki ω₀)ᴴ * Λ * y'' =
      ((1 / 2 : ℂ)) • (y''ᴴ + y'') +
        ((1 / 2 : ℂ)) • (y''ᴴ * Λ * Λ * y ω₀ + (y ω₀)ᴴ * Λ * Λ * y'') := by
    have hki0 : ki ω₀ = ((1 / 2 : ℂ)) • (Λinv + Λ * y ω₀) := rfl
    rw [hki0]
    simp only [Matrix.conjTranspose_smul, star_div₀, star_one, star_ofNat,
      Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hΛ_herm,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    have hΛinv_herm : Λinvᴴ = Λinv := by
      dsimp only [Λinv]
      rw [diagInvSqrtMatrix_def, Matrix.diagonal_conjTranspose]
      ext i j
      simp [Matrix.diagonal_apply]
    have hinv_mul_Λ : Λinv * Λ = 1 := by
      dsimp only [Λinv, Λ]
      rw [diagInvSqrtMatrix_def, diagSqrtMatrix_def, Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · subst h
        have hne : Real.sqrt (R₀ i) ≠ 0 := (Real.sqrt_pos.mpr (hR₀ i)).ne'
        exact_mod_cast inv_mul_cancel₀ hne
      · rfl
    rw [hΛinv_herm]
    ext i j
    have h1 : (y''ᴴ * Λ * Λinv) i j = y''ᴴ i j := by
      rw [Matrix.mul_assoc, hΛ_mul_inv, Matrix.mul_one]
    have h2 : (Λinv * Λ * y'') i j = y'' i j := by
      rw [hinv_mul_Λ, Matrix.one_mul]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← Matrix.mul_assoc, h1, h2]
    ring
  have hconj_symm : (hermQuadForm ((y ω₀)ᴴ * Λ * Λ * y'') v).re =
      (hermQuadForm (y''ᴴ * Λ * Λ * y ω₀) v).re := by
    have hstar : star (hermQuadForm (y''ᴴ * Λ * Λ * y ω₀) v) =
        hermQuadForm ((y ω₀)ᴴ * Λ * Λ * y'') v := by
      rw [star_hermQuadForm]
      congr 1
      simp [Matrix.conjTranspose_mul, hΛ_herm, Matrix.mul_assoc]
    simpa [Complex.conj_re] using (congrArg Complex.re hstar).symm
  have hconj_y'' : (hermQuadForm y''ᴴ v).re = (hermQuadForm y'' v).re := by
    have hstar := congrArg Complex.re (star_hermQuadForm y'' v)
    simpa [Complex.conj_re] using hstar.symm
  have hcross : (hermQuadForm (y''ᴴ * Λ * ki ω₀ + (ki ω₀)ᴴ * Λ * y'') v).re =
      (hermQuadForm y'' v).re + (hermQuadForm (y''ᴴ * Λ * Λ * y ω₀) v).re := by
    rw [hki_expand, hermQuadForm_add_mat, Complex.add_re,
      hermQuadForm_smul_mat, hermQuadForm_smul_mat,
      hermQuadForm_add_mat, hermQuadForm_add_mat]
    have hhalf_re : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
    have hhalf_im : ((1 / 2 : ℂ)).im = 0 := by norm_num
    simp only [Complex.mul_re, Complex.add_re, hhalf_re, hhalf_im, zero_mul, sub_zero,
      hconj_y'', hconj_symm]
    ring
  have hrhs_cross : (hermQuadForm (y''ᴴ * Λ * (Λinv - Λ * y ω₀)) v).re =
      (hermQuadForm y'' v).re - (hermQuadForm (y''ᴴ * Λ * Λ * y ω₀) v).re := by
    have hmat : y''ᴴ * Λ * (Λinv - Λ * y ω₀) = y''ᴴ - y''ᴴ * Λ * Λ * y ω₀ := by
      rw [Matrix.mul_sub, Matrix.mul_assoc y''ᴴ Λ Λinv, hΛ_mul_inv, Matrix.mul_one]
      simp [Matrix.mul_assoc]
    rw [hmat, hermQuadForm_sub_mat, Complex.sub_re, hconj_y'']
  dsimp only [Prad'', Pin'', Pin, ki]
  rw [hquad_M, hcross, hrhs_cross]
  have ha_ne : ‖applyPortMatrix (incidentWaveMatrix R₀ (y ω₀)) v‖ ≠ 0 := ha_pos.ne'
  field_simp [ha_ne]
  ring

/-- When the lossless multiport antenna is matched at $\omega_0$
($\mathbf{k}_{\mathrm{r}}(\omega_0)\mathbf{v} = \mathbf{0}$), the total efficiency
$\eta(\omega) = P_{\mathrm{rad}}(\omega) / P_{\mathrm{in}}(\omega)$ automatically satisfies
$\eta(\omega_0) = 1$, $\eta'(\omega_0) = 0$, and
$$\sqrt{-\frac{\omega_0^2}{2}\eta''(\omega_0)} = Q_{\Gamma^{\mathrm{t}}}.$$ -/
theorem tarcQFactor_eq_sqrt_neg_second_deriv {P : ℕ} {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    {R₀ : Fin P → ℝ} (hR₀ : ∀ p, 0 < R₀ p)
    {y y' : ℝ → Matrix (Fin P) (Fin P) ℂ} {y'' : Matrix (Fin P) (Fin P) ℂ}
    (hy : ∀ᶠ ω in 𝓝 ω₀, HasMatrixDerivAt y (y' ω) ω)
    (hy' : HasMatrixDerivAt y' y'' ω₀)
    (v : EuclideanSpace ℂ (Fin P))
    (hki : applyPortMatrix (incidentWaveMatrix R₀ (y ω₀)) v ≠ 0)
    (hmatched : applyPortMatrix (reflectedWaveMatrix R₀ (y ω₀)) v = 0) :
    let Prad := fun ω => radiatedPower (y ω) v
    let Pin := fun ω => (1 / 2 : ℝ) * ‖applyPortMatrix (incidentWaveMatrix R₀ (y ω)) v‖ ^ 2
    let η := fun ω => Prad ω / Pin ω
    η ω₀ = 1 ∧ deriv η ω₀ = 0 ∧
      Real.sqrt (-(ω₀ ^ 2 / 2) * deriv (deriv η) ω₀) =
        tarcQFactor ω₀ R₀ (y ω₀) (y' ω₀) v := by
  intro Prad Pin η
  have hbal₀ := norm_sq_incident_sub_reflected hR₀ (y ω₀) v
  rw [hmatched, norm_zero] at hbal₀
  have h_unit : radiatedPower (y ω₀) v =
      (1 / 2 : ℝ) * ‖applyPortMatrix (incidentWaveMatrix R₀ (y ω₀)) v‖ ^ 2 := by
    rw [radiatedPower_def]
    linarith
  have ha_ne : ‖applyPortMatrix (incidentWaveMatrix R₀ (y ω₀)) v‖ ≠ 0 :=
    (norm_pos_iff.mpr hki).ne'
  have hη₀ : η ω₀ = 1 := by
    dsimp only [η, Prad, Pin]
    rw [h_unit]
    have hPin_ne : (1 / 2 : ℝ) * ‖applyPortMatrix (incidentWaveMatrix R₀ (y ω₀)) v‖ ^ 2 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 ha_ne)
    exact div_self hPin_ne
  let kr := fun ω => reflectedWaveMatrix R₀ (y ω)
  let kr' := -((1 / 2 : ℂ)) • (diagSqrtMatrix R₀ * y' ω₀)
  have hkr_deriv : HasMatrixDerivAt kr kr' ω₀ := by
    have h1 : HasMatrixDerivAt (fun t => (-1 : ℂ) • (diagSqrtMatrix R₀ * y t))
        ((-1 : ℂ) • (diagSqrtMatrix R₀ * y' ω₀)) ω₀ :=
      hasMatrixDerivAt_const_smul (-1 : ℂ)
        (hasMatrixDerivAt_const_mul (diagSqrtMatrix R₀) hy.self_of_nhds)
    have h2 : HasMatrixDerivAt
        (fun t => diagInvSqrtMatrix R₀ + (-1 : ℂ) • (diagSqrtMatrix R₀ * y t))
        ((-1 : ℂ) • (diagSqrtMatrix R₀ * y' ω₀)) ω₀ :=
      hasMatrixDerivAt_const_add (diagInvSqrtMatrix R₀) h1
    have h3 := hasMatrixDerivAt_const_smul ((1 / 2 : ℂ)) h2
    intro i j
    convert h3 i j using 1
    · ext t
      simp only [kr, reflectedWaveMatrix_def, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.add_apply, smul_eq_mul]
      ring
    · simp only [kr', Matrix.smul_apply, smul_eq_mul]
      ring
  have hMkr_deriv : HasMatrixDerivAt (fun ω => (kr ω)ᴴ * kr ω)
      (kr'ᴴ * kr ω₀ + (kr ω₀)ᴴ * kr') ω₀ :=
    hasMatrixDerivAt_mul (hasMatrixDerivAt_conjTranspose hkr_deriv) hkr_deriv
  have hkr_quad_deriv : HasDerivAt
      (fun ω => ‖applyPortMatrix (kr ω) v‖ ^ 2)
      (hermQuadForm (kr'ᴴ * kr ω₀ + (kr ω₀)ᴴ * kr') v).re ω₀ := by
    have heq : (fun ω => ‖applyPortMatrix (kr ω) v‖ ^ 2) =
        fun ω => (hermQuadForm ((kr ω)ᴴ * kr ω) v).re := by
      ext ω
      exact norm_sq_applyPortMatrix (kr ω) v
    rw [heq]
    exact hasDerivAt_re_hermQuadForm hMkr_deriv v
  have hkr₀_vec : kr ω₀ *ᵥ WithLp.ofLp v = 0 := by
    have h0 := congrArg WithLp.ofLp hmatched
    simpa [kr, applyPortMatrix_def] using h0
  have hkr_quad_zero : (hermQuadForm (kr'ᴴ * kr ω₀ + (kr ω₀)ᴴ * kr') v).re = 0 := by
    rw [hermQuadForm_add_mat, Complex.add_re]
    have h1 : hermQuadForm (kr'ᴴ * kr ω₀) v = 0 := by
      rw [hermQuadForm_def, ← Matrix.mulVec_mulVec, hkr₀_vec, Matrix.mulVec_zero, dotProduct_zero]
    have h2 : hermQuadForm ((kr ω₀)ᴴ * kr') v = 0 := by
      have hstar : star (hermQuadForm (kr'ᴴ * kr ω₀) v) = hermQuadForm ((kr ω₀)ᴴ * kr') v := by
        rw [star_hermQuadForm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [← hstar, h1, star_zero]
    rw [h1, h2]
    simp
  let ki := fun ω => incidentWaveMatrix R₀ (y ω)
  let ki' := ((1 / 2 : ℂ)) • (diagSqrtMatrix R₀ * y' ω₀)
  have hki_deriv : HasMatrixDerivAt ki ki' ω₀ :=
    hasMatrixDerivAt_const_smul ((1 / 2 : ℂ))
      (hasMatrixDerivAt_const_add (diagInvSqrtMatrix R₀)
        (hasMatrixDerivAt_const_mul (diagSqrtMatrix R₀) hy.self_of_nhds))
  have hMki_deriv : HasMatrixDerivAt (fun ω => (ki ω)ᴴ * ki ω)
      (ki'ᴴ * ki ω₀ + (ki ω₀)ᴴ * ki') ω₀ :=
    hasMatrixDerivAt_mul (hasMatrixDerivAt_conjTranspose hki_deriv) hki_deriv
  have hki_quad_deriv : HasDerivAt
      (fun ω => ‖applyPortMatrix (ki ω) v‖ ^ 2)
      (hermQuadForm (ki'ᴴ * ki ω₀ + (ki ω₀)ᴴ * ki') v).re ω₀ := by
    have heq : (fun ω => ‖applyPortMatrix (ki ω) v‖ ^ 2) =
        fun ω => (hermQuadForm ((ki ω)ᴴ * ki ω) v).re := by
      ext ω
      exact norm_sq_applyPortMatrix (ki ω) v
    rw [heq]
    exact hasDerivAt_re_hermQuadForm hMki_deriv v
  have h_stat : (hermQuadForm (y' ω₀) v).re =
      (hermQuadForm (ki'ᴴ * ki ω₀ + (ki ω₀)ᴴ * ki') v).re := by
    have hdiff_deriv := hki_quad_deriv.sub hkr_quad_deriv
    rw [hkr_quad_zero, sub_zero] at hdiff_deriv
    have hy_deriv : HasDerivAt (fun ω => (hermQuadForm (y ω) v).re)
        (hermQuadForm (y' ω₀) v).re ω₀ :=
      hasDerivAt_re_hermQuadForm hy.self_of_nhds v
    have heq_fn : (fun ω => (hermQuadForm (y ω) v).re) =
        fun ω => ‖applyPortMatrix (ki ω) v‖ ^ 2 - ‖applyPortMatrix (kr ω) v‖ ^ 2 := by
      ext ω
      exact (norm_sq_incident_sub_reflected hR₀ (y ω) v).symm
    rw [heq_fn] at hy_deriv
    exact hy_deriv.unique hdiff_deriv
  have hfull := efficiency_second_deriv_full hR₀ hy hy' v hki h_unit h_stat
  have hkr_vec : (diagInvSqrtMatrix R₀ - diagSqrtMatrix R₀ * y ω₀) *ᵥ WithLp.ofLp v = 0 := by
    have h0 := congrArg WithLp.ofLp hmatched
    rw [applyPortMatrix_def, WithLp.ofLp_toLp, reflectedWaveMatrix_def,
      Matrix.smul_mulVec] at h0
    exact (smul_eq_zero.mp h0).resolve_left (by norm_num)
  have hvanish : hermQuadForm
      (y''ᴴ * diagSqrtMatrix R₀ * (diagInvSqrtMatrix R₀ - diagSqrtMatrix R₀ * y ω₀)) v = 0 := by
    rw [hermQuadForm_def, ← Matrix.mulVec_mulVec, hkr_vec, Matrix.mulVec_zero, dotProduct_zero]
  have hη'' : deriv (deriv η) ω₀ =
      -(1 / 2 : ℝ) *
        (‖applyPortMatrix (diagSqrtMatrix R₀ * y' ω₀) v‖ ^ 2 /
          ‖applyPortMatrix (incidentWaveMatrix R₀ (y ω₀)) v‖ ^ 2) := by
    rw [hfull.2.deriv, hvanish]
    simp
  refine ⟨hη₀, hfull.1.deriv, ?_⟩
  rw [hη'', tarcQFactor_def]
  have hsq : -(ω₀ ^ 2 / 2) *
      (-(1 / 2 : ℝ) *
        (‖applyPortMatrix (diagSqrtMatrix R₀ * y' ω₀) v‖ ^ 2 /
          ‖applyPortMatrix (incidentWaveMatrix R₀ (y ω₀)) v‖ ^ 2)) =
      ((ω₀ / 2) *
        (‖applyPortMatrix (diagSqrtMatrix R₀ * y' ω₀) v‖ /
          ‖applyPortMatrix (incidentWaveMatrix R₀ (y ω₀)) v‖)) ^ 2 := by
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]

end Papers.arxiv_2605_12564
