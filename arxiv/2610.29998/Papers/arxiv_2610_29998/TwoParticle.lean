module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Generalized
   Coordinate Bethe Ansatz and Quantum Integrability of the Time-Dependent Massive Thirring
   Model", arXiv:2610.29998 (v1), https://arxiv.org/abs/2610.29998v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29998.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Two-Particle Coordinate Bethe Ansatz, S-Matrix, and Periodic Transport

Formalization of Sections 3.3.1--3.3.6 of Parameshwar R. Pasnoori, *Generalized Coordinate Bethe
Ansatz and Quantum Integrability of the Time-Dependent Massive Thirring Model*
(`arXiv:2610.29998v1`): the two-particle coordinate Bethe-ansatz wavefunction, off-coincidence
Bergknoff--Thacker contact jump and scalar S-matrix, periodic rapidity-lattice transport,
finite-cutoff and analytically damped ($\mathrm{Re}\, z > 0$) seam invariance, and discrete zero
curvature.

## Main declarations

* `Papers.arxiv_2610_29998.twoParticlePsi`: two-particle antisymmetrized coordinate Bethe
  ansatz wavefunction built from `hatSpinor` and `heaviside`.
* `Papers.arxiv_2610_29998.SatisfiesTwoParticleFreeDirac`: off-coincidence two-particle free
  Dirac Schrödinger PDE $\mathrm{i}\partial_t \Psi = (h_1 + h_2)\Psi$.
* `Papers.arxiv_2610_29998.coincX`, `Papers.arxiv_2610_29998.coincY`,
  `Papers.arxiv_2610_29998.coincW`, `Papers.arxiv_2610_29998.coincD`,
  `Papers.arxiv_2610_29998.psiRLMinus`, `Papers.arxiv_2610_29998.psiRLPlus`: coincidence
  spinor bilinears and left/right side limits of $\Psi^{RL}$ at $x_1 = x_2$.
* `Papers.arxiv_2610_29998.contactJump_iff_eq_scalarSMatrix`: equivalence between the symmetric
  Bergknoff--Thacker jump condition and $A_{21} = S_\mu(\beta_1 - \beta_2) A_{12}$.
* `Papers.arxiv_2610_29998.twoParticlePsi_sum_Icc_fst`,
  `Papers.arxiv_2610_29998.twoParticlePsi_sum_Icc_snd`,
  `Papers.arxiv_2610_29998.dampedTwoParticlePsi`,
  `Papers.arxiv_2610_29998.dampedTwoParticlePsi_lattice_summable`,
  `Papers.arxiv_2610_29998.dampedTwoParticlePsi_lattice_tsum_fst`,
  `Papers.arxiv_2610_29998.dampedTwoParticlePsi_lattice_tsum_snd`: finite-cutoff and
  analytically damped ($\mathrm{Re}\, z > 0$) two-particle rapidity-lattice seam invariance.
* `Papers.arxiv_2610_29998.twoTransportK1`, `Papers.arxiv_2610_29998.twoTransportK2`,
  `Papers.arxiv_2610_29998.twoTransport_flatness`: two-particle periodic transport weights and
  discrete zero-curvature condition.

## Source correspondence

Formalizes `NewversionMT_JHEP.tex` (`arXiv:2610.29998v1`),
Sections 3.3.1--3.3.6:
* `\label{eq:twoansatz}`, `\label{eq:twopiecewise}`: `twoParticlePsi`, `twoParticlePsi_lt`,
  `twoParticlePsi_gt`, `twoParticlePsi_antisymm`, `twoParticlePsi_satisfiesFreeDirac_lt`,
  `twoParticlePsi_satisfiesFreeDirac_gt`.
* `\label{eq:WD}`--`\label{eq:A21}`: `coincX`, `coincY`, `coincW`, `coincD`, `psiRLMinus`,
  `psiRLPlus`, `tendsto_twoParticlePsi_RL_nhdsWithin_Iio`,
  `tendsto_twoParticlePsi_RL_nhdsWithin_Ioi`, `coincW_div_coincD`,
  `contactJump_iff_eq_scalarSMatrix`.
* `\label{eq:windingtwo}`--`\label{eq:twoflatness}`: `twoParticlePsi_winding_fst`,
  `twoParticlePsi_winding_snd`, `twoParticlePsi_sum_Icc_fst`,
  `twoParticlePsi_sum_Icc_snd`, `dampedTwoParticlePsi`,
  `dampedTwoParticlePsi_lattice_summable`, `dampedTwoParticlePsi_lattice_tsum_fst`,
  `dampedTwoParticlePsi_lattice_tsum_snd`, `twoTransport_Ashift1`, `twoTransport_Ashift2`,
  `twoTransportK1`, `twoTransportK2`, `twoTransport_flatness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_29998

/-! ### Local One-Particle Spinor Calculus and Winding Helpers -/

private lemma hatSpinor_winding_aux (m₀ κ L β x t : ℝ) (c : SpinorComp) :
    hatSpinor m₀ κ β (x + L) t c = hatSpinor m₀ κ (β - rapidityStep κ L) x t c := by
  have harg : β - κ * (x + L) = (β - rapidityStep κ L) - κ * x := by
    rw [rapidityStep_def]; ring
  have hargC : (β : ℂ) - (κ : ℂ) * ((x + L : ℝ) : ℂ) =
      ((β - rapidityStep κ L : ℝ) : ℂ) - (κ : ℂ) * (x : ℂ) := by
    rw [rapidityStep_def]; push_cast; ring
  cases c
  · rw [hatSpinor_apply_R, hatSpinor_apply_R, harg, hargC]
  · rw [hatSpinor_apply_L, hatSpinor_apply_L, harg, hargC]

private lemma continuous_hatSpinor_x (m₀ κ β t : ℝ) (c : SpinorComp) :
    Continuous (fun x ↦ hatSpinor m₀ κ β x t c) := by
  have hlin : Continuous (fun x : ℝ ↦ ((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) := by fun_prop
  have hcosh : Continuous (fun x : ℝ ↦
      -(Complex.I / (κ : ℂ)) * (expMass m₀ κ t : ℂ) * (Real.cosh (β - κ * x) : ℂ)) := by
    fun_prop
  cases c
  · simp only [hatSpinor_apply_R]
    exact (continuous_const.mul (Complex.continuous_exp.comp hlin)).mul
      (Complex.continuous_exp.comp hcosh)
  · simp only [hatSpinor_apply_L]
    have hlinNeg : Continuous (fun x : ℝ ↦ -((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) := by fun_prop
    exact (continuous_const.mul (Complex.continuous_exp.comp hlinNeg)).mul
      (Complex.continuous_exp.comp hcosh)

private lemma hasDerivAt_hatSpinor_phase_x {m₀ κ : ℝ} (hκ : κ ≠ 0) (β x t : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ Complex.exp (-(Complex.I / (κ : ℂ)) * (expMass m₀ κ t : ℂ) *
        (Real.cosh (β - κ * y) : ℂ)))
      (Complex.I * (expMass m₀ κ t : ℂ) * (Real.sinh (β - κ * x) : ℂ) *
        Complex.exp (-(Complex.I / (κ : ℂ)) * (expMass m₀ κ t : ℂ) *
          (Real.cosh (β - κ * x) : ℂ))) x := by
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hu : HasDerivAt (fun y : ℝ ↦ β - κ * y) (-κ) x := by
    simpa using ((hasDerivAt_id x).const_mul κ).const_sub β
  have hcosh := hu.cosh
  have hexpArg : HasDerivAt
      (fun y : ℝ ↦ -(Complex.I / (κ : ℂ)) * (expMass m₀ κ t : ℂ) *
        (Real.cosh (β - κ * y) : ℂ))
      (-(Complex.I / (κ : ℂ)) * (expMass m₀ κ t : ℂ) *
        ((Real.sinh (β - κ * x) * (-κ) : ℝ) : ℂ)) x :=
    hcosh.ofReal_comp.const_mul _
  convert hexpArg.cexp using 1
  push_cast
  field_simp [hκC]

private lemma hasDerivAt_hatSpinor_x {m₀ κ : ℝ} (hκ : κ ≠ 0) (β x t : ℝ) (c : SpinorComp) :
    HasDerivAt (fun y ↦ hatSpinor m₀ κ β y t c)
      ((match c with
        | .R => -(κ : ℂ) / 2 + Complex.I * (expMass m₀ κ t : ℂ) *
            (Real.sinh (β - κ * x) : ℂ)
        | .L => (κ : ℂ) / 2 + Complex.I * (expMass m₀ κ t : ℂ) *
            (Real.sinh (β - κ * x) : ℂ)) * hatSpinor m₀ κ β x t c) x := by
  have hQ := hasDerivAt_hatSpinor_phase_x (m₀ := m₀) hκ β x t
  have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have huC : HasDerivAt (fun y : ℝ ↦ ((β : ℂ) - (κ : ℂ) * (y : ℂ)) / 2) (-(κ : ℂ) / 2) x := by
    convert ((h1.const_mul (κ : ℂ)).const_sub (β : ℂ)).div_const (2 : ℂ) using 1; ring
  cases c
  · simp only [hatSpinor_apply_R]
    convert (huC.cexp.const_mul (Complex.exp ((κ : ℂ) * (t : ℂ) / 2))).mul hQ using 1; ring
  · simp only [hatSpinor_apply_L]
    have huNeg : HasDerivAt (fun y : ℝ ↦ -((β : ℂ) - (κ : ℂ) * (y : ℂ)) / 2)
        ((κ : ℂ) / 2) x := by
      convert ((h1.const_mul (κ : ℂ)).sub_const (β : ℂ)).div_const (2 : ℂ) using 1
      · funext y; ring
      · ring
    convert (huNeg.cexp.const_mul (-Complex.I * Complex.exp ((κ : ℂ) * (t : ℂ) / 2))).mul hQ
      using 1
    ring

private lemma hasDerivAt_hatSpinor_t {m₀ κ : ℝ} (hκ : κ ≠ 0) (β x t : ℝ) (c : SpinorComp) :
    HasDerivAt (fun s ↦ hatSpinor m₀ κ β x s c)
      (((κ : ℂ) / 2 - Complex.I * (expMass m₀ κ t : ℂ) * (Real.cosh (β - κ * x) : ℂ)) *
        hatSpinor m₀ κ β x t c) t := by
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hEt : HasDerivAt (fun s : ℝ ↦ Complex.exp ((κ : ℂ) * (s : ℂ) / 2))
      (((κ : ℂ) / 2) * Complex.exp ((κ : ℂ) * (t : ℂ) / 2)) t := by
    convert ((h1.const_mul (κ : ℂ)).div_const (2 : ℂ)).cexp using 1; ring
  have hmb : HasDerivAt (fun s : ℝ ↦ expMass m₀ κ s) (κ * expMass m₀ κ t) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ κ * s) κ t := by
      simpa using (hasDerivAt_id t).const_mul κ
    convert hlin.exp.const_mul m₀ using 1
    · funext s; rw [expMass_def]
    · rw [expMass_def]; ring
  have hQ := ((hmb.ofReal_comp.const_mul (-(Complex.I / (κ : ℂ)))).mul_const
    (Real.cosh (β - κ * x) : ℂ)).cexp
  cases c
  · simp only [hatSpinor_apply_R]
    let Cx : ℂ := Complex.exp (((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2)
    convert (hEt.mul_const Cx).mul hQ using 1
    dsimp only [Cx]; push_cast; field_simp [hκC]; ring
  · simp only [hatSpinor_apply_L]
    let Cx : ℂ := Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2)
    convert ((hEt.const_mul (-Complex.I)).mul_const Cx).mul hQ using 1
    dsimp only [Cx]; push_cast; field_simp [hκC]; ring

private lemma hatSpinor_dirac_matrix {m₀ κ : ℝ} (hκ : κ ≠ 0) (β x t : ℝ) (c : SpinorComp) :
    Complex.I * deriv (fun s ↦ hatSpinor m₀ κ β x s c) t =
      match c with
      | .R => -Complex.I * deriv (fun y ↦ hatSpinor m₀ κ β y t .R) x +
          Complex.I * (expMass m₀ κ t : ℂ) * hatSpinor m₀ κ β x t .L
      | .L => Complex.I * deriv (fun y ↦ hatSpinor m₀ κ β y t .L) x -
          Complex.I * (expMass m₀ κ t : ℂ) * hatSpinor m₀ κ β x t .R := by
  let E : ℂ := Complex.exp ((κ : ℂ) * (t : ℂ) / 2)
  let Q : ℂ := Complex.exp (-(Complex.I / (κ : ℂ)) * (expMass m₀ κ t : ℂ) *
    (Real.cosh (β - κ * x) : ℂ))
  rw [(hasDerivAt_hatSpinor_t hκ β x t c).deriv]
  cases c
  · rw [(hasDerivAt_hatSpinor_x hκ β x t .R).deriv, hatSpinor_apply_R, hatSpinor_apply_L]
    have hsc : (Real.cosh (β - κ * x) : ℂ) - (Real.sinh (β - κ * x) : ℂ) =
        Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ))) := by
      rw [← Complex.ofReal_sub, Real.cosh_sub_sinh, Complex.ofReal_exp]; push_cast; ring
    have hexp : Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ))) *
        Complex.exp (((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) =
        Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) := by
      rw [← Complex.exp_add]; congr 1; ring
    apply sub_eq_zero.mp
    have hsp : Complex.I * (((κ : ℂ) / 2 - Complex.I * (expMass m₀ κ t : ℂ) *
          (Real.cosh (β - κ * x) : ℂ)) * (E * Complex.exp (((β : ℂ) - (κ : ℂ) *
            (x : ℂ)) / 2) * Q)) - (-Complex.I * ((-(κ : ℂ) / 2 + Complex.I *
          (expMass m₀ κ t : ℂ) * (Real.sinh (β - κ * x) : ℂ)) * (E * Complex.exp (((β : ℂ) -
            (κ : ℂ) * (x : ℂ)) / 2) * Q)) + Complex.I * (expMass m₀ κ t : ℂ) * (-Complex.I *
          E * Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) * Q)) =
        E * Q * (expMass m₀ κ t : ℂ) * ((-(Complex.I * Complex.I)) * ((Real.cosh
          (β - κ * x) : ℂ) - (Real.sinh (β - κ * x) : ℂ)) * Complex.exp (((β : ℂ) -
            (κ : ℂ) * (x : ℂ)) / 2) + (Complex.I * Complex.I) * Complex.exp (-((β : ℂ) -
          (κ : ℂ) * (x : ℂ)) / 2)) := by ring
    rw [hsp, hsc, Complex.I_mul_I]
    linear_combination E * Q * (expMass m₀ κ t : ℂ) * hexp
  · rw [(hasDerivAt_hatSpinor_x hκ β x t .L).deriv, hatSpinor_apply_R, hatSpinor_apply_L]
    have hsc : (Real.cosh (β - κ * x) : ℂ) + (Real.sinh (β - κ * x) : ℂ) =
        Complex.exp ((β : ℂ) - (κ : ℂ) * (x : ℂ)) := by
      rw [← Complex.ofReal_add, Real.cosh_add_sinh, Complex.ofReal_exp]; push_cast; ring
    have hexp : Complex.exp ((β : ℂ) - (κ : ℂ) * (x : ℂ)) *
        Complex.exp (-((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) =
        Complex.exp (((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) := by
      rw [← Complex.exp_add]; congr 1; ring
    apply sub_eq_zero.mp
    have hsp : Complex.I * (((κ : ℂ) / 2 - Complex.I * (expMass m₀ κ t : ℂ) *
          (Real.cosh (β - κ * x) : ℂ)) * (-Complex.I * E * Complex.exp (-((β : ℂ) -
            (κ : ℂ) * (x : ℂ)) / 2) * Q)) - (Complex.I * (((κ : ℂ) / 2 + Complex.I *
          (expMass m₀ κ t : ℂ) * (Real.sinh (β - κ * x) : ℂ)) * (-Complex.I * E * Complex.exp
            (-((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) * Q)) - Complex.I * (expMass m₀ κ t : ℂ) *
          (E * Complex.exp (((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) * Q)) =
        E * Q * (expMass m₀ κ t : ℂ) * Complex.I * ((Complex.I * Complex.I) * ((Real.cosh
          (β - κ * x) : ℂ) + (Real.sinh (β - κ * x) : ℂ)) * Complex.exp (-((β : ℂ) -
            (κ : ℂ) * (x : ℂ)) / 2) + Complex.exp (((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2)) := by
      ring
    rw [hsp, hsc, Complex.I_mul_I]
    linear_combination -(E * Q * (expMass m₀ κ t : ℂ) * Complex.I) * hexp

/-! ### Two-Particle CBA Wavefunction and Free Dirac Equation -/

/-- Two-particle coordinate Bethe-ansatz wavefunction $\Psi_{\boldsymbol\beta}^{ab}(x_1, x_2; t)$
built from spectrally normalized one-particle spinors `hatSpinor` and `heaviside` steps. -/
noncomputable def twoParticlePsi (m₀ κ β₁ β₂ : ℝ) (A₁₂ A₂₁ : ℂ) (x₁ x₂ t : ℝ)
    (a b : SpinorComp) : ℂ :=
  hatSpinor m₀ κ β₁ x₁ t a * hatSpinor m₀ κ β₂ x₂ t b *
      (A₁₂ * heaviside (x₂ - x₁) + A₂₁ * heaviside (x₁ - x₂)) -
    hatSpinor m₀ κ β₂ x₁ t a * hatSpinor m₀ κ β₁ x₂ t b *
      (A₂₁ * heaviside (x₂ - x₁) + A₁₂ * heaviside (x₁ - x₂))

theorem twoParticlePsi_def (m₀ κ β₁ β₂ : ℝ) (A₁₂ A₂₁ : ℂ) (x₁ x₂ t : ℝ)
    (a b : SpinorComp) :
    twoParticlePsi m₀ κ β₁ β₂ A₁₂ A₂₁ x₁ x₂ t a b =
      hatSpinor m₀ κ β₁ x₁ t a * hatSpinor m₀ κ β₂ x₂ t b *
          (A₁₂ * heaviside (x₂ - x₁) + A₂₁ * heaviside (x₁ - x₂)) -
        hatSpinor m₀ κ β₂ x₁ t a * hatSpinor m₀ κ β₁ x₂ t b *
          (A₂₁ * heaviside (x₂ - x₁) + A₁₂ * heaviside (x₁ - x₂)) := by rfl

/-- Piecewise formula for `twoParticlePsi` in the ordering sector $x_1 < x_2$. -/
theorem twoParticlePsi_lt {m₀ κ β₁ β₂ : ℝ} {A₁₂ A₂₁ : ℂ} {x₁ x₂ t : ℝ}
    (h : x₁ < x₂) (a b : SpinorComp) :
    twoParticlePsi m₀ κ β₁ β₂ A₁₂ A₂₁ x₁ x₂ t a b =
      A₁₂ * hatSpinor m₀ κ β₁ x₁ t a * hatSpinor m₀ κ β₂ x₂ t b -
        A₂₁ * hatSpinor m₀ κ β₂ x₁ t a * hatSpinor m₀ κ β₁ x₂ t b := by
  rw [twoParticlePsi_def, heaviside_of_pos (sub_pos.mpr h),
    heaviside_of_nonpos (sub_nonpos.mpr h.le)]
  ring

/-- Piecewise formula for `twoParticlePsi` in the ordering sector $x_2 < x_1$. -/
theorem twoParticlePsi_gt {m₀ κ β₁ β₂ : ℝ} {A₁₂ A₂₁ : ℂ} {x₁ x₂ t : ℝ}
    (h : x₂ < x₁) (a b : SpinorComp) :
    twoParticlePsi m₀ κ β₁ β₂ A₁₂ A₂₁ x₁ x₂ t a b =
      A₂₁ * hatSpinor m₀ κ β₁ x₁ t a * hatSpinor m₀ κ β₂ x₂ t b -
        A₁₂ * hatSpinor m₀ κ β₂ x₁ t a * hatSpinor m₀ κ β₁ x₂ t b := by
  rw [twoParticlePsi_def, heaviside_of_nonpos (sub_nonpos.mpr h.le),
    heaviside_of_pos (sub_pos.mpr h)]
  ring

/-- Vanishing of `twoParticlePsi` on the coincidence diagonal $x_1 = x_2$. -/
theorem twoParticlePsi_diag (m₀ κ β₁ β₂ : ℝ) (A₁₂ A₂₁ : ℂ) (x t : ℝ)
    (a b : SpinorComp) :
    twoParticlePsi m₀ κ β₁ β₂ A₁₂ A₂₁ x x t a b = 0 := by
  rw [twoParticlePsi_def, sub_self, heaviside_zero]
  ring

/-- Fermionic antisymmetry $\Psi^{ba}(x_2, x_1; t) = -\Psi^{ab}(x_1, x_2; t)$ for all
positions and spinor components. -/
theorem twoParticlePsi_antisymm (m₀ κ β₁ β₂ : ℝ) (A₁₂ A₂₁ : ℂ) (x₁ x₂ t : ℝ)
    (a b : SpinorComp) :
    twoParticlePsi m₀ κ β₁ β₂ A₁₂ A₂₁ x₂ x₁ t b a =
      -twoParticlePsi m₀ κ β₁ β₂ A₁₂ A₂₁ x₁ x₂ t a b := by
  rw [twoParticlePsi_def, twoParticlePsi_def]
  ring

/-- Off-coincidence two-particle free Dirac Schrödinger equation
$\mathrm{i}\,\partial_t \Psi^{ab} = (h_1 \Psi)^{ab} + (h_2 \Psi)^{ab}$ at $(x_1, x_2, t)$. -/
def SatisfiesTwoParticleFreeDirac (mb : ℝ → ℝ)
    (Ψ : ℝ → ℝ → ℝ → SpinorComp → SpinorComp → ℂ) (x₁ x₂ t : ℝ) : Prop :=
  ∀ a b : SpinorComp,
    DifferentiableAt ℝ (fun s ↦ Ψ x₁ x₂ s a b) t ∧
    DifferentiableAt ℝ (fun y₁ ↦ Ψ y₁ x₂ t a b) x₁ ∧
    DifferentiableAt ℝ (fun y₂ ↦ Ψ x₁ y₂ t a b) x₂ ∧
    Complex.I * deriv (fun s ↦ Ψ x₁ x₂ s a b) t =
      (match a with
       | .R => -Complex.I * deriv (fun y₁ ↦ Ψ y₁ x₂ t .R b) x₁ +
           Complex.I * (mb t : ℂ) * Ψ x₁ x₂ t .L b
       | .L => Complex.I * deriv (fun y₁ ↦ Ψ y₁ x₂ t .L b) x₁ -
           Complex.I * (mb t : ℂ) * Ψ x₁ x₂ t .R b) +
      (match b with
       | .R => -Complex.I * deriv (fun y₂ ↦ Ψ x₁ y₂ t a .R) x₂ +
           Complex.I * (mb t : ℂ) * Ψ x₁ x₂ t a .L
       | .L => Complex.I * deriv (fun y₂ ↦ Ψ x₁ y₂ t a .L) x₂ -
           Complex.I * (mb t : ℂ) * Ψ x₁ x₂ t a .R)

theorem SatisfiesTwoParticleFreeDirac_def (mb : ℝ → ℝ)
    (Ψ : ℝ → ℝ → ℝ → SpinorComp → SpinorComp → ℂ) (x₁ x₂ t : ℝ) :
    SatisfiesTwoParticleFreeDirac mb Ψ x₁ x₂ t ↔
      ∀ a b : SpinorComp,
        DifferentiableAt ℝ (fun s ↦ Ψ x₁ x₂ s a b) t ∧
        DifferentiableAt ℝ (fun y₁ ↦ Ψ y₁ x₂ t a b) x₁ ∧
        DifferentiableAt ℝ (fun y₂ ↦ Ψ x₁ y₂ t a b) x₂ ∧
        Complex.I * deriv (fun s ↦ Ψ x₁ x₂ s a b) t =
          (match a with
           | .R => -Complex.I * deriv (fun y₁ ↦ Ψ y₁ x₂ t .R b) x₁ +
               Complex.I * (mb t : ℂ) * Ψ x₁ x₂ t .L b
           | .L => Complex.I * deriv (fun y₁ ↦ Ψ y₁ x₂ t .L b) x₁ -
               Complex.I * (mb t : ℂ) * Ψ x₁ x₂ t .R b) +
          (match b with
           | .R => -Complex.I * deriv (fun y₂ ↦ Ψ x₁ y₂ t a .R) x₂ +
               Complex.I * (mb t : ℂ) * Ψ x₁ x₂ t a .L
           | .L => Complex.I * deriv (fun y₂ ↦ Ψ x₁ y₂ t a .L) x₂ -
               Complex.I * (mb t : ℂ) * Ψ x₁ x₂ t a .R) := by rfl

private lemma satisfiesTwoParticleFreeDirac_const_mul {mb : ℝ → ℝ}
    {Ψ : ℝ → ℝ → ℝ → SpinorComp → SpinorComp → ℂ} {x₁ x₂ t : ℝ} (C : ℂ)
    (hΨ : SatisfiesTwoParticleFreeDirac mb Ψ x₁ x₂ t) :
    SatisfiesTwoParticleFreeDirac mb (fun y₁ y₂ s a b ↦ C * Ψ y₁ y₂ s a b) x₁ x₂ t := by
  rw [SatisfiesTwoParticleFreeDirac_def] at hΨ ⊢
  intro a b
  obtain ⟨hdt, hdx1, hdx2, hpde⟩ := hΨ a b
  refine ⟨hdt.const_mul C, hdx1.const_mul C, hdx2.const_mul C, ?_⟩
  rw [deriv_const_mul C hdt, deriv_const_mul C (hΨ .R b).2.1,
    deriv_const_mul C (hΨ .L b).2.1, deriv_const_mul C (hΨ a .R).2.2.1,
    deriv_const_mul C (hΨ a .L).2.2.1]
  cases a <;> cases b <;> linear_combination C * hpde

private lemma satisfiesTwoParticleFreeDirac_sub {mb : ℝ → ℝ}
    {Ψ₁ Ψ₂ : ℝ → ℝ → ℝ → SpinorComp → SpinorComp → ℂ} {x₁ x₂ t : ℝ}
    (h₁ : SatisfiesTwoParticleFreeDirac mb Ψ₁ x₁ x₂ t)
    (h₂ : SatisfiesTwoParticleFreeDirac mb Ψ₂ x₁ x₂ t) :
    SatisfiesTwoParticleFreeDirac mb (fun y₁ y₂ s a b ↦ Ψ₁ y₁ y₂ s a b - Ψ₂ y₁ y₂ s a b)
      x₁ x₂ t := by
  rw [SatisfiesTwoParticleFreeDirac_def] at h₁ h₂ ⊢
  intro a b
  obtain ⟨hdt1, hdx11, hdx21, hpde1⟩ := h₁ a b
  obtain ⟨hdt2, hdx12, hdx22, hpde2⟩ := h₂ a b
  refine ⟨hdt1.sub hdt2, hdx11.sub hdx12, hdx21.sub hdx22, ?_⟩
  have hdtEq : deriv (fun s ↦ Ψ₁ x₁ x₂ s a b - Ψ₂ x₁ x₂ s a b) t =
      deriv (fun s ↦ Ψ₁ x₁ x₂ s a b) t - deriv (fun s ↦ Ψ₂ x₁ x₂ s a b) t :=
    deriv_sub hdt1 hdt2
  have hdx1REq : deriv (fun y₁ ↦ Ψ₁ y₁ x₂ t .R b - Ψ₂ y₁ x₂ t .R b) x₁ =
      deriv (fun y₁ ↦ Ψ₁ y₁ x₂ t .R b) x₁ - deriv (fun y₁ ↦ Ψ₂ y₁ x₂ t .R b) x₁ :=
    deriv_sub (h₁ .R b).2.1 (h₂ .R b).2.1
  have hdx1LEq : deriv (fun y₁ ↦ Ψ₁ y₁ x₂ t .L b - Ψ₂ y₁ x₂ t .L b) x₁ =
      deriv (fun y₁ ↦ Ψ₁ y₁ x₂ t .L b) x₁ - deriv (fun y₁ ↦ Ψ₂ y₁ x₂ t .L b) x₁ :=
    deriv_sub (h₁ .L b).2.1 (h₂ .L b).2.1
  have hdx2REq : deriv (fun y₂ ↦ Ψ₁ x₁ y₂ t a .R - Ψ₂ x₁ y₂ t a .R) x₂ =
      deriv (fun y₂ ↦ Ψ₁ x₁ y₂ t a .R) x₂ - deriv (fun y₂ ↦ Ψ₂ x₁ y₂ t a .R) x₂ :=
    deriv_sub (h₁ a .R).2.2.1 (h₂ a .R).2.2.1
  have hdx2LEq : deriv (fun y₂ ↦ Ψ₁ x₁ y₂ t a .L - Ψ₂ x₁ y₂ t a .L) x₂ =
      deriv (fun y₂ ↦ Ψ₁ x₁ y₂ t a .L) x₂ - deriv (fun y₂ ↦ Ψ₂ x₁ y₂ t a .L) x₂ :=
    deriv_sub (h₁ a .L).2.2.1 (h₂ a .L).2.2.1
  rw [hdtEq, hdx1REq, hdx1LEq, hdx2REq, hdx2LEq]
  cases a <;> cases b <;> linear_combination hpde1 - hpde2

private lemma hatSpinor_prod_satisfiesFreeDirac {m₀ κ : ℝ} (hκ : κ ≠ 0) (β₁ β₂ x₁ x₂ t : ℝ) :
    SatisfiesTwoParticleFreeDirac (expMass m₀ κ)
      (fun y₁ y₂ s a b ↦ hatSpinor m₀ κ β₁ y₁ s a * hatSpinor m₀ κ β₂ y₂ s b) x₁ x₂ t := by
  rw [SatisfiesTwoParticleFreeDirac_def]
  intro a b
  have ht1 := hasDerivAt_hatSpinor_t (m₀ := m₀) hκ β₁ x₁ t a
  have ht2 := hasDerivAt_hatSpinor_t (m₀ := m₀) hκ β₂ x₂ t b
  have hx1 := hasDerivAt_hatSpinor_x (m₀ := m₀) hκ β₁ x₁ t a
  have hx2 := hasDerivAt_hatSpinor_x (m₀ := m₀) hκ β₂ x₂ t b
  have hdt := ht1.mul ht2
  have hdt0 : deriv (fun s ↦ hatSpinor m₀ κ β₁ x₁ s a * hatSpinor m₀ κ β₂ x₂ s b) t = _ :=
    hdt.deriv
  have hdt' : deriv (fun s ↦ hatSpinor m₀ κ β₁ x₁ s a * hatSpinor m₀ κ β₂ x₂ s b) t =
      deriv (fun s ↦ hatSpinor m₀ κ β₁ x₁ s a) t * hatSpinor m₀ κ β₂ x₂ t b +
        hatSpinor m₀ κ β₁ x₁ t a * deriv (fun s ↦ hatSpinor m₀ κ β₂ x₂ s b) t := by
    rw [hdt0, ht1.deriv, ht2.deriv]
  refine ⟨hdt.differentiableAt, (hx1.mul_const _).differentiableAt,
    (hx2.const_mul _).differentiableAt, ?_⟩
  have hdx1 (c : SpinorComp) :
      deriv (fun y₁ ↦ hatSpinor m₀ κ β₁ y₁ t c * hatSpinor m₀ κ β₂ x₂ t b) x₁ =
        deriv (fun y₁ ↦ hatSpinor m₀ κ β₁ y₁ t c) x₁ * hatSpinor m₀ κ β₂ x₂ t b :=
    deriv_mul_const (hasDerivAt_hatSpinor_x (m₀ := m₀) hκ β₁ x₁ t c).differentiableAt _
  have hdx2 (c : SpinorComp) :
      deriv (fun y₂ ↦ hatSpinor m₀ κ β₁ x₁ t a * hatSpinor m₀ κ β₂ y₂ t c) x₂ =
        hatSpinor m₀ κ β₁ x₁ t a * deriv (fun y₂ ↦ hatSpinor m₀ κ β₂ y₂ t c) x₂ :=
    deriv_const_mul _ (hasDerivAt_hatSpinor_x (m₀ := m₀) hκ β₂ x₂ t c).differentiableAt
  have hpart1 :
      (Complex.I * deriv (fun s ↦ hatSpinor m₀ κ β₁ x₁ s a) t) * hatSpinor m₀ κ β₂ x₂ t b =
        match a with
        | .R => -Complex.I * deriv (fun y₁ ↦ hatSpinor m₀ κ β₁ y₁ t .R *
            hatSpinor m₀ κ β₂ x₂ t b) x₁ +
            Complex.I * (expMass m₀ κ t : ℂ) *
              (hatSpinor m₀ κ β₁ x₁ t .L * hatSpinor m₀ κ β₂ x₂ t b)
        | .L => Complex.I * deriv (fun y₁ ↦ hatSpinor m₀ κ β₁ y₁ t .L *
            hatSpinor m₀ κ β₂ x₂ t b) x₁ -
            Complex.I * (expMass m₀ κ t : ℂ) *
              (hatSpinor m₀ κ β₁ x₁ t .R * hatSpinor m₀ κ β₂ x₂ t b) := by
    rw [hatSpinor_dirac_matrix hκ β₁ x₁ t a]
    cases a <;> simp only [hdx1] <;> ring
  have hpart2 :
      hatSpinor m₀ κ β₁ x₁ t a * (Complex.I * deriv (fun s ↦ hatSpinor m₀ κ β₂ x₂ s b) t) =
        match b with
        | .R => -Complex.I * deriv (fun y₂ ↦ hatSpinor m₀ κ β₁ x₁ t a *
            hatSpinor m₀ κ β₂ y₂ t .R) x₂ +
            Complex.I * (expMass m₀ κ t : ℂ) *
              (hatSpinor m₀ κ β₁ x₁ t a * hatSpinor m₀ κ β₂ x₂ t .L)
        | .L => Complex.I * deriv (fun y₂ ↦ hatSpinor m₀ κ β₁ x₁ t a *
            hatSpinor m₀ κ β₂ y₂ t .L) x₂ -
            Complex.I * (expMass m₀ κ t : ℂ) *
              (hatSpinor m₀ κ β₁ x₁ t a * hatSpinor m₀ κ β₂ x₂ t .R) := by
    rw [hatSpinor_dirac_matrix hκ β₂ x₂ t b]
    cases b <;> simp only [hdx2] <;> ring
  rw [hdt', mul_add, ← mul_assoc, mul_left_comm Complex.I (hatSpinor m₀ κ β₁ x₁ t a) _,
    hpart1, hpart2]
  cases a <;> cases b <;> rfl

private lemma sectorCombo_satisfiesFreeDirac {m₀ κ : ℝ} (hκ : κ ≠ 0) (β₁ β₂ : ℝ)
    (C₁ C₂ : ℂ) (x₁ x₂ t : ℝ) :
    SatisfiesTwoParticleFreeDirac (expMass m₀ κ)
      (fun y₁ y₂ s a b ↦
        C₁ * hatSpinor m₀ κ β₁ y₁ s a * hatSpinor m₀ κ β₂ y₂ s b -
          C₂ * hatSpinor m₀ κ β₂ y₁ s a * hatSpinor m₀ κ β₁ y₂ s b)
      x₁ x₂ t := by
  simpa only [mul_assoc] using satisfiesTwoParticleFreeDirac_sub
    (satisfiesTwoParticleFreeDirac_const_mul C₁
      (hatSpinor_prod_satisfiesFreeDirac hκ β₁ β₂ x₁ x₂ t))
    (satisfiesTwoParticleFreeDirac_const_mul C₂
      (hatSpinor_prod_satisfiesFreeDirac hκ β₂ β₁ x₁ x₂ t))

private lemma satisfiesTwoParticleFreeDirac_of_sectorEq {mb : ℝ → ℝ}
    {Ψ Φ : ℝ → ℝ → ℝ → SpinorComp → SpinorComp → ℂ} {x₁ x₂ t : ℝ}
    (hΦ : SatisfiesTwoParticleFreeDirac mb Φ x₁ x₂ t)
    (ht : ∀ a b, (fun s ↦ Ψ x₁ x₂ s a b) = (fun s ↦ Φ x₁ x₂ s a b))
    (hx₁ : ∀ a b, (fun y₁ ↦ Ψ y₁ x₂ t a b) =ᶠ[nhds x₁] (fun y₁ ↦ Φ y₁ x₂ t a b))
    (hx₂ : ∀ a b, (fun y₂ ↦ Ψ x₁ y₂ t a b) =ᶠ[nhds x₂] (fun y₂ ↦ Φ x₁ y₂ t a b))
    (hval : ∀ a b, Ψ x₁ x₂ t a b = Φ x₁ x₂ t a b) :
    SatisfiesTwoParticleFreeDirac mb Ψ x₁ x₂ t := by
  rw [SatisfiesTwoParticleFreeDirac_def] at hΦ ⊢
  intro a b
  obtain ⟨hdt, hdx1, hdx2, hpde⟩ := hΦ a b
  refine ⟨by rwa [ht a b], (hx₁ a b).differentiableAt_iff.mpr hdx1,
    (hx₂ a b).differentiableAt_iff.mpr hdx2, ?_⟩
  rw [ht a b, (hx₁ .R b).deriv_eq, (hx₁ .L b).deriv_eq, (hx₂ a .R).deriv_eq,
    (hx₂ a .L).deriv_eq, hval .R b, hval .L b, hval a .R, hval a .L]
  exact hpde

/-- `twoParticlePsi` satisfies the two-particle free Dirac equation in the sector $x_1 < x_2$
for any nonzero drive rate $\kappa \ne 0$. -/
theorem twoParticlePsi_satisfiesFreeDirac_lt {m₀ κ : ℝ} (hκ : κ ≠ 0) (β₁ β₂ : ℝ)
    (A₁₂ A₂₁ : ℂ) {x₁ x₂ t : ℝ} (h : x₁ < x₂) :
    SatisfiesTwoParticleFreeDirac (expMass m₀ κ)
      (twoParticlePsi m₀ κ β₁ β₂ A₁₂ A₂₁) x₁ x₂ t := by
  refine satisfiesTwoParticleFreeDirac_of_sectorEq
    (sectorCombo_satisfiesFreeDirac hκ β₁ β₂ A₁₂ A₂₁ x₁ x₂ t) ?_ ?_ ?_ ?_
  · intro a b; ext s; exact twoParticlePsi_lt h a b
  · intro a b; filter_upwards [Iio_mem_nhds h] with y₁ hy₁; exact twoParticlePsi_lt hy₁ a b
  · intro a b; filter_upwards [Ioi_mem_nhds h] with y₂ hy₂; exact twoParticlePsi_lt hy₂ a b
  · intro a b; exact twoParticlePsi_lt h a b

/-- `twoParticlePsi` satisfies the two-particle free Dirac equation in the sector $x_2 < x_1$
for any nonzero drive rate $\kappa \ne 0$. -/
theorem twoParticlePsi_satisfiesFreeDirac_gt {m₀ κ : ℝ} (hκ : κ ≠ 0) (β₁ β₂ : ℝ)
    (A₁₂ A₂₁ : ℂ) {x₁ x₂ t : ℝ} (h : x₂ < x₁) :
    SatisfiesTwoParticleFreeDirac (expMass m₀ κ)
      (twoParticlePsi m₀ κ β₁ β₂ A₁₂ A₂₁) x₁ x₂ t := by
  refine satisfiesTwoParticleFreeDirac_of_sectorEq
    (sectorCombo_satisfiesFreeDirac hκ β₁ β₂ A₂₁ A₁₂ x₁ x₂ t) ?_ ?_ ?_ ?_
  · intro a b; ext s; exact twoParticlePsi_gt h a b
  · intro a b; filter_upwards [Ioi_mem_nhds h] with y₁ hy₁; exact twoParticlePsi_gt hy₁ a b
  · intro a b; filter_upwards [Iio_mem_nhds h] with y₂ hy₂; exact twoParticlePsi_gt hy₂ a b
  · intro a b; exact twoParticlePsi_gt h a b

/-! ### Coincidence Jump and Scalar S-Matrix -/

/-- Coincidence spinor product
$X = \widehat f_{\beta_1}^R(x, t)\,\widehat f_{\beta_2}^L(x, t)$. -/
noncomputable def coincX (m₀ κ β₁ β₂ x t : ℝ) : ℂ :=
  hatSpinor m₀ κ β₁ x t .R * hatSpinor m₀ κ β₂ x t .L

theorem coincX_def (m₀ κ β₁ β₂ x t : ℝ) :
    coincX m₀ κ β₁ β₂ x t = hatSpinor m₀ κ β₁ x t .R * hatSpinor m₀ κ β₂ x t .L := by rfl

/-- Exchanged coincidence spinor product
$Y = \widehat f_{\beta_2}^R(x, t)\,\widehat f_{\beta_1}^L(x, t)$. -/
noncomputable def coincY (m₀ κ β₁ β₂ x t : ℝ) : ℂ :=
  hatSpinor m₀ κ β₂ x t .R * hatSpinor m₀ κ β₁ x t .L

theorem coincY_def (m₀ κ β₁ β₂ x t : ℝ) :
    coincY m₀ κ β₁ β₂ x t = hatSpinor m₀ κ β₂ x t .R * hatSpinor m₀ κ β₁ x t .L := by rfl

/-- Antisymmetric coincidence bilinear $W = X - Y$. -/
noncomputable def coincW (m₀ κ β₁ β₂ x t : ℝ) : ℂ :=
  coincX m₀ κ β₁ β₂ x t - coincY m₀ κ β₁ β₂ x t

theorem coincW_def (m₀ κ β₁ β₂ x t : ℝ) :
    coincW m₀ κ β₁ β₂ x t = coincX m₀ κ β₁ β₂ x t - coincY m₀ κ β₁ β₂ x t := by rfl

/-- Symmetric coincidence bilinear $D = X + Y$. -/
noncomputable def coincD (m₀ κ β₁ β₂ x t : ℝ) : ℂ :=
  coincX m₀ κ β₁ β₂ x t + coincY m₀ κ β₁ β₂ x t

theorem coincD_def (m₀ κ β₁ β₂ x t : ℝ) :
    coincD m₀ κ β₁ β₂ x t = coincX m₀ κ β₁ β₂ x t + coincY m₀ κ β₁ β₂ x t := by rfl

/-- Left coincidence trace $\Psi^{RL}(0^-) = A_{12} X - A_{21} Y$ as $x_1 - x_2 \to 0^-$. -/
noncomputable def psiRLMinus (m₀ κ β₁ β₂ : ℝ) (A₁₂ A₂₁ : ℂ) (x t : ℝ) : ℂ :=
  A₁₂ * coincX m₀ κ β₁ β₂ x t - A₂₁ * coincY m₀ κ β₁ β₂ x t

theorem psiRLMinus_def (m₀ κ β₁ β₂ : ℝ) (A₁₂ A₂₁ : ℂ) (x t : ℝ) :
    psiRLMinus m₀ κ β₁ β₂ A₁₂ A₂₁ x t =
      A₁₂ * coincX m₀ κ β₁ β₂ x t - A₂₁ * coincY m₀ κ β₁ β₂ x t := by rfl

/-- Right coincidence trace $\Psi^{RL}(0^+) = A_{21} X - A_{12} Y$ as $x_1 - x_2 \to 0^+$. -/
noncomputable def psiRLPlus (m₀ κ β₁ β₂ : ℝ) (A₁₂ A₂₁ : ℂ) (x t : ℝ) : ℂ :=
  A₂₁ * coincX m₀ κ β₁ β₂ x t - A₁₂ * coincY m₀ κ β₁ β₂ x t

theorem psiRLPlus_def (m₀ κ β₁ β₂ : ℝ) (A₁₂ A₂₁ : ℂ) (x t : ℝ) :
    psiRLPlus m₀ κ β₁ β₂ A₁₂ A₂₁ x t =
      A₂₁ * coincX m₀ κ β₁ β₂ x t - A₁₂ * coincY m₀ κ β₁ β₂ x t := by rfl

/-- Left coincidence limit $\lim_{r \to 0^-} \Psi^{RL}(x + r, x; t) = \Psi^{RL}(0^-)$. -/
theorem tendsto_twoParticlePsi_RL_nhdsWithin_Iio (m₀ κ β₁ β₂ : ℝ) (A₁₂ A₂₁ : ℂ)
    (x t : ℝ) :
    Filter.Tendsto
      (fun r ↦ twoParticlePsi m₀ κ β₁ β₂ A₁₂ A₂₁ (x + r) x t .R .L)
      (nhdsWithin 0 (Set.Iio 0))
      (nhds (psiRLMinus m₀ κ β₁ β₂ A₁₂ A₂₁ x t)) := by
  have hadd : Continuous (fun r : ℝ ↦ x + r) := (continuous_const (y := x)).add continuous_id
  have hcont : Continuous (fun r : ℝ ↦
      A₁₂ * hatSpinor m₀ κ β₁ (x + r) t .R * hatSpinor m₀ κ β₂ x t .L -
        A₂₁ * hatSpinor m₀ κ β₂ (x + r) t .R * hatSpinor m₀ κ β₁ x t .L) :=
    ((continuous_const.mul ((continuous_hatSpinor_x m₀ κ β₁ t .R).comp hadd)).mul
      continuous_const).sub
      ((continuous_const.mul ((continuous_hatSpinor_x m₀ κ β₂ t .R).comp hadd)).mul
        continuous_const)
  have htend : Filter.Tendsto
      (fun r : ℝ ↦
        A₁₂ * hatSpinor m₀ κ β₁ (x + r) t .R * hatSpinor m₀ κ β₂ x t .L -
          A₂₁ * hatSpinor m₀ κ β₂ (x + r) t .R * hatSpinor m₀ κ β₁ x t .L)
      (nhdsWithin 0 (Set.Iio 0))
      (nhds (psiRLMinus m₀ κ β₁ β₂ A₁₂ A₂₁ x t)) := by
    have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 0))
    simpa [psiRLMinus_def, coincX_def, coincY_def, mul_assoc] using h0
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (twoParticlePsi_lt (by linarith [Set.mem_Iio.mp hr]) .R .L).symm

/-- Right coincidence limit $\lim_{r \to 0^+} \Psi^{RL}(x + r, x; t) = \Psi^{RL}(0^+)$. -/
theorem tendsto_twoParticlePsi_RL_nhdsWithin_Ioi (m₀ κ β₁ β₂ : ℝ) (A₁₂ A₂₁ : ℂ)
    (x t : ℝ) :
    Filter.Tendsto
      (fun r ↦ twoParticlePsi m₀ κ β₁ β₂ A₁₂ A₂₁ (x + r) x t .R .L)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (psiRLPlus m₀ κ β₁ β₂ A₁₂ A₂₁ x t)) := by
  have hadd : Continuous (fun r : ℝ ↦ x + r) := (continuous_const (y := x)).add continuous_id
  have hcont : Continuous (fun r : ℝ ↦
      A₂₁ * hatSpinor m₀ κ β₁ (x + r) t .R * hatSpinor m₀ κ β₂ x t .L -
        A₁₂ * hatSpinor m₀ κ β₂ (x + r) t .R * hatSpinor m₀ κ β₁ x t .L) :=
    ((continuous_const.mul ((continuous_hatSpinor_x m₀ κ β₁ t .R).comp hadd)).mul
      continuous_const).sub
      ((continuous_const.mul ((continuous_hatSpinor_x m₀ κ β₂ t .R).comp hadd)).mul
        continuous_const)
  have htend : Filter.Tendsto
      (fun r : ℝ ↦
        A₂₁ * hatSpinor m₀ κ β₁ (x + r) t .R * hatSpinor m₀ κ β₂ x t .L -
          A₁₂ * hatSpinor m₀ κ β₂ (x + r) t .R * hatSpinor m₀ κ β₁ x t .L)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (psiRLPlus m₀ κ β₁ β₂ A₁₂ A₂₁ x t)) := by
    have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [psiRLPlus_def, coincX_def, coincY_def, mul_assoc] using h0
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (twoParticlePsi_gt (by linarith [Set.mem_Ioi.mp hr]) .R .L).symm

/-- Jump difference $\Psi^{RL}(0^+) - \Psi^{RL}(0^-) = (A_{21} - A_{12}) D$. -/
theorem psiRLPlus_sub_psiRLMinus (m₀ κ β₁ β₂ : ℝ) (A₁₂ A₂₁ : ℂ) (x t : ℝ) :
    psiRLPlus m₀ κ β₁ β₂ A₁₂ A₂₁ x t - psiRLMinus m₀ κ β₁ β₂ A₁₂ A₂₁ x t =
      (A₂₁ - A₁₂) * coincD m₀ κ β₁ β₂ x t := by
  rw [psiRLPlus_def, psiRLMinus_def, coincD_def]; ring

/-- Symmetric average $\Psi^{RL}(0^+) + \Psi^{RL}(0^-) = (A_{12} + A_{21}) W$. -/
theorem psiRLPlus_add_psiRLMinus (m₀ κ β₁ β₂ : ℝ) (A₁₂ A₂₁ : ℂ) (x t : ℝ) :
    psiRLPlus m₀ κ β₁ β₂ A₁₂ A₂₁ x t + psiRLMinus m₀ κ β₁ β₂ A₁₂ A₂₁ x t =
      (A₁₂ + A₂₁) * coincW m₀ κ β₁ β₂ x t := by
  rw [psiRLPlus_def, psiRLMinus_def, coincW_def]; ring

private noncomputable def coincPhase (m₀ κ β₁ β₂ x t : ℝ) : ℂ :=
  -Complex.I * Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
      Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
    Complex.exp (-(Complex.I / (κ : ℂ)) * (expMass m₀ κ t : ℂ) *
      (Real.cosh (β₁ - κ * x) : ℂ)) *
    Complex.exp (-(Complex.I / (κ : ℂ)) * (expMass m₀ κ t : ℂ) *
      (Real.cosh (β₂ - κ * x) : ℂ))

private lemma coincPhase_ne_zero (m₀ κ β₁ β₂ x t : ℝ) :
    coincPhase m₀ κ β₁ β₂ x t ≠ 0 := by
  rw [coincPhase]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _))
    (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)

private lemma coincX_eq_phase_mul (m₀ κ β₁ β₂ x t : ℝ) :
    coincX m₀ κ β₁ β₂ x t =
      coincPhase m₀ κ β₁ β₂ x t * Complex.exp (((β₁ - β₂ : ℝ) : ℂ) / 2) := by
  rw [coincX_def, coincPhase, hatSpinor_apply_R, hatSpinor_apply_L]
  have hexp : Complex.exp (((β₁ : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) *
      Complex.exp (-((β₂ : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) =
      Complex.exp (((β₁ - β₂ : ℝ) : ℂ) / 2) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← hexp]; ring

private lemma coincY_eq_phase_mul (m₀ κ β₁ β₂ x t : ℝ) :
    coincY m₀ κ β₁ β₂ x t =
      coincPhase m₀ κ β₁ β₂ x t * Complex.exp (-(((β₁ - β₂ : ℝ) : ℂ) / 2)) := by
  rw [coincY_def, coincPhase, hatSpinor_apply_R, hatSpinor_apply_L]
  have hexp : Complex.exp (((β₂ : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) *
      Complex.exp (-((β₁ : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) =
      Complex.exp (-(((β₁ - β₂ : ℝ) : ℂ) / 2)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← hexp]; ring

private lemma coincW_eq_phase_mul (m₀ κ β₁ β₂ x t : ℝ) :
    coincW m₀ κ β₁ β₂ x t =
      coincPhase m₀ κ β₁ β₂ x t * (2 * (Real.sinh ((β₁ - β₂) / 2) : ℂ)) := by
  rw [coincW_def, coincX_eq_phase_mul, coincY_eq_phase_mul, ← mul_sub]
  congr 1
  rw [Complex.ofReal_sinh, Complex.sinh]
  push_cast; field_simp

private lemma coincD_eq_phase_mul (m₀ κ β₁ β₂ x t : ℝ) :
    coincD m₀ κ β₁ β₂ x t =
      coincPhase m₀ κ β₁ β₂ x t * (2 * (Real.cosh ((β₁ - β₂) / 2) : ℂ)) := by
  rw [coincD_def, coincX_eq_phase_mul, coincY_eq_phase_mul, ← mul_add]
  congr 1
  rw [Complex.ofReal_cosh, Complex.cosh]
  push_cast; field_simp

/-- Nonvanishing of the symmetric coincidence factor $D = X + Y$ for all parameters. -/
theorem coincD_ne_zero (m₀ κ β₁ β₂ x t : ℝ) : coincD m₀ κ β₁ β₂ x t ≠ 0 := by
  rw [coincD_eq_phase_mul]
  exact mul_ne_zero (coincPhase_ne_zero m₀ κ β₁ β₂ x t)
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'))

/-- Coincidence ratio $W / D = \tanh((\beta_1 - \beta_2) / 2)$ independent of $x$ and $t$. -/
theorem coincW_div_coincD (m₀ κ β₁ β₂ x t : ℝ) :
    coincW m₀ κ β₁ β₂ x t / coincD m₀ κ β₁ β₂ x t =
      (Real.tanh ((β₁ - β₂) / 2) : ℂ) := by
  rw [coincW_eq_phase_mul, coincD_eq_phase_mul]
  have hph := coincPhase_ne_zero m₀ κ β₁ β₂ x t
  have hcosh : (Real.cosh ((β₁ - β₂) / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div]
  field_simp [hph, hcosh]

private lemma two_I_sub_mul_tanh_ne_zero (g₀ θ : ℝ) :
    2 * Complex.I - (g₀ : ℂ) * (Real.tanh (θ / 2) : ℂ) ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im,
    mul_zero, add_zero, zero_mul, sub_zero, mul_one] at him
  linarith

private lemma contactRatio_eq_scalarSMatrix (g₀ θ : ℝ) :
    (2 * Complex.I + (g₀ : ℂ) * (Real.tanh (θ / 2) : ℂ)) /
        (2 * Complex.I - (g₀ : ℂ) * (Real.tanh (θ / 2) : ℂ)) =
      scalarSMatrix (muOfG0 g₀) (θ : ℂ) := by
  rw [scalarSMatrix_of_cot_real (muOfG0_pos g₀) (muOfG0_lt_pi g₀) θ, real_cot_muOfG0]
  let th : ℝ := Real.tanh (θ / 2)
  have htanh : Complex.tanh ((θ : ℂ) / 2) = (th : ℂ) := by
    rw [Complex.tanh_eq_sinh_div_cosh]
    dsimp only [th]
    rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div, Complex.ofReal_sinh,
      Complex.ofReal_cosh]
    push_cast; rfl
  change (2 * Complex.I + (g₀ : ℂ) * (th : ℂ)) / (2 * Complex.I - (g₀ : ℂ) * (th : ℂ)) =
    (1 + Complex.I * ((-g₀ / 2 : ℝ) : ℂ) * Complex.tanh ((θ : ℂ) / 2)) /
      (1 - Complex.I * ((-g₀ / 2 : ℝ) : ℂ) * Complex.tanh ((θ : ℂ) / 2))
  rw [htanh]
  have h1 : 1 - Complex.I * ((-g₀ / 2 : ℝ) : ℂ) * (th : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, mul_zero, zero_mul, sub_zero,
      sub_self] at hre
    linarith
  have h2 : 2 * Complex.I - (g₀ : ℂ) * (th : ℂ) ≠ 0 := two_I_sub_mul_tanh_ne_zero g₀ θ
  rw [div_eq_div_iff h2 h1]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Coupling-ratio form of the Bergknoff--Thacker contact jump condition:
$-2\mathrm{i}(\Psi^{RL}(0^+) - \Psi^{RL}(0^-)) + g_0(\Psi^{RL}(0^+) + \Psi^{RL}(0^-)) = 0$
holds if and only if $A_{21} = \frac{2\mathrm{i} + g_0\tanh(\theta/2)}
{2\mathrm{i} - g_0\tanh(\theta/2)} A_{12}$. -/
theorem contactJump_iff_eq_ratio (m₀ κ β₁ β₂ g₀ x t : ℝ) (A₁₂ A₂₁ : ℂ) :
    -2 * Complex.I *
          (psiRLPlus m₀ κ β₁ β₂ A₁₂ A₂₁ x t - psiRLMinus m₀ κ β₁ β₂ A₁₂ A₂₁ x t) +
        (g₀ : ℂ) *
          (psiRLPlus m₀ κ β₁ β₂ A₁₂ A₂₁ x t + psiRLMinus m₀ κ β₁ β₂ A₁₂ A₂₁ x t) = 0 ↔
      A₂₁ = ((2 * Complex.I + (g₀ : ℂ) * (Real.tanh ((β₁ - β₂) / 2) : ℂ)) /
        (2 * Complex.I - (g₀ : ℂ) * (Real.tanh ((β₁ - β₂) / 2) : ℂ))) * A₁₂ := by
  have hD := coincD_ne_zero m₀ κ β₁ β₂ x t
  have hW : coincW m₀ κ β₁ β₂ x t =
      (Real.tanh ((β₁ - β₂) / 2) : ℂ) * coincD m₀ κ β₁ β₂ x t := by
    rw [← coincW_div_coincD m₀ κ β₁ β₂ x t, div_mul_cancel₀ _ hD]
  rw [psiRLPlus_sub_psiRLMinus, psiRLPlus_add_psiRLMinus, hW]
  have hfac :
      -2 * Complex.I * ((A₂₁ - A₁₂) * coincD m₀ κ β₁ β₂ x t) +
          (g₀ : ℂ) * ((A₁₂ + A₂₁) *
            ((Real.tanh ((β₁ - β₂) / 2) : ℂ) * coincD m₀ κ β₁ β₂ x t)) =
        coincD m₀ κ β₁ β₂ x t *
          ((2 * Complex.I + (g₀ : ℂ) * (Real.tanh ((β₁ - β₂) / 2) : ℂ)) * A₁₂ -
            (2 * Complex.I - (g₀ : ℂ) * (Real.tanh ((β₁ - β₂) / 2) : ℂ)) * A₂₁) := by
    ring
  rw [hfac, mul_eq_zero, or_iff_right hD, sub_eq_zero, eq_comm, mul_comm _ A₂₁,
    ← eq_div_iff (two_I_sub_mul_tanh_ne_zero g₀ (β₁ - β₂)), div_mul_eq_mul_div, eq_comm]

/-- Bergknoff--Thacker contact jump equivalence: the symmetric jump equation holds if and only
if $A_{21} = S_{\mu(g_0)}(\beta_1 - \beta_2) A_{12}$. -/
theorem contactJump_iff_eq_scalarSMatrix (m₀ κ β₁ β₂ g₀ x t : ℝ) (A₁₂ A₂₁ : ℂ) :
    -2 * Complex.I *
          (psiRLPlus m₀ κ β₁ β₂ A₁₂ A₂₁ x t - psiRLMinus m₀ κ β₁ β₂ A₁₂ A₂₁ x t) +
        (g₀ : ℂ) *
          (psiRLPlus m₀ κ β₁ β₂ A₁₂ A₂₁ x t + psiRLMinus m₀ κ β₁ β₂ A₁₂ A₂₁ x t) = 0 ↔
      A₂₁ = scalarSMatrix (muOfG0 g₀) ((β₁ - β₂ : ℝ) : ℂ) * A₁₂ := by
  rw [contactJump_iff_eq_ratio, contactRatio_eq_scalarSMatrix]

/-- The S-matrix relation $A_{21} = S_{\mu(g_0)}(\beta_1 - \beta_2) A_{12}$ implies the
Bergknoff--Thacker contact jump condition at every $(x, t)$. -/
theorem twoParticlePsi_contactJump_of_scalarSMatrix (m₀ κ β₁ β₂ g₀ x t : ℝ) (A : ℂ) :
    -2 * Complex.I *
          (psiRLPlus m₀ κ β₁ β₂ A (scalarSMatrix (muOfG0 g₀) ((β₁ - β₂ : ℝ) : ℂ) * A) x t -
            psiRLMinus m₀ κ β₁ β₂ A
              (scalarSMatrix (muOfG0 g₀) ((β₁ - β₂ : ℝ) : ℂ) * A) x t) +
        (g₀ : ℂ) *
          (psiRLPlus m₀ κ β₁ β₂ A (scalarSMatrix (muOfG0 g₀) ((β₁ - β₂ : ℝ) : ℂ) * A) x t +
            psiRLMinus m₀ κ β₁ β₂ A
              (scalarSMatrix (muOfG0 g₀) ((β₁ - β₂ : ℝ) : ℂ) * A) x t) = 0 :=
  (contactJump_iff_eq_scalarSMatrix m₀ κ β₁ β₂ g₀ x t A _).mpr rfl

/-! ### Periodic Transport and Discrete Zero Curvature -/

/-- First two-particle periodic transport weight
$\mathcal{K}_1(\beta_1, \beta_2) = S_\mu(\beta_1 - \beta_2)$. -/
noncomputable def twoTransportK1 (μ : ℝ) (β₁ β₂ : ℝ) : ℂ :=
  scalarSMatrix μ ((β₁ - β₂ : ℝ) : ℂ)

theorem twoTransportK1_def (μ β₁ β₂ : ℝ) :
    twoTransportK1 μ β₁ β₂ = scalarSMatrix μ ((β₁ - β₂ : ℝ) : ℂ) := by rfl

/-- Second two-particle periodic transport weight
$\mathcal{K}_2(\beta_1, \beta_2) = S_\mu(\beta_1 - (\beta_2 - p))^{-1}$. -/
noncomputable def twoTransportK2 (μ p : ℝ) (β₁ β₂ : ℝ) : ℂ :=
  (scalarSMatrix μ ((β₁ - (β₂ - p) : ℝ) : ℂ))⁻¹

theorem twoTransportK2_def (μ p β₁ β₂ : ℝ) :
    twoTransportK2 μ p β₁ β₂ = (scalarSMatrix μ ((β₁ - (β₂ - p) : ℝ) : ℂ))⁻¹ := by rfl

/-- Winding of `twoParticlePsi` at $x_1 = L$ ($x_2 < L$): shifting $x_1 = 0 + L$ translates
each spinor at $L$ to rapidity $\beta_j - p$ at $0$. -/
theorem twoParticlePsi_winding_fst {m₀ κ L β₁ β₂ x₂ t : ℝ} (hx₂ : x₂ < L)
    (A₁₂ A₂₁ : ℂ) (a b : SpinorComp) :
    twoParticlePsi m₀ κ β₁ β₂ A₁₂ A₂₁ L x₂ t a b =
      A₂₁ * hatSpinor m₀ κ (β₁ - rapidityStep κ L) 0 t a * hatSpinor m₀ κ β₂ x₂ t b -
        A₁₂ * hatSpinor m₀ κ (β₂ - rapidityStep κ L) 0 t a * hatSpinor m₀ κ β₁ x₂ t b := by
  rw [twoParticlePsi_gt hx₂]
  have h1 : hatSpinor m₀ κ β₁ L t a = hatSpinor m₀ κ (β₁ - rapidityStep κ L) 0 t a := by
    simpa using hatSpinor_winding_aux m₀ κ L β₁ 0 t a
  have h2 : hatSpinor m₀ κ β₂ L t a = hatSpinor m₀ κ (β₂ - rapidityStep κ L) 0 t a := by
    simpa using hatSpinor_winding_aux m₀ κ L β₂ 0 t a
  rw [h1, h2]

/-- Boundary trace of `twoParticlePsi` at $x_1 = 0$ for $0 < x_2$. -/
theorem twoParticlePsi_at_zero_fst {m₀ κ β₁ β₂ x₂ t : ℝ} (hx₂ : 0 < x₂)
    (A₁₂ A₂₁ : ℂ) (a b : SpinorComp) :
    twoParticlePsi m₀ κ β₁ β₂ A₁₂ A₂₁ 0 x₂ t a b =
      A₁₂ * hatSpinor m₀ κ β₁ 0 t a * hatSpinor m₀ κ β₂ x₂ t b -
        A₂₁ * hatSpinor m₀ κ β₂ 0 t a * hatSpinor m₀ κ β₁ x₂ t b :=
  twoParticlePsi_lt hx₂ a b

/-- Winding of `twoParticlePsi` at $x_2 = L$ ($x_1 < L$): shifting $x_2 = 0 + L$ translates
each spinor at $L$ to rapidity $\beta_j - p$ at $0$. -/
theorem twoParticlePsi_winding_snd {m₀ κ L β₁ β₂ x₁ t : ℝ} (hx₁ : x₁ < L)
    (A₁₂ A₂₁ : ℂ) (a b : SpinorComp) :
    twoParticlePsi m₀ κ β₁ β₂ A₁₂ A₂₁ x₁ L t a b =
      A₁₂ * hatSpinor m₀ κ β₁ x₁ t a * hatSpinor m₀ κ (β₂ - rapidityStep κ L) 0 t b -
        A₂₁ * hatSpinor m₀ κ β₂ x₁ t a * hatSpinor m₀ κ (β₁ - rapidityStep κ L) 0 t b := by
  rw [twoParticlePsi_lt hx₁]
  have h1 : hatSpinor m₀ κ β₂ L t b = hatSpinor m₀ κ (β₂ - rapidityStep κ L) 0 t b := by
    simpa using hatSpinor_winding_aux m₀ κ L β₂ 0 t b
  have h2 : hatSpinor m₀ κ β₁ L t b = hatSpinor m₀ κ (β₁ - rapidityStep κ L) 0 t b := by
    simpa using hatSpinor_winding_aux m₀ κ L β₁ 0 t b
  rw [h1, h2]

/-- Boundary trace of `twoParticlePsi` at $x_2 = 0$ for $0 < x_1$. -/
theorem twoParticlePsi_at_zero_snd {m₀ κ β₁ β₂ x₁ t : ℝ} (hx₁ : 0 < x₁)
    (A₁₂ A₂₁ : ℂ) (a b : SpinorComp) :
    twoParticlePsi m₀ κ β₁ β₂ A₁₂ A₂₁ x₁ 0 t a b =
      A₂₁ * hatSpinor m₀ κ β₁ x₁ t a * hatSpinor m₀ κ β₂ 0 t b -
        A₁₂ * hatSpinor m₀ κ β₂ x₁ t a * hatSpinor m₀ κ β₁ 0 t b :=
  twoParticlePsi_gt hx₁ a b

private lemma sum_Icc_sub_one (M : ℕ) (f : ℤ → ℂ) :
    (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f (n - 1)) =
      (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f n) + (f (-(M : ℤ) - 1) - f (M : ℤ)) := by
  have hmap :
      (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f (n - 1)) =
        ∑ m ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).map (Equiv.subRight (1 : ℤ)).toEmbedding, f m := by
    rw [Finset.sum_map]; rfl
  have him :
      (Finset.Icc (-(M : ℤ)) (M : ℤ)).map (Equiv.subRight (1 : ℤ)).toEmbedding =
        Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) - 1) := by
    ext m; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.subRight_apply, Finset.mem_Icc]
    exact ⟨fun ⟨n, ⟨h1, h2⟩, hn⟩ ↦ ⟨by omega, by omega⟩,
      fun ⟨h1, h2⟩ ↦ ⟨m + 1, ⟨by omega, by omega⟩, by omega⟩⟩
  have hL :
      Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) - 1) =
        insert (-(M : ℤ) - 1) (Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotL : -(M : ℤ) - 1 ∉ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1) := by
    simp only [Finset.mem_Icc]; omega
  have hR :
      Finset.Icc (-(M : ℤ)) (M : ℤ) =
        insert (M : ℤ) (Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotR : (M : ℤ) ∉ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [hmap, him, hL, Finset.sum_insert hnotL, hR, Finset.sum_insert hnotR]
  ring

/-- Finite-cutoff rapidity-lattice seam identity under $x_1 = L \leftrightarrow 0$ for
$0 < x_2 < L$, exposing the boundary slice differences at $\pm M$. -/
theorem twoParticlePsi_sum_Icc_fst {m₀ κ L β₁₀ β₂₀ x₂ t : ℝ} (M : ℕ)
    (hx₂0 : 0 < x₂) (hx₂L : x₂ < L) {A₁₂ A₂₁ : ℝ → ℝ → ℂ} (a b : SpinorComp)
    (hseam1 : ∀ β₁ β₂, A₁₂ (β₁ - rapidityStep κ L) β₂ = A₂₁ β₁ β₂)
    (hseam2 : ∀ β₁ β₂, A₂₁ β₁ (β₂ - rapidityStep κ L) = A₁₂ β₁ β₂) :
    (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ),
      twoParticlePsi m₀ κ
        (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ))
        (A₁₂ (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ)))
        (A₂₁ (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ)))
        L x₂ t a b) =
      (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ),
        twoParticlePsi m₀ κ
          (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ))
          (A₁₂ (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ)))
          (A₂₁ (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ)))
          0 x₂ t a b) +
      (∑ n₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (A₁₂ (β₁₀ + rapidityStep κ L * ((-(M : ℤ) - 1 : ℤ) : ℝ))
            (β₂₀ + rapidityStep κ L * (n₂ : ℝ)) *
          hatSpinor m₀ κ (β₁₀ + rapidityStep κ L * ((-(M : ℤ) - 1 : ℤ) : ℝ)) 0 t a *
          hatSpinor m₀ κ (β₂₀ + rapidityStep κ L * (n₂ : ℝ)) x₂ t b -
        A₁₂ (β₁₀ + rapidityStep κ L * ((M : ℤ) : ℝ)) (β₂₀ + rapidityStep κ L * (n₂ : ℝ)) *
          hatSpinor m₀ κ (β₁₀ + rapidityStep κ L * ((M : ℤ) : ℝ)) 0 t a *
          hatSpinor m₀ κ (β₂₀ + rapidityStep κ L * (n₂ : ℝ)) x₂ t b)) -
      (∑ n₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (A₂₁ (β₁₀ + rapidityStep κ L * (n₁ : ℝ))
            (β₂₀ + rapidityStep κ L * ((-(M : ℤ) - 1 : ℤ) : ℝ)) *
          hatSpinor m₀ κ (β₂₀ + rapidityStep κ L * ((-(M : ℤ) - 1 : ℤ) : ℝ)) 0 t a *
          hatSpinor m₀ κ (β₁₀ + rapidityStep κ L * (n₁ : ℝ)) x₂ t b -
        A₂₁ (β₁₀ + rapidityStep κ L * (n₁ : ℝ)) (β₂₀ + rapidityStep κ L * ((M : ℤ) : ℝ)) *
          hatSpinor m₀ κ (β₂₀ + rapidityStep κ L * ((M : ℤ) : ℝ)) 0 t a *
          hatSpinor m₀ κ (β₁₀ + rapidityStep κ L * (n₁ : ℝ)) x₂ t b)) := by
  let p := rapidityStep κ L
  let β₁ : ℤ → ℝ := fun n ↦ β₁₀ + p * (n : ℝ)
  let β₂ : ℤ → ℝ := fun n ↦ β₂₀ + p * (n : ℝ)
  let G₁ : ℤ → ℤ → ℂ := fun n₁ n₂ ↦
    A₁₂ (β₁ n₁) (β₂ n₂) * hatSpinor m₀ κ (β₁ n₁) 0 t a * hatSpinor m₀ κ (β₂ n₂) x₂ t b
  let G₂ : ℤ → ℤ → ℂ := fun n₁ n₂ ↦
    A₂₁ (β₁ n₁) (β₂ n₂) * hatSpinor m₀ κ (β₂ n₂) 0 t a * hatSpinor m₀ κ (β₁ n₁) x₂ t b
  have hL : ∀ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ),
      twoParticlePsi m₀ κ (β₁ n.1) (β₂ n.2) (A₁₂ (β₁ n.1) (β₂ n.2)) (A₂₁ (β₁ n.1) (β₂ n.2))
        L x₂ t a b = G₁ (n.1 - 1) n.2 - G₂ n.1 (n.2 - 1) := by
    rintro ⟨n₁, n₂⟩ _
    rw [twoParticlePsi_winding_fst hx₂L]
    have h1a : β₁ n₁ - rapidityStep κ L = β₁ (n₁ - 1) := by
      dsimp only [β₁, p]; push_cast; ring
    have h2a : β₂ n₂ - rapidityStep κ L = β₂ (n₂ - 1) := by
      dsimp only [β₂, p]; push_cast; ring
    have hs1 : A₂₁ (β₁ n₁) (β₂ n₂) = A₁₂ (β₁ (n₁ - 1)) (β₂ n₂) := by
      rw [← h1a]; exact (hseam1 (β₁ n₁) (β₂ n₂)).symm
    have hs2 : A₁₂ (β₁ n₁) (β₂ n₂) = A₂₁ (β₁ n₁) (β₂ (n₂ - 1)) := by
      rw [← h2a]; exact (hseam2 (β₁ n₁) (β₂ n₂)).symm
    change _ = G₁ (n₁ - 1) n₂ - G₂ n₁ (n₂ - 1)
    dsimp only [G₁, G₂]
    rw [hs1, hs2, h1a, h2a]
  have h0 : ∀ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ),
      twoParticlePsi m₀ κ (β₁ n.1) (β₂ n.2) (A₁₂ (β₁ n.1) (β₂ n.2)) (A₂₁ (β₁ n.1) (β₂ n.2))
        0 x₂ t a b = G₁ n.1 n.2 - G₂ n.1 n.2 :=
    fun n _ ↦ twoParticlePsi_at_zero_fst hx₂0 _ _ a b
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl h0, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  have h1 :
      (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ), G₁ (n.1 - 1) n.2) =
        (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ), G₁ n.1 n.2) +
          ∑ n₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (G₁ (-(M : ℤ) - 1) n₂ - G₁ (M : ℤ) n₂) := by
    rw [Finset.sum_product_right, Finset.sum_product_right]
    have h1' :
        (∑ n₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ∑ n₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), G₁ (n₁ - 1) n₂) =
        ∑ n₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ((∑ n₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), G₁ n₁ n₂) +
            (G₁ (-(M : ℤ) - 1) n₂ - G₁ (M : ℤ) n₂)) :=
      Finset.sum_congr rfl fun n₂ _ ↦ sum_Icc_sub_one M (fun n₁ ↦ G₁ n₁ n₂)
    rw [h1', Finset.sum_add_distrib]
  have h2 :
      (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ), G₂ n.1 (n.2 - 1)) =
        (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ), G₂ n.1 n.2) +
          ∑ n₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (G₂ n₁ (-(M : ℤ) - 1) - G₂ n₁ (M : ℤ)) := by
    rw [Finset.sum_product, Finset.sum_product]
    have h2' :
        (∑ n₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ∑ n₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), G₂ n₁ (n₂ - 1)) =
        ∑ n₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ((∑ n₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), G₂ n₁ n₂) +
            (G₂ n₁ (-(M : ℤ) - 1) - G₂ n₁ (M : ℤ))) :=
      Finset.sum_congr rfl fun n₁ _ ↦ sum_Icc_sub_one M (fun n₂ ↦ G₂ n₁ n₂)
    rw [h2', Finset.sum_add_distrib]
  rw [h1, h2]
  change _ = _ + ∑ n₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (G₁ (-(M : ℤ) - 1) n₂ - G₁ (M : ℤ) n₂) -
    ∑ n₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (G₂ n₁ (-(M : ℤ) - 1) - G₂ n₁ (M : ℤ))
  ring

/-- Finite-cutoff rapidity-lattice seam identity under $x_2 = L \leftrightarrow 0$ for
$0 < x_1 < L$, exposing the boundary slice differences at $\pm M$. -/
theorem twoParticlePsi_sum_Icc_snd {m₀ κ L β₁₀ β₂₀ x₁ t : ℝ} (M : ℕ)
    (hx₁0 : 0 < x₁) (hx₁L : x₁ < L) {A₁₂ A₂₁ : ℝ → ℝ → ℂ} (a b : SpinorComp)
    (hseam1 : ∀ β₁ β₂, A₁₂ (β₁ - rapidityStep κ L) β₂ = A₂₁ β₁ β₂)
    (hseam2 : ∀ β₁ β₂, A₂₁ β₁ (β₂ - rapidityStep κ L) = A₁₂ β₁ β₂) :
    (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ),
      twoParticlePsi m₀ κ
        (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ))
        (A₁₂ (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ)))
        (A₂₁ (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ)))
        x₁ L t a b) =
      (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ),
        twoParticlePsi m₀ κ
          (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ))
          (A₁₂ (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ)))
          (A₂₁ (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ)))
          x₁ 0 t a b) +
      (∑ n₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (A₂₁ (β₁₀ + rapidityStep κ L * (n₁ : ℝ))
            (β₂₀ + rapidityStep κ L * ((-(M : ℤ) - 1 : ℤ) : ℝ)) *
          hatSpinor m₀ κ (β₁₀ + rapidityStep κ L * (n₁ : ℝ)) x₁ t a *
          hatSpinor m₀ κ (β₂₀ + rapidityStep κ L * ((-(M : ℤ) - 1 : ℤ) : ℝ)) 0 t b -
        A₂₁ (β₁₀ + rapidityStep κ L * (n₁ : ℝ)) (β₂₀ + rapidityStep κ L * ((M : ℤ) : ℝ)) *
          hatSpinor m₀ κ (β₁₀ + rapidityStep κ L * (n₁ : ℝ)) x₁ t a *
          hatSpinor m₀ κ (β₂₀ + rapidityStep κ L * ((M : ℤ) : ℝ)) 0 t b)) -
      (∑ n₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (A₁₂ (β₁₀ + rapidityStep κ L * ((-(M : ℤ) - 1 : ℤ) : ℝ))
            (β₂₀ + rapidityStep κ L * (n₂ : ℝ)) *
          hatSpinor m₀ κ (β₂₀ + rapidityStep κ L * (n₂ : ℝ)) x₁ t a *
          hatSpinor m₀ κ (β₁₀ + rapidityStep κ L * ((-(M : ℤ) - 1 : ℤ) : ℝ)) 0 t b -
        A₁₂ (β₁₀ + rapidityStep κ L * ((M : ℤ) : ℝ)) (β₂₀ + rapidityStep κ L * (n₂ : ℝ)) *
          hatSpinor m₀ κ (β₂₀ + rapidityStep κ L * (n₂ : ℝ)) x₁ t a *
          hatSpinor m₀ κ (β₁₀ + rapidityStep κ L * ((M : ℤ) : ℝ)) 0 t b)) := by
  let p := rapidityStep κ L
  let β₁ : ℤ → ℝ := fun n ↦ β₁₀ + p * (n : ℝ)
  let β₂ : ℤ → ℝ := fun n ↦ β₂₀ + p * (n : ℝ)
  let G₁ : ℤ → ℤ → ℂ := fun n₁ n₂ ↦
    A₂₁ (β₁ n₁) (β₂ n₂) * hatSpinor m₀ κ (β₁ n₁) x₁ t a * hatSpinor m₀ κ (β₂ n₂) 0 t b
  let G₂ : ℤ → ℤ → ℂ := fun n₁ n₂ ↦
    A₁₂ (β₁ n₁) (β₂ n₂) * hatSpinor m₀ κ (β₂ n₂) x₁ t a * hatSpinor m₀ κ (β₁ n₁) 0 t b
  have hL : ∀ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ),
      twoParticlePsi m₀ κ (β₁ n.1) (β₂ n.2) (A₁₂ (β₁ n.1) (β₂ n.2)) (A₂₁ (β₁ n.1) (β₂ n.2))
        x₁ L t a b = G₁ n.1 (n.2 - 1) - G₂ (n.1 - 1) n.2 := by
    rintro ⟨n₁, n₂⟩ _
    rw [twoParticlePsi_winding_snd hx₁L]
    have h1a : β₁ n₁ - rapidityStep κ L = β₁ (n₁ - 1) := by
      dsimp only [β₁, p]; push_cast; ring
    have h2a : β₂ n₂ - rapidityStep κ L = β₂ (n₂ - 1) := by
      dsimp only [β₂, p]; push_cast; ring
    have hs1 : A₁₂ (β₁ n₁) (β₂ n₂) = A₂₁ (β₁ n₁) (β₂ (n₂ - 1)) := by
      rw [← h2a]; exact (hseam2 (β₁ n₁) (β₂ n₂)).symm
    have hs2 : A₂₁ (β₁ n₁) (β₂ n₂) = A₁₂ (β₁ (n₁ - 1)) (β₂ n₂) := by
      rw [← h1a]; exact (hseam1 (β₁ n₁) (β₂ n₂)).symm
    change _ = G₁ n₁ (n₂ - 1) - G₂ (n₁ - 1) n₂
    dsimp only [G₁, G₂]
    rw [hs1, hs2, h1a, h2a]
  have h0 : ∀ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ),
      twoParticlePsi m₀ κ (β₁ n.1) (β₂ n.2) (A₁₂ (β₁ n.1) (β₂ n.2)) (A₂₁ (β₁ n.1) (β₂ n.2))
        x₁ 0 t a b = G₁ n.1 n.2 - G₂ n.1 n.2 :=
    fun n _ ↦ twoParticlePsi_at_zero_snd hx₁0 _ _ a b
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl h0, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  have h1 :
      (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ), G₁ n.1 (n.2 - 1)) =
        (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ), G₁ n.1 n.2) +
          ∑ n₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (G₁ n₁ (-(M : ℤ) - 1) - G₁ n₁ (M : ℤ)) := by
    rw [Finset.sum_product, Finset.sum_product]
    have h1' :
        (∑ n₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ∑ n₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), G₁ n₁ (n₂ - 1)) =
        ∑ n₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ((∑ n₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), G₁ n₁ n₂) +
            (G₁ n₁ (-(M : ℤ) - 1) - G₁ n₁ (M : ℤ))) :=
      Finset.sum_congr rfl fun n₁ _ ↦ sum_Icc_sub_one M (fun n₂ ↦ G₁ n₁ n₂)
    rw [h1', Finset.sum_add_distrib]
  have h2 :
      (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ), G₂ (n.1 - 1) n.2) =
        (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ), G₂ n.1 n.2) +
          ∑ n₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (G₂ (-(M : ℤ) - 1) n₂ - G₂ (M : ℤ) n₂) := by
    rw [Finset.sum_product_right, Finset.sum_product_right]
    have h2' :
        (∑ n₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ∑ n₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), G₂ (n₁ - 1) n₂) =
        ∑ n₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ((∑ n₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), G₂ n₁ n₂) +
            (G₂ (-(M : ℤ) - 1) n₂ - G₂ (M : ℤ) n₂)) :=
      Finset.sum_congr rfl fun n₂ _ ↦ sum_Icc_sub_one M (fun n₁ ↦ G₂ n₁ n₂)
    rw [h2', Finset.sum_add_distrib]
  rw [h1, h2]
  change _ = _ + ∑ n₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (G₁ n₁ (-(M : ℤ) - 1) - G₁ n₁ (M : ℤ)) -
    ∑ n₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (G₂ (-(M : ℤ) - 1) n₂ - G₂ (M : ℤ) n₂)
  ring

/-- Analytically damped two-particle coordinate Bethe-ansatz wavefunction built from
`dampedHatSpinor κ z` ($\mathrm{Re}\, z > 0$). -/
noncomputable def dampedTwoParticlePsi (κ : ℝ) (z : ℂ) (β₁ β₂ : ℝ) (A₁₂ A₂₁ : ℂ)
    (x₁ x₂ t : ℝ) (a b : SpinorComp) : ℂ :=
  dampedHatSpinor κ z β₁ x₁ t a * dampedHatSpinor κ z β₂ x₂ t b *
      (A₁₂ * heaviside (x₂ - x₁) + A₂₁ * heaviside (x₁ - x₂)) -
    dampedHatSpinor κ z β₁ x₂ t b * dampedHatSpinor κ z β₂ x₁ t a *
      (A₁₂ * heaviside (x₁ - x₂) + A₂₁ * heaviside (x₂ - x₁))

theorem dampedTwoParticlePsi_def (κ : ℝ) (z : ℂ) (β₁ β₂ : ℝ) (A₁₂ A₂₁ : ℂ)
    (x₁ x₂ t : ℝ) (a b : SpinorComp) :
    dampedTwoParticlePsi κ z β₁ β₂ A₁₂ A₂₁ x₁ x₂ t a b =
      dampedHatSpinor κ z β₁ x₁ t a * dampedHatSpinor κ z β₂ x₂ t b *
          (A₁₂ * heaviside (x₂ - x₁) + A₂₁ * heaviside (x₁ - x₂)) -
        dampedHatSpinor κ z β₁ x₂ t b * dampedHatSpinor κ z β₂ x₁ t a *
          (A₁₂ * heaviside (x₁ - x₂) + A₂₁ * heaviside (x₂ - x₁)) := by rfl

theorem dampedTwoParticlePsi_lt {κ : ℝ} {z : ℂ} {β₁ β₂ : ℝ} {A₁₂ A₂₁ : ℂ}
    {x₁ x₂ t : ℝ} (hx : x₁ < x₂) (a b : SpinorComp) :
    dampedTwoParticlePsi κ z β₁ β₂ A₁₂ A₂₁ x₁ x₂ t a b =
      A₁₂ * dampedHatSpinor κ z β₁ x₁ t a * dampedHatSpinor κ z β₂ x₂ t b -
        A₂₁ * dampedHatSpinor κ z β₂ x₁ t a * dampedHatSpinor κ z β₁ x₂ t b := by
  rw [dampedTwoParticlePsi_def, heaviside_of_pos (sub_pos.mpr hx),
    heaviside_of_nonpos (sub_nonpos.mpr hx.le)]
  ring

theorem dampedTwoParticlePsi_gt {κ : ℝ} {z : ℂ} {β₁ β₂ : ℝ} {A₁₂ A₂₁ : ℂ}
    {x₁ x₂ t : ℝ} (hx : x₂ < x₁) (a b : SpinorComp) :
    dampedTwoParticlePsi κ z β₁ β₂ A₁₂ A₂₁ x₁ x₂ t a b =
      A₂₁ * dampedHatSpinor κ z β₁ x₁ t a * dampedHatSpinor κ z β₂ x₂ t b -
        A₁₂ * dampedHatSpinor κ z β₂ x₁ t a * dampedHatSpinor κ z β₁ x₂ t b := by
  rw [dampedTwoParticlePsi_def, heaviside_of_pos (sub_pos.mpr hx),
    heaviside_of_nonpos (sub_nonpos.mpr hx.le)]
  ring

private lemma summable_prod_mul_of_nonneg {f₁ f₂ : ℤ → ℝ}
    (hf₁ : ∀ n, 0 ≤ f₁ n) (hf₂ : ∀ n, 0 ≤ f₂ n) (h₁ : Summable f₁) (h₂ : Summable f₂) :
    Summable fun n : ℤ × ℤ ↦ f₁ n.1 * f₂ n.2 := by
  refine (summable_prod_of_nonneg (f := fun n : ℤ × ℤ ↦ f₁ n.1 * f₂ n.2)
    fun n ↦ mul_nonneg (hf₁ n.1) (hf₂ n.2)).mpr ⟨fun n₁ ↦ h₂.mul_left (f₁ n₁), ?_⟩
  have hts : (fun n₁ : ℤ ↦ ∑' n₂ : ℤ, f₁ n₁ * f₂ n₂) = fun n₁ ↦ f₁ n₁ * ∑' n₂, f₂ n₂ :=
    funext fun _ ↦ tsum_mul_left
  rw [hts]
  exact h₁.mul_right _

private lemma dampedTwoParticlePsi_block_summable {κ L C : ℝ} {z : ℂ}
    (hz : 0 < z.re) (hκ : κ ≠ 0) (hL : L ≠ 0) (β₁₀ β₂₀ x₁ x₂ t : ℝ)
    (a b : SpinorComp) (A : ℝ → ℝ → ℂ)
    (hA : ∀ n : ℤ × ℤ, ‖A (β₁₀ + rapidityStep κ L * (n.1 : ℝ))
      (β₂₀ + rapidityStep κ L * (n.2 : ℝ))‖ ≤ C) :
    Summable fun n : ℤ × ℤ ↦
      A (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ)) *
        dampedHatSpinor κ z (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) x₁ t a *
        dampedHatSpinor κ z (β₂₀ + rapidityStep κ L * (n.2 : ℝ)) x₂ t b := by
  have hp : rapidityStep κ L ≠ 0 := by rw [rapidityStep_def]; exact mul_ne_zero hκ hL
  have h1 := summable_norm_dampedHatSpinor_lattice κ hz hp β₁₀ x₁ t a
  have h2 := summable_norm_dampedHatSpinor_lattice κ hz hp β₂₀ x₂ t b
  have hprod := summable_prod_mul_of_nonneg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) h1 h2
  refine Summable.of_norm_bounded (hprod.mul_left C) fun n ↦ ?_
  rw [norm_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (hA n) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Unconditional lattice summability of `dampedTwoParticlePsi` over $\mathbb{Z} \times \mathbb{Z}$
for $\mathrm{Re}\, z > 0$, $\kappa \ne 0$, $L \ne 0$, and any bounded lattice amplitudes
$A_{12}, A_{21}$. -/
theorem dampedTwoParticlePsi_lattice_summable {κ L β₁₀ β₂₀ x₁ x₂ t C : ℝ} {z : ℂ}
    (hz : 0 < z.re) (hκ : κ ≠ 0) (hL : L ≠ 0) {A₁₂ A₂₁ : ℝ → ℝ → ℂ}
    (a b : SpinorComp)
    (hA₁₂ : ∀ n : ℤ × ℤ, ‖A₁₂ (β₁₀ + rapidityStep κ L * (n.1 : ℝ))
      (β₂₀ + rapidityStep κ L * (n.2 : ℝ))‖ ≤ C)
    (hA₂₁ : ∀ n : ℤ × ℤ, ‖A₂₁ (β₁₀ + rapidityStep κ L * (n.1 : ℝ))
      (β₂₀ + rapidityStep κ L * (n.2 : ℝ))‖ ≤ C) :
    Summable fun n : ℤ × ℤ ↦
      dampedTwoParticlePsi κ z (β₁₀ + rapidityStep κ L * (n.1 : ℝ))
        (β₂₀ + rapidityStep κ L * (n.2 : ℝ))
        (A₁₂ (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ)))
        (A₂₁ (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ)))
        x₁ x₂ t a b := by
  have hb₁ := dampedTwoParticlePsi_block_summable hz hκ hL β₁₀ β₂₀ x₁ x₂ t a b A₁₂ hA₁₂
  have hb₂ := dampedTwoParticlePsi_block_summable hz hκ hL β₁₀ β₂₀ x₁ x₂ t a b A₂₁ hA₂₁
  have hb₃ := dampedTwoParticlePsi_block_summable hz hκ hL β₁₀ β₂₀ x₂ x₁ t b a A₁₂ hA₁₂
  have hb₄ := dampedTwoParticlePsi_block_summable hz hκ hL β₁₀ β₂₀ x₂ x₁ t b a A₂₁ hA₂₁
  refine (((hb₁.mul_right (heaviside (x₂ - x₁) : ℂ)).add
      (hb₂.mul_right (heaviside (x₁ - x₂) : ℂ))).sub
    ((hb₃.mul_right (heaviside (x₁ - x₂) : ℂ)).add
      (hb₄.mul_right (heaviside (x₂ - x₁) : ℂ)))).congr fun n ↦ ?_
  rw [dampedTwoParticlePsi_def]
  ring

private lemma dampedTwoParticlePsi_tsum_sub_shift {G₁ G₂ : ℤ × ℤ → ℂ} (e₁ e₂ : ℤ × ℤ ≃ ℤ × ℤ)
    (h1 : Summable G₁) (h2 : Summable G₂) :
    (∑' n : ℤ × ℤ, ((G₁ ∘ e₁.symm) n - (G₂ ∘ e₂.symm) n)) = ∑' n : ℤ × ℤ, (G₁ n - G₂ n) := by
  rw [((e₁.symm.summable_iff).mpr h1).tsum_sub ((e₂.symm.summable_iff).mpr h2), h1.tsum_sub h2]
  simp only [Function.comp_apply]
  rw [e₁.symm.tsum_eq G₁, e₂.symm.tsum_eq G₂]

/-- Convergent periodic seam invariance of the analytically damped two-particle rapidity-lattice
sum under $x_1 = L \leftrightarrow 0$ for $\mathrm{Re}\, z > 0$, $\kappa \ne 0$, $0 < x_2 < L$,
and bounded amplitudes $A_{12}, A_{21}$. -/
theorem dampedTwoParticlePsi_lattice_tsum_fst {κ L β₁₀ β₂₀ x₂ t C : ℝ} {z : ℂ}
    (hz : 0 < z.re) (hκ : κ ≠ 0) (hx₂0 : 0 < x₂) (hx₂L : x₂ < L)
    {A₁₂ A₂₁ : ℝ → ℝ → ℂ} (a b : SpinorComp)
    (hseam1 : ∀ β₁ β₂, A₁₂ (β₁ - rapidityStep κ L) β₂ = A₂₁ β₁ β₂)
    (hseam2 : ∀ β₁ β₂, A₂₁ β₁ (β₂ - rapidityStep κ L) = A₁₂ β₁ β₂)
    (hA₁₂ : ∀ n : ℤ × ℤ, ‖A₁₂ (β₁₀ + rapidityStep κ L * (n.1 : ℝ))
      (β₂₀ + rapidityStep κ L * (n.2 : ℝ))‖ ≤ C)
    (hA₂₁ : ∀ n : ℤ × ℤ, ‖A₂₁ (β₁₀ + rapidityStep κ L * (n.1 : ℝ))
      (β₂₀ + rapidityStep κ L * (n.2 : ℝ))‖ ≤ C) :
    (∑' n : ℤ × ℤ, dampedTwoParticlePsi κ z
      (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ))
      (A₁₂ (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ)))
      (A₂₁ (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ)))
      L x₂ t a b) =
    (∑' n : ℤ × ℤ, dampedTwoParticlePsi κ z
      (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ))
      (A₁₂ (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ)))
      (A₂₁ (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ)))
      0 x₂ t a b) := by
  have hLne : L ≠ 0 := (hx₂0.trans hx₂L).ne'
  let p := rapidityStep κ L
  let β₁ : ℤ → ℝ := fun n ↦ β₁₀ + p * (n : ℝ)
  let β₂ : ℤ → ℝ := fun n ↦ β₂₀ + p * (n : ℝ)
  let G₁ : ℤ × ℤ → ℂ := fun n ↦
    A₁₂ (β₁ n.1) (β₂ n.2) * dampedHatSpinor κ z (β₁ n.1) 0 t a *
      dampedHatSpinor κ z (β₂ n.2) x₂ t b
  let G₂ : ℤ × ℤ → ℂ := fun n ↦
    A₂₁ (β₁ n.1) (β₂ n.2) * dampedHatSpinor κ z (β₂ n.2) 0 t a *
      dampedHatSpinor κ z (β₁ n.1) x₂ t b
  let e₁ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.addRight (1 : ℤ)) (Equiv.refl ℤ)
  let e₂ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight (1 : ℤ))
  have hsum1 : Summable G₁ :=
    dampedTwoParticlePsi_block_summable hz hκ hLne β₁₀ β₂₀ 0 x₂ t a b A₁₂ hA₁₂
  have hsum2 : Summable G₂ :=
    ((dampedTwoParticlePsi_block_summable hz hκ hLne β₂₀ β₁₀ 0 x₂ t a b
      (fun v u ↦ A₂₁ u v) (fun ⟨n₂, n₁⟩ ↦ hA₂₁ ⟨n₁, n₂⟩)).comp_injective
      Prod.swap_injective).congr fun ⟨n₁, n₂⟩ ↦ rfl
  have htermL : ∀ n : ℤ × ℤ,
      dampedTwoParticlePsi κ z (β₁ n.1) (β₂ n.2) (A₁₂ (β₁ n.1) (β₂ n.2))
        (A₂₁ (β₁ n.1) (β₂ n.2)) L x₂ t a b = (G₁ ∘ e₁.symm) n - (G₂ ∘ e₂.symm) n := by
    rintro ⟨n₁, n₂⟩
    rw [dampedTwoParticlePsi_gt hx₂L]
    have hL0 : L = 0 + L := (zero_add L).symm
    have h1a : β₁ n₁ - rapidityStep κ L = β₁ (n₁ - 1) := by
      dsimp only [β₁, p]; push_cast; ring
    have h2a : β₂ n₂ - rapidityStep κ L = β₂ (n₂ - 1) := by
      dsimp only [β₂, p]; push_cast; ring
    have hs1 : A₂₁ (β₁ n₁) (β₂ n₂) = A₁₂ (β₁ (n₁ - 1)) (β₂ n₂) := by
      rw [← h1a]; exact (hseam1 (β₁ n₁) (β₂ n₂)).symm
    have hs2 : A₁₂ (β₁ n₁) (β₂ n₂) = A₂₁ (β₁ n₁) (β₂ (n₂ - 1)) := by
      rw [← h2a]; exact (hseam2 (β₁ n₁) (β₂ n₂)).symm
    rw [hL0, dampedHatSpinor_winding, dampedHatSpinor_winding]
    change _ = G₁ (n₁ + -1, n₂) - G₂ (n₁, n₂ + -1)
    dsimp only [G₁, G₂]
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, hs1, hs2, h1a, h2a]
  have hterm0 : ∀ n : ℤ × ℤ,
      dampedTwoParticlePsi κ z (β₁ n.1) (β₂ n.2) (A₁₂ (β₁ n.1) (β₂ n.2))
        (A₂₁ (β₁ n.1) (β₂ n.2)) 0 x₂ t a b = G₁ n - G₂ n :=
    fun n ↦ dampedTwoParticlePsi_lt hx₂0 a b
  rw [tsum_congr htermL, tsum_congr hterm0]
  exact dampedTwoParticlePsi_tsum_sub_shift e₁ e₂ hsum1 hsum2

/-- Convergent periodic seam invariance of the analytically damped two-particle rapidity-lattice
sum under $x_2 = L \leftrightarrow 0$ for $\mathrm{Re}\, z > 0$, $\kappa \ne 0$, $0 < x_1 < L$,
and bounded amplitudes $A_{12}, A_{21}$. -/
theorem dampedTwoParticlePsi_lattice_tsum_snd {κ L β₁₀ β₂₀ x₁ t C : ℝ} {z : ℂ}
    (hz : 0 < z.re) (hκ : κ ≠ 0) (hx₁0 : 0 < x₁) (hx₁L : x₁ < L)
    {A₁₂ A₂₁ : ℝ → ℝ → ℂ} (a b : SpinorComp)
    (hseam1 : ∀ β₁ β₂, A₁₂ (β₁ - rapidityStep κ L) β₂ = A₂₁ β₁ β₂)
    (hseam2 : ∀ β₁ β₂, A₂₁ β₁ (β₂ - rapidityStep κ L) = A₁₂ β₁ β₂)
    (hA₁₂ : ∀ n : ℤ × ℤ, ‖A₁₂ (β₁₀ + rapidityStep κ L * (n.1 : ℝ))
      (β₂₀ + rapidityStep κ L * (n.2 : ℝ))‖ ≤ C)
    (hA₂₁ : ∀ n : ℤ × ℤ, ‖A₂₁ (β₁₀ + rapidityStep κ L * (n.1 : ℝ))
      (β₂₀ + rapidityStep κ L * (n.2 : ℝ))‖ ≤ C) :
    (∑' n : ℤ × ℤ, dampedTwoParticlePsi κ z
      (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ))
      (A₁₂ (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ)))
      (A₂₁ (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ)))
      x₁ L t a b) =
    (∑' n : ℤ × ℤ, dampedTwoParticlePsi κ z
      (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ))
      (A₁₂ (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ)))
      (A₂₁ (β₁₀ + rapidityStep κ L * (n.1 : ℝ)) (β₂₀ + rapidityStep κ L * (n.2 : ℝ)))
      x₁ 0 t a b) := by
  have hLne : L ≠ 0 := (hx₁0.trans hx₁L).ne'
  let p := rapidityStep κ L
  let β₁ : ℤ → ℝ := fun n ↦ β₁₀ + p * (n : ℝ)
  let β₂ : ℤ → ℝ := fun n ↦ β₂₀ + p * (n : ℝ)
  let G₁ : ℤ × ℤ → ℂ := fun n ↦
    A₂₁ (β₁ n.1) (β₂ n.2) * dampedHatSpinor κ z (β₁ n.1) x₁ t a *
      dampedHatSpinor κ z (β₂ n.2) 0 t b
  let G₂ : ℤ × ℤ → ℂ := fun n ↦
    A₁₂ (β₁ n.1) (β₂ n.2) * dampedHatSpinor κ z (β₂ n.2) x₁ t a *
      dampedHatSpinor κ z (β₁ n.1) 0 t b
  let e₁ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight (1 : ℤ))
  let e₂ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.addRight (1 : ℤ)) (Equiv.refl ℤ)
  have hsum1 : Summable G₁ :=
    dampedTwoParticlePsi_block_summable hz hκ hLne β₁₀ β₂₀ x₁ 0 t a b A₂₁ hA₂₁
  have hsum2 : Summable G₂ :=
    ((dampedTwoParticlePsi_block_summable hz hκ hLne β₂₀ β₁₀ x₁ 0 t a b
      (fun v u ↦ A₁₂ u v) (fun ⟨n₂, n₁⟩ ↦ hA₁₂ ⟨n₁, n₂⟩)).comp_injective
      Prod.swap_injective).congr fun ⟨n₁, n₂⟩ ↦ rfl
  have htermL : ∀ n : ℤ × ℤ,
      dampedTwoParticlePsi κ z (β₁ n.1) (β₂ n.2) (A₁₂ (β₁ n.1) (β₂ n.2))
        (A₂₁ (β₁ n.1) (β₂ n.2)) x₁ L t a b = (G₁ ∘ e₁.symm) n - (G₂ ∘ e₂.symm) n := by
    rintro ⟨n₁, n₂⟩
    rw [dampedTwoParticlePsi_lt hx₁L]
    have hL0 : L = 0 + L := (zero_add L).symm
    have h1a : β₁ n₁ - rapidityStep κ L = β₁ (n₁ - 1) := by
      dsimp only [β₁, p]; push_cast; ring
    have h2a : β₂ n₂ - rapidityStep κ L = β₂ (n₂ - 1) := by
      dsimp only [β₂, p]; push_cast; ring
    have hs1 : A₁₂ (β₁ n₁) (β₂ n₂) = A₂₁ (β₁ n₁) (β₂ (n₂ - 1)) := by
      rw [← h2a]; exact (hseam2 (β₁ n₁) (β₂ n₂)).symm
    have hs2 : A₂₁ (β₁ n₁) (β₂ n₂) = A₁₂ (β₁ (n₁ - 1)) (β₂ n₂) := by
      rw [← h1a]; exact (hseam1 (β₁ n₁) (β₂ n₂)).symm
    rw [hL0, dampedHatSpinor_winding, dampedHatSpinor_winding]
    change _ = G₁ (n₁, n₂ + -1) - G₂ (n₁ + -1, n₂)
    dsimp only [G₁, G₂]
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, hs1, hs2, h1a, h2a]
  have hterm0 : ∀ n : ℤ × ℤ,
      dampedTwoParticlePsi κ z (β₁ n.1) (β₂ n.2) (A₁₂ (β₁ n.1) (β₂ n.2))
        (A₂₁ (β₁ n.1) (β₂ n.2)) x₁ 0 t a b = G₁ n - G₂ n :=
    fun n ↦ dampedTwoParticlePsi_gt hx₁0 a b
  rw [tsum_congr htermL, tsum_congr hterm0]
  exact dampedTwoParticlePsi_tsum_sub_shift e₁ e₂ hsum1 hsum2

/-- First transport difference equation $A(\beta_1 - p, \beta_2) =
\mathcal{K}_1(\beta_1, \beta_2) A(\beta_1, \beta_2)$ from the $x_1$-seam matching condition
and the scalar S-matrix exchange relation. -/
theorem twoTransport_Ashift1 {μ p : ℝ} {A₁₂ A₂₁ : ℝ → ℝ → ℂ} {β₁ β₂ : ℝ}
    (hseam : A₁₂ (β₁ - p) β₂ = A₂₁ β₁ β₂)
    (hexch : A₂₁ β₁ β₂ = scalarSMatrix μ ((β₁ - β₂ : ℝ) : ℂ) * A₁₂ β₁ β₂) :
    A₁₂ (β₁ - p) β₂ = twoTransportK1 μ β₁ β₂ * A₁₂ β₁ β₂ := by
  rw [hseam, hexch, twoTransportK1_def]

/-- Second transport difference equation $A(\beta_1, \beta_2 - p) =
\mathcal{K}_2(\beta_1, \beta_2) A(\beta_1, \beta_2)$ from the $x_2$-seam matching condition
and the scalar S-matrix exchange relation at $(\beta_1, \beta_2 - p)$ for $0 < \mu < \pi$. -/
theorem twoTransport_Ashift2 {μ p : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi)
    {A₁₂ A₂₁ : ℝ → ℝ → ℂ} {β₁ β₂ : ℝ}
    (hseam : A₂₁ β₁ (β₂ - p) = A₁₂ β₁ β₂)
    (hexch : A₂₁ β₁ (β₂ - p) =
      scalarSMatrix μ ((β₁ - (β₂ - p) : ℝ) : ℂ) * A₁₂ β₁ (β₂ - p)) :
    A₁₂ β₁ (β₂ - p) = twoTransportK2 μ p β₁ β₂ * A₁₂ β₁ β₂ := by
  have hS : scalarSMatrix μ ((β₁ - (β₂ - p) : ℝ) : ℂ) ≠ 0 :=
    scalarSMatrix_ne_zero_real hμ₀ hμπ (β₁ - (β₂ - p))
  rw [twoTransportK2_def, ← hseam, hexch, ← mul_assoc, inv_mul_cancel₀ hS, one_mul]

/-- Two-particle discrete zero-curvature (flatness) condition
$\mathcal{K}_2(\beta_1 - p, \beta_2)\,\mathcal{K}_1(\beta_1, \beta_2) =
\mathcal{K}_1(\beta_1, \beta_2 - p)\,\mathcal{K}_2(\beta_1, \beta_2)$ for $0 < \mu < \pi$. -/
theorem twoTransport_flatness {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi)
    (p β₁ β₂ : ℝ) :
    twoTransportK2 μ p (β₁ - p) β₂ * twoTransportK1 μ β₁ β₂ =
      twoTransportK1 μ β₁ (β₂ - p) * twoTransportK2 μ p β₁ β₂ := by
  rw [twoTransportK2_def, twoTransportK1_def, twoTransportK1_def, twoTransportK2_def]
  have hsub : ((β₁ - p) - (β₂ - p) : ℝ) = β₁ - β₂ := by ring
  rw [hsub, inv_mul_cancel₀ (scalarSMatrix_ne_zero_real hμ₀ hμπ (β₁ - β₂)),
    mul_inv_cancel₀ (scalarSMatrix_ne_zero_real hμ₀ hμπ (β₁ - (β₂ - p)))]

end Papers.arxiv_2610_29998
