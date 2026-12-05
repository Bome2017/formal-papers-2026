module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aswathy K. R., Rickmoy Samanta,
   "Dissipative Vortex Binaries in Compact Fluid Domains with Geometric Corrections",
   arXiv:2604.23857 (v2), https://arxiv.org/abs/2604.23857v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23857.DissipativeFlow
public import Papers.arxiv_2604_23857.TorusKernel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conservative Point-Vortex Dynamics on the Flat Torus

This module formalizes Section 2 of Aswathy K. R. and Rickmoy Samanta,
*Dissipative Vortex Binaries in Compact Fluid Domains with Geometric Corrections*
(`arXiv:2604.23857v2`).

## Main declarations

- **Annulus coordinates, torus Hamiltonian, and $N$-vortex flow**: `annulusCoord`,
  `log_norm_annulusCoord_div`, `torusHamiltonian`, `torusNVel`, `torusNVel_eq_three_terms`,
  `differentiableAt_torusHamiltonian`, `wirtingerW_torusHamiltonian`,
  `star_conservativeVel_torusHamiltonian_eq`, `hasDerivAt_torusHamiltonian_along_conservative`,
  and `antitoneOn_torusHamiltonian_along_dissipative`.
- **Translational conservation laws**: `torusNVel_weighted_sum_eq_zero`,
  `hasDerivAt_centroid_eq_zero`, `hasDerivAt_real_centroid_eq_zero`,
  `hasDerivAt_imag_centroid_eq_zero`, and `centroid_const_on`.
- **Binary reduction and repaired annulus ODE**: `torusBinaryRelVel`, `torusNVel_two_sub_eq`,
  `torusBinaryRelVel_dipole`, `dipole_relCoord_const`, `hasDerivAt_annulus_eta`,
  `annulus_eta_quadrature`, `hasDerivAt_annulus_radius_repaired`, `hasDerivAt_annulus_angle`,
  `hasDerivAt_annulusCoord_norm_repaired`, `hasDerivAt_annulusCoord_re`, and equal like-signed
  specializations.
- **Disproof of the printed unconjugated annulus ODE**: `torusEtaODE_printed_counterexample`,
  `not_hasDerivAt_printed_annulus_eta_at_I`, and `not_hasDerivAt_printed_annulus_radius_at_I`.
- **Euclidean orbital frequency and dipole velocity**: `euclideanOrbitalFreq`,
  `torusOmegaEFormula`, `euclideanOrbitalFreq_eq_torusOmegaEFormula`, `torusNVel_dipole_eq`,
  `torusNVel_dipole_re`, and `torusNVel_dipole_im`.
- **Non-vacuity witness**: `conservativeVortex_exp_neg_pi_witness` instantiating the
  two-vortex Hamiltonian regularity, dipole conservation laws, and annulus ODE disproof at
  $\rho = e^{-\pi}$.

## Source correspondence

- Section 2: annulus variables $\nu_j = e^{i w_j}$, Hamiltonian
  `\label{hm}`, pair equations `\label{eq:summary_dyneq}`,
  antisymmetry `\label{eq:summary_antisym}`, centroid invariants, binary reduction
  `\label{eq:summary_binary_w12}`, repaired annulus ODE `\label{eq:summary_eta}`,
  Euclidean orbital frequency `\label{eq:summary_OmegaE}`, and dipole velocity
  `\label{eq:summary_dipole_velocity}`.

## Formalization notes

- In Section 2 (`\label{cons_summary}` of `arXiv:2604.23857v2`), conjugating
  `\label{eq:summary_binary_w12}` ($\frac{d\overline{w}_{12}}{dt} = \Gamma_{\mathrm{tot}} F(\eta)$)
  yields $\dot{w}_{12} = \Gamma_{\mathrm{tot}} \overline{F(\eta)}$, so $\dot{\eta} =
  i\eta \Gamma_{\mathrm{tot}} \overline{F(\eta)}$ and $\dot{r}/r = +\Gamma_{\mathrm{tot}}
  \Im F(\eta) = +\frac{\Gamma_{\mathrm{tot}}}{2\pi} K_I(\eta, \sqrt{\rho})$. The printed
  equations `\label{eq:summary_eta}`, and `\label{eq:summary_r}`
  (and the equal-vortex display after `\label{eq:summary_theta}`) omit the conjugation on
  $F(\eta)$, yielding the wrong sign $-\Gamma_{\mathrm{tot}} \Im F(\eta)$. Both the repaired
  laws and a counterexample at $\eta = i$ (`torusEtaODE_printed_counterexample`) are proved here.
-/

namespace Papers.arxiv_2604_23857

public section

open Complex

/-! ### Annulus Coordinates, Torus Hamiltonian, and Wirtinger Equations of Motion -/

/-- Annulus coordinate $\nu = e^{i w}$ associated with torus coordinate $w = x + i y$. -/
noncomputable def annulusCoord (w : ℂ) : ℂ :=
  Complex.exp (Complex.I * w)

/-- Function-level defining equation for `annulusCoord`. -/
theorem annulusCoord_def :
    annulusCoord = fun w : ℂ ↦ Complex.exp (Complex.I * w) := by
  ext w; rfl

/-- Pointwise evaluation of `annulusCoord`. -/
@[simp]
theorem annulusCoord_apply (w : ℂ) :
    annulusCoord w = Complex.exp (Complex.I * w) := by
  rfl

/-- Nonvanishing of the annulus coordinate $\nu = e^{iw}$. -/
theorem annulusCoord_ne_zero (w : ℂ) : annulusCoord w ≠ 0 := by
  rw [annulusCoord_apply]
  exact Complex.exp_ne_zero _

/-- Logarithmic norm identity $\log |\nu_j / \nu_k| = -(y_j - y_k)$ for
$\nu_j = e^{i(x_j + i y_j)}$. -/
theorem log_norm_annulusCoord_div (w₁ w₂ : ℂ) :
    Real.log ‖annulusCoord w₁ / annulusCoord w₂‖ = -(w₁.im - w₂.im) := by
  rw [annulusCoord_apply, annulusCoord_apply, ← Complex.exp_sub,
    show Complex.I * w₁ - Complex.I * w₂ = (w₁ - w₂) * Complex.I by ring,
    Complex.norm_exp_mul_I, Real.log_exp, Complex.sub_im]

/-- $N$-vortex torus Hamiltonian
$H(\nu_1,\dots,\nu_N) = -\sum_{1 \le j < k \le N} \Gamma_j \Gamma_k G(\nu_j/\nu_k; \sqrt{\rho})
- \frac{1}{2} \sum_{j=1}^N \Gamma_j^2 \widehat{G}(\nu_j; \sqrt{\rho})$. -/
noncomputable def torusHamiltonian {N : ℕ} (ρ : ℝ) (Γ : Fin N → ℝ) (Ghat : ℂ → ℝ)
    (w : Fin N → ℂ) : ℝ :=
  -(∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
      Γ j * Γ k * torusGreenPair ρ (annulusCoord (w j) / annulusCoord (w k))) -
    (1 / 2 : ℝ) * ∑ j : Fin N, Γ j ^ 2 * Ghat (annulusCoord (w j))

/-- Function-level defining equation for `torusHamiltonian`. -/
theorem torusHamiltonian_def {N : ℕ} :
    @torusHamiltonian N = fun ρ Γ Ghat w ↦
      -(∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
          Γ j * Γ k * torusGreenPair ρ (annulusCoord (w j) / annulusCoord (w k))) -
        (1 / 2 : ℝ) * ∑ j : Fin N, Γ j ^ 2 * Ghat (annulusCoord (w j)) := by
  ext ρ Γ Ghat w; rfl

/-- Pointwise evaluation of `torusHamiltonian`. -/
@[simp]
theorem torusHamiltonian_apply {N : ℕ} (ρ : ℝ) (Γ : Fin N → ℝ) (Ghat : ℂ → ℝ)
    (w : Fin N → ℂ) :
    torusHamiltonian ρ Γ Ghat w =
      -(∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
          Γ j * Γ k * torusGreenPair ρ (annulusCoord (w j) / annulusCoord (w k))) -
        (1 / 2 : ℝ) * ∑ j : Fin N, Γ j ^ 2 * Ghat (annulusCoord (w j)) := by
  rfl

/-- Conjugate $N$-vortex torus velocity
$\frac{d\overline{w}_j}{dt} = \sum_{k \neq j} \Gamma_k F(\nu_j / \nu_k)$. -/
noncomputable def torusNVel {N : ℕ} (ρ : ℝ) (Γ : Fin N → ℝ) (w : Fin N → ℂ) (j : Fin N) : ℂ :=
  ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j),
    (Γ k : ℂ) * torusInteractionF ρ (Complex.exp (Complex.I * (w j - w k)))

/-- Function-level defining equation for `torusNVel`. -/
theorem torusNVel_def {N : ℕ} :
    @torusNVel N = fun ρ Γ w j ↦
      ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j),
        (Γ k : ℂ) * torusInteractionF ρ (Complex.exp (Complex.I * (w j - w k))) := by
  ext ρ Γ w j; rfl

/-- Pointwise evaluation of `torusNVel`. -/
@[simp]
theorem torusNVel_apply {N : ℕ} (ρ : ℝ) (Γ : Fin N → ℝ) (w : Fin N → ℂ) (j : Fin N) :
    torusNVel ρ Γ w j =
      ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j),
        (Γ k : ℂ) * torusInteractionF ρ (Complex.exp (Complex.I * (w j - w k))) := by
  rfl

/-- Explicit three-term expansion (`eq:summary_dyneq`) of `torusNVel`:
the Schottky--Klein kernel term, background constant term, and logarithmic correction term. -/
theorem torusNVel_eq_three_terms {N : ℕ} (ρ : ℝ) (Γ : Fin N → ℝ) (w : Fin N → ℂ) (j : Fin N) :
    torusNVel ρ Γ w j =
      (1 / (2 * Real.pi) : ℂ) *
          ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j),
            (Γ k : ℂ) * schottkyKleinKernel ρ (annulusCoord (w j) / annulusCoord (w k)) -
        (1 / (4 * Real.pi) : ℂ) * ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j), (Γ k : ℂ) +
        (1 / (2 * Real.pi * Real.log ρ) : ℂ) *
          ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j),
            ((Γ k * Real.log ‖annulusCoord (w j) / annulusCoord (w k)‖ : ℝ) : ℂ) := by
  have hratio : ∀ k : Fin N,
      annulusCoord (w j) / annulusCoord (w k) = Complex.exp (Complex.I * (w j - w k)) := fun k ↦ by
    rw [annulusCoord_apply, annulusCoord_apply, ← Complex.exp_sub, mul_sub]
  simp only [torusNVel_apply, ← hratio, torusInteractionF_apply, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  ring

/-- Real symplectic equations of motion $\Gamma_j \dot x_j = \partial_{y_j} H$ and
$\Gamma_j \dot y_j = -\partial_{x_j} H$ for `conservativeVel`. -/
theorem mul_conservativeVel_re_im {N : ℕ} {Γ : Fin N → ℝ} (H : (Fin N → ℂ) → ℝ)
    (w : Fin N → ℂ) {j : Fin N} (hΓ : Γ j ≠ 0) :
    Γ j * (conservativeVel Γ H w j).re = fderiv ℝ H w (Pi.single j Complex.I) ∧
      Γ j * (conservativeVel Γ H w j).im = -fderiv ℝ H w (Pi.single j 1) := by
  have hbar' : ((Γ j : ℂ) * conservativeVel Γ H w j) =
      ((fderiv ℝ H w (Pi.single j Complex.I) : ℝ) : ℂ) -
        Complex.I * ((fderiv ℝ H w (Pi.single j 1) : ℝ) : ℂ) := by
    rw [mul_conservativeVel H w hΓ, wirtingerWBar_apply]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hre := congrArg Complex.re hbar'
  have him := congrArg Complex.im hbar'
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
    zero_mul, sub_zero, mul_zero, one_mul, add_zero, zero_add] at hre him
  refine ⟨?_, ?_⟩ <;> linarith

private lemma pairRatio_eq_exp {N : ℕ} (w : Fin N → ℂ) (j k : Fin N) :
    annulusCoord (w j) / annulusCoord (w k) = Complex.exp (Complex.I * (w j - w k)) := by
  rw [annulusCoord_apply, annulusCoord_apply, ← Complex.exp_sub, mul_sub]

private lemma hasFDerivAt_pairGreen {N : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {w : Fin N → ℂ} {j k : Fin N} (hjk : j ≠ k)
    (havoid : ∀ j k : Fin N, j ≠ k → ∀ m : ℤ,
      Complex.exp (Complex.I * (w j - w k)) ≠ (ρ : ℂ) ^ m) :
    HasFDerivAt
      (fun y : Fin N → ℂ ↦ torusGreenPair ρ (Complex.exp (Complex.I * (y j - y k))))
      ((fderiv ℝ (torusGreenPair ρ) (Complex.exp (Complex.I * (w j - w k)))).comp
        (((Complex.I * Complex.exp (Complex.I * (w j - w k))) • (1 : ℂ →L[ℝ] ℂ)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) j -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) k))) w := by
  have hg : DifferentiableAt ℝ (torusGreenPair ρ) (Complex.exp (Complex.I * (w j - w k))) :=
    differentiableAt_torusGreenPair hρ0 hρ1 (Complex.exp_ne_zero _) (havoid j k hjk)
  have hexp : HasDerivAt (fun z : ℂ ↦ Complex.exp (Complex.I * z))
      (Complex.I * Complex.exp (Complex.I * (w j - w k))) (w j - w k) := by
    simpa [mul_comm] using ((hasDerivAt_id (w j - w k)).const_mul Complex.I).cexp
  have hexp_fderiv : HasFDerivAt (fun z : ℂ ↦ Complex.exp (Complex.I * z))
      ((Complex.I * Complex.exp (Complex.I * (w j - w k))) • (1 : ℂ →L[ℝ] ℂ)) (w j - w k) := by
    have h1 := hexp.hasFDerivAt.restrictScalars ℝ
    have hclm : ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.toSpanSingleton ℂ
          (Complex.I * Complex.exp (Complex.I * (w j - w k)))) =
        (Complex.I * Complex.exp (Complex.I * (w j - w k))) • (1 : ℂ →L[ℝ] ℂ) := by
      ext z
      simp [mul_comm]
    rwa [hclm] at h1
  have hsub : HasFDerivAt (fun y : Fin N → ℂ ↦ y j - y k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) j -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) k) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) j).hasFDerivAt.sub
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) k).hasFDerivAt
  have hcomp : HasFDerivAt
      ((fun z : ℂ ↦ Complex.exp (Complex.I * z)) ∘ (fun y : Fin N → ℂ ↦ y j - y k))
      (((Complex.I * Complex.exp (Complex.I * (w j - w k))) • (1 : ℂ →L[ℝ] ℂ)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) j -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) k)) w :=
    hexp_fderiv.comp w hsub
  exact hg.hasFDerivAt.comp w hcomp

/-- Real Fréchet differentiability of the torus Hamiltonian `torusHamiltonian ρ Γ (fun _ ↦ c)` at
every configuration avoiding collisions and the image lattice $\rho^{\mathbb{Z}}$. -/
theorem differentiableAt_torusHamiltonian {N : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (Γ : Fin N → ℝ) (c : ℝ) {w : Fin N → ℂ}
    (havoid : ∀ j k : Fin N, j ≠ k → ∀ m : ℤ,
      Complex.exp (Complex.I * (w j - w k)) ≠ (ρ : ℂ) ^ m) :
    DifferentiableAt ℝ (torusHamiltonian ρ Γ (fun _ ↦ c)) w := by
  have heq : torusHamiltonian ρ Γ (fun _ ↦ c) = fun y ↦
      -(∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
          Γ j * Γ k * torusGreenPair ρ (Complex.exp (Complex.I * (y j - y k)))) -
        (1 / 2 : ℝ) * ∑ j : Fin N, Γ j ^ 2 * c := by
    ext y; simp only [torusHamiltonian_apply, pairRatio_eq_exp]
  rw [heq]
  refine DifferentiableAt.sub (DifferentiableAt.neg ?_) (differentiableAt_const _)
  refine DifferentiableAt.fun_sum fun j _ ↦ DifferentiableAt.fun_sum fun k hk ↦ ?_
  have hjk : j ≠ k := (Finset.mem_filter.mp hk).2.ne
  exact (hasFDerivAt_pairGreen hρ0 hρ1 hjk havoid).differentiableAt.const_mul (Γ j * Γ k)

private lemma pairGreen_wirtinger {N : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {w : Fin N → ℂ} {j k l : Fin N} (hjk : j ≠ k)
    (havoid : ∀ j k : Fin N, j ≠ k → ∀ m : ℤ,
      Complex.exp (Complex.I * (w j - w k)) ≠ (ρ : ℂ) ^ m) :
    let Gjk : (Fin N → ℂ) → ℝ :=
      fun y ↦ torusGreenPair ρ (Complex.exp (Complex.I * (y j - y k)))
    ((fderiv ℝ Gjk w (Pi.single l 1) : ℝ) : ℂ) / 2 -
        Complex.I * ((fderiv ℝ Gjk w (Pi.single l Complex.I) : ℝ) : ℂ) / 2 =
      (Complex.I / 2) * torusInteractionF ρ (Complex.exp (Complex.I * (w j - w k))) *
        ((if l = j then (1 : ℂ) else 0) - (if l = k then (1 : ℂ) else 0)) := by
  intro Gjk
  let ζ : ℂ := Complex.exp (Complex.I * (w j - w k))
  have hg : DifferentiableAt ℝ (torusGreenPair ρ) ζ :=
    differentiableAt_torusGreenPair hρ0 hρ1 (Complex.exp_ne_zero _) (havoid j k hjk)
  have hofReal : HasFDerivAt (fun z : ℂ ↦ (torusGreenPair ρ z : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (torusGreenPair ρ) ζ)) ζ :=
    Complex.ofRealCLM.hasFDerivAt.comp ζ hg.hasFDerivAt
  have hfd_ofReal : ∀ dz : ℂ, ((fderiv ℝ (torusGreenPair ρ) ζ dz : ℝ) : ℂ) =
      fderiv ℝ (fun z : ℂ ↦ (torusGreenPair ρ z : ℂ)) ζ dz := fun dz ↦ by
    rw [hofReal.fderiv]; rfl
  let W : ℂ := TauCeti.wirtingerDeriv (fun z ↦ (torusGreenPair ρ z : ℂ)) ζ 1
  let Wbar : ℂ := TauCeti.conjWirtingerDeriv (fun z ↦ (torusGreenPair ρ z : ℂ)) ζ 1
  have hfd_Gjk := (hasFDerivAt_pairGreen hρ0 hρ1 hjk havoid).fderiv
  have heval : ∀ u : ℂ,
      ((fderiv ℝ Gjk w (Pi.single l u) : ℝ) : ℂ) =
        (Complex.I * ζ *
          ((Pi.single l u : Fin N → ℂ) j - (Pi.single l u : Fin N → ℂ) k)) * W +
          star (Complex.I * ζ *
            ((Pi.single l u : Fin N → ℂ) j - (Pi.single l u : Fin N → ℂ) k)) * Wbar := by
    intro u
    change ((fderiv ℝ (fun y : Fin N → ℂ ↦
        torusGreenPair ρ (Complex.exp (Complex.I * (y j - y k)))) w (Pi.single l u) : ℝ) : ℂ) = _
    rw [hfd_Gjk]
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
      ContinuousLinearMap.proj_apply, FunLike.coe_smul, Pi.smul_apply,
      one_apply_eq_self, smul_eq_mul]
    rw [hfd_ofReal, TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv]
    simp only [smul_eq_mul, Complex.star_def, ζ, W, Wbar]
  let a : ℂ := (if l = j then (1 : ℂ) else 0) - (if l = k then (1 : ℂ) else 0)
  have ha1 :
      (Pi.single l (1 : ℂ) : Fin N → ℂ) j - (Pi.single l (1 : ℂ) : Fin N → ℂ) k = a := by
    have hj : (Pi.single l (1 : ℂ) : Fin N → ℂ) j = if l = j then 1 else 0 := by
      by_cases h : l = j
      · subst h; simp
      · simp [h]
    have hk : (Pi.single l (1 : ℂ) : Fin N → ℂ) k = if l = k then 1 else 0 := by
      by_cases h : l = k
      · subst h; simp
      · simp [h]
    rw [hj, hk]
  have haI :
      (Pi.single l Complex.I : Fin N → ℂ) j - (Pi.single l Complex.I : Fin N → ℂ) k =
        Complex.I * a := by
    have hj : (Pi.single l Complex.I : Fin N → ℂ) j = if l = j then Complex.I else 0 := by
      by_cases h : l = j
      · subst h; simp
      · simp [h]
    have hk : (Pi.single l Complex.I : Fin N → ℂ) k = if l = k then Complex.I else 0 := by
      by_cases h : l = k
      · subst h; simp
      · simp [h]
    rw [hj, hk]
    dsimp only [a]
    split_ifs <;> ring
  have h1 := heval 1
  have hI := heval Complex.I
  rw [ha1] at h1
  rw [haI] at hI
  have hstar_I : star (Complex.I * ζ * (Complex.I * a)) =
      -Complex.I * star (Complex.I * ζ * a) := by
    simp only [map_mul, Complex.star_def, Complex.conj_I]; ring
  rw [h1, hI, hstar_I]
  have hw := wirtingerDeriv_torusGreenPair hρ0 hρ1 (Complex.exp_ne_zero _) (havoid j k hjk)
  change ζ * W = torusInteractionF ρ ζ / 2 at hw
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hcomb : ((Complex.I * ζ * a * W + star (Complex.I * ζ * a) * Wbar) / 2 -
      Complex.I * (Complex.I * ζ * (Complex.I * a) * W +
        -Complex.I * star (Complex.I * ζ * a) * Wbar) / 2) =
      Complex.I * (ζ * W) * a := by
    calc ((Complex.I * ζ * a * W + star (Complex.I * ζ * a) * Wbar) / 2 -
        Complex.I * (Complex.I * ζ * (Complex.I * a) * W +
          -Complex.I * star (Complex.I * ζ * a) * Wbar) / 2)
      _ = (Complex.I * ζ * a * W + star (Complex.I * ζ * a) * Wbar) / 2 -
          ((Complex.I * Complex.I) * (Complex.I * ζ * a * W) -
            (Complex.I * Complex.I) * (star (Complex.I * ζ * a) * Wbar)) / 2 := by ring
      _ = Complex.I * (ζ * W) * a := by rw [hI2]; ring
  rw [hcomb, hw]
  dsimp only [ζ, a]
  ring

/-- Exact Wirtinger derivative of the $N$-vortex torus Hamiltonian:
$\frac{\partial H}{\partial w_j} = -\frac{i}{2}\Gamma_j \sum_{k \neq j} \Gamma_k F(\nu_j / \nu_k)$.
-/
theorem wirtingerW_torusHamiltonian {N : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (Γ : Fin N → ℝ) (c : ℝ) {w : Fin N → ℂ}
    (havoid : ∀ j k : Fin N, j ≠ k → ∀ m : ℤ,
      Complex.exp (Complex.I * (w j - w k)) ≠ (ρ : ℂ) ^ m) (l : Fin N) :
    wirtingerW (torusHamiltonian ρ Γ (fun _ ↦ c)) w l =
      -(Complex.I / 2) * (Γ l : ℂ) * torusNVel ρ Γ w l := by
  have heq : torusHamiltonian ρ Γ (fun _ ↦ c) = fun y ↦
      -(∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
          Γ j * Γ k * torusGreenPair ρ (Complex.exp (Complex.I * (y j - y k)))) -
        (1 / 2 : ℝ) * ∑ j : Fin N, Γ j ^ 2 * c := by
    ext y; simp only [torusHamiltonian_apply, pairRatio_eq_exp]
  have hd_pair : ∀ j k : Fin N, j < k →
      DifferentiableAt ℝ
        (fun y : Fin N → ℂ ↦ torusGreenPair ρ (Complex.exp (Complex.I * (y j - y k)))) w :=
    fun j k hjk ↦ (hasFDerivAt_pairGreen hρ0 hρ1 hjk.ne havoid).differentiableAt
  have hd_sum : DifferentiableAt ℝ (fun y : Fin N → ℂ ↦
      ∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
        Γ j * Γ k * torusGreenPair ρ (Complex.exp (Complex.I * (y j - y k)))) w := by
    refine DifferentiableAt.fun_sum fun j _ ↦ DifferentiableAt.fun_sum fun k hk ↦ ?_
    exact (hd_pair j k (Finset.mem_filter.mp hk).2).const_mul _
  have hfderiv_H : fderiv ℝ (torusHamiltonian ρ Γ (fun _ ↦ c)) w =
      -(∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
        (Γ j * Γ k) • fderiv ℝ
          (fun y : Fin N → ℂ ↦ torusGreenPair ρ (Complex.exp (Complex.I * (y j - y k)))) w) := by
    rw [heq, fderiv_fun_sub hd_sum.fun_neg (differentiableAt_const _), fderiv_fun_const,
      Pi.zero_apply, sub_zero, fderiv_fun_neg]
    congr 1
    rw [fderiv_fun_sum (fun j _ ↦ DifferentiableAt.fun_sum fun k hk ↦
      (hd_pair j k (Finset.mem_filter.mp hk).2).const_mul _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_fun_sum (fun k hk ↦ (hd_pair j k (Finset.mem_filter.mp hk).2).const_mul _)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact fderiv_const_mul (hd_pair j k (Finset.mem_filter.mp hk).2) _
  rw [wirtingerW_apply, hfderiv_H]
  simp only [neg_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul]
  have hcollapse : (-(∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
      (Γ j : ℂ) * (Γ k : ℂ) *
        ((fderiv ℝ (fun y : Fin N → ℂ ↦
          torusGreenPair ρ (Complex.exp (Complex.I * (y j - y k)))) w (Pi.single l 1) : ℝ) : ℂ)) /
      2 - Complex.I * (-(∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
      (Γ j : ℂ) * (Γ k : ℂ) *
        ((fderiv ℝ (fun y : Fin N → ℂ ↦
          torusGreenPair ρ (Complex.exp (Complex.I * (y j - y k)))) w
            (Pi.single l Complex.I) : ℝ) : ℂ))) / 2) =
      -(∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
        (Γ j : ℂ) * (Γ k : ℂ) *
          (Complex.I / 2 * torusInteractionF ρ (Complex.exp (Complex.I * (w j - w k))) *
            ((if l = j then (1 : ℂ) else 0) - (if l = k then (1 : ℂ) else 0)))) := by
    have hAB : (∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
        (Γ j : ℂ) * (Γ k : ℂ) *
          ((fderiv ℝ (fun y : Fin N → ℂ ↦
            torusGreenPair ρ (Complex.exp (Complex.I * (y j - y k)))) w
              (Pi.single l 1) : ℝ) : ℂ)) /
        2 - Complex.I * (∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
        (Γ j : ℂ) * (Γ k : ℂ) *
          ((fderiv ℝ (fun y : Fin N → ℂ ↦
            torusGreenPair ρ (Complex.exp (Complex.I * (y j - y k)))) w
              (Pi.single l Complex.I) : ℝ) : ℂ)) / 2 =
        ∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
          (Γ j : ℂ) * (Γ k : ℂ) *
            (Complex.I / 2 * torusInteractionF ρ (Complex.exp (Complex.I * (w j - w k))) *
              ((if l = j then (1 : ℂ) else 0) - (if l = k then (1 : ℂ) else 0))) := by
      rw [Finset.sum_div, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_div, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hjk : j ≠ k := (Finset.mem_filter.mp hk).2.ne
      have hp := pairGreen_wirtinger hρ0 hρ1 hjk havoid (l := l)
      dsimp only at hp
      linear_combination (Γ j : ℂ) * (Γ k : ℂ) * hp
    rw [← hAB]
    ring
  rw [hcollapse]
  have hsplit_pair : (∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
      (Γ j : ℂ) * (Γ k : ℂ) *
        (Complex.I / 2 * torusInteractionF ρ (Complex.exp (Complex.I * (w j - w k))) *
          ((if l = j then (1 : ℂ) else 0) - (if l = k then (1 : ℂ) else 0)))) =
      (∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
        if l = j then (Complex.I / 2) * (Γ l : ℂ) * (Γ k : ℂ) *
          torusInteractionF ρ (Complex.exp (Complex.I * (w l - w k))) else 0) +
      (∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
        if l = k then (Complex.I / 2) * (Γ l : ℂ) * (Γ j : ℂ) *
          torusInteractionF ρ (Complex.exp (Complex.I * (w l - w j))) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hjk : j < k := (Finset.mem_filter.mp hk).2
    by_cases hlj : l = j
    · subst hlj
      have hlk : l ≠ k := hjk.ne
      simp only [hlk, ↓reduceIte, sub_zero, add_zero]
      ring
    · by_cases hlk : l = k
      · subst hlk
        have hinv : Complex.exp (Complex.I * (w j - w l)) =
            (Complex.exp (Complex.I * (w l - w j)))⁻¹ := by
          rw [← Complex.exp_neg]; congr 1; ring
        have hF_inv := torusInteractionF_inv hρ0 hρ1 (Complex.exp_ne_zero _) (havoid l j hjk.ne')
        rw [hinv, hF_inv]
        simp only [hlj, ↓reduceIte, zero_sub, zero_add]
        ring
      · simp only [hlj, hlk, ↓reduceIte, sub_self, mul_zero, add_zero]
  have h1 : (∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
      if l = j then (Complex.I / 2) * (Γ l : ℂ) * (Γ k : ℂ) *
        torusInteractionF ρ (Complex.exp (Complex.I * (w l - w k))) else 0) =
      ∑ k ∈ Finset.univ.filter (fun k ↦ l < k),
        (Complex.I / 2) * (Γ l : ℂ) * (Γ k : ℂ) *
          torusInteractionF ρ (Complex.exp (Complex.I * (w l - w k))) := by
    have hsub : ∀ j : Fin N, (∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
        if l = j then (Complex.I / 2) * (Γ l : ℂ) * (Γ k : ℂ) *
          torusInteractionF ρ (Complex.exp (Complex.I * (w l - w k))) else 0) =
        if j = l then ∑ k ∈ Finset.univ.filter (fun k ↦ l < k),
          (Complex.I / 2) * (Γ l : ℂ) * (Γ k : ℂ) *
            torusInteractionF ρ (Complex.exp (Complex.I * (w l - w k))) else 0 := by
      intro j
      by_cases hjl : j = l
      · subst hjl; simp
      · have hlj : l ≠ j := fun h ↦ hjl h.symm
        simp [hlj, hjl]
    simp_rw [hsub]
    simp
  have h2 : (∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
      if l = k then (Complex.I / 2) * (Γ l : ℂ) * (Γ j : ℂ) *
        torusInteractionF ρ (Complex.exp (Complex.I * (w l - w j))) else 0) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ j < l),
        (Complex.I / 2) * (Γ l : ℂ) * (Γ j : ℂ) *
          torusInteractionF ρ (Complex.exp (Complex.I * (w l - w j))) := by
    have hrow : ∀ j : Fin N, (∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
        if l = k then (Complex.I / 2) * (Γ l : ℂ) * (Γ j : ℂ) *
          torusInteractionF ρ (Complex.exp (Complex.I * (w l - w j))) else 0) =
        if j < l then (Complex.I / 2) * (Γ l : ℂ) * (Γ j : ℂ) *
          torusInteractionF ρ (Complex.exp (Complex.I * (w l - w j))) else 0 := by
      intro j
      rw [Finset.sum_filter]
      by_cases hjl : j < l
      · rw [Finset.sum_eq_single l]
        · simp [hjl]
        · intro k _ hkl; simp [Ne.symm hkl]
        · intro hl; exact absurd (Finset.mem_univ l) hl
      · rw [Finset.sum_eq_zero]
        · simp [hjl]
        · intro k _
          by_cases hlk : l = k
          · subst hlk; simp [hjl]
          · simp [hlk]
    simp_rw [hrow]
    rw [Finset.sum_filter]
  have hunion : (Finset.univ.filter (fun k : Fin N ↦ k ≠ l)) =
      Finset.univ.filter (fun k : Fin N ↦ l < k) ∪
        Finset.univ.filter (fun k : Fin N ↦ k < l) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ne_iff_lt_or_gt]
    exact or_comm
  have hdisj : Disjoint (Finset.univ.filter (fun k : Fin N ↦ l < k))
      (Finset.univ.filter (fun k : Fin N ↦ k < l)) := by
    rw [Finset.disjoint_filter]
    intro k _ hk1 hk2
    exact lt_asymm hk1 hk2
  rw [hsplit_pair, h1, h2, ← Finset.sum_union hdisj, ← hunion, torusNVel_apply, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Antiholomorphic Wirtinger derivative of the $N$-vortex torus Hamiltonian:
$\frac{\partial H}{\partial \overline{w}_j} = \frac{i}{2}\Gamma_j \sum_{k \neq j} \Gamma_k
\overline{F(\nu_j / \nu_k)}$. -/
theorem wirtingerWBar_torusHamiltonian {N : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (Γ : Fin N → ℝ) (c : ℝ) {w : Fin N → ℂ}
    (havoid : ∀ j k : Fin N, j ≠ k → ∀ m : ℤ,
      Complex.exp (Complex.I * (w j - w k)) ≠ (ρ : ℂ) ^ m) (l : Fin N) :
    wirtingerWBar (torusHamiltonian ρ Γ (fun _ ↦ c)) w l =
      (Complex.I / 2) * (Γ l : ℂ) * star (torusNVel ρ Γ w l) := by
  rw [← star_wirtingerW, wirtingerW_torusHamiltonian hρ0 hρ1 Γ c havoid l]
  simp only [map_mul, map_neg, map_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
    map_ofNat]
  rw [← Complex.star_def]
  ring

/-- Equivalence of the Hamiltonian flow `conservativeVel` with `torusNVel` (`eq:summary_dyneq`,
`eq:summary_F`): $\overline{\dot w_j} = \sum_{k \neq j} \Gamma_k F(\nu_j / \nu_k)$. -/
theorem star_conservativeVel_torusHamiltonian_eq {N : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (Γ : Fin N → ℝ) (c : ℝ) {w : Fin N → ℂ}
    (havoid : ∀ j k : Fin N, j ≠ k → ∀ m : ℤ,
      Complex.exp (Complex.I * (w j - w k)) ≠ (ρ : ℂ) ^ m)
    {j : Fin N} (hΓ : Γ j ≠ 0) :
    star (conservativeVel Γ (torusHamiltonian ρ Γ (fun _ ↦ c)) w j) = torusNVel ρ Γ w j := by
  have hΓc : (Γ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ
  have hmul := mul_star_conservativeVel (torusHamiltonian ρ Γ (fun _ ↦ c)) w hΓ
  rw [wirtingerW_torusHamiltonian hρ0 hρ1 Γ c havoid j] at hmul
  have hmul' : (Γ j : ℂ) * star (conservativeVel Γ (torusHamiltonian ρ Γ (fun _ ↦ c)) w j) =
      (Γ j : ℂ) * torusNVel ρ Γ w j := by
    rw [hmul]
    calc 2 * Complex.I * (-(Complex.I / 2) * (Γ j : ℂ) * torusNVel ρ Γ w j)
        = -(Complex.I ^ 2) * ((Γ j : ℂ) * torusNVel ρ Γ w j) := by ring
      _ = (Γ j : ℂ) * torusNVel ρ Γ w j := by rw [Complex.I_sq]; ring
  exact mul_left_cancel₀ hΓc hmul'

/-- Holomorphic conservative torus velocity:
$\dot w_j = \overline{\sum_{k \neq j} \Gamma_k F(\nu_j / \nu_k)}$. -/
theorem conservativeVel_torusHamiltonian_eq {N : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (Γ : Fin N → ℝ) (c : ℝ) {w : Fin N → ℂ}
    (havoid : ∀ j k : Fin N, j ≠ k → ∀ m : ℤ,
      Complex.exp (Complex.I * (w j - w k)) ≠ (ρ : ℂ) ^ m)
    {j : Fin N} (hΓ : Γ j ≠ 0) :
    conservativeVel Γ (torusHamiltonian ρ Γ (fun _ ↦ c)) w j = star (torusNVel ρ Γ w j) := by
  rw [← star_conservativeVel_torusHamiltonian_eq hρ0 hρ1 Γ c havoid hΓ, star_star]

/-- Conservation of the torus Hamiltonian along the conservative $N$-vortex flow (`eq:summary_F`):
$dH/dt = 0$. -/
theorem hasDerivAt_torusHamiltonian_along_conservative {N : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {Γ : Fin N → ℝ} (c : ℝ) {w : ℝ → Fin N → ℂ} {t : ℝ}
    (hΓ : ∀ j : Fin N, Γ j ≠ 0)
    (havoid : ∀ j k : Fin N, j ≠ k → ∀ m : ℤ,
      Complex.exp (Complex.I * (w t j - w t k)) ≠ (ρ : ℂ) ^ m)
    (hw : ∀ j : Fin N, HasDerivAt (fun s ↦ w s j) (star (torusNVel ρ Γ (w t) j)) t) :
    HasDerivAt (fun s ↦ torusHamiltonian ρ Γ (fun _ ↦ c) (w s)) 0 t := by
  refine hasDerivAt_hamiltonian_along_conservative hΓ
    (differentiableAt_torusHamiltonian hρ0 hρ1 Γ c havoid) fun j ↦ ?_
  rw [conservativeVel_torusHamiltonian_eq hρ0 hρ1 Γ c havoid (hΓ j)]
  exact hw j

/-- Explicit dissipation rate of the torus Hamiltonian along the dissipative flow:
$dH/dt = -\gamma \sum_j \kappa_j \Gamma_j |\dot{\overline{w}}_j^{\mathrm{cons}}|^2$. -/
theorem hasDerivAt_torusHamiltonian_along_dissipative {N : ℕ} {ρ γ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {κ Γ : Fin N → ℝ} (c : ℝ) {w : ℝ → Fin N → ℂ} {t : ℝ}
    (havoid : ∀ j k : Fin N, j ≠ k → ∀ m : ℤ,
      Complex.exp (Complex.I * (w t j - w t k)) ≠ (ρ : ℂ) ^ m)
    (hw : ∀ j : Fin N,
      HasDerivAt (fun s ↦ w s j)
        (dissipativeVel γ κ Γ (torusHamiltonian ρ Γ (fun _ ↦ c)) (w t) j) t) :
    HasDerivAt (fun s ↦ torusHamiltonian ρ Γ (fun _ ↦ c) (w s))
      (-γ * ∑ j : Fin N, κ j * Γ j * ‖torusNVel ρ Γ (w t) j‖ ^ 2) t := by
  have hd := hasDerivAt_hamiltonian_along_dissipative
    (differentiableAt_torusHamiltonian hρ0 hρ1 Γ c havoid) hw
  suffices hval :
      (-4 * γ * ∑ j : Fin N,
          (κ j / Γ j) * ‖wirtingerW (torusHamiltonian ρ Γ (fun _ ↦ c)) (w t) j‖ ^ 2) =
        -γ * ∑ j : Fin N, κ j * Γ j * ‖torusNVel ρ Γ (w t) j‖ ^ 2 by
    rwa [hval] at hd
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [wirtingerW_torusHamiltonian hρ0 hρ1 Γ c havoid j, norm_mul, norm_mul, norm_neg,
    norm_div, Complex.norm_I, norm_ofNat, Complex.norm_real]
  by_cases hΓj : Γ j = 0
  · simp [hΓj]
  · have hnorm_sq : (1 / 2 * |Γ j| * ‖torusNVel ρ Γ (w t) j‖) ^ 2 =
        (1 / 4 : ℝ) * (Γ j) ^ 2 * ‖torusNVel ρ Γ (w t) j‖ ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]; ring
    rw [Real.norm_eq_abs, hnorm_sq]
    field_simp [hΓj]

/-- Monotonic decay of the torus Hamiltonian along the dissipative flow on any convex time interval
when $\gamma \ge 0$ and $\kappa_j / \Gamma_j \ge 0$. -/
theorem antitoneOn_torusHamiltonian_along_dissipative {N : ℕ} {ρ γ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {κ Γ : Fin N → ℝ} (c : ℝ) {w : ℝ → Fin N → ℂ} {s : Set ℝ} (hs : Convex ℝ s)
    (hγ : 0 ≤ γ) (hκΓ : ∀ j : Fin N, 0 ≤ κ j / Γ j)
    (havoid : ∀ t ∈ s, ∀ j k : Fin N, j ≠ k → ∀ m : ℤ,
      Complex.exp (Complex.I * (w t j - w t k)) ≠ (ρ : ℂ) ^ m)
    (hw : ∀ t ∈ s, ∀ j : Fin N,
      HasDerivAt (fun r ↦ w r j)
        (dissipativeVel γ κ Γ (torusHamiltonian ρ Γ (fun _ ↦ c)) (w t) j) t) :
    AntitoneOn (fun t ↦ torusHamiltonian ρ Γ (fun _ ↦ c) (w t)) s :=
  antitoneOn_hamiltonian_along_dissipative hs hγ hκΓ
    (fun t ht ↦ differentiableAt_torusHamiltonian hρ0 hρ1 Γ c (havoid t ht)) hw

/-! ### Conservation of Circulation-Weighted Centroid -/

/-- Circulation-weighted cancellation of pair interactions (`eq:summary_antisym`):
$\sum_{j=1}^N \Gamma_j \dot{\overline{w}}_j = 0$. -/
theorem torusNVel_weighted_sum_eq_zero {N : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (Γ : Fin N → ℝ) {w : Fin N → ℂ}
    (havoid : ∀ j k : Fin N, j ≠ k → ∀ m : ℤ,
      Complex.exp (Complex.I * (w j - w k)) ≠ (ρ : ℂ) ^ m) :
    ∑ j : Fin N, (Γ j : ℂ) * torusNVel ρ Γ w j = 0 := by
  let S : ℂ := ∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j),
    (Γ j : ℂ) * (Γ k : ℂ) * torusInteractionF ρ (Complex.exp (Complex.I * (w j - w k)))
  have hS_eq : ∑ j : Fin N, (Γ j : ℂ) * torusNVel ρ Γ w j = S := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [torusNVel_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hS_neg : S = -S := by
    dsimp only [S]
    simp only [Finset.sum_filter]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      have hjj : ¬(j ≠ j) := not_not.mpr rfl
      rw [ite_eq_right hjj, neg_zero]
    · have hkj : k ≠ j := fun h ↦ hjk h.symm
      rw [ite_eq_left hkj, ite_eq_left hjk]
      have hinv : Complex.exp (Complex.I * (w j - w k)) =
          (Complex.exp (Complex.I * (w k - w j)))⁻¹ := by
        rw [← Complex.exp_neg]; congr 1; ring
      rw [hinv, torusInteractionF_inv hρ0 hρ1 (Complex.exp_ne_zero _) (havoid k j hkj)]
      ring
  rw [hS_eq]
  have h2S : (2 : ℂ) * S = 0 := by linear_combination hS_neg
  exact (mul_eq_zero.mp h2S).resolve_left (by norm_num)

/-- Zero time derivative of the complex circulation-weighted centroid $C = \sum_j \Gamma_j w_j$
along `torusNVel`. -/
theorem hasDerivAt_centroid_eq_zero {N : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {Γ : Fin N → ℝ} {w : ℝ → Fin N → ℂ} {t : ℝ}
    (havoid : ∀ j k : Fin N, j ≠ k → ∀ m : ℤ,
      Complex.exp (Complex.I * (w t j - w t k)) ≠ (ρ : ℂ) ^ m)
    (hw : ∀ j : Fin N, HasDerivAt (fun s ↦ w s j) (star (torusNVel ρ Γ (w t) j)) t) :
    HasDerivAt (fun s ↦ ∑ j : Fin N, (Γ j : ℂ) * w s j) 0 t := by
  have hsum : HasDerivAt (fun s ↦ ∑ j : Fin N, (Γ j : ℂ) * w s j)
      (∑ j : Fin N, (Γ j : ℂ) * star (torusNVel ρ Γ (w t) j)) t := by
    convert HasDerivAt.sum fun j _ ↦ (hw j).const_mul (Γ j : ℂ)
    simp
  have hzero : (∑ j : Fin N, (Γ j : ℂ) * star (torusNVel ρ Γ (w t) j)) = 0 := by
    have hconj : star (∑ j : Fin N, (Γ j : ℂ) * torusNVel ρ Γ (w t) j) = 0 := by
      rw [torusNVel_weighted_sum_eq_zero hρ0 hρ1 Γ havoid, star_zero]
    simpa only [map_sum, map_mul, Complex.star_def, Complex.conj_ofReal] using hconj
  rwa [hzero] at hsum

/-- Zero time derivative of the conjugate circulation-weighted centroid
$\overline{C} = \sum_j \Gamma_j \overline{w}_j$. -/
theorem hasDerivAt_star_centroid_eq_zero {N : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {Γ : Fin N → ℝ} {w : ℝ → Fin N → ℂ} {t : ℝ}
    (havoid : ∀ j k : Fin N, j ≠ k → ∀ m : ℤ,
      Complex.exp (Complex.I * (w t j - w t k)) ≠ (ρ : ℂ) ^ m)
    (hw : ∀ j : Fin N, HasDerivAt (fun s ↦ w s j) (star (torusNVel ρ Γ (w t) j)) t) :
    HasDerivAt (fun s ↦ ∑ j : Fin N, (Γ j : ℂ) * star (w s j)) 0 t := by
  have h := (hasDerivAt_centroid_eq_zero hρ0 hρ1 havoid hw).star
  rw [star_zero] at h
  convert h using 1
  ext s
  simp only [map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]

/-- Zero time derivative of the real centroid $\sum_j \Gamma_j x_j$ along `torusNVel`. -/
theorem hasDerivAt_real_centroid_eq_zero {N : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {Γ : Fin N → ℝ} {w : ℝ → Fin N → ℂ} {t : ℝ}
    (havoid : ∀ j k : Fin N, j ≠ k → ∀ m : ℤ,
      Complex.exp (Complex.I * (w t j - w t k)) ≠ (ρ : ℂ) ^ m)
    (hw : ∀ j : Fin N, HasDerivAt (fun s ↦ w s j) (star (torusNVel ρ Γ (w t) j)) t) :
    HasDerivAt (fun s ↦ ∑ j : Fin N, Γ j * (w s j).re) 0 t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_centroid_eq_zero hρ0 hρ1 havoid hw)
  rw [map_zero] at h
  convert h using 1
  ext s
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Zero time derivative of the imaginary centroid $\sum_j \Gamma_j y_j$ along `torusNVel`. -/
theorem hasDerivAt_imag_centroid_eq_zero {N : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {Γ : Fin N → ℝ} {w : ℝ → Fin N → ℂ} {t : ℝ}
    (havoid : ∀ j k : Fin N, j ≠ k → ∀ m : ℤ,
      Complex.exp (Complex.I * (w t j - w t k)) ≠ (ρ : ℂ) ^ m)
    (hw : ∀ j : Fin N, HasDerivAt (fun s ↦ w s j) (star (torusNVel ρ Γ (w t) j)) t) :
    HasDerivAt (fun s ↦ ∑ j : Fin N, Γ j * (w s j).im) 0 t := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_centroid_eq_zero hρ0 hρ1 havoid hw)
  rw [map_zero] at h
  convert h using 1
  ext s
  simp only [Function.comp_def, Complex.imCLM_apply, Complex.im_sum, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

/-- Global constancy of the circulation-weighted centroid $C = \sum_j \Gamma_j w_j(t)$ on any
convex time interval $s \subseteq \mathbb{R}$. -/
theorem centroid_const_on {N : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {Γ : Fin N → ℝ} {w : ℝ → Fin N → ℂ} {s : Set ℝ} (hs : Convex ℝ s)
    (havoid : ∀ t ∈ s, ∀ j k : Fin N, j ≠ k → ∀ m : ℤ,
      Complex.exp (Complex.I * (w t j - w t k)) ≠ (ρ : ℂ) ^ m)
    (hw : ∀ t ∈ s, ∀ j : Fin N, HasDerivAt (fun r ↦ w r j) (star (torusNVel ρ Γ (w t) j)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    (∑ j : Fin N, (Γ j : ℂ) * w t₁ j) = ∑ j : Fin N, (Γ j : ℂ) * w t₂ j := by
  have hbound := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t ↦ ∑ j : Fin N, (Γ j : ℂ) * w t j) (f' := fun _ ↦ (0 : ℂ)) (C := 0)
    (fun t ht ↦ (hasDerivAt_centroid_eq_zero hρ0 hρ1 (havoid t ht) (hw t ht)).hasDerivWithinAt)
    (fun _ _ ↦ by simp) ht₂ ht₁
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbound
  exact hbound

/-! ### Binary Reduction, Repaired Annulus ODE, and Counterexample -/

/-- Conservative binary relative conjugate velocity
$\frac{d\overline{w}_{12}}{dt} = (\Gamma_1 + \Gamma_2) F(e^{i w_{12}})$
(`eq:summary_binary_w12`). -/
noncomputable def torusBinaryRelVel (ρ Γ₁ Γ₂ : ℝ) (w₁₂ : ℂ) : ℂ :=
  ((Γ₁ + Γ₂ : ℝ) : ℂ) * torusInteractionF ρ (Complex.exp (Complex.I * w₁₂))

/-- Function-level defining equation for `torusBinaryRelVel`. -/
theorem torusBinaryRelVel_def :
    torusBinaryRelVel = fun ρ Γ₁ Γ₂ w₁₂ ↦
      ((Γ₁ + Γ₂ : ℝ) : ℂ) * torusInteractionF ρ (Complex.exp (Complex.I * w₁₂)) := by
  ext ρ Γ₁ Γ₂ w₁₂; rfl

/-- Pointwise evaluation of `torusBinaryRelVel`. -/
@[simp]
theorem torusBinaryRelVel_apply (ρ Γ₁ Γ₂ : ℝ) (w₁₂ : ℂ) :
    torusBinaryRelVel ρ Γ₁ Γ₂ w₁₂ =
      ((Γ₁ + Γ₂ : ℝ) : ℂ) * torusInteractionF ρ (Complex.exp (Complex.I * w₁₂)) := by
  rfl

/-- Exact reduction of the $N = 2$ vortex system to the relative velocity
`torusBinaryRelVel ρ Γ₁ Γ₂ (w 0 - w 1)` (`eq:summary_binary_w12`). -/
theorem torusNVel_two_sub_eq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (Γ₁ Γ₂ : ℝ) (w : Fin 2 → ℂ)
    (havoid : ∀ m : ℤ, Complex.exp (Complex.I * (w 0 - w 1)) ≠ (ρ : ℂ) ^ m) :
    torusNVel ρ ![Γ₁, Γ₂] w 0 - torusNVel ρ ![Γ₁, Γ₂] w 1 =
      torusBinaryRelVel ρ Γ₁ Γ₂ (w 0 - w 1) := by
  have hfilter0 : Finset.univ.filter (fun k : Fin 2 ↦ k ≠ 0) = {1} := by decide
  have hfilter1 : Finset.univ.filter (fun k : Fin 2 ↦ k ≠ 1) = {0} := by decide
  have hinv : Complex.exp (Complex.I * (w 1 - w 0)) =
      (Complex.exp (Complex.I * (w 0 - w 1)))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  simp only [torusNVel_apply, hfilter0, hfilter1, Finset.sum_singleton, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, torusBinaryRelVel_apply]
  rw [hinv, torusInteractionF_inv hρ0 hρ1 (Complex.exp_ne_zero _) havoid]
  push_cast
  ring

/-- Vanishing of the binary relative velocity for a conservative dipole ($\Gamma_1 + \Gamma_2 = 0$).
-/
theorem torusBinaryRelVel_dipole (ρ : ℝ) {Γ₁ Γ₂ : ℝ} (hdip : Γ₁ + Γ₂ = 0) (w₁₂ : ℂ) :
    torusBinaryRelVel ρ Γ₁ Γ₂ w₁₂ = 0 := by
  simp [torusBinaryRelVel_apply, hdip]

/-- Rigid translation of a conservative dipole ($\Gamma_1 + \Gamma_2 = 0$):
$\dot w_{12} = 0$ implies $w_{12}$ is constant on any convex time interval $s \subseteq \mathbb{R}$.
-/
theorem dipole_relCoord_const {ρ Γ₁ Γ₂ : ℝ} (hdip : Γ₁ + Γ₂ = 0) {w₁₂ : ℝ → ℂ} {s : Set ℝ}
    (hs : Convex ℝ s)
    (hw : ∀ t ∈ s, HasDerivAt (fun r ↦ star (w₁₂ r)) (torusBinaryRelVel ρ Γ₁ Γ₂ (w₁₂ t)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    w₁₂ t₁ = w₁₂ t₂ := by
  have hzero : ∀ t ∈ s, HasDerivAt w₁₂ 0 t := fun t ht ↦ by
    have h := (hw t ht).star
    rw [torusBinaryRelVel_dipole ρ hdip, star_zero] at h
    exact (funext fun r ↦ star_star (w₁₂ r)) ▸ h
  have hbound := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f := w₁₂)
    (f' := fun _ ↦ (0 : ℂ)) (C := 0) (fun t ht ↦ (hzero t ht).hasDerivWithinAt)
    (fun _ _ ↦ by simp) ht₂ ht₁
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbound
  exact hbound

/-- Stationary binary separation condition: for $\Gamma_1 + \Gamma_2 \neq 0$,
`torusBinaryRelVel ρ Γ₁ Γ₂ w₁₂ = 0` iff $F(\eta) = 0$. -/
theorem torusBinaryRelVel_eq_zero_iff (ρ : ℝ) {Γ₁ Γ₂ : ℝ} (hΓ : Γ₁ + Γ₂ ≠ 0) (w₁₂ : ℂ) :
    torusBinaryRelVel ρ Γ₁ Γ₂ w₁₂ = 0 ↔ torusInteractionF ρ (annulusCoord w₁₂) = 0 := by
  rw [torusBinaryRelVel_apply, annulusCoord_apply, mul_eq_zero, Complex.ofReal_eq_zero]
  exact or_iff_right hΓ

private lemma hasDerivAt_of_star_annulusVel {ρ Γtot : ℝ} {w₁₂ : ℝ → ℂ} {t : ℝ}
    (hw : HasDerivAt (fun s ↦ star (w₁₂ s))
      ((Γtot : ℂ) * torusInteractionF ρ (annulusCoord (w₁₂ t))) t) :
    HasDerivAt w₁₂
      ((Γtot : ℂ) * star (torusInteractionF ρ (annulusCoord (w₁₂ t)))) t := by
  have h1 : (fun s ↦ star (star (w₁₂ s))) = w₁₂ := funext fun s ↦ star_star (w₁₂ s)
  have h2 : star ((Γtot : ℂ) * torusInteractionF ρ (annulusCoord (w₁₂ t))) =
      (Γtot : ℂ) * star (torusInteractionF ρ (annulusCoord (w₁₂ t))) := by
    simp
  have hw' := hw.star
  rw [h1, h2] at hw'
  exact hw'

/-- Repaired annulus ODE (`eq:summary_eta`): from $\frac{d\overline{w}_{12}}{dt} =
\Gamma_{\mathrm{tot}} F(\eta)$, conjugating gives $\dot{w}_{12} = \Gamma_{\mathrm{tot}}
\overline{F(\eta)}$ and hence
$\dot{\eta} = i \eta \Gamma_{\mathrm{tot}} \overline{F(\eta)}$. -/
theorem hasDerivAt_annulus_eta {ρ Γ₁ Γ₂ : ℝ} {w₁₂ : ℝ → ℂ} {t : ℝ}
    (hw : HasDerivAt (fun s ↦ star (w₁₂ s))
      (((Γ₁ + Γ₂ : ℝ) : ℂ) * torusInteractionF ρ (annulusCoord (w₁₂ t))) t) :
    HasDerivAt (fun s ↦ annulusCoord (w₁₂ s))
      (Complex.I * annulusCoord (w₁₂ t) * ((Γ₁ + Γ₂ : ℝ) : ℂ) *
        star (torusInteractionF ρ (annulusCoord (w₁₂ t)))) t := by
  have hw_conj := hasDerivAt_of_star_annulusVel hw
  have hexp : HasDerivAt (fun s ↦ Complex.exp (Complex.I * w₁₂ s))
      (Complex.exp (Complex.I * w₁₂ t) *
        (Complex.I * (((Γ₁ + Γ₂ : ℝ) : ℂ) *
          star (torusInteractionF ρ (annulusCoord (w₁₂ t)))))) t :=
    (Complex.hasDerivAt_exp (Complex.I * w₁₂ t)).comp t (hw_conj.const_mul Complex.I)
  convert hexp using 1
  · ext s; exact annulusCoord_apply (w₁₂ s)
  · rw [annulusCoord_apply]; ring

/-- Repaired quadrature identity (`eq:summary_quadrature`): along the repaired annulus ODE,
$\frac{\dot{\eta}}{i \eta \overline{F(\eta)}} = \Gamma_{\mathrm{tot}}$ whenever $F(\eta) \neq 0$. -/
theorem annulus_eta_quadrature {ρ Γ₁ Γ₂ : ℝ} {w₁₂ : ℝ → ℂ} {η' : ℂ} {t : ℝ}
    (hw : HasDerivAt (fun s ↦ star (w₁₂ s))
      (((Γ₁ + Γ₂ : ℝ) : ℂ) * torusInteractionF ρ (annulusCoord (w₁₂ t))) t)
    (hη : HasDerivAt (fun s ↦ annulusCoord (w₁₂ s)) η' t)
    (hF : torusInteractionF ρ (annulusCoord (w₁₂ t)) ≠ 0) :
    η' / (Complex.I * annulusCoord (w₁₂ t) *
        star (torusInteractionF ρ (annulusCoord (w₁₂ t)))) =
      ((Γ₁ + Γ₂ : ℝ) : ℂ) := by
  have heq : η' = Complex.I * annulusCoord (w₁₂ t) * ((Γ₁ + Γ₂ : ℝ) : ℂ) *
      star (torusInteractionF ρ (annulusCoord (w₁₂ t))) :=
    hη.unique (hasDerivAt_annulus_eta hw)
  have hstar_ne : star (torusInteractionF ρ (annulusCoord (w₁₂ t))) ≠ 0 := by
    simpa only [ne_eq, star_eq_zero] using hF
  rw [heq]
  field_simp [Complex.I_ne_zero, annulusCoord_ne_zero (w₁₂ t), hstar_ne]

/-- Real part of the torus interaction kernel in terms of $K_R$ and $|\zeta|$. -/
theorem torusInteractionF_re (ρ : ℝ) (ζ : ℂ) :
    (torusInteractionF ρ ζ).re =
      (schottkyKleinKernel ρ ζ).re / (2 * Real.pi) - 1 / (4 * Real.pi) +
        Real.log ‖ζ‖ / (2 * Real.pi * Real.log ρ) := by
  rw [torusInteractionF_apply, Complex.add_re, Complex.sub_re,
    show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
    show (1 / (4 * (Real.pi : ℂ))) = ((1 / (4 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
    Complex.div_ofReal_re, Complex.ofReal_re, Complex.ofReal_re]

/-- Imaginary part of the torus interaction kernel in terms of $K_I$. -/
theorem torusInteractionF_im (ρ : ℝ) (ζ : ℂ) :
    (torusInteractionF ρ ζ).im = (schottkyKleinKernel ρ ζ).im / (2 * Real.pi) := by
  rw [torusInteractionF_apply, Complex.add_im, Complex.sub_im,
    show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
    show (1 / (4 * (Real.pi : ℂ))) = ((1 / (4 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
    Complex.div_ofReal_im, Complex.ofReal_im, Complex.ofReal_im, sub_zero, add_zero]

private lemma hasDerivAt_polar_mul_iff {r θ : ℝ → ℝ} {r' θ' t : ℝ}
    (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) (hrt : r t ≠ 0) (V : ℂ) :
    HasDerivAt (fun s ↦ (r s : ℂ) * Complex.exp (Complex.I * (θ s : ℂ))) V t ↔
      r' = (V * Complex.exp (-Complex.I * (θ t : ℂ))).re ∧
        θ' = (V * Complex.exp (-Complex.I * (θ t : ℂ))).im / r t := by
  have hrC : HasDerivAt (fun s ↦ (r s : ℂ)) (r' : ℂ) t := hr.ofReal_comp
  have hθC : HasDerivAt (fun s ↦ Complex.I * (θ s : ℂ)) (Complex.I * (θ' : ℂ)) t :=
    hθ.ofReal_comp.const_mul Complex.I
  have hexp : HasDerivAt (fun s ↦ Complex.exp (Complex.I * (θ s : ℂ)))
      (Complex.exp (Complex.I * (θ t : ℂ)) * (Complex.I * (θ' : ℂ))) t :=
    (Complex.hasDerivAt_exp (Complex.I * (θ t : ℂ))).comp t hθC
  have hw : HasDerivAt (fun s ↦ (r s : ℂ) * Complex.exp (Complex.I * (θ s : ℂ)))
      (((r' : ℂ) + Complex.I * (r t : ℂ) * (θ' : ℂ)) *
        Complex.exp (Complex.I * (θ t : ℂ))) t := by
    convert hrC.mul hexp using 1
    ring
  have hexp_mul : Complex.exp (Complex.I * (θ t : ℂ)) *
      Complex.exp (-Complex.I * (θ t : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  constructor
  · intro hV
    have heq := hw.unique hV
    have hmul : (r' : ℂ) + Complex.I * (r t : ℂ) * (θ' : ℂ) =
        V * Complex.exp (-Complex.I * (θ t : ℂ)) := by
      calc (r' : ℂ) + Complex.I * (r t : ℂ) * (θ' : ℂ)
          = ((r' : ℂ) + Complex.I * (r t : ℂ) * (θ' : ℂ)) *
              (Complex.exp (Complex.I * (θ t : ℂ)) * Complex.exp (-Complex.I * (θ t : ℂ))) := by
            rw [hexp_mul, mul_one]
        _ = (((r' : ℂ) + Complex.I * (r t : ℂ) * (θ' : ℂ)) *
              Complex.exp (Complex.I * (θ t : ℂ))) * Complex.exp (-Complex.I * (θ t : ℂ)) := by
            ring
        _ = V * Complex.exp (-Complex.I * (θ t : ℂ)) := by rw [heq]
    have hre := congrArg Complex.re hmul
    have him := congrArg Complex.im hmul
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, Complex.ofReal_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      one_mul, mul_zero, zero_add] at hre him
    refine ⟨?_, ?_⟩
    · rw [Complex.mul_re]; exact hre
    · rw [Complex.mul_im, ← him]; field_simp [hrt]
  · rintro ⟨hr'_eq, hθ'_eq⟩
    have hmul : (r' : ℂ) + Complex.I * (r t : ℂ) * (θ' : ℂ) =
        V * Complex.exp (-Complex.I * (θ t : ℂ)) := by
      apply Complex.ext
      · simp [hr'_eq]
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          one_mul, Complex.ofReal_re, mul_zero, zero_add, hθ'_eq]
        field_simp [hrt]
    have heq : (((r' : ℂ) + Complex.I * (r t : ℂ) * (θ' : ℂ)) *
        Complex.exp (Complex.I * (θ t : ℂ))) = V := by
      rw [hmul, mul_assoc, mul_comm (Complex.exp (-Complex.I * (θ t : ℂ))), hexp_mul, mul_one]
    rwa [heq] at hw

/-- Repaired polar equivalence for the annulus ODE $\dot{\eta} = i \eta \Gamma_{\mathrm{tot}}
\overline{F(\eta)}$ in polar coordinates $\eta = r e^{i\theta}$ ($r > 0$). -/
theorem hasDerivAt_annulus_polar_iff {r θ : ℝ → ℝ} {r' θ' t ρ Γ₁ Γ₂ : ℝ}
    (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) (hrt : r t ≠ 0) :
    let η := (r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ))
    HasDerivAt (fun s ↦ (r s : ℂ) * Complex.exp (Complex.I * (θ s : ℂ)))
        (Complex.I * η * ((Γ₁ + Γ₂ : ℝ) : ℂ) * star (torusInteractionF ρ η)) t ↔
      r' / r t = (Γ₁ + Γ₂) * (torusInteractionF ρ η).im ∧
        θ' = (Γ₁ + Γ₂) * (torusInteractionF ρ η).re := by
  intro η
  rw [hasDerivAt_polar_mul_iff hr hθ hrt]
  have hexp_mul : Complex.exp (Complex.I * (θ t : ℂ)) *
      Complex.exp (-Complex.I * (θ t : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hrot : Complex.I * η * ((Γ₁ + Γ₂ : ℝ) : ℂ) * star (torusInteractionF ρ η) *
      Complex.exp (-Complex.I * (θ t : ℂ)) =
      Complex.I * (r t : ℂ) * ((Γ₁ + Γ₂ : ℝ) : ℂ) * star (torusInteractionF ρ η) := by
    dsimp [η]
    calc Complex.I * ((r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ))) *
          ((Γ₁ + Γ₂ : ℝ) : ℂ) * star (torusInteractionF ρ η) *
          Complex.exp (-Complex.I * (θ t : ℂ))
        = Complex.I * (r t : ℂ) * ((Γ₁ + Γ₂ : ℝ) : ℂ) * star (torusInteractionF ρ η) *
            (Complex.exp (Complex.I * (θ t : ℂ)) * Complex.exp (-Complex.I * (θ t : ℂ))) := by
          ring
      _ = Complex.I * (r t : ℂ) * ((Γ₁ + Γ₂ : ℝ) : ℂ) * star (torusInteractionF ρ η) := by
          rw [hexp_mul, mul_one]
  rw [hrot]
  have hre : (Complex.I * (r t : ℂ) * ((Γ₁ + Γ₂ : ℝ) : ℂ) * star (torusInteractionF ρ η)).re =
      r t * ((Γ₁ + Γ₂) * (torusInteractionF ρ η).im) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have him : (Complex.I * (r t : ℂ) * ((Γ₁ + Γ₂ : ℝ) : ℂ) * star (torusInteractionF ρ η)).im /
      r t = (Γ₁ + Γ₂) * (torusInteractionF ρ η).re := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    field_simp [hrt]
    ring
  rw [hre, him]
  constructor
  · rintro ⟨hr'_eq, hθ'_eq⟩
    refine ⟨?_, hθ'_eq⟩
    rw [hr'_eq, mul_div_cancel_left₀ _ hrt]
  · rintro ⟨hr'_eq, hθ'_eq⟩
    refine ⟨?_, hθ'_eq⟩
    rw [← hr'_eq]
    field_simp [hrt]

/-- Repaired radial annulus equation (`eq:summary_r`):
$\frac{\dot{r}}{r} = +\Gamma_{\mathrm{tot}} \Im F(\eta) =
+\frac{\Gamma_{\mathrm{tot}}}{2\pi} K_I(\eta, \sqrt{\rho})$ (not minus). -/
theorem hasDerivAt_annulus_radius_repaired {r θ : ℝ → ℝ} {r' θ' t ρ Γ₁ Γ₂ : ℝ}
    (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) (hrt : r t ≠ 0)
    (hη : HasDerivAt (fun s ↦ (r s : ℂ) * Complex.exp (Complex.I * (θ s : ℂ)))
      (Complex.I * ((r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ))) *
        ((Γ₁ + Γ₂ : ℝ) : ℂ) *
        star (torusInteractionF ρ ((r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ))))) t) :
    r' / r t = (Γ₁ + Γ₂) *
        (torusInteractionF ρ ((r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)))).im ∧
      r' / r t = ((Γ₁ + Γ₂) / (2 * Real.pi)) *
        (schottkyKleinKernel ρ ((r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)))).im := by
  have h1 := ((hasDerivAt_annulus_polar_iff hr hθ hrt).mp hη).1
  refine ⟨h1, ?_⟩
  rw [h1, torusInteractionF_im]
  ring

/-- Angular annulus equation (`eq:summary_theta`):
$\dot{\theta} = +\Gamma_{\mathrm{tot}} \Re F(\eta) =
\Gamma_{\mathrm{tot}} \left(\frac{1}{2\pi} K_R(\eta, \sqrt{\rho}) - \frac{1}{4\pi} +
\frac{\log r}{2\pi\log\rho}\right)$ for $r > 0$. -/
theorem hasDerivAt_annulus_angle {r θ : ℝ → ℝ} {r' θ' t ρ Γ₁ Γ₂ : ℝ}
    (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) (hrt : 0 < r t)
    (hη : HasDerivAt (fun s ↦ (r s : ℂ) * Complex.exp (Complex.I * (θ s : ℂ)))
      (Complex.I * ((r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ))) *
        ((Γ₁ + Γ₂ : ℝ) : ℂ) *
        star (torusInteractionF ρ ((r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ))))) t) :
    θ' = (Γ₁ + Γ₂) *
        (torusInteractionF ρ ((r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)))).re ∧
      θ' = (Γ₁ + Γ₂) *
        ((schottkyKleinKernel ρ ((r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)))).re /
          (2 * Real.pi) - 1 / (4 * Real.pi) +
          Real.log (r t) / (2 * Real.pi * Real.log ρ)) := by
  have h2 := ((hasDerivAt_annulus_polar_iff hr hθ hrt.ne').mp hη).2
  have hnorm : ‖(r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ))‖ = r t := by
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hrt.le]
  refine ⟨h2, ?_⟩
  rw [h2, torusInteractionF_re, hnorm]

/-- Direct radial and angular derivatives of $r(s) = \|\eta(s)\|$ and $\theta(s) = \Re w_{12}(s)$
along a solution of $\frac{d\overline{w}_{12}}{dt} = \Gamma_{\mathrm{tot}} F(e^{i w_{12}})$. -/
theorem hasDerivAt_annulusCoord_norm_repaired {ρ Γ₁ Γ₂ : ℝ} {w₁₂ : ℝ → ℂ} {t : ℝ}
    (hw : HasDerivAt (fun s ↦ star (w₁₂ s))
      (((Γ₁ + Γ₂ : ℝ) : ℂ) * torusInteractionF ρ (annulusCoord (w₁₂ t))) t) :
    HasDerivAt (fun s ↦ ‖annulusCoord (w₁₂ s)‖)
      (‖annulusCoord (w₁₂ t)‖ *
        ((Γ₁ + Γ₂) * (torusInteractionF ρ (annulusCoord (w₁₂ t))).im)) t := by
  have hw_conj := hasDerivAt_of_star_annulusVel hw
  have him : HasDerivAt (fun s ↦ -(w₁₂ s).im)
      ((Γ₁ + Γ₂) * (torusInteractionF ρ (annulusCoord (w₁₂ t))).im) t := by
    have h1 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw_conj).neg
    simp only [Function.comp_def, Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul, add_zero,
      mul_neg, neg_neg] at h1
    exact h1
  have hexp := him.exp
  convert hexp using 1
  · ext s
    rw [annulusCoord_apply, mul_comm Complex.I (w₁₂ s), Complex.norm_exp_mul_I]
  · rw [annulusCoord_apply, mul_comm Complex.I (w₁₂ t), Complex.norm_exp_mul_I]

/-- Direct angular derivative $\dot{x}_{12} = \Gamma_{\mathrm{tot}} \Re F(\eta)$ along a
solution of $\frac{d\overline{w}_{12}}{dt} = \Gamma_{\mathrm{tot}} F(e^{i w_{12}})$. -/
theorem hasDerivAt_annulusCoord_re {ρ Γ₁ Γ₂ : ℝ} {w₁₂ : ℝ → ℂ} {t : ℝ}
    (hw : HasDerivAt (fun s ↦ star (w₁₂ s))
      (((Γ₁ + Γ₂ : ℝ) : ℂ) * torusInteractionF ρ (annulusCoord (w₁₂ t))) t) :
    HasDerivAt (fun s ↦ (w₁₂ s).re)
      ((Γ₁ + Γ₂) * (torusInteractionF ρ (annulusCoord (w₁₂ t))).re) t := by
  have hw_conj := hasDerivAt_of_star_annulusVel hw
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw_conj
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul,
    sub_zero] at hre
  exact hre

/-- Equal like-signed specialization ($\Gamma_1 = \Gamma_2 = \gamma$) of the repaired radial
and angular annulus equations (`eq:summary_theta` and repaired display below it). -/
theorem hasDerivAt_annulus_sameSign_repaired {r θ : ℝ → ℝ} {r' θ' t ρ γ : ℝ}
    (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) (hrt : 0 < r t)
    (hη : HasDerivAt (fun s ↦ (r s : ℂ) * Complex.exp (Complex.I * (θ s : ℂ)))
      (Complex.I * ((r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ))) *
        ((γ + γ : ℝ) : ℂ) *
        star (torusInteractionF ρ ((r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ))))) t) :
    r' / r t = (γ / Real.pi) *
        (schottkyKleinKernel ρ ((r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)))).im ∧
      θ' = (γ / Real.pi) *
        ((schottkyKleinKernel ρ ((r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)))).re -
          1 / 2 + Real.log (r t) / Real.log ρ) := by
  obtain ⟨_, hr_k⟩ := hasDerivAt_annulus_radius_repaired hr hθ hrt.ne' hη
  obtain ⟨_, hθ_k⟩ := hasDerivAt_annulus_angle hr hθ hrt hη
  refine ⟨?_, ?_⟩
  · rw [hr_k]; ring
  · rw [hθ_k]; ring

/-- Concrete disproof of the printed unconjugated annulus equations (`eq:summary_eta` and
`eq:summary_r`) at $\eta = i$ ($w_{12} = \pi / 2$) for every $0 < \rho < 1$ and
$\Gamma_{\mathrm{tot}} \neq 0$. -/
theorem torusEtaODE_printed_counterexample {ρ Γtot : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hΓ : Γtot ≠ 0) :
    annulusCoord ((Real.pi / 2 : ℝ) : ℂ) = Complex.I ∧
      Complex.I * Complex.I * (Γtot : ℂ) * torusInteractionF ρ Complex.I ≠
        Complex.I * Complex.I * (Γtot : ℂ) * star (torusInteractionF ρ Complex.I) ∧
      -(Γtot * (torusInteractionF ρ Complex.I).im) ≠
        Γtot * (torusInteractionF ρ Complex.I).im ∧
      -((Γtot / (2 * Real.pi)) * (schottkyKleinKernel ρ Complex.I).im) ≠
        (Γtot / (2 * Real.pi)) * (schottkyKleinKernel ρ Complex.I).im := by
  have hη : annulusCoord ((Real.pi / 2 : ℝ) : ℂ) = Complex.I := by
    rw [annulusCoord_apply, mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]
  have hF_im : (torusInteractionF ρ Complex.I).im < 0 := torusInteractionF_I_im_neg hρ0 hρ1
  have hK_im : (schottkyKleinKernel ρ Complex.I).im < 0 := schottkyKleinKernel_I_im_neg hρ0 hρ1
  have hIm_ne : Γtot * (torusInteractionF ρ Complex.I).im ≠ 0 := mul_ne_zero hΓ hF_im.ne
  have hK_ne : (Γtot / (2 * Real.pi)) * (schottkyKleinKernel ρ Complex.I).im ≠ 0 :=
    mul_ne_zero (div_ne_zero hΓ (by positivity)) hK_im.ne
  have h_r_ne : -(Γtot * (torusInteractionF ρ Complex.I).im) ≠
      Γtot * (torusInteractionF ρ Complex.I).im := by
    intro heq
    have h2 : 2 * (Γtot * (torusInteractionF ρ Complex.I).im) = 0 := by linarith
    exact hIm_ne ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  have h_k_ne : -((Γtot / (2 * Real.pi)) * (schottkyKleinKernel ρ Complex.I).im) ≠
      (Γtot / (2 * Real.pi)) * (schottkyKleinKernel ρ Complex.I).im := by
    intro heq
    have h2 : 2 * ((Γtot / (2 * Real.pi)) * (schottkyKleinKernel ρ Complex.I).im) = 0 := by
      linarith
    exact hK_ne ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  have h_eta_ne : Complex.I * Complex.I * (Γtot : ℂ) * torusInteractionF ρ Complex.I ≠
      Complex.I * Complex.I * (Γtot : ℂ) * star (torusInteractionF ρ Complex.I) := by
    intro heq
    have hII : Complex.I * Complex.I = (-1 : ℂ) := by rw [← sq, Complex.I_sq]
    rw [hII] at heq
    have him := congrArg Complex.im heq
    simp only [Complex.mul_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul, add_zero, neg_mul,
      one_mul] at him
    apply h_r_ne
    linarith
  exact ⟨hη, h_eta_ne, h_r_ne, h_k_ne⟩

/-- Trajectory-level disproof of the printed unconjugated `eq:summary_eta` at $w_{12}(0) = \pi/2$
($\eta(0) = i$): any trajectory satisfying `eq:summary_binary_w12` fails the printed
`eq:summary_eta` when $0 < \rho < 1$ and $\Gamma_{\mathrm{tot}} \neq 0$. -/
theorem not_hasDerivAt_printed_annulus_eta_at_I {ρ Γtot : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hΓ : Γtot ≠ 0) {w₁₂ : ℝ → ℂ} (hw0 : w₁₂ 0 = (Real.pi / 2 : ℝ))
    (hw : HasDerivAt (fun s ↦ star (w₁₂ s))
      ((Γtot : ℂ) * torusInteractionF ρ (annulusCoord (w₁₂ 0))) 0) :
    ¬ HasDerivAt (fun s ↦ annulusCoord (w₁₂ s))
      (Complex.I * annulusCoord (w₁₂ 0) * (Γtot : ℂ) *
        torusInteractionF ρ (annulusCoord (w₁₂ 0))) 0 := by
  intro hbad
  have hw' : HasDerivAt (fun s ↦ star (w₁₂ s))
      (((Γtot + 0 : ℝ) : ℂ) * torusInteractionF ρ (annulusCoord (w₁₂ 0))) 0 := by
    simpa only [add_zero] using hw
  have hgood := hasDerivAt_annulus_eta hw'
  have heq := hbad.unique hgood
  have hη : annulusCoord (w₁₂ 0) = Complex.I := by
    rw [hw0, annulusCoord_apply, mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]
  rw [hη, add_zero] at heq
  exact (torusEtaODE_printed_counterexample hρ0 hρ1 hΓ).2.1 heq

/-- Trajectory-level disproof of the printed unconjugated `eq:summary_r` at $w_{12}(0) = \pi/2$
($\eta(0) = i$) for any trajectory satisfying `eq:summary_binary_w12` ($0 < \rho < 1$,
$\Gamma_{\mathrm{tot}} \neq 0$). -/
theorem not_hasDerivAt_printed_annulus_radius_at_I {ρ Γtot : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hΓ : Γtot ≠ 0) {w₁₂ : ℝ → ℂ} (hw0 : w₁₂ 0 = (Real.pi / 2 : ℝ))
    (hw : HasDerivAt (fun s ↦ star (w₁₂ s))
      ((Γtot : ℂ) * torusInteractionF ρ (annulusCoord (w₁₂ 0))) 0) :
    ¬ HasDerivAt (fun s ↦ ‖annulusCoord (w₁₂ s)‖)
      (‖annulusCoord (w₁₂ 0)‖ *
        (-(Γtot * (torusInteractionF ρ (annulusCoord (w₁₂ 0))).im))) 0 := by
  intro hbad
  have hw' : HasDerivAt (fun s ↦ star (w₁₂ s))
      (((Γtot + 0 : ℝ) : ℂ) * torusInteractionF ρ (annulusCoord (w₁₂ 0))) 0 := by
    simpa only [add_zero] using hw
  have hgood := hasDerivAt_annulusCoord_norm_repaired hw'
  have heq := hbad.unique hgood
  have hη : annulusCoord (w₁₂ 0) = Complex.I := by
    rw [hw0, annulusCoord_apply, mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]
  rw [hη, Complex.norm_I, one_mul, one_mul, add_zero] at heq
  exact (torusEtaODE_printed_counterexample hρ0 hρ1 hΓ).2.2.1 heq

/-! ### Euclidean Orbital Frequency and Conservative Dipole Velocity -/

/-- Euclidean orbital frequency $\Omega_E = \frac{x \dot y - y \dot x}{x^2 + y^2}$ of a planar
relative separation vector $(x, y)$. -/
noncomputable def euclideanOrbitalFreq (x y x' y' : ℝ) : ℝ :=
  (x * y' - y * x') / (x ^ 2 + y ^ 2)

/-- Function-level defining equation for `euclideanOrbitalFreq`. -/
theorem euclideanOrbitalFreq_def :
    euclideanOrbitalFreq = fun x y x' y' ↦ (x * y' - y * x') / (x ^ 2 + y ^ 2) := by
  ext x y x' y'; rfl

/-- Pointwise evaluation of `euclideanOrbitalFreq`. -/
@[simp]
theorem euclideanOrbitalFreq_apply (x y x' y' : ℝ) :
    euclideanOrbitalFreq x y x' y' = (x * y' - y * x') / (x ^ 2 + y ^ 2) := by
  rfl

/-- Exact flat-torus Euclidean orbital frequency formula (`eq:summary_OmegaE`):
$\Omega_E = -\frac{\Gamma_{\mathrm{tot}}}{2\pi} \frac{x_{12} K_I + y_{12} K_R - \frac{1}{2} y_{12}
- y_{12}^2 / \log\rho}{x_{12}^2 + y_{12}^2}$. -/
noncomputable def torusOmegaEFormula (ρ Γtot x₁₂ y₁₂ : ℝ) : ℝ :=
  (-(Γtot / (2 * Real.pi)) *
    ((x₁₂ * (schottkyKleinKernel ρ (annulusCoord ((x₁₂ : ℂ) + Complex.I * (y₁₂ : ℂ)))).im +
      y₁₂ * (schottkyKleinKernel ρ (annulusCoord ((x₁₂ : ℂ) + Complex.I * (y₁₂ : ℂ)))).re -
      (1 / 2 : ℝ) * y₁₂ - y₁₂ ^ 2 / Real.log ρ) / (x₁₂ ^ 2 + y₁₂ ^ 2)) : ℝ)

/-- Function-level defining equation for `torusOmegaEFormula`. -/
theorem torusOmegaEFormula_def :
    torusOmegaEFormula = fun (ρ Γtot x₁₂ y₁₂ : ℝ) ↦
      -(Γtot / (2 * Real.pi)) *
        ((x₁₂ * (schottkyKleinKernel ρ (annulusCoord ((x₁₂ : ℂ) + Complex.I * (y₁₂ : ℂ)))).im +
          y₁₂ * (schottkyKleinKernel ρ (annulusCoord ((x₁₂ : ℂ) + Complex.I * (y₁₂ : ℂ)))).re -
          (1 / 2 : ℝ) * y₁₂ - y₁₂ ^ 2 / Real.log ρ) / (x₁₂ ^ 2 + y₁₂ ^ 2)) := by
  ext ρ Γtot x₁₂ y₁₂; rfl

/-- Pointwise evaluation of `torusOmegaEFormula`. -/
@[simp]
theorem torusOmegaEFormula_apply (ρ Γtot x₁₂ y₁₂ : ℝ) :
    torusOmegaEFormula ρ Γtot x₁₂ y₁₂ =
      (-(Γtot / (2 * Real.pi)) *
        ((x₁₂ * (schottkyKleinKernel ρ (annulusCoord ((x₁₂ : ℂ) + Complex.I * (y₁₂ : ℂ)))).im +
          y₁₂ * (schottkyKleinKernel ρ (annulusCoord ((x₁₂ : ℂ) + Complex.I * (y₁₂ : ℂ)))).re -
          (1 / 2 : ℝ) * y₁₂ - y₁₂ ^ 2 / Real.log ρ) / (x₁₂ ^ 2 + y₁₂ ^ 2)) : ℝ) := by
  rfl

/-- Derivation of `eq:summary_OmegaE` from the binary velocity $\dot{\overline{w}}_{12} =
\Gamma_{\mathrm{tot}} F(e^{i w_{12}})$. -/
theorem euclideanOrbitalFreq_eq_torusOmegaEFormula (ρ Γtot : ℝ) (w₁₂ : ℂ) :
    let v := star ((Γtot : ℂ) * torusInteractionF ρ (annulusCoord w₁₂))
    euclideanOrbitalFreq w₁₂.re w₁₂.im v.re v.im =
      torusOmegaEFormula ρ Γtot w₁₂.re w₁₂.im := by
  intro v
  have hw : ((w₁₂.re : ℂ) + Complex.I * (w₁₂.im : ℂ)) = w₁₂ := by
    apply Complex.ext <;> simp
  have hv_re : v.re = Γtot * (torusInteractionF ρ (annulusCoord w₁₂)).re := by
    simp only [v, Complex.star_def, Complex.conj_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hv_im : v.im = -Γtot * (torusInteractionF ρ (annulusCoord w₁₂)).im := by
    simp only [v, Complex.star_def, Complex.conj_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, neg_mul]
  have hlog : Real.log ‖annulusCoord w₁₂‖ = -w₁₂.im := by
    rw [annulusCoord_apply, mul_comm Complex.I w₁₂, Complex.norm_exp_mul_I, Real.log_exp]
  rw [euclideanOrbitalFreq_apply, torusOmegaEFormula_apply, hw, hv_re, hv_im,
    torusInteractionF_re, torusInteractionF_im, hlog]
  by_cases hzero : w₁₂.re ^ 2 + w₁₂.im ^ 2 = 0
  · simp [hzero]
  · field_simp [Real.pi_ne_zero, hzero]
    ring

/-- Trajectory-level verification of `eq:summary_OmegaE`: if $\dot{\overline{w}}_{12} =
\Gamma_{\mathrm{tot}} F(e^{i w_{12}})$ and $x_{12}(s) = \Re w_{12}(s)$, $y_{12}(s) = \Im w_{12}(s)$
have derivatives $x_{12}'$, $y_{12}'$ at $t$, then
`euclideanOrbitalFreq x₁₂(t) y₁₂(t) x₁₂' y₁₂' = torusOmegaEFormula ρ Γtot x₁₂(t) y₁₂(t)`. -/
theorem euclideanOrbitalFreq_eq_torusOmegaEFormula_of_hasDerivAt {ρ Γtot : ℝ} {w₁₂ : ℝ → ℂ}
    {x' y' t : ℝ}
    (hw : HasDerivAt (fun s ↦ star (w₁₂ s))
      ((Γtot : ℂ) * torusInteractionF ρ (annulusCoord (w₁₂ t))) t)
    (hx : HasDerivAt (fun s ↦ (w₁₂ s).re) x' t)
    (hy : HasDerivAt (fun s ↦ (w₁₂ s).im) y' t) :
    euclideanOrbitalFreq (w₁₂ t).re (w₁₂ t).im x' y' =
      torusOmegaEFormula ρ Γtot (w₁₂ t).re (w₁₂ t).im := by
  have hw_conj := hasDerivAt_of_star_annulusVel hw
  have hx_eq : x' = Complex.reCLM
      ((Γtot : ℂ) * star (torusInteractionF ρ (annulusCoord (w₁₂ t)))) :=
    hx.unique (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw_conj)
  have hy_eq : y' = Complex.imCLM
      ((Γtot : ℂ) * star (torusInteractionF ρ (annulusCoord (w₁₂ t)))) :=
    hy.unique (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw_conj)
  have hstar : ((Γtot : ℂ) * star (torusInteractionF ρ (annulusCoord (w₁₂ t)))) =
      star ((Γtot : ℂ) * torusInteractionF ρ (annulusCoord (w₁₂ t))) := by
    simp
  rw [hx_eq, hy_eq, hstar, Complex.reCLM_apply, Complex.imCLM_apply]
  exact euclideanOrbitalFreq_eq_torusOmegaEFormula ρ Γtot (w₁₂ t)

/-- Common complex conjugate translational velocity (`eq:summary_dipole_velocity`) for a
conservative vortex dipole ($\Gamma_1 = \gamma, \Gamma_2 = -\gamma$):
`torusNVel ρ ![γ, -γ] w 0 = torusNVel ρ ![γ, -γ] w 1 = -γ * torusInteractionF ρ η`. -/
theorem torusNVel_dipole_eq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (γ : ℝ) (w : Fin 2 → ℂ)
    (havoid : ∀ m : ℤ, Complex.exp (Complex.I * (w 0 - w 1)) ≠ (ρ : ℂ) ^ m) :
    let η := annulusCoord (w 0 - w 1)
    torusNVel ρ ![γ, -γ] w 0 = -(γ : ℂ) * torusInteractionF ρ η ∧
      torusNVel ρ ![γ, -γ] w 1 = -(γ : ℂ) * torusInteractionF ρ η := by
  intro η
  have hfilter0 : Finset.univ.filter (fun k : Fin 2 ↦ k ≠ 0) = {1} := by decide
  have hfilter1 : Finset.univ.filter (fun k : Fin 2 ↦ k ≠ 1) = {0} := by decide
  have hinv : Complex.exp (Complex.I * (w 1 - w 0)) =
      (Complex.exp (Complex.I * (w 0 - w 1)))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have h0 : ![γ, -γ] 0 = γ := rfl
  have h1 : ![γ, -γ] 1 = -γ := rfl
  rw [torusNVel_apply, torusNVel_apply, hfilter0, hfilter1, Finset.sum_singleton,
    Finset.sum_singleton, h0, h1, Complex.ofReal_neg]
  refine ⟨?_, ?_⟩
  · dsimp only [η]
    rw [annulusCoord_apply]
  · dsimp only [η]
    rw [annulusCoord_apply, hinv, torusInteractionF_inv hρ0 hρ1 (Complex.exp_ne_zero _) havoid]
    ring

/-- Real $x$-velocity of a conservative dipole (`eq:summary_dipole_velocity`):
$\dot{x} = -\frac{\gamma}{4\pi}\left[2 K_R(\eta, \sqrt{\rho}) - 1 -
\frac{2 y_{12}}{\log\rho}\right]$. -/
theorem torusNVel_dipole_re (ρ γ : ℝ) (w : Fin 2 → ℂ) :
    let η := annulusCoord (w 0 - w 1)
    let y₁₂ := (w 0 - w 1).im
    (star (-(γ : ℂ) * torusInteractionF ρ η)).re =
      -(γ / (4 * Real.pi)) *
        (2 * (schottkyKleinKernel ρ η).re - 1 - 2 * y₁₂ / Real.log ρ) := by
  intro η y₁₂
  have hlog : Real.log ‖η‖ = -y₁₂ := by
    dsimp [η, y₁₂]
    rw [show annulusCoord (w 0 - w 1) = annulusCoord (w 0) / annulusCoord (w 1) from by
      rw [annulusCoord_apply, annulusCoord_apply, annulusCoord_apply, ← Complex.exp_sub, mul_sub],
      log_norm_annulusCoord_div, ← Complex.sub_im]
  simp only [Complex.star_def, Complex.conj_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
  rw [torusInteractionF_re, hlog]
  ring

/-- Real $y$-velocity of a conservative dipole (`eq:summary_dipole_velocity`):
$\dot{y} = \frac{\gamma}{2\pi} K_I(\eta, \sqrt{\rho})$. -/
theorem torusNVel_dipole_im (ρ γ : ℝ) (w : Fin 2 → ℂ) :
    let η := annulusCoord (w 0 - w 1)
    (star (-(γ : ℂ) * torusInteractionF ρ η)).im =
      (γ / (2 * Real.pi)) * (schottkyKleinKernel ρ η).im := by
  intro η
  simp only [Complex.star_def, Complex.conj_im, Complex.mul_im, Complex.neg_re, Complex.ofReal_re,
    Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, add_zero]
  rw [torusInteractionF_im]
  ring

/-- Non-vacuity witness at $\rho = e^{-\pi}$: verifies lattice avoidance and differentiability of
the equal-vortex torus Hamiltonian, conservation of energy and centroid along a moving dipole
trajectory, and the repaired vs. printed annulus ODE separation at $\eta = i$. -/
theorem conservativeVortex_exp_neg_pi_witness :
    let ρ : ℝ := Real.exp (-Real.pi)
    let w : Fin 2 → ℂ := ![((Real.pi / 2 : ℝ) : ℂ), 0]
    let Γ : Fin 2 → ℝ := ![1, -1]
    let wDip : ℝ → Fin 2 → ℂ := fun t ↦
      ![((Real.pi / 2 : ℝ) : ℂ) + t * star (-(1 : ℂ) * torusInteractionF ρ Complex.I),
        t * star (-(1 : ℂ) * torusInteractionF ρ Complex.I)]
    let w₁₂ : ℝ → ℂ := fun t ↦ ((Real.pi / 2 : ℝ) : ℂ) + t * star (torusInteractionF ρ Complex.I)
    (0 < ρ ∧ ρ < 1) ∧
      (∀ j k : Fin 2, j ≠ k → ∀ m : ℤ,
        Complex.exp (Complex.I * (w j - w k)) ≠ (ρ : ℂ) ^ m) ∧
      DifferentiableAt ℝ (torusHamiltonian ρ ![1, 1] (fun _ ↦ 0)) w ∧
      (∑ j : Fin 2, (![1, 1] j : ℂ) * torusNVel ρ ![1, 1] w j = 0) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ torusHamiltonian ρ Γ (fun _ ↦ 0) (wDip s)) 0 t) ∧
      (∀ t₁ t₂ : ℝ, ∑ j : Fin 2, (Γ j : ℂ) * wDip t₁ j = ∑ j : Fin 2, (Γ j : ℂ) * wDip t₂ j) ∧
      HasDerivAt (fun s ↦ annulusCoord (w₁₂ s))
        (Complex.I * annulusCoord (w₁₂ 0) * ((1 + 0 : ℝ) : ℂ) *
          star (torusInteractionF ρ (annulusCoord (w₁₂ 0)))) 0 ∧
      ¬ HasDerivAt (fun s ↦ annulusCoord (w₁₂ s))
        (Complex.I * annulusCoord (w₁₂ 0) * (1 : ℂ) *
          torusInteractionF ρ (annulusCoord (w₁₂ 0))) 0 ∧
      ¬ HasDerivAt (fun s ↦ ‖annulusCoord (w₁₂ s)‖)
        (‖annulusCoord (w₁₂ 0)‖ *
          (-(1 * (torusInteractionF ρ (annulusCoord (w₁₂ 0))).im))) 0 := by
  intro ρ w Γ wDip w₁₂
  have hρ0 : 0 < ρ := Real.exp_pos (-Real.pi)
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)
  have hI_avoid : ∀ m : ℤ, Complex.I ≠ (ρ : ℂ) ^ m := I_ne_ofReal_zpow ρ
  have hnegI_avoid : ∀ m : ℤ, -Complex.I ≠ (ρ : ℂ) ^ m := fun m h ↦ by
    have him := congrArg Complex.im h
    rw [← Complex.ofReal_zpow, Complex.neg_im, Complex.I_im, Complex.ofReal_im] at him
    norm_num at him
  have hexp_pi2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have hexp_neg_pi2 : Complex.exp (Complex.I * -((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [mul_neg, Complex.exp_neg, hexp_pi2, Complex.inv_I]
  have hfin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j ↦ by
    rcases j with ⟨_ | _ | _, hj⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hj (by omega)
  have havoid_w : ∀ j k : Fin 2, j ≠ k → ∀ m : ℤ,
      Complex.exp (Complex.I * (w j - w k)) ≠ (ρ : ℂ) ^ m := by
    intro j k hjk m
    rcases hfin2 j with rfl | rfl <;> rcases hfin2 k with rfl | rfl
    · exact absurd rfl hjk
    · have hsub : w 0 - w 1 = ((Real.pi / 2 : ℝ) : ℂ) := sub_zero _
      rw [hsub, hexp_pi2]
      exact hI_avoid m
    · have hsub : w 1 - w 0 = -((Real.pi / 2 : ℝ) : ℂ) := zero_sub _
      rw [hsub, hexp_neg_pi2]
      exact hnegI_avoid m
    · exact absurd rfl hjk
  have hdiff_w : DifferentiableAt ℝ (torusHamiltonian ρ ![1, 1] (fun _ ↦ 0)) w :=
    differentiableAt_torusHamiltonian hρ0 hρ1 ![1, 1] 0 havoid_w
  have hsum_w : ∑ j : Fin 2, (![1, 1] j : ℂ) * torusNVel ρ ![1, 1] w j = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      (torusNVel_weighted_sum_eq_zero hρ0 hρ1 ![1, 1] havoid_w)
    rcases hfin2 j with rfl | rfl <;> simp
  have hdip_sub : ∀ t : ℝ, wDip t 0 - wDip t 1 = ((Real.pi / 2 : ℝ) : ℂ) := fun t ↦ by
    change (((Real.pi / 2 : ℝ) : ℂ) +
        (t : ℂ) * star (-(1 : ℂ) * torusInteractionF ρ Complex.I)) -
        (t : ℂ) * star (-(1 : ℂ) * torusInteractionF ρ Complex.I) = ((Real.pi / 2 : ℝ) : ℂ)
    ring
  have havoid_dip : ∀ t : ℝ, ∀ j k : Fin 2, j ≠ k → ∀ m : ℤ,
      Complex.exp (Complex.I * (wDip t j - wDip t k)) ≠ (ρ : ℂ) ^ m := by
    intro t j k hjk m
    rcases hfin2 j with rfl | rfl <;> rcases hfin2 k with rfl | rfl
    · exact absurd rfl hjk
    · rw [hdip_sub t, hexp_pi2]
      exact hI_avoid m
    · have hsub : wDip t 1 - wDip t 0 = -((Real.pi / 2 : ℝ) : ℂ) := by
        rw [← neg_sub, hdip_sub t]
      rw [hsub, hexp_neg_pi2]
      exact hnegI_avoid m
    · exact absurd rfl hjk
  have hvel_dip : ∀ t : ℝ, ∀ j : Fin 2,
      torusNVel ρ Γ (wDip t) j = -(1 : ℂ) * torusInteractionF ρ Complex.I := by
    intro t j
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hdip_eq := torusNVel_dipole_eq hρ0 hρ1 1 (wDip t) (havoid_dip t 0 1 h01)
    have hη_dip : annulusCoord (wDip t 0 - wDip t 1) = Complex.I := by
      rw [hdip_sub t, annulusCoord_apply, hexp_pi2]
    dsimp only at hdip_eq
    rw [hη_dip, Complex.ofReal_one] at hdip_eq
    rcases hfin2 j with rfl | rfl
    · exact hdip_eq.1
    · exact hdip_eq.2
  have hw_dip : ∀ t : ℝ, ∀ j : Fin 2,
      HasDerivAt (fun s ↦ wDip s j) (star (torusNVel ρ Γ (wDip t) j)) t := by
    intro t j
    rw [hvel_dip t j]
    have hmul : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * star (-(1 : ℂ) * torusInteractionF ρ Complex.I))
        (((1 : ℝ) : ℂ) * star (-(1 : ℂ) * torusInteractionF ρ Complex.I)) t :=
      (hasDerivAt_id t).ofReal_comp.mul_const (star (-(1 : ℂ) * torusInteractionF ρ Complex.I))
    rw [Complex.ofReal_one, one_mul] at hmul
    rcases hfin2 j with rfl | rfl
    · exact (hasDerivAt_const_add_iff ((Real.pi / 2 : ℝ) : ℂ)).mpr hmul
    · exact hmul
  have hΓ_ne : ∀ j : Fin 2, Γ j ≠ 0 := by
    intro j
    rcases hfin2 j with rfl | rfl
    · change (1 : ℝ) ≠ 0; norm_num
    · change (-1 : ℝ) ≠ 0; norm_num
  have hH_dip : ∀ t : ℝ, HasDerivAt (fun s ↦ torusHamiltonian ρ Γ (fun _ ↦ 0) (wDip s)) 0 t :=
    fun t ↦ hasDerivAt_torusHamiltonian_along_conservative hρ0 hρ1 0 hΓ_ne
      (havoid_dip t) (hw_dip t)
  have hcent_dip : ∀ t₁ t₂ : ℝ,
      ∑ j : Fin 2, (Γ j : ℂ) * wDip t₁ j = ∑ j : Fin 2, (Γ j : ℂ) * wDip t₂ j :=
    fun t₁ t₂ ↦ centroid_const_on hρ0 hρ1 convex_univ (fun t _ ↦ havoid_dip t)
      (fun t _ ↦ hw_dip t) (Set.mem_univ t₁) (Set.mem_univ t₂)
  have hw12_0 : w₁₂ 0 = ((Real.pi / 2 : ℝ) : ℂ) := by
    dsimp only [w₁₂]
    rw [Complex.ofReal_zero, zero_mul, add_zero]
  have hη12 : annulusCoord (w₁₂ 0) = Complex.I := by
    rw [hw12_0, annulusCoord_apply, hexp_pi2]
  have hw12_deriv : HasDerivAt w₁₂ (star (torusInteractionF ρ Complex.I)) 0 := by
    have hmul : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * star (torusInteractionF ρ Complex.I))
        (((1 : ℝ) : ℂ) * star (torusInteractionF ρ Complex.I)) 0 :=
      (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (star (torusInteractionF ρ Complex.I))
    rw [Complex.ofReal_one, one_mul] at hmul
    exact (hasDerivAt_const_add_iff ((Real.pi / 2 : ℝ) : ℂ)).mpr hmul
  have hw12_star : HasDerivAt (fun s ↦ star (w₁₂ s))
      (((1 : ℝ) : ℂ) * torusInteractionF ρ (annulusCoord (w₁₂ 0))) 0 := by
    rw [hη12, Complex.ofReal_one, one_mul]
    have hs := hw12_deriv.star
    rwa [star_star] at hs
  have hw12_star_add0 : HasDerivAt (fun s ↦ star (w₁₂ s))
      (((1 + 0 : ℝ) : ℂ) * torusInteractionF ρ (annulusCoord (w₁₂ 0))) 0 := by
    rwa [add_zero]
  have hη_bad := not_hasDerivAt_printed_annulus_eta_at_I hρ0 hρ1 one_ne_zero hw12_0 hw12_star
  rw [Complex.ofReal_one] at hη_bad
  exact ⟨⟨hρ0, hρ1⟩, havoid_w, hdiff_w, hsum_w, hH_dip, hcent_dip,
    hasDerivAt_annulus_eta (Γ₁ := 1) (Γ₂ := 0) hw12_star_add0,
    hη_bad,
    not_hasDerivAt_printed_annulus_radius_at_I hρ0 hρ1 one_ne_zero hw12_0 hw12_star⟩

end

end Papers.arxiv_2604_23857
