module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Rego-Monteiro, E. M. F. Curado, "A
   Nonlinear $q$-Deformed Schrödinger Equation", arXiv:2602.11312 (v1),
   https://arxiv.org/abs/2602.11312, DOI: https://doi.org/10.1016/j.physleta.2025.131100. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_11312/README.md.
-/

public import Papers.arxiv_2602_11312.Defs
public import Papers.arxiv_2602_11312.HamiltonianAndConservation
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Compiled-Source Discrepancy Counterexamples

Constructs explicit counterexamples on canonical carriers under all standing assumptions of
Rego-Monteiro and Curado (`arXiv:2602.11312v1`) for three discrepancies in the compiled source:

1. **Perturbative bracket discrepancy** (`\label{solutiontoepsilon}`, eq. 24): factoring $\exp(z)$
   outside the additive integration constant $c_2$ yields
   $\exp(z)[1 + \epsilon((1 - z + c_1) + c_2)] \ne \exp(z) + \epsilon(\exp(z)(1 - z + c_1) + c_2)$.
2. **Unconjugated gradient in the energy density** (`\label{properdensityen}`, eq. 32): writing
   $\vec{\nabla}\Psi \cdot \vec{\nabla}\Psi$ instead of $\vec{\nabla}\Psi^* \cdot \vec{\nabla}\Psi$
   violates energy continuity $\partial_t \mathcal{H}_{\mathrm{raw}} + \vec{\nabla} \cdot
   \vec{j}_E = 0$ on exact plane-wave solutions.
3. **Momentum continuity prefactor and sign discrepancy** (`\label{continuitymomentum}` and
   `\label{currentmomentum}`, eqs. 46–47): omitting $\frac{\hbar^2}{2m}$ from the momentum flux
   violates momentum conservation even at $q = 1$, and writing $+\frac{1-q}{q}\partial_{x_j} K$
   instead of $-\frac{1-q}{q}\partial_{x_j} K$ leaves a nonzero residual
   $2\frac{1-q}{q}\partial_{x_j} K \ne 0$ for $q \ne 0, 1$.

## Main declarations

- `Papers.arxiv_2602_11312.erratum_perturbative_bracket_discrepancy`: counterexample at
  $z = 1, \epsilon = 1, c_1 = 0, c_2 = 1$ to eq. (24).
- `Papers.arxiv_2602_11312.erratum_energy_density_unconjugated_grad`: counterexample in $d = 1$
  with $\hbar = 1, m = 1/2, q = 1, V = 0$ and $\Psi(x, t) = e^{i(x_0 - t)}$ to energy continuity
  with eq. (32).
- `Papers.arxiv_2602_11312.erratum_momentum_continuity_prefactor_and_sign`: counterexample in
  $d = 1$ with $\hbar = 2, m = 1, q = 1, V = 0$ and $\Psi(x, t) = 1 + e^{i(x_0 - t)}$ to the
  omitted $\hbar^2/(2m)$ prefactor in eqs. (46)–(47).
- `Papers.arxiv_2602_11312.erratum_momentum_continuity_sign_discrepancy`: general proof for
  $q \ne 0, 1$ that using the printed $+\frac{1-q}{q}\partial_{x_j} K$ sign with the repaired
  momentum flux `qMomentumCurrent` gives a nonzero residual whenever $\partial_{x_j} K \ne 0$.

## Source correspondence

- `RegoMonteiro_Curado-PLA.tex` (`arXiv:2602.11312v1`), eq. (24), eq. (32), and eqs. (46)–(47).
-/

public section

namespace Papers.arxiv_2602_11312

open Complex

private noncomputable def planeWave1D (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((x 0 - t : ℝ) : ℂ))

private noncomputable def twoWave1D (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : ℂ :=
  1 + planeWave1D x t

private noncomputable abbrev proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 1)

private lemma planeWave1D_contDiff_space (t : ℝ) :
    ContDiff ℝ 2 (fun y ↦ planeWave1D y t) := by
  refine Complex.contDiff_exp.comp (contDiff_const.mul ?_)
  exact Complex.ofRealCLM.contDiff.comp (proj0.contDiff.sub contDiff_const)

private lemma hasDerivAt_coord0 (x : EuclideanSpace ℝ (Fin 1)) :
    HasDerivAt (fun s : ℝ ↦ (x + (s - x 0) • spaceBasis 1 0) 0) 1 (x 0) := by
  have hev : (fun s : ℝ ↦ (x + (s - x 0) • spaceBasis 1 0) 0) = fun s : ℝ ↦ s := by
    ext s
    rw [spaceBasis_def]
    simp [EuclideanSpace.basisFun_apply]
  rw [hev]
  exact hasDerivAt_id (x 0)

private lemma hasDerivAt_planeWave1D_space (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ planeWave1D (x + (s - x 0) • spaceBasis 1 0) t)
      (Complex.I * planeWave1D x t) (x 0) := by
  have harg : HasDerivAt
      (fun s : ℝ ↦ Complex.I * (((x + (s - x 0) • spaceBasis 1 0) 0 - t : ℝ) : ℂ))
      Complex.I (x 0) := by
    have h1 := ((hasDerivAt_coord0 x).sub_const t).ofReal_comp
    simpa using h1.const_mul Complex.I
  simpa [planeWave1D, Function.comp_def, mul_comm] using harg.cexp

private lemma spacePartial_planeWave1D (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    spacePartial 0 (fun y ↦ planeWave1D y t) x = Complex.I * planeWave1D x t := by
  rw [spacePartial_def]
  have hline : HasDerivAt
      ((fun y ↦ planeWave1D y t) ∘ fun s : ℝ ↦ x + (s - x 0) • spaceBasis 1 0)
      (fderiv ℝ (fun y ↦ planeWave1D y t) x (spaceBasis 1 0)) (x 0) := by
    have hg : HasDerivAt (fun s : ℝ ↦ x + (s - x 0) • spaceBasis 1 0)
        (spaceBasis 1 0) (x 0) := by
      simpa using (((hasDerivAt_id (x 0)).sub_const (x 0)).smul_const (spaceBasis 1 0)).const_add x
    have hx0 : x + (x 0 - x 0) • spaceBasis 1 0 = x := by simp
    have hd : DifferentiableAt ℝ (fun y ↦ planeWave1D y t) (x + (x 0 - x 0) • spaceBasis 1 0) := by
      rw [hx0]
      exact ContDiff.differentiable (planeWave1D_contDiff_space t) (by decide) x
    simpa [hx0] using hd.hasFDerivAt.comp_hasDerivAt (x 0) hg
  exact hline.unique (hasDerivAt_planeWave1D_space x t)

private lemma hasDerivAt_planeWave1D_time (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ planeWave1D x s) (-Complex.I * planeWave1D x t) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * ((x 0 - s : ℝ) : ℂ)) (-Complex.I) t := by
    have h1 := ((hasDerivAt_id t).const_sub (x 0)).ofReal_comp
    simpa using h1.const_mul Complex.I
  simpa [planeWave1D, Function.comp_def, mul_comm] using harg.cexp

private lemma timeDeriv_planeWave1D (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    timeDeriv planeWave1D x t = -Complex.I * planeWave1D x t := by
  rw [timeDeriv_def]
  exact (hasDerivAt_planeWave1D_time x t).deriv

private lemma spaceLaplacian_planeWave1D (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    spaceLaplacian (fun y ↦ planeWave1D y t) x = -planeWave1D x t := by
  have hd1 := planeWave1D_contDiff_space t
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ planeWave1D y t)) x :=
    ContDiff.differentiable (ContDiff.fderiv_right (m := 1) hd1 (by norm_num)) (by decide) x
  rw [spaceLaplacian_eq_sum_spacePartial hfderiv]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    spacePartial_planeWave1D]
  have hlin : spacePartial 0 (fun y ↦ Complex.I * planeWave1D y t) x =
      Complex.I * spacePartial 0 (fun y ↦ planeWave1D y t) x := by
    rw [spacePartial_def, spacePartial_def]
    have hd : DifferentiableAt ℝ (fun y ↦ planeWave1D y t) x :=
      ContDiff.differentiable hd1 (by decide) x
    rw [(hd.hasFDerivAt.const_mul Complex.I).fderiv]
    simp [smul_eq_mul]
  rw [hlin, spacePartial_planeWave1D]
  calc
    Complex.I * (Complex.I * planeWave1D x t) = (Complex.I * Complex.I) * planeWave1D x t := by
      ring
    _ = -planeWave1D x t := by simp

private lemma planeWave1D_norm_sq (y : EuclideanSpace ℝ (Fin 1)) (s : ℝ) :
    ‖planeWave1D y s‖ ^ 2 = 1 := by
  rw [planeWave1D, Complex.norm_exp]
  simp

private lemma planeWave1D_star_mul (y : EuclideanSpace ℝ (Fin 1)) (s : ℝ) :
    star (planeWave1D y s) * planeWave1D y s = 1 := by
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast
  exact planeWave1D_norm_sq y s

private lemma planeWave1D_isProperSolution_one :
    IsQSchrodingerProperSolution 1 (1 / 2) 1 (fun _ ↦ 0) planeWave1D := by
  rw [isQSchrodingerProperSolution_def]
  intro x t
  rw [timeDeriv_planeWave1D, spaceLaplacian_planeWave1D, qModulusFactor_def]
  norm_num
  ring_nf
  simp [Complex.I_sq]

private lemma twoWave1D_isProperSolution :
    IsQSchrodingerProperSolution 2 1 1 (fun _ ↦ 0) twoWave1D := by
  rw [isQSchrodingerProperSolution_def]
  intro x t
  have htime : timeDeriv twoWave1D x t = -Complex.I * planeWave1D x t := by
    rw [timeDeriv_def]
    have hd : HasDerivAt (fun s : ℝ ↦ twoWave1D x s) (-Complex.I * planeWave1D x t) t := by
      simpa [twoWave1D] using (hasDerivAt_planeWave1D_time x t).const_add (1 : ℂ)
    exact hd.deriv
  have hlap : spaceLaplacian (fun y ↦ twoWave1D y t) x = -planeWave1D x t := by
    have hd1 := planeWave1D_contDiff_space t
    have hd2 : ContDiff ℝ 2 (fun y ↦ twoWave1D y t) := contDiff_const.add hd1
    have hfderiv : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ twoWave1D y t)) x :=
      ContDiff.differentiable (ContDiff.fderiv_right (m := 1) hd2 (by norm_num)) (by decide) x
    rw [spaceLaplacian_eq_sum_spacePartial hfderiv]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hp1 : (fun y ↦ spacePartial 0 (fun z ↦ twoWave1D z t) y) =
        fun y ↦ Complex.I * planeWave1D y t := by
      ext y
      rw [spacePartial_def]
      have hd : DifferentiableAt ℝ (fun z ↦ planeWave1D z t) y :=
        ContDiff.differentiable hd1 (by decide) y
      have hf : HasFDerivAt (fun z ↦ twoWave1D z t) (fderiv ℝ (fun z ↦ planeWave1D z t) y) y := by
        simpa [twoWave1D] using hd.hasFDerivAt.const_add (1 : ℂ)
      rw [hf.fderiv, ← spacePartial_def, spacePartial_planeWave1D]
    rw [hp1]
    have hlin : spacePartial 0 (fun y ↦ Complex.I * planeWave1D y t) x =
        Complex.I * spacePartial 0 (fun y ↦ planeWave1D y t) x := by
      rw [spacePartial_def, spacePartial_def]
      have hd : DifferentiableAt ℝ (fun y ↦ planeWave1D y t) x :=
        ContDiff.differentiable hd1 (by decide) x
      rw [(hd.hasFDerivAt.const_mul Complex.I).fderiv]
      simp [smul_eq_mul]
    rw [hlin, spacePartial_planeWave1D]
    calc
      Complex.I * (Complex.I * planeWave1D x t) = (Complex.I * Complex.I) * planeWave1D x t := by
        ring
      _ = -planeWave1D x t := by simp
  rw [htime, hlap, qModulusFactor_def]
  norm_num
  ring_nf
  simp [Complex.I_sq]

/-- Counterexample to the first-order perturbative bracket placement in eq. (24): evaluating at
$z = 1$, $\epsilon = 1$, $c_1 = 0$, $c_2 = 1$ gives
$2 e \ne e + 1$. -/
theorem erratum_perturbative_bracket_discrepancy :
    Complex.exp 1 * (1 + 1 * ((1 - 1 + 0) + 1)) ≠
      Complex.exp 1 + 1 * (Complex.exp 1 * (1 - 1 + 0) + 1) := by
  intro h
  have h1 : Complex.exp 1 = 1 := by
    linear_combination h
  have hre : (Complex.exp 1).re = (1 : ℂ).re := congrArg Complex.re h1
  rw [← Complex.ofReal_one, Complex.exp_ofReal_re] at hre
  exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne' hre

/-- Counterexample to the unconjugated gradient in eq. (32):
in $d = 1$ with $\hbar = 1, m = 1/2, q = 1, V = 0$, the exact plane-wave solution
$\Psi(x, t) = e^{i(x_0 - t)}$ satisfies `IsQSchrodingerProperSolution` everywhere yet violates
$\partial_t \mathcal{H}_{\mathrm{raw}} + \vec{\nabla} \cdot \vec{j}_E = 0$. -/
theorem erratum_energy_density_unconjugated_grad (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    IsQSchrodingerProperSolution 1 (1 / 2) 1 (fun _ ↦ 0)
        (fun (y : EuclideanSpace ℝ (Fin 1)) s ↦ Complex.exp (Complex.I * ((y 0 - s : ℝ) : ℂ))) ∧
      deriv (fun s ↦ faultyEnergyDensity 1 (1 / 2) (fun _ ↦ 0)
        (fun (y : EuclideanSpace ℝ (Fin 1)) u ↦
          Complex.exp (Complex.I * ((y 0 - u : ℝ) : ℂ))) x s) t +
      spaceDiv (fun y ↦ qEnergyCurrent 1 (1 / 2) 1 (fun _ ↦ 0)
        (fun (z : EuclideanSpace ℝ (Fin 1)) u ↦
          Complex.exp (Complex.I * ((z 0 - u : ℝ) : ℂ))) y t) x ≠ 0 := by
  refine ⟨planeWave1D_isProperSolution_one, ?_⟩
  change deriv (fun s ↦ faultyEnergyDensity 1 (1 / 2) (fun _ ↦ 0) planeWave1D x s) t +
      spaceDiv (fun y ↦ qEnergyCurrent 1 (1 / 2) 1 (fun _ ↦ 0) planeWave1D y t) x ≠ 0
  have hfaulty : (fun s ↦ faultyEnergyDensity 1 (1 / 2) (fun _ ↦ 0) planeWave1D x s) =
      fun s ↦ -(planeWave1D x s) ^ 2 := by
    ext s
    rw [faultyEnergyDensity_def, vecDot_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      spaceGrad_apply, spacePartial_planeWave1D]
    norm_num
    calc
      Complex.I * planeWave1D x s * (Complex.I * planeWave1D x s) =
          (Complex.I * Complex.I) * (planeWave1D x s) ^ 2 := by ring
      _ = -(planeWave1D x s) ^ 2 := by simp
  have hd_faulty :
      deriv (fun s ↦ faultyEnergyDensity 1 (1 / 2) (fun _ ↦ 0) planeWave1D x s) t =
        2 * Complex.I * (planeWave1D x t) ^ 2 := by
    rw [hfaulty]
    have hd : HasDerivAt (fun s ↦ -(planeWave1D x s) ^ 2)
        (2 * Complex.I * (planeWave1D x t) ^ 2) t := by
      have hsq := (hasDerivAt_planeWave1D_time x t).pow 2
      convert hsq.neg using 1
      ring
    exact hd.deriv
  have hcurr : (fun y ↦ qEnergyCurrent 1 (1 / 2) 1 (fun _ ↦ 0) planeWave1D y t 0) =
      fun _ ↦ 2 * Complex.I * Complex.I⁻¹ := by
    ext y
    rw [qEnergyCurrent_def, qModulusFactor_def, spacePartial_conj, spacePartial_planeWave1D,
      spaceLaplacian_planeWave1D]
    have hlap_conj : spaceLaplacian (fun z ↦ star (planeWave1D z t)) y =
        -star (planeWave1D y t) := by
      have hd1 : ContDiff ℝ 2 (fun z ↦ star (planeWave1D z t)) :=
        Complex.conjCLE.contDiff.comp (planeWave1D_contDiff_space t)
      have hfderiv : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ star (planeWave1D z t))) y :=
        ContDiff.differentiable (ContDiff.fderiv_right (m := 1) hd1 (by norm_num)) (by decide) y
      rw [spaceLaplacian_eq_sum_spacePartial hfderiv]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        spacePartial_conj]
      have hlap0 := spaceLaplacian_planeWave1D y t
      have hd_plane := planeWave1D_contDiff_space t
      have hfderiv0 : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ planeWave1D z t)) y :=
        ContDiff.differentiable (ContDiff.fderiv_right (m := 1) hd_plane (by norm_num))
          (by decide) y
      rw [spaceLaplacian_eq_sum_spacePartial hfderiv0] at hlap0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hlap0
      rw [hlap0, star_neg]
    rw [hlap_conj]
    have hnorm := planeWave1D_star_mul y t
    simp only [star_mul, Complex.star_def, Complex.conj_I]
    norm_num
    ring_nf
    simp only [Complex.star_def] at hnorm
    rw [Complex.I_sq, mul_assoc (-1 : ℂ), hnorm]
    ring
  have hdiv : spaceDiv (fun y ↦ qEnergyCurrent 1 (1 / 2) 1 (fun _ ↦ 0) planeWave1D y t) x = 0 := by
    rw [spaceDiv_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hcurr,
      spacePartial_def]
    simp
  rw [hd_faulty, hdiv, add_zero]
  exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    (pow_ne_zero 2 (Complex.exp_ne_zero _))

/-- Counterexample to the momentum continuity equation in eqs. (46)–(47)
(`\label{continuitymomentum}` and `\label{currentmomentum}`): in $d = 1$ with
$\hbar = 2, m = 1, q = 1, V = 0$, the exact superposition solution
$\Psi(x, t) = 1 + e^{i(x_0 - t)}$ satisfies `IsQSchrodingerProperSolution` everywhere yet violates
$\partial_t \mathcal{P}_0 + \vec{\nabla} \cdot \vec{j}_{\mathrm{raw}, 0} +
\frac{1 - q}{q} \partial_{x_0} K = 0$ because eq. (47) omits the prefactor $\frac{\hbar^2}{2m}$. -/
theorem erratum_momentum_continuity_prefactor_and_sign (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    IsQSchrodingerProperSolution 2 1 1 (fun _ ↦ 0)
        (fun (y : EuclideanSpace ℝ (Fin 1)) s ↦
          1 + Complex.exp (Complex.I * ((y 0 - s : ℝ) : ℂ))) ∧
      deriv (fun s ↦ qMomentumDensity 2 1 0
        (fun (y : EuclideanSpace ℝ (Fin 1)) u ↦
          1 + Complex.exp (Complex.I * ((y 0 - u : ℝ) : ℂ))) x s) t +
      spaceDiv (fun y ↦ faultyMomentumCurrent 0
        (fun (z : EuclideanSpace ℝ (Fin 1)) u ↦
          1 + Complex.exp (Complex.I * ((z 0 - u : ℝ) : ℂ))) y t) x +
      (((1 - 1) / 1 : ℝ) : ℂ) * spacePartial 0 (fun y ↦ kineticEnergyDensity 2 1
        (fun (z : EuclideanSpace ℝ (Fin 1)) u ↦
          1 + Complex.exp (Complex.I * ((z 0 - u : ℝ) : ℂ))) y t) x ≠ 0 := by
  refine ⟨twoWave1D_isProperSolution, ?_⟩
  change deriv (fun s ↦ qMomentumDensity 2 1 0 twoWave1D x s) t +
      spaceDiv (fun y ↦ faultyMomentumCurrent 0 twoWave1D y t) x +
      (((1 - 1) / 1 : ℝ) : ℂ) *
        spacePartial 0 (fun y ↦ kineticEnergyDensity 2 1 twoWave1D y t) x ≠ 0
  have hd1_space := planeWave1D_contDiff_space t
  have hpart_two : ∀ y s, spacePartial 0 (fun z ↦ twoWave1D z s) y =
      Complex.I * planeWave1D y s := by
    intro y s
    rw [spacePartial_def]
    have hd : DifferentiableAt ℝ (fun z ↦ planeWave1D z s) y :=
      ContDiff.differentiable (planeWave1D_contDiff_space s) (by decide) y
    have hf : HasFDerivAt (fun z ↦ twoWave1D z s) (fderiv ℝ (fun z ↦ planeWave1D z s) y) y := by
      simpa [twoWave1D] using hd.hasFDerivAt.const_add (1 : ℂ)
    rw [hf.fderiv, ← spacePartial_def, spacePartial_planeWave1D]
  have hmom : (fun s ↦ qMomentumDensity 2 1 0 twoWave1D x s) =
      fun s ↦ -2 * (planeWave1D x s + 1) := by
    ext s
    rw [qMomentumDensity_def]
    simp only [Complex.ofReal_one, div_one, Complex.cpow_one]
    rw [hpart_two]
    simp only [twoWave1D, star_add, star_one]
    norm_num
    ring_nf
    have hnorm := planeWave1D_star_mul x s
    simp only [Complex.star_def] at hnorm
    rw [Complex.I_sq, mul_assoc (-1 : ℂ), hnorm]
    ring
  have hd_mom : deriv (fun s ↦ qMomentumDensity 2 1 0 twoWave1D x s) t =
      2 * Complex.I * planeWave1D x t := by
    rw [hmom]
    have hd : HasDerivAt (fun s ↦ -2 * (planeWave1D x s + 1))
        (2 * Complex.I * planeWave1D x t) t := by
      have h1 := ((hasDerivAt_planeWave1D_time x t).add_const (1 : ℂ)).const_mul (-2 : ℂ)
      convert h1 using 1
      ring
    exact hd.deriv
  have hcurr : (fun y ↦ faultyMomentumCurrent 0 twoWave1D y t 0) =
      fun y ↦ -planeWave1D y t - 2 := by
    ext y
    rw [faultyMomentumCurrent_def, spacePartial_conj]
    simp only [hpart_two]
    have h2 : spacePartial 0 (fun z ↦ Complex.I * planeWave1D z t) y = -planeWave1D y t := by
      rw [spacePartial_def]
      have hd : DifferentiableAt ℝ (fun z ↦ planeWave1D z t) y :=
        ContDiff.differentiable hd1_space (by decide) y
      rw [(hd.hasFDerivAt.const_mul Complex.I).fderiv]
      simp only [smul_apply, smul_eq_mul, ← spacePartial_def, spacePartial_planeWave1D]
      calc
        Complex.I * (Complex.I * planeWave1D y t) = (Complex.I * Complex.I) * planeWave1D y t := by
          ring
        _ = -planeWave1D y t := by simp
    rw [h2]
    simp only [twoWave1D, star_add, star_one, star_mul, Complex.star_def, Complex.conj_I]
    ring_nf
    have hnorm := planeWave1D_star_mul y t
    simp only [Complex.star_def] at hnorm
    rw [Complex.I_sq, hnorm]
    ring
  have hdiv : spaceDiv (fun y ↦ faultyMomentumCurrent 0 twoWave1D y t) x =
      -Complex.I * planeWave1D x t := by
    rw [spaceDiv_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hcurr,
      spacePartial_def]
    have hd : DifferentiableAt ℝ (fun y ↦ planeWave1D y t) x :=
      ContDiff.differentiable hd1_space (by decide) x
    have hf : HasFDerivAt (fun y ↦ -planeWave1D y t - 2)
        (-fderiv ℝ (fun y ↦ planeWave1D y t) x) x := by
      simpa using hd.hasFDerivAt.neg.sub_const (2 : ℂ)
    rw [hf.fderiv]
    simp only [neg_apply, ← spacePartial_def, spacePartial_planeWave1D]
    ring
  rw [hd_mom, hdiv]
  norm_num
  have hsum : 2 * Complex.I * planeWave1D x t + -(Complex.I * planeWave1D x t) =
      Complex.I * planeWave1D x t := by ring
  rw [hsum]
  exact mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)

/-- Sign discrepancy in eq. (46): for any $q \ne 0, 1$,
$\hbar \ne 0$, $m \ne 0$, and any $C^3$ free solution $\Psi$ with
$\Psi(x, t) \in \mathrm{slitPlane}$ and $\partial_{x_j} K(x, t) \ne 0$, replacing the minus sign
in `qMomentum_balance_equation` with the printed plus sign $+\frac{1-q}{q}\partial_{x_j} K$
leaves a nonzero residual $2\frac{1-q}{q}\partial_{x_j} K(x, t) \ne 0$. -/
theorem erratum_momentum_continuity_sign_discrepancy {d : ℕ} (hbar m q : ℝ) (j : Fin d)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hq : q ≠ 0) (hq1 : q ≠ 1) (hhbar : hbar ≠ 0) (hm : m ≠ 0)
    (hΨ : ContDiff ℝ 3 (Function.uncurry Ψ)) (hslit : Ψ x t ∈ Complex.slitPlane)
    (hsol : IsQSchrodingerSolution hbar m q (fun _ ↦ 0) Ψ)
    (hK : spacePartial j (fun y ↦ kineticEnergyDensity hbar m Ψ y t) x ≠ 0) :
    deriv (fun s ↦ qMomentumDensity hbar q j Ψ x s) t +
      spaceDiv (fun y ↦ qMomentumCurrent hbar m j Ψ y t) x +
      (((1 - q) / q : ℝ) : ℂ) *
        spacePartial j (fun y ↦ kineticEnergyDensity hbar m Ψ y t) x ≠ 0 := by
  have hbal := qMomentum_balance_equation hbar m q j Ψ x t hq hhbar hm hΨ hslit hsol
  intro hplus
  have htwice :
      (2 : ℂ) * (((1 - q) / q : ℝ) : ℂ) *
        spacePartial j (fun y ↦ kineticEnergyDensity hbar m Ψ y t) x = 0 := by
    linear_combination hplus - hbal
  have hcoeff : ((1 - q) / q : ℝ) ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hq1)) hq
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hcoeff)) hK htwice

end Papers.arxiv_2602_11312
