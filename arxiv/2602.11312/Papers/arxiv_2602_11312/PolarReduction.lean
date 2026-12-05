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
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Traveling-Wave and Polar Amplitude-Phase Reduction

Formalizes Section 5 (`\label{numerical}`, eqs. 48–52) of Rego-Monteiro and Curado
(`arXiv:2602.11312v1`):

- Reduction of the $d$-dimensional nonlinear $q$-deformed Schrödinger equation with constant
  potential $V_0$ along traveling waves $\Psi(\vec{x}, t) = \Phi(\vec{k}\cdot\vec{x} - \omega t)$
  with dispersion $\omega = \frac{\hbar \|\vec{k}\|^2}{2m}$ to the one-dimensional complex ODE
  $-i q \Phi'(\xi) + (|\Phi(\xi)|^2)^{1-q} \Phi''(\xi) -
  \hat{V}(|\Phi(\xi)|^2)^{1-q} \Phi(\xi) = 0$.
- Substitution of the polar probability-density ansatz
  $\Psi(\xi) = \rho(\xi)^{\frac{1}{2q}} e^{i\theta(\xi)}$,
  yielding the complex normal-form decomposition and equivalence with the
  coupled real system for $(\rho, \theta)$.
- First integral $\frac{d}{d\xi}\left(\rho(\xi)^{1/q}\theta'(\xi) - \frac{1}{2}\rho(\xi)\right)
  = 0$ of the imaginary equation and exact constant-modulus solutions at $q = 1$ and $q = 0$.

## Main declarations

- `Papers.arxiv_2602_11312.travelingWave_real_ode`: traveling-wave reduction eq. (48).
- `Papers.arxiv_2602_11312.polarAnsatz`: polar representation
  $\rho(\xi)^{\frac{1}{2q}} e^{i\theta(\xi)}$ of eq. (49).
- `Papers.arxiv_2602_11312.polarAnsatz_complex_ode`: expanded complex ODE eq. (50).
- `Papers.arxiv_2602_11312.polarAnsatz_coupled_system_iff`: equivalence with the coupled
  imaginary and real equations (51)–(52).
- `Papers.arxiv_2602_11312.polarAnsatz_first_integral`: conservation law implied by eq. (51).
- `Papers.arxiv_2602_11312.planeWave_exact_q_one` and
  `Papers.arxiv_2602_11312.constantModulus_exact_q_zero`: exact plane-wave and constant-modulus
  solutions at $q = 1$ and $q = 0$.

## Source correspondence

- `RegoMonteiro_Curado-PLA.tex` (`arXiv:2602.11312v1`), Section 5.
-/

public section

namespace Papers.arxiv_2602_11312

open Complex InnerProductSpace Filter Topology

private lemma inner_spaceBasis_eq {d : ℕ} (k : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ⟪k, spaceBasis d i⟫_ℝ = k i := by
  rw [spaceBasis_def]
  simp [EuclideanSpace.basisFun_apply, PiLp.inner_apply]

private lemma spacePartial_comp_phase {d : ℕ} (k : EuclideanSpace ℝ (Fin d)) (omega t : ℝ)
    {g : ℝ → ℂ} (hg : Differentiable ℝ g) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    spacePartial i (fun y ↦ g (⟪k, y⟫_ℝ - omega * t)) x =
      deriv g (⟪k, x⟫_ℝ - omega * t) * (k i : ℂ) := by
  rw [spacePartial_def]
  have hph : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪k, y⟫_ℝ - omega * t)
      (innerSL ℝ k) x := by
    simpa using (innerSL ℝ k).hasFDerivAt.sub_const (omega * t)
  have hcomp := (hg (⟪k, x⟫_ℝ - omega * t)).hasDerivAt.hasFDerivAt.comp x hph
  change fderiv ℝ (g ∘ fun y ↦ ⟪k, y⟫_ℝ - omega * t) x (spaceBasis d i) = _
  rw [hcomp.fderiv]
  simp [ContinuousLinearMap.comp_apply, inner_spaceBasis_eq, mul_comm]

private lemma spaceLaplacian_comp_phase {d : ℕ} (k : EuclideanSpace ℝ (Fin d)) (omega t : ℝ)
    {Φ : ℝ → ℂ} (hΦ : ContDiff ℝ 2 Φ) (x : EuclideanSpace ℝ (Fin d)) :
    spaceLaplacian (fun y ↦ Φ (⟪k, y⟫_ℝ - omega * t)) x =
      deriv (deriv Φ) (⟪k, x⟫_ℝ - omega * t) * ((‖k‖ ^ 2 : ℝ) : ℂ) := by
  have hphase : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪k, y⟫_ℝ - omega * t) :=
    (innerSL ℝ k).contDiff.sub contDiff_const
  have hcomp_c2 : ContDiff ℝ 2 (fun y ↦ Φ (⟪k, y⟫_ℝ - omega * t)) := hΦ.comp hphase
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ Φ (⟪k, y⟫_ℝ - omega * t))) x :=
    ContDiff.differentiable (ContDiff.fderiv_right (m := 1) hcomp_c2 (by norm_num)) (by decide) x
  rw [spaceLaplacian_eq_sum_spacePartial hfderiv]
  have hΦ1 : Differentiable ℝ Φ := ContDiff.differentiable hΦ (by decide)
  have hΦ2 : Differentiable ℝ (deriv Φ) :=
    ContDiff.differentiable (ContDiff.deriv' (n := 1) hΦ) (by decide)
  have hinner : ∀ i : Fin d, (fun y ↦ spacePartial i (fun z ↦ Φ (⟪k, z⟫_ℝ - omega * t)) y) =
      fun y ↦ deriv Φ (⟪k, y⟫_ℝ - omega * t) * (k i : ℂ) := by
    intro i
    ext y
    exact spacePartial_comp_phase k omega t hΦ1 y i
  simp only [hinner]
  have hstep2 : ∀ i : Fin d,
      spacePartial i (fun y ↦ deriv Φ (⟪k, y⟫_ℝ - omega * t) * (k i : ℂ)) x =
        deriv (deriv Φ) (⟪k, x⟫_ℝ - omega * t) * ((k i : ℂ) ^ 2) := by
    intro i
    have hmul_part : spacePartial i (fun y ↦ deriv Φ (⟪k, y⟫_ℝ - omega * t) * (k i : ℂ)) x =
        spacePartial i (fun y ↦ deriv Φ (⟪k, y⟫_ℝ - omega * t)) x * (k i : ℂ) := by
      rw [spacePartial_def, spacePartial_def]
      have hd : DifferentiableAt ℝ (fun y ↦ deriv Φ (⟪k, y⟫_ℝ - omega * t)) x :=
        (hΦ2.comp (ContDiff.differentiable hphase (by decide))).differentiableAt
      have hfn : (fun y ↦ deriv Φ (⟪k, y⟫_ℝ - omega * t) * (k i : ℂ)) =
          fun y ↦ (k i : ℂ) * deriv Φ (⟪k, y⟫_ℝ - omega * t) := by
        ext y
        ring
      rw [hfn]
      have hf : HasFDerivAt (fun y ↦ (k i : ℂ) * deriv Φ (⟪k, y⟫_ℝ - omega * t))
          ((k i : ℂ) • fderiv ℝ (fun y ↦ deriv Φ (⟪k, y⟫_ℝ - omega * t)) x) x :=
        hd.hasFDerivAt.const_smul (k i : ℂ)
      rw [hf.fderiv]
      simp [smul_apply, mul_comm]
    rw [hmul_part, spacePartial_comp_phase k omega t hΦ2 x i]
    ring
  simp only [hstep2, ← Finset.mul_sum]
  congr 1
  have hnorm : ‖k‖ ^ 2 = ∑ i : Fin d, k i ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  push_cast
  rfl

/-- Traveling-wave reduction (`\label{qschrodinger4}`, eq. 48): for
$\Psi(\vec{x}, t) = \Phi(\vec{k}\cdot\vec{x} - \omega t)$ with
$\omega = \frac{\hbar \|\vec{k}\|^2}{2m}$, $\hbar \omega \ne 0$, and
$\hat{V} = \frac{V_0}{\hbar \omega}$, the nonlinear $q$-deformed Schrödinger equation
`IsQSchrodingerProperSolution` with constant potential $V_0$ is equivalent to the one-dimensional
ODE $-i q \Phi'(\xi) + (|\Phi(\xi)|^2)^{1-q} \Phi''(\xi) -
\hat{V}(|\Phi(\xi)|^2)^{1-q}\Phi(\xi) = 0$. -/
theorem travelingWave_real_ode {d : ℕ} (hbar m q V₀ : ℝ)
    (k : EuclideanSpace ℝ (Fin d)) {Φ : ℝ → ℂ} (hΦ : ContDiff ℝ 2 Φ)
    (homega : hbar * (hbar * ‖k‖ ^ 2 / (2 * m)) ≠ 0) :
    IsQSchrodingerProperSolution hbar m q (fun _ ↦ V₀)
        (fun x t ↦ Φ (⟪k, x⟫_ℝ - (hbar * ‖k‖ ^ 2 / (2 * m)) * t)) ↔
      ∀ xi : ℝ,
        -Complex.I * (q : ℂ) * deriv Φ xi +
          (((‖Φ xi‖ ^ 2) ^ (1 - q) : ℝ) : ℂ) * deriv (deriv Φ) xi -
          ((V₀ / (hbar * (hbar * ‖k‖ ^ 2 / (2 * m))) : ℝ) : ℂ) *
            (((‖Φ xi‖ ^ 2) ^ (1 - q) : ℝ) : ℂ) * Φ xi = 0 := by
  set omega : ℝ := hbar * ‖k‖ ^ 2 / (2 * m)
  have homega_ne : omega ≠ 0 := right_ne_zero_of_mul homega
  have hΦ1 : Differentiable ℝ Φ := ContDiff.differentiable hΦ (by decide)
  rw [isQSchrodingerProperSolution_def]
  have hpoint : ∀ (x : EuclideanSpace ℝ (Fin d)) (t : ℝ),
      Complex.I * (q : ℂ) * (hbar : ℂ) *
          timeDeriv (fun y s ↦ Φ (⟪k, y⟫_ℝ - omega * s)) x t +
        ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
          (qModulusFactor q (fun y s ↦ Φ (⟪k, y⟫_ℝ - omega * s)) x t : ℂ) *
          spaceLaplacian (fun y ↦ Φ (⟪k, y⟫_ℝ - omega * t)) x -
        (V₀ : ℂ) *
          (qModulusFactor q (fun y s ↦ Φ (⟪k, y⟫_ℝ - omega * s)) x t : ℂ) *
          Φ (⟪k, x⟫_ℝ - omega * t) =
      ((hbar * omega : ℝ) : ℂ) *
        (-Complex.I * (q : ℂ) * deriv Φ (⟪k, x⟫_ℝ - omega * t) +
          (((‖Φ (⟪k, x⟫_ℝ - omega * t)‖ ^ 2) ^ (1 - q) : ℝ) : ℂ) *
            deriv (deriv Φ) (⟪k, x⟫_ℝ - omega * t) -
          ((V₀ / (hbar * omega) : ℝ) : ℂ) *
            (((‖Φ (⟪k, x⟫_ℝ - omega * t)‖ ^ 2) ^ (1 - q) : ℝ) : ℂ) *
            Φ (⟪k, x⟫_ℝ - omega * t)) := by
    intro x t
    have htime : timeDeriv (fun y s ↦ Φ (⟪k, y⟫_ℝ - omega * s)) x t =
        -(omega : ℂ) * deriv Φ (⟪k, x⟫_ℝ - omega * t) := by
      rw [timeDeriv_def]
      have hph : HasDerivAt (fun s : ℝ ↦ ⟪k, x⟫_ℝ - omega * s) (-omega) t := by
        simpa using ((hasDerivAt_id t).const_mul omega).const_sub ⟪k, x⟫_ℝ
      have hd := HasDerivAt.scomp t (hΦ1 (⟪k, x⟫_ℝ - omega * t)).hasDerivAt hph
      change deriv (Φ ∘ fun s : ℝ ↦ ⟪k, x⟫_ℝ - omega * s) t = _
      rw [hd.deriv]
      simp [Complex.real_smul]
    rw [htime, spaceLaplacian_comp_phase k omega t hΦ x, qModulusFactor_def]
    have hdisp : ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ) =
        ((hbar * omega : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      dsimp only [omega]
      ring
    have hpot : (V₀ : ℂ) = ((hbar * omega : ℝ) : ℂ) * ((V₀ / (hbar * omega) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ V₀ homega]
    calc
      Complex.I * (q : ℂ) * (hbar : ℂ) * (-(omega : ℂ) * deriv Φ (⟪k, x⟫_ℝ - omega * t)) +
          ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
            (((‖Φ (⟪k, x⟫_ℝ - omega * t)‖ ^ 2) ^ (1 - q) : ℝ) : ℂ) *
            (deriv (deriv Φ) (⟪k, x⟫_ℝ - omega * t) * ((‖k‖ ^ 2 : ℝ) : ℂ)) -
          (V₀ : ℂ) * (((‖Φ (⟪k, x⟫_ℝ - omega * t)‖ ^ 2) ^ (1 - q) : ℝ) : ℂ) *
            Φ (⟪k, x⟫_ℝ - omega * t) =
        (((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ)) *
            (((‖Φ (⟪k, x⟫_ℝ - omega * t)‖ ^ 2) ^ (1 - q) : ℝ) : ℂ) *
            deriv (deriv Φ) (⟪k, x⟫_ℝ - omega * t) -
          Complex.I * (q : ℂ) * ((hbar : ℂ) * (omega : ℂ)) *
            deriv Φ (⟪k, x⟫_ℝ - omega * t) -
          (V₀ : ℂ) * (((‖Φ (⟪k, x⟫_ℝ - omega * t)‖ ^ 2) ^ (1 - q) : ℝ) : ℂ) *
            Φ (⟪k, x⟫_ℝ - omega * t) := by ring
      _ = ((hbar * omega : ℝ) : ℂ) *
            (-Complex.I * (q : ℂ) * deriv Φ (⟪k, x⟫_ℝ - omega * t) +
              (((‖Φ (⟪k, x⟫_ℝ - omega * t)‖ ^ 2) ^ (1 - q) : ℝ) : ℂ) *
                deriv (deriv Φ) (⟪k, x⟫_ℝ - omega * t) -
              ((V₀ / (hbar * omega) : ℝ) : ℂ) *
                (((‖Φ (⟪k, x⟫_ℝ - omega * t)‖ ^ 2) ^ (1 - q) : ℝ) : ℂ) *
                Φ (⟪k, x⟫_ℝ - omega * t)) := by
        rw [hdisp, hpot, Complex.ofReal_mul]
        ring
  have homegaC : ((hbar * omega : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr homega
  constructor
  · intro hsol xi
    have h0 := hsol 0 (-xi / omega)
    rw [hpoint, mul_eq_zero] at h0
    have hxi : ⟪k, (0 : EuclideanSpace ℝ (Fin d))⟫_ℝ - omega * (-xi / omega) = xi := by
      simp [mul_div_cancel₀ _ homega_ne]
    rw [hxi] at h0
    exact h0.resolve_left homegaC
  · intro hode x t
    rw [hpoint, hode (⟪k, x⟫_ℝ - omega * t), mul_zero]

/-- Polar amplitude-phase ansatz $\Psi(\xi) = \rho(\xi)^{\frac{1}{2q}} e^{i\theta(\xi)}$
expressing the traveling wave in terms of the generalized probability density
$\rho = (\Psi^* \Psi)^q$. -/
noncomputable def polarAnsatz (q : ℝ) (rho theta : ℝ → ℝ) (xi : ℝ) : ℂ :=
  ((rho xi ^ (1 / (2 * q)) : ℝ) : ℂ) * Complex.exp (Complex.I * (theta xi : ℂ))

/-- Definitional unfolding of `polarAnsatz`. -/
theorem polarAnsatz_def (q : ℝ) (rho theta : ℝ → ℝ) (xi : ℝ) :
    polarAnsatz q rho theta xi =
      ((rho xi ^ (1 / (2 * q)) : ℝ) : ℂ) * Complex.exp (Complex.I * (theta xi : ℂ)) := by
  unfold polarAnsatz
  rfl

private lemma norm_sq_rpow_polarAnsatz {q : ℝ} (hq : q ≠ 0) {rho theta : ℝ → ℝ} {xi : ℝ}
    (hrho_pos : 0 < rho xi) :
    (‖polarAnsatz q rho theta xi‖ ^ 2) ^ (1 - q) = rho xi ^ ((2 - 2 * q) / (2 * q)) := by
  rw [polarAnsatz_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hrho_pos _).le]
  have hexp_norm : ‖Complex.exp (Complex.I * (theta xi : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [hexp_norm, mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hrho_pos.le,
    ← Real.rpow_mul hrho_pos.le]
  congr 1
  field_simp [hq]
  ring

private lemma hasDerivAt_rpow_of_pos {f : ℝ → ℝ} {x a : ℝ} (hf : DifferentiableAt ℝ f x)
    (hfx : 0 < f x) :
    HasDerivAt (fun s ↦ f s ^ a) (a * f x ^ (a - 1) * deriv f x) x := by
  simpa [Function.comp_def] using
    HasDerivAt.comp x (Real.hasDerivAt_rpow_const (Or.inl hfx.ne')) hf.hasDerivAt

private lemma hasDerivAt_amp_and_second {q : ℝ} (hq : q ≠ 0) {rho : ℝ → ℝ} {xi : ℝ}
    (hrho_pos : 0 < rho xi) (hrho : ContDiff ℝ 2 rho) :
    HasDerivAt (fun s ↦ rho s ^ (1 / (2 * q)))
        ((1 / (2 * q)) * rho xi ^ ((1 - 2 * q) / (2 * q)) * deriv rho xi) xi ∧
      HasDerivAt (fun s ↦ deriv (fun u ↦ rho u ^ (1 / (2 * q))) s)
        (((1 - 2 * q) / (4 * q ^ 2)) * rho xi ^ ((1 - 4 * q) / (2 * q)) * (deriv rho xi) ^ 2 +
          (1 / (2 * q)) * rho xi ^ ((1 - 2 * q) / (2 * q)) * deriv (deriv rho) xi) xi := by
  have hrho1 : Differentiable ℝ rho := ContDiff.differentiable hrho (by decide)
  have hrho2 : Differentiable ℝ (deriv rho) :=
    ContDiff.differentiable (ContDiff.deriv' (n := 1) hrho) (by decide)
  have hexp1 : 1 / (2 * q) - 1 = (1 - 2 * q) / (2 * q) := by field_simp [hq]
  have hd1 : ∀ s, 0 < rho s → HasDerivAt (fun u ↦ rho u ^ (1 / (2 * q)))
      ((1 / (2 * q)) * rho s ^ ((1 - 2 * q) / (2 * q)) * deriv rho s) s := by
    intro s hs
    have h := hasDerivAt_rpow_of_pos (a := 1 / (2 * q)) (hrho1 s) hs
    rwa [hexp1] at h
  refine ⟨hd1 xi hrho_pos, ?_⟩
  have hopen : IsOpen {s : ℝ | 0 < rho s} := isOpen_lt continuous_const (ContDiff.continuous hrho)
  have hev : (fun s ↦ deriv (fun u ↦ rho u ^ (1 / (2 * q))) s) =ᶠ[𝓝 xi]
      fun s ↦ (1 / (2 * q)) * rho s ^ ((1 - 2 * q) / (2 * q)) * deriv rho s := by
    filter_upwards [hopen.mem_nhds hrho_pos] with s hs
    exact (hd1 s hs).deriv
  have hpow2 : HasDerivAt (fun s ↦ rho s ^ ((1 - 2 * q) / (2 * q)))
      (((1 - 2 * q) / (2 * q)) * rho xi ^ ((1 - 4 * q) / (2 * q)) * deriv rho xi) xi := by
    have h := hasDerivAt_rpow_of_pos (a := (1 - 2 * q) / (2 * q)) (hrho1 xi) hrho_pos
    have hexp2 : (1 - 2 * q) / (2 * q) - 1 = (1 - 4 * q) / (2 * q) := by
      field_simp [hq]
      ring
    rwa [hexp2] at h
  have hprod := (hpow2.const_mul (1 / (2 * q))).mul (hrho2 xi).hasDerivAt
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hq]
  ring

private lemma hasDerivAt_phase_and_second {theta : ℝ → ℝ} {xi : ℝ} (htheta : ContDiff ℝ 2 theta) :
    HasDerivAt (fun s ↦ Complex.exp (Complex.I * (theta s : ℂ)))
        (Complex.I * ((deriv theta xi : ℝ) : ℂ) * Complex.exp (Complex.I * (theta xi : ℂ))) xi ∧
      HasDerivAt (fun s ↦ deriv (fun u ↦ Complex.exp (Complex.I * (theta u : ℂ))) s)
        ((-((deriv theta xi : ℝ) : ℂ) ^ 2 + Complex.I * ((deriv (deriv theta) xi : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (theta xi : ℂ))) xi := by
  have hth1 : Differentiable ℝ theta := ContDiff.differentiable htheta (by decide)
  have hth2 : Differentiable ℝ (deriv theta) :=
    ContDiff.differentiable (ContDiff.deriv' (n := 1) htheta) (by decide)
  have hd1 : ∀ s, HasDerivAt (fun u ↦ Complex.exp (Complex.I * (theta u : ℂ)))
      (Complex.I * ((deriv theta s : ℝ) : ℂ) * Complex.exp (Complex.I * (theta s : ℂ))) s := by
    intro s
    have h0 : HasDerivAt (fun u : ℝ ↦ (theta u : ℂ)) ((deriv theta s : ℝ) : ℂ) s :=
      (hth1 s).hasDerivAt.ofReal_comp
    have harg := h0.const_mul Complex.I
    simpa [Function.comp_def, mul_comm] using harg.cexp
  refine ⟨hd1 xi, ?_⟩
  have hev : (fun s ↦ deriv (fun u ↦ Complex.exp (Complex.I * (theta u : ℂ))) s) =
      fun s ↦ Complex.I * ((deriv theta s : ℝ) : ℂ) * Complex.exp (Complex.I * (theta s : ℂ)) := by
    ext s
    exact (hd1 s).deriv
  rw [hev]
  have hth2c : HasDerivAt (fun s ↦ Complex.I * ((deriv theta s : ℝ) : ℂ))
      (Complex.I * ((deriv (deriv theta) xi : ℝ) : ℂ)) xi := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ((deriv theta s : ℝ) : ℂ))
        ((deriv (deriv theta) xi : ℝ) : ℂ) xi :=
      (hth2 xi).hasDerivAt.ofReal_comp
    exact h1.const_mul Complex.I
  refine (hth2c.mul (hd1 xi)).congr_deriv ?_
  calc
    Complex.I * ((deriv (deriv theta) xi : ℝ) : ℂ) * Complex.exp (Complex.I * (theta xi : ℂ)) +
        Complex.I * ((deriv theta xi : ℝ) : ℂ) *
          (Complex.I * ((deriv theta xi : ℝ) : ℂ) * Complex.exp (Complex.I * (theta xi : ℂ))) =
      ((Complex.I * Complex.I) * ((deriv theta xi : ℝ) : ℂ) ^ 2 +
          Complex.I * ((deriv (deriv theta) xi : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (theta xi : ℂ)) := by ring
    _ = (-((deriv theta xi : ℝ) : ℂ) ^ 2 + Complex.I * ((deriv (deriv theta) xi : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (theta xi : ℂ)) := by simp

private lemma polarAnsatz_derivs {q : ℝ} (hq : q ≠ 0) {rho theta : ℝ → ℝ} {xi : ℝ}
    (hrho_pos : 0 < rho xi) (hrho : ContDiff ℝ 2 rho) (htheta : ContDiff ℝ 2 theta) :
    deriv (polarAnsatz q rho theta) xi =
      ((((1 / (2 * q)) * rho xi ^ ((1 - 2 * q) / (2 * q)) * deriv rho xi : ℝ) : ℂ) +
        Complex.I * ((rho xi ^ (1 / (2 * q)) * deriv theta xi : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (theta xi : ℂ)) ∧
    deriv (deriv (polarAnsatz q rho theta)) xi =
      (((((1 - 2 * q) / (4 * q ^ 2)) * rho xi ^ ((1 - 4 * q) / (2 * q)) * (deriv rho xi) ^ 2 +
          (1 / (2 * q)) * rho xi ^ ((1 - 2 * q) / (2 * q)) * deriv (deriv rho) xi -
          rho xi ^ (1 / (2 * q)) * (deriv theta xi) ^ 2 : ℝ) : ℂ) +
        Complex.I * (((1 / q) * rho xi ^ ((1 - 2 * q) / (2 * q)) * deriv rho xi * deriv theta xi +
          rho xi ^ (1 / (2 * q)) * deriv (deriv theta) xi : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (theta xi : ℂ)) := by
  have hopen : IsOpen {s : ℝ | 0 < rho s} := isOpen_lt continuous_const (ContDiff.continuous hrho)
  obtain ⟨hR1, hR2⟩ := hasDerivAt_amp_and_second hq hrho_pos hrho
  obtain ⟨hE1, hE2⟩ := hasDerivAt_phase_and_second htheta
  have hfn : polarAnsatz q rho theta =
      fun s ↦ ((rho s ^ (1 / (2 * q)) : ℝ) : ℂ) * Complex.exp (Complex.I * (theta s : ℂ)) := by
    ext s
    exact polarAnsatz_def q rho theta s
  refine ⟨?_, ?_⟩
  · rw [hfn]
    change deriv ((fun y ↦ ((rho y ^ (1 / (2 * q)) : ℝ) : ℂ)) *
        fun s ↦ Complex.exp (Complex.I * (theta s : ℂ))) xi = _
    rw [(hR1.ofReal_comp.mul hE1).deriv]
    push_cast
    ring
  · have hev : deriv (polarAnsatz q rho theta) =ᶠ[𝓝 xi]
        fun s ↦ deriv (fun u ↦ ((rho u ^ (1 / (2 * q)) : ℝ) : ℂ)) s *
            Complex.exp (Complex.I * (theta s : ℂ)) +
          ((rho s ^ (1 / (2 * q)) : ℝ) : ℂ) *
            deriv (fun u ↦ Complex.exp (Complex.I * (theta u : ℂ))) s := by
      filter_upwards [hopen.mem_nhds hrho_pos] with s hs
      obtain ⟨hRs, _⟩ := hasDerivAt_amp_and_second hq hs hrho
      obtain ⟨hEs, _⟩ := hasDerivAt_phase_and_second htheta
      rw [hfn]
      change deriv ((fun y ↦ ((rho y ^ (1 / (2 * q)) : ℝ) : ℂ)) *
          fun u ↦ Complex.exp (Complex.I * (theta u : ℂ))) s = _
      rw [(hRs.ofReal_comp.mul hEs).deriv, hRs.ofReal_comp.deriv, hEs.deriv]
    have hR1c : HasDerivAt (fun s ↦ ((rho s ^ (1 / (2 * q)) : ℝ) : ℂ))
        (deriv (fun u ↦ ((rho u ^ (1 / (2 * q)) : ℝ) : ℂ)) xi) xi :=
      hR1.ofReal_comp.deriv ▸ hR1.ofReal_comp
    have hE1c : HasDerivAt (fun s ↦ Complex.exp (Complex.I * (theta s : ℂ)))
        (deriv (fun u ↦ Complex.exp (Complex.I * (theta u : ℂ))) xi) xi :=
      hE1.deriv ▸ hE1
    have hevR : (fun s ↦ deriv (fun u ↦ ((rho u ^ (1 / (2 * q)) : ℝ) : ℂ)) s) =ᶠ[𝓝 xi]
        fun s ↦ ((deriv (fun u ↦ rho u ^ (1 / (2 * q))) s : ℝ) : ℂ) := by
      filter_upwards [hopen.mem_nhds hrho_pos] with s hs
      have hamp := (hasDerivAt_amp_and_second hq hs hrho).1
      rw [hamp.ofReal_comp.deriv, hamp.deriv]
    have hR2c := hR2.ofReal_comp.congr_of_eventuallyEq hevR
    change deriv (deriv (polarAnsatz q rho theta)) xi = _
    rw [(((hR2c.mul hE1c).add (hR1c.mul hE2)).congr_of_eventuallyEq hev).deriv,
      hR1.ofReal_comp.deriv, hE1.deriv]
    push_cast
    ring_nf

/-- Polar normal-form decomposition (`\label{qthreeterms}`, eq. 50): substituting
$\Psi(\xi) = \rho(\xi)^{\frac{1}{2q}} e^{i\theta(\xi)}$ into the traveling-wave ODE
$-i q \Psi' + (|\Psi|^2)^{1-q} \Psi'' - \hat{V}(|\Psi|^2)^{1-q}\Psi$ factors out
$e^{i\theta(\xi)}$ times the explicit real and imaginary parts. -/
theorem polarAnsatz_complex_ode {q Vhat : ℝ} (hq : q ≠ 0) {rho theta : ℝ → ℝ} {xi : ℝ}
    (hrho_pos : 0 < rho xi) (hrho : ContDiff ℝ 2 rho) (htheta : ContDiff ℝ 2 theta) :
    -Complex.I * (q : ℂ) * deriv (polarAnsatz q rho theta) xi +
        (((‖polarAnsatz q rho theta xi‖ ^ 2) ^ (1 - q) : ℝ) : ℂ) *
          deriv (deriv (polarAnsatz q rho theta)) xi -
        (Vhat : ℂ) * (((‖polarAnsatz q rho theta xi‖ ^ 2) ^ (1 - q) : ℝ) : ℂ) *
          polarAnsatz q rho theta xi =
      Complex.exp (Complex.I * (theta xi : ℂ)) *
        (((q * rho xi ^ (1 / (2 * q)) * deriv theta xi +
            (1 - 2 * q) / (4 * q ^ 2) * rho xi ^ ((3 - 6 * q) / (2 * q)) * (deriv rho xi) ^ 2 -
            rho xi ^ ((3 - 2 * q) / (2 * q)) * (deriv theta xi) ^ 2 +
            (1 / (2 * q)) * rho xi ^ ((3 - 4 * q) / (2 * q)) * deriv (deriv rho) xi -
            Vhat * rho xi ^ ((3 - 2 * q) / (2 * q)) : ℝ) : ℂ) +
          Complex.I * ((-(1 / 2 : ℝ) * rho xi ^ ((1 - 2 * q) / (2 * q)) * deriv rho xi +
            (1 / q) * rho xi ^ ((3 - 4 * q) / (2 * q)) * deriv rho xi * deriv theta xi +
            rho xi ^ ((3 - 2 * q) / (2 * q)) * deriv (deriv theta) xi : ℝ) : ℂ)) := by
  obtain ⟨hd1, hd2⟩ := polarAnsatz_derivs hq hrho_pos hrho htheta
  rw [hd1, hd2, norm_sq_rpow_polarAnsatz hq hrho_pos, polarAnsatz_def]
  have hp1 : rho xi ^ ((2 - 2 * q) / (2 * q)) * rho xi ^ ((1 - 4 * q) / (2 * q)) =
      rho xi ^ ((3 - 6 * q) / (2 * q)) := by
    rw [← Real.rpow_add hrho_pos]; congr 1; ring
  have hp2 : rho xi ^ ((2 - 2 * q) / (2 * q)) * rho xi ^ ((1 - 2 * q) / (2 * q)) =
      rho xi ^ ((3 - 4 * q) / (2 * q)) := by
    rw [← Real.rpow_add hrho_pos]; congr 1; ring
  have hp3 : rho xi ^ ((2 - 2 * q) / (2 * q)) * rho xi ^ (1 / (2 * q)) =
      rho xi ^ ((3 - 2 * q) / (2 * q)) := by
    rw [← Real.rpow_add hrho_pos]; congr 1; ring
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  have hp1c : ((rho xi ^ ((2 - 2 * q) / (2 * q)) : ℝ) : ℂ) *
      ((rho xi ^ ((1 - 4 * q) / (2 * q)) : ℝ) : ℂ) =
      ((rho xi ^ ((3 - 6 * q) / (2 * q)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hp1]
  have hp2c : ((rho xi ^ ((2 - 2 * q) / (2 * q)) : ℝ) : ℂ) *
      ((rho xi ^ ((1 - 2 * q) / (2 * q)) : ℝ) : ℂ) =
      ((rho xi ^ ((3 - 4 * q) / (2 * q)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hp2]
  have hp3c : ((rho xi ^ ((2 - 2 * q) / (2 * q)) : ℝ) : ℂ) *
      ((rho xi ^ (1 / (2 * q)) : ℝ) : ℂ) =
      ((rho xi ^ ((3 - 2 * q) / (2 * q)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hp3]
  set E : ℂ := Complex.exp (Complex.I * (theta xi : ℂ))
  set a0 : ℂ := ((rho xi ^ (1 / (2 * q)) : ℝ) : ℂ)
  set a1 : ℂ := ((rho xi ^ ((1 - 2 * q) / (2 * q)) : ℝ) : ℂ)
  set a2 : ℂ := ((rho xi ^ ((1 - 4 * q) / (2 * q)) : ℝ) : ℂ)
  set f : ℂ := ((rho xi ^ ((2 - 2 * q) / (2 * q)) : ℝ) : ℂ)
  set dr : ℂ := ((deriv rho xi : ℝ) : ℂ)
  set d2r : ℂ := ((deriv (deriv rho) xi : ℝ) : ℂ)
  set dt : ℂ := ((deriv theta xi : ℝ) : ℂ)
  set d2t : ℂ := ((deriv (deriv theta) xi : ℝ) : ℂ)
  push_cast
  have halg : -Complex.I * (q : ℂ) *
        (((1 / (2 * (q : ℂ))) * a1 * dr + Complex.I * (a0 * dt)) * E) +
      f * (((((1 - 2 * (q : ℂ)) / (4 * (q : ℂ) ^ 2)) * a2 * dr ^ 2 +
            (1 / (2 * (q : ℂ))) * a1 * d2r - a0 * dt ^ 2) +
          Complex.I * ((1 / (q : ℂ)) * a1 * dr * dt + a0 * d2t)) * E) -
      (Vhat : ℂ) * f * (a0 * E) =
    E * (((q : ℂ) * a0 * dt + (1 - 2 * (q : ℂ)) / (4 * (q : ℂ) ^ 2) * (f * a2) * dr ^ 2 -
          (f * a0) * dt ^ 2 + (1 / (2 * (q : ℂ))) * (f * a1) * d2r - (Vhat : ℂ) * (f * a0)) +
        Complex.I * (-((q : ℂ) * (1 / (2 * (q : ℂ)))) * a1 * dr +
          (1 / (q : ℂ)) * (f * a1) * dr * dt + (f * a0) * d2t)) := by
    have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
    field_simp [hqC]
    linear_combination -8 * (q : ℂ) ^ 3 * E * a0 * dt * hi
  rw [halg]
  dsimp only [f, a0, a1, a2]
  rw [hp1c, hp2c, hp3c, show (q : ℂ) * (1 / (2 * (q : ℂ))) = 1 / 2 by field_simp [hqC]]

/-- Coupled real ODE system (`\label{imaginary}` and `\label{real}`, eqs. 51–52): for $q \ne 0$,
$\rho(\xi) > 0$, and $C^2$ real profiles $\rho, \theta$, the polar ansatz solves the traveling-wave
ODE at $\xi$ if and only if both the imaginary equation (51) and the real equation (52) vanish at
$\xi$. -/
theorem polarAnsatz_coupled_system_iff {q Vhat : ℝ} (hq : q ≠ 0) {rho theta : ℝ → ℝ} {xi : ℝ}
    (hrho_pos : 0 < rho xi) (hrho : ContDiff ℝ 2 rho) (htheta : ContDiff ℝ 2 theta) :
    (-Complex.I * (q : ℂ) * deriv (polarAnsatz q rho theta) xi +
        (((‖polarAnsatz q rho theta xi‖ ^ 2) ^ (1 - q) : ℝ) : ℂ) *
          deriv (deriv (polarAnsatz q rho theta)) xi -
        (Vhat : ℂ) * (((‖polarAnsatz q rho theta xi‖ ^ 2) ^ (1 - q) : ℝ) : ℂ) *
          polarAnsatz q rho theta xi = 0) ↔
      (-(1 / 2 : ℝ) * rho xi ^ ((1 - 2 * q) / (2 * q)) * deriv rho xi +
          (1 / q) * rho xi ^ ((3 - 4 * q) / (2 * q)) * deriv rho xi * deriv theta xi +
          rho xi ^ ((3 - 2 * q) / (2 * q)) * deriv (deriv theta) xi = 0) ∧
        (q * rho xi ^ (1 / (2 * q)) * deriv theta xi +
          (1 - 2 * q) / (4 * q ^ 2) * rho xi ^ ((3 - 6 * q) / (2 * q)) * (deriv rho xi) ^ 2 -
          rho xi ^ ((3 - 2 * q) / (2 * q)) * (deriv theta xi) ^ 2 +
          (1 / (2 * q)) * rho xi ^ ((3 - 4 * q) / (2 * q)) * deriv (deriv rho) xi -
          Vhat * rho xi ^ ((3 - 2 * q) / (2 * q)) = 0) := by
  rw [polarAnsatz_complex_ode hq hrho_pos hrho htheta, mul_eq_zero,
    or_iff_right (Complex.exp_ne_zero _), Complex.ext_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, Complex.ofReal_im, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add, Complex.zero_re, Complex.zero_im, and_comm]

/-- First integral of the imaginary polar equation (`\label{imaginary}`, eq. 51): whenever
$\rho > 0$ satisfies eq. (51) on $\mathbb{R}$, the generalized probability flux invariant
$\rho(\xi)^{1/q}\theta'(\xi) - \frac{1}{2}\rho(\xi)$ has zero derivative. -/
theorem polarAnsatz_first_integral {q : ℝ} (hq : q ≠ 0) {rho theta : ℝ → ℝ}
    (hrho_pos : ∀ s : ℝ, 0 < rho s) (hrho : ContDiff ℝ 1 rho) (htheta : ContDiff ℝ 2 theta)
    (himag : ∀ xi : ℝ,
      -(1 / 2 : ℝ) * rho xi ^ ((1 - 2 * q) / (2 * q)) * deriv rho xi +
        (1 / q) * rho xi ^ ((3 - 4 * q) / (2 * q)) * deriv rho xi * deriv theta xi +
        rho xi ^ ((3 - 2 * q) / (2 * q)) * deriv (deriv theta) xi = 0)
    (xi : ℝ) :
    deriv (fun s ↦ rho s ^ (1 / q) * deriv theta s - (1 / 2 : ℝ) * rho s) xi = 0 := by
  have hrho1 : Differentiable ℝ rho := ContDiff.differentiable hrho (by decide)
  have hth2 : Differentiable ℝ (deriv theta) :=
    ContDiff.differentiable (ContDiff.deriv' (n := 1) htheta) (by decide)
  have hpow : HasDerivAt (fun s ↦ rho s ^ (1 / q))
      ((1 / q) * rho xi ^ (1 / q - 1) * deriv rho xi) xi :=
    hasDerivAt_rpow_of_pos (a := 1 / q) (hrho1 xi) (hrho_pos xi)
  have hd_sub := (hpow.fun_mul (hth2 xi).hasDerivAt).fun_sub
    ((hrho1 xi).hasDerivAt.const_mul (1 / 2 : ℝ))
  rw [hd_sub.deriv]
  have hmult := congrArg (fun z : ℝ ↦ rho xi ^ ((2 * q - 1) / (2 * q)) * z) (himag xi)
  simp only [mul_zero] at hmult
  have he1 : rho xi ^ ((2 * q - 1) / (2 * q)) * rho xi ^ ((1 - 2 * q) / (2 * q)) = 1 := by
    rw [← Real.rpow_add (hrho_pos xi),
      show (2 * q - 1) / (2 * q) + (1 - 2 * q) / (2 * q) = 0 by ring, Real.rpow_zero]
  have he2 : rho xi ^ ((2 * q - 1) / (2 * q)) * rho xi ^ ((3 - 4 * q) / (2 * q)) =
      rho xi ^ (1 / q - 1) := by
    rw [← Real.rpow_add (hrho_pos xi)]; congr 1; field_simp [hq]; ring
  have he3 : rho xi ^ ((2 * q - 1) / (2 * q)) * rho xi ^ ((3 - 2 * q) / (2 * q)) =
      rho xi ^ (1 / q) := by
    rw [← Real.rpow_add (hrho_pos xi)]; congr 1; field_simp [hq]; ring
  linear_combination hmult + (1 / 2 : ℝ) * deriv rho xi * he1 -
    (1 / q) * deriv rho xi * deriv theta xi * he2 - deriv (deriv theta) xi * he3

/-- Exact free plane-wave solution at $q = 1$: $\rho(\xi) = 1$, $\theta(\xi) = \xi$ satisfies
both coupled polar equations (51)–(52) with $\hat{V} = 0$, and the corresponding traveling wave
$\Psi(\vec{x}, t) = e^{i(\vec{k}\cdot\vec{x} - \omega t)}$ solves the free $q = 1$ Schrödinger
equation. -/
theorem planeWave_exact_q_one {d : ℕ} (hbar m : ℝ) (k : EuclideanSpace ℝ (Fin d))
    (homega : hbar * (hbar * ‖k‖ ^ 2 / (2 * m)) ≠ 0) :
    (∀ xi : ℝ,
      (-(1 / 2 : ℝ) * ((1 : ℝ) ^ (((1 : ℝ) - 2 * 1) / (2 * 1))) *
          deriv (fun _ : ℝ ↦ (1 : ℝ)) xi +
        ((1 : ℝ) / 1) * ((1 : ℝ) ^ (((3 : ℝ) - 4 * 1) / (2 * 1))) *
          deriv (fun _ : ℝ ↦ (1 : ℝ)) xi * deriv (fun s : ℝ ↦ s) xi +
        ((1 : ℝ) ^ (((3 : ℝ) - 2 * 1) / (2 * 1))) * deriv (deriv (fun s : ℝ ↦ s)) xi = 0) ∧
      ((1 : ℝ) * ((1 : ℝ) ^ ((1 : ℝ) / (2 * 1))) * deriv (fun s : ℝ ↦ s) xi +
        ((1 : ℝ) - 2 * 1) / (4 * (1 : ℝ) ^ 2) * ((1 : ℝ) ^ (((3 : ℝ) - 6 * 1) / (2 * 1))) *
          (deriv (fun _ : ℝ ↦ (1 : ℝ)) xi) ^ 2 -
        ((1 : ℝ) ^ (((3 : ℝ) - 2 * 1) / (2 * 1))) * (deriv (fun s : ℝ ↦ s) xi) ^ 2 +
        ((1 : ℝ) / (2 * 1)) * ((1 : ℝ) ^ (((3 : ℝ) - 4 * 1) / (2 * 1))) *
          deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) xi -
        (0 : ℝ) * ((1 : ℝ) ^ (((3 : ℝ) - 2 * 1) / (2 * 1))) = 0)) ∧
    IsQSchrodingerProperSolution hbar m 1 (fun _ ↦ 0)
      (fun x t ↦ polarAnsatz 1 (fun _ ↦ 1) (fun s ↦ s)
        (⟪k, x⟫_ℝ - (hbar * ‖k‖ ^ 2 / (2 * m)) * t)) := by
  have hsys : ∀ xi : ℝ,
      (-(1 / 2 : ℝ) * ((1 : ℝ) ^ (((1 : ℝ) - 2 * 1) / (2 * 1))) *
          deriv (fun _ : ℝ ↦ (1 : ℝ)) xi +
        ((1 : ℝ) / 1) * ((1 : ℝ) ^ (((3 : ℝ) - 4 * 1) / (2 * 1))) *
          deriv (fun _ : ℝ ↦ (1 : ℝ)) xi * deriv (fun s : ℝ ↦ s) xi +
        ((1 : ℝ) ^ (((3 : ℝ) - 2 * 1) / (2 * 1))) * deriv (deriv (fun s : ℝ ↦ s)) xi = 0) ∧
      ((1 : ℝ) * ((1 : ℝ) ^ ((1 : ℝ) / (2 * 1))) * deriv (fun s : ℝ ↦ s) xi +
        ((1 : ℝ) - 2 * 1) / (4 * (1 : ℝ) ^ 2) * ((1 : ℝ) ^ (((3 : ℝ) - 6 * 1) / (2 * 1))) *
          (deriv (fun _ : ℝ ↦ (1 : ℝ)) xi) ^ 2 -
        ((1 : ℝ) ^ (((3 : ℝ) - 2 * 1) / (2 * 1))) * (deriv (fun s : ℝ ↦ s) xi) ^ 2 +
        ((1 : ℝ) / (2 * 1)) * ((1 : ℝ) ^ (((3 : ℝ) - 4 * 1) / (2 * 1))) *
          deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) xi -
        (0 : ℝ) * ((1 : ℝ) ^ (((3 : ℝ) - 2 * 1) / (2 * 1))) = 0) := by
    intro xi; rw [show deriv (fun s : ℝ ↦ s) = fun _ ↦ (1 : ℝ) from funext deriv_id]; simp
  refine ⟨hsys, ?_⟩
  have hΦ : ContDiff ℝ 2 (polarAnsatz 1 (fun _ ↦ 1) (fun s ↦ s)) := by
    rw [show polarAnsatz 1 (fun _ ↦ 1) (fun s ↦ s) =
        fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)) from funext fun s ↦ by
      rw [polarAnsatz_def]; simp]
    exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  rw [travelingWave_real_ode hbar m 1 0 k hΦ homega]; intro xi
  rw [zero_div, show (fun s : ℝ ↦ s) = id from rfl,
    polarAnsatz_coupled_system_iff one_ne_zero zero_lt_one contDiff_const contDiff_id]
  exact hsys xi

/-- Exact constant-modulus solution at $q = 0$: $\Phi(\xi) = e^{i\theta_0}$ has unit modulus
squared $\|\Phi(\xi)\|^2 = 1$ and solves the free traveling-wave ODE (48) at $q = 0,
\hat{V} = 0$. -/
theorem constantModulus_exact_q_zero (theta₀ : ℝ) (xi : ℝ) :
    ‖(fun _ : ℝ ↦ Complex.exp (Complex.I * (theta₀ : ℂ))) xi‖ ^ 2 = 1 ∧
      -Complex.I * ((0 : ℝ) : ℂ) *
          deriv (fun _ : ℝ ↦ Complex.exp (Complex.I * (theta₀ : ℂ))) xi +
        (((‖(fun _ : ℝ ↦ Complex.exp (Complex.I * (theta₀ : ℂ))) xi‖ ^ 2) ^ (1 - (0 : ℝ)) : ℝ) :
            ℂ) *
          deriv (deriv (fun _ : ℝ ↦ Complex.exp (Complex.I * (theta₀ : ℂ)))) xi -
        ((0 : ℝ) : ℂ) *
          (((‖(fun _ : ℝ ↦ Complex.exp (Complex.I * (theta₀ : ℂ))) xi‖ ^ 2) ^ (1 - (0 : ℝ)) : ℝ) :
            ℂ) *
          (fun _ : ℝ ↦ Complex.exp (Complex.I * (theta₀ : ℂ))) xi = 0 :=
  ⟨by simp [Complex.norm_exp], by simp⟩

end Papers.arxiv_2602_11312
