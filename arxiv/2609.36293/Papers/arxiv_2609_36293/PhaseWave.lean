module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rommel Tchinda Djeudjo, Timoteo Carletti,
   Kevin P. O'Keeffe, "Delay-induced multistability in one-dimensional swarmalators with common
   intrinsic frequency", arXiv:2609.36293 (v1), https://arxiv.org/abs/2609.36293. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2609_36293.Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Phase-Wave Branch Equations, Resonant Sector, and Linear Stability

This module formalizes Section IV.C (`Phase wave`, Eqs. (18)–(28)), Appendix A (`Phase-wave
resonant sector`, Eqs. (A1)–(A7)), and Appendix C (`Validation of the phase-wave region`) of
Rommel Tchinda Djeudjo, Timoteo Carletti, and K. P. O'Keeffe, *Delay-induced multistability in
one-dimensional swarmalators with common intrinsic frequency* (`arXiv:2609.36293v1`).

## Main declarations

* `pwBranchEq1`, `pwUniformFreq1`, `pwBranchEq2`, `pwUniformFreq2`: locked-coordinate phase
  equations and uniform-coordinate rotation frequencies for both phase-wave orientations,
  with symmetry `pwBranchEq2_iff_pwBranchEq1_neg`, existence/bounds `exists_pwBranchEq1` and
  `pwBranchEq1_mem_Icc`, and exact trajectory verification `hasDerivAt_pw1`.
* `sum_exp_two_mul_uniformLattice`, `resonantAmp`, `resonantAmp_cos_coupling`: discrete Fourier
  orthogonality of the second harmonic on the uniform $N$-point lattice ($N \ge 3$) and exact
  first-Fourier resonant projection of the linearized cosine coupling.
* `pwResonantURHS`, `pwResonantVRHS`, `pwResonantMode_iff_pwCharPoly_eq_zero`: resonant-sector
  linear delay-differential system and equivalence between nontrivial exponential modes and roots
  of the characteristic function `pwCharPoly`.
* `pwZerothStable`, `pwCharPoly`, `IsPwBranchStable`, `pwCharPoly_zero_delay`,
  `isPwBranchStable_zero_delay_iff`: zeroth-mode and resonant-mode linear stability conditions
  and the zero-delay stability window $0 < K < J$ for $J > 0$.
* `pwHopfReal`, `pwHopfImag`, `pwCharPoly_pure_imag_iff`, `pwHopf_quartic_of_eq_zero`: Hopf
  bifurcation system at $\lambda = i\nu$ and biquadratic frequency equation.
* `pwCharPoly_norm_lower_bound`, `pwCharPoly_rhp_root_norm_le`: right-half-plane root norm
  bound $\lvert\lambda\rvert \le (3 + \sqrt{15}) / 2$ for $J = 1$ and $\lvert K\rvert \le 2$.

## Source correspondence

* Section IV.C (`Phase wave`, Eqs. (18)–(28)), Appendix A (Eqs. (A1)–(A7)), and Appendix C,
  `OKeeffeEtAl.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_36293

open Complex Real

/-! ### Phase-Wave Branch Equations for Both Orientations (Eqs. (18)–(21)) -/

/-- Locked-coordinate branch equation $q + \omega \tau + K \tau \sin q = 0$ (Eq. (18)) for the
first phase-wave orientation ($\xi$ uniform, $\eta$ locked, $q = \Omega_\eta \tau$). -/
@[expose] noncomputable def pwBranchEq1 (K ω τ q : ℝ) : Prop :=
  q + ω * τ + K * τ * Real.sin q = 0

/-- Uniform-coordinate rotation frequency $\Omega_\xi = \omega - J \sin q$ (Eq. (19)) for the
first phase-wave orientation. -/
@[expose] noncomputable def pwUniformFreq1 (J ω q : ℝ) : ℝ :=
  ω - J * Real.sin q

/-- Locked-coordinate branch equation $q - \omega \tau + K \tau \sin q = 0$ (Eq. (20)) for the
opposite phase-wave orientation ($\xi$ locked, $\eta$ uniform, $q = \Omega_\xi \tau$). -/
@[expose] noncomputable def pwBranchEq2 (K ω τ q : ℝ) : Prop :=
  q - ω * τ + K * τ * Real.sin q = 0

/-- Uniform-coordinate rotation frequency $\Omega_\eta = -\omega - J \sin q$ (Eq. (21)) for the
opposite phase-wave orientation. -/
@[expose] noncomputable def pwUniformFreq2 (J ω q : ℝ) : ℝ :=
  -ω - J * Real.sin q

@[simp]
theorem pwBranchEq1_iff (K ω τ q : ℝ) :
    pwBranchEq1 K ω τ q ↔ q + ω * τ + K * τ * Real.sin q = 0 := Iff.rfl

theorem pwUniformFreq1_def (J ω q : ℝ) :
    pwUniformFreq1 J ω q = ω - J * Real.sin q := rfl

@[simp]
theorem pwBranchEq2_iff (K ω τ q : ℝ) :
    pwBranchEq2 K ω τ q ↔ q - ω * τ + K * τ * Real.sin q = 0 := Iff.rfl

theorem pwUniformFreq2_def (J ω q : ℝ) :
    pwUniformFreq2 J ω q = -ω - J * Real.sin q := rfl

/-- Exchange symmetry $\xi \leftrightarrow \eta$, $\omega \mapsto -\omega$ relating the two
phase-wave orientations (Eqs. (18) and (20)). -/
theorem pwBranchEq2_iff_pwBranchEq1_neg (K ω τ q : ℝ) :
    pwBranchEq2 K ω τ q ↔ pwBranchEq1 K (-ω) τ q := by
  simp only [pwBranchEq2, pwBranchEq1]
  ring_nf

/-- Exchange symmetry $\omega \mapsto -\omega$ relating the uniform-coordinate rotation
frequencies of the two phase-wave orientations (Eqs. (19) and (21)). -/
theorem pwUniformFreq2_eq_pwUniformFreq1_neg (J ω q : ℝ) :
    pwUniformFreq2 J ω q = pwUniformFreq1 J (-ω) q := rfl

/-- The sum-coordinate scalar order parameter of the phase-wave trajectory
$\xi_i(t) = \Omega_\xi t + 2\pi i / N$ vanishes for $N \ge 2$. -/
@[simp]
theorem sumOrderParam_pwSumTraj {N : ℕ} (hN : 2 ≤ N) (Ω_ξ t : ℝ) :
    sumOrderParam N (fun i ↦ Ω_ξ * t + uniformLattice N i) = 0 := by
  rw [sumOrderParam_def]
  have heq : (fun i : Fin N ↦ Ω_ξ * t + uniformLattice N i) =
      fun i ↦ uniformLattice N i + Ω_ξ * t := by
    ext i
    ring
  rw [heq, Dynamics.kuramotoOrderParam_add_const, kuramotoOrderParam_uniformLattice hN]

/-- The difference-coordinate scalar order parameter of the phase-wave trajectory
$\eta_i(t) = \Omega_\eta t + \eta_0$ equals $1$ for $N \ge 2$. -/
@[simp]
theorem diffOrderParam_pwDiffTraj {N : ℕ} (hN : 2 ≤ N) (Ω_η η₀ t : ℝ) :
    diffOrderParam N (fun _ : Fin N ↦ Ω_η * t + η₀) = 1 := by
  rw [diffOrderParam_def]
  exact Dynamics.kuramotoOrderParam_const (by omega) _

/-- Exact solution verification for the first phase-wave orientation (Eqs. (17)–(19)): when
$N \ge 2$, $\tau > 0$, $q = \Omega_\eta \tau$ solves `pwBranchEq1 K ω τ q`, and
$\Omega_\xi = \omega - J \sin q$, the trajectory $(\xi_i(t), \eta_i(t)) =
(\Omega_\xi t + 2\pi i / N, \Omega_\eta t + \eta_0)$ satisfies the transformed delayed
swarmalator differential equations (Eqs. (5)–(6)) at every $(t, i)$ with $(r, s) = (0, 1)$. -/
theorem hasDerivAt_pw1 {N : ℕ} (hN : 2 ≤ N)
    {J K ω τ Ω_ξ Ω_η : ℝ} (hτ : 0 < τ) (η₀ : ℝ)
    (hq : pwBranchEq1 K ω τ (Ω_η * τ))
    (hΩ_ξ : Ω_ξ = pwUniformFreq1 J ω (Ω_η * τ)) :
    (∀ (t : ℝ) (i : Fin N),
      HasDerivAt (fun s ↦ Ω_ξ * s + uniformLattice N i)
        (sumCoordRHS N J K ω τ
          (fun s j ↦ Ω_ξ * s + uniformLattice N j) (fun s _ ↦ Ω_η * s + η₀) t i) t ∧
      HasDerivAt (fun s ↦ Ω_η * s + η₀)
        (diffCoordRHS N J K ω τ
          (fun s j ↦ Ω_ξ * s + uniformLattice N j) (fun s _ ↦ Ω_η * s + η₀) t i) t) ∧
      (∀ t : ℝ, sumOrderParam N (fun i ↦ Ω_ξ * t + uniformLattice N i) = 0 ∧
        diffOrderParam N (fun _ : Fin N ↦ Ω_η * t + η₀) = 1) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hτne : τ ≠ 0 := hτ.ne'
  have hΩ_η : Ω_η = -ω - K * Real.sin (Ω_η * τ) := by
    rw [pwBranchEq1_iff] at hq
    have hmul : (Ω_η + ω + K * Real.sin (Ω_η * τ)) * τ = 0 := by linarith
    have hzero : Ω_η + ω + K * Real.sin (Ω_η * τ) = 0 :=
      (mul_eq_zero.mp hmul).resolve_right hτne
    linarith
  have hsin_ξ : ∀ (t : ℝ) (i : Fin N),
      (∑ j : Fin N,
        Real.sin ((Ω_ξ * (t - τ) + uniformLattice N j) - (Ω_ξ * t + uniformLattice N i))) = 0 := by
    intro t i
    have harg : ∀ j : Fin N,
        (Ω_ξ * (t - τ) + uniformLattice N j) - (Ω_ξ * t + uniformLattice N i) =
          uniformLattice N j - (uniformLattice N i + Ω_ξ * τ) := by
      intro j
      ring
    simp_rw [harg]
    have him := im_exp_neg_mul_kuramotoMeanField N (uniformLattice N)
      (uniformLattice N i + Ω_ξ * τ)
    rw [kuramotoMeanField_uniformLattice hN, mul_zero, Complex.zero_im] at him
    exact (mul_eq_zero.mp him.symm).resolve_left (inv_ne_zero hNne)
  have hsin_η : ∀ (t : ℝ) (i : Fin N),
      (∑ _ : Fin N, Real.sin ((Ω_η * (t - τ) + η₀) - (Ω_η * t + η₀))) =
        -(N : ℝ) * Real.sin (Ω_η * τ) := by
    intro t _
    have harg : (Ω_η * (t - τ) + η₀) - (Ω_η * t + η₀) = -(Ω_η * τ) := by ring
    rw [harg, Real.sin_neg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  refine ⟨fun t i ↦ ?_, fun t ↦ ⟨sumOrderParam_pwSumTraj hN Ω_ξ t,
    diffOrderParam_pwDiffTraj hN Ω_η η₀ t⟩⟩
  refine ⟨?_, ?_⟩
  · have hderiv : HasDerivAt (fun s : ℝ ↦ Ω_ξ * s + uniformLattice N i) Ω_ξ t := by
      simpa using ((hasDerivAt_id t).const_mul Ω_ξ).add_const (uniformLattice N i)
    convert hderiv using 1
    rw [sumCoordRHS_eq_sum, hsin_ξ t i, hsin_η t i, hΩ_ξ, pwUniformFreq1_def]
    field_simp
    ring
  · have hderiv : HasDerivAt (fun s : ℝ ↦ Ω_η * s + η₀) Ω_η t := by
      simpa using ((hasDerivAt_id t).const_mul Ω_η).add_const η₀
    convert hderiv using 1
    rw [diffCoordRHS_eq_sum, hsin_ξ t i, hsin_η t i]
    conv_rhs => rw [hΩ_η]
    field_simp
    ring

/-- Exact global solution verification in terms of `IsTransformedDelayedSwarmalatorSol`,
`phaseWaveTrajSum`, and `phaseWaveTrajDiff` for the first phase-wave orientation
(Eqs. (18)–(19)). -/
theorem isTransformedDelayedSwarmalatorSol_pw1 {N : ℕ} (hN : 2 ≤ N)
    {J K ω τ Ω_ξ Ω_η : ℝ} (hτ : 0 < τ) (η₀ : ℝ)
    (hq : pwBranchEq1 K ω τ (Ω_η * τ))
    (hΩ_ξ : Ω_ξ = pwUniformFreq1 J ω (Ω_η * τ)) :
    IsTransformedDelayedSwarmalatorSol N J K ω τ
      (phaseWaveTrajSum N Ω_ξ) (fun t _ ↦ phaseWaveTrajDiff Ω_η η₀ t) ∧
      (∀ t : ℝ, sumOrderParam N (phaseWaveTrajSum N Ω_ξ t) = 0 ∧
        diffOrderParam N (fun _ : Fin N ↦ phaseWaveTrajDiff Ω_η η₀ t) = 1) := by
  have h := hasDerivAt_pw1 hN hτ η₀ hq hΩ_ξ
  have hsum_eq : phaseWaveTrajSum N Ω_ξ = fun s j ↦ Ω_ξ * s + uniformLattice N j := by
    ext s j
    simp [phaseWaveTrajSum_apply]
  have hdiff_eq : (fun s (_ : Fin N) ↦ phaseWaveTrajDiff Ω_η η₀ s) =
      fun s _ ↦ Ω_η * s + η₀ := by
    ext s _
    simp [phaseWaveTrajDiff_apply]
  rw [isTransformedDelayedSwarmalatorSol_iff, hsum_eq, hdiff_eq]
  exact h

/-- Every real solution $q$ of the locked-coordinate branch equation
$q + \omega\tau + K\tau\sin q = 0$ lies in the closed interval
$[-\omega\tau - \lvert K\tau\rvert, -\omega\tau + \lvert K\tau\rvert]$. -/
theorem pwBranchEq1_mem_Icc {K ω τ q : ℝ} (hq : pwBranchEq1 K ω τ q) :
    q ∈ Set.Icc (-ω * τ - |K * τ|) (-ω * τ + |K * τ|) := by
  rw [pwBranchEq1_iff] at hq
  have habs : |q + ω * τ| ≤ |K * τ| := by
    have heq : q + ω * τ = -(K * τ * Real.sin q) := by linarith
    rw [heq, abs_neg, abs_mul]
    calc
      |K * τ| * |Real.sin q| ≤ |K * τ| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one q) (abs_nonneg _)
      _ = |K * τ| := mul_one _
  rw [abs_le] at habs
  exact ⟨by linarith, by linarith⟩

/-- Existence of a real locked-coordinate branch root $q$ for every parameter triple
$(K, \omega, \tau)$ via the intermediate value theorem on
$[-\omega\tau - \lvert K\tau\rvert, -\omega\tau + \lvert K\tau\rvert]$. -/
theorem exists_pwBranchEq1 (K ω τ : ℝ) :
    ∃ q : ℝ, pwBranchEq1 K ω τ q := by
  let f : ℝ → ℝ := fun q ↦ q + ω * τ + K * τ * Real.sin q
  let a : ℝ := -ω * τ - |K * τ|
  let b : ℝ := -ω * τ + |K * τ|
  have hab : a ≤ b := by
    dsimp [a, b]
    linarith [abs_nonneg (K * τ)]
  have hcont : Continuous f := by
    dsimp [f]
    fun_prop
  have hfa : f a ≤ 0 := by
    have hmul : K * τ * Real.sin a ≤ |K * τ| := by
      calc
        K * τ * Real.sin a ≤ |K * τ * Real.sin a| := le_abs_self _
        _ = |K * τ| * |Real.sin a| := abs_mul _ _
        _ ≤ |K * τ| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one a) (abs_nonneg _)
        _ = |K * τ| := mul_one _
    dsimp [f, a]
    linarith
  have hfb : 0 ≤ f b := by
    have hmul : -|K * τ| ≤ K * τ * Real.sin b := by
      have habs : |K * τ * Real.sin b| ≤ |K * τ| := by
        rw [abs_mul]
        calc
          |K * τ| * |Real.sin b| ≤ |K * τ| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one b) (abs_nonneg _)
          _ = |K * τ| := mul_one _
      linarith [(abs_le.mp habs).1]
    dsimp [f, b]
    linarith
  obtain ⟨q, _, hq⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨hfa, hfb⟩
  exact ⟨q, hq⟩

/-! ### Appendix A Discrete Fourier Resonant Projection and $2\times 2$ Delay System -/

/-- Orthogonality of the second discrete Fourier mode on the uniform $N$-point lattice for
$N \ge 3$: $\sum_{j=0}^{N-1} e^{2 i a_j} = 0$ where $a_j = 2\pi j / N$. -/
theorem sum_exp_two_mul_uniformLattice {N : ℕ} (hN : 3 ≤ N) :
    ∑ j : Fin N, Complex.exp (2 * Complex.I * (uniformLattice N j : ℂ)) = 0 := by
  have hNpos : 0 < N := by omega
  let ζ : ℂ := Complex.exp (Complex.I * (4 * Real.pi / (N : ℝ) : ℝ))
  have hterm : ∀ j : Fin N,
      Complex.exp (2 * Complex.I * (uniformLattice N j : ℂ)) = ζ ^ (j : ℕ) := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [uniformLattice, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast]
    ring
  have hζ_pow : ζ ^ N = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (N : ℂ) * (Complex.I * (4 * Real.pi / (N : ℝ) : ℝ)) =
        ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
      push_cast
      field_simp
      ring
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have him : 4 * Real.pi / (N : ℝ) = (m : ℝ) * (2 * Real.pi) := by
      have h := congr_arg Complex.im hm
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add,
        Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at h
      linarith
    have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    have hm_eq : (m : ℝ) = 2 / (N : ℝ) := by
      field_simp at him ⊢
      linarith [Real.pi_pos]
    have hgt : (0 : ℝ) < (m : ℝ) := by rw [hm_eq]; positivity
    have hlt : (m : ℝ) < 1 := by
      rw [hm_eq, div_lt_one hNreal]
      exact_mod_cast (show 2 < N by omega)
    have hm_pos : (0 : ℤ) < m := by exact_mod_cast hgt
    have hm_lt : m < 1 := by exact_mod_cast hlt
    omega
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k), geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]

/-- Resonant first-Fourier amplitude $U = N^{-1} \sum_{j=0}^{N-1} u_j e^{i a_j}$ (Eqs. (A3)–(A4)).
-/
@[expose] noncomputable def resonantAmp (N : ℕ) (u : Fin N → ℝ) : ℂ :=
  ((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N, (u j : ℂ) * Complex.exp (Complex.I * (uniformLattice N j : ℂ))

theorem resonantAmp_def (N : ℕ) (u : Fin N → ℝ) :
    resonantAmp N u =
      ((N : ℝ)⁻¹ : ℂ) *
        ∑ j : Fin N, (u j : ℂ) * Complex.exp (Complex.I * (uniformLattice N j : ℂ)) :=
  rfl

/-- Exact discrete Fourier projection of the linearized cosine coupling on the uniform $N$-point
lattice for $N \ge 3$ (Appendix A): the nonresonant $e^{-2 i a_i}$ harmonic cancels by
`sum_exp_two_mul_uniformLattice`, leaving $\frac{1}{2} e^{-i \Omega_\xi \tau} U$. -/
theorem resonantAmp_cos_coupling {N : ℕ} (hN : 3 ≤ N) (Ω_ξ τ : ℝ) (u : Fin N → ℝ) :
    resonantAmp N (fun i ↦
      ((N : ℝ)⁻¹) *
        ∑ j : Fin N, Real.cos (uniformLattice N j - uniformLattice N i - Ω_ξ * τ) * u j) =
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * ((Ω_ξ * τ : ℝ) : ℂ)) * resonantAmp N u := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcos_id : ∀ (i j : Fin N),
      ((Real.cos (uniformLattice N j - uniformLattice N i - Ω_ξ * τ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (uniformLattice N i : ℂ)) =
        (1 / 2 : ℂ) *
          (Complex.exp (-Complex.I * ((Ω_ξ * τ : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (uniformLattice N j : ℂ)) +
            Complex.exp (-Complex.I * (uniformLattice N j : ℂ) +
                Complex.I * ((Ω_ξ * τ : ℝ) : ℂ)) *
              Complex.exp (2 * Complex.I * (uniformLattice N i : ℂ))) := by
    intro i j
    set θ : ℝ := uniformLattice N j - uniformLattice N i - Ω_ξ * τ
    have hcos : ((Real.cos θ : ℝ) : ℂ) =
        (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))) / 2 := by
      have h1 : Complex.exp (Complex.I * (θ : ℂ)) =
          (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
        rw [mul_comm, Complex.exp_ofReal_mul_I]
      have h2 : Complex.exp (-Complex.I * (θ : ℂ)) =
          (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
        have heq : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
          simp only [Complex.ofReal_neg]
          ring
        rw [heq, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
        ring
      rw [h1, h2]
      ring
    rw [hcos, div_eq_mul_inv, mul_comm _ (2⁻¹ : ℂ), mul_assoc, one_div]
    congr 1
    rw [add_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1
      simp only [θ, Complex.ofReal_sub]
      ring
    · congr 1
      simp only [θ, Complex.ofReal_sub]
      ring
  rw [resonantAmp_def, resonantAmp_def]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
  have hinner :
      (∑ i : Fin N,
        (((N : ℂ)⁻¹ *
            ∑ j : Fin N,
              ((Real.cos (uniformLattice N j - uniformLattice N i - Ω_ξ * τ) : ℝ) : ℂ) *
                (u j : ℂ)) *
          Complex.exp (Complex.I * (uniformLattice N i : ℂ)))) =
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * ((Ω_ξ * τ : ℝ) : ℂ)) *
        ∑ j : Fin N, (u j : ℂ) * Complex.exp (Complex.I * (uniformLattice N j : ℂ)) := by
    have hrearr :
        (∑ i : Fin N,
          (((N : ℂ)⁻¹ *
              ∑ j : Fin N,
                ((Real.cos (uniformLattice N j - uniformLattice N i - Ω_ξ * τ) : ℝ) : ℂ) *
                  (u j : ℂ)) *
            Complex.exp (Complex.I * (uniformLattice N i : ℂ)))) =
        (N : ℂ)⁻¹ * ∑ j : Fin N, (u j : ℂ) *
          ∑ i : Fin N,
            ((Real.cos (uniformLattice N j - uniformLattice N i - Ω_ξ * τ) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (uniformLattice N i : ℂ)) := by
      simp_rw [mul_assoc (N : ℂ)⁻¹, ← Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hrearr]
    have hsum_j :
        (∑ j : Fin N, (u j : ℂ) *
          ∑ i : Fin N,
            ((Real.cos (uniformLattice N j - uniformLattice N i - Ω_ξ * τ) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (uniformLattice N i : ℂ))) =
        (N : ℂ) * ((1 / 2 : ℂ) * Complex.exp (-Complex.I * ((Ω_ξ * τ : ℝ) : ℂ)) *
          ∑ j : Fin N, (u j : ℂ) * Complex.exp (Complex.I * (uniformLattice N j : ℂ))) := by
      simp_rw [hcos_id, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_exp_two_mul_uniformLattice hN, mul_zero, add_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum_j, inv_mul_cancel_left₀ hNne]
  rw [hinner]
  simp only [Complex.ofReal_mul]
  ring

/-- Right-hand side of the resonant $U$ delay-differential equation (Eq. (A5)):
$\dot U = \frac{K}{2} e^{-i\Omega_\xi \tau} U(t - \tau) - J \cos(q) V(t)$. -/
@[expose] noncomputable def pwResonantURHS (J K τ Ω_ξ q : ℝ) (U V : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((K : ℂ) / 2) * Complex.exp (-Complex.I * ((Ω_ξ * τ : ℝ) : ℂ)) * U (t - τ) -
    (J : ℂ) * (Real.cos q : ℂ) * V t

/-- Right-hand side of the resonant $V$ delay-differential equation (Eq. (A6)):
$\dot V = \frac{J}{2} e^{-i\Omega_\xi \tau} U(t - \tau) - K \cos(q) V(t)$. -/
@[expose] noncomputable def pwResonantVRHS (J K τ Ω_ξ q : ℝ) (U V : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((J : ℂ) / 2) * Complex.exp (-Complex.I * ((Ω_ξ * τ : ℝ) : ℂ)) * U (t - τ) -
    (K : ℂ) * (Real.cos q : ℂ) * V t

/-- Characteristic function $D(\lambda) = 2\lambda^2 + 2 K c \lambda + [c(J^2 - K^2) - K\lambda]
e^{-(\lambda + i\Omega_\xi)\tau}$ of the phase-wave resonant sector (Eq. (23) / Eq. (A7)), with
$c = \cos q$. -/
@[expose] noncomputable def pwCharPoly (J K τ Ω_ξ q : ℝ) (lam : ℂ) : ℂ :=
  2 * lam ^ 2 + 2 * (K : ℂ) * (Real.cos q : ℂ) * lam +
    (((Real.cos q * (J ^ 2 - K ^ 2) : ℝ) : ℂ) - (K : ℂ) * lam) *
      Complex.exp (-(lam + Complex.I * (Ω_ξ : ℂ)) * (τ : ℂ))

private lemma exists_ne_zero_two_by_two_iff (a₁₁ a₁₂ a₂₁ a₂₂ : ℂ) :
    (∃ U₀ V₀ : ℂ, (U₀ ≠ 0 ∨ V₀ ≠ 0) ∧
      a₁₁ * U₀ + a₁₂ * V₀ = 0 ∧ a₂₁ * U₀ + a₂₂ * V₀ = 0) ↔
      a₁₁ * a₂₂ - a₁₂ * a₂₁ = 0 := by
  constructor
  · rintro ⟨U₀, V₀, hne, h1, h2⟩
    rcases hne with hU | hV
    · have hdet : (a₁₁ * a₂₂ - a₁₂ * a₂₁) * U₀ = 0 := by
        linear_combination a₂₂ * h1 - a₁₂ * h2
      exact (mul_eq_zero.mp hdet).resolve_right hU
    · have hdet : (a₁₁ * a₂₂ - a₁₂ * a₂₁) * V₀ = 0 := by
        linear_combination a₁₁ * h2 - a₂₁ * h1
      exact (mul_eq_zero.mp hdet).resolve_right hV
  · intro hdet
    by_cases h1 : a₁₁ ≠ 0 ∨ a₁₂ ≠ 0
    · refine ⟨a₁₂, -a₁₁, ?_, by ring, ?_⟩
      · rcases h1 with h11 | h12
        · exact Or.inr (neg_ne_zero.mpr h11)
        · exact Or.inl h12
      · linear_combination -hdet
    · push Not at h1
      obtain ⟨h11, h12⟩ := h1
      by_cases h2 : a₂₁ ≠ 0 ∨ a₂₂ ≠ 0
      · refine ⟨a₂₂, -a₂₁, ?_, by rw [h11, h12]; ring, by ring⟩
        rcases h2 with h21 | h22
        · exact Or.inr (neg_ne_zero.mpr h21)
        · exact Or.inl h22
      · push Not at h2
        obtain ⟨h21, h22⟩ := h2
        exact ⟨1, 0, Or.inl one_ne_zero, by rw [h11, h12]; ring, by rw [h21, h22]; ring⟩

/-- Exponential mode condition for the resonant $2\times 2$ delay system (Eqs. (A5)–(A7)):
a nontrivial exponential mode $(U(t), V(t)) = (U_0 e^{\lambda t}, V_0 e^{\lambda t})$ with
$(U_0, V_0) \ne (0, 0)$ satisfies the resonant linear system at $t = 0$ (and hence for all
$t \in \mathbb{R}$) if and only if $\lambda$ is a root of `pwCharPoly J K τ Ω_ξ q`. -/
theorem pwResonantMode_iff_pwCharPoly_eq_zero (J K τ Ω_ξ q : ℝ) (lam : ℂ) :
    (∃ U₀ V₀ : ℂ, (U₀ ≠ 0 ∨ V₀ ≠ 0) ∧
      lam * U₀ = pwResonantURHS J K τ Ω_ξ q
        (fun s ↦ U₀ * Complex.exp (lam * (s : ℂ)))
        (fun s ↦ V₀ * Complex.exp (lam * (s : ℂ))) 0 ∧
      lam * V₀ = pwResonantVRHS J K τ Ω_ξ q
        (fun s ↦ U₀ * Complex.exp (lam * (s : ℂ)))
        (fun s ↦ V₀ * Complex.exp (lam * (s : ℂ))) 0) ↔
      pwCharPoly J K τ Ω_ξ q lam = 0 := by
  let E : ℂ := Complex.exp (-(lam + Complex.I * (Ω_ξ : ℂ)) * (τ : ℂ))
  have hexp : Complex.exp (-Complex.I * ((Ω_ξ * τ : ℝ) : ℂ)) *
      Complex.exp (lam * (((0 - τ : ℝ) : ℂ))) = E := by
    rw [← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_sub, Complex.ofReal_zero, Complex.ofReal_mul]
    ring
  let a₁₁ : ℂ := lam - ((K : ℂ) / 2) * E
  let a₁₂ : ℂ := (J : ℂ) * (Real.cos q : ℂ)
  let a₂₁ : ℂ := -((J : ℂ) / 2) * E
  let a₂₂ : ℂ := lam + (K : ℂ) * (Real.cos q : ℂ)
  have heq_sys : ∀ U₀ V₀ : ℂ,
      (lam * U₀ = pwResonantURHS J K τ Ω_ξ q
        (fun s ↦ U₀ * Complex.exp (lam * (s : ℂ)))
        (fun s ↦ V₀ * Complex.exp (lam * (s : ℂ))) 0 ∧
      lam * V₀ = pwResonantVRHS J K τ Ω_ξ q
        (fun s ↦ U₀ * Complex.exp (lam * (s : ℂ)))
        (fun s ↦ V₀ * Complex.exp (lam * (s : ℂ))) 0) ↔
      (a₁₁ * U₀ + a₁₂ * V₀ = 0 ∧ a₂₁ * U₀ + a₂₂ * V₀ = 0) := by
    intro U₀ V₀
    simp only [pwResonantURHS, pwResonantVRHS, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one]
    have hU :
        ((K : ℂ) / 2) * Complex.exp (-Complex.I * ((Ω_ξ * τ : ℝ) : ℂ)) *
            (U₀ * Complex.exp (lam * (((0 - τ : ℝ) : ℂ)))) =
          ((K : ℂ) / 2) * E * U₀ := by
      rw [← hexp]
      ring
    have hV :
        ((J : ℂ) / 2) * Complex.exp (-Complex.I * ((Ω_ξ * τ : ℝ) : ℂ)) *
            (U₀ * Complex.exp (lam * (((0 - τ : ℝ) : ℂ)))) =
          ((J : ℂ) / 2) * E * U₀ := by
      rw [← hexp]
      ring
    rw [hU, hV]
    dsimp [a₁₁, a₁₂, a₂₁, a₂₂]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linear_combination h1, by linear_combination h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linear_combination h1, by linear_combination h2⟩
  have hdet_poly : 2 * (a₁₁ * a₂₂ - a₁₂ * a₂₁) = pwCharPoly J K τ Ω_ξ q lam := by
    dsimp [a₁₁, a₁₂, a₂₁, a₂₂, pwCharPoly, E]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow]
    ring
  calc
    (∃ U₀ V₀ : ℂ, (U₀ ≠ 0 ∨ V₀ ≠ 0) ∧
        lam * U₀ = pwResonantURHS J K τ Ω_ξ q
          (fun s ↦ U₀ * Complex.exp (lam * (s : ℂ)))
          (fun s ↦ V₀ * Complex.exp (lam * (s : ℂ))) 0 ∧
        lam * V₀ = pwResonantVRHS J K τ Ω_ξ q
          (fun s ↦ U₀ * Complex.exp (lam * (s : ℂ)))
          (fun s ↦ V₀ * Complex.exp (lam * (s : ℂ))) 0)
      ↔ ∃ U₀ V₀ : ℂ, (U₀ ≠ 0 ∨ V₀ ≠ 0) ∧
          a₁₁ * U₀ + a₁₂ * V₀ = 0 ∧ a₂₁ * U₀ + a₂₂ * V₀ = 0 := by
          simp_rw [heq_sys]
    _ ↔ a₁₁ * a₂₂ - a₁₂ * a₂₁ = 0 := exists_ne_zero_two_by_two_iff a₁₁ a₁₂ a₂₁ a₂₂
    _ ↔ pwCharPoly J K τ Ω_ξ q lam = 0 := by
          rw [← hdet_poly]
          constructor
          · intro h; simp [h]
          · intro h; exact (mul_eq_zero.mp h).resolve_left two_ne_zero

/-! ### Zeroth-Mode Stability and Zero-Delay Limit (Eqs. (22)–(25)) -/

/-- Zeroth-mode stability condition $K \cos q > 0$ (Eq. (22)) controlling perturbations that
displace the locked coordinate. -/
@[expose] noncomputable def pwZerothStable (K q : ℝ) : Prop :=
  0 < K * Real.cos q

@[simp]
theorem pwZerothStable_iff (K q : ℝ) :
    pwZerothStable K q ↔ 0 < K * Real.cos q := Iff.rfl

/-- Linear stability predicate for a phase-wave branch with locked-coordinate phase $q$ and
uniform-coordinate frequency $\Omega_\xi$: zeroth-mode stability $K \cos q > 0$ together with
strict left-half-plane confinement $\mathrm{Re}\,\lambda < 0$ for all roots of `pwCharPoly`. -/
@[expose] def IsPwBranchStable (J K τ Ω_ξ q : ℝ) : Prop :=
  pwZerothStable K q ∧ ∀ lam : ℂ, pwCharPoly J K τ Ω_ξ q lam = 0 → lam.re < 0

/-- Reduction of the phase-wave characteristic function at zero delay ($\tau = 0, q = 0$) to the
quadratic polynomial $2\lambda^2 + K\lambda + J^2 - K^2$ (Eq. (24)). -/
theorem pwCharPoly_zero_delay (J K Ω_ξ : ℝ) (lam : ℂ) :
    pwCharPoly J K 0 Ω_ξ 0 lam = 2 * lam ^ 2 + (K : ℂ) * lam + ((J ^ 2 - K ^ 2 : ℝ) : ℂ) := by
  simp only [pwCharPoly, Real.cos_zero, Complex.ofReal_one, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one, one_mul]
  ring

/-- Zero-delay linear stability window (Eq. (25)): for $J > 0$, the zero-delay phase-wave branch
($\tau = 0, q = 0$) is linearly stable if and only if $0 < K < J$. -/
theorem isPwBranchStable_zero_delay_iff {J K Ω_ξ : ℝ} (hJ : 0 < J) :
    IsPwBranchStable J K 0 Ω_ξ 0 ↔ 0 < K ∧ K < J := by
  simp only [IsPwBranchStable, pwZerothStable_iff, Real.cos_zero, mul_one, pwCharPoly_zero_delay]
  constructor
  · rintro ⟨hKpos, hroots⟩
    refine ⟨hKpos, ?_⟩
    by_contra hJK
    push Not at hJK
    have hΔ_nonneg : 0 ≤ 9 * K ^ 2 - 8 * J ^ 2 := by nlinarith
    set Δ : ℝ := 9 * K ^ 2 - 8 * J ^ 2
    have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_nonneg
    let r : ℝ := (-K + Real.sqrt Δ) / 4
    have hroot_r : 2 * (r : ℂ) ^ 2 + (K : ℂ) * (r : ℂ) + ((J ^ 2 - K ^ 2 : ℝ) : ℂ) = 0 := by
      have hreal : 2 * r ^ 2 + K * r + (J ^ 2 - K ^ 2) = 0 := by
        dsimp [r]
        linear_combination (1 / 8 : ℝ) * hsq
      exact_mod_cast hreal
    have hr_neg : ((r : ℂ)).re < 0 := hroots (r : ℂ) hroot_r
    rw [Complex.ofReal_re] at hr_neg
    have hsqrt_lt : Real.sqrt Δ < K := by
      dsimp [r] at hr_neg
      linarith
    have hΔ_lt : Δ < K ^ 2 := by
      have hnonneg : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg Δ
      nlinarith
    dsimp [Δ] at hΔ_lt
    nlinarith
  · rintro ⟨hKpos, hKJ⟩
    refine ⟨hKpos, fun lam hroot ↦ ?_⟩
    have hre := congr_arg Complex.re hroot
    have him := congr_arg Complex.im hroot
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, sq, zero_mul, sub_zero,
      Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at hre him
    have him_fac : lam.im * (4 * lam.re + K) = 0 := by linarith
    rcases mul_eq_zero.mp him_fac with hy | hx
    · have hquad : 2 * lam.re ^ 2 + K * lam.re + (J ^ 2 - K ^ 2) = 0 := by
        rw [hy] at hre
        linarith
      have hJKsq : 0 < J ^ 2 - K ^ 2 := by nlinarith
      by_contra hnonneg
      push Not at hnonneg
      nlinarith
    · linarith

/-! ### Hopf Bifurcation Boundary and Biquadratic Frequency Equation (Eqs. (26)–(28)) -/

/-- Real part of the phase-wave characteristic equation at $\lambda = i\nu$ with
$\Theta = (\nu + \Omega_\xi)\tau$ and $c = \cos q$ (Eq. (26)). -/
@[expose] noncomputable def pwHopfReal (J K c ν Θ : ℝ) : ℝ :=
  -2 * ν ^ 2 + c * (J ^ 2 - K ^ 2) * Real.cos Θ - K * ν * Real.sin Θ

/-- Imaginary part of the phase-wave characteristic equation at $\lambda = i\nu$ with
$\Theta = (\nu + \Omega_\xi)\tau$ and $c = \cos q$ (Eq. (27)). -/
@[expose] noncomputable def pwHopfImag (J K c ν Θ : ℝ) : ℝ :=
  2 * K * c * ν - c * (J ^ 2 - K ^ 2) * Real.sin Θ - K * ν * Real.cos Θ

theorem pwHopfReal_def (J K c ν Θ : ℝ) :
    pwHopfReal J K c ν Θ =
      -2 * ν ^ 2 + c * (J ^ 2 - K ^ 2) * Real.cos Θ - K * ν * Real.sin Θ := rfl

theorem pwHopfImag_def (J K c ν Θ : ℝ) :
    pwHopfImag J K c ν Θ =
      2 * K * c * ν - c * (J ^ 2 - K ^ 2) * Real.sin Θ - K * ν * Real.cos Θ := rfl

/-- Separation of $D(i\nu) = 0$ into real and imaginary Hopf boundary equations (Eqs. (26)–(27))
with $c = \cos q$ and $\Theta = (\nu + \Omega_\xi)\tau$. -/
theorem pwCharPoly_pure_imag_iff (J K τ Ω_ξ q ν : ℝ) :
    pwCharPoly J K τ Ω_ξ q (Complex.I * (ν : ℂ)) = 0 ↔
      pwHopfReal J K (Real.cos q) ν ((ν + Ω_ξ) * τ) = 0 ∧
        pwHopfImag J K (Real.cos q) ν ((ν + Ω_ξ) * τ) = 0 := by
  have hexp_arg : -(Complex.I * (ν : ℂ) + Complex.I * (Ω_ξ : ℂ)) * (τ : ℂ) =
      ((-((ν + Ω_ξ) * τ) : ℝ) : ℂ) * Complex.I := by
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_add]
    ring
  have hre : (pwCharPoly J K τ Ω_ξ q (Complex.I * (ν : ℂ))).re =
      pwHopfReal J K (Real.cos q) ν ((ν + Ω_ξ) * τ) := by
    simp only [pwCharPoly, hexp_arg, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg, Complex.add_re, Complex.mul_re, Complex.sub_re,
      Complex.mul_im, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_mul, Complex.ofReal_sub, sq, pwHopfReal]
    ring
  have him : (pwCharPoly J K τ Ω_ξ q (Complex.I * (ν : ℂ))).im =
      pwHopfImag J K (Real.cos q) ν ((ν + Ω_ξ) * τ) := by
    simp only [pwCharPoly, hexp_arg, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg, Complex.mul_re, Complex.sub_re,
      Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_mul, Complex.ofReal_sub, sq, pwHopfImag]
    ring
  rw [Complex.ext_iff, hre, him, Complex.zero_re, Complex.zero_im]

/-- Elimination of the delay phase $\Theta$ between the real and imaginary Hopf boundary equations
(Eqs. (26)–(27)) yields the biquadratic frequency equation
$4\nu^4 + K^2(4c^2 - 1)\nu^2 - c^2(J^2 - K^2)^2 = 0$ (Eq. (28)). -/
theorem pwHopf_quartic_of_eq_zero {J K c ν Θ : ℝ}
    (hre : pwHopfReal J K c ν Θ = 0) (him : pwHopfImag J K c ν Θ = 0) :
    4 * ν ^ 4 + K ^ 2 * (4 * c ^ 2 - 1) * ν ^ 2 - c ^ 2 * (J ^ 2 - K ^ 2) ^ 2 = 0 := by
  rw [pwHopfReal_def] at hre
  rw [pwHopfImag_def] at him
  have h1 : c * (J ^ 2 - K ^ 2) * Real.cos Θ - K * ν * Real.sin Θ = 2 * ν ^ 2 := by linarith
  have h2 : c * (J ^ 2 - K ^ 2) * Real.sin Θ + K * ν * Real.cos Θ = 2 * K * c * ν := by linarith
  have htrig : Real.sin Θ ^ 2 + Real.cos Θ ^ 2 = 1 := Real.sin_sq_add_cos_sq Θ
  have hsq_sum :
      (c * (J ^ 2 - K ^ 2) * Real.cos Θ - K * ν * Real.sin Θ) ^ 2 +
        (c * (J ^ 2 - K ^ 2) * Real.sin Θ + K * ν * Real.cos Θ) ^ 2 =
      (2 * ν ^ 2) ^ 2 + (2 * K * c * ν) ^ 2 := by
    rw [h1, h2]
  linear_combination -hsq_sum + (c ^ 2 * (J ^ 2 - K ^ 2) ^ 2 + K ^ 2 * ν ^ 2) * htrig

/-! ### Appendix C Right-Half-Plane Root Norm Bound -/

/-- Lower bound $\lvert D(\lambda)\rvert \ge 2\lvert\lambda\rvert^2 - 6\lvert\lambda\rvert - 3$ on
the closed right half-plane $\mathrm{Re}\,\lambda \ge 0$ for $\tau \ge 0$, $J = 1$, and
$\lvert K\rvert \le 2$ (Appendix C). -/
theorem pwCharPoly_norm_lower_bound {K τ Ω_ξ q : ℝ} {lam : ℂ}
    (hre : 0 ≤ lam.re) (hτ : 0 ≤ τ) (hK : |K| ≤ 2) :
    2 * ‖lam‖ ^ 2 - 6 * ‖lam‖ - 3 ≤ ‖pwCharPoly 1 K τ Ω_ξ q lam‖ := by
  let c : ℝ := Real.cos q
  have hc : |c| ≤ 1 := Real.abs_cos_le_one q
  let E : ℂ := Complex.exp (-(lam + Complex.I * (Ω_ξ : ℂ)) * (τ : ℂ))
  have hE_le : ‖E‖ ≤ 1 := by
    dsimp [E]
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have harg_re : (-(lam + Complex.I * (Ω_ξ : ℂ)) * (τ : ℂ)).re = -lam.re * τ := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [harg_re]
    nlinarith
  let A : ℂ := 2 * lam ^ 2
  let B : ℂ := 2 * (K : ℂ) * (c : ℂ) * lam +
    (((c * (1 ^ 2 - K ^ 2) : ℝ) : ℂ) - (K : ℂ) * lam) * E
  have hdecomp : pwCharPoly 1 K τ Ω_ξ q lam = A + B := by
    dsimp [pwCharPoly, A, B, c, E]
    ring
  have hA_norm : ‖A‖ = 2 * ‖lam‖ ^ 2 := by
    dsimp [A]
    rw [norm_mul, norm_pow, Complex.norm_ofNat]
  have hB_norm : ‖B‖ ≤ 6 * ‖lam‖ + 3 := by
    have h1 : ‖2 * (K : ℂ) * (c : ℂ) * lam‖ ≤ 4 * ‖lam‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have hKc : 2 * |K| * |c| ≤ 4 := by nlinarith [abs_nonneg K, abs_nonneg c]
      exact mul_le_mul_of_nonneg_right hKc (norm_nonneg lam)
    have h1K : |1 - K ^ 2| ≤ 3 := by
      rw [abs_le]
      have hKsq : 0 ≤ K ^ 2 ∧ K ^ 2 ≤ 4 := ⟨sq_nonneg K, by nlinarith [abs_le.mp hK]⟩
      constructor <;> linarith
    have h2 : ‖(((c * (1 ^ 2 - K ^ 2) : ℝ) : ℂ) - (K : ℂ) * lam) * E‖ ≤ 3 + 2 * ‖lam‖ := by
      rw [norm_mul]
      have hlin : ‖((c * (1 ^ 2 - K ^ 2) : ℝ) : ℂ) - (K : ℂ) * lam‖ ≤ 3 + 2 * ‖lam‖ := by
        calc
          ‖((c * (1 ^ 2 - K ^ 2) : ℝ) : ℂ) - (K : ℂ) * lam‖
              ≤ ‖((c * (1 ^ 2 - K ^ 2) : ℝ) : ℂ)‖ + ‖(K : ℂ) * lam‖ := norm_sub_le _ _
          _ = |c| * |1 - K ^ 2| + |K| * ‖lam‖ := by
                rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
                  Real.norm_eq_abs, one_pow, abs_mul]
          _ ≤ 1 * 3 + 2 * ‖lam‖ := by
                have hprod1 : |c| * |1 - K ^ 2| ≤ 1 * 3 := by
                  nlinarith [abs_nonneg c, abs_nonneg (1 - K ^ 2)]
                have hprod2 : |K| * ‖lam‖ ≤ 2 * ‖lam‖ :=
                  mul_le_mul_of_nonneg_right hK (norm_nonneg lam)
                linarith
          _ = 3 + 2 * ‖lam‖ := by ring
      calc
        ‖((c * (1 ^ 2 - K ^ 2) : ℝ) : ℂ) - (K : ℂ) * lam‖ * ‖E‖
            ≤ (3 + 2 * ‖lam‖) * 1 :=
              mul_le_mul hlin hE_le (norm_nonneg E) (by positivity)
        _ = 3 + 2 * ‖lam‖ := mul_one _
    calc
      ‖B‖ ≤ ‖2 * (K : ℂ) * (c : ℂ) * lam‖ +
          ‖(((c * (1 ^ 2 - K ^ 2) : ℝ) : ℂ) - (K : ℂ) * lam) * E‖ := norm_add_le _ _
      _ ≤ 4 * ‖lam‖ + (3 + 2 * ‖lam‖) := add_le_add h1 h2
      _ = 6 * ‖lam‖ + 3 := by ring
  have hrev : ‖A‖ - ‖B‖ ≤ ‖A + B‖ := by
    have htri : ‖A‖ ≤ ‖A + B‖ + ‖B‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le (A + B) B
    linarith
  rw [hdecomp]
  linarith

/-- Any root $\lambda$ of the phase-wave characteristic function with $\mathrm{Re}\,\lambda \ge 0$
for $\tau \ge 0$, $J = 1$, and $\lvert K\rvert \le 2$ satisfies
$\lvert\lambda\rvert \le (3 + \sqrt{15}) / 2$ (Appendix C). -/
theorem pwCharPoly_rhp_root_norm_le {K τ Ω_ξ q : ℝ} {lam : ℂ}
    (hre : 0 ≤ lam.re) (hτ : 0 ≤ τ) (hK : |K| ≤ 2)
    (hroot : pwCharPoly 1 K τ Ω_ξ q lam = 0) :
    ‖lam‖ ≤ (3 + Real.sqrt 15) / 2 := by
  have hlb := pwCharPoly_norm_lower_bound (Ω_ξ := Ω_ξ) (q := q) hre hτ hK
  rw [hroot, norm_zero] at hlb
  have hsq : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hquad : (2 * ‖lam‖ - 3) ^ 2 ≤ Real.sqrt 15 ^ 2 := by linarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt 15 := Real.sqrt_nonneg 15
  have hlin : 2 * ‖lam‖ - 3 ≤ Real.sqrt 15 := by nlinarith
  linarith

end Papers.arxiv_2609_36293
