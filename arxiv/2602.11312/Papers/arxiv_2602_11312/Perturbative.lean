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
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# First-Order Perturbative Expansion of the Nonlinear $q$-Deformed Schrödinger Equation

Formalizes Section 3.4 of Rego-Monteiro and Curado (`arXiv:2602.11312v1`): traveling-wave
reduction of the free $q$-deformed Schrödinger equation to an ODE in $z = i(\vec{k}\cdot\vec{x}
- \omega t)$ with $\epsilon = 1 - q$, first-order perturbative expansions in $\epsilon$, the
explicit first-order free solution $\Psi_1(z) = e^z(1 - z + c_1) + c_2$, and the general
non-homogeneous $O(\epsilon^1)$ PDE for arbitrary potential $V(\vec{x})$.

## Main declarations

- `Papers.arxiv_2602_11312.travelingPhase`: traveling-wave phase $i(\vec{k}\cdot\vec{x} -
  \omega t)$.
- `Papers.arxiv_2602_11312.travelingWave_qSchrodinger_ode`: traveling-wave ODE reduction.
- `Papers.arxiv_2602_11312.firstOrder_expansion_lhs`, `firstOrder_expansion_rhs`: exact
  $O(\epsilon^1)$ expansions.
- `Papers.arxiv_2602_11312.zerothOrder_exp_solves`, `firstOrder_free_ode_solution`,
  `firstOrder_free_perturbative_residual`: free perturbative solution to $O(\epsilon^1)$.
- `Papers.arxiv_2602_11312.firstOrder_potential_pde_iff`: first-order PDE for a general
  potential $V(\vec{x})$.

## Source correspondence

- `RegoMonteiro_Curado-PLA.tex` (`arXiv:2602.11312v1`), Sec. 3.4.
-/

public section

namespace Papers.arxiv_2602_11312

open Complex Filter InnerProductSpace Topology

/-- Traveling-wave phase variable $z(\vec{x}, t) = i(\vec{k} \cdot \vec{x} - \omega t)$. -/
noncomputable def travelingPhase {d : ℕ} (k : EuclideanSpace ℝ (Fin d)) (omega : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℂ :=
  Complex.I * ((⟪k, x⟫_ℝ - omega * t : ℝ) : ℂ)

/-- Definitional unfolding of `travelingPhase`. -/
theorem travelingPhase_def {d : ℕ} (k : EuclideanSpace ℝ (Fin d)) (omega : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    travelingPhase k omega x t = Complex.I * ((⟪k, x⟫_ℝ - omega * t : ℝ) : ℂ) := by
  unfold travelingPhase
  rfl

/-! ### Private Calculus Helpers -/

private lemma hasDerivAt_travelingPhase_time {d : ℕ} (k : EuclideanSpace ℝ (Fin d))
    (omega : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s ↦ travelingPhase k omega x s) (-Complex.I * (omega : ℂ)) t := by
  have hre : HasDerivAt (fun s : ℝ ↦ ⟪k, x⟫_ℝ - omega * s) (-omega) t := by
    simpa using ((hasDerivAt_id t).const_mul omega).const_sub (⟪k, x⟫_ℝ)
  have hc : HasDerivAt (fun s : ℝ ↦ ((⟪k, x⟫_ℝ - omega * s : ℝ) : ℂ)) (-(omega : ℂ)) t := by
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hre
  simpa [travelingPhase_def, neg_mul, mul_neg] using hc.const_mul Complex.I

private lemma hasFDerivAt_travelingPhase_space {d : ℕ} (k : EuclideanSpace ℝ (Fin d))
    (omega : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasFDerivAt (fun y ↦ travelingPhase k omega y t)
      (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ k))) x := by
  have hre : HasFDerivAt (fun y ↦ ⟪k, y⟫_ℝ - omega * t) (innerSL ℝ k) x := by
    simpa using (innerSL ℝ k).hasFDerivAt.sub_const (omega * t)
  have hc : HasFDerivAt (fun y ↦ ((⟪k, y⟫_ℝ - omega * t : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (innerSL ℝ k)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hre
  simpa [travelingPhase_def] using hc.const_mul Complex.I

private lemma spacePartial_travelingWave {d : ℕ} (k : EuclideanSpace ℝ (Fin d)) (omega : ℝ)
    {Φ : ℂ → ℂ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hΦ : DifferentiableAt ℂ Φ (travelingPhase k omega x t)) (i : Fin d) :
    spacePartial i (fun y ↦ Φ (travelingPhase k omega y t)) x =
      Complex.I * (k i : ℂ) * deriv Φ (travelingPhase k omega x t) := by
  have hchain : HasFDerivAt (fun y ↦ Φ (travelingPhase k omega y t))
      (deriv Φ (travelingPhase k omega x t) •
        (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ k)))) x :=
    hΦ.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_travelingPhase_space k omega x t)
  rw [spacePartial_def, spaceBasis_def, hchain.fderiv]
  change deriv Φ (travelingPhase k omega x t) *
      (Complex.I * ((⟪k, EuclideanSpace.basisFun (Fin d) ℝ i⟫_ℝ : ℝ) : ℂ)) = _
  rw [real_inner_comm, EuclideanSpace.basisFun_inner]; ring

private lemma spaceLaplacian_travelingWave {d : ℕ} (k : EuclideanSpace ℝ (Fin d)) (omega : ℝ)
    {Φ : ℂ → ℂ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hΦ_nhds : ∀ᶠ z in 𝓝 (travelingPhase k omega x t), DifferentiableAt ℂ Φ z)
    (hderiv : DifferentiableAt ℂ (deriv Φ) (travelingPhase k omega x t)) :
    spaceLaplacian (fun y ↦ Φ (travelingPhase k omega y t)) x =
      -((‖k‖ ^ 2 : ℝ) : ℂ) * deriv (deriv Φ) (travelingPhase k omega x t) := by
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ travelingPhase k omega y t
  have hg_cont : ContinuousAt g x :=
    (hasFDerivAt_travelingPhase_space k omega x t).continuousAt
  have hev_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ Φ (g y) := hg_cont.eventually hΦ_nhds
  have hev_fderiv : fderiv ℝ (fun y ↦ Φ (g y)) =ᶠ[𝓝 x]
      fun y ↦ deriv Φ (g y) • (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ k))) := by
    filter_upwards [hev_diff] with y hy
    exact (hy.hasDerivAt.comp_hasFDerivAt y (hasFDerivAt_travelingPhase_space k omega y t)).fderiv
  have hcomp : HasFDerivAt (fun y ↦ deriv Φ (g y))
      (deriv (deriv Φ) (g x) • (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ k)))) x := by
    change HasFDerivAt (deriv Φ ∘ g) _ x
    exact hderiv.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_travelingPhase_space k omega x t)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ Φ (g y))) x :=
    (hcomp.differentiableAt.smul_const _).congr_of_eventuallyEq hev_fderiv
  rw [spaceLaplacian_eq_sum_spacePartial hfderiv_diff]
  have hev_part : ∀ i : Fin d,
      spacePartial i (fun y ↦ Φ (g y)) =ᶠ[𝓝 x]
        fun y ↦ Complex.I * (k i : ℂ) * deriv Φ (g y) := fun i ↦ by
    filter_upwards [hev_diff] with y hy
    exact spacePartial_travelingWave k omega hy i
  have hsum_k : (∑ i : Fin d, ((k i : ℂ) * (k i : ℂ))) = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]; push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, ← sq]; norm_cast; rw [sq_abs]
  calc ∑ i : Fin d, spacePartial i (fun y ↦ spacePartial i (fun z ↦ Φ (g z)) y) x
      = ∑ i : Fin d, spacePartial i (fun y ↦ Complex.I * (k i : ℂ) * deriv Φ (g y)) x := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [spacePartial_def, spacePartial_def, (hev_part i).fderiv_eq]
    _ = ∑ i : Fin d, (Complex.I * (k i : ℂ)) *
          (Complex.I * (k i : ℂ) * deriv (deriv Φ) (g x)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hm := hcomp.const_mul (Complex.I * (k i : ℂ))
          rw [spacePartial_def, hm.fderiv, smul_apply, smul_eq_mul, ← hcomp.fderiv,
            ← spacePartial_def i (fun y ↦ deriv Φ (g y)) x,
            spacePartial_travelingWave k omega hderiv i]
    _ = (Complex.I * Complex.I) * (∑ i : Fin d, ((k i : ℂ) * (k i : ℂ))) *
          deriv (deriv Φ) (g x) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = -((‖k‖ ^ 2 : ℝ) : ℂ) * deriv (deriv Φ) (travelingPhase k omega x t) := by
          rw [hsum_k, Complex.I_mul_I]; ring

private lemma hasDerivAt_normSq_of_add_smul (a b : ℂ) :
    HasDerivAt (fun eps : ℝ ↦ ‖a + (eps : ℂ) * b‖ ^ 2) (2 * (star a * b).re) 0 := by
  have hval : (fun eps : ℝ ↦ ‖a + (eps : ℂ) * b‖ ^ 2) =
      fun eps : ℝ ↦ ‖a‖ ^ 2 + 2 * (star a * b).re * eps + ‖b‖ ^ 2 * eps ^ 2 := by
    ext eps
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal]
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hval]
  have hd1 : HasDerivAt (fun eps : ℝ ↦ ‖a‖ ^ 2 + 2 * (star a * b).re * eps)
      (2 * (star a * b).re) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (star a * b).re)).const_add (‖a‖ ^ 2)
  have hd2 : HasDerivAt (fun eps : ℝ ↦ ‖b‖ ^ 2 * eps ^ 2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖b‖ ^ 2))
  convert hd1.add hd2 using 1; simp

private lemma hasDerivAt_rpow_var_base {u : ℝ → ℝ} (hu0 : 0 < u 0) (hu : DifferentiableAt ℝ u 0) :
    HasDerivAt (fun eps : ℝ ↦ (u eps) ^ eps) (Real.log (u 0)) 0 := by
  have hlog_nhds : ∀ᶠ eps in 𝓝 (0 : ℝ), 0 < u eps :=
    hu.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hu0)
  have hev : (fun eps : ℝ ↦ (u eps) ^ eps) =ᶠ[𝓝 0]
      fun eps : ℝ ↦ Real.exp (eps * Real.log (u eps)) := by
    filter_upwards [hlog_nhds] with eps heps
    rw [Real.rpow_def_of_pos heps, mul_comm]
  have hlog_diff : HasDerivAt (fun eps : ℝ ↦ Real.log (u eps)) (deriv u 0 / u 0) 0 := by
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
      HasDerivAt.comp (0 : ℝ) (Real.hasDerivAt_log hu0.ne') hu.hasDerivAt
  have hprod : HasDerivAt (fun eps : ℝ ↦ eps * Real.log (u eps)) (Real.log (u 0)) 0 := by
    refine ((hasDerivAt_id (0 : ℝ)).mul hlog_diff).congr_deriv ?_
    simp
  have hexp : HasDerivAt (fun eps : ℝ ↦ Real.exp (eps * Real.log (u eps))) (Real.log (u 0)) 0 := by
    refine ((Real.hasDerivAt_exp (0 * Real.log (u 0))).comp (0 : ℝ) hprod).congr_deriv ?_
    simp
  exact hexp.congr_of_eventuallyEq hev

private lemma hasDerivAt_ofReal_zero : HasDerivAt (fun eps : ℝ ↦ (eps : ℂ)) (1 : ℂ) 0 := by
  refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_id (0 : ℝ))).congr_deriv ?_
  simp

/-! ### Traveling-Wave Reduction -/

/-- Substituting the traveling-wave ansatz $\Psi(\vec{x}, t) = \Phi(z)$ with
$z = i(\vec{k}\cdot\vec{x} - \omega t)$ into the free $q$-deformed Schrödinger equation
(`q = 1 - eps`) reduces it to the ordinary differential equation
$\hbar\omega(1-\epsilon)\Phi'(z) - \frac{\hbar^2 \|\vec{k}\|^2}{2m} (\|\Phi(z)\|^2)^\epsilon
\Phi''(z) = 0$. -/
theorem travelingWave_qSchrodinger_ode {d : ℕ} (hbar m eps omega : ℝ)
    (k : EuclideanSpace ℝ (Fin d)) {Φ : ℂ → ℂ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hsol : IsQSchrodingerProperSolution hbar m (1 - eps) (fun _ ↦ 0)
      (fun y s ↦ Φ (travelingPhase k omega y s)))
    (hΦ_nhds : ∀ᶠ z in 𝓝 (travelingPhase k omega x t), DifferentiableAt ℂ Φ z)
    (hderiv : DifferentiableAt ℂ (deriv Φ) (travelingPhase k omega x t)) :
    (hbar : ℂ) * (omega : ℂ) * (1 - (eps : ℂ)) * deriv Φ (travelingPhase k omega x t) -
        ((hbar ^ 2 * ‖k‖ ^ 2 / (2 * m) : ℝ) : ℂ) *
          (((‖Φ (travelingPhase k omega x t)‖ ^ 2) ^ eps : ℝ) : ℂ) *
          deriv (deriv Φ) (travelingPhase k omega x t) = 0 := by
  have h0 := (isQSchrodingerProperSolution_def hbar m (1 - eps) (fun _ ↦ 0)
    (fun y s ↦ Φ (travelingPhase k omega y s))).mp hsol x t
  have hΦ : DifferentiableAt ℂ Φ (travelingPhase k omega x t) := hΦ_nhds.self_of_nhds
  have hdt : timeDeriv (fun y s ↦ Φ (travelingPhase k omega y s)) x t =
      -Complex.I * (omega : ℂ) * deriv Φ (travelingPhase k omega x t) := by
    have ht := hΦ.hasDerivAt.comp t (hasDerivAt_travelingPhase_time k omega x t)
    rw [timeDeriv_def]; change deriv (Φ ∘ travelingPhase k omega x) t = _; rw [ht.deriv]; ring
  have hlap := spaceLaplacian_travelingWave k omega hΦ_nhds hderiv
  have hmod : qModulusFactor (1 - eps) (fun y s ↦ Φ (travelingPhase k omega y s)) x t =
      (‖Φ (travelingPhase k omega x t)‖ ^ 2) ^ eps := by
    rw [qModulusFactor_def]; ring_nf
  rw [hdt, hlap, hmod] at h0
  simp only [Complex.ofReal_zero, zero_mul, sub_zero] at h0
  have hI : Complex.I * ((1 - eps : ℝ) : ℂ) * (hbar : ℂ) *
        (-Complex.I * (omega : ℂ) * deriv Φ (travelingPhase k omega x t)) =
      (hbar : ℂ) * (omega : ℂ) * (1 - (eps : ℂ)) * deriv Φ (travelingPhase k omega x t) := by
    push_cast
    rw [show Complex.I * (1 - (eps : ℂ)) * (hbar : ℂ) *
        (-Complex.I * (omega : ℂ) * deriv Φ (travelingPhase k omega x t)) =
      -(Complex.I ^ 2) * ((hbar : ℂ) * (omega : ℂ) * (1 - (eps : ℂ)) *
        deriv Φ (travelingPhase k omega x t)) by ring, Complex.I_sq]
    ring
  rw [hI] at h0
  push_cast at h0 ⊢
  linear_combination h0

/-- Under the free-particle dispersion relation $\omega = \frac{\hbar \|\vec{k}\|^2}{2m}$ with
$\hbar\omega \ne 0$, the traveling-wave ODE simplifies to
$(1-\epsilon)\Phi'(z) - (\|\Phi(z)\|^2)^\epsilon \Phi''(z) = 0$. -/
theorem travelingWave_qSchrodinger_ode_normalized {d : ℕ} (hbar m eps : ℝ)
    (k : EuclideanSpace ℝ (Fin d)) {Φ : ℂ → ℂ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hhbar : hbar ≠ 0) (hm : m ≠ 0) (hk : k ≠ 0)
    (hsol : IsQSchrodingerProperSolution hbar m (1 - eps) (fun _ ↦ 0)
      (fun y s ↦ Φ (travelingPhase k (hbar * ‖k‖ ^ 2 / (2 * m)) y s)))
    (hΦ_nhds : ∀ᶠ z in 𝓝 (travelingPhase k (hbar * ‖k‖ ^ 2 / (2 * m)) x t),
      DifferentiableAt ℂ Φ z)
    (hderiv : DifferentiableAt ℂ (deriv Φ)
      (travelingPhase k (hbar * ‖k‖ ^ 2 / (2 * m)) x t)) :
    (1 - (eps : ℂ)) * deriv Φ (travelingPhase k (hbar * ‖k‖ ^ 2 / (2 * m)) x t) -
        (((‖Φ (travelingPhase k (hbar * ‖k‖ ^ 2 / (2 * m)) x t)‖ ^ 2) ^ eps : ℝ) : ℂ) *
          deriv (deriv Φ) (travelingPhase k (hbar * ‖k‖ ^ 2 / (2 * m)) x t) = 0 := by
  set omega := hbar * ‖k‖ ^ 2 / (2 * m)
  have hode := travelingWave_qSchrodinger_ode hbar m eps omega k hsol hΦ_nhds hderiv
  have hk0 : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  have hhbarC := Complex.ofReal_ne_zero.mpr hhbar
  have hmC := Complex.ofReal_ne_zero.mpr hm
  have hkC := Complex.ofReal_ne_zero.mpr hk0
  have hc : (hbar : ℂ) * (omega : ℂ) ≠ 0 := by
    simp only [omega]; push_cast
    exact mul_ne_zero hhbarC (div_ne_zero (mul_ne_zero hhbarC (pow_ne_zero 2 hkC))
      (mul_ne_zero two_ne_zero hmC))
  apply mul_left_cancel₀ hc
  rw [mul_zero]
  convert hode using 1
  simp only [omega]; push_cast; ring

/-! ### First-Order $\epsilon$-Expansions and Free Solution -/

/-- Exact first-order derivative at $\epsilon = 0$ of $(1 - \epsilon)(d\Phi_0 + \epsilon d\Phi_1)$,
matching $(1 - \epsilon)\Psi' = \Psi_0' + \epsilon(\Psi_1' - \Psi_0') + O(\epsilon^2)$. -/
theorem firstOrder_expansion_lhs (dΦ₀ dΦ₁ : ℂ) :
    HasDerivAt (fun eps : ℝ ↦ (1 - (eps : ℂ)) * (dΦ₀ + (eps : ℂ) * dΦ₁)) (dΦ₁ - dΦ₀) 0 := by
  have h1 : HasDerivAt (fun eps : ℝ ↦ 1 - (eps : ℂ)) (-1) 0 := by
    simpa using hasDerivAt_ofReal_zero.const_sub 1
  have h2 : HasDerivAt (fun eps : ℝ ↦ dΦ₀ + (eps : ℂ) * dΦ₁) dΦ₁ 0 := by
    simpa using (hasDerivAt_ofReal_zero.mul_const dΦ₁).const_add dΦ₀
  refine (h1.mul h2).congr_deriv ?_
  simp; ring

/-- Exact first-order derivative at $\epsilon = 0$ of
$(\|\Phi_0 + \epsilon \Phi_1\|^2)^\epsilon (dd\Phi_0 + \epsilon dd\Phi_1)$, matching
$(\Psi^* \Psi)^\epsilon \Psi'' = \Psi_0'' + \epsilon(\Psi_1'' + \Psi_0'' \log(\Psi_0 \Psi_0^*)) +
O(\epsilon^2)$. -/
theorem firstOrder_expansion_rhs (Φ₀ Φ₁ ddΦ₀ ddΦ₁ : ℂ) (hΦ₀ : Φ₀ ≠ 0) :
    HasDerivAt
      (fun eps : ℝ ↦ (((‖Φ₀ + (eps : ℂ) * Φ₁‖ ^ 2) ^ eps : ℝ) : ℂ) *
        (ddΦ₀ + (eps : ℂ) * ddΦ₁))
      (ddΦ₁ + ddΦ₀ * (Real.log (‖Φ₀‖ ^ 2) : ℂ)) 0 := by
  have hu0 : 0 < ‖Φ₀ + ((0 : ℝ) : ℂ) * Φ₁‖ ^ 2 := by
    simpa using sq_pos_of_pos (norm_pos_iff.mpr hΦ₀)
  have hu : DifferentiableAt ℝ (fun eps : ℝ ↦ ‖Φ₀ + (eps : ℂ) * Φ₁‖ ^ 2) 0 :=
    (hasDerivAt_normSq_of_add_smul Φ₀ Φ₁).differentiableAt
  have hrpow := hasDerivAt_rpow_var_base hu0 hu
  have hrpowC : HasDerivAt (fun eps : ℝ ↦ (((‖Φ₀ + (eps : ℂ) * Φ₁‖ ^ 2) ^ eps : ℝ) : ℂ))
      (Real.log (‖Φ₀‖ ^ 2) : ℂ) 0 := by
    refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hrpow).congr_deriv ?_
    simp
  have hdd : HasDerivAt (fun eps : ℝ ↦ ddΦ₀ + (eps : ℂ) * ddΦ₁) ddΦ₁ 0 := by
    simpa using (hasDerivAt_ofReal_zero.mul_const ddΦ₁).const_add ddΦ₀
  refine (hrpowC.mul hdd).congr_deriv ?_
  simp; ring

/-- The zeroth-order plane wave $\Phi_0(z) = \exp(z)$ satisfies $\Phi_0'(z) = \Phi_0''(z)$ and
unit modulus squared on purely imaginary $z = i\eta$. -/
theorem zerothOrder_exp_solves (z : ℂ) (η : ℝ) :
    deriv Complex.exp z = deriv (deriv Complex.exp) z ∧
      ‖Complex.exp (Complex.I * (η : ℂ))‖ ^ 2 = 1 := by
  refine ⟨by simp, ?_⟩
  rw [Complex.norm_exp, mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  simp

/-- The first-order free-particle correction $\Phi_1(z) = e^z(1 - z + c_1) + c_2$ solves
$\Phi_1'(z) - \Phi_1''(z) = e^z$ for all $c_1, c_2, z \in \mathbb{C}$. -/
theorem firstOrder_free_ode_solution (c₁ c₂ z : ℂ) :
    let Φ₁ : ℂ → ℂ := fun w ↦ Complex.exp w * (1 - w + c₁) + c₂
    deriv Φ₁ z - deriv (deriv Φ₁) z = Complex.exp z := by
  intro Φ₁
  have h1 : ∀ w : ℂ, HasDerivAt Φ₁ (-Complex.exp w * (w - c₁)) w := fun w ↦ by
    have hd : HasDerivAt Φ₁ (Complex.exp w * (1 - w + c₁) + Complex.exp w * (-1)) w := by
      simpa [Φ₁] using ((Complex.hasDerivAt_exp w).mul
        (((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)).add_const c₁)).add_const c₂
    exact hd.congr_deriv (by ring)
  have hderiv1 : deriv Φ₁ = fun w ↦ -Complex.exp w * (w - c₁) := funext fun w ↦ (h1 w).deriv
  have h2 : HasDerivAt (fun w : ℂ ↦ -Complex.exp w * (w - c₁))
      (-Complex.exp z * (z - c₁) - Complex.exp z) z := by
    have hd := ((Complex.hasDerivAt_exp z).neg).mul ((hasDerivAt_id z).sub_const c₁)
    exact hd.congr_deriv (by simp; ring)
  rw [hderiv1, h2.deriv]; ring

/-- Combining $\Phi_0(z) = e^z$ and $\Phi_1(z) = e^z(1 - z + c_1) + c_2$, the traveling-wave ODE
residual for $\Phi_\epsilon(z) = e^z + \epsilon \Phi_1(z)$ vanishes to first order in $\epsilon$
along the purely imaginary locus $z = i\eta$ ($\eta \in \mathbb{R}$). -/
theorem firstOrder_free_perturbative_residual (c₁ c₂ : ℂ) (η : ℝ) :
    let z : ℂ := Complex.I * (η : ℂ)
    let Φ₁ : ℂ → ℂ := fun w ↦ Complex.exp w * (1 - w + c₁) + c₂
    let Φ_eps : ℝ → ℂ → ℂ := fun eps w ↦ Complex.exp w + (eps : ℂ) * Φ₁ w
    let R : ℝ → ℂ := fun eps ↦
      (1 - (eps : ℂ)) * deriv (Φ_eps eps) z -
        (((‖Φ_eps eps z‖ ^ 2) ^ eps : ℝ) : ℂ) * deriv (deriv (Φ_eps eps)) z
    R 0 = 0 ∧ HasDerivAt R 0 0 := by
  intro z Φ₁ Φ_eps R
  have hΦ₁_d1 : ∀ w : ℂ, HasDerivAt Φ₁ (-Complex.exp w * (w - c₁)) w := fun w ↦ by
    have hd : HasDerivAt Φ₁ (Complex.exp w * (1 - w + c₁) + Complex.exp w * (-1)) w := by
      simpa [Φ₁] using ((Complex.hasDerivAt_exp w).mul
        (((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)).add_const c₁)).add_const c₂
    exact hd.congr_deriv (by ring)
  have hΦ₁_d2 : HasDerivAt (deriv Φ₁) (-Complex.exp z * (z - c₁) - Complex.exp z) z := by
    rw [show deriv Φ₁ = fun w ↦ -Complex.exp w * (w - c₁) from funext fun w ↦ (hΦ₁_d1 w).deriv]
    have hd := ((Complex.hasDerivAt_exp z).neg).mul ((hasDerivAt_id z).sub_const c₁)
    exact hd.congr_deriv (by simp; ring)
  have hd1 : ∀ eps : ℝ, deriv (Φ_eps eps) z = Complex.exp z + (eps : ℂ) * deriv Φ₁ z := fun eps ↦ by
    have h : HasDerivAt (Φ_eps eps) (Complex.exp z + (eps : ℂ) * (-Complex.exp z * (z - c₁))) z :=
      (Complex.hasDerivAt_exp z).add ((hΦ₁_d1 z).const_mul (eps : ℂ))
    rw [h.deriv, (hΦ₁_d1 z).deriv]
  have hd2 : ∀ eps : ℝ, deriv (deriv (Φ_eps eps)) z =
      Complex.exp z + (eps : ℂ) * deriv (deriv Φ₁) z := fun eps ↦ by
    have hfun : deriv (Φ_eps eps) = fun w ↦ Complex.exp w + (eps : ℂ) * deriv Φ₁ w := by
      ext w
      have hw : HasDerivAt (Φ_eps eps)
          (Complex.exp w + (eps : ℂ) * (-Complex.exp w * (w - c₁))) w :=
        (Complex.hasDerivAt_exp w).add ((hΦ₁_d1 w).const_mul (eps : ℂ))
      rw [hw.deriv, (hΦ₁_d1 w).deriv]
    rw [hfun]
    have h : HasDerivAt (fun w ↦ Complex.exp w + (eps : ℂ) * deriv Φ₁ w)
        (Complex.exp z + (eps : ℂ) * (-Complex.exp z * (z - c₁) - Complex.exp z)) z :=
      (Complex.hasDerivAt_exp z).add (hΦ₁_d2.const_mul (eps : ℂ))
    rw [h.deriv, hΦ₁_d2.deriv]
  have hR_eq : R = fun eps : ℝ ↦
      (1 - (eps : ℂ)) * (Complex.exp z + (eps : ℂ) * deriv Φ₁ z) -
        (((‖Complex.exp z + (eps : ℂ) * Φ₁ z‖ ^ 2) ^ eps : ℝ) : ℂ) *
          (Complex.exp z + (eps : ℂ) * deriv (deriv Φ₁) z) := by
    ext eps; simp only [R, Φ_eps, hd1, hd2]
  have hR0 : R 0 = 0 := by rw [hR_eq]; simp
  refine ⟨hR0, ?_⟩
  rw [hR_eq]
  have h1 := firstOrder_expansion_lhs (Complex.exp z) (deriv Φ₁ z)
  have h2 := firstOrder_expansion_rhs (Complex.exp z) (Φ₁ z) (Complex.exp z)
    (deriv (deriv Φ₁) z) (Complex.exp_ne_zero z)
  have hnorm : ‖Complex.exp z‖ ^ 2 = 1 := (zerothOrder_exp_solves z η).2
  have hode := firstOrder_free_ode_solution c₁ c₂ z
  change deriv Φ₁ z - deriv (deriv Φ₁) z = Complex.exp z at hode
  refine (h1.sub h2).congr_deriv ?_
  rw [hnorm, Real.log_one, Complex.ofReal_zero]
  linear_combination hode

/-! ### General First-Order Perturbative PDE with Potential -/

/-- For a general potential $V(\vec{x})$ and zeroth-order solution $\Psi_0$ of the standard
undeformed Schrödinger equation ($\Psi_0(\vec{x}, t) \ne 0$), the $O(\epsilon^1)$ linearization of
`IsQSchrodingerProperSolution` holds at $(\vec{x}, t)$ if and only if $\Psi_1$ satisfies the
non-homogeneous linear PDE
$i\hbar \partial_t \Psi_1 + \frac{\hbar^2}{2m} \nabla^2 \Psi_1 - V(\vec{x}) \Psi_1 =
i\hbar (1 + \log(\Psi_0^* \Psi_0)) \partial_t \Psi_0$. -/
theorem firstOrder_potential_pde_iff {d : ℕ} (hbar m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {Ψ₀ Ψ₁ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hΨ₀_sol : Complex.I * (hbar : ℂ) * timeDeriv Ψ₀ x t +
        ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * spaceLaplacian (fun y ↦ Ψ₀ y t) x -
        (V x : ℂ) * Ψ₀ x t = 0)
    (hΨ₀_ne : Ψ₀ x t ≠ 0) :
    HasDerivAt
      (fun eps : ℝ ↦
        Complex.I * (1 - (eps : ℂ)) * (hbar : ℂ) *
            (timeDeriv Ψ₀ x t + (eps : ℂ) * timeDeriv Ψ₁ x t) +
          ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
            (((‖Ψ₀ x t + (eps : ℂ) * Ψ₁ x t‖ ^ 2) ^ eps : ℝ) : ℂ) *
            (spaceLaplacian (fun y ↦ Ψ₀ y t) x +
              (eps : ℂ) * spaceLaplacian (fun y ↦ Ψ₁ y t) x) -
          (V x : ℂ) * (((‖Ψ₀ x t + (eps : ℂ) * Ψ₁ x t‖ ^ 2) ^ eps : ℝ) : ℂ) *
            (Ψ₀ x t + (eps : ℂ) * Ψ₁ x t))
      0 0 ↔
    Complex.I * (hbar : ℂ) * timeDeriv Ψ₁ x t +
        ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * spaceLaplacian (fun y ↦ Ψ₁ y t) x -
        (V x : ℂ) * Ψ₁ x t =
      Complex.I * (hbar : ℂ) * (1 + (Real.log (‖Ψ₀ x t‖ ^ 2) : ℂ)) * timeDeriv Ψ₀ x t := by
  let L : ℝ → ℂ := fun eps ↦
    Complex.I * (1 - (eps : ℂ)) * (hbar : ℂ) *
        (timeDeriv Ψ₀ x t + (eps : ℂ) * timeDeriv Ψ₁ x t) +
      ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
        (((‖Ψ₀ x t + (eps : ℂ) * Ψ₁ x t‖ ^ 2) ^ eps : ℝ) : ℂ) *
        (spaceLaplacian (fun y ↦ Ψ₀ y t) x +
          (eps : ℂ) * spaceLaplacian (fun y ↦ Ψ₁ y t) x) -
      (V x : ℂ) * (((‖Ψ₀ x t + (eps : ℂ) * Ψ₁ x t‖ ^ 2) ^ eps : ℝ) : ℂ) *
        (Ψ₀ x t + (eps : ℂ) * Ψ₁ x t)
  have ht := (firstOrder_expansion_lhs (timeDeriv Ψ₀ x t) (timeDeriv Ψ₁ x t)).const_mul
    (Complex.I * (hbar : ℂ))
  have hl := (firstOrder_expansion_rhs (Ψ₀ x t) (Ψ₁ x t) (spaceLaplacian (fun y ↦ Ψ₀ y t) x)
    (spaceLaplacian (fun y ↦ Ψ₁ y t) x) hΨ₀_ne).const_mul ((hbar ^ 2 / (2 * m) : ℝ) : ℂ)
  have hv := (firstOrder_expansion_rhs (Ψ₀ x t) (Ψ₁ x t) (Ψ₀ x t) (Ψ₁ x t) hΨ₀_ne).const_mul
    (V x : ℂ)
  have hL : HasDerivAt L
      (Complex.I * (hbar : ℂ) * (timeDeriv Ψ₁ x t - timeDeriv Ψ₀ x t) +
        ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * (spaceLaplacian (fun y ↦ Ψ₁ y t) x +
          spaceLaplacian (fun y ↦ Ψ₀ y t) x * (Real.log (‖Ψ₀ x t‖ ^ 2) : ℂ)) -
        (V x : ℂ) * (Ψ₁ x t + Ψ₀ x t * (Real.log (‖Ψ₀ x t‖ ^ 2) : ℂ))) 0 := by
    refine ((ht.add hl).sub hv).congr_of_eventuallyEq (Eventually.of_forall fun eps ↦ ?_)
    change L eps = ((Complex.I * (hbar : ℂ) *
        ((1 - (eps : ℂ)) * (timeDeriv Ψ₀ x t + (eps : ℂ) * timeDeriv Ψ₁ x t)) +
      ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
        ((((‖Ψ₀ x t + (eps : ℂ) * Ψ₁ x t‖ ^ 2) ^ eps : ℝ) : ℂ) *
          (spaceLaplacian (fun y ↦ Ψ₀ y t) x + (eps : ℂ) * spaceLaplacian (fun y ↦ Ψ₁ y t) x))) -
      (V x : ℂ) * ((((‖Ψ₀ x t + (eps : ℂ) * Ψ₁ x t‖ ^ 2) ^ eps : ℝ) : ℂ) *
        (Ψ₀ x t + (eps : ℂ) * Ψ₁ x t)))
    simp only [L]; ring
  constructor
  · intro h0
    have heq := h0.unique hL
    linear_combination -heq - (Real.log (‖Ψ₀ x t‖ ^ 2) : ℂ) * hΨ₀_sol
  · intro hpde
    refine hL.congr_deriv ?_
    linear_combination hpde + (Real.log (‖Ψ₀ x t‖ ^ 2) : ℂ) * hΨ₀_sol

end Papers.arxiv_2602_11312
