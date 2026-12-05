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
# Deformed Calculus Limits, Gauge Invariance, and Probability Continuity

Formalizes Sections 2 and 3.1--3.3 of Rego-Monteiro and Curado (`arXiv:2602.11312v1`):
nonextensive derivative limits, Lagrangian identities and Euler--Lagrange equation, global and
local $U(1)$ gauge invariance, and the generalized probability continuity equation.

## Main declarations

- `Papers.arxiv_2602_11312.jacksonDeriv_tendsto_deriv`, `forwardDiff_tendsto_deriv`,
  `powerDeriv_tsallisExp_eigenfunction`, `powerDeriv_tendsto_deriv`, `powerGradient_tendsto_fderiv`.
- `Papers.arxiv_2602_11312.qSchrodingerLagrangian_eq_expanded`, `qSchrodingerLagrangian_one`,
  `qSchrodingerLagrangian_conj_sub`, `isQSchrodingerSolution_iff_proper`,
  `euler_lagrange_qSchrodinger`.
- `Papers.arxiv_2602_11312.qSchrodingerLagrangianExpanded_global_gauge_inv`,
  `covariantSpaceGrad_local_gauge_covariant`, `covariantSpaceGradConj_local_gauge_covariant`,
  `covariantTimeDeriv_local_gauge_covariant`, `gaugedQSchrodingerLagrangian_local_gauge_inv`.
- `Papers.arxiv_2602_11312.spaceDiv_smul_grad`, `timeDeriv_qProbDensity_eq`,
  `qContinuity_equation`.

## Source correspondence

- `RegoMonteiro_Curado-PLA.tex` (`arXiv:2602.11312v1`), Secs. 2--3.3.
-/

public section

namespace Papers.arxiv_2602_11312

open Complex Filter Topology PaperLib

/-! ### Nonextensive Derivative Operator Limits -/

/-- Jackson's $q$-derivative converges to the classical derivative as $q \to 1$ away from `0`. -/
theorem jacksonDeriv_tendsto_deriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f : 𝕜 → 𝕜} {x : 𝕜}
    (hx : x ≠ 0) (hf : DifferentiableAt 𝕜 f x) :
    Tendsto (fun q ↦ QCalculus.qDeriv q f x) (𝓝[≠] 1) (𝓝 (deriv f x)) :=
  QCalculus.tendsto_qDeriv_one hx hf

/-- The forward difference quotient converges to the classical derivative as $h \to 0$. -/
theorem forwardDiff_tendsto_deriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f : 𝕜 → 𝕜} {x : 𝕜}
    (hf : DifferentiableAt 𝕜 f x) :
    Tendsto (fun h : 𝕜 ↦ (f (x + h) - f x) / h) (𝓝[≠] 0) (𝓝 (deriv f x)) :=
  QCalculus.tendsto_forwardDiff_zero hf

/-- The Tsallis $q$-exponential is an eigenfunction of $\mathbb{D}^{(q)}_x$ with eigenvalue $1$. -/
theorem powerDeriv_tsallisExp_eigenfunction {q x : ℝ} (hq : q ≠ 0) (hx : 0 < 1 + (q - 1) * x) :
    QCalculus.powerDeriv q (InformationTheory.tsallisExp q) x =
      InformationTheory.tsallisExp q x :=
  QCalculus.powerDeriv_tsallisExp hq hx

/-- The nonlinear power-law derivative $\mathbb{D}^{(q)}_x f(x)$ converges to $f'(x)$ as
$q \to 1$. -/
theorem powerDeriv_tendsto_deriv {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) (hfx : 0 < f x) :
    Tendsto (fun q ↦ QCalculus.powerDeriv q f x) (𝓝 1) (𝓝 (deriv f x)) :=
  QCalculus.tendsto_powerDeriv_one hf hfx

/-- The Tsallis $q$-exponential $e_q(x)$ converges to $\exp(x)$ as $q \to 1$. -/
theorem tsallisExp_tendsto_exp (x : ℝ) :
    Tendsto (fun q ↦ InformationTheory.tsallisExp q x) (𝓝 1) (𝓝 (Real.exp x)) :=
  InformationTheory.tendsto_tsallisExp_one x

/-- At $q = 1$, each component of $\vec{\nabla}^{(q)} f(x)$ agrees with the partial derivative
along `spaceBasis d i`. -/
theorem powerGradient_one_eq_spaceBasis_fderiv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    QCalculus.powerGradient d 1 f x i = fderiv ℝ f x (spaceBasis d i) := by
  rw [spaceBasis_def]; exact QCalculus.powerGradient_one_eq_fderiv hf i

/-- As $q \to 1$, each component of $\vec{\nabla}^{(q)} f(x)$ converges to the partial derivative
along `spaceBasis d i`. -/
theorem powerGradient_tendsto_fderiv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hfx : 0 < f x) (i : Fin d) :
    Tendsto (fun q ↦ QCalculus.powerGradient d q f x i) (𝓝 1)
      (𝓝 (fderiv ℝ f x (spaceBasis d i))) := by
  rw [spaceBasis_def]; exact QCalculus.tendsto_powerGradient_one hf hfx i

/-! ### Private Principal-Branch & Calculus Helpers -/

private lemma star_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    star z ∈ Complex.slitPlane := by rw [Complex.mem_slitPlane_iff] at hz ⊢; simpa using hz

private lemma arg_ne_pi_of_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z.arg ≠ Real.pi := by
  rw [ne_eq, Complex.arg_eq_pi_iff]; rw [Complex.mem_slitPlane_iff] at hz
  rintro ⟨hre, him⟩; rcases hz with h | h <;> [linarith; exact h him]

private lemma star_cpow_ofReal {z : ℂ} (hz : z ∈ Complex.slitPlane) (r : ℝ) :
    star (z ^ (r : ℂ)) = (star z) ^ (r : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hz),
    Complex.cpow_def_of_ne_zero (star_ne_zero.mpr (Complex.slitPlane_ne_zero hz))]
  change (starRingEnd ℂ) (Complex.exp (Complex.log z * (r : ℂ))) =
    Complex.exp (Complex.log ((starRingEnd ℂ) z) * (r : ℂ))
  rw [← Complex.exp_conj, map_mul, Complex.log_conj z (arg_ne_pi_of_mem_slitPlane hz),
    Complex.conj_ofReal]

private lemma cpow_mul_star_cpow {z : ℂ} (hz : z ∈ Complex.slitPlane) (r : ℝ) :
    z ^ (r : ℂ) * (star z) ^ (r : ℂ) = (((‖z‖ ^ 2) ^ r : ℝ) : ℂ) := by
  have hz0 := Complex.slitPlane_ne_zero hz
  rw [← star_cpow_ofReal hz r, Complex.cpow_def_of_ne_zero hz0,
    Real.rpow_def_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hz0))]
  change Complex.exp (Complex.log z * (r : ℂ)) *
      (starRingEnd ℂ) (Complex.exp (Complex.log z * (r : ℂ))) =
    ((Real.exp (Real.log (‖z‖ ^ 2) * r) : ℝ) : ℂ)
  rw [← Complex.exp_conj, ← Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_mul,
    Real.log_pow, Nat.cast_ofNat]; congr 1
  have hsum : Complex.log z + (starRingEnd ℂ) (Complex.log z) = ((2 * Real.log ‖z‖ : ℝ) : ℂ) := by
    rw [← Complex.log_re]; apply Complex.ext <;> simp [two_mul]
  rw [map_mul, Complex.conj_ofReal, ← add_mul, hsum]

private lemma hasDerivAt_cpow_ofReal {f : ℝ → ℂ} {t : ℝ} (hf : DifferentiableAt ℝ f t)
    (hft : f t ∈ Complex.slitPlane) (r : ℝ) :
    HasDerivAt (fun s ↦ (f s) ^ (r : ℂ)) ((r : ℂ) * (f t) ^ ((r : ℂ) - 1) * deriv f t) t := by
  simpa [Function.comp_def] using
    HasDerivAt.comp t (HasDerivAt.cpow_const (hasDerivAt_id (f t)) hft) hf.hasDerivAt

private lemma deriv_star_apply {f : ℝ → ℂ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    deriv (fun s ↦ star (f s)) t = star (deriv f t) :=
  ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv

private lemma spacePartial_const_mul {d : ℕ} (i : Fin d) (c : ℂ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    spacePartial i (fun y ↦ c * ψ y) x = c * spacePartial i ψ x := by
  rw [spacePartial_def, spacePartial_def]
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hψ : DifferentiableAt ℝ ψ x
    · rw [(hψ.hasFDerivAt.const_mul c).fderiv, smul_apply, smul_eq_mul]
    · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ c * ψ y) x := fun hd ↦ hψ <| by
        simpa [hc] using hd.const_mul c⁻¹
      rw [fderiv_zero_of_not_differentiableAt hψ, fderiv_zero_of_not_differentiableAt hnot]; simp

private lemma spacePartial_mul {d : ℕ} (i : Fin d) {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    spacePartial i (fun y ↦ φ y * ψ y) x =
      spacePartial i φ x * ψ x + φ x * spacePartial i ψ x := by
  rw [spacePartial_def, spacePartial_def, spacePartial_def]
  have hm := HasFDerivAt.mul hφ.hasFDerivAt hψ.hasFDerivAt
  change (fderiv ℝ (φ * ψ) x) (spaceBasis d i) = _; rw [hm.fderiv]; simp [mul_comm, add_comm]

private lemma spacePartial_sub {d : ℕ} (i : Fin d) {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    spacePartial i (fun y ↦ φ y - ψ y) x = spacePartial i φ x - spacePartial i ψ x := by
  rw [spacePartial_def, spacePartial_def, spacePartial_def]
  have hs := HasFDerivAt.sub hφ.hasFDerivAt hψ.hasFDerivAt
  change (fderiv ℝ (φ - ψ) x) (spaceBasis d i) = _; rw [hs.fderiv, sub_apply]

private lemma fderiv_star_differentiableAt {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hψ : DifferentiableAt ℝ (fderiv ℝ ψ) x) :
    DifferentiableAt ℝ (fderiv ℝ (fun y ↦ star (ψ y))) x := by
  have heq : fderiv ℝ (fun y ↦ star (ψ y)) = fun y ↦ (ContinuousLinearMap.compL ℝ
      (EuclideanSpace ℝ (Fin d)) ℂ ℂ (Complex.conjCLE : ℂ →L[ℝ] ℂ)) (fderiv ℝ ψ y) := by
    ext y v
    by_cases hy : DifferentiableAt ℝ ψ y
    · change (fderiv ℝ ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ ψ) y) v = _
      rw [((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp y hy.hasFDerivAt).fderiv]; rfl
    · have hnot : ¬ DifferentiableAt ℝ ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ ψ) y := fun hd ↦ hy <| by
        simpa [Function.comp_def] using (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp y hd
      change (fderiv ℝ ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ ψ) y) v = _
      rw [fderiv_zero_of_not_differentiableAt hy, fderiv_zero_of_not_differentiableAt hnot]; simp
  rw [heq]; exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) ℂ ℂ
    (Complex.conjCLE : ℂ →L[ℝ] ℂ)).differentiableAt.comp x hψ

private lemma spacePartial_differentiableAt {d : ℕ} (i : Fin d)
    {ψ : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hψ : DifferentiableAt ℝ (fderiv ℝ ψ) x) : DifferentiableAt ℝ (spacePartial i ψ) x := by
  rw [show spacePartial i ψ = fun y ↦ fderiv ℝ ψ y (spaceBasis d i) from
    funext (spacePartial_def i ψ)]
  exact (ContinuousLinearMap.apply ℝ ℂ (spaceBasis d i)).differentiableAt.comp x hψ

private lemma star_spaceLaplacian {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hψ : DifferentiableAt ℝ (fderiv ℝ ψ) x) :
    star (spaceLaplacian ψ x) = spaceLaplacian (fun y ↦ star (ψ y)) x := by
  rw [spaceLaplacian_eq_sum_spacePartial hψ,
    spaceLaplacian_eq_sum_spacePartial (fderiv_star_differentiableAt hψ), star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun y ↦ spacePartial i (fun z ↦ star (ψ z)) y) =
    fun y ↦ star (spacePartial i ψ y) from funext (spacePartial_conj i ψ), spacePartial_conj]

private lemma star_exp_I_mul_ofReal (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := by
  change (starRingEnd ℂ) (Complex.exp (Complex.I * (r : ℂ))) = _
  rw [← Complex.exp_conj]; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

/-! ### Deformed Lagrangian and Schrödinger Equation -/

/-- The deformed Lagrangian density in power-derivative form equals its expanded form. -/
theorem qSchrodingerLagrangian_eq_expanded {d : ℕ} (hbar m q : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    qSchrodingerLagrangian hbar m q V Ψ x t = qSchrodingerLagrangianExpanded hbar m q V Ψ x t := by
  rw [qSchrodingerLagrangian_def, qSchrodingerLagrangianExpanded_def, QCalculus.cpowerDeriv_def]
  ring

/-- At $q = 1$, the deformed Lagrangian reduces to the standard Schrödinger Lagrangian. -/
theorem qSchrodingerLagrangian_one {d : ℕ} (hbar m : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    qSchrodingerLagrangian hbar m 1 V Ψ x t =
      Complex.I * (hbar : ℂ) * star (Ψ x t) * timeDeriv Ψ x t -
        ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
          vecDot (spaceGrad (fun y ↦ star (Ψ y t)) x) (spaceGrad (fun y ↦ Ψ y t) x) -
        (V x : ℂ) * (star (Ψ x t) * Ψ x t) := by
  rw [qSchrodingerLagrangian_def, timeDeriv_def]; simp

/-- For real parameters and potential, the deformed Lagrangian is real up to a total time
derivative. -/
theorem qSchrodingerLagrangian_conj_sub {d : ℕ} (hbar m q : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) {Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hΨ : DifferentiableAt ℝ (fun s ↦ Ψ x s) t) (hslit : Ψ x t ∈ Complex.slitPlane) :
    qSchrodingerLagrangianExpanded hbar m q V Ψ x t -
        star (qSchrodingerLagrangianExpanded hbar m q V Ψ x t) =
      (Complex.I * (hbar : ℂ) / (q : ℂ)) *
        deriv (fun s ↦ star (Ψ x s) ^ (q : ℂ) * (Ψ x s) ^ (q : ℂ)) t := by
  have hstar_slit := star_mem_slitPlane hslit
  have hd1 := (hasDerivAt_cpow_ofReal hΨ hslit q).differentiableAt
  have hd2 := (hasDerivAt_cpow_ofReal ((Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp t hΨ)
    hstar_slit q).differentiableAt
  have hev : (fun s ↦ star ((Ψ x s) ^ (q : ℂ))) =ᶠ[𝓝 t] fun s ↦ (star (Ψ x s)) ^ (q : ℂ) :=
    Filter.Eventually.mono
      (hΨ.continuousAt.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hslit))
      fun _ hs ↦ star_cpow_ofReal hs q
  have hderiv_conj : star (deriv (fun s ↦ (Ψ x s) ^ (q : ℂ)) t) =
      deriv (fun s ↦ (star (Ψ x s)) ^ (q : ℂ)) t := by
    rw [← deriv_star_apply hd1, Filter.EventuallyEq.deriv_eq hev]
  have hdot_conj :
      star (vecDot (spaceGrad (fun y ↦ star (Ψ y t)) x) (spaceGrad (fun y ↦ Ψ y t) x)) =
        vecDot (spaceGrad (fun y ↦ star (Ψ y t)) x) (spaceGrad (fun y ↦ Ψ y t) x) := by
    simp only [vecDot_def, spaceGrad_apply, star_sum, star_mul, spacePartial_conj, star_star]
  have hmul_deriv : deriv (fun s ↦ star (Ψ x s) ^ (q : ℂ) * (Ψ x s) ^ (q : ℂ)) t =
      deriv (fun s ↦ star (Ψ x s) ^ (q : ℂ)) t * (Ψ x t) ^ (q : ℂ) +
        star (Ψ x t) ^ (q : ℂ) * deriv (fun s ↦ (Ψ x s) ^ (q : ℂ)) t := deriv_mul hd2 hd1
  rw [qSchrodingerLagrangianExpanded_def, star_sub, star_sub, star_mul, star_mul, star_div₀,
    star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal,
    ← Complex.star_def, star_cpow_ofReal hstar_slit q, star_star, hderiv_conj, star_mul,
    Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hdot_conj, star_mul,
    Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_mul, star_star, hmul_deriv]
  ring

/-- Along principal-branch differentiable wavefunctions, the power-derivative form of the
nonlinear $q$-deformed Schrödinger equation is equivalent to its modulus-factor form. -/
theorem isQSchrodingerSolution_iff_proper {d : ℕ} (hbar m q : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) {Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    (hΨ : ∀ x t, DifferentiableAt ℝ (fun s ↦ Ψ x s) t)
    (hslit : ∀ x t, Ψ x t ∈ Complex.slitPlane) :
    IsQSchrodingerSolution hbar m q V Ψ ↔ IsQSchrodingerProperSolution hbar m q V Ψ := by
  rw [isQSchrodingerSolution_def, isQSchrodingerProperSolution_def]
  refine forall₂_congr fun x t ↦ ?_
  have hz := hslit x t; have hz0 := Complex.slitPlane_ne_zero hz
  have hpow0 : (Ψ x t) ^ ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz0)
  have hdt : deriv (fun s ↦ (Ψ x s) ^ (q : ℂ)) t =
      (q : ℂ) * (Ψ x t) ^ ((q : ℂ) - 1) * timeDeriv Ψ x t := by
    rw [timeDeriv_def, (hasDerivAt_cpow_ofReal (hΨ x t) hz q).deriv]
  have hcancel : (Ψ x t) ^ ((1 - q : ℝ) : ℂ) * (Ψ x t) ^ ((q : ℂ) - 1) = 1 := by
    rw [← Complex.cpow_add _ _ hz0, show ((1 - q : ℝ) : ℂ) + ((q : ℂ) - 1) = 0 by push_cast; ring,
      Complex.cpow_zero]
  have hmod : (Ψ x t) ^ ((1 - q : ℝ) : ℂ) * (star (Ψ x t)) ^ ((1 - q : ℝ) : ℂ) =
      (qModulusFactor q Ψ x t : ℂ) := by
    rw [qModulusFactor_def, cpow_mul_star_cpow hz (1 - q)]
  set p := (Ψ x t) ^ ((1 - q : ℝ) : ℂ); set ps := star (Ψ x t) ^ ((1 - q : ℝ) : ℂ)
  set c : ℂ := ((hbar ^ 2 / (2 * m) : ℝ) : ℂ); set lap := spaceLaplacian (fun y ↦ Ψ y t) x
  have hscale : p * (Complex.I * (hbar : ℂ) * deriv (fun s ↦ (Ψ x s) ^ (q : ℂ)) t +
        c * ps * lap - (V x : ℂ) * ps * Ψ x t) =
      Complex.I * (q : ℂ) * (hbar : ℂ) * timeDeriv Ψ x t +
        c * (qModulusFactor q Ψ x t : ℂ) * lap -
        (V x : ℂ) * (qModulusFactor q Ψ x t : ℂ) * Ψ x t := by
    rw [hdt]; linear_combination (Complex.I * (q : ℂ) * (hbar : ℂ) * timeDeriv Ψ x t) * hcancel +
      (c * lap - (V x : ℂ) * Ψ x t) * hmod
  rw [← hscale, mul_eq_zero, or_iff_right hpow0]

/-- Multiplying the Euler--Lagrange equation with respect to $\Psi^*$ by $\Psi^{*(1-q)}$ yields
the nonlinear $q$-deformed Schrödinger equation. -/
theorem euler_lagrange_qSchrodinger {d : ℕ} (hbar m q : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) {Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    (hslit : ∀ x t, Ψ x t ∈ Complex.slitPlane)
    (hel : ∀ x t,
      Complex.I * (hbar : ℂ) * (star (Ψ x t) ^ ((q : ℂ) - 1)) *
          deriv (fun s ↦ (Ψ x s) ^ (q : ℂ)) t +
        ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * spaceLaplacian (fun y ↦ Ψ y t) x -
        (V x : ℂ) * Ψ x t = 0) :
    IsQSchrodingerSolution hbar m q V Ψ := by
  rw [isQSchrodingerSolution_def]; intro x t
  have hsz0 := star_ne_zero.mpr (Complex.slitPlane_ne_zero (hslit x t))
  have hcancel : star (Ψ x t) ^ ((1 - q : ℝ) : ℂ) * star (Ψ x t) ^ ((q : ℂ) - 1) = 1 := by
    rw [← Complex.cpow_add _ _ hsz0,
      show ((1 - q : ℝ) : ℂ) + ((q : ℂ) - 1) = 0 by push_cast; ring, Complex.cpow_zero]
  have hmul := congrArg (fun w ↦ star (Ψ x t) ^ ((1 - q : ℝ) : ℂ) * w) (hel x t)
  simp only [mul_zero] at hmul
  linear_combination hmul - (Complex.I * (hbar : ℂ) * deriv (fun s ↦ (Ψ x s) ^ (q : ℂ)) t) * hcancel

/-! ### Global and Local $U(1)$ Gauge Invariance -/

/-- The deformed Lagrangian is invariant under global $U(1)$ phase rotations
$\Psi' = e^{i e \theta} \Psi$ within the principal branch. -/
theorem qSchrodingerLagrangianExpanded_global_gauge_inv {d : ℕ} (hbar m e q θ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) {Ψ Ψ' : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hΨ' : ∀ y s, Ψ' y s = Complex.exp (Complex.I * (e : ℂ) * (θ : ℂ)) * Ψ y s)
    (hpow' : ∀ s, (Ψ' x s) ^ (q : ℂ) =
      Complex.exp (Complex.I * (e : ℂ) * (q : ℂ) * (θ : ℂ)) * (Ψ x s) ^ (q : ℂ))
    (hslit : Ψ x t ∈ Complex.slitPlane) (hslit' : Ψ' x t ∈ Complex.slitPlane) :
    qSchrodingerLagrangianExpanded hbar m q V Ψ' x t =
      qSchrodingerLagrangianExpanded hbar m q V Ψ x t := by
  set α := Complex.exp (Complex.I * (e : ℂ) * (θ : ℂ))
  set β := Complex.exp (Complex.I * (e : ℂ) * (q : ℂ) * (θ : ℂ))
  have hα : star α * α = 1 := by
    rw [show α = Complex.exp (Complex.I * ((e * θ : ℝ) : ℂ)) by simp [α, mul_assoc],
      star_exp_I_mul_ofReal, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hβ : star β * β = 1 := by
    rw [show β = Complex.exp (Complex.I * ((e * q * θ : ℝ) : ℂ)) by
      simp only [β, Complex.ofReal_mul]; ring_nf, star_exp_I_mul_ofReal, ← Complex.exp_add]
    ring_nf; exact Complex.exp_zero
  have hstar_pow : star (Ψ' x t) ^ (q : ℂ) = star β * (star (Ψ x t) ^ (q : ℂ)) := by
    rw [← star_cpow_ofReal hslit' q, hpow' t, star_mul, star_cpow_ofReal hslit q]; ring
  have hdt : deriv (fun s ↦ (Ψ' x s) ^ (q : ℂ)) t = β * deriv (fun s ↦ (Ψ x s) ^ (q : ℂ)) t := by
    rw [show (fun s ↦ (Ψ' x s) ^ (q : ℂ)) = fun s ↦ β * (Ψ x s) ^ (q : ℂ) from funext hpow',
      deriv_const_mul_field]
  have hdot :
      vecDot (spaceGrad (fun y ↦ star (Ψ' y t)) x) (spaceGrad (fun y ↦ Ψ' y t) x) =
        vecDot (spaceGrad (fun y ↦ star (Ψ y t)) x) (spaceGrad (fun y ↦ Ψ y t) x) := by
    simp only [vecDot_def, spaceGrad_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun y ↦ star (Ψ' y t)) = fun y ↦ star α * star (Ψ y t) by
        ext y; rw [hΨ' y t, star_mul]; ring,
      show (fun y ↦ Ψ' y t) = fun y ↦ α * Ψ y t from funext fun y ↦ hΨ' y t,
      spacePartial_const_mul, spacePartial_const_mul]
    linear_combination
      (spacePartial i (fun y ↦ star (Ψ y t)) x * spacePartial i (fun y ↦ Ψ y t) x) * hα
  rw [qSchrodingerLagrangianExpanded_def, qSchrodingerLagrangianExpanded_def, hstar_pow, hdt,
    hdot, hΨ' x t, star_mul]
  linear_combination ((Complex.I * (hbar : ℂ) / (q : ℂ)) * (star (Ψ x t) ^ (q : ℂ)) *
      deriv (fun s ↦ (Ψ x s) ^ (q : ℂ)) t) * hβ - ((V x : ℂ) * (star (Ψ x t) * Ψ x t)) * hα

/-- Under local $U(1)$ transformations $\Psi' = e^{i e \theta} \Psi$ and
$\vec{A}' = \vec{A} + \vec{\nabla}\theta$, the spatial covariant derivative transforms
covariantly as $\vec{\mathcal{D}}'\Psi' = e^{i e \theta} \vec{\mathcal{D}}\Psi$. -/
theorem covariantSpaceGrad_local_gauge_covariant {d : ℕ} (e : ℝ)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {A A' : EuclideanSpace ℝ (Fin d) → ℝ → Fin d → ℝ}
    {Ψ Ψ' : EuclideanSpace ℝ (Fin d) → ℝ → ℂ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (i : Fin d)
    (hΨ' : ∀ y, Ψ' y t = Complex.exp (Complex.I * (e : ℂ) * (θ y t : ℂ)) * Ψ y t)
    (hA' : A' x t i = A x t i + fderiv ℝ (fun z ↦ θ z t) x (spaceBasis d i))
    (hθ : DifferentiableAt ℝ (fun y ↦ θ y t) x) (hΨ : DifferentiableAt ℝ (fun y ↦ Ψ y t) x) :
    covariantSpaceGrad e A' (fun y ↦ Ψ' y t) x t i =
      Complex.exp (Complex.I * (e : ℂ) * (θ x t : ℂ)) *
        covariantSpaceGrad e A (fun y ↦ Ψ y t) x t i := by
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ Complex.exp (Complex.I * (e : ℂ) * (θ y t : ℂ))
  have hg : HasFDerivAt g
      (g x • ((Complex.I * (e : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ (fun z ↦ θ z t) x)))) x :=
    (Complex.hasDerivAt_exp (Complex.I * (e : ℂ) * (θ x t : ℂ))).comp_hasFDerivAt x
      ((Complex.ofRealCLM.hasFDerivAt.comp x hθ.hasFDerivAt).const_mul (Complex.I * (e : ℂ)))
  rw [covariantSpaceGrad_def, covariantSpaceGrad_def, show (fun y ↦ Ψ' y t) = fun y ↦ g y * Ψ y t
      from funext hΨ', spacePartial_mul i hg.differentiableAt hΨ, spacePartial_def, hg.fderiv,
    hΨ' x, hA']
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
    Complex.ofReal_add, g]; ring

/-- Conjugate spatial covariant derivative transforms covariantly as
$(\vec{\nabla} + i e \vec{A}')\Psi'^* = e^{-i e \theta} (\vec{\nabla} + i e \vec{A})\Psi^*$. -/
theorem covariantSpaceGradConj_local_gauge_covariant {d : ℕ} (e : ℝ)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {A A' : EuclideanSpace ℝ (Fin d) → ℝ → Fin d → ℝ}
    {Ψ Ψ' : EuclideanSpace ℝ (Fin d) → ℝ → ℂ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (i : Fin d)
    (hΨ' : ∀ y, Ψ' y t = Complex.exp (Complex.I * (e : ℂ) * (θ y t : ℂ)) * Ψ y t)
    (hA' : A' x t i = A x t i + fderiv ℝ (fun z ↦ θ z t) x (spaceBasis d i))
    (hθ : DifferentiableAt ℝ (fun y ↦ θ y t) x) (hΨ : DifferentiableAt ℝ (fun y ↦ Ψ y t) x) :
    covariantSpaceGradConj e A' (fun y ↦ Ψ' y t) x t i =
      Complex.exp (-Complex.I * (e : ℂ) * (θ x t : ℂ)) *
        covariantSpaceGradConj e A (fun y ↦ Ψ y t) x t i := by
  have hconj_eq : ∀ (B : EuclideanSpace ℝ (Fin d) → ℝ → Fin d → ℝ)
      (ψ : EuclideanSpace ℝ (Fin d) → ℂ),
      covariantSpaceGradConj e B ψ x t i = star (covariantSpaceGrad e B ψ x t i) := fun B ψ ↦ by
    rw [covariantSpaceGradConj_def, covariantSpaceGrad_def, spacePartial_conj]
    simp only [star_sub, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [hconj_eq, hconj_eq, covariantSpaceGrad_local_gauge_covariant e i hΨ' hA' hθ hΨ, star_mul,
    mul_comm, show Complex.I * (e : ℂ) * (θ x t : ℂ) = Complex.I * ((e * θ x t : ℝ) : ℂ) by
      push_cast; ring,
    show -Complex.I * (e : ℂ) * (θ x t : ℂ) = -Complex.I * ((e * θ x t : ℝ) : ℂ) by
      push_cast; ring, star_exp_I_mul_ofReal]

/-- Under local $U(1)$ transformations $A_t' = A_t - \partial_t \theta$ and
$\Psi'^q = e^{i e q \theta} \Psi^q$, the temporal covariant derivative transforms covariantly as
$\mathcal{D}_t'(\Psi'^q) = e^{i e q \theta} \mathcal{D}_t(\Psi^q)$. -/
theorem covariantTimeDeriv_local_gauge_covariant {d : ℕ} (e q : ℝ)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {At At' : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Ψ Ψ' : EuclideanSpace ℝ (Fin d) → ℝ → ℂ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hAt' : At' x t = At x t - deriv (fun s ↦ θ x s) t)
    (hpow' : ∀ s, (Ψ' x s) ^ (q : ℂ) =
      Complex.exp (Complex.I * (e : ℂ) * (q : ℂ) * (θ x s : ℂ)) * (Ψ x s) ^ (q : ℂ))
    (hθ : DifferentiableAt ℝ (fun s ↦ θ x s) t)
    (hΨq : DifferentiableAt ℝ (fun s ↦ (Ψ x s) ^ (q : ℂ)) t) :
    covariantTimeDeriv e q At' Ψ' x t =
      Complex.exp (Complex.I * (e : ℂ) * (q : ℂ) * (θ x t : ℂ)) *
        covariantTimeDeriv e q At Ψ x t := by
  let β : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (e : ℂ) * (q : ℂ) * (θ x s : ℂ))
  have hθC : HasDerivAt (fun s ↦ (θ x s : ℂ)) ((deriv (fun s ↦ θ x s) t : ℝ) : ℂ) t := by
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hθ.hasDerivAt
  have hβ : HasDerivAt β
      (β t * (Complex.I * (e : ℂ) * (q : ℂ) * ((deriv (fun s ↦ θ x s) t : ℝ) : ℂ))) t :=
    (Complex.hasDerivAt_exp (Complex.I * (e : ℂ) * (q : ℂ) * (θ x t : ℂ))).comp t
      (hθC.const_mul (Complex.I * (e : ℂ) * (q : ℂ)))
  rw [covariantTimeDeriv_def, covariantTimeDeriv_def,
    show (fun s ↦ (Ψ' x s) ^ (q : ℂ)) = β * fun s ↦ (Ψ x s) ^ (q : ℂ) from funext hpow',
    deriv_mul hβ.differentiableAt hΨq, hβ.deriv, hpow' t, hAt']
  simp only [Complex.ofReal_sub, β]; ring

/-- The electromagnetically coupled $q$-deformed Schrödinger Lagrangian is invariant under local
$U(1)$ gauge transformations. -/
theorem gaugedQSchrodingerLagrangian_local_gauge_inv {d : ℕ} (hbar m e q : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) {θ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {A A' : EuclideanSpace ℝ (Fin d) → ℝ → Fin d → ℝ}
    {At At' : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Ψ Ψ' : EuclideanSpace ℝ (Fin d) → ℝ → ℂ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hΨ' : ∀ y, Ψ' y t = Complex.exp (Complex.I * (e : ℂ) * (θ y t : ℂ)) * Ψ y t)
    (hpow' : ∀ s, (Ψ' x s) ^ (q : ℂ) =
      Complex.exp (Complex.I * (e : ℂ) * (q : ℂ) * (θ x s : ℂ)) * (Ψ x s) ^ (q : ℂ))
    (hA' : ∀ i, A' x t i = A x t i + fderiv ℝ (fun z ↦ θ z t) x (spaceBasis d i))
    (hAt' : At' x t = At x t - deriv (fun s ↦ θ x s) t)
    (hθx : DifferentiableAt ℝ (fun y ↦ θ y t) x) (hθt : DifferentiableAt ℝ (fun s ↦ θ x s) t)
    (hΨx : DifferentiableAt ℝ (fun y ↦ Ψ y t) x) (hΨt : DifferentiableAt ℝ (fun s ↦ Ψ x s) t)
    (hslit : Ψ x t ∈ Complex.slitPlane) (hslit' : Ψ' x t ∈ Complex.slitPlane) :
    gaugedQSchrodingerLagrangian hbar m e q V A' At' Ψ' x t =
      gaugedQSchrodingerLagrangian hbar m e q V A At Ψ x t := by
  have hΨq := (hasDerivAt_cpow_ofReal hΨt hslit q).differentiableAt
  have hphase1 : Complex.exp (-Complex.I * (e : ℂ) * (θ x t : ℂ)) *
      Complex.exp (Complex.I * (e : ℂ) * (θ x t : ℂ)) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hphaseq : Complex.exp (-Complex.I * (e : ℂ) * (q : ℂ) * (θ x t : ℂ)) *
      Complex.exp (Complex.I * (e : ℂ) * (q : ℂ) * (θ x t : ℂ)) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hstar_pow : star (Ψ' x t) ^ (q : ℂ) =
      Complex.exp (-Complex.I * (e : ℂ) * (q : ℂ) * (θ x t : ℂ)) * (star (Ψ x t) ^ (q : ℂ)) := by
    rw [← star_cpow_ofReal hslit' q, hpow' t, star_mul, star_cpow_ofReal hslit q, mul_comm,
      show Complex.I * (e : ℂ) * (q : ℂ) * (θ x t : ℂ) = Complex.I * ((e * q * θ x t : ℝ) : ℂ)
        by push_cast; ring,
      show -Complex.I * (e : ℂ) * (q : ℂ) * (θ x t : ℂ) = -Complex.I * ((e * q * θ x t : ℝ) : ℂ)
        by push_cast; ring, star_exp_I_mul_ofReal]
  have hstar_base : star (Ψ' x t) =
      Complex.exp (-Complex.I * (e : ℂ) * (θ x t : ℂ)) * star (Ψ x t) := by
    rw [hΨ' x, star_mul, mul_comm,
      show Complex.I * (e : ℂ) * (θ x t : ℂ) = Complex.I * ((e * θ x t : ℝ) : ℂ) by
        push_cast; ring,
      show -Complex.I * (e : ℂ) * (θ x t : ℂ) = -Complex.I * ((e * θ x t : ℝ) : ℂ) by
        push_cast; ring, star_exp_I_mul_ofReal]
  have hdot :
      vecDot (covariantSpaceGradConj e A' (fun y ↦ Ψ' y t) x t)
          (covariantSpaceGrad e A' (fun y ↦ Ψ' y t) x t) =
        vecDot (covariantSpaceGradConj e A (fun y ↦ Ψ y t) x t)
          (covariantSpaceGrad e A (fun y ↦ Ψ y t) x t) := by
    simp only [vecDot_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [covariantSpaceGradConj_local_gauge_covariant e i hΨ' (hA' i) hθx hΨx,
      covariantSpaceGrad_local_gauge_covariant e i hΨ' (hA' i) hθx hΨx]
    linear_combination (covariantSpaceGradConj e A (fun y ↦ Ψ y t) x t i *
      covariantSpaceGrad e A (fun y ↦ Ψ y t) x t i) * hphase1
  rw [gaugedQSchrodingerLagrangian_def, gaugedQSchrodingerLagrangian_def, hstar_pow,
    covariantTimeDeriv_local_gauge_covariant e q hAt' hpow' hθt hΨq, hdot, hstar_base, hΨ' x]
  linear_combination ((Complex.I * (hbar : ℂ) / (q : ℂ)) * (star (Ψ x t) ^ (q : ℂ)) *
      covariantTimeDeriv e q At Ψ x t) * hphaseq - ((V x : ℂ) * (star (Ψ x t) * Ψ x t)) * hphase1

/-! ### Generalized Equation of Continuity -/

/-- Divergence product rule $\vec{\nabla} \cdot (\varphi \vec{\nabla} \chi) =
\vec{\nabla}\varphi \cdot \vec{\nabla}\chi + \varphi \nabla^2 \chi$. -/
theorem spaceDiv_smul_grad {d : ℕ} {φ χ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x)
    (hχ : DifferentiableAt ℝ (fderiv ℝ χ) x) :
    spaceDiv (fun y i ↦ φ y * spacePartial i χ y) x =
      vecDot (spaceGrad φ x) (spaceGrad χ x) + φ x * spaceLaplacian χ x := by
  rw [spaceDiv_def, vecDot_def, spaceLaplacian_eq_sum_spacePartial hχ, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spacePartial_mul i hφ (spacePartial_differentiableAt i hχ), spaceGrad_apply, spaceGrad_apply]

/-- Time derivative of the generalized probability density $\rho = (\Psi^* \Psi)^q$ along a
solution of the nonlinear $q$-deformed Schrödinger equation. -/
theorem timeDeriv_qProbDensity_eq {d : ℕ} (hbar m q : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) {Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hsol : IsQSchrodingerSolution hbar m q V Ψ)
    (hΨt : ∀ x' t', DifferentiableAt ℝ (fun s ↦ Ψ x' s) t')
    (hΨx : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ Ψ y t)) x)
    (hslit : ∀ x' t', Ψ x' t' ∈ Complex.slitPlane) :
    Complex.I * (hbar : ℂ) * (deriv (fun s ↦ qProbDensity q Ψ x s) t : ℂ) =
      ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
        (Ψ x t * spaceLaplacian (fun y ↦ star (Ψ y t)) x -
          star (Ψ x t) * spaceLaplacian (fun y ↦ Ψ y t) x) := by
  have hproper := (isQSchrodingerSolution_iff_proper hbar m q V hΨt hslit).mp hsol
  rw [isQSchrodingerProperSolution_def] at hproper
  let u : ℝ → ℝ := fun s ↦ ‖Ψ x s‖ ^ 2
  have hu_pos : 0 < u t := sq_pos_of_pos (norm_pos_iff.mpr (Complex.slitPlane_ne_zero (hslit x t)))
  have huC : ∀ s, (u s : ℂ) = star (Ψ x s) * Ψ x s := fun s ↦ by
    apply Complex.ext
    · simp only [u, Complex.ofReal_re, Complex.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, ← sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    · simp only [Complex.ofReal_im, Complex.star_def, Complex.mul_im, Complex.conj_re,
        Complex.conj_im]; ring
  have hstar_t : DifferentiableAt ℝ (fun s ↦ star (Ψ x s)) t :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp t (hΨt x t)
  have hu_diff : DifferentiableAt ℝ u t := by
    rw [show u = fun s ↦ (star (Ψ x s) * Ψ x s).re by ext s; rw [← huC s, Complex.ofReal_re]]
    exact Complex.reCLM.differentiableAt.comp t (hstar_t.mul (hΨt x t))
  have hduC : ((deriv u t : ℝ) : ℂ) =
      deriv (fun s ↦ star (Ψ x s)) t * Ψ x t + star (Ψ x t) * timeDeriv Ψ x t := by
    have hd : HasDerivAt (fun s ↦ (u s : ℂ)) ((deriv u t : ℝ) : ℂ) t := by
      simpa [Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hu_diff.hasDerivAt
    rw [show (fun s ↦ (u s : ℂ)) = fun s ↦ star (Ψ x s) * Ψ x s from funext huC] at hd
    rw [timeDeriv_def]; exact hd.unique (hstar_t.hasDerivAt.mul (hΨt x t).hasDerivAt)
  have hfunρ : (fun s ↦ qProbDensity q Ψ x s) = fun s ↦ (u s) ^ q :=
    funext fun s ↦ qProbDensity_def q Ψ x s
  have hrpow : HasDerivAt (fun s ↦ (u s) ^ q) (q * (u t) ^ (q - 1) * deriv u t) t := by
    simpa [Function.comp_def] using
      HasDerivAt.comp t (Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')) hu_diff.hasDerivAt
  have hdρ : deriv (fun s ↦ (qProbDensity q Ψ x s : ℂ)) t =
      (q : ℂ) * (((u t) ^ (q - 1) : ℝ) : ℂ) * ((deriv u t : ℝ) : ℂ) := by
    have hdC : HasDerivAt (fun s ↦ (qProbDensity q Ψ x s : ℂ))
        ((deriv (fun s ↦ qProbDensity q Ψ x s) t : ℝ) : ℂ) t := by
      simpa [Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hfunρ ▸ hrpow.differentiableAt).hasDerivAt
    rw [hdC.deriv, hfunρ, hrpow.deriv]; push_cast; ring
  have heq_t : Complex.I * (q : ℂ) * (hbar : ℂ) * timeDeriv Ψ x t =
      -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * (qModulusFactor q Ψ x t : ℂ) *
          spaceLaplacian (fun y ↦ Ψ y t) x +
        (V x : ℂ) * (qModulusFactor q Ψ x t : ℂ) * Ψ x t := by
    have h0 := hproper x t; linear_combination h0
  have heq_t_conj : Complex.I * (q : ℂ) * (hbar : ℂ) * star (timeDeriv Ψ x t) =
      ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * (qModulusFactor q Ψ x t : ℂ) *
          star (spaceLaplacian (fun y ↦ Ψ y t) x) -
        (V x : ℂ) * (qModulusFactor q Ψ x t : ℂ) * star (Ψ x t) := by
    have hstar := congrArg star heq_t
    simp only [star_mul, star_add, star_neg, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal] at hstar
    simp only [← Complex.star_def] at hstar; linear_combination -hstar
  have hpow_cancel : (((u t) ^ (q - 1) : ℝ) : ℂ) * (qModulusFactor q Ψ x t : ℂ) = 1 := by
    rw [qModulusFactor_def]
    change (((u t) ^ (q - 1) : ℝ) : ℂ) * (((u t) ^ (1 - q) : ℝ) : ℂ) = 1
    rw [← Complex.ofReal_mul, ← Real.rpow_add hu_pos, show (q - 1) + (1 - q) = 0 by ring,
      Real.rpow_zero, Complex.ofReal_one]
  rw [hdρ, hduC, deriv_star_apply (hΨt x t), ← star_spaceLaplacian hΨx, ← timeDeriv_def]
  set p : ℂ := (((u t) ^ (q - 1) : ℝ) : ℂ); set c : ℂ := ((hbar ^ 2 / (2 * m) : ℝ) : ℂ)
  set lap := spaceLaplacian (fun y ↦ Ψ y t) x
  linear_combination p * star (Ψ x t) * heq_t + p * Ψ x t * heq_t_conj +
    (c * (Ψ x t * star lap - star (Ψ x t) * lap)) * hpow_cancel

/-- Generalized continuity equation $\partial_t \rho + \vec{\nabla} \cdot \vec{j} = 0$ for
every $C^2$ principal-branch solution of the nonlinear $q$-deformed Schrödinger equation. -/
theorem qContinuity_equation {d : ℕ} (hbar m q : ℝ) (hhbar : hbar ≠ 0) (hm : m ≠ 0)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) {Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hsol : IsQSchrodingerSolution hbar m q V Ψ)
    (hΨt : ∀ x' t', DifferentiableAt ℝ (fun s ↦ Ψ x' s) t')
    (hΨ_diff : DifferentiableAt ℝ (fun y ↦ Ψ y t) x)
    (hΨx : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ Ψ y t)) x)
    (hslit : ∀ x' t', Ψ x' t' ∈ Complex.slitPlane) :
    (deriv (fun s ↦ qProbDensity q Ψ x s) t : ℂ) +
      spaceDiv (fun y ↦ qProbCurrent hbar m Ψ y t) x = 0 := by
  have hstar_diff : DifferentiableAt ℝ (fun y ↦ star (Ψ y t)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x hΨ_diff
  have hstar_fderiv := fderiv_star_differentiableAt hΨx
  have hdiv_j : spaceDiv (fun y ↦ qProbCurrent hbar m Ψ y t) x =
      ((hbar : ℂ) / (2 * Complex.I * (m : ℂ))) *
        (star (Ψ x t) * spaceLaplacian (fun y ↦ Ψ y t) x -
          Ψ x t * spaceLaplacian (fun y ↦ star (Ψ y t)) x) := by
    have hfun1 : spaceDiv (fun y ↦ qProbCurrent hbar m Ψ y t) x =
        ((hbar : ℂ) / (2 * Complex.I * (m : ℂ))) *
          (spaceDiv (fun y i ↦ star (Ψ y t) * spacePartial i (fun z ↦ Ψ z t) y) x -
            spaceDiv (fun y i ↦ Ψ y t * spacePartial i (fun z ↦ star (Ψ z t)) y) x) := by
      simp only [spaceDiv_def, qProbCurrent_def, spacePartial_const_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
      exact spacePartial_sub i (hstar_diff.mul (spacePartial_differentiableAt i hΨx))
        (hΨ_diff.mul (spacePartial_differentiableAt i hstar_fderiv))
    rw [hfun1, spaceDiv_smul_grad hstar_diff hΨx, spaceDiv_smul_grad hΨ_diff hstar_fderiv,
      show vecDot (spaceGrad (fun y ↦ Ψ y t) x) (spaceGrad (fun y ↦ star (Ψ y t)) x) =
        vecDot (spaceGrad (fun y ↦ star (Ψ y t)) x) (spaceGrad (fun y ↦ Ψ y t) x) by
          simp only [vecDot_def]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
    ring
  have hhbarC := Complex.ofReal_ne_zero.mpr hhbar; have hmC := Complex.ofReal_ne_zero.mpr hm
  apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hhbarC)
  have hdt := timeDeriv_qProbDensity_eq hbar m q V hsol hΨt hΨx hslit
  rw [mul_zero, mul_add]
  change Complex.I * (hbar : ℂ) * (deriv (fun s ↦ qProbDensity q Ψ x s) t : ℂ) +
      Complex.I * (hbar : ℂ) * spaceDiv (fun y ↦ qProbCurrent hbar m Ψ y t) x = 0
  rw [hdt, hdiv_j]; push_cast; field_simp [hhbarC, hmC, Complex.I_ne_zero]; ring

end Papers.arxiv_2602_11312
