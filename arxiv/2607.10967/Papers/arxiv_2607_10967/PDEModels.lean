module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: César Herrera, John Driscoll, Sigal Gottlieb,
   Zachary J. Grant, Tej Sai Kakumanu, and Andrew Christlieb, "Performance Evaluation of Stabilized
   Corrections for Mixed Precision Runge--Kutta Methods", arXiv:2607.10967,
   https://arxiv.org/abs/2607.10967. Original paper copyright (c) 2026 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
   models, and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.PeriodicBurgers
public import PaperLib.NumericalAnalysis.FiniteDifference.FourierSpectral
public import Papers.arxiv_2607_10967.StabilizedCorrections

/-!
# Spectral Semi-Discretizations and Stabilization Analysis for Burgers' and Porous Medium PDEs

Formalization of the nonlinear partial differential equation benchmarks, Fourier spectral
semi-discretizations, Fréchet Jacobians, static Jacobian resolvents `Φ_J`, differential-operator
(EIN) resolvents `Φ_EIN`, and SDIRK4 Nyquist explicit-correction instability vs. stabilization
results from Herrera, Driscoll, Gottlieb, Grant, Kakumanu, and Christlieb (`arXiv:2607.10967`,
Sections 2.3, 3, and 4):

1. **Diagonal multiplication and Fréchet power derivatives**: `diagMulCLM` on `EuclideanSpace ℝ ι`,
   operator norm bounds, and Fréchet differentiability of grid-power maps.
2. **Inviscid Burgers' equation on `(0, 2π)` (`u_t + (u^2 / 2)_x = 0`, `u(x,0) = sin x`,
   `T_f = 0.7`)**: continuous `2π`-periodic pre-breaking classical solution on `[0, 0.7]` strictly
   before shock formation at `T_b = 1`, Fourier spectral RHS `burgersSpectralRHS` and exact
   Fréchet Jacobian `burgersSpectralJacobian`, exact initial-grid evaluation on `N ≥ 3` / `N ≥ 5`
   (including `studyGridSizes`), dissipative dominant operator `burgersDomOp = -D_x` with
   unconditional `‖Φ_EIN‖ ≤ 1`, and Neumann invertibility of `I - (α * dt) • J₀` covering
   `N = 50, dt ≤ 10⁻²` and `N ∈ {100, 200}, dt ≤ 10⁻³` across `sdirk2/3/4`.
3. **Porous medium equation on `(-π, π)` (`u_t = (u^3)_{xx}`, `u(x,0) = (cos x + 1) / 2`,
   `T_f = 0.5`)**: periodic degenerate initial datum `pmeInitProfile`, classical periodic PDE
   predicate `IsPeriodicPMESolution` with non-vacuity and separation witnesses, Fourier spectral
   RHS `pmeSpectralRHS` and exact Fréchet Jacobian `pmeSpectralJacobian`, exact harmonic expansion
   and continuous second-derivative agreement on `N ≥ 7` (all `N ∈ studyGridSizes`), dissipative
   dominant operator `pmeDomOp = D_xx` with unconditional `‖Φ_EIN‖ ≤ 1`, unconditional
   invertibility of `I - c • pmeSpectralJacobian`, and the SDIRK4 `N_x = 50, dt = 10⁻²` Nyquist
   explicit-correction divergence vs. `Φ_EIN` contraction theorem (`< 1 / 7`).

## Main declarations

- `Papers.arxiv_2607_10967.diagMulCLM`, `Papers.arxiv_2607_10967.norm_diagMulCLM_le`.
- `Papers.arxiv_2607_10967.burgersFinalTime`, `Papers.arxiv_2607_10967.burgersInitProfile`,
  `Papers.arxiv_2607_10967.burgersContSol`,
  `Papers.arxiv_2607_10967.isClassicalConservationSolution_burgersContSol`,
  `Papers.arxiv_2607_10967.burgersContSol_strictly_pre_breaking`.
- `Papers.arxiv_2607_10967.burgersSpectralRHS`,
  `Papers.arxiv_2607_10967.burgersSpectralJacobian`,
  `Papers.arxiv_2607_10967.hasFDerivAt_burgersSpectralRHS`,
  `Papers.arxiv_2607_10967.burgersInitGrid`,
  `Papers.arxiv_2607_10967.burgersDomOp`,
  `Papers.arxiv_2607_10967.isContractiveBoundedDeriv_burgersDomOp`,
  `Papers.arxiv_2607_10967.burgersPhiEIN`, `Papers.arxiv_2607_10967.norm_burgersPhiEIN_le_one`,
  `Papers.arxiv_2607_10967.burgersPhiJ`, `Papers.arxiv_2607_10967.burgersPhiJ_study_regime`.
- `Papers.arxiv_2607_10967.pmeFinalTime`, `Papers.arxiv_2607_10967.pmeInitProfile`,
  `Papers.arxiv_2607_10967.IsPeriodicPMESolution`, `Papers.arxiv_2607_10967.pmeSpectralRHS`,
  `Papers.arxiv_2607_10967.pmeSpectralJacobian`,
  `Papers.arxiv_2607_10967.hasFDerivAt_pmeSpectralRHS`,
  `Papers.arxiv_2607_10967.pmeInitGrid`,
  `Papers.arxiv_2607_10967.pmeSpectralRHS_pmeInitGrid_eq_cont`,
  `Papers.arxiv_2607_10967.pmeDomOp`,
  `Papers.arxiv_2607_10967.isContractiveBoundedDeriv_pmeDomOp`,
  `Papers.arxiv_2607_10967.pmePhiEIN`, `Papers.arxiv_2607_10967.norm_pmePhiEIN_le_one`,
  `Papers.arxiv_2607_10967.pmePhiJ`, `Papers.arxiv_2607_10967.pmePhiJ_study_params`.
- `Papers.arxiv_2607_10967.sdirk4_pme_nyquist_stiffness_threshold`,
  `Papers.arxiv_2607_10967.sdirk4_pme_explicit_nyquist_diverges`,
  `Papers.arxiv_2607_10967.sdirk4_pme_ein_nyquist_contraction`.

## Source correspondence

- `conference_101719.tex`:
  - Section 2.3 (lines 194–210): `burgersPhiJ`, `burgersDomOp`, `burgersPhiEIN`, `pmePhiJ`,
    `pmeDomOp`, `pmePhiEIN`.
  - Section 3 (lines 225–227): Fourier spectral semi-discretizations and static stabilization
    operators formed at the initial state.
  - Section 4 (lines 244–245): Burgers' and porous medium test problems, domains, initial data,
    and final times `T_f = 0.7`, `T_f = 0.5`.
  - Section 4.3 (lines 723–755, Table `\label{tab:sdirk4}`): SDIRK4 instability of explicit
    corrections at `N_x = 50`, `dt = 10⁻²` versus `Φ_EIN` and `Φ_J` stability.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10967

open scoped Real InnerProductSpace Topology Matrix

/-! ### 1. Diagonal Multiplication Operators -/

section LinearOperators

/-- Pointwise diagonal multiplication operator `v ↦ (j ↦ w j * v j)` on `EuclideanSpace ℝ ι`. -/
noncomputable def diagMulCLM {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (fun j ↦ w j * v j)
      map_add' := fun u v ↦ by ext j; simp [mul_add]
      map_smul' := fun c v ↦ by ext j; simp [mul_left_comm] }
    (∑ j : ι, |w j|)
    fun v ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hwj : |w j| ≤ ∑ i : ι, |w i| :=
        Finset.single_le_sum (fun i _ ↦ abs_nonneg (w i)) (Finset.mem_univ j)
      have hsq : w j ^ 2 ≤ (∑ i : ι, |w i|) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (w j)) hwj 2
      simpa [mul_pow] using mul_le_mul_of_nonneg_right hsq (sq_nonneg (v j))

/-- Definitional unfolding of `diagMulCLM`. -/
lemma diagMulCLM_def {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    ⇑(diagMulCLM w) = fun v ↦ WithLp.toLp 2 (fun j ↦ w j * v j) := rfl

/-- Pointwise evaluation formula for `diagMulCLM`. -/
@[simp, grind =] lemma diagMulCLM_apply {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (v : EuclideanSpace ℝ ι) :
    diagMulCLM w v = WithLp.toLp 2 (fun j ↦ w j * v j) := rfl

/-- Sharp `ℓ²` operator-norm bound `‖diagMulCLM w‖ ≤ M` whenever `∀ j, |w j| ≤ M`. -/
theorem norm_diagMulCLM_le {ι : Type*} [Fintype ι] {w : ι → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ j : ι, |w j| ≤ M) : ‖diagMulCLM w‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsq : w j ^ 2 ≤ M ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (w j)) (hw j) 2
  simpa [mul_pow] using mul_le_mul_of_nonneg_right hsq (sq_nonneg (v j))

/-- `diagMulCLM` of the constant `1` vector is the identity operator. -/
@[simp, grind =] lemma diagMulCLM_one {ι : Type*} [Fintype ι] :
    diagMulCLM (fun _ : ι ↦ (1 : ℝ)) = 1 := by
  ext v j; simp

/-- `diagMulCLM` of the zero vector is the zero operator. -/
@[simp, grind =] lemma diagMulCLM_zero {ι : Type*} [Fintype ι] :
    diagMulCLM (fun _ : ι ↦ (0 : ℝ)) = 0 := by
  ext v j; simp

private lemma hasFDerivAt_toLp_pow {N : ℕ} [NeZero N] (m : ℕ) (u : EuclideanSpace ℝ (ZMod N)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (ZMod N) ↦ WithLp.toLp 2 (fun j ↦ v j ^ m))
      ((m : ℝ) • diagMulCLM (fun j ↦ u j ^ (m - 1))) u := by
  let toLpCLM : (ZMod N → ℝ) →L[ℝ] EuclideanSpace ℝ (ZMod N) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ZMod N ↦ ℝ)).symm.toContinuousLinearMap
  let pr : ZMod N → (EuclideanSpace ℝ (ZMod N) →L[ℝ] ℝ) := fun j ↦
    PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : ZMod N ↦ ℝ) j
  let φ' : ZMod N → (EuclideanSpace ℝ (ZMod N) →L[ℝ] ℝ) := fun j ↦
    ((m : ℝ) * u j ^ (m - 1)) • pr j
  let φ : ZMod N → EuclideanSpace ℝ (ZMod N) → ℝ := fun j v ↦ v j ^ m
  have hpi : HasFDerivAt (fun v j ↦ φ j v) (ContinuousLinearMap.pi φ') u := by
    refine (hasFDerivAt_pi (F' := fun _ : ZMod N ↦ ℝ) (φ := φ) (φ' := φ')).mpr fun j ↦ ?_
    have hproj : HasFDerivAt (fun v : EuclideanSpace ℝ (ZMod N) ↦ v j) (pr j) u :=
      (pr j).hasFDerivAt
    simpa [φ, φ', smul_smul] using hproj.pow m
  have hcomp := toLpCLM.hasFDerivAt.comp u hpi
  refine hcomp.congr_fderiv ?_
  ext v j
  simp [toLpCLM, φ', pr]
  ring

end LinearOperators

/-! ### 2. Inviscid Burgers' Equation on `(0, 2π)` -/

section BurgersContinuous

/-- Benchmark final integration time `T_f = 0.7` for inviscid Burgers' equation. -/
noncomputable def burgersFinalTime : ℝ := 7 / 10

/-- Definitional unfolding of `burgersFinalTime`. -/
lemma burgersFinalTime_def : burgersFinalTime = 7 / 10 := rfl

/-- Positivity `0 < burgersFinalTime`. -/
theorem burgersFinalTime_pos : 0 < burgersFinalTime := by rw [burgersFinalTime_def]; norm_num

/-- `T_f = 0.7` lies strictly before the shock-formation time `T_b = 1`. -/
theorem burgersFinalTime_lt_one : burgersFinalTime < 1 := by rw [burgersFinalTime_def]; norm_num

/-- Initial condition `u₀(x) = sin x` for inviscid Burgers' equation on `(0, 2π)`. -/
noncomputable def burgersInitProfile (x : ℝ) : ℝ := Real.sin x

/-- Definitional unfolding of `burgersInitProfile`. -/
lemma burgersInitProfile_def : burgersInitProfile = fun x ↦ Real.sin x := rfl

/-- Evaluation formula for `burgersInitProfile`. -/
@[simp, grind =] lemma burgersInitProfile_apply (x : ℝ) :
    burgersInitProfile x = Real.sin x := rfl

/-- `2π`-periodicity of `burgersInitProfile`. -/
theorem burgersInitProfile_periodic : Function.Periodic burgersInitProfile (2 * Real.pi) :=
  fun x ↦ by simp [Real.sin_add_two_pi]

/-- Pointwise bound `|burgersInitProfile x| ≤ 1`. -/
theorem abs_burgersInitProfile_le_one (x : ℝ) : |burgersInitProfile x| ≤ 1 :=
  Real.abs_sin_le_one x

/-- Continuous pre-breaking implicit solution of inviscid Burgers' equation with initial datum
`u₀(x) = sin x`. -/
noncomputable def burgersContSol (t x : ℝ) : ℝ :=
  TauCeti.PDE.burgersClassicalSol burgersInitProfile t x

/-- Definitional unfolding of `burgersContSol`. -/
lemma burgersContSol_def :
    burgersContSol = fun t x ↦ TauCeti.PDE.burgersClassicalSol burgersInitProfile t x := rfl

/-- Evaluation formula for `burgersContSol`. -/
@[simp, grind =] lemma burgersContSol_apply (t x : ℝ) :
    burgersContSol t x = TauCeti.PDE.burgersClassicalSol burgersInitProfile t x := rfl

/-- Initial-time recovery `burgersContSol 0 x = sin x`. -/
@[grind =] lemma burgersContSol_zero (x : ℝ) : burgersContSol 0 x = Real.sin x := by
  rw [burgersContSol_apply, TauCeti.PDE.burgersClassicalSol_zero, burgersInitProfile_apply]

/-- `2π`-periodicity of `burgersContSol t` for every pre-breaking time `0 ≤ t < 1`. -/
theorem burgersContSol_periodic {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Function.Periodic (burgersContSol t) (2 * Real.pi) := by
  simpa [burgersContSol_def, burgersInitProfile_def] using
    TauCeti.PDE.burgersClassicalSol_sin_add_const_periodic 0 ht0 ht1

/-- `burgersContSol` is a classical solution of `u_t + (u^2 / 2)_x = 0` on `[0, 1) × ℝ`. -/
theorem isClassicalConservationSolution_burgersContSol_Ico :
    TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux
      (Set.Ico 0 1) Set.univ (fun q ↦ burgersContSol q.1 q.2) := by
  simpa [burgersContSol_def, burgersInitProfile_def] using
    TauCeti.PDE.isClassicalConservationSolution_burgersClassicalSol_sin_add_const 0

/-- `burgersContSol` is a classical solution of `u_t + (u^2 / 2)_x = 0` on `[0, 0.7] × ℝ`. -/
theorem isClassicalConservationSolution_burgersContSol :
    TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux
      (Set.Icc 0 burgersFinalTime) Set.univ (fun q ↦ burgersContSol q.1 q.2) :=
  isClassicalConservationSolution_burgersContSol_Ico.mono
    (fun _ ht ↦ ⟨ht.1, ht.2.trans_lt burgersFinalTime_lt_one⟩) (fun _ hx ↦ hx)

/-- Pointwise bound `|burgersContSol t x| ≤ 1` for all `(t, x)`. -/
theorem abs_burgersContSol_le_one (t x : ℝ) : |burgersContSol t x| ≤ 1 := Real.abs_sin_le_one _

/-- Zero `2π`-periodic mass of `burgersContSol t` for every `t ∈ [0, 1)`. -/
theorem periodicMass_burgersContSol_eq_zero (a : ℝ) {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    TauCeti.PDE.periodicMass a (2 * Real.pi) (burgersContSol t) = 0 := by
  simpa [burgersContSol_def, burgersInitProfile_def] using
    TauCeti.PDE.periodicMass_burgersClassicalSol_sin_add_const 0 a ht

/-- Shock-formation boundary theorem: `burgersFinalTime < 1`, whereas at `T_b = 1` the spatial
slope at `x = π` blows up to `-∞` as `t → 1⁻` and characteristics cross for every `t > 1`. -/
theorem burgersContSol_strictly_pre_breaking :
    burgersFinalTime < 1 ∧
      Filter.Tendsto (fun t ↦ deriv (burgersContSol t) Real.pi) (𝓝[<] 1) Filter.atBot ∧
      ∀ t : ℝ, 1 < t → ¬ Function.Injective (TauCeti.PDE.charMap burgersInitProfile t) := by
  refine ⟨burgersFinalTime_lt_one, ?_, ?_⟩
  · simpa [burgersContSol_def, burgersInitProfile_def] using
      TauCeti.PDE.tendsto_deriv_burgersClassicalSol_sin_add_const_pi_atBot 0
  · intro t ht
    simpa [burgersInitProfile_def] using TauCeti.PDE.not_injective_charMap_sin_add_const 0 ht

end BurgersContinuous

section BurgersSpectral

/-- Fourier spectral semi-discrete right-hand side for inviscid Burgers' equation on `ZMod N`:
`f(u) = -D_x (u^2 / 2)`. -/
noncomputable def burgersSpectralRHS (N : ℕ) [NeZero N]
    (u : EuclideanSpace ℝ (ZMod N)) : EuclideanSpace ℝ (ZMod N) :=
  WithLp.toLp 2 (-(Matrix.fourierDiffMatrix1 N *ᵥ fun j ↦ (1 / 2 : ℝ) * u j ^ 2))

/-- Definitional unfolding of `burgersSpectralRHS`. -/
lemma burgersSpectralRHS_def (N : ℕ) [NeZero N] :
    burgersSpectralRHS N = fun u : EuclideanSpace ℝ (ZMod N) ↦
      WithLp.toLp 2 (-(Matrix.fourierDiffMatrix1 N *ᵥ fun j ↦ (1 / 2 : ℝ) * u j ^ 2)) := rfl

/-- Evaluation formula for `burgersSpectralRHS`. -/
@[simp, grind =] lemma burgersSpectralRHS_apply (N : ℕ) [NeZero N]
    (u : EuclideanSpace ℝ (ZMod N)) :
    burgersSpectralRHS N u =
      WithLp.toLp 2 (-(Matrix.fourierDiffMatrix1 N *ᵥ fun j ↦ (1 / 2 : ℝ) * u j ^ 2)) := rfl

/-- Exact Fréchet Jacobian `-D_x ∘ diag(u)` of `burgersSpectralRHS` at state `u`. -/
noncomputable def burgersSpectralJacobian (N : ℕ) [NeZero N]
    (u : EuclideanSpace ℝ (ZMod N)) :
    EuclideanSpace ℝ (ZMod N) →L[ℝ] EuclideanSpace ℝ (ZMod N) :=
  -(Matrix.fourierDiffCLM1 N).comp (diagMulCLM u)

/-- Definitional unfolding of `burgersSpectralJacobian`. -/
lemma burgersSpectralJacobian_def (N : ℕ) [NeZero N] (u : EuclideanSpace ℝ (ZMod N)) :
    burgersSpectralJacobian N u = -(Matrix.fourierDiffCLM1 N).comp (diagMulCLM u) := rfl

/-- Evaluation formula for `burgersSpectralJacobian`. -/
@[simp, grind =] lemma burgersSpectralJacobian_apply (N : ℕ) [NeZero N]
    (u v : EuclideanSpace ℝ (ZMod N)) :
    burgersSpectralJacobian N u v = -(Matrix.fourierDiffCLM1 N (diagMulCLM u v)) := rfl

/-- `burgersSpectralJacobian N u` is the exact Fréchet derivative of `burgersSpectralRHS N` at
every state `u : EuclideanSpace ℝ (ZMod N)`. -/
theorem hasFDerivAt_burgersSpectralRHS (N : ℕ) [NeZero N] (u : EuclideanSpace ℝ (ZMod N)) :
    HasFDerivAt (burgersSpectralRHS N) (burgersSpectralJacobian N u) u := by
  have hsq : HasFDerivAt
      (fun v : EuclideanSpace ℝ (ZMod N) ↦ WithLp.toLp 2 (fun j ↦ (1 / 2 : ℝ) * v j ^ 2))
      (diagMulCLM u) u := by
    have h1 := (hasFDerivAt_toLp_pow 2 u).const_smul (1 / 2 : ℝ)
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
      ext j; simp)).congr_fderiv ?_
    ext v j; simp
  have hlin := (-Matrix.fourierDiffCLM1 N).hasFDerivAt
    (x := WithLp.toLp 2 (fun j ↦ (1 / 2 : ℝ) * u j ^ 2))
  have hcomp := hlin.comp u hsq
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
    ext j; simp [burgersSpectralRHS_apply, Matrix.fourierDiffCLM1_apply])).congr_fderiv ?_
  ext v j
  simp [burgersSpectralJacobian_apply, Matrix.fourierDiffCLM1_apply]

/-- Operator-norm bound `‖burgersSpectralJacobian N u‖ ≤ (N / 2) * M` when `∀ j, |u j| ≤ M`. -/
theorem norm_burgersSpectralJacobian_le (N : ℕ) [NeZero N]
    (u : EuclideanSpace ℝ (ZMod N)) {M : ℝ} (hM : 0 ≤ M) (hu : ∀ j : ZMod N, |u j| ≤ M) :
    ‖burgersSpectralJacobian N u‖ ≤ ((N : ℝ) / 2) * M := by
  rw [burgersSpectralJacobian_def, norm_neg]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (Matrix.norm_fourierDiffCLM1_le N) (norm_diagMulCLM_le hM hu)
      (norm_nonneg _) (by positivity))

/-- Grid-sampled initial datum `u₀(x_j) = sin(2π j / N)` on `ZMod N`. -/
noncomputable def burgersInitGrid (N : ℕ) : EuclideanSpace ℝ (ZMod N) :=
  WithLp.toLp 2 (Matrix.gridSin N 1)

/-- Definitional unfolding of `burgersInitGrid`. -/
lemma burgersInitGrid_def (N : ℕ) :
    burgersInitGrid N = WithLp.toLp 2 (Matrix.gridSin N 1) := rfl

/-- Evaluation formula for `burgersInitGrid`. -/
@[simp, grind =] lemma burgersInitGrid_apply (N : ℕ) (j : ZMod N) :
    burgersInitGrid N j = Matrix.gridSin N 1 j := rfl

/-- Agreement of `burgersInitGrid N` with `burgersInitProfile` at collocation nodes
`x_j = 2π j / N`. -/
theorem burgersInitGrid_eq_burgersInitProfile (N : ℕ) (j : ZMod N) :
    burgersInitGrid N j = burgersInitProfile (2 * Real.pi * (j.val : ℝ) / (N : ℝ)) := by
  simp [burgersInitGrid_apply, Matrix.gridSin_apply, burgersInitProfile_apply]

/-- Exact spectral differentiation of `burgersInitGrid N` for all `N ≥ 3`. -/
theorem fourierDiffCLM1_burgersInitGrid {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    Matrix.fourierDiffCLM1 N (burgersInitGrid N) = WithLp.toLp 2 (Matrix.gridCos N 1) := by
  have hm : 2 * |(1 : ℤ)| < (N : ℤ) := by norm_num; omega
  ext j
  simp [burgersInitGrid_def, Matrix.fourierDiffCLM1_apply,
    Matrix.fourierDiffMatrix1_mulVec_gridSin N hm]

/-- Exact evaluation of `burgersSpectralRHS N (burgersInitGrid N)` for all `N ≥ 5` (including all
`N ∈ studyGridSizes`): `f(u₀) = -(1 / 2) sin(2x)` at every grid node. -/
theorem burgersSpectralRHS_burgersInitGrid {N : ℕ} [NeZero N] (hN : 5 ≤ N) :
    burgersSpectralRHS N (burgersInitGrid N) =
      -(1 / 2 : ℝ) • WithLp.toLp 2 (Matrix.gridSin N 2) := by
  have hm : 2 * |(2 : ℤ)| < (N : ℤ) := by norm_num; omega
  have hquad : (fun j : ZMod N ↦ (1 / 2 : ℝ) * burgersInitGrid N j ^ 2) =
      (1 / 4 : ℝ) • (fun _ : ZMod N ↦ (1 : ℝ)) - (1 / 4 : ℝ) • Matrix.gridCos N 2 := by
    ext j
    simp only [burgersInitGrid_apply, Matrix.gridSin_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.gridCos_apply]
    have hcos2 : Real.cos (2 * Real.pi * ((2 : ℤ) : ℝ) * (j.val : ℝ) / (N : ℝ)) =
        1 - 2 * Real.sin (2 * Real.pi * ((1 : ℤ) : ℝ) * (j.val : ℝ) / (N : ℝ)) ^ 2 := by
      rw [show 2 * Real.pi * ((2 : ℤ) : ℝ) * (j.val : ℝ) / (N : ℝ) =
        2 * (2 * Real.pi * ((1 : ℤ) : ℝ) * (j.val : ℝ) / (N : ℝ)) by push_cast; ring,
        Real.cos_two_mul]
      linear_combination 2 * Real.sin_sq_add_cos_sq
        (2 * Real.pi * ((1 : ℤ) : ℝ) * (j.val : ℝ) / (N : ℝ))
    linarith
  have hmul :
      Matrix.fourierDiffMatrix1 N *ᵥ (fun j : ZMod N ↦ (1 / 2 : ℝ) * burgersInitGrid N j ^ 2) =
        (1 / 2 : ℝ) • Matrix.gridSin N 2 := by
    rw [hquad, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.fourierDiffMatrix1_mulVec_const, Matrix.fourierDiffMatrix1_mulVec_gridCos N hm,
      smul_zero, zero_sub, smul_smul]
    ext i; simp; norm_num
  rw [burgersSpectralRHS_apply, hmul]
  ext j; simp

/-- Pointwise agreement of `burgersSpectralRHS N (burgersInitGrid N)` with the continuous Burgers
RHS `-(u₀ u₀')(x_j)` for all `N ≥ 5`. -/
theorem burgersSpectralRHS_burgersInitGrid_eq_cont {N : ℕ} [NeZero N] (hN : 5 ≤ N) (j : ZMod N) :
    burgersSpectralRHS N (burgersInitGrid N) j =
      -(burgersInitProfile (2 * Real.pi * (j.val : ℝ) / (N : ℝ)) *
        deriv burgersInitProfile (2 * Real.pi * (j.val : ℝ) / (N : ℝ))) := by
  rw [burgersSpectralRHS_burgersInitGrid hN, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul,
    Matrix.gridSin_apply, burgersInitProfile_apply]
  have hderiv : deriv burgersInitProfile (2 * Real.pi * (j.val : ℝ) / (N : ℝ)) =
      Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ)) := (Real.hasDerivAt_sin _).deriv
  rw [hderiv, show 2 * Real.pi * ((2 : ℤ) : ℝ) * (j.val : ℝ) / (N : ℝ) =
    2 * (2 * Real.pi * (j.val : ℝ) / (N : ℝ)) by push_cast; ring, Real.sin_two_mul]
  ring

/-- Exact spectral RHS and derivative evaluation on all `N ∈ studyGridSizes = {50, 100, 200}`. -/
theorem burgersSpectralRHS_burgersInitGrid_study {N : ℕ} (hN : N ∈ studyGridSizes) :
    have : NeZero N := ⟨(pos_of_mem_studyGridSizes hN).ne'⟩
    Matrix.fourierDiffCLM1 N (burgersInitGrid N) = WithLp.toLp 2 (Matrix.gridCos N 1) ∧
      burgersSpectralRHS N (burgersInitGrid N) =
        -(1 / 2 : ℝ) • WithLp.toLp 2 (Matrix.gridSin N 2) := by
  have : NeZero N := ⟨(pos_of_mem_studyGridSizes hN).ne'⟩
  have h5 : 5 ≤ N := by rw [mem_studyGridSizes_iff] at hN; omega
  exact ⟨fourierDiffCLM1_burgersInitGrid (by omega), burgersSpectralRHS_burgersInitGrid h5⟩

/-- Operator-norm bound on the static initial Burgers Jacobian: `‖J₀‖ ≤ N / 2`. -/
theorem norm_burgersSpectralJacobian_init_le (N : ℕ) [NeZero N] :
    ‖burgersSpectralJacobian N (burgersInitGrid N)‖ ≤ (N : ℝ) / 2 := by
  simpa using norm_burgersSpectralJacobian_le N (burgersInitGrid N) zero_le_one fun j ↦ by
    simpa [burgersInitGrid_apply] using Real.abs_sin_le_one _

end BurgersSpectral

section BurgersStabilization

/-- Dominant linear differential operator `L = -D_x` for inviscid Burgers' equation. -/
noncomputable def burgersDomOp (N : ℕ) [NeZero N] :
    EuclideanSpace ℝ (ZMod N) →L[ℝ] EuclideanSpace ℝ (ZMod N) :=
  -Matrix.fourierDiffCLM1 N

/-- Definitional unfolding of `burgersDomOp`. -/
lemma burgersDomOp_def (N : ℕ) [NeZero N] : burgersDomOp N = -Matrix.fourierDiffCLM1 N := rfl

/-- Evaluation formula for `burgersDomOp`. -/
@[simp, grind =] lemma burgersDomOp_apply (N : ℕ) [NeZero N] (v : EuclideanSpace ℝ (ZMod N)) :
    burgersDomOp N v = -Matrix.fourierDiffCLM1 N v := rfl

/-- Dissipativity of `burgersDomOp N = -D_x`: `⟪-D_x v, v⟫ ≤ 0` (in fact `= 0`). -/
theorem inner_burgersDomOp_self_nonpos (N : ℕ) [NeZero N] (v : EuclideanSpace ℝ (ZMod N)) :
    inner ℝ (burgersDomOp N v) v ≤ 0 := by
  rw [burgersDomOp_apply]
  exact Matrix.inner_neg_fourierDiffCLM1_self_nonpos N v

/-- `burgersDomOp N = -D_x` satisfies `IsContractiveBoundedDeriv` with Lipschitz constant
`L = N / 2 > 0` for every grid size `N ≥ 1`. -/
theorem isContractiveBoundedDeriv_burgersDomOp (N : ℕ) [NeZero N] :
    IsContractiveBoundedDeriv (burgersDomOp N) (fun _ ↦ burgersDomOp N) ((N : ℝ) / 2) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine ⟨fun u v ↦ ?_, by positivity, fun _ ↦ (burgersDomOp N).hasFDerivAt, fun _ ↦ ?_⟩
  · rw [← map_sub]
    exact inner_burgersDomOp_self_nonpos N (u - v)
  · rw [burgersDomOp_def, norm_neg]
    exact Matrix.norm_fourierDiffCLM1_le N

/-- Differential-operator EIN stabilization matrix `Φ_EIN = (I - c • (-D_x))⁻¹` for Burgers'
equation, well-defined for all `N ≥ 1` and `0 ≤ c`. -/
noncomputable def burgersPhiEIN (N : ℕ) [NeZero N] {c : ℝ} (hc : 0 ≤ c) :
    EuclideanSpace ℝ (ZMod N) →L[ℝ] EuclideanSpace ℝ (ZMod N) :=
  (ButcherTableau.dissipativeResolventEquiv (burgersDomOp N)
    (inner_burgersDomOp_self_nonpos N) hc).symm.toContinuousLinearMap

/-- Definitional unfolding of `burgersPhiEIN`. -/
lemma burgersPhiEIN_def (N : ℕ) [NeZero N] {c : ℝ} (hc : 0 ≤ c) :
    burgersPhiEIN N hc = (ButcherTableau.dissipativeResolventEquiv (burgersDomOp N)
      (inner_burgersDomOp_self_nonpos N) hc).symm.toContinuousLinearMap := rfl

/-- Right-inverse identity `(I - c • (-D_x)) * Φ_EIN = 1` for Burgers' equation. -/
theorem mul_burgersPhiEIN (N : ℕ) [NeZero N] {c : ℝ} (hc : 0 ≤ c) :
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) - c • burgersDomOp N) *
      burgersPhiEIN N hc = 1 :=
  ButcherTableau.dissipativeResolventEquiv_mul_symm (burgersDomOp N)
    (inner_burgersDomOp_self_nonpos N) hc

/-- Left-inverse identity `Φ_EIN * (I - c • (-D_x)) = 1` for Burgers' equation. -/
theorem burgersPhiEIN_mul (N : ℕ) [NeZero N] {c : ℝ} (hc : 0 ≤ c) :
    burgersPhiEIN N hc *
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) - c • burgersDomOp N) = 1 :=
  ButcherTableau.dissipativeResolventEquiv_symm_mul (burgersDomOp N)
    (inner_burgersDomOp_self_nonpos N) hc

/-- Unconditional resolvent contraction `‖Φ_EIN‖ ≤ 1` for Burgers' equation across all grid sizes
`N ≥ 1` and all nonnegative step parameters `c = α * dt ≥ 0`. -/
theorem norm_burgersPhiEIN_le_one (N : ℕ) [NeZero N] {c : ℝ} (hc : 0 ≤ c) :
    ‖burgersPhiEIN N hc‖ ≤ 1 :=
  ButcherTableau.norm_dissipativeResolventEquiv_le_one (burgersDomOp N)
    (inner_burgersDomOp_self_nonpos N) hc

private lemma sdirkDiag_bounds {α : ℝ}
    (hα : α = sdirk2Diag ∨ α = sdirk3Diag ∨ α = sdirk4Diag) :
    0 < α ∧ α < 13 / 12 := by
  rcases hα with rfl | rfl | rfl
  · exact ⟨sdirk2Diag_pos, by rw [sdirk2Diag_def]; norm_num⟩
  · exact ⟨sdirk3Diag_pos, sdirk3Diag_bounds.2.trans (by norm_num)⟩
  · refine ⟨sdirk4Diag_pos, ?_⟩
    rw [sdirk4Diag_eq_half_one_add_alpha, sdirk4Alpha_eq_crouzeixSdirk4Alpha]
    linarith [crouzeixSdirk4Alpha_lt]

/-- Unconditional existence and `‖Φ_EIN‖ ≤ 1` bound for Burgers' equation across all `N ≥ 1`, all
`sdirk2/3/4` diagonal coefficients, and all `dt ∈ studyTimeSteps`. -/
theorem burgersPhiEIN_study_params (N : ℕ) [NeZero N] {α dt : ℝ}
    (hα : α = sdirk2Diag ∨ α = sdirk3Diag ∨ α = sdirk4Diag) (hdt : dt ∈ studyTimeSteps) :
    ∃ hc : 0 ≤ α * dt,
      ‖burgersPhiEIN N hc‖ ≤ 1 ∧
      burgersPhiEIN N hc *
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) - (α * dt) • burgersDomOp N) = 1 := by
  have hc : 0 ≤ α * dt := mul_nonneg (sdirkDiag_bounds hα).1.le (pos_of_mem_studyTimeSteps hdt).le
  exact ⟨hc, norm_burgersPhiEIN_le_one N hc, burgersPhiEIN_mul N hc⟩

/-- Invertibility of the Burgers static Jacobian resolvent `I - c • J₀` via Neumann series
whenever `|c| * (N / 2) < 1`. -/
theorem isUnit_id_sub_smul_burgersJacobian_init (N : ℕ) [NeZero N] {c : ℝ}
    (hc : |c| * ((N : ℝ) / 2) < 1) :
    IsUnit (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) -
      c • burgersSpectralJacobian N (burgersInitGrid N)) :=
  isUnit_id_sub_smul_of_norm_lt_one (burgersSpectralJacobian N (burgersInitGrid N))
    (by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (norm_burgersSpectralJacobian_init_le N)
        (abs_nonneg c)).trans_lt hc)

/-- Static Jacobian stabilization operator `Φ_J = (I - c • J₀)⁻¹` for Burgers' equation under the
Neumann condition `|c| * (N / 2) < 1`. -/
noncomputable def burgersPhiJ (N : ℕ) [NeZero N] {c : ℝ} (hc : |c| * ((N : ℝ) / 2) < 1) :
    EuclideanSpace ℝ (ZMod N) →L[ℝ] EuclideanSpace ℝ (ZMod N) :=
  let hnorm : ‖c • burgersSpectralJacobian N (burgersInitGrid N)‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_burgersSpectralJacobian_init_le N)
      (abs_nonneg c)).trans_lt hc
  (neumannResolventEquiv (burgersSpectralJacobian N (burgersInitGrid N))
    hnorm).symm.toContinuousLinearMap

/-- Definitional unfolding of `burgersPhiJ`. -/
lemma burgersPhiJ_def (N : ℕ) [NeZero N] {c : ℝ} (hc : |c| * ((N : ℝ) / 2) < 1) :
    burgersPhiJ N hc =
      (neumannResolventEquiv (burgersSpectralJacobian N (burgersInitGrid N)) (c := c)
        (by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left (norm_burgersSpectralJacobian_init_le N)
            (abs_nonneg c)).trans_lt hc)).symm.toContinuousLinearMap := rfl

/-- Right-inverse identity `(I - c • J₀) * Φ_J = 1` for Burgers' equation. -/
theorem mul_burgersPhiJ (N : ℕ) [NeZero N] {c : ℝ} (hc : |c| * ((N : ℝ) / 2) < 1) :
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) -
        c • burgersSpectralJacobian N (burgersInitGrid N)) *
      burgersPhiJ N hc = 1 :=
  neumannResolventEquiv_mul_symm _ _

/-- Left-inverse identity `Φ_J * (I - c • J₀) = 1` for Burgers' equation. -/
theorem burgersPhiJ_mul (N : ℕ) [NeZero N] {c : ℝ} (hc : |c| * ((N : ℝ) / 2) < 1) :
    burgersPhiJ N hc *
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) -
        c • burgersSpectralJacobian N (burgersInitGrid N)) = 1 :=
  neumannResolventEquiv_symm_mul _ _

/-- Neumann norm bound `‖Φ_J‖ ≤ (1 - |c| * (N / 2))⁻¹` for Burgers' equation. -/
theorem norm_burgersPhiJ_le (N : ℕ) [NeZero N] {c : ℝ} (hc : |c| * ((N : ℝ) / 2) < 1) :
    ‖burgersPhiJ N hc‖ ≤ (1 - |c| * ((N : ℝ) / 2))⁻¹ := by
  have hnorm : ‖c • burgersSpectralJacobian N (burgersInitGrid N)‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_burgersSpectralJacobian_init_le N)
      (abs_nonneg c)).trans_lt hc
  refine (norm_neumannResolventEquiv_symm_le _ hnorm).trans (inv_anti₀ (sub_pos.mpr hc) ?_)
  rw [norm_smul, Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_left (norm_burgersSpectralJacobian_init_le N) (abs_nonneg c)]

/-- Static Jacobian invertibility across the Burgers study regimes (`N = 50, dt ≤ 10⁻²` and
`N ∈ {100, 200}, dt ≤ 10⁻³`) for all three schemes `sdirk2`, `sdirk3`, `sdirk4`. -/
theorem burgersPhiJ_study_regime {N : ℕ} {α dt : ℝ}
    (hα : α = sdirk2Diag ∨ α = sdirk3Diag ∨ α = sdirk4Diag) (hdt0 : 0 ≤ dt)
    (hreg : (N = 50 ∧ dt ≤ (10 : ℝ) ^ (-2 : ℤ)) ∨
      ((N = 100 ∨ N = 200) ∧ dt ≤ (10 : ℝ) ^ (-3 : ℤ))) :
    have : NeZero N := ⟨by rcases hreg with ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩ <;> omega⟩
    ∃ hc : |α * dt| * ((N : ℝ) / 2) < 1,
      IsUnit (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) -
        (α * dt) • burgersSpectralJacobian N (burgersInitGrid N)) ∧
      burgersPhiJ N hc *
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) -
          (α * dt) • burgersSpectralJacobian N (burgersInitGrid N)) = 1 := by
  have : NeZero N := ⟨by rcases hreg with ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩ <;> omega⟩
  obtain ⟨hα0, hα_lt⟩ := sdirkDiag_bounds hα
  have hc : |α * dt| * ((N : ℝ) / 2) < 1 := by
    rw [abs_of_nonneg (mul_nonneg hα0.le hdt0)]
    rcases hreg with ⟨rfl, hdt_le⟩ | ⟨hN, hdt_le⟩
    · have hdt' : α * dt ≤ (13 / 12 : ℝ) * (10 : ℝ) ^ (-2 : ℤ) :=
        mul_le_mul hα_lt.le hdt_le hdt0 (by norm_num)
      norm_num at hdt'; linarith
    · have hN_le : (N : ℝ) / 2 ≤ 100 := by rcases hN with rfl | rfl <;> norm_num
      have hdt' : α * dt ≤ (13 / 12 : ℝ) * (10 : ℝ) ^ (-3 : ℤ) :=
        mul_le_mul hα_lt.le hdt_le hdt0 (by norm_num)
      have h1 : α * dt * ((N : ℝ) / 2) ≤ (13 / 12 : ℝ) * (10 : ℝ) ^ (-3 : ℤ) * 100 :=
        mul_le_mul hdt' hN_le (by positivity) (by positivity)
      norm_num at h1; linarith
  exact ⟨hc, isUnit_id_sub_smul_burgersJacobian_init N hc, burgersPhiJ_mul N hc⟩

end BurgersStabilization

/-! ### 3. Porous Medium Equation on `(-π, π)` and SDIRK4 Nyquist Analysis -/

section PMEContinuous

/-- Benchmark final integration time `T_f = 0.5` for the porous medium equation. -/
noncomputable def pmeFinalTime : ℝ := 1 / 2

/-- Definitional unfolding of `pmeFinalTime`. -/
lemma pmeFinalTime_def : pmeFinalTime = 1 / 2 := rfl

/-- Positivity `0 < pmeFinalTime`. -/
theorem pmeFinalTime_pos : 0 < pmeFinalTime := by rw [pmeFinalTime_def]; norm_num

/-- Initial profile `u₀(x) = (1 / 2) cos x + 1 / 2` for the periodic porous medium equation. -/
noncomputable def pmeInitProfile (x : ℝ) : ℝ := (1 / 2 : ℝ) * Real.cos x + 1 / 2

/-- Definitional unfolding of `pmeInitProfile`. -/
lemma pmeInitProfile_def : pmeInitProfile = fun x ↦ (1 / 2 : ℝ) * Real.cos x + 1 / 2 := rfl

/-- Evaluation formula for `pmeInitProfile`. -/
@[simp, grind =] lemma pmeInitProfile_apply (x : ℝ) :
    pmeInitProfile x = (1 / 2 : ℝ) * Real.cos x + 1 / 2 := rfl

/-- `2π`-periodicity of `pmeInitProfile`. -/
theorem pmeInitProfile_periodic : Function.Periodic pmeInitProfile (2 * Real.pi) :=
  fun x ↦ by simp [Real.cos_add_two_pi]

/-- Nonnegativity `0 ≤ pmeInitProfile x`. -/
theorem pmeInitProfile_nonneg (x : ℝ) : 0 ≤ pmeInitProfile x := by
  rw [pmeInitProfile_apply]; linarith [Real.neg_one_le_cos x]

/-- Upper bound `pmeInitProfile x ≤ 1`. -/
theorem pmeInitProfile_le_one (x : ℝ) : pmeInitProfile x ≤ 1 := by
  rw [pmeInitProfile_apply]; linarith [Real.cos_le_one x]

/-- Peak value `pmeInitProfile 0 = 1`. -/
@[grind =] lemma pmeInitProfile_zero : pmeInitProfile 0 = 1 := by
  simp [pmeInitProfile_apply]; norm_num

/-- Degenerate zero `pmeInitProfile π = 0` at the boundary `x = ±π`. -/
@[grind =] lemma pmeInitProfile_pi : pmeInitProfile Real.pi = 0 := by
  simp [pmeInitProfile_apply]

/-- Degenerate zero `pmeInitProfile (-π) = 0` at the left endpoint `x = -π`. -/
@[grind =] lemma pmeInitProfile_neg_pi : pmeInitProfile (-Real.pi) = 0 := by
  simp [pmeInitProfile_apply]

private lemma cos_three_mul_eq (x : ℝ) :
    Real.cos (3 * x) = 4 * Real.cos x ^ 3 - 3 * Real.cos x := by
  rw [show 3 * x = 2 * x + x by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
  linear_combination -2 * Real.cos x * Real.sin_sq_add_cos_sq x

/-- Exact trigonometric harmonic expansion of `(pmeInitProfile x) ^ 3` into frequencies
`0, 1, 2, 3`. -/
theorem pmeInitProfile_cube_eq (x : ℝ) :
    (pmeInitProfile x) ^ 3 =
      5 / 16 + (15 / 32) * Real.cos x + (3 / 16) * Real.cos (2 * x) +
        (1 / 32) * Real.cos (3 * x) := by
  rw [pmeInitProfile_apply, Real.cos_two_mul, cos_three_mul_eq]
  ring

/-- Exact first and second derivatives of `x ↦ (pmeInitProfile x) ^ 3`. -/
theorem second_deriv_pmeInitProfile_cube (x : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ (pmeInitProfile z) ^ 3) y)
      (-(15 / 32) * Real.cos x - (3 / 4) * Real.cos (2 * x) - (9 / 32) * Real.cos (3 * x)) x := by
  have hd1 : ∀ y : ℝ, deriv (fun z ↦ (pmeInitProfile z) ^ 3) y =
      -(15 / 32) * Real.sin y - (3 / 8) * Real.sin (2 * y) - (3 / 32) * Real.sin (3 * y) := by
    intro y
    have hfun : (fun z ↦ (pmeInitProfile z) ^ 3) = fun z ↦
        5 / 16 + (15 / 32) * Real.cos z + (3 / 16) * Real.cos (2 * z) +
          (1 / 32) * Real.cos (3 * z) := funext pmeInitProfile_cube_eq
    rw [hfun]
    have hc1 : HasDerivAt (fun z ↦ (15 / 32 : ℝ) * Real.cos z)
        ((15 / 32 : ℝ) * (-Real.sin y)) y := (Real.hasDerivAt_cos y).const_mul _
    have hc2 : HasDerivAt (fun z ↦ (3 / 16 : ℝ) * Real.cos (2 * z))
        ((3 / 16 : ℝ) * ((-Real.sin (2 * y)) * 2)) y := by
      simpa using ((Real.hasDerivAt_cos (2 * y)).comp y
        ((hasDerivAt_id y).const_mul 2)).const_mul (3 / 16 : ℝ)
    have hc3 : HasDerivAt (fun z ↦ (1 / 32 : ℝ) * Real.cos (3 * z))
        ((1 / 32 : ℝ) * ((-Real.sin (3 * y)) * 3)) y := by
      simpa using ((Real.hasDerivAt_cos (3 * y)).comp y
        ((hasDerivAt_id y).const_mul 3)).const_mul (1 / 32 : ℝ)
    have hsum := (((hasDerivAt_const y (5 / 16 : ℝ)).add hc1).add hc2).add hc3
    convert hsum.deriv using 1; ring
  simp_rw [hd1]
  have hs1 : HasDerivAt (fun y ↦ -(15 / 32 : ℝ) * Real.sin y)
      (-(15 / 32 : ℝ) * Real.cos x) x := (Real.hasDerivAt_sin x).const_mul _
  have hs2 : HasDerivAt (fun y ↦ (3 / 8 : ℝ) * Real.sin (2 * y))
      ((3 / 8 : ℝ) * (Real.cos (2 * x) * 2)) x := by
    simpa using ((Real.hasDerivAt_sin (2 * x)).comp x
      ((hasDerivAt_id x).const_mul 2)).const_mul (3 / 8 : ℝ)
  have hs3 : HasDerivAt (fun y ↦ (3 / 32 : ℝ) * Real.sin (3 * y))
      ((3 / 32 : ℝ) * (Real.cos (3 * x) * 3)) x := by
    simpa using ((Real.hasDerivAt_sin (3 * x)).comp x
      ((hasDerivAt_id x).const_mul 3)).const_mul (3 / 32 : ℝ)
  convert (hs1.sub hs2).sub hs3 using 1; ring

/-- Classical 1D `2π`-periodic solution predicate for the porous medium equation `u_t = (u^3)_{xx}`
on time set `I`, requiring `2π`-periodicity in `x`, twice spatial differentiability of `u(t, ·)^3`,
and `HasDerivAt (fun τ ↦ u τ x) (deriv (deriv (fun y ↦ (u t y) ^ 3)) x) t`. -/
def IsPeriodicPMESolution (I : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ I, Function.Periodic (u t) (2 * Real.pi)) ∧
    ∀ t ∈ I, ∀ x : ℝ,
      DifferentiableAt ℝ (fun y ↦ (u t y) ^ 3) x ∧
      DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ (u t z) ^ 3) y) x ∧
      HasDerivAt (fun τ ↦ u τ x) (deriv (deriv (fun y ↦ (u t y) ^ 3)) x) t

/-- Definitional unfolding of `IsPeriodicPMESolution`. -/
lemma isPeriodicPMESolution_def (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    IsPeriodicPMESolution I u =
      ((∀ t ∈ I, Function.Periodic (u t) (2 * Real.pi)) ∧
        ∀ t ∈ I, ∀ x : ℝ,
          DifferentiableAt ℝ (fun y ↦ (u t y) ^ 3) x ∧
          DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ (u t z) ^ 3) y) x ∧
          HasDerivAt (fun τ ↦ u τ x) (deriv (deriv (fun y ↦ (u t y) ^ 3)) x) t) := rfl

/-- Characterization of `IsPeriodicPMESolution`. -/
@[simp, grind =] lemma isPeriodicPMESolution_iff {I : Set ℝ} {u : ℝ → ℝ → ℝ} :
    IsPeriodicPMESolution I u ↔
      (∀ t ∈ I, Function.Periodic (u t) (2 * Real.pi)) ∧
        ∀ t ∈ I, ∀ x : ℝ,
          DifferentiableAt ℝ (fun y ↦ (u t y) ^ 3) x ∧
          DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ (u t z) ^ 3) y) x ∧
          HasDerivAt (fun τ ↦ u τ x) (deriv (deriv (fun y ↦ (u t y) ^ 3)) x) t := Iff.rfl

/-- Domain monotonicity for `IsPeriodicPMESolution`. -/
theorem IsPeriodicPMESolution.mono {I₁ I₂ : Set ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsPeriodicPMESolution I₂ u) (hI : I₁ ⊆ I₂) : IsPeriodicPMESolution I₁ u :=
  ⟨fun t ht ↦ h.1 t (hI ht), fun t ht x ↦ h.2 t (hI ht) x⟩

/-- Positive non-vacuity witness: every constant profile `u(t, x) = c` is a global periodic
classical solution of `u_t = (u^3)_{xx}`. -/
theorem isPeriodicPMESolution_const (I : Set ℝ) (c : ℝ) :
    IsPeriodicPMESolution I (fun _ _ ↦ c) := by
  refine ⟨fun _ _ _ ↦ rfl, fun t _ x ↦ ?_⟩
  have hd1 : deriv (fun _ : ℝ ↦ c ^ 3) = fun _ ↦ 0 := funext fun y ↦ deriv_const y (c ^ 3)
  refine ⟨differentiableAt_const (c ^ 3), ?_, ?_⟩
  · rw [hd1]; exact differentiableAt_const 0
  · rw [hd1, deriv_const]; exact hasDerivAt_const t c

/-- Positive non-zero steady-state witness on `[0, T_f]` satisfying `0 ≤ u ≤ 1`. -/
theorem exists_nontrivial_isPeriodicPMESolution :
    ∃ u : ℝ → ℝ → ℝ, IsPeriodicPMESolution (Set.Icc 0 pmeFinalTime) u ∧
      (∀ t x, 0 ≤ u t x ∧ u t x ≤ 1) ∧ u 0 0 ≠ 0 :=
  ⟨fun _ _ ↦ 1 / 2, isPeriodicPMESolution_const _ _, fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
    by norm_num⟩

/-- Separation witnesses showing `IsPeriodicPMESolution` rejects:
(1) linear time growth `u(t, x) = t`, (2) stationary `u(t, x) = pmeInitProfile x`,
(3) the linear heat eigenmode `u(t, x) = exp(-t) cos x`, and (4) non-periodic `u(t, x) = x`. -/
theorem not_isPeriodicPMESolution_witnesses :
    ¬ IsPeriodicPMESolution (Set.Icc 0 pmeFinalTime) (fun t _ ↦ t) ∧
      ¬ IsPeriodicPMESolution (Set.Icc 0 pmeFinalTime) (fun _ x ↦ pmeInitProfile x) ∧
      ¬ IsPeriodicPMESolution {0} (fun t x ↦ Real.exp (-t) * Real.cos x) ∧
      ¬ IsPeriodicPMESolution {0} (fun _ x ↦ x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨_, _, ht⟩ := h.2 0 ⟨le_rfl, pmeFinalTime_pos.le⟩ 0
    have hd1 : deriv (fun _ : ℝ ↦ (0 : ℝ) ^ 3) = fun _ ↦ 0 :=
      funext fun y ↦ deriv_const y ((0 : ℝ) ^ 3)
    rw [hd1, deriv_const] at ht
    exact one_ne_zero (ht.unique (hasDerivAt_id 0)).symm
  · intro h
    obtain ⟨_, _, ht⟩ := h.2 0 ⟨le_rfl, pmeFinalTime_pos.le⟩ 0
    have h2 : deriv (deriv (fun y ↦ (pmeInitProfile y) ^ 3)) 0 = -(3 / 2 : ℝ) := by
      have hd := (second_deriv_pmeInitProfile_cube 0).deriv
      rw [mul_zero, mul_zero, Real.cos_zero] at hd
      linarith
    rw [h2] at ht
    have h0 := ht.unique (hasDerivAt_const (0 : ℝ) (pmeInitProfile 0))
    norm_num at h0
  · intro h
    obtain ⟨_, _, ht⟩ := h.2 0 rfl 0
    have hcube : (fun y : ℝ ↦ (Real.exp (-0) * Real.cos y) ^ 3) = fun y ↦ Real.cos y ^ 3 := by
      ext y; simp
    have hd1 : deriv (fun z ↦ Real.cos z ^ 3) =
        fun y ↦ -3 * Real.cos y ^ 2 * Real.sin y := by
      ext y
      have h' := (Real.hasDerivAt_cos y).pow 3
      change HasDerivAt (fun z ↦ Real.cos z ^ 3) _ y at h'
      convert h'.deriv using 1; ring
    have hd2 : deriv (deriv (fun y ↦ Real.cos y ^ 3)) 0 = -3 := by
      rw [hd1]
      have hsq : HasDerivAt (fun y ↦ (-3 : ℝ) * Real.cos y ^ 2) 0 0 := by
        have h' := ((Real.hasDerivAt_cos 0).pow 2).const_mul (-3 : ℝ)
        change HasDerivAt (fun y ↦ (-3 : ℝ) * Real.cos y ^ 2) _ 0 at h'
        simpa using h'
      have hprod := (hsq.mul (Real.hasDerivAt_sin 0)).deriv
      simp only [Real.sin_zero, Real.cos_zero, mul_zero, zero_add, one_pow, mul_one] at hprod
      exact hprod
    rw [hcube, hd2] at ht
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t) * Real.cos 0) (-1) 0 := by
      simpa using ((hasDerivAt_neg (0 : ℝ)).exp).mul_const (Real.cos 0)
    have heq := ht.unique hexp
    norm_num at heq
  · intro h
    have hper := h.1 0 rfl 0
    linarith [Real.pi_pos]

end PMEContinuous

section PMESpectral

/-- Fourier spectral semi-discrete RHS for the porous medium equation `u_t = (u^3)_{xx}`:
`f(u) = D_xx (u^3)`. -/
noncomputable def pmeSpectralRHS (N : ℕ) [NeZero N]
    (u : EuclideanSpace ℝ (ZMod N)) : EuclideanSpace ℝ (ZMod N) :=
  WithLp.toLp 2 (Matrix.fourierDiffMatrix2 N *ᵥ fun j ↦ u j ^ 3)

/-- Definitional unfolding of `pmeSpectralRHS`. -/
lemma pmeSpectralRHS_def (N : ℕ) [NeZero N] :
    pmeSpectralRHS N = fun u : EuclideanSpace ℝ (ZMod N) ↦
      WithLp.toLp 2 (Matrix.fourierDiffMatrix2 N *ᵥ fun j ↦ u j ^ 3) := rfl

/-- Evaluation formula for `pmeSpectralRHS`. -/
@[simp, grind =] lemma pmeSpectralRHS_apply (N : ℕ) [NeZero N]
    (u : EuclideanSpace ℝ (ZMod N)) :
    pmeSpectralRHS N u = WithLp.toLp 2 (Matrix.fourierDiffMatrix2 N *ᵥ fun j ↦ u j ^ 3) := rfl

/-- Exact Fréchet Jacobian `3 • (D_xx ∘ diag(u^2))` of `pmeSpectralRHS` at state `u`. -/
noncomputable def pmeSpectralJacobian (N : ℕ) [NeZero N]
    (u : EuclideanSpace ℝ (ZMod N)) :
    EuclideanSpace ℝ (ZMod N) →L[ℝ] EuclideanSpace ℝ (ZMod N) :=
  (3 : ℝ) • ((Matrix.fourierDiffCLM2 N).comp (diagMulCLM (fun j ↦ u j ^ 2)))

/-- Definitional unfolding of `pmeSpectralJacobian`. -/
lemma pmeSpectralJacobian_def (N : ℕ) [NeZero N] (u : EuclideanSpace ℝ (ZMod N)) :
    pmeSpectralJacobian N u =
      (3 : ℝ) • ((Matrix.fourierDiffCLM2 N).comp (diagMulCLM (fun j ↦ u j ^ 2))) := rfl

/-- Evaluation formula for `pmeSpectralJacobian`. -/
@[simp, grind =] lemma pmeSpectralJacobian_apply (N : ℕ) [NeZero N]
    (u v : EuclideanSpace ℝ (ZMod N)) :
    pmeSpectralJacobian N u v =
      (3 : ℝ) • Matrix.fourierDiffCLM2 N (diagMulCLM (fun j ↦ u j ^ 2) v) := rfl

/-- `pmeSpectralJacobian N u` is the exact Fréchet derivative of `pmeSpectralRHS N` at every
state `u : EuclideanSpace ℝ (ZMod N)`. -/
theorem hasFDerivAt_pmeSpectralRHS (N : ℕ) [NeZero N] (u : EuclideanSpace ℝ (ZMod N)) :
    HasFDerivAt (pmeSpectralRHS N) (pmeSpectralJacobian N u) u := by
  have hcube := hasFDerivAt_toLp_pow 3 u
  have hlin := (Matrix.fourierDiffCLM2 N).hasFDerivAt
    (x := WithLp.toLp 2 (fun j ↦ u j ^ 3))
  have hcomp := hlin.comp u hcube
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
    ext j; simp [pmeSpectralRHS_apply, Matrix.fourierDiffCLM2_apply])).congr_fderiv ?_
  ext v j
  simp [pmeSpectralJacobian_apply, Matrix.fourierDiffCLM2_apply]

/-- Operator-norm bound `‖pmeSpectralJacobian N u‖ ≤ 3 * (N / 2)^2 * M^2` when `∀ j, |u j| ≤ M`. -/
theorem norm_pmeSpectralJacobian_le (N : ℕ) [NeZero N] (u : EuclideanSpace ℝ (ZMod N))
    {M : ℝ} (hu : ∀ j : ZMod N, |u j| ≤ M) :
    ‖pmeSpectralJacobian N u‖ ≤ 3 * ((N : ℝ) / 2) ^ 2 * M ^ 2 := by
  rw [pmeSpectralJacobian_def, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hdiag : ‖diagMulCLM (fun j : ZMod N ↦ u j ^ 2)‖ ≤ M ^ 2 :=
    norm_diagMulCLM_le (sq_nonneg M) fun j ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu j) 2
  have hmul : ‖(Matrix.fourierDiffCLM2 N).comp (diagMulCLM (fun j ↦ u j ^ 2))‖ ≤
      ((N : ℝ) / 2) ^ 2 * M ^ 2 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (Matrix.norm_fourierDiffCLM2_le N) hdiag (norm_nonneg _) (by positivity))
  linarith

/-- Grid-sampled initial datum `u₀(x_j) = (1 / 2) cos(2π j / N) + 1 / 2` on `ZMod N`. -/
noncomputable def pmeInitGrid (N : ℕ) : EuclideanSpace ℝ (ZMod N) :=
  WithLp.toLp 2 (fun j : ZMod N ↦ (1 / 2 : ℝ) * Matrix.gridCos N 1 j + 1 / 2)

/-- Definitional unfolding of `pmeInitGrid`. -/
lemma pmeInitGrid_def (N : ℕ) :
    pmeInitGrid N = WithLp.toLp 2 (fun j : ZMod N ↦ (1 / 2 : ℝ) * Matrix.gridCos N 1 j + 1 / 2) :=
  rfl

/-- Evaluation formula for `pmeInitGrid`. -/
@[simp, grind =] lemma pmeInitGrid_apply (N : ℕ) (j : ZMod N) :
    pmeInitGrid N j = (1 / 2 : ℝ) * Matrix.gridCos N 1 j + 1 / 2 := rfl

/-- Agreement of `pmeInitGrid N` with `pmeInitProfile` at grid nodes `x_j = 2π j / N`. -/
theorem pmeInitGrid_eq_pmeInitProfile (N : ℕ) (j : ZMod N) :
    pmeInitGrid N j = pmeInitProfile (2 * Real.pi * (j.val : ℝ) / (N : ℝ)) := by
  simp [pmeInitGrid_apply, Matrix.gridCos_apply, pmeInitProfile_apply]

/-- Bounds `0 ≤ pmeInitGrid N j ≤ 1` at every grid point. -/
theorem pmeInitGrid_bounds (N : ℕ) (j : ZMod N) : 0 ≤ pmeInitGrid N j ∧ pmeInitGrid N j ≤ 1 := by
  rw [pmeInitGrid_eq_pmeInitProfile]
  exact ⟨pmeInitProfile_nonneg _, pmeInitProfile_le_one _⟩

/-- For even `N`, `pmeInitGrid N` attains the degenerate zero `0` at `j = N / 2`. -/
theorem pmeInitGrid_half_of_even {N : ℕ} [NeZero N] (hN : 2 ∣ N) :
    pmeInitGrid N ((N / 2 : ℕ) : ZMod N) = 0 := by
  rw [pmeInitGrid_eq_pmeInitProfile]
  have hlt : N / 2 < N := Nat.div_lt_self (NeZero.pos N) one_lt_two
  have hval : (((N / 2 : ℕ) : ZMod N).val : ℝ) = (N : ℝ) / 2 := by
    rw [ZMod.val_natCast_of_lt hlt]
    have h2 : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hN
    linarith
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [hval, show 2 * Real.pi * ((N : ℝ) / 2) / (N : ℝ) = Real.pi by field_simp]
  exact pmeInitProfile_pi

/-- Exact spectral differentiation of `(pmeInitGrid N)^3` for all `N ≥ 6` (including `N ≥ 7` and all
`N ∈ studyGridSizes`): `pmeSpectralRHS N (pmeInitGrid N)` agrees with `(u₀^3)''(x_j)` at every
grid node `x_j = 2π j / N`. -/
theorem pmeSpectralRHS_pmeInitGrid_eq_cont {N : ℕ} [NeZero N] (hN : 6 ≤ N) (j : ZMod N) :
    pmeSpectralRHS N (pmeInitGrid N) j =
      deriv (deriv (fun y ↦ (pmeInitProfile y) ^ 3))
        (2 * Real.pi * (j.val : ℝ) / (N : ℝ)) := by
  have hcube : (fun i : ZMod N ↦ pmeInitGrid N i ^ 3) =
      (5 / 16 : ℝ) • (fun _ : ZMod N ↦ (1 : ℝ)) + (15 / 32 : ℝ) • Matrix.gridCos N 1 +
        (3 / 16 : ℝ) • Matrix.gridCos N 2 + (1 / 32 : ℝ) • Matrix.gridCos N 3 := by
    ext i
    rw [pmeInitGrid_eq_pmeInitProfile, pmeInitProfile_cube_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.gridCos_apply]
    have hx1 : 2 * Real.pi * ((1 : ℤ) : ℝ) * (i.val : ℝ) / (N : ℝ) =
        2 * Real.pi * (i.val : ℝ) / (N : ℝ) := by push_cast; ring
    have hx2 : 2 * Real.pi * ((2 : ℤ) : ℝ) * (i.val : ℝ) / (N : ℝ) =
        2 * (2 * Real.pi * (i.val : ℝ) / (N : ℝ)) := by push_cast; ring
    have hx3 : 2 * Real.pi * ((3 : ℤ) : ℝ) * (i.val : ℝ) / (N : ℝ) =
        3 * (2 * Real.pi * (i.val : ℝ) / (N : ℝ)) := by push_cast; ring
    rw [hx1, hx2, hx3]; ring
  have h1 : 2 * |(1 : ℤ)| ≤ (N : ℤ) := by norm_num; omega
  have h2 : 2 * |(2 : ℤ)| ≤ (N : ℤ) := by norm_num; omega
  have h3 : 2 * |(3 : ℤ)| ≤ (N : ℤ) := by norm_num; omega
  have hmul : Matrix.fourierDiffMatrix2 N *ᵥ (fun i : ZMod N ↦ pmeInitGrid N i ^ 3) =
      -(15 / 32 : ℝ) • Matrix.gridCos N 1 - (3 / 4 : ℝ) • Matrix.gridCos N 2 -
        (9 / 32 : ℝ) • Matrix.gridCos N 3 := by
    rw [hcube, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.fourierDiffMatrix2_mulVec_const, Matrix.fourierDiffMatrix2_mulVec_gridCos N h1,
      Matrix.fourierDiffMatrix2_mulVec_gridCos N h2, Matrix.fourierDiffMatrix2_mulVec_gridCos N h3]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    norm_num; ring
  have hcont := (second_deriv_pmeInitProfile_cube (2 * Real.pi * (j.val : ℝ) / (N : ℝ))).deriv
  rw [pmeSpectralRHS_apply, PiLp.toLp_apply, hmul, hcont]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.gridCos_apply]
  have hx1 : 2 * Real.pi * ((1 : ℤ) : ℝ) * (j.val : ℝ) / (N : ℝ) =
      2 * Real.pi * (j.val : ℝ) / (N : ℝ) := by push_cast; ring
  have hx2 : 2 * Real.pi * ((2 : ℤ) : ℝ) * (j.val : ℝ) / (N : ℝ) =
      2 * (2 * Real.pi * (j.val : ℝ) / (N : ℝ)) := by push_cast; ring
  have hx3 : 2 * Real.pi * ((3 : ℤ) : ℝ) * (j.val : ℝ) / (N : ℝ) =
      3 * (2 * Real.pi * (j.val : ℝ) / (N : ℝ)) := by push_cast; ring
  rw [hx1, hx2, hx3]

/-- Exact spectral differentiation of `(pmeInitGrid N)^3` on every `N ∈ studyGridSizes`. -/
theorem pmeSpectralRHS_pmeInitGrid_study {N : ℕ} (hN : N ∈ studyGridSizes) :
    have : NeZero N := ⟨(pos_of_mem_studyGridSizes hN).ne'⟩
    ∀ j : ZMod N, pmeSpectralRHS N (pmeInitGrid N) j =
      deriv (deriv (fun y ↦ (pmeInitProfile y) ^ 3))
        (2 * Real.pi * (j.val : ℝ) / (N : ℝ)) := by
  have : NeZero N := ⟨(pos_of_mem_studyGridSizes hN).ne'⟩
  have h6 : 6 ≤ N := by rw [mem_studyGridSizes_iff] at hN; omega
  exact pmeSpectralRHS_pmeInitGrid_eq_cont h6

end PMESpectral

section PMEStabilization

/-- Dominant linear differential operator `L = D_xx` for the porous medium equation. -/
noncomputable def pmeDomOp (N : ℕ) [NeZero N] :
    EuclideanSpace ℝ (ZMod N) →L[ℝ] EuclideanSpace ℝ (ZMod N) :=
  Matrix.fourierDiffCLM2 N

/-- Definitional unfolding of `pmeDomOp`. -/
lemma pmeDomOp_def (N : ℕ) [NeZero N] : pmeDomOp N = Matrix.fourierDiffCLM2 N := rfl

/-- Evaluation formula for `pmeDomOp`. -/
@[simp, grind =] lemma pmeDomOp_apply (N : ℕ) [NeZero N] (v : EuclideanSpace ℝ (ZMod N)) :
    pmeDomOp N v = Matrix.fourierDiffCLM2 N v := rfl

/-- Dissipativity of `pmeDomOp N = D_xx`: `⟪D_xx v, v⟫ ≤ 0`. -/
theorem inner_pmeDomOp_self_nonpos (N : ℕ) [NeZero N] (v : EuclideanSpace ℝ (ZMod N)) :
    inner ℝ (pmeDomOp N v) v ≤ 0 := by
  rw [pmeDomOp_apply]
  exact Matrix.inner_fourierDiffCLM2_self_nonpos N v

/-- `pmeDomOp N = D_xx` satisfies `IsContractiveBoundedDeriv` with Lipschitz constant
`L = (N / 2) ^ 2 > 0` for every grid size `N ≥ 1`. -/
theorem isContractiveBoundedDeriv_pmeDomOp (N : ℕ) [NeZero N] :
    IsContractiveBoundedDeriv (pmeDomOp N) (fun _ ↦ pmeDomOp N) (((N : ℝ) / 2) ^ 2) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine ⟨fun u v ↦ ?_, by positivity, fun _ ↦ (pmeDomOp N).hasFDerivAt, fun _ ↦ ?_⟩
  · rw [← map_sub]
    exact inner_pmeDomOp_self_nonpos N (u - v)
  · rw [pmeDomOp_def]
    exact Matrix.norm_fourierDiffCLM2_le N

/-- Differential-operator EIN stabilization matrix `Φ_EIN = (I - c • D_xx)⁻¹` for the porous
medium equation, well-defined for all `N ≥ 1` and `0 ≤ c`. -/
noncomputable def pmePhiEIN (N : ℕ) [NeZero N] {c : ℝ} (hc : 0 ≤ c) :
    EuclideanSpace ℝ (ZMod N) →L[ℝ] EuclideanSpace ℝ (ZMod N) :=
  (ButcherTableau.dissipativeResolventEquiv (pmeDomOp N)
    (inner_pmeDomOp_self_nonpos N) hc).symm.toContinuousLinearMap

/-- Definitional unfolding of `pmePhiEIN`. -/
lemma pmePhiEIN_def (N : ℕ) [NeZero N] {c : ℝ} (hc : 0 ≤ c) :
    pmePhiEIN N hc = (ButcherTableau.dissipativeResolventEquiv (pmeDomOp N)
      (inner_pmeDomOp_self_nonpos N) hc).symm.toContinuousLinearMap := rfl

/-- Right-inverse identity `(I - c • D_xx) * Φ_EIN = 1` for the porous medium equation. -/
theorem mul_pmePhiEIN (N : ℕ) [NeZero N] {c : ℝ} (hc : 0 ≤ c) :
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) - c • pmeDomOp N) *
      pmePhiEIN N hc = 1 :=
  ButcherTableau.dissipativeResolventEquiv_mul_symm (pmeDomOp N)
    (inner_pmeDomOp_self_nonpos N) hc

/-- Left-inverse identity `Φ_EIN * (I - c • D_xx) = 1` for the porous medium equation. -/
theorem pmePhiEIN_mul (N : ℕ) [NeZero N] {c : ℝ} (hc : 0 ≤ c) :
    pmePhiEIN N hc *
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) - c • pmeDomOp N) = 1 :=
  ButcherTableau.dissipativeResolventEquiv_symm_mul (pmeDomOp N)
    (inner_pmeDomOp_self_nonpos N) hc

/-- Unconditional resolvent contraction `‖Φ_EIN‖ ≤ 1` for the porous medium equation across all
grid sizes `N ≥ 1` and all nonnegative `c = α * dt ≥ 0`. -/
theorem norm_pmePhiEIN_le_one (N : ℕ) [NeZero N] {c : ℝ} (hc : 0 ≤ c) : ‖pmePhiEIN N hc‖ ≤ 1 :=
  ButcherTableau.norm_dissipativeResolventEquiv_le_one (pmeDomOp N)
    (inner_pmeDomOp_self_nonpos N) hc

/-- Unconditional existence and `‖Φ_EIN‖ ≤ 1` bound for the porous medium equation across all
`N ≥ 1`, all `sdirk2/3/4` diagonal coefficients, and all `dt ∈ studyTimeSteps`. -/
theorem pmePhiEIN_study_params (N : ℕ) [NeZero N] {α dt : ℝ}
    (hα : α = sdirk2Diag ∨ α = sdirk3Diag ∨ α = sdirk4Diag) (hdt : dt ∈ studyTimeSteps) :
    ∃ hc : 0 ≤ α * dt,
      ‖pmePhiEIN N hc‖ ≤ 1 ∧
      pmePhiEIN N hc *
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) - (α * dt) • pmeDomOp N) = 1 := by
  have hc : 0 ≤ α * dt := mul_nonneg (sdirkDiag_bounds hα).1.le (pos_of_mem_studyTimeSteps hdt).le
  exact ⟨hc, norm_pmePhiEIN_le_one N hc, pmePhiEIN_mul N hc⟩

/-- Unconditional injectivity of `I - c • pmeSpectralJacobian N u` for all `N ≥ 1`, all `0 ≤ c`,
and every state `u : EuclideanSpace ℝ (ZMod N)` (using nonnegativity of `3 * u_j^2`). -/
theorem injective_id_sub_smul_pmeSpectralJacobian (N : ℕ) [NeZero N]
    (u : EuclideanSpace ℝ (ZMod N)) {c : ℝ} (hc : 0 ≤ c) :
    Function.Injective (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) -
      c • pmeSpectralJacobian N u) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv_eq : v = (3 * c) • Matrix.fourierDiffCLM2 N (diagMulCLM (fun j ↦ u j ^ 2) v) := by
    have h0 : v - c • pmeSpectralJacobian N u v = 0 := hv
    rw [pmeSpectralJacobian_apply, smul_smul, mul_comm c 3] at h0
    exact sub_eq_zero.mp h0
  let y : EuclideanSpace ℝ (ZMod N) := diagMulCLM (fun j ↦ u j ^ 2) v
  have hinner_lhs : inner ℝ v y = ∑ j : ZMod N, u j ^ 2 * v j ^ 2 := by
    rw [PiLp.inner_apply]
    simp only [y, diagMulCLM_apply, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hinner_rhs : inner ℝ v y = (3 * c) * inner ℝ (Matrix.fourierDiffCLM2 N y) y := by
    conv_lhs => rw [hv_eq]
    rw [real_inner_smul_left]
  have hnonneg : 0 ≤ ∑ j : ZMod N, u j ^ 2 * v j ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hnonpos : (3 * c) * inner ℝ (Matrix.fourierDiffCLM2 N y) y ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (Matrix.inner_fourierDiffCLM2_self_nonpos N y)
  have hsum0 : ∑ j : ZMod N, u j ^ 2 * v j ^ 2 = 0 := by linarith
  have hterm0 : ∀ j : ZMod N, u j ^ 2 * v j ^ 2 = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)).mp
      hsum0 j (Finset.mem_univ j)
  have hy0 : y = 0 := by
    ext j
    have hsq0 : (u j ^ 2 * v j) ^ 2 = 0 := by
      have hj := hterm0 j
      calc (u j ^ 2 * v j) ^ 2 = u j ^ 2 * (u j ^ 2 * v j ^ 2) := by ring
        _ = 0 := by rw [hj, mul_zero]
    simpa [y, diagMulCLM_apply] using sq_eq_zero_iff.mp hsq0
  rw [hv_eq]
  change (3 * c) • Matrix.fourierDiffCLM2 N y = 0
  rw [hy0, map_zero, smul_zero]

/-- Unconditional continuous linear equivalence for `I - c • pmeSpectralJacobian N u` across all
`N ≥ 1`, all `0 ≤ c`, and all states `u`. -/
noncomputable def pmeJacobianResolventEquiv (N : ℕ) [NeZero N]
    (u : EuclideanSpace ℝ (ZMod N)) {c : ℝ} (hc : 0 ≤ c) :
    EuclideanSpace ℝ (ZMod N) ≃L[ℝ] EuclideanSpace ℝ (ZMod N) :=
  (LinearEquiv.ofInjectiveEndo
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) -
      c • pmeSpectralJacobian N u).toLinearMap
    (injective_id_sub_smul_pmeSpectralJacobian N u hc)).toContinuousLinearEquiv

/-- Definitional unfolding of `pmeJacobianResolventEquiv`. -/
lemma pmeJacobianResolventEquiv_def (N : ℕ) [NeZero N] (u : EuclideanSpace ℝ (ZMod N))
    {c : ℝ} (hc : 0 ≤ c) :
    pmeJacobianResolventEquiv N u hc =
      (LinearEquiv.ofInjectiveEndo
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) -
          c • pmeSpectralJacobian N u).toLinearMap
        (injective_id_sub_smul_pmeSpectralJacobian N u hc)).toContinuousLinearEquiv := rfl

/-- Evaluation formula for `pmeJacobianResolventEquiv`: `(I - c • J(u)) v`. -/
@[simp, grind =] lemma pmeJacobianResolventEquiv_apply (N : ℕ) [NeZero N]
    (u : EuclideanSpace ℝ (ZMod N)) {c : ℝ} (hc : 0 ≤ c) (v : EuclideanSpace ℝ (ZMod N)) :
    pmeJacobianResolventEquiv N u hc v = v - c • pmeSpectralJacobian N u v := rfl

/-- Coercion of `pmeJacobianResolventEquiv N u hc` to a continuous linear map equals
`I - c • pmeSpectralJacobian N u`. -/
lemma pmeJacobianResolventEquiv_toContinuousLinearMap (N : ℕ) [NeZero N]
    (u : EuclideanSpace ℝ (ZMod N)) {c : ℝ} (hc : 0 ≤ c) :
    (pmeJacobianResolventEquiv N u hc :
      EuclideanSpace ℝ (ZMod N) →L[ℝ] EuclideanSpace ℝ (ZMod N)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) - c • pmeSpectralJacobian N u := rfl

/-- Static Jacobian stabilization operator `Φ_J = (I - c • pmeSpectralJacobian N u)⁻¹` for the
porous medium equation, unconditionally well-defined for all `N ≥ 1`, `0 ≤ c`, and states `u`. -/
noncomputable def pmePhiJ (N : ℕ) [NeZero N] (u : EuclideanSpace ℝ (ZMod N))
    {c : ℝ} (hc : 0 ≤ c) :
    EuclideanSpace ℝ (ZMod N) →L[ℝ] EuclideanSpace ℝ (ZMod N) :=
  (pmeJacobianResolventEquiv N u hc).symm.toContinuousLinearMap

/-- Definitional unfolding of `pmePhiJ`. -/
lemma pmePhiJ_def (N : ℕ) [NeZero N] (u : EuclideanSpace ℝ (ZMod N)) {c : ℝ} (hc : 0 ≤ c) :
    pmePhiJ N u hc = (pmeJacobianResolventEquiv N u hc).symm.toContinuousLinearMap := rfl

/-- Right-inverse identity `(I - c • pmeSpectralJacobian N u) * Φ_J = 1`. -/
theorem mul_pmePhiJ (N : ℕ) [NeZero N] (u : EuclideanSpace ℝ (ZMod N)) {c : ℝ} (hc : 0 ≤ c) :
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) - c • pmeSpectralJacobian N u) *
      pmePhiJ N u hc = 1 :=
  ContinuousLinearMap.ext fun w ↦ (pmeJacobianResolventEquiv N u hc).apply_symm_apply w

/-- Left-inverse identity `Φ_J * (I - c • pmeSpectralJacobian N u) = 1`. -/
theorem pmePhiJ_mul (N : ℕ) [NeZero N] (u : EuclideanSpace ℝ (ZMod N)) {c : ℝ} (hc : 0 ≤ c) :
    pmePhiJ N u hc *
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) - c • pmeSpectralJacobian N u) = 1 :=
  ContinuousLinearMap.ext fun v ↦ (pmeJacobianResolventEquiv N u hc).symm_apply_apply v

/-- Unconditional invertibility `IsUnit (I - c • pmeSpectralJacobian N u)` for all `N ≥ 1`,
`0 ≤ c`, and states `u` (including `u = pmeInitGrid N`, `N = 50`, `dt = 10⁻²`, `sdirk4Diag`). -/
theorem isUnit_id_sub_smul_pmeSpectralJacobian (N : ℕ) [NeZero N]
    (u : EuclideanSpace ℝ (ZMod N)) {c : ℝ} (hc : 0 ≤ c) :
    IsUnit (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) -
      c • pmeSpectralJacobian N u) :=
  ⟨⟨ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) - c • pmeSpectralJacobian N u,
      pmePhiJ N u hc, mul_pmePhiJ N u hc, pmePhiJ_mul N u hc⟩,
    rfl⟩

/-- Unconditional existence and invertibility of `pmePhiJ N u hc` across all `N ≥ 1`, all states
`u` (including `pmeInitGrid N`), all `sdirk2/3/4` diagonal coefficients, and all
`dt ∈ studyTimeSteps`, even when `α * dt * ‖pmeSpectralJacobian N u‖ > 1`. -/
theorem pmePhiJ_study_params (N : ℕ) [NeZero N] (u : EuclideanSpace ℝ (ZMod N)) {α dt : ℝ}
    (hα : α = sdirk2Diag ∨ α = sdirk3Diag ∨ α = sdirk4Diag) (hdt : dt ∈ studyTimeSteps) :
    ∃ hc : 0 ≤ α * dt,
      IsUnit (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) -
        (α * dt) • pmeSpectralJacobian N u) ∧
      pmePhiJ N u hc *
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) -
          (α * dt) • pmeSpectralJacobian N u) = 1 := by
  have hc : 0 ≤ α * dt := mul_nonneg (sdirkDiag_bounds hα).1.le (pos_of_mem_studyTimeSteps hdt).le
  exact ⟨hc, isUnit_id_sub_smul_pmeSpectralJacobian N u hc, pmePhiJ_mul N u hc⟩

end PMEStabilization

section SDIRK4NyquistInstability

/-- SDIRK4 stiffness threshold on the `N_x = 50`, `dt = 10⁻²` porous medium discretization:
`‖D_xx‖ = 625`, `sdirk4Diag * dt * ‖D_xx‖ = sdirk4Diag * 6.25 > 6.25 > 1`, and at the unit peak
state `u ≡ 1`, `‖pmeSpectralJacobian 50 u‖ = 1875` with `sdirk4Diag * dt * 1875 > 18 > 1`. -/
theorem sdirk4_pme_nyquist_stiffness_threshold :
    let dt : ℝ := (10 : ℝ) ^ (-2 : ℤ)
    let uOne : EuclideanSpace ℝ (ZMod 50) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    ‖Matrix.fourierDiffCLM2 50‖ = 625 ∧
      (1 : ℝ) < 25 / 4 ∧
      25 / 4 < sdirk4Diag * dt * ‖Matrix.fourierDiffCLM2 50‖ ∧
      pmeSpectralJacobian 50 uOne = (3 : ℝ) • Matrix.fourierDiffCLM2 50 ∧
      ‖pmeSpectralJacobian 50 uOne‖ = 1875 ∧
      (18 : ℝ) < sdirk4Diag * dt * ‖pmeSpectralJacobian 50 uOne‖ := by
  intro dt uOne
  have hnorm2 : ‖Matrix.fourierDiffCLM2 50‖ = 625 := by
    have h := Matrix.norm_fourierDiffCLM2_of_even (N := 50) ⟨25, rfl⟩
    norm_num at h; exact h
  have hjac : pmeSpectralJacobian 50 uOne = (3 : ℝ) • Matrix.fourierDiffCLM2 50 := by
    have hu : (fun j : ZMod 50 ↦ uOne j ^ 2) = fun _ ↦ (1 : ℝ) := by ext j; simp [uOne]
    rw [pmeSpectralJacobian_def, hu, diagMulCLM_one]
    ext v j; simp
  have hnormJ : ‖pmeSpectralJacobian 50 uOne‖ = 1875 := by
    rw [hjac, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hnorm2]; norm_num
  have hdt : dt = 1 / 100 := by dsimp only [dt]; norm_num
  refine ⟨hnorm2, by norm_num, ?_, hjac, hnormJ, ?_⟩
  · rw [hnorm2, hdt]; nlinarith [one_lt_sdirk4Diag]
  · rw [hnormJ, hdt]; nlinarith [one_lt_sdirk4Diag]

/-- SDIRK4 explicit fixed-point instability at `N_x = 50`, `dt = 10⁻²`: on the Nyquist mode
`nyquistVec 50`, explicit correction iterations on both `D_xx` (`pmeDomOp 50`) and the peak
Jacobian `3 • D_xx` diverge exponentially (`‖y_{[k]}‖ → ∞`). -/
theorem sdirk4_pme_explicit_nyquist_diverges :
    let dt : ℝ := (10 : ℝ) ^ (-2 : ℤ)
    let v : EuclideanSpace ℝ (ZMod 50) := WithLp.toLp 2 (Matrix.nyquistVec 50)
    let uOne : EuclideanSpace ℝ (ZMod 50) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    v ≠ 0 ∧
      pmeDomOp 50 v = -(625 : ℝ) • v ∧
      (∀ k : ℕ, ButcherTableau.explicitCorrIter (pmeDomOp 50) dt sdirk4Diag 0 v k =
        (-(sdirk4Diag * (25 / 4))) ^ k • v) ∧
      Filter.Tendsto
        (fun k ↦ ‖ButcherTableau.explicitCorrIter (pmeDomOp 50) dt sdirk4Diag 0 v k‖)
        Filter.atTop Filter.atTop ∧
      (∀ k : ℕ, ButcherTableau.explicitCorrIter (fun y ↦ pmeSpectralJacobian 50 uOne y)
          dt sdirk4Diag 0 v k = (-(sdirk4Diag * (75 / 4))) ^ k • v) ∧
      Filter.Tendsto
        (fun k ↦ ‖ButcherTableau.explicitCorrIter (fun y ↦ pmeSpectralJacobian 50 uOne y)
          dt sdirk4Diag 0 v k‖)
        Filter.atTop Filter.atTop := by
  intro dt v uOne
  have hv_ne : v ≠ 0 := by
    intro h0
    have hpt := congrArg (fun u : EuclideanSpace ℝ (ZMod 50) ↦ u 0) h0
    simp [v] at hpt
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hnyq : pmeDomOp 50 v = -(625 : ℝ) • v := by
    have h := Matrix.fourierDiffCLM2_nyquist (N := 50) ⟨25, rfl⟩
    norm_num at h
    simpa [pmeDomOp_apply, v, neg_smul] using h
  have hdt : dt = 1 / 100 := by dsimp only [dt]; norm_num
  have hiter_dom : ∀ k : ℕ,
      ButcherTableau.explicitCorrIter (pmeDomOp 50) dt sdirk4Diag 0 v k =
        (-(sdirk4Diag * (25 / 4))) ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [ButcherTableau.explicitCorrIter_succ, ButcherTableau.explicitCorrStep_apply, ih,
        map_smul, hnyq, smul_smul, smul_smul, zero_add, hdt, pow_succ']
      congr 1; ring
  have hjac : pmeSpectralJacobian 50 uOne = (3 : ℝ) • pmeDomOp 50 := by
    have hu : (fun j : ZMod 50 ↦ uOne j ^ 2) = fun _ ↦ (1 : ℝ) := by ext j; simp [uOne]
    rw [pmeSpectralJacobian_def, hu, diagMulCLM_one]
    ext w j; simp [pmeDomOp_def]
  have hiter_jac : ∀ k : ℕ,
      ButcherTableau.explicitCorrIter (fun y ↦ pmeSpectralJacobian 50 uOne y)
          dt sdirk4Diag 0 v k =
        (-(sdirk4Diag * (75 / 4))) ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [ButcherTableau.explicitCorrIter_succ, ButcherTableau.explicitCorrStep_apply, ih, hjac,
        smul_apply, map_smul, hnyq, smul_smul, smul_smul, smul_smul, zero_add, hdt, pow_succ']
      congr 1; ring
  have hgt1 : 1 < sdirk4Diag * (25 / 4) := by nlinarith [one_lt_sdirk4Diag]
  have hgt2 : 1 < sdirk4Diag * (75 / 4) := by nlinarith [one_lt_sdirk4Diag]
  have htend_dom : Filter.Tendsto
      (fun k ↦ ‖ButcherTableau.explicitCorrIter (pmeDomOp 50) dt sdirk4Diag 0 v k‖)
      Filter.atTop Filter.atTop := by
    have heq : (fun k ↦ ‖ButcherTableau.explicitCorrIter (pmeDomOp 50) dt sdirk4Diag 0 v k‖) =
        fun k ↦ (sdirk4Diag * (25 / 4)) ^ k * ‖v‖ := by
      ext k
      rw [hiter_dom k, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_of_pos (by linarith)]
    rw [heq]
    exact (tendsto_pow_atTop_atTop_of_one_lt hgt1).atTop_mul_const hv_pos
  have htend_jac : Filter.Tendsto
      (fun k ↦ ‖ButcherTableau.explicitCorrIter (fun y ↦ pmeSpectralJacobian 50 uOne y)
        dt sdirk4Diag 0 v k‖)
      Filter.atTop Filter.atTop := by
    have heq : (fun k ↦ ‖ButcherTableau.explicitCorrIter (fun y ↦ pmeSpectralJacobian 50 uOne y)
        dt sdirk4Diag 0 v k‖) = fun k ↦ (sdirk4Diag * (75 / 4)) ^ k * ‖v‖ := by
      ext k
      rw [hiter_jac k, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_of_pos (by linarith)]
    rw [heq]
    exact (tendsto_pow_atTop_atTop_of_one_lt hgt2).atTop_mul_const hv_pos
  exact ⟨hv_ne, hnyq, hiter_dom, htend_dom, hiter_jac, htend_jac⟩

/-- SDIRK4 EIN stabilization at `N_x = 50`, `dt = 10⁻²`: `Φ_EIN` exists with `‖Φ_EIN‖ ≤ 1`,
contracts the Nyquist mode `nyquistVec 50` strictly by factor `(1 + sdirk4Diag * 6.25)⁻¹ < 1 / 7`,
and solves the linearized diffusion stage in a single correction sweep (`k + 1 ≥ 1`). -/
theorem sdirk4_pme_ein_nyquist_contraction :
    let dt : ℝ := (10 : ℝ) ^ (-2 : ℤ)
    let v : EuclideanSpace ℝ (ZMod 50) := WithLp.toLp 2 (Matrix.nyquistVec 50)
    ∃ hc : 0 ≤ sdirk4Diag * dt,
      ‖pmePhiEIN 50 hc‖ ≤ 1 ∧
      pmePhiEIN 50 hc v = (1 + sdirk4Diag * (25 / 4))⁻¹ • v ∧
      (1 + sdirk4Diag * (25 / 4))⁻¹ < (1 / 7 : ℝ) ∧
      ‖pmePhiEIN 50 hc v‖ < (1 / 7 : ℝ) * ‖v‖ ∧
      ∀ (yExp y₀ yStar : EuclideanSpace ℝ (ZMod 50)),
        yStar = yExp + (sdirk4Diag * dt) • pmeDomOp 50 yStar →
        ∀ k : ℕ, ButcherTableau.stabCorrIter (pmeDomOp 50) dt sdirk4Diag yExp
          (pmePhiEIN 50 hc) y₀ (k + 1) = yStar := by
  intro dt v
  have hc : 0 ≤ sdirk4Diag * dt := by
    have hdt : 0 ≤ dt := by dsimp only [dt]; positivity
    exact mul_nonneg sdirk4Diag_pos.le hdt
  have hdt : dt = 1 / 100 := by dsimp only [dt]; norm_num
  have hnyq : pmeDomOp 50 v = -(625 : ℝ) • v := by
    have h := Matrix.fourierDiffCLM2_nyquist (N := 50) ⟨25, rfl⟩
    norm_num at h
    simpa [pmeDomOp_apply, v, neg_smul] using h
  have hres : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod 50)) -
      (sdirk4Diag * dt) • pmeDomOp 50) v = (1 + sdirk4Diag * (25 / 4)) • v := by
    simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, hnyq, smul_smul, hdt]
    have hid : v = (1 : ℝ) • v := (one_smul ℝ v).symm
    conv_lhs => lhs; rw [hid]
    rw [← sub_smul]
    congr 1; ring
  have hphi_v : pmePhiEIN 50 hc v = (1 + sdirk4Diag * (25 / 4))⁻¹ • v := by
    have hmul : pmePhiEIN 50 hc
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod 50)) -
          (sdirk4Diag * dt) • pmeDomOp 50) v) = v := by
      simpa using DFunLike.congr_fun (pmePhiEIN_mul 50 hc) v
    rw [hres, map_smul] at hmul
    have hden : (1 + sdirk4Diag * (25 / 4) : ℝ) ≠ 0 := by linarith [one_lt_sdirk4Diag]
    calc pmePhiEIN 50 hc v
        = (1 + sdirk4Diag * (25 / 4))⁻¹ •
            ((1 + sdirk4Diag * (25 / 4)) • pmePhiEIN 50 hc v) := by
          rw [smul_smul, inv_mul_cancel₀ hden, one_smul]
      _ = (1 + sdirk4Diag * (25 / 4))⁻¹ • v := by rw [hmul]
  have hfac_lt : (1 + sdirk4Diag * (25 / 4))⁻¹ < (1 / 7 : ℝ) := by
    have h7 : (7 : ℝ) < 1 + sdirk4Diag * (25 / 4) := by nlinarith [one_lt_sdirk4Diag]
    rw [inv_eq_one_div, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hpt := congrArg (fun u : EuclideanSpace ℝ (ZMod 50) ↦ u 0) h0
    simp [v] at hpt
  have hnorm_v : ‖pmePhiEIN 50 hc v‖ < (1 / 7 : ℝ) * ‖v‖ := by
    have hden_pos : 0 < 1 + sdirk4Diag * (25 / 4) := by linarith [one_lt_sdirk4Diag]
    rw [hphi_v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden_pos)]
    exact mul_lt_mul_of_pos_right hfac_lt hv_pos
  refine ⟨hc, norm_pmePhiEIN_le_one 50 hc, hphi_v, hfac_lt, hnorm_v, ?_⟩
  intro yExp y₀ yStar hyStar k
  have hyStar' : yStar = yExp + (sdirk4Diag * dt) • (pmeDomOp 50 yStar + 0) := by
    simpa using hyStar
  have hst := ButcherTableau.stabCorrIter_affine_eq
    (c := (0 : EuclideanSpace ℝ (ZMod 50))) (pmePhiEIN_mul 50 hc) hyStar' y₀ k
  have hfn : (fun z : EuclideanSpace ℝ (ZMod 50) ↦ pmeDomOp 50 z + 0) = ⇑(pmeDomOp 50) :=
    funext fun z ↦ add_zero _
  rwa [hfn] at hst

end SDIRK4NyquistInstability

end Papers.arxiv_2607_10967
