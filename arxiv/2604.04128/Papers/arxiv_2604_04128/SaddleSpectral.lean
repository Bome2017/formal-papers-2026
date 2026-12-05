module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Jiménez-López, V. J.
   García-Garrido, "Quantization of Lagrangian Descriptors", arXiv:2604.04128,
   https://arxiv.org/abs/2604.04128. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2604_04128.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spectral Decomposition of the 1-DoF Hamiltonian Saddle

Formalizes the linearized 1-degree-of-freedom Hamiltonian saddle dynamics, invariant manifolds,
configuration-space action decomposition via the Euler-Lagrange equation, Sturm-Liouville
Dirichlet eigenmode orthogonality, and steepest-descent Lefschetz thimble contour rotation from
Section 4 of Jiménez-López and García-Garrido (`arXiv:2604.04128`).

## Main declarations

* `Papers.arxiv_2604_04128.saddleHamiltonian_vectorField`: Hamilton's equations
  `X_H(q, p) = (λ p, λ q)` for `H(q, p) = (λ / 2)(p² - q²)`.
* `Papers.arxiv_2604_04128.saddleLinearMatrix`,
  `Papers.arxiv_2604_04128.saddleLinearMatrix_mulVec_unstable`, and
  `Papers.arxiv_2604_04128.saddleLinearMatrix_mulVec_stable`: Linearization matrix at the
  origin and its eigenvectors `(1, 1)` and `(1, -1)` with eigenvalues `±λ`.
* `Papers.arxiv_2604_04128.saddleFlow`,
  `Papers.arxiv_2604_04128.saddleFlow_hasDerivAt`,
  `Papers.arxiv_2604_04128.saddleFlow_mem_unstableManifold`, and
  `Papers.arxiv_2604_04128.saddleFlow_mem_stableManifold`: Hyperbolic phase-space flow and
  invariance of the unstable and stable manifolds `𝒲^u`, `𝒲^s`.
* `Papers.arxiv_2604_04128.saddle_legendre_integrand` and
  `Papers.arxiv_2604_04128.saddleConfigAction_add_of_eulerLagrange`: Legendre transform from
  phase-space to configuration-space action and quadratic separation `S[q_cl + η] = S[q_cl] + S[η]`
  under Dirichlet boundary conditions.
* `Papers.arxiv_2604_04128.saddleEigenmode_orthonormal`,
  `Papers.arxiv_2604_04128.saddleModeDeriv_orthogonal`, and
  `Papers.arxiv_2604_04128.saddleConfigAction_modal_expansion`: Sturm-Liouville Dirichlet
  eigenmode properties and diagonalization of the fluctuation action.
* `Papers.arxiv_2604_04128.exp_i_pi_div_four_sq`,
  `Papers.arxiv_2604_04128.normSq_exp_i_pi_div_four`,
  `Papers.arxiv_2604_04128.thimble_contour_gaussian_weight`, and
  `Papers.arxiv_2604_04128.saddleModeVariance_pos`: Steepest-descent contour rotation
  `c_n = e^{iπ/4} y_n` converting the oscillatory weight into a real Gaussian weight with
  positive mode variance `σ_n² = λ / (k_n² + λ²)`.

## Source correspondence

* `final_version.tex` (`arXiv:2604.04128`), Section 4, Eqs. (14)–(25).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_04128

open MeasureTheory TauCeti

section SaddleDynamics

private lemma hasFDerivAt_saddleHamiltonian (lam q p : ℝ) :
    HasFDerivAt (saddleHamiltonian lam)
      ((lam / 2) • ((p • ContinuousLinearMap.snd ℝ ℝ ℝ + p • ContinuousLinearMap.snd ℝ ℝ ℝ) -
        (q • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.fst ℝ ℝ ℝ))) (q, p) := by
  have hfst : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (q, p) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (q, p) :=
    hasFDerivAt_snd
  have h1 := hfst.mul hfst
  have h2 := hsnd.mul hsnd
  have hsub := (h2.sub h1).const_mul (lam / 2)
  have hfun : (fun x : ℝ × ℝ ↦ (lam / 2) *
      (((fun y : ℝ × ℝ ↦ y.2) * (fun y : ℝ × ℝ ↦ y.2)) x -
        ((fun y : ℝ × ℝ ↦ y.1) * (fun y : ℝ × ℝ ↦ y.1)) x)) =
      saddleHamiltonian lam := by
    ext ⟨x1, x2⟩
    simp [saddleHamiltonian_apply, sq]
  rw [← hfun]
  exact hsub

/-- Hamilton's vector field for the 1-DoF saddle Hamiltonian `H(q, p) = (λ / 2)(p² - q²)` with
respect to the standard symplectic form `ω₀ = dq ∧ dp` is `X_H(q, p) = (λ p, λ q)`. -/
theorem saddleHamiltonian_vectorField (lam q p : ℝ) :
    hamiltonianFlowField (saddleHamiltonian lam) (q, p) = (lam * p, lam * q) := by
  rw [hamiltonianFlowField_def, eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff]
  intro ⟨dq, dp⟩
  rw [stdSymplecticForm_apply, (hasFDerivAt_saddleHamiltonian lam q p).fderiv]
  simp only [smul_apply, sub_apply, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, RCLike.inner_apply, conj_trivial]
  ring

/-- Linearization matrix `J_H = [[0, λ], [λ, 0]]` of the 1-DoF saddle Hamiltonian vector field at
the equilibrium `(0, 0)`. -/
@[expose] def saddleLinearMatrix (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, lam; lam, 0]

/-- Defining equation for `saddleLinearMatrix`. -/
theorem saddleLinearMatrix_def (lam : ℝ) :
    saddleLinearMatrix lam = !![0, lam; lam, 0] :=
  rfl

/-- Entrywise evaluation of `saddleLinearMatrix`. -/
@[simp]
theorem saddleLinearMatrix_apply (lam : ℝ) (i j : Fin 2) :
    saddleLinearMatrix lam i j = !![0, lam; lam, 0] i j :=
  rfl

/-- The vector `(1, 1)` is an unstable eigenvector of `saddleLinearMatrix lam` with eigenvalue
`+λ`. -/
theorem saddleLinearMatrix_mulVec_unstable (lam : ℝ) :
    (saddleLinearMatrix lam).mulVec ![1, 1] = lam • ![1, 1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The vector `(1, -1)` is a stable eigenvector of `saddleLinearMatrix lam` with eigenvalue
`-λ`. -/
theorem saddleLinearMatrix_mulVec_stable (lam : ℝ) :
    (saddleLinearMatrix lam).mulVec ![1, -1] = (-lam) • ![1, -1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Explicit hyperbolic phase-space flow
`φ_t(q₀, p₀) = (q₀ cosh(λ t) + p₀ sinh(λ t), q₀ sinh(λ t) + p₀ cosh(λ t))` of the 1-DoF saddle. -/
@[expose] noncomputable def saddleFlow (lam q₀ p₀ t : ℝ) : ℝ × ℝ :=
  (q₀ * Real.cosh (lam * t) + p₀ * Real.sinh (lam * t),
    q₀ * Real.sinh (lam * t) + p₀ * Real.cosh (lam * t))

/-- Defining equation for `saddleFlow`. -/
theorem saddleFlow_def (lam q₀ p₀ t : ℝ) :
    saddleFlow lam q₀ p₀ t =
      (q₀ * Real.cosh (lam * t) + p₀ * Real.sinh (lam * t),
        q₀ * Real.sinh (lam * t) + p₀ * Real.cosh (lam * t)) :=
  rfl

/-- Component evaluation of `saddleFlow`. -/
@[simp]
theorem saddleFlow_apply (lam q₀ p₀ t : ℝ) :
    saddleFlow lam q₀ p₀ t =
      (q₀ * Real.cosh (lam * t) + p₀ * Real.sinh (lam * t),
        q₀ * Real.sinh (lam * t) + p₀ * Real.cosh (lam * t)) :=
  rfl

/-- Every curve `t ↦ saddleFlow lam q₀ p₀ t` is an integral curve of the saddle Hamiltonian
vector field `hamiltonianFlowField (saddleHamiltonian lam)`. -/
theorem saddleFlow_hasDerivAt (lam q₀ p₀ t : ℝ) :
    HasDerivAt (saddleFlow lam q₀ p₀)
      (hamiltonianFlowField (saddleHamiltonian lam) (saddleFlow lam q₀ p₀ t)) t := by
  have harg1 : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
    simpa using (hasDerivAt_id t).const_mul lam
  have harg2 : HasDerivAt (fun s : ℝ ↦ -(lam * s)) (-lam) t := harg1.neg
  have hexp1 : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (Real.exp (lam * t) * lam) t :=
    harg1.exp
  have hexp2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(lam * s))) (Real.exp (-(lam * t)) * (-lam)) t :=
    harg2.exp
  have hcosh : HasDerivAt (fun s : ℝ ↦ Real.cosh (lam * s)) (Real.sinh (lam * t) * lam) t := by
    have hfun : (fun s : ℝ ↦ (Real.exp (lam * s) + Real.exp (-(lam * s))) / 2) =
        fun s : ℝ ↦ Real.cosh (lam * s) := by
      ext s
      exact (Real.cosh_eq (lam * s)).symm
    rw [← hfun, Real.sinh_eq]
    convert (hexp1.add hexp2).div_const 2 using 1
    ring
  have hsinh : HasDerivAt (fun s : ℝ ↦ Real.sinh (lam * s)) (Real.cosh (lam * t) * lam) t := by
    have hfun : (fun s : ℝ ↦ (Real.exp (lam * s) - Real.exp (-(lam * s))) / 2) =
        fun s : ℝ ↦ Real.sinh (lam * s) := by
      ext s
      exact (Real.sinh_eq (lam * s)).symm
    rw [← hfun, Real.cosh_eq]
    convert (hexp1.sub hexp2).div_const 2 using 1
    ring
  have hq : HasDerivAt (fun s : ℝ ↦ q₀ * Real.cosh (lam * s) + p₀ * Real.sinh (lam * s))
      (q₀ * (Real.sinh (lam * t) * lam) + p₀ * (Real.cosh (lam * t) * lam)) t :=
    (hcosh.const_mul q₀).add (hsinh.const_mul p₀)
  have hp : HasDerivAt (fun s : ℝ ↦ q₀ * Real.sinh (lam * s) + p₀ * Real.cosh (lam * s))
      (q₀ * (Real.cosh (lam * t) * lam) + p₀ * (Real.sinh (lam * t) * lam)) t :=
    (hsinh.const_mul q₀).add (hcosh.const_mul p₀)
  have hprod : HasDerivAt (saddleFlow lam q₀ p₀)
      (q₀ * (Real.sinh (lam * t) * lam) + p₀ * (Real.cosh (lam * t) * lam),
        q₀ * (Real.cosh (lam * t) * lam) + p₀ * (Real.sinh (lam * t) * lam)) t :=
    hq.prodMk hp
  rw [saddleFlow_apply, saddleHamiltonian_vectorField]
  convert hprod using 1
  ext <;> dsimp <;> ring

/-- The unstable manifold `𝒲^u = {(q, p) | p = q}` is invariant under `saddleFlow`. -/
theorem saddleFlow_mem_unstableManifold {lam q₀ p₀ : ℝ}
    (h : (q₀, p₀) ∈ unstableManifold) (t : ℝ) :
    saddleFlow lam q₀ p₀ t ∈ unstableManifold := by
  rw [mem_unstableManifold_iff] at h ⊢
  dsimp at h
  simp only [saddleFlow_apply, h]
  ring

/-- The stable manifold `𝒲^s = {(q, p) | p = -q}` is invariant under `saddleFlow`. -/
theorem saddleFlow_mem_stableManifold {lam q₀ p₀ : ℝ}
    (h : (q₀, p₀) ∈ stableManifold) (t : ℝ) :
    saddleFlow lam q₀ p₀ t ∈ stableManifold := by
  rw [mem_stableManifold_iff] at h ⊢
  dsimp at h
  simp only [saddleFlow_apply, h]
  ring

end SaddleDynamics

section ActionDecomposition

/-- Legendre identity `p q̇ - H(q, p) = (1 / (2λ)) q̇² + (λ / 2) q²` at `p = q̇ / λ` for the
1-DoF saddle Hamiltonian (`λ ≠ 0`). -/
theorem saddle_legendre_integrand (lam q qDot : ℝ) (hlam : lam ≠ 0) :
    (qDot / lam) * qDot - saddleHamiltonian lam (q, qDot / lam) =
      (1 / (2 * lam)) * qDot ^ 2 + (lam / 2) * q ^ 2 := by
  rw [saddleHamiltonian_apply]
  field_simp [hlam]
  ring

private lemma saddle_cross_integral_eq_zero {lam T : ℝ}
    {qCl qClDot qClDDot eta etaDot : ℝ → ℝ}
    (hT : 0 ≤ T)
    (hq : ∀ t ∈ Set.Icc (-T) T, HasDerivAt qCl (qClDot t) t)
    (hqDot : ∀ t ∈ Set.Icc (-T) T, HasDerivAt qClDot (qClDDot t) t)
    (hqCont : ContinuousOn qClDDot (Set.Icc (-T) T))
    (heta : ∀ t ∈ Set.Icc (-T) T, HasDerivAt eta (etaDot t) t)
    (hetaCont : ContinuousOn etaDot (Set.Icc (-T) T))
    (hEL : ∀ t ∈ Set.Icc (-T) T, qClDDot t = lam ^ 2 * qCl t)
    (hbcNeg : eta (-T) = 0) (hbcPos : eta T = 0) :
    ∫ t in (-T)..T, (qClDot t * etaDot t + lam ^ 2 * qCl t * eta t) = 0 := by
  have huIcc : Set.uIcc (-T) T = Set.Icc (-T) T := Set.uIcc_of_le (by linarith)
  have hqDot_int : IntervalIntegrable qClDDot volume (-T) T := by
    rw [← huIcc] at hqCont
    exact hqCont.intervalIntegrable
  have hetaDot_int : IntervalIntegrable etaDot volume (-T) T := by
    rw [← huIcc] at hetaCont
    exact hetaCont.intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := qClDot) (v := eta) (u' := qClDDot) (v' := etaDot)
    (a := -T) (b := T)
    (fun t ht ↦ hqDot t (huIcc ▸ ht))
    (fun t ht ↦ heta t (huIcc ▸ ht))
    hqDot_int hetaDot_int
  have hq_cont : ContinuousOn qCl (Set.Icc (-T) T) :=
    fun t ht ↦ (hq t ht).continuousAt.continuousWithinAt
  have heta_cont : ContinuousOn eta (Set.Icc (-T) T) :=
    fun t ht ↦ (heta t ht).continuousAt.continuousWithinAt
  have h1_int : IntervalIntegrable (fun t ↦ qClDot t * etaDot t) volume (-T) T := by
    have hqDot_cont : ContinuousOn qClDot (Set.Icc (-T) T) :=
      fun t ht ↦ (hqDot t ht).continuousAt.continuousWithinAt
    rw [← huIcc] at hqDot_cont hetaCont
    exact (hqDot_cont.mul hetaCont).intervalIntegrable
  have h2_int : IntervalIntegrable (fun t ↦ lam ^ 2 * qCl t * eta t) volume (-T) T := by
    rw [← huIcc] at hq_cont heta_cont
    exact ((continuousOn_const.mul hq_cont).mul heta_cont).intervalIntegrable
  have hcongr : ∫ t in (-T)..T, qClDDot t * eta t =
      ∫ t in (-T)..T, lam ^ 2 * qCl t * eta t := by
    refine intervalIntegral.integral_congr ?_
    intro t ht
    rw [huIcc] at ht
    dsimp only
    rw [hEL t ht]
  rw [intervalIntegral.integral_add h1_int h2_int, hibp, hbcPos, hbcNeg, hcongr]
  ring

/-- Quadratic action separation `S[q_cl + η, q̇_cl + η̇] = S[q_cl, q̇_cl] + S[η, η̇]` for a
classical trajectory `q_cl` satisfying the Euler-Lagrange equation `q̈_cl = λ² q_cl` on
`[-T, T]` (`0 ≤ T`) and a fluctuation `η` satisfying Dirichlet boundary conditions
`η(-T) = η(T) = 0`. -/
theorem saddleConfigAction_add_of_eulerLagrange {lam T : ℝ}
    {qCl qClDot qClDDot eta etaDot : ℝ → ℝ}
    (hlam : lam ≠ 0) (hT : 0 ≤ T)
    (hq : ∀ t ∈ Set.Icc (-T) T, HasDerivAt qCl (qClDot t) t)
    (hqDot : ∀ t ∈ Set.Icc (-T) T, HasDerivAt qClDot (qClDDot t) t)
    (hqCont : ContinuousOn qClDDot (Set.Icc (-T) T))
    (heta : ∀ t ∈ Set.Icc (-T) T, HasDerivAt eta (etaDot t) t)
    (hetaCont : ContinuousOn etaDot (Set.Icc (-T) T))
    (hEL : ∀ t ∈ Set.Icc (-T) T, qClDDot t = lam ^ 2 * qCl t)
    (hbcNeg : eta (-T) = 0) (hbcPos : eta T = 0) :
    saddleConfigAction lam T (qCl + eta) (qClDot + etaDot) =
      saddleConfigAction lam T qCl qClDot + saddleConfigAction lam T eta etaDot := by
  have huIcc : Set.uIcc (-T) T = Set.Icc (-T) T := Set.uIcc_of_le (by linarith)
  have hq_cont : ContinuousOn qCl (Set.Icc (-T) T) :=
    fun t ht ↦ (hq t ht).continuousAt.continuousWithinAt
  have hqDot_cont : ContinuousOn qClDot (Set.Icc (-T) T) :=
    fun t ht ↦ (hqDot t ht).continuousAt.continuousWithinAt
  have heta_cont : ContinuousOn eta (Set.Icc (-T) T) :=
    fun t ht ↦ (heta t ht).continuousAt.continuousWithinAt
  have hint_qCl : IntervalIntegrable
      (fun t ↦ (1 / (2 * lam)) * (qClDot t) ^ 2 + (lam / 2) * (qCl t) ^ 2) volume (-T) T := by
    rw [← huIcc] at hqDot_cont hq_cont
    exact ((continuousOn_const.mul (hqDot_cont.pow 2)).add
      (continuousOn_const.mul (hq_cont.pow 2))).intervalIntegrable
  have hint_eta : IntervalIntegrable
      (fun t ↦ (1 / (2 * lam)) * (etaDot t) ^ 2 + (lam / 2) * (eta t) ^ 2) volume (-T) T := by
    rw [← huIcc] at hetaCont heta_cont
    exact ((continuousOn_const.mul (hetaCont.pow 2)).add
      (continuousOn_const.mul (heta_cont.pow 2))).intervalIntegrable
  have hint_cross : IntervalIntegrable
      (fun t ↦ (1 / lam) * (qClDot t * etaDot t + lam ^ 2 * qCl t * eta t)) volume (-T) T := by
    rw [← huIcc] at hqDot_cont hetaCont hq_cont heta_cont
    exact (continuousOn_const.mul ((hqDot_cont.mul hetaCont).add
      ((continuousOn_const.mul hq_cont).mul heta_cont))).intervalIntegrable
  have hsplit : ∀ t : ℝ,
      (1 / (2 * lam)) * ((qClDot + etaDot) t) ^ 2 + (lam / 2) * ((qCl + eta) t) ^ 2 =
        (((1 / (2 * lam)) * (qClDot t) ^ 2 + (lam / 2) * (qCl t) ^ 2) +
          ((1 / (2 * lam)) * (etaDot t) ^ 2 + (lam / 2) * (eta t) ^ 2)) +
          (1 / lam) * (qClDot t * etaDot t + lam ^ 2 * qCl t * eta t) := by
    intro t
    simp only [Pi.add_apply]
    field_simp [hlam]
    ring
  rw [saddleConfigAction_def, saddleConfigAction_def, saddleConfigAction_def]
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add (hint_qCl.add hint_eta) hint_cross,
    intervalIntegral.integral_add hint_qCl hint_eta,
    intervalIntegral.integral_const_mul,
    saddle_cross_integral_eq_zero hT hq hqDot hqCont heta hetaCont hEL hbcNeg hbcPos]
  ring

end ActionDecomposition

section SturmLiouvilleModes

/-- Every Dirichlet eigenmode vanishes at the left endpoint `t = -T`. -/
theorem saddleEigenmode_boundary_neg (T : ℝ) (n : ℕ) :
    saddleEigenmode T n (-T) = 0 := by
  rw [saddleEigenmode_def]
  simp

/-- Every Dirichlet eigenmode vanishes at the right endpoint `t = T` (`T ≠ 0`). -/
theorem saddleEigenmode_boundary_pos {T : ℝ} (hT : T ≠ 0) (n : ℕ) :
    saddleEigenmode T n T = 0 := by
  rw [saddleEigenmode_def, saddleWavenumber_def]
  have harg : ((n : ℝ) * Real.pi / (2 * T)) * (T + T) = (n : ℝ) * Real.pi := by
    field_simp [hT]
    ring
  rw [harg, Real.sin_nat_mul_pi, mul_zero]

/-- The time derivative of `saddleEigenmode T n` is `saddleModeDeriv T n`. -/
theorem saddleEigenmode_hasDerivAt (T : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (saddleEigenmode T n) (saddleModeDeriv T n t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ saddleWavenumber T n * (s + T))
      (saddleWavenumber T n) t := by
    simpa using ((hasDerivAt_id t).add_const T).const_mul (saddleWavenumber T n)
  have hfun : (fun s : ℝ ↦ (1 / Real.sqrt T) * Real.sin (saddleWavenumber T n * (s + T))) =
      saddleEigenmode T n := by
    ext s
    exact (saddleEigenmode_def T n s).symm
  rw [← hfun, saddleModeDeriv_def]
  convert (hlin.sin).const_mul (1 / Real.sqrt T) using 1
  ring

/-- The second time derivative of `saddleEigenmode T n` is `-k_n² ϕ_n(t)`. -/
theorem saddleModeDeriv_hasDerivAt (T : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (saddleModeDeriv T n) (-saddleWavenumber T n ^ 2 * saddleEigenmode T n t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ saddleWavenumber T n * (s + T))
      (saddleWavenumber T n) t := by
    simpa using ((hasDerivAt_id t).add_const T).const_mul (saddleWavenumber T n)
  have hfun : (fun s : ℝ ↦
      (saddleWavenumber T n / Real.sqrt T) * Real.cos (saddleWavenumber T n * (s + T))) =
      saddleModeDeriv T n := by
    ext s
    exact (saddleModeDeriv_def T n s).symm
  rw [← hfun, saddleEigenmode_def]
  convert (hlin.cos).const_mul (saddleWavenumber T n / Real.sqrt T) using 1
  ring

/-- Each Dirichlet mode `ϕ_n` is an eigenfunction of `𝒪 = -d²/dt² + λ²` with eigenvalue
`k_n² + λ²`. -/
theorem saddleSturmLiouvilleOp_eigenmode (lam T : ℝ) (n : ℕ) (t : ℝ) :
    saddleSturmLiouvilleOp lam
        (fun s ↦ -saddleWavenumber T n ^ 2 * saddleEigenmode T n s)
        (saddleEigenmode T n) t =
      (saddleWavenumber T n ^ 2 + lam ^ 2) * saddleEigenmode T n t := by
  rw [saddleSturmLiouvilleOp_apply]
  ring

private lemma integral_cos_linear_of_ne_zero {a T : ℝ} (ha : a ≠ 0) :
    ∫ t in (-T)..T, Real.cos (a * (t + T)) = Real.sin (a * (2 * T)) / a := by
  have hderiv : ∀ t ∈ Set.uIcc (-T) T,
      HasDerivAt (fun s : ℝ ↦ Real.sin (a * (s + T)) / a) (Real.cos (a * (t + T))) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ a * (s + T)) a t := by
      simpa using ((hasDerivAt_id t).add_const T).const_mul a
    convert (hlin.sin).div_const a using 1
    field_simp [ha]
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.cos (a * (t + T))) volume (-T) T :=
    ((Real.continuous_cos.comp (continuous_const.mul (continuous_id.add continuous_const)))
      ).intervalIntegrable (-T) T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hneg : a * (-T + T) = 0 := by ring
  have hpos : a * (T + T) = a * (2 * T) := by ring
  rw [hpos, hneg, Real.sin_zero, zero_div, sub_zero]

private lemma integral_cos_wavenumber_add {T : ℝ} (hT : 0 < T) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∫ t in (-T)..T, Real.cos ((saddleWavenumber T n + saddleWavenumber T m) * (t + T)) = 0 := by
  have hsum_pos : (0 : ℝ) < (n : ℝ) + (m : ℝ) := by positivity
  have ha_ne : saddleWavenumber T n + saddleWavenumber T m ≠ 0 := by
    rw [saddleWavenumber_def, saddleWavenumber_def]
    have h1 : (n : ℝ) * Real.pi / (2 * T) + (m : ℝ) * Real.pi / (2 * T) =
        ((n : ℝ) + (m : ℝ)) * Real.pi / (2 * T) := by ring
    rw [h1]
    exact div_ne_zero (mul_ne_zero hsum_pos.ne' Real.pi_ne_zero) (by positivity)
  rw [integral_cos_linear_of_ne_zero ha_ne]
  have harg : (saddleWavenumber T n + saddleWavenumber T m) * (2 * T) =
      ((n + m : ℕ) : ℝ) * Real.pi := by
    rw [saddleWavenumber_def, saddleWavenumber_def, Nat.cast_add]
    field_simp [hT.ne']
  rw [harg, Real.sin_nat_mul_pi, zero_div]

private lemma integral_cos_wavenumber_sub {T : ℝ} (hT : 0 < T) (n m : ℕ) :
    ∫ t in (-T)..T, Real.cos ((saddleWavenumber T n - saddleWavenumber T m) * (t + T)) =
      if n = m then 2 * T else 0 := by
  split_ifs with hnm
  · subst hnm
    simp only [sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · have hsub_ne : (n : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hnm)
    have ha_ne : saddleWavenumber T n - saddleWavenumber T m ≠ 0 := by
      rw [saddleWavenumber_def, saddleWavenumber_def]
      have h1 : (n : ℝ) * Real.pi / (2 * T) - (m : ℝ) * Real.pi / (2 * T) =
          ((n : ℝ) - (m : ℝ)) * Real.pi / (2 * T) := by ring
      rw [h1]
      exact div_ne_zero (mul_ne_zero hsub_ne Real.pi_ne_zero) (by positivity)
    rw [integral_cos_linear_of_ne_zero ha_ne]
    have harg : (saddleWavenumber T n - saddleWavenumber T m) * (2 * T) =
        (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * Real.pi := by
      rw [saddleWavenumber_def, saddleWavenumber_def, Int.cast_sub, Int.cast_natCast,
        Int.cast_natCast]
      field_simp [hT.ne']
    rw [harg, Real.sin_int_mul_pi, zero_div]

private lemma sin_mul_sin_eq_cos (x y : ℝ) :
    Real.sin x * Real.sin y = (Real.cos (x - y) - Real.cos (x + y)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]
  ring

private lemma cos_mul_cos_eq_cos (x y : ℝ) :
    Real.cos x * Real.cos y = (Real.cos (x - y) + Real.cos (x + y)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]
  ring

/-- `L²([-T, T])`-orthonormality `∫_{-T}^{T} ϕ_n(t) ϕ_m(t) dt = δ_{nm}` (`n, m ≥ 1`, `T > 0`). -/
theorem saddleEigenmode_orthonormal {T : ℝ} (hT : 0 < T) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∫ t in (-T)..T, saddleEigenmode T n t * saddleEigenmode T m t =
      if n = m then 1 else 0 := by
  have hprod : ∀ t : ℝ, saddleEigenmode T n t * saddleEigenmode T m t =
      (1 / (2 * T)) *
        (Real.cos ((saddleWavenumber T n - saddleWavenumber T m) * (t + T)) -
          Real.cos ((saddleWavenumber T n + saddleWavenumber T m) * (t + T))) := by
    intro t
    rw [saddleEigenmode_def, saddleEigenmode_def]
    have hsqrt : (1 / Real.sqrt T) * (1 / Real.sqrt T) = 1 / T := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hT.le]
    have hsin := sin_mul_sin_eq_cos (saddleWavenumber T n * (t + T))
      (saddleWavenumber T m * (t + T))
    have hsub_arg : saddleWavenumber T n * (t + T) - saddleWavenumber T m * (t + T) =
        (saddleWavenumber T n - saddleWavenumber T m) * (t + T) := by ring
    have hadd_arg : saddleWavenumber T n * (t + T) + saddleWavenumber T m * (t + T) =
        (saddleWavenumber T n + saddleWavenumber T m) * (t + T) := by ring
    calc (1 / Real.sqrt T) * Real.sin (saddleWavenumber T n * (t + T)) *
          ((1 / Real.sqrt T) * Real.sin (saddleWavenumber T m * (t + T)))
        = ((1 / Real.sqrt T) * (1 / Real.sqrt T)) *
            (Real.sin (saddleWavenumber T n * (t + T)) *
              Real.sin (saddleWavenumber T m * (t + T))) := by ring
      _ = (1 / T) * ((Real.cos ((saddleWavenumber T n - saddleWavenumber T m) * (t + T)) -
          Real.cos ((saddleWavenumber T n + saddleWavenumber T m) * (t + T))) / 2) := by
          rw [hsqrt, hsin, hsub_arg, hadd_arg]
      _ = (1 / (2 * T)) *
            (Real.cos ((saddleWavenumber T n - saddleWavenumber T m) * (t + T)) -
              Real.cos ((saddleWavenumber T n + saddleWavenumber T m) * (t + T))) := by ring
  have hint_sub : IntervalIntegrable
      (fun t : ℝ ↦ Real.cos ((saddleWavenumber T n - saddleWavenumber T m) * (t + T)))
      volume (-T) T :=
    ((Real.continuous_cos.comp (continuous_const.mul (continuous_id.add continuous_const)))
      ).intervalIntegrable (-T) T
  have hint_add : IntervalIntegrable
      (fun t : ℝ ↦ Real.cos ((saddleWavenumber T n + saddleWavenumber T m) * (t + T)))
      volume (-T) T :=
    ((Real.continuous_cos.comp (continuous_const.mul (continuous_id.add continuous_const)))
      ).intervalIntegrable (-T) T
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hint_sub hint_add,
    integral_cos_wavenumber_sub hT n m,
    integral_cos_wavenumber_add hT hn hm]
  split_ifs with hnm
  · field_simp [hT.ne']
    ring
  · simp

/-- `L²([-T, T])`-orthogonality `∫_{-T}^{T} ϕ̇_n(t) ϕ̇_m(t) dt = k_n² δ_{nm}` of the eigenmode
derivatives (`n, m ≥ 1`, `T > 0`). -/
theorem saddleModeDeriv_orthogonal {T : ℝ} (hT : 0 < T) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∫ t in (-T)..T, saddleModeDeriv T n t * saddleModeDeriv T m t =
      if n = m then saddleWavenumber T n ^ 2 else 0 := by
  have hprod : ∀ t : ℝ, saddleModeDeriv T n t * saddleModeDeriv T m t =
      ((saddleWavenumber T n * saddleWavenumber T m) / (2 * T)) *
        (Real.cos ((saddleWavenumber T n - saddleWavenumber T m) * (t + T)) +
          Real.cos ((saddleWavenumber T n + saddleWavenumber T m) * (t + T))) := by
    intro t
    rw [saddleModeDeriv_def, saddleModeDeriv_def]
    have hsqrt : (saddleWavenumber T n / Real.sqrt T) * (saddleWavenumber T m / Real.sqrt T) =
        (saddleWavenumber T n * saddleWavenumber T m) / T := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hT.le]
    have hcos := cos_mul_cos_eq_cos (saddleWavenumber T n * (t + T))
      (saddleWavenumber T m * (t + T))
    have hsub_arg : saddleWavenumber T n * (t + T) - saddleWavenumber T m * (t + T) =
        (saddleWavenumber T n - saddleWavenumber T m) * (t + T) := by ring
    have hadd_arg : saddleWavenumber T n * (t + T) + saddleWavenumber T m * (t + T) =
        (saddleWavenumber T n + saddleWavenumber T m) * (t + T) := by ring
    calc (saddleWavenumber T n / Real.sqrt T) * Real.cos (saddleWavenumber T n * (t + T)) *
          ((saddleWavenumber T m / Real.sqrt T) * Real.cos (saddleWavenumber T m * (t + T)))
        = ((saddleWavenumber T n / Real.sqrt T) * (saddleWavenumber T m / Real.sqrt T)) *
            (Real.cos (saddleWavenumber T n * (t + T)) *
              Real.cos (saddleWavenumber T m * (t + T))) := by ring
      _ = ((saddleWavenumber T n * saddleWavenumber T m) / T) *
            ((Real.cos ((saddleWavenumber T n - saddleWavenumber T m) * (t + T)) +
            Real.cos ((saddleWavenumber T n + saddleWavenumber T m) * (t + T))) / 2) := by
          rw [hsqrt, hcos, hsub_arg, hadd_arg]
      _ = ((saddleWavenumber T n * saddleWavenumber T m) / (2 * T)) *
            (Real.cos ((saddleWavenumber T n - saddleWavenumber T m) * (t + T)) +
              Real.cos ((saddleWavenumber T n + saddleWavenumber T m) * (t + T))) := by ring
  have hint_sub : IntervalIntegrable
      (fun t : ℝ ↦ Real.cos ((saddleWavenumber T n - saddleWavenumber T m) * (t + T)))
      volume (-T) T :=
    ((Real.continuous_cos.comp (continuous_const.mul (continuous_id.add continuous_const)))
      ).intervalIntegrable (-T) T
  have hint_add : IntervalIntegrable
      (fun t : ℝ ↦ Real.cos ((saddleWavenumber T n + saddleWavenumber T m) * (t + T)))
      volume (-T) T :=
    ((Real.continuous_cos.comp (continuous_const.mul (continuous_id.add continuous_const)))
      ).intervalIntegrable (-T) T
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hint_sub hint_add,
    integral_cos_wavenumber_sub hT n m,
    integral_cos_wavenumber_add hT hn hm]
  split_ifs with hnm
  · subst hnm
    field_simp [hT.ne']
    ring
  · simp

private lemma continuous_saddleEigenmode (T : ℝ) (n : ℕ) :
    Continuous (saddleEigenmode T n) := by
  have hfun : (fun t : ℝ ↦ (1 / Real.sqrt T) * Real.sin (saddleWavenumber T n * (t + T))) =
      saddleEigenmode T n := by
    ext t
    exact (saddleEigenmode_def T n t).symm
  rw [← hfun]
  exact continuous_const.mul
    (Real.continuous_sin.comp (continuous_const.mul (continuous_id.add continuous_const)))

private lemma continuous_saddleModeDeriv (T : ℝ) (n : ℕ) :
    Continuous (saddleModeDeriv T n) := by
  have hfun : (fun t : ℝ ↦
      (saddleWavenumber T n / Real.sqrt T) * Real.cos (saddleWavenumber T n * (t + T))) =
      saddleModeDeriv T n := by
    ext t
    exact (saddleModeDeriv_def T n t).symm
  rw [← hfun]
  exact continuous_const.mul
    (Real.continuous_cos.comp (continuous_const.mul (continuous_id.add continuous_const)))

private lemma continuous_finset_sum_fun {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t : ℝ ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℝ)))
  | @insert a s ha ih =>
      have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
      have h2 : Continuous (fun t : ℝ ↦ ∑ i ∈ s, f i t) :=
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      have hsum : Continuous (fun t : ℝ ↦ f a t + ∑ i ∈ s, f i t) := h1.add h2
      simpa [Finset.sum_insert ha] using hsum

private lemma intervalIntegral_finset_sum_fun {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert x s hx ih =>
      have hx_int : IntervalIntegrable (f x) volume a b := hf x (Finset.mem_insert_self x s)
      have hs_int : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hs_sum_int : IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b :=
        (IntervalIntegrable.sum s hs_int).congr (fun t _ ↦ Finset.sum_apply t s f)
      simp_rw [Finset.sum_insert hx]
      rw [intervalIntegral.integral_add hx_int hs_sum_int, ih hs_int]

/-- Spectral diagonalization of the fluctuation action
`S[∑_{n=1}^N c_n ϕ_n, ∑_{n=1}^N c_n ϕ̇_n] = (1 / (2λ)) ∑_{n=1}^N (k_n² + λ²) c_n²`. -/
theorem saddleConfigAction_modal_expansion {N : ℕ} {lam T : ℝ}
    (hlam : lam ≠ 0) (hT : 0 < T) (c : Fin N → ℝ) :
    saddleConfigAction lam T
        (fun t ↦ ∑ i : Fin N, c i * saddleEigenmode T (i + 1) t)
        (fun t ↦ ∑ i : Fin N, c i * saddleModeDeriv T (i + 1) t) =
      (1 / (2 * lam)) * ∑ i : Fin N, (saddleWavenumber T (i + 1) ^ 2 + lam ^ 2) * (c i) ^ 2 := by
  have hsq_deriv : ∀ t : ℝ,
      (∑ i : Fin N, c i * saddleModeDeriv T (i + 1) t) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N,
          (c i * c j) * (saddleModeDeriv T (i + 1) t * saddleModeDeriv T (j + 1) t) := by
    intro t
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsq_mode : ∀ t : ℝ,
      (∑ i : Fin N, c i * saddleEigenmode T (i + 1) t) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N,
          (c i * c j) * (saddleEigenmode T (i + 1) t * saddleEigenmode T (j + 1) t) := by
    intro t
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hint_d : IntervalIntegrable
      (fun t : ℝ ↦ (1 / (2 * lam)) * (∑ i : Fin N, c i * saddleModeDeriv T (i + 1) t) ^ 2)
      volume (-T) T :=
    (continuous_const.mul
      ((continuous_finset_sum_fun (Finset.univ : Finset (Fin N)) fun i _ ↦
        continuous_const.mul (continuous_saddleModeDeriv T (i + 1))).pow 2)).intervalIntegrable
      (-T) T
  have hint_m : IntervalIntegrable
      (fun t : ℝ ↦ (lam / 2) * (∑ i : Fin N, c i * saddleEigenmode T (i + 1) t) ^ 2)
      volume (-T) T :=
    (continuous_const.mul
      ((continuous_finset_sum_fun (Finset.univ : Finset (Fin N)) fun i _ ↦
        continuous_const.mul (continuous_saddleEigenmode T (i + 1))).pow 2)).intervalIntegrable
      (-T) T
  have hint_dij : ∀ (i j : Fin N), IntervalIntegrable
      (fun t : ℝ ↦ (c i * c j) * (saddleModeDeriv T (i + 1) t * saddleModeDeriv T (j + 1) t))
      volume (-T) T := fun i j ↦
    (continuous_const.mul ((continuous_saddleModeDeriv T (i + 1)).mul
      (continuous_saddleModeDeriv T (j + 1)))).intervalIntegrable (-T) T
  have hint_mij : ∀ (i j : Fin N), IntervalIntegrable
      (fun t : ℝ ↦ (c i * c j) * (saddleEigenmode T (i + 1) t * saddleEigenmode T (j + 1) t))
      volume (-T) T := fun i j ↦
    (continuous_const.mul ((continuous_saddleEigenmode T (i + 1)).mul
      (continuous_saddleEigenmode T (j + 1)))).intervalIntegrable (-T) T
  have hint_di : ∀ (i : Fin N), IntervalIntegrable
      (fun t : ℝ ↦ ∑ j : Fin N,
        (c i * c j) * (saddleModeDeriv T (i + 1) t * saddleModeDeriv T (j + 1) t))
      volume (-T) T := fun i ↦
    (IntervalIntegrable.sum (Finset.univ : Finset (Fin N)) (fun j _ ↦ hint_dij i j)).congr
      (fun t _ ↦ Finset.sum_apply t _ _)
  have hint_mi : ∀ (i : Fin N), IntervalIntegrable
      (fun t : ℝ ↦ ∑ j : Fin N,
        (c i * c j) * (saddleEigenmode T (i + 1) t * saddleEigenmode T (j + 1) t))
      volume (-T) T := fun i ↦
    (IntervalIntegrable.sum (Finset.univ : Finset (Fin N)) (fun j _ ↦ hint_mij i j)).congr
      (fun t _ ↦ Finset.sum_apply t _ _)
  rw [saddleConfigAction_def, intervalIntegral.integral_add hint_d hint_m,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [hsq_deriv, hsq_mode]
  rw [intervalIntegral_finset_sum_fun (Finset.univ : Finset (Fin N)) (fun i _ ↦ hint_di i),
    intervalIntegral_finset_sum_fun (Finset.univ : Finset (Fin N)) (fun i _ ↦ hint_mi i)]
  have hsum_d :
      (∑ i : Fin N, ∫ t in (-T)..T, ∑ j : Fin N,
        (c i * c j) * (saddleModeDeriv T (i + 1) t * saddleModeDeriv T (j + 1) t)) =
      ∑ i : Fin N, (c i) ^ 2 * saddleWavenumber T (i + 1) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral_finset_sum_fun Finset.univ (fun j _ ↦ hint_dij i j)]
    have hinner : ∀ j : Fin N,
        (∫ t in (-T)..T,
          (c i * c j) * (saddleModeDeriv T (i + 1) t * saddleModeDeriv T (j + 1) t)) =
        if j = i then (c i) ^ 2 * saddleWavenumber T (i + 1) ^ 2 else 0 := by
      intro j
      rw [intervalIntegral.integral_const_mul,
        saddleModeDeriv_orthogonal hT (by omega) (by omega)]
      split_ifs with h1 h2 h2
      · subst h2
        ring
      · exact absurd (Fin.ext (Nat.succ.inj h1)).symm h2
      · subst h2
        exact absurd rfl h1
      · ring
    simp_rw [hinner]
    simp
  have hsum_m :
      (∑ i : Fin N, ∫ t in (-T)..T, ∑ j : Fin N,
        (c i * c j) * (saddleEigenmode T (i + 1) t * saddleEigenmode T (j + 1) t)) =
      ∑ i : Fin N, (c i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral_finset_sum_fun Finset.univ (fun j _ ↦ hint_mij i j)]
    have hinner : ∀ j : Fin N,
        (∫ t in (-T)..T,
          (c i * c j) * (saddleEigenmode T (i + 1) t * saddleEigenmode T (j + 1) t)) =
        if j = i then (c i) ^ 2 else 0 := by
      intro j
      rw [intervalIntegral.integral_const_mul,
        saddleEigenmode_orthonormal hT (by omega) (by omega)]
      split_ifs with h1 h2 h2
      · subst h2
        ring
      · exact absurd (Fin.ext (Nat.succ.inj h1)).symm h2
      · subst h2
        exact absurd rfl h1
      · ring
    simp_rw [hinner]
    simp
  rw [hsum_d, hsum_m, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hlam]

end SturmLiouvilleModes

section ThimbleRotation

/-- Squaring the steepest-descent phase `e^{iπ/4}` yields `i`. -/
theorem exp_i_pi_div_four_sq :
    Complex.exp (Complex.I * Real.pi / 4) ^ 2 = Complex.I := by
  rw [← Complex.exp_nat_mul]
  have harg : ((2 : ℕ) : ℂ) * (Complex.I * Real.pi / 4) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I]
  simp

/-- The steepest-descent phase `e^{iπ/4}` has unit complex norm squared. -/
theorem normSq_exp_i_pi_div_four :
    Complex.normSq (Complex.exp (Complex.I * Real.pi / 4)) = 1 := by
  have harg : Complex.I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  rw [← sq, ← sq, Real.cos_sq_add_sin_sq]

/-- Under the contour deformation `c_n = e^{iπ/4} y_n` (`y_n ∈ ℝ`), the oscillatory modal weight
`exp((i / (2λ))(k_n² + λ²) c_n²)` transforms into the real Gaussian weight
`exp(-((k_n² + λ²) / (2λ)) y_n²)`. -/
theorem thimble_contour_gaussian_weight (lam T : ℝ) (n : ℕ) (y : ℝ) :
    Complex.exp ((Complex.I / (2 * (lam : ℂ))) *
        ((saddleWavenumber T n : ℂ) ^ 2 + (lam : ℂ) ^ 2) *
        (Complex.exp (Complex.I * Real.pi / 4) * (y : ℂ)) ^ 2) =
      Complex.exp (-(((saddleWavenumber T n ^ 2 + lam ^ 2) / (2 * lam)) * y ^ 2 : ℝ)) := by
  rw [mul_pow, exp_i_pi_div_four_sq]
  congr 1
  push_cast
  calc (Complex.I / (2 * (lam : ℂ))) *
        (((saddleWavenumber T n : ℂ) ^ 2 + (lam : ℂ) ^ 2)) *
        (Complex.I * (y : ℂ) ^ 2)
      = Complex.I ^ 2 *
          ((((saddleWavenumber T n : ℂ) ^ 2 + (lam : ℂ) ^ 2) / (2 * (lam : ℂ))) *
            (y : ℂ) ^ 2) := by ring
    _ = -((((saddleWavenumber T n : ℂ) ^ 2 + (lam : ℂ) ^ 2) / (2 * (lam : ℂ))) *
          (y : ℂ) ^ 2) := by rw [Complex.I_sq]; ring

/-- For `λ > 0`, the `n`-th Lefschetz thimble Gaussian mode variance
`σ_n² = λ / (k_n² + λ²)` is strictly positive. -/
theorem saddleModeVariance_pos {lam T : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 < saddleModeVariance lam T n := by
  rw [saddleModeVariance_def]
  exact div_pos hlam (by positivity)

end ThimbleRotation

end Papers.arxiv_2604_04128
