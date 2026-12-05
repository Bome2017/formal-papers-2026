module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Nang Thieu, "Dynamical Systems and Nonconvex Quadratic Programs", arXiv:2609.06088
(2026-09-05), https://arxiv.org/abs/2609.06088. Original paper copyright (c) 2026 Nguyen Nang
Thieu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2609_06088.Convergence

import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Convergence Rates, Spectral Dichotomy, and Objective Monotonicity

Formalization of Lemma `\ref{lem:quadratic_bound}`, Theorem 2 (`\ref{thm2}`), Lemma `\ref{lem4}`,
Corollary 2 (`\ref{cor2_new}`), and Theorem `\ref{thm:nonincreasing}` of Nguyen Nang Thieu's
*Dynamical Systems and Nonconvex Quadratic Programs* (`arXiv:2609.06088`, 2026-09-05).

## Main declarations

* `Papers.arxiv_2609_06088.spectralRate`: spectral growth/decay exponent
  $\alpha = \max_{\lambda \in \sigma(Q)} \tfrac{\lambda}{\rho}(\tfrac{\lambda}{4\rho} - 1)$.
* `Papers.arxiv_2609_06088.quadratic_spectral_bound`: Lemma `\ref{lem:quadratic_bound}`.
* `Papers.arxiv_2609_06088.iqpTrajectory_dist_solution_le`: Theorem 2 (`\ref{thm2}`) exponential
  bound $\|x(t) - x^*\| \le \exp((\alpha / \eta) t) \|x^0 - x^*\|$.
* `Papers.arxiv_2609_06088.spectralRate_trichotomy`: Lemma `\ref{lem4}` sign characterization of
  `spectralRate Q ρ` via the spectrum $\sigma(Q)$ and $(0, 4\rho)$.
* `Papers.arxiv_2609_06088.iqpTrajectory_rate_trichotomy`: Corollary 2 (`\ref{cor2_new}`)
  parts (a)--(c).
* `Papers.arxiv_2609_06088.iqpObj_trajectory_sub_le`,
  `Papers.arxiv_2609_06088.antitoneOn_iqpObj_trajectory`: Theorem `\ref{thm:nonincreasing}`
  integral objective descent and monotone nonincreasing property along trajectories.

## Source correspondence

* `Thieu_p3_260828_arxiv.tex` (`arXiv:2609.06088`, 2026-09-05),
  Section 3 (`Sect-3`):
  - Lemma `\ref{lem:quadratic_bound}` (`\eqref{auxiliary_estimate_Q}`):
    `Papers.arxiv_2609_06088.quadratic_spectral_bound`.
  - Theorem `\ref{thm2}` (`\eqref{sol_bound}`, `\eqref{alpha}`):
    `Papers.arxiv_2609_06088.spectralRate`,
    `Papers.arxiv_2609_06088.iqpTrajectory_dist_solution_le`.
  - Lemma `\ref{lem4}`: `Papers.arxiv_2609_06088.spectralRate_trichotomy`.
  - Corollary `\ref{cor2_new}` (`\eqref{sol_bound2}`, `\eqref{sol_bound3}`):
    `Papers.arxiv_2609_06088.iqpTrajectory_rate_trichotomy`.
  - Theorem `\ref{thm:nonincreasing}` (`\eqref{eq:obj_funct_decrease}`):
    `Papers.arxiv_2609_06088.iqpObj_trajectory_sub_le`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Matrix MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2609_06088

section SpectralRateAndDescent

variable {m n : ℕ}

/-- The spectral convergence rate exponent
$\alpha(Q, \rho) := \max_{\lambda \in \sigma(Q)} \frac{\lambda}{\rho}
\left(\frac{\lambda}{4\rho} - 1\right)$
from `\eqref{alpha}`. -/
noncomputable def spectralRate (Q : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) : ℝ :=
  sSup ((fun lam : ℝ ↦ (lam / ρ) * (lam / (4 * ρ) - 1)) '' spectrum ℝ Q)

lemma spectralRate_def (Q : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    spectralRate Q ρ =
      sSup ((fun lam : ℝ ↦ (lam / ρ) * (lam / (4 * ρ) - 1)) '' spectrum ℝ Q) := rfl

section NonemptyDim

variable [NeZero n]

private lemma spectralRate_eq_sup'_direct {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (ρ : ℝ) :
    let hH : Q.IsHermitian := hQ
    spectralRate Q ρ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin n ↦ ((hH.eigenvalues i) / ρ) * ((hH.eigenvalues i) / (4 * ρ) - 1)) := by
  dsimp only
  let hH : Q.IsHermitian := hQ
  let φ : ℝ → ℝ := fun lam ↦ (lam / ρ) * (lam / (4 * ρ) - 1)
  have himg : φ '' spectrum ℝ Q =
      ((Finset.univ.image (fun i : Fin n ↦ φ (hH.eigenvalues i))) : Set ℝ) := by
    rw [hH.spectrum_real_eq_range_eigenvalues]
    ext y
    simp
  rw [spectralRate_def]
  change sSup (φ '' spectrum ℝ Q) = _
  rw [himg, Finset.coe_image, Finset.sup'_eq_csSup_image]

end NonemptyDim

/-- **Lemma (`lem:quadratic_bound`)**: for symmetric `Q` and nonzero `ρ`, for any `x y`,
$\frac{1}{4\rho^2}\|Q(x - y)\|^2 - \frac{1}{\rho}\langle Q(x - y), x - y\rangle \le$
`spectralRate Q ρ * ‖x - y‖ ^ 2`. -/
theorem quadratic_spectral_bound [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {ρ : ℝ} (hρ : ρ ≠ 0) (x y : EuclideanSpace ℝ (Fin n)) :
    (1 / (4 * ρ ^ 2)) * ‖Q.toEuclideanLin (x - y)‖ ^ 2 -
        ρ⁻¹ * ⟪Q.toEuclideanLin (x - y), x - y⟫_ℝ ≤
      spectralRate Q ρ * ‖x - y‖ ^ 2 := by
  let hH : Q.IsHermitian := hQ
  let M : Matrix (Fin n) (Fin n) ℝ := (1 / (4 * ρ ^ 2)) • (Q * Q) - ρ⁻¹ • Q
  have hQ_entry : ∀ a b : Fin n, Q a b = Q b a := fun a b ↦
    congrFun (congrFun hQ.eq a) b |>.symm
  have hM_symm : M.IsSymm := by
    dsimp [M]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply]
    have h1 : ∑ k : Fin n, Q j k * Q k i = ∑ k : Fin n, Q i k * Q k j :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hQ_entry j k, hQ_entry k i, mul_comm]
    rw [h1, hQ_entry j i]
  let hMH : M.IsHermitian := hM_symm
  let u : EuclideanSpace ℝ (Fin n) := x - y
  have hQuad_of : ∀ v : EuclideanSpace ℝ (Fin n),
      (1 / (4 * ρ ^ 2)) * ‖Q.toEuclideanLin v‖ ^ 2 - ρ⁻¹ * ⟪Q.toEuclideanLin v, v⟫_ℝ =
        v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := fun v ↦ by
    have hQQ : ‖Q.toEuclideanLin v‖ ^ 2 = v.ofLp ⬝ᵥ ((Q * Q) *ᵥ v.ofLp) := by
      rw [← real_inner_self_eq_norm_sq]
      have h1a : ⟪Q.toEuclideanLin v, Q.toEuclideanLin v⟫_ℝ =
          (Q *ᵥ v.ofLp) ⬝ᵥ (Q *ᵥ v.ofLp) :=
        Matrix.inner_toEuclideanCLM Q (Q.toEuclideanLin v) v
      have h1b : (Q *ᵥ v.ofLp) ⬝ᵥ (Q *ᵥ v.ofLp) = v.ofLp ⬝ᵥ ((Q * Q) *ᵥ v.ofLp) := by
        calc (Q *ᵥ v.ofLp) ⬝ᵥ (Q *ᵥ v.ofLp)
            = (v.ofLp ᵥ* Qᵀ) ⬝ᵥ (Q *ᵥ v.ofLp) := by rw [← vecMul_transpose]
          _ = (v.ofLp ᵥ* Q) ⬝ᵥ (Q *ᵥ v.ofLp) := by rw [hQ.eq]
          _ = v.ofLp ⬝ᵥ (Q *ᵥ (Q *ᵥ v.ofLp)) := (dotProduct_mulVec v.ofLp Q (Q *ᵥ v.ofLp)).symm
          _ = v.ofLp ⬝ᵥ ((Q * Q) *ᵥ v.ofLp) := by rw [mulVec_mulVec]
      exact h1a.trans h1b
    have hQu : ⟪Q.toEuclideanLin v, v⟫_ℝ = v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) := by
      rw [real_inner_comm]
      exact Matrix.inner_toEuclideanCLM Q v v
    rw [hQQ, hQu]
    simp only [M, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hQuad_eq := hQuad_of u
  have hnorm_sq : u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  have hM_eig_le : hMH.maxEigenvalue ≤ spectralRate Q ρ := by
    obtain ⟨k, hk⟩ := hMH.isGreatest_range_eigenvalues_maxEigenvalue.1
    let v : EuclideanSpace ℝ (Fin n) := hMH.eigenvectorBasis k
    have hv_norm : ‖v‖ = 1 := hMH.eigenvectorBasis.norm_eq_one k
    have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have h1 : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
      rw [h1, hv_norm, one_pow]
    have hMv_eq : hMH.eigenvalues k • v.ofLp = M *ᵥ v.ofLp :=
      (hMH.mulVec_eigenvectorBasis k).symm
    have hMv_dot : v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = hMH.eigenvalues k := by
      rw [← hMv_eq, dotProduct_smul, hv_dot, smul_eq_mul, mul_one]
    have hv_exp : hMH.maxEigenvalue = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by rw [← hk, hMv_dot]
    have hQv_eq := hQuad_of v
    rw [hv_exp, ← hQv_eq]
    let b := hH.eigenvectorBasis
    have hb_norm_sum : ∑ i : Fin n, ⟪b i, v⟫_ℝ ^ 2 = 1 := by
      have h := b.sum_sq_norm_inner_right v
      simp only [Real.norm_eq_abs, sq_abs] at h
      simpa [hv_norm] using h
    have hQv_inner : ⟪Q.toEuclideanLin v, v⟫_ℝ =
        ∑ i : Fin n, hH.eigenvalues i * ⟪b i, v⟫_ℝ ^ 2 := by
      have hrepr := b.sum_repr' v
      have hlin : Q.toEuclideanLin v = ∑ i : Fin n, ⟪b i, v⟫_ℝ • Q.toEuclideanLin (b i) := by
        conv_lhs => rw [← hrepr]
        simp [map_sum, map_smul]
      have hbi : ∀ i : Fin n, Q.toEuclideanLin (b i) = (hH.eigenvalues i) • b i := fun i ↦ by
        apply WithLp.ofLp_injective 2
        exact hH.mulVec_eigenvectorBasis i
      rw [hlin, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, hbi i, real_inner_smul_left]
      ring
    have hQQv_norm : ‖Q.toEuclideanLin v‖ ^ 2 =
        ∑ i : Fin n, (hH.eigenvalues i) ^ 2 * ⟪b i, v⟫_ℝ ^ 2 := by
      have hrepr := b.sum_repr' v
      have hlin : Q.toEuclideanLin v =
          ∑ i : Fin n, (⟪b i, v⟫_ℝ * hH.eigenvalues i) • b i := by
        conv_lhs => rw [← hrepr]
        simp only [map_sum, map_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hbi : Q.toEuclideanLin (b i) = (hH.eigenvalues i) • b i := by
          apply WithLp.ofLp_injective 2
          exact hH.mulVec_eigenvectorBasis i
        rw [hbi, smul_smul, mul_comm]
      have hsum_b := b.sum_sq_norm_inner_right (Q.toEuclideanLin v)
      simp only [Real.norm_eq_abs, sq_abs] at hsum_b
      rw [← hsum_b]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : ⟪b i, Q.toEuclideanLin v⟫_ℝ = ⟪b i, v⟫_ℝ * hH.eigenvalues i := by
        rw [hlin, inner_sum, Finset.sum_eq_single i]
        · have hbii : ⟪b i, b i⟫_ℝ = 1 := by
            rw [real_inner_self_eq_norm_sq, b.norm_eq_one i, one_pow]
          rw [real_inner_smul_right, hbii, mul_one]
        · intro j _ hji
          rw [real_inner_smul_right, b.orthonormal.2 hji.symm, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      rw [hi]; ring
    rw [hQQv_norm, hQv_inner, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [spectralRate_eq_sup'_direct hQ ρ]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (1 / (4 * ρ ^ 2)) * ((hH.eigenvalues i) ^ 2 * ⟪b i, v⟫_ℝ ^ 2) -
            ρ⁻¹ * (hH.eigenvalues i * ⟪b i, v⟫_ℝ ^ 2) ≤
          (Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin n ↦
              ((hH.eigenvalues j) / ρ) * ((hH.eigenvalues j) / (4 * ρ) - 1))) *
            ⟪b i, v⟫_ℝ ^ 2 := fun i hi ↦ by
      have hcoef : (1 / (4 * ρ ^ 2)) * (hH.eigenvalues i) ^ 2 - ρ⁻¹ * hH.eigenvalues i =
          ((hH.eigenvalues i) / ρ) * ((hH.eigenvalues i) / (4 * ρ) - 1) := by
        field_simp [hρ]
      have hcalc : (1 / (4 * ρ ^ 2)) * ((hH.eigenvalues i) ^ 2 * ⟪b i, v⟫_ℝ ^ 2) -
          ρ⁻¹ * (hH.eigenvalues i * ⟪b i, v⟫_ℝ ^ 2) =
          (((hH.eigenvalues i) / ρ) * ((hH.eigenvalues i) / (4 * ρ) - 1)) * ⟪b i, v⟫_ℝ ^ 2 := by
        rw [← hcoef]; ring
      rw [hcalc]
      exact mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun j : Fin n ↦
          ((hH.eigenvalues j) / ρ) * ((hH.eigenvalues j) / (4 * ρ) - 1)) hi)
        (sq_nonneg _)
    calc ∑ i : Fin n, ((1 / (4 * ρ ^ 2)) * ((hH.eigenvalues i) ^ 2 * ⟪b i, v⟫_ℝ ^ 2) -
            ρ⁻¹ * (hH.eigenvalues i * ⟪b i, v⟫_ℝ ^ 2))
        ≤ ∑ i : Fin n, (Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin n ↦
              ((hH.eigenvalues j) / ρ) * ((hH.eigenvalues j) / (4 * ρ) - 1))) *
            ⟪b i, v⟫_ℝ ^ 2 := Finset.sum_le_sum hterm
      _ = (Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin n ↦
              ((hH.eigenvalues j) / ρ) * ((hH.eigenvalues j) / (4 * ρ) - 1))) *
            ∑ i : Fin n, ⟪b i, v⟫_ℝ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = _ := by rw [hb_norm_sum, mul_one]
  rw [hQuad_eq]
  calc u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)
      ≤ hMH.maxEigenvalue * (u.ofLp ⬝ᵥ u.ofLp) := hMH.dotProduct_le_maxEigenvalue_mul u.ofLp
    _ = hMH.maxEigenvalue * ‖u‖ ^ 2 := by rw [hnorm_sq]
    _ ≤ spectralRate Q ρ * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hM_eig_le (sq_nonneg _)

/-- **Theorem 2** (`thm2`): for symmetric `Q`, `η > 0`, `ρ > 0`, any KKT point `xStar ∈ C_*`
(in particular any global solution of `\eqref{QP problem}`), and `x₀ ∈ C`,
$\|x(t) - x^*\| \le \exp((\alpha / \eta) t) \|x^0 - x^*\|$ for all $t \ge 0$. -/
theorem iqpTrajectory_dist_solution_le [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ iqpKKTSet Q q A b)
    (x₀ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    ‖iqpTrajectory Q q A b hC η ρ x₀ t - xStar‖ ≤
      Real.exp ((spectralRate Q ρ / η) * t) * ‖x₀ - xStar‖ := by
  set x := iqpTrajectory Q q A b hC η ρ x₀
  set α := spectralRate Q ρ
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (-(2 * α / η) * s) * ‖x s - xStar‖ ^ 2
  have hderiv_sq : ∀ s : ℝ, HasDerivAt (fun τ ↦ ‖x τ - xStar‖ ^ 2)
      (2 * ⟪iqpFlowField Q q A b hC η ρ (x s), x s - xStar⟫_ℝ) s := fun s ↦ by
    have hd : HasDerivAt (fun τ ↦ x τ - xStar) (iqpFlowField Q q A b hC η ρ (x s)) s :=
      (hasDerivAt_iqpTrajectory Q q A b hC η ρ x₀ s).sub_const xStar
    have hself : (fun τ ↦ ‖x τ - xStar‖ ^ 2) = fun τ ↦ ⟪x τ - xStar, x τ - xStar⟫_ℝ := by
      funext τ
      exact (real_inner_self_eq_norm_sq _).symm
    have hpr : HasDerivAt (fun τ ↦ ⟪x τ - xStar, x τ - xStar⟫_ℝ)
        (⟪x s - xStar, iqpFlowField Q q A b hC η ρ (x s)⟫_ℝ +
          ⟪iqpFlowField Q q A b hC η ρ (x s), x s - xStar⟫_ℝ) s :=
      hd.inner ℝ hd
    rw [← hself] at hpr
    refine hpr.congr_deriv ?_
    rw [real_inner_comm (x s - xStar)]
    ring
  have hderiv_ψ : ∀ s : ℝ, HasDerivAt ψ
      (Real.exp (-(2 * α / η) * s) *
        (2 * ⟪iqpFlowField Q q A b hC η ρ (x s), x s - xStar⟫_ℝ -
          (2 * α / η) * ‖x s - xStar‖ ^ 2)) s := fun s ↦ by
    have hexp : HasDerivAt (fun τ ↦ Real.exp (-(2 * α / η) * τ))
        (Real.exp (-(2 * α / η) * s) * (-(2 * α / η))) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-(2 * α / η))).exp
    have hmul := hexp.mul (hderiv_sq s)
    refine hmul.congr_deriv ?_
    ring
  have hnonpos : ∀ s : ℝ,
      2 * ⟪iqpFlowField Q q A b hC η ρ (x s), x s - xStar⟫_ℝ -
        (2 * α / η) * ‖x s - xStar‖ ^ 2 ≤ 0 := fun s ↦ by
    set x' := iqpFlowField Q q A b hC η ρ (x s)
    set p := iqpProj A b hC (x s - ρ⁻¹ • (Q.toEuclideanLin (x s) + q))
    have hp_mem : p ∈ iqpFeasible A b :=
      iqpProj_mem A b hC (x s - ρ⁻¹ • (Q.toEuclideanLin (x s) + q))
    have hp_eq : p = x s + η • x' := by
      dsimp [x', iqpFlowField_def, p]
      rw [smul_smul, mul_inv_cancel₀ hη.ne', one_smul]
      abel
    have hvi_proj := inner_iqpProj_le_zero A b hC
      (x s - ρ⁻¹ • (Q.toEuclideanLin (x s) + q)) (iqpKKTSet_subset_iqpFeasible Q q A b hxStar)
    change ⟪x s - ρ⁻¹ • (Q.toEuclideanLin (x s) + q) - p, xStar - p⟫_ℝ ≤ 0 at hvi_proj
    rw [hp_eq] at hvi_proj
    have hproj' : 0 ≤ ⟪η • x' + ρ⁻¹ • (Q.toEuclideanLin (x s) + q),
        xStar - (x s + η • x')⟫_ℝ := by
      have h1 : x s - ρ⁻¹ • (Q.toEuclideanLin (x s) + q) - (x s + η • x') =
          -(η • x' + ρ⁻¹ • (Q.toEuclideanLin (x s) + q)) := by abel
      rwa [h1, inner_neg_left, neg_nonpos] at hvi_proj
    have havi : 0 ≤ ρ⁻¹ * ⟪Q.toEuclideanLin xStar + q, (x s + η • x') - xStar⟫_ℝ := by
      have hsol := (mem_iqpKKTSet_iff_isVariationalInequalitySol.mp hxStar).2
        (x s + η • x') (hp_eq ▸ hp_mem)
      exact mul_nonneg (inv_nonneg.mpr hρ.le) hsol
    have hsum : 0 ≤ ⟪η • x' + ρ⁻¹ • Q.toEuclideanLin (x s - xStar),
        xStar - (x s + η • x')⟫_ℝ := by
      have hrew : ⟪η • x' + ρ⁻¹ • (Q.toEuclideanLin (x s) + q), xStar - (x s + η • x')⟫_ℝ +
          ρ⁻¹ * ⟪Q.toEuclideanLin xStar + q, (x s + η • x') - xStar⟫_ℝ =
          ⟪η • x' + ρ⁻¹ • Q.toEuclideanLin (x s - xStar), xStar - (x s + η • x')⟫_ℝ := by
        have hneg : (x s + η • x') - xStar = -(xStar - (x s + η • x')) := by abel
        rw [hneg, inner_neg_right, mul_neg, ← real_inner_smul_left]
        have hlin : -⟪ρ⁻¹ • (Q.toEuclideanLin xStar + q), xStar - (x s + η • x')⟫_ℝ =
            ⟪-(ρ⁻¹ • (Q.toEuclideanLin xStar + q)), xStar - (x s + η • x')⟫_ℝ :=
          (inner_neg_left _ _).symm
        rw [← sub_eq_add_neg, sub_eq_add_neg, hlin, ← inner_add_left]
        congr 1
        rw [map_sub, smul_sub, smul_add, smul_add]
        abel
      linarith
    have hexpanded : ⟪η • x', x s - xStar⟫_ℝ + η ^ 2 * ‖x'‖ ^ 2 +
        ρ⁻¹ * ⟪Q.toEuclideanLin (x s - xStar), η • x'⟫_ℝ +
        ρ⁻¹ * ⟪Q.toEuclideanLin (x s - xStar), x s - xStar⟫_ℝ ≤ 0 := by
      have hneg : xStar - (x s + η • x') = -((x s - xStar) + η • x') := by abel
      rw [hneg, inner_neg_right, neg_nonneg, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_smul_left] at hsum
      have h1 : ⟪η • x', x s - xStar⟫_ℝ = η * ⟪x', x s - xStar⟫_ℝ :=
        real_inner_smul_left _ _ _
      have h2 : ⟪Q.toEuclideanLin (x s - xStar), η • x'⟫_ℝ =
          η * ⟪Q.toEuclideanLin (x s - xStar), x'⟫_ℝ := real_inner_smul_right _ _ _
      have h3 : ⟪ρ⁻¹ • Q.toEuclideanLin (x s - xStar), x'⟫_ℝ =
          ρ⁻¹ * ⟪Q.toEuclideanLin (x s - xStar), x'⟫_ℝ := real_inner_smul_left _ _ _
      rw [h1, h2]
      rw [h3] at hsum
      nlinarith
    have hsq_comp : ‖η • x' + (2 * ρ)⁻¹ • Q.toEuclideanLin (x s - xStar)‖ ^ 2 =
        η ^ 2 * ‖x'‖ ^ 2 + ρ⁻¹ * ⟪Q.toEuclideanLin (x s - xStar), η • x'⟫_ℝ +
          (1 / (4 * ρ ^ 2)) * ‖Q.toEuclideanLin (x s - xStar)‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hη.le, mul_pow,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), mul_pow,
        real_inner_smul_right, real_inner_comm (η • x')]
      have h4 : ((2 * ρ)⁻¹) ^ 2 = 1 / (4 * ρ ^ 2) := by ring
      have h2' : 2 * ((2 * ρ)⁻¹ * ⟪η • x', Q.toEuclideanLin (x s - xStar)⟫_ℝ) =
          ρ⁻¹ * ⟪η • x', Q.toEuclideanLin (x s - xStar)⟫_ℝ := by
        rw [← mul_assoc]; congr 1; field_simp [hρ.ne']
      rw [h4, h2']
    have hqb := quadratic_spectral_bound hQ hρ.ne' (x s) xStar
    have hη_ineq : η * ⟪x', x s - xStar⟫_ℝ ≤ α * ‖x s - xStar‖ ^ 2 := by
      have h1 : ⟪η • x', x s - xStar⟫_ℝ ≤
          (1 / (4 * ρ ^ 2)) * ‖Q.toEuclideanLin (x s - xStar)‖ ^ 2 -
            ρ⁻¹ * ⟪Q.toEuclideanLin (x s - xStar), x s - xStar⟫_ℝ := by
        linarith [sq_nonneg ‖η • x' + (2 * ρ)⁻¹ • Q.toEuclideanLin (x s - xStar)‖]
      rw [real_inner_smul_left] at h1
      exact h1.trans hqb
    have hmul := mul_le_mul_of_nonneg_left hη_ineq (div_pos (by norm_num : (0 : ℝ) < 2) hη).le
    have hlhs : (2 / η) * (η * ⟪x', x s - xStar⟫_ℝ) = 2 * ⟪x', x s - xStar⟫_ℝ := by
      field_simp [hη.ne']
    have hrhs : (2 / η) * (α * ‖x s - xStar‖ ^ 2) = (2 * α / η) * ‖x s - xStar‖ ^ 2 := by ring
    linarith
  have hanti : Antitone ψ := by
    refine antitone_of_deriv_nonpos (fun s ↦ (hderiv_ψ s).differentiableAt) fun s ↦ ?_
    rw [(hderiv_ψ s).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hnonpos s)
  have hle_0 : ψ t ≤ ψ 0 := hanti ht
  simp only [ψ, mul_zero, Real.exp_zero, one_mul, x, iqpTrajectory_zero] at hle_0
  have hsq_le : ‖x t - xStar‖ ^ 2 ≤ Real.exp ((2 * α / η) * t) * ‖x₀ - xStar‖ ^ 2 := by
    have hexp_pos : 0 < Real.exp ((2 * α / η) * t) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hle_0 hexp_pos.le
    rw [← mul_assoc, ← Real.exp_add, show (2 * α / η) * t + -(2 * α / η) * t = 0 by ring,
      Real.exp_zero, one_mul] at hmul
    exact hmul
  have hrad : Real.exp ((2 * α / η) * t) * ‖x₀ - xStar‖ ^ 2 =
      (Real.exp ((α / η) * t) * ‖x₀ - xStar‖) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  rw [hrad] at hsq_le
  exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

/-- **Lemma (`lem4`)**: trichotomy for `spectralRate Q ρ` in terms of `spectrum ℝ Q` and
`(0, 4 * ρ)`. -/
theorem spectralRate_trichotomy [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (spectrum ℝ Q ⊆ Set.Ioo 0 (4 * ρ) → spectralRate Q ρ < 0) ∧
    ((spectrum ℝ Q ⊆ Set.Icc 0 (4 * ρ) ∧ (spectrum ℝ Q ∩ {0, 4 * ρ}).Nonempty) →
      spectralRate Q ρ = 0) ∧
    (¬ spectrum ℝ Q ⊆ Set.Icc 0 (4 * ρ) → 0 < spectralRate Q ρ) := by
  let hH : Q.IsHermitian := hQ
  let φ : ℝ → ℝ := fun lam ↦ (lam / ρ) * (lam / (4 * ρ) - 1)
  have hφ_neg : ∀ lam ∈ Set.Ioo 0 (4 * ρ), φ lam < 0 := fun lam ⟨h0, h4⟩ ↦ by
    have h1 : 0 < lam / ρ := div_pos h0 hρ
    have h2 : lam / (4 * ρ) - 1 < 0 := sub_neg.mpr ((div_lt_one (by positivity)).mpr h4)
    exact mul_neg_of_pos_of_neg h1 h2
  have hφ_zero_0 : φ 0 = 0 := by simp [φ]
  have hφ_zero_4 : φ (4 * ρ) = 0 := by simp [φ, hρ.ne']
  have hφ_nonpos : ∀ lam ∈ Set.Icc 0 (4 * ρ), φ lam ≤ 0 := fun lam ⟨h0, h4⟩ ↦ by
    have h1 : 0 ≤ lam / ρ := div_nonneg h0 hρ.le
    have h2 : lam / (4 * ρ) - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one (by positivity)).mpr h4)
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  have hφ_pos : ∀ lam ∉ Set.Icc 0 (4 * ρ), 0 < φ lam := fun lam hnot ↦ by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · have h1 : lam / ρ < 0 := div_neg_of_neg_of_pos hlt hρ
      have h2 : lam / (4 * ρ) - 1 < 0 :=
        sub_neg.mpr ((div_lt_one (by positivity)).mpr (by linarith))
      exact mul_pos_of_neg_of_neg h1 h2
    · have h1 : 0 < lam / ρ := div_pos (by linarith) hρ
      have h2 : 0 < lam / (4 * ρ) - 1 := sub_pos.mpr ((one_lt_div (by positivity)).mpr hgt)
      exact mul_pos h1 h2
  have hsup := spectralRate_eq_sup'_direct hQ ρ
  change spectralRate Q ρ =
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ φ (hH.eigenvalues i)) at hsup
  refine ⟨fun hsub ↦ ?_, fun ⟨hsub, hmem⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · rw [hsup, Finset.sup'_lt_iff]
    intro i _
    exact hφ_neg _ (hsub (hH.eigenvalues_mem_spectrum_real i))
  · rw [hsup]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro i _
      exact hφ_nonpos _ (hsub (hH.eigenvalues_mem_spectrum_real i))
    · obtain ⟨z, hz_spec, hz_eq⟩ := hmem
      rw [hH.spectrum_real_eq_range_eigenvalues, Set.mem_range] at hz_spec
      obtain ⟨i, hi_eq⟩ := hz_spec
      have hz_val : φ (hH.eigenvalues i) = 0 := by
        rw [hi_eq]
        rcases hz_eq with rfl | rfl <;> [exact hφ_zero_0; exact hφ_zero_4]
      calc (0 : ℝ) = φ (hH.eigenvalues i) := hz_val.symm
        _ ≤ _ := Finset.le_sup' (fun j : Fin n ↦ φ (hH.eigenvalues j)) (Finset.mem_univ i)
  · rw [Set.not_subset] at hnot
    obtain ⟨lam, hlam_spec, hlam_not⟩ := hnot
    rw [hH.spectrum_real_eq_range_eigenvalues, Set.mem_range] at hlam_spec
    obtain ⟨i, rfl⟩ := hlam_spec
    rw [hsup]
    exact lt_of_lt_of_le (hφ_pos _ hlam_not)
      (Finset.le_sup' (fun j : Fin n ↦ φ (hH.eigenvalues j)) (Finset.mem_univ i))

private lemma posDef_of_spectrum_subset_Ioo {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {ρ : ℝ} (hsub : spectrum ℝ Q ⊆ Set.Ioo 0 (4 * ρ)) : Q.PosDef := by
  let hH : Q.IsHermitian := hQ
  rw [hH.posDef_iff_eigenvalues_pos]
  intro i
  exact (hsub (hH.eigenvalues_mem_spectrum_real i)).1

/-- Existence of a global minimizer and KKT point when $Q$ is symmetric positive definite and
the feasible polyhedron is nonempty. -/
lemma exists_unique_isMinOn_of_posDef {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (hQ_pd : Q.PosDef) (q : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (hC : (iqpFeasible A b).Nonempty) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      ∃ pStar : Fin n → ℝ,
        xStar = WithLp.toLp 2 pStar ∧
        Optimization.IsQPPrimalOpt Q q.ofLp (-A) (-b) pStar ∧
        xStar ∈ iqpFeasible A b ∧
        IsMinOn (iqpObj Q q) (iqpFeasible A b) xStar ∧
        xStar ∈ iqpKKTSet Q q A b := by
  have ⟨x_init, hx_init⟩ := hC
  have hfeas_qp : ∃ p₀ : Fin n → ℝ, Optimization.IsQPFeasible (-A) (-b) p₀ :=
    ⟨x_init.ofLp, (mem_iqpFeasible_iff_isQPFeasible A b x_init).mp hx_init⟩
  obtain ⟨pStar, hpStar⟩ :=
    Optimization.exists_isQPPrimalOpt_of_posDef hQ_pd q.ofLp (-A) (-b) hfeas_qp
  let xStar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 pStar
  have hxStar_mem : xStar ∈ iqpFeasible A b :=
    (mem_iqpFeasible_iff_isQPFeasible A b xStar).mpr hpStar.feasible
  have hxStar_min : IsMinOn (iqpObj Q q) (iqpFeasible A b) xStar := fun y hy ↦ by
    have h1 := hpStar.le_of_feasible ((mem_iqpFeasible_iff_isQPFeasible A b y).mp hy)
    simpa [iqpObj_eq_qpObj, xStar] using h1
  have hxStar_kkt : xStar ∈ iqpKKTSet Q q A b :=
    mem_iqpKKTSet_of_isLocalMinOn hQ hxStar_mem hxStar_min.isLocalMinOn
  exact ⟨xStar, pStar, rfl, hpStar, hxStar_mem, hxStar_min, hxStar_kkt⟩

/-- **Corollary 2** (`cor2_new`): convergence-rate trichotomy (a)--(c) combining Theorem 2 and
Lemma 4. -/
theorem iqpTrajectory_rate_trichotomy [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    let x := iqpTrajectory Q q A b hC η ρ x₀
    let α := spectralRate Q ρ
    (spectrum ℝ Q ⊆ Set.Ioo 0 (4 * ρ) →
      ∃! xStar : EuclideanSpace ℝ (Fin n),
        xStar ∈ iqpFeasible A b ∧ IsMinOn (iqpObj Q q) (iqpFeasible A b) xStar ∧
        α < 0 ∧
        (∀ t ≥ (0 : ℝ), ‖x t - xStar‖ ≤ Real.exp ((α / η) * t) * ‖x₀ - xStar‖) ∧
        Tendsto x atTop (𝓝 xStar)) ∧
    ((spectrum ℝ Q ⊆ Set.Icc 0 (4 * ρ) ∧ (spectrum ℝ Q ∩ {0, 4 * ρ}).Nonempty) →
      ∀ xStar ∈ iqpKKTSet Q q A b, ∀ t ≥ (0 : ℝ), ‖x t - xStar‖ ≤ ‖x₀ - xStar‖) ∧
    (¬ spectrum ℝ Q ⊆ Set.Icc 0 (4 * ρ) →
      0 < α ∧
      ∀ xStar ∈ iqpKKTSet Q q A b,
        (x₀ = xStar → ∀ t ≥ (0 : ℝ), x t = xStar) ∧
        (x₀ ≠ xStar → ∀ t ≥ (0 : ℝ), ‖x t - xStar‖ / ‖x₀ - xStar‖ ≤ Real.exp ((α / η) * t))) := by
  dsimp only
  set x := iqpTrajectory Q q A b hC η ρ x₀
  set α := spectralRate Q ρ
  have htri := spectralRate_trichotomy hQ hρ
  refine ⟨fun hsub ↦ ?_, fun ⟨hsub, hinter⟩ xStar hxStar t ht ↦ ?_, fun hnot ↦ ?_⟩
  · have hQ_pd : Q.PosDef := posDef_of_spectrum_subset_Ioo hQ hsub
    have hα_neg : α < 0 := htri.1 hsub
    obtain ⟨xStar, pStar, rfl, hpStar, hxStar_mem, hxStar_min, hxStar_kkt⟩ :=
      exists_unique_isMinOn_of_posDef hQ hQ_pd q A b hC
    have hbound : ∀ t ≥ (0 : ℝ),
        ‖iqpTrajectory Q q A b hC η ρ x₀ t - WithLp.toLp 2 pStar‖ ≤
          Real.exp ((α / η) * t) * ‖x₀ - WithLp.toLp 2 pStar‖ :=
      fun t ht ↦ iqpTrajectory_dist_solution_le hQ q A b hC hη hρ hxStar_kkt x₀ ht
    have hlim : Tendsto x atTop (𝓝 (WithLp.toLp 2 pStar)) := by
      have hexp : Tendsto (fun t ↦ Real.exp ((α / η) * t) *
          ‖x₀ - WithLp.toLp 2 pStar‖) atTop (𝓝 0) := by
        have hneg : α / η < 0 := div_neg_of_neg_of_pos hα_neg hη
        have hlin : Tendsto (fun t ↦ (α / η) * t) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg hneg tendsto_id
        simpa [mul_zero] using
          (Real.tendsto_exp_atBot.comp hlin).mul_const ‖x₀ - WithLp.toLp 2 pStar‖
      have hdist0 : Tendsto (fun t ↦ dist (x t) (WithLp.toLp 2 pStar)) atTop (𝓝 0) :=
        squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg)
          (eventually_atTop.mpr ⟨0, fun t ht ↦ by simpa [dist_eq_norm] using hbound t ht⟩) hexp
      exact tendsto_iff_dist_tendsto_zero.mpr hdist0
    refine ⟨WithLp.toLp 2 pStar, ⟨hxStar_mem, hxStar_min, hα_neg, hbound, hlim⟩, fun y hy ↦ ?_⟩
    have hy_opt : Optimization.IsQPPrimalOpt Q q.ofLp (-A) (-b) y.ofLp :=
      Optimization.isQPPrimalOpt_iff_isMinOn.mpr
        ⟨(mem_iqpFeasible_iff_isQPFeasible A b y).mp hy.1, fun p hp ↦ by
          have h1 := hy.2.1 ((mem_iqpFeasible_iff_isQPFeasible A b (WithLp.toLp 2 p)).mpr hp)
          simpa [iqpObj_eq_qpObj] using h1⟩
    exact WithLp.ofLp_injective 2 (Optimization.eq_of_isQPPrimalOpt_of_posDef hQ_pd hy_opt hpStar)
  · have hα_zero : α = 0 := htri.2.1 ⟨hsub, hinter⟩
    have hbd := iqpTrajectory_dist_solution_le hQ q A b hC hη hρ hxStar x₀ ht
    change ‖iqpTrajectory Q q A b hC η ρ x₀ t - xStar‖ ≤ ‖x₀ - xStar‖
    simpa [α, hα_zero] using hbd
  · have hα_pos : 0 < α := htri.2.2 hnot
    refine ⟨hα_pos, fun xStar hxStar ↦ ⟨fun h0 t ht ↦ ?_, fun hne t ht ↦ ?_⟩⟩
    · have hbd := iqpTrajectory_dist_solution_le hQ q A b hC hη hρ hxStar x₀ ht
      rw [h0, sub_self, norm_zero, mul_zero] at hbd
      change iqpTrajectory Q q A b hC η ρ x₀ t = xStar
      rw [h0]
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hbd (norm_nonneg _)))
    · have hpos : 0 < ‖x₀ - xStar‖ := norm_sub_pos_iff.mpr hne
      exact (div_le_iff₀ hpos).mpr
        (by simpa [mul_comm] using iqpTrajectory_dist_solution_le hQ q A b hC hη hρ hxStar x₀ ht)

/-- **Theorem (`thm:nonincreasing`)**: along any feasible trajectory $x(\cdot)$ with $\eta > 0$,
$\rho > 0$, and $0 \le t_1 \le t_2$,
$f(x(t_2)) \le f(x(t_1)) - \rho \eta \int_{t_1}^{t_2} \|\dot{x}(s)\|^2\,ds$,
and in particular $t \mapsto f(x(t))$ is antitone on $[0, \infty)$. -/
theorem iqpObj_trajectory_sub_le {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ iqpFeasible A b)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    let x := iqpTrajectory Q q A b hC η ρ x₀
    iqpObj Q q (x t₂) ≤ iqpObj Q q (x t₁) -
      ρ * η * ∫ s in t₁..t₂, ‖iqpFlowField Q q A b hC η ρ (x s)‖ ^ 2 := by
  dsimp only
  set x := iqpTrajectory Q q A b hC η ρ x₀
  set x' : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ iqpFlowField Q q A b hC η ρ (x t)
  have hx_cont : Continuous x := continuous_iqpTrajectory Q q A b hC η ρ x₀
  have hx'_cont : Continuous x' :=
    (lipschitzWith_iqpFlowField Q q A b hC η ρ).continuous.comp hx_cont
  have hx'sq_cont : Continuous fun t ↦ ‖x' t‖ ^ 2 := hx'_cont.norm.pow 2
  have hgrad_cont : Continuous fun s ↦ ⟪Q.toEuclideanLin (x s) + q, x' s⟫_ℝ := by
    have h1 : Continuous fun s ↦ Q.toEuclideanLin.toContinuousLinearMap (x s) + q :=
      (Q.toEuclideanLin.toContinuousLinearMap.continuous.comp hx_cont).add continuous_const
    exact h1.inner hx'_cont
  have hderiv_obj : ∀ s : ℝ, HasDerivAt (fun τ ↦ iqpObj Q q (x τ))
      ⟪Q.toEuclideanLin (x s) + q, x' s⟫_ℝ s := fun s ↦ by
    have h1 := (hasGradientAt_iqpObj hQ q (x s)).hasFDerivAt
    have h2 := hasDerivAt_iqpTrajectory Q q A b hC η ρ x₀ s
    have hcomp := h1.comp_hasDerivAt s h2
    simp only [InnerProductSpace.toDual_apply_apply] at hcomp
    exact hcomp
  have hcomb_int : IntervalIntegrable
      (fun s ↦ ρ * η * ‖x' s‖ ^ 2 + ⟪Q.toEuclideanLin (x s) + q, x' s⟫_ℝ) volume t₁ t₂ :=
    ((continuous_const.mul hx'sq_cont).add hgrad_cont).intervalIntegrable t₁ t₂
  have hint_comb : ∫ s in t₁..t₂,
      (ρ * η * ‖x' s‖ ^ 2 + ⟪Q.toEuclideanLin (x s) + q, x' s⟫_ℝ) ≤ 0 := by
    simpa using intervalIntegral.integral_mono_on ht₁₂ hcomb_int
      (continuous_const.intervalIntegrable t₁ t₂) fun s hs ↦
      iqpTrajectory_deriv_norm_sq_add_inner_le_zero Q q A b hC hη hρ hx₀ (ht₁.trans hs.1)
  have hint_grad : ∫ s in t₁..t₂, ⟪Q.toEuclideanLin (x s) + q, x' s⟫_ℝ =
      iqpObj Q q (x t₂) - iqpObj Q q (x t₁) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv_obj s)
      (hgrad_cont.intervalIntegrable t₁ t₂)
  have h1 : IntervalIntegrable (fun s ↦ ρ * η * ‖x' s‖ ^ 2) volume t₁ t₂ :=
    (continuous_const.mul hx'sq_cont).intervalIntegrable t₁ t₂
  have h2 : IntervalIntegrable (fun s ↦ ⟪Q.toEuclideanLin (x s) + q, x' s⟫_ℝ) volume t₁ t₂ :=
    hgrad_cont.intervalIntegrable t₁ t₂
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul, hint_grad]
    at hint_comb
  linarith

/-- Objective nonincreasing corollary of `Papers.arxiv_2609_06088.iqpObj_trajectory_sub_le`. -/
theorem antitoneOn_iqpObj_trajectory {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ iqpFeasible A b) :
    AntitoneOn (fun t ↦ iqpObj Q q (iqpTrajectory Q q A b hC η ρ x₀ t)) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  have hdec := iqpObj_trajectory_sub_le hQ q A b hC hη hρ hx₀ ht₁ ht₁₂
  have hint_nn : 0 ≤ ρ * η * ∫ s in t₁..t₂,
      ‖iqpFlowField Q q A b hC η ρ (iqpTrajectory Q q A b hC η ρ x₀ s)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hρ.le hη.le)
      (intervalIntegral.integral_nonneg ht₁₂ fun _ _ ↦ sq_nonneg _)
  linarith

end SpectralRateAndDescent

end Papers.arxiv_2609_06088
