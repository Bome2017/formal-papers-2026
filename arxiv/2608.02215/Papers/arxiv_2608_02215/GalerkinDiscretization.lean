module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximiliano Larrain Silva, Amit Acharya,
   "Solving the Dissipation Inequality not as a constitutive restriction", arXiv:2608.02215
   (v1), https://arxiv.org/abs/2608.02215v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2608_02215.DualVariational

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Galerkin Finite Element Discretization, Gradient Flow, and Newton–Raphson Jacobian

This module formalizes the finite element Galerkin discretization of the dual variational
scheme in Section 3 of `arXiv:2608.02215v1`, including the mass matrix, nodal residuals,
weak-to-nodal gradient-flow ODE equivalence, forward-Euler step system, partial derivatives of
the dual-to-primal map, Newton–Raphson Jacobian bilinear form and matrix blocks, positive
semi-definiteness on the DtP zone, and counterexamples for two source discrepancies.

## Main declarations

* `massMatrix`, `massMatrix_symm`, and `massMatrix_quad_nonneg`: Finite element mass matrix
  `M^{AB} = ∫_0^T N^A(t) N^B(t) dt`, its symmetry, and positive semi-definiteness.
* `residualAlpha`, `residualBeta`, `dualFirstVariation_eq_galerkin`,
  `galerkin_gradient_flow_iff`, and `galerkin_forward_euler_iff`: Nodal gradient-flow residuals
  and equivalence between the variational form and decoupled nodal linear systems.
* `deriv_dtpP_eq`, `deriv_dtpS_eq`, `deriv_dtpA_alpha_eq`, `deriv_dtpA_beta_eq`, and
  `deriv_dtp_components`: Partial derivatives of `(dtpP, dtpS, dtpA)` with respect to dual
  variables.
* `jacobianBilinear`, `jacobianAlphaAlpha`, `jacobianAlphaBeta`, `jacobianBetaAlpha`,
  `jacobianBetaBeta`, `jacobianBilinear_eq_galerkin`, and `jacobianBilinear_diag_nonneg`:
  Consistent second-variation Jacobian bilinear form, four finite element matrix blocks,
  Galerkin assembly identity, and positive semi-definiteness on the DtP zone.
* `jacobianBetaBetaPrinted`, `jacobianBetaBetaPrinted_not_nonneg`, and
  `algorithm_dtp_check_insufficient`: Counterexamples documenting two statement discrepancies in
  the source text.

## Source correspondence

Formalizes Section 3 (equations `\eqref{eq:grad_flow}` through `\eqref{eq:NR_system}` and Table 1
`\ref{tab:algorithm}`) of `main.tex` (`arXiv:2608.02215v1`).

## Formalization Notes

Two discrepancies in `main.tex` (`arXiv:2608.02215v1`) are recorded
and verified with concrete counterexamples:
1. In Section 3, Eq. (39) following Eq. (38) (`\eqref{eq:Jacob2}`, `main.tex` line 373), the
   second term in `J_{(\beta\beta)}^{AD}` is printed with `+ \partial a_H / \partial \beta`
   instead of `- \partial a_H / \partial \beta` from Eqs. (36) and (38)
   (`\eqref{eq:Jacob1}`–`\eqref{eq:Jacob2}`). Because `\partial a_H / \partial \beta = -1 / c_a`,
   the printed sign yields `- (1 / c_a) N^A N^D` and evaluates to `-1 / c_a < 0` on `[0, 1]` for
   the constant shape function `N^0(t) = 1` (`jacobianBetaBetaPrinted_not_nonneg`), whereas the
   consistent `-` sign yields a positive semi-definite Jacobian (`jacobianBilinear_diag_nonneg`).
2. In Table 1 (`\ref{tab:algorithm}`), Step 2a.iii writes the DtP zone check as
   `a_{H_k} > -c_a + tol_{DtP}` rather than `\alpha > -c_s` (`\eqref{eq:dtp_zone}`). Theorem
   `algorithm_dtp_check_insufficient` exhibits positive benchmark parameters (`c_s = 10^3`,
   `c_a = 10^{15}`, `l = 1`, `\bar{a} = 0`, `\beta = 0`, `tol_{DtP} = 1`, `\alpha = -10^3`) for
   which `a_H = -10^{-12} > -c_a + tol_{DtP}` holds while `\alpha = -c_s` violates `-c_s < \alpha`.
-/

public section

namespace Papers.arxiv_2608_02215

open Filter MeasureTheory Set Topology
open scoped BigOperators

noncomputable section

private lemma hasDerivAt_quad (a₂ a₁ a₀ x : ℝ) :
    HasDerivAt (fun y ↦ a₂ * y ^ 2 + a₁ * y + a₀) (2 * a₂ * x + a₁) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    have hmul := (hasDerivAt_id x).mul (hasDerivAt_id x)
    have hfun : (id * id : ℝ → ℝ) = fun y ↦ y ^ 2 := by ext y; simp [sq]
    have hval : (1 : ℝ) * id x + id x * 1 = 2 * x := by simp; ring
    rwa [hfun, hval] at hmul
  have hq : HasDerivAt (fun y : ℝ ↦ a₂ * y ^ 2) (2 * a₂ * x) x := by
    have h := hsq.const_mul a₂
    have hval : a₂ * (2 * x) = 2 * a₂ * x := by ring
    rwa [hval] at h
  have hl : HasDerivAt (fun y : ℝ ↦ a₁ * y) a₁ x := by
    simpa using (hasDerivAt_id x).const_mul a₁
  have hsum := (hq.add hl).add_const a₀
  simpa [Pi.add_def] using hsum

section Galerkin

variable {ι : Type*}

private lemma intervalIntegrable_finset_sum {s : Finset ι} {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {s : Finset ι} {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := intervalIntegrable_finset_sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add h1 h2, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integrable_bilinear_sum [Fintype ι] {T : ℝ} {K : ℝ → ℝ} {Φ Ψ : ι → ℝ → ℝ}
    (hint : ∀ A C : ι, IntervalIntegrable (fun t ↦ K t * Φ A t * Ψ C t) volume 0 T)
    (u w : ι → ℝ) :
    IntervalIntegrable (fun t ↦ K t * (∑ C : ι, w C * Ψ C t) * (∑ A : ι, u A * Φ A t))
      volume 0 T := by
  have hexp : (fun t ↦ K t * (∑ C : ι, w C * Ψ C t) * (∑ A : ι, u A * Φ A t)) =
      fun t ↦ ∑ A : ι, ∑ C : ι, u A * (K t * Φ A t * Ψ C t) * w C := by
    ext t
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun C _ ↦ by ring
  rw [hexp]
  exact intervalIntegrable_finset_sum fun A _ ↦ intervalIntegrable_finset_sum fun C _ ↦
    ((hint A C).const_mul (u A)).mul_const (w C)

private lemma integral_bilinear_sum [Fintype ι] {T : ℝ} {K : ℝ → ℝ} {Φ Ψ : ι → ℝ → ℝ}
    (hint : ∀ A C : ι, IntervalIntegrable (fun t ↦ K t * Φ A t * Ψ C t) volume 0 T)
    (u w : ι → ℝ) :
    (∫ t in (0 : ℝ)..T, K t * (∑ C : ι, w C * Ψ C t) * (∑ A : ι, u A * Φ A t)) =
      ∑ A : ι, ∑ C : ι, u A * (∫ t in (0 : ℝ)..T, K t * Φ A t * Ψ C t) * w C := by
  have hint_uw : ∀ A C : ι,
      IntervalIntegrable (fun t ↦ u A * (K t * Φ A t * Ψ C t) * w C) volume 0 T :=
    fun A C ↦ ((hint A C).const_mul (u A)).mul_const (w C)
  have hexp : (fun t ↦ K t * (∑ C : ι, w C * Ψ C t) * (∑ A : ι, u A * Φ A t)) =
      fun t ↦ ∑ A : ι, ∑ C : ι, u A * (K t * Φ A t * Ψ C t) * w C := by
    ext t
    calc
      K t * (∑ C : ι, w C * Ψ C t) * (∑ A : ι, u A * Φ A t)
        = ∑ A : ι, (K t * (∑ C : ι, w C * Ψ C t)) * (u A * Φ A t) := by rw [Finset.mul_sum]
      _ = ∑ A : ι, ∑ C : ι, u A * (K t * Φ A t * Ψ C t) * w C := by
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun C _ ↦ by ring
  rw [hexp, intervalIntegral_finset_sum fun A _ ↦
    intervalIntegrable_finset_sum fun C _ ↦ hint_uw A C]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [intervalIntegral_finset_sum fun C _ ↦ hint_uw A C]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]

/-- Galerkin finite element mass matrix `M^{AB} = ∫_0^T N^A(t) * N^B(t) dt`. -/
@[expose] def massMatrix (T : ℝ) (N : ι → ℝ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun A B ↦ ∫ t in (0 : ℝ)..T, N A t * N B t

@[simp]
theorem massMatrix_apply (T : ℝ) (N : ι → ℝ → ℝ) (A B : ι) :
    massMatrix T N A B = ∫ t in (0 : ℝ)..T, N A t * N B t :=
  rfl

/-- Symmetry of the Galerkin mass matrix `M^{AB} = M^{BA}`. -/
theorem massMatrix_symm (T : ℝ) (N : ι → ℝ → ℝ) :
    (massMatrix T N).IsSymm := by
  refine Matrix.IsSymm.ext fun A B ↦ ?_
  simp only [massMatrix_apply]
  exact intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _

/-- Positive semi-definiteness of the Galerkin mass matrix quadratic form on `[0, T]` (`0 ≤ T`). -/
theorem massMatrix_quad_nonneg [Fintype ι] {T : ℝ} (hT : 0 ≤ T) {N : ι → ℝ → ℝ}
    (hN : ∀ A, ContinuousOn (N A) (Icc 0 T)) (v : ι → ℝ) :
    (∑ A : ι, ∑ B : ι, v A * massMatrix T N A B * v B) =
      (∫ t in (0 : ℝ)..T, (∑ A : ι, v A * N A t) ^ 2) ∧
      0 ≤ ∑ A : ι, ∑ B : ι, v A * massMatrix T N A B * v B := by
  have hint : ∀ A B : ι, IntervalIntegrable (fun t ↦ (1 : ℝ) * N A t * N B t) volume 0 T :=
    fun A B ↦ ((continuousOn_const.mul (hN A)).mul (hN B)).intervalIntegrable_of_Icc hT
  have heq : (∑ A : ι, ∑ B : ι, v A * massMatrix T N A B * v B) =
      ∫ t in (0 : ℝ)..T, (∑ A : ι, v A * N A t) ^ 2 := by
    have hb := (integral_bilinear_sum hint v v).symm
    simpa [massMatrix_apply, one_mul, sq] using hb
  exact ⟨heq, heq ▸ intervalIntegral.integral_nonneg hT fun t _ ↦ sq_nonneg _⟩

/-- Galerkin nodal residual component `R_{(α)}^A` associated with variations `δα`. -/
@[expose] def residualAlpha (T cs ca : ℝ)
    (l fc sbar abar α β : ℝ → ℝ) (N : ι → ℝ → ℝ) (A : ι) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    (l t * (fc t + dtpA ca (l t) (abar t) (α t) (β t)) -
      (1 / 2) * dtpS cs (sbar t) (α t) ^ 2) * N A t

@[simp]
theorem residualAlpha_apply (T cs ca : ℝ)
    (l fc sbar abar α β : ℝ → ℝ) (N : ι → ℝ → ℝ) (A : ι) :
    residualAlpha T cs ca l fc sbar abar α β N A =
      ∫ t in (0 : ℝ)..T,
        (l t * (fc t + dtpA ca (l t) (abar t) (α t) (β t)) -
          (1 / 2) * dtpS cs (sbar t) (α t) ^ 2) * N A t :=
  rfl

/-- Galerkin nodal residual component `R_{(β)}^A` associated with variations `δβ`. -/
@[expose] def residualBeta (T p₀ cp ca : ℝ)
    (l fc pbar abar α β βt : ℝ → ℝ) (N : ι → ℝ → ℝ) (A : ι) : ℝ :=
  (∫ t in (0 : ℝ)..T,
    (-dtpP cp (pbar t) (βt t) * deriv (N A) t -
      fc t * N A t -
      dtpA ca (l t) (abar t) (α t) (β t) * N A t)) -
    p₀ * N A 0

@[simp]
theorem residualBeta_apply (T p₀ cp ca : ℝ)
    (l fc pbar abar α β βt : ℝ → ℝ) (N : ι → ℝ → ℝ) (A : ι) :
    residualBeta T p₀ cp ca l fc pbar abar α β βt N A =
      (∫ t in (0 : ℝ)..T,
        (-dtpP cp (pbar t) (βt t) * deriv (N A) t -
          fc t * N A t -
          dtpA ca (l t) (abar t) (α t) (β t) * N A t)) -
        p₀ * N A 0 :=
  rfl

/-- Decomposition of `dualFirstVariation` into the Galerkin nodal residuals `residualAlpha` and
`residualBeta` under finite element test-function expansions. -/
theorem dualFirstVariation_eq_galerkin [Fintype ι] {T p₀ cp cs ca : ℝ} (hT : 0 ≤ T)
    {l fc pbar sbar abar α β βt : ℝ → ℝ} {N : ι → ℝ → ℝ}
    (hl : ContinuousOn l (Icc 0 T)) (hfc : ContinuousOn fc (Icc 0 T))
    (hsbar : ContinuousOn sbar (Icc 0 T)) (habar : ContinuousOn abar (Icc 0 T))
    (hα : ContinuousOn α (Icc 0 T)) (hβ : ContinuousOn β (Icc 0 T))
    (hzone : ∀ t ∈ Icc 0 T, InDtPZone cs (α t))
    (hN : ∀ A, ContinuousOn (N A) (Icc 0 T))
    (hMp : ∀ A, IntervalIntegrable (fun t ↦ dtpP cp (pbar t) (βt t) * deriv (N A) t) volume 0 T)
    (δαCoeff δβCoeff : ι → ℝ) :
    let δα : ℝ → ℝ := fun t ↦ ∑ A : ι, δαCoeff A * N A t
    let δβ : ℝ → ℝ := fun t ↦ ∑ A : ι, δβCoeff A * N A t
    let δβt : ℝ → ℝ := fun t ↦ ∑ A : ι, δβCoeff A * deriv (N A) t
    dualFirstVariation T p₀ cp cs ca l fc pbar sbar abar α β βt δα δβ δβt =
      (∑ A : ι, δαCoeff A * residualAlpha T cs ca l fc sbar abar α β N A) +
      (∑ A : ι, δβCoeff A * residualBeta T p₀ cp ca l fc pbar abar α β βt N A) := by
  intro δα δβ δβt
  let rα : ℝ → ℝ := fun t ↦ l t * (fc t + dtpA ca (l t) (abar t) (α t) (β t)) -
    (1 / 2) * dtpS cs (sbar t) (α t) ^ 2
  let rβ : ℝ → ℝ := fun t ↦ -fc t - dtpA ca (l t) (abar t) (α t) (β t)
  have hrα_cont : ContinuousOn rα (Icc 0 T) :=
    (hl.mul (hfc.add (habar.add (((hl.mul hα).sub hβ).div_const ca)))).sub
      (continuousOn_const.mul (((continuousOn_const.mul hsbar).div (hα.add continuousOn_const)
        fun t ht ↦ (add_pos_of_inDtPZone (hzone t ht)).ne').pow 2))
  have hrβ_cont : ContinuousOn rβ (Icc 0 T) :=
    hfc.neg.sub (habar.add (((hl.mul hα).sub hβ).div_const ca))
  have h1 : ∀ A, IntervalIntegrable
      (fun t ↦ δαCoeff A * (rα t * N A t)) volume 0 T := fun A ↦
    ((hrα_cont.mul (hN A)).const_mul (δαCoeff A)).intervalIntegrable_of_Icc hT
  have h2 : ∀ A, IntervalIntegrable
      (fun t ↦ δβCoeff A * (-dtpP cp (pbar t) (βt t) * deriv (N A) t + rβ t * N A t))
      volume 0 T := fun A ↦ by
    have hp : IntervalIntegrable
        (fun t ↦ -dtpP cp (pbar t) (βt t) * deriv (N A) t) volume 0 T := by
      have hf : (fun t ↦ -dtpP cp (pbar t) (βt t) * deriv (N A) t) =
          fun t ↦ -(dtpP cp (pbar t) (βt t) * deriv (N A) t) := by ext t; ring
      exact hf ▸ (hMp A).neg
    exact (hp.add ((hrβ_cont.mul (hN A)).intervalIntegrable_of_Icc hT)).const_mul (δβCoeff A)
  have hexp : (fun t ↦ rα t * δα t - dtpP cp (pbar t) (βt t) * δβt t -
      fc t * δβ t - dtpA ca (l t) (abar t) (α t) (β t) * δβ t) =
      fun t ↦ (∑ A : ι, δαCoeff A * (rα t * N A t)) +
        (∑ A : ι, δβCoeff A * (-dtpP cp (pbar t) (βt t) * deriv (N A) t + rβ t * N A t)) := by
    ext t; simp only [δα, δβ, δβt, rβ]
    have ha : rα t * (∑ A : ι, δαCoeff A * N A t) = ∑ A : ι, δαCoeff A * (rα t * N A t) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A _ ↦ by ring
    have hb : -dtpP cp (pbar t) (βt t) * (∑ A : ι, δβCoeff A * deriv (N A) t) -
        fc t * (∑ A : ι, δβCoeff A * N A t) -
        dtpA ca (l t) (abar t) (α t) (β t) * (∑ A : ι, δβCoeff A * N A t) =
        ∑ A : ι, δβCoeff A * (-dtpP cp (pbar t) (βt t) * deriv (N A) t +
          (-fc t - dtpA ca (l t) (abar t) (α t) (β t)) * N A t) := by
      have hrew : -dtpP cp (pbar t) (βt t) * (∑ A : ι, δβCoeff A * deriv (N A) t) -
          fc t * (∑ A : ι, δβCoeff A * N A t) -
          dtpA ca (l t) (abar t) (α t) (β t) * (∑ A : ι, δβCoeff A * N A t) =
          (-dtpP cp (pbar t) (βt t) * (∑ A : ι, δβCoeff A * deriv (N A) t)) +
            ((-fc t - dtpA ca (l t) (abar t) (α t) (β t)) * (∑ A : ι, δβCoeff A * N A t)) := by
        ring
      rw [hrew, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun A _ ↦ by ring
    linarith
  simp only [dualFirstVariation_apply, residualAlpha_apply, residualBeta_apply]
  change (∫ t in (0 : ℝ)..T, (rα t * δα t - dtpP cp (pbar t) (βt t) * δβt t -
      fc t * δβ t - dtpA ca (l t) (abar t) (α t) (β t) * δβ t)) - p₀ * δβ 0 = _
  rw [hexp, intervalIntegral.integral_add
    (intervalIntegrable_finset_sum fun A _ ↦ h1 A)
    (intervalIntegrable_finset_sum fun A _ ↦ h2 A),
    intervalIntegral_finset_sum fun A _ ↦ h1 A,
    intervalIntegral_finset_sum fun A _ ↦ h2 A]
  have hα_sum : (∑ A : ι, ∫ t in (0 : ℝ)..T, δαCoeff A * (rα t * N A t)) =
      ∑ A : ι, δαCoeff A * ∫ t in (0 : ℝ)..T, rα t * N A t :=
    Finset.sum_congr rfl fun A _ ↦ intervalIntegral.integral_const_mul _ _
  have hβ_sum : (∑ A : ι, ∫ t in (0 : ℝ)..T,
        δβCoeff A * (-dtpP cp (pbar t) (βt t) * deriv (N A) t + rβ t * N A t)) - p₀ * δβ 0 =
      ∑ A : ι, δβCoeff A * ((∫ t in (0 : ℝ)..T,
        (-dtpP cp (pbar t) (βt t) * deriv (N A) t - fc t * N A t -
          dtpA ca (l t) (abar t) (α t) (β t) * N A t)) - p₀ * N A 0) := by
    have hbc : p₀ * δβ 0 = ∑ A : ι, δβCoeff A * (p₀ * N A 0) := by
      simp only [δβ, Finset.mul_sum]; exact Finset.sum_congr rfl fun A _ ↦ by ring
    rw [hbc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    have hcongr : (∫ t in (0 : ℝ)..T,
        (-dtpP cp (pbar t) (βt t) * deriv (N A) t + rβ t * N A t)) =
        ∫ t in (0 : ℝ)..T,
          (-dtpP cp (pbar t) (βt t) * deriv (N A) t - fc t * N A t -
            dtpA ca (l t) (abar t) (α t) (β t) * N A t) :=
      intervalIntegral.integral_congr fun t _ ↦ by simp only [rβ]; ring
    rw [hcongr]
    ring
  change (∑ A : ι, ∫ t in (0 : ℝ)..T, δαCoeff A * (rα t * N A t)) +
    (∑ A : ι, ∫ t in (0 : ℝ)..T,
      δβCoeff A * (-dtpP cp (pbar t) (βt t) * deriv (N A) t + rβ t * N A t)) - p₀ * δβ 0 =
    (∑ A : ι, δαCoeff A * ∫ t in (0 : ℝ)..T, rα t * N A t) + _
  linarith [hα_sum, hβ_sum]

/-- Equivalence between the variational Galerkin gradient-flow identity holding for all nodal
variations `(δα^A, δβ^A)` and the decoupled nodal linear ODE system `M dα/ds = -R_{(α)}`,
`M dβ/ds = -R_{(β)}`. -/
theorem galerkin_gradient_flow_iff [Fintype ι]
    (M : Matrix ι ι ℝ) (dαds dβds Rα Rβ : ι → ℝ) :
    (∀ δα δβ : ι → ℝ,
      (∑ A : ι, δα A * ((∑ B : ι, M A B * dαds B) + Rα A)) +
        (∑ A : ι, δβ A * ((∑ B : ι, M A B * dβds B) + Rβ A)) = 0) ↔
      (∀ A : ι, (∑ B : ι, M A B * dαds B) = -Rα A) ∧
        (∀ A : ι, (∑ B : ι, M A B * dβds B) = -Rβ A) := by
  classical
  constructor
  · intro h
    refine ⟨fun A ↦ ?_, fun A ↦ ?_⟩
    · have hA := h (Pi.single A 1) 0
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Pi.single_apply,
        ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hA
      linarith
    · have hA := h 0 (Pi.single A 1)
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Pi.single_apply,
        ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hA
      linarith
  · rintro ⟨hα, hβ⟩ δα δβ
    have h1 : ∀ A, (∑ B : ι, M A B * dαds B) + Rα A = 0 := fun A ↦ by linarith [hα A]
    have h2 : ∀ A, (∑ B : ι, M A B * dβds B) + Rβ A = 0 := fun A ↦ by linarith [hβ A]
    simp [h1, h2]

/-- Forward-Euler fictitious-time discretization of the Galerkin gradient-flow system
(`\eqref{eq:G_F_discr_eqn}`): weak variational form holds for all nodal variations if and only if
`M ((α_{n+1} - α_n) / Δs) = -R_{(α)}` and `M ((β_{n+1} - β_n) / Δs) = -R_{(β)}`. -/
theorem galerkin_forward_euler_iff [Fintype ι]
    (M : Matrix ι ι ℝ) (αCurr αNext βCurr βNext Rα Rβ : ι → ℝ) (Δs : ℝ) :
    (∀ δα δβ : ι → ℝ,
      (∑ A : ι, δα A * ((∑ B : ι, M A B * ((αNext B - αCurr B) / Δs)) + Rα A)) +
        (∑ A : ι, δβ A * ((∑ B : ι, M A B * ((βNext B - βCurr B) / Δs)) + Rβ A)) = 0) ↔
      (∀ A : ι, (∑ B : ι, M A B * ((αNext B - αCurr B) / Δs)) = -Rα A) ∧
        (∀ A : ι, (∑ B : ι, M A B * ((βNext B - βCurr B) / Δs)) = -Rβ A) :=
  galerkin_gradient_flow_iff M
    (fun B ↦ (αNext B - αCurr B) / Δs) (fun B ↦ (βNext B - βCurr B) / Δs) Rα Rβ

/-- Partial derivative of `dtpP` with respect to `βt`. -/
theorem deriv_dtpP_eq (cp pbar βt : ℝ) : deriv (dtpP cp pbar) βt = -1 / cp := by
  have hfun : dtpP cp pbar = fun b ↦ 0 * b ^ 2 + (-1 / cp) * b + pbar := by
    ext b; simp only [dtpP_apply]; ring
  rw [hfun, (hasDerivAt_quad 0 (-1 / cp) pbar βt).deriv]
  ring

/-- Partial derivative of `dtpS` with respect to `α` away from `-cs`. -/
theorem deriv_dtpS_eq (cs sbar α : ℝ) (hαcs : α + cs ≠ 0) :
    deriv (dtpS cs sbar) α = -(cs * sbar) / (α + cs) ^ 2 := by
  have hd := ((hasDerivAt_const α (cs * sbar)).div ((hasDerivAt_id α).add_const cs) hαcs).deriv
  have hfun : ((fun _ : ℝ ↦ cs * sbar) / fun x : ℝ ↦ id x + cs) = dtpS cs sbar := rfl
  rw [← hfun, hd]
  simp only [id_eq]
  ring

/-- Partial derivative of `dtpA` with respect to `α`. -/
theorem deriv_dtpA_alpha_eq (ca l abar α β : ℝ) :
    deriv (fun a ↦ dtpA ca l abar a β) α = l / ca := by
  have hfun : (fun a ↦ dtpA ca l abar a β) =
      fun a ↦ 0 * a ^ 2 + (l / ca) * a + (abar - β / ca) := by
    ext a; simp only [dtpA_apply]; ring
  rw [hfun, (hasDerivAt_quad 0 (l / ca) (abar - β / ca) α).deriv]
  ring

/-- Partial derivative of `dtpA` with respect to `β`. -/
theorem deriv_dtpA_beta_eq (ca l abar α β : ℝ) :
    deriv (dtpA ca l abar α) β = -1 / ca := by
  have hfun : dtpA ca l abar α =
      fun b ↦ 0 * b ^ 2 + (-1 / ca) * b + (abar + l * α / ca) := by
    ext b; simp only [dtpA_apply]; ring
  rw [hfun, (hasDerivAt_quad 0 (-1 / ca) (abar + l * α / ca) β).deriv]
  ring

/-- Partial derivatives of the DtP map components `(dtpP, dtpS, dtpA)` with respect to the dual
variables `(βt, α, β)`. -/
theorem deriv_dtp_components (cp cs ca l pbar sbar abar α β βt : ℝ) (hαcs : α + cs ≠ 0) :
    deriv (dtpP cp pbar) βt = -1 / cp ∧
      deriv (dtpS cs sbar) α = -(cs * sbar) / (α + cs) ^ 2 ∧
      deriv (fun a ↦ dtpA ca l abar a β) α = l / ca ∧
      deriv (dtpA ca l abar α) β = -1 / ca :=
  ⟨deriv_dtpP_eq cp pbar βt, deriv_dtpS_eq cs sbar α hαcs,
    deriv_dtpA_alpha_eq ca l abar α β, deriv_dtpA_beta_eq ca l abar α β⟩

/-- Second-variation Newton–Raphson Jacobian bilinear form `J|_{δD, dD}[D]`. -/
@[expose] def jacobianBilinear (T cp cs ca : ℝ)
    (l pbar sbar abar α β βt δα δβ δβt dα dβ dβt : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T,
    ((l t * deriv (fun a ↦ dtpA ca (l t) (abar t) a (β t)) (α t) -
        dtpS cs (sbar t) (α t) * deriv (dtpS cs (sbar t)) (α t)) * dα t +
      l t * deriv (dtpA ca (l t) (abar t) (α t)) (β t) * dβ t) * δα t) +
  (∫ t in (0 : ℝ)..T,
    (-deriv (fun a ↦ dtpA ca (l t) (abar t) a (β t)) (α t) * dα t * δβ t -
      deriv (dtpP cp (pbar t)) (βt t) * dβt t * δβt t -
      deriv (dtpA ca (l t) (abar t) (α t)) (β t) * dβ t * δβ t))

@[simp]
theorem jacobianBilinear_apply (T cp cs ca : ℝ)
    (l pbar sbar abar α β βt δα δβ δβt dα dβ dβt : ℝ → ℝ) :
    jacobianBilinear T cp cs ca l pbar sbar abar α β βt δα δβ δβt dα dβ dβt =
      (∫ t in (0 : ℝ)..T,
        ((l t * deriv (fun a ↦ dtpA ca (l t) (abar t) a (β t)) (α t) -
            dtpS cs (sbar t) (α t) * deriv (dtpS cs (sbar t)) (α t)) * dα t +
          l t * deriv (dtpA ca (l t) (abar t) (α t)) (β t) * dβ t) * δα t) +
      (∫ t in (0 : ℝ)..T,
        (-deriv (fun a ↦ dtpA ca (l t) (abar t) a (β t)) (α t) * dα t * δβ t -
          deriv (dtpP cp (pbar t)) (βt t) * dβt t * δβt t -
          deriv (dtpA ca (l t) (abar t) (α t)) (β t) * dβ t * δβ t)) :=
  rfl

/-- Upper-left `(α, α)` block of the Galerkin Jacobian matrix. -/
@[expose] def jacobianAlphaAlpha (T cs ca : ℝ)
    (l sbar abar α β : ℝ → ℝ) (N : ι → ℝ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun A C ↦
    ∫ t in (0 : ℝ)..T,
      (l t * deriv (fun a ↦ dtpA ca (l t) (abar t) a (β t)) (α t) -
        dtpS cs (sbar t) (α t) * deriv (dtpS cs (sbar t)) (α t)) * N A t * N C t

@[simp]
theorem jacobianAlphaAlpha_apply (T cs ca : ℝ)
    (l sbar abar α β : ℝ → ℝ) (N : ι → ℝ → ℝ) (A C : ι) :
    jacobianAlphaAlpha T cs ca l sbar abar α β N A C =
      ∫ t in (0 : ℝ)..T,
        (l t * deriv (fun a ↦ dtpA ca (l t) (abar t) a (β t)) (α t) -
          dtpS cs (sbar t) (α t) * deriv (dtpS cs (sbar t)) (α t)) * N A t * N C t :=
  rfl

/-- Upper-right `(α, β)` block of the Galerkin Jacobian matrix. -/
@[expose] def jacobianAlphaBeta (T ca : ℝ)
    (l abar α β : ℝ → ℝ) (N : ι → ℝ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun A D ↦
    ∫ t in (0 : ℝ)..T,
      l t * deriv (dtpA ca (l t) (abar t) (α t)) (β t) * N A t * N D t

@[simp]
theorem jacobianAlphaBeta_apply (T ca : ℝ)
    (l abar α β : ℝ → ℝ) (N : ι → ℝ → ℝ) (A D : ι) :
    jacobianAlphaBeta T ca l abar α β N A D =
      ∫ t in (0 : ℝ)..T,
        l t * deriv (dtpA ca (l t) (abar t) (α t)) (β t) * N A t * N D t :=
  rfl

/-- Lower-left `(β, α)` block of the Galerkin Jacobian matrix. -/
@[expose] def jacobianBetaAlpha (T ca : ℝ)
    (l abar α β : ℝ → ℝ) (N : ι → ℝ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun A C ↦
    ∫ t in (0 : ℝ)..T,
      -deriv (fun a ↦ dtpA ca (l t) (abar t) a (β t)) (α t) * N A t * N C t

@[simp]
theorem jacobianBetaAlpha_apply (T ca : ℝ)
    (l abar α β : ℝ → ℝ) (N : ι → ℝ → ℝ) (A C : ι) :
    jacobianBetaAlpha T ca l abar α β N A C =
      ∫ t in (0 : ℝ)..T,
        -deriv (fun a ↦ dtpA ca (l t) (abar t) a (β t)) (α t) * N A t * N C t :=
  rfl

/-- Lower-right `(β, β)` block of the Galerkin Jacobian matrix consistent with `jacobianBilinear`
(carrying the `- ∂a_H / ∂β` sign). -/
@[expose] def jacobianBetaBeta (T cp ca : ℝ)
    (l pbar abar α β βt : ℝ → ℝ) (N : ι → ℝ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun A D ↦
    ∫ t in (0 : ℝ)..T,
      (-deriv (dtpP cp (pbar t)) (βt t) * deriv (N A) t * deriv (N D) t -
        deriv (dtpA ca (l t) (abar t) (α t)) (β t) * N A t * N D t)

@[simp]
theorem jacobianBetaBeta_apply (T cp ca : ℝ)
    (l pbar abar α β βt : ℝ → ℝ) (N : ι → ℝ → ℝ) (A D : ι) :
    jacobianBetaBeta T cp ca l pbar abar α β βt N A D =
      ∫ t in (0 : ℝ)..T,
        (-deriv (dtpP cp (pbar t)) (βt t) * deriv (N A) t * deriv (N D) t -
          deriv (dtpA ca (l t) (abar t) (α t)) (β t) * N A t * N D t) :=
  rfl

/-- Decomposition of the continuous Jacobian bilinear form `jacobianBilinear` into the four
Galerkin finite element matrix blocks under nodal trial and test expansions. -/
theorem jacobianBilinear_eq_galerkin [Fintype ι] {T cp cs ca : ℝ} (hT : 0 ≤ T)
    {l pbar sbar abar α β βt : ℝ → ℝ} {N : ι → ℝ → ℝ}
    (hl : ContinuousOn l (Icc 0 T)) (hsbar : ContinuousOn sbar (Icc 0 T))
    (hα : ContinuousOn α (Icc 0 T))
    (hzone : ∀ t ∈ Icc 0 T, InDtPZone cs (α t))
    (hN : ∀ A, ContinuousOn (N A) (Icc 0 T))
    (hNt : ∀ A D, IntervalIntegrable (fun t ↦ deriv (N A) t * deriv (N D) t) volume 0 T)
    (δαCoeff δβCoeff dαCoeff dβCoeff : ι → ℝ) :
    let δα : ℝ → ℝ := fun t ↦ ∑ A : ι, δαCoeff A * N A t
    let δβ : ℝ → ℝ := fun t ↦ ∑ A : ι, δβCoeff A * N A t
    let δβt : ℝ → ℝ := fun t ↦ ∑ A : ι, δβCoeff A * deriv (N A) t
    let dα : ℝ → ℝ := fun t ↦ ∑ C : ι, dαCoeff C * N C t
    let dβ : ℝ → ℝ := fun t ↦ ∑ D : ι, dβCoeff D * N D t
    let dβt : ℝ → ℝ := fun t ↦ ∑ D : ι, dβCoeff D * deriv (N D) t
    jacobianBilinear T cp cs ca l pbar sbar abar α β βt δα δβ δβt dα dβ dβt =
      (∑ A : ι, ∑ C : ι,
        δαCoeff A * jacobianAlphaAlpha T cs ca l sbar abar α β N A C * dαCoeff C) +
      (∑ A : ι, ∑ D : ι,
        δαCoeff A * jacobianAlphaBeta T ca l abar α β N A D * dβCoeff D) +
      (∑ A : ι, ∑ C : ι,
        δβCoeff A * jacobianBetaAlpha T ca l abar α β N A C * dαCoeff C) +
      (∑ A : ι, ∑ D : ι,
        δβCoeff A * jacobianBetaBeta T cp ca l pbar abar α β βt N A D * dβCoeff D) := by
  intro δα δβ δβt dα dβ dβt
  let kαα : ℝ → ℝ := fun t ↦
    l t * deriv (fun a ↦ dtpA ca (l t) (abar t) a (β t)) (α t) -
      dtpS cs (sbar t) (α t) * deriv (dtpS cs (sbar t)) (α t)
  let kαβ : ℝ → ℝ := fun t ↦ l t * deriv (dtpA ca (l t) (abar t) (α t)) (β t)
  let kβα : ℝ → ℝ := fun t ↦ -deriv (fun a ↦ dtpA ca (l t) (abar t) a (β t)) (α t)
  let kββ : ℝ → ℝ := fun t ↦ -deriv (dtpA ca (l t) (abar t) (α t)) (β t)
  have hkαα_cont : ContinuousOn kαα (Icc 0 T) := by
    have hg : ContinuousOn
        (fun t ↦ l t * (l t / ca) + cs ^ 2 * sbar t ^ 2 / (α t + cs) ^ 3) (Icc 0 T) :=
      (hl.mul (hl.div_const ca)).add
        ((continuousOn_const.mul (hsbar.pow 2)).div ((hα.add continuousOn_const).pow 3)
          fun t ht ↦ pow_ne_zero 3 (add_pos_of_inDtPZone (hzone t ht)).ne')
    refine hg.congr fun t ht ↦ ?_
    have hαcs : α t + cs ≠ 0 := (add_pos_of_inDtPZone (hzone t ht)).ne'
    simp only [kαα, dtpS_apply, deriv_dtpA_alpha_eq, deriv_dtpS_eq cs (sbar t) (α t) hαcs]
    field_simp [hαcs]; ring
  have hkαβ_cont : ContinuousOn kαβ (Icc 0 T) := by
    have hfun : kαβ = fun t ↦ l t * (-1 / ca) := by ext t; simp [kαβ, deriv_dtpA_beta_eq]
    exact hfun ▸ hl.mul continuousOn_const
  have hkβα_cont : ContinuousOn kβα (Icc 0 T) := by
    have hfun : kβα = fun t ↦ -(l t / ca) := by
      ext t; simp only [kβα, deriv_dtpA_alpha_eq]
    exact hfun ▸ (hl.div_const ca).neg
  have hkββ_cont : ContinuousOn kββ (Icc 0 T) := by
    have hfun : kββ = fun _ ↦ -(-1 / ca) := by ext t; simp [kββ, deriv_dtpA_beta_eq]
    exact hfun ▸ continuousOn_const
  have h11 : ∀ A C, IntervalIntegrable (fun t ↦ kαα t * N A t * N C t) volume 0 T :=
    fun A C ↦ (((hkαα_cont.mul (hN A)).mul (hN C))).intervalIntegrable_of_Icc hT
  have h12 : ∀ A D, IntervalIntegrable (fun t ↦ kαβ t * N A t * N D t) volume 0 T :=
    fun A D ↦ (((hkαβ_cont.mul (hN A)).mul (hN D))).intervalIntegrable_of_Icc hT
  have h21 : ∀ A C, IntervalIntegrable (fun t ↦ kβα t * N A t * N C t) volume 0 T :=
    fun A C ↦ (((hkβα_cont.mul (hN A)).mul (hN C))).intervalIntegrable_of_Icc hT
  have h22p : ∀ A D, IntervalIntegrable
      (fun t ↦ -deriv (dtpP cp (pbar t)) (βt t) * deriv (N A) t * deriv (N D) t) volume 0 T :=
    fun A D ↦ by
      have hfun : (fun t ↦ -deriv (dtpP cp (pbar t)) (βt t) * deriv (N A) t * deriv (N D) t) =
          fun t ↦ -(-1 / cp) * (deriv (N A) t * deriv (N D) t) := by
        ext t; rw [deriv_dtpP_eq]; ring
      exact hfun ▸ (hNt A D).const_mul _
  have h22a : ∀ A D, IntervalIntegrable (fun t ↦ kββ t * N A t * N D t) volume 0 T :=
    fun A D ↦ (((hkββ_cont.mul (hN A)).mul (hN D))).intervalIntegrable_of_Icc hT
  have hI1 : (∫ t in (0 : ℝ)..T, (kαα t * dα t + kαβ t * dβ t) * δα t) =
      (∑ A : ι, ∑ C : ι,
        δαCoeff A * jacobianAlphaAlpha T cs ca l sbar abar α β N A C * dαCoeff C) +
      (∑ A : ι, ∑ D : ι,
        δαCoeff A * jacobianAlphaBeta T ca l abar α β N A D * dβCoeff D) := by
    have hsplit : (∫ t in (0 : ℝ)..T, (kαα t * dα t + kαβ t * dβ t) * δα t) =
        (∫ t in (0 : ℝ)..T, kαα t * dα t * δα t) +
        (∫ t in (0 : ℝ)..T, kαβ t * dβ t * δα t) := by
      rw [← intervalIntegral.integral_add
        (integrable_bilinear_sum h11 δαCoeff dαCoeff)
        (integrable_bilinear_sum h12 δαCoeff dβCoeff)]
      exact intervalIntegral.integral_congr fun t _ ↦ add_mul _ _ _
    rw [hsplit, integral_bilinear_sum h11 δαCoeff dαCoeff,
      integral_bilinear_sum h12 δαCoeff dβCoeff]
    rfl
  have hI2 : (∫ t in (0 : ℝ)..T,
      (kβα t * dα t * δβ t - deriv (dtpP cp (pbar t)) (βt t) * dβt t * δβt t -
        deriv (dtpA ca (l t) (abar t) (α t)) (β t) * dβ t * δβ t)) =
      (∑ A : ι, ∑ C : ι,
        δβCoeff A * jacobianBetaAlpha T ca l abar α β N A C * dαCoeff C) +
      (∑ A : ι, ∑ D : ι,
        δβCoeff A * jacobianBetaBeta T cp ca l pbar abar α β βt N A D * dβCoeff D) := by
    have hsplit : (∫ t in (0 : ℝ)..T,
        (kβα t * dα t * δβ t - deriv (dtpP cp (pbar t)) (βt t) * dβt t * δβt t -
          deriv (dtpA ca (l t) (abar t) (α t)) (β t) * dβ t * δβ t)) =
        (∫ t in (0 : ℝ)..T, kβα t * dα t * δβ t) +
        ((∫ t in (0 : ℝ)..T, -deriv (dtpP cp (pbar t)) (βt t) * dβt t * δβt t) +
          (∫ t in (0 : ℝ)..T, kββ t * dβ t * δβ t)) := by
      have ha1 := integrable_bilinear_sum h21 δβCoeff dαCoeff
      have ha2 := integrable_bilinear_sum h22p δβCoeff dβCoeff
      have ha3 := integrable_bilinear_sum h22a δβCoeff dβCoeff
      rw [← intervalIntegral.integral_add ha2 ha3,
        ← intervalIntegral.integral_add ha1 (ha2.add ha3)]
      exact intervalIntegral.integral_congr fun t _ ↦ by simp only [kββ]; ring
    rw [hsplit, integral_bilinear_sum h21 δβCoeff dαCoeff,
      integral_bilinear_sum h22p δβCoeff dβCoeff,
      integral_bilinear_sum h22a δβCoeff dβCoeff]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    simp only [jacobianBetaBeta_apply, kββ]
    have hsum_int :
        (∫ t in (0 : ℝ)..T,
          (-deriv (dtpP cp (pbar t)) (βt t) * deriv (N A) t * deriv (N D) t -
            deriv (dtpA ca (l t) (abar t) (α t)) (β t) * N A t * N D t)) =
        (∫ t in (0 : ℝ)..T, -deriv (dtpP cp (pbar t)) (βt t) * deriv (N A) t * deriv (N D) t) +
        (∫ t in (0 : ℝ)..T, -deriv (dtpA ca (l t) (abar t) (α t)) (β t) * N A t * N D t) := by
      rw [← intervalIntegral.integral_add (h22p A D) (h22a A D)]
      exact intervalIntegral.integral_congr fun t _ ↦ by simp only [kββ]; ring
    rw [hsum_int]
    ring
  simp only [jacobianBilinear_apply]
  change (∫ t in (0 : ℝ)..T, (kαα t * dα t + kαβ t * dβ t) * δα t) +
    (∫ t in (0 : ℝ)..T,
      (kβα t * dα t * δβ t - deriv (dtpP cp (pbar t)) (βt t) * dβt t * δβt t -
        deriv (dtpA ca (l t) (abar t) (α t)) (β t) * dβ t * δβ t)) = _
  rw [hI1, hI2]
  ring

/-- Positive semi-definiteness and exact sum-of-squares representation of the diagonal second
variation `jacobianBilinear` on the DtP zone (`0 < cp`, `0 < ca`, and `InDtPZone cs (α t)`). -/
theorem jacobianBilinear_diag_nonneg {T cp cs ca : ℝ} (hT : 0 ≤ T)
    (hcp : 0 < cp) (hca : 0 < ca)
    {l pbar sbar abar α β βt dα dβ dβt : ℝ → ℝ}
    (hl : ContinuousOn l (Icc 0 T)) (hsbar : ContinuousOn sbar (Icc 0 T))
    (hα : ContinuousOn α (Icc 0 T))
    (hzone : ∀ t ∈ Icc 0 T, InDtPZone cs (α t))
    (hdα : ContinuousOn dα (Icc 0 T)) (hdβ : ContinuousOn dβ (Icc 0 T))
    (hdβt : IntervalIntegrable (fun t ↦ dβt t ^ 2) volume 0 T) :
    jacobianBilinear T cp cs ca l pbar sbar abar α β βt dα dβ dβt dα dβ dβt =
      (∫ t in (0 : ℝ)..T,
        ((l t * dα t - dβ t) ^ 2 / ca +
          dβt t ^ 2 / cp +
          cs ^ 2 * sbar t ^ 2 * dα t ^ 2 / (α t + cs) ^ 3)) ∧
      0 ≤ jacobianBilinear T cp cs ca l pbar sbar abar α β βt dα dβ dβt dα dβ dβt := by
  let f₁ : ℝ → ℝ := fun t ↦
    ((l t * deriv (fun a ↦ dtpA ca (l t) (abar t) a (β t)) (α t) -
        dtpS cs (sbar t) (α t) * deriv (dtpS cs (sbar t)) (α t)) * dα t +
      l t * deriv (dtpA ca (l t) (abar t) (α t)) (β t) * dβ t) * dα t
  let f₂ : ℝ → ℝ := fun t ↦
    -deriv (fun a ↦ dtpA ca (l t) (abar t) a (β t)) (α t) * dα t * dβ t -
      deriv (dtpP cp (pbar t)) (βt t) * dβt t * dβt t -
      deriv (dtpA ca (l t) (abar t) (α t)) (β t) * dβ t * dβ t
  have hf₁_int : IntervalIntegrable f₁ volume 0 T := by
    have hg : ContinuousOn
        (fun t ↦ ((l t * (l t / ca) + cs ^ 2 * sbar t ^ 2 / (α t + cs) ^ 3) * dα t +
          l t * (-1 / ca) * dβ t) * dα t) (Icc 0 T) :=
      (((((hl.mul (hl.div_const ca)).add
        ((continuousOn_const.mul (hsbar.pow 2)).div ((hα.add continuousOn_const).pow 3)
          fun t ht ↦ pow_ne_zero 3 (add_pos_of_inDtPZone (hzone t ht)).ne')).mul hdα).add
        ((hl.mul continuousOn_const).mul hdβ)).mul hdα)
    refine (hg.congr fun t ht ↦ ?_).intervalIntegrable_of_Icc hT
    have hαcs : α t + cs ≠ 0 := (add_pos_of_inDtPZone (hzone t ht)).ne'
    simp only [f₁, dtpS_apply, deriv_dtpA_alpha_eq, deriv_dtpA_beta_eq,
      deriv_dtpS_eq cs (sbar t) (α t) hαcs]
    field_simp [hαcs]; ring
  have hf₂_int : IntervalIntegrable f₂ volume 0 T := by
    have heq : f₂ = fun t ↦
        (-(l t / ca) * dα t * dβ t + (1 / ca) * dβ t * dβ t) + (1 / cp) * dβt t ^ 2 := by
      ext t; simp only [f₂, deriv_dtpA_alpha_eq, deriv_dtpP_eq, deriv_dtpA_beta_eq]; ring
    rw [heq]
    exact (((((hl.div_const ca).neg.mul hdα).mul hdβ).add
      ((continuousOn_const.mul hdβ).mul hdβ)).intervalIntegrable_of_Icc hT).add
      (hdβt.const_mul (1 / cp))
  have heq_sum : jacobianBilinear T cp cs ca l pbar sbar abar α β βt dα dβ dβt dα dβ dβt =
      ∫ t in (0 : ℝ)..T,
        ((l t * dα t - dβ t) ^ 2 / ca +
          dβt t ^ 2 / cp +
          cs ^ 2 * sbar t ^ 2 * dα t ^ 2 / (α t + cs) ^ 3) := by
    simp only [jacobianBilinear_apply]
    change (∫ t in (0 : ℝ)..T, f₁ t) + (∫ t in (0 : ℝ)..T, f₂ t) = _
    rw [← intervalIntegral.integral_add hf₁_int hf₂_int]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht
    have hαcs : α t + cs ≠ 0 := (add_pos_of_inDtPZone (hzone t ht)).ne'
    simp only [f₁, f₂, dtpS_apply, deriv_dtpP_eq, deriv_dtpA_alpha_eq, deriv_dtpA_beta_eq,
      deriv_dtpS_eq cs (sbar t) (α t) hαcs]
    field_simp [hcp.ne', hca.ne', hαcs]; ring
  refine ⟨heq_sum, heq_sum ▸ intervalIntegral.integral_nonneg hT fun t ht ↦ ?_⟩
  have hαcs : 0 < α t + cs := add_pos_of_inDtPZone (hzone t ht)
  positivity

/-- Printed `(β, β)` Jacobian block formula carrying `+ ∂a_H / ∂β` instead of `- ∂a_H / ∂β`. -/
@[expose] def jacobianBetaBetaPrinted (T cp ca : ℝ)
    (l pbar abar α β βt : ℝ → ℝ) (N : ι → ℝ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun A D ↦
    ∫ t in (0 : ℝ)..T,
      (-deriv (dtpP cp (pbar t)) (βt t) * deriv (N A) t * deriv (N D) t +
        deriv (dtpA ca (l t) (abar t) (α t)) (β t) * N A t * N D t)

@[simp]
theorem jacobianBetaBetaPrinted_apply (T cp ca : ℝ)
    (l pbar abar α β βt : ℝ → ℝ) (N : ι → ℝ → ℝ) (A D : ι) :
    jacobianBetaBetaPrinted T cp ca l pbar abar α β βt N A D =
      ∫ t in (0 : ℝ)..T,
        (-deriv (dtpP cp (pbar t)) (βt t) * deriv (N A) t * deriv (N D) t +
          deriv (dtpA ca (l t) (abar t) (α t)) (β t) * N A t * N D t) :=
  rfl

/-- Closed-form evaluation of `jacobianBetaBetaPrinted`, exhibiting the negative `- (1 / ca)` sign
on the `N^A * N^D` mass term. -/
theorem jacobianBetaBetaPrinted_apply_eq (T cp ca : ℝ)
    (l pbar abar α β βt : ℝ → ℝ) (N : ι → ℝ → ℝ) (A D : ι) :
    jacobianBetaBetaPrinted T cp ca l pbar abar α β βt N A D =
      ∫ t in (0 : ℝ)..T,
        ((1 / cp) * deriv (N A) t * deriv (N D) t - (1 / ca) * N A t * N D t) := by
  simp only [jacobianBetaBetaPrinted_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [deriv_dtpP_eq, deriv_dtpA_beta_eq]
  ring

end Galerkin

/-- Counterexample to positive semi-definiteness of the printed `J_{(ββ)}` block: for any
`0 < ca` and the constant unit shape function `N^0(t) = 1` on `[0, 1]`,
`jacobianBetaBetaPrinted` evaluates to `-1 / ca < 0`, whereas the consistent block
`jacobianBetaBeta` evaluates to `+1 / ca > 0`. -/
theorem jacobianBetaBetaPrinted_not_nonneg {cp ca : ℝ} (hca : 0 < ca)
    (l pbar abar α β βt : ℝ → ℝ) :
    let N : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
    jacobianBetaBetaPrinted 1 cp ca l pbar abar α β βt N 0 0 = -1 / ca ∧
      jacobianBetaBetaPrinted 1 cp ca l pbar abar α β βt N 0 0 < 0 ∧
      jacobianBetaBeta 1 cp ca l pbar abar α β βt N 0 0 = 1 / ca := by
  intro N
  have hderiv0 : ∀ t : ℝ, deriv (N 0) t = 0 := fun t ↦ deriv_const t (1 : ℝ)
  have hprinted : jacobianBetaBetaPrinted 1 cp ca l pbar abar α β βt N 0 0 = -1 / ca := by
    rw [jacobianBetaBetaPrinted_apply_eq]
    simp only [hderiv0, N, mul_zero, zero_sub, mul_one, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  have hconsist : jacobianBetaBeta 1 cp ca l pbar abar α β βt N 0 0 = 1 / ca := by
    simp only [jacobianBetaBeta_apply, deriv_dtpP_eq, deriv_dtpA_beta_eq, hderiv0, N,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  exact ⟨hprinted, hprinted ▸ div_neg_of_neg_of_pos (by norm_num) hca, hconsist⟩

/-- Counterexample showing that the inequality `a_H > -ca + tolDtP` does not imply membership in
the DtP zone `InDtPZone cs α` (`-cs < α`): on the positive benchmark parameters `cs = 10^3`,
`ca = 10^15`, `l = 1`, `abar = 0`, `β = 0`, `tolDtP = 1`, and `α = -10^3`, one has
`dtpA ca l abar α β = -10⁻¹² > -ca + tolDtP` while `α + cs = 0` violates `InDtPZone cs α`. -/
theorem algorithm_dtp_check_insufficient :
    let cs : ℝ := 10 ^ 3
    let ca : ℝ := 10 ^ 15
    let l : ℝ := 1
    let abar : ℝ := 0
    let β : ℝ := 0
    let tolDtP : ℝ := 1
    let α : ℝ := -(10 ^ 3)
    0 < cs ∧ 0 < ca ∧ 0 < l ∧ 0 < tolDtP ∧
      dtpA ca l abar α β = -(1 / 10 ^ 12) ∧
      -ca + tolDtP < dtpA ca l abar α β ∧
      ¬ InDtPZone cs α := by
  simp only [dtpA_apply, inDtPZone_iff]
  norm_num

end

end Papers.arxiv_2608_02215
