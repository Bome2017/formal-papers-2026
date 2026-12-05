module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Chertkov, "Mean-Field Path-Integral
   Diffusion: From Samples to Interacting Agents", arXiv:2605.00007 (v1),
   https://arxiv.org/abs/2605.00007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00007.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Moments.Covariance
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Matrix.Basis
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# LQG Mean-Field Path-Integral Diffusion: Closed-Form Reduction and Decoupling

Formalizes the Linear-Quadratic-Gaussian (LQG) effective potential, quadratic cost-to-go HJB
reduction, Gaussian KFP reduction, and structural decoupling between the variance block
$(S_t, \Sigma_t)$ and the mean block $(m_t, s_t)$.

## Main declarations

* `Papers.«arxiv-2605.00007».effectivePotential_quadMatrixPotential` and
  `Papers.«arxiv-2605.00007».effectivePotential_quadMatrixPotential_multivariateGaussian`:
  exact quadratic-matrix effective potential formula `SI:eq:Veff-lqg`.
* `Papers.«arxiv-2605.00007».lqgCostToGo`, `Papers.«arxiv-2605.00007».lqg_mfhjb_iff`, and
  `Papers.«arxiv-2605.00007».gaussian_isKFPSolutionAt_iff`: bidirectional equivalence between
  the LQG MF-HJB / Gaussian KFP PDEs and the coupled Riccati, costate, mean, and Lyapunov ODEs
  (`prop:lqg`, `SI:eq:riccati-S` through `SI:eq:cov-ode`).
* `Papers.«arxiv-2605.00007».lqg_variance_block_independent` and
  `Papers.«arxiv-2605.00007».lqg_mean_block_linear`: sequential variance/mean block decoupling.

## Source correspondence

* `mf_arXiv02_23_26.tex`, lines 541-578 and 1071-1162 (`\label{prop:lqg}`,
  `\label{SI:lqg}`, `\label{SI:eq:Veff-lqg}`, `\label{SI:eq:u-star-lqg}`,
  `\label{SI:eq:riccati-S}`--`\label{SI:eq:cov-ode}`) in `arXiv:2605.00007` (v1).

## Formalization notes

None for the multi-dimensional LQG reduction; see `Papers.«arxiv-2605.00007».ScalarTCL` and
`Papers/arxiv-2605.00007/README.md` (`## Formalization Notes`) for the scalar TCL notes.
-/

public section

namespace Papers.arxiv_2605_00007

open MeasureTheory InnerProductSpace TauCeti.PDE
open scoped RealInnerProductSpace Laplacian Matrix Gradient

section EffectivePotentialLQG

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **LQG effective potential** (`SI:eq:Veff-lqg`): for symmetric $Q$ and any square-integrable
probability measure $p$, $\int \frac{1}{2}\langle x - y, Q(x - y)\rangle\,\mathrm{d}p(y) =
\frac{1}{2}\langle x - m, Q(x - m)\rangle + \frac{1}{2}\mathrm{Tr}(Q\,\mathrm{Cov}(p))$. -/
theorem effectivePotential_quadMatrixPotential {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (p : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure p] (hp : MemLp id 2 p)
    (x : EuclideanSpace ℝ ι) :
    effectivePotential (quadMatrixPotential Q) p x =
      (1 / 2 : ℝ) * ⟪x - ∫ y, y ∂p, Q.toEuclideanLin (x - ∫ y, y ∂p)⟫ +
        (1 / 2 : ℝ) * (Q * TauCeti.covMatrix p).trace := by
  set m := ∫ y, y ∂p
  have hp_int : Integrable (fun y ↦ y) p := hp.integrable one_le_two
  have hsub_mem : MemLp (fun y ↦ y - m) 2 p := hp.sub (memLp_const m)
  have hsub_int : Integrable (fun y ↦ y - m) p := hsub_mem.integrable one_le_two
  have h1 : Integrable (fun _ : EuclideanSpace ℝ ι ↦ ⟪x - m, Q.toEuclideanLin (x - m)⟫) p :=
    integrable_const _
  have h2 : Integrable (fun y ↦ (-2 : ℝ) * ⟪Q.toEuclideanLin (x - m), y - m⟫) p :=
    (hsub_int.const_inner (Q.toEuclideanLin (x - m))).const_mul (-2)
  have h3 : Integrable (fun y ↦ ⟪Q.toEuclideanLin (y - m), y - m⟫) p :=
    hsub_mem.integrable_inner_toEuclideanLin Q
  have hs : ∀ y, ⟪x - m, Q.toEuclideanLin (y - m)⟫ = ⟪Q.toEuclideanLin (x - m), y - m⟫ :=
    fun y ↦ inner_toEuclideanLin_symm hQ (x - m) (y - m)
  have hpt : ∀ y, quadMatrixPotential Q (x - y) = (1 / 2 : ℝ) *
      (⟪x - m, Q.toEuclideanLin (x - m)⟫ + (-2 : ℝ) * ⟪Q.toEuclideanLin (x - m), y - m⟫ +
        ⟪Q.toEuclideanLin (y - m), y - m⟫) := fun y ↦ by
    rw [quadMatrixPotential_apply, show x - y = (x - m) - (y - m) by abel, map_sub,
      inner_sub_left, inner_sub_right, inner_sub_right, hs y,
      real_inner_comm (y - m) (Q.toEuclideanLin (x - m)),
      real_inner_comm (y - m) (Q.toEuclideanLin (y - m))]
    ring
  have hm0 : ∫ y, (y - m) ∂p = 0 := by
    rw [integral_sub hp_int (integrable_const m), integral_const, probReal_univ, one_smul,
      sub_self]
  rw [effectivePotential_def]
  simp_rw [hpt]
  rw [integral_const_mul, integral_add (h1.fun_add h2) h3, integral_add h1 h2, integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_inner hsub_int, hm0, inner_zero_right,
    mul_zero, add_zero,
    TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix p hp Q]
  ring

/-- Gaussian effective potential for $\mathcal{N}(m, \Sigma)$ (`SI:eq:Veff-lqg`). -/
theorem effectivePotential_quadMatrixPotential_multivariateGaussian {Q : Matrix ι ι ℝ}
    (hQ : Q.IsSymm) (m : EuclideanSpace ℝ ι) {Sig : Matrix ι ι ℝ} (hSig : Sig.PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    effectivePotential (quadMatrixPotential Q) (ProbabilityTheory.multivariateGaussian m Sig) x =
      (1 / 2 : ℝ) * ⟪x - m, Q.toEuclideanLin (x - m)⟫ + (1 / 2 : ℝ) * (Q * Sig).trace := by
  rw [effectivePotential_quadMatrixPotential hQ _ ProbabilityTheory.IsGaussian.memLp_two_id x,
    ProbabilityTheory.integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian m hSig]

end EffectivePotentialLQG

section MatrixCurveHelpers

private theorem matrix_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    M = ∑ i, ∑ j, M i j • Matrix.single i j (1 : ℝ) := by
  ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

end MatrixCurveHelpers

section PropositionLQG

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quadratic LQG cost-to-go $J(x) = \frac{1}{2}\langle x, S x\rangle + \langle s, x\rangle + r$. -/
noncomputable def lqgCostToGo (S : Matrix ι ι ℝ) (s : EuclideanSpace ℝ ι) (r : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, S.toEuclideanLin x⟫ + ⟪s, x⟫ + r

theorem lqgCostToGo_def (S : Matrix ι ι ℝ) (s : EuclideanSpace ℝ ι) (r : ℝ) :
    lqgCostToGo S s r = fun x ↦ (1 / 2 : ℝ) * ⟪x, S.toEuclideanLin x⟫ + ⟪s, x⟫ + r := by rfl

@[simp]
theorem lqgCostToGo_apply (S : Matrix ι ι ℝ) (s : EuclideanSpace ℝ ι) (r : ℝ)
    (x : EuclideanSpace ℝ ι) :
    lqgCostToGo S s r x = (1 / 2 : ℝ) * ⟪x, S.toEuclideanLin x⟫ + ⟪s, x⟫ + r := by rfl

/-- Gradient of `lqgCostToGo S s r` for symmetric `S` equals `S x + s`. -/
theorem hasGradientAt_lqgCostToGo {S : Matrix ι ι ℝ} (hS : S.IsSymm) (s : EuclideanSpace ℝ ι)
    (r : ℝ) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (lqgCostToGo S s r) (S.toEuclideanLin x + s) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := (hasGradientAt_half_quadForm hS x).hasFDerivAt
  have h2 := (innerSL ℝ s).hasFDerivAt (x := x)
  have h3 := hasFDerivAt_const (𝕜 := ℝ) (E := EuclideanSpace ℝ ι) r x
  refine (((h1.add h2).add h3).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp [lqgCostToGo_apply])).congr_fderiv ?_
  ext w; simp [toDual_apply_apply]

@[simp]
theorem gradient_lqgCostToGo {S : Matrix ι ι ℝ} (hS : S.IsSymm) (s : EuclideanSpace ℝ ι) (r : ℝ)
    (x : EuclideanSpace ℝ ι) :
    ∇ (lqgCostToGo S s r) x = S.toEuclideanLin x + s :=
  (hasGradientAt_lqgCostToGo hS s r x).gradient

@[simp]
theorem laplacian_lqgCostToGo {S : Matrix ι ι ℝ} (hS : S.IsSymm) (s : EuclideanSpace ℝ ι) (r : ℝ)
    (x : EuclideanSpace ℝ ι) :
    Δ (lqgCostToGo S s r) x = S.trace := by
  rw [← pointwiseDiv_gradient,
    show ∇ (lqgCostToGo S s r) = fun y ↦ S.toEuclideanLin y + s from
      funext (gradient_lqgCostToGo hS s r),
    pointwiseDiv_affine_toEuclideanLin]

/-- Affine optimal control law $u^*(x) = -(S x + s)$ (`SI:eq:u-star-lqg`). -/
theorem neg_gradient_lqgCostToGo {S : Matrix ι ι ℝ} (hS : S.IsSymm) (s : EuclideanSpace ℝ ι)
    (r : ℝ) (x : EuclideanSpace ℝ ι) :
    -∇ (lqgCostToGo S s r) x = -(S.toEuclideanLin x + s) := by
  rw [gradient_lqgCostToGo hS s r x]

private theorem inner_toEuclideanLin_mul (A B : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, (A * B).toEuclideanLin y⟫ = ⟪Aᵀ.toEuclideanLin x, B.toEuclideanLin y⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private theorem quadPoly_eq_zero_iff {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (v : EuclideanSpace ℝ ι) (c : ℝ) :
    (∀ x : EuclideanSpace ℝ ι, (1 / 2 : ℝ) * ⟪x, M.toEuclideanLin x⟫ + ⟪v, x⟫ + c = 0) ↔
      M = 0 ∧ v = 0 ∧ c = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ x ↦ by simp [h1, h2, h3]⟩
  have hc : c = 0 := by simpa using h 0
  have hv : v = 0 := by
    have hvv : ⟪v, v⟫ = 0 := by
      have h1 := h v; have h2 := h (-v)
      rw [map_neg, inner_neg_left, inner_neg_right, neg_neg, inner_neg_right] at h2; linarith
    simpa [real_inner_self_eq_norm_sq] using hvv
  have hq : ∀ x, ⟪x, M.toEuclideanLin x⟫ = 0 := fun x ↦ by
    have hx := h x; rw [hc, hv, inner_zero_left, add_zero, add_zero] at hx; linarith
  have hbil : ∀ x y, ⟪x, M.toEuclideanLin y⟫ = 0 := fun x y ↦ by
    have hxy := hq (x + y); have hx := hq x; have hy := hq y
    have hcomm : ⟪y, M.toEuclideanLin x⟫ = ⟪x, M.toEuclideanLin y⟫ := by
      rw [inner_toEuclideanLin_symm hM y x, real_inner_comm]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hcomm, hx, hy] at hxy
    linarith
  have hM0 : M = 0 := Matrix.toEuclideanLin.injective <| by
    ext x i
    have hx := hbil (M.toEuclideanLin x) x
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hx; simp [hx]
  exact ⟨hM0, hv, hc⟩

private theorem hasDerivAt_lqgCostToGo_time {S : ℝ → Matrix ι ι ℝ} {S' : Matrix ι ι ℝ}
    {s : ℝ → EuclideanSpace ℝ ι} {s' : EuclideanSpace ℝ ι} {r : ℝ → ℝ} {r' t : ℝ}
    (hS : ∀ i j, HasDerivAt (fun u ↦ S u i j) (S' i j) t)
    (hs : HasDerivAt s s' t) (hr : HasDerivAt r r' t) (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun u ↦ lqgCostToGo (S u) (s u) (r u) x)
      ((1 / 2 : ℝ) * ⟪x, S'.toEuclideanLin x⟫ + ⟪s', x⟫ + r') t := by
  have hquad_eq : ∀ M : Matrix ι ι ℝ,
      ⟪x, M.toEuclideanLin x⟫ = ∑ i, ∑ j, (M i j * x j) * x i := fun M ↦ by
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  have hQ : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * ⟪x, (S u).toEuclideanLin x⟫)
      ((1 / 2 : ℝ) * ⟪x, S'.toEuclideanLin x⟫) t := by
    simp_rw [hquad_eq]
    have hsum : HasDerivAt (fun u ↦ ∑ i, ∑ j, (S u i j * x j) * x i)
        (∑ i, ∑ j, (S' i j * x j) * x i) t :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        ((hS i j).mul_const (x j)).mul_const (x i)
    exact hsum.const_mul (1 / 2 : ℝ)
  simpa [lqgCostToGo_apply] using (hQ.fun_add (hs.inner ℝ (hasDerivAt_const t x))).fun_add hr

/-- **LQG MF-HJB reduction** (`prop:lqg`, `SI:eq:riccati-S`, `SI:eq:riccati-s`):
`lqgCostToGo (S t) (s t) (r t)` solves MF-HJB iff `(S, s, r)` solve the coupled Riccati, costate,
and scalar remainder ODEs. -/
theorem lqg_mfhjb_iff {Q A S : ℝ → Matrix ι ι ℝ} {B s m : ℝ → EuclideanSpace ℝ ι}
    {Sig : ℝ → Matrix ι ι ℝ} {r : ℝ → ℝ} {t : ℝ} {S' : Matrix ι ι ℝ}
    {s' : EuclideanSpace ℝ ι} {r' : ℝ}
    (hS_deriv : ∀ i j, HasDerivAt (fun u ↦ S u i j) (S' i j) t)
    (hs_deriv : HasDerivAt s s' t) (hr_deriv : HasDerivAt r r' t)
    (hS_symm : (S t).IsSymm) (hS'_symm : S'.IsSymm) (hQ_symm : (Q t).IsSymm) :
    (∀ x, IsMFHJBSolutionAt
      (fun u y ↦ (1 / 2 : ℝ) * ⟪y - m u, (Q u).toEuclideanLin (y - m u)⟫ +
        (1 / 2 : ℝ) * (Q u * Sig u).trace)
      (fun u y ↦ (A u).toEuclideanLin y + B u)
      (fun u y ↦ lqgCostToGo (S u) (s u) (r u) y) t x) ↔
      (-S' = Q t + S t * A t + (A t)ᵀ * S t - S t * S t ∧
       -s' = -(Q t).toEuclideanLin (m t) + (A t)ᵀ.toEuclideanLin (s t) -
         (S t).toEuclideanLin (s t) + (S t).toEuclideanLin (B t) ∧
       -r' = (1 / 2 : ℝ) * ⟪m t, (Q t).toEuclideanLin (m t)⟫ +
         (1 / 2 : ℝ) * (Q t * Sig t).trace + ⟪B t, s t⟫ +
         (1 / 2 : ℝ) * (S t).trace - (1 / 2 : ℝ) * ‖s t‖ ^ 2) := by
  let M : Matrix ι ι ℝ := -S' - (Q t + S t * A t + (A t)ᵀ * S t - S t * S t)
  let v : EuclideanSpace ℝ ι := -s' -
    (-(Q t).toEuclideanLin (m t) + (A t)ᵀ.toEuclideanLin (s t) -
      (S t).toEuclideanLin (s t) + (S t).toEuclideanLin (B t))
  let c : ℝ := -r' -
    ((1 / 2 : ℝ) * ⟪m t, (Q t).toEuclideanLin (m t)⟫ + (1 / 2 : ℝ) * (Q t * Sig t).trace +
      ⟪B t, s t⟫ + (1 / 2 : ℝ) * (S t).trace - (1 / 2 : ℝ) * ‖s t‖ ^ 2)
  have hM_symm : M.IsSymm := by
    change Mᵀ = M; dsimp [M]
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_neg,
      Matrix.transpose_mul, Matrix.transpose_transpose, hS'_symm.eq, hQ_symm.eq, hS_symm.eq]; abel
  have heq : ∀ x,
      (-deriv (fun u ↦ lqgCostToGo (S u) (s u) (r u) x) t -
        ((1 / 2 : ℝ) * ⟪x - m t, (Q t).toEuclideanLin (x - m t)⟫ +
          (1 / 2 : ℝ) * (Q t * Sig t).trace +
          ⟪(A t).toEuclideanLin x + B t, ∇ (lqgCostToGo (S t) (s t) (r t)) x⟫ +
          (1 / 2 : ℝ) * Δ (lqgCostToGo (S t) (s t) (r t)) x -
          (1 / 2 : ℝ) * ‖∇ (lqgCostToGo (S t) (s t) (r t)) x‖ ^ 2)) =
      (1 / 2 : ℝ) * ⟪x, M.toEuclideanLin x⟫ + ⟪v, x⟫ + c := fun x ↦ by
    rw [(hasDerivAt_lqgCostToGo_time hS_deriv hs_deriv hr_deriv x).deriv,
      gradient_lqgCostToGo hS_symm, laplacian_lqgCostToGo hS_symm]
    have hV1 : ⟪x, (Q t).toEuclideanLin (m t)⟫ = ⟪(Q t).toEuclideanLin (m t), x⟫ :=
      real_inner_comm _ _
    have hV2 : ⟪m t, (Q t).toEuclideanLin x⟫ = ⟪(Q t).toEuclideanLin (m t), x⟫ :=
      inner_toEuclideanLin_symm hQ_symm (m t) x
    have hV : ⟪x - m t, (Q t).toEuclideanLin (x - m t)⟫ = ⟪x, (Q t).toEuclideanLin x⟫ -
        2 * ⟪(Q t).toEuclideanLin (m t), x⟫ + ⟪m t, (Q t).toEuclideanLin (m t)⟫ := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hV1, hV2]; ring
    have hAxSx : ⟪(A t).toEuclideanLin x, (S t).toEuclideanLin x⟫ =
        (1 / 2 : ℝ) * ⟪x, (S t * A t + (A t)ᵀ * S t).toEuclideanLin x⟫ := by
      have h1 : ⟪x, ((A t)ᵀ * S t).toEuclideanLin x⟫ =
          ⟪(A t).toEuclideanLin x, (S t).toEuclideanLin x⟫ := by
        rw [inner_toEuclideanLin_mul, Matrix.transpose_transpose]
      have h2 : ⟪x, (S t * A t).toEuclideanLin x⟫ =
          ⟪(A t).toEuclideanLin x, (S t).toEuclideanLin x⟫ := by
        rw [inner_toEuclideanLin_mul, hS_symm.eq, real_inner_comm]
      rw [map_add, LinearMap.add_apply, inner_add_right, h1, h2]; ring
    have hAxs : ⟪(A t).toEuclideanLin x, s t⟫ = ⟪(A t)ᵀ.toEuclideanLin (s t), x⟫ := by
      rw [real_inner_comm, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    have hdrift : ⟪(A t).toEuclideanLin x + B t, (S t).toEuclideanLin x + s t⟫ =
        (1 / 2 : ℝ) * ⟪x, (S t * A t + (A t)ᵀ * S t).toEuclideanLin x⟫ +
          ⟪(A t)ᵀ.toEuclideanLin (s t) + (S t).toEuclideanLin (B t), x⟫ + ⟪B t, s t⟫ := by
      simp only [inner_add_left, inner_add_right, hAxSx, hAxs,
        inner_toEuclideanLin_symm hS_symm (B t) x]; ring
    have hns1 : ⟪(S t).toEuclideanLin x, (S t).toEuclideanLin x⟫ =
        ⟪x, (S t * S t).toEuclideanLin x⟫ := by rw [inner_toEuclideanLin_mul, hS_symm.eq]
    have hns2 : ⟪s t, (S t).toEuclideanLin x⟫ = ⟪(S t).toEuclideanLin (s t), x⟫ :=
      inner_toEuclideanLin_symm hS_symm (s t) x
    have hns3 : ⟪(S t).toEuclideanLin x, s t⟫ = ⟪(S t).toEuclideanLin (s t), x⟫ := by
      rw [real_inner_comm, hns2]
    have hnorm : ‖(S t).toEuclideanLin x + s t‖ ^ 2 =
        ⟪x, (S t * S t).toEuclideanLin x⟫ + 2 * ⟪(S t).toEuclideanLin (s t), x⟫ + ‖s t‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq ((S t).toEuclideanLin x + s t), inner_add_left,
        inner_add_right, inner_add_right, hns1, hns2, hns3, real_inner_self_eq_norm_sq]; ring
    have hM_eq : ⟪x, M.toEuclideanLin x⟫ = -⟪x, S'.toEuclideanLin x⟫ -
        ⟪x, (Q t).toEuclideanLin x⟫ - ⟪x, (S t * A t + (A t)ᵀ * S t).toEuclideanLin x⟫ +
        ⟪x, (S t * S t).toEuclideanLin x⟫ := by
      dsimp [M]; simp only [map_sub, map_add, map_neg, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.neg_apply, inner_sub_right, inner_add_right, inner_neg_right]; ring
    have hv_eq : ⟪v, x⟫ = -⟪s', x⟫ + ⟪(Q t).toEuclideanLin (m t), x⟫ -
        ⟪(A t)ᵀ.toEuclideanLin (s t) + (S t).toEuclideanLin (B t), x⟫ +
        ⟪(S t).toEuclideanLin (s t), x⟫ := by
      dsimp [v]; simp only [inner_sub_left, inner_add_left, inner_neg_left]; ring
    rw [hV, hdrift, hnorm, hM_eq, hv_eq]; dsimp [c]; ring
  have hiff : ∀ x, IsMFHJBSolutionAt
      (fun u y ↦ (1 / 2 : ℝ) * ⟪y - m u, (Q u).toEuclideanLin (y - m u)⟫ +
        (1 / 2 : ℝ) * (Q u * Sig u).trace)
      (fun u y ↦ (A u).toEuclideanLin y + B u)
      (fun u y ↦ lqgCostToGo (S u) (s u) (r u) y) t x ↔
      (1 / 2 : ℝ) * ⟪x, M.toEuclideanLin x⟫ + ⟪v, x⟫ + c = 0 := fun x ↦ by
    rw [isMFHJBSolutionAt_iff, ← sub_eq_zero, heq x]
  simp_rw [hiff, quadPoly_eq_zero_iff hM_symm]
  simp only [M, v, c, sub_eq_zero]

/-- Specialization of `lqg_mfhjb_iff` to the Gaussian effective potential. -/
theorem lqg_mfhjb_multivariateGaussian_iff {Q A S : ℝ → Matrix ι ι ℝ}
    {B s m : ℝ → EuclideanSpace ℝ ι} {Sig : ℝ → Matrix ι ι ℝ} {r : ℝ → ℝ} {t : ℝ}
    {S' : Matrix ι ι ℝ} {s' : EuclideanSpace ℝ ι} {r' : ℝ}
    (hS_deriv : ∀ i j, HasDerivAt (fun u ↦ S u i j) (S' i j) t)
    (hs_deriv : HasDerivAt s s' t) (hr_deriv : HasDerivAt r r' t)
    (hS_symm : (S t).IsSymm) (hS'_symm : S'.IsSymm) (hQ_symm : (Q t).IsSymm)
    (hSig_pos : (Sig t).PosSemidef) :
    (∀ x, IsMFHJBSolutionAt
      (fun u y ↦ effectivePotential (quadMatrixPotential (Q u))
        (ProbabilityTheory.multivariateGaussian (m u) (Sig u)) y)
      (fun u y ↦ (A u).toEuclideanLin y + B u)
      (fun u y ↦ lqgCostToGo (S u) (s u) (r u) y) t x) ↔
      (-S' = Q t + S t * A t + (A t)ᵀ * S t - S t * S t ∧
       -s' = -(Q t).toEuclideanLin (m t) + (A t)ᵀ.toEuclideanLin (s t) -
         (S t).toEuclideanLin (s t) + (S t).toEuclideanLin (B t) ∧
       -r' = (1 / 2 : ℝ) * ⟪m t, (Q t).toEuclideanLin (m t)⟫ +
         (1 / 2 : ℝ) * (Q t * Sig t).trace + ⟪B t, s t⟫ +
         (1 / 2 : ℝ) * (S t).trace - (1 / 2 : ℝ) * ‖s t‖ ^ 2) := by
  have heff := effectivePotential_quadMatrixPotential_multivariateGaussian hQ_symm (m t) hSig_pos
  simp_rw [isMFHJBSolutionAt_iff, heff]
  simpa only [isMFHJBSolutionAt_iff] using
    lqg_mfhjb_iff (Sig := Sig) hS_deriv hs_deriv hr_deriv hS_symm hS'_symm hQ_symm

section MatrixDeriv

open scoped Matrix.Norms.Operator

/-- Jacobi's determinant derivative along a differentiable matrix curve. -/
theorem hasDerivAt_matrixDet {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun u ↦ M u i j) (M' i j) t) (hu : IsUnit (M t).det) :
    HasDerivAt (fun u ↦ (M u).det) ((M t).det * ((M t)⁻¹ * M').trace) t := by
  have h1 : HasDerivAt (fun u ↦ ∑ i : ι, ∑ j : ι, M u i j • Matrix.single i j (1 : ℝ))
      (∑ i : ι, ∑ j : ι, M' i j • Matrix.single i j (1 : ℝ)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hM i j).smul_const (Matrix.single i j (1 : ℝ))
  have hMd : HasDerivAt M M' t :=
    (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦
      matrix_eq_sum_single (M u))).congr_deriv (matrix_eq_sum_single M').symm
  exact ((Matrix.hasFDerivAt_det hu).comp_hasDerivAt t hMd).congr_deriv rfl

private theorem hasDerivAt_matrixInv_curve {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ}
    {v : ℝ → EuclideanSpace ℝ ι} {v' : EuclideanSpace ℝ ι} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun u ↦ M u i j) (M' i j) t) (hu : IsUnit (M t))
    (hv : HasDerivAt v v' t) :
    HasDerivAt (fun u ↦ (M u)⁻¹.toEuclideanLin (v u))
      (-((M t)⁻¹ * M' * (M t)⁻¹).toEuclideanLin (v t) + (M t)⁻¹.toEuclideanLin v') t := by
  obtain ⟨u₀, hu₀⟩ := hu
  have h1 : HasDerivAt (fun u ↦ ∑ i : ι, ∑ j : ι, M u i j • Matrix.single i j (1 : ℝ))
      (∑ i : ι, ∑ j : ι, M' i j • Matrix.single i j (1 : ℝ)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hM i j).smul_const (Matrix.single i j (1 : ℝ))
  have hMd : HasDerivAt M M' t :=
    (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦
      matrix_eq_sum_single (M u))).congr_deriv (matrix_eq_sum_single M').symm
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) u₀).comp_hasDerivAt_of_eq t hMd hu₀
  have hinv : HasDerivAt (fun u ↦ (M u)⁻¹) (-((M t)⁻¹ * M' * (M t)⁻¹)) t := by
    simpa [Matrix.nonsing_inv_eq_ringInverse, hu₀, ContinuousLinearMap.mulLeftRight_apply]
      using! hi
  let B : Matrix ι ι ℝ →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun A ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A
         map_add' := fun _ _ ↦ by ext; simp
         map_smul' := fun _ _ ↦ by ext; simp } :
        Matrix ι ι ℝ →ₗ[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
  have hclm : HasDerivAt (fun u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M u)⁻¹)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (-((M t)⁻¹ * M' * (M t)⁻¹))) t :=
    (B.hasFDerivAt.comp_hasDerivAt t hinv).congr_deriv rfl
  refine ((hclm.clm_apply hv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
    simp [Matrix.toEuclideanCLM_apply])).congr_deriv ?_
  simp [Matrix.toEuclideanCLM_apply, map_neg]

end MatrixDeriv

private theorem hasGradientAt_gaussianPDF (m : EuclideanSpace ℝ ι) {Sig : Matrix ι ι ℝ}
    (hSig : Sig.PosDef) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (TauCeti.Probability.multivariateGaussianPDFReal m Sig)
      (-(TauCeti.Probability.multivariateGaussianPDFReal m Sig x •
        Sig⁻¹.toEuclideanLin (x - m))) x := by
  let Λ := Sig⁻¹
  have hΛ : Λ.IsSymm := hSig.inv.isHermitian.isSymm
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Sig.det ^ (-(1 : ℝ) / 2)
  have hq : HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ⟪z - m, Λ.toEuclideanLin (z - m)⟫)
      (Λ.toEuclideanLin (x - m)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h0 := (hasGradientAt_half_quadForm hΛ (x - m)).hasFDerivAt
    exact (h0.comp x ((hasFDerivAt_id x).sub_const m)).congr_fderiv (ContinuousLinearMap.comp_id _)
  have hneg : HasGradientAt (fun z ↦ -⟪z - m, Λ.toEuclideanLin (z - m)⟫ / 2)
      (-Λ.toEuclideanLin (x - m)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hq.hasFDerivAt.fun_neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by ring)).congr_fderiv ?_
    ext w; simp [toDual_apply_apply]
  have hc := ((hasDerivAt_id _).const_mul c).comp_hasGradientAt
    ((Real.hasDerivAt_exp _).comp_hasGradientAt hneg)
  rw [hasGradientAt_iff_hasFDerivAt] at hc ⊢
  refine (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; rfl)).congr_fderiv ?_
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  ext w
  simp only [c, Λ, toDual_apply_apply, inner_neg_left, real_inner_smul_left]
  ring

private theorem laplacian_gaussianPDF (m : EuclideanSpace ℝ ι) {Sig : Matrix ι ι ℝ}
    (hSig : Sig.PosDef) (x : EuclideanSpace ℝ ι) :
    Δ (TauCeti.Probability.multivariateGaussianPDFReal m Sig) x =
      TauCeti.Probability.multivariateGaussianPDFReal m Sig x *
        (‖Sig⁻¹.toEuclideanLin (x - m)‖ ^ 2 - Sig⁻¹.trace) := by
  let p := TauCeti.Probability.multivariateGaussianPDFReal m Sig
  have hgrad : ∇ p = fun z ↦ p z • ((-Sig⁻¹).toEuclideanLin z + Sig⁻¹.toEuclideanLin m) := by
    funext z; rw [(hasGradientAt_gaussianPDF m hSig z).gradient]
    simp only [map_neg, map_sub, LinearMap.neg_apply]; module
  rw [← pointwiseDiv_gradient, hgrad]
  have hp_diff := (hasGradientAt_gaussianPDF m hSig x).differentiableAt
  have hv_diff :
      DifferentiableAt ℝ (fun z ↦ (-Sig⁻¹).toEuclideanLin z + Sig⁻¹.toEuclideanLin m) x :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (-Sig⁻¹)).hasFDerivAt.add_const
      (Sig⁻¹.toEuclideanLin m)).differentiableAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp)
  rw [pointwiseDiv_smul hp_diff hv_diff, (hasGradientAt_gaussianPDF m hSig x).gradient,
    pointwiseDiv_affine_toEuclideanLin]
  have hvx : (-Sig⁻¹).toEuclideanLin x + Sig⁻¹.toEuclideanLin m =
      -Sig⁻¹.toEuclideanLin (x - m) := by
    simp only [map_neg, map_sub, LinearMap.neg_apply]; module
  rw [hvx, inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_left,
    real_inner_self_eq_norm_sq, Matrix.trace_neg]
  ring

private theorem hasDerivAt_gaussianPDF_time {m : ℝ → EuclideanSpace ℝ ι}
    {m' : EuclideanSpace ℝ ι} {Sig : ℝ → Matrix ι ι ℝ} {Sig' : Matrix ι ι ℝ} {t : ℝ}
    (hSig_pos : (Sig t).PosDef) (hm_deriv : HasDerivAt m m' t)
    (hSig_deriv : ∀ i j, HasDerivAt (fun u ↦ Sig u i j) (Sig' i j) t)
    (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun u ↦ TauCeti.Probability.multivariateGaussianPDFReal (m u) (Sig u) x)
      (TauCeti.Probability.multivariateGaussianPDFReal (m t) (Sig t) x *
        (-(1 / 2 : ℝ) * ((Sig t)⁻¹ * Sig').trace +
          ⟪(Sig t)⁻¹.toEuclideanLin (x - m t), m'⟫ +
          (1 / 2 : ℝ) * ⟪x - m t, ((Sig t)⁻¹ * Sig' * (Sig t)⁻¹).toEuclideanLin (x - m t)⟫)) t := by
  let Λ := (Sig t)⁻¹
  have hΛ_symm : Λ.IsSymm := hSig_pos.inv.isHermitian.isSymm
  have hdet_pos : 0 < (Sig t).det := hSig_pos.det_pos
  have hrpow : HasDerivAt (fun u ↦ (Sig u).det ^ (-(1 : ℝ) / 2))
      ((Sig t).det ^ (-(1 : ℝ) / 2) * (-(1 / 2 : ℝ) * (Λ * Sig').trace)) t := by
    have hdet := hasDerivAt_matrixDet hSig_deriv (isUnit_iff_ne_zero.mpr hdet_pos.ne')
    refine (hdet.rpow_const (p := -(1 : ℝ) / 2) (Or.inl hdet_pos.ne')).congr_deriv ?_
    have hexp : (Sig t).det ^ (-(1 : ℝ) / 2 - 1) * (Sig t).det = (Sig t).det ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_add_one hdet_pos.ne']; ring_nf
    calc ((Sig t).det * (Λ * Sig').trace) * (-(1 : ℝ) / 2) * (Sig t).det ^ (-(1 : ℝ) / 2 - 1)
        = (-(1 / 2 : ℝ) * (Λ * Sig').trace) *
            ((Sig t).det ^ (-(1 : ℝ) / 2 - 1) * (Sig t).det) := by ring
      _ = _ := by rw [hexp]; ring
  have hxm : HasDerivAt (fun u ↦ x - m u) (-m') t :=
    ((hasDerivAt_const t x).sub hm_deriv).congr_deriv (by simp)
  have hquad : HasDerivAt (fun u ↦ -⟪x - m u, (Sig u)⁻¹.toEuclideanLin (x - m u)⟫ / 2)
      (⟪Λ.toEuclideanLin (x - m t), m'⟫ +
        (1 / 2 : ℝ) * ⟪x - m t, (Λ * Sig' * Λ).toEuclideanLin (x - m t)⟫) t := by
    have hin :=
      (hxm.inner ℝ (hasDerivAt_matrixInv_curve hSig_deriv hSig_pos.isUnit hxm)).neg.div_const 2
    refine hin.congr_deriv ?_
    have hs1 : ⟪x - m t, Λ.toEuclideanLin (-m')⟫ = -⟪Λ.toEuclideanLin (x - m t), m'⟫ := by
      rw [map_neg, inner_neg_right, inner_toEuclideanLin_symm hΛ_symm, real_inner_comm]
    have hs2 : ⟪-m', Λ.toEuclideanLin (x - m t)⟫ = -⟪Λ.toEuclideanLin (x - m t), m'⟫ := by
      rw [inner_neg_left, real_inner_comm]
    rw [inner_add_right, inner_neg_right, hs1, hs2]; ring
  let cπ : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2)
  refine (((hrpow.const_mul cπ).fun_mul hquad.exp).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
  · rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  · rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp [cπ, Λ]; ring

/-- **Gaussian KFP reduction** (`SI:eq:mean-ode`, `SI:eq:cov-ode`): the Gaussian density
$p_t(x) = \mathcal{N}(x; m_t, \Sigma_t)$ solves KFP iff $(m_t, \Sigma_t)$ solve the mean and
covariance ODEs. -/
theorem gaussian_isKFPSolutionAt_iff {A S Sig : ℝ → Matrix ι ι ℝ}
    {B s m : ℝ → EuclideanSpace ℝ ι} {t : ℝ} {m' : EuclideanSpace ℝ ι} {Sig' : Matrix ι ι ℝ}
    (hSig_pos : (Sig t).PosDef) (hSig'_symm : Sig'.IsSymm)
    (hm_deriv : HasDerivAt m m' t)
    (hSig_deriv : ∀ i j, HasDerivAt (fun u ↦ Sig u i j) (Sig' i j) t) :
    (∀ x, IsKFPSolutionAt (fun u y ↦ (A u).toEuclideanLin y + B u)
      (fun u y ↦ -((S u).toEuclideanLin y + s u))
      (fun u y ↦ TauCeti.Probability.multivariateGaussianPDFReal (m u) (Sig u) y) t x) ↔
      (m' = (A t - S t).toEuclideanLin (m t) + B t - s t ∧
       Sig' = (A t - S t) * Sig t + Sig t * (A t - S t)ᵀ + 1) := by
  let K := A t - S t; let b := B t - s t; let Λ := (Sig t)⁻¹
  have hΛ_symm : Λ.IsSymm := hSig_pos.inv.isHermitian.isSymm
  have hΛSig : Λ * Sig t = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSig_pos.det_pos.ne')
  have hSigΛ : Sig t * Λ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSig_pos.det_pos.ne')
  let dSig : Matrix ι ι ℝ := Sig' - (K * Sig t + Sig t * Kᵀ + 1)
  have hdSig_symm : dSig.IsSymm := by
    change dSigᵀ = dSig; dsimp [dSig]
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_one, hSig'_symm.eq,
      hSig_pos.isHermitian.isSymm.eq]; abel
  let M : Matrix ι ι ℝ := Λ * dSig * Λ
  have hM_symm : M.IsSymm := by
    change Mᵀ = M; dsimp [M]
    simp only [Matrix.transpose_mul, hΛ_symm.eq, hdSig_symm.eq, mul_assoc]
  let v := Λ.toEuclideanLin (m' - (K.toEuclideanLin (m t) + b))
  let c := -(1 / 2 : ℝ) * (Λ * dSig).trace
  have hdrift_eq : ∀ y, ((A t).toEuclideanLin y + B t) + -((S t).toEuclideanLin y + s t) =
      K.toEuclideanLin y + b := fun y ↦ by simp only [K, b, map_sub, LinearMap.sub_apply]; abel
  have hkfp_eval : ∀ x,
      (deriv (fun u ↦ TauCeti.Probability.multivariateGaussianPDFReal (m u) (Sig u) x) t +
        pointwiseDiv (fun z ↦ TauCeti.Probability.multivariateGaussianPDFReal (m t) (Sig t) z •
          (((A t).toEuclideanLin z + B t) + -((S t).toEuclideanLin z + s t))) x -
        (1 / 2 : ℝ) * Δ (TauCeti.Probability.multivariateGaussianPDFReal (m t) (Sig t)) x) =
      TauCeti.Probability.multivariateGaussianPDFReal (m t) (Sig t) x *
        ((1 / 2 : ℝ) * ⟪x - m t, M.toEuclideanLin (x - m t)⟫ + ⟪v, x - m t⟫ + c) := by
    intro x
    have hp_diff := (hasGradientAt_gaussianPDF (m t) hSig_pos x).differentiableAt
    have hv_diff : DifferentiableAt ℝ (fun z ↦ K.toEuclideanLin z + b) x :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) K).hasFDerivAt.add_const
        b).differentiableAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by simp)
    simp_rw [hdrift_eq]
    rw [(hasDerivAt_gaussianPDF_time hSig_pos hm_deriv hSig_deriv x).deriv,
      pointwiseDiv_smul hp_diff hv_diff,
      (hasGradientAt_gaussianPDF (m t) hSig_pos x).gradient,
      pointwiseDiv_affine_toEuclideanLin, laplacian_gaussianPDF (m t) hSig_pos x]
    have htrace_K : (Λ * (K * Sig t + Sig t * Kᵀ + 1)).trace = 2 * K.trace + Λ.trace := by
      have h1 : Λ * (K * Sig t + Sig t * Kᵀ + 1) = Λ * K * Sig t + Kᵀ + Λ := by
        simp only [mul_add, mul_one, ← mul_assoc, hΛSig, one_mul]
      rw [h1, Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm (Λ * K) (Sig t),
        ← mul_assoc, hSigΛ, one_mul, Matrix.trace_transpose]; ring
    have htr_eq : (Λ * Sig').trace = (Λ * dSig).trace + 2 * K.trace + Λ.trace := by
      conv_lhs => rw [show Sig' = dSig + (K * Sig t + Sig t * Kᵀ + 1) by dsimp [dSig]; abel,
        mul_add, Matrix.trace_add, htrace_K]
      ring
    have hquad_K : ⟪x - m t, (Λ * (K * Sig t + Sig t * Kᵀ + 1) * Λ).toEuclideanLin (x - m t)⟫ =
        2 * ⟪Λ.toEuclideanLin (x - m t), K.toEuclideanLin (x - m t)⟫ +
          ‖Λ.toEuclideanLin (x - m t)‖ ^ 2 := by
      have h1 : Λ * (K * Sig t + Sig t * Kᵀ + 1) * Λ = Λ * K + Kᵀ * Λ + Λ * Λ := by
        calc Λ * (K * Sig t + Sig t * Kᵀ + 1) * Λ
            = (Λ * K * (Sig t * Λ)) + ((Λ * Sig t) * Kᵀ * Λ) + Λ * Λ := by
              simp only [mul_add, add_mul, mul_one, mul_assoc]
          _ = _ := by rw [hSigΛ, hΛSig, mul_one, one_mul]
      rw [h1, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, inner_add_right,
        inner_add_right, inner_toEuclideanLin_mul, hΛ_symm.eq, inner_toEuclideanLin_mul,
        Matrix.transpose_transpose, real_inner_comm (K.toEuclideanLin (x - m t)),
        inner_toEuclideanLin_mul, hΛ_symm.eq, real_inner_self_eq_norm_sq]; ring
    have hquad_split : ⟪x - m t, (Λ * Sig' * Λ).toEuclideanLin (x - m t)⟫ =
        ⟪x - m t, M.toEuclideanLin (x - m t)⟫ +
          2 * ⟪Λ.toEuclideanLin (x - m t), K.toEuclideanLin (x - m t)⟫ +
          ‖Λ.toEuclideanLin (x - m t)‖ ^ 2 := by
      conv_lhs => rw [show Sig' = dSig + (K * Sig t + Sig t * Kᵀ + 1) by dsimp [dSig]; abel,
        mul_add, add_mul, map_add, LinearMap.add_apply, inner_add_right, hquad_K]
      ring
    have hdrift_split : ⟪Λ.toEuclideanLin (x - m t), K.toEuclideanLin x + b⟫ =
        ⟪Λ.toEuclideanLin (x - m t), K.toEuclideanLin (x - m t)⟫ +
          ⟪Λ.toEuclideanLin (x - m t), K.toEuclideanLin (m t) + b⟫ := by
      rw [show K.toEuclideanLin x + b = K.toEuclideanLin (x - m t) + (K.toEuclideanLin (m t) + b)
        by rw [← add_assoc, ← map_add, sub_add_cancel]]
      simp only [inner_add_right]
    have hv_split : ⟪v, x - m t⟫ = ⟪Λ.toEuclideanLin (x - m t), m'⟫ -
        ⟪Λ.toEuclideanLin (x - m t), K.toEuclideanLin (m t) + b⟫ := by
      dsimp [v]
      rw [map_sub, inner_sub_left, ← inner_toEuclideanLin_symm hΛ_symm,
        ← inner_toEuclideanLin_symm hΛ_symm, real_inner_comm m' _,
        real_inner_comm (K.toEuclideanLin (m t) + b) _]
    rw [inner_neg_left, real_inner_smul_left, hdrift_split, htr_eq, hquad_split, hv_split]
    dsimp [c, Λ]; ring
  have hp_pos := TauCeti.Probability.multivariateGaussianPDFReal_pos hSig_pos.det_pos (m t)
  have hiff : ∀ x, IsKFPSolutionAt (fun u y ↦ (A u).toEuclideanLin y + B u)
      (fun u y ↦ -((S u).toEuclideanLin y + s u))
      (fun u y ↦ TauCeti.Probability.multivariateGaussianPDFReal (m u) (Sig u) y) t x ↔
      (1 / 2 : ℝ) * ⟪x - m t, M.toEuclideanLin (x - m t)⟫ + ⟪v, x - m t⟫ + c = 0 := fun x ↦ by
    rw [isKFPSolutionAt_iff, ← sub_eq_zero, hkfp_eval x, mul_eq_zero, or_iff_right (hp_pos x).ne']
  have hshift : (∀ x, (1 / 2 : ℝ) * ⟪x - m t, M.toEuclideanLin (x - m t)⟫ + ⟪v, x - m t⟫ + c = 0)
      ↔ (∀ w, (1 / 2 : ℝ) * ⟪w, M.toEuclideanLin w⟫ + ⟪v, w⟫ + c = 0) :=
    ⟨fun h w ↦ by simpa using h (w + m t), fun h x ↦ h (x - m t)⟩
  simp_rw [hiff]; rw [hshift, quadPoly_eq_zero_iff hM_symm]
  refine ⟨fun ⟨hM0, hv0, _⟩ ↦ ?_, fun ⟨hm_ode, hSig_ode⟩ ↦ ?_⟩
  · have hdSig0 : dSig = 0 := by
      calc dSig = (Sig t * Λ) * dSig * (Λ * Sig t) := by rw [hSigΛ, hΛSig, one_mul, mul_one]
        _ = Sig t * M * Sig t := by dsimp [M]; simp only [mul_assoc]
        _ = 0 := by rw [hM0, mul_zero, zero_mul]
    have hm_diff0 : m' - (K.toEuclideanLin (m t) + b) = 0 := by
      have hLin : (Sig t * Λ).toEuclideanLin (m' - (K.toEuclideanLin (m t) + b)) = 0 := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
        change (Sig t).toEuclideanLin v = 0; rw [hv0, map_zero]
      simpa [hSigΛ] using hLin
    refine ⟨?_, sub_eq_zero.mp hdSig0⟩
    rw [sub_eq_zero.mp hm_diff0]; simp only [K, b, map_sub, LinearMap.sub_apply]; abel
  · have hdSig0 : dSig = 0 := by dsimp [dSig]; rw [hSig_ode, sub_self]
    have hm0 : m' - (K.toEuclideanLin (m t) + b) = 0 := by
      rw [hm_ode]; simp only [K, b, map_sub, LinearMap.sub_apply]; abel
    exact ⟨by dsimp [M]; rw [hdSig0, mul_zero, zero_mul], by dsimp [v]; rw [hm0, map_zero],
      by dsimp [c]; rw [hdSig0, mul_zero, Matrix.trace_zero, mul_zero]⟩

/-- Forward implication of `gaussian_isKFPSolutionAt_iff` without requiring `Sig'.IsSymm`. -/
theorem gaussian_isKFPSolutionAt {A S Sig : ℝ → Matrix ι ι ℝ}
    {B s m : ℝ → EuclideanSpace ℝ ι} {t : ℝ} {m' : EuclideanSpace ℝ ι} {Sig' : Matrix ι ι ℝ}
    (hSig_pos : (Sig t).PosDef) (hm_deriv : HasDerivAt m m' t)
    (hSig_deriv : ∀ i j, HasDerivAt (fun u ↦ Sig u i j) (Sig' i j) t)
    (hm_ode : m' = (A t - S t).toEuclideanLin (m t) + B t - s t)
    (hSig_ode : Sig' = (A t - S t) * Sig t + Sig t * (A t - S t)ᵀ + 1) :
    ∀ x, IsKFPSolutionAt (fun u y ↦ (A u).toEuclideanLin y + B u)
      (fun u y ↦ -((S u).toEuclideanLin y + s u))
      (fun u y ↦ TauCeti.Probability.multivariateGaussianPDFReal (m u) (Sig u) y) t x := by
  have hSig'_symm : Sig'.IsSymm := by
    change Sig'ᵀ = Sig'; rw [hSig_ode]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one, hSig_pos.isHermitian.isSymm.eq]; abel
  exact (gaussian_isKFPSolutionAt_iff hSig_pos hSig'_symm hm_deriv hSig_deriv).mpr
    ⟨hm_ode, hSig_ode⟩

/-- **Structural decoupling (variance block)**: the Riccati equation for $S_t$ and the Lyapunov
covariance ODE for $\Sigma_t$ depend only on $(Q_t, A_t)$, independent of $(B_t, m_t, s_t)$. -/
theorem lqg_variance_block_independent {Q A S Sig : ℝ → Matrix ι ι ℝ}
    {B₁ B₂ s₁ s₂ m₁ m₂ : ℝ → EuclideanSpace ℝ ι} {r₁ r₂ : ℝ → ℝ} {t : ℝ}
    {S' Sig' : Matrix ι ι ℝ} {s₁' s₂' m₁' m₂' : EuclideanSpace ℝ ι} {r₁' r₂' : ℝ}
    (hS_deriv : ∀ i j, HasDerivAt (fun u ↦ S u i j) (S' i j) t)
    (hs₁_deriv : HasDerivAt s₁ s₁' t) (hr₁_deriv : HasDerivAt r₁ r₁' t)
    (hS_symm : (S t).IsSymm) (hS'_symm : S'.IsSymm) (hQ_symm : (Q t).IsSymm)
    (hSig_pos : (Sig t).PosDef) (hSig'_symm : Sig'.IsSymm)
    (hm₁_deriv : HasDerivAt m₁ m₁' t)
    (hSig_deriv : ∀ i j, HasDerivAt (fun u ↦ Sig u i j) (Sig' i j) t)
    (hhjb₁ : ∀ x, IsMFHJBSolutionAt
      (fun u y ↦ (1 / 2 : ℝ) * ⟪y - m₁ u, (Q u).toEuclideanLin (y - m₁ u)⟫ +
        (1 / 2 : ℝ) * (Q u * Sig u).trace)
      (fun u y ↦ (A u).toEuclideanLin y + B₁ u)
      (fun u y ↦ lqgCostToGo (S u) (s₁ u) (r₁ u) y) t x)
    (hkfp₁ : ∀ x, IsKFPSolutionAt (fun u y ↦ (A u).toEuclideanLin y + B₁ u)
      (fun u y ↦ -((S u).toEuclideanLin y + s₁ u))
      (fun u y ↦ TauCeti.Probability.multivariateGaussianPDFReal (m₁ u) (Sig u) y) t x)
    (hs₂_eq : -s₂' = -(Q t).toEuclideanLin (m₂ t) + (A t)ᵀ.toEuclideanLin (s₂ t) -
      (S t).toEuclideanLin (s₂ t) + (S t).toEuclideanLin (B₂ t))
    (hr₂_eq : -r₂' = (1 / 2 : ℝ) * ⟪m₂ t, (Q t).toEuclideanLin (m₂ t)⟫ +
      (1 / 2 : ℝ) * (Q t * Sig t).trace + ⟪B₂ t, s₂ t⟫ +
      (1 / 2 : ℝ) * (S t).trace - (1 / 2 : ℝ) * ‖s₂ t‖ ^ 2)
    (hm₂_eq : m₂' = (A t - S t).toEuclideanLin (m₂ t) + B₂ t - s₂ t)
    (hs₂_deriv : HasDerivAt s₂ s₂' t) (hr₂_deriv : HasDerivAt r₂ r₂' t)
    (hm₂_deriv : HasDerivAt m₂ m₂' t) :
    (∀ x, IsMFHJBSolutionAt
      (fun u y ↦ (1 / 2 : ℝ) * ⟪y - m₂ u, (Q u).toEuclideanLin (y - m₂ u)⟫ +
        (1 / 2 : ℝ) * (Q u * Sig u).trace)
      (fun u y ↦ (A u).toEuclideanLin y + B₂ u)
      (fun u y ↦ lqgCostToGo (S u) (s₂ u) (r₂ u) y) t x) ∧
    (∀ x, IsKFPSolutionAt (fun u y ↦ (A u).toEuclideanLin y + B₂ u)
      (fun u y ↦ -((S u).toEuclideanLin y + s₂ u))
      (fun u y ↦ TauCeti.Probability.multivariateGaussianPDFReal (m₂ u) (Sig u) y) t x) :=
  ⟨(lqg_mfhjb_iff hS_deriv hs₂_deriv hr₂_deriv hS_symm hS'_symm hQ_symm).mpr
      ⟨((lqg_mfhjb_iff hS_deriv hs₁_deriv hr₁_deriv hS_symm hS'_symm hQ_symm).mp hhjb₁).1,
        hs₂_eq, hr₂_eq⟩,
    gaussian_isKFPSolutionAt hSig_pos hm₂_deriv hSig_deriv hm₂_eq
      ((gaussian_isKFPSolutionAt_iff hSig_pos hSig'_symm hm₁_deriv hSig_deriv).mp hkfp₁).2⟩

/-- **Structural decoupling (mean block linearity)**: for fixed $(Q_t, A_t, S_t)$, the mean-costate
system for $(m_t, s_t)$ is affine-linear (homogeneous linear for $B_t = 0$). -/
theorem lqg_mean_block_linear {Q A S : Matrix ι ι ℝ} {B : EuclideanSpace ℝ ι}
    {m₁ m₁' s₁ s₁' m₂ m₂' s₂ s₂' : EuclideanSpace ℝ ι} (α β : ℝ)
    (hs₁ : -s₁' = -Q.toEuclideanLin m₁ + Aᵀ.toEuclideanLin s₁ -
      S.toEuclideanLin s₁ + S.toEuclideanLin B)
    (hm₁ : m₁' = (A - S).toEuclideanLin m₁ + B - s₁)
    (hs₂ : -s₂' = -Q.toEuclideanLin m₂ + Aᵀ.toEuclideanLin s₂ -
      S.toEuclideanLin s₂ + S.toEuclideanLin B)
    (hm₂ : m₂' = (A - S).toEuclideanLin m₂ + B - s₂) :
    -(α • s₁' + β • s₂') = -Q.toEuclideanLin (α • m₁ + β • m₂) +
      Aᵀ.toEuclideanLin (α • s₁ + β • s₂) - S.toEuclideanLin (α • s₁ + β • s₂) +
      S.toEuclideanLin ((α + β) • B) ∧
    (α • m₁' + β • m₂') = (A - S).toEuclideanLin (α • m₁ + β • m₂) + (α + β) • B -
      (α • s₁ + β • s₂) := by
  refine ⟨?_, ?_⟩
  · calc -(α • s₁' + β • s₂') = α • (-s₁') + β • (-s₂') := by
          simp only [smul_neg, neg_add_rev]; abel
      _ = _ := by rw [hs₁, hs₂]; simp only [map_add, map_smul]; module
  · calc α • m₁' + β • m₂' = α • ((A - S).toEuclideanLin m₁ + B - s₁) +
          β • ((A - S).toEuclideanLin m₂ + B - s₂) := by rw [hm₁, hm₂]
      _ = _ := by simp only [map_add, map_smul]; module

/-- **Bundled Proposition 2.1 (`prop:lqg`, `SI:eq:riccati-S`--`SI:eq:cov-ode`,
`SI:eq:u-star-lqg`)**: under the LQG model specification with $p_t = \mathcal{N}(m_t, \Sigma_t)$
satisfying the boundary conditions $m_0 = 0$, $\Sigma_0 = 0$, $m_1 = m_1^{(\mathrm{tar})}$,
$\Sigma_1 = \Sigma_1^{(\mathrm{tar})}$, and $\Sigma_t \succ 0$ on $t \in (0, 1]$, the coupled
MF-HJB and KFP PDEs with quadratic cost-to-go $J_t(x) = \frac{1}{2}\langle x, S_t x\rangle +
\langle s_t, x\rangle + r_t$ hold across $t \in (0, 1]$ if and only if $(S_t, s_t, r_t, m_t,
\Sigma_t)$ solve the four coupled LQG ODEs (`SI:eq:riccati-S`--`SI:eq:cov-ode`) and remainder ODE;
furthermore $\Sigma_1^{(\mathrm{tar})} \succ 0$ and the unique pointwise control minimizer is
$u_t^*(x) = -(S_t x + s_t)$. -/
theorem prop_lqg {Q A S Sig S' Sig' : ℝ → Matrix ι ι ℝ}
    {B s m s' m' : ℝ → EuclideanSpace ℝ ι} {r r' : ℝ → ℝ}
    {mTar : EuclideanSpace ℝ ι} {SigTar : Matrix ι ι ℝ}
    (hm0 : m 0 = 0) (hSig0 : Sig 0 = 0) (hm1 : m 1 = mTar) (hSig1 : Sig 1 = SigTar)
    (hSig_pos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (Sig t).PosDef)
    (hQ_symm : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (Q t).IsSymm)
    (hS_symm : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (S t).IsSymm)
    (hS'_symm : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (S' t).IsSymm)
    (hSig'_symm : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (Sig' t).IsSymm)
    (hS_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, HasDerivAt (fun u ↦ S u i j) (S' t i j) t)
    (hs_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt s (s' t) t)
    (hr_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt r (r' t) t)
    (hm_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt m (m' t) t)
    (hSig_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, HasDerivAt (fun u ↦ Sig u i j) (Sig' t i j) t) :
    ((∀ t ∈ Set.Ioc (0 : ℝ) 1,
        (∀ x, IsMFHJBSolutionAt
          (fun u y ↦ effectivePotential (quadMatrixPotential (Q u))
            (ProbabilityTheory.multivariateGaussian (m u) (Sig u)) y)
          (fun u y ↦ (A u).toEuclideanLin y + B u)
          (fun u y ↦ lqgCostToGo (S u) (s u) (r u) y) t x) ∧
        (∀ x, IsKFPSolutionAt (fun u y ↦ (A u).toEuclideanLin y + B u)
          (fun u y ↦ -((S u).toEuclideanLin y + s u))
          (fun u y ↦ TauCeti.Probability.multivariateGaussianPDFReal (m u) (Sig u) y) t x)) ↔
      (∀ t ∈ Set.Ioc (0 : ℝ) 1,
        -S' t = Q t + S t * A t + (A t)ᵀ * S t - S t * S t ∧
        -s' t = -(Q t).toEuclideanLin (m t) + (A t)ᵀ.toEuclideanLin (s t) -
          (S t).toEuclideanLin (s t) + (S t).toEuclideanLin (B t) ∧
        -r' t = (1 / 2 : ℝ) * ⟪m t, (Q t).toEuclideanLin (m t)⟫ +
          (1 / 2 : ℝ) * (Q t * Sig t).trace + ⟪B t, s t⟫ +
          (1 / 2 : ℝ) * (S t).trace - (1 / 2 : ℝ) * ‖s t‖ ^ 2 ∧
        m' t = (A t - S t).toEuclideanLin (m t) + B t - s t ∧
        Sig' t = (A t - S t) * Sig t + Sig t * (A t - S t)ᵀ + 1)) ∧
    (m 0 = 0 ∧ Sig 0 = 0 ∧ m 1 = mTar ∧ Sig 1 = SigTar ∧ SigTar.PosDef) ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x u : EuclideanSpace ℝ ι,
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + ⟪u, ∇ (lqgCostToGo (S t) (s t) (r t)) x⟫ =
        -(1 / 2 : ℝ) * ‖∇ (lqgCostToGo (S t) (s t) (r t)) x‖ ^ 2 ↔
      u = -((S t).toEuclideanLin x + s t)) := by
  refine ⟨?_, ⟨hm0, hSig0, hm1, hSig1, hSig1 ▸ hSig_pos 1 ⟨zero_lt_one, le_rfl⟩⟩, ?_⟩
  · constructor
    · intro hpde t ht
      obtain ⟨hhjb, hkfp⟩ := hpde t ht
      obtain ⟨hS, hs, hr⟩ := (lqg_mfhjb_multivariateGaussian_iff (hS_deriv t ht) (hs_deriv t ht)
        (hr_deriv t ht) (hS_symm t ht) (hS'_symm t ht) (hQ_symm t ht)
        (hSig_pos t ht).posSemidef).mp hhjb
      obtain ⟨hm, hSig⟩ := (gaussian_isKFPSolutionAt_iff (hSig_pos t ht) (hSig'_symm t ht)
        (hm_deriv t ht) (hSig_deriv t ht)).mp hkfp
      exact ⟨hS, hs, hr, hm, hSig⟩
    · intro hode t ht
      obtain ⟨hS, hs, hr, hm, hSig⟩ := hode t ht
      refine ⟨(lqg_mfhjb_multivariateGaussian_iff (hS_deriv t ht) (hs_deriv t ht)
        (hr_deriv t ht) (hS_symm t ht) (hS'_symm t ht) (hQ_symm t ht)
        (hSig_pos t ht).posSemidef).mpr ⟨hS, hs, hr⟩, ?_⟩
      exact (gaussian_isKFPSolutionAt_iff (hSig_pos t ht) (hSig'_symm t ht)
        (hm_deriv t ht) (hSig_deriv t ht)).mpr ⟨hm, hSig⟩
  · intro t ht x u
    rw [gradient_lqgCostToGo (hS_symm t ht) (s t) (r t) x]
    have hdiff : (1 / 2 : ℝ) * ‖u‖ ^ 2 + ⟪u, (S t).toEuclideanLin x + s t⟫ -
        -(1 / 2 : ℝ) * ‖(S t).toEuclideanLin x + s t‖ ^ 2 =
        (1 / 2 : ℝ) * ‖u + ((S t).toEuclideanLin x + s t)‖ ^ 2 := by
      rw [norm_add_sq_real u ((S t).toEuclideanLin x + s t)]; ring
    rw [← sub_eq_zero, hdiff]
    simp [add_eq_zero_iff_eq_neg]

/-- **MF vs. IA mean-block comparison (`mf_arXiv02_23_26.tex:1156-1158`)**: replacing the
mean-field source $-Q_t m_t$ in `SI:eq:riccati-s` by an exogenous independent-agent (IA) centre
$-Q_t \bar m$ leaves the variance-block equations (`SI:eq:riccati-S` and `SI:eq:cov-ode`)
unchanged while shifting $-s_t'$ by $Q_t (m_t - \bar m)$. -/
theorem lqg_mean_block_ia_vs_mf {Q A S Sig S' Sig' : Matrix ι ι ℝ}
    {B m mBar sMF sMF' sIA sIA' m' : EuclideanSpace ℝ ι}
    (hS_eq : -S' = Q + S * A + Aᵀ * S - S * S)
    (hSig_eq : Sig' = (A - S) * Sig + Sig * (A - S)ᵀ + 1)
    (hsMF : -sMF' = -Q.toEuclideanLin m + Aᵀ.toEuclideanLin sMF -
      S.toEuclideanLin sMF + S.toEuclideanLin B)
    (hsIA : -sIA' = -Q.toEuclideanLin mBar + Aᵀ.toEuclideanLin sIA -
      S.toEuclideanLin sIA + S.toEuclideanLin B)
    (hm_eq : m' = (A - S).toEuclideanLin m + B - sMF) :
    (-S' = Q + S * A + Aᵀ * S - S * S ∧
      Sig' = (A - S) * Sig + Sig * (A - S)ᵀ + 1) ∧
    (m' = (A - S).toEuclideanLin m + B - sMF) ∧
    (-sIA' - -sMF' = Q.toEuclideanLin (m - mBar) +
      (Aᵀ - S).toEuclideanLin (sIA - sMF)) := by
  refine ⟨⟨hS_eq, hSig_eq⟩, hm_eq, ?_⟩
  rw [hsIA, hsMF]
  simp only [map_sub, LinearMap.sub_apply]
  abel

end PropositionLQG

end Papers.arxiv_2605_00007
