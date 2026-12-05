module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianxi Ji, "Bridging Differential Privacy
   and Random Triangles", arXiv:2608.01412 (v1), https://arxiv.org/abs/2608.01412. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.MultivariateGaussianMechanism
public import PaperLib.Probability.Distributions.GaussianLikelihoodRatio
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# Foundations: Random Triangles and the Gaussian Mechanism

This module formalizes the geometric triangle construction induced by additive perturbations in the
Gaussian differential privacy mechanism, its Frobenius normalization, orthogonal noise
decomposition, connection to the classical privacy loss random variable (PLRV) and Dwork--Roth
$(\varepsilon, \delta)$-differential privacy, and a 2D change-of-variables density pushforward
lemma.

## Main declarations

- `sensitivityVec`, `triangleFrobSq`, `normalizedTriangle`, `simplexCoords`: sensitivity difference
  vector $\bm{v} = f(\bm{x}) - f(\bm{x}')$, Frobenius norm squared $S$, normalized $M \times 3$
  triangle matrix $\widetilde{\triangle}$, and normalized squared edge-length triple $(x, y, z)$.
- `noiseParallel`, `noiseOrth`, `noiseOrthNormSq`, `gaussianPLRVFormula`: scalar parallel noise
  projection $n_\parallel$, orthogonal rejection $\mathbf{n}_\perp$, squared orthogonal norm
  $r^2 = \|\mathbf{n}_\perp\|_2^2$, and algebraic Gaussian PLRV formula.
- `triangle_closed_iff`, `normalizedTriangle_col_sum_zero`, `normalizedTriangle_frobSq_eq_one`,
  `normalizedTriangle_col_norm_sq`, `simplexCoords_sum_eq_one`, `simplexCoords_pos`:
  closed-triangle and simplex normalization laws.
- `log_gaussian_exp_ratio_eq_plrv`, `gaussianPLRVFormula_eq_norm_sq_diff`,
  `ae_llr_gaussianMechanism_eq_plrv`, `map_llr_gaussianMechanism_eq`,
  `gaussianMechanism_isDifferentiallyPrivate`: exact bridge to `MeasureTheory.llr`,
  `ProbabilityTheory.multivariateGaussian`, and `InformationTheory.IsDifferentiallyPrivate`.
- `triangleFrobSq_eq_decomp`, `simplexCoords_eq_decomp`, `hasLaw_noiseParallel_and_orthNormSq`,
  `ae_noiseOrthNormSq_pos`, `ae_noiseOrth_ne_zero`, `map_sub_multivariateGaussian_smul_one`,
  `ae_noiseOrth_sub_ne_zero`: orthogonal Pythagorean identities, independent
  $(\mathcal{N}(0, \sigma^2), \sigma^2 \chi^2_{M-1})$ joint law, and almost-sure nonvanishing of
  $\mathbf{n}_\perp$ for $M \ge 2$.
- `map_withDensity_of_open_bij`: pushforward Lebesgue density along an open 2D diffeomorphism.

## Source correspondence

From `arXiv:2608.01412v1`:

- Eq. `\label{eq:v-plrv}` & Eq. `\label{eq:plrv_reduction}` (`sections/1_intro.tex`):
  `gaussianPLRVFormula`, `log_gaussian_exp_ratio_eq_plrv`, `gaussianPLRVFormula_eq_norm_sq_diff`,
  `ae_llr_gaussianMechanism_eq_plrv`, `map_llr_gaussianMechanism_eq`.
- Definition `\label{def_dp}`, Theorem `\label{thm:gaussian_privacyguarantee}`, &
  Definition `\label{def:plrv}` (`sections/preliminary.tex`):
  `gaussianMechanism_isDifferentiallyPrivate`, `ae_llr_gaussianMechanism_eq_plrv`.
- Eq. `\label{eq:triangle-eq}`, Eq. `\label{eq:normalized_triangle}`, & Eq. `\label{eq:tuple}`
  (`sections/3_tasks_t1.tex`): `triangle_closed_iff`, `normalizedTriangle`, `simplexCoords`,
  `normalizedTriangle_col_sum_zero`, `normalizedTriangle_frobSq_eq_one`,
  `normalizedTriangle_col_norm_sq`, `simplexCoords_sum_eq_one`.
- Appendix `\label{app:simplex-proof}` Eq. `\label{eq:xyzS}` (`sections/appendix.tex`):
  `triangleFrobSq_eq_decomp`, `simplexCoords_eq_decomp`, `hasLaw_noiseParallel_and_orthNormSq`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for sign discrepancies in the paper's
simplex and hemisphere PLRV reconstructions and SVD/Gram matrix conventions.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Matrix MeasureTheory

namespace Papers.arxiv_2608_01412

/-! ### Core definitions: random triangles, simplex coordinates, and orthogonal noise -/

section Definitions

variable {M : ℕ}

/-- Sensitivity difference vector $\bm{v} = f(\bm{x}) - f(\bm{x}') \in \mathbb{R}^M$ between two
neighboring datasets $\bm{x}$ and $\bm{x}'$. -/
def sensitivityVec {X : Type*} (f : X → EuclideanSpace ℝ (Fin M)) (x x' : X) :
    EuclideanSpace ℝ (Fin M) :=
  f x - f x'

/-- Unfolding formula for `sensitivityVec`. -/
lemma sensitivityVec_def {X : Type*} (f : X → EuclideanSpace ℝ (Fin M)) (x x' : X) :
    sensitivityVec f x x' = f x - f x' := by rfl

/-- Squared Frobenius norm $S = \|\bm{v}\|_2^2 + \|\mathbf{n}\|_2^2 + \|\mathbf{n} + \bm{v}\|_2^2$
of the $M \times 3$ triangle edge matrix $[\bm{v}\;\;\mathbf{n}\;\;(-\bm{v}-\mathbf{n})]$. -/
noncomputable def triangleFrobSq (v n : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ‖v‖ ^ 2 + ‖n‖ ^ 2 + ‖n + v‖ ^ 2

/-- Unfolding formula for `triangleFrobSq`. -/
lemma triangleFrobSq_def (v n : EuclideanSpace ℝ (Fin M)) :
    triangleFrobSq v n = ‖v‖ ^ 2 + ‖n‖ ^ 2 + ‖n + v‖ ^ 2 := by rfl

/-- Normalized $M \times 3$ random triangle matrix
$\widetilde{\triangle} = [\bm{e}_1\;\;\bm{e}_2\;\;\bm{e}_3] =
[\bm{v}\;\;\mathbf{n}\;\;(-\bm{v}-\mathbf{n})] / \sqrt{S}$. -/
noncomputable def normalizedTriangle (v n : EuclideanSpace ℝ (Fin M)) : Matrix (Fin M) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    (if j = 0 then v i else if j = 1 then n i else (-v - n) i) / Real.sqrt (triangleFrobSq v n)

/-- Unfolding formula for `normalizedTriangle`. -/
lemma normalizedTriangle_def (v n : EuclideanSpace ℝ (Fin M)) :
    normalizedTriangle v n =
      Matrix.of fun i j ↦
        (if j = 0 then v i else if j = 1 then n i else (-v - n) i) /
          Real.sqrt (triangleFrobSq v n) := by rfl

/-- Normalized squared edge-length triple
$(x, y, z) = (\|\bm{e}_1\|_2^2, \|\bm{e}_2\|_2^2, \|\bm{e}_3\|_2^2)$ on the simplex
$x + y + z = 1$. -/
noncomputable def simplexCoords (v n : EuclideanSpace ℝ (Fin M)) : ℝ × ℝ × ℝ :=
  (‖v‖ ^ 2 / triangleFrobSq v n, ‖n‖ ^ 2 / triangleFrobSq v n, ‖n + v‖ ^ 2 / triangleFrobSq v n)

/-- Unfolding formula for `simplexCoords`. -/
lemma simplexCoords_def (v n : EuclideanSpace ℝ (Fin M)) :
    simplexCoords v n =
      (‖v‖ ^ 2 / triangleFrobSq v n, ‖n‖ ^ 2 / triangleFrobSq v n,
        ‖n + v‖ ^ 2 / triangleFrobSq v n) := by rfl

/-- Signed scalar projection $n_\parallel = \langle \mathbf{n}, \bm{v} \rangle / \|\bm{v}\|_2$ of
the noise vector $\mathbf{n}$ onto the sensitivity vector $\bm{v}$. -/
noncomputable def noiseParallel (v n : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ⟪n, v⟫ / ‖v‖

/-- Unfolding formula for `noiseParallel`. -/
lemma noiseParallel_def (v n : EuclideanSpace ℝ (Fin M)) :
    noiseParallel v n = ⟪n, v⟫ / ‖v‖ := by rfl

/-- Measurability of the parallel noise projection `noiseParallel v`. -/
@[fun_prop]
lemma measurable_noiseParallel (v : EuclideanSpace ℝ (Fin M)) :
    Measurable (noiseParallel v) := by
  simp only [funext (noiseParallel_def v)]
  fun_prop

/-- Orthogonal rejection $\mathbf{n}_\perp = \mathbf{n} - n_\parallel \frac{\bm{v}}{\|\bm{v}\|_2}$
of the noise vector $\mathbf{n}$ perpendicular to $\bm{v}$. -/
noncomputable def noiseOrth (v n : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  n - (noiseParallel v n / ‖v‖) • v

/-- Unfolding formula for `noiseOrth`. -/
lemma noiseOrth_def (v n : EuclideanSpace ℝ (Fin M)) :
    noiseOrth v n = n - (noiseParallel v n / ‖v‖) • v := by rfl

/-- Measurability of the orthogonal noise rejection `noiseOrth v`. -/
@[fun_prop]
lemma measurable_noiseOrth (v : EuclideanSpace ℝ (Fin M)) :
    Measurable (noiseOrth v) := by
  simp only [funext (noiseOrth_def v)]
  fun_prop

/-- Squared Euclidean norm $r^2 = \|\mathbf{n}_\perp\|_2^2$ of the orthogonal noise component. -/
noncomputable def noiseOrthNormSq (v n : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ‖noiseOrth v n‖ ^ 2

/-- Unfolding formula for `noiseOrthNormSq`. -/
lemma noiseOrthNormSq_def (v n : EuclideanSpace ℝ (Fin M)) :
    noiseOrthNormSq v n = ‖noiseOrth v n‖ ^ 2 := by rfl

/-- Measurability of the squared orthogonal noise norm `noiseOrthNormSq v`. -/
@[fun_prop]
lemma measurable_noiseOrthNormSq (v : EuclideanSpace ℝ (Fin M)) :
    Measurable (noiseOrthNormSq v) := by
  simp only [funext (noiseOrthNormSq_def v)]
  fun_prop

/-- Classical algebraic privacy loss random variable
$\mathrm{PLRV} = \langle \mathbf{n}, \bm{v} \rangle / \sigma^2 + \|\bm{v}\|_2^2 / (2\sigma^2)$
for sensitivity vector $\bm{v}$, noise vector $\mathbf{n}$, and scale $\sigma$. -/
noncomputable def gaussianPLRVFormula (v n : EuclideanSpace ℝ (Fin M)) (σ : ℝ) : ℝ :=
  ⟪n, v⟫ / σ ^ 2 + ‖v‖ ^ 2 / (2 * σ ^ 2)

/-- Unfolding formula for `gaussianPLRVFormula`. -/
lemma gaussianPLRVFormula_def (v n : EuclideanSpace ℝ (Fin M)) (σ : ℝ) :
    gaussianPLRVFormula v n σ = ⟪n, v⟫ / σ ^ 2 + ‖v‖ ^ 2 / (2 * σ ^ 2) := by rfl

end Definitions

/-! ### Closed triangle identities and simplex normalization -/

section TriangleGeometry

variable {M : ℕ}

/-- Whenever $v \ne 0$, the squared Frobenius norm `triangleFrobSq v n` is strictly positive. -/
theorem triangleFrobSq_pos_of_ne_zero {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0)
    (n : EuclideanSpace ℝ (Fin M)) : 0 < triangleFrobSq v n := by
  rw [triangleFrobSq_def]
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hn2 : 0 ≤ ‖n‖ ^ 2 := sq_nonneg _
  have hnv2 : 0 ≤ ‖n + v‖ ^ 2 := sq_nonneg _
  linarith

/-- Closed triangle equation: two additive perturbations $f(\bm{x}) + \mathbf{n}$ and
$f(\bm{x}') + \mathbf{n}'$ yield the same release $\mathbf{s}$ if and only if
$\mathbf{n}' - \mathbf{n} = f(\bm{x}) - f(\bm{x}')$. -/
theorem triangle_closed_iff {X : Type*} (f : X → EuclideanSpace ℝ (Fin M))
    (x x' : X) (n n' : EuclideanSpace ℝ (Fin M)) :
    f x + n = f x' + n' ↔ n' - n = sensitivityVec f x x' := by
  rw [sensitivityVec_def]
  constructor <;> intro h
  · calc
      n' - n = (f x' + n') - (f x' + n) := by abel
      _ = (f x + n) - (f x' + n) := by rw [h]
      _ = f x - f x' := by abel
  · calc
      f x + n = f x' + (f x - f x') + n := by abel
      _ = f x' + (n' - n) + n := by rw [h]
      _ = f x' + n' := by abel

/-- The columns of the normalized triangle matrix $\widetilde{\triangle}$ sum to the zero vector. -/
@[simp]
theorem normalizedTriangle_col_sum_zero (v n : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    ∑ j : Fin 3, normalizedTriangle v n i j = 0 := by
  rw [normalizedTriangle_def, Fin.sum_univ_three]
  simp only [Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
    Fin.reduceEq, PiLp.sub_apply, PiLp.neg_apply]
  ring

/-- When $v \ne 0$, the squared Frobenius norm of `normalizedTriangle v n` equals $1$. -/
theorem normalizedTriangle_frobSq_eq_one {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0)
    (n : EuclideanSpace ℝ (Fin M)) :
    ∑ i : Fin M, ∑ j : Fin 3, (normalizedTriangle v n i j) ^ 2 = 1 := by
  have hS : 0 < triangleFrobSq v n := triangleFrobSq_pos_of_ne_zero hv n
  rw [normalizedTriangle_def]
  simp_rw [Fin.sum_univ_three, Matrix.of_apply]
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Fin.reduceEq, PiLp.sub_apply, PiLp.neg_apply]
  have hterm : ∀ i : Fin M,
      (v i / Real.sqrt (triangleFrobSq v n)) ^ 2 +
        (n i / Real.sqrt (triangleFrobSq v n)) ^ 2 +
        ((-v i - n i) / Real.sqrt (triangleFrobSq v n)) ^ 2 =
      (v i ^ 2 + n i ^ 2 + (n i + v i) ^ 2) / triangleFrobSq v n := by
    intro i
    rw [div_pow, div_pow, div_pow, Real.sq_sqrt hS.le]
    ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq]
  have hnv : ∑ i : Fin M, (n i + v i) ^ 2 = ‖n + v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hnv, ← triangleFrobSq_def, div_self hS.ne']

/-- When $v \ne 0$, the normalized squared edge lengths $(x, y, z)$ lie on the simplex plane
$x + y + z = 1$. -/
theorem simplexCoords_sum_eq_one {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0)
    (n : EuclideanSpace ℝ (Fin M)) :
    (simplexCoords v n).1 + (simplexCoords v n).2.1 + (simplexCoords v n).2.2 = 1 := by
  have hS : 0 < triangleFrobSq v n := triangleFrobSq_pos_of_ne_zero hv n
  rw [simplexCoords_def]
  dsimp only
  rw [← add_div, ← add_div, ← triangleFrobSq_def, div_self hS.ne']

/-- When all three triangle edges $\bm{v}$, $\mathbf{n}$, and $\mathbf{n} + \bm{v}$ are nonzero,
each normalized squared edge length $x, y, z$ is strictly positive. -/
theorem simplexCoords_pos {v n : EuclideanSpace ℝ (Fin M)}
    (hv : v ≠ 0) (hn : n ≠ 0) (hnv : n + v ≠ 0) :
    0 < (simplexCoords v n).1 ∧ 0 < (simplexCoords v n).2.1 ∧ 0 < (simplexCoords v n).2.2 := by
  have hS : 0 < triangleFrobSq v n := triangleFrobSq_pos_of_ne_zero hv n
  rw [simplexCoords_def]
  refine ⟨div_pos (sq_pos_of_pos (norm_pos_iff.mpr hv)) hS,
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr hn)) hS,
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr hnv)) hS⟩

/-- The squared Euclidean norms of the three columns of `normalizedTriangle v n` match the
simplex coordinates $(x, y, z)$. -/
theorem normalizedTriangle_col_norm_sq {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0)
    (n : EuclideanSpace ℝ (Fin M)) :
    (∑ i : Fin M, (normalizedTriangle v n i 0) ^ 2,
      ∑ i : Fin M, (normalizedTriangle v n i 1) ^ 2,
      ∑ i : Fin M, (normalizedTriangle v n i 2) ^ 2) = simplexCoords v n := by
  have hS : 0 < triangleFrobSq v n := triangleFrobSq_pos_of_ne_zero hv n
  rw [normalizedTriangle_def, simplexCoords_def]
  have h0 : ∑ i : Fin M, (v i / Real.sqrt (triangleFrobSq v n)) ^ 2 =
      ‖v‖ ^ 2 / triangleFrobSq v n := by
    simp_rw [div_pow, Real.sq_sqrt hS.le, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]
  have h1 : ∑ i : Fin M, (n i / Real.sqrt (triangleFrobSq v n)) ^ 2 =
      ‖n‖ ^ 2 / triangleFrobSq v n := by
    simp_rw [div_pow, Real.sq_sqrt hS.le, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]
  have h2 : ∑ i : Fin M, ((-v i - n i) / Real.sqrt (triangleFrobSq v n)) ^ 2 =
      ‖n + v‖ ^ 2 / triangleFrobSq v n := by
    have hsq : ∀ i : Fin M, (-v i - n i) ^ 2 = (n i + v i) ^ 2 := fun i ↦ by ring
    simp_rw [div_pow, Real.sq_sqrt hS.le, hsq, ← Finset.sum_div]
    have hnv : ∑ i : Fin M, (n i + v i) ^ 2 = ‖n + v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; rfl
    rw [hnv]
  simpa only [Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq,
    PiLp.sub_apply, PiLp.neg_apply] using Prod.ext h0 (Prod.ext h1 h2)

end TriangleGeometry

/-! ### Bridge to classical Gaussian PLRV and Dwork--Roth $(\varepsilon, \delta)$-DP -/

section PrivacyBridge

variable {M : ℕ}

/-- Literal exponential-density log-ratio form of the Gaussian privacy loss random variable
(Eq. `\label{eq:v-plrv}`): for $\mathbf{s} = f(\bm{x}) + \mathbf{n}$ and $\sigma \ne 0$,
$\ln \frac{\exp(-\|\mathbf{s}-f(\bm{x})\|_2^2/(2\sigma^2))}
{\exp(-\|\mathbf{s}-f(\bm{x}')\|_2^2/(2\sigma^2))} =
\frac{\langle \mathbf{n}, \bm{v}\rangle}{\sigma^2} + \frac{\|\bm{v}\|_2^2}{2\sigma^2}$. -/
theorem log_gaussian_exp_ratio_eq_plrv {X : Type*} (f : X → EuclideanSpace ℝ (Fin M))
    (x x' : X) (n : EuclideanSpace ℝ (Fin M)) {σ : ℝ} (hσ : σ ≠ 0) :
    Real.log
        (Real.exp (-‖(f x + n) - f x‖ ^ 2 / (2 * σ ^ 2)) /
          Real.exp (-‖(f x + n) - f x'‖ ^ 2 / (2 * σ ^ 2))) =
      gaussianPLRVFormula (sensitivityVec f x x') n σ := by
  have h1 : (f x + n) - f x = n := by abel
  have h2 : (f x + n) - f x' = n + sensitivityVec f x x' := by
    rw [sensitivityVec_def]; abel
  rw [h1, h2, ← Real.exp_sub, Real.log_exp]
  rw [gaussianPLRVFormula_def, norm_add_sq_real]
  field_simp [hσ]
  ring

/-- Algebraic equivalence between the Gaussian log-density difference
$(\|\mathbf{n} + \bm{v}\|_2^2 - \|\mathbf{n}\|_2^2) / (2\sigma^2)$ and `gaussianPLRVFormula`. -/
theorem gaussianPLRVFormula_eq_norm_sq_diff (v n : EuclideanSpace ℝ (Fin M)) {σ : ℝ} (hσ : σ ≠ 0) :
    (‖n + v‖ ^ 2 - ‖n‖ ^ 2) / (2 * σ ^ 2) = gaussianPLRVFormula v n σ := by
  rw [gaussianPLRVFormula_def, norm_add_sq_real]
  field_simp [hσ]
  ring

private lemma posDef_smul_one {σ : ℝ} (hσ : σ ≠ 0) :
    ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)

private lemma inv_smul_one {σ : ℝ} (hσ : σ ≠ 0) :
    ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ =
      (σ ^ 2)⁻¹ • (1 : Matrix (Fin M) (Fin M) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero 2 hσ), one_smul]

private lemma inner_inv_smul_one_toEuclideanLin (c : ℝ) (u : EuclideanSpace ℝ (Fin M)) :
    ⟪u, (c • (1 : Matrix (Fin M) (Fin M) ℝ)).toEuclideanLin u⟫ = c * ‖u‖ ^ 2 := by
  have hlin : (c • (1 : Matrix (Fin M) (Fin M) ℝ)).toEuclideanLin u = c • u := by
    ext i
    simp [Matrix.toEuclideanLin]
  rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- For $\sigma \ne 0$, the measure-theoretic log-likelihood ratio (`MeasureTheory.llr`)
between the Gaussian mechanism outputs at neighboring datasets $\bm{x}$ and $\bm{x}'$ agrees
almost everywhere with `gaussianPLRVFormula (sensitivityVec f x x') (s - f x) σ`. -/
theorem ae_llr_gaussianMechanism_eq_plrv {X : Type*}
    (f : X → EuclideanSpace ℝ (Fin M)) (x x' : X) {σ : ℝ} (hσ : σ ≠ 0) :
    let S : Matrix (Fin M) (Fin M) ℝ := (σ ^ 2) • 1
    ∀ᵐ s ∂multivariateGaussian (f x) S,
      llr (multivariateGaussian (f x) S) (multivariateGaussian (f x') S) s =
        gaussianPLRVFormula (sensitivityVec f x x') (s - f x) σ := by
  intro S
  have hS : S.PosDef := posDef_smul_one hσ
  have hac : multivariateGaussian (f x) S ≪ multivariateGaussian (f x') S :=
    absolutelyContinuous_multivariateGaussian hS hS
  have hrn : (multivariateGaussian (f x) S).rnDeriv (multivariateGaussian (f x') S) =ᵐ[
      multivariateGaussian (f x) S]
      fun s ↦ ENNReal.ofReal (multivariateGaussianLikelihoodRatio (f x) (f x') S S s) :=
    hac.ae_le (rnDeriv_multivariateGaussian_eq_likelihoodRatio hS hS)
  filter_upwards [hrn] with s hs
  rw [llr_def]
  dsimp only
  rw [hs, ENNReal.toReal_ofReal (multivariateGaussianLikelihoodRatio_pos hS hS s).le,
    multivariateGaussianLikelihoodRatio_eq hS hS s, div_self hS.det_pos.ne', Real.sqrt_one,
    one_mul, Real.log_exp]
  have hinv : S⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix (Fin M) (Fin M) ℝ) := inv_smul_one hσ
  rw [hinv, inner_inv_smul_one_toEuclideanLin, inner_inv_smul_one_toEuclideanLin]
  have hdiff :
      -(1 / 2 : ℝ) * ((σ ^ 2)⁻¹ * ‖s - f x‖ ^ 2 - (σ ^ 2)⁻¹ * ‖s - f x'‖ ^ 2) =
        (‖(s - f x) + (f x - f x')‖ ^ 2 - ‖s - f x‖ ^ 2) / (2 * σ ^ 2) := by
    have hadd : (s - f x) + (f x - f x') = s - f x' := by abel
    rw [hadd]
    field_simp [hσ]
    ring
  rw [hdiff, gaussianPLRVFormula_eq_norm_sq_diff _ _ hσ, sensitivityVec_def]

/-- For $\sigma \ne 0$, the privacy loss random variable of the Gaussian mechanism between $\bm{x}$
and $\bm{x}'$ follows the univariate Gaussian law
$\mathcal{N}\bigl(\|\bm{v}\|_2^2 / (2\sigma^2),\, \|\bm{v}\|_2^2 / \sigma^2\bigr)$. -/
theorem map_llr_gaussianMechanism_eq {X : Type*}
    (f : X → EuclideanSpace ℝ (Fin M)) (x x' : X) {σ : ℝ} (hσ : σ ≠ 0) :
    let S : Matrix (Fin M) (Fin M) ℝ := (σ ^ 2) • 1
    (multivariateGaussian (f x) S).map
        (llr (multivariateGaussian (f x) S) (multivariateGaussian (f x') S)) =
      gaussianReal (‖sensitivityVec f x x'‖ ^ 2 / (2 * σ ^ 2))
        (NNReal.mk (‖sensitivityVec f x x'‖ ^ 2 / σ ^ 2) (by positivity)) := by
  intro S
  let P := multivariateGaussian (f x) S
  let Q := multivariateGaussian (f x') S
  let v := sensitivityVec f x x'
  have hae : ∀ᵐ s ∂P, llr P Q s = ‖v‖ ^ 2 / (2 * σ ^ 2) + (1 / σ ^ 2) * ⟪s - f x, v⟫ := by
    filter_upwards [ae_llr_gaussianMechanism_eq_plrv f x x' hσ] with s hs
    rw [hs, gaussianPLRVFormula_def]
    dsimp only [v]
    ring
  have hcongr : P.map (llr P Q) =
      P.map (fun s ↦ ‖v‖ ^ 2 / (2 * σ ^ 2) + (1 / σ ^ 2) * ⟪s - f x, v⟫) :=
    Measure.map_congr hae
  have hP : P = (stdGaussian (EuclideanSpace ℝ (Fin M))).map (fun z ↦ f x + σ • z) :=
    InformationTheory.multivariateGaussian_smul_one_eq_map_stdGaussian (f x) σ
  have hcomp :
      (fun s : EuclideanSpace ℝ (Fin M) ↦
          ‖v‖ ^ 2 / (2 * σ ^ 2) + (1 / σ ^ 2) * ⟪s - f x, v⟫) ∘
          (fun z ↦ f x + σ • z) =
        (fun t : ℝ ↦ ‖v‖ ^ 2 / (2 * σ ^ 2) + (σ / σ ^ 2) * t) ∘ fun z ↦ ⟪v, z⟫ := by
    funext z
    simp only [Function.comp_apply, add_sub_cancel_left, real_inner_smul_left,
      real_inner_comm z v]
    ring
  have hmap_inner :
      (stdGaussian (EuclideanSpace ℝ (Fin M))).map (fun z ↦ ⟪v, z⟫) =
        gaussianReal 0 (NNReal.mk (‖v‖ ^ 2) (sq_nonneg ‖v‖)) := by
    have hL := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ (Fin M)))
      (innerSL ℝ v)
    rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at hL
    simpa [Real.toNNReal_of_nonneg (sq_nonneg ‖v‖)] using hL
  have hcomp_aff :
      (fun t : ℝ ↦ ‖v‖ ^ 2 / (2 * σ ^ 2) + (σ / σ ^ 2) * t) =
        (fun u : ℝ ↦ ‖v‖ ^ 2 / (2 * σ ^ 2) + u) ∘ (fun t : ℝ ↦ (σ / σ ^ 2) * t) := rfl
  rw [hcongr, hP, Measure.map_map (by fun_prop) (by fun_prop), hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop), hmap_inner, hcomp_aff,
    ← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · dsimp only [v]; ring
  · ext
    simp only [NNReal.coe_mul, NNReal.coe_mk]
    dsimp only [v]
    field_simp [hσ]

/-- Dwork--Roth $(\varepsilon, \delta)$-differential privacy guarantee for the $M$-dimensional
Gaussian mechanism with $\ell_2$-sensitivity $\Delta > 0$, privacy parameters
$\varepsilon \in (0, 1)$ and $\delta > 0$, and noise scale $\sigma \ge c \Delta / \varepsilon$ where
$c > 0$ and $c^2 > 2 \ln(1.25 / \delta)$. -/
theorem gaussianMechanism_isDifferentiallyPrivate {X : Type*} {N : ℕ}
    (f : (Fin N → X) → EuclideanSpace ℝ (Fin M)) {Δ ε δ c σ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hc0 : 0 < c) (hc : 2 * Real.log (1.25 / δ) < c ^ 2)
    (hΔ : 0 < Δ) (hσ : c * Δ / ε ≤ σ)
    (hf : ∀ x x' : Fin N → X,
      InformationTheory.AdjacentDatasets x x' → ‖sensitivityVec f x x'‖ ≤ Δ) :
    InformationTheory.IsDifferentiallyPrivate
      (fun x ↦ multivariateGaussian (f x) ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))) ε δ :=
  InformationTheory.isDifferentiallyPrivate_gaussianEuclidean hΔ hε0 hε1.le hδ0 hc0 hc.le hσ
    fun x x' hAdj ↦ hf x x' hAdj

end PrivacyBridge

/-! ### Orthogonal noise decomposition and joint Gaussian / chi-squared law -/

section OrthogonalDecomposition

variable {M : ℕ}

/-- Whenever $v \ne 0$, the orthogonal rejection `noiseOrth v n` is orthogonal to $v$. -/
theorem inner_noiseOrth_self_eq_zero {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0)
    (n : EuclideanSpace ℝ (Fin M)) :
    ⟪noiseOrth v n, v⟫ = 0 := by
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [noiseOrth_def, noiseParallel_def, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  field_simp [hv_norm]
  ring

/-- Pythagorean identity $\|\mathbf{n}\|_2^2 = n_\parallel^2 + \|\mathbf{n}_\perp\|_2^2$ for any
$v \ne 0$. -/
theorem norm_sq_eq_noiseParallel_sq_add_orthNormSq {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0)
    (n : EuclideanSpace ℝ (Fin M)) :
    ‖n‖ ^ 2 = noiseParallel v n ^ 2 + noiseOrthNormSq v n := by
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hsplit : n = noiseOrth v n + (noiseParallel v n / ‖v‖) • v := by
    rw [noiseOrth_def]; abel
  have horth : ⟪noiseOrth v n, (noiseParallel v n / ‖v‖) • v⟫ = 0 := by
    rw [real_inner_smul_right, inner_noiseOrth_self_eq_zero hv n, mul_zero]
  calc
    ‖n‖ ^ 2 = ‖noiseOrth v n + (noiseParallel v n / ‖v‖) • v‖ ^ 2 := by rw [← hsplit]
    _ = ‖noiseOrth v n‖ ^ 2 + 2 * ⟪noiseOrth v n, (noiseParallel v n / ‖v‖) • v⟫ +
          ‖(noiseParallel v n / ‖v‖) • v‖ ^ 2 := norm_add_sq_real _ _
    _ = noiseOrthNormSq v n + (|noiseParallel v n / ‖v‖| * ‖v‖) ^ 2 := by
      rw [noiseOrthNormSq_def, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs]
    _ = noiseParallel v n ^ 2 + noiseOrthNormSq v n := by
      rw [mul_pow, sq_abs]
      field_simp [hv_norm]
      ring

/-- Shifted norm identity
$\|\mathbf{n} + \bm{v}\|_2^2 = (n_\parallel + \|\bm{v}\|_2)^2 + \|\mathbf{n}_\perp\|_2^2$ for
any $v \ne 0$. -/
theorem norm_add_sq_eq_noiseParallel_add_orthNormSq {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0)
    (n : EuclideanSpace ℝ (Fin M)) :
    ‖n + v‖ ^ 2 = (noiseParallel v n + ‖v‖) ^ 2 + noiseOrthNormSq v n := by
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [norm_add_sq_real, norm_sq_eq_noiseParallel_sq_add_orthNormSq hv n]
  have hinner : ⟪n, v⟫ = noiseParallel v n * ‖v‖ := by
    rw [noiseParallel_def, div_mul_cancel₀ _ hv_norm]
  rw [hinner]
  ring

/-- Frobenius norm squared in orthogonal coordinates:
$S = 2\bigl(n_\parallel^2 + \|\bm{v}\|_2 n_\parallel + \|\bm{v}\|_2^2 + r^2\bigr)$. -/
theorem triangleFrobSq_eq_decomp {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0)
    (n : EuclideanSpace ℝ (Fin M)) :
    triangleFrobSq v n =
      2 * (noiseParallel v n ^ 2 + ‖v‖ * noiseParallel v n + ‖v‖ ^ 2 + noiseOrthNormSq v n) := by
  rw [triangleFrobSq_def, norm_sq_eq_noiseParallel_sq_add_orthNormSq hv n,
    norm_add_sq_eq_noiseParallel_add_orthNormSq hv n]
  ring

/-- Simplex coordinates $(x, y, z)$ in terms of $\Delta = \|\bm{v}\|_2$, $a = n_\parallel$,
$r^2 = \|\mathbf{n}_\perp\|_2^2$, and $S$. -/
theorem simplexCoords_eq_decomp {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0)
    (n : EuclideanSpace ℝ (Fin M)) :
    simplexCoords v n =
      (‖v‖ ^ 2 / triangleFrobSq v n,
        (noiseParallel v n ^ 2 + noiseOrthNormSq v n) / triangleFrobSq v n,
        ((noiseParallel v n + ‖v‖) ^ 2 + noiseOrthNormSq v n) / triangleFrobSq v n) := by
  rw [simplexCoords_def, norm_sq_eq_noiseParallel_sq_add_orthNormSq hv n,
    norm_add_sq_eq_noiseParallel_add_orthNormSq hv n]

/-- Under isotropic Gaussian noise $\mathbf{n} \sim \mathcal{N}(\mathbf{0}, \sigma^2 \mathbf{I}_M)$
with $M \ge 2$, $\bm{v} \ne \mathbf{0}$, and $\sigma > 0$, the parallel projection
$a = n_\parallel$ and squared orthogonal norm $r^2 = \|\mathbf{n}_\perp\|_2^2$ are independent
random variables with laws $\mathcal{N}(0, \sigma^2)$ and $\sigma^2 \chi^2_{M-1}$, respectively. -/
theorem hasLaw_noiseParallel_and_orthNormSq {M : ℕ} (hM : 2 ≤ M)
    {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0) {σ : ℝ} (hσ : 0 < σ) :
    let P :=
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin M)) ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))
    HasLaw (noiseParallel v) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P ∧
    HasLaw (noiseOrthNormSq v) ((TauCeti.Probability.chiSquaredMeasure ((M : ℝ) - 1)).map
      (fun u ↦ σ ^ 2 * u)) P ∧
    IndepFun (noiseParallel v) (noiseOrthNormSq v) P := by
  intro P
  have : NeZero M := ⟨by omega⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv_norm : ‖v‖ ≠ 0 := hv_pos.ne'
  let u₀ : EuclideanSpace ℝ (Fin M) := (‖v‖⁻¹) • v
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_norm]
  let w : Fin M → EuclideanSpace ℝ (Fin M) := fun i ↦ if i = 0 then u₀ else 0
  have horth_w : Orthonormal ℝ (({(0 : Fin M)} : Set (Fin M)).domRestrict w) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    subst hi hj
    simp [w, hu₀_norm]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin M)) = Fintype.card (Fin M) := by
    simp
  obtain ⟨b, hb0⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth_w
  have hb_zero : b 0 = u₀ := by
    have h0 := hb0 0 (Set.mem_singleton 0)
    simpa [w] using h0
  have hv_eq : v = ‖v‖ • b 0 := by
    rw [hb_zero]
    simp [u₀, smul_smul, mul_inv_cancel₀ hv_norm]
  have hv_eq_norm : ‖‖v‖ • b 0‖ = ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hv_pos, b.orthonormal.1 0, mul_one]
  let μπ : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1
  let Φ : (Fin M → ℝ) → EuclideanSpace ℝ (Fin M) := fun x ↦ σ • ∑ i : Fin M, x i • b i
  have hΦ_meas : Measurable Φ := by fun_prop
  have hP_eq : P = μπ.map Φ := by
    have hstd := stdGaussian_eq_map_pi_orthonormalBasis b
    have hmap := InformationTheory.multivariateGaussian_smul_one_eq_map_stdGaussian
      (0 : EuclideanSpace ℝ (Fin M)) σ
    dsimp only [P]
    rw [hmap, hstd, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    simp [Φ]
  have horth_b : ∀ i j : Fin M, ⟪b i, b j⟫ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  have hpar_Φ : ∀ x : Fin M → ℝ, noiseParallel v (Φ x) = σ * x 0 := by
    intro x
    rw [noiseParallel_def, hv_eq, hv_eq_norm]
    dsimp only [Φ]
    rw [real_inner_smul_left, real_inner_smul_right, sum_inner]
    simp only [real_inner_smul_left, horth_b, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [hv_norm]
  let sOrth : Finset (Fin M) := Finset.univ.erase 0
  have horth_Φ : ∀ x : Fin M → ℝ,
      noiseOrthNormSq v (Φ x) = σ ^ 2 * ∑ i ∈ sOrth, x i ^ 2 := by
    intro x
    have horth_vec : noiseOrth v (Φ x) = σ • ∑ i ∈ sOrth, x i • b i := by
      rw [noiseOrth_def, hpar_Φ, hv_eq, hv_eq_norm]
      dsimp only [Φ]
      rw [smul_smul, div_mul_cancel₀ _ hv_norm, mul_smul, ← smul_sub,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin M)), add_sub_cancel_left]
    rw [noiseOrthNormSq_def, horth_vec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum]
    simp only [real_inner_smul_left, real_inner_smul_right, horth_b, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, hi, ↓reduceIte, sq]
  have hindep_coord : iIndepFun (fun (i : Fin M) (x : Fin M → ℝ) ↦ x i) μπ :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hlaw_coord : ∀ i : Fin M, HasLaw (fun x : Fin M → ℝ ↦ x i) (gaussianReal 0 1) μπ := by
    intro i
    exact {
      aemeasurable := (measurable_pi_apply i).aemeasurable
      map_eq := (measurePreserving_eval (fun _ : Fin M ↦ gaussianReal (0 : ℝ) 1) i).map_eq
    }
  have hsq_law : ∀ i : Fin M,
      HasLaw (fun x : Fin M → ℝ ↦ x i ^ 2) (TauCeti.Probability.chiSquaredMeasure 1) μπ := by
    intro i
    refine {
      aemeasurable := (by fun_prop : Measurable fun x : Fin M → ℝ ↦ x i ^ 2).aemeasurable
      map_eq := ?_
    }
    have hcomp : (fun x : Fin M → ℝ ↦ x i ^ 2) = (fun t : ℝ ↦ t ^ 2) ∘ fun x ↦ x i := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun t : ℝ ↦ t ^ 2)
      (measurable_pi_apply i), (hlaw_coord i).map_eq, TauCeti.Probability.gaussianReal_map_sq]
  have hindep_sq : iIndepFun (fun (i : Fin M) (x : Fin M → ℝ) ↦ x i ^ 2) μπ :=
    hindep_coord.comp (fun _ t ↦ t ^ 2) fun _ ↦ by fun_prop
  have hsOrth_card : (sOrth.card : ℝ) = (M : ℝ) - 1 := by
    have h1 : 1 ≤ M := by omega
    simp [sOrth, Nat.cast_sub h1]
  have hsum_sq_law :
      HasLaw (fun x : Fin M → ℝ ↦ ∑ i ∈ sOrth, x i ^ 2)
        (TauCeti.Probability.chiSquaredMeasure ((M : ℝ) - 1)) μπ := by
    have hsub : iIndepFun (fun (i : sOrth) (x : Fin M → ℝ) ↦ x i.1 ^ 2) μπ :=
      hindep_sq.precomp Subtype.val_injective
    have hsum :=
      TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared hsub fun i : sOrth ↦ hsq_law i.1
    have hsum_eq : (fun x : Fin M → ℝ ↦ ∑ i : sOrth, x i.1 ^ 2) =
        fun x : Fin M → ℝ ↦ ∑ i ∈ sOrth, x i ^ 2 := by
      funext x
      exact Finset.sum_coe_sort sOrth (fun i ↦ x i ^ 2)
    have hdeg_eq : (∑ _ : sOrth, (1 : ℝ)) = (M : ℝ) - 1 := by
      simp [hsOrth_card]
    rw [hsum_eq, hdeg_eq] at hsum
    exact hsum
  have hindep_zero_sum :
      IndepFun (fun x : Fin M → ℝ ↦ x 0) (fun x : Fin M → ℝ ↦ ∑ i ∈ sOrth, x i ^ 2) μπ := by
    let g : Fin M → ℝ → ℝ := fun i t ↦ if i = 0 then t else t ^ 2
    have hg_meas : ∀ i : Fin M, Measurable (g i) := fun i ↦ by
      dsimp only [g]
      split_ifs <;> fun_prop
    have hindep_g := hindep_coord.comp g hg_meas
    have hpair := (hindep_g.indepFun_finsetSum_of_notMem₀
      (fun i ↦ (hg_meas i).comp (measurable_pi_apply i) |>.aemeasurable)
      (Finset.notMem_erase 0 Finset.univ)).symm
    have h0_eq : (g 0 ∘ fun x : Fin M → ℝ ↦ x 0) = fun x : Fin M → ℝ ↦ x 0 := by
      funext x; simp [g]
    have hsum_eq : (∑ i ∈ sOrth, g i ∘ fun x : Fin M → ℝ ↦ x i) =
        fun x : Fin M → ℝ ↦ ∑ i ∈ sOrth, x i ^ 2 := by
      funext x
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      simp [g, hi0]
    rw [h0_eq, hsum_eq] at hpair
    exact hpair
  have hlaw_par :
      HasLaw (noiseParallel v) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P := by
    refine {
      aemeasurable := (measurable_noiseParallel v).aemeasurable
      map_eq := ?_
    }
    rw [hP_eq, Measure.map_map (measurable_noiseParallel v) hΦ_meas]
    have hcomp : noiseParallel v ∘ Φ = (fun t : ℝ ↦ σ * t) ∘ fun x : Fin M → ℝ ↦ x 0 := by
      funext x; exact hpar_Φ x
    rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun t : ℝ ↦ σ * t)
      (measurable_pi_apply 0), (hlaw_coord 0).map_eq, gaussianReal_map_const_mul]
    simp
  have hlaw_orth :
      HasLaw (noiseOrthNormSq v)
        ((TauCeti.Probability.chiSquaredMeasure ((M : ℝ) - 1)).map (fun u ↦ σ ^ 2 * u)) P := by
    refine {
      aemeasurable := (measurable_noiseOrthNormSq v).aemeasurable
      map_eq := ?_
    }
    rw [hP_eq, Measure.map_map (measurable_noiseOrthNormSq v) hΦ_meas]
    have hcomp : noiseOrthNormSq v ∘ Φ =
        (fun u : ℝ ↦ σ ^ 2 * u) ∘ fun x : Fin M → ℝ ↦ ∑ i ∈ sOrth, x i ^ 2 := by
      funext x; exact horth_Φ x
    rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun u : ℝ ↦ σ ^ 2 * u)
      (by fun_prop : Measurable fun x : Fin M → ℝ ↦ ∑ i ∈ sOrth, x i ^ 2), hsum_sq_law.map_eq]
  have hindep_par_orth : IndepFun (noiseParallel v) (noiseOrthNormSq v) P := by
    have hindep_scaled :
        IndepFun (fun x : Fin M → ℝ ↦ σ * x 0)
          (fun x : Fin M → ℝ ↦ σ ^ 2 * ∑ i ∈ sOrth, x i ^ 2) μπ :=
      hindep_zero_sum.comp (by fun_prop : Measurable fun t : ℝ ↦ σ * t)
        (by fun_prop : Measurable fun u : ℝ ↦ σ ^ 2 * u)
    have hcomp1 : noiseParallel v ∘ Φ = fun x : Fin M → ℝ ↦ σ * x 0 := funext hpar_Φ
    have hcomp2 : noiseOrthNormSq v ∘ Φ = fun x : Fin M → ℝ ↦ σ ^ 2 * ∑ i ∈ sOrth, x i ^ 2 :=
      funext horth_Φ
    have hmeas_eq : Measure.map (fun ω ↦ (noiseParallel v ω, noiseOrthNormSq v ω)) P =
        Measure.prod (Measure.map (noiseParallel v) P) (Measure.map (noiseOrthNormSq v) P) := by
      have hprod_meas : Measurable fun ω ↦ (noiseParallel v ω, noiseOrthNormSq v ω) :=
        (measurable_noiseParallel v).prodMk (measurable_noiseOrthNormSq v)
      rw [hP_eq, Measure.map_map hprod_meas hΦ_meas,
        Measure.map_map (measurable_noiseParallel v) hΦ_meas,
        Measure.map_map (measurable_noiseOrthNormSq v) hΦ_meas]
      have hpair_comp :
          (fun ω ↦ (noiseParallel v ω, noiseOrthNormSq v ω)) ∘ Φ =
            fun x : Fin M → ℝ ↦ (σ * x 0, σ ^ 2 * ∑ i ∈ sOrth, x i ^ 2) := by
        funext x
        simp [hpar_Φ x, horth_Φ x]
      rw [hpair_comp, hcomp1, hcomp2]
      exact (indepFun_iff_map_prod_eq_prod_map_map
        (by fun_prop : Measurable fun x : Fin M → ℝ ↦ σ * x 0).aemeasurable
        (by fun_prop : Measurable fun x : Fin M → ℝ ↦
          σ ^ 2 * ∑ i ∈ sOrth, x i ^ 2).aemeasurable).mp hindep_scaled
    exact (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_noiseParallel v).aemeasurable
      (measurable_noiseOrthNormSq v).aemeasurable).mpr hmeas_eq
  exact ⟨hlaw_par, hlaw_orth, hindep_par_orth⟩

/-- When $M \ge 2$, $\bm{v} \ne \mathbf{0}$, and $\sigma \ne 0$, the squared orthogonal noise
norm `noiseOrthNormSq v n` is almost surely strictly positive under $\mathcal{N}(\mathbf{0},
\sigma^2 \mathbf{I}_M)$. -/
theorem ae_noiseOrthNormSq_pos {M : ℕ} (hM : 2 ≤ M)
    {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0) {σ : ℝ} (hσ : σ ≠ 0) :
    ∀ᵐ n ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
        ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)),
      0 < noiseOrthNormSq v n := by
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
    ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))
  have hσ_abs : 0 < |σ| := abs_pos.mpr hσ
  have hlaw := (hasLaw_noiseParallel_and_orthNormSq hM hv hσ_abs).2.1
  have hP_eq : P = multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
      ((|σ| ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) := by
    simp only [sq_abs, P]
  have hM1 : 0 < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
    linarith
  have hchi : ∀ᵐ u ∂TauCeti.Probability.chiSquaredMeasure ((M : ℝ) - 1), 0 < u :=
    TauCeti.Probability.ae_pos_chiSquaredMeasure hM1
  have hmap_pos : ∀ᵐ r2 ∂((TauCeti.Probability.chiSquaredMeasure ((M : ℝ) - 1)).map
      fun u ↦ |σ| ^ 2 * u), 0 < r2 := by
    rw [ae_map_iff (by fun_prop : Measurable fun u : ℝ ↦ |σ| ^ 2 * u).aemeasurable
      measurableSet_Ioi]
    filter_upwards [hchi] with u hu
    exact mul_pos (sq_pos_of_pos hσ_abs) hu
  rw [← hlaw.map_eq, ← hP_eq] at hmap_pos
  exact (ae_map_iff (measurable_noiseOrthNormSq v).aemeasurable measurableSet_Ioi).mp hmap_pos

/-- When $M \ge 2$, $\bm{v} \ne \mathbf{0}$, and $\sigma \ne 0$, the orthogonal noise component
`noiseOrth v n` is almost surely nonzero under $\mathcal{N}(\mathbf{0}, \sigma^2 \mathbf{I}_M)$. -/
theorem ae_noiseOrth_ne_zero {M : ℕ} (hM : 2 ≤ M)
    {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0) {σ : ℝ} (hσ : σ ≠ 0) :
    ∀ᵐ n ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
        ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)),
      noiseOrth v n ≠ 0 := by
  filter_upwards [ae_noiseOrthNormSq_pos hM hv hσ] with n hn h0
  rw [noiseOrthNormSq_def, h0, norm_zero, zero_pow two_ne_zero] at hn
  exact hn.false

/-- Centering $\mathcal{N}(\mu, \sigma^2 \mathbf{I}_M)$ by $s \mapsto s - \mu$ yields
$\mathcal{N}(\mathbf{0}, \sigma^2 \mathbf{I}_M)$. -/
theorem map_sub_multivariateGaussian_smul_one {M : ℕ}
    (μ : EuclideanSpace ℝ (Fin M)) (σ : ℝ) :
    (multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))).map (fun s ↦ s - μ) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
        ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) := by
  rw [InformationTheory.multivariateGaussian_smul_one_eq_map_stdGaussian μ σ,
    InformationTheory.multivariateGaussian_smul_one_eq_map_stdGaussian 0 σ,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp

/-- When $M \ge 2$, $\bm{v} \ne \mathbf{0}$, and $\sigma \ne 0$, the centered orthogonal noise
component `noiseOrth v (s - μ)` is almost surely nonzero under
$\mathcal{N}(\mu, \sigma^2 \mathbf{I}_M)$. -/
theorem ae_noiseOrth_sub_ne_zero {M : ℕ} (hM : 2 ≤ M)
    (μ : EuclideanSpace ℝ (Fin M)) {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0)
    {σ : ℝ} (hσ : σ ≠ 0) :
    ∀ᵐ s ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)),
      noiseOrth v (s - μ) ≠ 0 := by
  have hae := ae_noiseOrthNormSq_pos hM hv hσ
  rw [← map_sub_multivariateGaussian_smul_one μ σ] at hae
  have hae_pos :
      ∀ᵐ s ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)),
        0 < noiseOrthNormSq v (s - μ) := by
    have hset : MeasurableSet {n : EuclideanSpace ℝ (Fin M) | 0 < noiseOrthNormSq v n} :=
      measurableSet_Ioi.preimage (measurable_noiseOrthNormSq v)
    exact (ae_map_iff
      (by fun_prop : Measurable fun s : EuclideanSpace ℝ (Fin M) ↦ s - μ).aemeasurable hset).mp hae
  filter_upwards [hae_pos] with s hs h0
  rw [noiseOrthNormSq_def, h0, norm_zero, zero_pow two_ne_zero] at hs
  exact hs.false

end OrthogonalDecomposition

/-! ### 2D diffeomorphism density pushforward -/

section ChangeOfVariables

/-- **2D open diffeomorphism change-of-variables density pushforward**: if $\psi : U \to V$ and
$\varphi : V \to U$ are inverse bijections between open subsets $U, V \subseteq \mathbb{R}^2$
with $\varphi$ differentiable on $V$ and $g : \mathbb{R}^2 \to \mathbb{R}$, then pushing
`(volume.restrict U).withDensity (ENNReal.ofReal ∘ g)` forward along $\psi$ yields
`(volume.restrict V).withDensity (fun w ↦ ENNReal.ofReal (|det Dφ(w)| * g(φ(w))))`. -/
theorem map_withDensity_of_open_bij
    {U V : Set (ℝ × ℝ)} (hV : IsOpen V)
    {ψ φ : (ℝ × ℝ) → (ℝ × ℝ)} (hψ_meas : Measurable ψ)
    (hψ_mem : ∀ z ∈ U, ψ z ∈ V) (hφ_mem : ∀ w ∈ V, φ w ∈ U)
    (hφψ : ∀ z ∈ U, φ (ψ z) = z) (hψφ : ∀ w ∈ V, ψ (φ w) = w)
    {φ' : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hφ_deriv : ∀ w ∈ V, HasFDerivAt φ (φ' w) w)
    (g : (ℝ × ℝ) → ℝ) :
    ((volume.restrict U).withDensity (fun z ↦ ENNReal.ofReal (g z))).map ψ =
      (volume.restrict V).withDensity
        (fun w ↦ ENNReal.ofReal (|(φ' w).det| * g (φ w))) := by
  have hφ_inj : Set.InjOn φ V := fun w₁ hw₁ w₂ hw₂ h_eq ↦ by
    calc
      w₁ = ψ (φ w₁) := (hψφ w₁ hw₁).symm
      _ = ψ (φ w₂) := by rw [h_eq]
      _ = w₂ := hψφ w₂ hw₂
  ext B hB
  rw [Measure.map_apply hψ_meas hB, withDensity_apply _ (hψ_meas hB),
    withDensity_apply _ hB, Measure.restrict_restrict (hψ_meas hB), Measure.restrict_restrict hB]
  have hpre_eq : ψ ⁻¹' B ∩ U = φ '' (B ∩ V) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨hzB, hzU⟩
      exact ⟨ψ z, ⟨hzB, hψ_mem z hzU⟩, hφψ z hzU⟩
    · rintro ⟨w, ⟨hwB, hwV⟩, rfl⟩
      refine ⟨?_, hφ_mem w hwV⟩
      rwa [hψφ w hwV]
  let e : (Fin 2 → ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have he_mp : MeasurePreserving e (volume : Measure (Fin 2 → ℝ)) (volume : Measure (ℝ × ℝ)) :=
    volume_preserving_finTwoArrow ℝ
  let φ₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u ↦ e.symm (φ (e u))
  have hφ₂_inj : Set.InjOn φ₂ (e ⁻¹' V) := fun u₁ hu₁ u₂ hu₂ h_eq ↦ by
    have h1 := congrArg e h_eq
    simp only [φ₂, ContinuousLinearEquiv.apply_symm_apply] at h1
    exact e.injective (hφ_inj hu₁ hu₂ h1)
  have hφ₂_deriv : ∀ u ∈ e ⁻¹' V,
      HasFDerivAt φ₂
        ((e.symm : (ℝ × ℝ) →L[ℝ] Fin 2 → ℝ).comp
          ((φ' (e u)).comp (e : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ))) u := fun u hu ↦
    e.symm.hasFDerivAt.comp u ((hφ_deriv (e u) hu).comp u e.hasFDerivAt)
  have hdet_eq : ∀ u : Fin 2 → ℝ,
      (((e.symm : (ℝ × ℝ) →L[ℝ] Fin 2 → ℝ).comp
        ((φ' (e u)).comp (e : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ))).det) = (φ' (e u)).det := fun u ↦
    LinearMap.det_conj (φ' (e u)).toLinearMap e.symm.toLinearEquiv
  have himg_pre : e ⁻¹' (φ '' (B ∩ V)) = φ₂ '' (e ⁻¹' (B ∩ V)) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_image, φ₂]
    constructor
    · rintro ⟨w, hw, hw_eq⟩
      refine ⟨e.symm w, ?_, ?_⟩
      · simpa using hw
      · simp [hw_eq]
    · rintro ⟨u', hu', rfl⟩
      exact ⟨e u', hu', by simp⟩
  have hlint₁ :
      ∫⁻ w in φ '' (B ∩ V), ENNReal.ofReal (g w) ∂(volume : Measure (ℝ × ℝ)) =
        ∫⁻ u in e ⁻¹' (φ '' (B ∩ V)), ENNReal.ofReal (g (e u)) ∂(volume : Measure (Fin 2 → ℝ)) :=
    (he_mp.setLIntegral_comp_preimage_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun w ↦ ENNReal.ofReal (g w)) (φ '' (B ∩ V))).symm
  have hlint₂ :
      ∫⁻ w in B ∩ V, ENNReal.ofReal (|(φ' w).det| * g (φ w)) ∂(volume : Measure (ℝ × ℝ)) =
        ∫⁻ u in e ⁻¹' (B ∩ V), ENNReal.ofReal (|(φ' (e u)).det| * g (φ (e u)))
          ∂(volume : Measure (Fin 2 → ℝ)) :=
    (he_mp.setLIntegral_comp_preimage_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun w ↦ ENNReal.ofReal (|(φ' w).det| * g (φ w))) (B ∩ V)).symm
  rw [hpre_eq, hlint₁, himg_pre, hlint₂,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (Fin 2 → ℝ))
      ((hB.inter hV.measurableSet).preimage e.continuous.measurable)
      (fun u hu ↦ (hφ₂_deriv u hu.2).hasFDerivWithinAt)
      (hφ₂_inj.mono (Set.preimage_mono Set.inter_subset_right))]
  refine setLIntegral_congr_fun ((hB.inter hV.measurableSet).preimage e.continuous.measurable)
    fun u _ ↦ ?_
  rw [hdet_eq u, ENNReal.ofReal_mul (abs_nonneg _)]
  simp [φ₂]

end ChangeOfVariables

end Papers.arxiv_2608_01412
