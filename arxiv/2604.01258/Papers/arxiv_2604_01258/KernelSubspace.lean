module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lakhdar Remaki, "RBF Kernel Parameter
   Formula for Data Classification Methods", arXiv:2604.01258 (v1),
   https://arxiv.org/abs/2604.01258. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01258.FeatureGeometry
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# SVM Margin Separation and KOS Centered Kernel Subspace Identities

Formalizes the mathematical properties of the Support Vector Machine (SVM) separating hyperplane
and the Kernel-Based Optimal Subspaces (KOS) centered correlation matrix, projection coordinates,
and subspace distance from Section 2.1 and Section 2.3 of Lakhdar Remaki, *RBF Kernel Parameter
Formula for Data Classification Methods* (`arXiv:2604.01258v1`, `RBF-arxive-v2.tex`).

## Main declarations

* `IsHardMarginSeparator` and `hardMargin_dist_ge`: hard-margin SVM constraints
  $y_i (\langle w, x_i \rangle + b) \ge 1$ imply the minimum inter-class separation
  $\|x_i - x_j\| \ge 2 / \|w\|$ for opposite-label points ($y_i = 1, y_j = -1$).
* `svmPrimalObjective` and `svmPrimalObjective_nonneg`: soft-margin primal objective
  $\frac{1}{2}\|w\|^2 + C \sum_i \xi_i$.
* `centeringMatrix`, `centeringMatrix_transpose`, `centeringMatrix_idem`, and
  `kosCorrelationMatrix`: KOS POD correlation matrix $M_k$ (Equation (7)),
  proved equal to the double-centered matrix $H_N K_k H_N$ for symmetric kernel matrices via
  `kosCorrelationMatrix_eq_centering_mul`, and proved positive semidefinite
  (`kosCorrelationMatrix_posSemidef`) whenever $K_k$ is positive semidefinite.
* `kosCoord`, `kosCoord_eq_sum_centeredCrossVec`, `centeredSelfNormSq`, `kosSubspaceDistSq`,
  `kosSubspaceDistSq_centered_eq_norm_sq`, and `kosSubspaceDistSq_nonneg`: KOS projection
  coordinates $\alpha_i^k$ (Equation (8)), the centered self-norm correction
  $\|\phi(\widehat{X}) - \mu\|^2$ to Equation (10), Pythagorean subspace-distance identity, and
  Bessel nonnegativity $\|\phi(\widehat{X}) - \mu\|^2 - \sum_i (\alpha_i^k)^2 \ge 0$.
* `kosSubspaceDistSq_uncentered_neg_counterexample`: explicit 4-point RBF counterexample showing
  that the uncentered Equation (10) expression $K(\widehat{X}, \widehat{X}) - \sum_i (\alpha_i^k)^2$
  can be strictly negative.

## Source correspondence

* `RBF-arxive-v2.tex`, Section 2.1 (Equations (1)–(5)) and Section 2.3 (Equations (7)–(10)).

## Formalization Notes

* Equation (8) (`RBF-arxive-v2.tex`, line 149) writes
  $(\frac{1}{N^2}\sum_{k=1}^N \sum_{j=1}^N K_{l,j})\sum_{k=1}^N V^i_l$, reusing index $k$ and
  leaving $l$ unbound in the double sum; we formalize the corrected double sum over all matrix
  entries $(\frac{1}{N^2}\sum_{r=1}^N \sum_{j=1}^N K_{r,j})\sum_{l=1}^N V^i_l$, matching the
  centered kernel inner product.
* Equations (9)–(10) (`RBF-arxive-v2.tex`, lines 154–160) define
  $\mathrm{dis}(\widehat{Y}, F) = \sqrt{\|\widehat{Y}\|^2 - \sum_{i=1}^N \alpha_i^2}$ with
  $\|\widehat{Y}\|^2 = \phi(\widehat{X})\phi(\widehat{X}) = K(\widehat{X}, \widehat{X})$,
  omitting the class-mean centering on $\widehat{Y} = \phi(\widehat{X}) - \mu$. Using the
  centered norm `centeredSelfNormSq K k kSelf` $= \|\phi(\widehat{X}) - \mu\|^2$ makes
  `kosSubspaceDistSq` equal the true squared distance to the POD subspace and unconditionally
  nonnegative (`kosSubspaceDistSq_nonneg`), whereas the uncentered $K(\widehat{X}, \widehat{X})$
  can yield a negative radicand (`kosSubspaceDistSq_uncentered_neg_counterexample`).
-/

public section

namespace Papers.arxiv_2604_01258

open InnerProductSpace Matrix

section SVMMargin

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Hard-margin SVM separation condition $y_i (\langle w, x_i \rangle + b) \ge 1$ for all $i$
(Section 2.1, Equation (3)). -/
@[expose] def IsHardMarginSeparator (w : H) (b : ℝ) (x : ι → H) (y : ι → ℝ) : Prop :=
  ∀ i : ι, 1 ≤ y i * (⟪w, x i⟫_ℝ + b)

/-- Opposite-label sample points under a hard-margin separator satisfy
$\mathrm{dist}(x_i, x_j) \ge 2 / \|w\|$ when $w \ne 0$. -/
theorem hardMargin_dist_ge {w : H} (hw : w ≠ 0) {b : ℝ} {x : ι → H} {y : ι → ℝ}
    (hsep : IsHardMarginSeparator w b x y) {i j : ι} (hyi : y i = 1) (hyj : y j = -1) :
    2 / ‖w‖ ≤ dist (x i) (x j) := by
  have hi : 1 ≤ ⟪w, x i⟫_ℝ + b := by simpa [hyi] using hsep i
  have hj : 1 ≤ -(⟪w, x j⟫_ℝ + b) := by simpa [hyj] using hsep j
  have hdiff : 2 ≤ ⟪w, x i - x j⟫_ℝ := by
    rw [inner_sub_right]
    linarith
  have hcs : ⟪w, x i - x j⟫_ℝ ≤ ‖w‖ * ‖x i - x j‖ := real_inner_le_norm w (x i - x j)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [dist_eq_norm, div_le_iff₀ hw_pos]
  linarith

/-- Non-vacuity witness for `IsHardMarginSeparator` and `hardMargin_dist_ge` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem hardMargin_witness :
    let w : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => if i = 0 then !₂[1, 0] else !₂[-1, 0]
    let y : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
    w ≠ 0 ∧ IsHardMarginSeparator w 0 x y ∧ 2 / ‖w‖ ≤ dist (x 0) (x 1) := by
  intro w x y
  have hw : w ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp [w] at h0
  have hsep : IsHardMarginSeparator w 0 x y := by
    intro i
    fin_cases i <;>
      · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp [w, x, y, Fin.sum_univ_two]
  exact ⟨hw, hsep, hardMargin_dist_ge hw hsep rfl rfl⟩

/-- Soft-margin SVM primal objective $\frac{1}{2}\|w\|^2 + C \sum_{i} \xi_i$
(Section 2.1, Equation (5)). -/
@[expose] noncomputable def svmPrimalObjective [Fintype ι] (C : ℝ) (w : H) (ξ : ι → ℝ) : ℝ :=
  (1 / 2) * ‖w‖ ^ 2 + C * ∑ i : ι, ξ i

omit [InnerProductSpace ℝ H] in
theorem svmPrimalObjective_nonneg [Fintype ι] {C : ℝ} (hC : 0 ≤ C) (w : H) {ξ : ι → ℝ}
    (hξ : ∀ i, 0 ≤ ξ i) : 0 ≤ svmPrimalObjective C w ξ := by
  rw [svmPrimalObjective]
  have hsum : 0 ≤ ∑ i : ι, ξ i := Finset.sum_nonneg fun i _ => hξ i
  positivity

end SVMMargin

section KOSCenteredKernel

/-- Centering matrix $H_N = I_N - \frac{1}{N} \mathbf{1}\mathbf{1}^T$ on `Fin n`. -/
@[expose] noncomputable def centeringMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (1 / (n : ℝ)) • Matrix.of (fun _ _ => 1)

theorem centeringMatrix_apply (n : ℕ) (i j : Fin n) :
    centeringMatrix n i j = (if i = j then 1 else 0) - 1 / (n : ℝ) := by
  simp [centeringMatrix, Matrix.one_apply]

theorem centeringMatrix_transpose (n : ℕ) :
    (centeringMatrix n)ᵀ = centeringMatrix n := by
  ext i j
  simp only [Matrix.transpose_apply, centeringMatrix_apply, eq_comm]

theorem centeringMatrix_idem {n : ℕ} (hn : 0 < n) :
    centeringMatrix n * centeringMatrix n = centeringMatrix n := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext i j
  rw [Matrix.mul_apply]
  simp only [centeringMatrix_apply, sub_mul, mul_sub, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hn_ne]
  ring

/-- KOS POD correlation matrix $M_k$ (Section 2.3, Equation (7)):
$$M_k(i, j) = K(i, j) - \frac{1}{N}\sum_{r=1}^N (K(i, r) + K(j, r)) +
\frac{1}{N^2}\sum_{r=1}^N \sum_{s=1}^N K(r, s).$$ -/
@[expose] noncomputable def kosCorrelationMatrix {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    K i j - (1 / (n : ℝ)) * ∑ r : Fin n, (K i r + K j r) +
      (1 / ((n : ℝ) ^ 2)) * ∑ r : Fin n, ∑ s : Fin n, K r s

/-- Exact algebraic equivalence $M_k = H_N K H_N$ between the KOS POD correlation matrix and
double centering by $H_N = I_N - \frac{1}{N}\mathbf{1}\mathbf{1}^T$ for any symmetric kernel
matrix $K$. -/
theorem kosCorrelationMatrix_eq_centering_mul {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.IsSymm) :
    kosCorrelationMatrix K = centeringMatrix n * K * centeringMatrix n := by
  ext i j
  rw [kosCorrelationMatrix, Matrix.of_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, centeringMatrix_apply, sub_mul, mul_sub, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib]
  have hsym : ∀ r : Fin n, K r j = K j r := fun r => congrFun (congrFun hK j) r
  simp only [hsym, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

/-- Positive semidefiniteness of the KOS POD correlation matrix $M_k$ for any positive
semidefinite Mercer kernel Gram matrix $K$. -/
theorem kosCorrelationMatrix_posSemidef {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) : (kosCorrelationMatrix K).PosSemidef := by
  rw [kosCorrelationMatrix_eq_centering_mul hK.isHermitian.isSymm]
  simpa [centeringMatrix_transpose] using hK.conjTranspose_mul_mul_same (centeringMatrix n)

/-- KOS feature-subspace projection coordinate $\alpha_i^k$ (Section 2.3, Equation (8)):
$$\alpha_i^k = \frac{1}{\sqrt{\sigma_i}}\left[\sum_{l=1}^N V^i_l k_l -
\frac{1}{N}\sum_{l=1}^N \sum_{j=1}^N V^i_l K_{l,j} -
\left(\frac{1}{N}\sum_{j=1}^N k_j\right)\sum_{l=1}^N V^i_l +
\left(\frac{1}{N^2}\sum_{r=1}^N \sum_{j=1}^N K_{r,j}\right)\sum_{l=1}^N V^i_l\right].$$ -/
@[expose] noncomputable def kosCoord {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n → ℝ) (v : Fin n → ℝ) (σ : ℝ) : ℝ :=
  (1 / Real.sqrt σ) *
    (∑ l : Fin n, v l * k l -
      (1 / (n : ℝ)) * ∑ l : Fin n, ∑ j : Fin n, v l * K l j -
      ((1 / (n : ℝ)) * ∑ j : Fin n, k j) * ∑ l : Fin n, v l +
      ((1 / ((n : ℝ) ^ 2)) * ∑ r : Fin n, ∑ j : Fin n, K r j) * ∑ l : Fin n, v l)

/-- Centered kernel cross-vector $c_{\widehat{X}} = H_N (k_{\widehat{X}} - \bar{K})$ whose
$l$-th entry is $k_l - \frac{1}{N}\sum_j K_{l,j} - \frac{1}{N}\sum_j k_j +
\frac{1}{N^2}\sum_{r,j} K_{r,j}$. -/
@[expose] noncomputable def centeredCrossVec {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n → ℝ) : Fin n → ℝ :=
  fun l =>
    k l - (1 / (n : ℝ)) * ∑ j : Fin n, K l j -
      (1 / (n : ℝ)) * ∑ j : Fin n, k j +
      (1 / ((n : ℝ) ^ 2)) * ∑ r : Fin n, ∑ j : Fin n, K r j

/-- Centered squared self-norm of an unseen sample $\widehat{X}$ with respect to the class
feature-space sample mean $\mu = \frac{1}{N}\sum_{l=1}^N \phi(X_l)$ (repaired Equation (10)):
$$\|\phi(\widehat{X}) - \mu\|^2 = K(\widehat{X}, \widehat{X}) -
\frac{2}{N}\sum_{j=1}^N K(X_j, \widehat{X}) +
\frac{1}{N^2}\sum_{r=1}^N \sum_{j=1}^N K_{r,j}.$$ -/
@[expose] noncomputable def centeredSelfNormSq {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n → ℝ) (kSelf : ℝ) : ℝ :=
  kSelf - (2 / (n : ℝ)) * ∑ j : Fin n, k j +
    (1 / ((n : ℝ) ^ 2)) * ∑ r : Fin n, ∑ j : Fin n, K r j

/-- Equivalence of `kosCoord` with the Euclidean inner product
$\sigma^{-1/2} \sum_{l=1}^N v_l (c_{\widehat{X}})_l$. -/
theorem kosCoord_eq_sum_centeredCrossVec {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n → ℝ) (v : Fin n → ℝ) (σ : ℝ) :
    kosCoord K k v σ = (1 / Real.sqrt σ) * ∑ l : Fin n, v l * centeredCrossVec K k l := by
  simp only [kosCoord, centeredCrossVec, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_assoc, mul_left_comm, mul_comm]

/-- When $v$ is an eigenvector of $M_k = H_N K H_N$ for a symmetric kernel $K$ with nonzero
eigenvalue $\sigma \ne 0$, `kosCoord` depends only on the centered vector $H_N c_{\widehat{X}}$. -/
theorem kosCoord_eq_centering_mulVec {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm)
    {v : Fin n → ℝ} {σ : ℝ} (hσ : σ ≠ 0)
    (heig : (kosCorrelationMatrix K).mulVec v = σ • v) (k : Fin n → ℝ) :
    kosCoord K k v σ =
      (1 / Real.sqrt σ) *
        ∑ l : Fin n, v l * ((centeringMatrix n).mulVec (centeredCrossVec K k) l) := by
  rw [kosCoord_eq_sum_centeredCrossVec]
  congr 1
  have hv_in_range : (centeringMatrix n).mulVec v = v := by
    have h1 : (centeringMatrix n * kosCorrelationMatrix K).mulVec v =
        (centeringMatrix n).mulVec (σ • v) := by rw [← Matrix.mulVec_mulVec, heig]
    have h2 : centeringMatrix n * kosCorrelationMatrix K = kosCorrelationMatrix K := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · ext i
        exact Fin.elim0 i
      · rw [kosCorrelationMatrix_eq_centering_mul hK, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          centeringMatrix_idem hn]
    rw [h2, heig, Matrix.mulVec_smul] at h1
    ext l
    have h1l := congrFun h1 l
    simp only [Pi.smul_apply, smul_eq_mul] at h1l
    exact mul_left_cancel₀ hσ h1l.symm
  calc
    ∑ l : Fin n, v l * centeredCrossVec K k l =
        ∑ l : Fin n, (centeringMatrix n).mulVec v l * centeredCrossVec K k l := by
      refine Finset.sum_congr rfl fun l _ => by rw [congrFun hv_in_range l]
    _ = ∑ l : Fin n, v l * (centeringMatrix n).mulVec (centeredCrossVec K k) l := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
      have hsym : centeringMatrix n l r = centeringMatrix n r l := by
        simpa using congrFun (congrFun (centeringMatrix_transpose n) r) l
      rw [hsym]
      ring

/-- Realization of `kosCorrelationMatrix K` as the Gram matrix of centered feature vectors
$\phi_l - \mu$, where $\mu = \frac{1}{N} \sum_{r=1}^N \phi_r$. -/
theorem kosCorrelationMatrix_eq_inner_centered {n : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n → H)
    (hK : ∀ l j : Fin n, K l j = ⟪φ l, φ j⟫_ℝ) (l j : Fin n) :
    let μ : H := (1 / (n : ℝ)) • ∑ r : Fin n, φ r
    kosCorrelationMatrix K l j = ⟪φ l - μ, φ j - μ⟫_ℝ := by
  dsimp only
  rw [kosCorrelationMatrix, Matrix.of_apply]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_sum, sum_inner, ← hK]
  have hsym : ∀ r : Fin n, K r j = K j r := fun r => by
    rw [hK r j, hK j r, real_inner_comm]
  simp only [hsym, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

/-- Realization of `centeredCrossVec K k` as the inner product $\langle \phi_l - \mu,
\phi_{\widehat{X}} - \mu \rangle$. -/
theorem centeredCrossVec_eq_inner_centered {n : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℝ)
    (φ : Fin n → H) (φHat : H) (hK : ∀ l j : Fin n, K l j = ⟪φ l, φ j⟫_ℝ)
    (hk : ∀ l : Fin n, k l = ⟪φ l, φHat⟫_ℝ) (l : Fin n) :
    let μ : H := (1 / (n : ℝ)) • ∑ r : Fin n, φ r
    centeredCrossVec K k l = ⟪φ l - μ, φHat - μ⟫_ℝ := by
  dsimp only
  rw [centeredCrossVec]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_sum, sum_inner, ← hK, ← hk, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

/-- Realization of `centeredSelfNormSq K k kSelf` as $\|\phi_{\widehat{X}} - \mu\|^2$. -/
theorem centeredSelfNormSq_eq_norm_sq {n : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℝ) (kSelf : ℝ)
    (φ : Fin n → H) (φHat : H) (hK : ∀ l j : Fin n, K l j = ⟪φ l, φ j⟫_ℝ)
    (hk : ∀ l : Fin n, k l = ⟪φ l, φHat⟫_ℝ) (hkSelf : kSelf = ‖φHat‖ ^ 2) :
    let μ : H := (1 / (n : ℝ)) • ∑ r : Fin n, φ r
    centeredSelfNormSq K k kSelf = ‖φHat - μ‖ ^ 2 := by
  dsimp only
  rw [centeredSelfNormSq, ← real_inner_self_eq_norm_sq, hkSelf, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_sum, sum_inner]
  have h1 : ∑ r : Fin n, ⟪φHat, φ r⟫_ℝ = ∑ j : Fin n, k j :=
    Finset.sum_congr rfl fun j _ => by rw [real_inner_comm, hk j]
  have h2 : ∑ r : Fin n, ⟪φ r, φHat⟫_ℝ = ∑ j : Fin n, k j :=
    Finset.sum_congr rfl fun j _ => by rw [hk j]
  have h3 : ∑ x : Fin n, ∑ i : Fin n, ⟪φ i, φ x⟫_ℝ = ∑ r : Fin n, ∑ j : Fin n, K r j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by rw [hK r j]
  simp only [h1, h2, ← Finset.mul_sum, h3]
  ring

/-- KOS squared distance expression $\mathrm{selfNormSq} - \sum_{i=1}^m (\alpha_i^k)^2$
(Section 2.3, Equations (9)–(10)). -/
@[expose] noncomputable def kosSubspaceDistSq {m : ℕ} (selfNormSq : ℝ) (α : Fin m → ℝ) : ℝ :=
  selfNormSq - ∑ i : Fin m, α i ^ 2

/-- Pythagorean subspace-distance identity for repaired Equations (9)–(10): when `K`, `k`, and
`kSelf` are realized by feature vectors $\phi_l = \phi(X_l)$ and $\phi_{\widehat{X}} =
\phi(\widehat{X})$ in a real inner product space, and $u_i = \sigma_i^{-1/2} \sum_{l=1}^N
V^i_l (\phi_l - \mu)$ is the orthonormal POD basis associated with orthonormal eigenvectors
$v_i$ of $M_k$ with eigenvalues $\sigma_i > 0$, the centered expression
`kosSubspaceDistSq (centeredSelfNormSq K k kSelf)` equals the squared distance from
$\phi_{\widehat{X}} - \mu$ to $\mathrm{span}\{u_1, \dots, u_m\}$. -/
theorem kosSubspaceDistSq_centered_eq_norm_sq {n m : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℝ) (kSelf : ℝ)
    (φ : Fin n → H) (φHat : H)
    (hK : ∀ l j : Fin n, K l j = ⟪φ l, φ j⟫_ℝ)
    (hk : ∀ l : Fin n, k l = ⟪φ l, φHat⟫_ℝ)
    (hkSelf : kSelf = ‖φHat‖ ^ 2)
    (v : Fin m → EuclideanSpace ℝ (Fin n)) (hv : Orthonormal ℝ v)
    (σ : Fin m → ℝ) (hσ : ∀ i, 0 < σ i)
    (heig : ∀ i, (kosCorrelationMatrix K).mulVec (v i) = σ i • (v i)) :
    let μ : H := (1 / (n : ℝ)) • ∑ r : Fin n, φ r
    let u : Fin m → H := fun i => (1 / Real.sqrt (σ i)) • ∑ l : Fin n, v i l • (φ l - μ)
    kosSubspaceDistSq (centeredSelfNormSq K k kSelf) (fun i => kosCoord K k (v i) (σ i)) =
      ‖(φHat - μ) - ∑ i : Fin m, ⟪u i, φHat - μ⟫_ℝ • u i‖ ^ 2 := by
  dsimp only
  set μ : H := (1 / (n : ℝ)) • ∑ r : Fin n, φ r
  set φCent : Fin n → H := fun l => φ l - μ
  set φHatCent : H := φHat - μ
  set u : Fin m → H := fun i => (1 / Real.sqrt (σ i)) • ∑ l : Fin n, v i l • φCent l
  set p : H := ∑ i : Fin m, ⟪u i, φHatCent⟫_ℝ • u i
  have hM : ∀ l j : Fin n, kosCorrelationMatrix K l j = ⟪φCent l, φCent j⟫_ℝ :=
    kosCorrelationMatrix_eq_inner_centered K φ hK
  have hc : ∀ l : Fin n, centeredCrossVec K k l = ⟪φCent l, φHatCent⟫_ℝ :=
    centeredCrossVec_eq_inner_centered K k φ φHat hK hk
  have hu_ortho : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro i j
    have h_inner : ⟪u i, u j⟫_ℝ =
        (1 / Real.sqrt (σ i)) * (1 / Real.sqrt (σ j)) *
          ∑ l : Fin n, v i l * ((kosCorrelationMatrix K).mulVec (v j) l) := by
      simp only [u, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum,
        hM, Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
      rw [real_inner_comm]
      ring
    rw [h_inner, heig j]
    simp only [Pi.smul_apply, smul_eq_mul]
    have h_sum_v : ∑ l : Fin n, v i l * (σ j * v j l) = σ j * ⟪v i, v j⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [h_sum_v, orthonormal_iff_ite.mp hv i j]
    split_ifs with hij
    · subst hij
      have hsq : Real.sqrt (σ i) ^ 2 = σ i := Real.sq_sqrt (hσ i).le
      calc
        1 / Real.sqrt (σ i) * (1 / Real.sqrt (σ i)) * (σ i * 1) =
            σ i / Real.sqrt (σ i) ^ 2 := by ring
        _ = 1 := by rw [hsq, div_self (hσ i).ne']
    · ring
  have h_coeff : ∀ i : Fin m, kosCoord K k (v i) (σ i) = ⟪u i, φHatCent⟫_ℝ := by
    intro i
    rw [kosCoord_eq_sum_centeredCrossVec]
    simp only [u, real_inner_smul_left, sum_inner, hc, Finset.mul_sum]
  have h_sq_eq : ∑ i : Fin m, kosCoord K k (v i) (σ i) ^ 2 = ∑ i : Fin m, ⟪u i, φHatCent⟫_ℝ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [h_coeff i]
  have h_proj : ⟪φHatCent, p⟫_ℝ = ∑ i : Fin m, ⟪u i, φHatCent⟫_ℝ ^ 2 := by
    simp only [p, inner_sum, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, sq]
  have h_proj_sq : ‖p‖ ^ 2 = ∑ i : Fin m, ⟪u i, φHatCent⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, inner_sum]
    have h_row : ∑ j : Fin m, ⟪u i, ⟪u j, φHatCent⟫_ℝ • u j⟫_ℝ = ⟪u i, φHatCent⟫_ℝ := by
      simp only [real_inner_smul_right, orthonormal_iff_ite.mp hu_ortho]
      simp
    rw [h_row, sq]
  have h_res_sq : ‖φHatCent - p‖ ^ 2 = ‖φHatCent‖ ^ 2 - ∑ i : Fin m, ⟪u i, φHatCent⟫_ℝ ^ 2 := by
    rw [norm_sub_sq_real, h_proj, h_proj_sq]
    ring
  rw [kosSubspaceDistSq, centeredSelfNormSq_eq_norm_sq K k kSelf φ φHat hK hk hkSelf, h_sq_eq]
  exact h_res_sq.symm

/-- Bessel / Pythagorean nonnegativity of the centered KOS subspace squared distance (repaired
Section 2.3, Equations (9)–(10)): replacing the uncentered $K(\widehat{X}, \widehat{X})$ in
Equation (10) with `centeredSelfNormSq K k kSelf` $= \|\phi(\widehat{X}) - \mu\|^2$ yields
$\sum_{i=1}^m (\alpha_i^k)^2 \le \|\phi(\widehat{X}) - \mu\|^2$ and hence nonnegativity without
additional bounds on $K(\widehat{X}, \widehat{X})$. -/
theorem kosSubspaceDistSq_nonneg {n m : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℝ) (kSelf : ℝ)
    (φ : Fin n → H) (φHat : H)
    (hK : ∀ l j : Fin n, K l j = ⟪φ l, φ j⟫_ℝ)
    (hk : ∀ l : Fin n, k l = ⟪φ l, φHat⟫_ℝ)
    (hkSelf : kSelf = ‖φHat‖ ^ 2)
    (v : Fin m → EuclideanSpace ℝ (Fin n)) (hv : Orthonormal ℝ v)
    (σ : Fin m → ℝ) (hσ : ∀ i, 0 < σ i)
    (heig : ∀ i, (kosCorrelationMatrix K).mulVec (v i) = σ i • (v i)) :
    0 ≤ kosSubspaceDistSq (centeredSelfNormSq K k kSelf) (fun i => kosCoord K k (v i) (σ i)) := by
  rw [kosSubspaceDistSq_centered_eq_norm_sq K k kSelf φ φHat hK hk hkSelf v hv σ hσ heig]
  exact sq_nonneg _

end KOSCenteredKernel

section CounterexampleAndWitness

/-- Four distinct sample points in $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`): a tight cluster
of three equidistant points near the origin and one distant point $(10, 10, 10)$. -/
@[expose] noncomputable def kosWitnessPoints : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => !₂[1 / 10, 0, 0]
  | 1 => !₂[0, 1 / 10, 0]
  | 2 => !₂[0, 0, 1 / 10]
  | 3 => !₂[10, 10, 10]

theorem kosWitnessPoints_pairwise_ne :
    Pairwise (fun i j : Fin 4 => kosWitnessPoints i ≠ kosWitnessPoints j) := by
  intro i j hij h
  have h0 : kosWitnessPoints i 0 = kosWitnessPoints j 0 := congrArg (fun v => v 0) h
  have h1 : kosWitnessPoints i 1 = kosWitnessPoints j 1 := congrArg (fun v => v 1) h
  fin_cases i <;> fin_cases j <;> simp [kosWitnessPoints] at hij h0 h1

/-- Off-diagonal RBF kernel entry $\exp(-1/50)$ between distinct cluster points in
`kosWitnessPoints`. -/
@[expose] noncomputable def kosWitnessKernelValA : ℝ := Real.exp (-(1 / 50 : ℝ))

/-- Off-diagonal RBF kernel entry $\exp(-29801/100)$ between a cluster point and the distant
point $(10, 10, 10)$ in `kosWitnessPoints`. -/
@[expose] noncomputable def kosWitnessKernelValB : ℝ := Real.exp (-(29801 / 100 : ℝ))

private theorem kosWitnessKernelValA_bounds :
    (49 / 50 : ℝ) ≤ kosWitnessKernelValA ∧ kosWitnessKernelValA < 1 := by
  constructor
  · have h := Real.add_one_le_exp (-(1 / 50 : ℝ))
    rw [kosWitnessKernelValA]
    linarith
  · rw [kosWitnessKernelValA, Real.exp_lt_one_iff]
    norm_num

private theorem kosWitnessKernelValB_bounds :
    0 < kosWitnessKernelValB ∧ kosWitnessKernelValB ≤ 1 / 299 := by
  constructor
  · exact Real.exp_pos _
  · have h1 : (299 : ℝ) ≤ Real.exp (29801 / 100 : ℝ) := by
      have h := Real.add_one_le_exp (29801 / 100 : ℝ)
      linarith
    rw [kosWitnessKernelValB, Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr h1

private theorem rbfKernel_kosWitnessPoints (l j : Fin 4) :
    rbfKernel 1 (kosWitnessPoints l) (kosWitnessPoints j) =
      if l = j then 1
      else if l = 3 ∨ j = 3 then kosWitnessKernelValB
      else kosWitnessKernelValA := by
  fin_cases l <;> fin_cases j <;>
    simp [rbfKernel_def, kosWitnessPoints, kosWitnessKernelValA, kosWitnessKernelValB,
      EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq] <;>
    norm_num

/-- Orthonormal eigenvectors of the centered POD correlation matrix for `kosWitnessPoints`
spanning its nonzero eigenspace. -/
@[expose] noncomputable def kosWitnessEigvecs (i : Fin 3) : EuclideanSpace ℝ (Fin 4) :=
  if i = 0 then (1 / Real.sqrt 12) • !₂[-1, -1, -1, 3]
  else if i = 1 then (1 / Real.sqrt 2) • !₂[1, -1, 0, 0]
  else (1 / Real.sqrt 6) • !₂[1, 1, -2, 0]

/-- Corresponding positive eigenvalues of `kosCorrelationMatrix K` on `kosWitnessPoints`. -/
@[expose] noncomputable def kosWitnessEigvals (i : Fin 3) : ℝ :=
  if i = 0 then (1 / 2) * (2 + kosWitnessKernelValA - 3 * kosWitnessKernelValB)
  else 1 - kosWitnessKernelValA

theorem kosWitnessEigvecs_orthonormal : Orthonormal ℝ kosWitnessEigvecs := by
  have hs12 : (Real.sqrt 12)⁻¹ ^ 2 = 1 / 12 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hs2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hs6 : (Real.sqrt 6)⁻¹ ^ 2 = 1 / 6 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  rw [orthonormal_iff_ite]
  intro i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [kosWitnessEigvecs]
  · ring_nf; rw [hs12]; norm_num
  · ring
  · ring_nf; rw [hs2]; norm_num
  · ring
  · ring_nf; rw [hs6]; norm_num

theorem kosWitnessEigvals_pos (i : Fin 3) : 0 < kosWitnessEigvals i := by
  have ha := kosWitnessKernelValA_bounds
  have hb := kosWitnessKernelValB_bounds
  fin_cases i <;> simp [kosWitnessEigvals] <;> linarith

/-- $4 \times 4$ RBF kernel Gram matrix ($\gamma = 1$) on `kosWitnessPoints`. -/
@[expose] noncomputable def kosWitnessKernelMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun l j => rbfKernel 1 (kosWitnessPoints l) (kosWitnessPoints j)

/-- Explicit 4-point RBF counterexample showing that Equations (9)–(10) (`RBF-arxive-v2.tex`,
lines 154–160) can fail nonnegativity without centering $\widehat{Y} = \phi(\widehat{X}) - \mu$:
for `kosWitnessPoints` in $\mathbb{R}^3$ with $\gamma = 1$, $\widehat{X} = X_3 = (10, 10, 10)$,
and the complete orthonormal eigenbasis of positive-eigenvalue eigenvectors of $M_k$,
$K(\widehat{X}, \widehat{X}) - \sum_{i=1}^3 (\alpha_i^k)^2 < 0$. -/
theorem kosSubspaceDistSq_uncentered_neg_counterexample :
    kosWitnessKernelMatrix.PosSemidef ∧
      Orthonormal ℝ kosWitnessEigvecs ∧
      (∀ i, 0 < kosWitnessEigvals i) ∧
      (∀ i, (kosCorrelationMatrix kosWitnessKernelMatrix).mulVec (kosWitnessEigvecs i) =
        kosWitnessEigvals i • (kosWitnessEigvecs i)) ∧
      kosSubspaceDistSq (rbfKernel 1 (kosWitnessPoints 3) (kosWitnessPoints 3))
        (fun i => kosCoord kosWitnessKernelMatrix
          (fun l => rbfKernel 1 (kosWitnessPoints l) (kosWitnessPoints 3))
          (kosWitnessEigvecs i) (kosWitnessEigvals i)) < 0 := by
  set K : Matrix (Fin 4) (Fin 4) ℝ := kosWitnessKernelMatrix
  set k : Fin 4 → ℝ := fun l => rbfKernel 1 (kosWitnessPoints l) (kosWitnessPoints 3)
  set kSelf : ℝ := rbfKernel 1 (kosWitnessPoints 3) (kosWitnessPoints 3)
  have ha := kosWitnessKernelValA_bounds
  have hb := kosWitnessKernelValB_bounds
  have hK_entry : ∀ l j : Fin 4, K l j =
      if l = j then 1
      else if l = 3 ∨ j = 3 then kosWitnessKernelValB
      else kosWitnessKernelValA := fun l j => by
    simp only [K, kosWitnessKernelMatrix, Matrix.of_apply]
    exact rbfKernel_kosWitnessPoints l j
  have hk_entry : ∀ l : Fin 4, k l = if l = 3 then 1 else kosWitnessKernelValB := fun l => by
    simp only [k, rbfKernel_kosWitnessPoints]
    fin_cases l <;> simp
  have hkSelf_eq : kSelf = 1 := rbfKernel_self 1 (kosWitnessPoints 3)
  have hK_psd : K.PosSemidef := by
    have hsym : K.IsHermitian := by
      ext l j
      simp [K, kosWitnessKernelMatrix, rbfKernel_symm]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hsym, fun x => ?_⟩
    have hpos : 0 < 1 + 2 * kosWitnessKernelValA := by linarith
    have hne : 3 * (1 + 2 * kosWitnessKernelValA) ≠ 0 := by linarith
    have hne2 : 1 + 2 * kosWitnessKernelValA ≠ 0 := hpos.ne'
    have hdot : star x ⬝ᵥ K.mulVec x =
        ((1 - kosWitnessKernelValA) / 3) *
            ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 0 - x 2) ^ 2) +
          ((1 + 2 * kosWitnessKernelValA) * (x 0 + x 1 + x 2) +
            3 * kosWitnessKernelValB * x 3) ^ 2 / (3 * (1 + 2 * kosWitnessKernelValA)) +
          (1 - 3 * kosWitnessKernelValB ^ 2 / (1 + 2 * kosWitnessKernelValA)) * x 3 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_four, hK_entry,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, or_true, or_false]
      apply mul_left_cancel₀ hne
      field_simp [hne, hne2]
      ring
    rw [hdot]
    have hc1 : 0 ≤ (1 - kosWitnessKernelValA) / 3 := by linarith
    have hc3 : 0 ≤ 1 - 3 * kosWitnessKernelValB ^ 2 / (1 + 2 * kosWitnessKernelValA) := by
      have hb_sq : 3 * kosWitnessKernelValB ^ 2 ≤ 3 * (1 / 299) ^ 2 := by nlinarith
      have hdiv : 3 * kosWitnessKernelValB ^ 2 / (1 + 2 * kosWitnessKernelValA) ≤ 1 := by
        rw [div_le_one hpos]
        linarith
      linarith
    positivity
  have heig : ∀ i : Fin 3, (kosCorrelationMatrix K).mulVec (kosWitnessEigvecs i) =
      kosWitnessEigvals i • (kosWitnessEigvecs i) := by
    intro i
    ext l
    fin_cases i <;> fin_cases l <;>
      simp [Matrix.mulVec, dotProduct, kosCorrelationMatrix, kosWitnessEigvecs,
        kosWitnessEigvals, Fin.sum_univ_four, hK_entry] <;>
      ring
  have hcoord0 : kosCoord K k (kosWitnessEigvecs 0) (kosWitnessEigvals 0) ^ 2 =
      (3 / 8 : ℝ) * (2 + kosWitnessKernelValA - 3 * kosWitnessKernelValB) := by
    have hval : kosWitnessEigvals 0 =
        (1 / 2 : ℝ) * (2 + kosWitnessKernelValA - 3 * kosWitnessKernelValB) := by
      simp [kosWitnessEigvals]
    have hc : kosCoord K k (kosWitnessEigvecs 0) (kosWitnessEigvals 0) =
        (3 / Real.sqrt 12) * Real.sqrt (kosWitnessEigvals 0) := by
      rw [kosCoord]
      simp only [Nat.cast_ofNat]
      have hbody :
          (∑ l : Fin 4, kosWitnessEigvecs 0 l * k l -
            (1 / (4 : ℝ)) * ∑ l : Fin 4, ∑ j : Fin 4, kosWitnessEigvecs 0 l * K l j -
            ((1 / (4 : ℝ)) * ∑ j : Fin 4, k j) * ∑ l : Fin 4, kosWitnessEigvecs 0 l +
            ((1 / ((4 : ℝ) ^ 2)) * ∑ r : Fin 4, ∑ j : Fin 4, K r j) *
              ∑ l : Fin 4, kosWitnessEigvecs 0 l) =
          (3 / Real.sqrt 12) * kosWitnessEigvals 0 := by
        simp [kosWitnessEigvecs, Fin.sum_univ_four, hk_entry, hK_entry, hval]
        ring
      rw [hbody]
      calc
        1 / Real.sqrt (kosWitnessEigvals 0) * ((3 / Real.sqrt 12) * kosWitnessEigvals 0) =
            (3 / Real.sqrt 12) * (kosWitnessEigvals 0 / Real.sqrt (kosWitnessEigvals 0)) := by ring
        _ = (3 / Real.sqrt 12) * Real.sqrt (kosWitnessEigvals 0) := by rw [Real.div_sqrt]
    rw [hc, mul_pow, div_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (kosWitnessEigvals_pos 0).le, hval]
    ring
  have hcoord1 : kosCoord K k (kosWitnessEigvecs 1) (kosWitnessEigvals 1) = 0 := by
    rw [kosCoord]
    have h0 :
        (∑ l : Fin 4, kosWitnessEigvecs 1 l * k l -
          (1 / (4 : ℝ)) * ∑ l : Fin 4, ∑ j : Fin 4, kosWitnessEigvecs 1 l * K l j -
          ((1 / (4 : ℝ)) * ∑ j : Fin 4, k j) * ∑ l : Fin 4, kosWitnessEigvecs 1 l +
          ((1 / ((4 : ℝ) ^ 2)) * ∑ r : Fin 4, ∑ j : Fin 4, K r j) *
            ∑ l : Fin 4, kosWitnessEigvecs 1 l) = 0 := by
      simp [kosWitnessEigvecs, Fin.sum_univ_four, hk_entry, hK_entry]
      ring
    simp only [Nat.cast_ofNat, h0, mul_zero]
  have hcoord2 : kosCoord K k (kosWitnessEigvecs 2) (kosWitnessEigvals 2) = 0 := by
    rw [kosCoord]
    have h0 :
        (∑ l : Fin 4, kosWitnessEigvecs 2 l * k l -
          (1 / (4 : ℝ)) * ∑ l : Fin 4, ∑ j : Fin 4, kosWitnessEigvecs 2 l * K l j -
          ((1 / (4 : ℝ)) * ∑ j : Fin 4, k j) * ∑ l : Fin 4, kosWitnessEigvecs 2 l +
          ((1 / ((4 : ℝ) ^ 2)) * ∑ r : Fin 4, ∑ j : Fin 4, K r j) *
            ∑ l : Fin 4, kosWitnessEigvecs 2 l) = 0 := by
      simp [kosWitnessEigvecs, Fin.sum_univ_four, hk_entry, hK_entry]
      ring
    simp only [Nat.cast_ofNat, h0, mul_zero]
  refine ⟨hK_psd, kosWitnessEigvecs_orthonormal, kosWitnessEigvals_pos, heig, ?_⟩
  rw [kosSubspaceDistSq, hkSelf_eq, Fin.sum_univ_three, hcoord0, hcoord1, hcoord2]
  norm_num
  linarith [ha.1, hb.2]

/-- Joint non-vacuity witness for `kosSubspaceDistSq_nonneg` using the explicit feature
realization of the 4-point RBF kernel matrix on `kosWitnessPoints`. -/
theorem kosSubspaceDistSq_nonneg_witness :
    ∃ (φ : Fin 4 → EuclideanSpace ℝ (Fin 4)),
      (∀ l j : Fin 4, kosWitnessKernelMatrix l j = ⟪φ l, φ j⟫_ℝ) ∧
      (∀ l : Fin 4, rbfKernel 1 (kosWitnessPoints l) (kosWitnessPoints 3) = ⟪φ l, φ 3⟫_ℝ) ∧
      rbfKernel 1 (kosWitnessPoints 3) (kosWitnessPoints 3) = ‖φ 3‖ ^ 2 ∧
      0 ≤ kosSubspaceDistSq
        (centeredSelfNormSq kosWitnessKernelMatrix
          (fun l => rbfKernel 1 (kosWitnessPoints l) (kosWitnessPoints 3))
          (rbfKernel 1 (kosWitnessPoints 3) (kosWitnessPoints 3)))
        (fun i => kosCoord kosWitnessKernelMatrix
          (fun l => rbfKernel 1 (kosWitnessPoints l) (kosWitnessPoints 3))
          (kosWitnessEigvecs i) (kosWitnessEigvals i)) := by
  set a := kosWitnessKernelValA
  set b := kosWitnessKernelValB
  have ha := kosWitnessKernelValA_bounds
  have hb := kosWitnessKernelValB_bounds
  have hc1_nonneg : 0 ≤ (1 - a) / 2 := by linarith
  have hc2_nonneg : 0 ≤ (1 - a) / 6 := by linarith
  have hc3_nonneg : 0 ≤ (1 + 2 * a) / 3 := by linarith
  have hc4_nonneg : 0 ≤ 1 - 3 * b ^ 2 / (1 + 2 * a) := by
    have hb_sq : 3 * b ^ 2 ≤ 3 * (1 / 299) ^ 2 := by nlinarith
    have hdiv : 3 * b ^ 2 / (1 + 2 * a) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  let s1 := Real.sqrt ((1 - a) / 2)
  let s2 := Real.sqrt ((1 - a) / 6)
  let s3 := Real.sqrt ((1 + 2 * a) / 3)
  let s4 := Real.sqrt (1 - 3 * b ^ 2 / (1 + 2 * a))
  let φ : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i =>
    if i = 0 then !₂[s1, s2, s3, 0]
    else if i = 1 then !₂[-s1, s2, s3, 0]
    else if i = 2 then !₂[0, -2 * s2, s3, 0]
    else !₂[0, 0, s3 * (3 * b / (1 + 2 * a)), s4]
  have hφ : ∀ l j : Fin 4,
      rbfKernel 1 (kosWitnessPoints l) (kosWitnessPoints j) = ⟪φ l, φ j⟫_ℝ := by
    have hs1 : s1 ^ 2 = (1 - a) / 2 := Real.sq_sqrt hc1_nonneg
    have hs2 : s2 ^ 2 = (1 - a) / 6 := Real.sq_sqrt hc2_nonneg
    have hs3 : s3 ^ 2 = (1 + 2 * a) / 3 := Real.sq_sqrt hc3_nonneg
    have hs4 : s4 ^ 2 = 1 - 3 * b ^ 2 / (1 + 2 * a) := Real.sq_sqrt hc4_nonneg
    have hpos : 1 + 2 * a ≠ 0 := by linarith
    intro l j
    rw [rbfKernel_kosWitnessPoints, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_four]
    fin_cases l <;> fin_cases j <;>
      simp [φ]
    · nlinarith [hs1, hs2, hs3]
    · nlinarith [hs1, hs2, hs3]
    · nlinarith [hs1, hs2, hs3]
    · ring_nf; rw [hs3]; field_simp [hpos]; rfl
    · nlinarith [hs1, hs2, hs3]
    · nlinarith [hs1, hs2, hs3]
    · nlinarith [hs1, hs2, hs3]
    · ring_nf; rw [hs3]; field_simp [hpos]; rfl
    · nlinarith [hs1, hs2, hs3]
    · nlinarith [hs1, hs2, hs3]
    · nlinarith [hs1, hs2, hs3]
    · ring_nf; rw [hs3]; field_simp [hpos]; rfl
    · ring_nf; rw [hs3]; field_simp [hpos]; rfl
    · ring_nf; rw [hs3]; field_simp [hpos]; rfl
    · ring_nf; rw [hs3]; field_simp [hpos]; rfl
    · ring_nf; rw [hs3, hs4]; field_simp [hpos]; ring
  have hK : ∀ l j : Fin 4, kosWitnessKernelMatrix l j = ⟪φ l, φ j⟫_ℝ := fun l j => by
    simpa [kosWitnessKernelMatrix] using hφ l j
  have hk : ∀ l : Fin 4,
      rbfKernel 1 (kosWitnessPoints l) (kosWitnessPoints 3) = ⟪φ l, φ 3⟫_ℝ := fun l => hφ l 3
  have hkSelf : rbfKernel 1 (kosWitnessPoints 3) (kosWitnessPoints 3) = ‖φ 3‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← hφ 3 3, rbfKernel_self]
  have ⟨_, _, _, heig, _⟩ := kosSubspaceDistSq_uncentered_neg_counterexample
  exact ⟨φ, hK, hk, hkSelf, kosSubspaceDistSq_nonneg _ _ _ φ (φ 3) hK hk hkSelf
    kosWitnessEigvecs kosWitnessEigvecs_orthonormal kosWitnessEigvals kosWitnessEigvals_pos heig⟩

end CounterexampleAndWitness

end Papers.arxiv_2604_01258
