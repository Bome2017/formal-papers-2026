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
* `kosCoord`, `kosCoord_eq_sum_centeredCrossVec`, `kosSubspaceDistSq`, and
  `kosSubspaceDistSq_nonneg`: KOS projection coordinates $\alpha_i^k$ (Equation (8)) and Bessel
  nonnegativity
  $K(\widehat{X}, \widehat{X}) - \sum_i (\alpha_i^k)^2 \ge 0$ (Equations (9)–(10)) for
  orthonormal eigenvectors of $M_k$ on a positive semidefinite Mercer kernel.

## Source correspondence

* `RBF-arxive-v2.tex`, Section 2.1 (Equations (1)–(5)) and Section 2.3 (Equations (7)–(10)).

## Formalization Notes

* Equation (8) (`\label{coord-cent}`, line 149) writes
  $(\frac{1}{N^2}\sum_{k=1}^N \sum_{j=1}^N K_{l,j})\sum_{k=1}^N V^i_l$, reusing index $k$ and
  leaving $l$ unbound in the double sum; we formalize the corrected double sum over all matrix
  entries $(\frac{1}{N^2}\sum_{r=1}^N \sum_{j=1}^N K_{r,j})\sum_{l=1}^N V^i_l$, matching the
  centered kernel inner product.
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

/-- KOS squared distance from an unseen sample $\widehat{X}$ to a class POD subspace
(Section 2.3, Equations (9)–(10)):
$$\mathrm{dis}(\widehat{Y}, F)^2 = K(\widehat{X}, \widehat{X}) - \sum_{i=1}^m (\alpha_i^k)^2.$$ -/
@[expose] noncomputable def kosSubspaceDistSq {m : ℕ} (kSelf : ℝ) (α : Fin m → ℝ) : ℝ :=
  kSelf - ∑ i : Fin m, α i ^ 2

/-- Bessel / Schur-complement nonnegativity of `kosSubspaceDistSq`: if $M_k$ and $c_{\widehat{X}}$
are realized by centered feature vectors $\tilde{\phi}_l$ and $\tilde{\phi}_{\widehat{X}}$ in a
real inner product space with $\|\tilde{\phi}_{\widehat{X}}\|^2 \le K(\widehat{X}, \widehat{X})$
and $M_k(l, j) = \langle \tilde{\phi}_l, \tilde{\phi}_j \rangle$,
$(c_{\widehat{X}})_l = \langle \tilde{\phi}_l, \tilde{\phi}_{\widehat{X}} \rangle$, then for any
orthonormal family $\{v_i\}_{i=1}^m$ of eigenvectors of $M_k$ with eigenvalues $\sigma_i > 0$,
$$\sum_{i=1}^m (\alpha_i^k)^2 \le K(\widehat{X}, \widehat{X}), \qquad
\mathrm{dis}(\widehat{Y}, F)^2 \ge 0.$$ -/
theorem kosSubspaceDistSq_nonneg {n m : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℝ) (kSelf : ℝ)
    (φ : Fin n → H) (φHat : H)
    (hM : ∀ l j : Fin n, kosCorrelationMatrix K l j = ⟪φ l, φ j⟫_ℝ)
    (hc : ∀ l : Fin n, centeredCrossVec K k l = ⟪φ l, φHat⟫_ℝ)
    (hSelf : ‖φHat‖ ^ 2 ≤ kSelf)
    (v : Fin m → EuclideanSpace ℝ (Fin n)) (hv : Orthonormal ℝ v)
    (σ : Fin m → ℝ) (hσ : ∀ i, 0 < σ i)
    (heig : ∀ i, (kosCorrelationMatrix K).mulVec (v i) = σ i • (v i)) :
    0 ≤ kosSubspaceDistSq kSelf (fun i => kosCoord K k (v i) (σ i)) := by
  let u : Fin m → H := fun i => (1 / Real.sqrt (σ i)) • ∑ l : Fin n, v i l • φ l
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
  have h_coeff : ∀ i : Fin m, kosCoord K k (v i) (σ i) = ⟪u i, φHat⟫_ℝ := by
    intro i
    rw [kosCoord_eq_sum_centeredCrossVec]
    simp only [u, real_inner_smul_left, sum_inner, hc, Finset.mul_sum]
  have h_bessel : ∑ i : Fin m, ⟪u i, φHat⟫_ℝ ^ 2 ≤ ‖φHat‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using hu_ortho.sum_inner_products_le (s := Finset.univ) φHat
  rw [kosSubspaceDistSq]
  have h_sq_eq : ∑ i : Fin m, kosCoord K k (v i) (σ i) ^ 2 = ∑ i : Fin m, ⟪u i, φHat⟫_ℝ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [h_coeff i]
  linarith

end KOSCenteredKernel

end Papers.arxiv_2604_01258
