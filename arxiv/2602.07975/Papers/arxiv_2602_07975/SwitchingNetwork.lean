module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhan Chen, Tao Liu, Jie Huang,
   "Leader-following Consensus over Jointly Connected Switching Networks is Achievable for
   Exponentially Unstable Linear Systems", arXiv:2602.07975 (v1), https://arxiv.org/abs/2602.07975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2602_07975.Defs
public import Papers.arxiv_2602_07975.LaplacianSpectrum

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Spectral Kernel Projections, Contraction Products, and Switching Witnesses

This module establishes the spectral kernel projection calculus, Hurwitz stability of summed
leader-follower matrices, Jadbabaie–Lin–Morse contraction of orthogonal projection products, and
explicit switching-network witnesses under standard Lean axioms (`arXiv:2602.07975v1`):

1. **Ordered spectral decomposition**: `specOrderEquiv`, `ascEigenvalue`, `monotone_ascEigenvalue`,
   `zero_le_ascEigenvalue`, `ascEigenvector`, `nullityH`, `eigenvectorQ`, `eigenvectorGamma`,
   `orthProjKer`, `posEigenDiag`, completeness $P + \Gamma \Gamma^\top = I_N$, spectral
   decomposition $\Gamma \Lambda \Gamma^\top = \mathcal{H}$, cross-orthogonality $Q^\top \Gamma = 0$
   and $P \Gamma = 0$, uniqueness of `orthProjKer`, and $\Lambda_{bb} \ge \lambda_H$.
2. **Joint-connectivity contraction**: `kernelProjSeq`, `kernelProjProd`, `sum_H_ker_eq_bot`,
   `neg_sum_H_isHurwitzStable`, `opNorm_leftProd_orthProj_lt_one`, `lemma_1_connect_graph_sharp`,
   `lemma_1_connect_graph`, `corollary_1_connect_graph`, and
   `remark_3_static_graph_posDef_and_proj_zero`.
3. **Counterexample and scaled witness**: `errata_lemma_1_static_delta_max_eq_zero` and
   `twoFollowerScaledSignal` / `twoFollowerScaledSignal_contraction_le_three_fourths`.

## Source correspondence

- `Leader_Following_Consensus_Unstable_A_ArXiv_0319.tex`
  (`arXiv:2602.07975v1`): Section III,
  Section IV & Appendix B.

## Formalization notes

- In Section III (Lemma 1, Eq. (16)), the proof defines
  $\delta := \max_{k \ge 0} \|\prod_{r=j_k}^{j_{k+1}-1} P_{\sigma(t_r)}\|$ and asserts
  $0 < \delta < 1$. On a static connected 2-follower graph (`N = 2, n₀ = 1`), all standing
  assumptions hold while $P_{\sigma(t_r)} = 0$ and the exact maximum equals $0$
  (`errata_lemma_1_static_delta_max_eq_zero`), at which $\ln \delta$ in Eq. (17)
  is undefined. Both $0 \le \delta_{\max} < 1$ (`lemma_1_connect_graph_sharp`) and
  $\exists \delta \in (0, 1)$ (`lemma_1_connect_graph`) are proved here.
-/

public section

open Finset Function Matrix Relation
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2602_07975

/-! ### 1. Ordered Spectral Basis and Kernel Orthogonal Projections -/

section KernelProjections

/-- Index permutation reversing the descending Hermitian eigenvalue index into ascending order. -/
noncomputable def specOrderEquiv (N : ℕ) : Fin N ≃ Fin N :=
  Fin.revPerm.trans ((finCongr (Fintype.card_fin N).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin _)))

/-- Definitional unfolding of `specOrderEquiv`. -/
theorem specOrderEquiv_def (N : ℕ) : specOrderEquiv N = Fin.revPerm.trans
    ((finCongr (Fintype.card_fin N).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))) := by
  rfl

/-- Ascendingly ordered `k`-th eigenvalue of a real symmetric matrix `H`. -/
noncomputable def ascEigenvalue {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm)
    (k : Fin N) : ℝ := (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues (specOrderEquiv N k)

/-- Definitional unfolding of `ascEigenvalue`. -/
theorem ascEigenvalue_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) (k : Fin N) :
    ascEigenvalue H hH k =
      (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues (specOrderEquiv N k) := by rfl

/-- The ordered eigenvalues `ascEigenvalue H hH` are monotone nondecreasing on `Fin N`. -/
theorem monotone_ascEigenvalue {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) :
    Monotone (ascEigenvalue H hH) := by
  intro k₁ k₂ hk
  let hHerm := Matrix.isHermitian_iff_isSymm.mpr hH
  have heq : ∀ k : Fin N, ascEigenvalue H hH k =
      hHerm.eigenvalues₀ (finCongr (Fintype.card_fin N).symm (Fin.revPerm k)) := fun k ↦ by
    rw [ascEigenvalue_def, Matrix.IsHermitian.eigenvalues, specOrderEquiv_def]
    simp only [Equiv.trans_apply]; congr 1; exact Equiv.symm_apply_apply _ _
  rw [heq k₁, heq k₂]
  apply hHerm.eigenvalues₀_antitone
  simp only [finCongr_apply, Fin.revPerm_apply, Fin.cast_le_cast]; exact Fin.rev_anti hk

/-- Orthonormal `k`-th eigenvector of `H` paired with `ascEigenvalue H hH k`. -/
noncomputable def ascEigenvector {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm)
    (k : Fin N) : EuclideanSpace ℝ (Fin N) :=
  (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvectorBasis (specOrderEquiv N k)

/-- Definitional unfolding of `ascEigenvector`. -/
theorem ascEigenvector_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) (k : Fin N) :
    ascEigenvector H hH k =
      (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvectorBasis (specOrderEquiv N k) := by rfl

private lemma mulVec_ascEigenvector {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm)
    (k : Fin N) :
    H *ᵥ ⇑(ascEigenvector H hH k) = ascEigenvalue H hH k • ⇑(ascEigenvector H hH k) := by
  rw [ascEigenvector_def, ascEigenvalue_def]
  exact (Matrix.isHermitian_iff_isSymm.mpr hH).mulVec_eigenvectorBasis (specOrderEquiv N k)

private lemma inner_ascEigenvector_eq_ite {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (hH : H.IsSymm) (k1 k2 : Fin N) :
    ∑ x : Fin N, ascEigenvector H hH k1 x * ascEigenvector H hH k2 x =
      if k1 = k2 then 1 else 0 := by
  have horth : Orthonormal ℝ (ascEigenvector H hH) := by
    rw [funext (ascEigenvector_def H hH)]
    exact (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvectorBasis.orthonormal.comp _
      (specOrderEquiv N).injective
  rw [show ∑ x : Fin N, ascEigenvector H hH k1 x * ascEigenvector H hH k2 x =
      ⟪ascEigenvector H hH k1, ascEigenvector H hH k2⟫_ℝ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, orthonormal_iff_ite.mp horth]

/-- Every ordered eigenvalue of a positive semidefinite symmetric matrix `H` is nonnegative. -/
theorem zero_le_ascEigenvalue {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsSymm)
    (hpsd : H.PosSemidef) (k : Fin N) : 0 ≤ ascEigenvalue H hH k := by
  let v : Fin N → ℝ := ⇑(ascEigenvector H hH k)
  have hnn := hpsd.dotProduct_mulVec_nonneg v
  rw [star_trivial, mulVec_ascEigenvector H hH k, dotProduct_smul, smul_eq_mul] at hnn
  have hv1 : v ⬝ᵥ v = 1 := by simpa [dotProduct, v] using inner_ascEigenvector_eq_ite H hH k k
  rwa [hv1, mul_one] at hnn

private noncomputable def zeroSpecFinset {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) :
    Finset (Fin N) := @Finset.filter (Fin N) (fun k ↦ ascEigenvalue H hH k = 0)
  (fun _ ↦ Classical.propDecidable _) Finset.univ

private noncomputable def posSpecFinset {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) :
    Finset (Fin N) := @Finset.filter (Fin N) (fun k ↦ ascEigenvalue H hH k ≠ 0)
  (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- The nullity (number of zero eigenvalues) of a real symmetric matrix `H`. -/
noncomputable def nullityH {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) : ℕ :=
  (zeroSpecFinset H hH).card

private lemma card_nonzeroSpec_eq {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) :
    (posSpecFinset H hH).card = N - nullityH H hH := by
  classical
  have hsum := (Finset.univ : Finset (Fin N)).card_filter_add_card_filter_not
    (fun k ↦ ascEigenvalue H hH k = 0)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have h0 : (Finset.univ.filter fun k : Fin N ↦ ascEigenvalue H hH k = 0).card =
      nullityH H hH := by unfold nullityH zeroSpecFinset; congr 2
  have h1 : (Finset.univ.filter fun k : Fin N ↦ ¬ ascEigenvalue H hH k = 0).card =
      (posSpecFinset H hH).card := by unfold posSpecFinset; congr 2
  omega

/-- Order-preserving embedding of `Fin (nullityH H hH)` into the zero-eigenvalue indices. -/
noncomputable def zeroSpecEmb {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) :
    Fin (nullityH H hH) ↪o Fin N := (zeroSpecFinset H hH).orderEmbOfFin rfl

/-- Order-preserving embedding of `Fin (N - nullityH H hH)` into the nonzero-eigenvalue indices. -/
noncomputable def posSpecEmb {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) :
    Fin (N - nullityH H hH) ↪o Fin N :=
  (posSpecFinset H hH).orderEmbOfFin (card_nonzeroSpec_eq H hH)

private lemma mem_zeroSpecEmb {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm)
    (a : Fin (nullityH H hH)) : ascEigenvalue H hH (zeroSpecEmb H hH a) = 0 :=
  (@Finset.mem_filter (Fin N) _ (fun _ ↦ Classical.propDecidable _) Finset.univ _).mp
    (Finset.orderEmbOfFin_mem (zeroSpecFinset H hH) rfl a) |>.2

private lemma mem_posSpecEmb {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm)
    (b : Fin (N - nullityH H hH)) : ascEigenvalue H hH (posSpecEmb H hH b) ≠ 0 :=
  (@Finset.mem_filter (Fin N) _ (fun _ ↦ Classical.propDecidable _) Finset.univ _).mp
    (Finset.orderEmbOfFin_mem (posSpecFinset H hH) (card_nonzeroSpec_eq H hH) b) |>.2

/-- Orthonormal matrix `Q ∈ ℝ^{N × n_j}` whose columns span `ker(H)`. -/
noncomputable def eigenvectorQ {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) :
    Matrix (Fin N) (Fin (nullityH H hH)) ℝ :=
  Matrix.of fun i a ↦ ascEigenvector H hH (zeroSpecEmb H hH a) i

/-- Definitional unfolding of `eigenvectorQ`. -/
theorem eigenvectorQ_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) :
    eigenvectorQ H hH = Matrix.of fun i a ↦ ascEigenvector H hH (zeroSpecEmb H hH a) i := by rfl

/-- Entrywise evaluation of `eigenvectorQ`. -/
@[simp] theorem eigenvectorQ_apply {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm)
    (i : Fin N) (a : Fin (nullityH H hH)) :
    eigenvectorQ H hH i a = ascEigenvector H hH (zeroSpecEmb H hH a) i := by rfl

/-- Orthonormal matrix `Γ ∈ ℝ^{N × (N - n_j)}` whose columns are the nonzero eigenvectors of `H`. -/
noncomputable def eigenvectorGamma {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) :
    Matrix (Fin N) (Fin (N - nullityH H hH)) ℝ :=
  Matrix.of fun i b ↦ ascEigenvector H hH (posSpecEmb H hH b) i

/-- Definitional unfolding of `eigenvectorGamma`. -/
theorem eigenvectorGamma_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) :
    eigenvectorGamma H hH =
      Matrix.of fun i b ↦ ascEigenvector H hH (posSpecEmb H hH b) i := by rfl

/-- Entrywise evaluation of `eigenvectorGamma`. -/
@[simp] theorem eigenvectorGamma_apply {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm)
    (i : Fin N) (b : Fin (N - nullityH H hH)) :
    eigenvectorGamma H hH i b = ascEigenvector H hH (posSpecEmb H hH b) i := by rfl

/-- Orthogonal projection matrix `P = Q Qᵀ ∈ ℝ^{N × N}` onto `ker(H)`. -/
noncomputable def orthProjKer {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) :
    Matrix (Fin N) (Fin N) ℝ := eigenvectorQ H hH * (eigenvectorQ H hH)ᵀ

/-- Definitional unfolding of `orthProjKer`. -/
theorem orthProjKer_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) :
    orthProjKer H hH = eigenvectorQ H hH * (eigenvectorQ H hH)ᵀ := by rfl

/-- Diagonal matrix `Λ` of nonzero eigenvalues of `H`. -/
noncomputable def posEigenDiag {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) :
    Matrix (Fin (N - nullityH H hH)) (Fin (N - nullityH H hH)) ℝ :=
  Matrix.diagonal fun b ↦ ascEigenvalue H hH (posSpecEmb H hH b)

/-- Definitional unfolding of `posEigenDiag`. -/
theorem posEigenDiag_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) :
    posEigenDiag H hH = Matrix.diagonal fun b ↦ ascEigenvalue H hH (posSpecEmb H hH b) := by rfl

/-- Entrywise evaluation of `posEigenDiag`. -/
@[simp] theorem posEigenDiag_apply {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm)
    (b₁ b₂ : Fin (N - nullityH H hH)) : posEigenDiag H hH b₁ b₂ =
      if b₁ = b₂ then ascEigenvalue H hH (posSpecEmb H hH b₁) else 0 := by
  rw [posEigenDiag_def, Matrix.diagonal_apply]

/-- Orthonormality of the columns of `Q`: `Qᵀ * Q = 1`. -/
theorem eigenvectorQ_transpose_mul_self {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) :
    (eigenvectorQ H hH)ᵀ * eigenvectorQ H hH = 1 := by
  ext a1 a2; simp only [Matrix.mul_apply, Matrix.transpose_apply, eigenvectorQ_apply,
    Matrix.one_apply]; rw [inner_ascEigenvector_eq_ite]; simp [(zeroSpecEmb H hH).injective.eq_iff]

/-- Orthonormality of the columns of `Γ`: `Γᵀ * Γ = 1`. -/
theorem eigenvectorGamma_transpose_mul_self {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (hH : H.IsSymm) : (eigenvectorGamma H hH)ᵀ * eigenvectorGamma H hH = 1 := by
  ext b1 b2; simp only [Matrix.mul_apply, Matrix.transpose_apply, eigenvectorGamma_apply,
    Matrix.one_apply]; rw [inner_ascEigenvector_eq_ite]; simp [(posSpecEmb H hH).injective.eq_iff]

/-- Cross-orthogonality of zero and nonzero eigenvector blocks: `Qᵀ * Γ = 0`. -/
theorem eigenvectorQ_transpose_mul_eigenvectorGamma {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (hH : H.IsSymm) : (eigenvectorQ H hH)ᵀ * eigenvectorGamma H hH = 0 := by
  ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, eigenvectorQ_apply,
    eigenvectorGamma_apply, Matrix.zero_apply]
  rw [inner_ascEigenvector_eq_ite, ite_eq_right_iff]
  exact fun hab ↦ absurd (hab ▸ mem_zeroSpecEmb H hH a) (mem_posSpecEmb H hH b)

/-- The kernel projection `orthProjKer H hH` annihilates `eigenvectorGamma H hH`: `P * Γ = 0`. -/
theorem orthProjKer_mul_eigenvectorGamma {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (hH : H.IsSymm) : orthProjKer H hH * eigenvectorGamma H hH = 0 := by
  rw [orthProjKer_def, Matrix.mul_assoc, eigenvectorQ_transpose_mul_eigenvectorGamma,
    Matrix.mul_zero]

/-- Completeness of the eigenbasis decomposition: `Q * Qᵀ + Γ * Γᵀ = 1`. -/
theorem orthProjKer_add_gamma_mul_transpose {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (hH : H.IsSymm) : orthProjKer H hH + eigenvectorGamma H hH * (eigenvectorGamma H hH)ᵀ = 1 := by
  classical
  have hdisj : Disjoint (zeroSpecFinset H hH) (posSpecFinset H hH) := by
    rw [Finset.disjoint_left]; intro k hk0 hk1
    exact ((@Finset.mem_filter (Fin N) _ (fun _ ↦ Classical.propDecidable _) Finset.univ _).mp
      hk1).2 ((@Finset.mem_filter (Fin N) _ (fun _ ↦ Classical.propDecidable _)
        Finset.univ _).mp hk0).2
  have hunion : zeroSpecFinset H hH ∪ posSpecFinset H hH = Finset.univ := by
    ext k; simp only [Finset.mem_union, mem_univ, iff_true]
    by_cases hk : ascEigenvalue H hH k = 0
    · exact Or.inl ((@Finset.mem_filter (Fin N) _ (fun _ ↦ Classical.propDecidable _)
        Finset.univ _).mpr ⟨mem_univ k, hk⟩)
    · exact Or.inr ((@Finset.mem_filter (Fin N) _ (fun _ ↦ Classical.propDecidable _)
        Finset.univ _).mpr ⟨mem_univ k, hk⟩)
  ext i j; simp only [Matrix.add_apply, orthProjKer_def, Matrix.mul_apply, Matrix.transpose_apply,
    eigenvectorQ_apply, eigenvectorGamma_apply]
  have hsum0 : (∑ a : Fin (nullityH H hH), ascEigenvector H hH (zeroSpecEmb H hH a) i *
      ascEigenvector H hH (zeroSpecEmb H hH a) j) =
      ∑ k ∈ zeroSpecFinset H hH, ascEigenvector H hH k i * ascEigenvector H hH k j := by
    rw [← Finset.sum_coe_sort (zeroSpecFinset H hH)]
    exact Fintype.sum_equiv ((zeroSpecFinset H hH).orderIsoOfFin rfl).toEquiv _ _ fun _ ↦ rfl
  have hsum1 : (∑ b : Fin (N - nullityH H hH), ascEigenvector H hH (posSpecEmb H hH b) i *
      ascEigenvector H hH (posSpecEmb H hH b) j) =
      ∑ k ∈ posSpecFinset H hH, ascEigenvector H hH k i * ascEigenvector H hH k j := by
    rw [← Finset.sum_coe_sort (posSpecFinset H hH)]; exact Fintype.sum_equiv
      ((posSpecFinset H hH).orderIsoOfFin (card_nonzeroSpec_eq H hH)).toEquiv _ _ fun _ ↦ rfl
  rw [hsum0, hsum1, ← Finset.sum_union hdisj, hunion]
  let hHerm := Matrix.isHermitian_iff_isSymm.mpr hH
  have hreidx : (∑ k : Fin N, ascEigenvector H hH k i * ascEigenvector H hH k j) =
      ∑ u : Fin N, hHerm.eigenvectorBasis u i * hHerm.eigenvectorBasis u j := by
    simp only [ascEigenvector_def]
    exact (specOrderEquiv N).sum_comp fun u ↦
      hHerm.eigenvectorBasis u i * hHerm.eigenvectorBasis u j
  rw [hreidx]
  have hunit : ((hHerm.eigenvectorUnitary *
      star hHerm.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)) i j =
      (1 : Matrix (Fin N) (Fin N) ℝ) i j := by rw [Unitary.coe_mul_star_self]
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply]
    using hunit

/-- Symmetry of `orthProjKer H hH`. -/
theorem isSymm_orthProjKer {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) :
    (orthProjKer H hH).IsSymm := by
  rw [Matrix.IsSymm, orthProjKer_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Idempotence of `orthProjKer H hH`: `P * P = P`. -/
theorem orthProjKer_mul_self {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) :
    orthProjKer H hH * orthProjKer H hH = orthProjKer H hH := by
  rw [orthProjKer_def, Matrix.mul_assoc, ← Matrix.mul_assoc (eigenvectorQ H hH)ᵀ,
    eigenvectorQ_transpose_mul_self, Matrix.one_mul]

private lemma pythagorean_orthProj {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hSymm : P.IsSymm) (hIdem : P * P = P) (y : Fin N → ℝ) :
    (P *ᵥ y) ⬝ᵥ (P *ᵥ y) + ((1 - P) *ᵥ y) ⬝ᵥ ((1 - P) *ᵥ y) = y ⬝ᵥ y := by
  have hquad : (P *ᵥ y) ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (P *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq,
      Matrix.mulVec_mulVec, hIdem, dotProduct_comm]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct, Pi.sub_apply] at hquad ⊢
  have hsum : (∑ i : Fin N, (P *ᵥ y) i * (P *ᵥ y) i) +
      ∑ i : Fin N, (y i - (P *ᵥ y) i) * (y i - (P *ᵥ y) i) =
      2 * (∑ i : Fin N, (P *ᵥ y) i * (P *ᵥ y) i) -
      2 * (∑ i : Fin N, y i * (P *ᵥ y) i) + ∑ i : Fin N, y i * y i := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, hquad]; ring

/-- The Euclidean operator norm of an orthogonal kernel projection is at most `1`. -/
theorem l2_opNorm_orthProjKer_le_one {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) :
    ‖orthProjKer H hH‖ ≤ 1 := by
  let P := orthProjKer H hH; rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  set y := WithLp.ofLp x
  have hnorm_Px : ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) P x‖ ^ 2 =
      (P *ᵥ y) ⬝ᵥ (P *ᵥ y) := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ by simp [y, sq]
  have hnorm_x : ‖x‖ ^ 2 = y ⬝ᵥ y := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ by simp [y, sq]
  have hpyth := pythagorean_orthProj (isSymm_orthProjKer H hH) (orthProjKer_mul_self H hH) y
  have hdiff_nn : 0 ≤ ((1 - P) *ᵥ y) ⬝ᵥ ((1 - P) *ᵥ y) := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  rw [hnorm_Px, hnorm_x]; linarith

/-- Annihilation of `eigenvectorQ H hH` by `H`: `H * Q = 0`. -/
theorem mul_eigenvectorQ {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) :
    H * eigenvectorQ H hH = 0 := by
  ext i a
  rw [show (H * eigenvectorQ H hH) i a =
        (H *ᵥ ⇑(ascEigenvector H hH (zeroSpecEmb H hH a))) i by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, eigenvectorQ_apply],
    mulVec_ascEigenvector, mem_zeroSpecEmb H hH a, zero_smul, Pi.zero_apply, Matrix.zero_apply]

/-- Right multiplication by `orthProjKer H hH` annihilates `H`: `H * P = 0`. -/
theorem mul_orthProjKer {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) :
    H * orthProjKer H hH = 0 := by
  rw [orthProjKer_def, ← Matrix.mul_assoc, mul_eigenvectorQ, Matrix.zero_mul]

/-- Left multiplication by `orthProjKer H hH` annihilates `H`: `P * H = 0`. -/
theorem orthProjKer_mul {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) :
    orthProjKer H hH * H = 0 := by
  rw [← Matrix.transpose_transpose (orthProjKer H hH * H), Matrix.transpose_mul,
    hH.eq, (isSymm_orthProjKer H hH).eq, mul_orthProjKer, Matrix.transpose_zero]

/-- Eigenmatrix relation for `eigenvectorGamma H hH`: `H * Γ = Γ * Λ`. -/
theorem mul_eigenvectorGamma {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.IsSymm) :
    H * eigenvectorGamma H hH = eigenvectorGamma H hH * posEigenDiag H hH := by
  ext i b
  rw [show (H * eigenvectorGamma H hH) i b =
        (H *ᵥ ⇑(ascEigenvector H hH (posSpecEmb H hH b))) i by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, eigenvectorGamma_apply],
    mulVec_ascEigenvector, Pi.smul_apply, smul_eq_mul, posEigenDiag_def, Matrix.mul_diagonal]
  simp only [eigenvectorGamma_apply, mul_comm]

/-- Spectral decomposition of a real symmetric matrix `H` on its nonzero eigenspace:
`Γ * Λ * Γᵀ = H`. -/
theorem eigenvectorGamma_mul_posEigenDiag_mul_transpose {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (hH : H.IsSymm) : eigenvectorGamma H hH * posEigenDiag H hH * (eigenvectorGamma H hH)ᵀ = H := by
  calc eigenvectorGamma H hH * posEigenDiag H hH * (eigenvectorGamma H hH)ᵀ
      = H * eigenvectorGamma H hH * (eigenvectorGamma H hH)ᵀ := by rw [mul_eigenvectorGamma]
    _ = H * (orthProjKer H hH + eigenvectorGamma H hH * (eigenvectorGamma H hH)ᵀ) := by
        rw [Matrix.mul_add, mul_orthProjKer, zero_add, Matrix.mul_assoc]
    _ = H := by rw [orthProjKer_add_gamma_mul_transpose, Matrix.mul_one]

/-- A vector `x` lies in `ker(1 - P)` if and only if `H *ᵥ x = 0`. -/
theorem one_sub_orthProjKer_mulVec_eq_zero_iff {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (hH : H.IsSymm) (x : Fin N → ℝ) : (1 - orthProjKer H hH) *ᵥ x = 0 ↔ H *ᵥ x = 0 := by
  constructor
  · intro hx
    have hPx : orthProjKer H hH *ᵥ x = x := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hx; exact hx.symm
    rw [← hPx, Matrix.mulVec_mulVec, mul_orthProjKer, Matrix.zero_mulVec]
  · intro hx
    have hGam : posEigenDiag H hH *ᵥ ((eigenvectorGamma H hH)ᵀ *ᵥ x) = 0 := by
      calc posEigenDiag H hH *ᵥ ((eigenvectorGamma H hH)ᵀ *ᵥ x)
          = (posEigenDiag H hH * (eigenvectorGamma H hH)ᵀ) *ᵥ x := Matrix.mulVec_mulVec _ _ _
        _ = (eigenvectorGamma H hH * posEigenDiag H hH)ᵀ *ᵥ x := by
            rw [Matrix.transpose_mul, posEigenDiag_def, Matrix.diagonal_transpose]
        _ = (H * eigenvectorGamma H hH)ᵀ *ᵥ x := by rw [mul_eigenvectorGamma]
        _ = ((eigenvectorGamma H hH)ᵀ * H) *ᵥ x := by rw [Matrix.transpose_mul, hH.eq]
        _ = (eigenvectorGamma H hH)ᵀ *ᵥ (H *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hx, Matrix.mulVec_zero]
    have hGam_x : (eigenvectorGamma H hH)ᵀ *ᵥ x = 0 := by
      ext b; have hrow := congrFun hGam b
      rw [posEigenDiag_def, Matrix.mulVec_diagonal, Pi.zero_apply] at hrow
      exact (mul_eq_zero.mp hrow).resolve_left (mem_posSpecEmb H hH b)
    rw [sub_eq_of_eq_add' (orthProjKer_add_gamma_mul_transpose H hH).symm,
      ← Matrix.mulVec_mulVec, hGam_x, Matrix.mulVec_zero]

/-- Uniqueness characterization of `orthProjKer H hH` as the unique symmetric idempotent matrix
whose fixed-point subspace equals `ker(H)`. -/
theorem orthProjKer_eq_of_isSymm_idemp_ker {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (hH : H.IsSymm) {P' : Matrix (Fin N) (Fin N) ℝ} (hSymm : P'.IsSymm)
    (hIdem : P' * P' = P') (hKer : ∀ x : Fin N → ℝ, P' *ᵥ x = x ↔ H *ᵥ x = 0) :
    orthProjKer H hH = P' := by
  let P := orthProjKer H hH
  have hP'P : P' * P = P := by
    have hmul : ∀ x : Fin N → ℝ, (P' * P) *ᵥ x = P *ᵥ x := fun x ↦ by
      rw [← Matrix.mulVec_mulVec]
      exact (hKer (P *ᵥ x)).mpr (by rw [Matrix.mulVec_mulVec, mul_orthProjKer, Matrix.zero_mulVec])
    ext i j; simpa [Matrix.mulVec_single_one] using congrFun (hmul (Pi.single j 1)) i
  have hPP' : P * P' = P' := by
    have hmul : ∀ x : Fin N → ℝ, (P * P') *ᵥ x = P' *ᵥ x := fun x ↦ by
      have hH_zero : H *ᵥ (P' *ᵥ x) = 0 := (hKer (P' *ᵥ x)).mp (by rw [Matrix.mulVec_mulVec, hIdem])
      have hsub := (one_sub_orthProjKer_mulVec_eq_zero_iff H hH (P' *ᵥ x)).mpr hH_zero
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
      rw [← Matrix.mulVec_mulVec, hsub.symm]
    ext i j; simpa [Matrix.mulVec_single_one] using congrFun (hmul (Pi.single j 1)) i
  calc P = Pᵀ := (isSymm_orthProjKer H hH).eq.symm
    _ = (P' * P)ᵀ := by rw [hP'P]
    _ = Pᵀ * P'ᵀ := Matrix.transpose_mul P' P
    _ = P * P' := by rw [(isSymm_orthProjKer H hH).eq, hSymm.eq]
    _ = P' := hPP'

/-- Every diagonal entry of `posEigenDiag (leaderFollowerMatrix G) hH` is at least `lambdaH N`. -/
theorem posEigenDiag_apply_ge_lambdaH {N : ℕ} (G : Digraph (Fin (N + 1)))
    (hsymm : (followerDigraph G).IsSymmetric) (hH : (leaderFollowerMatrix G).IsSymm)
    (b : Fin (N - nullityH (leaderFollowerMatrix G) hH)) :
    lambdaH N ≤ posEigenDiag (leaderFollowerMatrix G) hH b b := by
  rw [posEigenDiag_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
  have horth : Orthonormal ℝ (ascEigenvector (leaderFollowerMatrix G) hH) := by
    rw [funext (ascEigenvector_def (leaderFollowerMatrix G) hH)]
    exact (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvectorBasis.orthonormal.comp _
      (specOrderEquiv N).injective
  exact nonzero_eigenvalue_H_ge G hsymm ((WithLp.ofLp_eq_zero 2).ne.2 (horth.ne_zero _))
    (mem_posSpecEmb _ hH b) (mulVec_ascEigenvector (leaderFollowerMatrix G) hH _)

/-! ### 2. Hurwitz Stability of the Negated Summed Leader-Follower Matrix and Contraction -/

/-- Sequence of orthogonal projections `P_{σ(t_r)}` onto `ker(H_{σ(t_r)})` at instants `t_r`. -/
noncomputable def kernelProjSeq {N n₀ : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) (r : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  orthProjKer (leaderFollowerMatrix (net.graph (S.mode (S.instants r))))
    (isSymm_leaderFollowerMatrix net S hS hund r)

/-- Definitional unfolding of `kernelProjSeq`. -/
theorem kernelProjSeq_def {N n₀ : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) (r : ℕ) : kernelProjSeq net S hS hund r =
      orthProjKer (leaderFollowerMatrix (net.graph (S.mode (S.instants r))))
        (isSymm_leaderFollowerMatrix net S hS hund r) := by rfl

/-- Left-ordered product `∏_{r=j_k}^{j_{k+1}-1} P_{σ(t_r)}` over `[t_{j_k}, t_{j_{k+1}})`. -/
noncomputable def kernelProjProd {N n₀ : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) (subseq : ℕ → ℕ) (k : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  leftProd (kernelProjSeq net S hS hund) (subseq k) (subseq (k + 1))

/-- Definitional unfolding of `kernelProjProd`. -/
theorem kernelProjProd_def {N n₀ : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) (subseq : ℕ → ℕ) (k : ℕ) :
    kernelProjProd net S hS hund subseq k =
      leftProd (kernelProjSeq net S hS hund) (subseq k) (subseq (k + 1)) := by rfl

private lemma eq_zero_of_dotProduct_sum_H_le_zero {N n₀ : ℕ}
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {subseq : ℕ → ℕ} {Tc : ℝ}
    (hjconn : IsJointlyConnectedSwitching net S subseq Tc) (k : ℕ) {x : Fin N → ℝ}
    (hx : x ⬝ᵥ ((∑ r ∈ Finset.Ico (subseq k) (subseq (k + 1)),
    leaderFollowerMatrix (net.graph (S.mode (S.instants r)))) *ᵥ x) ≤ 0) : x = 0 := by
  have hund' := isUndirectedFollowerGraph_iff.mp hund
  have hreach := (isJointlyConnectedSwitching_iff.mp hjconn).2.2.2.2 k
  have hterm_nn : ∀ r ∈ Finset.Ico (subseq k) (subseq (k + 1)),
      0 ≤ x ⬝ᵥ (leaderFollowerMatrix (net.graph (S.mode (S.instants r))) *ᵥ x) :=
    fun r _ ↦ dotProduct_leaderFollowerMatrix_mulVec _
      (hund' (S.instants r) (hS.instants_nonneg r)) x
  rw [Matrix.sum_mulVec, dotProduct_sum] at hx
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp
    (le_antisymm hx (Finset.sum_nonneg hterm_nn))
  have hsplit_zero : ∀ r ∈ Finset.Ico (subseq k) (subseq (k + 1)),
      x ⬝ᵥ (followerLaplacian (net.graph (S.mode (S.instants r))) *ᵥ x) = 0 ∧
      x ⬝ᵥ (leaderPinningDiag (net.graph (S.mode (S.instants r))) *ᵥ x) = 0 := by
    intro r hr; have hqr := hterm_zero r hr
    rw [leaderFollowerMatrix_def, Matrix.add_mulVec, dotProduct_add] at hqr
    have h1 : 0 ≤ x ⬝ᵥ (followerLaplacian (net.graph (S.mode (S.instants r))) *ᵥ x) := by
      simpa only [star_trivial] using (posSemidef_followerLaplacian_of_isSymmetric _
        (hund' (S.instants r) (hS.instants_nonneg r))).dotProduct_mulVec_nonneg x
    have h2 : 0 ≤ x ⬝ᵥ (leaderPinningDiag (net.graph (S.mode (S.instants r))) *ᵥ x) := by
      rw [dotProduct_leaderPinningDiag_mulVec]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (adjEntry_nonneg _ i.succ 0) (sq_nonneg _)
    exact ⟨by linarith, by linarith⟩
  refine eq_zero_of_reach_zero_and_quad_zero (unionDigraph net S (subseq k) (subseq (k + 1)))
    hreach ?_ ?_
  · intro j hj; obtain ⟨r, hr, hadj⟩ := (unionDigraph_adj net S _ _ 0 j.succ).mp hj
    exact eq_zero_of_dotProduct_leaderPinningDiag_eq_zero _ (hsplit_zero r hr).2 hadj
  · intro i j hij; obtain ⟨r, hr, hadj⟩ := (unionDigraph_adj net S _ _ i.succ j.succ).mp hij
    exact eq_of_dotProduct_followerLaplacian_eq_zero _
      (hund' (S.instants r) (hS.instants_nonneg r)) (hsplit_zero r hr).1 hadj

/-- Under `IsJointlyConnectedSwitching` and `IsUndirectedFollowerGraph`, the right kernel of the
summed leader-follower matrix over `[j_k, j_{k+1})` is trivial (`{0}`). -/
theorem sum_H_ker_eq_bot {N n₀ : ℕ} (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀)
    (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    {subseq : ℕ → ℕ} {Tc : ℝ} (hjconn : IsJointlyConnectedSwitching net S subseq Tc) (k : ℕ) :
    LinearMap.ker (∑ r ∈ Finset.Ico (subseq k) (subseq (k + 1)),
    leaderFollowerMatrix (net.graph (S.mode (S.instants r)))).mulVecLin = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
  exact eq_zero_of_dotProduct_sum_H_le_zero net S hS hund hjconn k (by rw [hx, dotProduct_zero])

/-- Under `IsJointlyConnectedSwitching` and `IsUndirectedFollowerGraph`, the negated summed
leader-follower matrix `-∑_{r=j_k}^{j_{k+1}-1} H_{σ(t_r)}` is Hurwitz stable. -/
theorem neg_sum_H_isHurwitzStable {N n₀ : ℕ}
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {subseq : ℕ → ℕ} {Tc : ℝ}
    (hjconn : IsJointlyConnectedSwitching net S subseq Tc) (k : ℕ) :
    (-(∑ r ∈ Finset.Ico (subseq k) (subseq (k + 1)),
    leaderFollowerMatrix (net.graph (S.mode (S.instants r))))).IsHurwitzStable := by
  have hund' := isUndirectedFollowerGraph_iff.mp hund
  let Hsum := ∑ r ∈ Finset.Ico (subseq k) (subseq (k + 1)),
    leaderFollowerMatrix (net.graph (S.mode (S.instants r)))
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]; intro z v hv hmv
  let vr : Fin N → ℝ := fun i ↦ (v i).re; let vi : Fin N → ℝ := fun i ↦ (v i).im
  have hre_term (a b : ℂ) (r : ℝ) :
      (star a * ((r : ℂ) * b)).re = r * (a.re * b.re + a.im * b.im) := by
    rw [Complex.mul_re, Complex.mul_re, Complex.mul_im, RCLike.star_def, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hre_quad : Complex.re ((star v) ⬝ᵥ ((Hsum.map (algebraMap ℝ ℂ)) *ᵥ v)) =
      vr ⬝ᵥ (Hsum *ᵥ vr) + vi ⬝ᵥ (Hsum *ᵥ vi) := by
    rw [dotProduct, Complex.re_sum]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.re_sum, Matrix.map_apply,
      Complex.coe_algebraMap, Pi.star_apply]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hre_term (v i) (v j) (Hsum i j)]; simp only [vr, vi]; ring
  have hmv_pos : (Hsum.map (algebraMap ℝ ℂ)) *ᵥ v = (-z) • v := by
    have hneg : ((-Hsum).map (algebraMap ℝ ℂ)) *ᵥ v = -((Hsum.map (algebraMap ℝ ℂ)) *ᵥ v) := by
      ext i; simp [Matrix.mulVec, dotProduct]
    rw [hmv] at hneg; exact (neg_eq_iff_eq_neg.mp hneg.symm).trans (neg_smul z v).symm
  have hre_eig : Complex.re ((star v) ⬝ᵥ ((Hsum.map (algebraMap ℝ ℂ)) *ᵥ v)) =
      (-z.re) * (vr ⬝ᵥ vr + vi ⬝ᵥ vi) := by
    rw [hmv_pos, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      show ((star v) ⬝ᵥ v).re = vr ⬝ᵥ vr + vi ⬝ᵥ vi by
        rw [dotProduct, Complex.re_sum, dotProduct, dotProduct, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Pi.star_apply, Complex.mul_re, RCLike.star_def, Complex.conj_re, Complex.conj_im]
        simp only [vr, vi]; ring,
      show ((star v) ⬝ᵥ v).im = 0 by
        rw [dotProduct, Complex.im_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Pi.star_apply, Complex.mul_im, RCLike.star_def, Complex.conj_re, Complex.conj_im]
        ring]
    ring
  have hnorm_pos : 0 < vr ⬝ᵥ vr + vi ⬝ᵥ vi := by
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin N, vr i ≠ 0 ∨ vi i ≠ 0 := by
      by_contra hnot; push Not at hnot; exact hv (funext fun i ↦ Complex.ext (hnot i).1 (hnot i).2)
    have hsum_pos : 0 < ∑ i : Fin N, (vr i ^ 2 + vi i ^ 2) :=
      Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨i₀, mem_univ i₀, by
        rcases hi₀ with h | h <;> positivity⟩
    rw [show vr ⬝ᵥ vr + vi ⬝ᵥ vi = ∑ i : Fin N, (vr i ^ 2 + vi i ^ 2) by
      simp only [dotProduct, sq, ← Finset.sum_add_distrib]]; exact hsum_pos
  have hquad_nn : ∀ x : Fin N → ℝ, 0 ≤ x ⬝ᵥ (Hsum *ᵥ x) := fun x ↦ by
    rw [Matrix.sum_mulVec, dotProduct_sum]; exact Finset.sum_nonneg fun r _ ↦
      dotProduct_leaderFollowerMatrix_mulVec _ (hund' (S.instants r) (hS.instants_nonneg r)) x
  have hquad_pos : 0 < vr ⬝ᵥ (Hsum *ᵥ vr) + vi ⬝ᵥ (Hsum *ᵥ vi) := by
    by_contra hnot; push Not at hnot
    have hvr0 : vr = 0 :=
      eq_zero_of_dotProduct_sum_H_le_zero net S hS hund hjconn k (by linarith [hquad_nn vi])
    have hvi0 : vi = 0 :=
      eq_zero_of_dotProduct_sum_H_le_zero net S hS hund hjconn k (by linarith [hquad_nn vr])
    rw [hvr0, hvi0, dotProduct_zero, add_zero] at hnorm_pos; exact lt_irrefl 0 hnorm_pos
  have heq_real : (-z.re) * (vr ⬝ᵥ vr + vi ⬝ᵥ vi) =
      vr ⬝ᵥ (Hsum *ᵥ vr) + vi ⬝ᵥ (Hsum *ᵥ vi) := hre_eig.symm.trans hre_quad
  have hneg_re : 0 < -z.re := by nlinarith
  linarith

/-- **Jadbabaie–Lin–Morse contraction lemma for orthogonal projections**: if `P_a, ..., P_{b-1}`
are symmetric idempotent matrices on `ℝ^N` (`N ≥ 1`) whose common fixed-point subspace
`⋂_{r=a}^{b-1} ker(1 - P_r)` is `{0}`, then `‖leftProd P a b‖ < 1`. -/
theorem opNorm_leftProd_orthProj_lt_one {N : ℕ} (hN : 0 < N)
    (P : ℕ → Matrix (Fin N) (Fin N) ℝ) (a b : ℕ) (hSymm : ∀ r ∈ Finset.Ico a b, (P r).IsSymm)
    (hIdem : ∀ r ∈ Finset.Ico a b, P r * P r = P r)
    (hKer : ∀ x : Fin N → ℝ, (∀ r ∈ Finset.Ico a b, (1 - P r) *ᵥ x = 0) → x = 0) :
    ‖leftProd P a b‖ < 1 := by
  have hNonempty : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let M := leftProd P a b
  obtain ⟨v, hv_norm, _, hv_att⟩ := M.exists_unit_eigenvector_conjTranspose_mul_self
  rw [← hv_att]; set x := WithLp.ofLp v
  have hx_norm : x ⬝ᵥ x = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq v; rw [hv_norm, one_pow] at hsq
    simpa [dotProduct, sq, x, Real.norm_eq_abs] using hsq.symm
  have hMx_norm : ‖M.toEuclideanLin v‖ ^ 2 = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.toLpLin_apply, x, sq]
  have hpyth : ∀ c : ℕ, a ≤ c → c ≤ b → (leftProd P a c *ᵥ x) ⬝ᵥ (leftProd P a c *ᵥ x) +
      ∑ r ∈ Finset.Ico a c,
        ((1 - P r) *ᵥ (leftProd P a r *ᵥ x)) ⬝ᵥ ((1 - P r) *ᵥ (leftProd P a r *ᵥ x)) =
      x ⬝ᵥ x := by
    intro c hac hcb; induction c with
    | zero => obtain rfl : a = 0 := Nat.le_zero.mp hac; simp
    | succ c ih =>
      rcases eq_or_lt_of_le hac with rfl | hlt
      · simp
      · have hac' : a ≤ c := Nat.lt_succ_iff.mp hlt
        have hcb' : c ≤ b := (Nat.le_succ c).trans hcb
        have hrc : c ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨hac', hcb⟩
        rw [leftProd_succ_right P hac', Finset.sum_Ico_succ_top hac', ← Matrix.mulVec_mulVec,
          ← add_assoc, add_right_comm,
          pythagorean_orthProj (hSymm c hrc) (hIdem c hrc) (leftProd P a c *ᵥ x)]
        exact ih hac' hcb'
  have hlt_sq : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) < 1 := by
    have hab : a ≤ b := by
      by_contra hnot
      have hx0 : x = 0 := hKer x fun r hr ↦ by
        simp [Finset.Ico_eq_empty_of_le (not_le.mp hnot).le] at hr
      rw [hx0, dotProduct_zero] at hx_norm; linarith
    have htot := hpyth b hab le_rfl
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.Ico a b,
        ((1 - P r) *ᵥ (leftProd P a r *ᵥ x)) ⬝ᵥ ((1 - P r) *ᵥ (leftProd P a r *ᵥ x)) :=
      Finset.sum_nonneg fun r _ ↦ by
        simp only [dotProduct]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    rcases lt_or_eq_of_le (by linarith : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ 1) with hlt | heq1
    · exact hlt
    · exfalso
      have hsum_zero : ∑ r ∈ Finset.Ico a b, ((1 - P r) *ᵥ (leftProd P a r *ᵥ x)) ⬝ᵥ
            ((1 - P r) *ᵥ (leftProd P a r *ᵥ x)) = 0 := by linarith
      have hterm0 : ∀ r ∈ Finset.Ico a b, (1 - P r) *ᵥ (leftProd P a r *ᵥ x) = 0 := by
        intro r hr
        have hdot0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ by
          simp only [dotProduct]
          exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _).mp hsum_zero r hr
        ext i; exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          mul_self_nonneg _).mp hdot0 i (mem_univ i))
      have hprefix : ∀ c : ℕ, a ≤ c → c ≤ b → leftProd P a c *ᵥ x = x := by
        intro c hac hcb; induction c with
        | zero => obtain rfl : a = 0 := Nat.le_zero.mp hac; simp
        | succ c ihc =>
          rcases eq_or_lt_of_le hac with rfl | hlt
          · simp
          · have hac' : a ≤ c := Nat.lt_succ_iff.mp hlt
            have hcb' : c ≤ b := (Nat.le_succ c).trans hcb
            have hstep := hterm0 c (Finset.mem_Ico.mpr ⟨hac', hcb⟩)
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hstep
            rw [leftProd_succ_right P hac', ← Matrix.mulVec_mulVec, ← hstep, ihc hac' hcb']
      have hx0 : x = 0 := hKer x fun r hr ↦ by
        have hr_mem := Finset.mem_Ico.mp hr
        have h1 := hterm0 r hr; rwa [hprefix r hr_mem.1 hr_mem.2.le] at h1
      rw [hx0, dotProduct_zero] at hx_norm; linarith
  exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hMx_norm, one_pow]; exact hlt_sq)

/-- Finite-indexed Jadbabaie–Lin–Morse projection product bound over `Fin L` (`L > 0`). -/
theorem opNorm_prod_orthProj_lt_one {N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    (P : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (hSymm : ∀ r : Fin L, (P r).IsSymm) (hIdem : ∀ r : Fin L, P r * P r = P r)
    (hKer : ∀ x : Fin N → ℝ, (∀ r : Fin L, (1 - P r) *ᵥ x = 0) → x = 0) :
    ‖leftProd (fun r ↦ if h : r < L then P ⟨r, h⟩ else 1) 0 L‖ < 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | _
  · omega
  · refine opNorm_leftProd_orthProj_lt_one hN _ 0 L ?_ ?_ ?_
    · intro r hr; have hrL := (Finset.mem_Ico.mp hr).2; simpa [hrL] using hSymm ⟨r, hrL⟩
    · intro r hr; have hrL := (Finset.mem_Ico.mp hr).2; simpa [hrL] using hIdem ⟨r, hrL⟩
    · intro x hx; refine hKer x fun ⟨r, hrL⟩ ↦ ?_
      simpa [hrL] using hx r (Finset.mem_Ico.mpr ⟨Nat.zero_le r, hrL⟩)

/-- **Sharp uniform contraction bound for products of kernel projections**: under
`IsPiecewiseConstant`, `IsUndirectedFollowerGraph`, and `IsJointlyConnectedSwitching`, the
supremum `δmax` of `‖kernelProjProd net S hS hund subseq k‖` over `k : ℕ` satisfies `0 ≤ δmax < 1`,
is attained at some `k`, and any `δ ∈ (δmax, 1)` bounds every interval product by `δ`. -/
theorem lemma_1_connect_graph_sharp {N n₀ : ℕ} (hN : 0 < N)
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀)
    (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    {subseq : ℕ → ℕ} {Tc : ℝ} (hjconn : IsJointlyConnectedSwitching net S subseq Tc) :
    ∃ δmax : ℝ, 0 ≤ δmax ∧ δmax < 1 ∧
      IsLUB (Set.range fun k : ℕ ↦ ‖kernelProjProd net S hS hund subseq k‖) δmax ∧
      (∃ k : ℕ, ‖kernelProjProd net S hS hund subseq k‖ = δmax) ∧
      ∀ δ : ℝ, δmax < δ → δ < 1 → 0 < δ ∧ δ < 1 ∧
        ∀ k : ℕ, ‖kernelProjProd net S hS hund subseq k‖ ≤ δ := by
  classical
  obtain ⟨_, hsub, _, hTc_step, _⟩ := isJointlyConnectedSwitching_iff.mp hjconn
  let P := kernelProjSeq net S hS hund
  let RealizedMode := {p : Fin n₀ // ∃ r : ℕ, S.mode (S.instants r) = p}
  have hRealSymm : ∀ p : RealizedMode, (leaderFollowerMatrix (net.graph p.1)).IsSymm := fun p ↦
    p.2.elim fun r hr ↦ hr ▸ isSymm_leaderFollowerMatrix net S hS hund r
  let Pmode : RealizedMode → Matrix (Fin N) (Fin N) ℝ := fun p ↦
    orthProjKer (leaderFollowerMatrix (net.graph p.1)) (hRealSymm p)
  set M := Nat.ceil (Tc / S.dwellTime)
  let Word := Σ L : Fin (M + 1), Fin L.1 → RealizedMode
  let evalWord : Word → Matrix (Fin N) (Fin N) ℝ := fun w ↦
    leftProd (fun i ↦ if h : i < w.1.1 then Pmode (w.2 ⟨i, h⟩) else 1) 0 w.1.1
  let wordOf : ℕ → Word := fun k ↦ ⟨⟨subseq (k + 1) - subseq k, Nat.lt_succ_of_le
        (subseq_card_le_ceil hS hsub hTc_step k)⟩,
      fun i ↦ ⟨S.mode (S.instants (subseq k + i.1)), ⟨subseq k + i.1, rfl⟩⟩⟩
  have heval_wordOf : ∀ k : ℕ, evalWord (wordOf k) = kernelProjProd net S hS hund subseq k := by
    intro k; rw [kernelProjProd_def]
    have hle : subseq k ≤ subseq (k + 1) := hsub.monotone (Nat.le_succ k)
    conv_rhs =>
      rw [← Nat.add_sub_cancel' hle, leftProd_shift_zero P (subseq k) (subseq (k + 1) - subseq k)]
    refine leftProd_congr fun i hi ↦ ?_
    simp [wordOf, P, kernelProjSeq_def, (Finset.mem_Ico.mp hi).2]; rfl
  let realizedWords : Finset Word := Finset.univ.filter fun w ↦ ∃ k : ℕ, wordOf k = w
  have hne_words : realizedWords.Nonempty :=
    ⟨wordOf 0, Finset.mem_filter.mpr ⟨mem_univ _, ⟨0, rfl⟩⟩⟩
  set δmax := realizedWords.sup' hne_words fun w ↦ ‖evalWord w‖
  have hInterval_lt : ∀ k : ℕ, ‖kernelProjProd net S hS hund subseq k‖ < 1 := by
    intro k; rw [kernelProjProd_def]
    refine opNorm_leftProd_orthProj_lt_one hN P (subseq k) (subseq (k + 1))
      (fun r _ ↦ by
        rw [show P r = _ from kernelProjSeq_def _ _ _ _ r]; exact isSymm_orthProjKer _ _)
      (fun r _ ↦ by
        rw [show P r = _ from kernelProjSeq_def _ _ _ _ r]; exact orthProjKer_mul_self _ _)
      fun x hx ↦ ?_
    have hx_mem : x ∈ LinearMap.ker (∑ r ∈ Finset.Ico (subseq k) (subseq (k + 1)),
        leaderFollowerMatrix (net.graph (S.mode (S.instants r)))).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sum_mulVec]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hxr := hx r hr; rw [show P r = _ from kernelProjSeq_def _ _ _ _ r] at hxr
      exact (one_sub_orthProjKer_mulVec_eq_zero_iff _ _ x).mp hxr
    rw [sum_H_ker_eq_bot net S hS hund hjconn k] at hx_mem; exact (Submodule.mem_bot ℝ).mp hx_mem
  have hδmax_nn : 0 ≤ δmax := (norm_nonneg _).trans (Finset.le_sup' (fun w ↦ ‖evalWord w‖)
    (Finset.mem_filter.mpr ⟨mem_univ (wordOf 0), ⟨0, rfl⟩⟩))
  have hδmax_lt : δmax < 1 := (Finset.sup'_lt_iff hne_words).mpr fun w hw ↦ by
    obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hw).2; rw [heval_wordOf k]; exact hInterval_lt k
  have hle_δmax : ∀ k : ℕ, ‖kernelProjProd net S hS hund subseq k‖ ≤ δmax := fun k ↦ by
    rw [← heval_wordOf k]; exact Finset.le_sup' (fun w ↦ ‖evalWord w‖)
      (Finset.mem_filter.mpr ⟨mem_univ (wordOf k), ⟨k, rfl⟩⟩)
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := Finset.exists_mem_eq_sup' hne_words fun w ↦ ‖evalWord w‖
  obtain ⟨k₀, rfl⟩ := (Finset.mem_filter.mp hw₀_mem).2
  have hatt : ∃ k : ℕ, ‖kernelProjProd net S hS hund subseq k‖ = δmax :=
    ⟨k₀, by rw [← heval_wordOf k₀, ← hw₀_eq]⟩
  have hlub : IsLUB (Set.range fun k : ℕ ↦ ‖kernelProjProd net S hS hund subseq k‖) δmax := by
    refine ⟨by rintro y ⟨k, rfl⟩; exact hle_δmax k, fun y hy ↦ ?_⟩
    obtain ⟨k1, hk1⟩ := hatt; rw [← hk1]; exact hy ⟨k1, rfl⟩
  exact ⟨δmax, hδmax_nn, hδmax_lt, hlub, hatt, fun δ hδ1 hδ2 ↦
    ⟨by linarith, hδ2, fun k ↦ (hle_δmax k).trans hδ1.le⟩⟩

/-- **Existence of a strict contraction constant `δ ∈ (0, 1)` for kernel projection products**
under `IsPiecewiseConstant`, `IsUndirectedFollowerGraph`, and `IsJointlyConnectedSwitching`. -/
theorem lemma_1_connect_graph {N n₀ : ℕ} (hN : 0 < N)
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀)
    (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    {subseq : ℕ → ℕ} {Tc : ℝ} (hjconn : IsJointlyConnectedSwitching net S subseq Tc) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ k : ℕ, ‖kernelProjProd net S hS hund subseq k‖ ≤ δ := by
  obtain ⟨δmax, _, _, _, _, hinter⟩ := lemma_1_connect_graph_sharp hN net S hS hund hjconn
  exact ⟨(δmax + 1) / 2, hinter ((δmax + 1) / 2) (by linarith) (by linarith)⟩

/-- Multi-interval submultiplicative bound over `ℓ ≥ 1` consecutive epochs. -/
theorem corollary_1_connect_graph_of_le {N : ℕ} (P : ℕ → Matrix (Fin N) (Fin N) ℝ)
    {subseq : ℕ → ℕ} (hsub : StrictMono subseq) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ k : ℕ, ‖leftProd P (subseq k) (subseq (k + 1))‖ ≤ δ)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℕ) : ‖leftProd P (subseq k) (subseq (k + ℓ))‖ ≤ δ ^ ℓ := by
  induction ℓ with
  | zero => omega
  | succ ℓ ih =>
    rcases eq_or_lt_of_le hℓ with h1 | hgt
    · have hℓ0 : ℓ = 0 := by omega
      subst hℓ0; simpa using hbound k
    · have hℓ1 : 1 ≤ ℓ := by omega
      rw [← Nat.add_assoc, leftProd_split P (hsub.monotone (Nat.le_add_right k ℓ))
        (hsub.monotone (Nat.le_succ (k + ℓ)))]
      calc ‖leftProd P (subseq (k + ℓ)) (subseq (k + ℓ + 1)) *
              leftProd P (subseq k) (subseq (k + ℓ))‖
          ≤ ‖leftProd P (subseq (k + ℓ)) (subseq (k + ℓ + 1))‖ *
              ‖leftProd P (subseq k) (subseq (k + ℓ))‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ δ * δ ^ ℓ := mul_le_mul (hbound (k + ℓ)) (ih hℓ1) (norm_nonneg _) hδ
        _ = δ ^ (ℓ + 1) := (pow_succ' δ ℓ).symm

/-- **Multi-interval contraction corollary for kernel projection products** over `ℓ ≥ 1` epochs. -/
theorem corollary_1_connect_graph {N n₀ : ℕ} (hN : 0 < N)
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀)
    (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    {subseq : ℕ → ℕ} {Tc : ℝ} (hjconn : IsJointlyConnectedSwitching net S subseq Tc) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ k : ℕ,
      ‖leftProd (kernelProjSeq net S hS hund) (subseq k) (subseq (k + ℓ))‖ ≤ δ ^ ℓ := by
  obtain ⟨δ, hδ0, hδ1, hbound⟩ := lemma_1_connect_graph hN net S hS hund hjconn
  exact ⟨δ, hδ0, hδ1, fun ℓ hℓ k ↦ corollary_1_connect_graph_of_le (kernelProjSeq net S hS hund)
    (isJointlyConnectedSwitching_iff.mp hjconn).2.1 hδ0.le
    (fun m ↦ by simpa only [kernelProjProd_def] using hbound m) hℓ k⟩

private lemma eq_zero_of_dotProduct_H_le_zero {N : ℕ} (G : Digraph (Fin (N + 1)))
    (hsymm : (followerDigraph G).IsSymmetric)
    (hreach : ∀ i : Fin N, Relation.ReflTransGen G.Adj 0 i.succ)
    {x : Fin N → ℝ} (hx : x ⬝ᵥ (leaderFollowerMatrix G *ᵥ x) ≤ 0) : x = 0 := by
  have hq0 := le_antisymm hx (dotProduct_leaderFollowerMatrix_mulVec G hsymm x)
  rw [dotProduct_leaderFollowerMatrix_mulVec_eq G hsymm x] at hq0
  have h1 : 0 ≤ x ⬝ᵥ (followerLaplacian G *ᵥ x) := by
    simpa only [star_trivial] using
      (posSemidef_followerLaplacian_of_isSymmetric G hsymm).dotProduct_mulVec_nonneg x
  have h2 : 0 ≤ ∑ i : Fin N, adjEntry G i.succ 0 * x i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (adjEntry_nonneg G i.succ 0) (sq_nonneg _)
  have hlap0 : x ⬝ᵥ (followerLaplacian G *ᵥ x) = 0 := by linarith
  have hpin0 : x ⬝ᵥ (leaderPinningDiag G *ᵥ x) = 0 := by
    rw [dotProduct_leaderPinningDiag_mulVec]; linarith
  exact eq_zero_of_reach_zero_and_quad_zero G hreach
    (fun j hadj ↦ eq_zero_of_dotProduct_leaderPinningDiag_eq_zero G hpin0 hadj)
    (fun i j hadj ↦ eq_of_dotProduct_followerLaplacian_eq_zero G hsymm hlap0 hadj)

/-- **Static connected graph remark**: when `G` has a symmetric follower subgraph and every
follower `i.succ` is reachable from `0` in `G`, `leaderFollowerMatrix G` is positive definite,
its kernel nullity `nullityH H hH` is `0`, and `orthProjKer H hH = 0`. -/
theorem remark_3_static_graph_posDef_and_proj_zero {N : ℕ} (G : Digraph (Fin (N + 1)))
    (hsymm : (followerDigraph G).IsSymmetric)
    (hreach : ∀ i : Fin N, Relation.ReflTransGen G.Adj 0 i.succ)
    (hH : (leaderFollowerMatrix G).IsSymm) : (leaderFollowerMatrix G).PosDef ∧
    nullityH (leaderFollowerMatrix G) hH = 0 ∧ orthProjKer (leaderFollowerMatrix G) hH = 0 := by
  have hpd : (leaderFollowerMatrix G).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hH)
      fun x hx ↦ ?_
    simp only [star_trivial]
    rcases lt_or_eq_of_le (dotProduct_leaderFollowerMatrix_mulVec G hsymm x) with hlt | heq
    · exact hlt
    · exfalso; exact hx (eq_zero_of_dotProduct_H_le_zero G hsymm hreach heq.symm.le)
  have hnull : nullityH (leaderFollowerMatrix G) hH = 0 := by
    by_contra hne
    let a : Fin (nullityH (leaderFollowerMatrix G) hH) := ⟨0, Nat.pos_of_ne_zero hne⟩
    have horth : Orthonormal ℝ (ascEigenvector (leaderFollowerMatrix G) hH) := by
      rw [funext (ascEigenvector_def (leaderFollowerMatrix G) hH)]
      exact (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvectorBasis.orthonormal.comp _
        (specOrderEquiv N).injective
    let v : Fin N → ℝ :=
      ⇑(ascEigenvector (leaderFollowerMatrix G) hH (zeroSpecEmb (leaderFollowerMatrix G) hH a))
    have hv_ne : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (horth.ne_zero _)
    have hv_eig : leaderFollowerMatrix G *ᵥ v = 0 := by
      have hmul := mulVec_ascEigenvector (leaderFollowerMatrix G) hH
        (zeroSpecEmb (leaderFollowerMatrix G) hH a)
      rwa [mem_zeroSpecEmb (leaderFollowerMatrix G) hH a, zero_smul] at hmul
    have hv_pos := hpd.dotProduct_mulVec_pos hv_ne
    rw [star_trivial, hv_eig, dotProduct_zero] at hv_pos; exact lt_irrefl 0 hv_pos
  have hP0 : orthProjKer (leaderFollowerMatrix G) hH = 0 := by
    ext i j
    simp only [orthProjKer_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
    have hempty : IsEmpty (Fin (nullityH (leaderFollowerMatrix G) hH)) := by
      rw [hnull]; exact Fin.isEmpty
    exact Fintype.sum_empty _
  exact ⟨hpd, hnull, hP0⟩

end KernelProjections

/-! ### 3. Static Two-Follower Counterexample to `0 < δ_max` in `\eqref{eq-delta-def}` -/

section ErrataCounterexample

/-- Static leader-follower digraph on `Fin 3` (`N = 2` followers) with `0 → 1` and `1 ↔ 2`. -/
def staticTwoFollowerGraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)

/-- Single-mode switching network (`N = 2, n₀ = 1`) carrying `staticTwoFollowerGraph`. -/
def staticTwoFollowerNetwork : SwitchingNetwork 2 1 := ⟨fun _ ↦ staticTwoFollowerGraph⟩

/-- Unit-dwell switching signal on a single mode (`n₀ = 1`) with switching instants `j ↦ j`. -/
noncomputable def staticUnitSignal : SwitchingSignal 1 where
  mode _ := 0
  instants j := j
  dwellTime := 1

/-- `staticUnitSignal` satisfies `IsPiecewiseConstant`. -/
theorem staticUnitSignal_isPiecewiseConstant : IsPiecewiseConstant staticUnitSignal := by
  rw [isPiecewiseConstant_iff]
  refine ⟨by norm_num [staticUnitSignal], by simp [staticUnitSignal], fun j ↦ ?_, fun _ _ _ ↦ rfl⟩
  simp only [staticUnitSignal]; push_cast; linarith

/-- `staticTwoFollowerNetwork` has an undirected follower graph along `staticUnitSignal`. -/
theorem staticTwoFollowerNetwork_isUndirected :
    IsUndirectedFollowerGraph staticTwoFollowerNetwork staticUnitSignal := by
  rw [isUndirectedFollowerGraph_iff]; intro _ _ i j hij; rw [followerDigraph_adj] at hij ⊢
  fin_cases i <;> fin_cases j <;> simp [staticTwoFollowerNetwork, staticTwoFollowerGraph] at hij ⊢

/-- `staticTwoFollowerNetwork` is jointly connected over consecutive unit intervals `k ↦ k`. -/
theorem staticTwoFollowerNetwork_isJointlyConnected :
    IsJointlyConnectedSwitching staticTwoFollowerNetwork staticUnitSignal (fun k ↦ k) 1 := by
  rw [isJointlyConnectedSwitching_iff]
  refine ⟨by norm_num, strictMono_id, rfl, fun k ↦ ?_, fun k i ↦ ?_⟩
  · simp only [staticUnitSignal]; push_cast; linarith
  · have hadj01 : (unionDigraph staticTwoFollowerNetwork staticUnitSignal k (k + 1)).Adj 0 1 :=
      (unionDigraph_adj _ _ _ _ 0 1).mpr ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self k⟩,
        by simp [staticTwoFollowerNetwork, staticTwoFollowerGraph]⟩
    have hadj12 : (unionDigraph staticTwoFollowerNetwork staticUnitSignal k (k + 1)).Adj 1 2 :=
      (unionDigraph_adj _ _ _ _ 1 2).mpr ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self k⟩,
        by simp [staticTwoFollowerNetwork, staticTwoFollowerGraph]⟩
    fin_cases i <;> [exact Relation.ReflTransGen.single hadj01;
      exact (Relation.ReflTransGen.single hadj01).tail hadj12]

/-- **Counterexample for `\eqref{eq-delta-def}`**: on the static connected 2-follower network, all
standing assumptions hold while every `kernelProjProd ... k` is `0` and the LUB equals `0`. -/
theorem errata_lemma_1_static_delta_max_eq_zero :
    IsPiecewiseConstant staticUnitSignal ∧
    IsUndirectedFollowerGraph staticTwoFollowerNetwork staticUnitSignal ∧
    IsJointlyConnectedSwitching staticTwoFollowerNetwork staticUnitSignal (fun k ↦ k) 1 ∧
    (∀ k : ℕ, kernelProjProd staticTwoFollowerNetwork staticUnitSignal
      staticUnitSignal_isPiecewiseConstant staticTwoFollowerNetwork_isUndirected
      (fun k ↦ k) k = 0) ∧
    IsLUB (Set.range fun k : ℕ ↦ ‖kernelProjProd staticTwoFollowerNetwork staticUnitSignal
      staticUnitSignal_isPiecewiseConstant staticTwoFollowerNetwork_isUndirected
      (fun k ↦ k) k‖) 0 := by
  have hsymm : (followerDigraph staticTwoFollowerGraph).IsSymmetric := by
    intro i j hij; rw [followerDigraph_adj] at hij ⊢
    fin_cases i <;> fin_cases j <;> simp [staticTwoFollowerGraph] at hij ⊢
  have hreach : ∀ i : Fin 2, Relation.ReflTransGen staticTwoFollowerGraph.Adj 0 i.succ := by
    have h01 : staticTwoFollowerGraph.Adj 0 1 := by simp [staticTwoFollowerGraph]
    have h12 : staticTwoFollowerGraph.Adj 1 2 := by simp [staticTwoFollowerGraph]
    intro i; fin_cases i <;> [exact Relation.ReflTransGen.single h01;
      exact (Relation.ReflTransGen.single h01).tail h12]
  have hprod0 : ∀ k : ℕ, kernelProjProd staticTwoFollowerNetwork staticUnitSignal
      staticUnitSignal_isPiecewiseConstant staticTwoFollowerNetwork_isUndirected
      (fun k ↦ k) k = 0 := fun k ↦ by
    rw [kernelProjProd_def, leftProd_succ_right _ le_rfl, leftProd_of_le _ le_rfl, Matrix.mul_one,
      kernelProjSeq_def]
    exact (remark_3_static_graph_posDef_and_proj_zero staticTwoFollowerGraph hsymm hreach _).2.2
  refine ⟨staticUnitSignal_isPiecewiseConstant, staticTwoFollowerNetwork_isUndirected,
    staticTwoFollowerNetwork_isJointlyConnected, hprod0, ?_⟩
  rw [show (Set.range fun k : ℕ ↦ ‖kernelProjProd staticTwoFollowerNetwork staticUnitSignal
      staticUnitSignal_isPiecewiseConstant staticTwoFollowerNetwork_isUndirected
      (fun k ↦ k) k‖) = {0} by ext y; simp [hprod0]]
  exact isLUB_singleton

end ErrataCounterexample

/-! ### 4. Alternating Two-Follower Switching Witness with Arbitrary Dwell Time `τ > 0` -/

section NonVacuityWitness

/-- Two-mode digraph family on one leader (`0`) and two followers (`1`, `2`) where mode `0`
connects `0 → 1` and mode `1` connects `1 ↔ 2`. -/
def twoFollowerModeGraph : Fin 2 → Digraph (Fin 3)
  | 0 => ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  | 1 => ⟨fun u v ↦ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)⟩

/-- Two-follower, two-mode switching network (`N = 2, n₀ = 2`). -/
def twoFollowerNetwork : SwitchingNetwork 2 2 := ⟨twoFollowerModeGraph⟩

/-- Alternating switching signal between modes `0` and `1` with dwell time `τ` (`t_j = j * τ`). -/
noncomputable def twoFollowerScaledSignal (τ : ℝ) : SwitchingSignal 2 where
  mode t := ⟨Nat.floor (t / τ) % 2, Nat.mod_lt _ (by decide)⟩
  instants j := (j : ℝ) * τ
  dwellTime := τ

/-- Definitional unfolding of `twoFollowerScaledSignal`. -/
theorem twoFollowerScaledSignal_def (τ : ℝ) : twoFollowerScaledSignal τ =
    ⟨fun t ↦ ⟨Nat.floor (t / τ) % 2, Nat.mod_lt _ (by decide)⟩, fun j ↦ (j : ℝ) * τ, τ⟩ := by rfl

/-- Unit-dwell alternating switching signal (`τ = 1`) between modes `0` and `1`. -/
noncomputable def twoFollowerSignal : SwitchingSignal 2 := twoFollowerScaledSignal 1

/-- Definitional unfolding of `twoFollowerSignal`. -/
theorem twoFollowerSignal_def : twoFollowerSignal = twoFollowerScaledSignal 1 := by rfl

/-- For every `τ > 0`, `twoFollowerScaledSignal τ` satisfies `IsPiecewiseConstant`. -/
theorem twoFollowerScaledSignal_isPiecewiseConstant {τ : ℝ} (hτ : 0 < τ) :
    IsPiecewiseConstant (twoFollowerScaledSignal τ) := by
  rw [isPiecewiseConstant_iff]
  refine ⟨hτ, by simp [twoFollowerScaledSignal_def], fun j ↦ ?_, fun j s ⟨hs0, hs1⟩ ↦ ?_⟩
  · simp only [twoFollowerScaledSignal_def]; push_cast; linarith
  · simp only [twoFollowerScaledSignal_def] at hs0 hs1 ⊢; push_cast at hs1
    have hs_div0 : 0 ≤ s / τ := div_nonneg (le_trans (by positivity) hs0) hτ.le
    have hfl_s : Nat.floor (s / τ) = j :=
      (Nat.floor_eq_iff hs_div0).mpr ⟨(le_div_iff₀ hτ).mpr hs0, (div_lt_iff₀ hτ).mpr hs1⟩
    have hfl_j : Nat.floor ((j : ℝ) * τ / τ) = j := by
      rw [mul_div_cancel_right₀ _ hτ.ne', Nat.floor_natCast]
    simp [hfl_s, hfl_j]

/-- `twoFollowerSignal` satisfies `IsPiecewiseConstant`. -/
theorem twoFollowerSignal_isPiecewiseConstant : IsPiecewiseConstant twoFollowerSignal := by
  rw [twoFollowerSignal_def]; exact twoFollowerScaledSignal_isPiecewiseConstant zero_lt_one

/-- `twoFollowerNetwork` has an undirected follower graph along `twoFollowerScaledSignal τ`. -/
theorem twoFollowerNetwork_isUndirected_scaled (τ : ℝ) :
    IsUndirectedFollowerGraph twoFollowerNetwork (twoFollowerScaledSignal τ) := by
  rw [isUndirectedFollowerGraph_iff]; intro t _ i j hij; rw [followerDigraph_adj] at hij ⊢
  rcases Fin.exists_fin_two.mp ⟨(twoFollowerScaledSignal τ).mode t, rfl⟩ with h0 | h1
  · rw [h0] at hij ⊢; fin_cases i <;> fin_cases j <;>
      simp [twoFollowerNetwork, twoFollowerModeGraph] at hij ⊢
  · rw [h1] at hij ⊢; fin_cases i <;> fin_cases j <;>
      simp [twoFollowerNetwork, twoFollowerModeGraph] at hij ⊢

/-- `twoFollowerNetwork` has an undirected follower graph along `twoFollowerSignal`. -/
theorem twoFollowerNetwork_isUndirected :
    IsUndirectedFollowerGraph twoFollowerNetwork twoFollowerSignal := by
  rw [twoFollowerSignal_def]; exact twoFollowerNetwork_isUndirected_scaled 1

private lemma twoFollowerScaledSignal_mode_even {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    (twoFollowerScaledSignal τ).mode ((twoFollowerScaledSignal τ).instants (2 * k)) = 0 := by
  ext; simp only [twoFollowerScaledSignal_def, Fin.val_mk, Fin.val_zero]
  rw [mul_div_cancel_right₀ _ hτ.ne', Nat.floor_natCast]; omega

private lemma twoFollowerScaledSignal_mode_odd {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    (twoFollowerScaledSignal τ).mode ((twoFollowerScaledSignal τ).instants (2 * k + 1)) = 1 := by
  ext; simp only [twoFollowerScaledSignal_def, Fin.val_mk, Fin.val_one]
  rw [mul_div_cancel_right₀ _ hτ.ne', Nat.floor_natCast]; omega

/-- For every `τ > 0`, `twoFollowerNetwork` is jointly connected along `twoFollowerScaledSignal τ`
with subsequence `k ↦ 2 * k` and joint-connectivity horizon `2 * τ`. -/
theorem twoFollowerNetwork_isJointlyConnected_scaled {τ : ℝ} (hτ : 0 < τ) :
    IsJointlyConnectedSwitching twoFollowerNetwork (twoFollowerScaledSignal τ)
      (fun k ↦ 2 * k) (2 * τ) := by
  rw [isJointlyConnectedSwitching_iff]
  refine ⟨by linarith, strictMono_nat_of_lt_succ fun k ↦ by omega, rfl, fun k ↦ ?_, fun k i ↦ ?_⟩
  · simp only [twoFollowerScaledSignal_def]; push_cast; linarith
  · have hm0 := twoFollowerScaledSignal_mode_even hτ k
    have hm1 := twoFollowerScaledSignal_mode_odd hτ k
    have hadj01 : (unionDigraph twoFollowerNetwork (twoFollowerScaledSignal τ)
        (2 * k) (2 * (k + 1))).Adj 0 1 := (unionDigraph_adj _ _ _ _ 0 1).mpr
      ⟨2 * k, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩,
        by simp [twoFollowerNetwork, hm0, twoFollowerModeGraph]⟩
    have hadj12 : (unionDigraph twoFollowerNetwork (twoFollowerScaledSignal τ)
        (2 * k) (2 * (k + 1))).Adj 1 2 := (unionDigraph_adj _ _ _ _ 1 2).mpr
      ⟨2 * k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        by simp [twoFollowerNetwork, hm1, twoFollowerModeGraph]⟩
    fin_cases i <;> [exact Relation.ReflTransGen.single hadj01;
      exact (Relation.ReflTransGen.single hadj01).tail hadj12]

/-- `twoFollowerNetwork` is jointly connected along `twoFollowerSignal` with period `2`. -/
theorem twoFollowerNetwork_isJointlyConnected :
    IsJointlyConnectedSwitching twoFollowerNetwork twoFollowerSignal (fun k ↦ 2 * k) 2 := by
  rw [twoFollowerSignal_def, show (2 : ℝ) = 2 * 1 by ring]
  exact twoFollowerNetwork_isJointlyConnected_scaled zero_lt_one

/-- Explicit evaluation of the mode-`0` kernel projection `P_0 = diag(0, 1)`. -/
theorem orthProjKer_twoFollowerModeGraph_zero
    (hH : (leaderFollowerMatrix (twoFollowerModeGraph 0)).IsSymm) :
    orthProjKer (leaderFollowerMatrix (twoFollowerModeGraph 0)) hH =
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 1 else 0 := by
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 1 else 0
  refine orthProjKer_eq_of_isSymm_idemp_ker _ hH ?_ ?_ fun x ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · have hP₀x : P₀ *ᵥ x = x ↔ x 0 = 0 := by
      rw [funext_iff, Fin.forall_fin_two]; dsimp only [P₀]
      simp [Matrix.mulVec, dotProduct, eq_comm]
    have hHx : leaderFollowerMatrix (twoFollowerModeGraph 0) *ᵥ x = 0 ↔ x 0 = 0 := by
      rw [funext_iff, Fin.forall_fin_two]
      simp only [leaderFollowerMatrix_mulVec_apply, Pi.zero_apply, Fin.sum_univ_two, Fin.isValue]
      rw [show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl,
        adjEntry_eq_zero (by simp), adjEntry_eq_zero (by simp [twoFollowerModeGraph]),
        adjEntry_eq_one (by decide) (by simp [twoFollowerModeGraph]),
        adjEntry_eq_zero (by simp [twoFollowerModeGraph]), adjEntry_eq_zero (by simp),
        adjEntry_eq_zero (by simp [twoFollowerModeGraph])]
      simp
    exact hP₀x.trans hHx.symm

/-- Explicit evaluation of the mode-`1` kernel projection `P_1 = (1/2) * 1_{2×2}`. -/
theorem orthProjKer_twoFollowerModeGraph_one
    (hH : (leaderFollowerMatrix (twoFollowerModeGraph 1)).IsSymm) :
    orthProjKer (leaderFollowerMatrix (twoFollowerModeGraph 1)) hH =
      Matrix.of fun _ _ : Fin 2 ↦ (1 / 2 : ℝ) := by
  let P₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ : Fin 2 ↦ (1 / 2 : ℝ)
  refine orthProjKer_eq_of_isSymm_idemp_ker _ hH ?_ ?_ fun x ↦ ?_
  · ext i j; simp
  · ext i j; simp [Matrix.mul_apply]
  · have hP₁x : P₁ *ᵥ x = x ↔ x 0 = x 1 := by
      rw [funext_iff, Fin.forall_fin_two]
      simp only [P₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
      constructor <;> intro h <;> [linarith [h.1, h.2]; exact ⟨by linarith, by linarith⟩]
    have hHx : leaderFollowerMatrix (twoFollowerModeGraph 1) *ᵥ x = 0 ↔ x 0 = x 1 := by
      rw [funext_iff, Fin.forall_fin_two]
      simp only [leaderFollowerMatrix_mulVec_apply, Pi.zero_apply, Fin.sum_univ_two, Fin.isValue]
      rw [show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl,
        adjEntry_eq_zero (by simp), adjEntry_eq_one (by decide) (by simp [twoFollowerModeGraph]),
        adjEntry_eq_zero (by simp [twoFollowerModeGraph]),
        adjEntry_eq_one (by decide) (by simp [twoFollowerModeGraph]), adjEntry_eq_zero (by simp),
        adjEntry_eq_zero (by simp [twoFollowerModeGraph])]
      constructor <;> intro h <;> [linarith [h.1]; exact ⟨by linarith, by linarith⟩]
    exact hP₁x.trans hHx.symm

/-- Explicit quantitative contraction bound for `twoFollowerScaledSignal τ` (`τ > 0`): every
epoch projection product has Euclidean operator norm at most `3 / 4`. -/
theorem twoFollowerScaledSignal_contraction_le_three_fourths {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    ‖kernelProjProd twoFollowerNetwork (twoFollowerScaledSignal τ)
      (twoFollowerScaledSignal_isPiecewiseConstant hτ)
      (twoFollowerNetwork_isUndirected_scaled τ) (fun k ↦ 2 * k) k‖ ≤ 3 / 4 := by
  set hSτ := twoFollowerScaledSignal_isPiecewiseConstant hτ
  set hundτ := twoFollowerNetwork_isUndirected_scaled τ
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 1 else 0
  let P₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ : Fin 2 ↦ (1 / 2 : ℝ)
  have hseq0 : kernelProjSeq twoFollowerNetwork (twoFollowerScaledSignal τ) hSτ hundτ
      (2 * k) = P₀ := by
    rw [kernelProjSeq_def]
    have hG0 : twoFollowerNetwork.graph
        ((twoFollowerScaledSignal τ).mode ((twoFollowerScaledSignal τ).instants (2 * k))) =
        twoFollowerModeGraph 0 := by rw [twoFollowerScaledSignal_mode_even hτ k]; rfl
    have hH0 : (leaderFollowerMatrix (twoFollowerModeGraph 0)).IsSymm :=
      hG0 ▸ isSymm_leaderFollowerMatrix _ _ hSτ hundτ (2 * k)
    have hcongr : orthProjKer (leaderFollowerMatrix (twoFollowerNetwork.graph
        ((twoFollowerScaledSignal τ).mode ((twoFollowerScaledSignal τ).instants (2 * k)))))
        (isSymm_leaderFollowerMatrix _ _ hSτ hundτ (2 * k)) =
        orthProjKer (leaderFollowerMatrix (twoFollowerModeGraph 0)) hH0 := by
      congr 1; exact congrArg leaderFollowerMatrix hG0
    exact hcongr.trans (orthProjKer_twoFollowerModeGraph_zero hH0)
  have hseq1 : kernelProjSeq twoFollowerNetwork (twoFollowerScaledSignal τ) hSτ hundτ
      (2 * k + 1) = P₁ := by
    rw [kernelProjSeq_def]
    have hG1 : twoFollowerNetwork.graph
        ((twoFollowerScaledSignal τ).mode ((twoFollowerScaledSignal τ).instants (2 * k + 1))) =
        twoFollowerModeGraph 1 := by rw [twoFollowerScaledSignal_mode_odd hτ k]; rfl
    have hH1 : (leaderFollowerMatrix (twoFollowerModeGraph 1)).IsSymm :=
      hG1 ▸ isSymm_leaderFollowerMatrix _ _ hSτ hundτ (2 * k + 1)
    have hcongr : orthProjKer (leaderFollowerMatrix (twoFollowerNetwork.graph
        ((twoFollowerScaledSignal τ).mode ((twoFollowerScaledSignal τ).instants (2 * k + 1)))))
        (isSymm_leaderFollowerMatrix _ _ hSτ hundτ (2 * k + 1)) =
        orthProjKer (leaderFollowerMatrix (twoFollowerModeGraph 1)) hH1 := by
      congr 1; exact congrArg leaderFollowerMatrix hG1
    exact hcongr.trans (orthProjKer_twoFollowerModeGraph_one hH1)
  have hprod : kernelProjProd twoFollowerNetwork (twoFollowerScaledSignal τ) hSτ hundτ
      (fun k ↦ 2 * k) k = P₁ * P₀ := by
    rw [kernelProjProd_def, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      leftProd_succ_right _ (by omega), leftProd_succ_right _ le_rfl,
      leftProd_of_le _ le_rfl, Matrix.mul_one, hseq1, hseq0]
  rw [hprod, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  set y := WithLp.ofLp x
  have hnorm_lhs : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (P₁ * P₀) x‖ ^ 2 =
      ((P₁ * P₀) *ᵥ y) 0 ^ 2 + ((P₁ * P₀) *ᵥ y) 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [y, Real.norm_eq_abs]
  have hnorm_rhs : ‖x‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [y, Real.norm_eq_abs]
  have hvec0 : ((P₁ * P₀) *ᵥ y) 0 = y 1 / 2 := by
    rw [← Matrix.mulVec_mulVec]; dsimp only [P₁, P₀]; simp [Matrix.mulVec, dotProduct]; ring
  have hvec1 : ((P₁ * P₀) *ᵥ y) 1 = y 1 / 2 := by
    rw [← Matrix.mulVec_mulVec]; dsimp only [P₁, P₀]; simp [Matrix.mulVec, dotProduct]; ring
  rw [hnorm_lhs, hnorm_rhs, hvec0, hvec1]
  nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

/-- Concrete non-vacuity witness: a two-follower, two-mode switching network where neither mode
connects all followers to the leader individually, yet `IsPiecewiseConstant`,
`IsUndirectedFollowerGraph`, `IsJointlyConnectedSwitching`, and `0 < δ < 1` hold simultaneously. -/
theorem exists_twoFollower_jointlyConnected_contraction : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
    ∀ k : ℕ, ‖kernelProjProd twoFollowerNetwork twoFollowerSignal
      twoFollowerSignal_isPiecewiseConstant twoFollowerNetwork_isUndirected
      (fun k ↦ 2 * k) k‖ ≤ δ :=
  lemma_1_connect_graph (by decide) twoFollowerNetwork twoFollowerSignal
    twoFollowerSignal_isPiecewiseConstant twoFollowerNetwork_isUndirected
    twoFollowerNetwork_isJointlyConnected

end NonVacuityWitness

end Papers.arxiv_2602_07975
