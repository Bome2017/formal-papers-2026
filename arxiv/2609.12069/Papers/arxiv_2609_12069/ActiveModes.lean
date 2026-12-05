module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fay, Oron Sabag, "Feedback Capacity
   of Stationary Gaussian Channels: An Optimal Schalkwijk-Kailath Scheme", arXiv:2609.12069
   (v1), https://arxiv.org/abs/2609.12069. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2609_12069.StateSpaceModel

import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Active Modes, Reduced Eigendecomposition, Real Modal Decomposition, and Feedback Capacity

Formalizes Section IV-C Lemma 5 and supporting spectral/modal
decompositions from *Feedback Capacity of Stationary Gaussian Channels: An Optimal
Schalkwijk–Kailath Scheme* (David Fay and Oron Sabag, `arXiv:2609.12069v1`, standard Lean axioms):

1. **Active feedback, closed-loop dynamics, and reduced eigendecomposition**: `activeFeedbackH`
   ($\tilde{H} = H + \Gamma \widehat{\Sigma}^\dagger$), `activeClosedLoopFp` ($F_p = F - K_p
   \tilde{H}$), and `exists_reduced_eigendecomp_of_posSemidef` ($\widehat{\Sigma} = U \Lambda
   U^\top$ with $U^\top U = I_r$, $\Lambda \succ 0$, $U U^\top = \widehat{\Sigma}
   \widehat{\Sigma}^\dagger$, $\widehat{\Sigma}^\dagger = U \Lambda^{-1} U^\top$).
2. **Real modal decomposition (`exists_real_modal_decomp`)**: similarity $A = T J T^{-1}$ with
   decreasing-modulus lower block-triangular $J$, $\sum_{j=1}^r \log \rho_j = \log |\det J|$, and
   row bound $\|e_j^\top J^{-m}\|_2 \le c (m + 1)^{r - 1} \rho_j^{-m}$.
3. **Rectangular modal left pseudoinverse (`modalLeftPseudoInverse`)**: $W^\dagger = (W^\top W)^{-1}
   W^\top$ for $W = U T$, Gram positivity, $W^\dagger W = I_r$, and $W W^\dagger = U U^\top$.
4. **Active-mode properties (`activeModes_properties`, Lemma 5)**: proves (i) $F_p W = W J$ and
   $J$ invertible, (ii) $J$ antistable, (iii) $J_Y = W^\dagger (F - K_Y \tilde{H}) W$ Schur stable,
   and (iv) $C_{\mathrm{FB}}(P) = \log |\det J| = \sum_{j=1}^r \log \rho_j$.

## Main declarations

- `Papers.arxiv_2609_12069.activeFeedbackH`, `Papers.arxiv_2609_12069.activeClosedLoopFp`,
  `Papers.arxiv_2609_12069.exists_reduced_eigendecomp_of_posSemidef`.
- `Papers.arxiv_2609_12069.exists_real_modal_decomp`.
- `Papers.arxiv_2609_12069.modalLeftPseudoInverse`, `Papers.arxiv_2609_12069.posDef_modal_gram`,
  `Papers.arxiv_2609_12069.modalLeftPseudoInverse_mul_self`,
  `Papers.arxiv_2609_12069.self_mul_modalLeftPseudoInverse`,
  `Papers.arxiv_2609_12069.isSymm_self_mul_modalLeftPseudoInverse`.
- `Papers.arxiv_2609_12069.activeModes_properties`.

## Source correspondence

- Section IV-A (`\eqref{eq:noise_driven_difference}`) & Section IV-C:
  `activeFeedbackH`, `activeClosedLoopFp`, `exists_reduced_eigendecomp_of_posSemidef`,
  `exists_real_modal_decomp`, `modalLeftPseudoInverse`.
- Section IV-C Lemma 5: `activeModes_properties`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix
open scoped Topology Matrix MatrixOrder

namespace Papers.arxiv_2609_12069

/-! ### Section 1: Active feedback matrix, closed-loop $F_p$, and reduced eigendecomposition -/

/-- Effective feedback observation matrix $\tilde{H} = H + \Gamma \widehat{\Sigma}^\dagger$. -/
noncomputable def activeFeedbackH {d : ℕ} (H Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin 1) (Fin d) ℝ :=
  H + Γ * Sigmahat.hermitianPseudoInverse

/-- Definitional formula for `activeFeedbackH`. -/
theorem activeFeedbackH_def {d : ℕ} (H Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) :
    activeFeedbackH H Γ Sigmahat = H + Γ * Sigmahat.hermitianPseudoInverse := rfl

/-- Entrywise evaluation of `activeFeedbackH`. -/
@[simp, grind =]
theorem activeFeedbackH_apply {d : ℕ} (H Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) (i : Fin 1) (j : Fin d) :
    activeFeedbackH H Γ Sigmahat i j = H i j + (Γ * Sigmahat.hermitianPseudoInverse) i j := rfl

/-- Closed-loop state transition matrix $F_p = F - K_p \tilde{H}$ under active feedback. -/
noncomputable def activeClosedLoopFp {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (H : Matrix (Fin 1) (Fin d) ℝ) (Kp : Matrix (Fin d) (Fin 1) ℝ)
    (Γ : Matrix (Fin 1) (Fin d) ℝ) (Sigmahat : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  F - Kp * activeFeedbackH H Γ Sigmahat

/-- Definitional formula for `activeClosedLoopFp`. -/
theorem activeClosedLoopFp_def {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (H : Matrix (Fin 1) (Fin d) ℝ) (Kp : Matrix (Fin d) (Fin 1) ℝ)
    (Γ : Matrix (Fin 1) (Fin d) ℝ) (Sigmahat : Matrix (Fin d) (Fin d) ℝ) :
    activeClosedLoopFp F H Kp Γ Sigmahat = F - Kp * activeFeedbackH H Γ Sigmahat := rfl

/-- Entrywise evaluation of `activeClosedLoopFp`. -/
@[simp, grind =]
theorem activeClosedLoopFp_apply {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (H : Matrix (Fin 1) (Fin d) ℝ) (Kp : Matrix (Fin d) (Fin 1) ℝ)
    (Γ : Matrix (Fin 1) (Fin d) ℝ) (Sigmahat : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    activeClosedLoopFp F H Kp Γ Sigmahat i j =
      F i j - (Kp * activeFeedbackH H Γ Sigmahat) i j := rfl

private lemma isSymm_mul_self_mul_transpose {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.IsSymm) : (U * M * Uᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hM.eq, Matrix.mul_assoc]

private lemma hermitianPseudoInverse_mul_posDef_mul_transpose {d r : ℕ}
    {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    {Lambda : Matrix (Fin r) (Fin r) ℝ} (hL : Lambda.PosDef) :
    (U * Lambda * Uᵀ).hermitianPseudoInverse = U * Lambda⁻¹ * Uᵀ := by
  have hLL : Lambda * Lambda⁻¹ = 1 := mul_nonsing_inv Lambda hL.det_pos.ne'.isUnit
  have hLL' : Lambda⁻¹ * Lambda = 1 := nonsing_inv_mul Lambda hL.det_pos.ne'.isUnit
  have hA_herm : (U * Lambda * Uᵀ).IsHermitian :=
    isHermitian_iff_isSymm.mpr (isSymm_mul_self_mul_transpose U hL.isHermitian.isSymm)
  have h1 : (U * Lambda * Uᵀ) * (U * Lambda⁻¹ * Uᵀ) * (U * Lambda * Uᵀ) = U * Lambda * Uᵀ := by
    calc (U * Lambda * Uᵀ) * (U * Lambda⁻¹ * Uᵀ) * (U * Lambda * Uᵀ)
        = U * (Lambda * (Uᵀ * U) * Lambda⁻¹ * (Uᵀ * U) * Lambda) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * Lambda * Uᵀ := by simp [hU, hLL, Matrix.mul_assoc]
  have h2 : (U * Lambda⁻¹ * Uᵀ) * (U * Lambda * Uᵀ) * (U * Lambda⁻¹ * Uᵀ) = U * Lambda⁻¹ * Uᵀ := by
    calc (U * Lambda⁻¹ * Uᵀ) * (U * Lambda * Uᵀ) * (U * Lambda⁻¹ * Uᵀ)
        = U * (Lambda⁻¹ * (Uᵀ * U) * Lambda * (Uᵀ * U) * Lambda⁻¹) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * Lambda⁻¹ * Uᵀ := by simp [hU, hLL', Matrix.mul_assoc]
  have hUUt : (U * Uᵀ).IsHermitian := by
    rw [isHermitian_iff_isSymm]
    simpa [Matrix.mul_one] using isSymm_mul_self_mul_transpose U isSymm_one
  have h3 : ((U * Lambda * Uᵀ) * (U * Lambda⁻¹ * Uᵀ)).IsHermitian := by
    have hprod : (U * Lambda * Uᵀ) * (U * Lambda⁻¹ * Uᵀ) = U * Uᵀ := by
      calc (U * Lambda * Uᵀ) * (U * Lambda⁻¹ * Uᵀ) = U * (Lambda * (Uᵀ * U) * Lambda⁻¹) * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * Uᵀ := by simp [hU, hLL]
    rwa [hprod]
  have h4 : ((U * Lambda⁻¹ * Uᵀ) * (U * Lambda * Uᵀ)).IsHermitian := by
    have hprod : (U * Lambda⁻¹ * Uᵀ) * (U * Lambda * Uᵀ) = U * Uᵀ := by
      calc (U * Lambda⁻¹ * Uᵀ) * (U * Lambda * Uᵀ) = U * (Lambda⁻¹ * (Uᵀ * U) * Lambda) * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * Uᵀ := by simp [hU, hLL']
    rwa [hprod]
  exact (eq_hermitianPseudoInverse_of_penrose hA_herm h1 h2 h3 h4).symm

/-- Reduced eigendecomposition / singular-value factorization of a real positive-semidefinite
matrix $\widehat{\Sigma} \in \mathbb{R}^{d \times d}$: there exist $r \in \mathbb{N}$,
$U \in \mathbb{R}^{d \times r}$ with $U^\top U = I_r$, and $\Lambda \in \mathbb{R}^{r \times r}
\succ 0$ such that $\widehat{\Sigma} = U \Lambda U^\top$,
$U U^\top = \widehat{\Sigma}\widehat{\Sigma}^\dagger$,
$\widehat{\Sigma}^\dagger = U \Lambda^{-1} U^\top$, and $U^\top \widehat{\Sigma} U = \Lambda$. -/
theorem exists_reduced_eigendecomp_of_posSemidef {d : ℕ}
    {Sigmahat : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigmahat.PosSemidef) :
    ∃ (r : ℕ) (U : Matrix (Fin d) (Fin r) ℝ) (Lambda : Matrix (Fin r) (Fin r) ℝ),
      Uᵀ * U = 1 ∧
      Lambda.PosDef ∧
      Sigmahat = U * Lambda * Uᵀ ∧
      U * Uᵀ = Sigmahat.hermitianRangeProj ∧
      Sigmahat.hermitianPseudoInverse = U * Lambda⁻¹ * Uᵀ ∧
      Uᵀ * Sigmahat * U = Lambda := by
  classical
  have hH : Sigmahat.IsHermitian := hSigma.isHermitian
  let V : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let ev : Fin d → ℝ := hH.eigenvalues
  have hVtV : Vᵀ * V = 1 := by
    have hstar : star V = Vᵀ := conjTranspose_eq_transpose_of_trivial V
    rw [← hstar]; exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let PosIdx := {i : Fin d // 0 < ev i}
  let r : ℕ := Fintype.card PosIdx
  let e : Fin r ≃ PosIdx := (Fintype.equivFin PosIdx).symm
  let U : Matrix (Fin d) (Fin r) ℝ := Matrix.of fun i j ↦ V i (e j).1
  let Lambda : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun j ↦ ev (e j).1
  have hUtU : Uᵀ * U = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, transpose_apply, U, of_apply]
    have hdot : (∑ x : Fin d, V x (e j₁).1 * V x (e j₂).1) = (Vᵀ * V) (e j₁).1 (e j₂).1 := by
      simp [Matrix.mul_apply]
    rw [hdot, hVtV]
    simp only [Matrix.one_apply]
    by_cases hj : j₁ = j₂
    · simp [hj]
    · have hne : (e j₁).1 ≠ (e j₂).1 := fun h ↦ hj (e.injective (Subtype.ext h))
      simp [hj, hne]
  have hL_pos : Lambda.PosDef := posDef_diagonal_iff.mpr fun j ↦ (e j).2
  have hfac : Sigmahat = U * Lambda * Uᵀ := by
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    change Sigmahat = V * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star V at hspec
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial V] at hspec
    ext i₁ i₂
    have hent := congrFun (congrFun hspec i₁) i₂
    simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
      transpose_apply, U, Lambda, of_apply] at hent ⊢
    rw [hent]
    have hsub : (∑ x : Fin d, V i₁ x * ev x * V i₂ x) =
        ∑ x : PosIdx, V i₁ x.1 * ev x.1 * V i₂ x.1 := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun x : Fin d ↦ 0 < ev x) Finset.univ)]
      · symm
        refine Finset.sum_bij (fun (x : PosIdx) _ ↦ x.1)
          (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      · intro x _ hx
        have hev0 : ev x = 0 := le_antisymm (not_lt.mp (by simpa using hx))
          (hSigma.eigenvalues_nonneg x)
        simp [hev0]
    rw [hsub]
    refine (Equiv.sum_comp e fun x : PosIdx ↦ V i₁ x.1 * ev x.1 * V i₂ x.1).symm
  have hpinv : Sigmahat.hermitianPseudoInverse = U * Lambda⁻¹ * Uᵀ := by
    rw [hfac]; exact hermitianPseudoInverse_mul_posDef_mul_transpose hUtU hL_pos
  have hrange : U * Uᵀ = Sigmahat.hermitianRangeProj := by
    rw [hermitianRangeProj_def, hpinv]; nth_rw 1 [hfac]
    have hLL : Lambda * Lambda⁻¹ = 1 := mul_nonsing_inv Lambda hL_pos.det_pos.ne'.isUnit
    calc U * Uᵀ = U * (Lambda * (Uᵀ * U) * Lambda⁻¹) * Uᵀ := by simp [hUtU, hLL]
      _ = (U * Lambda * Uᵀ) * (U * Lambda⁻¹ * Uᵀ) := by simp only [Matrix.mul_assoc]
  have hconj : Uᵀ * Sigmahat * U = Lambda := by
    calc Uᵀ * Sigmahat * U = (Uᵀ * U) * Lambda * (Uᵀ * U) := by
          rw [hfac]; simp only [Matrix.mul_assoc]
      _ = Lambda := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  exact ⟨r, U, Lambda, hUtU, hL_pos, hfac, hrange, hpinv, hconj⟩

/-! ### Section 2: Real modal decomposition with decreasing-modulus blocks -/

private lemma map_ofReal_mul {m n p : Type*} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofRealHom = A.map Complex.ofRealHom * B.map Complex.ofRealHom := by
  ext i j; simp [Matrix.mul_apply]

private lemma spectrum_transpose_map_ofReal {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    spectrum ℂ (Aᵀ.map Complex.ofRealHom) = spectrum ℂ (A.map Complex.ofRealHom) := by
  ext μ; simp only [spectrum.mem_iff, not_iff_not, Matrix.isUnit_iff_isUnit_det]
  have htr : (algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) μ - Aᵀ.map Complex.ofRealHom) =
      (algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) μ - A.map Complex.ofRealHom)ᵀ := by
    ext i j; simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, eq_comm]
  rw [htr, det_transpose]

private lemma spectrum_map_ofReal_similar {m : Type*} [Fintype m] [DecidableEq m]
    (B L S Sinv : Matrix m m ℝ) (hSS : Sinv * S = 1) (hB : Sinv * B * S = L) :
    spectrum ℂ (L.map Complex.ofRealHom) = spectrum ℂ (B.map Complex.ofRealHom) := by
  let Sℂ : Matrix m m ℂ := S.map Complex.ofRealHom
  let Sinvℂ : Matrix m m ℂ := Sinv.map Complex.ofRealHom
  let Bℂ : Matrix m m ℂ := B.map Complex.ofRealHom
  let Lℂ : Matrix m m ℂ := L.map Complex.ofRealHom
  have hSSℂ : Sinvℂ * Sℂ = 1 := by
    rw [← map_ofReal_mul, hSS]; ext i j; simp [Matrix.one_apply, apply_ite]
  have hSS'ℂ : Sℂ * Sinvℂ = 1 := mul_eq_one_comm.mp hSSℂ
  have hBℂ : Sinvℂ * Bℂ * Sℂ = Lℂ := by rw [← map_ofReal_mul, ← map_ofReal_mul, hB]
  ext μ; simp only [spectrum.mem_iff, not_iff_not, Matrix.isUnit_iff_isUnit_det]
  have hconj : algebraMap ℂ (Matrix m m ℂ) μ - Lℂ =
      Sinvℂ * (algebraMap ℂ (Matrix m m ℂ) μ - Bℂ) * Sℂ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hBℂ]; congr 1
    calc algebraMap ℂ (Matrix m m ℂ) μ = μ • (Sinvℂ * Sℂ) := by
          rw [Algebra.algebraMap_eq_smul_one, hSSℂ]
      _ = Sinvℂ * (μ • (1 : Matrix m m ℂ)) * Sℂ := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = Sinvℂ * algebraMap ℂ (Matrix m m ℂ) μ * Sℂ := by rw [← Algebra.algebraMap_eq_smul_one]
  rw [hconj, det_mul, det_mul, mul_comm (Sinvℂ.det * _), ← mul_assoc, ← det_mul, hSS'ℂ, det_one,
    one_mul]

private lemma spectrum_map_ofReal_reindex {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (L : Matrix n n ℝ) (e : n ≃ m) :
    spectrum ℂ ((L.reindex e e).map Complex.ofRealHom) = spectrum ℂ (L.map Complex.ofRealHom) := by
  ext μ; simp only [spectrum.mem_iff, not_iff_not, Matrix.isUnit_iff_isUnit_det]
  have hre : algebraMap ℂ (Matrix m m ℂ) μ - (L.reindex e e).map Complex.ofRealHom =
      (algebraMap ℂ (Matrix n n ℂ) μ - L.map Complex.ofRealHom).reindex e e := by
    ext i j; simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, e.symm.injective.eq_iff]
  rw [hre, det_reindex_self]

private lemma exists_max_modulus_eigenvalue {r : ℕ} (hr : 0 < r) (B : Matrix (Fin r) (Fin r) ℝ) :
    ∃ z ∈ spectrum ℂ (B.map Complex.ofRealHom),
      ∀ μ ∈ spectrum ℂ (B.map Complex.ofRealHom), ‖μ‖ ≤ ‖z‖ := by
  let Bℂ : Matrix (Fin r) (Fin r) ℂ := B.map Complex.ofRealHom
  have hmonic : Bℂ.charpoly.Monic := Matrix.charpoly_monic Bℂ
  have hdeg0 : Bℂ.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr hr.ne'
  obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root Bℂ.charpoly hdeg0
  let S : Finset ℂ := Bℂ.charpoly.roots.toFinset
  have hz₀S : z₀ ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hmonic.ne_zero).mpr hz₀)
  obtain ⟨z, hzS, hzmax⟩ := Finset.exists_max_image S (fun μ ↦ ‖μ‖) ⟨z₀, hz₀S⟩
  have hmem_iff : ∀ μ : ℂ, μ ∈ spectrum ℂ Bℂ ↔ μ ∈ S := fun μ ↦ by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Multiset.mem_toFinset,
      Polynomial.mem_roots hmonic.ne_zero]
  exact ⟨z, (hmem_iff z).mpr hzS, fun μ hμ ↦ hzmax μ ((hmem_iff μ).mp hμ)⟩

private noncomputable def rotScaleMat (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => -b | 1, 1 => a

private lemma rotScaleMat_mul_transpose_self (a b : ℝ) :
    rotScaleMat a b * (rotScaleMat a b)ᵀ = (a ^ 2 + b ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotScaleMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma det_rotScaleMat (a b : ℝ) : (rotScaleMat a b).det = a ^ 2 + b ^ 2 := by
  simp [rotScaleMat, Matrix.det_fin_two]; ring

private lemma isUnit_rotScaleMat {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) : IsUnit (rotScaleMat a b) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_rotScaleMat]; exact hab.isUnit)

private lemma inv_rotScaleMat {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) :
    (rotScaleMat a b)⁻¹ = (a ^ 2 + b ^ 2)⁻¹ • (rotScaleMat a b)ᵀ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, rotScaleMat_mul_transpose_self, smul_smul, inv_mul_cancel₀ hab, one_smul]

private lemma norm_toLp_two_inv_rotScaleMat_pow_mulVec {z : ℂ} (hz : z ≠ 0) (m : ℕ)
    (x : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 (((rotScaleMat z.re z.im)⁻¹ ^ m) *ᵥ x)‖ = ‖z‖⁻¹ ^ m * ‖WithLp.toLp 2 x‖ := by
  have hnsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hab : z.re ^ 2 + z.im ^ 2 ≠ 0 := by rw [hnsq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hstep : ∀ y : Fin 2 → ℝ,
      ‖WithLp.toLp 2 ((rotScaleMat z.re z.im)⁻¹ *ᵥ y)‖ = ‖z‖⁻¹ * ‖WithLp.toLp 2 y‖ := by
    intro y
    set Dinv := (rotScaleMat z.re z.im)⁻¹
    have hDinv_orth : Dinvᵀ * Dinv = (‖z‖⁻¹ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp only [Dinv]
      rw [inv_rotScaleMat hab, transpose_smul, transpose_transpose, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, rotScaleMat_mul_transpose_self, smul_smul, hnsq]
      congr 1; field_simp [norm_ne_zero_iff.mpr hz]
    have hdot : (Dinv *ᵥ y) ⬝ᵥ (Dinv *ᵥ y) = ‖z‖⁻¹ ^ 2 * (y ⬝ᵥ y) := by
      have h1 : (Dinv *ᵥ y) ⬝ᵥ (Dinv *ᵥ y) = y ⬝ᵥ ((Dinvᵀ * Dinv) *ᵥ y) := by
        simp only [dotProduct, mulVec, Matrix.mul_apply, transpose_apply, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, hDinv_orth, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin 2, ‖(Dinv *ᵥ y) i‖ ^ 2) = ‖z‖⁻¹ ^ 2 * ∑ i : Fin 2, ‖y i‖ ^ 2 := by
      simp only [Real.norm_eq_abs, sq_abs]; simpa only [dotProduct, sq] using hdot
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (norm_nonneg z))]
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', ← mulVec_mulVec, hstep, ih, pow_succ', mul_assoc]

private lemma isUnit_fromBlocks_zero₂₁ {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {D₁ : Matrix m m ℝ} {E : Matrix m n ℝ} {L₂ : Matrix n n ℝ}
    (hD₁ : IsUnit D₁) (hL₂ : IsUnit L₂) : IsUnit (Matrix.fromBlocks D₁ E 0 L₂) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁]
  exact ((Matrix.isUnit_iff_isUnit_det D₁).mp hD₁).mul ((Matrix.isUnit_iff_isUnit_det L₂).mp hL₂)

private lemma inv_fromBlocks_zero₂₁ {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {D₁ : Matrix m m ℝ} {E : Matrix m n ℝ} {L₂ : Matrix n n ℝ}
    (hD₁ : IsUnit D₁) (hL₂ : IsUnit L₂) :
    (Matrix.fromBlocks D₁ E 0 L₂)⁻¹ = Matrix.fromBlocks D₁⁻¹ (-D₁⁻¹ * E * L₂⁻¹) 0 L₂⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  have h1 : D₁ * D₁⁻¹ = 1 := mul_nonsing_inv D₁ ((Matrix.isUnit_iff_isUnit_det D₁).mp hD₁)
  have h2 : L₂ * L₂⁻¹ = 1 := mul_nonsing_inv L₂ ((Matrix.isUnit_iff_isUnit_det L₂).mp hL₂)
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h1, h2,
    ← Matrix.fromBlocks_one]
  congr 1
  calc D₁ * (-D₁⁻¹ * E * L₂⁻¹) + E * L₂⁻¹
      = -(D₁ * D₁⁻¹) * E * L₂⁻¹ + E * L₂⁻¹ := by simp [Matrix.mul_assoc]
    _ = 0 := by rw [h1]; ext i j; simp

private noncomputable def extendBasisMatrices {r k : ℕ} {fam : Fin k → (Fin r → ℝ)}
    (hli : LinearIndependent ℝ fam) (hkr : k + (r - k) = r) :
    Matrix (Fin r) (Fin k ⊕ Fin (r - k)) ℝ × Matrix (Fin k ⊕ Fin (r - k)) (Fin r) ℝ := by
  classical
  let bExt := Module.Basis.sumExtend hli
  have _ : Finite (Fin k ⊕ Module.Basis.sumExtendIndex hli) := bExt.linearIndependent.finite
  have _ : Finite (Module.Basis.sumExtendIndex hli) :=
    Finite.of_injective (Sum.inr : _ → Fin k ⊕ _) Sum.inr_injective
  let _ : Fintype (Module.Basis.sumExtendIndex hli) := Fintype.ofFinite _
  have hcard : Fintype.card (Module.Basis.sumExtendIndex hli) = r - k := by
    have hfr := Module.finrank_eq_card_basis bExt
    rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin] at hfr
    omega
  let eTail : Fin (r - k) ≃ Module.Basis.sumExtendIndex hli :=
    (Fintype.equivFinOfCardEq hcard).symm
  let b : Module.Basis (Fin k ⊕ Fin (r - k)) ℝ (Fin r → ℝ) :=
    bExt.reindex (Equiv.sumCongr (Equiv.refl (Fin k)) eTail.symm)
  exact ((Pi.basisFun ℝ (Fin r)).toMatrix b, b.toMatrix (Pi.basisFun ℝ (Fin r)))

private lemma extendBasisMatrices_spec {r k : ℕ} {fam : Fin k → (Fin r → ℝ)}
    (hli : LinearIndependent ℝ fam) (hkr : k + (r - k) = r) :
    (extendBasisMatrices hli hkr).1 * (extendBasisMatrices hli hkr).2 = 1 ∧
    (extendBasisMatrices hli hkr).2 * (extendBasisMatrices hli hkr).1 = 1 ∧
    ∀ j : Fin k, (extendBasisMatrices hli hkr).1 *ᵥ Pi.single (Sum.inl j) 1 = fam j := by
  dsimp only [extendBasisMatrices]
  refine ⟨Module.Basis.toMatrix_mul_toMatrix_flip _ _,
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, fun j ↦ ?_⟩
  ext i
  have hb_inl : (Module.Basis.sumExtend hli) (Sum.inl j) = fam j := by
    rw [Module.Basis.sumExtend, Module.Basis.reindex_apply]
    exact (Module.Basis.extend_apply_self hli.linearIndepOn_id _).trans rfl
  simp [Module.Basis.toMatrix_apply, hb_inl]

private lemma spectrum_subset_of_fromBlocks_zero₂₁ {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (D₁ : Matrix m m ℝ) (E : Matrix m n ℝ) (L₂ : Matrix n n ℝ) :
    spectrum ℂ (L₂.map Complex.ofRealHom) ⊆
      spectrum ℂ ((Matrix.fromBlocks D₁ E 0 L₂).map Complex.ofRealHom) := by
  intro μ hμ
  simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det] at hμ ⊢
  intro hunit; apply hμ
  have hblock : algebraMap ℂ (Matrix (m ⊕ n) (m ⊕ n) ℂ) μ -
      (Matrix.fromBlocks D₁ E 0 L₂).map Complex.ofRealHom =
      Matrix.fromBlocks (algebraMap ℂ (Matrix m m ℂ) μ - D₁.map Complex.ofRealHom)
        (-(E.map Complex.ofRealHom)) 0
        (algebraMap ℂ (Matrix n n ℂ) μ - L₂.map Complex.ofRealHom) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
  rw [hblock, Matrix.det_fromBlocks_zero₂₁] at hunit
  exact isUnit_of_mul_isUnit_right hunit

private def upperTriPowOffDiag {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (X₁ : Matrix m m ℝ) (Y₁ : Matrix m n ℝ) (X₂ : Matrix n n ℝ) :
    ℕ → Matrix m n ℝ
  | 0 => 0
  | k + 1 => X₁ * upperTriPowOffDiag X₁ Y₁ X₂ k + Y₁ * X₂ ^ k

private lemma fromBlocks_zero₂₁_pow {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (X₁ : Matrix m m ℝ) (Y₁ : Matrix m n ℝ) (X₂ : Matrix n n ℝ)
    (k : ℕ) :
    (Matrix.fromBlocks X₁ Y₁ 0 X₂) ^ k =
      Matrix.fromBlocks (X₁ ^ k) (upperTriPowOffDiag X₁ Y₁ X₂ k) 0 (X₂ ^ k) := by
  induction k with
  | zero => simp [upperTriPowOffDiag, Matrix.fromBlocks_one]
  | succ k ih => rw [pow_succ', ih]; simp [upperTriPowOffDiag, fromBlocks_multiply, ← pow_succ']

open scoped Matrix.Norms.Frobenius in
private lemma norm_toLp_two_mulVec_le_frobenius {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (x : n → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 x‖ := by
  have hrep : M * replicateCol Unit x = replicateCol Unit (M *ᵥ x) := by
    ext i _; simp [mulVec, dotProduct, Matrix.mul_apply]
  rw [← frobenius_norm_replicateCol (ι := Unit) (M *ᵥ x),
    ← frobenius_norm_replicateCol (ι := Unit) x, ← hrep]
  exact frobenius_norm_mul M (replicateCol Unit x)

private lemma norm_toLp_two_sumElim_le {m n : Type*} [Fintype m] [Fintype n]
    (y : m → ℝ) (z : n → ℝ) :
    ‖WithLp.toLp 2 (Sum.elim y z)‖ ≤ ‖WithLp.toLp 2 y‖ + ‖WithLp.toLp 2 z‖ := by
  have hsq : ‖WithLp.toLp 2 (Sum.elim y z)‖ ^ 2 ≤ (‖WithLp.toLp 2 y‖ + ‖WithLp.toLp 2 z‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have hy2 : ∑ i, ‖y i‖ ^ 2 = ‖WithLp.toLp 2 y‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
    have hz2 : ∑ j, ‖z j‖ ^ 2 = ‖WithLp.toLp 2 z‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
    rw [hy2, hz2]
    nlinarith [norm_nonneg (WithLp.toLp 2 y), norm_nonneg (WithLp.toLp 2 z)]
  exact le_of_sq_le_sq hsq (add_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma exists_upper_real_modal_decomp :
    ∀ (r : ℕ) (B : Matrix (Fin r) (Fin r) ℝ),
      (∀ μ ∈ spectrum ℂ (B.map Complex.ofRealHom), 1 < ‖μ‖) →
      ∃ (S L : Matrix (Fin r) (Fin r) ℝ) (ρ : Fin r → ℝ),
        IsUnit S ∧ B = S * L * S⁻¹ ∧ (∀ j : Fin r, 1 < ρ j) ∧
        (∀ j : Fin r, ∃ μ ∈ spectrum ℂ (B.map Complex.ofRealHom), ρ j = ‖μ‖) ∧
        (∑ j : Fin r, Real.log (ρ j) = Real.log |L.det|) ∧
        (∃ c > 0, ∀ (m : ℕ) (j : Fin r),
          ‖WithLp.toLp 2 (fun i ↦ (L⁻¹ ^ m) i j)‖ ≤ c * ((m + 1 : ℝ) ^ (r - 1)) * (ρ j)⁻¹ ^ m)
  | 0, B, _ => by
    refine ⟨1, 1, Fin.elim0, isUnit_one, ?_, fun j ↦ j.elim0, fun j ↦ j.elim0, ?_,
      ⟨1, zero_lt_one, fun _ j ↦ j.elim0⟩⟩
    · ext i; exact i.elim0
    · simp
  | r + 1, B, hanti => by
    classical
    obtain ⟨z, hz_mem, hz_max⟩ := exists_max_modulus_eigenvalue (Nat.succ_pos r) B
    set ρ₁ : ℝ := ‖z‖
    have hρ₁_gt : 1 < ρ₁ := hanti z hz_mem
    have hρ₁_pos : 0 < ρ₁ := zero_lt_one.trans hρ₁_gt
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hρ₁_pos
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hz_mem
    obtain ⟨w, hw_ne, hBw⟩ := hz_mem
    let u : Fin (r + 1) → ℝ := fun i ↦ (w i).re
    let v : Fin (r + 1) → ℝ := fun i ↦ (w i).im
    have hBu : B *ᵥ u = z.re • u - z.im • v := by
      ext i; have hre := congrArg Complex.re (congrFun hBw i)
      simpa [mulVec, dotProduct, map_apply, Complex.ofRealHom_eq_coe, Complex.re_sum,
        Complex.mul_re, u, v] using hre
    have hBv : B *ᵥ v = z.im • u + z.re • v := by
      ext i; have him := congrArg Complex.im (congrFun hBw i)
      simp only [mulVec, dotProduct, map_apply, Complex.ofRealHom_eq_coe, Complex.im_sum,
        Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Pi.add_apply, u, v] at him ⊢
      rw [him, add_comm]
    have hfinish : ∀ (k r' : ℕ) (hk : 1 ≤ k) (hr'_le : r' ≤ r) (hkr : k + r' = r + 1)
        (S_blk : Matrix (Fin (r + 1)) (Fin k ⊕ Fin r') ℝ)
        (Sinv_blk : Matrix (Fin k ⊕ Fin r') (Fin (r + 1)) ℝ)
        (D₁ : Matrix (Fin k) (Fin k) ℝ) (E : Matrix (Fin k) (Fin r') ℝ)
        (L₂ : Matrix (Fin r') (Fin r') ℝ),
        S_blk * Sinv_blk = 1 → Sinv_blk * S_blk = 1 →
        Sinv_blk * B * S_blk = Matrix.fromBlocks D₁ E 0 L₂ → IsUnit D₁ →
        (∑ _ : Fin k, Real.log ρ₁) = Real.log |D₁.det| →
        (∀ (m : ℕ) (y : Fin k → ℝ), ‖WithLp.toLp 2 (D₁⁻¹ *ᵥ y)‖ = ρ₁⁻¹ * ‖WithLp.toLp 2 y‖) →
        (∀ (m : ℕ) (j₁ : Fin k),
          ‖WithLp.toLp 2 (fun i₁ ↦ (D₁⁻¹ ^ m) i₁ j₁)‖ ≤ ((m + 1 : ℝ) ^ (k - 1)) * ρ₁⁻¹ ^ m) →
        ∃ (S L : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (ρ : Fin (r + 1) → ℝ),
          IsUnit S ∧ B = S * L * S⁻¹ ∧ (∀ j : Fin (r + 1), 1 < ρ j) ∧
          (∀ j : Fin (r + 1), ∃ μ ∈ spectrum ℂ (B.map Complex.ofRealHom), ρ j = ‖μ‖) ∧
          (∑ j : Fin (r + 1), Real.log (ρ j) = Real.log |L.det|) ∧
          (∃ c > 0, ∀ (m : ℕ) (j : Fin (r + 1)),
            ‖WithLp.toLp 2 (fun i ↦ (L⁻¹ ^ m) i j)‖ ≤
              c * ((m + 1 : ℝ) ^ (r + 1 - 1)) * (ρ j)⁻¹ ^ m) := by
      intro k r' hk hr'_le hkr S_blk Sinv_blk D₁ E L₂ hSS1 hSS2 hB_blk hD₁_unit hD₁_log
        hD₁_step hD₁_col
      let eIdx : Fin k ⊕ Fin r' ≃ Fin (r + 1) := finSumFinEquiv.trans (finCongr hkr)
      have hL_spec : spectrum ℂ ((Matrix.fromBlocks D₁ E 0 L₂).map Complex.ofRealHom) =
          spectrum ℂ (B.map Complex.ofRealHom) := by
        let S0 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := S_blk.submatrix id eIdx.symm
        let S0inv : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Sinv_blk.submatrix eIdx.symm id
        have hS0 : S0inv * S0 = 1 := by
          ext i j
          simpa [S0, S0inv, Matrix.mul_apply, Matrix.one_apply] using
            congrFun (congrFun hSS2 (eIdx.symm i)) (eIdx.symm j)
        have hB0 : S0inv * B * S0 = (Matrix.fromBlocks D₁ E 0 L₂).reindex eIdx eIdx := by
          ext i j
          simpa [S0, S0inv, Matrix.mul_apply] using
            congrFun (congrFun hB_blk (eIdx.symm i)) (eIdx.symm j)
        rw [← spectrum_map_ofReal_reindex (Matrix.fromBlocks D₁ E 0 L₂) eIdx]
        exact spectrum_map_ofReal_similar B _ S0 S0inv hS0 hB0
      have hL₂_sub : spectrum ℂ (L₂.map Complex.ofRealHom) ⊆
          spectrum ℂ (B.map Complex.ofRealHom) :=
        hL_spec ▸ spectrum_subset_of_fromBlocks_zero₂₁ D₁ E L₂
      obtain ⟨S₂, L₂', ρ₂, hS₂_unit, hL₂_eq, hρ₂_gt, hρ₂_spec, hρ₂_log, c₂, hc₂_pos, hL₂_col⟩ :=
        exists_upper_real_modal_decomp r' L₂ fun μ hμ ↦ hanti μ (hL₂_sub hμ)
      have hρ₂_le : ∀ j₂ : Fin r', ρ₂ j₂ ≤ ρ₁ := fun j₂ ↦ by
        obtain ⟨μ, hμ, hρμ⟩ := hρ₂_spec j₂; rw [hρμ]; exact hz_max μ (hL₂_sub hμ)
      have hL₂'_unit : IsUnit L₂' := by
        have hL₂_unit : IsUnit L₂ := by
          rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet0
          have h0 : (0 : ℂ) ∈ spectrum ℂ (L₂.map Complex.ofRealHom) := by
            rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
            simp only [map_zero, zero_sub, det_neg, isUnit_iff_ne_zero, ne_eq, not_not]
            have hmap : (L₂.map Complex.ofRealHom).det = Complex.ofRealHom L₂.det :=
              (RingHom.map_det Complex.ofRealHom L₂).symm
            rw [hmap, hdet0, map_zero, mul_zero]
          have hlt := hanti 0 (hL₂_sub h0); rw [norm_zero] at hlt; linarith
        rw [hL₂_eq] at hL₂_unit
        exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hL₂_unit)
      let P_blk : Matrix (Fin k ⊕ Fin r') (Fin k ⊕ Fin r') ℝ := Matrix.fromBlocks 1 0 0 S₂
      let Pinv_blk : Matrix (Fin k ⊕ Fin r') (Fin k ⊕ Fin r') ℝ := Matrix.fromBlocks 1 0 0 S₂⁻¹
      have hS₂_mul : S₂ * S₂⁻¹ = 1 :=
        mul_nonsing_inv S₂ ((Matrix.isUnit_iff_isUnit_det S₂).mp hS₂_unit)
      have hS₂_mul' : S₂⁻¹ * S₂ = 1 :=
        nonsing_inv_mul S₂ ((Matrix.isUnit_iff_isUnit_det S₂).mp hS₂_unit)
      have hPP1 : P_blk * Pinv_blk = 1 := by
        simp [P_blk, Pinv_blk, fromBlocks_multiply, hS₂_mul, Matrix.fromBlocks_one]
      have hPP2 : Pinv_blk * P_blk = 1 := by
        simp [P_blk, Pinv_blk, fromBlocks_multiply, hS₂_mul', Matrix.fromBlocks_one]
      let E' : Matrix (Fin k) (Fin r') ℝ := E * S₂
      let L_blk : Matrix (Fin k ⊕ Fin r') (Fin k ⊕ Fin r') ℝ := Matrix.fromBlocks D₁ E' 0 L₂'
      have hconj_blk : Pinv_blk * Matrix.fromBlocks D₁ E 0 L₂ * P_blk = L_blk := by
        have hL₂'_conj : S₂⁻¹ * L₂ * S₂ = L₂' := by
          rw [hL₂_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hS₂_mul', Matrix.one_mul,
            Matrix.mul_assoc, hS₂_mul', Matrix.mul_one]
        simp [P_blk, Pinv_blk, L_blk, E', fromBlocks_multiply, hL₂'_conj, Matrix.mul_one]
      let S : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := (S_blk * P_blk).submatrix id eIdx.symm
      let Sinv : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
        (Pinv_blk * Sinv_blk).submatrix eIdx.symm id
      let L : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := L_blk.submatrix eIdx.symm eIdx.symm
      let ρ : Fin (r + 1) → ℝ := Sum.elim (fun _ ↦ ρ₁) ρ₂ ∘ eIdx.symm
      have hSS_id : S * Sinv = 1 := by
        ext i j; simp only [S, Sinv, submatrix_apply, id_eq, Matrix.mul_apply]
        refine (eIdx.symm.sum_comp (fun x ↦
          (S_blk * P_blk) i x * (Pinv_blk * Sinv_blk) x j)).trans ?_
        have hprod : (S_blk * P_blk) * (Pinv_blk * Sinv_blk) = 1 := by
          calc (S_blk * P_blk) * (Pinv_blk * Sinv_blk)
              = S_blk * (P_blk * Pinv_blk) * Sinv_blk := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hPP1, Matrix.mul_one, hSS1]
        exact congrFun (congrFun hprod i) j
      have hS_unit : IsUnit S := by
        rw [Matrix.isUnit_iff_isUnit_det]
        have hdet : S.det * Sinv.det = 1 := by rw [← det_mul, hSS_id, det_one]
        exact isUnit_of_mul_isUnit_left (hdet ▸ isUnit_one)
      have hB_eq : B = S * L * S⁻¹ := by
        rw [Matrix.inv_eq_right_inv hSS_id]
        have hSL : S * L * Sinv = (S_blk * P_blk) * L_blk * (Pinv_blk * Sinv_blk) := by
          ext i j; simp only [S, L, Sinv, Matrix.mul_apply, submatrix_apply, id_eq]
          refine (eIdx.symm.sum_comp (fun a ↦
            (∑ b, (∑ j_2, S_blk i j_2 * P_blk j_2 (eIdx.symm b)) * L_blk (eIdx.symm b) a) *
              ∑ j_2, Pinv_blk a j_2 * Sinv_blk j_2 j)).trans ?_
          refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 1
          exact eIdx.symm.sum_comp (fun b ↦ (∑ j_2, S_blk i j_2 * P_blk j_2 b) * L_blk b a)
        have hPLP : P_blk * L_blk * Pinv_blk = Matrix.fromBlocks D₁ E 0 L₂ := by
          rw [← hconj_blk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP1, Matrix.one_mul,
            Matrix.mul_assoc, hPP1, Matrix.mul_one]
        have hSBS : S_blk * (Matrix.fromBlocks D₁ E 0 L₂) * Sinv_blk = B := by
          rw [← hB_blk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hSS1, Matrix.one_mul,
            Matrix.mul_assoc, hSS1, Matrix.mul_one]
        rw [hSL]; symm
        calc (S_blk * P_blk) * L_blk * (Pinv_blk * Sinv_blk)
            = S_blk * (P_blk * L_blk * Pinv_blk) * Sinv_blk := by simp only [Matrix.mul_assoc]
          _ = B := by rw [hPLP, hSBS]
      have hρ_gt : ∀ j : Fin (r + 1), 1 < ρ j := fun j ↦ by
        dsimp only [ρ, Function.comp_apply]; rcases eIdx.symm j with _ | j₂
        · exact hρ₁_gt
        · exact hρ₂_gt j₂
      have hρ_spec : ∀ j : Fin (r + 1),
          ∃ μ ∈ spectrum ℂ (B.map Complex.ofRealHom), ρ j = ‖μ‖ := fun j ↦ by
        dsimp only [ρ, Function.comp_apply]; rcases eIdx.symm j with _ | j₂
        · exact ⟨z, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, hw_ne, hBw⟩, rfl⟩
        · obtain ⟨μ, hμ, hρμ⟩ := hρ₂_spec j₂; exact ⟨μ, hL₂_sub hμ, hρμ⟩
      have hρ_log : ∑ j : Fin (r + 1), Real.log (ρ j) = Real.log |L.det| := by
        have hsub : L = L_blk.reindex eIdx eIdx := by ext i j; simp [L]
        dsimp only [ρ, Function.comp_apply]
        rw [Equiv.sum_comp eIdx.symm (fun x ↦ Real.log (Sum.elim (fun _ ↦ ρ₁) ρ₂ x)),
          Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [hD₁_log, hρ₂_log, hsub, det_reindex_self, Matrix.det_fromBlocks_zero₂₁, abs_mul,
          Real.log_mul
            (abs_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det D₁).mp hD₁_unit).ne_zero)
            (abs_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det L₂').mp hL₂'_unit).ne_zero)]
      let X₁ : Matrix (Fin k) (Fin k) ℝ := D₁⁻¹
      let Y₁ : Matrix (Fin k) (Fin r') ℝ := -D₁⁻¹ * E' * L₂'⁻¹
      let X₂ : Matrix (Fin r') (Fin r') ℝ := L₂'⁻¹
      have hL_blk_inv : L_blk⁻¹ = Matrix.fromBlocks X₁ Y₁ 0 X₂ :=
        inv_fromBlocks_zero₂₁ hD₁_unit hL₂'_unit
      open scoped Matrix.Norms.Frobenius in
      let K : ℝ := ‖Y₁‖ * ρ₁ + 1
      have hK_pos : 0 < K := by dsimp [K]; positivity
      let c : ℝ := K * max 1 c₂
      have hc_pos : 0 < c := mul_pos hK_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 c₂))
      have hoff_bound : ∀ (m : ℕ) (j₂ : Fin r'),
          ‖WithLp.toLp 2 (fun i₁ ↦ upperTriPowOffDiag X₁ Y₁ X₂ m i₁ j₂)‖ ≤
            (‖Y₁‖ * ρ₁) * c₂ * (m : ℝ) * ((m + 1 : ℝ) ^ (r' - 1)) * (ρ₂ j₂)⁻¹ ^ m := by
        intro m j₂; induction m with
        | zero => change ‖WithLp.toLp 2 (0 : Fin k → ℝ)‖ ≤ _; simp
        | succ m ih =>
          have hcol_eq : (fun i₁ ↦ upperTriPowOffDiag X₁ Y₁ X₂ (m + 1) i₁ j₂) =
              X₁ *ᵥ (fun i₁ ↦ upperTriPowOffDiag X₁ Y₁ X₂ m i₁ j₂) +
                Y₁ *ᵥ (fun i₂ ↦ (X₂ ^ m) i₂ j₂) := by
            ext i₁; simp [upperTriPowOffDiag, mulVec, dotProduct, Matrix.mul_apply]
          rw [hcol_eq]
          have hρ₂_pos : 0 < ρ₂ j₂ := zero_lt_one.trans (hρ₂_gt j₂)
          have h1 : ‖WithLp.toLp 2 (X₁ *ᵥ (fun i₁ ↦ upperTriPowOffDiag X₁ Y₁ X₂ m i₁ j₂))‖ ≤
              (‖Y₁‖ * ρ₁) * c₂ * (m : ℝ) * ((m + 1 : ℝ) ^ (r' - 1)) * (ρ₂ j₂)⁻¹ ^ (m + 1) := by
            rw [hD₁_step m]
            calc ρ₁⁻¹ * ‖WithLp.toLp 2 (fun i₁ ↦ upperTriPowOffDiag X₁ Y₁ X₂ m i₁ j₂)‖
                ≤ (ρ₂ j₂)⁻¹ * ((‖Y₁‖ * ρ₁) * c₂ * (m : ℝ) *
                    ((m + 1 : ℝ) ^ (r' - 1)) * (ρ₂ j₂)⁻¹ ^ m) :=
                  mul_le_mul (inv_anti₀ hρ₂_pos (hρ₂_le j₂)) ih (norm_nonneg _)
                    (inv_nonneg.mpr hρ₂_pos.le)
              _ = (‖Y₁‖ * ρ₁) * c₂ * (m : ℝ) * ((m + 1 : ℝ) ^ (r' - 1)) *
                    (ρ₂ j₂)⁻¹ ^ (m + 1) := by rw [pow_succ']; ring
          have h2 : ‖WithLp.toLp 2 (Y₁ *ᵥ (fun i₂ ↦ (X₂ ^ m) i₂ j₂))‖ ≤
              (‖Y₁‖ * ρ₁) * c₂ * 1 * ((m + 1 : ℝ) ^ (r' - 1)) * (ρ₂ j₂)⁻¹ ^ (m + 1) := by
            calc ‖WithLp.toLp 2 (Y₁ *ᵥ (fun i₂ ↦ (X₂ ^ m) i₂ j₂))‖
                ≤ ‖Y₁‖ * ‖WithLp.toLp 2 (fun i₂ ↦ (X₂ ^ m) i₂ j₂)‖ :=
                  norm_toLp_two_mulVec_le_frobenius Y₁ _
              _ ≤ ‖Y₁‖ * (c₂ * ((m + 1 : ℝ) ^ (r' - 1)) * (ρ₂ j₂)⁻¹ ^ m) :=
                  mul_le_mul_of_nonneg_left (hL₂_col m j₂) (norm_nonneg Y₁)
              _ = (‖Y₁‖ * ρ₂ j₂) * c₂ * 1 * ((m + 1 : ℝ) ^ (r' - 1)) * (ρ₂ j₂)⁻¹ ^ (m + 1) := by
                  rw [pow_succ']; field_simp [hρ₂_pos.ne']
              _ ≤ (‖Y₁‖ * ρ₁) * c₂ * 1 * ((m + 1 : ℝ) ^ (r' - 1)) * (ρ₂ j₂)⁻¹ ^ (m + 1) := by
                  have hnonneg : 0 ≤ c₂ * 1 * ((m + 1 : ℝ) ^ (r' - 1)) * (ρ₂ j₂)⁻¹ ^ (m + 1) := by
                    positivity
                  gcongr; exact hρ₂_le j₂
          have hsum_le :
              (‖Y₁‖ * ρ₁) * c₂ * (m : ℝ) * ((m + 1 : ℝ) ^ (r' - 1)) * (ρ₂ j₂)⁻¹ ^ (m + 1) +
                (‖Y₁‖ * ρ₁) * c₂ * 1 * ((m + 1 : ℝ) ^ (r' - 1)) * (ρ₂ j₂)⁻¹ ^ (m + 1) ≤
              (‖Y₁‖ * ρ₁) * c₂ * ((m + 1 : ℕ) : ℝ) *
                (((m + 1 : ℕ) + 1 : ℝ) ^ (r' - 1)) * (ρ₂ j₂)⁻¹ ^ (m + 1) := by
            have hpow_mono : ((m + 1 : ℝ) ^ (r' - 1)) ≤ (((m + 1 : ℕ) + 1 : ℝ) ^ (r' - 1)) := by
              gcongr; linarith
            have hnonneg : 0 ≤ (‖Y₁‖ * ρ₁) * c₂ * ((m + 1 : ℕ) : ℝ) * (ρ₂ j₂)⁻¹ ^ (m + 1) := by
              positivity
            calc (‖Y₁‖ * ρ₁) * c₂ * (m : ℝ) * ((m + 1 : ℝ) ^ (r' - 1)) * (ρ₂ j₂)⁻¹ ^ (m + 1) +
                  (‖Y₁‖ * ρ₁) * c₂ * 1 * ((m + 1 : ℝ) ^ (r' - 1)) * (ρ₂ j₂)⁻¹ ^ (m + 1)
                = ((‖Y₁‖ * ρ₁) * c₂ * ((m + 1 : ℕ) : ℝ) * (ρ₂ j₂)⁻¹ ^ (m + 1)) *
                    ((m + 1 : ℝ) ^ (r' - 1)) := by push_cast; ring
              _ ≤ ((‖Y₁‖ * ρ₁) * c₂ * ((m + 1 : ℕ) : ℝ) * (ρ₂ j₂)⁻¹ ^ (m + 1)) *
                    (((m + 1 : ℕ) + 1 : ℝ) ^ (r' - 1)) :=
                  mul_le_mul_of_nonneg_left hpow_mono hnonneg
              _ = (‖Y₁‖ * ρ₁) * c₂ * ((m + 1 : ℕ) : ℝ) *
                    (((m + 1 : ℕ) + 1 : ℝ) ^ (r' - 1)) * (ρ₂ j₂)⁻¹ ^ (m + 1) := by ring
          exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans hsum_le)
      refine ⟨S, L, ρ, hS_unit, hB_eq, hρ_gt, hρ_spec, hρ_log, c, hc_pos, fun m j ↦ ?_⟩
      have hLinv_pow : L⁻¹ ^ m = (L_blk⁻¹ ^ m).submatrix eIdx.symm eIdx.symm := by
        have hL_blk_mul : L_blk * L_blk⁻¹ = 1 :=
          mul_nonsing_inv L_blk ((Matrix.isUnit_iff_isUnit_det L_blk).mp
            (isUnit_fromBlocks_zero₂₁ hD₁_unit hL₂'_unit))
        have hLinv1 : L⁻¹ = L_blk⁻¹.submatrix eIdx.symm eIdx.symm := by
          refine Matrix.inv_eq_right_inv ?_
          ext a b; simp only [L, submatrix_apply, Matrix.mul_apply]
          refine (eIdx.symm.sum_comp
            (fun x ↦ L_blk (eIdx.symm a) x * L_blk⁻¹ x (eIdx.symm b))).trans ?_
          have hent := congrFun (congrFun hL_blk_mul (eIdx.symm a)) (eIdx.symm b)
          rw [← Matrix.mul_apply, hent]; simp [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
        rw [hLinv1]; induction m with
        | zero => ext a b; simp [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
        | succ m ih =>
          rw [pow_succ', ih, pow_succ']; ext a b; simp only [Matrix.mul_apply, submatrix_apply]
          exact Equiv.sum_comp eIdx.symm
            (fun x ↦ L_blk⁻¹ (eIdx.symm a) x * (L_blk⁻¹ ^ m) x (eIdx.symm b))
      have hcol_norm : ‖WithLp.toLp 2 (fun i ↦ (L⁻¹ ^ m) i j)‖ =
          ‖WithLp.toLp 2 (fun i ↦ (L_blk⁻¹ ^ m) i (eIdx.symm j))‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
        simp only [hLinv_pow, submatrix_apply]
        exact Equiv.sum_comp eIdx.symm (fun x ↦ ‖(L_blk⁻¹ ^ m) x (eIdx.symm j)‖ ^ 2)
      rw [hcol_norm, hL_blk_inv, fromBlocks_zero₂₁_pow]
      dsimp only [ρ, Function.comp_apply]
      have hm1_ge : (1 : ℝ) ≤ (m + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      rcases eIdx.symm j with j₁ | j₂
      · simp only [Sum.elim_inl]
        have hvec : (fun i ↦
            Matrix.fromBlocks (X₁ ^ m) (upperTriPowOffDiag X₁ Y₁ X₂ m) 0 (X₂ ^ m) i (Sum.inl j₁)) =
            Sum.elim (fun i₁ ↦ (X₁ ^ m) i₁ j₁) (0 : Fin r' → ℝ) := by
          ext i; rcases i with i₁ | i₂ <;> simp
        rw [hvec]
        calc ‖WithLp.toLp 2 (Sum.elim (fun i₁ ↦ (X₁ ^ m) i₁ j₁) (0 : Fin r' → ℝ))‖
            ≤ ‖WithLp.toLp 2 (fun i₁ ↦ (X₁ ^ m) i₁ j₁)‖ + ‖WithLp.toLp 2 (0 : Fin r' → ℝ)‖ :=
              norm_toLp_two_sumElim_le _ _
          _ ≤ ((m + 1 : ℝ) ^ (k - 1)) * ρ₁⁻¹ ^ m := by simpa [X₁] using hD₁_col m j₁
          _ ≤ c * ((m + 1 : ℝ) ^ (r + 1 - 1)) * ρ₁⁻¹ ^ m := by
              have hpow : ((m + 1 : ℝ) ^ (k - 1)) ≤ ((m + 1 : ℝ) ^ (r + 1 - 1)) :=
                pow_le_pow_right₀ hm1_ge (by omega)
              have hc1 : 1 ≤ c := by
                have hK1 : 1 ≤ K := by dsimp [K]; linarith [mul_nonneg (norm_nonneg Y₁) hρ₁_pos.le]
                nlinarith [le_max_left 1 c₂]
              have hρ_nn : 0 ≤ ρ₁⁻¹ ^ m := pow_nonneg (inv_nonneg.mpr hρ₁_pos.le) m
              calc ((m + 1 : ℝ) ^ (k - 1)) * ρ₁⁻¹ ^ m
                  = (1 * ((m + 1 : ℝ) ^ (k - 1))) * ρ₁⁻¹ ^ m := by ring
                _ ≤ (c * ((m + 1 : ℝ) ^ (r + 1 - 1))) * ρ₁⁻¹ ^ m := by gcongr
      · simp only [Sum.elim_inr]
        have hr'_pos : 0 < r' := Fin.pos j₂
        have hvec : (fun i ↦
            Matrix.fromBlocks (X₁ ^ m) (upperTriPowOffDiag X₁ Y₁ X₂ m) 0 (X₂ ^ m) i (Sum.inr j₂)) =
            Sum.elim (fun i₁ ↦ upperTriPowOffDiag X₁ Y₁ X₂ m i₁ j₂) (fun i₂ ↦ (X₂ ^ m) i₂ j₂) := by
          ext i; rcases i with i₁ | i₂ <;> simp
        rw [hvec]
        have hρ₂_pos : 0 < ρ₂ j₂ := zero_lt_one.trans (hρ₂_gt j₂)
        have hρ₂_nn : 0 ≤ (ρ₂ j₂)⁻¹ ^ m := pow_nonneg (inv_nonneg.mpr hρ₂_pos.le) m
        have hm_le : (m : ℝ) ≤ m + 1 := by linarith
        have hpow : ((m + 1 : ℝ) ^ (r' - 1)) ≤ ((m + 1 : ℝ) ^ (r + 1 - 1)) :=
          pow_le_pow_right₀ hm1_ge (by omega)
        have hpow_r' : (m + 1 : ℝ) * ((m + 1 : ℝ) ^ (r' - 1)) ≤ (m + 1 : ℝ) ^ (r + 1 - 1) := by
          rw [← pow_succ']; exact pow_le_pow_right₀ hm1_ge (by omega)
        have hnn_term : 0 ≤ (‖Y₁‖ * ρ₁) * c₂ * ((m + 1 : ℝ) ^ (r' - 1)) * (ρ₂ j₂)⁻¹ ^ m := by
          positivity
        calc ‖WithLp.toLp 2 (Sum.elim (fun i₁ ↦ upperTriPowOffDiag X₁ Y₁ X₂ m i₁ j₂)
              (fun i₂ ↦ (X₂ ^ m) i₂ j₂))‖
            ≤ ‖WithLp.toLp 2 (fun i₁ ↦ upperTriPowOffDiag X₁ Y₁ X₂ m i₁ j₂)‖ +
                ‖WithLp.toLp 2 (fun i₂ ↦ (X₂ ^ m) i₂ j₂)‖ := norm_toLp_two_sumElim_le _ _
          _ ≤ (‖Y₁‖ * ρ₁) * c₂ * (m : ℝ) * ((m + 1 : ℝ) ^ (r' - 1)) * (ρ₂ j₂)⁻¹ ^ m +
                c₂ * ((m + 1 : ℝ) ^ (r' - 1)) * (ρ₂ j₂)⁻¹ ^ m :=
              add_le_add (hoff_bound m j₂) (hL₂_col m j₂)
          _ ≤ (‖Y₁‖ * ρ₁) * c₂ * ((m + 1 : ℝ) * ((m + 1 : ℝ) ^ (r' - 1))) * (ρ₂ j₂)⁻¹ ^ m +
                c₂ * ((m + 1 : ℝ) ^ (r + 1 - 1)) * (ρ₂ j₂)⁻¹ ^ m := by
              have h1 : (‖Y₁‖ * ρ₁) * c₂ * (m : ℝ) * ((m + 1 : ℝ) ^ (r' - 1)) * (ρ₂ j₂)⁻¹ ^ m ≤
                  (‖Y₁‖ * ρ₁) * c₂ * ((m + 1 : ℝ) * ((m + 1 : ℝ) ^ (r' - 1))) *
                    (ρ₂ j₂)⁻¹ ^ m := by
                have h := mul_le_mul_of_nonneg_left hm_le hnn_term
                linarith [show ((‖Y₁‖ * ρ₁) * c₂ * ((m + 1 : ℝ) ^ (r' - 1)) * (ρ₂ j₂)⁻¹ ^ m) *
                  (m : ℝ) = (‖Y₁‖ * ρ₁) * c₂ * (m : ℝ) * ((m + 1 : ℝ) ^ (r' - 1)) *
                  (ρ₂ j₂)⁻¹ ^ m by ring,
                  show ((‖Y₁‖ * ρ₁) * c₂ * ((m + 1 : ℝ) ^ (r' - 1)) * (ρ₂ j₂)⁻¹ ^ m) *
                  (m + 1 : ℝ) = (‖Y₁‖ * ρ₁) * c₂ * ((m + 1 : ℝ) * ((m + 1 : ℝ) ^ (r' - 1))) *
                  (ρ₂ j₂)⁻¹ ^ m by ring]
              have h2 : c₂ * ((m + 1 : ℝ) ^ (r' - 1)) * (ρ₂ j₂)⁻¹ ^ m ≤
                  c₂ * ((m + 1 : ℝ) ^ (r + 1 - 1)) * (ρ₂ j₂)⁻¹ ^ m := by gcongr
              exact add_le_add h1 h2
          _ ≤ (‖Y₁‖ * ρ₁) * c₂ * ((m + 1 : ℝ) ^ (r + 1 - 1)) * (ρ₂ j₂)⁻¹ ^ m +
                c₂ * ((m + 1 : ℝ) ^ (r + 1 - 1)) * (ρ₂ j₂)⁻¹ ^ m := by
              have hnn : 0 ≤ (‖Y₁‖ * ρ₁) * c₂ := by positivity
              gcongr
          _ = (K * c₂) * ((m + 1 : ℝ) ^ (r + 1 - 1)) * (ρ₂ j₂)⁻¹ ^ m := by dsimp [K]; ring
          _ ≤ c * ((m + 1 : ℝ) ^ (r + 1 - 1)) * (ρ₂ j₂)⁻¹ ^ m := by
              have hnn : 0 ≤ K * ((m + 1 : ℝ) ^ (r + 1 - 1)) * (ρ₂ j₂)⁻¹ ^ m := by positivity
              calc (K * c₂) * ((m + 1 : ℝ) ^ (r + 1 - 1)) * (ρ₂ j₂)⁻¹ ^ m
                  = (K * ((m + 1 : ℝ) ^ (r + 1 - 1)) * (ρ₂ j₂)⁻¹ ^ m) * c₂ := by ring
                _ ≤ (K * ((m + 1 : ℝ) ^ (r + 1 - 1)) * (ρ₂ j₂)⁻¹ ^ m) * max 1 c₂ :=
                    mul_le_mul_of_nonneg_left (le_max_right 1 c₂) hnn
                _ = c * ((m + 1 : ℝ) ^ (r + 1 - 1)) * (ρ₂ j₂)⁻¹ ^ m := by dsimp [c]; ring
    by_cases hzim : z.im = 0
    · -- Case 1: real eigenvalue z = z.re
      have hz_re : z = (z.re : ℂ) := Complex.ext rfl hzim
      have hρ₁_abs : ρ₁ = |z.re| := by dsimp [ρ₁]; rw [hz_re, Complex.norm_real]; simp
      have hzre_ne : z.re ≠ 0 := fun h0 ↦ hz_ne (by rw [hz_re, h0, Complex.ofReal_zero])
      have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
        by_contra! h0; apply hw_ne; ext i; exact Complex.ext (congrFun h0.1 i) (congrFun h0.2 i)
      obtain ⟨b₀, hb₀_ne, hBb₀⟩ : ∃ b₀ : Fin (r + 1) → ℝ, b₀ ≠ 0 ∧ B *ᵥ b₀ = z.re • b₀ := by
        rcases huv_ne with hu | hv
        · exact ⟨u, hu, by rw [hBu, hzim, zero_smul, sub_zero]⟩
        · exact ⟨v, hv, by rw [hBv, hzim, zero_smul, zero_add]⟩
      let fam1 : Fin 1 → (Fin (r + 1) → ℝ) := fun _ ↦ b₀
      have hli1 : LinearIndependent ℝ fam1 := by
        rw [Fintype.linearIndependent_iff]; intro g hg i; rw [Fin.eq_zero i]
        simp only [Fin.sum_univ_one, fam1, smul_eq_zero] at hg
        exact hg.resolve_right hb₀_ne
      have hkr1 : 1 + (r + 1 - 1) = r + 1 := by omega
      obtain ⟨hSS1, hSS2, hS_cols⟩ := extendBasisMatrices_spec hli1 hkr1
      let S_blk := (extendBasisMatrices hli1 hkr1).1
      let Sinv_blk := (extendBasisMatrices hli1 hkr1).2
      let D₁ : Matrix (Fin 1) (Fin 1) ℝ := RMat z.re
      let E : Matrix (Fin 1) (Fin (r + 1 - 1)) ℝ := (Sinv_blk * B * S_blk).toBlocks₁₂
      let L₂ : Matrix (Fin (r + 1 - 1)) (Fin (r + 1 - 1)) ℝ := (Sinv_blk * B * S_blk).toBlocks₂₂
      have hB_blk : Sinv_blk * B * S_blk = Matrix.fromBlocks D₁ E 0 L₂ := by
        have hS_col : S_blk *ᵥ Pi.single (Sum.inl 0) 1 = b₀ := hS_cols 0
        have hSinv_b₀ : Sinv_blk *ᵥ b₀ = Pi.single (Sum.inl 0) 1 := by
          rw [← hS_col, mulVec_mulVec, hSS2, one_mulVec]
        have hvec : (Sinv_blk * B * S_blk) *ᵥ Pi.single (Sum.inl 0) 1 =
            z.re • Pi.single (Sum.inl 0) 1 := by
          rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hS_col, hBb₀, mulVec_smul,
            hSinv_b₀]
        ext row col; rcases row with i₁ | i₂ <;> rcases col with j₁ | j₂
        · rw [Fin.eq_zero i₁, Fin.eq_zero j₁]
          simpa [D₁, mulVec_single_one, Pi.single_apply] using congrFun hvec (Sum.inl 0)
        · rfl
        · rw [Fin.eq_zero j₁]
          simpa [mulVec_single_one, Pi.single_apply] using congrFun hvec (Sum.inr i₂)
        · rfl
      have hDinv : D₁⁻¹ = RMat z.re⁻¹ :=
        Matrix.inv_eq_right_inv (by simp [D₁, mul_inv_cancel₀ hzre_ne])
      refine hfinish 1 (r + 1 - 1) le_rfl (by omega) hkr1 S_blk Sinv_blk D₁ E L₂ hSS1 hSS2
        hB_blk ?_ ?_ ?_ ?_
      · rw [Matrix.isUnit_iff_isUnit_det]; have hdet : D₁.det = z.re := by simp [D₁]
        rw [hdet]; exact hzre_ne.isUnit
      · simp [D₁, hρ₁_abs]
      · intro _ y
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        simp only [Finset.sum_singleton, Fin.default_eq_zero, Real.norm_eq_abs, hDinv, mulVec,
          dotProduct, Finset.univ_unique, RMat_apply, hρ₁_abs, Real.sqrt_sq_eq_abs, abs_abs,
          abs_mul, abs_inv]
      · intro m j₁; rw [Fin.eq_zero j₁]
        have hpow : D₁⁻¹ ^ m = RMat (z.re⁻¹ ^ m) := by
          induction m with
          | zero => simp
          | succ m ih => rw [pow_succ', ih, hDinv, RMat_mul_RMat, pow_succ']
        rw [EuclideanSpace.norm_eq, hpow]; simp [Real.norm_eq_abs, hρ₁_abs]
    · -- Case 2: non-real complex conjugate eigenvalue pair (z.re ± i z.im)
      let fam2 : Fin 2 → (Fin (r + 1) → ℝ) := ![u, v]
      have hli2 : LinearIndependent ℝ fam2 := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        simp only [Fin.sum_univ_two, fam2, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
        set a : ℝ := g 0; set b : ℝ := g 1
        have hB_hg : B *ᵥ (a • u + b • v) = 0 := by rw [hg, mulVec_zero]
        rw [mulVec_add, mulVec_smul, mulVec_smul, hBu, hBv] at hB_hg
        have hcomb : (z.im * b) • u - (z.im * a) • v = 0 := by
          have h1 : a • (z.re • u - z.im • v) + b • (z.im • u + z.re • v) -
              z.re • (a • u + b • v) = 0 := by rw [hB_hg, hg, smul_zero, sub_zero]
          have h2 : a • (z.re • u - z.im • v) + b • (z.im • u + z.re • v) -
              z.re • (a • u + b • v) = (z.im * b) • u - (z.im * a) • v := by ext i; simp; ring
          rwa [h2] at h1
        have hbu_av : b • u - a • v = 0 := by
          have hsmul : z.im • (b • u - a • v) = 0 := by convert hcomb using 1; ext i; simp; ring
          exact (smul_eq_zero.mp hsmul).resolve_left hzim
        have ha2b2_u : (a ^ 2 + b ^ 2) • u = 0 := by
          have h1 : a • (a • u + b • v) + b • (b • u - a • v) = 0 := by
            rw [hg, hbu_av, smul_zero, smul_zero, add_zero]
          convert h1 using 1; ext i; simp; ring
        have ha2b2_v : (a ^ 2 + b ^ 2) • v = 0 := by
          have h1 : b • (a • u + b • v) - a • (b • u - a • v) = 0 := by
            rw [hg, hbu_av, smul_zero, smul_zero, sub_zero]
          convert h1 using 1; ext i; simp; ring
        have hab0 : a ^ 2 + b ^ 2 = 0 := by
          by_contra hne; apply hw_ne; ext i
          exact Complex.ext (congrFun ((smul_eq_zero.mp ha2b2_u).resolve_left hne) i)
            (congrFun ((smul_eq_zero.mp ha2b2_v).resolve_left hne) i)
        have ha0 : a = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b])
        have hb0 : b = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b])
        intro idx; fin_cases idx <;> assumption
      have h2le : 2 ≤ r + 1 := by
        have hle := hli2.fintype_card_le_finrank
        rwa [Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hle
      let r' : ℕ := r + 1 - 2
      have hkr : 2 + r' = r + 1 := Nat.add_sub_of_le h2le
      obtain ⟨hSS1, hSS2, hS_cols⟩ := extendBasisMatrices_spec hli2 hkr
      let S_blk := (extendBasisMatrices hli2 hkr).1
      let Sinv_blk := (extendBasisMatrices hli2 hkr).2
      let D₁ : Matrix (Fin 2) (Fin 2) ℝ := rotScaleMat z.re z.im
      let E : Matrix (Fin 2) (Fin r') ℝ := (Sinv_blk * B * S_blk).toBlocks₁₂
      let L₂ : Matrix (Fin r') (Fin r') ℝ := (Sinv_blk * B * S_blk).toBlocks₂₂
      have hnsq : z.re ^ 2 + z.im ^ 2 = ρ₁ ^ 2 := by
        dsimp [ρ₁]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hab : z.re ^ 2 + z.im ^ 2 ≠ 0 := by rw [hnsq]; positivity
      have hB_blk : Sinv_blk * B * S_blk = Matrix.fromBlocks D₁ E 0 L₂ := by
        have hS_col0 : S_blk *ᵥ Pi.single (Sum.inl 0) 1 = u := hS_cols 0
        have hS_col1 : S_blk *ᵥ Pi.single (Sum.inl 1) 1 = v := hS_cols 1
        have hSinv_u : Sinv_blk *ᵥ u = Pi.single (Sum.inl 0) 1 := by
          rw [← hS_col0, mulVec_mulVec, hSS2, one_mulVec]
        have hSinv_v : Sinv_blk *ᵥ v = Pi.single (Sum.inl 1) 1 := by
          rw [← hS_col1, mulVec_mulVec, hSS2, one_mulVec]
        have hvec0 : (Sinv_blk * B * S_blk) *ᵥ Pi.single (Sum.inl 0) 1 =
            z.re • Pi.single (Sum.inl 0) 1 - z.im • Pi.single (Sum.inl 1) 1 := by
          rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hS_col0, hBu, mulVec_sub,
            mulVec_smul, mulVec_smul, hSinv_u, hSinv_v]
        have hvec1 : (Sinv_blk * B * S_blk) *ᵥ Pi.single (Sum.inl 1) 1 =
            z.im • Pi.single (Sum.inl 0) 1 + z.re • Pi.single (Sum.inl 1) 1 := by
          rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hS_col1, hBv, mulVec_add,
            mulVec_smul, mulVec_smul, hSinv_u, hSinv_v]
        ext row col; rcases row with i₁ | i₂ <;> rcases col with j₁ | j₂
        · fin_cases j₁
          · have hent := congrFun hvec0 (Sum.inl i₁)
            fin_cases i₁ <;>
              simpa [D₁, rotScaleMat, mulVec_single_one, Pi.single_apply] using hent
          · have hent := congrFun hvec1 (Sum.inl i₁)
            fin_cases i₁ <;>
              simpa [D₁, rotScaleMat, mulVec_single_one, Pi.single_apply] using hent
        · rfl
        · fin_cases j₁
          · simpa [mulVec_single_one, Pi.single_apply] using congrFun hvec0 (Sum.inr i₂)
          · simpa [mulVec_single_one, Pi.single_apply] using congrFun hvec1 (Sum.inr i₂)
        · rfl
      refine hfinish 2 r' (by omega) (by dsimp [r']; omega) hkr S_blk Sinv_blk D₁ E L₂ hSS1 hSS2
        hB_blk (isUnit_rotScaleMat hab) ?_ ?_ ?_
      · simp only [Fin.sum_univ_two, D₁, det_rotScaleMat, hnsq, abs_of_pos (sq_pos_of_pos hρ₁_pos),
          Real.log_pow, Nat.cast_ofNat]; ring
      · intro _ y; simpa only [pow_one] using norm_toLp_two_inv_rotScaleMat_pow_mulVec hz_ne 1 y
      · intro m j₁
        have hcol : (fun i₁ ↦ (D₁⁻¹ ^ m) i₁ j₁) =
            (D₁⁻¹ ^ m) *ᵥ (Pi.single j₁ (1 : ℝ) : Fin 2 → ℝ) := by ext i₁; simp
        rw [hcol, norm_toLp_two_inv_rotScaleMat_pow_mulVec hz_ne m
          (Pi.single j₁ (1 : ℝ) : Fin 2 → ℝ)]
        have hsing : ‖WithLp.toLp 2 (Pi.single j₁ (1 : ℝ) : Fin 2 → ℝ)‖ = 1 := by
          rw [EuclideanSpace.norm_eq]; simp [Pi.single_apply]
        have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) ^ (2 - 1) := by simp
        rw [hsing, mul_one]
        exact le_mul_of_one_le_left (pow_nonneg (inv_nonneg.mpr (norm_nonneg z)) m) hm1
termination_by r => r
decreasing_by omega

/-- Real modal similarity decomposition with decreasing-modulus blocks: for any real matrix
$A \in \mathbb{R}^{r \times r}$ whose complex eigenvalues all satisfy $1 < \|\mu\|$, there exist
an invertible real transformation $T$, a real lower block-triangular matrix $J$, and real modal
moduli $\rho_1, \ldots, \rho_r > 1$ such that $A = T J T^{-1}$,
$\sum_{j=1}^r \log \rho_j = \log |\det J|$, and
$\|e_j^\top J^{-m}\|_2 \le c (m + 1)^{r - 1} \rho_j^{-m}$ for all $m \in \mathbb{N}$ and $j$. -/
theorem exists_real_modal_decomp {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hanti : ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), 1 < ‖μ‖) :
    ∃ (T J : Matrix (Fin r) (Fin r) ℝ) (ρ : Fin r → ℝ),
      IsUnit T ∧
      A = T * J * T⁻¹ ∧
      (∀ j : Fin r, 1 < ρ j) ∧
      (∑ j : Fin r, Real.log (ρ j) = Real.log |J.det|) ∧
      (∃ c > 0, ∀ (m : ℕ) (j : Fin r),
        ‖WithLp.toLp 2 ((J⁻¹ ^ m) j)‖ ≤ c * ((m + 1 : ℝ) ^ (r - 1)) * (ρ j)⁻¹ ^ m) := by
  have hanti_tr : ∀ μ ∈ spectrum ℂ (Aᵀ.map Complex.ofRealHom), 1 < ‖μ‖ := by
    rwa [spectrum_transpose_map_ofReal]
  obtain ⟨S, L, ρ, hS_unit, hBt, hρ_gt, _, hρ_log, c, hc_pos, hL_col⟩ :=
    exists_upper_real_modal_decomp r Aᵀ hanti_tr
  let T : Matrix (Fin r) (Fin r) ℝ := S⁻¹ᵀ
  let J : Matrix (Fin r) (Fin r) ℝ := Lᵀ
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  have hT_unit : IsUnit T := by
    rw [Matrix.isUnit_iff_isUnit_det]; dsimp [T]
    rw [det_transpose, det_nonsing_inv]; exact hS_det.ringInverse
  have hT_inv : T⁻¹ = Sᵀ := Matrix.inv_eq_right_inv (by
    dsimp [T]; rw [← transpose_mul, mul_nonsing_inv S hS_det, transpose_one])
  have hA_eq : A = T * J * T⁻¹ := by
    have htr := congrArg Matrix.transpose hBt
    rw [transpose_transpose, transpose_mul, transpose_mul] at htr
    simpa only [T, J, hT_inv, Matrix.mul_assoc] using htr
  refine ⟨T, J, ρ, hT_unit, hA_eq, hρ_gt, by rwa [det_transpose L], c, hc_pos, fun m j ↦ ?_⟩
  have hJinv_pow : (J⁻¹ ^ m) j = fun i ↦ (L⁻¹ ^ m) i j := by
    have hJinv : J⁻¹ = L⁻¹ᵀ := (transpose_nonsing_inv L).symm
    rw [hJinv, ← transpose_pow]; rfl
  rw [hJinv_pow]; exact hL_col m j

/-! ### Section 3: Rectangular modal left pseudoinverse -/

/-- Left Moore–Penrose pseudoinverse $W^\dagger = (W^\top W)^{-1} W^\top$ of a full-column-rank
modal basis matrix $W \in \mathbb{R}^{d \times r}$. -/
noncomputable def modalLeftPseudoInverse {d r : ℕ} (W : Matrix (Fin d) (Fin r) ℝ) :
    Matrix (Fin r) (Fin d) ℝ :=
  (Wᵀ * W)⁻¹ * Wᵀ

/-- Definitional formula for `modalLeftPseudoInverse`. -/
theorem modalLeftPseudoInverse_def {d r : ℕ} (W : Matrix (Fin d) (Fin r) ℝ) :
    modalLeftPseudoInverse W = (Wᵀ * W)⁻¹ * Wᵀ := rfl

/-- Entrywise evaluation of `modalLeftPseudoInverse`. -/
@[simp, grind =]
theorem modalLeftPseudoInverse_apply {d r : ℕ} (W : Matrix (Fin d) (Fin r) ℝ)
    (i : Fin r) (j : Fin d) :
    modalLeftPseudoInverse W i j = ((Wᵀ * W)⁻¹ * Wᵀ) i j := rfl

/-- For $W = U T$ with $U^\top U = I_r$ and $T$ invertible, the Gram matrix $W^\top W = T^\top T$
is positive definite. -/
theorem posDef_modal_gram {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    {T : Matrix (Fin r) (Fin r) ℝ} (hT : IsUnit T) :
    ((U * T)ᵀ * (U * T)).PosDef := by
  have hgram : (U * T)ᵀ * (U * T) = Tᵀ * T := by
    calc (U * T)ᵀ * (U * T) = Tᵀ * (Uᵀ * U) * T := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Tᵀ * T := by rw [hU, Matrix.mul_one]
  rw [hgram]
  have hsymm : (Tᵀ * T).IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm, transpose_mul, transpose_transpose]
  refine PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hTx_ne : T *ᵥ x ≠ 0 := fun h0 ↦ hx (by
    have hT_det : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
    calc x = (T⁻¹ * T) *ᵥ x := by rw [nonsing_inv_mul T hT_det, one_mulVec]
      _ = T⁻¹ *ᵥ (T *ᵥ x) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, mulVec_zero])
  have hdot : star x ⬝ᵥ ((Tᵀ * T) *ᵥ x) = (T *ᵥ x) ⬝ᵥ (T *ᵥ x) := by
    rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [hdot]
  exact dotProduct_self_star_pos_iff.mpr (by simpa using hTx_ne)

/-- Left-inverse identity $W^\dagger W = I_r$ for $W = U T$ with $U^\top U = I_r$ and $T$
invertible. -/
theorem modalLeftPseudoInverse_mul_self {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) {T : Matrix (Fin r) (Fin r) ℝ} (hT : IsUnit T) :
    modalLeftPseudoInverse (U * T) * (U * T) = 1 := by
  have hgram_pos := posDef_modal_gram hU hT
  rw [modalLeftPseudoInverse_def, Matrix.mul_assoc]
  exact nonsing_inv_mul _ hgram_pos.det_pos.ne'.isUnit

/-- Range projection identity $W W^\dagger = U U^\top$ for $W = U T$ with $U^\top U = I_r$ and $T$
invertible. -/
theorem self_mul_modalLeftPseudoInverse {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) {T : Matrix (Fin r) (Fin r) ℝ} (hT : IsUnit T) :
    (U * T) * modalLeftPseudoInverse (U * T) = U * Uᵀ := by
  have hT_det : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hTt_det : IsUnit Tᵀ.det := by rwa [det_transpose]
  have hgram : (U * T)ᵀ * (U * T) = Tᵀ * T := by
    calc (U * T)ᵀ * (U * T) = Tᵀ * (Uᵀ * U) * T := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Tᵀ * T := by rw [hU, Matrix.mul_one]
  rw [modalLeftPseudoInverse_def, hgram, Matrix.mul_inv_rev, transpose_mul]
  calc (U * T) * (T⁻¹ * Tᵀ⁻¹ * (Tᵀ * Uᵀ))
      = U * (T * T⁻¹) * (Tᵀ⁻¹ * Tᵀ) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * Uᵀ := by
        rw [mul_nonsing_inv T hT_det, nonsing_inv_mul Tᵀ hTt_det, Matrix.mul_one, Matrix.mul_one]

/-- Symmetry of the orthogonal range projector $W W^\dagger$ for $W = U T$ with $U^\top U = I_r$
and $T$ invertible. -/
theorem isSymm_self_mul_modalLeftPseudoInverse {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) {T : Matrix (Fin r) (Fin r) ℝ} (hT : IsUnit T) :
    ((U * T) * modalLeftPseudoInverse (U * T)).IsSymm := by
  rw [self_mul_modalLeftPseudoInverse hU hT, IsSymm, transpose_mul, transpose_transpose]

/-! ### Section 4: Active modes, antistability, decoder Schur stability, and capacity (Lemma 5) -/

private lemma posDef_conj_inv_of_posDef {r : ℕ} {Lambda T : Matrix (Fin r) (Fin r) ℝ}
    (hL : Lambda.PosDef) (hT : IsUnit T) : (T⁻¹ * Lambda * Tᵀ⁻¹).PosDef := by
  have hTt_det : IsUnit Tᵀ.det := by
    rw [det_transpose]; exact (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hS_herm : (T⁻¹ * Lambda * Tᵀ⁻¹).IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm, transpose_mul, transpose_mul, transpose_nonsing_inv,
      transpose_nonsing_inv, transpose_transpose, hL.isHermitian.isSymm.eq, Matrix.mul_assoc]
  refine PosDef.of_dotProduct_mulVec_pos hS_herm fun x hx ↦ ?_
  let y : Fin r → ℝ := Tᵀ⁻¹ *ᵥ x
  have hy_ne : y ≠ 0 := fun h0 ↦ hx (by
    calc x = (Tᵀ * Tᵀ⁻¹) *ᵥ x := by rw [mul_nonsing_inv Tᵀ hTt_det, one_mulVec]
      _ = Tᵀ *ᵥ y := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, mulVec_zero])
  have hquad : star x ⬝ᵥ ((T⁻¹ * Lambda * Tᵀ⁻¹) *ᵥ x) = star y ⬝ᵥ (Lambda *ᵥ y) := by
    simp only [star_trivial, y]
    calc x ⬝ᵥ ((T⁻¹ * Lambda * Tᵀ⁻¹) *ᵥ x)
        = x ⬝ᵥ (T⁻¹ *ᵥ (Lambda *ᵥ (Tᵀ⁻¹ *ᵥ x))) := by
          rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      _ = (T⁻¹ᵀ *ᵥ x) ⬝ᵥ (Lambda *ᵥ (Tᵀ⁻¹ *ᵥ x)) := by
          rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = (Tᵀ⁻¹ *ᵥ x) ⬝ᵥ (Lambda *ᵥ (Tᵀ⁻¹ *ᵥ x)) := by rw [transpose_nonsing_inv]
  rw [hquad]
  exact hL.dotProduct_mulVec_pos hy_ne

/-- For an optimizer $(\Gamma, \widehat{\Sigma})$ of the feedback-capacity program with tight
Riccati LMI ($\mathrm{Schur}(\mathcal{L}) = 0$) and vanishing feedback-independent input variance
($M = P - \Gamma \widehat{\Sigma}^\dagger \Gamma^\top = 0$), let
$\widehat{\Sigma} = U \Lambda U^\top$ be the reduced eigendecomposition and
$U^\top F_p U = T J T^{-1}$ be the real modal decomposition with $W = U T$:
1. $F_p W = W J$ and $J$ is invertible;
2. $J$ is antistable ($\forall \mu \in \sigma_{\mathbb{C}}(J),\, 1 < \|\mu\|$);
3. $J_Y = W^\dagger (F - K_Y \tilde{H}) W$ is Schur stable;
4. $C_{\mathrm{FB}}(P) = \log |\det J| = \sum_{j=1}^r \log \rho_j$. -/
theorem activeModes_properties {d r : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ}
    {Kp : Matrix (Fin d) (Fin 1) ℝ} {Ψ P : ℝ}
    {Γ : Matrix (Fin 1) (Fin d) ℝ} {Sigmahat : Matrix (Fin d) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin r) ℝ} {Lambda : Matrix (Fin r) (Fin r) ℝ}
    {T J : Matrix (Fin r) (Fin r) ℝ} {ρ : Fin r → ℝ}
    (hF : F.IsSchurStable) (hΨ : 0 < Ψ)
    (hopt : IsOptimalPair F H Kp Ψ P Γ Sigmahat)
    (hschurLMI : schurLMI F H Kp Ψ P Γ Sigmahat = 0)
    (hM0 : feedbackIndepVar P Γ Sigmahat = 0)
    (hUtU : Uᵀ * U = 1) (hLambda_pos : Lambda.PosDef)
    (hSigma_fac : Sigmahat = U * Lambda * Uᵀ)
    (hSigma_range : U * Uᵀ = Sigmahat.hermitianRangeProj)
    (hSigma_pinv : Sigmahat.hermitianPseudoInverse = U * Lambda⁻¹ * Uᵀ)
    (hT_unit : IsUnit T)
    (hA_modal : Uᵀ * activeClosedLoopFp F H Kp Γ Sigmahat * U = T * J * T⁻¹)
    (hρ_log : ∑ j : Fin r, Real.log (ρ j) = Real.log |J.det|) :
    let Fp := activeClosedLoopFp F H Kp Γ Sigmahat
    let Htilde := activeFeedbackH H Γ Sigmahat
    let W := U * T; let W_pinv := modalLeftPseudoInverse W
    let KY := gainY F H Kp Ψ P Γ Sigmahat
    let JY := W_pinv * (F - KY * Htilde) * W
    (Fp * W = W * J ∧ IsUnit J) ∧
    (∀ μ ∈ spectrum ℂ (J.map Complex.ofRealHom), 1 < ‖μ‖) ∧
    JY.IsSchurStable ∧
    (capacityObj H Ψ P Γ Sigmahat = Real.log |J.det| ∧
      capacityObj H Ψ P Γ Sigmahat = ∑ j : Fin r, Real.log (ρ j)) := by
  intro Fp Htilde W W_pinv KY JY
  have hQ : (decisionMatrix P Γ Sigmahat).PosSemidef := hopt.1.1
  have hSigma_psd : Sigmahat.PosSemidef := (posSemidef_decisionMatrix_iff.mp hQ).1
  have hSigma_symm : Sigmahat.IsSymm := hSigma_psd.isHermitian.isSymm
  have hGamma_abs : Γ * Sigmahat * Sigmahat.hermitianPseudoInverse = Γ :=
    mul_hermitianPseudoInverse_eq_of_posSemidef_decisionMatrix hQ
  have hGamma_U : Γ * (U * Uᵀ) = Γ := by
    rw [hSigma_range, hermitianRangeProj_def, ← Matrix.mul_assoc, hGamma_abs]
  have hP_eq : RMat P = Γ * Sigmahat.hermitianPseudoInverse * Γᵀ := by
    have hM := hM0; rw [feedbackIndepVar_def, schurQ_def, sub_eq_zero] at hM; rw [hM, ← eq_RMat]
  set ΨY : ℝ := psiY H Ψ P Γ Sigmahat
  have hΨY_pos : 0 < ΨY := psiY_pos H hQ hΨ
  have hT_det : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT_unit
  have hTt_det : IsUnit Tᵀ.det := by rwa [det_transpose]
  have hL_det : IsUnit Lambda.det := hLambda_pos.det_pos.ne'.isUnit
  have hSigma_Htilde : Sigmahat * Htildeᵀ = Sigmahat * Hᵀ + Γᵀ := by
    have hpinv_symm : Sigmahat.hermitianPseudoInverseᵀ = Sigmahat.hermitianPseudoInverse := by
      rw [hSigma_pinv, transpose_mul, transpose_mul, transpose_transpose,
        hLambda_pos.inv.isHermitian.isSymm.eq, Matrix.mul_assoc]
    have hpinv_comm : Sigmahat * Sigmahat.hermitianPseudoInverse =
        Sigmahat.hermitianPseudoInverse * Sigmahat := by
      rw [hSigma_pinv, hSigma_fac]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul]
      rw [← Matrix.mul_assoc Lambda, mul_nonsing_inv Lambda hL_det,
        ← Matrix.mul_assoc Lambda⁻¹, nonsing_inv_mul Lambda hL_det]
    have hSigma_pinv_Gamma : Sigmahat * (Sigmahat.hermitianPseudoInverseᵀ * Γᵀ) = Γᵀ := by
      have ht := congrArg Matrix.transpose hGamma_abs
      rw [transpose_mul, transpose_mul, hSigma_symm.eq, hpinv_symm, ← Matrix.mul_assoc,
        ← hpinv_comm, Matrix.mul_assoc] at ht
      simpa only [hpinv_symm] using ht
    dsimp only [Htilde]
    rw [activeFeedbackH_def, transpose_add, transpose_mul, Matrix.mul_add, hSigma_pinv_Gamma]
  have hHtilde_Sigma_Htilde : Htilde * Sigmahat * Htildeᵀ = RMat (ΨY - Ψ) := by
    have hpinv_self : Sigmahat.hermitianPseudoInverse * Sigmahat = U * Uᵀ := by
      rw [hSigma_pinv, hSigma_fac]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul]
      rw [← Matrix.mul_assoc Lambda⁻¹, nonsing_inv_mul Lambda hL_det, Matrix.one_mul]
    calc Htilde * Sigmahat * Htildeᵀ
        = (H + Γ * Sigmahat.hermitianPseudoInverse) * (Sigmahat * Hᵀ + Γᵀ) := by
          rw [Matrix.mul_assoc, hSigma_Htilde]; rfl
      _ = H * Sigmahat * Hᵀ + Γ * (Sigmahat.hermitianPseudoInverse * Sigmahat) * Hᵀ +
            H * Γᵀ + Γ * Sigmahat.hermitianPseudoInverse * Γᵀ := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; simp only [Matrix.mul_assoc]; abel
      _ = H * Sigmahat * Hᵀ + Γ * Hᵀ + H * Γᵀ + RMat P := by rw [hpinv_self, hGamma_U, ← hP_eq]
      _ = RMat (ΨY - Ψ) := by
          rw [eq_RMat (H * Sigmahat * Hᵀ + Γ * Hᵀ + H * Γᵀ)]
          simp only [Matrix.add_apply, ← RMat_add, ΨY, psiY_def]; congr 1; ring
  have hKp_sub_KY : Kp - KY = -(ΨY⁻¹ • (Fp * Sigmahat * Htildeᵀ)) := by
    have hKY_eq : KY = ΨY⁻¹ • (F * Sigmahat * Htildeᵀ + Ψ • Kp) := by
      dsimp only [KY]; rw [gainY_def, Matrix.mul_assoc F Sigmahat Htildeᵀ, hSigma_Htilde,
        Matrix.mul_add]; simp only [Matrix.mul_assoc]; congr 1; abel
    have hFp_S_H : Fp * Sigmahat * Htildeᵀ = F * Sigmahat * Htildeᵀ - (ΨY - Ψ) • Kp := by
      dsimp only [Fp]; rw [activeClosedLoopFp_def]
      change (F - Kp * Htilde) * Sigmahat * Htildeᵀ = F * Sigmahat * Htildeᵀ - (ΨY - Ψ) • Kp
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc Kp, Matrix.mul_assoc Kp,
        hHtilde_Sigma_Htilde, mul_RMat]
    rw [hKY_eq, hFp_S_H, smul_sub, sub_smul, neg_sub]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hΨY_pos.ne']; ring
  let Ω : Matrix (Fin d) (Fin d) ℝ := Sigmahat - ΨY⁻¹ • (Sigmahat * Htildeᵀ * Htilde * Sigmahat)
  have hFp_Omega : Fp * Ω * Fpᵀ = Sigmahat := by
    have h1 : Fp * Sigmahat * Fpᵀ =
        F * Sigmahat * Fᵀ - Kp * Htilde * Sigmahat * Fᵀ -
          F * Sigmahat * Htildeᵀ * Kpᵀ + (ΨY - Ψ) • (Kp * Kpᵀ) := by
      dsimp only [Fp]; rw [activeClosedLoopFp_def]
      change (F - Kp * Htilde) * Sigmahat * (F - Kp * Htilde)ᵀ =
        F * Sigmahat * Fᵀ - Kp * Htilde * Sigmahat * Fᵀ -
          F * Sigmahat * Htildeᵀ * Kpᵀ + (ΨY - Ψ) • (Kp * Kpᵀ)
      rw [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub]
      have hmid : Kp * Htilde * Sigmahat * (Htildeᵀ * Kpᵀ) = (ΨY - Ψ) • (Kp * Kpᵀ) := by
        calc Kp * Htilde * Sigmahat * (Htildeᵀ * Kpᵀ)
            = Kp * (Htilde * Sigmahat * Htildeᵀ) * Kpᵀ := by simp only [Matrix.mul_assoc]
          _ = (ΨY - Ψ) • (Kp * Kpᵀ) := by rw [hHtilde_Sigma_Htilde, mul_RMat, Matrix.smul_mul]
      rw [hmid]; simp only [Matrix.mul_assoc]; abel
    have h2 : ΨY⁻¹ • (Fp * (Sigmahat * Htildeᵀ * Htilde * Sigmahat) * Fpᵀ) =
        ΨY • (KY * KYᵀ) - (F * Sigmahat * Htildeᵀ * Kpᵀ + Kp * Htilde * Sigmahat * Fᵀ) +
          (ΨY - 2 * Ψ) • (Kp * Kpᵀ) := by
      have hfac1 : Fp * (Sigmahat * Htildeᵀ * Htilde * Sigmahat) * Fpᵀ =
          (Fp * Sigmahat * Htildeᵀ) * (Fp * Sigmahat * Htildeᵀ)ᵀ := by
        rw [transpose_mul, transpose_mul, transpose_transpose, hSigma_symm.eq]
        simp only [Matrix.mul_assoc]
      have hfac2 : Fp * Sigmahat * Htildeᵀ = ΨY • KY - ΨY • Kp := by
        have h := congrArg (fun M ↦ -(ΨY • M)) hKp_sub_KY
        rw [smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hΨY_pos.ne', one_smul, smul_sub,
          neg_sub] at h
        exact h.symm
      have hKY_expand : ΨY • KY = F * Sigmahat * Htildeᵀ + Ψ • Kp := by
        dsimp only [KY]; rw [gainY_def, smul_smul, mul_inv_cancel₀ hΨY_pos.ne', one_smul,
          Matrix.mul_assoc F Sigmahat Htildeᵀ, hSigma_Htilde, Matrix.mul_add]
        simp only [Matrix.mul_assoc]; abel
      have hKYt_expand : ΨY • KYᵀ = Htilde * Sigmahat * Fᵀ + Ψ • Kpᵀ := by
        have ht := congrArg Matrix.transpose hKY_expand
        simpa only [transpose_smul, transpose_add, transpose_mul, transpose_transpose,
          hSigma_symm.eq, Matrix.mul_assoc] using ht
      have hprod : (ΨY • KY - ΨY • Kp) * (ΨY • KY - ΨY • Kp)ᵀ =
          (ΨY * ΨY) • (KY * KYᵀ) - ΨY • ((ΨY • KY) * Kpᵀ) -
            ΨY • (Kp * (ΨY • KYᵀ)) + (ΨY * ΨY) • (Kp * Kpᵀ) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
          transpose_apply, smul_eq_mul, Fin.sum_univ_one]
        ring
      rw [hfac1, hfac2, hprod, hKY_expand, hKYt_expand, Matrix.add_mul, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul]
      simp only [Matrix.mul_assoc]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hΨY_pos.ne']; ring
    have h3 : Fp * Ω * Fpᵀ = schurLMI F H Kp Ψ P Γ Sigmahat + Sigmahat := by
      dsimp only [Ω]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, h1, h2, schurLMI_def]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h3, hschurLMI, zero_add]
  let S : Matrix (Fin r) (Fin r) ℝ := T⁻¹ * Lambda * Tᵀ⁻¹
  have hS_pos : S.PosDef := posDef_conj_inv_of_posDef hLambda_pos hT_unit
  have hS_det : IsUnit S.det := hS_pos.det_pos.ne'.isUnit
  have hSinv_pos : S⁻¹.PosDef := hS_pos.inv
  have hWSW : W * S * Wᵀ = Sigmahat := by
    dsimp only [W, S]; rw [transpose_mul, hSigma_fac]
    calc (U * T) * (T⁻¹ * Lambda * Tᵀ⁻¹) * (Tᵀ * Uᵀ)
        = U * ((T * T⁻¹) * Lambda * (Tᵀ⁻¹ * Tᵀ)) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Lambda * Uᵀ := by
          rw [mul_nonsing_inv T hT_det, nonsing_inv_mul Tᵀ hTt_det, Matrix.one_mul, Matrix.mul_one]
  let h : Matrix (Fin 1) (Fin r) ℝ := Htilde * W
  have hhSh : h * S * hᵀ = RMat (ΨY - Ψ) := by
    calc h * S * hᵀ = Htilde * (W * S * Wᵀ) * Htildeᵀ := by
          dsimp only [h]; rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = RMat (ΨY - Ψ) := by rw [hWSW, hHtilde_Sigma_Htilde]
  have hΨY_eq : ΨY = Ψ + (h * S * hᵀ) 0 0 := by rw [hhSh, RMat_apply]; ring
  let Ω_r : Matrix (Fin r) (Fin r) ℝ := S - ΨY⁻¹ • (S * hᵀ * h * S)
  have hW_Omega_r : W * Ω_r * Wᵀ = Ω := by
    dsimp only [Ω_r, Ω, h]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hWSW]
    congr 2; rw [transpose_mul]
    calc W * (S * (Wᵀ * Htildeᵀ) * (Htilde * W) * S) * Wᵀ
        = (W * S * Wᵀ) * Htildeᵀ * Htilde * (W * S * Wᵀ) := by simp only [Matrix.mul_assoc]
      _ = Sigmahat * Htildeᵀ * Htilde * Sigmahat := by rw [hWSW]
  let M_inv : Matrix (Fin r) (Fin r) ℝ := S⁻¹ + Ψ⁻¹ • (hᵀ * h)
  have hOmega_r_Minv : Ω_r * M_inv = 1 := by
    dsimp only [Ω_r, M_inv]
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_nonsing_inv S hS_det]
    have hmid1 : S * hᵀ * h * S * S⁻¹ = S * hᵀ * h := by
      calc S * hᵀ * h * S * S⁻¹ = S * hᵀ * h * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
        _ = S * hᵀ * h := by rw [mul_nonsing_inv S hS_det, Matrix.mul_one]
    have hmid2 : S * hᵀ * h * S * (hᵀ * h) = (ΨY - Ψ) • (S * hᵀ * h) := by
      calc S * hᵀ * h * S * (hᵀ * h) = S * hᵀ * (h * S * hᵀ) * h := by simp only [Matrix.mul_assoc]
        _ = (ΨY - Ψ) • (S * hᵀ * h) := by rw [hhSh, mul_RMat, Matrix.smul_mul]
    rw [hmid1, hmid2, smul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hΨ.ne', hΨY_pos.ne']; rw [Matrix.mul_assoc S hᵀ h]; ring
  have hMinv_Omega_r : M_inv * Ω_r = 1 := mul_eq_one_comm.mp hOmega_r_Minv
  have hOmega_r_pos : Ω_r.PosDef := by
    have hMinv_pos : M_inv.PosDef := by
      have h1 : (hᵀ * h).PosSemidef := by
        simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose,
          Matrix.mul_one] using PosDef.one.posSemidef.conjTranspose_mul_mul_same h
      have h2 := h1.smul (inv_nonneg.mpr hΨ.le)
      exact ⟨hSinv_pos.1.add h2.1, fun x hx ↦ by
        dsimp only [M_inv]; simp only [Matrix.add_apply, mul_add, add_mul, Finsupp.sum_add]
        exact add_pos_of_pos_of_nonneg (hSinv_pos.2 hx) (h2.2 x)⟩
    rw [(Matrix.inv_eq_right_inv hMinv_Omega_r).symm]; exact hMinv_pos.inv
  -- Part (i): Fp * W = W * J and IsUnit J
  have hproj_ker : (1 - U * Uᵀ) * Sigmahat = 0 := by
    rw [hSigma_fac, Matrix.sub_mul, Matrix.one_mul]
    calc U * Lambda * Uᵀ - U * Uᵀ * (U * Lambda * Uᵀ)
        = U * Lambda * Uᵀ - U * ((Uᵀ * U) * Lambda) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hUtU, Matrix.one_mul, sub_self]
  have hX0 : (1 - U * Uᵀ) * (Fp * W) = 0 := by
    let X : Matrix (Fin d) (Fin r) ℝ := (1 - U * Uᵀ) * (Fp * W)
    have hproj_symm : (1 - U * Uᵀ)ᵀ = 1 - U * Uᵀ := by
      rw [transpose_sub, transpose_one, transpose_mul, transpose_transpose]
    have hXOrX : X * Ω_r * Xᵀ = 0 := by
      dsimp only [X]; rw [transpose_mul, hproj_symm]
      calc (1 - U * Uᵀ) * (Fp * W) * Ω_r * ((Fp * W)ᵀ * (1 - U * Uᵀ))
          = (1 - U * Uᵀ) * (Fp * (W * Ω_r * Wᵀ) * Fpᵀ) * (1 - U * Uᵀ) := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hW_Omega_r, hFp_Omega, hproj_ker, Matrix.zero_mul]
    ext i k
    have hquad : star (X i) ⬝ᵥ (Ω_r *ᵥ X i) = 0 := by
      rw [star_trivial]
      calc (X i) ⬝ᵥ (Ω_r *ᵥ X i)
          = ∑ a : Fin r, ∑ b : Fin r, X i a * Ω_r a b * X i b := by
            simp only [dotProduct, mulVec]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
        _ = (X * Ω_r * Xᵀ) i i := by
            simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        _ = 0 := congrFun (congrFun hXOrX i) i
    by_contra hij
    exact (hOmega_r_pos.dotProduct_mulVec_pos (fun h0 ↦ hij (congrFun h0 k))).ne' hquad
  have hFpW : Fp * W = W * J := by
    have h1 : Fp * W = U * (Uᵀ * Fp * U) * T := by
      have hsub : Fp * W - U * Uᵀ * (Fp * W) = 0 := by
        simpa only [Matrix.sub_mul, Matrix.one_mul] using hX0
      calc Fp * W = U * Uᵀ * (Fp * W) := sub_eq_zero.mp hsub
        _ = U * (Uᵀ * Fp * U) * T := by dsimp only [W]; simp only [Matrix.mul_assoc]
    rw [h1, hA_modal]; dsimp only [W]
    calc U * (T * J * T⁻¹) * T = U * (T * J * (T⁻¹ * T)) := by simp only [Matrix.mul_assoc]
      _ = U * T * J := by rw [nonsing_inv_mul T hT_det, Matrix.mul_one, Matrix.mul_assoc]
  have hWpinv_W : W_pinv * W = 1 := modalLeftPseudoInverse_mul_self hUtU hT_unit
  have hWt_Wpinvt : Wᵀ * W_pinvᵀ = 1 := by rw [← transpose_mul, hWpinv_W, transpose_one]
  have hS_eq_JOrJ : S = J * Ω_r * Jᵀ := by
    have hW_eq : W * S * Wᵀ = W * (J * Ω_r * Jᵀ) * Wᵀ := by
      calc W * S * Wᵀ = Fp * (W * Ω_r * Wᵀ) * Fpᵀ := by rw [hWSW, ← hFp_Omega, hW_Omega_r]
        _ = (Fp * W) * Ω_r * (Fp * W)ᵀ := by rw [transpose_mul Fp W]; simp only [Matrix.mul_assoc]
        _ = W * (J * Ω_r * Jᵀ) * Wᵀ := by rw [hFpW, transpose_mul]; simp only [Matrix.mul_assoc]
    calc S = W_pinv * (W * S * Wᵀ) * W_pinvᵀ := by
          simp only [Matrix.mul_assoc]; rw [hWt_Wpinvt, Matrix.mul_one, ← Matrix.mul_assoc,
            hWpinv_W, Matrix.one_mul]
      _ = J * Ω_r * Jᵀ := by
          rw [hW_eq]; simp only [Matrix.mul_assoc]
          rw [hWt_Wpinvt, Matrix.mul_one, ← Matrix.mul_assoc, hWpinv_W, Matrix.one_mul]
  have hJ_unit : IsUnit J := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : S.det = J.det * Ω_r.det * J.det := by
      rw [hS_eq_JOrJ, det_mul, det_mul, det_transpose]
    exact IsUnit.mk0 J.det fun h0 ↦ hS_pos.det_pos.ne' (by rw [hdet, h0, zero_mul, zero_mul])
  have hJ_det : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ_unit
  have hJt_det : IsUnit Jᵀ.det := by rwa [det_transpose]
  have hSchurInfo : Jᵀ * S⁻¹ * J = S⁻¹ + Ψ⁻¹ • (hᵀ * h) := by
    have hOr_inv : Ω_r⁻¹ = M_inv := Matrix.inv_eq_right_inv hOmega_r_Minv
    calc Jᵀ * S⁻¹ * J = (Jᵀ * Jᵀ⁻¹) * Ω_r⁻¹ * (J⁻¹ * J) := by
          rw [hS_eq_JOrJ, Matrix.mul_inv_rev, Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
      _ = S⁻¹ + Ψ⁻¹ • (hᵀ * h) := by
          rw [mul_nonsing_inv Jᵀ hJt_det, nonsing_inv_mul J hJ_det, Matrix.one_mul,
            Matrix.mul_one, hOr_inv]
  -- Part (ii): J is antistable
  have hJ_anti : ∀ μ ∈ spectrum ℂ (J.map Complex.ofRealHom), 1 < ‖μ‖ := by
    intro μ hμ
    obtain ⟨v, hv_ne, hJv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    let Jℂ : Matrix (Fin r) (Fin r) ℂ := J.map Complex.ofRealHom
    let Sinvℂ : Matrix (Fin r) (Fin r) ℂ := S⁻¹.map Complex.ofRealHom
    let hℂ : Matrix (Fin 1) (Fin r) ℂ := h.map Complex.ofRealHom
    have hv_re_pos : 0 < (star v ⬝ᵥ (Sinvℂ *ᵥ v)).re := by
      have hre_quad : (star v ⬝ᵥ (Sinvℂ *ᵥ v)).re =
          (fun i ↦ (v i).re) ⬝ᵥ (S⁻¹ *ᵥ fun i ↦ (v i).re) +
            (fun i ↦ (v i).im) ⬝ᵥ (S⁻¹ *ᵥ fun i ↦ (v i).im) := by
        simp only [Sinvℂ, dotProduct, mulVec, map_apply, Complex.ofRealHom_eq_coe, Complex.re_sum,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hre_quad]
      have h1 : 0 ≤ (fun i ↦ (v i).re) ⬝ᵥ (S⁻¹ *ᵥ fun i ↦ (v i).re) := by
        simpa using hSinv_pos.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (v i).re)
      have h2 : 0 ≤ (fun i ↦ (v i).im) ⬝ᵥ (S⁻¹ *ᵥ fun i ↦ (v i).im) := by
        simpa using hSinv_pos.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (v i).im)
      by_cases hre0 : (fun i ↦ (v i).re) = 0
      · have him_ne : (fun i ↦ (v i).im) ≠ 0 := fun him0 ↦ hv_ne (funext fun i ↦
          Complex.ext (congrFun hre0 i) (congrFun him0 i))
        linarith [show 0 < (fun i ↦ (v i).im) ⬝ᵥ (S⁻¹ *ᵥ fun i ↦ (v i).im) by
          simpa using hSinv_pos.dotProduct_mulVec_pos him_ne]
      · linarith [show 0 < (fun i ↦ (v i).re) ⬝ᵥ (S⁻¹ *ᵥ fun i ↦ (v i).re) by
          simpa using hSinv_pos.dotProduct_mulVec_pos hre0]
    have hJtSJ : (star v ⬝ᵥ (((Jᵀ * S⁻¹ * J).map Complex.ofRealHom) *ᵥ v)).re =
        ‖μ‖ ^ 2 * (star v ⬝ᵥ (Sinvℂ *ᵥ v)).re := by
      have hmap : (Jᵀ * S⁻¹ * J).map Complex.ofRealHom = Jℂᴴ * Sinvℂ * Jℂ := by
        ext i j; simp [Jℂ, Sinvℂ, Matrix.mul_apply]
      rw [hmap, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_conjTranspose, star_star, show Jℂ *ᵥ v = μ • v from hJv, mulVec_smul, star_smul,
        smul_dotProduct, dotProduct_smul]
      simp only [RCLike.star_def, smul_eq_mul]
      rw [← mul_assoc, mul_comm (starRingEnd ℂ μ) μ, Complex.mul_conj,
        Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]
    have hS_hth : (star v ⬝ᵥ (((S⁻¹ + Ψ⁻¹ • (hᵀ * h)).map Complex.ofRealHom) *ᵥ v)).re =
        (star v ⬝ᵥ (Sinvℂ *ᵥ v)).re + Ψ⁻¹ * Complex.normSq ((hℂ *ᵥ v) 0) := by
      have hmap : (S⁻¹ + Ψ⁻¹ • (hᵀ * h)).map Complex.ofRealHom =
          Sinvℂ + (Ψ⁻¹ : ℂ) • (hℂᴴ * hℂ) := by ext i j; simp [Sinvℂ, hℂ, Matrix.mul_apply]
      rw [hmap, ← Complex.ofReal_inv, add_mulVec, dotProduct_add, Complex.add_re, smul_mulVec,
        dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
      congr 2
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star, dotProduct,
        Fin.sum_univ_one, Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj,
        Complex.ofReal_re]
    have hbal : (‖μ‖ ^ 2 - 1) * (star v ⬝ᵥ (Sinvℂ *ᵥ v)).re =
        Ψ⁻¹ * Complex.normSq ((hℂ *ᵥ v) 0) := by
      have hre_eq := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ ↦
        (star v ⬝ᵥ ((M.map Complex.ofRealHom) *ᵥ v)).re) hSchurInfo
      rw [hJtSJ, hS_hth] at hre_eq; linarith
    have hnorm_ge : 1 ≤ ‖μ‖ := by
      have hrhs_nn : 0 ≤ Ψ⁻¹ * Complex.normSq ((hℂ *ᵥ v) 0) :=
        mul_nonneg (inv_nonneg.mpr hΨ.le) (Complex.normSq_nonneg _)
      have hsq_ge : 1 ≤ ‖μ‖ ^ 2 := by nlinarith [hbal]
      nlinarith [norm_nonneg μ]
    refine lt_of_le_of_ne hnorm_ge fun hnorm1 ↦ ?_
    have hh0 : (hℂ *ᵥ v) 0 = 0 := by
      have hnsq0 : Ψ⁻¹ * Complex.normSq ((hℂ *ᵥ v) 0) = 0 := by rw [← hbal, ← hnorm1]; ring
      exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hnsq0).resolve_left (inv_ne_zero hΨ.ne'))
    have hhv0 : hℂ *ᵥ v = 0 := by ext i; rw [Fin.eq_zero i]; exact hh0
    let x : Fin d → ℂ := (W.map Complex.ofRealHom) *ᵥ v
    have hx_ne : x ≠ 0 := fun hx0 ↦ hv_ne (by
      have hWmap : (W_pinv.map Complex.ofRealHom) * (W.map Complex.ofRealHom) = 1 := by
        rw [← map_ofReal_mul, hWpinv_W]; ext i j; simp [Matrix.one_apply, apply_ite]
      calc v = (1 : Matrix (Fin r) (Fin r) ℂ) *ᵥ v := (one_mulVec v).symm
        _ = (W_pinv.map Complex.ofRealHom) *ᵥ x := by dsimp only [x]; rw [← hWmap, mulVec_mulVec]
        _ = 0 := by rw [hx0, mulVec_zero])
    have hHtilde_x : (Htilde.map Complex.ofRealHom) *ᵥ x = 0 := by
      dsimp only [x]; rw [mulVec_mulVec, ← map_ofReal_mul]; exact hhv0
    have hFp_x : (Fp.map Complex.ofRealHom) *ᵥ x = μ • x := by
      dsimp only [x]
      rw [mulVec_mulVec, ← map_ofReal_mul, hFpW, map_ofReal_mul, ← mulVec_mulVec, hJv, mulVec_smul]
    have hF_x : (F.map Complex.ofRealHom) *ᵥ x = μ • x := by
      have hmap : Fp.map Complex.ofRealHom = F.map Complex.ofRealHom -
          (Kp.map Complex.ofRealHom) * (Htilde.map Complex.ofRealHom) := by
        dsimp only [Fp, Htilde]; ext i j; simp [activeClosedLoopFp_def, Matrix.mul_apply]
      rw [hmap, sub_mulVec, ← mulVec_mulVec, hHtilde_x, mulVec_zero, sub_zero] at hFp_x
      exact hFp_x
    have hμ_F : μ ∈ spectrum ℂ (F.map Complex.ofRealHom) :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨x, hx_ne, hF_x⟩
    linarith [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hF μ hμ_F]
  have hJY_schur : JY.IsSchurStable := by
    have hJYSJt : JY * S * Jᵀ = S := by
      have hWSJt : W * S * Jᵀ = Sigmahat * Fpᵀ * W_pinvᵀ := by
        calc W * S * Jᵀ = W * S * (W * J)ᵀ * W_pinvᵀ := by
              rw [transpose_mul]; simp only [Matrix.mul_assoc]; rw [hWt_Wpinvt, Matrix.mul_one]
          _ = Sigmahat * Fpᵀ * W_pinvᵀ := by
              rw [← hFpW, transpose_mul, ← hWSW]; simp only [Matrix.mul_assoc]
      have hdiff : F - KY * Htilde = Fp + (Kp - KY) * Htilde := by
        dsimp only [Fp]; rw [activeClosedLoopFp_def, Matrix.sub_mul]; abel
      have hdiff_Sigma : (F - KY * Htilde) * Sigmahat = Fp * Ω := by
        rw [hdiff, Matrix.add_mul, hKp_sub_KY, Matrix.neg_mul, Matrix.smul_mul, Matrix.neg_mul,
          Matrix.smul_mul, ← sub_eq_add_neg]
        dsimp only [Ω]; rw [Matrix.mul_sub, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
      calc JY * S * Jᵀ = W_pinv * (F - KY * Htilde) * (W * S * Jᵀ) := by
            dsimp only [JY]; simp only [Matrix.mul_assoc]
        _ = W_pinv * ((F - KY * Htilde) * Sigmahat) * Fpᵀ * W_pinvᵀ := by
            rw [hWSJt]; simp only [Matrix.mul_assoc]
        _ = W_pinv * (Fp * Ω * Fpᵀ) * W_pinvᵀ := by rw [hdiff_Sigma]; simp only [Matrix.mul_assoc]
        _ = S := by
            rw [hFp_Omega, ← hWSW]; simp only [Matrix.mul_assoc]
            rw [hWt_Wpinvt, Matrix.mul_one, ← Matrix.mul_assoc, hWpinv_W, Matrix.one_mul]
    have hJY_rel : (Jᵀ * S⁻¹) * JY = S⁻¹ := by
      have hJY_eq : JY = S * Jᵀ⁻¹ * S⁻¹ := by
        calc JY = JY * (S * (Jᵀ * Jᵀ⁻¹) * S⁻¹) := by
              rw [mul_nonsing_inv Jᵀ hJt_det, Matrix.mul_one,
                mul_nonsing_inv S hS_det, Matrix.mul_one]
          _ = S * Jᵀ⁻¹ * S⁻¹ := by simp only [← Matrix.mul_assoc]; rw [hJYSJt]
      rw [hJY_eq]
      calc (Jᵀ * S⁻¹) * (S * Jᵀ⁻¹ * S⁻¹) = Jᵀ * ((S⁻¹ * S) * Jᵀ⁻¹) * S⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = S⁻¹ := by
            rw [nonsing_inv_mul S hS_det, Matrix.one_mul,
              mul_nonsing_inv Jᵀ hJt_det, Matrix.one_mul]
    rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
    intro ν hν
    obtain ⟨w, hw_ne, hJYw⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hν
    let u : Fin r → ℂ := ((Jᵀ * S⁻¹).map Complex.ofRealHom) *ᵥ w
    have hu_ne : u ≠ 0 := fun hu0 ↦ hw_ne (by
      have hleft : ((S * Jᵀ⁻¹).map Complex.ofRealHom) * ((Jᵀ * S⁻¹).map Complex.ofRealHom) = 1 := by
        have hr : (S * Jᵀ⁻¹) * (Jᵀ * S⁻¹) = 1 := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᵀ⁻¹ Jᵀ S⁻¹, nonsing_inv_mul Jᵀ hJt_det,
            Matrix.one_mul, mul_nonsing_inv S hS_det]
        rw [← map_ofReal_mul, hr]; ext i j; simp [Matrix.one_apply, apply_ite]
      calc w = (1 : Matrix (Fin r) (Fin r) ℂ) *ᵥ w := (one_mulVec w).symm
        _ = ((S * Jᵀ⁻¹).map Complex.ofRealHom) *ᵥ u := by
            dsimp only [u]; rw [← hleft, mulVec_mulVec]
        _ = 0 := by rw [hu0, mulVec_zero])
    have hJtu_eq : ν • ((Jᵀ.map Complex.ofRealHom) *ᵥ u) = u := by
      have h2 : ((Jᵀ * S⁻¹).map Complex.ofRealHom) *ᵥ ((JY.map Complex.ofRealHom) *ᵥ w) =
          (S⁻¹.map Complex.ofRealHom) *ᵥ w := by rw [mulVec_mulVec, ← map_ofReal_mul, hJY_rel]
      rw [hJYw, mulVec_smul] at h2
      have h3 := congrArg (((Jᵀ.map Complex.ofRealHom) *ᵥ ·)) h2
      rw [mulVec_smul] at h3; conv_rhs at h3 => rw [mulVec_mulVec, ← map_ofReal_mul]
      exact h3
    have hν_ne : ν ≠ 0 := fun h0 ↦ hu_ne (by rw [h0, zero_smul] at hJtu_eq; exact hJtu_eq.symm)
    have hJtu : (Jᵀ.map Complex.ofRealHom) *ᵥ u = ν⁻¹ • u := by
      have h := congrArg (ν⁻¹ • ·) hJtu_eq
      rwa [smul_smul, inv_mul_cancel₀ hν_ne, one_smul] at h
    have hνinv_mem : ν⁻¹ ∈ spectrum ℂ (J.map Complex.ofRealHom) := by
      rw [← spectrum_transpose_map_ofReal]
      exact Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨u, hu_ne, hJtu⟩
    have hνinv_gt : 1 < ‖ν⁻¹‖ := hJ_anti ν⁻¹ hνinv_mem
    rw [norm_inv] at hνinv_gt
    exact (one_lt_inv₀ (inv_pos.mp (zero_lt_one.trans hνinv_gt))).mp hνinv_gt
  have hcap : capacityObj H Ψ P Γ Sigmahat = Real.log |J.det| := by
    have hSJtSinvJ : S * Jᵀ * S⁻¹ * J = 1 + (Ψ⁻¹ • (S * hᵀ)) * h := by
      rw [Matrix.mul_assoc S Jᵀ, Matrix.mul_assoc S, hSchurInfo, Matrix.mul_add,
        mul_nonsing_inv S hS_det, Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
    have hdet_lhs : (S * Jᵀ * S⁻¹ * J).det = J.det ^ 2 := by
      rw [det_mul, det_mul, det_mul, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv]
      calc S.det * J.det * S.det⁻¹ * J.det = (S.det * S.det⁻¹) * (J.det * J.det) := by ring
        _ = J.det ^ 2 := by rw [mul_inv_cancel₀ hS_det.ne_zero, one_mul, sq]
    have hdet_rhs : (1 + (Ψ⁻¹ • (S * hᵀ)) * h).det = ΨY / Ψ := by
      rw [Matrix.det_one_add_mul_comm, Matrix.det_fin_one]
      simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, Matrix.mul_smul,
        Matrix.smul_apply, smul_eq_mul, ← Matrix.mul_assoc]
      have hh00 : (h * S * hᵀ) 0 0 = ΨY - Ψ := by linarith [hΨY_eq]
      rw [hh00]; field_simp [hΨ.ne']; ring
    have hJsq : |J.det| ^ 2 = ΨY / Ψ := by rw [sq_abs, ← hdet_lhs, hSJtSinvJ, hdet_rhs]
    rw [capacityObj_def]; change (1 / 2 : ℝ) * Real.log (ΨY / Ψ) = Real.log |J.det|
    rw [← hJsq, Real.log_pow, Nat.cast_ofNat]; ring
  exact ⟨⟨hFpW, hJ_unit⟩, hJ_anti, hJY_schur, ⟨hcap, hcap.trans hρ_log.symm⟩⟩

end Papers.arxiv_2609_12069
