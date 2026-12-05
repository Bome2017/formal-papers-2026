module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan-Hong Bao, Yi-Zheng Fan, Lili Liao,
   "Fourier Decomposition and E-Eigenvalues of Hypergraph Polynomials over Finite Abelian
   Groups", arXiv:2610.28177v1, https://arxiv.org/abs/2610.28177v1. Original paper copyright (c)
   2026 Yan-Hong Bao, Yi-Zheng Fan, and Lili Liao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28177.Defs
public import Papers.arxiv_2610_28177.Preliminaries

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Papers.arxiv_2610_28177.AbelianFourier
import Papers.arxiv_2610_28177.FourierDecomposition

/-!
# Orthogonal Fourier Reduction when $G/S$ Is an Elementary Abelian $2$-Group

This module formalizes Section 4 (orthogonal reduction) of Bao–Fan–Liao,
*Fourier Decomposition and E-Eigenvalues of Hypergraph Polynomials over Finite Abelian Groups*
(`arXiv:2610.28177v1`). When $G$ is a finite additive abelian group and $S \le G$ is a subgroup such
that $G / S$ is an elementary abelian $2$-group (equivalently $2G \subseteq S$), every character
$\chi \in S^\perp$ is $\{\pm 1\}$-valued, allowing the normalized character rows indexed by
$S^\perp$ to be completed to a real orthogonal matrix $R$ and yielding an orthogonal reduction of
the hypergraph polynomial, adjacency tensor, E-spectrum, and Z-spectrum of $\mathrm{k\text{-}Cay}(G,
S)$ to those of the Fourier-dual hypergraph $\widetilde{K}$.

## Main declarations

- `AddChar.apply_sq_eq_one_of_mem_orthogonalAnnihilator`,
  `AddChar.apply_eq_one_or_neg_one_of_mem_orthogonalAnnihilator`,
  `AddChar.ofReal_re_apply_of_mem_orthogonalAnnihilator`,
  `AddChar.star_apply_of_mem_orthogonalAnnihilator`:
  characters in $S^\perp$ take values in $\{\pm 1\}$ when $G / S$ is an elementary abelian
  $2$-group.
- `AddChar.exists_realOrthogonalMatrix_extending`, `AddChar.realOrthogonalFourierMatrix`,
  `AddChar.realOrthogonalFourierBlock`:
  existence and orthonormal-basis completion of a real orthogonal matrix extending the normalized
  $S^\perp$ character rows, and its `k`-fold block-diagonal matrix.
- `Hypergraph.linearSubst_poly_kCay_of_orthogonal`,
  `Hypergraph.eval_poly_kCay_transpose_mulVec_of_orthogonal`,
  `Hypergraph.allModeMatrixProd_adjTensor_kCay_of_orthogonal`,
  `Hypergraph.specE_adjTensor_kCay_of_orthogonal`,
  `Hypergraph.specZ_adjTensor_kCay_of_orthogonal`:
  general orthogonal reduction parameterized by any real orthogonal matrix `R` extending the
  normalized $S^\perp$ rows.
- `Hypergraph.linearSubst_poly_kCay_realOrthogonal`, `Hypergraph.eval_poly_kCay_realOrthogonal`,
  `Hypergraph.allModeMatrixProd_adjTensor_kCay_realOrthogonal`,
  `Hypergraph.areOrthogonallySimilar_adjTensor_kCay_reindex`,
  `Hypergraph.specE_adjTensor_kCay_eq_smul`, `Hypergraph.specZ_adjTensor_kCay_eq_smul`:
  orthogonal Fourier reduction for `AddChar.realOrthogonalFourierBlock` and scaling identities
  $\mathrm{Spec}_E(\mathcal{A}_K) = c\,\mathrm{Spec}_E(\mathcal{A}_{\widetilde{K}})$ and
  $\mathrm{Spec}_Z(\mathcal{A}_K) = c\,\mathrm{Spec}_Z(\mathcal{A}_{\widetilde{K}})$.

## Source correspondence

- `arXiv:2610.28177v1` (Section 4):
  - Characters in $S^\perp$ are $\{\pm 1\}$-valued:
    `AddChar.apply_sq_eq_one_of_mem_orthogonalAnnihilator`,
    `AddChar.apply_eq_one_or_neg_one_of_mem_orthogonalAnnihilator`.
  - Real orthonormal basis extension $R$ and block matrix
    $Q = \mathrm{diag}(R, \dots, R)$ (Equation (4.1)):
    `AddChar.exists_realOrthogonalMatrix_extending`, `AddChar.realOrthogonalFourierMatrix`,
    `AddChar.realOrthogonalFourierBlock`.
  - Lemma 4.1:
    `Hypergraph.linearSubst_poly_kCay_realOrthogonal`,
    `Hypergraph.eval_poly_kCay_realOrthogonal`,
    `Hypergraph.allModeMatrixProd_adjTensor_kCay_realOrthogonal`,
    `Hypergraph.areOrthogonallySimilar_adjTensor_kCay_reindex`,
    `Hypergraph.specE_adjTensor_kCay_eq_smul`, `Hypergraph.specZ_adjTensor_kCay_eq_smul`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2610_28177

/-! ### Section 1: Real-Valued Characters in `S.orthogonalAnnihilator` -/

namespace AddChar

section RealValuedAnnihilator

variable {G : Type*} [AddCommGroup G] {S : AddSubgroup G}

/-- When `G ⧸ S` is an elementary abelian $2$-group, every character `χ ∈ S.orthogonalAnnihilator`
satisfies `(χ g) ^ 2 = 1` for all `g : G`. -/
theorem apply_sq_eq_one_of_mem_orthogonalAnnihilator
    (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S)) {χ : AddChar G ℂ}
    (hχ : χ ∈ S.orthogonalAnnihilator) (g : G) :
    χ g ^ 2 = 1 := by
  have h2G : 2 • g ∈ S := (AddCommGroup.isElementaryAbelianTwoGroup_quotient_iff S).mp hS g
  rw [← AddChar.map_nsmul_eq_pow]
  exact (AddSubgroup.mem_orthogonalAnnihilator_iff.mp hχ) (2 • g) h2G

/-- When `G ⧸ S` is an elementary abelian $2$-group, every character `χ ∈ S.orthogonalAnnihilator`
takes values in `{1, -1}`. -/
theorem apply_eq_one_or_neg_one_of_mem_orthogonalAnnihilator
    (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S)) {χ : AddChar G ℂ}
    (hχ : χ ∈ S.orthogonalAnnihilator) (g : G) :
    χ g = 1 ∨ χ g = -1 :=
  sq_eq_one_iff.mp (apply_sq_eq_one_of_mem_orthogonalAnnihilator hS hχ g)

/-- When `G ⧸ S` is an elementary abelian $2$-group, `χ ∈ S.orthogonalAnnihilator` is real-valued:
`((χ g).re : ℂ) = χ g`. -/
theorem ofReal_re_apply_of_mem_orthogonalAnnihilator
    (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S)) {χ : AddChar G ℂ}
    (hχ : χ ∈ S.orthogonalAnnihilator) (g : G) :
    ((χ g).re : ℂ) = χ g := by
  rcases apply_eq_one_or_neg_one_of_mem_orthogonalAnnihilator hS hχ g with h1 | hm1
  · simp [h1]
  · simp [hm1]

/-- When `G ⧸ S` is an elementary abelian $2$-group, `χ ∈ S.orthogonalAnnihilator` satisfies
`star (χ g) = χ g`. -/
theorem star_apply_of_mem_orthogonalAnnihilator
    (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S)) {χ : AddChar G ℂ}
    (hχ : χ ∈ S.orthogonalAnnihilator) (g : G) :
    star (χ g) = χ g := by
  rw [← ofReal_re_apply_of_mem_orthogonalAnnihilator hS hχ g, Complex.star_def,
    Complex.conj_ofReal]

end RealValuedAnnihilator

/-! ### Section 2: Real Orthonormal Completion `R` and Block Matrix `Q` -/

section RealOrthogonalExtension

private noncomputable def charRealVec (G : Type*) [AddCommGroup G] [Fintype G]
    (χ : AddChar G ℂ) : EuclideanSpace ℝ G :=
  (EuclideanSpace.equiv G ℝ).symm
    fun g : G ↦ (Real.sqrt (Fintype.card G : ℝ))⁻¹ * (χ g).re

private lemma charRealVec_apply {G : Type*} [AddCommGroup G] [Fintype G]
    (χ : AddChar G ℂ) (g : G) :
    charRealVec G χ g = (Real.sqrt (Fintype.card G : ℝ))⁻¹ * (χ g).re := rfl

private lemma inner_charRealVec {G : Type*} [AddCommGroup G] [Fintype G]
    {S : AddSubgroup G} (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S))
    {χ ψ : AddChar G ℂ} (hχ : χ ∈ S.orthogonalAnnihilator) (hψ : ψ ∈ S.orthogonalAnnihilator) :
    ⟪charRealVec G χ, charRealVec G ψ⟫_ℝ = if χ = ψ then 1 else 0 := by
  classical
  have hsqrt_sq :
      (Real.sqrt (Fintype.card G : ℝ))⁻¹ * (Real.sqrt (Fintype.card G : ℝ))⁻¹ =
        (Fintype.card G : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hreal :
      ⟪charRealVec G χ, charRealVec G ψ⟫_ℝ =
        (Fintype.card G : ℝ)⁻¹ * ∑ g : G, (χ g).re * (ψ g).re := by
    rw [PiLp.inner_apply]
    have hpt : ∀ g : G,
        inner ℝ (charRealVec G χ g) (charRealVec G ψ g) =
          (Real.sqrt (Fintype.card G : ℝ))⁻¹ * (Real.sqrt (Fintype.card G : ℝ))⁻¹ *
            ((χ g).re * (ψ g).re) := fun g ↦ by
      rw [charRealVec_apply, charRealVec_apply, RCLike.inner_apply, conj_trivial]
      ring
    simp_rw [hpt, ← Finset.mul_sum, hsqrt_sq]
  have hcast :
      ((⟪charRealVec G χ, charRealVec G ψ⟫_ℝ : ℝ) : ℂ) =
        ((if χ = ψ then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    rw [hreal]
    push_cast
    have hterm : ∀ g : G, (((χ g).re : ℂ) * ((ψ g).re : ℂ)) = ψ g * star (χ g) := fun g ↦ by
      rw [ofReal_re_apply_of_mem_orthogonalAnnihilator hS hχ g,
        ofReal_re_apply_of_mem_orthogonalAnnihilator hS hψ g,
        star_apply_of_mem_orthogonalAnnihilator hS hχ g, mul_comm]
    simp_rw [hterm]
    have horth' := fourierInnerProd_self_eq ψ χ
    rw [fourierInnerProd_def] at horth'
    rw [horth']
    by_cases hEq : χ = ψ
    · simp [hEq]
    · simp [hEq, Ne.symm hEq]
  exact Complex.ofReal_injective hcast

/-- When `G ⧸ S` is an elementary abelian $2$-group, the normalized real character rows indexed by
`S.orthogonalAnnihilator` extend to a real orthogonal matrix `R : Matrix (AddChar G ℂ) G ℝ`. -/
theorem exists_realOrthogonalMatrix_extending {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S)) :
    ∃ R : Matrix (AddChar G ℂ) G ℝ,
      R * Rᵀ = 1 ∧
      (∀ g : G, (Rᵀ * R) g g = 1) ∧
      (∀ g h : G, g ≠ h → (Rᵀ * R) g h = 0) ∧
      ∀ χ ∈ S.orthogonalAnnihilator, ∀ g : G,
        R χ g = (Real.sqrt (Fintype.card G : ℝ))⁻¹ * (χ g).re := by
  classical
  let s : Set (AddChar G ℂ) := (S.orthogonalAnnihilator : Set (AddChar G ℂ))
  have hortho : Orthonormal ℝ (s.domRestrict (charRealVec G)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨χ, hχ⟩ ⟨ψ, hψ⟩
    simp only [Set.domRestrict_apply, inner_charRealVec hS hχ hψ, Subtype.mk.injEq]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ G) = Fintype.card (AddChar G ℂ) := by
    rw [finrank_euclideanSpace, AddChar.card_eq]
  obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq hfin
  let R : Matrix (AddChar G ℂ) G ℝ := Matrix.of fun χ g ↦ b χ g
  refine ⟨R, ?_, ?_, ?_, fun χ hχ g ↦ ?_⟩
  · ext χ ψ
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hmul : ∑ g : G, R χ g * (Rᵀ) g ψ = ⟪b ψ, b χ⟫_ℝ := by
      simp only [R, Matrix.of_apply, Matrix.transpose_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial]
    rw [hmul, b.inner_eq_ite]
    by_cases hEq : χ = ψ
    · simp [hEq]
    · simp [hEq, Ne.symm hEq]
  · intro g
    rw [Matrix.mul_apply]
    have hsingle : ∀ χ : AddChar G ℂ,
        Rᵀ g χ * R χ g =
          ⟪EuclideanSpace.single g (1 : ℝ), b χ⟫_ℝ * ⟪b χ, EuclideanSpace.single g (1 : ℝ)⟫_ℝ :=
      fun χ ↦ by
        rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
        simp [R]
    simp_rw [hsingle, b.sum_inner_mul_inner, EuclideanSpace.inner_single_left,
      PiLp.single_apply, conj_trivial, one_mul]
    simp
  · intro g h hgh
    rw [Matrix.mul_apply]
    have hsingle : ∀ χ : AddChar G ℂ,
        Rᵀ g χ * R χ h =
          ⟪EuclideanSpace.single g (1 : ℝ), b χ⟫_ℝ * ⟪b χ, EuclideanSpace.single h (1 : ℝ)⟫_ℝ :=
      fun χ ↦ by
        rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
        simp [R]
    simp_rw [hsingle, b.sum_inner_mul_inner, EuclideanSpace.inner_single_left,
      PiLp.single_apply, ite_eq_right hgh, conj_trivial, one_mul]
  · have hbeq := hb χ hχ
    have hval := congrArg (fun v : EuclideanSpace ℝ G ↦ v g) hbeq
    simpa [R, charRealVec_apply] using hval

/-- A real orthogonal matrix `R : Matrix (AddChar G ℂ) G ℝ` extending the normalized character
rows `χ ∈ S.orthogonalAnnihilator` when `G ⧸ S` is an elementary abelian $2$-group. -/
noncomputable def realOrthogonalFourierMatrix {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S)) :
    Matrix (AddChar G ℂ) G ℝ :=
  Classical.choose (exists_realOrthogonalMatrix_extending S hS)

/-- Right orthogonality `R * Rᵀ = 1` for `AddChar.realOrthogonalFourierMatrix`. -/
theorem realOrthogonalFourierMatrix_mul_transpose {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S)) :
    realOrthogonalFourierMatrix S hS * (realOrthogonalFourierMatrix S hS)ᵀ = 1 :=
  (Classical.choose_spec (exists_realOrthogonalMatrix_extending S hS)).1

/-- Left orthogonality `Rᵀ * R = 1` for `AddChar.realOrthogonalFourierMatrix`. -/
theorem realOrthogonalFourierMatrix_transpose_mul {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (S : AddSubgroup G)
    (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S)) :
    (realOrthogonalFourierMatrix S hS)ᵀ * realOrthogonalFourierMatrix S hS = 1 := by
  have hspec := Classical.choose_spec (exists_realOrthogonalMatrix_extending S hS)
  ext g h
  rw [Matrix.one_apply]
  by_cases hgh : g = h
  · subst hgh
    simp only [↓reduceIte]
    exact hspec.2.1 g
  · simp only [hgh, ↓reduceIte]
    exact hspec.2.2.1 g h hgh

/-- On rows indexed by `χ ∈ S.orthogonalAnnihilator`, `AddChar.realOrthogonalFourierMatrix` equals
`|G|^(-1/2) * (χ g).re`. -/
theorem realOrthogonalFourierMatrix_apply_of_mem_orthogonalAnnihilator {G : Type*}
    [AddCommGroup G] [Fintype G] (S : AddSubgroup G)
    (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S)) {χ : AddChar G ℂ}
    (hχ : χ ∈ S.orthogonalAnnihilator) (g : G) :
    realOrthogonalFourierMatrix S hS χ g = (Real.sqrt (Fintype.card G : ℝ))⁻¹ * (χ g).re :=
  (Classical.choose_spec (exists_realOrthogonalMatrix_extending S hS)).2.2.2 χ hχ g

/-- Cast to `ℂ`, the `S.orthogonalAnnihilator` rows of `AddChar.realOrthogonalFourierMatrix`
coincide with `AddChar.normalizedFourierMatrix`. -/
theorem realOrthogonalFourierMatrix_ofReal_apply_of_mem_orthogonalAnnihilator {G : Type*}
    [AddCommGroup G] [Fintype G] (S : AddSubgroup G)
    (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S)) {χ : AddChar G ℂ}
    (hχ : χ ∈ S.orthogonalAnnihilator) (g : G) :
    (realOrthogonalFourierMatrix S hS χ g : ℂ) = normalizedFourierMatrix G χ g := by
  rw [realOrthogonalFourierMatrix_apply_of_mem_orthogonalAnnihilator S hS hχ g,
    normalizedFourierMatrix_apply, Complex.ofReal_mul,
    ofReal_re_apply_of_mem_orthogonalAnnihilator hS hχ g]

/-- The block-diagonal real orthogonal Fourier matrix `Q = diag(R, ..., R)` across `k` parts. -/
noncomputable def realOrthogonalFourierBlock {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S)) (k : ℕ) :
    Matrix (Fin k × AddChar G ℂ) (Fin k × G) ℝ :=
  Matrix.blockDiagUniform k (realOrthogonalFourierMatrix S hS)

/-- Definitional formula for `AddChar.realOrthogonalFourierBlock`. -/
theorem realOrthogonalFourierBlock_def {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S)) (k : ℕ) :
    realOrthogonalFourierBlock S hS k =
      Matrix.blockDiagUniform k (realOrthogonalFourierMatrix S hS) := rfl

/-- Entry evaluation formula for `AddChar.realOrthogonalFourierBlock`. -/
@[simp, grind =]
theorem realOrthogonalFourierBlock_apply {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S)) (k : ℕ)
    (i₁ i₂ : Fin k) (χ : AddChar G ℂ) (g : G) :
    realOrthogonalFourierBlock S hS k (i₁, χ) (i₂, g) =
      if i₁ = i₂ then realOrthogonalFourierMatrix S hS χ g else 0 := by
  simp [realOrthogonalFourierBlock_def]

/-- Right orthogonality `Q * Qᵀ = 1` for `AddChar.realOrthogonalFourierBlock`. -/
theorem realOrthogonalFourierBlock_mul_transpose {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S)) (k : ℕ) :
    realOrthogonalFourierBlock S hS k * (realOrthogonalFourierBlock S hS k)ᵀ = 1 := by
  classical
  rw [realOrthogonalFourierBlock_def, Matrix.blockDiagUniform_transpose,
    Matrix.blockDiagUniform_mul, realOrthogonalFourierMatrix_mul_transpose S hS,
    Matrix.blockDiagUniform_one]

/-- Left orthogonality `Qᵀ * Q = 1` for `AddChar.realOrthogonalFourierBlock`. -/
theorem realOrthogonalFourierBlock_transpose_mul {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (S : AddSubgroup G)
    (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S)) (k : ℕ) :
    (realOrthogonalFourierBlock S hS k)ᵀ * realOrthogonalFourierBlock S hS k = 1 := by
  rw [realOrthogonalFourierBlock_def, Matrix.blockDiagUniform_transpose,
    Matrix.blockDiagUniform_mul, realOrthogonalFourierMatrix_transpose_mul S hS,
    Matrix.blockDiagUniform_one]

end RealOrthogonalExtension

end AddChar

/-! ### Section 3: General Orthogonal Fourier Reduction for Real Orthogonal Extensions `R` -/

namespace Hypermatrix

section ScaleSpectrum

private lemma specE_smul {r : ℕ} {V K : Type*} [Fintype V] [Field K]
    {c : K} (hc : c ≠ 0) (A : Hypermatrix r V K) :
    specE (c • A) = (c * ·) '' specE A := by
  ext lam
  simp only [mem_specE_iff, Set.mem_image, isEEigenpair_iff, Hypermatrix.contract_smul_left]
  constructor
  · rintro ⟨x, hne, hcon, hnorm⟩
    refine ⟨c⁻¹ * lam, ⟨x, hne, ?_, hnorm⟩, mul_inv_cancel_left₀ hc lam⟩
    have hcon' := congrArg (c⁻¹ • ·) hcon
    simpa [smul_smul, hc] using hcon'
  · rintro ⟨μ, ⟨x, hne, hcon, hnorm⟩, rfl⟩
    refine ⟨x, hne, ?_, hnorm⟩
    rw [hcon, smul_smul]

private lemma specZ_smul {r : ℕ} {V : Type*} [Fintype V]
    {c : ℝ} (hc : c ≠ 0) (A : Hypermatrix r V ℝ) :
    specZ (c • A) = (c * ·) '' specZ A := by
  ext lam
  simp only [mem_specZ_iff, isZEigenpair_def, isEEigenpair_iff, Hypermatrix.contract_smul_left]
  constructor
  · rintro ⟨x, hne, hcon, hnorm⟩
    refine ⟨c⁻¹ * lam, ⟨x, hne, ?_, hnorm⟩, mul_inv_cancel_left₀ hc lam⟩
    have hcon' := congrArg (c⁻¹ • ·) hcon
    simpa [smul_smul, hc] using hcon'
  · rintro ⟨μ, ⟨x, hne, hcon, hnorm⟩, rfl⟩
    refine ⟨x, hne, ?_, hnorm⟩
    rw [hcon, smul_smul]

end ScaleSpectrum

end Hypermatrix

namespace Hypergraph

section GeneralOrthogonalReduction

private lemma fourierScale_pos_real {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (k : ℕ) :
    (0 : ℝ) < (Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) :=
  mul_pos (Nat.cast_pos.mpr Nat.card_pos)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _)

private lemma linearSubst_transpose_kCayLinearForm_of_orthogonal {G : Type*} [AddCommGroup G]
    [Fintype G] (S : AddSubgroup G)
    {k : ℕ} {R : Matrix (AddChar G ℂ) G ℝ} (hRRt : R * Rᵀ = 1)
    (hR_ann : ∀ χ ∈ S.orthogonalAnnihilator, ∀ g : G,
      (R χ g : ℂ) = AddChar.normalizedFourierMatrix G χ g)
    (i : Fin k) {χ : AddChar G ℂ} (hχ : χ ∈ S.orthogonalAnnihilator) :
    MvPolynomial.rectLinearSubst ((Matrix.blockDiagUniform k R)ᵀ.map ((↑) : ℝ → ℂ))
        (AddChar.kCayLinearForm i χ) =
      MvPolynomial.C ((Real.sqrt (Fintype.card G : ℝ) : ℝ) : ℂ) * MvPolynomial.X (i, χ) := by
  classical
  rw [AddChar.kCayLinearForm_def, map_sum]
  have hstep (g : G) :
      MvPolynomial.rectLinearSubst ((Matrix.blockDiagUniform k R)ᵀ.map ((↑) : ℝ → ℂ))
          (MvPolynomial.C (χ g) * MvPolynomial.X (i, g)) =
        ∑ ψ : AddChar G ℂ,
          MvPolynomial.C (χ g * (R ψ g : ℂ)) * MvPolynomial.X (i, ψ) := by
    rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.rectLinearSubst_X, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      rw [Matrix.map_apply, Matrix.transpose_apply, Matrix.blockDiagUniform_apply, ite_eq_left rfl,
        ← mul_assoc, ← map_mul]
    · intro j _ hji
      refine Finset.sum_eq_zero fun ψ _ ↦ ?_
      rw [Matrix.map_apply, Matrix.transpose_apply, Matrix.blockDiagUniform_apply,
        ite_eq_right hji, Complex.ofReal_zero, map_zero, zero_mul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp_rw [hstep]
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (Fintype.card G : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hχ_real : ∀ g : G, χ g = ((Real.sqrt (Fintype.card G : ℝ) * R χ g : ℝ) : ℂ) := fun g ↦ by
    have h1 := hR_ann χ hχ g
    rw [AddChar.normalizedFourierMatrix_apply] at h1
    have hmul := congrArg (((Real.sqrt (Fintype.card G : ℝ) : ℝ) : ℂ) * ·) h1
    conv_rhs at hmul =>
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hsqrt_pos.ne',
        Complex.ofReal_one, one_mul]
    rw [← Complex.ofReal_mul] at hmul
    exact hmul.symm
  rw [Finset.sum_comm, Finset.sum_eq_single χ]
  · simp_rw [← Finset.sum_mul, ← map_sum]
    have hdot : ∑ g : G, χ g * (R χ g : ℂ) = ((Real.sqrt (Fintype.card G : ℝ) : ℝ) : ℂ) := by
      have hr : ∑ g : G, χ g * (R χ g : ℂ) =
          (((Real.sqrt (Fintype.card G : ℝ) * ∑ g : G, R χ g * (Rᵀ) g χ : ℝ)) : ℂ) := by
        simp_rw [hχ_real, Matrix.transpose_apply]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ by ring
      have hdiag : ∑ g : G, R χ g * (Rᵀ) g χ = 1 := by
        have h := congrArg (fun M : Matrix _ _ ℝ ↦ M χ χ) hRRt
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
      rw [hr, hdiag, mul_one]
    rw [hdot]
  · intro ψ _ hψχ
    simp_rw [← Finset.sum_mul, ← map_sum]
    have hdot : ∑ g : G, χ g * (R ψ g : ℂ) = 0 := by
      have hr : ∑ g : G, χ g * (R ψ g : ℂ) =
          (((Real.sqrt (Fintype.card G : ℝ) * ∑ g : G, R χ g * (Rᵀ) g ψ : ℝ)) : ℂ) := by
        simp_rw [hχ_real, Matrix.transpose_apply]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ by ring
      have hoff : ∑ g : G, R χ g * (Rᵀ) g ψ = 0 := by
        have h := congrArg (fun M : Matrix _ _ ℝ ↦ M χ ψ) hRRt
        simpa [Matrix.mul_apply, Matrix.one_apply, hψχ.symm] using h
      rw [hr, hoff, mul_zero, Complex.ofReal_zero]
    rw [hdot, map_zero, zero_mul]
  · intro hnot; exact (hnot (Finset.mem_univ χ)).elim

private lemma fourierScale_mul_pow_sqrt_of_one_le {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (k : ℕ) :
    ((Nat.card S : ℂ) / (Fintype.card G : ℂ)) *
        (((Real.sqrt (Fintype.card G : ℝ) : ℝ) : ℂ) ^ k) =
      (((Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) := by
  have hq : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hreal :
      ((Nat.card S : ℝ) / (Fintype.card G : ℝ)) * (Real.sqrt (Fintype.card G : ℝ)) ^ k =
        (Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) := by
    calc ((Nat.card S : ℝ) / (Fintype.card G : ℝ)) * (Real.sqrt (Fintype.card G : ℝ)) ^ k
        = (Nat.card S : ℝ) *
            ((Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) ^ ((1 : ℝ) / 2)) ^ (k : ℝ)) := by
            rw [div_eq_mul_inv, mul_assoc, Real.sqrt_eq_rpow, Real.rpow_natCast]
      _ = (Nat.card S : ℝ) *
            ((Fintype.card G : ℝ) ^ (-1 : ℝ) * (Fintype.card G : ℝ) ^ ((k : ℝ) / 2)) := by
            rw [Real.rpow_neg_one, ← Real.rpow_mul hq.le]
            congr 3
            ring
      _ = (Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) := by
            rw [← Real.rpow_add hq]
            congr 2
            ring
  have hcast := congrArg ((↑) : ℝ → ℂ) hreal
  simpa using hcast

private lemma map_rectLinearSubst_ofReal {σ τ : Type*} [Fintype τ] (M : Matrix σ τ ℝ)
    (p : MvPolynomial σ ℝ) :
    MvPolynomial.map Complex.ofRealHom (MvPolynomial.rectLinearSubst M p) =
      MvPolynomial.rectLinearSubst (M.map ((↑) : ℝ → ℂ))
        (MvPolynomial.map Complex.ofRealHom p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f i hf =>
    simp [map_mul, hf, map_sum, MvPolynomial.rectLinearSubst_X]

/-- Under any real orthogonal matrix `R : Matrix (AddChar G ℂ) G ℝ` extending the normalized
`S.orthogonalAnnihilator` rows, substituting `Qᵀ` (`Q = blockDiagUniform k R`) maps
`poly ℝ (kCay G S k)` to `c * poly ℝ (kCayFourier G S k)` (`1 ≤ k`). -/
theorem linearSubst_poly_kCay_of_orthogonal {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G)
    {k : ℕ} (hk : 1 ≤ k) {R : Matrix (AddChar G ℂ) G ℝ} (hRRt : R * Rᵀ = 1)
    (hR_ann : ∀ χ ∈ S.orthogonalAnnihilator, ∀ g : G,
      (R χ g : ℂ) = AddChar.normalizedFourierMatrix G χ g) :
    MvPolynomial.rectLinearSubst (Matrix.blockDiagUniform k R)ᵀ (poly ℝ (kCay G S k)) =
      MvPolynomial.C ((Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2)) *
        poly ℝ (kCayFourier G S k) := by
  classical
  let Q : Matrix (Fin k × AddChar G ℂ) (Fin k × G) ℝ := Matrix.blockDiagUniform k R
  let c : ℝ := (Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2)
  have hmap_kCay :
      MvPolynomial.map Complex.ofRealHom (poly ℝ (kCay G S k)) = poly ℂ (kCay G S k) := by
    simp [poly_def]
  have hmap_kCayFourier :
      MvPolynomial.map Complex.ofRealHom (poly ℝ (kCayFourier G S k)) =
        poly ℂ (kCayFourier G S k) := by
    simp [poly_def]
  have hmap_subst :
      MvPolynomial.map Complex.ofRealHom (MvPolynomial.rectLinearSubst Qᵀ (poly ℝ (kCay G S k))) =
        MvPolynomial.rectLinearSubst (Qᵀ.map ((↑) : ℝ → ℂ)) (poly ℂ (kCay G S k)) := by
    rw [map_rectLinearSubst_ofReal, hmap_kCay]
  have hcomplex :
      MvPolynomial.rectLinearSubst (Qᵀ.map ((↑) : ℝ → ℂ)) (poly ℂ (kCay G S k)) =
        MvPolynomial.C (c : ℂ) * poly ℂ (kCayFourier G S k) := by
    rw [poly_kCay_eq_fourier_linearForm S k, MvPolynomial.smul_eq_C_mul, map_mul,
      MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, map_sum]
    have hterm :
        (∑ χ ∈ Finset.univ.filter (· ∈ S.orthogonalAnnihilator),
            MvPolynomial.rectLinearSubst (Qᵀ.map ((↑) : ℝ → ℂ))
              (∏ i : Fin k, AddChar.kCayLinearForm i χ)) =
          MvPolynomial.C (((Real.sqrt (Fintype.card G : ℝ) : ℝ) : ℂ) ^ k) *
            ∑ χ ∈ Finset.univ.filter (· ∈ S.orthogonalAnnihilator),
              ∏ i : Fin k, MvPolynomial.X (i, χ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ hχ ↦ ?_
      rw [map_prod]
      have hχS : χ ∈ S.orthogonalAnnihilator := (Finset.mem_filter.mp hχ).2
      have hf : ∀ i : Fin k,
          MvPolynomial.rectLinearSubst (Qᵀ.map ((↑) : ℝ → ℂ)) (AddChar.kCayLinearForm i χ) =
            MvPolynomial.C ((Real.sqrt (Fintype.card G : ℝ) : ℝ) : ℂ) * MvPolynomial.X (i, χ) :=
        fun i ↦ linearSubst_transpose_kCayLinearForm_of_orthogonal S hRRt hR_ann i hχS
      simp_rw [hf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        map_pow]
    rw [hterm, ← mul_assoc, ← map_mul, fourierScale_mul_pow_sqrt_of_one_le S k,
      poly_kCayFourier G S hk ℂ]
  have hrhs :
      MvPolynomial.map Complex.ofRealHom (MvPolynomial.C c * poly ℝ (kCayFourier G S k)) =
        MvPolynomial.C (c : ℂ) * poly ℂ (kCayFourier G S k) := by
    rw [map_mul, MvPolynomial.map_C, hmap_kCayFourier]
    rfl
  exact MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    (hmap_subst.trans (hcomplex.trans hrhs.symm))

/-- Pointwise polynomial identity `f_K(Qᵀ y) = c * f_{K̃}(y)` under any real orthogonal matrix `R`
extending the normalized `S.orthogonalAnnihilator` rows (`1 ≤ k`). -/
theorem eval_poly_kCay_transpose_mulVec_of_orthogonal {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G)
    {k : ℕ} (hk : 1 ≤ k) {R : Matrix (AddChar G ℂ) G ℝ} (hRRt : R * Rᵀ = 1)
    (hR_ann : ∀ χ ∈ S.orthogonalAnnihilator, ∀ g : G,
      (R χ g : ℂ) = AddChar.normalizedFourierMatrix G χ g)
    (y : Fin k × AddChar G ℂ → ℝ) :
    MvPolynomial.eval ((Matrix.blockDiagUniform k R)ᵀ *ᵥ y) (poly ℝ (kCay G S k)) =
      ((Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2)) *
        MvPolynomial.eval y (poly ℝ (kCayFourier G S k)) := by
  rw [← MvPolynomial.eval_rectLinearSubst,
    linearSubst_poly_kCay_of_orthogonal S hk hRRt hR_ann,
    MvPolynomial.eval_mul, MvPolynomial.eval_C]

/-- Adjacency-tensor transformation `Q^k A_K = c • A_{K̃}` under any real orthogonal matrix `R`
extending the normalized `S.orthogonalAnnihilator` rows (`1 ≤ k`). -/
theorem allModeMatrixProd_adjTensor_kCay_of_orthogonal {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G)
    {k : ℕ} (hk : 1 ≤ k) {R : Matrix (AddChar G ℂ) G ℝ} (hRRt : R * Rᵀ = 1)
    (hR_ann : ∀ χ ∈ S.orthogonalAnnihilator, ∀ g : G,
      (R χ g : ℂ) = AddChar.normalizedFourierMatrix G χ g) :
    Hypermatrix.allModeMatrixProd (Matrix.blockDiagUniform k R) ((kCay G S k).adjTensor k) =
      ((Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2)) •
        (kCayFourier G S k).adjTensor k := by
  let Q : Matrix (Fin k × AddChar G ℂ) (Fin k × G) ℝ := Matrix.blockDiagUniform k R
  let c : ℝ := (Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2)
  have hsymm_lhs : (Hypermatrix.allModeMatrixProd Q ((kCay G S k).adjTensor k)).IsSymmetric :=
    Hypermatrix.IsSymmetric.allModeMatrixProd Q ((kCay G S k).isSymmetric_adjTensor k)
  have hsymm_rhs : (c • (kCayFourier G S k).adjTensor k).IsSymmetric :=
    ((kCayFourier G S k).isSymmetric_adjTensor k).smul c
  refine Hypermatrix.eq_of_isSymmetric_of_eval_eq hsymm_lhs hsymm_rhs fun y ↦ ?_
  rw [Hypermatrix.eval_allModeMatrixProd,
    (kCay G S k).eval_adjTensor hk (kCay_isUniform G S k),
    Hypermatrix.eval_smul_left,
    (kCayFourier G S k).eval_adjTensor hk (kCayFourier_isUniform G S k)]
  simp_rw [← eval_poly]
  rw [eval_poly_kCay_transpose_mulVec_of_orthogonal S hk hRRt hR_ann y]
  ring

/-- Complex E-spectrum scaling under any real orthogonal matrix `R` extending the normalized
`S.orthogonalAnnihilator` rows (`1 ≤ k`). -/
theorem specE_adjTensor_kCay_of_orthogonal {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G)
    {k : ℕ} (hk : 1 ≤ k) {R : Matrix (AddChar G ℂ) G ℝ}
    (hRRt : R * Rᵀ = 1) (hRtR₁ : ∀ g : G, (Rᵀ * R) g g = 1)
    (hRtR₀ : ∀ g h : G, g ≠ h → (Rᵀ * R) g h = 0)
    (hR_ann : ∀ χ ∈ S.orthogonalAnnihilator, ∀ g : G,
      (R χ g : ℂ) = AddChar.normalizedFourierMatrix G χ g) :
    Hypermatrix.specE ((kCay G S k).adjTensor k).toComplex =
      ((((Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) * ·) ''
        Hypermatrix.specE ((kCayFourier G S k).adjTensor k).toComplex := by
  classical
  let Q : Matrix (Fin k × AddChar G ℂ) (Fin k × G) ℝ := Matrix.blockDiagUniform k R
  let c : ℝ := (Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2)
  have hRtR' : Rᵀ * R = 1 := by
    ext g h
    rw [Matrix.one_apply]
    by_cases hgh : g = h
    · subst hgh; simp [hRtR₁]
    · simp [hgh, hRtR₀ g h hgh]
  have hQQt : Q * Qᵀ = 1 := by
    rw [Matrix.blockDiagUniform_transpose, Matrix.blockDiagUniform_mul, hRRt,
      Matrix.blockDiagUniform_one]
  have hQtQ : Qᵀ * Q = 1 := by
    rw [Matrix.blockDiagUniform_transpose, Matrix.blockDiagUniform_mul, hRtR',
      Matrix.blockDiagUniform_one]
  have hQQtℂ : Q.map ((↑) : ℝ → ℂ) * (Q.map ((↑) : ℝ → ℂ))ᵀ = 1 := by
    have hm : Q.map ((↑) : ℝ → ℂ) * (Q.map ((↑) : ℝ → ℂ))ᵀ =
        (Q * Qᵀ).map ((↑) : ℝ → ℂ) := by
      ext i j; simp [Matrix.mul_apply]
    rw [hm, hQQt]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hQtQℂ : (Q.map ((↑) : ℝ → ℂ))ᵀ * Q.map ((↑) : ℝ → ℂ) = 1 := by
    have hm : (Q.map ((↑) : ℝ → ℂ))ᵀ * Q.map ((↑) : ℝ → ℂ) =
        (Qᵀ * Q).map ((↑) : ℝ → ℂ) := by
      ext i j; simp [Matrix.mul_apply]
    rw [hm, hQtQ]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hspec := Hypermatrix.specE_allModeMatrixProd_of_orthogonal hk hQQtℂ hQtQℂ
    ((kCay G S k).adjTensor k).toComplex
  rw [← Hypermatrix.toComplex_allModeMatrixProd,
    allModeMatrixProd_adjTensor_kCay_of_orthogonal S hk hRRt hR_ann] at hspec
  have hsmul : (c • (kCayFourier G S k).adjTensor k).toComplex =
      (c : ℂ) • ((kCayFourier G S k).adjTensor k).toComplex := by
    funext m
    rw [Hypermatrix.toComplex_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Complex.ofReal_mul, Hypermatrix.toComplex_apply]
  rw [hsmul, Hypermatrix.specE_smul (Complex.ofReal_ne_zero.mpr (fourierScale_pos_real S k).ne')]
    at hspec
  exact hspec.symm

/-- Real Z-spectrum scaling under any real orthogonal matrix `R` extending the normalized
`S.orthogonalAnnihilator` rows (`1 ≤ k`). -/
theorem specZ_adjTensor_kCay_of_orthogonal {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G)
    {k : ℕ} (hk : 1 ≤ k) {R : Matrix (AddChar G ℂ) G ℝ}
    (hRRt : R * Rᵀ = 1) (hRtR₁ : ∀ g : G, (Rᵀ * R) g g = 1)
    (hRtR₀ : ∀ g h : G, g ≠ h → (Rᵀ * R) g h = 0)
    (hR_ann : ∀ χ ∈ S.orthogonalAnnihilator, ∀ g : G,
      (R χ g : ℂ) = AddChar.normalizedFourierMatrix G χ g) :
    Hypermatrix.specZ ((kCay G S k).adjTensor k) =
      (((Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2)) * ·) ''
        Hypermatrix.specZ ((kCayFourier G S k).adjTensor k) := by
  classical
  let Q : Matrix (Fin k × AddChar G ℂ) (Fin k × G) ℝ := Matrix.blockDiagUniform k R
  let c : ℝ := (Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2)
  have hRtR' : Rᵀ * R = 1 := by
    ext g h
    rw [Matrix.one_apply]
    by_cases hgh : g = h
    · subst hgh; simp [hRtR₁]
    · simp [hgh, hRtR₀ g h hgh]
  have hQQt : Q * Qᵀ = 1 := by
    rw [Matrix.blockDiagUniform_transpose, Matrix.blockDiagUniform_mul, hRRt,
      Matrix.blockDiagUniform_one]
  have hQtQ : Qᵀ * Q = 1 := by
    rw [Matrix.blockDiagUniform_transpose, Matrix.blockDiagUniform_mul, hRtR',
      Matrix.blockDiagUniform_one]
  have hspec := Hypermatrix.specZ_allModeMatrixProd_of_orthogonal hk hQQt hQtQ
    ((kCay G S k).adjTensor k)
  rw [allModeMatrixProd_adjTensor_kCay_of_orthogonal S hk hRRt hR_ann,
    Hypermatrix.specZ_smul (fourierScale_pos_real S k).ne'] at hspec
  exact hspec.symm

end GeneralOrthogonalReduction

/-! ### Section 4: Orthogonal Fourier Reduction (`AddChar.realOrthogonalFourierBlock`) -/

section RealOrthogonalReduction

/-- Polynomial transformation
`rectLinearSubst Qᵀ (poly ℝ (kCay G S k)) = C c * poly ℝ (kCayFourier G S k)`
for `Q = AddChar.realOrthogonalFourierBlock S hS k` (`3 ≤ k`). -/
theorem linearSubst_poly_kCay_realOrthogonal {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S))
    {k : ℕ} (hk : 3 ≤ k) :
    MvPolynomial.rectLinearSubst (AddChar.realOrthogonalFourierBlock S hS k)ᵀ
        (poly ℝ (kCay G S k)) =
      MvPolynomial.C ((Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2)) *
        poly ℝ (kCayFourier G S k) := by
  rw [AddChar.realOrthogonalFourierBlock_def]
  exact linearSubst_poly_kCay_of_orthogonal S (by omega)
    (AddChar.realOrthogonalFourierMatrix_mul_transpose S hS)
    (fun _ hχ g ↦ AddChar.realOrthogonalFourierMatrix_ofReal_apply_of_mem_orthogonalAnnihilator
      S hS hχ g)

/-- Pointwise polynomial identity $f_K(Q^\top \bm{y}) = c f_{\widetilde{K}}(\bm{y})$ for
`Q = AddChar.realOrthogonalFourierBlock S hS k` (`3 ≤ k`). -/
theorem eval_poly_kCay_realOrthogonal {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S))
    {k : ℕ} (hk : 3 ≤ k) (y : Fin k × AddChar G ℂ → ℝ) :
    MvPolynomial.eval ((AddChar.realOrthogonalFourierBlock S hS k)ᵀ *ᵥ y)
        (poly ℝ (kCay G S k)) =
      ((Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2)) *
        MvPolynomial.eval y (poly ℝ (kCayFourier G S k)) := by
  rw [AddChar.realOrthogonalFourierBlock_def]
  exact eval_poly_kCay_transpose_mulVec_of_orthogonal S (by omega)
    (AddChar.realOrthogonalFourierMatrix_mul_transpose S hS)
    (fun _ hχ g ↦ AddChar.realOrthogonalFourierMatrix_ofReal_apply_of_mem_orthogonalAnnihilator
      S hS hχ g)
    y

/-- Adjacency tensor transformation $Q^k \mathcal{A}_K = c \mathcal{A}_{\widetilde{K}}$ for
`Q = AddChar.realOrthogonalFourierBlock S hS k` (`3 ≤ k`). -/
theorem allModeMatrixProd_adjTensor_kCay_realOrthogonal {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S))
    {k : ℕ} (hk : 3 ≤ k) :
    Hypermatrix.allModeMatrixProd (AddChar.realOrthogonalFourierBlock S hS k)
        ((kCay G S k).adjTensor k) =
      ((Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2)) •
        (kCayFourier G S k).adjTensor k := by
  rw [AddChar.realOrthogonalFourierBlock_def]
  exact allModeMatrixProd_adjTensor_kCay_of_orthogonal S (by omega)
    (AddChar.realOrthogonalFourierMatrix_mul_transpose S hS)
    (fun _ hχ g ↦ AddChar.realOrthogonalFourierMatrix_ofReal_apply_of_mem_orthogonalAnnihilator
      S hS hχ g)

/-- Fixing any identification `e : G ≃ AddChar G ℂ`, the adjacency tensor `(kCay G S k).adjTensor k`
is orthogonally similar to `c • reindex e ((kCayFourier G S k).adjTensor k)` (`3 ≤ k`). -/
theorem areOrthogonallySimilar_adjTensor_kCay_reindex {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (S : AddSubgroup G) (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S))
    {k : ℕ} (hk : 3 ≤ k) (e : G ≃ AddChar G ℂ) :
    Hypermatrix.AreOrthogonallySimilar ((kCay G S k).adjTensor k)
      (((Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2)) •
        fun m : Fin k → Fin k × G ↦
          (kCayFourier G S k).adjTensor k fun l ↦ ((m l).1, e (m l).2)) := by
  classical
  let Qsq : Matrix (Fin k × G) (Fin k × G) ℝ :=
    Matrix.blockDiagUniform k ((AddChar.realOrthogonalFourierMatrix S hS).submatrix e id)
  have hQsq_ortho : Qsq ∈ Matrix.orthogonalGroup (Fin k × G) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    let Rsq : Matrix G G ℝ := (AddChar.realOrthogonalFourierMatrix S hS).submatrix e id
    have hRRt : Rsq * Rsqᵀ = 1 := by
      have he : Function.Bijective (id : G → G) := Function.bijective_id
      rw [Matrix.transpose_submatrix, ← Matrix.submatrix_mul _ _ e id e he,
        AddChar.realOrthogonalFourierMatrix_mul_transpose S hS, Matrix.submatrix_one_equiv]
    rw [Matrix.blockDiagUniform_transpose, Matrix.blockDiagUniform_mul, hRRt,
      Matrix.blockDiagUniform_one]
  refine ⟨Qsq, hQsq_ortho, ?_⟩
  have hall := allModeMatrixProd_adjTensor_kCay_realOrthogonal S hS hk
  funext m
  have hm := congrFun hall (fun l ↦ ((m l).1, e (m l).2))
  simp only [Pi.smul_apply, smul_eq_mul] at hm ⊢
  rw [← hm, Hypermatrix.allModeMatrixProd_apply, Hypermatrix.allModeMatrixProd_apply]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * _) ?_
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [AddChar.realOrthogonalFourierBlock_apply]
  dsimp only [Qsq]
  conv_rhs => rw [← Prod.eta (m l), ← Prod.eta (j l)]
  rw [Matrix.blockDiagUniform_apply, Matrix.submatrix_apply, id_eq]

/-- **Orthogonal Fourier reduction (complex E-spectrum)**: when `G ⧸ S` is an elementary abelian
$2$-group and `3 ≤ k`,
$\mathrm{Spec}_E(\mathcal{A}_K) = c\,\mathrm{Spec}_E(\mathcal{A}_{\widetilde{K}})$
where `c = |S| * |G|^((k - 2) / 2)`. -/
theorem specE_adjTensor_kCay_eq_smul {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S))
    {k : ℕ} (hk : 3 ≤ k) :
    Hypermatrix.specE ((kCay G S k).adjTensor k).toComplex =
      ((((Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) * ·) ''
        Hypermatrix.specE ((kCayFourier G S k).adjTensor k).toComplex := by
  classical
  have hRtR₁ : ∀ g : G,
      ((AddChar.realOrthogonalFourierMatrix S hS)ᵀ *
        AddChar.realOrthogonalFourierMatrix S hS) g g = 1 := fun g ↦ by
    rw [AddChar.realOrthogonalFourierMatrix_transpose_mul S hS, Matrix.one_apply_eq]
  have hRtR₀ : ∀ g h : G, g ≠ h →
      ((AddChar.realOrthogonalFourierMatrix S hS)ᵀ *
        AddChar.realOrthogonalFourierMatrix S hS) g h = 0 := fun g h hgh ↦ by
    rw [AddChar.realOrthogonalFourierMatrix_transpose_mul S hS, Matrix.one_apply_ne hgh]
  exact specE_adjTensor_kCay_of_orthogonal S (by omega)
    (AddChar.realOrthogonalFourierMatrix_mul_transpose S hS) hRtR₁ hRtR₀
    (fun _ hχ g ↦ AddChar.realOrthogonalFourierMatrix_ofReal_apply_of_mem_orthogonalAnnihilator
      S hS hχ g)

/-- **Orthogonal Fourier reduction (real Z-spectrum)**: when `G ⧸ S` is an elementary abelian
$2$-group and `3 ≤ k`,
$\mathrm{Spec}_Z(\mathcal{A}_K) = c\,\mathrm{Spec}_Z(\mathcal{A}_{\widetilde{K}})$
where `c = |S| * |G|^((k - 2) / 2)`. -/
theorem specZ_adjTensor_kCay_eq_smul {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S))
    {k : ℕ} (hk : 3 ≤ k) :
    Hypermatrix.specZ ((kCay G S k).adjTensor k) =
      (((Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2)) * ·) ''
        Hypermatrix.specZ ((kCayFourier G S k).adjTensor k) := by
  classical
  have hRtR₁ : ∀ g : G,
      ((AddChar.realOrthogonalFourierMatrix S hS)ᵀ *
        AddChar.realOrthogonalFourierMatrix S hS) g g = 1 := fun g ↦ by
    rw [AddChar.realOrthogonalFourierMatrix_transpose_mul S hS, Matrix.one_apply_eq]
  have hRtR₀ : ∀ g h : G, g ≠ h →
      ((AddChar.realOrthogonalFourierMatrix S hS)ᵀ *
        AddChar.realOrthogonalFourierMatrix S hS) g h = 0 := fun g h hgh ↦ by
    rw [AddChar.realOrthogonalFourierMatrix_transpose_mul S hS, Matrix.one_apply_ne hgh]
  exact specZ_adjTensor_kCay_of_orthogonal S (by omega)
    (AddChar.realOrthogonalFourierMatrix_mul_transpose S hS) hRtR₁ hRtR₀
    (fun _ hχ g ↦ AddChar.realOrthogonalFourierMatrix_ofReal_apply_of_mem_orthogonalAnnihilator
      S hS hχ g)

end RealOrthogonalReduction

end Hypergraph

end Papers.arxiv_2610_28177
