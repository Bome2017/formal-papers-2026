module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Semrl, "Order embeddings of real
   matrix domains", arXiv:2606.20126, https://arxiv.org/abs/2606.20126. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20126.MainTheorem
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Adjacency, Coherency, and Minkowski Chronogeometry Remarks

Formalization of Section 5, Items 2–3 (`orderembedreal.tex`, lines 1230–1279) of Peter Šemrl's
paper, proved under standard Lean axioms:

* **Item 2 (Adjacency & Loewner order)**: characterization of rank-one adjacency `IsAdjacent A B`
  (`rank (B - A) = 1`) purely in terms of comparability and betweenness comparability, and its
  invariance under order automorphisms of `S_n` (`remark_adjacency_iff_comparable_between`,
  `orderIso_preserves_isAdjacent`, `isOrderIsoOn_univ_preserves_isAdjacent`).
* **Item 3 (Coherency & Minkowski chronogeometry)**: coherency `IsCoherent` (`rank (B - A) ≤ 1`),
  equivalence of adjacency preservation and coherency preservation for injective/bijective maps,
  complex `2 × 2` Hermitian adjacency/coherency, and the linear isomorphism
  `minkowskiToHermitianEquiv : SpacetimeEvent ≃ₗ[ℝ] selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)`
  translating Minkowski lightlikeness into `det (H₁ - H₂) = 0` and `rank (H₁ - H₂) ≤ 1`
  (`areLightlike_iff_det_sub_eq_zero`, `matrix_two_det_eq_zero_iff_rank_le_one`,
  `areLightlike_iff_rank_sub_le_one`, `areLightlike_iff_isCoherentHermitian`).

## Main declarations

* `IsAdjacent`, `AreComparable`, `remark_adjacency_iff_comparable_between`,
  `orderIso_preserves_isAdjacent`, `isOrderIsoOn_univ_preserves_isAdjacent`.
* `IsCoherent`, `isCoherent_iff_eq_or_isAdjacent`, `IsAdjacentHermitian`, `IsCoherentHermitian`,
  `isCoherentHermitian_iff_eq_or_isAdjacentHermitian`,
  `preserves_isAdjacent_iff_preserves_isCoherent_of_injective`,
  `preserves_isAdjacentHermitian_iff_preserves_isCoherentHermitian_of_injective`.
* `SpacetimeEvent`, `AreLightlikeWithSpeed`, `AreLightlike`, `minkowskiToHermitian`,
  `minkowskiToHermitianEquiv`, `areLightlike_iff_det_sub_eq_zero`,
  `matrix_two_det_eq_zero_iff_rank_le_one`, `areLightlike_iff_rank_sub_le_one`,
  `areLightlike_iff_isCoherentHermitian`.

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`, Section 5):
* Item 2 (lines 1230–1242): `IsAdjacent`, `AreComparable`,
  `remark_adjacency_iff_comparable_between`, `orderIso_preserves_isAdjacent`,
  `isOrderIsoOn_univ_preserves_isAdjacent`.
* Item 3 (lines 1243–1279): `IsCoherent`, `IsAdjacentHermitian`, `IsCoherentHermitian`,
  `SpacetimeEvent`, `AreLightlikeWithSpeed`, `AreLightlike`, `minkowskiToHermitian`,
  `minkowskiToHermitianEquiv`, `areLightlike_iff_det_sub_eq_zero`,
  `matrix_two_det_eq_zero_iff_rank_le_one`, `areLightlike_iff_rank_sub_le_one`,
  `areLightlike_iff_isCoherentHermitian`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20126

open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace

section SpectralAdjacencyHelpers

private lemma rank_neg_matrix {m n : ℕ} {K : Type*} [Field K] (M : Matrix (Fin m) (Fin n) K) :
    (-M).rank = M.rank := by
  have h : (-M).mulVecLin = -M.mulVecLin := by ext v i; simp
  rw [Matrix.rank, Matrix.rank, h, LinearMap.range_neg]

private lemma eq_of_rank_sub_eq_zero {n : ℕ} {K : Type*} [Field K]
    {A B : Matrix (Fin n) (Fin n) K} (hr0 : (B - A).rank = 0) : A = B := by
  have hrg : LinearMap.range (B - A).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
  ext i j
  have hv : (B - A) *ᵥ Pi.single j 1 = 0 := by
    have hmem : (B - A).mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule K (Fin n → K)) :=
      hrg ▸ ⟨Pi.single j 1, rfl⟩
    exact (Submodule.mem_bot K).mp hmem
  have hij := congr_fun hv i
  simp only [Matrix.mulVec_single, Pi.zero_apply, MulOpposite.op_one, one_smul] at hij
  exact (sub_eq_zero.mp hij).symm

private lemma symm_le_iff_dotProduct_adj {n : ℕ} {A B : SymmetricMatrix n} :
    A ≤ B ↔ ∀ v : Fin n → ℝ,
      v ⬝ᵥ (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ v ≤
        v ⬝ᵥ (B : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := by
  rw [symm_le_iff]
  have hH : ((B : Matrix (Fin n) (Fin n) ℝ) - A).IsHermitian :=
    (symm_isHermitian B).sub (symm_isHermitian A)
  refine ⟨fun hP v ↦ ?_, fun hv ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_⟩
  · have hq := hP.dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hq; linarith
  · simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]; linarith [hv v]

private lemma unitVec_dotProduct_self_adj {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    x.ofLp ⬝ᵥ x.ofLp = 1 := by
  have h := real_inner_self_eq_norm_sq x
  rw [hx, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [dotProduct] using h

private lemma rankOneProjOfUnitVec_mulVec_self_adj {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (hx : ‖x‖ = 1) :
    ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = x.ofLp := by
  ext i
  simp only [coe_rankOneProjOfUnitVec, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
  have hsum : ∑ j : Fin n, x.ofLp i * x.ofLp j * x.ofLp j =
      x.ofLp i * ∑ j : Fin n, x.ofLp j * x.ofLp j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, show ∑ j : Fin n, x.ofLp j * x.ofLp j = 1 from unitVec_dotProduct_self_adj x hx,
    mul_one]

private noncomputable def specDiagAdj {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (d : Fin n → ℝ) : SymmetricMatrix n :=
  symmOf
    (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hX.eigenvectorUnitary
      (Matrix.diagonal d))
    (by
      have hD : (Matrix.diagonal d).IsHermitian := Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ rfl
      rw [Matrix.IsHermitian, Unitary.conjStarAlgAut_apply, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
        hD.eq]
      simp [Matrix.mul_assoc])

private lemma coe_specDiagAdj {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (d : Fin n → ℝ) :
    (specDiagAdj hX d : Matrix (Fin n) (Fin n) ℝ) =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hX.eigenvectorUnitary
        (Matrix.diagonal d) := rfl

private lemma specDiagAdj_eigenvalues {n : ℕ} (X : SymmetricMatrix n) :
    specDiagAdj (symm_isHermitian X) (symm_isHermitian X).eigenvalues = X := by
  apply ext_symm; rw [coe_specDiagAdj]
  have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ (symm_isHermitian X).eigenvalues) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (symm_isHermitian X).eigenvalues := by
    ext i j; simp
  rw [← hdiag, ← (symm_isHermitian X).spectral_theorem]

private lemma specDiagAdj_mono {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian)
    {d₁ d₂ : Fin n → ℝ} (hd : ∀ i, d₁ i ≤ d₂ i) :
    specDiagAdj hX d₁ ≤ specDiagAdj hX d₂ := by
  rw [symm_le_iff, coe_specDiagAdj, coe_specDiagAdj, Unitary.conjStarAlgAut_apply,
    Unitary.conjStarAlgAut_apply]
  let U : Matrix (Fin n) (Fin n) ℝ := hX.eigenvectorUnitary
  have hdiff : U * Matrix.diagonal d₂ * (star hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) -
      U * Matrix.diagonal d₁ * (star hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) =
      U * Matrix.diagonal (fun i ↦ d₂ i - d₁ i) * Uᴴ := by
    rw [Matrix.star_eq_conjTranspose, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  rw [hdiff]
  exact (Matrix.posSemidef_diagonal_iff.mpr fun i ↦
    sub_nonneg.mpr (hd i)).mul_mul_conjTranspose_same U

private lemma specDiagAdj_smul {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian)
    (c : ℝ) (d : Fin n → ℝ) :
    specDiagAdj hX (c • d) = c • specDiagAdj hX d := by
  apply ext_symm
  rw [coe_smul_symm, coe_specDiagAdj, coe_specDiagAdj, ← map_smul, Matrix.diagonal_smul]

private lemma specDiagAdj_mulVec_eigenvectorBasis {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (d : Fin n → ℝ) (j : Fin n) :
    (specDiagAdj hX d : Matrix (Fin n) (Fin n) ℝ) *ᵥ (hX.eigenvectorBasis j).ofLp =
      d j • (hX.eigenvectorBasis j).ofLp := by
  rw [coe_specDiagAdj, Unitary.conjStarAlgAut_apply, ← hX.eigenvectorUnitary_mulVec j,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hstar : (star hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *ᵥ
      ((hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single j 1) = Pi.single j 1 := by
    rw [Matrix.mulVec_mulVec, hX.eigenvectorUnitary.2.1, Matrix.one_mulVec]
  have hdiag : Matrix.diagonal d *ᵥ Pi.single j (1 : ℝ) = d j • Pi.single j (1 : ℝ) := by
    ext i; rw [Matrix.mulVec_diagonal, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with h <;> simp [h]
  rw [hstar, hdiag, Matrix.mulVec_smul]

private lemma specDiagAdj_single_eq_rankOneProj {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (i₀ : Fin n) :
    specDiagAdj hX (Pi.single i₀ (1 : ℝ)) =
      (rankOneProjOfUnitVec (hX.eigenvectorBasis i₀)
        (hX.eigenvectorBasis.orthonormal.1 i₀)).1 := by
  let b := hX.eigenvectorBasis
  apply ext_symm; apply Matrix.toEuclideanLin.injective
  refine b.toBasis.ext fun j ↦ PiLp.ext fun k ↦ ?_
  have hL : (specDiagAdj hX (Pi.single i₀ (1 : ℝ)) : Matrix (Fin n) (Fin n) ℝ) *ᵥ (b j).ofLp =
      (if j = i₀ then (1 : ℝ) else 0) • (b j).ofLp := by
    rw [specDiagAdj_mulVec_eigenvectorBasis hX _ j, Pi.single_apply, eq_comm]
  have hR : ((rankOneProjOfUnitVec (b i₀) (b.orthonormal.1 i₀)).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ
      (b j).ofLp = (if j = i₀ then (1 : ℝ) else 0) • (b j).ofLp := by
    have hmul : ((rankOneProjOfUnitVec (b i₀) (b.orthonormal.1 i₀)).1 :
        Matrix (Fin n) (Fin n) ℝ) *ᵥ (b j).ofLp = ((b i₀).ofLp ⬝ᵥ (b j).ofLp) • (b i₀).ofLp := by
      ext m; simp only [coe_rankOneProjOfUnitVec, Matrix.mulVec, Matrix.vecMulVec_apply,
        dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hdot : (b i₀).ofLp ⬝ᵥ (b j).ofLp = if j = i₀ then (1 : ℝ) else 0 := by
      have h1 : ⟪b i₀, b j⟫_ℝ = (b i₀).ofLp ⬝ᵥ (b j).ofLp := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp
      rw [← h1]
      by_cases hij : j = i₀
      · subst hij; simp [b.orthonormal.1 j]
      · simp [hij, b.orthonormal.2 (Ne.symm hij)]
    rw [hmul, hdot]; split_ifs with hij
    · subst hij; rfl
    · simp
  rw [coe_rankOneProjOfUnitVec] at hR
  simpa [Matrix.toLpLin_apply] using (congr_fun hL k).trans (congr_fun hR k).symm

private lemma rank_one_symm_eq_smul_proj {n : ℕ} {M : SymmetricMatrix n}
    (hrank : (M : Matrix (Fin n) (Fin n) ℝ).rank = 1) :
    ∃ (P : RankOneProj n) (t : ℝ), t ≠ 0 ∧ M = t • P.1 := by
  classical
  let H := symm_isHermitian M
  have hcard1 : Fintype.card {i : Fin n // H.eigenvalues i ≠ 0} = 1 := by
    rw [← Matrix.rank_diagonal, ← H.rank_eq_rank_diagonal]; exact hrank
  obtain ⟨⟨i₀, hi₀⟩, huniq⟩ := Fintype.card_eq_one_iff.mp hcard1
  let P := rankOneProjOfUnitVec (H.eigenvectorBasis i₀) (H.eigenvectorBasis.orthonormal.1 i₀)
  let lam := H.eigenvalues i₀
  refine ⟨P, lam, hi₀, ?_⟩
  have heig : H.eigenvalues = lam • Pi.single i₀ (1 : ℝ) := by
    ext j; by_cases hj : j = i₀
    · subst hj; simp [lam]
    · have hj0 : H.eigenvalues j = 0 :=
        by_contra fun hne ↦ hj (congrArg Subtype.val (huniq ⟨j, hne⟩))
      simp [hj, hj0]
  calc M = specDiagAdj H H.eigenvalues := (specDiagAdj_eigenvalues M).symm
    _ = specDiagAdj H (lam • Pi.single i₀ 1) := by rw [heig]
    _ = lam • specDiagAdj H (Pi.single i₀ 1) := specDiagAdj_smul H _ _
    _ = lam • P.1 := by rw [specDiagAdj_single_eq_rankOneProj H i₀]

end SpectralAdjacencyHelpers

section Remark2Adjacency

/-- Two symmetric matrices `A, B ∈ S_n` are **adjacent** if `rank (B - A) = 1`. -/
def IsAdjacent {n : ℕ} (A B : SymmetricMatrix n) : Prop :=
  ((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)).rank = 1

theorem isAdjacent_def {n : ℕ} (A B : SymmetricMatrix n) :
    IsAdjacent A B = (((B : Matrix (Fin n) (Fin n) ℝ) - A).rank = 1) := by
  dsimp [IsAdjacent]

@[simp, grind =]
theorem isAdjacent_iff {n : ℕ} {A B : SymmetricMatrix n} :
    IsAdjacent A B ↔ ((B : Matrix (Fin n) (Fin n) ℝ) - A).rank = 1 := Iff.rfl

theorem isAdjacent_comm {n : ℕ} (A B : SymmetricMatrix n) : IsAdjacent A B ↔ IsAdjacent B A := by
  simp only [isAdjacent_iff]
  rw [← neg_sub (A : Matrix (Fin n) (Fin n) ℝ) B, rank_neg_matrix]

/-- Two symmetric matrices `A, B ∈ S_n` are **comparable** in the Loewner order if
`A ≤ B` or `B ≤ A`. -/
def AreComparable {n : ℕ} (A B : SymmetricMatrix n) : Prop := A ≤ B ∨ B ≤ A

theorem areComparable_def {n : ℕ} (A B : SymmetricMatrix n) :
    AreComparable A B = (A ≤ B ∨ B ≤ A) := by
  dsimp [AreComparable]

@[simp, grind =]
theorem areComparable_iff {n : ℕ} {A B : SymmetricMatrix n} :
    AreComparable A B ↔ A ≤ B ∨ B ≤ A := Iff.rfl

theorem areComparable_comm {n : ℕ} (A B : SymmetricMatrix n) :
    AreComparable A B ↔ AreComparable B A := by
  simp only [areComparable_iff, or_comm]

private lemma comparable_between_of_isAdjacent_of_le {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : A ≤ B) (hadj : IsAdjacent A B) :
    ∀ C D : SymmetricMatrix n,
      ((A ≤ C ∧ C ≤ B) ∨ (B ≤ C ∧ C ≤ A)) →
      ((A ≤ D ∧ D ≤ B) ∨ (B ≤ D ∧ D ≤ A)) → AreComparable C D := by
  have hrank : ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).rank = 1 := by
    simpa [coe_sub_symm] using isAdjacent_iff.mp hadj
  obtain ⟨P, t₀, ht₀_ne, hBA_eq⟩ := rank_one_symm_eq_smul_proj hrank
  have ht₀_pos : 0 < t₀ := by
    obtain ⟨x, hx, hPx⟩ := exists_rankOneProjOfUnitVec P
    have hq := symm_le_iff_dotProduct_adj.mp (sub_nonneg.mpr hAB) x.ofLp
    have hPxx : ((P.1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x.ofLp = x.ofLp := by
      rw [hPx]; exact rankOneProjOfUnitVec_mulVec_self_adj x hx
    rw [hBA_eq] at hq
    simp only [coe_zero_symm, Matrix.zero_mulVec, dotProduct_zero, coe_smul_symm,
      Matrix.smul_mulVec, hPxx, dotProduct_smul, smul_eq_mul,
      unitVec_dotProduct_self_adj x hx, mul_one] at hq
    exact lt_of_le_of_ne hq ht₀_ne.symm
  have hcoord : ∀ X : SymmetricMatrix n, (A ≤ X ∧ X ≤ B) ∨ (B ≤ X ∧ X ≤ A) →
      ∃ s : ℝ, X - A = s • P.1 := fun X hX ↦ by
    have hAXB : A ≤ X ∧ X ≤ B :=
      hX.elim id fun ⟨hBX, hXA⟩ ↦ ⟨hAB.trans hBX, hXA.trans hAB⟩
    have h0_scaled : 0 ≤ t₀⁻¹ • (X - A) := by
      rw [symm_le_iff, coe_zero_symm, sub_zero, coe_smul_symm]
      have hpos : ((X - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
        simpa using symm_le_iff.mp (sub_nonneg.mpr hAXB.1)
      exact hpos.smul (inv_nonneg.mpr ht₀_pos.le)
    have hle_P : t₀⁻¹ • (X - A) ≤ P.1 := by
      have h1 : X - A ≤ B - A := sub_le_sub_right hAXB.2 A
      rw [hBA_eq] at h1
      rw [symm_le_iff, coe_smul_symm] at h1 ⊢
      have hps : ((t₀ • P.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) - ↑(X - A) =
          t₀ • ((P.1 : Matrix (Fin n) (Fin n) ℝ) - t₀⁻¹ • ↑(X - A)) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ ht₀_pos.ne', one_smul, coe_smul_symm]
      have h1' : (t₀ • ((P.1 : Matrix (Fin n) (Fin n) ℝ) - t₀⁻¹ • ↑(X - A))).PosSemidef := by
        rw [← hps]; exact h1
      simpa [smul_smul, inv_mul_cancel₀ ht₀_pos.ne', one_smul] using
        h1'.smul (inv_nonneg.mpr ht₀_pos.le)
    obtain ⟨r, _, hr_eq⟩ := eq_smul_rankOneProj_of_le h0_scaled hle_P
    refine ⟨t₀ * r, ?_⟩
    have := congrArg (t₀ • ·) hr_eq
    rwa [smul_smul, mul_inv_cancel₀ ht₀_pos.ne', one_smul, smul_smul] at this
  intro C D hC hD
  obtain ⟨s, hs⟩ := hcoord C hC; obtain ⟨r, hr⟩ := hcoord D hD
  rw [areComparable_iff]
  rcases le_total s r with hsr | hrs
  · left; rw [← sub_nonneg, show D - C = (D - A) - (C - A) by abel, hs, hr, ← sub_smul,
      symm_le_iff, coe_zero_symm, sub_zero, coe_smul_symm]
    exact P.2.posSemidef.smul (sub_nonneg.mpr hsr)
  · right; rw [← sub_nonneg, show C - D = (C - A) - (D - A) by abel, hs, hr, ← sub_smul,
      symm_le_iff, coe_zero_symm, sub_zero, coe_smul_symm]
    exact P.2.posSemidef.smul (sub_nonneg.mpr hrs)

private lemma exists_incomparable_between_of_le_of_two_le_rank {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : A ≤ B) (hrank : 2 ≤ ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).rank) :
    ∃ C D : SymmetricMatrix n,
      A ≤ C ∧ C ≤ B ∧ A ≤ D ∧ D ≤ B ∧ ¬ AreComparable C D := by
  classical
  let M : SymmetricMatrix n := B - A
  let H := symm_isHermitian M
  have hM_pd : (M : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
    change ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).PosSemidef
    simpa using symm_le_iff.mp (sub_nonneg.mpr hAB)
  have hcard : 1 < Fintype.card {i : Fin n // H.eigenvalues i ≠ 0} := by
    rw [← Matrix.rank_diagonal, ← H.rank_eq_rank_diagonal]; exact hrank
  obtain ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩, hne_sub⟩ := Fintype.one_lt_card_iff.mp hcard
  have hi₁₂ : i₁ ≠ i₂ := fun heq ↦ hne_sub (Subtype.ext heq)
  have hl₁ : 0 < H.eigenvalues i₁ := lt_of_le_of_ne (hM_pd.eigenvalues_nonneg i₁) hi₁.symm
  have hl₂ : 0 < H.eigenvalues i₂ := lt_of_le_of_ne (hM_pd.eigenvalues_nonneg i₂) hi₂.symm
  let b := H.eigenvectorBasis
  let P₁ := rankOneProjOfUnitVec (b i₁) (b.orthonormal.1 i₁)
  let P₂ := rankOneProjOfUnitVec (b i₂) (b.orthonormal.1 i₂)
  let C : SymmetricMatrix n := A + H.eigenvalues i₁ • P₁.1
  let D : SymmetricMatrix n := A + H.eigenvalues i₂ • P₂.1
  have hstep_le : ∀ i : Fin n,
      H.eigenvalues i • (rankOneProjOfUnitVec (b i) (b.orthonormal.1 i)).1 ≤ M := fun i ↦ by
    calc H.eigenvalues i • (rankOneProjOfUnitVec (b i) (b.orthonormal.1 i)).1
      _ = H.eigenvalues i • specDiagAdj H (Pi.single i 1) := by
          rw [specDiagAdj_single_eq_rankOneProj H i]
      _ = specDiagAdj H (H.eigenvalues i • Pi.single i 1) := (specDiagAdj_smul H _ _).symm
      _ ≤ specDiagAdj H H.eigenvalues := specDiagAdj_mono H fun j ↦ by
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj, hM_pd.eigenvalues_nonneg j]
      _ = M := specDiagAdj_eigenvalues M
  have hAC : A ≤ C := le_add_of_nonneg_right (by
    rw [symm_le_iff, coe_zero_symm, sub_zero, coe_smul_symm]; exact P₁.2.posSemidef.smul hl₁.le)
  have hAD : A ≤ D := le_add_of_nonneg_right (by
    rw [symm_le_iff, coe_zero_symm, sub_zero, coe_smul_symm]; exact P₂.2.posSemidef.smul hl₂.le)
  have hCB : C ≤ B := (add_le_add_right (hstep_le i₁) A).trans_eq (by dsimp only [M]; abel)
  have hDB : D ≤ B := (add_le_add_right (hstep_le i₂) A).trans_eq (by dsimp only [M]; abel)
  refine ⟨C, D, hAC, hCB, hAD, hDB, ?_⟩
  have hdot_apply : ∀ (i j : Fin n), (b i).ofLp ⬝ᵥ
      ((rankOneProjOfUnitVec (b j) (b.orthonormal.1 j)).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ
      (b i).ofLp = if i = j then 1 else 0 := fun i j ↦ by
    have h1 : ⟪b j, b i⟫_ℝ = (b j).ofLp ⬝ᵥ (b i).ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp
    have hquad : (b i).ofLp ⬝ᵥ
        ((rankOneProjOfUnitVec (b j) (b.orthonormal.1 j)).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ
        (b i).ofLp = ((b j).ofLp ⬝ᵥ (b i).ofLp) ^ 2 := by
      simp only [coe_rankOneProjOfUnitVec, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply,
        Finset.mul_sum, Finset.sum_mul, sq]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hquad, ← h1]
    by_cases hij : i = j
    · subst hij; simp [b.orthonormal.1 i]
    · simp [hij, b.orthonormal.2 (Ne.symm hij)]
  rw [areComparable_iff]; rintro (hCD | hDC)
  · have hle : H.eigenvalues i₁ • P₁.1 ≤ H.eigenvalues i₂ • P₂.1 := by
      simpa [C, D] using sub_le_sub_right hCD A
    have hq := symm_le_iff_dotProduct_adj.mp hle (b i₁).ofLp
    simp only [coe_smul_symm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, P₁, P₂,
      hdot_apply i₁ i₁, hdot_apply i₁ i₂, ↓reduceIte, hi₁₂, mul_one, mul_zero] at hq
    linarith
  · have hle : H.eigenvalues i₂ • P₂.1 ≤ H.eigenvalues i₁ • P₁.1 := by
      simpa [C, D] using sub_le_sub_right hDC A
    have hq := symm_le_iff_dotProduct_adj.mp hle (b i₂).ofLp
    simp only [coe_smul_symm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, P₁, P₂,
      hdot_apply i₂ i₁, hdot_apply i₂ i₂, ↓reduceIte, hi₁₂.symm, mul_one, mul_zero] at hq
    linarith

/-- **Section 5, Item 2**: Two distinct symmetric matrices `A ≠ B` in `S_n` are adjacent
(`rank (B - A) = 1`) if and only if they are comparable and every pair of matrices `C, D ∈ S_n`
lying between `A` and `B` is comparable. -/
theorem remark_adjacency_iff_comparable_between {n : ℕ} {A B : SymmetricMatrix n} (hne : A ≠ B) :
    IsAdjacent A B ↔
      AreComparable A B ∧
        ∀ C D : SymmetricMatrix n,
          ((A ≤ C ∧ C ≤ B) ∨ (B ≤ C ∧ C ≤ A)) →
          ((A ≤ D ∧ D ≤ B) ∨ (B ≤ D ∧ D ≤ A)) → AreComparable C D := by
  refine ⟨fun hadj ↦ ?_, fun ⟨hcomp, hbetw⟩ ↦ ?_⟩
  · have hrank : ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).rank = 1 := by
      simpa [coe_sub_symm] using isAdjacent_iff.mp hadj
    obtain ⟨P, t₀, ht₀_ne, hBA_eq⟩ := rank_one_symm_eq_smul_proj hrank
    rcases lt_or_gt_of_ne ht₀_ne with ht₀_neg | ht₀_pos
    · have hBA : B ≤ A := by
        rw [← sub_nonneg, show A - B = -(B - A) by abel, hBA_eq, ← neg_smul, symm_le_iff,
          coe_zero_symm, sub_zero, coe_smul_symm]
        exact P.2.posSemidef.smul (neg_nonneg.mpr ht₀_neg.le)
      exact ⟨Or.inr hBA, fun C D hC hD ↦
        comparable_between_of_isAdjacent_of_le hBA ((isAdjacent_comm A B).mp hadj) C D
          hC.symm hD.symm⟩
    · have hAB : A ≤ B := by
        rw [← sub_nonneg, hBA_eq, symm_le_iff, coe_zero_symm, sub_zero, coe_smul_symm]
        exact P.2.posSemidef.smul ht₀_pos.le
      exact ⟨Or.inl hAB, comparable_between_of_isAdjacent_of_le hAB hadj⟩
  · by_contra hnot_adj
    have hrank_ne1 : ((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)).rank ≠ 1 :=
      fun h ↦ hnot_adj (isAdjacent_iff.mpr h)
    have hrank_ne0 : ((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)).rank ≠ 0 :=
      fun hr0 ↦ hne (ext_symm (eq_of_rank_sub_eq_zero hr0))
    have hrank2 : 2 ≤ ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).rank := by
      rw [coe_sub_symm]; omega
    rcases areComparable_iff.mp hcomp with hAB | hBA
    · obtain ⟨C, D, hAC, hCB, hAD, hDB, hnot⟩ :=
        exists_incomparable_between_of_le_of_two_le_rank hAB hrank2
      exact hnot (hbetw C D (Or.inl ⟨hAC, hCB⟩) (Or.inl ⟨hAD, hDB⟩))
    · have hrank2' : 2 ≤ ((A - B : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).rank := by
        rw [coe_sub_symm, ← neg_sub (B : Matrix (Fin n) (Fin n) ℝ) A, rank_neg_matrix]
        simpa [coe_sub_symm] using hrank2
      obtain ⟨C, D, hBC, hCA, hBD, hDA, hnot⟩ :=
        exists_incomparable_between_of_le_of_two_le_rank hBA hrank2'
      exact hnot (hbetw C D (Or.inr ⟨hBC, hCA⟩) (Or.inr ⟨hBD, hDA⟩))

/-- Every order automorphism `e : S_n ≃o S_n` preserves and reflects adjacency. -/
theorem orderIso_preserves_isAdjacent {n : ℕ} (e : SymmetricMatrix n ≃o SymmetricMatrix n)
    (A B : SymmetricMatrix n) :
    IsAdjacent (e A) (e B) ↔ IsAdjacent A B := by
  by_cases hAB : A = B
  · subst hAB; simp only [isAdjacent_iff, sub_self, Matrix.rank_zero, zero_ne_one]
  · have heAB : e A ≠ e B := fun h ↦ hAB (e.injective h)
    rw [remark_adjacency_iff_comparable_between heAB, remark_adjacency_iff_comparable_between hAB]
    refine and_congr (by simp only [areComparable_iff, e.le_iff_le]) ⟨fun h C D hC hD ↦ ?_,
      fun h C' D' hC' hD' ↦ ?_⟩
    · have heC : ((e A ≤ e C ∧ e C ≤ e B) ∨ (e B ≤ e C ∧ e C ≤ e A)) := by
        simpa only [e.le_iff_le] using hC
      have heD : ((e A ≤ e D ∧ e D ≤ e B) ∨ (e B ≤ e D ∧ e D ≤ e A)) := by
        simpa only [e.le_iff_le] using hD
      simpa only [areComparable_iff, e.le_iff_le] using h (e C) (e D) heC heD
    · have hC : ((A ≤ e.symm C' ∧ e.symm C' ≤ B) ∨ (B ≤ e.symm C' ∧ e.symm C' ≤ A)) := by
        simpa only [OrderIso.le_symm_apply, OrderIso.symm_apply_le] using hC'
      have hD : ((A ≤ e.symm D' ∧ e.symm D' ≤ B) ∨ (B ≤ e.symm D' ∧ e.symm D' ≤ A)) := by
        simpa only [OrderIso.le_symm_apply, OrderIso.symm_apply_le] using hD'
      have hcomp := h (e.symm C') (e.symm D') hC hD
      rw [areComparable_iff, e.symm.le_iff_le, e.symm.le_iff_le] at hcomp
      exact hcomp

/-- Every order isomorphism `φ : Set.univ → Set.univ` on `S_n` preserves and reflects
adjacency. -/
theorem isOrderIsoOn_univ_preserves_isAdjacent {n : ℕ}
    {φ : ↥(Set.univ : Set (SymmetricMatrix n)) → ↥(Set.univ : Set (SymmetricMatrix n))}
    (hφ : IsOrderIsoOn Set.univ Set.univ φ) (A B : SymmetricMatrix n) :
    IsAdjacent (φ ⟨A, Set.mem_univ A⟩).1 (φ ⟨B, Set.mem_univ B⟩).1 ↔ IsAdjacent A B := by
  let e : SymmetricMatrix n ≃o SymmetricMatrix n :=
    { toFun := fun X ↦ (φ ⟨X, Set.mem_univ X⟩).1
      invFun := fun Y ↦ ((Equiv.ofBijective φ hφ.1).symm ⟨Y, Set.mem_univ Y⟩).1
      left_inv := fun X ↦ congrArg Subtype.val
        ((Equiv.ofBijective φ hφ.1).symm_apply_apply ⟨X, Set.mem_univ X⟩)
      right_inv := fun Y ↦ congrArg Subtype.val
        ((Equiv.ofBijective φ hφ.1).apply_symm_apply ⟨Y, Set.mem_univ Y⟩)
      map_rel_iff' := fun {X Y} ↦
        (hφ.2 ⟨X, Set.mem_univ X⟩ ⟨Y, Set.mem_univ Y⟩).symm }
  exact orderIso_preserves_isAdjacent e A B

end Remark2Adjacency

section Remark3Chronogeometry

/-- Two symmetric matrices `A, B ∈ S_n` are **coherent** if `rank (B - A) ≤ 1`. -/
def IsCoherent {n : ℕ} (A B : SymmetricMatrix n) : Prop :=
  ((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)).rank ≤ 1

theorem isCoherent_def {n : ℕ} (A B : SymmetricMatrix n) :
    IsCoherent A B = (((B : Matrix (Fin n) (Fin n) ℝ) - A).rank ≤ 1) := by dsimp [IsCoherent]

@[simp, grind =]
theorem isCoherent_iff {n : ℕ} {A B : SymmetricMatrix n} :
    IsCoherent A B ↔ ((B : Matrix (Fin n) (Fin n) ℝ) - A).rank ≤ 1 := Iff.rfl

theorem isCoherent_comm {n : ℕ} (A B : SymmetricMatrix n) : IsCoherent A B ↔ IsCoherent B A := by
  simp only [isCoherent_iff]
  rw [← neg_sub (A : Matrix (Fin n) (Fin n) ℝ) B, rank_neg_matrix]

/-- Two real symmetric matrices `A, B ∈ S_n` are coherent if and only if `A = B` or `A` and `B`
are adjacent. -/
theorem isCoherent_iff_eq_or_isAdjacent {n : ℕ} {A B : SymmetricMatrix n} :
    IsCoherent A B ↔ A = B ∨ IsAdjacent A B := by
  rw [isCoherent_iff, isAdjacent_iff, Nat.le_one_iff_eq_zero_or_eq_one]
  exact or_congr ⟨fun hr0 ↦ ext_symm (eq_of_rank_sub_eq_zero hr0), fun h ↦ by subst h; simp⟩
    Iff.rfl

/-- For an injective (in particular bijective) map `f : S_n → S_n`, preserving adjacency is
equivalent to preserving coherency (`orderembedreal.tex`, line 1277). -/
theorem preserves_isAdjacent_iff_preserves_isCoherent_of_injective {n : ℕ}
    {f : SymmetricMatrix n → SymmetricMatrix n} (hf : Function.Injective f) :
    (∀ A B, IsAdjacent A B → IsAdjacent (f A) (f B)) ↔
      (∀ A B, IsCoherent A B → IsCoherent (f A) (f B)) := by
  refine ⟨fun hadj A B hcoh ↦ ?_, fun hcoh A B hadj ↦ ?_⟩
  · rcases isCoherent_iff_eq_or_isAdjacent.mp hcoh with rfl | h
    · exact isCoherent_iff_eq_or_isAdjacent.mpr (Or.inl rfl)
    · exact isCoherent_iff_eq_or_isAdjacent.mpr (Or.inr (hadj A B h))
  · have hne : f A ≠ f B := fun heq ↦ by
      have hAB := hf heq; subst hAB
      simp only [isAdjacent_iff, sub_self, Matrix.rank_zero, zero_ne_one] at hadj
    have hc := hcoh A B (isCoherent_iff_eq_or_isAdjacent.mpr (Or.inr hadj))
    exact (isCoherent_iff_eq_or_isAdjacent.mp hc).resolve_left hne

/-- Two complex Hermitian matrices `A, B` are **adjacent** if `rank (B - A) = 1`. -/
def IsAdjacentHermitian {n : ℕ} (A B : selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  ((B : Matrix (Fin n) (Fin n) ℂ) - (A : Matrix (Fin n) (Fin n) ℂ)).rank = 1

theorem isAdjacentHermitian_def {n : ℕ} (A B : selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) :
    IsAdjacentHermitian A B = (((B : Matrix (Fin n) (Fin n) ℂ) - A).rank = 1) := by
  dsimp [IsAdjacentHermitian]

@[simp, grind =]
theorem isAdjacentHermitian_iff {n : ℕ} {A B : selfAdjoint (Matrix (Fin n) (Fin n) ℂ)} :
    IsAdjacentHermitian A B ↔ ((B : Matrix (Fin n) (Fin n) ℂ) - A).rank = 1 := Iff.rfl

theorem isAdjacentHermitian_comm {n : ℕ} (A B : selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) :
    IsAdjacentHermitian A B ↔ IsAdjacentHermitian B A := by
  simp only [isAdjacentHermitian_iff]
  rw [← neg_sub (A : Matrix (Fin n) (Fin n) ℂ) B, rank_neg_matrix]

/-- Two complex Hermitian matrices `A, B` are **coherent** if `rank (B - A) ≤ 1`. -/
def IsCoherentHermitian {n : ℕ} (A B : selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  ((B : Matrix (Fin n) (Fin n) ℂ) - (A : Matrix (Fin n) (Fin n) ℂ)).rank ≤ 1

theorem isCoherentHermitian_def {n : ℕ} (A B : selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) :
    IsCoherentHermitian A B = (((B : Matrix (Fin n) (Fin n) ℂ) - A).rank ≤ 1) := by
  dsimp [IsCoherentHermitian]

@[simp, grind =]
theorem isCoherentHermitian_iff {n : ℕ} {A B : selfAdjoint (Matrix (Fin n) (Fin n) ℂ)} :
    IsCoherentHermitian A B ↔ ((B : Matrix (Fin n) (Fin n) ℂ) - A).rank ≤ 1 := Iff.rfl

theorem isCoherentHermitian_comm {n : ℕ} (A B : selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) :
    IsCoherentHermitian A B ↔ IsCoherentHermitian B A := by
  simp only [isCoherentHermitian_iff]
  rw [← neg_sub (A : Matrix (Fin n) (Fin n) ℂ) B, rank_neg_matrix]

/-- Two complex Hermitian matrices `A, B` are coherent if and only if `A = B` or `A` and `B`
are adjacent. -/
theorem isCoherentHermitian_iff_eq_or_isAdjacentHermitian {n : ℕ}
    {A B : selfAdjoint (Matrix (Fin n) (Fin n) ℂ)} :
    IsCoherentHermitian A B ↔ A = B ∨ IsAdjacentHermitian A B := by
  rw [isCoherentHermitian_iff, isAdjacentHermitian_iff, Nat.le_one_iff_eq_zero_or_eq_one]
  exact or_congr ⟨fun hr0 ↦ Subtype.ext (eq_of_rank_sub_eq_zero hr0), fun h ↦ by subst h; simp⟩
    Iff.rfl

/-- For an injective (in particular bijective) map on complex `n × n` Hermitian matrices,
preserving adjacency is equivalent to preserving coherency (`orderembedreal.tex`, line 1277). -/
theorem preserves_isAdjacentHermitian_iff_preserves_isCoherentHermitian_of_injective {n : ℕ}
    {f : selfAdjoint (Matrix (Fin n) (Fin n) ℂ) → selfAdjoint (Matrix (Fin n) (Fin n) ℂ)}
    (hf : Function.Injective f) :
    (∀ A B, IsAdjacentHermitian A B → IsAdjacentHermitian (f A) (f B)) ↔
      (∀ A B, IsCoherentHermitian A B → IsCoherentHermitian (f A) (f B)) := by
  refine ⟨fun hadj A B hcoh ↦ ?_, fun hcoh A B hadj ↦ ?_⟩
  · rcases isCoherentHermitian_iff_eq_or_isAdjacentHermitian.mp hcoh with rfl | h
    · exact isCoherentHermitian_iff_eq_or_isAdjacentHermitian.mpr (Or.inl rfl)
    · exact isCoherentHermitian_iff_eq_or_isAdjacentHermitian.mpr (Or.inr (hadj A B h))
  · have hne : f A ≠ f B := fun heq ↦ by
      have hAB := hf heq; subst hAB
      simp only [isAdjacentHermitian_iff, sub_self, Matrix.rank_zero, zero_ne_one] at hadj
    have hc := hcoh A B (isCoherentHermitian_iff_eq_or_isAdjacentHermitian.mpr (Or.inr hadj))
    exact (isCoherentHermitian_iff_eq_or_isAdjacentHermitian.mp hc).resolve_left hne

/-- Classical Minkowski spacetime `M = {(x, y, z, t) : x, y, z, t ∈ ℝ}` of spacetime events. -/
abbrev SpacetimeEvent : Type := ℝ × ℝ × ℝ × ℝ

/-- Two spacetime events `r₁ = (x₁, y₁, z₁, t₁)` and `r₂ = (x₂, y₂, z₂, t₂)` are **lightlike**
with speed of light `c` when `(x₂ - x₁)^2 + (y₂ - y₁)^2 + (z₂ - z₁)^2 = c^2 (t₂ - t₁)^2`. -/
def AreLightlikeWithSpeed (c : ℝ) (r₁ r₂ : SpacetimeEvent) : Prop :=
  (r₂.1 - r₁.1) ^ 2 + (r₂.2.1 - r₁.2.1) ^ 2 + (r₂.2.2.1 - r₁.2.2.1) ^ 2 =
    c ^ 2 * (r₂.2.2.2 - r₁.2.2.2) ^ 2

theorem areLightlikeWithSpeed_def (c : ℝ) (r₁ r₂ : SpacetimeEvent) :
    AreLightlikeWithSpeed c r₁ r₂ =
      ((r₂.1 - r₁.1) ^ 2 + (r₂.2.1 - r₁.2.1) ^ 2 + (r₂.2.2.1 - r₁.2.2.1) ^ 2 =
        c ^ 2 * (r₂.2.2.2 - r₁.2.2.2) ^ 2) := by
  dsimp [AreLightlikeWithSpeed]

@[simp, grind =]
theorem areLightlikeWithSpeed_iff {c : ℝ} {r₁ r₂ : SpacetimeEvent} :
    AreLightlikeWithSpeed c r₁ r₂ ↔
      (r₂.1 - r₁.1) ^ 2 + (r₂.2.1 - r₁.2.1) ^ 2 + (r₂.2.2.1 - r₁.2.2.1) ^ 2 =
        c ^ 2 * (r₂.2.2.2 - r₁.2.2.2) ^ 2 := Iff.rfl

/-- Normalized (`c = 1`) lightlikeness of two Minkowski spacetime events `r₁, r₂`. -/
def AreLightlike (r₁ r₂ : SpacetimeEvent) : Prop := AreLightlikeWithSpeed 1 r₁ r₂

theorem areLightlike_def (r₁ r₂ : SpacetimeEvent) :
    AreLightlike r₁ r₂ = AreLightlikeWithSpeed 1 r₁ r₂ := by dsimp [AreLightlike]

@[simp, grind =]
theorem areLightlike_iff {r₁ r₂ : SpacetimeEvent} :
    AreLightlike r₁ r₂ ↔
      (r₂.1 - r₁.1) ^ 2 + (r₂.2.1 - r₁.2.1) ^ 2 + (r₂.2.2.1 - r₁.2.2.1) ^ 2 =
        (r₂.2.2.2 - r₁.2.2.2) ^ 2 := by
  simp [areLightlike_def]

/-- Canonical identification of Minkowski spacetime `(x, y, z, t)` with `2 × 2` complex
Hermitian matrices `[[t - z, x + i y], [x - i y, t + z]]`. -/
def minkowskiToHermitian (r : SpacetimeEvent) : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨Matrix.of ![![((r.2.2.2 - r.2.2.1 : ℝ) : ℂ), (r.1 : ℂ) + (r.2.1 : ℂ) * Complex.I],
    ![(r.1 : ℂ) - (r.2.1 : ℂ) * Complex.I, ((r.2.2.2 + r.2.2.1 : ℝ) : ℂ)]], by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply, Complex.conj_ofReal, sub_eq_add_neg]⟩

@[simp, grind =]
theorem minkowskiToHermitian_apply (r : SpacetimeEvent) :
    ((minkowskiToHermitian r : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![((r.2.2.2 - r.2.2.1 : ℝ) : ℂ), (r.1 : ℂ) + (r.2.1 : ℂ) * Complex.I],
        ![(r.1 : ℂ) - (r.2.1 : ℂ) * Complex.I, ((r.2.2.2 + r.2.2.1 : ℝ) : ℂ)]] := by
  dsimp [minkowskiToHermitian]

/-- Real linear isomorphism `SpacetimeEvent ≃ₗ[ℝ] selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)`
induced by `minkowskiToHermitian`. -/
noncomputable def minkowskiToHermitianEquiv :
    SpacetimeEvent ≃ₗ[ℝ] selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) where
  toFun := minkowskiToHermitian
  invFun M :=
    let A := (M : Matrix (Fin 2) (Fin 2) ℂ)
    ((A 0 1).re, (A 0 1).im, ((A 1 1).re - (A 0 0).re) / 2, ((A 0 0).re + (A 1 1).re) / 2)
  map_add' r₁ r₂ := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c r := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  left_inv r := by ext <;> simp
  right_inv M := by
    have hH : ((M : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]; exact M.2
    have him00 : ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im = 0 :=
      Complex.conj_eq_iff_im.mp (hH.apply 0 0)
    have him11 : ((M : Matrix (Fin 2) (Fin 2) ℂ) 1 1).im = 0 :=
      Complex.conj_eq_iff_im.mp (hH.apply 1 1)
    have h10 : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
        star ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := (hH.apply 1 0).symm
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> dsimp <;>
      simp only [minkowskiToHermitian_apply, Matrix.of_apply]
    · apply Complex.ext <;> simp [him00]; ring
    · exact Complex.re_add_im _
    · rw [h10]; apply Complex.ext <;> simp
    · apply Complex.ext <;> simp [him11]; ring

@[simp]
theorem coe_minkowskiToHermitianEquiv (r : SpacetimeEvent) :
    minkowskiToHermitianEquiv r = minkowskiToHermitian r := by
  dsimp [minkowskiToHermitianEquiv]

/-- Two spacetime events `r₁, r₂` are lightlike (`c = 1`) if and only if
`det (minkowskiToHermitian r₁ - minkowskiToHermitian r₂) = 0`. -/
theorem areLightlike_iff_det_sub_eq_zero (r₁ r₂ : SpacetimeEvent) :
    AreLightlike r₁ r₂ ↔
      ((minkowskiToHermitian r₁ : Matrix (Fin 2) (Fin 2) ℂ) -
        (minkowskiToHermitian r₂ : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
  have hdet : ((minkowskiToHermitian r₁ : Matrix (Fin 2) (Fin 2) ℂ) -
      (minkowskiToHermitian r₂ : Matrix (Fin 2) (Fin 2) ℂ)).det =
      (((r₂.2.2.2 - r₁.2.2.2) ^ 2 -
        ((r₂.1 - r₁.1) ^ 2 + (r₂.2.1 - r₁.2.1) ^ 2 + (r₂.2.2.1 - r₁.2.2.1) ^ 2) : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, minkowskiToHermitian_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_pow]
    linear_combination ((r₂.2.1 - r₁.2.1 : ℂ) ^ 2) * Complex.I_sq
  rw [hdet, Complex.ofReal_eq_zero, sub_eq_zero, areLightlike_iff, eq_comm]

/-- Over any field `K`, a `2 × 2` matrix has zero determinant if and only if its rank is at most
`1`. -/
theorem matrix_two_det_eq_zero_iff_rank_le_one {K : Type*} [Field K]
    (M : Matrix (Fin 2) (Fin 2) K) :
    M.det = 0 ↔ M.rank ≤ 1 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrk
  change M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = 2 at hrk
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun ⟨v, hv_ne, hv_mul⟩ ↦ ?_, fun hle ↦ ?_⟩
  · have hker_ne : LinearMap.ker M.mulVecLin ≠ ⊥ := fun hbot ↦ hv_ne (by
      have hm : v ∈ LinearMap.ker M.mulVecLin := hv_mul; rwa [hbot, Submodule.mem_bot] at hm)
    have hker_pos : 0 < Module.finrank K (LinearMap.ker M.mulVecLin) :=
      Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hker_ne)
    omega
  · have hker_pos : 0 < Module.finrank K (LinearMap.ker M.mulVecLin) := by omega
    have hker_ne : LinearMap.ker M.mulVecLin ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hker_ne
    exact ⟨v, hv_ne, hv_mem⟩

/-- Two Minkowski spacetime events `r₁, r₂` are lightlike if and only if the difference of their
corresponding `2 × 2` complex Hermitian matrices has rank at most `1`. -/
theorem areLightlike_iff_rank_sub_le_one (r₁ r₂ : SpacetimeEvent) :
    AreLightlike r₁ r₂ ↔
      ((minkowskiToHermitian r₁ : Matrix (Fin 2) (Fin 2) ℂ) -
        (minkowskiToHermitian r₂ : Matrix (Fin 2) (Fin 2) ℂ)).rank ≤ 1 :=
  (areLightlike_iff_det_sub_eq_zero r₁ r₂).trans (matrix_two_det_eq_zero_iff_rank_le_one _)

/-- Two Minkowski spacetime events `r₁, r₂` are lightlike if and only if their corresponding
`2 × 2` complex Hermitian matrices are coherent. -/
theorem areLightlike_iff_isCoherentHermitian (r₁ r₂ : SpacetimeEvent) :
    AreLightlike r₁ r₂ ↔
      IsCoherentHermitian (minkowskiToHermitian r₁) (minkowskiToHermitian r₂) :=
  (areLightlike_iff_rank_sub_le_one r₁ r₂).trans (isCoherentHermitian_comm _ _)

end Remark3Chronogeometry

end Papers.arxiv_2606_20126
