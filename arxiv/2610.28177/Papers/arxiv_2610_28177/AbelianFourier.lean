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

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Finite Abelian Character Theory, Fourier Unitarity, and Walsh–Hadamard Orthogonality

This module develops finite abelian character theory, normalized Fourier matrices, and
elementary abelian $2$-group / Walsh–Hadamard characterizations on top of
`Papers.arxiv_2610_28177.Defs` and `PaperLib.Analysis.Fourier.FiniteAbelian`.

## Main declarations

- **Character orthogonality and annihilator duality**:
  `AddChar.fourierInnerProd_self_eq`, `AddSubgroup.orthogonalAnnihilatorAddEquivQuotient`,
  `AddSubgroup.card_orthogonalAnnihilator_eq_card_quotient`,
  `AddSubgroup.card_quotient_eq_index`,
  `AddSubgroup.card_orthogonalAnnihilator_eq_index`,
  `AddSubgroup.fintypeCard_orthogonalAnnihilator_eq_index`,
  `AddSubgroup.card_filter_orthogonalAnnihilator_eq_index`.
- **Fourier expansions of subgroup indicators**:
  `AddSubgroup.indicator_eq_fourier_sum`, `AddSubgroup.ite_mem_eq_fourier_sum`,
  `AddSubgroup.indicator_sum_eq_fourier_prod`, `AddSubgroup.ite_sum_mem_eq_fourier_prod`.
- **Unitarity of normalized Fourier matrices and block-diagonal matrices**:
  `Matrix.blockDiagUniform_mul`, `Matrix.blockDiagUniform_conjTranspose`,
  `Matrix.blockDiagUniform_transpose`, `Matrix.blockDiagUniform_one`,
  `AddChar.normalizedFourierMatrix_mul_conjTranspose`,
  `AddChar.normalizedFourierMatrix_conjTranspose_mul`,
  `AddChar.normalizedFourierBlock_mul_conjTranspose`,
  `AddChar.normalizedFourierBlock_conjTranspose_mul`,
  `AddChar.bijective_mulVec_normalizedFourierBlock`,
  `AddChar.bijective_mulVec_conjTranspose_normalizedFourierBlock`.
- **Elementary abelian $2$-groups and Walsh–Hadamard orthogonality**:
  `AddCommGroup.isElementaryAbelianTwoGroup_iff_two_nsmul_eq_zero`,
  `AddCommGroup.isElementaryAbelianTwoGroup_quotient_iff`,
  `AddCommGroup.isElementaryAbelianTwoGroup_pi_zmod_two`,
  `AddCommGroup.isElementaryAbelianTwoGroup_iff_exists_addEquiv_pi_zmod_two`,
  `AddChar.walshChar_zero`, `AddChar.walshChar_add`, `AddChar.walshChar_injective`,
  `AddChar.walshCharEquiv`, `AddChar.walshChar_bijective`,
  `Matrix.walshHadamardMatrix_transpose`, `Matrix.walshHadamardMatrix_map_ofReal`,
  `Matrix.walshHadamardMatrix_mul_transpose`, `Matrix.walshHadamardMatrix_transpose_mul`,
  `Matrix.walshHadamardMatrix_mem_orthogonalGroup`.

## Source correspondence

- `arXiv:2610.28177v1` (Sections 3.1, 3.2, and 4):
  - Equation (3.1): `AddChar.fourierInnerProd_self_eq`
  - Equation (3.4): `AddSubgroup.orthogonalAnnihilatorAddEquivQuotient`,
    `AddSubgroup.card_orthogonalAnnihilator_eq_card_quotient`,
    `AddSubgroup.card_quotient_eq_index`,
    `AddSubgroup.card_orthogonalAnnihilator_eq_index`,
    `AddSubgroup.fintypeCard_orthogonalAnnihilator_eq_index`,
    `AddSubgroup.card_filter_orthogonalAnnihilator_eq_index`
  - Lemma 3.1 (Equation (3.5)):
    `AddSubgroup.indicator_eq_fourier_sum`, `AddSubgroup.ite_mem_eq_fourier_sum`
  - Equation (3.6):
    `AddSubgroup.indicator_sum_eq_fourier_prod`, `AddSubgroup.ite_sum_mem_eq_fourier_prod`
  - Section 3.2 ($U$ and $P = \mathrm{diag}(U, \dots, U)$ unitarity):
    `Matrix.blockDiagUniform_mul`, `Matrix.blockDiagUniform_conjTranspose`,
    `Matrix.blockDiagUniform_transpose`, `Matrix.blockDiagUniform_one`,
    `AddChar.normalizedFourierMatrix_mul_conjTranspose`,
    `AddChar.normalizedFourierMatrix_conjTranspose_mul`,
    `AddChar.normalizedFourierBlock_mul_conjTranspose`,
    `AddChar.normalizedFourierBlock_conjTranspose_mul`,
    `AddChar.bijective_mulVec_normalizedFourierBlock`,
    `AddChar.bijective_mulVec_conjTranspose_normalizedFourierBlock`
  - Section 4 (elementary abelian $2$-groups, $2G \subseteq S$, Walsh–Hadamard orthogonality):
    `AddCommGroup.isElementaryAbelianTwoGroup_iff_two_nsmul_eq_zero`,
    `AddCommGroup.isElementaryAbelianTwoGroup_quotient_iff`,
    `AddCommGroup.isElementaryAbelianTwoGroup_pi_zmod_two`,
    `AddCommGroup.isElementaryAbelianTwoGroup_iff_exists_addEquiv_pi_zmod_two`,
    `AddChar.walshChar_zero`, `AddChar.walshChar_add`, `AddChar.walshChar_injective`,
    `AddChar.walshCharEquiv`, `AddChar.walshChar_bijective`,
    `Matrix.walshHadamardMatrix_transpose`, `Matrix.walshHadamardMatrix_map_ofReal`,
    `Matrix.walshHadamardMatrix_mul_transpose`, `Matrix.walshHadamardMatrix_transpose_mul`,
    `Matrix.walshHadamardMatrix_mem_orthogonalGroup`.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2610_28177

/-! ### Section 1: Character Orthogonality, Inversion, Annihilator Duality, and Indicators -/

namespace AddChar

section FourierInversion

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Character orthogonality with respect to the normalized inner product `AddChar.fourierInnerProd`:
$\langle \chi, \psi \rangle = 1$ if $\chi = \psi$, and $0$ otherwise. -/
theorem fourierInnerProd_self_eq (χ ψ : AddChar G ℂ) [Decidable (χ = ψ)] :
    fourierInnerProd G (χ : G → ℂ) (ψ : G → ℂ) = if χ = ψ then 1 else 0 := by
  classical
  rw [fourierInnerProd_def]
  have hsum : ∑ g : G, χ g * star (ψ g) = if χ = ψ then (Fintype.card G : ℂ) else 0 := by
    have hcomm : ∑ g : G, χ g * star (ψ g) = ∑ g : G, star (ψ g) * χ g :=
      Finset.sum_congr rfl fun g _ ↦ mul_comm _ _
    rw [hcomm, AddChar.sum_star_mul_eq_ite]
    by_cases h : χ = ψ
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hsum]
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases h : χ = ψ <;> simp [h, hcard]

end FourierInversion

end AddChar

namespace AddSubgroup

section AnnihilatorDuality

/-- Canonical additive equivalence $S^\perp \simeq+ \widehat{G / S}$ between the orthogonal
annihilator of an additive subgroup `S ≤ G` and the character group of the quotient `G ⧸ S`. -/
def orthogonalAnnihilatorAddEquivQuotient (G : Type*) [AddCommGroup G] (S : AddSubgroup G) :
    S.orthogonalAnnihilator ≃+ AddChar (G ⧸ S) ℂ where
  toFun χ :=
    AddChar.toAddMonoidHomEquiv.symm
      (QuotientAddGroup.lift S χ.1.toAddMonoidHom fun x hx ↦
        AddMonoidHom.mem_ker.mpr ((AddSubgroup.mem_orthogonalAnnihilator_iff.mp χ.2) x hx))
  invFun ψ :=
    ⟨ψ.compAddMonoidHom (QuotientAddGroup.mk' S),
      AddSubgroup.mem_orthogonalAnnihilator_iff.mpr fun s hs ↦ by
        simp [(QuotientAddGroup.eq_zero_iff s).mpr hs]⟩
  left_inv χ := Subtype.ext (by ext g; rfl)
  right_inv ψ := by
    ext q
    refine QuotientAddGroup.induction_on q fun g ↦ rfl
  map_add' χ₁ χ₂ := by
    ext q
    refine QuotientAddGroup.induction_on q fun g ↦ ?_
    change ((χ₁ + χ₂).1 g : ℂ) = χ₁.1 g * χ₂.1 g
    rw [AddSubgroup.coe_add, AddChar.add_apply]

/-- Definitional formula for `AddSubgroup.orthogonalAnnihilatorAddEquivQuotient`. -/
theorem orthogonalAnnihilatorAddEquivQuotient_def (G : Type*) [AddCommGroup G]
    (S : AddSubgroup G) :
    (orthogonalAnnihilatorAddEquivQuotient G S : S.orthogonalAnnihilator → AddChar (G ⧸ S) ℂ) =
      fun χ ↦ AddChar.toAddMonoidHomEquiv.symm
        (QuotientAddGroup.lift S χ.1.toAddMonoidHom fun x hx ↦
          AddMonoidHom.mem_ker.mpr ((AddSubgroup.mem_orthogonalAnnihilator_iff.mp χ.2) x hx)) := rfl

/-- Evaluation of `AddSubgroup.orthogonalAnnihilatorAddEquivQuotient` on a coset `(g : G ⧸ S)`. -/
@[simp, grind =]
theorem orthogonalAnnihilatorAddEquivQuotient_apply {G : Type*} [AddCommGroup G]
    (S : AddSubgroup G) (χ : S.orthogonalAnnihilator) (g : G) :
    orthogonalAnnihilatorAddEquivQuotient G S χ (g : G ⧸ S) = χ.1 g := rfl

/-- Evaluation of the inverse of `AddSubgroup.orthogonalAnnihilatorAddEquivQuotient` at
`g : G`. -/
@[simp, grind =]
theorem orthogonalAnnihilatorAddEquivQuotient_symm_apply {G : Type*} [AddCommGroup G]
    (S : AddSubgroup G) (ψ : AddChar (G ⧸ S) ℂ) (g : G) :
    ((orthogonalAnnihilatorAddEquivQuotient G S).symm ψ : AddChar G ℂ) g = ψ (g : G ⧸ S) := rfl

/-- Cardinality of the orthogonal annihilator equals the cardinality of the quotient `G ⧸ S`:
$|S^\perp| = |G / S|$. -/
theorem card_orthogonalAnnihilator_eq_card_quotient {G : Type*} [AddCommGroup G] [Finite G]
    (S : AddSubgroup G) :
    Nat.card S.orthogonalAnnihilator = Nat.card (G ⧸ S) := by
  let _ := Fintype.ofFinite (G ⧸ S)
  rw [Nat.card_congr (orthogonalAnnihilatorAddEquivQuotient G S).toEquiv,
    Nat.card_eq_fintype_card, AddChar.card_eq, Nat.card_eq_fintype_card]

/-- Cardinality of the quotient `G ⧸ S` equals the subgroup index `[G : S]`. -/
theorem card_quotient_eq_index {G : Type*} [AddGroup G] (S : AddSubgroup G) :
    Nat.card (G ⧸ S) = S.index :=
  S.index_eq_card.symm

/-- Cardinality of the orthogonal annihilator equals the subgroup index: $|S^\perp| = [G : S]$. -/
theorem card_orthogonalAnnihilator_eq_index {G : Type*} [AddCommGroup G] [Finite G]
    (S : AddSubgroup G) :
    Nat.card S.orthogonalAnnihilator = S.index := by
  rw [card_orthogonalAnnihilator_eq_card_quotient, card_quotient_eq_index]

/-- `Fintype.card` version of $|S^\perp| = [G : S]$. -/
theorem fintypeCard_orthogonalAnnihilator_eq_index {G : Type*} [AddCommGroup G] [Finite G]
    (S : AddSubgroup G) [Fintype S.orthogonalAnnihilator] :
    Fintype.card S.orthogonalAnnihilator = S.index := by
  rw [← Nat.card_eq_fintype_card, card_orthogonalAnnihilator_eq_index]

/-- `Finset.card` version of $|S^\perp| = [G : S]$ for the filtered finset of characters in
`S.orthogonalAnnihilator`. -/
theorem card_filter_orthogonalAnnihilator_eq_index {G : Type*} [AddCommGroup G] [Finite G]
    (S : AddSubgroup G) [DecidablePred (· ∈ S.orthogonalAnnihilator)] :
    (Finset.univ.filter (· ∈ S.orthogonalAnnihilator)).card = S.index := by
  rw [← Fintype.card_subtype (· ∈ S.orthogonalAnnihilator)]
  exact fintypeCard_orthogonalAnnihilator_eq_index S

end AnnihilatorDuality

section SubgroupIndicator

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Fourier expansion of the indicator function of an additive subgroup `S ≤ G`:
$\mathbf{1}_S(g) = \frac{|S|}{|G|} \sum_{\chi \in S^\perp} \chi(g)$. -/
theorem indicator_eq_fourier_sum (S : AddSubgroup G)
    [DecidablePred (· ∈ S.orthogonalAnnihilator)] (g : G) :
    (S : Set G).indicator (1 : G → ℂ) g =
      ((Nat.card S : ℂ) / (Fintype.card G : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (· ∈ S.orthogonalAnnihilator), χ g := by
  have hinv := congrFun
    (AddChar.invFourierTransform_fourierTransform ((S : Set G).indicator (1 : G → ℂ))) g
  rw [AddChar.invFourierTransform_apply] at hinv
  have hft : ∀ χ : AddChar G ℂ,
      AddChar.fourierTransform ((S : Set G).indicator (1 : G → ℂ)) χ * χ g =
        ((Nat.card S : ℂ) / (Fintype.card G : ℂ)) *
          ((S.orthogonalAnnihilator : Set (AddChar G ℂ)).indicator 1 χ * χ g) := by
    intro χ
    rw [AddChar.fourierTransform_indicator_subgroup]
    ring
  rw [← hinv]
  simp_rw [hft, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  by_cases hχ : χ ∈ S.orthogonalAnnihilator
  · have hmem : χ ∈ (S.orthogonalAnnihilator : Set (AddChar G ℂ)) := hχ
    simp [hχ, hmem]
  · have hmem : χ ∉ (S.orthogonalAnnihilator : Set (AddChar G ℂ)) := hχ
    simp [hχ, hmem]

/-- Conditional-expression (`if g ∈ S then 1 else 0`) form of the Fourier expansion of a
subgroup indicator. -/
theorem ite_mem_eq_fourier_sum (S : AddSubgroup G)
    [DecidablePred (· ∈ S.orthogonalAnnihilator)] (g : G) [Decidable (g ∈ S)] :
    (if g ∈ S then (1 : ℂ) else 0) =
      ((Nat.card S : ℂ) / (Fintype.card G : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (· ∈ S.orthogonalAnnihilator), χ g := by
  have h := indicator_eq_fourier_sum S g
  by_cases hg : g ∈ S
  · have hmem : g ∈ (S : Set G) := hg
    simpa [hg, hmem] using h
  · have hmem : g ∉ (S : Set G) := hg
    simpa [hg, hmem] using h

/-- Multiplicative Fourier expansion of the subgroup indicator evaluated at a sum
$g_1 + \dots + g_k$:
$\mathbf{1}_S(\sum_{i=1}^k g_i) = \frac{|S|}{|G|} \sum_{\chi \in S^\perp} \prod_{i=1}^k \chi(g_i)$.
-/
theorem indicator_sum_eq_fourier_prod (S : AddSubgroup G)
    [DecidablePred (· ∈ S.orthogonalAnnihilator)] {k : ℕ} (g : Fin k → G) :
    (S : Set G).indicator (1 : G → ℂ) (∑ i : Fin k, g i) =
      ((Nat.card S : ℂ) / (Fintype.card G : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (· ∈ S.orthogonalAnnihilator), ∏ i : Fin k, χ (g i) := by
  rw [indicator_eq_fourier_sum S (∑ i : Fin k, g i)]
  congr 1
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  exact map_prod χ.toMonoidHom (fun i ↦ Multiplicative.ofAdd (g i)) Finset.univ

/-- Conditional-expression form of the multiplicative Fourier expansion of a subgroup indicator
evaluated at a sum $g_1 + \dots + g_k$. -/
theorem ite_sum_mem_eq_fourier_prod (S : AddSubgroup G)
    [DecidablePred (· ∈ S.orthogonalAnnihilator)] {k : ℕ} (g : Fin k → G)
    [Decidable ((∑ i : Fin k, g i) ∈ S)] :
    (if (∑ i : Fin k, g i) ∈ S then (1 : ℂ) else 0) =
      ((Nat.card S : ℂ) / (Fintype.card G : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (· ∈ S.orthogonalAnnihilator), ∏ i : Fin k, χ (g i) := by
  have h := indicator_sum_eq_fourier_prod S g
  by_cases hg : (∑ i : Fin k, g i) ∈ S
  · have hmem : (∑ i : Fin k, g i) ∈ (S : Set G) := hg
    simpa [hg, hmem] using h
  · have hmem : (∑ i : Fin k, g i) ∉ (S : Set G) := hg
    simpa [hg, hmem] using h

end SubgroupIndicator

end AddSubgroup

/-! ### Section 2: Unitarity of Normalized Fourier Matrices and Uniform Block-Diagonal Matrices -/

namespace Matrix

section BlockDiagUniform

/-- Multiplication of uniform block-diagonal matrices distributes inside the block:
`blockDiagUniform k A * blockDiagUniform k B = blockDiagUniform k (A * B)`. -/
@[simp]
theorem blockDiagUniform_mul {α m n p : Type*} [Fintype n] [NonUnitalNonAssocSemiring α]
    (k : ℕ) (A : Matrix m n α) (B : Matrix n p α) :
    blockDiagUniform k A * blockDiagUniform k B = blockDiagUniform k (A * B) := by
  ext ⟨i₁, x⟩ ⟨i₂, z⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagUniform_apply]
  by_cases h : i₁ = i₂
  · subst h
    simp only [↓reduceIte]
    rw [Matrix.mul_apply, Finset.sum_eq_single i₁]
    · simp only [blockDiagUniform_apply_same]
    · intro j _ hj
      simp [blockDiagUniform_apply, hj.symm]
    · intro hmem; exact absurd (Finset.mem_univ i₁) hmem
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hj : i₁ = j
    · subst hj
      simp [blockDiagUniform_apply, h]
    · simp [blockDiagUniform_apply, hj]

/-- Conjugate transpose of a uniform block-diagonal matrix:
`(blockDiagUniform k A)ᴴ = blockDiagUniform k Aᴴ`. -/
@[simp]
theorem blockDiagUniform_conjTranspose {α m n : Type*} [AddMonoid α] [StarAddMonoid α]
    (k : ℕ) (A : Matrix m n α) :
    (blockDiagUniform k A)ᴴ = blockDiagUniform k Aᴴ := by
  ext ⟨i₁, x⟩ ⟨i₂, y⟩
  rw [Matrix.conjTranspose_apply, blockDiagUniform_apply, blockDiagUniform_apply]
  by_cases h : i₂ = i₁
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Transpose of a uniform block-diagonal matrix:
`(blockDiagUniform k A)ᵀ = blockDiagUniform k Aᵀ`. -/
@[simp]
theorem blockDiagUniform_transpose {α m n : Type*} [Zero α] (k : ℕ) (A : Matrix m n α) :
    (blockDiagUniform k A)ᵀ = blockDiagUniform k Aᵀ := by
  ext ⟨i₁, x⟩ ⟨i₂, y⟩
  rw [Matrix.transpose_apply, blockDiagUniform_apply, blockDiagUniform_apply]
  by_cases h : i₂ = i₁
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Uniform block-diagonal matrix of the identity matrix is the identity matrix:
`blockDiagUniform k (1 : Matrix m m α) = 1`. -/
@[simp]
theorem blockDiagUniform_one {α m : Type*} [DecidableEq m] [Zero α] [One α] (k : ℕ) :
    blockDiagUniform k (1 : Matrix m m α) = 1 := by
  ext ⟨i₁, x⟩ ⟨i₂, y⟩
  rw [blockDiagUniform_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hi : i₁ = i₂ <;> by_cases hxy : x = y <;> simp [hi, hxy]

end BlockDiagUniform

end Matrix

namespace AddChar

section Unitarity

private lemma inv_sqrt_card_mul_inv_sqrt_card (G : Type*) [Fintype G] :
    (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) =
      (Fintype.card G : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Right unitarity of the normalized Fourier matrix:
$U U^* = I$ on $\widehat{G} \times \widehat{G}$. -/
theorem normalizedFourierMatrix_mul_conjTranspose (G : Type*) [AddCommGroup G] [Fintype G] :
    normalizedFourierMatrix G * (normalizedFourierMatrix G)ᴴ = 1 := by
  ext χ ψ
  rw [Matrix.mul_apply, Matrix.one_apply, ← fourierInnerProd_self_eq χ ψ, fourierInnerProd_def]
  have hterm : ∀ g : G,
      normalizedFourierMatrix G χ g * (normalizedFourierMatrix G)ᴴ g ψ =
        (Fintype.card G : ℂ)⁻¹ * (χ g * star (ψ g)) := by
    intro g
    rw [Matrix.conjTranspose_apply, normalizedFourierMatrix_apply, normalizedFourierMatrix_apply,
      star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    calc
      (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * χ g *
          ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * star (ψ g))
          = ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) * (χ g * star (ψ g)) := by ring
      _ = (Fintype.card G : ℂ)⁻¹ * (χ g * star (ψ g)) := by
          rw [inv_sqrt_card_mul_inv_sqrt_card]
  simp_rw [hterm, ← Finset.mul_sum]

/-- Left unitarity of the normalized Fourier matrix:
$U^* U = I$ on $G \times G$. -/
theorem normalizedFourierMatrix_conjTranspose_mul (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    (normalizedFourierMatrix G)ᴴ * normalizedFourierMatrix G = 1 := by
  ext g h
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ χ : AddChar G ℂ,
      (normalizedFourierMatrix G)ᴴ g χ * normalizedFourierMatrix G χ h =
        (Fintype.card G : ℂ)⁻¹ * (star (χ g) * χ h) := by
    intro χ
    rw [Matrix.conjTranspose_apply, normalizedFourierMatrix_apply, normalizedFourierMatrix_apply,
      star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    calc
      ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * star (χ g)) *
          ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * χ h)
          = ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) * (star (χ g) * χ h) := by
          ring
      _ = (Fintype.card G : ℂ)⁻¹ * (star (χ g) * χ h) := by
          rw [inv_sqrt_card_mul_inv_sqrt_card]
  simp_rw [hterm, ← Finset.mul_sum, AddChar.sum_char_star_mul_eq_ite]
  have hcard : (Fintype.card G : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hgh : g = h <;> simp [hgh, hcard]

/-- Right unitarity of the block-diagonal normalized Fourier matrix
$P = \mathrm{diag}(U, \dots, U)$: $P P^* = I$. -/
theorem normalizedFourierBlock_mul_conjTranspose (G : Type*) [AddCommGroup G] [Fintype G]
    (k : ℕ) :
    normalizedFourierBlock G k * (normalizedFourierBlock G k)ᴴ = 1 := by
  rw [normalizedFourierBlock_def, Matrix.blockDiagUniform_conjTranspose,
    Matrix.blockDiagUniform_mul, normalizedFourierMatrix_mul_conjTranspose,
    Matrix.blockDiagUniform_one]

/-- Left unitarity of the block-diagonal normalized Fourier matrix
$P = \mathrm{diag}(U, \dots, U)$: $P^* P = I$. -/
theorem normalizedFourierBlock_conjTranspose_mul (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] (k : ℕ) :
    (normalizedFourierBlock G k)ᴴ * normalizedFourierBlock G k = 1 := by
  rw [normalizedFourierBlock_def, Matrix.blockDiagUniform_conjTranspose,
    Matrix.blockDiagUniform_mul, normalizedFourierMatrix_conjTranspose_mul,
    Matrix.blockDiagUniform_one]

/-- Invertibility of the block-diagonal normalized Fourier coordinate transformation
`y = P *ᵥ x`. -/
theorem bijective_mulVec_normalizedFourierBlock (G : Type*) [AddCommGroup G] [Fintype G]
    (k : ℕ) :
    Function.Bijective (normalizedFourierBlock G k).mulVec := by
  classical
  refine Function.bijective_iff_has_inverse.mpr ⟨(normalizedFourierBlock G k)ᴴ.mulVec, ?_, ?_⟩
  · intro x
    rw [Matrix.mulVec_mulVec, normalizedFourierBlock_conjTranspose_mul, Matrix.one_mulVec]
  · intro y
    rw [Matrix.mulVec_mulVec, normalizedFourierBlock_mul_conjTranspose, Matrix.one_mulVec]

/-- Invertibility of the inverse block-diagonal normalized Fourier transformation
`x = Pᴴ *ᵥ y`. -/
theorem bijective_mulVec_conjTranspose_normalizedFourierBlock (G : Type*) [AddCommGroup G]
    [Fintype G] (k : ℕ) :
    Function.Bijective (normalizedFourierBlock G k)ᴴ.mulVec := by
  classical
  refine Function.bijective_iff_has_inverse.mpr ⟨(normalizedFourierBlock G k).mulVec, ?_, ?_⟩
  · intro y
    rw [Matrix.mulVec_mulVec, normalizedFourierBlock_mul_conjTranspose, Matrix.one_mulVec]
  · intro x
    rw [Matrix.mulVec_mulVec, normalizedFourierBlock_conjTranspose_mul, Matrix.one_mulVec]

end Unitarity

end AddChar

/-! ### Section 3: Elementary Abelian $2$-Groups and Walsh–Hadamard Orthogonality -/

namespace AddCommGroup

section ElementaryAbelianTwo

/-- An additive abelian group `A` is an elementary abelian $2$-group iff `2 • x = 0` for all
`x : A`. -/
theorem isElementaryAbelianTwoGroup_iff_two_nsmul_eq_zero (A : Type*) [AddCommGroup A] :
    IsElementaryAbelianTwoGroup A ↔ ∀ x : A, 2 • x = 0 := by
  rw [isElementaryAbelianTwoGroup_iff]
  refine ⟨fun h x ↦ ?_, fun h x hx ↦ ?_⟩
  · by_cases hx : x = 0
    · subst hx; simp
    · rw [← h x hx, addOrderOf_nsmul_eq_zero]
  · have hdvd : addOrderOf x ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (h x)
    have hpos : 0 < addOrderOf x :=
      addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by omega, h x⟩)
    have hne1 : addOrderOf x ≠ 1 := fun h1 ↦ by
      have hx0 : x = 0 := by simpa [h1] using addOrderOf_nsmul_eq_zero (x := x)
      exact hx hx0
    have hle : addOrderOf x ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega

/-- A quotient `G ⧸ S` is an elementary abelian $2$-group iff `2 • g ∈ S` for every `g : G`. -/
theorem isElementaryAbelianTwoGroup_quotient_iff {G : Type*} [AddCommGroup G]
    (S : AddSubgroup G) :
    IsElementaryAbelianTwoGroup (G ⧸ S) ↔ ∀ g : G, 2 • g ∈ S := by
  rw [isElementaryAbelianTwoGroup_iff_two_nsmul_eq_zero, QuotientAddGroup.mk_surjective.forall]
  refine forall_congr' fun g ↦ ?_
  change 2 • (QuotientAddGroup.mk' S g) = 0 ↔ 2 • g ∈ S
  rw [← map_nsmul (QuotientAddGroup.mk' S) 2 g, QuotientAddGroup.coe_mk',
    QuotientAddGroup.eq_zero_iff]

/-- Every finite elementary abelian $2$-group `(Fin m → ZMod 2)` is an elementary abelian
$2$-group. -/
theorem isElementaryAbelianTwoGroup_pi_zmod_two (m : ℕ) :
    IsElementaryAbelianTwoGroup (Fin m → ZMod 2) := by
  rw [isElementaryAbelianTwoGroup_iff_two_nsmul_eq_zero]
  intro x
  ext i
  change (2 • x i : ZMod 2) = 0
  rw [nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]

/-- A finite additive abelian group `A` is an elementary abelian $2$-group iff it is additively
isomorphic to `Fin d → ZMod 2` for some `d : ℕ`. -/
theorem isElementaryAbelianTwoGroup_iff_exists_addEquiv_pi_zmod_two (A : Type*) [AddCommGroup A]
    [Finite A] :
    IsElementaryAbelianTwoGroup A ↔ ∃ d : ℕ, Nonempty (A ≃+ (Fin d → ZMod 2)) := by
  rw [isElementaryAbelianTwoGroup_iff_two_nsmul_eq_zero]
  refine ⟨fun h ↦ ?_, ?_⟩
  · classical
    obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
    have hn2 : ∀ i : ι, n i = 2 := by
      intro i
      let x : DirectSum ι (fun j ↦ ZMod (n j)) := DirectSum.of (fun j ↦ ZMod (n j)) i 1
      have h2x : DirectSum.of (fun j ↦ ZMod (n j)) i (2 • (1 : ZMod (n i))) = 0 := by
        have hx0 : 2 • x = 0 := by
          rw [← e.apply_symm_apply x, ← map_nsmul, h, map_zero]
        rw [map_nsmul]
        exact hx0
      have h2_eval := congrArg (fun f : DirectSum ι (fun j ↦ ZMod (n j)) ↦ f i) h2x
      rw [DirectSum.of_eq_same, nsmul_eq_mul, mul_one] at h2_eval
      have h2_one : ((2 : ℕ) : ZMod (n i)) = 0 := by simpa using h2_eval
      have hdvd : n i ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (n i)).mp h2_one
      have hle : n i ≤ 2 := Nat.le_of_dvd (by omega) hdvd
      have hgt := hn i
      omega
    let eProd : DirectSum ι (fun i ↦ ZMod (n i)) ≃+ (∀ i : ι, ZMod (n i)) :=
      DirectSum.addEquivProd (fun i ↦ ZMod (n i))
    let eTwo : (∀ i : ι, ZMod (n i)) ≃+ (ι → ZMod 2) :=
      AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (hn2 i)).toAddEquiv
    let eIdx : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let eFin : (ι → ZMod 2) ≃+ (Fin (Fintype.card ι) → ZMod 2) :=
      { toFun := fun f k ↦ f (eIdx.symm k)
        invFun := fun g i ↦ g (eIdx i)
        left_inv := fun f ↦ funext fun i ↦ by simp
        right_inv := fun g ↦ funext fun k ↦ by simp
        map_add' := fun _ _ ↦ rfl }
    exact ⟨Fintype.card ι, ⟨e.trans (eProd.trans (eTwo.trans eFin))⟩⟩
  · rintro ⟨d, ⟨e⟩⟩ x
    apply e.injective
    rw [map_nsmul, map_zero]
    exact (isElementaryAbelianTwoGroup_iff_two_nsmul_eq_zero _).mp
      (isElementaryAbelianTwoGroup_pi_zmod_two d) (e x)

end ElementaryAbelianTwo

end AddCommGroup

namespace AddChar

section WalshChar

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

private lemma neg_one_pow_val_add_complex (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp
  · simp
  · simp
  · rw [show (1 + 1 : ZMod 2) = 0 by decide, ZMod.val_zero, zmod2_val_one]
    norm_num

/-- The zero vector indexes the trivial Walsh character. -/
@[simp]
theorem walshChar_zero (m : ℕ) : walshChar (0 : Fin m → ZMod 2) = 0 := by
  ext h
  rw [walshChar_apply, zero_dotProduct, ZMod.val_zero, pow_zero, AddChar.zero_apply]

/-- Additivity of the Walsh character map `g ↦ walshChar g`:
`walshChar (g₁ + g₂) = walshChar g₁ + walshChar g₂`. -/
theorem walshChar_add {m : ℕ} (g₁ g₂ : Fin m → ZMod 2) :
    walshChar (g₁ + g₂) = walshChar g₁ + walshChar g₂ := by
  ext h
  rw [walshChar_apply, AddChar.add_apply, walshChar_apply, walshChar_apply, add_dotProduct]
  exact neg_one_pow_val_add_complex (g₁ ⬝ᵥ h) (g₂ ⬝ᵥ h)

/-- Injectivity of the Walsh character assignment `g ↦ walshChar g` on `Fin m → ZMod 2`. -/
theorem walshChar_injective (m : ℕ) :
    Function.Injective (walshChar (m := m)) := by
  intro g₁ g₂ h
  ext i
  have hi := DFunLike.congr_fun h (Pi.single i (1 : ZMod 2))
  rw [walshChar_apply, walshChar_apply, dotProduct_single, dotProduct_single, mul_one,
    mul_one] at hi
  have hval : ∀ a b : ZMod 2, (-1 : ℂ) ^ a.val = (-1 : ℂ) ^ b.val → a.val = b.val := by
    intro a b hab
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl
    · rfl
    · simp only [ZMod.val_zero, zmod2_val_one, pow_zero, pow_one] at hab
      norm_num at hab
    · simp only [ZMod.val_zero, zmod2_val_one, pow_zero, pow_one] at hab
      norm_num at hab
    · rfl
  exact ZMod.val_injective 2 (hval (g₁ i) (g₂ i) hi)

/-- Canonical additive equivalence `(Fin m → ZMod 2) ≃+ AddChar (Fin m → ZMod 2) ℂ` sending `g` to
the Walsh character `walshChar g`. -/
noncomputable def walshCharEquiv (m : ℕ) :
    (Fin m → ZMod 2) ≃+ AddChar (Fin m → ZMod 2) ℂ :=
  AddEquiv.ofBijective
    ({ toFun := walshChar
       map_zero' := walshChar_zero m
       map_add' := walshChar_add } : (Fin m → ZMod 2) →+ AddChar (Fin m → ZMod 2) ℂ)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨walshChar_injective m, by simp [AddChar.card_eq]⟩)

/-- Definitional formula for `AddChar.walshCharEquiv`. -/
theorem walshCharEquiv_def (m : ℕ) :
    (walshCharEquiv m : (Fin m → ZMod 2) → AddChar (Fin m → ZMod 2) ℂ) = walshChar := rfl

/-- Evaluation of `AddChar.walshCharEquiv` agrees with `AddChar.walshChar`. -/
@[simp, grind =]
theorem walshCharEquiv_apply (m : ℕ) (g : Fin m → ZMod 2) :
    walshCharEquiv m g = walshChar g := rfl

/-- Bijectivity of `AddChar.walshChar` onto `AddChar (Fin m → ZMod 2) ℂ`. -/
theorem walshChar_bijective (m : ℕ) :
    Function.Bijective (walshChar (m := m)) :=
  (walshCharEquiv m).bijective

end WalshChar

end AddChar

namespace Matrix

section WalshHadamard

/-- Symmetry of the normalized real Walsh–Hadamard matrix:
`(walshHadamardMatrix m)ᵀ = walshHadamardMatrix m`. -/
theorem walshHadamardMatrix_transpose (m : ℕ) :
    (walshHadamardMatrix m)ᵀ = walshHadamardMatrix m := by
  ext g h
  rw [Matrix.transpose_apply, walshHadamardMatrix_apply, walshHadamardMatrix_apply,
    dotProduct_comm]

/-- Coercion of the real Walsh–Hadamard matrix `walshHadamardMatrix m` into `ℂ` coincides with the
complex normalized Fourier matrix `AddChar.normalizedFourierMatrix (Fin m → ZMod 2)` reindexed on
rows by `AddChar.walshChar`. -/
theorem walshHadamardMatrix_map_ofReal (m : ℕ) :
    (walshHadamardMatrix m).map ((↑) : ℝ → ℂ) =
      (AddChar.normalizedFourierMatrix (Fin m → ZMod 2)).submatrix AddChar.walshChar id := by
  ext g h
  rw [Matrix.map_apply, walshHadamardMatrix_apply, Matrix.submatrix_apply, id_eq,
    AddChar.normalizedFourierMatrix_apply, AddChar.walshChar_apply]
  have hcard : (Fintype.card (Fin m → ZMod 2) : ℝ) = (2 : ℝ) ^ m := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  rw [hcard]
  push_cast
  rfl

/-- Right orthogonality of the normalized Walsh–Hadamard matrix: `H * Hᵀ = 1`. -/
theorem walshHadamardMatrix_mul_transpose (m : ℕ) :
    walshHadamardMatrix m * (walshHadamardMatrix m)ᵀ = 1 := by
  have hcomplex :
      ((walshHadamardMatrix m * (walshHadamardMatrix m)ᵀ).map ((↑) : ℝ → ℂ)) =
        (1 : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℝ).map ((↑) : ℝ → ℂ) := by
    let e : (Fin m → ZMod 2) ≃ AddChar (Fin m → ZMod 2) ℂ :=
      (AddChar.walshCharEquiv m).toEquiv
    have he : (e : (Fin m → ZMod 2) → AddChar (Fin m → ZMod 2) ℂ) = AddChar.walshChar := rfl
    have hmap :
        (walshHadamardMatrix m).map ((↑) : ℝ → ℂ) =
          (AddChar.normalizedFourierMatrix (Fin m → ZMod 2)).submatrix e id := by
      simpa [he] using walshHadamardMatrix_map_ofReal m
    have hconj :
        ((walshHadamardMatrix m)ᵀ).map ((↑) : ℝ → ℂ) =
          ((walshHadamardMatrix m).map ((↑) : ℝ → ℂ))ᴴ := by
      ext g h
      simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    change (walshHadamardMatrix m * (walshHadamardMatrix m)ᵀ).map ⇑Complex.ofRealHom =
        (1 : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℝ).map Complex.ofReal
    rw [Matrix.map_mul, Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one]
    change (walshHadamardMatrix m).map ((↑) : ℝ → ℂ) *
        ((walshHadamardMatrix m)ᵀ).map ((↑) : ℝ → ℂ) = 1
    rw [hconj, hmap, Matrix.conjTranspose_submatrix,
      ← Matrix.submatrix_mul _ _ e id e Function.bijective_id,
      AddChar.normalizedFourierMatrix_mul_conjTranspose, Matrix.submatrix_one_equiv]
  ext g h
  exact Complex.ofReal_injective (congrArg (fun M : Matrix _ _ ℂ ↦ M g h) hcomplex)

/-- Left orthogonality of the normalized Walsh–Hadamard matrix: `Hᵀ * H = 1`. -/
theorem walshHadamardMatrix_transpose_mul (m : ℕ) :
    (walshHadamardMatrix m)ᵀ * walshHadamardMatrix m = 1 := by
  simpa [walshHadamardMatrix_transpose] using walshHadamardMatrix_mul_transpose m

/-- The normalized real Walsh–Hadamard matrix belongs to the real orthogonal group
`Matrix.orthogonalGroup (Fin m → ZMod 2) ℝ`. -/
theorem walshHadamardMatrix_mem_orthogonalGroup (m : ℕ) :
    walshHadamardMatrix m ∈ Matrix.orthogonalGroup (Fin m → ZMod 2) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (Fin m → ZMod 2) ℝ).mpr (walshHadamardMatrix_mul_transpose m)

end WalshHadamard

end Matrix

end Papers.arxiv_2610_28177
