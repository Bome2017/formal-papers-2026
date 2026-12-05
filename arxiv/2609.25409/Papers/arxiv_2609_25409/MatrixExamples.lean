module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Miller, "Primary decompositions via
   exponent matrices", arXiv:2609.25409, https://arxiv.org/abs/2609.25409. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25409.ExponentMatrix
public import Papers.arxiv_2609_25409.IrreducibleDecomposition

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finset.Sort

/-!
# Worked Exponent-Mask and Exponent-Matrix Primary Decomposition Examples

Formalization of the Section 3 worked examples on exponent-mask component ideals, explicit
`Fin`-indexed component matrices, and the non-recursive exponent-matrix primary decomposition
algorithm from Jacob Miller, *"Primary decompositions via exponent matrices"* (`arXiv:2609.25409`),
under standard Lean axioms.

## Main declarations

- `exm_exponent`: computes all seven proper-subset component ideals `componentIdeal I S` for
  `I = ⟨x^2 y, y^2 z⟩` over an arbitrary field `K` and verifies the minimal primary decomposition
  `I = ⟨y⟩ ⊓ ⟨x^2, y^2⟩ ⊓ ⟨x^2, z⟩`.
- `witnessMatrix_fin3`, `witnessMatrix_fin3_def`, `isExponentMatrixOf_witnessMatrix_fin3`,
  `colMax_witnessMatrix_fin3`, `exm_exponentmatrix`: explicit `2 × 3` exponent matrix of
  `⟨x^2 y, y^2 z⟩` in `ℚ[x, y, z]`, together with the explicit `Fin`-indexed component matrices
  `algComponentMatrixFin witnessMatrix_fin3 S` and generated ideals for `S = {1, 2}`, `{0, 2}`,
  and `{2}`.
- `algExampleIdeal`, `algExampleIdeal_def`, `algExampleMatrix`, `algExampleMatrix_def`,
  `isExponentMatrixOf_algExampleMatrix`, `colMax_algExampleMatrix`, `exm_algorithm`: computes all
  seven component ideals for `⟨x^2 y, x^3 z^2, y^2 z⟩` over any field `K`, proves redundancy
  `Q₃ ≤ Q₀` and inf-reducibility `¬ InfIrred Q₃` of `Q₃ = ⟨x^3, x^2 y, y^2⟩`, and verifies the
  minimal primary decomposition `⟨y, z^2⟩ ⊓ ⟨x^2, z⟩ ⊓ ⟨x^3, x^2 y, y^2⟩`.

## Source correspondence

- Section 3, Example `\ref{exm-exponent}` (`\label{exm-exponent}`,
  `Primary_decompositions_via_exponent_matrices.tex:218-246`): `exm_exponent`.
- Section 3, Example `\ref{exm-exponentmatrix}` (`\label{exm-exponentmatrix}`,
  `Primary_decompositions_via_exponent_matrices.tex:276-335`): `witnessMatrix_fin3`,
  `isExponentMatrixOf_witnessMatrix_fin3`, `colMax_witnessMatrix_fin3`, `exm_exponentmatrix`.
- Section 3, Example `\ref{exm-algorithm}` (`\label{exm-algorithm}`,
  `Primary_decompositions_via_exponent_matrices.tex:367-431`): `algExampleIdeal`,
  `algExampleMatrix`, `isExponentMatrixOf_algExampleMatrix`, `colMax_algExampleMatrix`,
  `exm_algorithm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25409

open MvPolynomial

/-! ### 1. Private monomial and primary-decomposition helpers -/

section Helpers

private lemma support_monomial_one {V K : Type*} [CommSemiring K] [Nontrivial K] (α : V →₀ ℕ) :
    (monomial α (1 : K)).support = {α} := by
  classical rw [support_monomial, ite_eq_right one_ne_zero]

private lemma monomial_one_mem_span_monomial_image_iff {V K : Type*} [CommSemiring K]
    [Nontrivial K] {S : Set (V →₀ ℕ)} {β : V →₀ ℕ} :
    monomial β (1 : K) ∈ Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : K)) '' S) ↔
      ∃ α ∈ S, α ≤ β := by
  rw [mem_ideal_span_monomial_image, support_monomial_one]; simp

private lemma span_one_eq_monomial_image {V K : Type*} [CommSemiring K]
    {p₁ : MvPolynomial V K} {a₁ : V →₀ ℕ} (h1 : p₁ = monomial a₁ 1) :
    Ideal.span {p₁} = Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : K)) '' {a₁}) := by
  rw [h1, Set.image_singleton]

private lemma span_two_eq_monomial_image {V K : Type*} [CommSemiring K]
    {p₁ p₂ : MvPolynomial V K} {a₁ a₂ : V →₀ ℕ}
    (h1 : p₁ = monomial a₁ 1) (h2 : p₂ = monomial a₂ 1) :
    Ideal.span {p₁, p₂} = Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : K)) '' {a₁, a₂}) := by
  rw [h1, h2, Set.image_pair]

private lemma span_three_eq_monomial_image {V K : Type*} [CommSemiring K]
    {p₁ p₂ p₃ : MvPolynomial V K} {a₁ a₂ a₃ : V →₀ ℕ}
    (h1 : p₁ = monomial a₁ 1) (h2 : p₂ = monomial a₂ 1) (h3 : p₃ = monomial a₃ 1) :
    Ideal.span {p₁, p₂, p₃} =
      Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : K)) '' {a₁, a₂, a₃}) := by
  rw [h1, h2, h3, Set.image_insert_eq, Set.image_pair]

private lemma span_four_eq_monomial_image {V K : Type*} [CommSemiring K]
    {p₁ p₂ p₃ p₄ : MvPolynomial V K} {a₁ a₂ a₃ a₄ : V →₀ ℕ} (h1 : p₁ = monomial a₁ 1)
    (h2 : p₂ = monomial a₂ 1) (h3 : p₃ = monomial a₃ 1) (h4 : p₄ = monomial a₄ 1) :
    Ideal.span {p₁, p₂, p₃, p₄} =
      Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : K)) '' {a₁, a₂, a₃, a₄}) := by
  rw [h1, h2, h3, h4, Set.image_insert_eq, Set.image_insert_eq, Set.image_pair]

private noncomputable def vec3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c
@[simp] private lemma vec3_apply_zero (a b c : ℕ) : vec3 a b c 0 = a := by simp [vec3]
@[simp] private lemma vec3_apply_one (a b c : ℕ) : vec3 a b c 1 = b := by simp [vec3]
@[simp] private lemma vec3_apply_two (a b c : ℕ) : vec3 a b c 2 = c := by simp [vec3]

private lemma vec3_le_iff {a b c : ℕ} {β : Fin 3 →₀ ℕ} :
    vec3 a b c ≤ β ↔ a ≤ β 0 ∧ b ≤ β 1 ∧ c ≤ β 2 :=
  ⟨fun h ↦ ⟨(vec3_apply_zero a b c) ▸ h 0, (vec3_apply_one a b c) ▸ h 1,
    (vec3_apply_two a b c) ▸ h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> simp [h0, h1, h2]⟩

private lemma monomial_vec3_one {K : Type*} [CommSemiring K] (a b c : ℕ) :
    monomial (vec3 a b c) (1 : K) = X 0 ^ a * X 1 ^ b * X 2 ^ c := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one, vec3]

private lemma mem_purePowerIdeal_vec3_iff {K : Type*} [CommSemiring K] [Nontrivial K]
    {a b c : ℕ} {β : Fin 3 →₀ ℕ} :
    monomial β (1 : K) ∈ purePowerIdeal K (vec3 a b c) ↔
      (a ≠ 0 ∧ a ≤ β 0) ∨ (b ≠ 0 ∧ b ≤ β 1) ∨ (c ≠ 0 ∧ c ≤ β 2) := by
  rw [monomial_one_mem_purePowerIdeal_iff]; simp only [Finsupp.mem_support_iff]
  refine ⟨fun ⟨i, hi, hle⟩ ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i
    exacts [Or.inl ⟨by simpa using hi, by simpa using hle⟩,
      Or.inr (Or.inl ⟨by simpa using hi, by simpa using hle⟩),
      Or.inr (Or.inr ⟨by simpa using hi, by simpa using hle⟩)]
  · rcases h with ⟨h, hle⟩ | ⟨h, hle⟩ | ⟨h, hle⟩
    exacts [⟨0, by simpa using h, by simpa using hle⟩, ⟨1, by simpa using h, by simpa using hle⟩,
      ⟨2, by simpa using h, by simpa using hle⟩]

private lemma purePowerIdeal_vec3_eq_span {K : Type*} [CommSemiring K] [Nontrivial K]
    {a b c : ℕ} {S : Set (MvPolynomial (Fin 3) K)} {G : Set (Fin 3 →₀ ℕ)}
    (hS : Ideal.span S = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) '' G))
    (hG : ∀ β : Fin 3 →₀ ℕ, (∃ α ∈ G, α ≤ β) ↔
      (a ≠ 0 ∧ a ≤ β 0) ∨ (b ≠ 0 ∧ b ≤ β 1) ∨ (c ≠ 0 ∧ c ≤ β 2)) :
    Ideal.span S = purePowerIdeal K (vec3 a b c) := by
  refine ((hS ▸ isMonomialIdeal_span_monomial_image _).ext_iff
    (isMonomialIdeal_purePowerIdeal K _)).mpr fun β ↦ ?_
  rw [hS, monomial_one_mem_span_monomial_image_iff, mem_purePowerIdeal_vec3_iff, hG]

private lemma exists_notMem_fin3_iff {S : Set (Fin 3)} {f g : Fin 3 → ℕ} :
    (∃ i : Fin 3, i ∉ S ∧ f i ≤ g i) ↔
      ((0 : Fin 3) ∉ S ∧ f 0 ≤ g 0) ∨ ((1 : Fin 3) ∉ S ∧ f 1 ≤ g 1) ∨
        ((2 : Fin 3) ∉ S ∧ f 2 ≤ g 2) := by
  refine ⟨fun ⟨i, hi, hle⟩ ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i
    exacts [Or.inl ⟨hi, hle⟩, Or.inr (Or.inl ⟨hi, hle⟩), Or.inr (Or.inr ⟨hi, hle⟩)]
  · rcases h with ⟨h, hle⟩ | ⟨h, hle⟩ | ⟨h, hle⟩
    exacts [⟨0, h, hle⟩, ⟨1, h, hle⟩, ⟨2, h, hle⟩]

private lemma minimalExponents_of_antichain {V K : Type*} [CommSemiring K] [Nontrivial K]
    {I : Ideal (MvPolynomial V K)} {S : Set (V →₀ ℕ)}
    (hI : I = Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : K)) '' S))
    (hanti : IsAntichain (· ≤ ·) S) : minimalMonomialExponents I = S :=
  ((hI ▸ isMonomialIdeal_span_monomial_image S).eq_minimalMonomialExponents_iff.mpr
    ⟨hanti, hI⟩).symm

private lemma minimalFinset_of_antichain {V K : Type*} [Finite V] [CommSemiring K] [Nontrivial K]
    {I : Ideal (MvPolynomial V K)} {S : Finset (V →₀ ℕ)}
    (hI : I = Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : K)) '' (S : Set (V →₀ ℕ))))
    (hanti : IsAntichain (· ≤ ·) (S : Set (V →₀ ℕ))) : minimalMonomialFinset I = S := by
  ext α; rw [mem_minimalMonomialFinset_iff, minimalExponents_of_antichain hI hanti, Finset.mem_coe]

private lemma coordVarIdeal_ne_of_mem {V K : Type*} [CommSemiring K] [Nontrivial K]
    {S T : Set V} {v : V} (hvS : v ∈ S) (hvT : v ∉ T) :
    coordVarIdeal K S ≠ coordVarIdeal K T := fun heq ↦ by
  have hmem : (X v : MvPolynomial V K) ∈ coordVarIdeal K T := by
    rw [← heq, coordVarIdeal_def]; exact Ideal.subset_span ⟨v, hvS, rfl⟩
  rw [mem_coordVarIdeal_iff, ← pow_one (X v : MvPolynomial V K), X_pow_eq_monomial,
    support_monomial_one] at hmem
  obtain ⟨j, hjT, hj⟩ := hmem _ (Finset.mem_singleton_self _)
  by_cases hvj : v = j
  · exact hvT (hvj ▸ hjT)
  · simp [Finsupp.single_eq_of_ne (Ne.symm hvj)] at hj

private lemma isMinimalPrimaryDecomposition_three {R : Type*} [CommSemiring R]
    {I Q₁ Q₂ Q₃ : Ideal R} (hinf : I = Q₁ ⊓ Q₂ ⊓ Q₃)
    (hp₁ : Q₁.IsPrimary) (hp₂ : Q₂.IsPrimary) (hp₃ : Q₃.IsPrimary)
    (hr₁₂ : Q₁.radical ≠ Q₂.radical) (hr₁₃ : Q₁.radical ≠ Q₃.radical)
    (hr₂₃ : Q₂.radical ≠ Q₃.radical)
    (hn₁ : ¬ Q₂ ⊓ Q₃ ≤ Q₁) (hn₂ : ¬ Q₁ ⊓ Q₃ ≤ Q₂) (hn₃ : ¬ Q₁ ⊓ Q₂ ≤ Q₃) :
    I.IsMinimalPrimaryDecomposition {Q₁, Q₂, Q₃} := by
  classical
  have hq₁₂ : Q₁ ≠ Q₂ := fun h ↦ hr₁₂ (congrArg Ideal.radical h)
  have hq₁₃ : Q₁ ≠ Q₃ := fun h ↦ hr₁₃ (congrArg Ideal.radical h)
  have hq₂₃ : Q₂ ≠ Q₃ := fun h ↦ hr₂₃ (congrArg Ideal.radical h)
  have he₁ : ({Q₁, Q₂, Q₃} : Finset (Ideal R)).erase Q₁ = {Q₂, Q₃} :=
    Finset.erase_insert (by simp [hq₁₂, hq₁₃])
  have he₂ : ({Q₁, Q₂, Q₃} : Finset (Ideal R)).erase Q₂ = {Q₁, Q₃} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨hne, rfl | rfl | rfl⟩; exacts [Or.inl rfl, absurd rfl hne, Or.inr rfl],
      by rintro (rfl | rfl); exacts [⟨hq₁₂, Or.inl rfl⟩, ⟨hq₂₃.symm, Or.inr (Or.inr rfl)⟩]⟩
  have he₃ : ({Q₁, Q₂, Q₃} : Finset (Ideal R)).erase Q₃ = {Q₁, Q₂} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨hne, rfl | rfl | rfl⟩; exacts [Or.inl rfl, Or.inr rfl, absurd rfl hne],
      by rintro (rfl | rfl); exacts [⟨hq₁₃, Or.inl rfl⟩, ⟨hq₂₃, Or.inr (Or.inl rfl)⟩]⟩
  refine Ideal.isMinimalPrimaryDecomposition_iff_ideal.mpr ⟨?_, ?_, ?_, ?_⟩
  · simp only [Finset.inf_insert, Finset.inf_singleton, id_eq, ← inf_assoc, ← hinf]
  · intro Q hQ; simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl <;> assumption
  · intro x hx y hy hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact False.elim (hne rfl) | exact hr₁₂ | exact hr₁₃ | exact hr₂₃ |
        exact hr₁₂.symm | exact hr₁₃.symm | exact hr₂₃.symm
  · intro Q hQ; simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl
    · rw [he₁]; simpa [Finset.inf_insert, Finset.inf_singleton] using hn₁
    · rw [he₂]; simpa [Finset.inf_insert, Finset.inf_singleton] using hn₂
    · rw [he₃]; simpa [Finset.inf_insert, Finset.inf_singleton] using hn₃

private lemma isMinimalPrimaryDecomposition_of_components {K : Type*} [Field K]
    {I Q₁ Q₂ Q₃ : Ideal (MvPolynomial (Fin 3) K)} {S₁ S₂ S₃ : Set (Fin 3)}
    (hI : IsMonomialIdeal I) (hinf : I = Q₁ ⊓ Q₂ ⊓ Q₃)
    (hc₁ : componentIdeal I S₁ = Q₁) (hc₂ : componentIdeal I S₂ = Q₂)
    (hc₃ : componentIdeal I S₃ = Q₃)
    (hr₁₂ : coordVarIdeal K S₁ᶜ ≠ coordVarIdeal K S₂ᶜ)
    (hr₁₃ : coordVarIdeal K S₁ᶜ ≠ coordVarIdeal K S₃ᶜ)
    (hr₂₃ : coordVarIdeal K S₂ᶜ ≠ coordVarIdeal K S₃ᶜ)
    (hn₁ : ¬ Q₂ ⊓ Q₃ ≤ Q₁) (hn₂ : ¬ Q₁ ⊓ Q₃ ≤ Q₂) (hn₃ : ¬ Q₁ ⊓ Q₂ ≤ Q₃) :
    I.IsMinimalPrimaryDecomposition {Q₁, Q₂, Q₃} := by
  have hne₁ : Q₁ ≠ ⊤ := fun h ↦ hn₁ (h ▸ le_top)
  have hne₂ : Q₂ ≠ ⊤ := fun h ↦ hn₂ (h ▸ le_top)
  have hne₃ : Q₃ ≠ ⊤ := fun h ↦ hn₃ (h ▸ le_top)
  have hrad₁ := hc₁ ▸ radical_componentIdeal_of_ne_top hI (hc₁.symm ▸ hne₁)
  have hrad₂ := hc₂ ▸ radical_componentIdeal_of_ne_top hI (hc₂.symm ▸ hne₂)
  have hrad₃ := hc₃ ▸ radical_componentIdeal_of_ne_top hI (hc₃.symm ▸ hne₃)
  exact isMinimalPrimaryDecomposition_three hinf
    (hc₁ ▸ (componentIdeal_isPPrimary_of_ne_top hI (hc₁.symm ▸ hne₁)).isPrimary)
    (hc₂ ▸ (componentIdeal_isPPrimary_of_ne_top hI (hc₂.symm ▸ hne₂)).isPrimary)
    (hc₃ ▸ (componentIdeal_isPPrimary_of_ne_top hI (hc₃.symm ▸ hne₃)).isPrimary)
    (hrad₁.symm ▸ hrad₂.symm ▸ hr₁₂) (hrad₁.symm ▸ hrad₃.symm ▸ hr₁₃)
    (hrad₂.symm ▸ hrad₃.symm ▸ hr₂₃) hn₁ hn₂ hn₃

end Helpers

/-! ### 2. Exponent-mask primary decomposition example -/

section ExponentExample

/-- Worked exponent-mask decomposition example in `K[x, y, z]`: for `I = ⟨x^2 y, y^2 z⟩`,
computes all seven component ideals `componentIdeal I S` for proper subsets `S ⊊ {0, 1, 2}` and
verifies the minimal primary decomposition `I = ⟨y⟩ ⊓ ⟨x^2, y^2⟩ ⊓ ⟨x^2, z⟩`. -/
theorem exm_exponent (K : Type*) [Field K] :
    let I : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 0 ^ 2 * X 1, X 1 ^ 2 * X 2}
    let Q₁ : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 1}
    let Q₂ : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 0 ^ 2, X 1 ^ 2}
    let Q₃ : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 0 ^ 2, X 2}
    componentIdeal I (∅ : Set (Fin 3)) = Ideal.span {X 0 ^ 2, X 1 ^ 2, X 2} ∧
      componentIdeal I ({0} : Set (Fin 3)) = Ideal.span {X 1, X 2} ∧
      componentIdeal I ({1} : Set (Fin 3)) = Q₃ ∧
      componentIdeal I ({2} : Set (Fin 3)) = Q₂ ∧
      componentIdeal I ({0, 1} : Set (Fin 3)) = ⊤ ∧
      componentIdeal I ({0, 2} : Set (Fin 3)) = Q₁ ∧
      componentIdeal I ({1, 2} : Set (Fin 3)) = ⊤ ∧
      I = Q₁ ⊓ Q₂ ⊓ Q₃ ∧
      I.IsMinimalPrimaryDecomposition {Q₁, Q₂, Q₃} := by
  classical
  intro I Q₁ Q₂ Q₃
  have hI_eq : I = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
      {vec3 2 1 0, vec3 0 2 1}) :=
    span_two_eq_monomial_image (by simpa using (monomial_vec3_one (K := K) 2 1 0).symm)
      (by simpa using (monomial_vec3_one (K := K) 0 2 1).symm)
  have hI_mon : IsMonomialIdeal I := hI_eq ▸ isMonomialIdeal_span_monomial_image _
  have hI_min : minimalMonomialFinset I = {vec3 2 1 0, vec3 0 2 1} := by
    refine minimalFinset_of_antichain (by simpa using hI_eq) fun α hα β hβ hne hle ↦ ?_
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hα hβ
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
    · exact hne rfl
    · have h0 := hle 0; simp at h0
    · have h2 := hle 2; simp at h2
    · exact hne rfl
  have hiDeg (i : Fin 3) : iDegree I i = ![2, 2, 1] i := by
    rw [iDegree_def, hI_min, Finset.sup_insert, Finset.sup_singleton]; fin_cases i <;> simp
  have hmem_I (γ : Fin 3 →₀ ℕ) :
      monomial γ (1 : K) ∈ I ↔ (2 ≤ γ 0 ∧ 1 ≤ γ 1) ∨ (2 ≤ γ 1 ∧ 1 ≤ γ 2) := by
    rw [hI_eq, monomial_one_mem_span_monomial_image_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      vec3_le_iff]; omega
  have hcomp_iff (S : Set (Fin 3)) (β : Fin 3 →₀ ℕ) :
      monomial β (1 : K) ∈ componentIdeal I S ↔
        ((2 ≤ β 0 + (if (0 : Fin 3) ∈ S then 2 else 0) ∧
            1 ≤ β 1 + (if (1 : Fin 3) ∈ S then 2 else 0)) ∨
          (2 ≤ β 1 + (if (1 : Fin 3) ∈ S then 2 else 0) ∧
            1 ≤ β 2 + (if (2 : Fin 3) ∈ S then 1 else 0))) ∨
        ((0 : Fin 3) ∉ S ∧ 2 ≤ β 0) ∨ ((1 : Fin 3) ∉ S ∧ 2 ≤ β 1) ∨
          ((2 : Fin 3) ∉ S ∧ 1 ≤ β 2) := by
    rw [monomial_mem_componentIdeal_iff hI_mon, hmem_I, exists_notMem_fin3_iff]
    simp [maskedDegree_apply, hiDeg]
  have hcomp_pure {S : Set (Fin 3)} {a b c : ℕ}
      (h : ∀ β : Fin 3 →₀ ℕ, monomial β (1 : K) ∈ componentIdeal I S ↔
        monomial β (1 : K) ∈ purePowerIdeal K (vec3 a b c)) :
      componentIdeal I S = purePowerIdeal K (vec3 a b c) :=
    ((isMonomialIdeal_componentIdeal hI_mon S).ext_iff (isMonomialIdeal_purePowerIdeal K _)).mpr h
  have hc_empty : componentIdeal I (∅ : Set (Fin 3)) = Ideal.span {X 0 ^ 2, X 1 ^ 2, X 2} := by
    rw [purePowerIdeal_vec3_eq_span (a := 2) (b := 2) (c := 1)
      (span_three_eq_monomial_image (by simpa using (monomial_vec3_one (K := K) 2 0 0).symm)
        (by simpa using (monomial_vec3_one (K := K) 0 2 0).symm)
        (by simpa using (monomial_vec3_one (K := K) 0 0 1).symm))
      fun β ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, vec3_le_iff]; omega]
    exact hcomp_pure fun β ↦ by rw [hcomp_iff, mem_purePowerIdeal_vec3_iff]; simp; omega
  have hc_0 : componentIdeal I ({0} : Set (Fin 3)) = Ideal.span {X 1, X 2} := by
    rw [purePowerIdeal_vec3_eq_span (a := 0) (b := 1) (c := 1)
      (span_two_eq_monomial_image (by simpa using (monomial_vec3_one (K := K) 0 1 0).symm)
        (by simpa using (monomial_vec3_one (K := K) 0 0 1).symm))
      fun β ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, vec3_le_iff]; omega]
    exact hcomp_pure fun β ↦ by rw [hcomp_iff, mem_purePowerIdeal_vec3_iff]; simp; omega
  have hQ₃_pure : Q₃ = purePowerIdeal K (vec3 2 0 1) :=
    purePowerIdeal_vec3_eq_span
      (span_two_eq_monomial_image (by simpa using (monomial_vec3_one (K := K) 2 0 0).symm)
        (by simpa using (monomial_vec3_one (K := K) 0 0 1).symm))
      fun β ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, vec3_le_iff]; omega
  have hc_1 : componentIdeal I ({1} : Set (Fin 3)) = Q₃ := hQ₃_pure.symm ▸
    hcomp_pure fun β ↦ by rw [hcomp_iff, mem_purePowerIdeal_vec3_iff]; simp
  have hQ₂_pure : Q₂ = purePowerIdeal K (vec3 2 2 0) :=
    purePowerIdeal_vec3_eq_span
      (span_two_eq_monomial_image (by simpa using (monomial_vec3_one (K := K) 2 0 0).symm)
        (by simpa using (monomial_vec3_one (K := K) 0 2 0).symm))
      fun β ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, vec3_le_iff]; omega
  have hc_2 : componentIdeal I ({2} : Set (Fin 3)) = Q₂ := hQ₂_pure.symm ▸
    hcomp_pure fun β ↦ by rw [hcomp_iff, mem_purePowerIdeal_vec3_iff]; simp; omega
  have hc_01 : componentIdeal I ({0, 1} : Set (Fin 3)) = ⊤ := by
    rw [componentIdeal_eq_top_iff hI_mon]; left
    refine ⟨vec3 2 1 0, by rw [← mem_minimalMonomialFinset_iff, hI_min]; simp, fun i ↦ ?_⟩
    fin_cases i <;> [rw [maskedDegree_apply_of_mem (by simp), hiDeg];
      rw [maskedDegree_apply_of_mem (by simp), hiDeg];
      rw [maskedDegree_apply_of_notMem (by simp)]] <;> simp
  have hQ₁_pure : Q₁ = purePowerIdeal K (vec3 0 1 0) :=
    purePowerIdeal_vec3_eq_span
      (span_one_eq_monomial_image (by simpa using (monomial_vec3_one (K := K) 0 1 0).symm))
      fun β ↦ by simp only [Set.mem_singleton_iff, exists_eq_left, vec3_le_iff]; omega
  have hc_02 : componentIdeal I ({0, 2} : Set (Fin 3)) = Q₁ := hQ₁_pure.symm ▸
    hcomp_pure fun β ↦ by rw [hcomp_iff, mem_purePowerIdeal_vec3_iff]; simp; omega
  have hc_12 : componentIdeal I ({1, 2} : Set (Fin 3)) = ⊤ := by
    rw [componentIdeal_eq_top_iff hI_mon]; left
    refine ⟨vec3 0 2 1, by rw [← mem_minimalMonomialFinset_iff, hI_min]; simp, fun i ↦ ?_⟩
    fin_cases i <;> [rw [maskedDegree_apply_of_notMem (by simp)];
      rw [maskedDegree_apply_of_mem (by simp), hiDeg];
      rw [maskedDegree_apply_of_mem (by simp), hiDeg]] <;> simp
  have hQ₁_mon : IsMonomialIdeal Q₁ := hQ₁_pure ▸ isMonomialIdeal_purePowerIdeal K _
  have hQ₂_mon : IsMonomialIdeal Q₂ := hQ₂_pure ▸ isMonomialIdeal_purePowerIdeal K _
  have hQ₃_mon : IsMonomialIdeal Q₃ := hQ₃_pure ▸ isMonomialIdeal_purePowerIdeal K _
  have hI_inf : I = Q₁ ⊓ Q₂ ⊓ Q₃ := by
    refine (hI_mon.ext_iff ((hQ₁_mon.inf hQ₂_mon).inf hQ₃_mon)).mpr fun β ↦ ?_
    rw [Submodule.mem_inf, Submodule.mem_inf, hI_eq, monomial_one_mem_span_monomial_image_iff,
      hQ₁_pure, hQ₂_pure, hQ₃_pure, mem_purePowerIdeal_vec3_iff, mem_purePowerIdeal_vec3_iff,
      mem_purePowerIdeal_vec3_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      vec3_le_iff]; omega
  have hn₁ : ¬ Q₂ ⊓ Q₃ ≤ Q₁ := fun hle ↦ by
    have hmem : monomial (vec3 2 0 0) (1 : K) ∈ Q₁ := hle (by
      rw [Submodule.mem_inf, hQ₂_pure, hQ₃_pure, mem_purePowerIdeal_vec3_iff,
        mem_purePowerIdeal_vec3_iff]; simp)
    rw [hQ₁_pure, mem_purePowerIdeal_vec3_iff] at hmem; simp at hmem
  have hn₂ : ¬ Q₁ ⊓ Q₃ ≤ Q₂ := fun hle ↦ by
    have hmem : monomial (vec3 0 1 1) (1 : K) ∈ Q₂ := hle (by
      rw [Submodule.mem_inf, hQ₁_pure, hQ₃_pure, mem_purePowerIdeal_vec3_iff,
        mem_purePowerIdeal_vec3_iff]; simp)
    rw [hQ₂_pure, mem_purePowerIdeal_vec3_iff] at hmem; simp at hmem
  have hn₃ : ¬ Q₁ ⊓ Q₂ ≤ Q₃ := fun hle ↦ by
    have hmem : monomial (vec3 0 2 0) (1 : K) ∈ Q₃ := hle (by
      rw [Submodule.mem_inf, hQ₁_pure, hQ₂_pure, mem_purePowerIdeal_vec3_iff,
        mem_purePowerIdeal_vec3_iff]; simp)
    rw [hQ₃_pure, mem_purePowerIdeal_vec3_iff] at hmem; simp at hmem
  exact ⟨hc_empty, hc_0, hc_1, hc_2, hc_01, hc_02, hc_12, hI_inf,
    isMinimalPrimaryDecomposition_of_components hI_mon hI_inf hc_02 hc_2 hc_1
      (coordVarIdeal_ne_of_mem (v := (0 : Fin 3)) (by simp) (by simp)).symm
      (coordVarIdeal_ne_of_mem (v := (0 : Fin 3)) (by simp) (by simp)).symm
      (coordVarIdeal_ne_of_mem (v := (1 : Fin 3)) (by simp) (by simp)) hn₁ hn₂ hn₃⟩

end ExponentExample

/-! ### 3. Explicit component matrices example -/

section ExponentMatrixExample

private lemma witnessIdeal_eq_span_monomial :
    witnessIdeal_fin3_rat = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
      {vec3 2 1 0, vec3 0 2 1}) :=
  witnessIdeal_fin3_rat_def ▸ span_two_eq_monomial_image
    (by simpa using (monomial_vec3_one (K := ℚ) 2 1 0).symm)
    (by simpa using (monomial_vec3_one (K := ℚ) 0 2 1).symm)

private lemma isMonomialIdeal_witness : IsMonomialIdeal witnessIdeal_fin3_rat :=
  witnessIdeal_eq_span_monomial ▸ isMonomialIdeal_span_monomial_image _

/-- Explicit `2 × 3` exponent matrix `[[2, 1, 0], [0, 2, 1]]` of
`witnessIdeal_fin3_rat = ⟨x^2 y, y^2 z⟩`. -/
def witnessMatrix_fin3 : Matrix (Fin 2) (Fin 3) ℕ :=
  Matrix.of fun i : Fin 2 ↦ match i with | 0 => ![2, 1, 0] | 1 => ![0, 2, 1]

/-- Definitional unfolding of `witnessMatrix_fin3`. -/
lemma witnessMatrix_fin3_def : witnessMatrix_fin3 =
    Matrix.of fun i : Fin 2 ↦ match i with | 0 => ![2, 1, 0] | 1 => ![0, 2, 1] := rfl

private lemma rowExponent_witnessMatrix_fin3 (i : Fin 2) :
    rowExponent witnessMatrix_fin3 i = match i with | 0 => vec3 2 1 0 | 1 => vec3 0 2 1 := by
  ext j; fin_cases i <;> fin_cases j <;> simp [witnessMatrix_fin3_def]

/-- `witnessMatrix_fin3` is an exponent matrix of `witnessIdeal_fin3_rat`. -/
theorem isExponentMatrixOf_witnessMatrix_fin3 :
    IsExponentMatrixOf witnessMatrix_fin3 witnessIdeal_fin3_rat := by
  have hanti : IsAntichain (· ≤ ·) ({vec3 2 1 0, vec3 0 2 1} : Set (Fin 3 →₀ ℕ)) := by
    intro α hα β hβ hne hle; rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
    · exact hne rfl
    · have h0 := hle 0; simp at h0
    · have h2 := hle 2; simp at h2
    · exact hne rfl
  rw [isExponentMatrixOf_iff, minimalExponents_of_antichain witnessIdeal_eq_span_monomial hanti]
  refine ⟨fun i₁ i₂ h ↦ ?_, ?_⟩
  · fin_cases i₁ <;> fin_cases i₂ <;> first | rfl |
      (have h0 := congrArg (· 0) h; simp [rowExponent_witnessMatrix_fin3] at h0)
  · ext α; simp only [Set.mem_range, rowExponent_witnessMatrix_fin3, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp,
      by rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩

/-- Column maxima of `witnessMatrix_fin3` are `(2, 2, 1)`. -/
theorem colMax_witnessMatrix_fin3 : colMax witnessMatrix_fin3 = ![2, 2, 1] := by
  ext j; rw [colMax_def]; fin_cases j <;> simp [witnessMatrix_fin3_def, Fin.univ_succ]

/-- Worked exponent-matrix computation on `I = ⟨x^2 y, y^2 z⟩` in `ℚ[x, y, z]`: verifies
`idealOfExponentMatrix ℚ witnessMatrix_fin3 = I`, the explicit `Fin`-indexed component matrices
`algComponentMatrixFin witnessMatrix_fin3 S` for `S = {1, 2}`, `{0, 2}`, and `{2}`, and their
generated ideals `⊤`, `⟨y⟩`, and `⟨x^2, y^2⟩`. -/
theorem exm_exponentmatrix :
    idealOfExponentMatrix ℚ witnessMatrix_fin3 = witnessIdeal_fin3_rat ∧
      algComponentMatrixFin witnessMatrix_fin3 {1, 2} =
        Matrix.of (fun i : Fin 3 ↦ match i with
          | 0 => ![2, 0, 0] | 1 => ![0, 0, 0] | 2 => ![2, 0, 0]) ∧
      idealOfExponentMatrix ℚ (algComponentMatrixFin witnessMatrix_fin3 {1, 2}) = ⊤ ∧
      algComponentMatrixFin witnessMatrix_fin3 {0, 2} =
        Matrix.of (fun i : Fin 3 ↦ match i with
          | 0 => ![0, 1, 0] | 1 => ![0, 2, 0] | 2 => ![0, 2, 0]) ∧
      idealOfExponentMatrix ℚ (algComponentMatrixFin witnessMatrix_fin3 {0, 2}) =
        Ideal.span {X (1 : Fin 3)} ∧
      algComponentMatrixFin witnessMatrix_fin3 {2} =
        Matrix.of (fun i : Fin 4 ↦ match i with
          | 0 => ![2, 1, 0] | 1 => ![0, 2, 0] | 2 => ![2, 0, 0] | 3 => ![0, 2, 0]) ∧
      idealOfExponentMatrix ℚ (algComponentMatrixFin witnessMatrix_fin3 {2}) =
        Ideal.span {X (0 : Fin 3) ^ 2, X (1 : Fin 3) ^ 2} := by
  have hI : idealOfExponentMatrix ℚ witnessMatrix_fin3 = witnessIdeal_fin3_rat :=
    isExponentMatrixOf_idealOfExponentMatrix isMonomialIdeal_witness
      isExponentMatrixOf_witnessMatrix_fin3
  have hexm := exm_exponent ℚ
  have hideal (S : Finset (Fin 3)) :
      idealOfExponentMatrix ℚ (algComponentMatrixFin witnessMatrix_fin3 S) =
        componentIdeal (Ideal.span {X 0 ^ 2 * X 1, X 1 ^ 2 * X 2}) (S : Set (Fin 3)) := by
    rw [idealOfExponentMatrix_algComponentMatrixFin_eq_componentIdeal isMonomialIdeal_witness
      isExponentMatrixOf_witnessMatrix_fin3, witnessIdeal_fin3_rat_def]
  have hm12 : algComponentMatrixFin witnessMatrix_fin3 {1, 2} =
      Matrix.of (fun i : Fin 3 ↦ match i with
        | 0 => ![2, 0, 0] | 1 => ![0, 0, 0] | 2 => ![2, 0, 0]) := by
    let r₀ : Fin (Finset.univ \ ({1, 2} : Finset (Fin 3))).card := ⟨0, by decide⟩
    let u := (Finset.univ \ ({1, 2} : Finset (Fin 3))).orderIsoOfFin rfl r₀
    have hu : u.1 ∉ ({1, 2} : Finset (Fin 3)) := (Finset.mem_sdiff.mp u.2).2
    have hu0 : u.1 = 0 := by revert hu; generalize u.1 = x; fin_cases x <;> simp
    ext r j; fin_cases r
    · change algComponentMatrixFin witnessMatrix_fin3 {1, 2} (Fin.castAdd _ 0) j = _
      rw [algComponentMatrixFin_castAdd]; fin_cases j <;> simp [witnessMatrix_fin3_def] <;> rfl
    · change algComponentMatrixFin witnessMatrix_fin3 {1, 2} (Fin.castAdd _ 1) j = _
      rw [algComponentMatrixFin_castAdd]; fin_cases j <;> simp [witnessMatrix_fin3_def] <;> rfl
    · change algComponentMatrixFin witnessMatrix_fin3 {1, 2} (Fin.natAdd 2 r₀) j = _
      rw [algComponentMatrixFin_natAdd, hu0, diagColMax_apply, colMax_witnessMatrix_fin3]
      fin_cases j <;> simp <;> rfl
  have hm02 : algComponentMatrixFin witnessMatrix_fin3 {0, 2} =
      Matrix.of (fun i : Fin 3 ↦ match i with
        | 0 => ![0, 1, 0] | 1 => ![0, 2, 0] | 2 => ![0, 2, 0]) := by
    let r₀ : Fin (Finset.univ \ ({0, 2} : Finset (Fin 3))).card := ⟨0, by decide⟩
    let u := (Finset.univ \ ({0, 2} : Finset (Fin 3))).orderIsoOfFin rfl r₀
    have hu : u.1 ∉ ({0, 2} : Finset (Fin 3)) := (Finset.mem_sdiff.mp u.2).2
    have hu1 : u.1 = 1 := by revert hu; generalize u.1 = x; fin_cases x <;> simp
    ext r j; fin_cases r
    · change algComponentMatrixFin witnessMatrix_fin3 {0, 2} (Fin.castAdd _ 0) j = _
      rw [algComponentMatrixFin_castAdd]; fin_cases j <;> simp [witnessMatrix_fin3_def] <;> rfl
    · change algComponentMatrixFin witnessMatrix_fin3 {0, 2} (Fin.castAdd _ 1) j = _
      rw [algComponentMatrixFin_castAdd]; fin_cases j <;> simp [witnessMatrix_fin3_def] <;> rfl
    · change algComponentMatrixFin witnessMatrix_fin3 {0, 2} (Fin.natAdd 2 r₀) j = _
      rw [algComponentMatrixFin_natAdd, hu1, diagColMax_apply, colMax_witnessMatrix_fin3]
      fin_cases j <;> simp <;> rfl
  have hm2 : algComponentMatrixFin witnessMatrix_fin3 {2} =
      Matrix.of (fun i : Fin 4 ↦ match i with
        | 0 => ![2, 1, 0] | 1 => ![0, 2, 0] | 2 => ![2, 0, 0] | 3 => ![0, 2, 0]) := by
    let r₀ : Fin (Finset.univ \ ({2} : Finset (Fin 3))).card := ⟨0, by decide⟩
    let r₁ : Fin (Finset.univ \ ({2} : Finset (Fin 3))).card := ⟨1, by decide⟩
    let iso := (Finset.univ \ ({2} : Finset (Fin 3))).orderIsoOfFin rfl
    have hlt : (iso r₀).1 < (iso r₁).1 := iso.lt_iff_lt.mpr (by decide)
    have h0m : (iso r₀).1 ∉ ({2} : Finset (Fin 3)) := (Finset.mem_sdiff.mp (iso r₀).2).2
    have h1m : (iso r₁).1 ∉ ({2} : Finset (Fin 3)) := (Finset.mem_sdiff.mp (iso r₁).2).2
    have hiso : (iso r₀).1 = 0 ∧ (iso r₁).1 = 1 := by
      revert hlt h0m h1m; generalize (iso r₀).1 = x; generalize (iso r₁).1 = y
      fin_cases x <;> fin_cases y <;> simp
    ext r j; fin_cases r
    · change algComponentMatrixFin witnessMatrix_fin3 {2} (Fin.castAdd _ 0) j = _
      rw [algComponentMatrixFin_castAdd]; fin_cases j <;> simp [witnessMatrix_fin3_def] <;> rfl
    · change algComponentMatrixFin witnessMatrix_fin3 {2} (Fin.castAdd _ 1) j = _
      rw [algComponentMatrixFin_castAdd]; fin_cases j <;> simp [witnessMatrix_fin3_def] <;> rfl
    · change algComponentMatrixFin witnessMatrix_fin3 {2} (Fin.natAdd 2 r₀) j = _
      rw [algComponentMatrixFin_natAdd, hiso.1, diagColMax_apply, colMax_witnessMatrix_fin3]
      fin_cases j <;> simp <;> rfl
    · change algComponentMatrixFin witnessMatrix_fin3 {2} (Fin.natAdd 2 r₁) j = _
      rw [algComponentMatrixFin_natAdd, hiso.2, diagColMax_apply, colMax_witnessMatrix_fin3]
      fin_cases j <;> simp <;> rfl
  exact ⟨hI, hm12, by rw [hideal]; simpa using hexm.2.2.2.2.2.2.1, hm02,
    by rw [hideal]; simpa using hexm.2.2.2.2.2.1, hm2, by rw [hideal]; simpa using hexm.2.2.2.1⟩

end ExponentMatrixExample

/-! ### 4. Exponent-matrix primary decomposition algorithm example -/

section AlgorithmExample

/-- Monomial ideal `⟨x^2 y, x^3 z^2, y^2 z⟩` in `K[x, y, z]`. -/
noncomputable def algExampleIdeal (K : Type*) [CommSemiring K] : Ideal (MvPolynomial (Fin 3) K) :=
  Ideal.span {X 0 ^ 2 * X 1, X 0 ^ 3 * X 2 ^ 2, X 1 ^ 2 * X 2}

lemma algExampleIdeal_def (K : Type*) [CommSemiring K] : algExampleIdeal K =
    Ideal.span ({X (0 : Fin 3) ^ 2 * X 1, X 0 ^ 3 * X 2 ^ 2, X 1 ^ 2 * X 2} :
      Set (MvPolynomial (Fin 3) K)) := rfl

/-- Explicit `3 × 3` exponent matrix `[[2, 1, 0], [3, 0, 2], [0, 2, 1]]` of
`algExampleIdeal K = ⟨x^2 y, x^3 z^2, y^2 z⟩`. -/
def algExampleMatrix : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i : Fin 3 ↦ match i with | 0 => ![2, 1, 0] | 1 => ![3, 0, 2] | 2 => ![0, 2, 1]

lemma algExampleMatrix_def : algExampleMatrix = Matrix.of fun i : Fin 3 ↦
    match i with | 0 => ![2, 1, 0] | 1 => ![3, 0, 2] | 2 => ![0, 2, 1] := rfl

private lemma algExampleIdeal_eq_span_monomial (K : Type*) [CommSemiring K] :
    algExampleIdeal K = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
      {vec3 2 1 0, vec3 3 0 2, vec3 0 2 1}) :=
  algExampleIdeal_def K ▸ span_three_eq_monomial_image
    (by simpa using (monomial_vec3_one (K := K) 2 1 0).symm)
    (by simpa using (monomial_vec3_one (K := K) 3 0 2).symm)
    (by simpa using (monomial_vec3_one (K := K) 0 2 1).symm)

private lemma rowExponent_algExampleMatrix (i : Fin 3) : rowExponent algExampleMatrix i =
    match i with | 0 => vec3 2 1 0 | 1 => vec3 3 0 2 | 2 => vec3 0 2 1 := by
  ext j; fin_cases i <;> fin_cases j <;> simp [algExampleMatrix_def]

/-- Over `[CommSemiring K] [Nontrivial K]`, `algExampleMatrix` is an exponent matrix of
`algExampleIdeal K`. -/
theorem isExponentMatrixOf_algExampleMatrix (K : Type*) [CommSemiring K] [Nontrivial K] :
    IsExponentMatrixOf algExampleMatrix (algExampleIdeal K) := by
  rw [isExponentMatrixOf_iff]
  have hanti : IsAntichain (· ≤ ·)
      ({vec3 2 1 0, vec3 3 0 2, vec3 0 2 1} : Set (Fin 3 →₀ ℕ)) := by
    intro α hα β hβ hne hle; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hα hβ
    rcases hα with rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl <;> first | exact hne rfl |
      (have h0 := hle 0; have h1 := hle 1; simp at h0 h1)
  rw [minimalExponents_of_antichain (algExampleIdeal_eq_span_monomial K) hanti]
  refine ⟨fun i₁ i₂ h ↦ ?_, ?_⟩
  · fin_cases i₁ <;> fin_cases i₂ <;> first | rfl |
      (have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
       simp [rowExponent_algExampleMatrix] at h0 h1)
  · ext α; simp only [Set.mem_range, rowExponent_algExampleMatrix, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp, by rintro (rfl | rfl | rfl) <;>
      [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]⟩

/-- Column maxima of `algExampleMatrix` are `(3, 2, 2)`. -/
theorem colMax_algExampleMatrix : colMax algExampleMatrix = ![3, 2, 2] := by
  ext j; rw [colMax_def]; fin_cases j <;> simp [algExampleMatrix_def, Fin.univ_succ]

private lemma not_infIrred_algExample_Q₃ (K : Type*) [CommRing K] [IsDomain K] :
    ¬ InfIrred (Ideal.span ({X (0 : Fin 3) ^ 3, X 0 ^ 2 * X 1, X 1 ^ 2} :
      Set (MvPolynomial (Fin 3) K))) := by
  set Q₃ : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 0 ^ 3, X 0 ^ 2 * X 1, X 1 ^ 2}
  have hQ₃_span : Q₃ = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
      {vec3 3 0 0, vec3 2 1 0, vec3 0 2 0}) :=
    span_three_eq_monomial_image (by simpa using (monomial_vec3_one (K := K) 3 0 0).symm)
      (by simpa using (monomial_vec3_one (K := K) 2 1 0).symm)
      (by simpa using (monomial_vec3_one (K := K) 0 2 0).symm)
  have hQ₃_mon : IsMonomialIdeal Q₃ := hQ₃_span ▸ isMonomialIdeal_span_monomial_image _
  intro hirr
  obtain ⟨a, ha⟩ := isMonomialIdeal_infIrred_iff_exists_purePowerIdeal.mp ⟨hQ₃_mon, hirr⟩
  have hmem21 : monomial (vec3 2 1 0) (1 : K) ∈ purePowerIdeal K a := by
    rw [← ha, hQ₃_span]; exact Ideal.subset_span ⟨vec3 2 1 0, by simp, rfl⟩
  obtain ⟨i, hi, hai⟩ := monomial_one_mem_purePowerIdeal_iff.mp hmem21
  have hai_ne : a i ≠ 0 := Finsupp.mem_support_iff.mp hi
  fin_cases i
  · have hm : monomial (vec3 2 0 0) (1 : K) ∈ Q₃ :=
      ha ▸ monomial_one_mem_purePowerIdeal_iff.mpr ⟨0, hi, by simpa using hai⟩
    rw [hQ₃_span, monomial_one_mem_span_monomial_image_iff] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      vec3_le_iff] at hm; simp at hm
  · have hm : monomial (vec3 0 1 0) (1 : K) ∈ Q₃ :=
      ha ▸ monomial_one_mem_purePowerIdeal_iff.mpr ⟨1, hi, by simpa using hai⟩
    rw [hQ₃_span, monomial_one_mem_span_monomial_image_iff] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      vec3_le_iff] at hm; simp at hm
  · exact hai_ne (Nat.le_zero.mp (by simpa using hai))

/-- Worked exponent-matrix algorithm example in `K[x, y, z]`: computes all seven component ideals
`idealOfExponentMatrix K (algComponentMatrix algExampleMatrix S)` for
`algExampleIdeal K = ⟨x^2 y, x^3 z^2, y^2 z⟩`, proves that `S = {0, 1}, {0, 2}, {1, 2}` give `⊤`,
`S = ∅` is redundant (`Q₃ ≤ Q₀`), `Q₃ = ⟨x^3, x^2 y, y^2⟩` is primary yet not inf-irreducible
(`¬ InfIrred Q₃`), and removing redundant ideals yields the minimal primary decomposition
`algExampleIdeal K = ⟨y, z^2⟩ ⊓ ⟨x^2, z⟩ ⊓ ⟨x^3, x^2 y, y^2⟩`. -/
theorem exm_algorithm (K : Type*) [Field K] :
    let Q₀ : Ideal (MvPolynomial (Fin 3) K) :=
      Ideal.span {X 0 ^ 3, X 0 ^ 2 * X 1, X 1 ^ 2, X 2 ^ 2}
    let Q₁ : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 1, X 2 ^ 2}
    let Q₂ : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 0 ^ 2, X 2}
    let Q₃ : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 0 ^ 3, X 0 ^ 2 * X 1, X 1 ^ 2}
    idealOfExponentMatrix K (algComponentMatrix algExampleMatrix ∅) = Q₀ ∧
      idealOfExponentMatrix K (algComponentMatrix algExampleMatrix {0}) = Q₁ ∧
      idealOfExponentMatrix K (algComponentMatrix algExampleMatrix {1}) = Q₂ ∧
      idealOfExponentMatrix K (algComponentMatrix algExampleMatrix {2}) = Q₃ ∧
      idealOfExponentMatrix K (algComponentMatrix algExampleMatrix {0, 1}) = ⊤ ∧
      idealOfExponentMatrix K (algComponentMatrix algExampleMatrix {0, 2}) = ⊤ ∧
      idealOfExponentMatrix K (algComponentMatrix algExampleMatrix {1, 2}) = ⊤ ∧
      Q₃ ≤ Q₀ ∧
      ¬ InfIrred Q₃ ∧
      algExampleIdeal K = Q₁ ⊓ Q₂ ⊓ Q₃ ∧
      (algExampleIdeal K).IsMinimalPrimaryDecomposition {Q₁, Q₂, Q₃} := by
  classical
  intro Q₀ Q₁ Q₂ Q₃
  let I := algExampleIdeal K
  have hI_eq : I = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
      {vec3 2 1 0, vec3 3 0 2, vec3 0 2 1}) := algExampleIdeal_eq_span_monomial K
  have hI_mon : IsMonomialIdeal I := hI_eq ▸ isMonomialIdeal_span_monomial_image _
  have hE : IsExponentMatrixOf algExampleMatrix I := isExponentMatrixOf_algExampleMatrix K
  have hiDeg (i : Fin 3) : iDegree I i = ![3, 2, 2] i := by
    rw [← colMax_eq_iDegree hE i, colMax_algExampleMatrix]
  have halg (S : Finset (Fin 3)) :
      idealOfExponentMatrix K (algComponentMatrix algExampleMatrix S) =
        componentIdeal I (S : Set (Fin 3)) :=
    idealOfExponentMatrix_algComponentMatrix_eq_componentIdeal hI_mon hE S
  have hmem_I (γ : Fin 3 →₀ ℕ) :
      monomial γ (1 : K) ∈ I ↔
        (2 ≤ γ 0 ∧ 1 ≤ γ 1) ∨ (3 ≤ γ 0 ∧ 2 ≤ γ 2) ∨ (2 ≤ γ 1 ∧ 1 ≤ γ 2) := by
    rw [hI_eq, monomial_one_mem_span_monomial_image_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      vec3_le_iff]; omega
  have hcomp_iff (S : Set (Fin 3)) (β : Fin 3 →₀ ℕ) :
      monomial β (1 : K) ∈ componentIdeal I S ↔
        ((2 ≤ β 0 + (if (0 : Fin 3) ∈ S then 3 else 0) ∧
            1 ≤ β 1 + (if (1 : Fin 3) ∈ S then 2 else 0)) ∨
          (3 ≤ β 0 + (if (0 : Fin 3) ∈ S then 3 else 0) ∧
            2 ≤ β 2 + (if (2 : Fin 3) ∈ S then 2 else 0)) ∨
          (2 ≤ β 1 + (if (1 : Fin 3) ∈ S then 2 else 0) ∧
            1 ≤ β 2 + (if (2 : Fin 3) ∈ S then 2 else 0))) ∨
        ((0 : Fin 3) ∉ S ∧ 3 ≤ β 0) ∨ ((1 : Fin 3) ∉ S ∧ 2 ≤ β 1) ∨
          ((2 : Fin 3) ∉ S ∧ 2 ≤ β 2) := by
    rw [monomial_mem_componentIdeal_iff hI_mon, hmem_I, exists_notMem_fin3_iff]
    simp [maskedDegree_apply, hiDeg]
  have hc_eq {S : Finset (Fin 3)} {Q : Ideal (MvPolynomial (Fin 3) K)} {G : Set (Fin 3 →₀ ℕ)}
      (hQ : Q = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) '' G))
      (h : ∀ β : Fin 3 →₀ ℕ, monomial β (1 : K) ∈ componentIdeal I (S : Set (Fin 3)) ↔
        ∃ α ∈ G, α ≤ β) :
      idealOfExponentMatrix K (algComponentMatrix algExampleMatrix S) = Q := by
    rw [halg]
    refine ((isMonomialIdeal_componentIdeal hI_mon _).ext_iff
      (hQ ▸ isMonomialIdeal_span_monomial_image _)).mpr fun β ↦ ?_
    rw [hQ, monomial_one_mem_span_monomial_image_iff, h]
  have hQ₀_span : Q₀ = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
      {vec3 3 0 0, vec3 2 1 0, vec3 0 2 0, vec3 0 0 2}) :=
    span_four_eq_monomial_image (by simpa using (monomial_vec3_one (K := K) 3 0 0).symm)
      (by simpa using (monomial_vec3_one (K := K) 2 1 0).symm)
      (by simpa using (monomial_vec3_one (K := K) 0 2 0).symm)
      (by simpa using (monomial_vec3_one (K := K) 0 0 2).symm)
  have hc_empty := hc_eq (S := ∅) hQ₀_span fun β ↦ by
    rw [hcomp_iff]; simp only [Finset.coe_empty, Set.mem_empty_iff_false, ↓reduceIte, add_zero,
      not_false_eq_true, true_and, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, vec3_le_iff]; omega
  have hQ₁_span : Q₁ = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
      {vec3 0 1 0, vec3 0 0 2}) :=
    span_two_eq_monomial_image (by simpa using (monomial_vec3_one (K := K) 0 1 0).symm)
      (by simpa using (monomial_vec3_one (K := K) 0 0 2).symm)
  have hQ₁_mon : IsMonomialIdeal Q₁ := hQ₁_span ▸ isMonomialIdeal_span_monomial_image _
  have hc_0 := hc_eq (S := {0}) hQ₁_span fun β ↦ by
    rw [hcomp_iff]; simp only [Finset.coe_singleton, Set.mem_singleton_iff, ↓reduceIte,
      Fin.reduceEq, not_true_eq_false, false_and, not_false_eq_true, add_zero, true_and,
      Set.mem_insert_iff, exists_eq_or_imp, exists_eq_left, vec3_le_iff, false_or]; omega
  have hQ₂_span : Q₂ = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
      {vec3 2 0 0, vec3 0 0 1}) :=
    span_two_eq_monomial_image (by simpa using (monomial_vec3_one (K := K) 2 0 0).symm)
      (by simpa using (monomial_vec3_one (K := K) 0 0 1).symm)
  have hQ₂_mon : IsMonomialIdeal Q₂ := hQ₂_span ▸ isMonomialIdeal_span_monomial_image _
  have hc_1 := hc_eq (S := {1}) hQ₂_span fun β ↦ by
    rw [hcomp_iff]; simp only [Finset.coe_singleton, Set.mem_singleton_iff, Fin.reduceEq,
      ↓reduceIte, add_zero, not_false_eq_true, true_and, not_true_eq_false, false_and,
      Set.mem_insert_iff, exists_eq_or_imp, exists_eq_left, vec3_le_iff, false_or]; omega
  have hQ₃_span : Q₃ = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
      {vec3 3 0 0, vec3 2 1 0, vec3 0 2 0}) :=
    span_three_eq_monomial_image (by simpa using (monomial_vec3_one (K := K) 3 0 0).symm)
      (by simpa using (monomial_vec3_one (K := K) 2 1 0).symm)
      (by simpa using (monomial_vec3_one (K := K) 0 2 0).symm)
  have hQ₃_mon : IsMonomialIdeal Q₃ := hQ₃_span ▸ isMonomialIdeal_span_monomial_image _
  have hc_2 := hc_eq (S := {2}) hQ₃_span fun β ↦ by
    rw [hcomp_iff]; simp only [Finset.coe_singleton, Set.mem_singleton_iff, Fin.reduceEq,
      ↓reduceIte, add_zero, not_false_eq_true, true_and, not_true_eq_false, false_and,
      Set.mem_insert_iff, exists_eq_or_imp, exists_eq_left, vec3_le_iff, or_false]; omega
  have htop_of (S : Finset (Fin 3)) (r : Fin 3)
      (hr : ∀ i : Fin 3, rowExponent algExampleMatrix r i ≤ maskedDegree I (S : Set (Fin 3)) i) :
      idealOfExponentMatrix K (algComponentMatrix algExampleMatrix S) = ⊤ := by
    rw [halg, componentIdeal_eq_top_iff hI_mon]
    exact Or.inl ⟨rowExponent algExampleMatrix r, hE.rowExponent_mem r, hr⟩
  have hc_01 := htop_of {0, 1} 0 fun i ↦ by
    fin_cases i <;> [rw [maskedDegree_apply_of_mem (by simp), hiDeg];
      rw [maskedDegree_apply_of_mem (by simp), hiDeg];
      rw [maskedDegree_apply_of_notMem (by simp)]] <;> simp [rowExponent_algExampleMatrix]
  have hc_02 := htop_of {0, 2} 1 fun i ↦ by
    fin_cases i <;> [rw [maskedDegree_apply_of_mem (by simp), hiDeg];
      rw [maskedDegree_apply_of_notMem (by simp)];
      rw [maskedDegree_apply_of_mem (by simp), hiDeg]] <;> simp [rowExponent_algExampleMatrix]
  have hc_12 := htop_of {1, 2} 2 fun i ↦ by
    fin_cases i <;> [rw [maskedDegree_apply_of_notMem (by simp)];
      rw [maskedDegree_apply_of_mem (by simp), hiDeg];
      rw [maskedDegree_apply_of_mem (by simp), hiDeg]] <;> simp [rowExponent_algExampleMatrix]
  have hQ₃_le_Q₀ : Q₃ ≤ Q₀ := Ideal.span_mono fun p hp ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto
  have hI_inf : I = Q₁ ⊓ Q₂ ⊓ Q₃ := by
    refine (hI_mon.ext_iff ((hQ₁_mon.inf hQ₂_mon).inf hQ₃_mon)).mpr fun β ↦ ?_
    rw [Submodule.mem_inf, Submodule.mem_inf, hI_eq, hQ₁_span, hQ₂_span, hQ₃_span,
      monomial_one_mem_span_monomial_image_iff, monomial_one_mem_span_monomial_image_iff,
      monomial_one_mem_span_monomial_image_iff, monomial_one_mem_span_monomial_image_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      vec3_le_iff]; omega
  have hn₁ : ¬ Q₂ ⊓ Q₃ ≤ Q₁ := fun hle ↦ by
    have hmem : monomial (vec3 3 0 0) (1 : K) ∈ Q₁ := hle (by
      rw [Submodule.mem_inf, hQ₂_span, hQ₃_span, monomial_one_mem_span_monomial_image_iff,
        monomial_one_mem_span_monomial_image_iff]
      exact ⟨⟨vec3 2 0 0, Or.inl rfl, fun i ↦ by fin_cases i <;> simp⟩,
        ⟨vec3 3 0 0, Or.inl rfl, le_rfl⟩⟩)
    rw [hQ₁_span, monomial_one_mem_span_monomial_image_iff] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      vec3_le_iff] at hmem; simp at hmem
  have hn₂ : ¬ Q₁ ⊓ Q₃ ≤ Q₂ := fun hle ↦ by
    have hmem : monomial (vec3 0 2 0) (1 : K) ∈ Q₂ := hle (by
      rw [Submodule.mem_inf, hQ₁_span, hQ₃_span, monomial_one_mem_span_monomial_image_iff,
        monomial_one_mem_span_monomial_image_iff]
      exact ⟨⟨vec3 0 1 0, Or.inl rfl, fun i ↦ by fin_cases i <;> simp⟩,
        ⟨vec3 0 2 0, Or.inr (Or.inr rfl), le_rfl⟩⟩)
    rw [hQ₂_span, monomial_one_mem_span_monomial_image_iff] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      vec3_le_iff] at hmem; simp at hmem
  have hn₃ : ¬ Q₁ ⊓ Q₂ ≤ Q₃ := fun hle ↦ by
    have hmem : monomial (vec3 0 0 2) (1 : K) ∈ Q₃ := hle (by
      rw [Submodule.mem_inf, hQ₁_span, hQ₂_span, monomial_one_mem_span_monomial_image_iff,
        monomial_one_mem_span_monomial_image_iff]
      exact ⟨⟨vec3 0 0 2, Or.inr rfl, le_rfl⟩,
        ⟨vec3 0 0 1, Or.inr rfl, fun i ↦ by fin_cases i <;> simp⟩⟩)
    rw [hQ₃_span, monomial_one_mem_span_monomial_image_iff] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      vec3_le_iff] at hmem; simp at hmem
  exact ⟨hc_empty, hc_0, hc_1, hc_2, hc_01, hc_02, hc_12, hQ₃_le_Q₀, not_infIrred_algExample_Q₃ K,
    hI_inf, isMinimalPrimaryDecomposition_of_components hI_mon hI_inf
      (by simpa [halg] using hc_0) (by simpa [halg] using hc_1) (by simpa [halg] using hc_2)
      (coordVarIdeal_ne_of_mem (v := (1 : Fin 3)) (by simp) (by simp))
      (coordVarIdeal_ne_of_mem (v := (2 : Fin 3)) (by simp) (by simp))
      (coordVarIdeal_ne_of_mem (v := (2 : Fin 3)) (by simp) (by simp)) hn₁ hn₂ hn₃⟩

end AlgorithmExample

end Papers.arxiv_2609_25409

end
