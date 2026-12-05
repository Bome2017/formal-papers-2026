module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin T. Luu, "Weyl orbit particles",
   arXiv:2606.23887, https://arxiv.org/abs/2606.23887, DOI:
   https://doi.org/10.1088/1751-8121/ae02cd. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23887.TypeDCarterMatrix

/-!
# Type-$D_{2n}$ Eigenvectors $\mathbf{v}_1, \mathbf{v}_2$ and 2D Eigenspace Basis

This module defines the two $(2 - 2\cos(\pi/(2n)))$-left eigenvectors `typeDV1` ($\mathbf{v}_1$)
and `typeDV2` ($\mathbf{v}_2$) of the Carter matrix $K$ (`typeDCarterRoots n hn`), proves that
they form a basis `typeDKBasis` of the $(2 - 2\cos(\pi/(2n)))$-eigenspace of $K^T$, and pushes
that basis forward via Theorem `\ref{Carter-Weyl-theorem}` (ii) to an explicit 2-element basis
`typeDSigmaEigenspaceBasis` of the $\exp(\pi i / n)$-eigenspace of `typeDSigma n hn`
(`JPA-Toda-mathematics-revised.tex:452-481`).

## Main declarations

* `Papers.arxiv_2606_23887.typeDV1`, `Papers.arxiv_2606_23887.typeDV2`: the two left
  $(2 - 2\cos(\pi / (2n)))$-eigenvectors $\mathbf{v}_1, \mathbf{v}_2$ of $K$.
* `Papers.arxiv_2606_23887.typeDV1_vecMul`, `Papers.arxiv_2606_23887.typeDV2_vecMul`: left
  eigenvector equations $\mathbf{v}_i K = (2 - 2\cos(\pi / (2n))) \mathbf{v}_i$.
* `Papers.arxiv_2606_23887.typeDKBasis`,
  `Papers.arxiv_2606_23887.typeDSigmaEigenspaceBasis`,
  `Papers.arxiv_2606_23887.typeDSigma_eigenspace_finrank`: explicit 2-element bases of the
  $(2 - 2\cos(\pi / (2n)))$-eigenspace of $K^T$ and the $\exp(\pi i / n)$-eigenspace of $\sigma$,
  proving $\dim = 2$ directly under standard Lean axioms.

## Source correspondence

* `JPA-Toda-mathematics-revised.tex:452-481`: eigenvectors $\mathbf{v}_1, \mathbf{v}_2$ and
  2-dimensional eigenspace basis of $\sigma$.

## Formalization Notes

None in this module (the bipartition sign $c_\beta = (-1)^{n+1}$ is imported from
`TypeDCarterMatrix.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2606_23887

open Complex Matrix RootPairing Submodule TauCeti TauCeti.DynkinType
open scoped Matrix

section EigenvectorBasis

/-- First left eigenvector $\mathbf{v}_1$ of the Carter matrix $K$ with eigenvalue
$2 - 2\cos(\pi / (2n))$ (`JPA-Toda-mathematics-revised.tex:470-471`). -/
noncomputable def typeDV1 (n : ℕ) : Fin (2 * n) → ℂ := fun i ↦
  if i.val < n - 1 then (Real.sin ((i.val + 1 : ℝ) * Real.pi / (2 * n)) : ℂ)
  else if i.val = n - 1 then 1
  else if i.val = n then 0
  else (Real.sin ((2 * n - i.val : ℝ) * Real.pi / (2 * n)) : ℂ)

/-- Second left eigenvector $\mathbf{v}_2$ of the Carter matrix $K$ with eigenvalue
$2 - 2\cos(\pi / (2n))$ (`JPA-Toda-mathematics-revised.tex:477-478`). -/
noncomputable def typeDV2 (n : ℕ) : Fin (2 * n) → ℂ := fun i ↦
  if i.val < n - 1 then (Real.sin ((i.val + 1 : ℝ) * Real.pi / (2 * n)) : ℂ)
  else if i.val = n - 1 then (1 / 2 : ℂ)
  else if i.val = n then (1 / 2 : ℂ)
  else 0

theorem typeDV1_def (n : ℕ) (i : Fin (2 * n)) :
    typeDV1 n i =
      if i.val < n - 1 then (Real.sin ((i.val + 1 : ℝ) * Real.pi / (2 * n)) : ℂ)
      else if i.val = n - 1 then 1
      else if i.val = n then 0
      else (Real.sin ((2 * n - i.val : ℝ) * Real.pi / (2 * n)) : ℂ) :=
  rfl

theorem typeDV1_lt (n : ℕ) {k : ℕ} (hk : k < n - 1) :
    typeDV1 n ⟨k, by omega⟩ = (Real.sin ((k + 1 : ℝ) * Real.pi / (2 * n)) : ℂ) := by
  rw [typeDV1_def]; simp [hk]

theorem typeDV1_n_sub_one (n : ℕ) (hn : 2 ≤ n) :
    typeDV1 n ⟨n - 1, by omega⟩ = 1 := by
  rw [typeDV1_def]; simp

theorem typeDV1_n (n : ℕ) (hn : 2 ≤ n) :
    typeDV1 n ⟨n, by omega⟩ = 0 := by
  rw [typeDV1_def]; simp [show ¬ n < n - 1 by omega, show n ≠ n - 1 by omega]

theorem typeDV1_gt (n : ℕ) {k : ℕ} (hk1 : n < k) (hk2 : k < 2 * n) :
    typeDV1 n ⟨k, by omega⟩ = (Real.sin ((2 * n - k : ℝ) * Real.pi / (2 * n)) : ℂ) := by
  rw [typeDV1_def]
  simp [show ¬ k < n - 1 by omega, show k ≠ n - 1 by omega, show k ≠ n by omega]

theorem typeDV2_def (n : ℕ) (i : Fin (2 * n)) :
    typeDV2 n i =
      if i.val < n - 1 then (Real.sin ((i.val + 1 : ℝ) * Real.pi / (2 * n)) : ℂ)
      else if i.val = n - 1 then (1 / 2 : ℂ)
      else if i.val = n then (1 / 2 : ℂ)
      else 0 :=
  rfl

theorem typeDV2_lt (n : ℕ) {k : ℕ} (hk : k < n - 1) :
    typeDV2 n ⟨k, by omega⟩ = (Real.sin ((k + 1 : ℝ) * Real.pi / (2 * n)) : ℂ) := by
  rw [typeDV2_def]; simp [hk]

theorem typeDV2_n_sub_one (n : ℕ) (hn : 2 ≤ n) :
    typeDV2 n ⟨n - 1, by omega⟩ = (1 / 2 : ℂ) := by
  rw [typeDV2_def]; simp

theorem typeDV2_n (n : ℕ) (hn : 2 ≤ n) :
    typeDV2 n ⟨n, by omega⟩ = (1 / 2 : ℂ) := by
  rw [typeDV2_def]; simp [show ¬ n < n - 1 by omega, show n ≠ n - 1 by omega]

theorem typeDV2_gt (n : ℕ) {k : ℕ} (hk1 : n < k) (hk2 : k < 2 * n) :
    typeDV2 n ⟨k, by omega⟩ = 0 := by
  rw [typeDV2_def]
  simp [show ¬ k < n - 1 by omega, show k ≠ n - 1 by omega, show k ≠ n by omega]

private lemma sin_add_sin_prev_next (k : ℝ) (α : ℝ) :
    Real.sin ((k - 1) * α) + Real.sin ((k + 1) * α) = 2 * Real.cos α * Real.sin (k * α) := by
  rw [show (k - 1) * α = k * α - α by ring, show (k + 1) * α = k * α + α by ring,
    Real.sin_sub, Real.sin_add]
  ring

private lemma sin_n_sub_one_eq_cos (n : ℕ) (hn : 2 ≤ n) :
    Real.sin (((n - 1 : ℕ) : ℝ) * Real.pi / (2 * n)) = Real.cos (Real.pi / (2 * n)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [show ((n : ℝ) - 1) * Real.pi / (2 * n) = Real.pi / 2 - Real.pi / (2 * n) by field_simp,
    Real.sin_pi_div_two_sub]

private lemma sin_n_eq_one (n : ℕ) (hn : 2 ≤ n) :
    Real.sin ((n : ℝ) * Real.pi / (2 * n)) = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [show (n : ℝ) * Real.pi / (2 * n) = Real.pi / 2 by field_simp, Real.sin_pi_div_two]

private lemma sum_mul_ite_val {m : ℕ} (P : Prop) [Decidable P] (k : ℕ) (hk : P → k < m)
    (c : ℂ) (x : Fin m → ℂ) :
    (∑ i : Fin m, x i * (if P then if i.val = k then c else 0 else 0)) =
      if h : P then c * x ⟨k, hk h⟩ else 0 := by
  by_cases h : P
  · simp only [h, ↓reduceIte, ↓reduceDIte]
    have heq : ∀ i : Fin m, x i * (if i.val = k then c else 0) =
        if i = ⟨k, hk h⟩ then c * x i else 0 := fun i ↦ by
      simp only [Fin.ext_iff]; split_ifs <;> ring
    simp_rw [heq]
    simp
  · simp only [h, ↓reduceIte, ↓reduceDIte, mul_zero, Finset.sum_const_zero]

private lemma ite_add_ite_disj_int {P Q : Prop} [Decidable P] [Decidable Q] (c : ℤ)
    (hdisj : ¬ (P ∧ Q)) :
    (if P then c else 0) + (if Q then c else 0) = if P ∨ Q then c else 0 := by
  by_cases hP : P <;> by_cases hQ : Q
  · exact False.elim (hdisj ⟨hP, hQ⟩)
  · simp [hP, hQ]
  · simp [hP, hQ]
  · simp [hP, hQ]

private lemma ite_nested_zero_int {P Q : Prop} [Decidable P] [Decidable Q] (c : ℤ) :
    (if P then if Q then c else 0 else 0) = if P ∧ Q then c else 0 := by
  by_cases hP : P <;> simp [hP]

private lemma int_ite_chain {P₁ P₂ P₃ P₄ P₅ P₆ : Prop}
    [Decidable P₁] [Decidable P₂] [Decidable P₃] [Decidable P₄] [Decidable P₅] [Decidable P₆]
    (a₁ a₂ a₃ a₄ a₅ a₆ : ℤ)
    (h₁₂ : P₁ → ¬ P₂) (h₁₃ : P₁ → ¬ P₃) (h₁₄ : P₁ → ¬ P₄) (h₁₅ : P₁ → ¬ P₅) (h₁₆ : P₁ → ¬ P₆)
    (h₂₃ : P₂ → ¬ P₃) (h₂₄ : P₂ → ¬ P₄) (h₂₅ : P₂ → ¬ P₅) (h₂₆ : P₂ → ¬ P₆)
    (h₃₄ : P₃ → ¬ P₄) (h₃₅ : P₃ → ¬ P₅) (h₃₆ : P₃ → ¬ P₆)
    (h₄₅ : P₄ → ¬ P₅) (h₄₆ : P₄ → ¬ P₆) (h₅₆ : P₅ → ¬ P₆) :
    (if P₁ then a₁ else if P₂ then a₂ else if P₃ then a₃
      else if P₄ then a₄ else if P₅ then a₅ else if P₆ then a₆ else 0) =
      (if P₁ then a₁ else 0) + (if P₂ then a₂ else 0) + (if P₃ then a₃ else 0) +
        (if P₄ then a₄ else 0) + (if P₅ then a₅ else 0) + (if P₆ then a₆ else 0) := by
  by_cases c₁ : P₁
  · simp [c₁, h₁₂ c₁, h₁₃ c₁, h₁₄ c₁, h₁₅ c₁, h₁₆ c₁]
  · by_cases c₂ : P₂
    · simp [c₁, c₂, h₂₃ c₂, h₂₄ c₂, h₂₅ c₂, h₂₆ c₂]
    · by_cases c₃ : P₃
      · simp [c₁, c₂, c₃, h₃₄ c₃, h₃₅ c₃, h₃₆ c₃]
      · by_cases c₄ : P₄
        · simp [c₁, c₂, c₃, c₄, h₄₅ c₄, h₄₆ c₄]
        · by_cases c₅ : P₅
          · simp [c₁, c₂, c₃, c₄, c₅, h₅₆ c₅]
          · by_cases c₆ : P₆ <;> simp [c₁, c₂, c₃, c₄, c₅, c₆]

private lemma typeDCarterMatrix_int_sum_eq (n : ℕ) (hn : 2 ≤ n) (i j : Fin (2 * n)) :
    (if i = j then (2 : ℤ)
      else if (i.val + 1 < n ∧ j.val = i.val + 1) ∨ (j.val + 1 < n ∧ i.val = j.val + 1) then -1
      else if (i.val = n - 2 ∧ j.val = n) ∨ (j.val = n - 2 ∧ i.val = n) then -1
      else if (i.val = n - 1 ∧ j.val = n + 1) ∨ (j.val = n - 1 ∧ i.val = n + 1) then -1
      else if (i.val = n ∧ j.val = n + 1) ∨ (j.val = n ∧ i.val = n + 1) then 1
      else if (n + 1 ≤ i.val ∧ j.val = i.val + 1) ∨
              (n + 1 ≤ j.val ∧ i.val = j.val + 1) then -1
      else 0) =
      (if i = j then (2 : ℤ) else 0) +
      (if (0 < j.val ∧ j.val < n) ∨ n + 1 < j.val then
        if i.val = j.val - 1 then -1 else 0 else 0) +
      (if j.val + 1 < n ∨ (n + 1 ≤ j.val ∧ j.val + 1 < 2 * n) then
        if i.val = j.val + 1 then -1 else 0 else 0) +
      (if j.val = n then if i.val = n - 2 then -1 else 0 else 0) +
      (if j.val = n - 2 then if i.val = n then -1 else 0 else 0) +
      (if j.val = n + 1 then if i.val = n - 1 then -1 else 0 else 0) +
      (if j.val = n - 1 then if i.val = n + 1 then -1 else 0 else 0) +
      (if j.val = n then if i.val = n + 1 then 1 else 0 else 0) +
      (if j.val = n + 1 then if i.val = n then 1 else 0 else 0) := by
  rw [int_ite_chain (h₁₂ := fun h ↦ by subst h; rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega)
    (h₁₃ := fun h ↦ by subst h; rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega)
    (h₁₄ := fun h ↦ by subst h; rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega)
    (h₁₅ := fun h ↦ by subst h; rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega)
    (h₁₆ := fun h ↦ by subst h; rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega)
    (h₂₃ := by rintro (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩) <;> omega)
    (h₂₄ := by rintro (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩) <;> omega)
    (h₂₅ := by rintro (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩) <;> omega)
    (h₂₆ := by rintro (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩) <;> omega)
    (h₃₄ := by rintro (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩) <;> omega)
    (h₃₅ := by rintro (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩) <;> omega)
    (h₃₆ := by rintro (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩) <;> omega)
    (h₄₅ := by rintro (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩) <;> omega)
    (h₄₆ := by rintro (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩) <;> omega)
    (h₅₆ := by rintro (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩) <;> omega)]
  simp_rw [ite_nested_zero_int]
  have ht1 : (if ((0 < j.val ∧ j.val < n) ∨ n + 1 < j.val) ∧ i.val = j.val - 1
        then (-1 : ℤ) else 0) =
      (if i.val + 1 < n ∧ j.val = i.val + 1 then -1 else 0) +
      (if n + 1 ≤ i.val ∧ j.val = i.val + 1 then -1 else 0) := by
    rw [ite_add_ite_disj_int _ (by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; omega)]
    congr 1; apply propext
    constructor <;> [rintro ⟨⟨_, _⟩ | _, _⟩; rintro (⟨_, _⟩ | ⟨_, _⟩)] <;> omega
  have ht2 : (if (j.val + 1 < n ∨ (n + 1 ≤ j.val ∧ j.val + 1 < 2 * n)) ∧ i.val = j.val + 1
        then (-1 : ℤ) else 0) =
      (if j.val + 1 < n ∧ i.val = j.val + 1 then -1 else 0) +
      (if n + 1 ≤ j.val ∧ i.val = j.val + 1 then -1 else 0) := by
    rw [ite_add_ite_disj_int _ (by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; omega)]
    congr 1; apply propext
    have hi2n : i.val < 2 * n := i.isLt
    constructor <;> [rintro ⟨_ | ⟨_, _⟩, _⟩; rintro (⟨_, _⟩ | ⟨_, _⟩)] <;> omega
  have ht1_comb :
      (if i.val + 1 < n ∧ j.val = i.val + 1 then (-1 : ℤ) else 0) +
        (if j.val + 1 < n ∧ i.val = j.val + 1 then -1 else 0) =
      if (i.val + 1 < n ∧ j.val = i.val + 1) ∨
          (j.val + 1 < n ∧ i.val = j.val + 1) then -1 else 0 :=
    ite_add_ite_disj_int _ (by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; omega)
  have ht5_comb :
      (if n + 1 ≤ i.val ∧ j.val = i.val + 1 then (-1 : ℤ) else 0) +
        (if n + 1 ≤ j.val ∧ i.val = j.val + 1 then -1 else 0) =
      if (n + 1 ≤ i.val ∧ j.val = i.val + 1) ∨
          (n + 1 ≤ j.val ∧ i.val = j.val + 1) then -1 else 0 :=
    ite_add_ite_disj_int _ (by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; omega)
  have ht34 :
      (if j.val = n ∧ i.val = n - 2 then (-1 : ℤ) else 0) +
        (if j.val = n - 2 ∧ i.val = n then -1 else 0) =
      if (i.val = n - 2 ∧ j.val = n) ∨ (j.val = n - 2 ∧ i.val = n) then -1 else 0 := by
    rw [ite_add_ite_disj_int _ (by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; omega)]
    congr 1; exact propext (by tauto)
  have ht56 :
      (if j.val = n + 1 ∧ i.val = n - 1 then (-1 : ℤ) else 0) +
        (if j.val = n - 1 ∧ i.val = n + 1 then -1 else 0) =
      if (i.val = n - 1 ∧ j.val = n + 1) ∨ (j.val = n - 1 ∧ i.val = n + 1) then -1 else 0 := by
    rw [ite_add_ite_disj_int _ (by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; omega)]
    congr 1; exact propext (by tauto)
  have ht78 :
      (if j.val = n ∧ i.val = n + 1 then (1 : ℤ) else 0) +
        (if j.val = n + 1 ∧ i.val = n then 1 else 0) =
      if (i.val = n ∧ j.val = n + 1) ∨ (j.val = n ∧ i.val = n + 1) then 1 else 0 := by
    rw [ite_add_ite_disj_int _ (by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; omega)]
    congr 1; exact propext (by tauto)
  rw [ht1, ht2]
  linear_combination -(ht1_comb + ht5_comb + ht34 + ht56 + ht78)

private lemma typeDCarterMatrix_apply_eq_sum_ind (n : ℕ) (hn : 2 ≤ n) (i j : Fin (2 * n)) :
    (typeDCarterRoots n hn).carterMatrix (Fin.cast (typeDRank_eq n).symm i)
        (Fin.cast (typeDRank_eq n).symm j) =
      (if i = j then (2 : ℂ) else 0) +
      (if (0 < j.val ∧ j.val < n) ∨ n + 1 < j.val then
        if i.val = j.val - 1 then -1 else 0 else 0) +
      (if j.val + 1 < n ∨ (n + 1 ≤ j.val ∧ j.val + 1 < 2 * n) then
        if i.val = j.val + 1 then -1 else 0 else 0) +
      (if j.val = n then if i.val = n - 2 then -1 else 0 else 0) +
      (if j.val = n - 2 then if i.val = n then -1 else 0 else 0) +
      (if j.val = n + 1 then if i.val = n - 1 then -1 else 0 else 0) +
      (if j.val = n - 1 then if i.val = n + 1 then -1 else 0 else 0) +
      (if j.val = n then if i.val = n + 1 then 1 else 0 else 0) +
      (if j.val = n + 1 then if i.val = n then 1 else 0 else 0) := by
  rw [typeDCarterRoots_carterMatrix_apply]
  exact_mod_cast typeDCarterMatrix_int_sum_eq n hn i j

private lemma typeDCarterMatrix_vecMul_apply (n : ℕ) (hn : 2 ≤ n)
    (x : Fin (2 * n) → ℂ) (j : Fin (2 * n)) :
    ((fun k ↦ x (Fin.cast (typeDRank_eq n) k)) ᵥ* (typeDCarterRoots n hn).carterMatrix)
        (Fin.cast (typeDRank_eq n).symm j) =
      2 * x j -
        (if _ : (0 < j.val ∧ j.val < n) ∨ n + 1 < j.val then
          x ⟨j.val - 1, by omega⟩ else 0) -
        (if _ : j.val + 1 < n ∨ (n + 1 ≤ j.val ∧ j.val + 1 < 2 * n) then
          x ⟨j.val + 1, by omega⟩ else 0) -
        (if j.val = n then x ⟨n - 2, by omega⟩ else 0) -
        (if j.val = n - 2 then x ⟨n, by omega⟩ else 0) -
        (if j.val = n + 1 then x ⟨n - 1, by omega⟩ else 0) -
        (if j.val = n - 1 then x ⟨n + 1, by omega⟩ else 0) +
        (if j.val = n then x ⟨n + 1, by omega⟩ else 0) +
        (if j.val = n + 1 then x ⟨n, by omega⟩ else 0) := by
  simp only [Matrix.vecMul, dotProduct]
  let e : Fin (Module.finrank ℂ (Fin (DynkinType.D (2 * n)).rank → ℂ)) ≃ Fin (2 * n) :=
    (Fin.castOrderIso (typeDRank_eq n)).toEquiv
  rw [← Equiv.sum_comp e.symm]
  have hcast : ∀ i : Fin (2 * n),
      x (Fin.cast (typeDRank_eq n) (e.symm i)) *
          (typeDCarterRoots n hn).carterMatrix (e.symm i) (Fin.cast (typeDRank_eq n).symm j) =
        x i * (typeDCarterRoots n hn).carterMatrix (Fin.cast (typeDRank_eq n).symm i)
          (Fin.cast (typeDRank_eq n).symm j) := fun i ↦ by
    have h1 : Fin.cast (typeDRank_eq n) (e.symm i) = i := rfl
    have h2 : e.symm i = Fin.cast (typeDRank_eq n).symm i := rfl
    rw [h1, h2]
  simp_rw [hcast, typeDCarterMatrix_apply_eq_sum_ind n hn _ j, mul_add, Finset.sum_add_distrib]
  have hs0 : (∑ i : Fin (2 * n), x i * (if i = j then (2 : ℂ) else 0)) = 2 * x j := by
    have heq : ∀ i : Fin (2 * n), x i * (if i = j then (2 : ℂ) else 0) =
        if i = j then 2 * x i else 0 := fun i ↦ by split_ifs <;> ring
    simp_rw [heq]
    simp
  have hs1 := sum_mul_ite_val ((0 < j.val ∧ j.val < n) ∨ n + 1 < j.val) (j.val - 1)
    (fun _ ↦ by omega) (-1) x
  have hs2 := sum_mul_ite_val (j.val + 1 < n ∨ (n + 1 ≤ j.val ∧ j.val + 1 < 2 * n)) (j.val + 1)
    (fun h ↦ by rcases h with h | h <;> omega) (-1) x
  have hs3 := sum_mul_ite_val (j.val = n) (n - 2) (fun _ ↦ by omega) (-1) x
  have hs4 := sum_mul_ite_val (j.val = n - 2) n (fun _ ↦ by omega) (-1) x
  have hs5 := sum_mul_ite_val (j.val = n + 1) (n - 1) (fun _ ↦ by omega) (-1) x
  have hs6 := sum_mul_ite_val (j.val = n - 1) (n + 1) (fun _ ↦ by omega) (-1) x
  have hs7 := sum_mul_ite_val (j.val = n) (n + 1) (fun _ ↦ by omega) 1 x
  have hs8 := sum_mul_ite_val (j.val = n + 1) n (fun _ ↦ by omega) 1 x
  have neg_dite_zero : ∀ (P : Prop) [Decidable P] (a : P → ℂ),
      -(if h : P then a h else 0) = if h : P then -(a h) else 0 := fun P _ a ↦ by
    by_cases h : P <;> simp [h]
  have neg_ite_zero : ∀ (P : Prop) [Decidable P] (a : ℂ),
      -(if P then a else 0) = if P then -a else 0 := fun P _ a ↦ by
    by_cases h : P <;> simp [h]
  rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  simp only [neg_one_mul, one_mul, sub_eq_add_neg, neg_dite_zero, neg_ite_zero, dite_eq_ite]
  rfl

private lemma ofReal_sin_eq {a b : ℝ} (h : a = b) :
    (Real.sin a : ℂ) = (Real.sin b : ℂ) :=
  congrArg (fun r : ℝ ↦ (Real.sin r : ℂ)) h

private lemma typeDV1_apply_cast (n : ℕ) (hn : 2 ≤ n) (j : Fin (2 * n)) :
    typeDV1 n j =
      if j.val < n then (Real.sin ((j.val + 1 : ℝ) * Real.pi / (2 * n)) : ℂ)
      else if j.val = n then 0
      else (Real.sin ((2 * n - j.val : ℝ) * Real.pi / (2 * n)) : ℂ) := by
  dsimp only [typeDV1]
  by_cases hj1 : j.val < n - 1
  · simp [hj1, show j.val < n by omega]
  · simp only [hj1, ↓reduceIte]
    by_cases hj2 : j.val = n - 1
    · simp only [hj2, ↓reduceIte, show n - 1 < n by omega]
      have h1 : (1 : ℂ) = (Real.sin ((n : ℝ) * Real.pi / (2 * n)) : ℂ) := by
        rw [sin_n_eq_one n hn, Complex.ofReal_one]
      rw [h1]
      exact ofReal_sin_eq (by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring)
    · simp [hj2, show ¬ j.val < n by omega]

private lemma typeDV1_vecMul_apply (n : ℕ) (hn : 2 ≤ n) (j : Fin (2 * n)) :
    ((fun k ↦ typeDV1 n (Fin.cast (typeDRank_eq n) k)) ᵥ* (typeDCarterRoots n hn).carterMatrix)
        (Fin.cast (typeDRank_eq n).symm j) =
      (2 - 2 * (Real.cos (Real.pi / (2 * n)) : ℂ)) * typeDV1 n j := by
  rw [typeDCarterMatrix_vecMul_apply]
  set α : ℝ := Real.pi / (2 * n)
  have htrig : ∀ k : ℝ,
      2 * (Real.sin (k * α) : ℂ) -
          ((Real.sin ((k - 1) * α) : ℂ) + (Real.sin ((k + 1) * α) : ℂ)) =
        (2 - 2 * (Real.cos α : ℂ)) * (Real.sin (k * α) : ℂ) := fun k ↦ by
    exact_mod_cast (by
      linear_combination -sin_add_sin_prev_next k α :
        2 * Real.sin (k * α) - (Real.sin ((k - 1) * α) + Real.sin ((k + 1) * α)) =
          (2 - 2 * Real.cos α) * Real.sin (k * α))
  have hv1_n2 : typeDV1 n ⟨n - 2, by omega⟩ = (Real.cos α : ℂ) := by
    rw [typeDV1_apply_cast n hn]
    simp only [show (⟨n - 2, by omega⟩ : Fin (2 * n)).val < n by dsimp; omega, ↓reduceIte]
    rw [← sin_n_sub_one_eq_cos n hn]
    exact ofReal_sin_eq (by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num; ring)
  have hv1_np1 : typeDV1 n ⟨n + 1, by omega⟩ = (Real.cos α : ℂ) := by
    rw [typeDV1_apply_cast n hn]
    simp only [show ¬ (⟨n + 1, by omega⟩ : Fin (2 * n)).val < n by dsimp; omega,
      show (⟨n + 1, by omega⟩ : Fin (2 * n)).val ≠ n by dsimp; omega, ↓reduceIte]
    rw [← sin_n_sub_one_eq_cos n hn]
    exact ofReal_sin_eq (by rw [Nat.cast_sub (by omega)]; push_cast; ring)
  by_cases hj_lt : j.val < n - 1
  · have hprev : (if h : (0 < j.val ∧ j.val < n) ∨ n + 1 < j.val then
          typeDV1 n ⟨j.val - 1, by omega⟩ else 0) =
        (Real.sin (((j.val + 1 : ℝ) - 1) * α) : ℂ) := by
      by_cases hj0 : j.val = 0
      · simp [hj0]
      · have hc : (0 < j.val ∧ j.val < n) ∨ n + 1 < j.val := Or.inl ⟨by omega, by omega⟩
        simp only [hc, ↓reduceDIte, typeDV1_apply_cast n hn,
          show (⟨j.val - 1, by omega⟩ : Fin (2 * n)).val < n by dsimp; omega, ↓reduceIte]
        exact ofReal_sin_eq (by rw [Nat.cast_sub (by omega), Nat.cast_one]; dsimp [α]; ring)
    have hc2 : j.val + 1 < n ∨ (n + 1 ≤ j.val ∧ j.val + 1 < 2 * n) := Or.inl (by omega)
    have hnext : typeDV1 n ⟨j.val + 1, by omega⟩ =
        (Real.sin (((j.val + 1 : ℝ) + 1) * α) : ℂ) := by
      rw [typeDV1_apply_cast n hn]
      simp only [show (⟨j.val + 1, by omega⟩ : Fin (2 * n)).val < n by dsimp; omega, ↓reduceIte]
      exact ofReal_sin_eq (by dsimp [α]; push_cast; ring)
    have hcur : typeDV1 n j = (Real.sin ((j.val + 1 : ℝ) * α) : ℂ) := by
      rw [typeDV1_apply_cast n hn]
      simp only [show j.val < n by omega, ↓reduceIte]
      exact ofReal_sin_eq (by dsimp [α]; ring)
    simp only [hc2, ↓reduceDIte, show j.val ≠ n by omega, show j.val ≠ n + 1 by omega,
      show j.val ≠ n - 1 by omega, ↓reduceIte]
    rw [hprev, hnext, hcur]
    have hm2 : (if j.val = n - 2 then typeDV1 n ⟨n, by omega⟩ else 0) = 0 := by
      split_ifs <;> [exact typeDV1_n n hn; rfl]
    rw [hm2]
    linear_combination htrig (j.val + 1 : ℝ)
  · by_cases hjn1 : j.val = n - 1
    · have hc1 : (0 < j.val ∧ j.val < n) ∨ n + 1 < j.val := Or.inl ⟨by omega, by omega⟩
      have hc2 : ¬ (j.val + 1 < n ∨ (n + 1 ≤ j.val ∧ j.val + 1 < 2 * n)) := by omega
      simp only [hc1, hc2, ↓reduceDIte]
      simp only [hjn1, show n - 1 ≠ n by omega, show n - 1 ≠ n + 1 by omega,
        show n - 1 ≠ n - 2 by omega, ↓reduceIte]
      have hjm1 : (⟨n - 1 - 1, by omega⟩ : Fin (2 * n)) = ⟨n - 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hvj : typeDV1 n j = 1 := by
        rw [show j = ⟨n - 1, by omega⟩ from Fin.ext hjn1, typeDV1_n_sub_one n hn]
      rw [hjm1, hvj, hv1_n2, hv1_np1]
      ring
    · by_cases hjn : j.val = n
      · have hc1 : ¬ ((0 < j.val ∧ j.val < n) ∨ n + 1 < j.val) := by omega
        have hc2 : ¬ (j.val + 1 < n ∨ (n + 1 ≤ j.val ∧ j.val + 1 < 2 * n)) := by omega
        simp only [hc1, hc2, ↓reduceDIte]
        simp only [hjn, show n ≠ n - 2 by omega, show n ≠ n + 1 by omega,
          show n ≠ n - 1 by omega, ↓reduceIte]
        have hvj : typeDV1 n j = 0 := by
          rw [show j = ⟨n, by omega⟩ from Fin.ext hjn, typeDV1_n n hn]
        rw [hvj, hv1_n2, hv1_np1]
        ring
      · by_cases hjnp : j.val = n + 1
        · have hc1 : ¬ ((0 < j.val ∧ j.val < n) ∨ n + 1 < j.val) := by omega
          simp only [hc1, ↓reduceDIte]
          simp only [hjnp, show n + 1 ≠ n by omega, show n + 1 ≠ n - 2 by omega,
            show n + 1 ≠ n - 1 by omega, ↓reduceIte]
          have hcur : typeDV1 n j = (Real.sin ((n - 1 : ℝ) * α) : ℂ) := by
            rw [show j = ⟨n + 1, by omega⟩ from Fin.ext hjnp, hv1_np1,
              ← sin_n_sub_one_eq_cos n hn]
            exact ofReal_sin_eq (by rw [Nat.cast_sub (by omega), Nat.cast_one]; dsimp [α]; ring)
          have hn_sin : (1 : ℂ) = (Real.sin (((n - 1 : ℝ) + 1) * α) : ℂ) := by
            have h1 : (1 : ℂ) = (Real.sin ((n : ℝ) * Real.pi / (2 * n)) : ℂ) := by
              rw [sin_n_eq_one n hn, Complex.ofReal_one]
            rw [h1]
            exact ofReal_sin_eq (by dsimp [α]; ring)
          have hnext : (if h : n + 1 + 1 < n ∨ (n + 1 ≤ n + 1 ∧ n + 1 + 1 < 2 * n) then
                typeDV1 n ⟨n + 1 + 1, by omega⟩ else 0) =
              (Real.sin (((n - 1 : ℝ) - 1) * α) : ℂ) := by
            by_cases hn2 : n = 2
            · subst hn2
              have hc2 : ¬ (2 + 1 + 1 < 2 ∨ (2 + 1 ≤ 2 + 1 ∧ 2 + 1 + 1 < 2 * 2)) := by omega
              simp only [hc2, ↓reduceDIte]
              have hz : ((((2 : ℕ) : ℝ) - 1 - 1) * α) = 0 := by norm_num
              rw [hz, Real.sin_zero, Complex.ofReal_zero]
            · have hc2 : n + 1 + 1 < n ∨ (n + 1 ≤ n + 1 ∧ n + 1 + 1 < 2 * n) :=
                Or.inr ⟨le_rfl, by omega⟩
              simp only [hc2, ↓reduceDIte, typeDV1_apply_cast n hn]
              simp only [show ¬ (⟨n + 1 + 1, by omega⟩ : Fin (2 * n)).val < n by dsimp; omega,
                show (⟨n + 1 + 1, by omega⟩ : Fin (2 * n)).val ≠ n by dsimp; omega, ↓reduceIte]
              exact ofReal_sin_eq (by dsimp [α]; push_cast; ring)
          rw [typeDV1_n_sub_one n hn, typeDV1_n n hn, hnext, hcur, hn_sin]
          linear_combination htrig (n - 1 : ℝ)
        · have hgt : n + 1 < j.val := by omega
          have hc1 : (0 < j.val ∧ j.val < n) ∨ n + 1 < j.val := Or.inr hgt
          simp only [hc1, ↓reduceDIte]
          simp only [show j.val ≠ n by omega, show j.val ≠ n - 2 by omega,
            show j.val ≠ n + 1 by omega, show j.val ≠ n - 1 by omega, ↓reduceIte]
          have hcur : typeDV1 n j = (Real.sin ((2 * n - j.val : ℝ) * α) : ℂ) := by
            rw [typeDV1_apply_cast n hn]
            simp only [show ¬ j.val < n by omega, show j.val ≠ n by omega, ↓reduceIte]
            exact ofReal_sin_eq (by dsimp [α]; ring)
          have hprev : typeDV1 n ⟨j.val - 1, by omega⟩ =
              (Real.sin (((2 * n - j.val : ℝ) + 1) * α) : ℂ) := by
            rw [typeDV1_apply_cast n hn]
            simp only [show ¬ (⟨j.val - 1, by omega⟩ : Fin (2 * n)).val < n by dsimp; omega,
              show (⟨j.val - 1, by omega⟩ : Fin (2 * n)).val ≠ n by dsimp; omega, ↓reduceIte]
            exact ofReal_sin_eq (by rw [Nat.cast_sub (by omega), Nat.cast_one]; dsimp [α]; ring)
          have hnext : (if h : j.val + 1 < n ∨ (n + 1 ≤ j.val ∧ j.val + 1 < 2 * n) then
                typeDV1 n ⟨j.val + 1, by omega⟩ else 0) =
              (Real.sin (((2 * n - j.val : ℝ) - 1) * α) : ℂ) := by
            by_cases hlast : j.val + 1 < 2 * n
            · have hc2 : j.val + 1 < n ∨ (n + 1 ≤ j.val ∧ j.val + 1 < 2 * n) :=
                Or.inr ⟨by omega, hlast⟩
              simp only [hc2, ↓reduceDIte, typeDV1_apply_cast n hn]
              simp only [show ¬ (⟨j.val + 1, by omega⟩ : Fin (2 * n)).val < n by dsimp; omega,
                show (⟨j.val + 1, by omega⟩ : Fin (2 * n)).val ≠ n by dsimp; omega, ↓reduceIte]
              exact ofReal_sin_eq (by dsimp [α]; push_cast; ring)
            · have hc2 : ¬ (j.val + 1 < n ∨ (n + 1 ≤ j.val ∧ j.val + 1 < 2 * n)) := by omega
              have hzero : (2 * (n : ℝ) - j.val - 1) = 0 := by
                have h2n : j.val + 1 = 2 * n := by omega
                have := congrArg (fun m : ℕ ↦ (m : ℝ)) h2n
                push_cast at this; linarith
              simp only [hc2, ↓reduceDIte]
              rw [hzero, zero_mul, Real.sin_zero, Complex.ofReal_zero]
          rw [hcur, hprev, hnext]
          linear_combination htrig (2 * n - j.val : ℝ)

/-- `typeDV1` is a left `(2 - 2\cos(\pi / (2n)))`-eigenvector of the Carter matrix $K$. -/
theorem typeDV1_vecMul (n : ℕ) (hn : 2 ≤ n) :
    (fun k ↦ typeDV1 n (Fin.cast (typeDRank_eq n) k)) ᵥ* (typeDCarterRoots n hn).carterMatrix =
      (2 - 2 * (Real.cos (Real.pi / (2 * n)) : ℂ)) •
        (fun k ↦ typeDV1 n (Fin.cast (typeDRank_eq n) k)) := by
  ext k
  have h := typeDV1_vecMul_apply n hn (Fin.cast (typeDRank_eq n) k)
  rw [Fin.cast_cast, Fin.cast_eq_self] at h
  exact h

private lemma typeDV2_vecMul_apply (n : ℕ) (hn : 2 ≤ n) (j : Fin (2 * n)) :
    ((fun k ↦ typeDV2 n (Fin.cast (typeDRank_eq n) k)) ᵥ* (typeDCarterRoots n hn).carterMatrix)
        (Fin.cast (typeDRank_eq n).symm j) =
      (2 - 2 * (Real.cos (Real.pi / (2 * n)) : ℂ)) * typeDV2 n j := by
  rw [typeDCarterMatrix_vecMul_apply]
  set α : ℝ := Real.pi / (2 * n)
  have htrig : ∀ k : ℝ,
      2 * (Real.sin (k * α) : ℂ) -
          ((Real.sin ((k - 1) * α) : ℂ) + (Real.sin ((k + 1) * α) : ℂ)) =
        (2 - 2 * (Real.cos α : ℂ)) * (Real.sin (k * α) : ℂ) := fun k ↦ by
    exact_mod_cast (by
      linear_combination -sin_add_sin_prev_next k α :
        2 * Real.sin (k * α) - (Real.sin ((k - 1) * α) + Real.sin ((k + 1) * α)) =
          (2 - 2 * Real.cos α) * Real.sin (k * α))
  have hv2_n2 : typeDV2 n ⟨n - 2, by omega⟩ = (Real.cos α : ℂ) := by
    rw [typeDV2_lt n (by omega), ← sin_n_sub_one_eq_cos n hn]
    exact ofReal_sin_eq (by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num; ring)
  have hv2_ge : ∀ m : Fin (2 * n), n < m.val → typeDV2 n m = 0 := fun ⟨_, hm2⟩ hm ↦
    typeDV2_gt n hm hm2
  by_cases hj_lt : j.val < n - 1
  · have hprev : (if h : (0 < j.val ∧ j.val < n) ∨ n + 1 < j.val then
          typeDV2 n ⟨j.val - 1, by omega⟩ else 0) =
        (Real.sin (((j.val + 1 : ℝ) - 1) * α) : ℂ) := by
      by_cases hj0 : j.val = 0
      · simp [hj0]
      · have hc : (0 < j.val ∧ j.val < n) ∨ n + 1 < j.val := Or.inl ⟨by omega, by omega⟩
        simp only [hc, ↓reduceDIte, typeDV2_lt n (by omega : j.val - 1 < n - 1)]
        exact ofReal_sin_eq (by rw [Nat.cast_sub (by omega), Nat.cast_one]; dsimp [α]; ring)
    have hc2 : j.val + 1 < n ∨ (n + 1 ≤ j.val ∧ j.val + 1 < 2 * n) := Or.inl (by omega)
    have hcur : typeDV2 n j = (Real.sin ((j.val + 1 : ℝ) * α) : ℂ) := by
      have hje : j = ⟨j.val, j.isLt⟩ := rfl
      rw [hje, typeDV2_lt n hj_lt]
      exact ofReal_sin_eq (by dsimp [α]; ring)
    have hnext_sum : typeDV2 n ⟨j.val + 1, by omega⟩ +
          (if j.val = n - 2 then typeDV2 n ⟨n, by omega⟩ else 0) =
        (Real.sin (((j.val + 1 : ℝ) + 1) * α) : ℂ) := by
      by_cases hjm2 : j.val = n - 2
      · have h1 : (⟨j.val + 1, by omega⟩ : Fin (2 * n)) = ⟨n - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h1, typeDV2_n_sub_one n hn]
        simp only [hjm2, ↓reduceIte]
        rw [typeDV2_n n hn]
        have hsin1 : (1 / 2 : ℂ) + 1 / 2 = (Real.sin ((n : ℝ) * Real.pi / (2 * n)) : ℂ) := by
          rw [sin_n_eq_one n hn, Complex.ofReal_one]; norm_num
        rw [hsin1]
        exact ofReal_sin_eq (by rw [Nat.cast_sub (by omega)]; dsimp [α]; ring)
      · simp only [hjm2, ↓reduceIte, add_zero, typeDV2_lt n (by omega : j.val + 1 < n - 1)]
        exact ofReal_sin_eq (by dsimp [α]; push_cast; ring)
    simp only [hc2, ↓reduceDIte, show j.val ≠ n by omega, show j.val ≠ n + 1 by omega,
      show j.val ≠ n - 1 by omega, ↓reduceIte]
    rw [hprev, hcur]
    linear_combination htrig (j.val + 1 : ℝ) - hnext_sum
  · by_cases hjn1 : j.val = n - 1
    · have hc1 : (0 < j.val ∧ j.val < n) ∨ n + 1 < j.val := Or.inl ⟨by omega, by omega⟩
      have hc2 : ¬ (j.val + 1 < n ∨ (n + 1 ≤ j.val ∧ j.val + 1 < 2 * n)) := by omega
      simp only [hc1, hc2, ↓reduceDIte]
      simp only [hjn1, show n - 1 ≠ n by omega, show n - 1 ≠ n + 1 by omega,
        show n - 1 ≠ n - 2 by omega, ↓reduceIte]
      have hjm1 : (⟨n - 1 - 1, by omega⟩ : Fin (2 * n)) = ⟨n - 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hvj : typeDV2 n j = (1 / 2 : ℂ) := by
        rw [show j = ⟨n - 1, by omega⟩ from Fin.ext hjn1, typeDV2_n_sub_one n hn]
      rw [hjm1, hvj, hv2_n2, hv2_ge ⟨n + 1, by omega⟩ (by dsimp; omega)]
      ring
    · by_cases hjn : j.val = n
      · have hc1 : ¬ ((0 < j.val ∧ j.val < n) ∨ n + 1 < j.val) := by omega
        have hc2 : ¬ (j.val + 1 < n ∨ (n + 1 ≤ j.val ∧ j.val + 1 < 2 * n)) := by omega
        simp only [hc1, hc2, ↓reduceDIte]
        simp only [hjn, show n ≠ n - 2 by omega, show n ≠ n + 1 by omega,
          show n ≠ n - 1 by omega, ↓reduceIte]
        have hvj : typeDV2 n j = (1 / 2 : ℂ) := by
          rw [show j = ⟨n, by omega⟩ from Fin.ext hjn, typeDV2_n n hn]
        rw [hvj, hv2_n2, hv2_ge ⟨n + 1, by omega⟩ (by dsimp; omega)]
        ring
      · by_cases hjnp : j.val = n + 1
        · have hc1 : ¬ ((0 < j.val ∧ j.val < n) ∨ n + 1 < j.val) := by omega
          simp only [hc1, ↓reduceDIte]
          simp only [hjnp, show n + 1 ≠ n by omega, show n + 1 ≠ n - 2 by omega,
            show n + 1 ≠ n - 1 by omega, ↓reduceIte]
          rw [hv2_ge j (by omega), typeDV2_n_sub_one n hn, typeDV2_n n hn]
          split_ifs with h
          · rw [hv2_ge ⟨n + 1 + 1, by omega⟩ (by dsimp; omega)]; ring
          · ring
        · have hgt : n + 1 < j.val := by omega
          have hc1 : (0 < j.val ∧ j.val < n) ∨ n + 1 < j.val := Or.inr hgt
          simp only [hc1, ↓reduceDIte]
          simp only [show j.val ≠ n by omega, show j.val ≠ n - 2 by omega,
            show j.val ≠ n + 1 by omega, show j.val ≠ n - 1 by omega, ↓reduceIte]
          rw [hv2_ge j (by omega), hv2_ge ⟨j.val - 1, by omega⟩ (by dsimp; omega)]
          split_ifs with h
          · rw [hv2_ge ⟨j.val + 1, by omega⟩ (by dsimp; omega)]; ring
          · ring

/-- `typeDV2` is a left `(2 - 2\cos(\pi / (2n)))`-eigenvector of the Carter matrix $K$. -/
theorem typeDV2_vecMul (n : ℕ) (hn : 2 ≤ n) :
    (fun k ↦ typeDV2 n (Fin.cast (typeDRank_eq n) k)) ᵥ* (typeDCarterRoots n hn).carterMatrix =
      (2 - 2 * (Real.cos (Real.pi / (2 * n)) : ℂ)) •
        (fun k ↦ typeDV2 n (Fin.cast (typeDRank_eq n) k)) := by
  ext k
  have h := typeDV2_vecMul_apply n hn (Fin.cast (typeDRank_eq n) k)
  rw [Fin.cast_cast, Fin.cast_eq_self] at h
  exact h

private lemma typeDCarter_eigenvector_eq_zero_of_mid (n : ℕ) (hn : 2 ≤ n)
    {y : Fin (2 * n) → ℂ} {μ : ℂ}
    (hy : ∀ j : Fin (2 * n),
      ((fun k ↦ y (Fin.cast (typeDRank_eq n) k)) ᵥ* (typeDCarterRoots n hn).carterMatrix)
        (Fin.cast (typeDRank_eq n).symm j) = μ * y j)
    (hyn1 : y ⟨n - 1, by omega⟩ = 0) (hyn : y ⟨n, by omega⟩ = 0) :
    ∀ j : Fin (2 * n), y j = 0 := by
  have hy_n1 := hy ⟨n - 1, by omega⟩
  rw [typeDCarterMatrix_vecMul_apply] at hy_n1
  have hc1_n1 : (0 < n - 1 ∧ n - 1 < n) ∨ n + 1 < n - 1 := Or.inl ⟨by omega, by omega⟩
  have hc2_n1 : ¬ (n - 1 + 1 < n ∨ (n + 1 ≤ n - 1 ∧ n - 1 + 1 < 2 * n)) := by omega
  simp only [hc1_n1, hc2_n1, ↓reduceDIte, show n - 1 ≠ n by omega, show n - 1 ≠ n - 2 by omega,
    show n - 1 ≠ n + 1 by omega, ↓reduceIte, hyn1, mul_zero, zero_sub] at hy_n1
  have hsub_n1 : (⟨n - 1 - 1, by omega⟩ : Fin (2 * n)) = ⟨n - 2, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hsub_n1] at hy_n1
  have hy_n := hy ⟨n, by omega⟩
  rw [typeDCarterMatrix_vecMul_apply] at hy_n
  have hc1_n : ¬ ((0 < n ∧ n < n) ∨ n + 1 < n) := by omega
  have hc2_n : ¬ (n + 1 < n ∨ (n + 1 ≤ n ∧ n + 1 < 2 * n)) := by omega
  simp only [hc1_n, hc2_n, ↓reduceDIte, show n ≠ n - 2 by omega, show n ≠ n + 1 by omega,
    show n ≠ n - 1 by omega, ↓reduceIte, hyn, mul_zero, zero_sub] at hy_n
  have hyn2 : y ⟨n - 2, by omega⟩ = 0 := by linear_combination -(hy_n1 + hy_n) / 2
  have hynp1 : y ⟨n + 1, by omega⟩ = 0 := by linear_combination (hy_n - hy_n1) / 2
  have hdown : ∀ m : ℕ, m ≤ n - 1 → y ⟨n - 1 - m, by omega⟩ = 0 := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases m with _ | _ | m'
      · simpa using hyn1
      · simpa [show n - 1 - 1 = n - 2 by omega] using hyn2
      · have hprev1 : y ⟨n - 1 - m', by omega⟩ = 0 := ih m' (by omega) (by omega)
        have hprev2 : y ⟨n - 1 - (m' + 1), by omega⟩ = 0 := ih (m' + 1) (by omega) (by omega)
        let k : ℕ := n - 2 - m'
        have hk_lt : k < n - 1 := by omega
        have hk_pos : 0 < k := by omega
        have hy_k := hy ⟨k, by omega⟩
        rw [typeDCarterMatrix_vecMul_apply] at hy_k
        have hc1_k : (0 < k ∧ k < n) ∨ n + 1 < k := Or.inl ⟨hk_pos, by omega⟩
        have hc2_k : k + 1 < n ∨ (n + 1 ≤ k ∧ k + 1 < 2 * n) := Or.inl (by omega)
        simp only [hc1_k, hc2_k, ↓reduceDIte, show k ≠ n by omega, show k ≠ n + 1 by omega,
          show k ≠ n - 1 by omega, ↓reduceIte] at hy_k
        have hyk : y ⟨k, by omega⟩ = 0 := by
          rw [show (⟨k, by omega⟩ : Fin (2 * n)) = ⟨n - 1 - (m' + 1), by omega⟩ from
            Fin.ext (by dsimp [k]; omega)]
          exact hprev2
        have hykp1 : y ⟨k + 1, by omega⟩ = 0 := by
          rw [show (⟨k + 1, by omega⟩ : Fin (2 * n)) = ⟨n - 1 - m', by omega⟩ from
            Fin.ext (by dsimp [k]; omega)]
          exact hprev1
        have hykm1 : y ⟨k - 1, by omega⟩ = y ⟨n - 1 - (m' + 1 + 1), by omega⟩ :=
          congrArg y (Fin.ext (by dsimp [k]; omega))
        have hmid_zero : (if k = n - 2 then y ⟨n, by omega⟩ else 0) = 0 := by
          split_ifs <;> [exact hyn; rfl]
        rw [hyk, hykp1, hykm1, hmid_zero] at hy_k
        linear_combination -hy_k
  have hup : ∀ d : ℕ, ∀ (hd : n + d < 2 * n), y ⟨n + d, hd⟩ = 0 := by
    intro d hd
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      rcases d with _ | _ | d'
      · have h0 : (⟨n + 0, hd⟩ : Fin (2 * n)) = ⟨n, by omega⟩ := Fin.ext rfl
        rw [h0]; exact hyn
      · have h1 : (⟨n + 1, hd⟩ : Fin (2 * n)) = ⟨n + 1, by omega⟩ := Fin.ext rfl
        rw [h1]; exact hynp1
      · have hprev1 : y ⟨n + d', by omega⟩ = 0 := ih d' (by omega) (by omega)
        have hprev2 : y ⟨n + (d' + 1), by omega⟩ = 0 := ih (d' + 1) (by omega) (by omega)
        let m : ℕ := n + d' + 1
        have hm_ge : n + 1 ≤ m := by omega
        have hy_m := hy ⟨m, by omega⟩
        rw [typeDCarterMatrix_vecMul_apply] at hy_m
        have hc2_m : m + 1 < n ∨ (n + 1 ≤ m ∧ m + 1 < 2 * n) := Or.inr ⟨hm_ge, by omega⟩
        simp only [hc2_m, ↓reduceDIte, show m ≠ n by omega, show m ≠ n - 2 by omega,
          show m ≠ n - 1 by omega, ↓reduceIte] at hy_m
        have hym : y ⟨m, by omega⟩ = 0 := by
          rw [show (⟨m, by omega⟩ : Fin (2 * n)) = ⟨n + (d' + 1), by omega⟩ from
            Fin.ext (by dsimp [m]; omega)]
          exact hprev2
        have hymp1 : y ⟨m + 1, by omega⟩ = y ⟨n + (d' + 1 + 1), hd⟩ :=
          congrArg y (Fin.ext (by dsimp [m]; omega))
        rw [hym, hymp1] at hy_m
        by_cases hd0 : d' = 0
        · subst hd0
          have hc1_m : ¬ ((0 < m ∧ m < n) ∨ n + 1 < m) := by dsimp [m]; omega
          have hm_np1 : m = n + 1 := rfl
          simp only [hc1_m, ↓reduceDIte] at hy_m
          simp only [hm_np1, ↓reduceIte, hyn1, hyn] at hy_m
          linear_combination -hy_m
        · have hc1_m : (0 < m ∧ m < n) ∨ n + 1 < m := Or.inr (by dsimp [m]; omega)
          have hm_ne : m ≠ n + 1 := by dsimp [m]; omega
          have hymm1 : y ⟨m - 1, by omega⟩ = 0 := by
            rw [show (⟨m - 1, by omega⟩ : Fin (2 * n)) = ⟨n + d', by omega⟩ from
              Fin.ext (by dsimp [m])]
            exact hprev1
          simp only [hc1_m, ↓reduceDIte] at hy_m
          simp only [hm_ne, ↓reduceIte] at hy_m
          rw [hymm1] at hy_m
          linear_combination -hy_m
  intro j
  by_cases hj : j.val < n
  · have := hdown (n - 1 - j.val) (by omega)
    have hidx : (⟨n - 1 - (n - 1 - j.val), by omega⟩ : Fin (2 * n)) = j :=
      Fin.ext (by dsimp; omega)
    rwa [hidx] at this
  · have := hup (j.val - n) (by omega)
    have hidx : (⟨n + (j.val - n), by omega⟩ : Fin (2 * n)) = j := Fin.ext (by dsimp; omega)
    rwa [hidx] at this

/-- Explicit 2-element basis `![v₁, v₂]` of the `(2 - 2\cos(\pi / (2n)))`-eigenspace of
`(typeDCarterRoots n hn).carterMatrixᵀ` (`JPA-Toda-mathematics-revised.tex:468-481`). -/
noncomputable def typeDKBasis (n : ℕ) (hn : 2 ≤ n) :
    Module.Basis (Fin 2) ℂ
      (Module.End.eigenspace ((typeDCarterRoots n hn).carterMatrixᵀ.toLin')
        (2 - 2 * (Real.cos ((Real.pi / n) / 2) : ℂ))) :=
  let hpi : (Real.pi / n) / 2 = Real.pi / (2 * n) := by ring
  let V := Module.End.eigenspace ((typeDCarterRoots n hn).carterMatrixᵀ.toLin')
    (2 - 2 * (Real.cos ((Real.pi / n) / 2) : ℂ))
  let v₁ : V :=
    ⟨fun k ↦ typeDV1 n (Fin.cast (typeDRank_eq n) k), by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, Matrix.mulVec_transpose, hpi]
      exact typeDV1_vecMul n hn⟩
  let v₂ : V :=
    ⟨fun k ↦ typeDV2 n (Fin.cast (typeDRank_eq n) k), by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, Matrix.mulVec_transpose, hpi]
      exact typeDV2_vecMul n hn⟩
  Module.Basis.mk (v := ![v₁, v₂])
    (Fintype.linearIndependent_iff.mpr fun c hc ↦ by
      have hvec : c 0 • v₁.1 + c 1 • v₂.1 = 0 := by
        have hv := congrArg Subtype.val hc
        rwa [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Submodule.coe_add, SetLike.val_smul, SetLike.val_smul] at hv
      have hn1 := congrFun hvec (Fin.cast (typeDRank_eq n).symm ⟨n - 1, by omega⟩)
      have hn0 := congrFun hvec (Fin.cast (typeDRank_eq n).symm ⟨n, by omega⟩)
      simp only [v₁, v₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.cast_cast,
        Fin.cast_eq_self] at hn1 hn0
      rw [typeDV1_n_sub_one n hn, typeDV2_n_sub_one n hn] at hn1
      rw [typeDV1_n n hn, typeDV2_n n hn] at hn0
      have hc1 : c 1 = 0 := by linear_combination 2 * hn0
      have hc0 : c 0 = 0 := by linear_combination hn1 - hn0
      intro i; fin_cases i <;> [exact hc0; exact hc1])
    (by
      intro x _
      let x0 : Fin (2 * n) → ℂ := fun j ↦ x.1 (Fin.cast (typeDRank_eq n).symm j)
      let b : ℂ := 2 * x0 ⟨n, by omega⟩
      let a : ℂ := x0 ⟨n - 1, by omega⟩ - x0 ⟨n, by omega⟩
      let y : V := x - a • v₁ - b • v₂
      have hy_eig : (y.1 ᵥ* (typeDCarterRoots n hn).carterMatrix) =
          (2 - 2 * (Real.cos ((Real.pi / n) / 2) : ℂ)) • y.1 := by
        have hy2 := y.2
        rwa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, Matrix.mulVec_transpose] at hy2
      let y0 : Fin (2 * n) → ℂ := fun j ↦ y.1 (Fin.cast (typeDRank_eq n).symm j)
      have hy_val : y.1 = x.1 - a • v₁.1 - b • v₂.1 := rfl
      have hy0_apply : ∀ j : Fin (2 * n), y0 j = y.1 (Fin.cast (typeDRank_eq n).symm j) :=
        fun _ ↦ rfl
      have hx0_apply : ∀ j : Fin (2 * n), x0 j = x.1 (Fin.cast (typeDRank_eq n).symm j) :=
        fun _ ↦ rfl
      have hv1_apply : ∀ j : Fin (2 * n),
          v₁.1 (Fin.cast (typeDRank_eq n).symm j) = typeDV1 n j := fun j ↦ by
        change typeDV1 n (Fin.cast (typeDRank_eq n) (Fin.cast (typeDRank_eq n).symm j)) = _
        rw [Fin.cast_cast, Fin.cast_eq_self]
      have hv2_apply : ∀ j : Fin (2 * n),
          v₂.1 (Fin.cast (typeDRank_eq n).symm j) = typeDV2 n j := fun j ↦ by
        change typeDV2 n (Fin.cast (typeDRank_eq n) (Fin.cast (typeDRank_eq n).symm j)) = _
        rw [Fin.cast_cast, Fin.cast_eq_self]
      have hy_cast : y.1 = fun k ↦ y0 (Fin.cast (typeDRank_eq n) k) := by
        ext k
        rw [hy0_apply, Fin.cast_cast, Fin.cast_eq_self]
      have hyn1 : y0 ⟨n - 1, by omega⟩ = 0 := by
        rw [hy0_apply, hy_val, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul, hv1_apply, hv2_apply, typeDV1_n_sub_one n hn,
          typeDV2_n_sub_one n hn, ← hx0_apply]
        change x0 ⟨n - 1, _⟩ - (x0 ⟨n - 1, _⟩ - x0 ⟨n, _⟩) * 1 - 2 * x0 ⟨n, _⟩ * (1 / 2) = 0
        ring
      have hyn : y0 ⟨n, by omega⟩ = 0 := by
        rw [hy0_apply, hy_val, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul, hv1_apply, hv2_apply, typeDV1_n n hn,
          typeDV2_n n hn, ← hx0_apply]
        change x0 ⟨n, _⟩ - (x0 ⟨n - 1, _⟩ - x0 ⟨n, _⟩) * 0 - 2 * x0 ⟨n, _⟩ * (1 / 2) = 0
        ring
      have hy_row : ∀ j : Fin (2 * n),
          ((fun k ↦ y0 (Fin.cast (typeDRank_eq n) k)) ᵥ* (typeDCarterRoots n hn).carterMatrix)
            (Fin.cast (typeDRank_eq n).symm j) =
          (2 - 2 * (Real.cos ((Real.pi / n) / 2) : ℂ)) * y0 j := fun j ↦ by
        rw [← hy_cast]
        exact congrFun hy_eig (Fin.cast (typeDRank_eq n).symm j)
      have hy0_all := typeDCarter_eigenvector_eq_zero_of_mid n hn hy_row hyn1 hyn
      have hy_zero : y = 0 := Subtype.ext (by rw [hy_cast]; ext k; exact hy0_all _)
      have hx_eq : x = a • v₁ + b • v₂ := by
        have hsub : x - (a • v₁ + b • v₂) = y := (sub_sub x (a • v₁) (b • v₂)).symm
        exact sub_eq_zero.mp (hsub.trans hy_zero)
      rw [hx_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))

theorem typeDKBasis_zero (n : ℕ) (hn : 2 ≤ n) :
    (typeDKBasis n hn 0).1 = fun k ↦ typeDV1 n (Fin.cast (typeDRank_eq n) k) := by
  dsimp only [typeDKBasis]; rw [Module.Basis.coe_mk]; rfl

theorem typeDKBasis_one (n : ℕ) (hn : 2 ≤ n) :
    (typeDKBasis n hn 1).1 = fun k ↦ typeDV2 n (Fin.cast (typeDRank_eq n) k) := by
  dsimp only [typeDKBasis]; rw [Module.Basis.coe_mk]; rfl

/-- Explicit 2-element basis of the `e^{i \pi / n}`-eigenspace of `typeDSigma n hn` in $D_{2n}$
(`JPA-Toda-mathematics-revised.tex:480-482`). -/
noncomputable def typeDSigmaEigenspaceBasis (n : ℕ) (hn : 2 ≤ n) :
    Module.Basis (Fin 2) ℂ
      (Module.End.eigenspace ((typeDRootSystem n hn).weylGroupRootRep (typeDSigma n hn))
        (Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I))) :=
  (typeDKBasis n hn).map
    ((typeDCarterRoots n hn).carterWeyl_eigenspaceEquiv
      ((typeDSigma_weylReflectionLength n hn).trans (typeDRank_eq n).symm) (Real.pi / n))

theorem typeDSigmaEigenspaceBasis_apply (n : ℕ) (hn : 2 ≤ n) (i : Fin 2) :
    (typeDSigmaEigenspaceBasis n hn i).1 =
      (typeDCarterRoots n hn).carterWeylFun (Real.pi / n) (typeDKBasis n hn i).1 := by
  rw [typeDSigmaEigenspaceBasis, Module.Basis.map_apply,
    CarterRoots.carterWeyl_eigenspaceEquiv_apply]

/-- The `e^{i \pi / n}`-eigenspace of `typeDSigma n hn` is 2-dimensional. -/
theorem typeDSigma_eigenspace_finrank (n : ℕ) (hn : 2 ≤ n) :
    Module.finrank ℂ
      (Module.End.eigenspace ((typeDRootSystem n hn).weylGroupRootRep (typeDSigma n hn))
        (Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I))) = 2 := by
  rw [Module.finrank_eq_card_basis (typeDSigmaEigenspaceBasis n hn), Fintype.card_fin]

end EigenvectorBasis

end Papers.arxiv_2606_23887
