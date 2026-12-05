module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Étienne Burle, Aleksei Udovenko,
   "Cross-Paradigm Models of Restricted Syndrome Decoding with Application to CROSS",
   arXiv:2604.09292 (v1), https://arxiv.org/abs/2604.09292v1, DOI:
   https://doi.org/10.1007/978-3-032-22695-2_7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_09292/README.md.
-/

public import Papers.arxiv_2604_09292.RegularModeling

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Regular ISD Algorithms: Permutation-Based and Enumeration-Based ISD (Sections 3.2.2–3.2.4)

Formalizes Sections 3.2.2–3.2.4 (`sec:regular`, `eq:Prange`, `alg:EnBased`) of
`main.tex` (`arXiv:2604.09292v1`) under standard Lean axioms:

1. **Permutation-Based ISD (`main.tex:561-581`, `667`)**: zero-extension and unpermuting recovery
   `prangeRecoverVec`, correctness (`prange_recover_correct`), converse completeness for good
   bi-regular permutations (`IsPrangeGoodPerm`, `prange_recover_of_isPrangeGoodPerm`), exact
   probability identity (`eq:Prange`), and the Section 3.2.4 comparison
   `z ^ k < 2 ^ k * (z / 2) ^ n` (`prange_iter_gt_resSD_iter`).
2. **Enumeration-Based ISD (`main.tex:583-643`, `alg:EnBased`)**: candidate set `R^n_p`
   (`enumCandidateSet`, `enumCandidateFinset`, `card_enumCandidateFinset`), meet-in-the-middle
   list sizes (`enum_expected_merged_list_card`), quasi-systematic recovery correctness and
   converse completeness (`enum_recover_correct`, `IsEnumGoodPerm`,
   `enum_recover_of_isEnumGoodPerm`), hypergeometric normalizations, exact probabilities, and the
   full complexity ratio simplification (`enum_complexity_ratio_eq`).

## Main declarations
- `prangeExtendZero`, `prangeRecoverVec`, `prange_recover_correct`, `IsPrangeGoodPerm`,
  `prange_recover_of_isPrangeGoodPerm`, `prange_prob_identity`, `card_prangeGoodPerm`,
  `prange_good_perm_prob`, `prange_iter_gt_resSD_iter`
- `enumCandidateSet`, `enumCandidateFinset`, `card_enumCandidateFinset`, `fstHalfBlocks`,
  `sndHalfBlocks`, `joinHalfBlocks`, `enum_expected_merged_list_card`
- `enumRowEquiv`, `enumColEquiv`, `enumRecoverVec`, `enum_recover_correct`, `IsEnumGoodPerm`,
  `enum_recover_of_isEnumGoodPerm`, `enum_hypergeom_sum_ge_half`, `enum_hypergeom_sum_le_half`,
  `enum_complexity_cancel_eq`, `enum_complexity_ratio_eq`, `enum_prob_ge_half`,
  `enum_prob_le_half`

## Source correspondence
- Section 3.2.2 (`main.tex:561-581`, `eq:Prange`), Section 3.2.3 (`main.tex:583-643`,
  `alg:EnBased`), and Section 3.2.4 (`main.tex:663-671`).

## Formalization Notes
None in Sections 3.2.2–3.2.4 beyond the invertibility hypothesis on `regularHLeftSubmatrix` from
Section 3.2.1 (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2604_09292

open Matrix Finset TauCeti

section PermutationBasedISD

/-- Extends `e₁ : Fin n ⊕ Fin (n - k) → F` by `0` on the remaining `(z - 2)n + k` permuted
coordinates (`main.tex:563, 569-571`). -/
def prangeExtendZero {F : Type*} [Zero F] {n k z : ℕ} (e₁ : Fin n ⊕ Fin (n - k) → F) :
    (Fin n ⊕ Fin n) ⊕ (Fin n × Fin (z - 2)) → F
  | Sum.inl (Sum.inl i) => e₁ (Sum.inl i)
  | Sum.inl (Sum.inr i) => if hi : i.1 < n - k then e₁ (Sum.inr ⟨i.1, hi⟩) else 0
  | Sum.inr _ => 0

/-- Definitional unfolding of `prangeExtendZero`. -/
theorem prangeExtendZero_def {F : Type*} [Zero F] {n k z : ℕ} (e₁ : Fin n ⊕ Fin (n - k) → F) :
    prangeExtendZero (z := z) e₁ = fun u ↦ match u with
      | Sum.inl (Sum.inl i) => e₁ (Sum.inl i)
      | Sum.inl (Sum.inr i) => if hi : i.1 < n - k then e₁ (Sum.inr ⟨i.1, hi⟩) else 0
      | Sum.inr _ => 0 := by rfl

@[simp]
theorem prangeExtendZero_inl_inl {F : Type*} [Zero F] {n k z : ℕ}
    (e₁ : Fin n ⊕ Fin (n - k) → F) (i : Fin n) :
    prangeExtendZero (z := z) e₁ (Sum.inl (Sum.inl i)) = e₁ (Sum.inl i) := by rfl

@[simp]
theorem prangeExtendZero_inl_inr {F : Type*} [Zero F] {n k z : ℕ}
    (e₁ : Fin n ⊕ Fin (n - k) → F) (i : Fin n) :
    prangeExtendZero (z := z) e₁ (Sum.inl (Sum.inr i)) =
      if hi : i.1 < n - k then e₁ (Sum.inr ⟨i.1, hi⟩) else 0 := by rfl

@[simp]
theorem prangeExtendZero_inr {F : Type*} [Zero F] {n k z : ℕ}
    (e₁ : Fin n ⊕ Fin (n - k) → F) (p : Fin n × Fin (z - 2)) :
    prangeExtendZero (z := z) e₁ (Sum.inr p) = 0 := by rfl

@[simp]
theorem prangeExtendZero_comp_leftColEmbed {F : Type*} [Zero F] {n k z : ℕ}
    (e₁ : Fin n ⊕ Fin (n - k) → F) :
    prangeExtendZero (z := z) e₁ ∘ leftColEmbed n k z = e₁ := by
  ext u; rcases u with i | j
  · simp [leftColEmbed_def]
  · simp [leftColEmbed_def, j.2]

/-- Reconstructs `ẽ = P⁻¹(e₁, 0)` in Permutation-Based ISD (`main.tex:563`). -/
def prangeRecoverVec {F : Type*} [Zero F] {n k z : ℕ} (P : BiregularPerm n z)
    (e₁ : Fin n ⊕ Fin (n - k) → F) : Fin n × Fin z → F :=
  prangeExtendZero (z := z) e₁ ∘ P.toEquiv.symm

/-- Definitional unfolding of `prangeRecoverVec`. -/
theorem prangeRecoverVec_def {F : Type*} [Zero F] {n k z : ℕ} (P : BiregularPerm n z)
    (e₁ : Fin n ⊕ Fin (n - k) → F) :
    prangeRecoverVec P e₁ = prangeExtendZero (z := z) e₁ ∘ P.toEquiv.symm := by rfl

@[simp]
theorem prangeRecoverVec_apply {F : Type*} [Zero F] {n k z : ℕ} (P : BiregularPerm n z)
    (e₁ : Fin n ⊕ Fin (n - k) → F) (col : Fin n × Fin z) :
    prangeRecoverVec P e₁ col = prangeExtendZero (z := z) e₁ (P.toEquiv.symm col) := by rfl

private theorem hammingNorm_comp_equiv {F α β : Type*} [Zero F] [DecidableEq F]
    [Fintype α] [Fintype β] (v : β → F) (e : α ≃ β) :
    hammingNorm (v ∘ e) = hammingNorm v := by
  simp only [hammingNorm]
  exact Finset.card_bij (fun a _ ↦ e a)
    (fun a ha ↦ Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun b hb ↦ ⟨e.symm b, Finset.mem_filter.mpr
      ⟨mem_univ _, by simpa using (Finset.mem_filter.mp hb).2⟩, e.apply_symm_apply b⟩)

private theorem leftColEmbed_injective (n k z : ℕ) :
    Function.Injective (leftColEmbed n k z) := by
  intro u₁ u₂ h
  rcases u₁ with i₁ | j₁ <;> rcases u₂ with i₂ | j₂ <;>
    simp only [leftColEmbed_def, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
      Fin.castLE_inj, reduceCtorEq] at h
  · exact congrArg Sum.inl h
  · exact congrArg Sum.inr h

/-- Zero-extension preserves Hamming weight. -/
@[simp]
theorem hammingNorm_prangeExtendZero {F : Type*} [Zero F] [DecidableEq F] {n k z : ℕ}
    (e₁ : Fin n ⊕ Fin (n - k) → F) :
    hammingNorm (prangeExtendZero (z := z) e₁) = hammingNorm e₁ := by
  classical
  simp only [hammingNorm]
  refine (Finset.card_bij (fun u _ ↦ leftColEmbed n k z u) ?_ ?_ ?_).symm
  · intro u hu
    refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
    change (prangeExtendZero (z := z) e₁ ∘ leftColEmbed n k z) u ≠ 0
    rw [prangeExtendZero_comp_leftColEmbed]
    exact (Finset.mem_filter.mp hu).2
  · intro _ _ _ _ h; exact leftColEmbed_injective n k z h
  · intro w hw
    have hw0 := (Finset.mem_filter.mp hw).2
    rcases w with (i | i) | p
    · exact ⟨Sum.inl i, Finset.mem_filter.mpr ⟨mem_univ _, by simpa using hw0⟩,
        by simp [leftColEmbed_def]⟩
    · by_cases hi : i.1 < n - k
      · exact ⟨Sum.inr ⟨i.1, hi⟩, Finset.mem_filter.mpr ⟨mem_univ _, by simpa [hi] using hw0⟩,
          by simp [leftColEmbed_def]⟩
      · simp [hi] at hw0
    · simp at hw0

/-- `prangeRecoverVec P e₁` has the exact same Hamming weight as `e₁`. -/
@[simp]
theorem hammingNorm_prangeRecoverVec {F : Type*} [Zero F] [DecidableEq F] {n k z : ℕ}
    (P : BiregularPerm n z) (e₁ : Fin n ⊕ Fin (n - k) → F) :
    hammingNorm (prangeRecoverVec P e₁) = hammingNorm e₁ := by
  rw [prangeRecoverVec_def, hammingNorm_comp_equiv, hammingNorm_prangeExtendZero]

private theorem regularH_mulVec_comp_toEquiv_symm {F : Type*} [Semiring F] {m n z : ℕ}
    (H : Matrix (Fin m) (Fin n) F) (r : Fin z → F) (P : BiregularPerm n z)
    (w : (Fin n ⊕ Fin n) ⊕ (Fin n × Fin (z - 2)) → F) :
    regularH H r *ᵥ (w ∘ P.toEquiv.symm) = regularHPermuted H r P *ᵥ w := by
  ext row
  simp only [Matrix.mulVec, dotProduct, regularHPermuted_def, Matrix.submatrix_apply, id_eq,
    Function.comp_apply]
  rw [← P.toEquiv.sum_comp]; simp

/-- Action of `regularH H r` on `prangeRecoverVec P e₁` reduces to `regularHLeftSubmatrix`. -/
theorem regularH_mulVec_prangeRecoverVec {F : Type*} [Semiring F] {n k z : ℕ}
    (H : Matrix (Fin (n - k)) (Fin n) F) (r : Fin z → F) (P : BiregularPerm n z)
    (e₁ : Fin n ⊕ Fin (n - k) → F) :
    (regularH H r *ᵥ prangeRecoverVec P e₁) ∘ finSumFinEquiv =
      regularHLeftSubmatrix H r P *ᵥ e₁ := by
  classical
  rw [prangeRecoverVec_def, regularH_mulVec_comp_toEquiv_symm]
  ext u
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, regularHLeftSubmatrix_def,
    Matrix.submatrix_apply]
  have hzero : ∀ w ∈ (Finset.univ : Finset ((Fin n ⊕ Fin n) ⊕ (Fin n × Fin (z - 2)))),
      w ∉ Finset.image (leftColEmbed n k z) Finset.univ →
        regularHPermuted H r P (finSumFinEquiv u) w * prangeExtendZero (z := z) e₁ w = 0 := by
    intro w _ hw
    rcases w with (i | i) | p
    · exfalso; exact hw (Finset.mem_image.mpr ⟨Sum.inl i, mem_univ _, by simp [leftColEmbed_def]⟩)
    · by_cases hi : i.1 < n - k
      · exfalso; exact hw (Finset.mem_image.mpr ⟨Sum.inr ⟨i.1, hi⟩, mem_univ _,
          by simp [leftColEmbed_def]⟩)
      · simp [hi]
    · simp
  rw [← Finset.sum_subset (Finset.subset_univ _) hzero,
    Finset.sum_image fun _ _ _ _ h ↦ leftColEmbed_injective n k z h]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hcomp := congrFun (prangeExtendZero_comp_leftColEmbed (z := z) e₁) v
  rw [← hcomp, Function.comp_apply]

/-- Algorithmic recovery correctness of Permutation-Based ISD (`main.tex:563, 565-567`): if `e₁`
solves `regularHLeftSubmatrix H r P *ᵥ e₁ = regularS s ∘ finSumFinEquiv` and has Hamming weight at
most `n`, then `x := prangeRecoverVec P e₁` solves `regularH H r *ᵥ x = regularS s`, has Hamming
weight `n`, is light-regular, and lies in `regSDSolutions (regularH H r) (regularS s)`. -/
theorem prange_recover_correct {F : Type*} [Semiring F] [Nontrivial F] [DecidableEq F]
    {n k z : ℕ} (H : Matrix (Fin (n - k)) (Fin n) F) (r : Fin z → F) (s : Fin (n - k) → F)
    (P : BiregularPerm n z) {e₁ : Fin n ⊕ Fin (n - k) → F}
    (hsol : regularHLeftSubmatrix H r P *ᵥ e₁ = regularS s ∘ finSumFinEquiv)
    (hw : hammingNorm e₁ ≤ n) :
    let x := prangeRecoverVec P e₁
    regularH H r *ᵥ x = regularS s ∧
      hammingNorm x = n ∧
      IsLightRegular x ∧
      x ∈ regSDSolutions (regularH H r) (regularS s) := by
  dsimp only
  have hx_sol : regularH H r *ᵥ prangeRecoverVec P e₁ = regularS s := by
    ext idx
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective idx
    exact congrFun ((regularH_mulVec_prangeRecoverVec H r P e₁).trans hsol) u
  have hx_le : hammingNorm (prangeRecoverVec P e₁) ≤ n := by rwa [hammingNorm_prangeRecoverVec]
  have hlight := isLightRegular_of_regularH_of_hammingNorm_le hx_sol hx_le
  exact ⟨hx_sol, hlight.hammingNorm_eq, hlight,
    mem_regSDSolutions_iff.mpr ⟨hlight.isRegular, hx_sol⟩⟩

/-- Predicate for a bi-regular permutation `P` being good for a light-regular target with nonzero
positions `j₀ : Fin n → Fin z` (`main.tex:570-576`). -/
def IsPrangeGoodPerm {n z : ℕ} (k : ℕ) (j₀ : Fin n → Fin z) (P : BiregularPerm n z) : Prop :=
  (∀ i : Fin n, i.1 < n - k → j₀ i = P.firstCol i ∨ j₀ i = P.secondCol i) ∧
    (∀ i : Fin n, n - k ≤ i.1 → j₀ i = P.firstCol i)

/-- Definitional unfolding of `IsPrangeGoodPerm`. -/
theorem isPrangeGoodPerm_def {n z : ℕ} (k : ℕ) (j₀ : Fin n → Fin z) (P : BiregularPerm n z) :
    IsPrangeGoodPerm k j₀ P =
      ((∀ i : Fin n, i.1 < n - k → j₀ i = P.firstCol i ∨ j₀ i = P.secondCol i) ∧
        (∀ i : Fin n, n - k ≤ i.1 → j₀ i = P.firstCol i)) := by rfl

@[simp]
theorem isPrangeGoodPerm_iff {n z : ℕ} {k : ℕ} {j₀ : Fin n → Fin z} {P : BiregularPerm n z} :
    IsPrangeGoodPerm k j₀ P ↔
      (∀ i : Fin n, i.1 < n - k → j₀ i = P.firstCol i ∨ j₀ i = P.secondCol i) ∧
        (∀ i : Fin n, n - k ≤ i.1 → j₀ i = P.firstCol i) := by rfl

/-- Decidability of `IsPrangeGoodPerm`. -/
instance instDecidablePredIsPrangeGoodPerm {n z : ℕ} (k : ℕ) (j₀ : Fin n → Fin z) :
    DecidablePred (IsPrangeGoodPerm k j₀) := fun P ↦
  decidable_of_iff _ (isPrangeGoodPerm_iff (P := P)).symm

private theorem thirdCol_ne_firstCol {n z : ℕ} (P : BiregularPerm n z) (i : Fin n)
    (t : Fin (z - 2)) : P.thirdCol i t ≠ P.firstCol i := fun h ↦ by
  have heq : P.toEquiv (Sum.inr (i, t)) = P.toEquiv (Sum.inl (Sum.inl i)) := by
    rw [BiregularPerm.toEquiv_inr, BiregularPerm.toEquiv_inl_inl, h]
  exact Sum.inr_ne_inl (P.toEquiv.injective heq)

private theorem thirdCol_ne_secondCol {n z : ℕ} (P : BiregularPerm n z) (i : Fin n)
    (t : Fin (z - 2)) : P.thirdCol i t ≠ P.secondCol i := fun h ↦ by
  have heq : P.toEquiv (Sum.inr (i, t)) = P.toEquiv (Sum.inl (Sum.inr i)) := by
    rw [BiregularPerm.toEquiv_inr, BiregularPerm.toEquiv_inl_inr, h]
  exact Sum.inr_ne_inl (P.toEquiv.injective heq)

/-- Converse recovery completeness of Permutation-Based ISD (`main.tex:563, 569-571`): if
`e ∈ resSDSolutions H s (Set.range r)` has coordinate indices `j₀`, `P` satisfies
`IsPrangeGoodPerm k j₀ P`, and `regularHLeftSubmatrix H r P` is invertible, then
`e₁ := (regularHLeftSubmatrix H r P)⁻¹ *ᵥ (regularS s ∘ finSumFinEquiv)` has Hamming weight `n`
and `prangeRecoverVec P e₁ = expandVec r e`. -/
theorem prange_recover_of_isPrangeGoodPerm {F : Type*} [CommRing F] [Nontrivial F] [DecidableEq F]
    {n k z : ℕ} (H : Matrix (Fin (n - k)) (Fin n) F) (r : Fin z ↪ F) (s : Fin (n - k) → F)
    {e : Fin n → F} (he : e ∈ resSDSolutions H s (Set.range r))
    {j₀ : Fin n → Fin z} (hj₀ : ∀ i : Fin n, e i = r (j₀ i))
    {P : BiregularPerm n z} (hP : IsPrangeGoodPerm k j₀ P)
    (hdet : IsUnit (regularHLeftSubmatrix H r P).det) :
    let e₁ := (regularHLeftSubmatrix H r P)⁻¹ *ᵥ (regularS s ∘ finSumFinEquiv)
    hammingNorm e₁ = n ∧ prangeRecoverVec P e₁ = expandVec r e := by
  dsimp only
  have hreg' := mem_regSDSolutions_iff.mp (expandVec_mem_regSDSolutions_iff.mpr he)
  let v := expandVec r e ∘ P.toEquiv
  let e₁₀ : Fin n ⊕ Fin (n - k) → F := v ∘ leftColEmbed n k z
  have hext : prangeExtendZero (z := z) e₁₀ = v := by
    ext w; rcases w with (i | i) | ⟨i, t⟩
    · simp [e₁₀, v, leftColEmbed_def]
    · by_cases hi : i.1 < n - k
      · simp [e₁₀, v, hi, leftColEmbed_def]
      · have hfirst := (isPrangeGoodPerm_iff.mp hP).2 i (by omega)
        have hne : r (P.secondCol i) ≠ e i := by
          rw [hj₀ i, hfirst]; exact r.injective.ne (P.firstCol_ne_secondCol i).symm
        simp [v, hi, hne]
    · have h12 : j₀ i = P.firstCol i ∨ j₀ i = P.secondCol i := by
        by_cases hi : i.1 < n - k
        · exact (isPrangeGoodPerm_iff.mp hP).1 i hi
        · exact Or.inl ((isPrangeGoodPerm_iff.mp hP).2 i (by omega))
      have hne : P.thirdCol i t ≠ j₀ i :=
        h12.elim (fun h1 ↦ h1 ▸ thirdCol_ne_firstCol P i t)
          (fun h2 ↦ h2 ▸ thirdCol_ne_secondCol P i t)
      have hrne : r (P.thirdCol i t) ≠ e i := by rw [hj₀ i]; exact r.injective.ne hne
      simp [v, hrne]
  have hrec : prangeRecoverVec P e₁₀ = expandVec r e := by
    ext col; simp [prangeRecoverVec_apply, hext, v]
  have hmul : regularHLeftSubmatrix H r P *ᵥ e₁₀ = regularS s ∘ finSumFinEquiv := by
    rw [← regularH_mulVec_prangeRecoverVec, hrec, hreg'.2]
  have he₁_eq : (regularHLeftSubmatrix H r P)⁻¹ *ᵥ (regularS s ∘ finSumFinEquiv) = e₁₀ := by
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [he₁_eq, ← hammingNorm_prangeRecoverVec P e₁₀, hrec]
  exact ⟨hreg'.1.hammingNorm_eq, rfl⟩

/-- Algebraic identity for Permutation-Based ISD (`eq:Prange`, `main.tex:579`). -/
theorem prange_prob_identity {n k z : ℕ} (hk : k ≤ n) (hz : 2 ≤ z) :
    ((z - 1 : ℝ) / Nat.choose z 2) ^ (n - k) * (z : ℝ)⁻¹ ^ k =
      (2 : ℝ)⁻¹ ^ k * (2 / (z : ℝ)) ^ n := by
  have hz0 : (z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz1 : (z - 1 : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : z ≠ 1))
  have hchoose : (Nat.choose z 2 : ℝ) = (z : ℝ) * (z - 1 : ℝ) / 2 := by
    have hnat : 2 * Nat.choose z 2 = z * (z - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self z).two_dvd
    have hreal : (2 : ℝ) * (Nat.choose z 2 : ℝ) = (z : ℝ) * ((z - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub (by omega)] at hreal; norm_num at hreal; linarith
  rw [show (z - 1 : ℝ) / Nat.choose z 2 = 2 / (z : ℝ) by rw [hchoose]; field_simp [hz0, hz1]]
  conv_rhs => rw [show n = (n - k) + k from (Nat.sub_add_cancel hk).symm, pow_add]
  simp only [div_pow, inv_eq_one_div]; field_simp [hz0]

private theorem card_perm_eval_eq {z : ℕ} (hz : 0 < z) (a j₀ : Fin z) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin z) ↦ π a = j₀).card = Nat.factorial (z - 1) := by
  have heq : ∀ j' : Fin z,
      (Finset.univ.filter fun π : Equiv.Perm (Fin z) ↦ π a = j').card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin z) ↦ π a = j₀).card := fun j' ↦
    Finset.card_bij (fun π _ ↦ Equiv.swap j' j₀ * π)
      (fun π hπ ↦ by simp_all [Equiv.Perm.mul_apply]) (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun π hπ ↦ ⟨Equiv.swap j' j₀ * π, by simp_all [Equiv.Perm.mul_apply], by simp [← mul_assoc]⟩)
  have hsum : ∑ j' : Fin z, (Finset.univ.filter fun π : Equiv.Perm (Fin z) ↦ π a = j').card =
      Fintype.card (Equiv.Perm (Fin z)) := by
    rw [← Finset.card_biUnion]
    · congr 1; ext π; simp
    · intro j₁ _ j₂ _ hj; refine Finset.disjoint_left.mpr fun π h1 h2 ↦ hj ?_
      exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
  simp_rw [heq] at hsum
  rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, Fintype.card_perm, Fintype.card_fin] at hsum
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
  rw [Nat.factorial_succ] at hsum; simp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at hsum ⊢
  exact Nat.mul_left_cancel (Nat.succ_pos m) hsum

private theorem card_perm_symm_mem {z : ℕ} (hz : 0 < z) (j₀ : Fin z) (S : Finset (Fin z)) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin z) ↦ π.symm j₀ ∈ S).card =
      S.card * Nat.factorial (z - 1) := by
  have hunion : Finset.univ.filter (fun π : Equiv.Perm (Fin z) ↦ π.symm j₀ ∈ S) =
      S.biUnion fun a ↦ Finset.univ.filter fun π : Equiv.Perm (Fin z) ↦ π.symm j₀ = a := by
    ext π; simp
  rw [hunion, Finset.card_biUnion]
  · have hterm : ∀ a ∈ S,
        (Finset.univ.filter fun π : Equiv.Perm (Fin z) ↦ π.symm j₀ = a).card =
          Nat.factorial (z - 1) := fun a _ ↦
      (Finset.card_bij (fun π _ ↦ π) (fun π hπ ↦ by simp_all [Equiv.symm_apply_eq])
        (fun _ _ _ _ h ↦ h) (fun σ hσ ↦ ⟨σ, by simp_all [Equiv.symm_apply_eq], rfl⟩)).trans
        (card_perm_eval_eq hz a j₀)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  · intro a₁ _ a₂ _ ha; refine Finset.disjoint_left.mpr fun π h1 h2 ↦ ha ?_
    exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2

/-- Exact count of good bi-regular permutations (`main.tex:573-580`). -/
theorem card_prangeGoodPerm {n k z : ℕ} (hk : k ≤ n) (hz : 2 ≤ z) (j₀ : Fin n → Fin z) :
    (Finset.univ.filter (fun P : BiregularPerm n z ↦ IsPrangeGoodPerm k j₀ P)).card =
      (2 * Nat.factorial (z - 1)) ^ (n - k) * (Nat.factorial (z - 1)) ^ k := by
  classical
  let i₀ : Fin z := ⟨0, by omega⟩
  let i₁ : Fin z := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [Fin.ext_iff, i₀, i₁]
  let Q : Fin n → Finset (Equiv.Perm (Fin z)) := fun i ↦
    if i.1 < n - k then Finset.univ.filter fun π ↦ π.symm (j₀ i) ∈ ({i₀, i₁} : Finset (Fin z))
    else Finset.univ.filter fun π ↦ π.symm (j₀ i) ∈ ({i₀} : Finset (Fin z))
  have hbij :
      (Finset.univ.filter (fun P : BiregularPerm n z ↦ IsPrangeGoodPerm k j₀ P)).card =
        (Fintype.piFinset Q).card := by
    refine Finset.card_bij (fun P _ ↦ P.blockPerm) ?_ (fun _ _ _ _ h ↦ BiregularPerm.ext h) ?_
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPrangeGoodPerm_def] at hP
      rw [Fintype.mem_piFinset]; intro i
      by_cases hi : i.1 < n - k
      · simp only [Q, hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Equiv.symm_apply_eq]
        simpa [BiregularPerm.firstCol_def, BiregularPerm.secondCol_def, i₀, i₁] using hP.1 i hi
      · simp only [Q, hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Equiv.symm_apply_eq]
        simpa [BiregularPerm.firstCol_def, i₀] using hP.2 i (by omega)
    · intro π hπ; rw [Fintype.mem_piFinset] at hπ
      refine ⟨⟨hz, π⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPrangeGoodPerm_def]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hmi := hπ i
        simp only [Q, hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Equiv.symm_apply_eq] at hmi
        simpa [BiregularPerm.firstCol_def, BiregularPerm.secondCol_def, i₀, i₁] using hmi
      · have hmi := hπ i
        simp only [Q, show ¬ i.1 < n - k by omega, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_singleton, Equiv.symm_apply_eq] at hmi
        simpa [BiregularPerm.firstCol_def, i₀] using hmi
  rw [hbij, Fintype.card_piFinset]
  have hterm : ∀ i : Fin n,
      (Q i).card = if i.1 < n - k then 2 * Nat.factorial (z - 1) else Nat.factorial (z - 1) := by
    intro i; by_cases hi : i.1 < n - k <;> simp only [Q, hi, ↓reduceIte]
    · rw [card_perm_symm_mem (by omega : 0 < z), Finset.card_pair h01]
    · rw [card_perm_symm_mem (by omega : 0 < z), Finset.card_singleton, one_mul]
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_ite]
  have hlt : (Finset.univ.filter fun i : Fin n ↦ i.1 < n - k).card = n - k := by
    have hsub : (Finset.univ.filter fun i : Fin n ↦ i.1 < n - k) =
        Finset.image (Fin.castLE (Nat.sub_le n k)) Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    rw [hsub, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]
  have hge : (Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < n - k).card = k := by
    have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n ↦ i.1 < n - k)
    rw [hlt, Finset.card_univ, Fintype.card_fin] at hc; omega
  rw [Finset.prod_const, Finset.prod_const, hlt, hge]

/-- Uniform probability over bi-regular permutations in Permutation-Based ISD (`eq:Prange`,
`main.tex:578-580`). -/
theorem prange_good_perm_prob {n k z : ℕ} (hk : k ≤ n) (hz : 2 ≤ z) (j₀ : Fin n → Fin z) :
    let good : Finset (BiregularPerm n z) :=
      Finset.univ.filter fun P ↦ IsPrangeGoodPerm k j₀ P
    (good.card : ℝ) / (Fintype.card (BiregularPerm n z) : ℝ) =
      (2 : ℝ)⁻¹ ^ k * (2 / (z : ℝ)) ^ n := by
  dsimp only
  rw [card_prangeGoodPerm hk hz j₀, card_biregularPerm hz]
  have hz0 : (z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac0 : ((Nat.factorial (z - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac : (Nat.factorial z : ℝ) = (z : ℝ) * (Nat.factorial (z - 1) : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
    simp [Nat.factorial_succ, Nat.cast_mul]
  push_cast; rw [hfac, mul_pow]
  conv_rhs => rw [show n = (n - k) + k from (Nat.sub_add_cancel hk).symm, pow_add]
  rw [mul_pow, mul_assoc (2 ^ (n - k)), ← pow_add, Nat.sub_add_cancel hk]
  simp only [div_pow, inv_eq_one_div]
  have hpowz : (z : ℝ) ^ (n - k) * (z : ℝ) ^ k = (z : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  field_simp [hz0, hfac0]; rw [hpowz]; ring

/-- Comparison between regular Permutation-Based ISD and direct `ResSD` Prange (`main.tex:667`):
for `k < n` and `2 < z`, the average iteration count `2 ^ k * (z / 2) ^ n` of regular
Permutation-Based ISD is strictly larger than `z ^ k` (`st:basic-attack`). -/
theorem prange_iter_gt_resSD_iter {n k z : ℕ} (hkn : k < n) (hz : 2 < z) :
    (z : ℝ) ^ k < (2 : ℝ) ^ k * ((z : ℝ) / 2) ^ n := by
  have hz_pos : (0 : ℝ) < z := Nat.cast_pos.mpr (by omega)
  have hgt1 : (1 : ℝ) < (z : ℝ) / 2 := by
    have : (2 : ℝ) < z := by exact_mod_cast hz
    linarith
  have hpow_gt : (1 : ℝ) < ((z : ℝ) / 2) ^ (n - k) :=
    one_lt_pow₀ hgt1 (Nat.sub_ne_zero_of_lt hkn)
  have hsplit : (2 : ℝ) ^ k * ((z : ℝ) / 2) ^ n = (z : ℝ) ^ k * ((z : ℝ) / 2) ^ (n - k) := by
    conv_lhs => rw [show n = k + (n - k) from (Nat.add_sub_cancel' hkn.le).symm]
    rw [pow_add, ← mul_assoc, ← mul_pow]; congr 1; ring
  rw [hsplit]
  simpa using mul_lt_mul_of_pos_left hpow_gt (pow_pos hz_pos k)

end PermutationBasedISD

section EnumerationCandidates

/-- Enumeration candidate set `R^n_p` (`main.tex:597`). -/
def enumCandidateSet (F : Type*) [Semiring F] [DecidableEq F] (n w p : ℕ) :
    Set (Fin n × Fin w → F) :=
  {v | (∀ i : Fin n, hammingNorm (blockVec v i) ≤ 1) ∧ hammingNorm v = p ∧
    ∀ i j, v (i, j) = 0 ∨ v (i, j) = 1}

/-- Definitional unfolding of `enumCandidateSet`. -/
theorem enumCandidateSet_def (F : Type*) [Semiring F] [DecidableEq F] (n w p : ℕ) :
    enumCandidateSet F n w p =
      {v | (∀ i : Fin n, hammingNorm (blockVec v i) ≤ 1) ∧ hammingNorm v = p ∧
        ∀ i j, v (i, j) = 0 ∨ v (i, j) = 1} := by rfl

/-- Membership characterization of `enumCandidateSet`. -/
@[simp]
theorem mem_enumCandidateSet_iff {F : Type*} [Semiring F] [DecidableEq F] {n w p : ℕ}
    {v : Fin n × Fin w → F} :
    v ∈ enumCandidateSet F n w p ↔
      (∀ i : Fin n, hammingNorm (blockVec v i) ≤ 1) ∧ hammingNorm v = p ∧
        ∀ i j, v (i, j) = 0 ∨ v (i, j) = 1 := by rfl

/-- Finite set `enumCandidateFinset F n w p` representing `R^n_p`. -/
def enumCandidateFinset (F : Type*) [Semiring F] [DecidableEq F] (n w p : ℕ) :
    Finset (Fin n × Fin w → F) :=
  (Fintype.piFinset fun _ : Fin n × Fin w ↦ ({0, 1} : Finset F)).filter fun v ↦
    (∀ i : Fin n, hammingNorm (blockVec v i) ≤ 1) ∧ hammingNorm v = p

/-- Definitional unfolding of `enumCandidateFinset`. -/
theorem enumCandidateFinset_def (F : Type*) [Semiring F] [DecidableEq F] (n w p : ℕ) :
    enumCandidateFinset F n w p =
      (Fintype.piFinset fun _ : Fin n × Fin w ↦ ({0, 1} : Finset F)).filter fun v ↦
        (∀ i : Fin n, hammingNorm (blockVec v i) ≤ 1) ∧ hammingNorm v = p := by rfl

/-- Membership characterization of `enumCandidateFinset`. -/
@[simp]
theorem mem_enumCandidateFinset_iff {F : Type*} [Semiring F] [DecidableEq F] {n w p : ℕ}
    {v : Fin n × Fin w → F} :
    v ∈ enumCandidateFinset F n w p ↔ v ∈ enumCandidateSet F n w p := by
  simp only [enumCandidateFinset_def, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_insert, Finset.mem_singleton, Prod.forall, mem_enumCandidateSet_iff]; tauto

/-- Cardinality of `R^n_p`: `Nat.choose n p * w ^ p` (`main.tex:642`). -/
theorem card_enumCandidateFinset (F : Type*) [Semiring F] [Nontrivial F] [DecidableEq F]
    (n w p : ℕ) :
    (enumCandidateFinset F n w p).card = Nat.choose n p * w ^ p := by
  classical
  let T : Finset ((S : Finset (Fin n)) × (S → Fin w)) :=
    (Finset.univ.powersetCard p).sigma fun S ↦ Fintype.piFinset fun _ : S ↦ Finset.univ
  have hTcard : T.card = Nat.choose n p * w ^ p := by
    rw [Finset.card_sigma]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard p,
        (Fintype.piFinset fun _ : S ↦ (Finset.univ : Finset (Fin w))).card = w ^ p := fun S hS ↦ by
      simp [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← hTcard]
  refine (Finset.card_bij
    (fun (x : (S : Finset (Fin n)) × (S → Fin w)) _ (p' : Fin n × Fin w) ↦
      if h : p'.1 ∈ x.1 then if x.2 ⟨p'.1, h⟩ = p'.2 then (1 : F) else 0 else 0)
    ?_ ?_ ?_).symm
  · rintro ⟨S, f⟩ hmem
    simp only [T, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Fintype.mem_piFinset, Finset.mem_univ, implies_true, and_true] at hmem
    rw [mem_enumCandidateFinset_iff, mem_enumCandidateSet_iff]
    have hblock : ∀ i : Fin n, hammingNorm (blockVec (fun p' : Fin n × Fin w ↦
        if h : p'.1 ∈ S then if f ⟨p'.1, h⟩ = p'.2 then (1 : F) else 0 else 0) i) =
        if i ∈ S then 1 else 0 := fun i ↦ by
      by_cases hi : i ∈ S
      · have hfilt : (Finset.univ.filter fun j : Fin w ↦
            (if f ⟨i, hi⟩ = j then (1 : F) else 0) ≠ 0) = {f ⟨i, hi⟩} := by ext j; simp [eq_comm]
        simp only [hi, ↓reduceIte, hammingNorm, blockVec_apply, ↓reduceDIte]
        rw [hfilt, Finset.card_singleton]
      · simp [hi, hammingNorm, blockVec_apply]
    refine ⟨fun i ↦ by rw [hblock]; split_ifs <;> omega, ?_, fun i j ↦ ?_⟩
    · rw [hammingNorm_prod_eq_sum]; simp_rw [hblock]; simp [hmem]
    · by_cases hi : i ∈ S
      · by_cases hj : f ⟨i, hi⟩ = j <;> simp [hi, hj]
      · simp [hi]
  · rintro ⟨S₁, f₁⟩ _ ⟨S₂, f₂⟩ _ heq
    have hS : S₁ = S₂ := by
      ext i; constructor <;> intro hi
      · have hv := congrFun heq (i, f₁ ⟨i, hi⟩); by_contra hi2; simp [hi, hi2] at hv
      · have hv := congrFun heq (i, f₂ ⟨i, hi⟩); by_contra hi1; simp [hi, hi1] at hv
    subst hS; congr 1; ext ⟨i, hi⟩
    have hv := congrFun heq (i, f₁ ⟨i, hi⟩)
    by_cases hf : f₂ ⟨i, hi⟩ = f₁ ⟨i, hi⟩
    · exact congrArg Fin.val hf.symm
    · simp [hi, hf] at hv
  · intro v hv
    rw [mem_enumCandidateFinset_iff, mem_enumCandidateSet_iff] at hv
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ hammingNorm (blockVec v i) = 1
    have h01 : ∀ i, hammingNorm (blockVec v i) = 0 ∨ hammingNorm (blockVec v i) = 1 := fun i ↦ by
      have := hv.1 i; omega
    have hScard : S.card = p := by
      have hsum := hv.2.1; rw [hammingNorm_prod_eq_sum] at hsum
      have hite : ∀ i : Fin n, hammingNorm (blockVec v i) = if i ∈ S then 1 else 0 := fun i ↦ by
        rcases h01 i with h0 | h1 <;> simp [S, *]
      simp_rw [hite] at hsum; simpa [S] using hsum
    have hex : ∀ i : S, ∃ j : Fin w, v (i.1, j) = 1 ∧ ∀ j', j' ≠ j → v (i.1, j') = 0 := by
      rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (by
        simpa [S, hammingNorm] using (Finset.mem_filter.mp hi).2)
      have hjmem : j ∈ Finset.univ.filter fun j' : Fin w ↦ v (i, j') ≠ 0 :=
        hj ▸ Finset.mem_singleton_self j
      refine ⟨j, (hv.2.2 i j).resolve_left (Finset.mem_filter.mp hjmem).2, fun j' hj' ↦ ?_⟩
      by_contra hne
      exact hj' (Finset.mem_singleton.mp (hj ▸ Finset.mem_filter.mpr ⟨mem_univ j', hne⟩))
    let f : S → Fin w := fun i ↦ Classical.choose (hex i)
    refine ⟨⟨S, f⟩, by simp [T, hScard], ?_⟩
    ext ⟨i, j⟩
    by_cases hi : i ∈ S
    · have hspec := Classical.choose_spec (hex ⟨i, hi⟩)
      dsimp only; simp only [hi, ↓reduceDIte]
      by_cases hj : f ⟨i, hi⟩ = j
      · rw [ite_eq_left_iff.mpr fun hc ↦ False.elim (hc hj), ← hj, hspec.1]
      · rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (hj hc), hspec.2 j (Ne.symm hj)]
    · have h0 : hammingNorm (blockVec v i) = 0 :=
        (h01 i).resolve_right fun h1 ↦ hi (Finset.mem_filter.mpr ⟨mem_univ i, h1⟩)
      have hempty : (Finset.univ.filter fun j' : Fin w ↦ v (i, j') ≠ 0) = ∅ :=
        Finset.card_eq_zero.mp (by simpa [hammingNorm] using h0)
      have hv0 : v (i, j) = 0 := by
        by_contra hne
        exact Finset.notMem_empty j (hempty ▸ Finset.mem_filter.mpr ⟨mem_univ j, hne⟩)
      simp [hi, hv0]

/-- First `m`-block half `y₁` of a `2m`-block candidate vector `y` (`main.tex:597`). -/
def fstHalfBlocks {F : Type*} {m w : ℕ} (y : Fin (2 * m) × Fin w → F) : Fin m × Fin w → F :=
  fun (i, t) ↦ y (⟨i.1, by omega⟩, t)

/-- Definitional unfolding of `fstHalfBlocks`. -/
theorem fstHalfBlocks_def {F : Type*} {m w : ℕ} (y : Fin (2 * m) × Fin w → F) :
    fstHalfBlocks y = fun (i, t) ↦ y (⟨i.1, by omega⟩, t) := by rfl

@[simp]
theorem fstHalfBlocks_apply {F : Type*} {m w : ℕ} (y : Fin (2 * m) × Fin w → F) (i : Fin m)
    (t : Fin w) :
    fstHalfBlocks y (i, t) = y (⟨i.1, by omega⟩, t) := by rfl

/-- Second `m`-block half `y₂` of a `2m`-block candidate vector `y` (`main.tex:597`). -/
def sndHalfBlocks {F : Type*} {m w : ℕ} (y : Fin (2 * m) × Fin w → F) : Fin m × Fin w → F :=
  fun (i, t) ↦ y (⟨m + i.1, by omega⟩, t)

/-- Definitional unfolding of `sndHalfBlocks`. -/
theorem sndHalfBlocks_def {F : Type*} {m w : ℕ} (y : Fin (2 * m) × Fin w → F) :
    sndHalfBlocks y = fun (i, t) ↦ y (⟨m + i.1, by omega⟩, t) := by rfl

@[simp]
theorem sndHalfBlocks_apply {F : Type*} {m w : ℕ} (y : Fin (2 * m) × Fin w → F) (i : Fin m)
    (t : Fin w) :
    sndHalfBlocks y (i, t) = y (⟨m + i.1, by omega⟩, t) := by rfl

/-- Concatenates two `m`-block candidate vectors `y₁, y₂` into `y = (y₁, y₂)` (`main.tex:597`). -/
def joinHalfBlocks {F : Type*} {m w : ℕ} (y₁ y₂ : Fin m × Fin w → F) :
    Fin (2 * m) × Fin w → F :=
  fun (b, t) ↦ if hb : b.1 < m then y₁ (⟨b.1, hb⟩, t) else y₂ (⟨b.1 - m, by omega⟩, t)

/-- Definitional unfolding of `joinHalfBlocks`. -/
theorem joinHalfBlocks_def {F : Type*} {m w : ℕ} (y₁ y₂ : Fin m × Fin w → F) :
    joinHalfBlocks y₁ y₂ = fun (b, t) ↦
      if hb : b.1 < m then y₁ (⟨b.1, hb⟩, t) else y₂ (⟨b.1 - m, by omega⟩, t) := by rfl

@[simp]
theorem joinHalfBlocks_fst_snd {F : Type*} {m w : ℕ} (y : Fin (2 * m) × Fin w → F) :
    joinHalfBlocks (fstHalfBlocks y) (sndHalfBlocks y) = y := by
  ext ⟨b, t⟩; by_cases hb : b.1 < m
  · simp [joinHalfBlocks_def, hb]
  · have hbeq : (⟨m + (b.1 - m), by omega⟩ : Fin (2 * m)) = b := Fin.ext (by dsimp; omega)
    simp [joinHalfBlocks_def, hb, hbeq]

/-- Total Hamming weight of `y : Fin (2 * m) × Fin w → F` splits across its two `m`-block
halves. -/
theorem hammingNorm_eq_add_halfBlocks {F : Type*} [Semiring F] [DecidableEq F] {m w : ℕ}
    (y : Fin (2 * m) × Fin w → F) :
    hammingNorm y = hammingNorm (fstHalfBlocks y) + hammingNorm (sndHalfBlocks y) := by
  let eqv : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (two_mul m).symm)
  rw [hammingNorm_prod_eq_sum, hammingNorm_prod_eq_sum, hammingNorm_prod_eq_sum,
    ← eqv.sum_comp, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · congr 1; ext t; simp only [eqv, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply,
      blockVec_apply, fstHalfBlocks_apply]; rfl
  · congr 1; ext t; simp only [eqv, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
      blockVec_apply, sndHalfBlocks_apply]; rfl

/-- Expected merged list size `(L₁.card * L₂.card) / q ^ l` for `L₁ = L₂ = R^m_r` with
`w = z - 2` (`main.tex:628, 639, 642`). -/
theorem enum_expected_merged_list_card (F : Type*) [Semiring F] [Nontrivial F] [DecidableEq F]
    {m r z l : ℕ} (hz : 2 ≤ z) (q : ℝ) :
    let L₁ := enumCandidateFinset F m (z - 2) r
    let L₂ := enumCandidateFinset F m (z - 2) r
    (L₁.card : ℝ) = (Nat.choose m r : ℝ) * (z - 2 : ℝ) ^ r ∧
      ((L₁.card : ℝ) * (L₂.card : ℝ)) / q ^ l =
        (Nat.choose m r : ℝ) ^ 2 * (z - 2 : ℝ) ^ (2 * r) / q ^ l := by
  dsimp only; rw [card_enumCandidateFinset]; push_cast [Nat.cast_sub hz]
  refine ⟨rfl, ?_⟩; congr 1; rw [show 2 * r = r + r by ring, pow_add]; ring

end EnumerationCandidates

section EnumerationBasedISD

/-- Row partition equivalence `Fin (2 * n - k - l) ⊕ Fin l ≃ Fin (n + (n - k))` for the
quasi-systematic form of `regularH` (`main.tex:584-586`, `alg:EnBased`). -/
def enumRowEquiv {n k l : ℕ} (hk : k ≤ n) (hkl : k + l ≤ 2 * n) :
    Fin (2 * n - k - l) ⊕ Fin l ≃ Fin (n + (n - k)) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Definitional unfolding of `enumRowEquiv`. -/
theorem enumRowEquiv_def {n k l : ℕ} (hk : k ≤ n) (hkl : k + l ≤ 2 * n) :
    enumRowEquiv hk hkl = finSumFinEquiv.trans (finCongr (by omega)) := by rfl

/-- Column partition equivalence reindexing `Fin (2 * n - k - l) ⊕ (Fin (k + l) ⊕ (Fin n × Fin w))`
into `(Fin n ⊕ Fin n) ⊕ (Fin n × Fin w)` (`main.tex:591-595`). -/
def enumColEquiv {n k l w : ℕ} (hkl : k + l ≤ 2 * n) :
    Fin (2 * n - k - l) ⊕ (Fin (k + l) ⊕ (Fin n × Fin w)) ≃
      (Fin n ⊕ Fin n) ⊕ (Fin n × Fin w) :=
  (Equiv.sumAssoc (Fin (2 * n - k - l)) (Fin (k + l)) (Fin n × Fin w)).symm.trans
    (Equiv.sumCongr
      ((finSumFinEquiv.trans (finCongr (by omega : (2 * n - k - l) + (k + l) = n + n))).trans
        finSumFinEquiv.symm)
      (Equiv.refl (Fin n × Fin w)))

/-- Definitional unfolding of `enumColEquiv`. -/
theorem enumColEquiv_def {n k l w : ℕ} (hkl : k + l ≤ 2 * n) :
    enumColEquiv (w := w) hkl =
      (Equiv.sumAssoc (Fin (2 * n - k - l)) (Fin (k + l)) (Fin n × Fin w)).symm.trans
        (Equiv.sumCongr
          ((finSumFinEquiv.trans (finCongr (by omega : (2 * n - k - l) + (k + l) = n + n))).trans
            finSumFinEquiv.symm)
          (Equiv.refl (Fin n × Fin w))) := by rfl

@[simp]
theorem enumColEquiv_inr_inr {n k l w : ℕ} (hkl : k + l ≤ 2 * n) (bt : Fin n × Fin w) :
    enumColEquiv hkl (Sum.inr (Sum.inr bt)) = Sum.inr bt := by simp [enumColEquiv_def]

/-- When `k + l ≤ n`, the middle `Fin (k + l)` block of `enumColEquiv` maps to the last `k + l`
second-column indices `e''_{n - (k + l) + v}` (`main.tex:593-595`). -/
theorem enumColEquiv_inr_inl_of_le {n k l w : ℕ} (hkl : k + l ≤ 2 * n) (hkl_n : k + l ≤ n)
    (v : Fin (k + l)) :
    enumColEquiv (w := w) hkl (Sum.inr (Sum.inl v)) =
      Sum.inl (Sum.inr ⟨n - (k + l) + v.1, by omega⟩) := by
  simp only [enumColEquiv_def, Equiv.trans_apply, Equiv.sumAssoc_symm_apply_inr_inl,
    Equiv.sumCongr_apply, Sum.map_inl]
  congr 1; apply finSumFinEquiv.injective
  simp only [Equiv.apply_symm_apply, finCongr_apply, finSumFinEquiv_apply_right]
  ext; dsimp; omega

/-- Reconstructs `ẽ = P⁻¹(e₁, (0, y))` in enumeration-based ISD (`alg:EnBased`,
`main.tex:599, 620`). -/
def enumRecoverVec {F : Type*} [Zero F] {n k l z : ℕ} (hkl : k + l ≤ 2 * n)
    (P : BiregularPerm n z) (e₁ : Fin (2 * n - k - l) → F)
    (y : Fin n × Fin (z - 2) → F) : Fin n × Fin z → F :=
  Sum.elim e₁ (Sum.elim 0 y) ∘ (enumColEquiv hkl).symm ∘ P.toEquiv.symm

/-- Definitional unfolding of `enumRecoverVec`. -/
theorem enumRecoverVec_def {F : Type*} [Zero F] {n k l z : ℕ} (hkl : k + l ≤ 2 * n)
    (P : BiregularPerm n z) (e₁ : Fin (2 * n - k - l) → F)
    (y : Fin n × Fin (z - 2) → F) :
    enumRecoverVec hkl P e₁ y =
      Sum.elim e₁ (Sum.elim 0 y) ∘ (enumColEquiv hkl).symm ∘ P.toEquiv.symm := by rfl

@[simp]
theorem enumRecoverVec_apply {F : Type*} [Zero F] {n k l z : ℕ} (hkl : k + l ≤ 2 * n)
    (P : BiregularPerm n z) (e₁ : Fin (2 * n - k - l) → F)
    (y : Fin n × Fin (z - 2) → F) (col : Fin n × Fin z) :
    enumRecoverVec hkl P e₁ y col =
      Sum.elim e₁ (Sum.elim 0 y) ((enumColEquiv hkl).symm (P.toEquiv.symm col)) := by rfl

private theorem hammingNorm_sumElim {F α β : Type*} [Zero F] [DecidableEq F]
    [Fintype α] [Fintype β] (u : α → F) (v : β → F) :
    hammingNorm (Sum.elim u v) = hammingNorm u + hammingNorm v := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  congr 1

/-- Hamming weight of `enumRecoverVec hkl P e₁ y` equals `hammingNorm e₁ + hammingNorm y`. -/
theorem hammingNorm_enumRecoverVec {F : Type*} [Zero F] [DecidableEq F] {n k l z : ℕ}
    (hkl : k + l ≤ 2 * n) (P : BiregularPerm n z) (e₁ : Fin (2 * n - k - l) → F)
    (y : Fin n × Fin (z - 2) → F) :
    hammingNorm (enumRecoverVec hkl P e₁ y) = hammingNorm e₁ + hammingNorm y := by
  rw [enumRecoverVec_def, ← Function.comp_assoc, hammingNorm_comp_equiv, hammingNorm_comp_equiv,
    hammingNorm_sumElim, hammingNorm_sumElim]
  have hzero : hammingNorm (0 : Fin (k + l) → F) = 0 := by simp [hammingNorm]
  rw [hzero, zero_add]

private theorem submatrix_mulVec_comp_symm {F ρ₁ ρ₂ κ₁ κ₂ : Type*} [Semiring F]
    [Fintype κ₁] [Fintype κ₂] (M : Matrix ρ₂ κ₂ F) (er : ρ₁ ≃ ρ₂) (ec : κ₁ ≃ κ₂) (v : κ₁ → F) :
    (M *ᵥ (v ∘ ec.symm)) ∘ er = M.submatrix er ec *ᵥ v := by
  ext r; simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [← ec.sum_comp]; simp

/-- Quasi-systematic recovery correctness for enumeration-based ISD (`alg:EnBased`,
`main.tex:583-625`): if an invertible row matrix `Q` puts `regularHPermuted H r P` into
quasi-systematic block form `Matrix.fromBlocks 1 H₁ 0 H₂` with
`(Q *ᵥ regularS s) ∘ enumRowEquiv hk hkl = Sum.elim s₁ s₂`, and `y ∈ enumCandidateSet F n (z - 2) p`
(`p ≤ n`) satisfies `H₂ *ᵥ Sum.elim 0 y = s₂` while
`e₁ := s₁ - H₁ *ᵥ Sum.elim 0 y` has `hammingNorm e₁ = n - p`, then `x := enumRecoverVec hkl P e₁ y`
satisfies `regularH H r *ᵥ x = regularS s`, `hammingNorm x = n`, `IsLightRegular x`, and
`x ∈ regSDSolutions (regularH H r) (regularS s)`. -/
theorem enum_recover_correct {F : Type*} [CommRing F] [Nontrivial F] [DecidableEq F]
    {n k l p z : ℕ} (hk : k ≤ n) (hkl : k + l ≤ 2 * n) (hp : p ≤ n)
    (H : Matrix (Fin (n - k)) (Fin n) F) (r : Fin z → F) (s : Fin (n - k) → F)
    (P : BiregularPerm n z)
    {Q : Matrix (Fin (n + (n - k))) (Fin (n + (n - k))) F} (hQ : IsUnit Q)
    {H₁ : Matrix (Fin (2 * n - k - l)) (Fin (k + l) ⊕ (Fin n × Fin (z - 2))) F}
    {H₂ : Matrix (Fin l) (Fin (k + l) ⊕ (Fin n × Fin (z - 2))) F}
    (hsys : (Q * regularHPermuted H r P).submatrix (enumRowEquiv hk hkl) (enumColEquiv hkl) =
      Matrix.fromBlocks 1 H₁ 0 H₂)
    {s₁ : Fin (2 * n - k - l) → F} {s₂ : Fin l → F}
    (hs : (Q *ᵥ regularS s) ∘ enumRowEquiv hk hkl = Sum.elim s₁ s₂)
    {y : Fin n × Fin (z - 2) → F} (hy_mem : y ∈ enumCandidateSet F n (z - 2) p)
    (hy_sol : H₂ *ᵥ Sum.elim 0 y = s₂)
    (he₁_wt : hammingNorm (s₁ - H₁ *ᵥ Sum.elim 0 y) = n - p) :
    let e₁ := s₁ - H₁ *ᵥ Sum.elim 0 y
    let x := enumRecoverVec hkl P e₁ y
    regularH H r *ᵥ x = regularS s ∧
      hammingNorm x = n ∧
      IsLightRegular x ∧
      x ∈ regSDSolutions (regularH H r) (regularS s) := by
  dsimp only
  let e₁ := s₁ - H₁ *ᵥ Sum.elim 0 y
  have hQmul : (Q *ᵥ (regularH H r *ᵥ enumRecoverVec hkl P e₁ y)) ∘ enumRowEquiv hk hkl =
      (Q *ᵥ regularS s) ∘ enumRowEquiv hk hkl := by
    rw [enumRecoverVec_def, ← Function.comp_assoc, regularH_mulVec_comp_toEquiv_symm,
      Matrix.mulVec_mulVec, submatrix_mulVec_comp_symm, hsys, Matrix.fromBlocks_mulVec,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec, Matrix.zero_mulVec, zero_add,
      hy_sol, hs]
    change Sum.elim (s₁ - H₁ *ᵥ Sum.elim 0 y + H₁ *ᵥ Sum.elim 0 y) s₂ = Sum.elim s₁ s₂
    rw [sub_add_cancel]
  have hQeq : Q *ᵥ (regularH H r *ᵥ enumRecoverVec hkl P e₁ y) = Q *ᵥ regularS s := by
    ext idx
    obtain ⟨u, rfl⟩ := (enumRowEquiv hk hkl).surjective idx
    exact congrFun hQmul u
  have hx_sol : regularH H r *ᵥ enumRecoverVec hkl P e₁ y = regularS s := by
    obtain ⟨uQ, rfl⟩ := hQ
    have hu := congrArg (fun v ↦ Units.val (uQ⁻¹) *ᵥ v) hQeq
    simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc] using hu
  have hx_wt : hammingNorm (enumRecoverVec hkl P e₁ y) = n := by
    rw [hammingNorm_enumRecoverVec, he₁_wt, (mem_enumCandidateSet_iff.mp hy_mem).2.1,
      Nat.sub_add_cancel hp]
  have hlight := isLightRegular_of_regularH_of_hammingNorm_le hx_sol hx_wt.le
  exact ⟨hx_sol, hx_wt, hlight, mem_regSDSolutions_iff.mpr ⟨hlight.isRegular, hx_sol⟩⟩

/-- Predicate for a bi-regular permutation `P` placing `r` blocks of each half into `e'''` and
setting `e'' = 0` on the last `k + l` blocks (`main.tex:630-635`). -/
def IsEnumGoodPerm {m z : ℕ} (k l r : ℕ) (j₀ : Fin (2 * m) → Fin z)
    (P : BiregularPerm (2 * m) z) : Prop :=
  (Finset.univ.filter fun i : Fin m ↦
      j₀ ⟨i.1, by omega⟩ ≠ P.firstCol ⟨i.1, by omega⟩ ∧
      j₀ ⟨i.1, by omega⟩ ≠ P.secondCol ⟨i.1, by omega⟩).card = r ∧
  (Finset.univ.filter fun i : Fin m ↦
      j₀ ⟨m + i.1, by omega⟩ ≠ P.firstCol ⟨m + i.1, by omega⟩ ∧
      j₀ ⟨m + i.1, by omega⟩ ≠ P.secondCol ⟨m + i.1, by omega⟩).card = r ∧
  (∀ b : Fin (2 * m), 2 * m - (k + l) ≤ b.1 → j₀ b ≠ P.secondCol b)

/-- Definitional unfolding of `IsEnumGoodPerm`. -/
theorem isEnumGoodPerm_def {m z : ℕ} (k l r : ℕ) (j₀ : Fin (2 * m) → Fin z)
    (P : BiregularPerm (2 * m) z) :
    IsEnumGoodPerm k l r j₀ P =
      ((Finset.univ.filter fun i : Fin m ↦
          j₀ ⟨i.1, by omega⟩ ≠ P.firstCol ⟨i.1, by omega⟩ ∧
          j₀ ⟨i.1, by omega⟩ ≠ P.secondCol ⟨i.1, by omega⟩).card = r ∧
      (Finset.univ.filter fun i : Fin m ↦
          j₀ ⟨m + i.1, by omega⟩ ≠ P.firstCol ⟨m + i.1, by omega⟩ ∧
          j₀ ⟨m + i.1, by omega⟩ ≠ P.secondCol ⟨m + i.1, by omega⟩).card = r ∧
      (∀ b : Fin (2 * m), 2 * m - (k + l) ≤ b.1 → j₀ b ≠ P.secondCol b)) := by rfl

@[simp]
theorem isEnumGoodPerm_iff {m z : ℕ} {k l r : ℕ} {j₀ : Fin (2 * m) → Fin z}
    {P : BiregularPerm (2 * m) z} :
    IsEnumGoodPerm k l r j₀ P ↔
      (Finset.univ.filter fun i : Fin m ↦
          j₀ ⟨i.1, by omega⟩ ≠ P.firstCol ⟨i.1, by omega⟩ ∧
          j₀ ⟨i.1, by omega⟩ ≠ P.secondCol ⟨i.1, by omega⟩).card = r ∧
      (Finset.univ.filter fun i : Fin m ↦
          j₀ ⟨m + i.1, by omega⟩ ≠ P.firstCol ⟨m + i.1, by omega⟩ ∧
          j₀ ⟨m + i.1, by omega⟩ ≠ P.secondCol ⟨m + i.1, by omega⟩).card = r ∧
      (∀ b : Fin (2 * m), 2 * m - (k + l) ≤ b.1 → j₀ b ≠ P.secondCol b) := by rfl

/-- Decidability of `IsEnumGoodPerm`. -/
instance instDecidablePredIsEnumGoodPerm {m z : ℕ} (k l r : ℕ) (j₀ : Fin (2 * m) → Fin z) :
    DecidablePred (IsEnumGoodPerm k l r j₀) := fun P ↦
  decidable_of_iff _ (isEnumGoodPerm_iff (P := P)).symm

private theorem hammingNorm_thirdCol_block {F : Type*} [Semiring F] [Nontrivial F] [DecidableEq F]
    {n z : ℕ} (r_emb : Fin z ↪ F) {e : Fin n → F} {j₀ : Fin n → Fin z}
    (hj₀ : ∀ b : Fin n, e b = r_emb (j₀ b)) (P : BiregularPerm n z) (b : Fin n) :
    hammingNorm (fun t : Fin (z - 2) ↦ expandVec r_emb e (P.toEquiv (Sum.inr (b, t)))) =
      if j₀ b ≠ P.firstCol b ∧ j₀ b ≠ P.secondCol b then 1 else 0 := by
  classical
  obtain ⟨u, hu⟩ := P.toEquiv.surjective (b, j₀ b)
  rcases u with (b' | b') | ⟨b', t₀⟩
  · simp only [BiregularPerm.toEquiv_inl_inl, Prod.mk.injEq] at hu
    rcases hu with ⟨rfl, hfirst⟩
    have hzero : ∀ t : Fin (z - 2), expandVec r_emb e (P.toEquiv (Sum.inr (b', t))) = 0 :=
      fun t ↦ by simp [hj₀ b', ← hfirst, r_emb.injective.eq_iff, thirdCol_ne_firstCol P b' t]
    rw [show (fun t ↦ expandVec r_emb e (P.toEquiv (Sum.inr (b', t)))) = 0 from funext hzero]
    rw [← hfirst]; simp [hammingNorm]
  · simp only [BiregularPerm.toEquiv_inl_inr, Prod.mk.injEq] at hu
    rcases hu with ⟨rfl, hsec⟩
    have hzero : ∀ t : Fin (z - 2), expandVec r_emb e (P.toEquiv (Sum.inr (b', t))) = 0 :=
      fun t ↦ by simp [hj₀ b', ← hsec, r_emb.injective.eq_iff, thirdCol_ne_secondCol P b' t]
    rw [show (fun t ↦ expandVec r_emb e (P.toEquiv (Sum.inr (b', t)))) = 0 from funext hzero]
    rw [← hsec]; simp [hammingNorm]
  · simp only [BiregularPerm.toEquiv_inr, Prod.mk.injEq] at hu
    rcases hu with ⟨rfl, hthird⟩
    have hne1 : j₀ b' ≠ P.firstCol b' := hthird ▸ thirdCol_ne_firstCol P b' t₀
    have hne2 : j₀ b' ≠ P.secondCol b' := hthird ▸ thirdCol_ne_secondCol P b' t₀
    have hfilt : (Finset.univ.filter fun t : Fin (z - 2) ↦
        expandVec r_emb e (P.toEquiv (Sum.inr (b', t))) ≠ 0) = {t₀} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        BiregularPerm.toEquiv_inr, expandVec_apply, hj₀ b', ← hthird, r_emb.injective.eq_iff,
        ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
      have heq : P.toEquiv (Sum.inr (b', t)) = P.toEquiv (Sum.inr (b', t₀)) := by
        rw [BiregularPerm.toEquiv_inr, BiregularPerm.toEquiv_inr, h]
      exact (Prod.mk.inj (Sum.inr.inj (P.toEquiv.injective heq))).2
    rw [ite_eq_left_iff.mpr fun hc ↦ False.elim (hc ⟨hne1, hne2⟩)]
    simp only [hammingNorm]; rw [hfilt, Finset.card_singleton]

/-- Converse completeness of enumeration-based ISD (`alg:EnBased`, `main.tex:590-625, 630-632`):
for `n = 2 * m` and `p = 2 * r`, if `e ∈ resSDSolutions H s (Set.range r_emb)` has coordinate
indices `j₀` and `P` satisfies `IsEnumGoodPerm k l r j₀ P`, then under the quasi-systematic
form of `regularHPermuted H r_emb P`, the `Fin (k + l)` middle slice of
`expandVec r_emb e ∘ P.toEquiv` is `0`, the two `m`-block halves of the `e'''` tail `y` lie in
`enumCandidateFinset F m (z - 2) r`, `H₂ *ᵥ Sum.elim 0 y = s₂`, `s₁ - H₁ *ᵥ Sum.elim 0 y` has
Hamming weight `2 * m - 2 * r`, and `enumRecoverVec` reconstructs `expandVec r_emb e`. -/
theorem enum_recover_of_isEnumGoodPerm {F : Type*} [CommRing F] [Nontrivial F] [DecidableEq F]
    {m k l r z : ℕ} (hk : k ≤ 2 * m) (hkl : k + l ≤ 2 * m)
    (H : Matrix (Fin (2 * m - k)) (Fin (2 * m)) F) (r_emb : Fin z ↪ F)
    (s : Fin (2 * m - k) → F) {e : Fin (2 * m) → F}
    (he : e ∈ resSDSolutions H s (Set.range r_emb))
    {j₀ : Fin (2 * m) → Fin z} (hj₀ : ∀ b : Fin (2 * m), e b = r_emb (j₀ b))
    {P : BiregularPerm (2 * m) z} (hP : IsEnumGoodPerm k l r j₀ P)
    (Q : Matrix (Fin (2 * m + (2 * m - k))) (Fin (2 * m + (2 * m - k))) F)
    {H₁ : Matrix (Fin (2 * (2 * m) - k - l)) (Fin (k + l) ⊕ (Fin (2 * m) × Fin (z - 2))) F}
    {H₂ : Matrix (Fin l) (Fin (k + l) ⊕ (Fin (2 * m) × Fin (z - 2))) F}
    (hsys : (Q * regularHPermuted H r_emb P).submatrix
      (enumRowEquiv hk (by omega : k + l ≤ 2 * (2 * m)))
      (enumColEquiv (by omega : k + l ≤ 2 * (2 * m))) = Matrix.fromBlocks 1 H₁ 0 H₂)
    {s₁ : Fin (2 * (2 * m) - k - l) → F} {s₂ : Fin l → F}
    (hs : (Q *ᵥ regularS s) ∘ enumRowEquiv hk (by omega : k + l ≤ 2 * (2 * m)) = Sum.elim s₁ s₂) :
    let hkl' : k + l ≤ 2 * (2 * m) := by omega
    let w := expandVec r_emb e ∘ P.toEquiv ∘ enumColEquiv hkl'
    let e_mid : Fin (k + l) → F := fun v ↦ w (Sum.inr (Sum.inl v))
    let y : Fin (2 * m) × Fin (z - 2) → F := fun bt ↦ w (Sum.inr (Sum.inr bt))
    let e₁ := s₁ - H₁ *ᵥ Sum.elim 0 y
    e_mid = 0 ∧
      fstHalfBlocks y ∈ enumCandidateFinset F m (z - 2) r ∧
      sndHalfBlocks y ∈ enumCandidateFinset F m (z - 2) r ∧
      H₂ *ᵥ Sum.elim 0 y = s₂ ∧
      hammingNorm e₁ = 2 * m - 2 * r ∧
      enumRecoverVec hkl' P e₁ y = expandVec r_emb e := by
  classical
  dsimp only
  let hkl' : k + l ≤ 2 * (2 * m) := by omega
  let w := expandVec r_emb e ∘ P.toEquiv ∘ enumColEquiv hkl'
  let e₁_true : Fin (2 * (2 * m) - k - l) → F := fun u ↦ w (Sum.inl u)
  let e_mid : Fin (k + l) → F := fun v ↦ w (Sum.inr (Sum.inl v))
  let y : Fin (2 * m) × Fin (z - 2) → F := fun bt ↦ w (Sum.inr (Sum.inr bt))
  have hP' := isEnumGoodPerm_iff.mp hP
  have he_mid : e_mid = 0 := by
    ext v
    change expandVec r_emb e (P.toEquiv (enumColEquiv hkl' (Sum.inr (Sum.inl v)))) = 0
    rw [enumColEquiv_inr_inl_of_le hkl' hkl v, BiregularPerm.toEquiv_inl_inr, expandVec_apply]
    have hsec := hP'.2.2 ⟨2 * m - (k + l) + v.1, by omega⟩ (by dsimp; omega)
    simp [hj₀, r_emb.injective.eq_iff, hsec.symm]
  have hw_eq : w = Sum.elim e₁_true (Sum.elim 0 y) := by
    ext u; rcases u with u₁ | (v | bt)
    · rfl
    · exact congrFun he_mid v
    · rfl
  have hy_val : ∀ (b : Fin (2 * m)) (t : Fin (z - 2)),
      y (b, t) = expandVec r_emb e (P.toEquiv (Sum.inr (b, t))) := fun b t ↦ by simp [y, w]
  have hy_01 : ∀ (b : Fin (2 * m)) (t : Fin (z - 2)), y (b, t) = 0 ∨ y (b, t) = 1 := fun b t ↦ by
    rw [hy_val]; simp only [BiregularPerm.toEquiv_inr, expandVec_apply]; split_ifs <;> simp
  have hy_blk : ∀ b : Fin (2 * m), hammingNorm (blockVec y b) =
      if j₀ b ≠ P.firstCol b ∧ j₀ b ≠ P.secondCol b then 1 else 0 := fun b ↦ by
    have hfun : blockVec y b = fun t ↦ expandVec r_emb e (P.toEquiv (Sum.inr (b, t))) := by
      ext t; rw [blockVec_apply]; exact hy_val b t
    rw [hfun, hammingNorm_thirdCol_block r_emb hj₀ P b]
  have hy₁_mem : fstHalfBlocks y ∈ enumCandidateFinset F m (z - 2) r := by
    rw [mem_enumCandidateFinset_iff, mem_enumCandidateSet_iff]
    have hblk1 : ∀ i : Fin m, blockVec (fstHalfBlocks y) i = blockVec y ⟨i.1, by omega⟩ :=
      fun i ↦ by ext t; simp [blockVec_apply]
    refine ⟨fun i ↦ by rw [hblk1, hy_blk]; split_ifs <;> omega, ?_,
      fun i t ↦ hy_01 ⟨i.1, by omega⟩ t⟩
    rw [hammingNorm_prod_eq_sum]; simp_rw [hblk1, hy_blk]; simpa using hP'.1
  have hy₂_mem : sndHalfBlocks y ∈ enumCandidateFinset F m (z - 2) r := by
    rw [mem_enumCandidateFinset_iff, mem_enumCandidateSet_iff]
    have hblk2 : ∀ i : Fin m, blockVec (sndHalfBlocks y) i = blockVec y ⟨m + i.1, by omega⟩ :=
      fun i ↦ by ext t; simp [blockVec_apply]
    refine ⟨fun i ↦ by rw [hblk2, hy_blk]; split_ifs <;> omega, ?_,
      fun i t ↦ hy_01 ⟨m + i.1, by omega⟩ t⟩
    rw [hammingNorm_prod_eq_sum]; simp_rw [hblk2, hy_blk]; simpa using hP'.2.1
  have hreg := mem_regSDSolutions_iff.mp (expandVec_mem_regSDSolutions_iff.mpr he)
  have hrec_true : enumRecoverVec hkl' P e₁_true y = expandVec r_emb e := by
    ext col; simp [enumRecoverVec_apply, ← hw_eq, w]
  have hblock_eq : Matrix.fromBlocks 1 H₁ 0 H₂ *ᵥ Sum.elim e₁_true (Sum.elim 0 y) =
      Sum.elim s₁ s₂ := by
    rw [← hsys, ← hw_eq, ← submatrix_mulVec_comp_symm]
    have hw_comp : w ∘ (enumColEquiv hkl').symm = expandVec r_emb e ∘ P.toEquiv := by
      ext u; simp [w]
    have hx_comp : (expandVec r_emb e ∘ P.toEquiv) ∘ P.toEquiv.symm = expandVec r_emb e := by
      ext col; simp
    rw [hw_comp, ← Matrix.mulVec_mulVec, ← regularH_mulVec_comp_toEquiv_symm, hx_comp, hreg.2, hs]
  rw [Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, zero_add] at hblock_eq
  have he₁_rel : e₁_true + H₁ *ᵥ Sum.elim 0 y = s₁ := funext fun u ↦ congrFun hblock_eq (Sum.inl u)
  have hy_sol : H₂ *ᵥ Sum.elim 0 y = s₂ := funext fun u ↦ congrFun hblock_eq (Sum.inr u)
  have he₁_eq : s₁ - H₁ *ᵥ Sum.elim 0 y = e₁_true := sub_eq_iff_eq_add.mpr he₁_rel.symm
  have hy_wt : hammingNorm y = 2 * r := by
    rw [hammingNorm_eq_add_halfBlocks,
      (mem_enumCandidateSet_iff.mp (mem_enumCandidateFinset_iff.mp hy₁_mem)).2.1,
      (mem_enumCandidateSet_iff.mp (mem_enumCandidateFinset_iff.mp hy₂_mem)).2.1, two_mul]
  have he₁_wt : hammingNorm e₁_true = 2 * m - 2 * r := by
    have htot := hreg.1.hammingNorm_eq
    rw [← hrec_true, hammingNorm_enumRecoverVec, hy_wt] at htot; omega
  rw [he₁_eq]
  exact ⟨he_mid, hy₁_mem, hy₂_mem, hy_sol, he₁_wt, hrec_true⟩

private theorem card_powersetCard_filter_inter_card {m s i : ℕ} (A : Finset (Fin m)) (hi : i ≤ s) :
    (((Finset.univ : Finset (Fin m)).powersetCard s).filter fun S ↦ (S ∩ A).card = i).card =
      Nat.choose A.card i * Nat.choose (m - A.card) (s - i) := by
  classical
  have hcompl : (Finset.univ \ A).card = m - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
  rw [← hcompl, ← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
  refine Finset.card_bij (fun S _ ↦ (S ∩ A, S \ A)) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    have hpart := Finset.card_inter_add_card_sdiff S A
    simp only [Finset.mem_product, Finset.mem_powersetCard]
    exact ⟨⟨Finset.inter_subset_right, hS.2⟩,
      ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) (Subset.refl A), by omega⟩⟩
  · intro S₁ _ S₂ _ heq; ext x
    have hx1 := Finset.ext_iff.mp (congrArg Prod.fst heq) x
    have hx2 := Finset.ext_iff.mp (congrArg Prod.snd heq) x
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hx1 hx2
    by_cases hxA : x ∈ A <;> tauto
  · rintro ⟨U, V⟩ hUV
    simp only [Finset.mem_product, Finset.mem_powersetCard] at hUV
    have hdisj : Disjoint U V := Finset.disjoint_left.mpr fun x hxU hxV ↦
      (Finset.mem_sdiff.mp (hUV.2.1 hxV)).2 (hUV.1.1 hxU)
    have hcap : (U ∪ V) ∩ A = U := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hx, hxA⟩ ↦ hx.elim id fun hxV ↦
          False.elim ((Finset.mem_sdiff.mp (hUV.2.1 hxV)).2 hxA),
        fun hxU ↦ ⟨Or.inl hxU, hUV.1.1 hxU⟩⟩
    have hsdiff : (U ∪ V) \ A = V := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨hx, hnA⟩ ↦ hx.elim (fun hxU ↦ False.elim (hnA (hUV.1.1 hxU))) id,
        fun hxV ↦ ⟨Or.inr hxV, (Finset.mem_sdiff.mp (hUV.2.1 hxV)).2⟩⟩
    refine ⟨U ∪ V, ?_, Prod.ext hcap hsdiff⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      Finset.card_union_of_disjoint hdisj, hUV.1.2, hUV.2.2, Nat.add_sub_cancel' hi, hcap, and_self]

private theorem sum_choose_mul_choose_eq {a b s : ℕ} :
    ∑ i ∈ Finset.range (s + 1), Nat.choose a i * Nat.choose b (s - i) = Nat.choose (a + b) s := by
  rw [Nat.add_choose_eq]
  exact Finset.sum_bij (fun i _ ↦ (i, s - i))
    (fun i hi ↦ Finset.mem_antidiagonal.mpr (by rw [Finset.mem_range] at hi; omega))
    (fun _ _ _ _ h ↦ congrArg Prod.fst h)
    (fun ⟨i, j⟩ hij ↦ ⟨i, Finset.mem_range.mpr (by rw [Finset.mem_antidiagonal] at hij; omega),
      Prod.ext rfl (by rw [Finset.mem_antidiagonal] at hij; dsimp; omega)⟩)
    (fun _ _ ↦ rfl)

/-- Normalization of `P_i` when `k + l ≥ n / 2` (`main.tex:634`). -/
theorem enum_hypergeom_sum_ge_half {m r k l : ℕ} (hr : r ≤ m) (hkl_ge : m ≤ k + l)
    (hkl_le : k + l ≤ 2 * m) :
    ∑ i ∈ Finset.range (m - r + 1),
      (Nat.choose (k + l - m) i * Nat.choose (2 * m - k - l) (m - r - i) : ℝ) /
        Nat.choose m r = 1 := by
  have hsum : (∑ i ∈ Finset.range (m - r + 1),
      (Nat.choose (k + l - m) i * Nat.choose (2 * m - k - l) (m - r - i) : ℝ)) =
      (Nat.choose m r : ℝ) := by
    exact_mod_cast (by
      rw [sum_choose_mul_choose_eq, show (k + l - m) + (2 * m - k - l) = m by omega,
        Nat.choose_symm hr])
  rw [← Finset.sum_div, hsum, div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne')]

/-- Normalization of `P'_i` when `k + l ≤ n / 2` (`main.tex:635`). -/
theorem enum_hypergeom_sum_le_half {m r k l : ℕ} (hr : r ≤ m) (hkl : k + l ≤ m) :
    ∑ i ∈ Finset.range (m - r + 1),
      (Nat.choose (k + l) i * Nat.choose (m - k - l) (m - r - i) : ℝ) /
        Nat.choose m r = 1 := by
  have hsum : (∑ i ∈ Finset.range (m - r + 1),
      (Nat.choose (k + l) i * Nat.choose (m - k - l) (m - r - i) : ℝ)) =
      (Nat.choose m r : ℝ) := by
    exact_mod_cast (by
      rw [sum_choose_mul_choose_eq, show (k + l) + (m - k - l) = m by omega, Nat.choose_symm hr])
  rw [← Finset.sum_div, hsum, div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne')]

/-- Algebraic cancellation of `Nat.choose m r` in the Enumeration-Based ISD complexity ratio
(`main.tex:639-640`). -/
theorem enum_complexity_cancel_eq {m r : ℕ} (hr : r ≤ m) (T₀ P₀ denom : ℝ)
    (hP₀ : P₀ ≠ 0) (hdenom : denom ≠ 0) :
    (Nat.choose m r : ℝ) * T₀ /
      (((Nat.choose m r : ℝ) ^ 2 * P₀) * (denom / (Nat.choose m r : ℝ))) =
    T₀ / (P₀ * denom) := by
  have hch : (Nat.choose m r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
  field_simp [hch, hP₀, hdenom]

/-- Full complexity fraction simplification for Enumeration-Based ISD (`main.tex:638-641`):
cancels `Nat.choose m r` across the meet-in-the-middle numerator `T₀` and the success probability
product `P₀ * (P₁ * P₂)`. -/
theorem enum_complexity_ratio_eq {m r k l z : ℕ} (hr : r ≤ m) (q : ℝ) :
    let cardL := (Nat.choose m r : ℝ) * (z - 2 : ℝ) ^ r
    let expCardMerged := (Nat.choose m r : ℝ) ^ 2 * (z - 2 : ℝ) ^ (2 * r) / q ^ l
    let T₀ := (2 * m : ℝ) * max cardL expCardMerged
    let P₀ :=
      (Nat.choose m r : ℝ) ^ 2 * ((z - 2 : ℝ) / z) ^ (2 * r) * ((2 : ℝ) / z) ^ (2 * m - 2 * r)
    let P₁ :=
      ∑ i ∈ Finset.range (m - r + 1),
        (Nat.choose (k + l - m) i * Nat.choose (2 * m - k - l) (m - r - i) : ℝ) /
          Nat.choose m r * (2 : ℝ)⁻¹ ^ i
    let P₂ := (2 : ℝ)⁻¹ ^ (m - r)
    T₀ / (P₀ * (P₁ * P₂)) =
      (2 * m : ℝ) * (2 : ℝ) ^ (m - r) *
        max ((z - 2 : ℝ) ^ r) ((Nat.choose m r : ℝ) * (z - 2 : ℝ) ^ (2 * r) / q ^ l) /
      (((z - 2 : ℝ) / z) ^ (2 * r) * ((2 : ℝ) / z) ^ (2 * m - 2 * r) *
        ∑ i ∈ Finset.range (m - r + 1),
          (Nat.choose (k + l - m) i * Nat.choose (2 * m - k - l) (m - r - i) : ℝ) *
            (2 : ℝ)⁻¹ ^ i) := by
  dsimp only
  have hch_pos : (0 : ℝ) < Nat.choose m r := Nat.cast_pos.mpr (Nat.choose_pos hr)
  have hch_ne : (Nat.choose m r : ℝ) ≠ 0 := hch_pos.ne'
  set M := max ((z - 2 : ℝ) ^ r) ((Nat.choose m r : ℝ) * (z - 2 : ℝ) ^ (2 * r) / q ^ l)
  set B := ((z - 2 : ℝ) / z) ^ (2 * r) * ((2 : ℝ) / z) ^ (2 * m - 2 * r)
  set S := ∑ i ∈ Finset.range (m - r + 1),
    (Nat.choose (k + l - m) i * Nat.choose (2 * m - k - l) (m - r - i) : ℝ) * (2 : ℝ)⁻¹ ^ i
  have hmax : max ((Nat.choose m r : ℝ) * (z - 2 : ℝ) ^ r)
      ((Nat.choose m r : ℝ) ^ 2 * (z - 2 : ℝ) ^ (2 * r) / q ^ l) = (Nat.choose m r : ℝ) * M := by
    rw [show (Nat.choose m r : ℝ) ^ 2 * (z - 2 : ℝ) ^ (2 * r) / q ^ l =
        (Nat.choose m r : ℝ) * ((Nat.choose m r : ℝ) * (z - 2 : ℝ) ^ (2 * r) / q ^ l) by ring,
      ← mul_max_of_nonneg _ _ hch_pos.le]
  have hP₁ : (∑ i ∈ Finset.range (m - r + 1),
        (Nat.choose (k + l - m) i * Nat.choose (2 * m - k - l) (m - r - i) : ℝ) /
          Nat.choose m r * (2 : ℝ)⁻¹ ^ i) = S / Nat.choose m r := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hmax, hP₁, inv_pow 2 (m - r)]
  have hden :
      (Nat.choose m r : ℝ) ^ 2 * ((z - 2 : ℝ) / z) ^ (2 * r) * ((2 : ℝ) / z) ^ (2 * m - 2 * r) *
        (S / Nat.choose m r * ((2 : ℝ) ^ (m - r))⁻¹) =
      ((Nat.choose m r : ℝ) * (B * S)) / (2 : ℝ) ^ (m - r) := by
    dsimp only [B]; field_simp [hch_ne]
  rw [hden, div_div_eq_mul_div]
  have hnum : (2 * m : ℝ) * ((Nat.choose m r : ℝ) * M) * (2 : ℝ) ^ (m - r) =
      (Nat.choose m r : ℝ) * ((2 * m : ℝ) * (2 : ℝ) ^ (m - r) * M) := by ring
  rw [hnum, mul_div_mul_left _ _ hch_ne]

private theorem card_half_filter_count {m z r : ℕ} (hr : r ≤ m) (hz : 2 ≤ z)
    (j₀ : Fin m → Fin z) (A : Finset (Fin m)) :
    (Finset.univ.filter fun π : Fin m → Equiv.Perm (Fin z) ↦
      (Finset.univ.filter fun i : Fin m ↦
        j₀ i ≠ π i ⟨0, by omega⟩ ∧ j₀ i ≠ π i ⟨1, by omega⟩).card = r ∧
      ∀ i ∈ A, j₀ i ≠ π i ⟨1, by omega⟩).card =
    ∑ i ∈ Finset.range (m - r + 1),
      Nat.choose A.card i * Nat.choose (m - A.card) (m - r - i) *
        2 ^ (m - r - i) * (z - 2) ^ r * (Nat.factorial (z - 1)) ^ m := by
  classical
  let i₀ : Fin z := ⟨0, by omega⟩
  let i₁ : Fin z := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [Fin.ext_iff, i₀, i₁]
  let Q (S : Finset (Fin m)) (b : Fin m) : Finset (Equiv.Perm (Fin z)) :=
    if b ∈ S then
      if b ∈ A then Finset.univ.filter fun σ ↦ σ.symm (j₀ b) ∈ ({i₀} : Finset (Fin z))
      else Finset.univ.filter fun σ ↦ σ.symm (j₀ b) ∈ ({i₀, i₁} : Finset (Fin z))
    else Finset.univ.filter fun σ ↦ σ.symm (j₀ b) ∈ ({i₀, i₁}ᶜ : Finset (Fin z))
  have hmemQ_iff : ∀ (S : Finset (Fin m)) (π : Fin m → Equiv.Perm (Fin z)),
      (∀ b, π b ∈ Q S b) → ∀ b, b ∈ S ↔ (j₀ b = π b i₀ ∨ j₀ b = π b i₁) := by
    intro S π hpi b; have hpb := hpi b
    by_cases hbS : b ∈ S <;> by_cases hbA : b ∈ A <;>
      simp [Q, hbS, hbA, Equiv.symm_apply_eq] at hpb ⊢ <;> tauto
  have hunion :
      Finset.univ.filter (fun π : Fin m → Equiv.Perm (Fin z) ↦
        (Finset.univ.filter fun i : Fin m ↦ j₀ i ≠ π i i₀ ∧ j₀ i ≠ π i i₁).card = r ∧
        ∀ i ∈ A, j₀ i ≠ π i i₁) =
      (Finset.univ.powersetCard (m - r)).biUnion (fun S ↦ Fintype.piFinset (Q S)) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hcard, hA⟩
      let S := Finset.univ.filter fun i : Fin m ↦ j₀ i = π i i₀ ∨ j₀ i = π i i₁
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun i : Fin m ↦ j₀ i = π i i₀ ∨ j₀ i = π i i₁)
      have hn : (Finset.univ.filter fun i : Fin m ↦ ¬(j₀ i = π i i₀ ∨ j₀ i = π i i₁)) =
          Finset.univ.filter fun i : Fin m ↦ j₀ i ≠ π i i₀ ∧ j₀ i ≠ π i i₁ := by
        ext i; simp [not_or]
      rw [hn, Finset.card_univ, Fintype.card_fin, hcard] at hc
      refine ⟨S, by change (Finset.univ.filter _).card = m - r; omega, fun b ↦ ?_⟩
      by_cases hbS : b ∈ S
      · have hmem := (Finset.mem_filter.mp hbS).2
        by_cases hbA : b ∈ A
        · simp [Q, hbS, hbA, Equiv.symm_apply_eq, hmem.resolve_right (hA b hbA)]
        · simp only [Q, hbS, hbA, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Equiv.symm_apply_eq]; exact hmem
      · have hnot : j₀ b ≠ π b i₀ ∧ j₀ b ≠ π b i₁ := by simpa [S, not_or] using hbS
        simp [Q, hbS, Equiv.symm_apply_eq, hnot.1, hnot.2]
    · rintro ⟨S, hSc, hpi⟩
      have hfilt : (Finset.univ.filter fun i : Fin m ↦ j₀ i ≠ π i i₀ ∧ j₀ i ≠ π i i₁) =
          Finset.univ \ S := by ext b; simp [hmemQ_iff S π hpi b, not_or]
      refine ⟨?_, fun b hbA ↦ ?_⟩
      · rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
          Fintype.card_fin, hSc]; omega
      · have hpb := hpi b
        by_cases hbS : b ∈ S
        · simp only [Q, hbS, hbA, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, Equiv.symm_apply_eq] at hpb
          exact fun heq ↦ h01 ((π b).injective (hpb.symm.trans heq))
        · simp only [Q, hbS, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or,
            Equiv.symm_apply_eq] at hpb; exact hpb.2
  change (Finset.univ.filter fun π : Fin m → Equiv.Perm (Fin z) ↦
    (Finset.univ.filter fun i : Fin m ↦ j₀ i ≠ π i i₀ ∧ j₀ i ≠ π i i₁).card = r ∧
    ∀ i ∈ A, j₀ i ≠ π i i₁).card = _
  rw [hunion, Finset.card_biUnion]
  · have hfix : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - r),
        (Fintype.piFinset (Q S)).card =
        2 ^ (m - r - (S ∩ A).card) * (z - 2) ^ r * (Nat.factorial (z - 1)) ^ m := by
      intro S hS
      have hScard : S.card = m - r := (Finset.mem_powersetCard.mp hS).2
      rw [Fintype.card_piFinset]
      have hqcard : ∀ b : Fin m, (Q S b).card =
          (if b ∈ S then if b ∈ A then 1 else 2 else z - 2) * Nat.factorial (z - 1) := by
        intro b; by_cases hbS : b ∈ S <;> by_cases hbA : b ∈ A
        · simp only [Q, hbS, hbA, ↓reduceIte]
          rw [card_perm_symm_mem (by omega : 0 < z), Finset.card_singleton]
        · simp only [Q, hbS, hbA, ↓reduceIte]
          rw [card_perm_symm_mem (by omega : 0 < z), Finset.card_pair h01]
        · simp only [Q, hbS, ↓reduceIte]
          rw [card_perm_symm_mem (by omega : 0 < z), Finset.card_compl, Finset.card_pair h01,
            Fintype.card_fin]
        · simp only [Q, hbS, ↓reduceIte]
          rw [card_perm_symm_mem (by omega : 0 < z), Finset.card_compl, Finset.card_pair h01,
            Fintype.card_fin]
      simp_rw [hqcard, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]; congr 1
      rw [Finset.prod_ite, Finset.prod_ite]
      have hc2 : (S.filter fun x ↦ x ∉ A).card = m - r - (S ∩ A).card := by
        have h := Finset.card_inter_add_card_sdiff S A
        have h' : S.filter (fun x ↦ x ∉ A) = S \ A := by ext x; simp [Finset.mem_sdiff]
        rw [h']; omega
      have hc3 : (Finset.univ.filter fun x : Fin m ↦ x ∉ S).card = r := by
        have h' : Finset.univ.filter (fun x : Fin m ↦ x ∉ S) = Finset.univ \ S := by
          ext x; simp [Finset.mem_sdiff]
        rw [h', Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
          Fintype.card_fin, hScard]; omega
      simp [hc2, hc3]
    rw [Finset.sum_congr rfl hfix, ← Finset.sum_fiberwise_of_maps_to
      (g := fun S ↦ (S ∩ A).card) (t := Finset.range (m - r + 1))
      (fun S hS ↦ Finset.mem_range.mpr (by
        have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := S) (s₂ := A))
        rw [(Finset.mem_powersetCard.mp hS).2] at hle; omega))]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2],
      Finset.sum_const, smul_eq_mul, card_powersetCard_filter_inter_card A (by omega : i ≤ m - r)]
    ring
  · intro S₁ _ S₂ _ hne; refine Finset.disjoint_left.mpr fun π h1 h2 ↦ hne ?_
    rw [Fintype.mem_piFinset] at h1 h2; ext b
    exact (hmemQ_iff S₁ π h1 b).trans (hmemQ_iff S₂ π h2 b).symm

private theorem card_enumGoodPerm_product {m k l z r : ℕ} (hz : 2 ≤ z)
    (j₀ : Fin (2 * m) → Fin z) :
    let A₁ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 2 * m - (k + l) ≤ i.1
    let A₂ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 2 * m - (k + l) ≤ m + i.1
    (Finset.univ.filter fun P : BiregularPerm (2 * m) z ↦ IsEnumGoodPerm k l r j₀ P).card =
      (Finset.univ.filter fun π : Fin m → Equiv.Perm (Fin z) ↦
        (Finset.univ.filter fun i : Fin m ↦
          j₀ ⟨i.1, by omega⟩ ≠ π i ⟨0, by omega⟩ ∧
          j₀ ⟨i.1, by omega⟩ ≠ π i ⟨1, by omega⟩).card = r ∧
        ∀ i ∈ A₁, j₀ ⟨i.1, by omega⟩ ≠ π i ⟨1, by omega⟩).card *
      (Finset.univ.filter fun π : Fin m → Equiv.Perm (Fin z) ↦
        (Finset.univ.filter fun i : Fin m ↦
          j₀ ⟨m + i.1, by omega⟩ ≠ π i ⟨0, by omega⟩ ∧
          j₀ ⟨m + i.1, by omega⟩ ≠ π i ⟨1, by omega⟩).card = r ∧
        ∀ i ∈ A₂, j₀ ⟨m + i.1, by omega⟩ ≠ π i ⟨1, by omega⟩).card := by
  classical
  dsimp only; rw [← Finset.card_product]
  refine Finset.card_bij
    (fun P _ ↦ (fun i ↦ P.blockPerm ⟨i.1, by omega⟩, fun i ↦ P.blockPerm ⟨m + i.1, by omega⟩))
    ?_ ?_ ?_
  · intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isEnumGoodPerm_def,
      BiregularPerm.firstCol_def, BiregularPerm.secondCol_def] at hP
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨hP.1, fun i hi ↦ hP.2.2 ⟨i.1, by omega⟩ hi⟩,
      ⟨hP.2.1, fun i hi ↦ hP.2.2 ⟨m + i.1, by omega⟩ hi⟩⟩
  · intro P₁ _ P₂ _ heq; refine BiregularPerm.ext (funext fun b ↦ ?_)
    by_cases hb : b.1 < m
    · exact congrFun (congrArg Prod.fst heq) ⟨b.1, hb⟩
    · have hb' : (⟨m + (b.1 - m), by omega⟩ : Fin (2 * m)) = b := Fin.ext (by dsimp; omega)
      simpa [hb'] using congrFun (congrArg Prod.snd heq) ⟨b.1 - m, by omega⟩
  · rintro ⟨π₁, π₂⟩ hmem
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    let π : Fin (2 * m) → Equiv.Perm (Fin z) := fun b ↦
      if hb : b.1 < m then π₁ ⟨b.1, hb⟩ else π₂ ⟨b.1 - m, by omega⟩
    have hπ1 : ∀ i : Fin m, π ⟨i.1, by omega⟩ = π₁ i := fun i ↦ by simp [π, i.2]
    have hπ2 : ∀ i : Fin m, π ⟨m + i.1, by omega⟩ = π₂ i := fun i ↦ by
      simp [π, show ¬ (m + i.1) < m by omega]
    refine ⟨⟨hz, π⟩, ?_, Prod.ext (funext hπ1) (funext hπ2)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isEnumGoodPerm_def,
      BiregularPerm.firstCol_def, BiregularPerm.secondCol_def, hπ1, hπ2]
    refine ⟨hmem.1.1, hmem.2.1, fun b hb ↦ ?_⟩
    by_cases hb' : b.1 < m
    · simpa [π, hb'] using hmem.1.2 ⟨b.1, hb'⟩ hb
    · have hbm : b.1 - m < m := by omega
      have hbeq : (⟨m + (b.1 - m), by omega⟩ : Fin (2 * m)) = b := Fin.ext (by dsimp; omega)
      have hpi := hmem.2.2 ⟨b.1 - m, hbm⟩ (by dsimp; omega)
      have hpb : π b = π₂ ⟨b.1 - m, hbm⟩ := by simp [π, hb']
      rw [hpb, ← congrArg j₀ hbeq]; exact hpi

private lemma enum_half_prob_split {m r z a : ℕ} (hr : r ≤ m) (hz : 2 ≤ z) (_ha : a ≤ m)
    (T : ℕ) (hT : T = ∑ i ∈ Finset.range (m - r + 1),
      Nat.choose a i * Nat.choose (m - a) (m - r - i) *
        2 ^ (m - r - i) * (z - 2) ^ r * (Nat.factorial (z - 1)) ^ m) :
    (T : ℝ) / ((Nat.factorial z : ℝ) ^ m) =
      ((Nat.choose m r : ℝ) * ((z - 2 : ℝ) / z) ^ r * ((2 : ℝ) / z) ^ (m - r)) *
      (∑ i ∈ Finset.range (m - r + 1),
        (Nat.choose a i * Nat.choose (m - a) (m - r - i) : ℝ) / Nat.choose m r *
          (2 : ℝ)⁻¹ ^ i) := by
  have hz0 : (z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac0 : ((Nat.factorial (z - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch0 : (Nat.choose m r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
  have hfac : (Nat.factorial z : ℝ) = (z : ℝ) * (Nat.factorial (z - 1) : ℝ) := by
    obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
    simp [Nat.factorial_succ, Nat.cast_mul]
  rw [hT]; push_cast [Nat.cast_sub hz]; rw [hfac, mul_pow, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hpow2 : (2 : ℝ) ^ (m - r) = (2 : ℝ) ^ (m - r - i) * (2 : ℝ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : i ≤ m - r)]
  have hz_pow : (z : ℝ) ^ m = (z : ℝ) ^ r * (z : ℝ) ^ (m - r) := by
    rw [← pow_add, Nat.add_sub_cancel' hr]
  rw [div_pow, div_pow, inv_pow, inv_eq_one_div, one_div, hpow2, hz_pow]
  field_simp [hz0, hfac0, hch0]

/-- Exact uniform probability over `BiregularPerm (2 * m) z` in Enumeration-Based ISD when
`k + l ≥ n / 2 = m` (`main.tex:630, 633-634`). -/
theorem enum_prob_ge_half {m r k l z : ℕ} (hr : r ≤ m) (hkl_ge : m ≤ k + l)
    (hkl_le : k + l ≤ 2 * m) (hz : 2 ≤ z) (j₀ : Fin (2 * m) → Fin z) :
    let good : Finset (BiregularPerm (2 * m) z) :=
      Finset.univ.filter fun P ↦ IsEnumGoodPerm k l r j₀ P
    let P₀ : ℝ :=
      (Nat.choose m r : ℝ) ^ 2 * ((z - 2 : ℝ) / z) ^ (2 * r) * ((2 : ℝ) / z) ^ (2 * m - 2 * r)
    let P₁ : ℝ :=
      ∑ i ∈ Finset.range (m - r + 1),
        (Nat.choose (k + l - m) i * Nat.choose (2 * m - k - l) (m - r - i) : ℝ) /
          Nat.choose m r * (2 : ℝ)⁻¹ ^ i
    let P₂ : ℝ := (2 : ℝ)⁻¹ ^ (m - r)
    (good.card : ℝ) / (Fintype.card (BiregularPerm (2 * m) z) : ℝ) = P₀ * (P₁ * P₂) := by
  classical
  dsimp only
  rw [card_enumGoodPerm_product hz j₀, card_biregularPerm hz]
  let A₁ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 2 * m - (k + l) ≤ i.1
  let A₂ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 2 * m - (k + l) ≤ m + i.1
  have hA₁ : A₁.card = k + l - m := by
    have hs : A₁ = Finset.image (fun t : Fin (k + l - m) ↦ ⟨t.1 + (2 * m - (k + l)), by omega⟩)
        Finset.univ := by
      ext i; simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.1 - (2 * m - (k + l)), by omega⟩, Fin.ext (by dsimp; omega)⟩,
        fun ⟨t, ht⟩ ↦ by rw [← ht]; dsimp; omega⟩
    rw [hs, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_fin]
  have hA₂ : A₂.card = m := by
    have heq : A₂ = Finset.univ := by ext i; simp [A₂]; omega
    rw [heq, Finset.card_univ, Fintype.card_fin]
  have hc₁ := card_half_filter_count hr hz (fun i ↦ j₀ ⟨i.1, by omega⟩) A₁
  have hc₂ := card_half_filter_count hr hz (fun i ↦ j₀ ⟨m + i.1, by omega⟩) A₂
  rw [hA₁] at hc₁; rw [hA₂] at hc₂
  have hp₁ := enum_half_prob_split hr hz (by omega : k + l - m ≤ m) _ hc₁
  have hp₂ := enum_half_prob_split hr hz (le_refl m) _ hc₂
  rw [Nat.sub_self] at hp₂; rw [show m - (k + l - m) = 2 * m - k - l by omega] at hp₁
  have hp₂_simp :
      ∑ i ∈ Finset.range (m - r + 1),
        (Nat.choose m i * Nat.choose 0 (m - r - i) : ℝ) / Nat.choose m r * (2 : ℝ)⁻¹ ^ i =
      (2 : ℝ)⁻¹ ^ (m - r) := by
    rw [Finset.sum_eq_single (m - r)]
    · have hch0 : (Nat.choose m r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
      simp [Nat.choose_symm hr, hch0]
    · intro i hi hne; rw [Finset.mem_range] at hi
      simp [Nat.choose_eq_zero_of_lt (by omega : 0 < m - r - i)]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self _)))
  rw [hp₂_simp] at hp₂; push_cast
  rw [show (Nat.factorial z : ℝ) ^ (2 * m) =
      (Nat.factorial z : ℝ) ^ m * (Nat.factorial z : ℝ) ^ m by rw [← pow_add, two_mul],
    ← div_mul_div_comm, hp₁, hp₂]
  conv_rhs =>
    rw [show 2 * m - 2 * r = (m - r) + (m - r) by omega, show 2 * r = r + r by ring,
      pow_add (((z : ℝ) - 2) / z), pow_add ((2 : ℝ) / z)]
  ring

/-- Exact uniform probability over `BiregularPerm (2 * m) z` in Enumeration-Based ISD when
`k + l ≤ n / 2 = m` (`main.tex:630, 635`). -/
theorem enum_prob_le_half {m r k l z : ℕ} (hr : r ≤ m) (hkl : k + l ≤ m) (hz : 2 ≤ z)
    (j₀ : Fin (2 * m) → Fin z) :
    let good : Finset (BiregularPerm (2 * m) z) :=
      Finset.univ.filter fun P ↦ IsEnumGoodPerm k l r j₀ P
    let P₀ : ℝ :=
      (Nat.choose m r : ℝ) ^ 2 * ((z - 2 : ℝ) / z) ^ (2 * r) * ((2 : ℝ) / z) ^ (2 * m - 2 * r)
    let P_tail : ℝ :=
      ∑ i ∈ Finset.range (m - r + 1),
        (Nat.choose (k + l) i * Nat.choose (m - k - l) (m - r - i) : ℝ) /
          Nat.choose m r * (2 : ℝ)⁻¹ ^ i
    (good.card : ℝ) / (Fintype.card (BiregularPerm (2 * m) z) : ℝ) = P₀ * P_tail := by
  classical
  dsimp only
  rw [card_enumGoodPerm_product hz j₀, card_biregularPerm hz]
  let A₁ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 2 * m - (k + l) ≤ i.1
  let A₂ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 2 * m - (k + l) ≤ m + i.1
  have hA₁ : A₁.card = 0 := by
    have heq : A₁ = ∅ := by ext i; simp only [A₁, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.notMem_empty, iff_false]; omega
    rw [heq, Finset.card_empty]
  have hA₂ : A₂.card = k + l := by
    have hs : A₂ = Finset.image (fun t : Fin (k + l) ↦ ⟨t.1 + (m - (k + l)), by omega⟩)
        Finset.univ := by
      ext i; simp only [A₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.1 - (m - (k + l)), by omega⟩, Fin.ext (by dsimp; omega)⟩,
        fun ⟨t, ht⟩ ↦ by rw [← ht]; dsimp; omega⟩
    rw [hs, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_fin]
  have hc₁ := card_half_filter_count hr hz (fun i ↦ j₀ ⟨i.1, by omega⟩) A₁
  have hc₂ := card_half_filter_count hr hz (fun i ↦ j₀ ⟨m + i.1, by omega⟩) A₂
  rw [hA₁, Nat.sub_zero] at hc₁; rw [hA₂] at hc₂
  have hp₁ := enum_half_prob_split hr hz (Nat.zero_le m) _ hc₁
  have hp₂ := enum_half_prob_split hr hz hkl _ hc₂
  rw [Nat.sub_zero] at hp₁; rw [show m - (k + l) = m - k - l by omega] at hp₂
  have hp₁_simp :
      ∑ i ∈ Finset.range (m - r + 1),
        (Nat.choose 0 i * Nat.choose m (m - r - i) : ℝ) / Nat.choose m r * (2 : ℝ)⁻¹ ^ i = 1 := by
    rw [Finset.sum_eq_single 0]
    · have hch0 : (Nat.choose m r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
      simp [Nat.choose_symm hr, hch0]
    · intro i _ hne; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hne)]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (Nat.succ_pos _)))
  rw [hp₁_simp, mul_one] at hp₁; push_cast
  rw [show (Nat.factorial z : ℝ) ^ (2 * m) =
      (Nat.factorial z : ℝ) ^ m * (Nat.factorial z : ℝ) ^ m by rw [← pow_add, two_mul],
    ← div_mul_div_comm, hp₁, hp₂]
  conv_rhs =>
    rw [show 2 * m - 2 * r = (m - r) + (m - r) by omega, show 2 * r = r + r by ring,
      pow_add (((z : ℝ) - 2) / z), pow_add ((2 : ℝ) / z)]
  ring

end EnumerationBasedISD

end Papers.arxiv_2604_09292
