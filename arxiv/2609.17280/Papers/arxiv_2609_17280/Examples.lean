module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Holtrup, Jeroen Zuiddam, "Concise
   tensors with maximal symmetries", arXiv:2609.17280, https://arxiv.org/abs/2609.17280.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2609_17280.BoundedRank
public import Papers.arxiv_2609_17280.Defs
public import Papers.arxiv_2609_17280.SliceDefs
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Benchmark tensor examples: unit, direct sum, null algebra, and skew 3-tensor

Explicit conciseness, binding, stabilizer-group, and stabilizer Lie-algebra dimension results for
the diagonal unit tensor (and direct sums of concise tensors), the null algebra tensor, and the
skew-symmetric 3-tensor, built on Mathlib, TauCeti, and PaperLib under standard Lean axioms.

## Main declarations

* `isConcise_unitTensor`, `isBinding_unitTensor`, `finrank_stabLie_unitTensor`,
  `mem_stabilizerSubgroup_unitTensor_iff`, `isConcise_directSumTensor`,
  `finrank_stabLie_directSumTensor`.
* `isConcise_nullAlgebraTensor`, `isBinding_nullAlgebraTensor`,
  `finrank_stabLie_nullAlgebraTensor`.
* `isConcise_skewTensor`, `maxRank_skewTensor`, `not_isBinding_skewTensor`, `scalarGL`,
  `slThreeDiag_mem_stabilizerSubgroup`, `finrank_stabLie_skewTensor`.

## Source correspondence

Formalizes `ex:unit` / `ex:scalar`, `ex:null-algebra`, and `ex:skew` in `arXiv:2609.17280v1`,
Section 1.1.

-/

public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2609_17280

/-! ### Shared slice linear-independence helpers -/

section SliceHelpers

private lemma finrank_sliceSpan_eq_of_linearIndependent {n : ℕ} (m : Fin 3) (T : CubeTensor n)
    (h : LinearIndependent ℂ (slice m T)) :
    Module.finrank ℂ (sliceSpan m T) = n := by
  rw [sliceSpan_def, finrank_span_eq_card h, Fintype.card_fin]

private lemma linearIndependent_slice_of_isConcise {n : ℕ} {T : CubeTensor n} (hT : IsConcise T)
    (m : Fin 3) : LinearIndependent ℂ (slice m T) := by
  have hfin : Module.finrank ℂ (sliceSpan m T) = n :=
    (isConcise_iff_finrank_sliceSpan T).mp hT m
  let f : Fin n → sliceSpan m T := fun k ↦ ⟨slice m T k, slice_mem_sliceSpan m T k⟩
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range f) := by
    intro x _
    have hx : (x : Matrix (Fin n) (Fin n) ℂ) ∈ Submodule.span ℂ (Set.range (slice m T)) := by
      rw [← sliceSpan_def]; exact x.2
    have hmap : (Submodule.span ℂ (Set.range f)).map (sliceSpan m T).subtype =
        Submodule.span ℂ (Set.range (slice m T)) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [← hmap] at hx
    rcases hx with ⟨y, hy, hyx⟩
    rwa [Subtype.ext hyx] at hy
  have hli : LinearIndependent ℂ f :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by simp [hfin])
  exact hli.map' (sliceSpan m T).subtype (Submodule.ker_subtype _)

private lemma eq_zero_of_sum_slice_eq_zero {n : ℕ} {T : CubeTensor n} (hT : IsConcise T)
    (m : Fin 3) {c : Fin n → ℂ} (hc : ∑ k : Fin n, c k • slice m T k = 0) :
    ∀ k : Fin n, c k = 0 :=
  Fintype.linearIndependent_iff.mp (linearIndependent_slice_of_isConcise hT m) c hc

end SliceHelpers

/-! ### Example 1: Diagonal (unit) tensor and direct sums -/

section UnitAndDirectSum

/-- The diagonal unit tensor `E_n` is concise for every `n : ℕ`. -/
theorem isConcise_unitTensor (n : ℕ) : IsConcise (unitTensor n) := by
  rw [isConcise_iff_finrank_sliceSpan]
  intro m
  refine finrank_sliceSpan_eq_of_linearIndependent m (unitTensor n) ?_
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hkk := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M k k) hc
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hkk
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)] at hkk
  · fin_cases m <;> simpa using hkk
  · intro l _ hlk
    fin_cases m <;> simp [hlk, Ne.symm hlk]

/-- The diagonal unit tensor `E_n` is binding for every `n : ℕ`. -/
theorem isBinding_unitTensor (n : ℕ) : IsBinding (unitTensor n) := by
  have hmax (m : Fin 3) : maxRank m (unitTensor n) = n := by
    apply le_antisymm (maxRank_le m (unitTensor n))
    have hsum : ∑ k : Fin n, slice m (unitTensor n) k = (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · match m with
        | 0 => simp
        | 1 => simp
        | 2 => simp [eq_comm]
      · intro k _ hki
        match m with
        | 0 => simp [hki]
        | 1 => simp [Ne.symm hki]
        | 2 =>
          have hne : ¬ (i = j ∧ j = k) := fun h ↦ hki (h.1.trans h.2).symm
          simp [hne]
    have hmem : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ sliceSpan m (unitTensor n) := by
      rw [← hsum]
      exact Submodule.sum_mem _ fun k _ ↦ slice_mem_sliceSpan m (unitTensor n) k
    have hrank : (1 : Matrix (Fin n) (Fin n) ℂ).rank = n := by
      rw [Matrix.rank_one, Fintype.card_fin]
    calc n = (1 : Matrix (Fin n) (Fin n) ℂ).rank := hrank.symm
      _ ≤ maxRank m (unitTensor n) := rank_le_maxRank hmem
  rw [isBinding_iff]
  exact ⟨0, 1, by decide, hmax 0, hmax 1⟩

private lemma tensorCoord_infinitesimalAction_unitTensor {n : ℕ}
    (X : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (i j k : Fin n) :
    tensorCoord (infinitesimalAction X (unitTensor n)) i j k =
      (if j = k then X 0 i j else 0) + (if i = k then X 1 j i else 0) +
        (if i = j then X 2 k i else 0) := by
  rw [tensorCoord_infinitesimalAction]
  simp only [tensorCoord_unitTensor, mul_ite, mul_one, mul_zero]
  congr 1
  · congr 1
    · by_cases hjk : j = k
      · subst hjk; simp [Finset.sum_ite_eq']
      · simp [hjk]
    · by_cases hik : i = k
      · subst hik
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · simp
        · intro p _ hpi; simp [Ne.symm hpi]
      · simp only [hik, ↓reduceIte]
        exact Finset.sum_eq_zero fun p _ ↦ by
          by_cases h1 : i = p <;> by_cases h2 : p = k <;> simp_all
  · by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp
      · intro p _ hpi; simp [Ne.symm hpi]
    · simp [hij]

/-- The stabilizer Lie algebra of `unitTensor n` has dimension `2 * n`. -/
theorem finrank_stabLie_unitTensor (n : ℕ) :
    Module.finrank ℂ (stabLie (unitTensor n)) = 2 * n := by
  let e : stabLie (unitTensor n) ≃ₗ[ℂ] (Fin n → ℂ) × (Fin n → ℂ) :=
    { toFun := fun X ↦ (fun i ↦ X.1 0 i i, fun i ↦ X.1 1 i i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p ↦
        ⟨![Matrix.diagonal p.1, Matrix.diagonal p.2, Matrix.diagonal (-(p.1 + p.2))], by
          rw [mem_stabLie_iff]
          apply tensorCoord_ext; intro i j k
          rw [tensorCoord_infinitesimalAction_unitTensor, tensorCoord_zero]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, Matrix.diagonal_apply, Pi.neg_apply, Pi.add_apply]
          by_cases hij : i = j <;> by_cases hjk : j = k <;> by_cases hik : i = k
          all_goals simp_all [eq_comm]⟩
      left_inv := fun ⟨X, hX⟩ ↦ by
        apply Subtype.ext
        have hcoord : ∀ i j k : Fin n,
            (if j = k then X 0 i j else 0) + (if i = k then X 1 j i else 0) +
              (if i = j then X 2 k i else 0) = 0 := fun i j k ↦ by
          have := congrArg (fun T ↦ tensorCoord T i j k) (mem_stabLie_iff.mp hX)
          rwa [tensorCoord_infinitesimalAction_unitTensor, tensorCoord_zero] at this
        funext m; ext i j
        match m with
        | 0 =>
          simp only [Matrix.cons_val_zero, Matrix.diagonal_apply]
          by_cases hij : i = j
          · subst hij; simp
          · simp only [hij, ↓reduceIte]
            simpa [hij, Ne.symm hij] using (hcoord i j j).symm
        | 1 =>
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.diagonal_apply]
          by_cases hij : i = j
          · subst hij; simp
          · simp only [hij, ↓reduceIte]
            simpa [hij, Ne.symm hij] using (hcoord j i j).symm
        | 2 =>
          simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Matrix.diagonal_apply, Pi.neg_apply, Pi.add_apply]
          by_cases hij : i = j
          · subst hij
            have h := hcoord i i i
            simp only [↓reduceIte] at h
            simp only [↓reduceIte]
            linear_combination -h
          · simp only [hij, ↓reduceIte]
            simpa [hij, Ne.symm hij] using (hcoord j j i).symm
      right_inv := fun ⟨a, b⟩ ↦ by ext i <;> simp }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, two_mul]

private lemma permMatrix_apply_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    (π.permMatrix ℂ) i j = if π i = j then 1 else 0 := by
  have h := congrFun (Matrix.permMatrix_mulVec (R := ℂ) (σ := π) (v := Pi.single j (1 : ℂ))) i
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  rw [h]

/-- Explicit characterization of `stabilizerSubgroup (unitTensor n)` as monomial triples
`(diag(a) * P_π, diag(b) * P_π, diag(c) * P_π)` with `a_i * b_i * c_i = 1`. -/
theorem mem_stabilizerSubgroup_unitTensor_iff (n : ℕ) (g : TensorGroup n) :
    g ∈ stabilizerSubgroup (unitTensor n) ↔
      ∃ (π : Equiv.Perm (Fin n)) (a b c : Fin n → ℂ),
        (∀ i : Fin n, a i * b i * c i = 1) ∧
        (g 0 : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal a * π.permMatrix ℂ ∧
        (g 1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal b * π.permMatrix ℂ ∧
        (g 2 : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal c * π.permMatrix ℂ := by
  set A : Matrix (Fin n) (Fin n) ℂ := (g 0 : Matrix (Fin n) (Fin n) ℂ)
  set B : Matrix (Fin n) (Fin n) ℂ := (g 1 : Matrix (Fin n) (Fin n) ℂ)
  set C : Matrix (Fin n) (Fin n) ℂ := (g 2 : Matrix (Fin n) (Fin n) ℂ)
  have hact (i j k : Fin n) :
      tensorCoord (tensorAction g (unitTensor n)) i j k =
        ∑ l : Fin n, A i l * B j l * C k l := by
    rw [tensorCoord_tensorAction]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
    · rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
      · simp [A, B, C]
      · intro r _ hrl; simp [Ne.symm hrl]
    · intro q _ hql
      exact Finset.sum_eq_zero fun r _ ↦ by
        simp [tensorCoord_unitTensor, Ne.symm hql]
  constructor
  · intro hg
    have hcoord (i j k : Fin n) :
        ∑ l : Fin n, A i l * B j l * C k l = if i = j ∧ j = k then 1 else 0 := by
      rw [← hact, mem_stabilizerSubgroup_iff.mp hg, tensorCoord_unitTensor]
    have hmat (k : Fin n) :
        A * Matrix.diagonal (C k) * Bᵀ = Matrix.diagonal (Pi.single k (1 : ℂ)) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsum : ∑ x : Fin n, A i x * C k x * B j x = ∑ l : Fin n, A i l * B j l * C k l :=
        Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hsum, hcoord i j k]
      by_cases hij : i = j <;> by_cases hjk : j = k <;> simp_all
    have hdiag (k : Fin n) :
        Matrix.diagonal (C k) =
          (g 0).inv * Matrix.diagonal (Pi.single k (1 : ℂ)) * (g 1).invᵀ := by
      calc Matrix.diagonal (C k)
          = 1 * Matrix.diagonal (C k) * 1 := by simp
        _ = ((g 0).inv * A) * Matrix.diagonal (C k) * (Bᵀ * (g 1).invᵀ) := by
            rw [(g 0).inv_val, ← Matrix.transpose_mul, (g 1).inv_val, Matrix.transpose_one]
        _ = (g 0).inv * (A * Matrix.diagonal (C k) * Bᵀ) * (g 1).invᵀ := by
            simp [Matrix.mul_assoc]
        _ = _ := by rw [hmat k]
    have hrow_unique (k l₁ l₂ : Fin n) (h₁ : C k l₁ ≠ 0) (h₂ : C k l₂ ≠ 0) : l₁ = l₂ := by
      by_contra hne
      let u : Fin n → ℂ := fun i ↦ (g 0).inv i k
      let v : Fin n → ℂ := fun j ↦ (g 1).inv j k
      have hentry (i j : Fin n) : (if i = j then C k i else 0) = u i * v j := by
        have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) (hdiag k)
        simp only [Matrix.diagonal_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte] at h
        exact h
      have hu : u l₁ ≠ 0 := by
        intro h0
        have h := hentry l₁ l₁
        simp only [↓reduceIte, h0, zero_mul] at h
        exact h₁ h
      have hv : v l₂ ≠ 0 := by
        intro h0
        have h := hentry l₂ l₂
        simp only [↓reduceIte, h0, mul_zero] at h
        exact h₂ h
      have h0 := hentry l₁ l₂
      simp only [hne, ↓reduceIte] at h0
      exact (mul_eq_zero.mp h0.symm).elim hu hv
    have hrow_exists (k : Fin n) : ∃ l : Fin n, C k l ≠ 0 := by
      by_contra hall
      push Not at hall
      have hCinv : C * (g 2).inv = 1 := (g 2).val_inv
      have h1 : (C * (g 2).inv) k k = 1 := by rw [hCinv]; simp
      rw [Matrix.mul_apply] at h1
      have h0 : ∑ x : Fin n, C k x * (g 2).inv x k = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [hall x, zero_mul]
      exact zero_ne_one (h0.symm.trans h1)
    choose f hf using hrow_exists
    have hf_zero (k l : Fin n) (h : l ≠ f k) : C k l = 0 := by
      by_contra hne; exact h (hrow_unique k l (f k) hne (hf k))
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ hfeq
      by_contra hne
      have hCinv : C * (g 2).inv = 1 := (g 2).val_inv
      have h1 : (C * (g 2).inv) k₁ k₁ = 1 := by rw [hCinv]; simp
      have h2 : (C * (g 2).inv) k₂ k₁ = 0 := by rw [hCinv]; simp [Ne.symm hne]
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (f k₁) (Finset.mem_univ _)] at h1
      · rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (f k₂) (Finset.mem_univ _)] at h2
        · rw [← hfeq] at h2
          have hinv : (g 2).inv (f k₁) k₁ ≠ 0 :=
            right_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
          exact mul_ne_zero (hfeq ▸ hf k₂) hinv h2
        · intro l _ hl; rw [hf_zero k₂ l hl, zero_mul]
      · intro l _ hl; rw [hf_zero k₁ l hl, zero_mul]
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hπ (k : Fin n) : π k = f k := rfl
    let a : Fin n → ℂ := fun i ↦ A i (π i)
    let b : Fin n → ℂ := fun j ↦ B j (π j)
    let c : Fin n → ℂ := fun k ↦ C k (π k)
    have hsingle (i j k : Fin n) :
        A i (π k) * B j (π k) * c k = if i = j ∧ j = k then 1 else 0 := by
      have h := hcoord i j k
      rw [Finset.sum_eq_single_of_mem (π k) (Finset.mem_univ _)] at h
      · exact h
      · intro l _ hl; rw [hf_zero k l hl, mul_zero]
    have habc (k : Fin n) : a k * b k * c k = 1 := by
      simpa [a, b, c] using hsingle k k k
    have ha_ne (k : Fin n) : a k ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul (habc k ▸ one_ne_zero))
    have hb_ne (k : Fin n) : b k ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul (habc k ▸ one_ne_zero))
    have hc_ne (k : Fin n) : c k ≠ 0 := hf k
    refine ⟨π, a, b, c, habc, ?_, ?_, ?_⟩
    · ext i l
      rw [Matrix.diagonal_mul, permMatrix_apply_eq]
      by_cases hil : π i = l
      · subst hil; simp [a]
      · simp only [hil, ↓reduceIte, mul_zero]
        have hne : i ≠ π.symm l := fun h ↦ hil (by simp [h])
        have h := hsingle i (π.symm l) (π.symm l)
        simp only [hne, false_and, ↓reduceIte, Equiv.apply_symm_apply] at h
        have hprod : b (π.symm l) * c (π.symm l) ≠ 0 :=
          mul_ne_zero (hb_ne (π.symm l)) (hc_ne (π.symm l))
        have hmul : A i l * (b (π.symm l) * c (π.symm l)) = 0 := by
          simpa [b, mul_assoc] using h
        exact (mul_eq_zero.mp hmul).resolve_right hprod
    · ext j l
      rw [Matrix.diagonal_mul, permMatrix_apply_eq]
      by_cases hjl : π j = l
      · subst hjl; simp [b]
      · simp only [hjl, ↓reduceIte, mul_zero]
        have hne : π.symm l ≠ j := fun h ↦ hjl (by simp [← h])
        have h := hsingle (π.symm l) j (π.symm l)
        simp only [hne, false_and, ↓reduceIte, Equiv.apply_symm_apply] at h
        have hprod : a (π.symm l) * c (π.symm l) ≠ 0 :=
          mul_ne_zero (ha_ne (π.symm l)) (hc_ne (π.symm l))
        have hmul : B j l * (a (π.symm l) * c (π.symm l)) = 0 := by
          simpa [a, mul_assoc, mul_left_comm, mul_comm] using h
        exact (mul_eq_zero.mp hmul).resolve_right hprod
    · ext k l
      rw [Matrix.diagonal_mul, permMatrix_apply_eq]
      by_cases hkl : π k = l
      · subst hkl; simp [c]
      · simp only [hkl, ↓reduceIte, mul_zero]
        exact hf_zero k l (Ne.symm hkl)
  · rintro ⟨π, a, b, c, habc, hA, hB, hC⟩
    rw [mem_stabilizerSubgroup_iff]
    apply tensorCoord_ext; intro i j k
    rw [hact, tensorCoord_unitTensor]
    have hA' (x l : Fin n) : A x l = if π x = l then a x else 0 := by
      rw [show A = Matrix.diagonal a * π.permMatrix ℂ from hA, Matrix.diagonal_mul,
        permMatrix_apply_eq]; split_ifs <;> simp
    have hB' (x l : Fin n) : B x l = if π x = l then b x else 0 := by
      rw [show B = Matrix.diagonal b * π.permMatrix ℂ from hB, Matrix.diagonal_mul,
        permMatrix_apply_eq]; split_ifs <;> simp
    have hC' (x l : Fin n) : C x l = if π x = l then c x else 0 := by
      rw [show C = Matrix.diagonal c * π.permMatrix ℂ from hC, Matrix.diagonal_mul,
        permMatrix_apply_eq]; split_ifs <;> simp
    rw [Finset.sum_eq_single_of_mem (π i) (Finset.mem_univ _)]
    · rw [hA', hB', hC']
      simp only [↓reduceIte, π.injective.eq_iff]
      by_cases hij : i = j <;> by_cases hjk : j = k
      · subst hij hjk; simp [habc i]
      · subst hij; simp [hjk, Ne.symm hjk]
      · simp [hij, Ne.symm hij]
      · simp [hij, Ne.symm hij]
    · intro l _ hl
      rw [hA']; simp [Ne.symm hl]

private lemma tensorCoord_directSumTensor_mixed_cast_nat {n₁ n₂ : ℕ}
    (S : CubeTensor n₁) (T : CubeTensor n₂) (i : Fin n₁) (j : Fin n₂) (k : Fin (n₁ + n₂)) :
    tensorCoord (directSumTensor S T) (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) k = 0 ∧
    tensorCoord (directSumTensor S T) (Fin.natAdd n₁ j) (Fin.castAdd n₂ i) k = 0 ∧
    tensorCoord (directSumTensor S T) (Fin.castAdd n₂ i) k (Fin.natAdd n₁ j) = 0 ∧
    tensorCoord (directSumTensor S T) (Fin.natAdd n₁ j) k (Fin.castAdd n₂ i) = 0 ∧
    tensorCoord (directSumTensor S T) k (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) = 0 ∧
    tensorCoord (directSumTensor S T) k (Fin.natAdd n₁ j) (Fin.castAdd n₂ i) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [tensorCoord_directSumTensor]
     simp [show ¬ n₁ ≤ i.1 by omega, show ¬ n₁ + j.1 < n₁ by omega])

/-- The direct sum of two concise tensors is concise. -/
theorem isConcise_directSumTensor {n₁ n₂ : ℕ} {S : CubeTensor n₁} {T : CubeTensor n₂}
    (hS : IsConcise S) (hT : IsConcise T) : IsConcise (directSumTensor S T) := by
  rw [isConcise_iff_finrank_sliceSpan]
  intro m
  refine finrank_sliceSpan_eq_of_linearIndependent m (directSumTensor S T) ?_
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 : ∀ i : Fin n₁, c (Fin.castAdd n₂ i) = 0 := by
    refine eq_zero_of_sum_slice_eq_zero hS m ?_
    ext a b
    have h := congrArg (fun M : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ ↦
      M (Fin.castAdd n₂ a) (Fin.castAdd n₂ b)) hc
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      Fin.sum_univ_add] at h ⊢
    have hzero : ∑ p : Fin n₂, c (Fin.natAdd n₁ p) *
        slice m (directSumTensor S T) (Fin.natAdd n₁ p) (Fin.castAdd n₂ a) (Fin.castAdd n₂ b) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        fin_cases m
        · simp [(tensorCoord_directSumTensor_mixed_cast_nat S T a p _).2.1]
        · simp [(tensorCoord_directSumTensor_mixed_cast_nat S T a p _).1]
        · simp [(tensorCoord_directSumTensor_mixed_cast_nat S T a p _).2.2.1]
    rw [hzero, add_zero] at h
    convert h using 1
    exact Finset.sum_congr rfl fun p _ ↦ by fin_cases m <;> simp
  have h2 : ∀ j : Fin n₂, c (Fin.natAdd n₁ j) = 0 := by
    refine eq_zero_of_sum_slice_eq_zero hT m ?_
    ext a b
    have h := congrArg (fun M : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ ↦
      M (Fin.natAdd n₁ a) (Fin.natAdd n₁ b)) hc
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      Fin.sum_univ_add] at h ⊢
    have hzero : ∑ p : Fin n₁, c (Fin.castAdd n₂ p) *
        slice m (directSumTensor S T) (Fin.castAdd n₂ p) (Fin.natAdd n₁ a) (Fin.natAdd n₁ b) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by rw [h1 p, zero_mul]
    rw [hzero, zero_add] at h
    convert h using 1
    exact Finset.sum_congr rfl fun p _ ↦ by fin_cases m <;> simp
  intro k
  refine Fin.addCases h1 h2 k

private def blockDiagMatrix {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) ℂ) (B : Matrix (Fin n₂) (Fin n₂) ℂ) :
    Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ :=
  Matrix.of fun i j ↦
    if hi : i.1 < n₁ then
      if hj : j.1 < n₁ then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if hj : j.1 < n₁ then 0 else B ⟨i.1 - n₁, by omega⟩ ⟨j.1 - n₁, by omega⟩

private lemma blockDiagMatrix_castAdd_castAdd {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) ℂ) (B : Matrix (Fin n₂) (Fin n₂) ℂ) (i j : Fin n₁) :
    blockDiagMatrix A B (Fin.castAdd n₂ i) (Fin.castAdd n₂ j) = A i j := by
  simp [blockDiagMatrix, i.2, j.2]

private lemma blockDiagMatrix_natAdd_natAdd {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) ℂ) (B : Matrix (Fin n₂) (Fin n₂) ℂ) (i j : Fin n₂) :
    blockDiagMatrix A B (Fin.natAdd n₁ i) (Fin.natAdd n₁ j) = B i j := by
  simp [blockDiagMatrix, show ¬ n₁ + i.1 < n₁ by omega, show ¬ n₁ + j.1 < n₁ by omega]

private lemma blockDiagMatrix_castAdd_natAdd {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) ℂ) (B : Matrix (Fin n₂) (Fin n₂) ℂ) (i : Fin n₁) (j : Fin n₂) :
    blockDiagMatrix A B (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) = 0 := by
  simp [blockDiagMatrix, i.2, show ¬ n₁ + j.1 < n₁ by omega]

private lemma blockDiagMatrix_natAdd_castAdd {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) ℂ) (B : Matrix (Fin n₂) (Fin n₂) ℂ) (i : Fin n₂) (j : Fin n₁) :
    blockDiagMatrix A B (Fin.natAdd n₁ i) (Fin.castAdd n₂ j) = 0 := by
  simp [blockDiagMatrix, show ¬ n₁ + i.1 < n₁ by omega, j.2]

/-- The stabilizer Lie algebra of a direct sum of concise tensors splits as the direct product of
the stabilizer Lie algebras, so its dimension is additive. -/
theorem finrank_stabLie_directSumTensor {n₁ n₂ : ℕ} {S : CubeTensor n₁} {T : CubeTensor n₂}
    (hS : IsConcise S) (hT : IsConcise T) :
    Module.finrank ℂ (stabLie (directSumTensor S T)) =
      Module.finrank ℂ (stabLie S) + Module.finrank ℂ (stabLie T) := by
  have hoff (X : Fin 3 → Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ)
      (hX : X ∈ stabLie (directSumTensor S T)) :
      (∀ (m : Fin 3) (i : Fin n₁) (j : Fin n₂),
        X m (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) = 0) ∧
      (∀ (m : Fin 3) (i : Fin n₂) (j : Fin n₁),
        X m (Fin.natAdd n₁ i) (Fin.castAdd n₂ j) = 0) := by
    have h0 (a b c : Fin (n₁ + n₂)) :
        tensorCoord (infinitesimalAction X (directSumTensor S T)) a b c = 0 := by
      rw [mem_stabLie_iff.mp hX, tensorCoord_zero]
    constructor
    · intro m i j
      match m with
      | 0 =>
        refine eq_zero_of_sum_slice_eq_zero hT 0
          (c := fun k ↦ X 0 (Fin.castAdd n₂ i) (Fin.natAdd n₁ k)) ?_ j
        ext a b
        have h := h0 (Fin.castAdd n₂ i) (Fin.natAdd n₁ a) (Fin.natAdd n₁ b)
        rw [tensorCoord_infinitesimalAction, Fin.sum_univ_add, Fin.sum_univ_add,
          Fin.sum_univ_add] at h
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
          slice_zero_apply]
        simpa [(tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).1,
          (tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.2.1] using h
      | 1 =>
        refine eq_zero_of_sum_slice_eq_zero hT 1
          (c := fun k ↦ X 1 (Fin.castAdd n₂ i) (Fin.natAdd n₁ k)) ?_ j
        ext a b
        have h := h0 (Fin.natAdd n₁ a) (Fin.castAdd n₂ i) (Fin.natAdd n₁ b)
        rw [tensorCoord_infinitesimalAction, Fin.sum_univ_add, Fin.sum_univ_add,
          Fin.sum_univ_add] at h
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
          slice_one_apply]
        simpa [(tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.1,
          (tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.2.2.2.1] using h
      | 2 =>
        refine eq_zero_of_sum_slice_eq_zero hT 2
          (c := fun k ↦ X 2 (Fin.castAdd n₂ i) (Fin.natAdd n₁ k)) ?_ j
        ext a b
        have h := h0 (Fin.natAdd n₁ a) (Fin.natAdd n₁ b) (Fin.castAdd n₂ i)
        rw [tensorCoord_infinitesimalAction, Fin.sum_univ_add, Fin.sum_univ_add,
          Fin.sum_univ_add] at h
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
          slice_two_apply]
        simpa [(tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.2.2.1,
          (tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.2.2.2.2] using h
    · intro m i j
      match m with
      | 0 =>
        refine eq_zero_of_sum_slice_eq_zero hS 0
          (c := fun k ↦ X 0 (Fin.natAdd n₁ i) (Fin.castAdd n₂ k)) ?_ j
        ext a b
        have h := h0 (Fin.natAdd n₁ i) (Fin.castAdd n₂ a) (Fin.castAdd n₂ b)
        rw [tensorCoord_infinitesimalAction, Fin.sum_univ_add, Fin.sum_univ_add,
          Fin.sum_univ_add] at h
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
          slice_zero_apply]
        simpa [(tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.1,
          (tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.2.2.1] using h
      | 1 =>
        refine eq_zero_of_sum_slice_eq_zero hS 1
          (c := fun k ↦ X 1 (Fin.natAdd n₁ i) (Fin.castAdd n₂ k)) ?_ j
        ext a b
        have h := h0 (Fin.castAdd n₂ a) (Fin.natAdd n₁ i) (Fin.castAdd n₂ b)
        rw [tensorCoord_infinitesimalAction, Fin.sum_univ_add, Fin.sum_univ_add,
          Fin.sum_univ_add] at h
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
          slice_one_apply]
        simpa [(tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).1,
          (tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.2.2.2.2] using h
      | 2 =>
        refine eq_zero_of_sum_slice_eq_zero hS 2
          (c := fun k ↦ X 2 (Fin.natAdd n₁ i) (Fin.castAdd n₂ k)) ?_ j
        ext a b
        have h := h0 (Fin.castAdd n₂ a) (Fin.castAdd n₂ b) (Fin.natAdd n₁ i)
        rw [tensorCoord_infinitesimalAction, Fin.sum_univ_add, Fin.sum_univ_add,
          Fin.sum_univ_add] at h
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
          slice_two_apply]
        simpa [(tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.2.1,
          (tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.2.2.2.1] using h
  let e : stabLie (directSumTensor S T) ≃ₗ[ℂ] stabLie S × stabLie T :=
    { toFun := fun ⟨X, hX⟩ ↦
        (⟨fun m ↦ Matrix.of fun i j ↦ X m (Fin.castAdd n₂ i) (Fin.castAdd n₂ j), by
            rw [mem_stabLie_iff]; apply tensorCoord_ext; intro i j k
            have h := congrArg (fun U ↦ tensorCoord U (Fin.castAdd n₂ i) (Fin.castAdd n₂ j)
              (Fin.castAdd n₂ k)) (mem_stabLie_iff.mp hX)
            rw [tensorCoord_infinitesimalAction, tensorCoord_zero, Fin.sum_univ_add,
              Fin.sum_univ_add, Fin.sum_univ_add] at h
            rw [tensorCoord_infinitesimalAction, tensorCoord_zero]
            simpa [(tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.1,
              (tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).1,
              (tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.2.1] using h⟩,
         ⟨fun m ↦ Matrix.of fun i j ↦ X m (Fin.natAdd n₁ i) (Fin.natAdd n₁ j), by
            rw [mem_stabLie_iff]; apply tensorCoord_ext; intro i j k
            have h := congrArg (fun U ↦ tensorCoord U (Fin.natAdd n₁ i) (Fin.natAdd n₁ j)
              (Fin.natAdd n₁ k)) (mem_stabLie_iff.mp hX)
            rw [tensorCoord_infinitesimalAction, tensorCoord_zero, Fin.sum_univ_add,
              Fin.sum_univ_add, Fin.sum_univ_add] at h
            rw [tensorCoord_infinitesimalAction, tensorCoord_zero]
            simpa [(tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).1,
              (tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.1,
              (tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.2.2.1] using h⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨⟨XS, hXS⟩, ⟨XT, hXT⟩⟩ ↦
        ⟨fun m ↦ blockDiagMatrix (XS m) (XT m), by
          rw [mem_stabLie_iff]; apply tensorCoord_ext; intro a b c
          rw [tensorCoord_infinitesimalAction, tensorCoord_zero, Fin.sum_univ_add,
            Fin.sum_univ_add, Fin.sum_univ_add]
          refine Fin.addCases
            (fun i ↦ Fin.addCases (fun j ↦ Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) c)
              (fun j ↦ Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) c) b)
            (fun i ↦ Fin.addCases (fun j ↦ Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) c)
              (fun j ↦ Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) c) b) a
          · have h := congrArg (fun U ↦ tensorCoord U i j k) (mem_stabLie_iff.mp hXS)
            rw [tensorCoord_infinitesimalAction, tensorCoord_zero] at h
            simpa [blockDiagMatrix_castAdd_castAdd, blockDiagMatrix_castAdd_natAdd] using h
          · simp [blockDiagMatrix_castAdd_natAdd, blockDiagMatrix_natAdd_castAdd,
              (tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.2.1,
              (tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.2.2.2.1]
          · simp [blockDiagMatrix_castAdd_natAdd, blockDiagMatrix_natAdd_castAdd,
              (tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).1,
              (tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.2.2.2.2]
          · simp [blockDiagMatrix_castAdd_natAdd, blockDiagMatrix_natAdd_castAdd,
              (tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).1,
              (tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.2.1]
          · simp [blockDiagMatrix_castAdd_natAdd, blockDiagMatrix_natAdd_castAdd,
              (tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.1,
              (tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.2.2.1]
          · simp [blockDiagMatrix_castAdd_natAdd, blockDiagMatrix_natAdd_castAdd,
              (tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.1,
              (tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.2.2.2.1]
          · simp [blockDiagMatrix_castAdd_natAdd, blockDiagMatrix_natAdd_castAdd,
              (tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.2.2.1,
              (tensorCoord_directSumTensor_mixed_cast_nat S T _ _ _).2.2.2.2.2]
          · have h := congrArg (fun U ↦ tensorCoord U i j k) (mem_stabLie_iff.mp hXT)
            rw [tensorCoord_infinitesimalAction, tensorCoord_zero] at h
            simpa [blockDiagMatrix_natAdd_natAdd, blockDiagMatrix_natAdd_castAdd] using h⟩
      left_inv := fun ⟨X, hX⟩ ↦ by
        apply Subtype.ext; funext m; ext a b
        have ⟨h12, h21⟩ := hoff X hX
        refine Fin.addCases (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b)
          (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b) a
        · simp [blockDiagMatrix_castAdd_castAdd]
        · simp [blockDiagMatrix_castAdd_natAdd, h12]
        · simp [blockDiagMatrix_natAdd_castAdd, h21]
        · simp [blockDiagMatrix_natAdd_natAdd]
      right_inv := fun ⟨⟨XS, _⟩, ⟨XT, _⟩⟩ ↦ by
        ext m i j
        · simp [blockDiagMatrix_castAdd_castAdd]
        · simp [blockDiagMatrix_natAdd_natAdd] }
  rw [e.finrank_eq, Module.finrank_prod]

end UnitAndDirectSum

/-! ### Example 3: Null algebra tensor (`ex:null-algebra`) -/

section NullAlgebraExample

/-- The null algebra tensor `N_n` is concise for every `n > 0`. -/
theorem isConcise_nullAlgebraTensor {n : ℕ} (hn : 0 < n) :
    IsConcise (nullAlgebraTensor n) := by
  let z : Fin n := ⟨0, hn⟩
  rw [isConcise_iff_finrank_sliceSpan]
  intro m
  refine finrank_sliceSpan_eq_of_linearIndependent m (nullAlgebraTensor n) ?_
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M k z) hc
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)] at h
  · fin_cases m <;> simpa [z] using h
  · intro l _ hlk
    have hlk' : l.1 ≠ k.1 := fun h0 ↦ hlk (Fin.ext h0)
    match m with
    | 0 =>
      have hne : ¬ (l = k ∧ z.1 = 0 ∨ l = z ∧ k.1 = 0) := by
        rintro (⟨h1, _⟩ | ⟨rfl, h2⟩)
        · exact hlk h1
        · exact hlk' h2.symm
      simp [hne]
    | 1 =>
      have hne : ¬ (k = l ∧ z.1 = 0 ∨ k = z ∧ l.1 = 0) := by
        rintro (⟨h1, _⟩ | ⟨rfl, h2⟩)
        · exact hlk h1.symm
        · exact hlk' h2
      simp [hne]
    | 2 =>
      have hne : ¬ (k = z ∧ l.1 = 0 ∨ k = l ∧ z.1 = 0) := by
        rintro (⟨rfl, h2⟩ | ⟨h1, _⟩)
        · exact hlk' h2
        · exact hlk h1.symm
      simp [hne]

/-- The null algebra tensor `N_n` is binding for every `n > 0`. -/
theorem isBinding_nullAlgebraTensor {n : ℕ} (hn : 0 < n) :
    IsBinding (nullAlgebraTensor n) := by
  let z : Fin n := ⟨0, hn⟩
  have h1 : slice 1 (nullAlgebraTensor n) z = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [z]
    · have hne : ¬ (i = z ∧ j.1 = 0) := fun ⟨hi, hj⟩ ↦ hij (hi.trans (Fin.ext hj.symm))
      simp [z, hij, hne]
  have h2 : slice 2 (nullAlgebraTensor n) z = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [z]
    · have hne : ¬ (i = z ∧ j.1 = 0) := fun ⟨hi, hj⟩ ↦ hij (hi.trans (Fin.ext hj.symm))
      simp [z, hij, hne]
  have hmax1 : maxRank 1 (nullAlgebraTensor n) = n := by
    apply le_antisymm (maxRank_le 1 (nullAlgebraTensor n))
    have hrank : (slice 1 (nullAlgebraTensor n) z).rank = n := by
      rw [h1, Matrix.rank_one, Fintype.card_fin]
    calc n = (slice 1 (nullAlgebraTensor n) z).rank := hrank.symm
      _ ≤ maxRank 1 (nullAlgebraTensor n) :=
          rank_le_maxRank (slice_mem_sliceSpan 1 (nullAlgebraTensor n) z)
  have hmax2 : maxRank 2 (nullAlgebraTensor n) = n := by
    apply le_antisymm (maxRank_le 2 (nullAlgebraTensor n))
    have hrank : (slice 2 (nullAlgebraTensor n) z).rank = n := by
      rw [h2, Matrix.rank_one, Fintype.card_fin]
    calc n = (slice 2 (nullAlgebraTensor n) z).rank := hrank.symm
      _ ≤ maxRank 2 (nullAlgebraTensor n) :=
          rank_le_maxRank (slice_mem_sliceSpan 2 (nullAlgebraTensor n) z)
  rw [isBinding_iff]
  exact ⟨1, 2, by decide, hmax1, hmax2⟩

private lemma slice_two_nullAlgebraTensor_zero {n : ℕ} (hn : 0 < n) :
    slice 2 (nullAlgebraTensor n) ⟨0, hn⟩ = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hne : ¬ (i = ⟨0, hn⟩ ∧ j.1 = 0) := fun ⟨hi, hj⟩ ↦ hij (hi.trans (Fin.ext hj.symm))
    simp [hij, hne]

private lemma slice_two_nullAlgebraTensor_ne_zero {n : ℕ} (hn : 0 < n) {k : Fin n}
    (hk : k ≠ ⟨0, hn⟩) :
    slice 2 (nullAlgebraTensor n) k = Matrix.single k ⟨0, hn⟩ (1 : ℂ) := by
  ext i j
  have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
  simp only [slice_two_apply, tensorCoord_nullAlgebraTensor, hk0, and_false, false_or,
    Matrix.single, Matrix.of_apply]
  have hiff : (i = k ∧ j.1 = 0) ↔ (k = i ∧ ⟨0, hn⟩ = j) := by
    simp [Fin.ext_iff, eq_comm]
  simp [hiff]

/-- The stabilizer Lie algebra of `nullAlgebraTensor n` (for `n > 0`) has dimension `n ^ 2 + 1`. -/
theorem finrank_stabLie_nullAlgebraTensor {n : ℕ} (hn : 0 < n) :
    Module.finrank ℂ (stabLie (nullAlgebraTensor n)) = n ^ 2 + 1 := by
  let z : Fin n := ⟨0, hn⟩
  have heq_entry (X : Fin 3 → Matrix (Fin n) (Fin n) ℂ) :
      X ∈ stabLie (nullAlgebraTensor n) ↔
        (∀ i j : Fin n,
          X 0 i j + X 1 j i + (if i = j then X 2 z z else 0) +
            (if i ≠ z ∧ j = z then X 2 z i else 0) = 0) ∧
        (∀ k : Fin n, k ≠ z → ∀ i j : Fin n,
          (if j = z then X 0 i k else 0) + (if i = k then X 1 j z else 0) +
            (if i = j then X 2 k z else 0) +
            (if i ≠ z ∧ j = z then X 2 k i else 0) = 0) := by
    rw [mem_stabLie_iff_slice]
    have hsum_apply (k i j : Fin n) :
        (∑ p : Fin n, X 2 k p • slice 2 (nullAlgebraTensor n) p) i j =
          (if i = j then X 2 k z else 0) + (if i ≠ z ∧ j = z then X 2 k i else 0) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), slice_two_nullAlgebraTensor_zero hn,
        Matrix.one_apply, mul_ite, mul_one, mul_zero]
      congr 1
      by_cases hi : i = z
      · subst hi
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hpz : p ≠ z := (Finset.mem_erase.mp hp).1
        rw [slice_two_nullAlgebraTensor_ne_zero hn hpz, Matrix.single, Matrix.of_apply]
        simp [hpz]
      · rw [Finset.sum_eq_single_of_mem i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
        · rw [slice_two_nullAlgebraTensor_ne_zero hn hi, Matrix.single, Matrix.of_apply]
          by_cases hj : j = z <;> simp [z, hi, hj, eq_comm]
        · intro p hp hpi
          have hpz : p ≠ z := (Finset.mem_erase.mp hp).1
          rw [slice_two_nullAlgebraTensor_ne_zero hn hpz, Matrix.single, Matrix.of_apply]
          simp [hpi]
    have h0_iff :
        (X 0 * slice 2 (nullAlgebraTensor n) z +
          slice 2 (nullAlgebraTensor n) z * (X 1)ᵀ +
          ∑ p : Fin n, X 2 z p • slice 2 (nullAlgebraTensor n) p = 0) ↔
        (∀ i j : Fin n,
          X 0 i j + X 1 j i + (if i = j then X 2 z z else 0) +
            (if i ≠ z ∧ j = z then X 2 z i else 0) = 0) := by
      have hsz : slice 2 (nullAlgebraTensor n) z = (1 : Matrix (Fin n) (Fin n) ℂ) :=
        slice_two_nullAlgebraTensor_zero hn
      constructor
      · intro h i j
        have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) h
        simpa only [Matrix.add_apply, hsz, Matrix.mul_one,
          Matrix.one_mul, Matrix.transpose_apply, hsum_apply, Matrix.zero_apply, add_assoc] using
          hij
      · intro h; ext i j
        simpa only [Matrix.add_apply, hsz, Matrix.mul_one,
          Matrix.one_mul, Matrix.transpose_apply, hsum_apply, Matrix.zero_apply, add_assoc] using
          h i j
    have hk_iff (k : Fin n) (hk : k ≠ z) :
        (X 0 * slice 2 (nullAlgebraTensor n) k +
          slice 2 (nullAlgebraTensor n) k * (X 1)ᵀ +
          ∑ p : Fin n, X 2 k p • slice 2 (nullAlgebraTensor n) p = 0) ↔
        (∀ i j : Fin n,
          (if j = z then X 0 i k else 0) + (if i = k then X 1 j z else 0) +
            (if i = j then X 2 k z else 0) +
            (if i ≠ z ∧ j = z then X 2 k i else 0) = 0) := by
      have hL (i j : Fin n) :
          (X 0 * slice 2 (nullAlgebraTensor n) k) i j = if j = z then X 0 i k else 0 := by
        rw [slice_two_nullAlgebraTensor_ne_zero hn hk, Matrix.mul_apply]
        simp only [Matrix.single, Matrix.of_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
        · simp [z, eq_comm]
        · intro p _ hpk; simp [Ne.symm hpk]
      have hR (i j : Fin n) :
          (slice 2 (nullAlgebraTensor n) k * (X 1)ᵀ) i j = if i = k then X 1 j z else 0 := by
        rw [slice_two_nullAlgebraTensor_ne_zero hn hk, Matrix.mul_apply]
        simp only [Matrix.single, Matrix.of_apply, Matrix.transpose_apply, ite_mul, one_mul,
          zero_mul]
        rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ z)]
        · simp [z, eq_comm]
        · intro p _ hpz; simp [z, Ne.symm hpz]
      constructor
      · intro h i j
        have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) h
        simpa only [Matrix.add_apply, hL, hR, hsum_apply, Matrix.zero_apply, add_assoc] using hij
      · intro h; ext i j
        simpa only [Matrix.add_apply, hL, hR, hsum_apply, Matrix.zero_apply, add_assoc] using h i j
    exact ⟨fun h ↦ ⟨h0_iff.mp (h z), fun k hk ↦ (hk_iff k hk).mp (h k)⟩,
      fun ⟨h0, hk⟩ k ↦ if hkz : k = z then hkz ▸ h0_iff.mpr h0 else (hk_iff k hkz).mpr (hk k hkz)⟩
  let e : stabLie (nullAlgebraTensor n) ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ × ℂ :=
    { toFun := fun ⟨X, _⟩ ↦
        (Matrix.of fun i j ↦ if i = z ∧ j ≠ z then X 2 z j else X 0 i j, X 2 z z)
      map_add' := fun _ _ ↦ by
        ext i j
        · simp only [Prod.fst_add, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> rfl
        · rfl
      map_smul' := fun c _ ↦ by
        ext i j
        · simp only [Prod.smul_fst, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
            RingHom.id_apply]; split_ifs <;> rfl
        · rfl
      invFun := fun ⟨M, t⟩ ↦
        let A : Matrix (Fin n) (Fin n) ℂ :=
          Matrix.of fun i j ↦ if i = z ∧ j ≠ z then 0 else M i j
        let B : Matrix (Fin n) (Fin n) ℂ :=
          Matrix.of fun j i ↦
            -A i j - (if i = j then t else 0) - (if i ≠ z ∧ j = z then M z i else 0)
        let C : Matrix (Fin n) (Fin n) ℂ :=
          Matrix.of fun k i ↦
            if k = z then (if i = z then t else M z i)
            else if i = z then 0
            else if i = k then M z z + t - M k k
            else -M i k
        ⟨![A, B, C], by
          rw [heq_entry]
          constructor
          · intro i j
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, B, C, Matrix.of_apply, ↓reduceIte]
            by_cases hij : i = j <;> by_cases hiz : i = z <;> by_cases hjz : j = z <;>
              simp [hij, hiz, hjz] <;> ring
          · intro k hk i j
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, A, B, C, Matrix.of_apply, hk, ↓reduceIte]
            by_cases hjz : j = z
            · subst hjz
              by_cases hiz : i = z
              · subst hiz; simp [hk, Ne.symm hk]
              · by_cases hik : i = k
                · subst hik; simp [hk]; ring
                · simp [hiz, hik]
            · by_cases hik : i = k
              · subst hik; simp [hjz, Ne.symm hjz]
              · simp [hjz, hik]⟩
      left_inv := fun ⟨X, hX⟩ ↦ by
        obtain ⟨h0, hk⟩ := (heq_entry X).mp hX
        have hAz_Bz_Cz (k : Fin n) (hkz : k ≠ z) :
            X 2 k z = 0 ∧ X 0 z k = 0 ∧ X 1 k z = 0 := by
          have h1 := h0 z k
          simp only [Ne.symm hkz, ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero] at h1
          have h2 := hk k hkz k k
          simp only [hkz, ↓reduceIte, and_false, zero_add, add_zero] at h2
          have h3 := hk k hkz z z
          simp only [↓reduceIte, Ne.symm hkz, ne_eq, not_true_eq_false, false_and, add_zero] at h3
          have h2c : (2 : ℂ) * X 2 k z = 0 := by linear_combination h2 + h3 - h1
          have hC : X 2 k z = 0 := (mul_eq_zero.mp h2c).resolve_left two_ne_zero
          refine ⟨hC, by linear_combination h3 - hC, by linear_combination h2 - hC⟩
        apply Subtype.ext; funext m; ext i j
        match m with
        | 0 =>
          simp only [Matrix.cons_val_zero, Matrix.of_apply]
          by_cases hiz : i = z <;> by_cases hjz : j = z
          · subst hiz hjz; simp
          · subst hiz; simp [hjz, (hAz_Bz_Cz j hjz).2.1]
          · simp [hiz]
          · simp [hiz]
        | 1 =>
          simp only [Matrix.cons_val_one, Matrix.of_apply]
          have h := h0 j i
          by_cases hji : j = i <;> by_cases hjz : j = z <;> by_cases hiz : i = z
          · subst hji hjz; simp at h ⊢; linear_combination -h
          · subst hji; exact (hiz hjz).elim
          · subst hji; exact (hjz hiz).elim
          · subst hji; simp [hiz] at h ⊢; linear_combination -h
          · subst hjz hiz; exact (hji rfl).elim
          · subst hjz; simp [hiz, Ne.symm hiz, (hAz_Bz_Cz i hiz).2.2]
          · subst hiz; simp [hjz] at h ⊢; linear_combination -h
          · simp [hji, hjz, hiz] at h ⊢; linear_combination -h
        | 2 =>
          simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.of_apply]
          by_cases hiz : i = z
          · subst hiz
            by_cases hjz : j = z
            · subst hjz; simp
            · simp [hjz]
          · simp only [hiz, ↓reduceIte]
            by_cases hjz : j = z
            · subst hjz; simp [(hAz_Bz_Cz i hiz).1]
            · simp only [hjz, ↓reduceIte]
              by_cases hji : j = i
              · subst hji
                have h1 := hk j hiz j z
                have h2 := h0 z z
                simp [hiz] at h1 h2 ⊢
                linear_combination h2 - h1
              · have h1 := hk i hiz j z
                simp [hiz, hjz, hji] at h1 ⊢
                linear_combination -h1
      right_inv := fun ⟨M, t⟩ ↦ by
        ext i j
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Matrix.of_apply]
          by_cases hiz : i = z <;> by_cases hjz : j = z <;> simp [hiz, hjz]
        · simp }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_matrix, Module.finrank_self,
    Fintype.card_fin, mul_one, sq]

end NullAlgebraExample

/-! ### Example 4: Skew-symmetric 3-tensor (`ex:skew`) -/

section SkewExample

private lemma sliceSpan_skewTensor (m : Fin 3) :
    sliceSpan m skewTensor = Matrix.skewThreeSubspace ℂ 3 := by
  have hcyc : ∀ (i j k : Fin 3), tensorCoord skewTensor k i j = tensorCoord skewTensor i j k := by
    intro i j k
    have h := congrArg (fun T ↦ tensorCoord T i j k)
      (permuteTensor_skewTensor (Equiv.swap 1 2 * Equiv.swap 0 1))
    rw [tensorCoord_permuteTensor, tensorCoord_smul] at h
    have hsign : ((Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) : ℤ) : ℂ) = 1 := by
      rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; norm_num
    simpa [hsign, Equiv.Perm.mul_apply, show (Equiv.swap (0 : Fin 3) 1) 0 = 1 by decide,
      show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide,
      show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide,
      show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide,
      show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide,
      show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide] using h
  have hswap : ∀ (i j k : Fin 3),
      tensorCoord skewTensor i k j = -tensorCoord skewTensor i j k := by
    intro i j k
    have h := congrArg (fun T ↦ tensorCoord T i j k)
      (permuteTensor_skewTensor (Equiv.swap 1 2))
    rw [tensorCoord_permuteTensor, tensorCoord_smul] at h
    have hsign : ((Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) : ℤ) : ℂ) = -1 := by
      rw [Equiv.Perm.sign_swap (by decide)]; norm_num
    simpa [hsign, show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide,
      show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide,
      show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide] using h
  match m with
  | 0 =>
    rw [← sliceSpan_two_skewTensor, sliceSpan_def, sliceSpan_def]
    congr 1; ext M
    simp only [Set.mem_range]
    exact exists_congr fun k ↦ by
      have h : slice 0 skewTensor k = slice 2 skewTensor k := by
        ext i j; simp only [slice_zero_apply, slice_two_apply]; exact hcyc i j k
      rw [h]
  | 1 =>
    rw [← sliceSpan_two_skewTensor, sliceSpan_def, sliceSpan_def]
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      have h : slice 1 skewTensor k = -slice 2 skewTensor k := by
        ext i j; simp only [slice_one_apply, slice_two_apply, Matrix.neg_apply]; exact hswap i j k
      rw [h]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨k, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      have h : slice 2 skewTensor k = -slice 1 skewTensor k := by
        ext i j; simp [hswap i j k]
      rw [h]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨k, rfl⟩)
  | 2 => exact sliceSpan_two_skewTensor

/-- The skew-symmetric 3-tensor `D = e_0 ∧ e_1 ∧ e_2` is concise. -/
theorem isConcise_skewTensor : IsConcise skewTensor := by
  rw [isConcise_iff_finrank_sliceSpan]
  intro m
  rw [sliceSpan_skewTensor m, Matrix.finrank_skewThreeSubspace le_rfl]

/-- Every directional max-rank of `skewTensor` equals `2`. -/
theorem maxRank_skewTensor (m : Fin 3) : maxRank m skewTensor = 2 := by
  apply le_antisymm
  · obtain ⟨A, hA, hAr⟩ := exists_mem_sliceSpan_rank_eq_maxRank m skewTensor
    rw [← hAr]
    rw [sliceSpan_skewTensor m] at hA
    exact Matrix.rank_le_two_of_mem_skewThreeSubspace hA
  · have hmem : slice 2 skewTensor 0 ∈ sliceSpan m skewTensor := by
      rw [sliceSpan_skewTensor m, ← sliceSpan_two_skewTensor]
      exact slice_mem_sliceSpan 2 skewTensor 0
    have hne : slice 2 skewTensor 0 ≠ 0 := by
      intro h0
      have h12 : tensorCoord skewTensor 1 2 0 = 0 := by
        simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 2) h0
      have hval : tensorCoord skewTensor 1 2 0 = 1 := by
        let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
        have hσ0 : σ 0 = 1 := by decide
        have hσ1 : σ 1 = 2 := by decide
        have hσ2 : σ 2 = 0 := by decide
        rw [tensorCoord_skewTensor, Finset.sum_eq_single_of_mem σ (Finset.mem_univ _)]
        · have hsign : ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
            simp only [σ, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
              Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]; norm_num
          simp [hσ0, hσ1, hσ2, hsign]
        · intro π _ hπ
          have hnot : ¬ (π 0 = 1 ∧ π 1 = 2 ∧ π 2 = 0) := fun ⟨q0, q1, q2⟩ ↦
            hπ (Equiv.ext fun r ↦ by fin_cases r <;> simp [q0, q1, q2, hσ0, hσ1, hσ2])
          simp [hnot]
      exact one_ne_zero (hval.symm.trans h12)
    have hrank : (slice 2 skewTensor 0).rank = 2 :=
      Matrix.rank_eq_two_of_mem_skewThreeSubspace_of_ne_zero
        (sliceSpan_two_skewTensor ▸ slice_mem_sliceSpan 2 skewTensor 0) hne
    exact hrank ▸ rank_le_maxRank hmem

/-- The skew-symmetric 3-tensor `skewTensor` is not binding. -/
theorem not_isBinding_skewTensor : ¬ IsBinding skewTensor := by
  rw [isBinding_iff]
  rintro ⟨i, _, _, hi, _⟩
  rw [maxRank_skewTensor i] at hi
  omega

/-- The scalar invertible matrix `c • 1` in `GL_n(ℂ)` for `c : ℂˣ`. -/
noncomputable def scalarGL {n : ℕ} (c : ℂˣ) : Matrix.GeneralLinearGroup (Fin n) ℂ where
  val := (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  inv := (c⁻¹ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  val_inv := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]; simp
  inv_val := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]; simp

@[simp, grind =] theorem coe_scalarGL {n : ℕ} (c : ℂˣ) :
    ((scalarGL (n := n) c : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by rfl

/-- For any `g ∈ SL_3(ℂ)` and `a, b, c ∈ ℂˣ` with `a * b * c = 1`, the triple
`(a • g, b • g, c • g)` stabilizes `skewTensor`. -/
theorem slThreeDiag_mem_stabilizerSubgroup (g : Matrix.SpecialLinearGroup (Fin 3) ℂ)
    (a b c : ℂˣ) (habc : a * b * c = 1) :
    ![scalarGL a * g.toGL, scalarGL b * g.toGL, scalarGL c * g.toGL] ∈
      stabilizerSubgroup skewTensor := by
  rw [mem_stabilizerSubgroup_iff]
  apply tensorCoord_ext; intro i j k
  rw [tensorCoord_tensorAction]
  have hcoord (x y z : Fin 3) :
      tensorCoord skewTensor x y z =
        Matrix.det (Matrix.of fun r s : Fin 3 ↦ (if ![x, y, z] r = s then (1 : ℂ) else 0)) := by
    rw [tensorCoord_skewTensor, ← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    by_cases h : π 0 = x ∧ π 1 = y ∧ π 2 = z
    · simp [h.1, h.2.1, h.2.2]
    · by_cases h0 : π 0 = x
      · by_cases h1 : π 1 = y
        · have h2 : π 2 ≠ z := fun h2 ↦ h ⟨h0, h1, h2⟩
          simp [h, h2.symm]
        · simp [h, Ne.symm h1]
      · simp [h, Ne.symm h0]
  have hact :
      (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
        ((scalarGL a * g.toGL : Matrix.GeneralLinearGroup (Fin 3) ℂ) :
            Matrix (Fin 3) (Fin 3) ℂ) i p *
        ((scalarGL b * g.toGL : Matrix.GeneralLinearGroup (Fin 3) ℂ) :
            Matrix (Fin 3) (Fin 3) ℂ) j q *
        ((scalarGL c * g.toGL : Matrix.GeneralLinearGroup (Fin 3) ℂ) :
            Matrix (Fin 3) (Fin 3) ℂ) k r *
        tensorCoord skewTensor p q r) =
      ((a : ℂ) * (b : ℂ) * (c : ℂ)) *
        Matrix.det ((g : Matrix (Fin 3) (Fin 3) ℂ).submatrix ![i, j, k] id) := by
    have hmul (u : ℂˣ) (x y : Fin 3) :
        ((scalarGL u * g.toGL : Matrix.GeneralLinearGroup (Fin 3) ℂ) :
            Matrix (Fin 3) (Fin 3) ℂ) x y =
          (u : ℂ) * (g : Matrix (Fin 3) (Fin 3) ℂ) x y := by
      simp
    simp_rw [hmul, tensorCoord_skewTensor, Finset.mul_sum]
    have hdet :
        Matrix.det ((g : Matrix (Fin 3) (Fin 3) ℂ).submatrix ![i, j, k] id) =
          ∑ π : Equiv.Perm (Fin 3),
            ((Equiv.Perm.sign π : ℤ) : ℂ) *
              (g : Matrix (Fin 3) (Fin 3) ℂ) i (π 0) *
              (g : Matrix (Fin 3) (Fin 3) ℂ) j (π 1) *
              (g : Matrix (Fin 3) (Fin 3) ℂ) k (π 2) := by
      rw [← Matrix.det_transpose, Matrix.det_apply']
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Fin.prod_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, mul_assoc]
    rw [hdet, Finset.mul_sum]
    have hswap :
        (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ π : Equiv.Perm (Fin 3),
          (a : ℂ) * (g : Matrix (Fin 3) (Fin 3) ℂ) i p *
            ((b : ℂ) * (g : Matrix (Fin 3) (Fin 3) ℂ) j q) *
            ((c : ℂ) * (g : Matrix (Fin 3) (Fin 3) ℂ) k r) *
            (if π 0 = p ∧ π 1 = q ∧ π 2 = r then ((Equiv.Perm.sign π : ℤ) : ℂ) else 0)) =
        ∑ π : Equiv.Perm (Fin 3), ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
          (a : ℂ) * (g : Matrix (Fin 3) (Fin 3) ℂ) i p *
            ((b : ℂ) * (g : Matrix (Fin 3) (Fin 3) ℂ) j q) *
            ((c : ℂ) * (g : Matrix (Fin 3) (Fin 3) ℂ) k r) *
            (if π 0 = p ∧ π 1 = q ∧ π 2 = r then ((Equiv.Perm.sign π : ℤ) : ℂ) else 0) := by
      let F : (Fin 3 × Fin 3 × Fin 3) → Equiv.Perm (Fin 3) → ℂ := fun ⟨p, q, r⟩ π ↦
        (a : ℂ) * (g : Matrix (Fin 3) (Fin 3) ℂ) i p *
          ((b : ℂ) * (g : Matrix (Fin 3) (Fin 3) ℂ) j q) *
          ((c : ℂ) * (g : Matrix (Fin 3) (Fin 3) ℂ) k r) *
          (if π 0 = p ∧ π 1 = q ∧ π 2 = r then ((Equiv.Perm.sign π : ℤ) : ℂ) else 0)
      simpa only [F, Fintype.sum_prod_type] using
        Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := F)
    rw [hswap]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem (π 0) (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem (π 1) (Finset.mem_univ _)]
      · rw [Finset.sum_eq_single_of_mem (π 2) (Finset.mem_univ _)]
        · simp; ring
        · intro r _ hr; simp [Ne.symm hr]
      · intro q _ hq; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hq]
    · intro p _ hp
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hp]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [hact]
  have habc' : (a : ℂ) * (b : ℂ) * (c : ℂ) = 1 := by
    have := congrArg Units.val habc
    simpa using this
  rw [habc', one_mul, hcoord]
  have hsub : (g : Matrix (Fin 3) (Fin 3) ℂ).submatrix ![i, j, k] id =
      (Matrix.of fun r s : Fin 3 ↦ (if ![i, j, k] r = s then (1 : ℂ) else 0)) *
        (g : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext r s
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsub, Matrix.det_mul, g.prop, mul_one]

/-- The stabilizer Lie algebra of `skewTensor` has dimension `10`. -/
theorem finrank_stabLie_skewTensor : Module.finrank ℂ (stabLie skewTensor) = 10 := by
  have hD_val :
      tensorCoord skewTensor 0 1 2 = 1 ∧ tensorCoord skewTensor 1 2 0 = 1 ∧
      tensorCoord skewTensor 2 0 1 = 1 ∧ tensorCoord skewTensor 0 2 1 = -1 ∧
      tensorCoord skewTensor 2 1 0 = -1 ∧ tensorCoord skewTensor 1 0 2 = -1 := by
    have hev (π : Equiv.Perm (Fin 3)) (a b c : Fin 3) (h0 : π 0 = a) (h1 : π 1 = b)
        (h2 : π 2 = c) : tensorCoord skewTensor a b c = ((Equiv.Perm.sign π : ℤ) : ℂ) := by
      rw [tensorCoord_skewTensor, Finset.sum_eq_single_of_mem π (Finset.mem_univ π)]
      · simp [h0, h1, h2]
      · intro τ _ hτ
        have hnot : ¬ (τ 0 = a ∧ τ 1 = b ∧ τ 2 = c) := fun ⟨q0, q1, q2⟩ ↦
          hτ (Equiv.ext fun r ↦ by fin_cases r <;> simp [h0, h1, h2, q0, q1, q2])
        simp [hnot]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hev 1 0 1 2 rfl rfl rfl]; simp
    · rw [hev (Equiv.swap 0 1 * Equiv.swap 1 2) 1 2 0 (by decide) (by decide) (by decide),
        map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; norm_num
    · rw [hev (Equiv.swap 1 2 * Equiv.swap 0 1) 2 0 1 (by decide) (by decide) (by decide),
        map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; norm_num
    · rw [hev (Equiv.swap 1 2) 0 2 1 (by decide) (by decide) (by decide),
        Equiv.Perm.sign_swap (by decide)]; norm_num
    · rw [hev (Equiv.swap 0 2) 2 1 0 (by decide) (by decide) (by decide),
        Equiv.Perm.sign_swap (by decide)]; norm_num
    · rw [hev (Equiv.swap 0 1) 1 0 2 (by decide) (by decide) (by decide),
        Equiv.Perm.sign_swap (by decide)]; norm_num
  have hD_zero {i j k : Fin 3} (h : i = j ∨ i = k ∨ j = k) :
      tensorCoord skewTensor i j k = 0 := by
    rw [tensorCoord_skewTensor]
    refine Finset.sum_eq_zero fun π _ ↦ ?_
    have hnot : ¬ (π 0 = i ∧ π 1 = j ∧ π 2 = k) := by
      rintro ⟨h0, h1, h2⟩
      rcases h with rfl | rfl | rfl
      · exact (by decide : (0 : Fin 3) ≠ 1) (π.injective (h0.trans h1.symm))
      · exact (by decide : (0 : Fin 3) ≠ 2) (π.injective (h0.trans h2.symm))
      · exact (by decide : (1 : Fin 3) ≠ 2) (π.injective (h1.trans h2.symm))
    simp [hnot]
  let e : stabLie skewTensor ≃ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ × ℂ :=
    { toFun := fun ⟨X, _⟩ ↦ (X 0, X 1 0 0 - X 0 0 0)
      map_add' := fun ⟨X, _⟩ ⟨Y, _⟩ ↦ by
        ext i j
        · rfl
        · change (X 1 0 0 + Y 1 0 0) - (X 0 0 0 + Y 0 0 0) =
            (X 1 0 0 - X 0 0 0) + (Y 1 0 0 - Y 0 0 0); ring
      map_smul' := fun c ⟨X, _⟩ ↦ by
        ext i j
        · rfl
        · change c * X 1 0 0 - c * X 0 0 0 = c * (X 1 0 0 - X 0 0 0); ring
      invFun := fun ⟨A, β⟩ ↦
        ⟨![A, A + β • 1, A - (Matrix.trace A + β) • 1], by
          rw [mem_stabLie_iff]
          apply tensorCoord_ext; intro i j k
          rw [tensorCoord_infinitesimalAction, tensorCoord_zero]
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.add_apply,
            Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.trace,
            Matrix.diag_apply]
          fin_cases i <;> fin_cases j <;> fin_cases k <;>
            simp [hD_val, hD_zero] <;> ring⟩
      left_inv := fun ⟨X, hX⟩ ↦ by
        have hcoord (i j k : Fin 3) :
            (∑ p : Fin 3, X 0 i p * tensorCoord skewTensor p j k) +
              (∑ p : Fin 3, X 1 j p * tensorCoord skewTensor i p k) +
              (∑ p : Fin 3, X 2 k p * tensorCoord skewTensor i j p) = 0 := by
          have := congrArg (fun T ↦ tensorCoord T i j k) (mem_stabLie_iff.mp hX)
          rwa [tensorCoord_infinitesimalAction, tensorCoord_zero] at this
        have h012 : X 0 0 0 + X 1 1 1 + X 2 2 2 = 0 := by
          simpa [Fin.sum_univ_three, hD_val, hD_zero] using hcoord 0 1 2
        have h102 : -X 0 1 1 + -X 1 0 0 + -X 2 2 2 = 0 := by
          simpa [Fin.sum_univ_three, hD_val, hD_zero] using hcoord 1 0 2
        have h021 : -X 0 0 0 + -X 1 2 2 + -X 2 1 1 = 0 := by
          simpa [Fin.sum_univ_three, hD_val, hD_zero] using hcoord 0 2 1
        have h201 : X 0 2 2 + X 1 0 0 + X 2 1 1 = 0 := by
          simpa [Fin.sum_univ_three, hD_val, hD_zero] using hcoord 2 0 1
        have h120 : X 0 1 1 + X 1 2 2 + X 2 0 0 = 0 := by
          simpa [Fin.sum_univ_three, hD_val, hD_zero] using hcoord 1 2 0
        have h001 : X 0 0 2 + -X 1 0 2 = 0 := by
          simpa [Fin.sum_univ_three, hD_val, hD_zero] using hcoord 0 0 1
        have h002 : -X 0 0 1 + X 1 0 1 = 0 := by
          simpa [Fin.sum_univ_three, hD_val, hD_zero] using hcoord 0 0 2
        have h110 : -X 0 1 2 + X 1 1 2 = 0 := by
          simpa [Fin.sum_univ_three, hD_val, hD_zero] using hcoord 1 1 0
        have h112 : X 0 1 0 + -X 1 1 0 = 0 := by
          simpa [Fin.sum_univ_three, hD_val, hD_zero] using hcoord 1 1 2
        have h220 : X 0 2 1 + -X 1 2 1 = 0 := by
          simpa [Fin.sum_univ_three, hD_val, hD_zero] using hcoord 2 2 0
        have h221 : -X 0 2 0 + X 1 2 0 = 0 := by
          simpa [Fin.sum_univ_three, hD_val, hD_zero] using hcoord 2 2 1
        have h011 : -X 1 1 2 + X 2 1 2 = 0 := by
          simpa [Fin.sum_univ_three, hD_val, hD_zero] using hcoord 0 1 1
        have h022 : X 1 2 1 + -X 2 2 1 = 0 := by
          simpa [Fin.sum_univ_three, hD_val, hD_zero] using hcoord 0 2 2
        have h100 : X 1 0 2 + -X 2 0 2 = 0 := by
          simpa [Fin.sum_univ_three, hD_val, hD_zero] using hcoord 1 0 0
        have h122 : -X 1 2 0 + X 2 2 0 = 0 := by
          simpa [Fin.sum_univ_three, hD_val, hD_zero] using hcoord 1 2 2
        have h200 : -X 1 0 1 + X 2 0 1 = 0 := by
          simpa [Fin.sum_univ_three, hD_val, hD_zero] using hcoord 2 0 0
        have h211 : X 1 1 0 + -X 2 1 0 = 0 := by
          simpa [Fin.sum_univ_three, hD_val, hD_zero] using hcoord 2 1 1
        apply Subtype.ext; funext m; ext i j
        match m with
        | 0 => rfl
        | 1 =>
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.add_apply,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          match i, j with
          | 0, 0 => simp only [↓reduceIte, mul_one]; ring
          | 0, 1 =>
            simp only [Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
            linear_combination -h002
          | 0, 2 =>
            simp only [Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
            linear_combination h001
          | 1, 0 =>
            simp only [Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
            linear_combination h112
          | 1, 1 => simp only [↓reduceIte, mul_one]; linear_combination -h012 - h102
          | 1, 2 =>
            simp only [Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
            linear_combination -h110
          | 2, 0 =>
            simp only [Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
            linear_combination -h221
          | 2, 1 =>
            simp only [Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
            linear_combination h220
          | 2, 2 => simp only [↓reduceIte, mul_one]; linear_combination h021 + h201
        | 2 =>
          simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.sub_apply,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
            Fin.sum_univ_three]
          match i, j with
          | 0, 0 => simp only [↓reduceIte, mul_one]; linear_combination -h120 - h021 - h201
          | 0, 1 =>
            simp only [Fin.reduceEq, ↓reduceIte, mul_zero, sub_zero]
            linear_combination -h002 - h200
          | 0, 2 =>
            simp only [Fin.reduceEq, ↓reduceIte, mul_zero, sub_zero]
            linear_combination h001 + h100
          | 1, 0 =>
            simp only [Fin.reduceEq, ↓reduceIte, mul_zero, sub_zero]
            linear_combination h112 + h211
          | 1, 1 => simp only [↓reduceIte, mul_one]; linear_combination -h201
          | 1, 2 =>
            simp only [Fin.reduceEq, ↓reduceIte, mul_zero, sub_zero]
            linear_combination -h110 - h011
          | 2, 0 =>
            simp only [Fin.reduceEq, ↓reduceIte, mul_zero, sub_zero]
            linear_combination -h221 - h122
          | 2, 1 =>
            simp only [Fin.reduceEq, ↓reduceIte, mul_zero, sub_zero]
            linear_combination h220 + h022
          | 2, 2 => simp only [↓reduceIte, mul_one]; linear_combination h102
      right_inv := fun ⟨A, β⟩ ↦ by ext <;> simp }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_matrix, Module.finrank_self,
    Fintype.card_fin]

end SkewExample

end Papers.arxiv_2609_17280
