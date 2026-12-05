module

/- Source paper attribution (adapted work):
   Title: A geometric proof of Peck's theorem
   Authors: Kavita Dhanda, Josh Flynn, Alan Haynes
   Source: https://arxiv.org/abs/2609.29469 (arXiv:2609.29469, 2026-09-24, math.NT)
   Copyright: Copyright (c) 2026 Kavita Dhanda, Josh Flynn, Alan Haynes
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
   License URL: https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided as-is without warranties per Section 5 of CC BY 4.0.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Prepared without endorsement by the original authors or arXiv. -/

public import Mathlib.Data.Matrix.Basic
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual

/-!
# Real Minkowski Embedding and Conjugate Ordering for Real Number Fields

Formalization of the canonical ordering of infinite places (`realPlace`, `otherRealEquiv`,
`complexEquiv`), real coordinate partitions (`realIdx`, `complexReIdx`, `complexImIdx`,
`complexPosIdx`, `complexConjIdx`), real Minkowski identification
`mixedToRealEquiv : mixedSpace K ≃ₗ[ℝ] (Fin (d + 1) → ℝ)`, the Minkowski embedding
`minkowskiEmb : K →ₗ[ℚ] (Fin (d + 1) → ℝ)`, the `traceSignVec` dot-product identity for
`Tr_{K/ℚ}(x * y)`, and the conjugate embeddings `sigmaConj` from Section 2 of Dhanda, Flynn, and
Haynes, *A geometric proof of Peck's theorem* (`arXiv:2609.29469`).

## Main declarations

* `Papers.arxiv_2609_29469.realPlace`, `Papers.arxiv_2609_29469.otherRealEquiv`,
  `Papers.arxiv_2609_29469.complexEquiv`: canonical ordering of the infinite places of a real
  number field `K ⊆ ℝ` starting at the identity real place `realPlace K`.
* `Papers.arxiv_2609_29469.mixedToRealEquiv`, `Papers.arxiv_2609_29469.minkowskiEmb`,
  `Papers.arxiv_2609_29469.sigmaConj`: real coordinate identification
  `mixedSpace K ≃ₗ[ℝ] (Fin (d+1) → ℝ)`, Minkowski embedding `σ : K →ₗ[ℚ] (Fin (d + 1) → ℝ)`, and
  the `d` non-identity complex embeddings `σ₁, ..., σ_d` of `K`.
* `Papers.arxiv_2609_29469.dotProduct_traceSignVec_minkowskiEmb`,
  `Papers.arxiv_2609_29469.trace_eq_coe_add_sum_sigmaConj`,
  `Papers.arxiv_2609_29469.norm_eq_coe_mul_prod_sigmaConj_complex`: trace and norm formulas in
  terms of `minkowskiEmb` and `sigmaConj`.

## Source correspondence

* Section 2 (Minkowski embedding `σ` and conjugates `σ₀, ..., σ_d`): `realPlace`,
  `mixedToRealEquiv`, `minkowskiEmb`, `sigmaConj`, and their trace/norm identities.

## Formalization Notes

None.
-/

public section

open Matrix Module NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ComplexConjugate

namespace Papers.arxiv_2609_29469

section InfinitePlacesAndMinkowski

/-- The distinguished real infinite place of `K ⊆ ℝ` given by the inclusion `K ↪ ℝ ↪ ℂ`. -/
noncomputable def realPlace (K : IntermediateField ℚ ℝ) : InfinitePlace K :=
  InfinitePlace.mk (Complex.ofRealHom.comp K.val.toRingHom)

/-- Definitional unfolding of `realPlace`. -/
theorem realPlace_def (K : IntermediateField ℚ ℝ) :
    realPlace K = InfinitePlace.mk (Complex.ofRealHom.comp K.val.toRingHom) := by
  rw [realPlace]

/-- The distinguished place `realPlace K` of `K ⊆ ℝ` is real. -/
theorem isReal_realPlace (K : IntermediateField ℚ ℝ) : (realPlace K).IsReal := by
  rw [realPlace_def, isReal_mk_iff, ComplexEmbedding.isReal_iff]; ext x; simp

@[simp] theorem embedding_realPlace (K : IntermediateField ℚ ℝ) :
    (realPlace K).embedding = Complex.ofRealHom.comp K.val.toRingHom := by
  rw [realPlace_def]; exact embedding_mk_eq_of_isReal (by ext x; simp)

@[simp] theorem embedding_of_isReal_realPlace (K : IntermediateField ℚ ℝ) (x : K) :
    embedding_of_isReal (isReal_realPlace K) x = (x : ℝ) := by
  apply Complex.ofReal_injective; rw [embedding_of_isReal_apply, embedding_realPlace]; rfl

/-- Every real algebraic number field `K ⊆ ℝ` has at least one real infinite place. -/
theorem one_le_nrRealPlaces (K : IntermediateField ℚ ℝ) [NumberField K] :
    1 ≤ nrRealPlaces K := by
  classical
  exact Fintype.card_pos_iff.mpr ⟨⟨realPlace K, isReal_realPlace K⟩⟩

/-- For a real number field `K ⊆ ℝ` of degree `d + 1`, the remaining `r = nrRealPlaces K - 1`
real places and `z = nrComplexPlaces K` complex places satisfy `r + 2z = d`. -/
theorem nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces {d : ℕ}
    {K : IntermediateField ℚ ℝ} [NumberField K] (hdim : Module.finrank ℚ K = d + 1) :
    (nrRealPlaces K - 1) + 2 * nrComplexPlaces K = d := by
  have h1 := one_le_nrRealPlaces K; have h2 := card_add_two_mul_card_eq_rank K; omega

/-- Canonical enumeration of the `nrRealPlaces K - 1` non-identity real places of `K ⊆ ℝ`. -/
noncomputable def otherRealEquiv (K : IntermediateField ℚ ℝ) [NumberField K] :
    Fin (nrRealPlaces K - 1) ≃ {w : InfinitePlace K // w.IsReal ∧ w ≠ realPlace K} := by
  classical
  let e1 : {w : InfinitePlace K // w.IsReal ∧ w ≠ realPlace K} ≃
      {w : {w : InfinitePlace K // w.IsReal} // w ≠ ⟨realPlace K, isReal_realPlace K⟩} :=
    { toFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, fun h ↦ w.2.2 (congrArg Subtype.val h)⟩
      invFun := fun w ↦ ⟨w.1.1, w.1.2, fun h ↦ w.2 (Subtype.ext h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : Fintype.card {w : {w : InfinitePlace K // w.IsReal} //
      w ≠ ⟨realPlace K, isReal_realPlace K⟩} = nrRealPlaces K - 1 := by
    have hsplit := Fintype.card_subtype_compl (fun w : {w : InfinitePlace K // w.IsReal} ↦
      w = ⟨realPlace K, isReal_realPlace K⟩)
    simp only [Fintype.card_subtype_eq] at hsplit
    exact hsplit
  exact (Fintype.equivFinOfCardEq hcard).symm.trans e1.symm

/-- Canonical enumeration of the `nrComplexPlaces K` complex places of `K ⊆ ℝ`. -/
noncomputable def complexEquiv (K : IntermediateField ℚ ℝ) [NumberField K] :
    Fin (nrComplexPlaces K) ≃ {w : InfinitePlace K // w.IsComplex} := by
  classical
  exact (Fintype.equivFinOfCardEq (rfl : Fintype.card {w : InfinitePlace K // w.IsComplex} =
    nrComplexPlaces K)).symm

/-- Equivalence splitting the real places of `K ⊆ ℝ` into `realPlace K` and the remaining
`nrRealPlaces K - 1` real places indexed by `otherRealEquiv K`. -/
noncomputable def realPlaceEquiv (K : IntermediateField ℚ ℝ) [NumberField K] :
    Unit ⊕ Fin (nrRealPlaces K - 1) ≃ {w : InfinitePlace K // w.IsReal} := by
  classical
  exact
    { toFun := fun
        | Sum.inl () => ⟨realPlace K, isReal_realPlace K⟩
        | Sum.inr k => ⟨(otherRealEquiv K k).1, (otherRealEquiv K k).2.1⟩
      invFun := fun w ↦ if h : w.1 = realPlace K then Sum.inl ()
        else Sum.inr ((otherRealEquiv K).symm ⟨w.1, w.2, h⟩)
      left_inv := fun
        | Sum.inl () => by simp
        | Sum.inr k => by simp [(otherRealEquiv K k).2.2]
      right_inv := fun ⟨w, hw⟩ ↦ by by_cases h : w = realPlace K <;> simp [h] }

@[simp] private lemma realPlaceEquiv_inl (K : IntermediateField ℚ ℝ) [NumberField K] :
    realPlaceEquiv K (Sum.inl ()) = ⟨realPlace K, isReal_realPlace K⟩ := by
  rw [realPlaceEquiv]; rfl

@[simp] private lemma realPlaceEquiv_inr (K : IntermediateField ℚ ℝ) [NumberField K]
    (k : Fin (nrRealPlaces K - 1)) :
    realPlaceEquiv K (Sum.inr k) = ⟨(otherRealEquiv K k).1, (otherRealEquiv K k).2.1⟩ := by
  rw [realPlaceEquiv]; rfl

private def twoMulEquiv (z : ℕ) : Fin z × Fin 2 ≃ Fin (2 * z) where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun t := (⟨t.val / 2, by omega⟩, ⟨t.val % 2, by omega⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv t := by ext; dsimp; omega

private lemma twoMulEquiv_zero (z : ℕ) (j : Fin z) :
    (twoMulEquiv z (j, 0)).val = 2 * j.val := by simp [twoMulEquiv]

private lemma twoMulEquiv_one (z : ℕ) (j : Fin z) :
    (twoMulEquiv z (j, 1)).val = 2 * j.val + 1 := by simp [twoMulEquiv]

private def twoSumEquiv (z : ℕ) : Fin z ⊕ Fin z ≃ Fin z × Fin 2 where
  toFun x := match x with | Sum.inl j => (j, 0) | Sum.inr j => (j, 1)
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv x := by rcases x with j | j <;> simp
  right_inv p := by rcases p with ⟨j, b⟩; fin_cases b <;> simp

private def unitSumEquiv (d : ℕ) : Unit ⊕ Fin d ≃ Fin (d + 1) where
  toFun x := match x with | Sum.inl () => 0 | Sum.inr i => i.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv x := by rcases x with ⟨⟩ | i <;> simp
  right_inv i := by refine Fin.cases ?_ ?_ i <;> simp

section RealCoords

variable {d : ℕ} {K : IntermediateField ℚ ℝ} [NumberField K]
variable (hdim : Module.finrank ℚ K = d + 1)

/-- Index in `Fin d` corresponding to the `k`-th non-identity real place (`1 ≤ k + 1 ≤ r`). -/
noncomputable def realIdx (k : Fin (nrRealPlaces K - 1)) : Fin d :=
  ⟨k.val, by have := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim; omega⟩

/-- Index in `Fin d` corresponding to the real part of the `j`-th complex place in Minkowski
coordinates (`r + 2j`). -/
noncomputable def complexReIdx (j : Fin (nrComplexPlaces K)) : Fin d :=
  ⟨(nrRealPlaces K - 1) + 2 * j.val, by
    have := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim; omega⟩

/-- Index in `Fin d` corresponding to the imaginary part of the `j`-th complex place in
Minkowski coordinates (`r + 2j + 1`). -/
noncomputable def complexImIdx (j : Fin (nrComplexPlaces K)) : Fin d :=
  ⟨(nrRealPlaces K - 1) + 2 * j.val + 1, by
    have := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim; omega⟩

/-- Index in `Fin d` corresponding to the `j`-th complex embedding `σ_{r+j}` (`r + j`). -/
noncomputable def complexPosIdx (j : Fin (nrComplexPlaces K)) : Fin d :=
  ⟨(nrRealPlaces K - 1) + j.val, by
    have := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim; omega⟩

/-- Index in `Fin d` corresponding to the conjugate embedding `σ_{r+z+j} = conj ∘ σ_{r+j}`
(`r + z + j`). -/
noncomputable def complexConjIdx (j : Fin (nrComplexPlaces K)) : Fin d :=
  ⟨(nrRealPlaces K - 1) + nrComplexPlaces K + j.val, by
    have := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim; omega⟩

@[simp] theorem realIdx_val (k : Fin (nrRealPlaces K - 1)) : (realIdx hdim k).val = k.val := by
  rw [realIdx]

@[simp] theorem complexReIdx_val (j : Fin (nrComplexPlaces K)) :
    (complexReIdx hdim j).val = (nrRealPlaces K - 1) + 2 * j.val := by rw [complexReIdx]

@[simp] theorem complexImIdx_val (j : Fin (nrComplexPlaces K)) :
    (complexImIdx hdim j).val = (nrRealPlaces K - 1) + 2 * j.val + 1 := by rw [complexImIdx]

@[simp] theorem complexPosIdx_val (j : Fin (nrComplexPlaces K)) :
    (complexPosIdx hdim j).val = (nrRealPlaces K - 1) + j.val := by rw [complexPosIdx]

@[simp] theorem complexConjIdx_val (j : Fin (nrComplexPlaces K)) :
    (complexConjIdx hdim j).val = (nrRealPlaces K - 1) + nrComplexPlaces K + j.val := by
  rw [complexConjIdx]

theorem realIdx_injective : Function.Injective (realIdx hdim) :=
  fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)

theorem complexReIdx_injective : Function.Injective (complexReIdx hdim) :=
  fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp only [complexReIdx_val] at this; omega)

theorem complexImIdx_injective : Function.Injective (complexImIdx hdim) :=
  fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp only [complexImIdx_val] at this; omega)

theorem realIdx_ne_complexReIdx (k : Fin (nrRealPlaces K - 1)) (j : Fin (nrComplexPlaces K)) :
    realIdx hdim k ≠ complexReIdx hdim j := fun h ↦ by
  have := congrArg Fin.val h; simp only [realIdx_val, complexReIdx_val] at this; omega

theorem realIdx_ne_complexImIdx (k : Fin (nrRealPlaces K - 1)) (j : Fin (nrComplexPlaces K)) :
    realIdx hdim k ≠ complexImIdx hdim j := fun h ↦ by
  have := congrArg Fin.val h; simp only [realIdx_val, complexImIdx_val] at this; omega

theorem complexReIdx_ne_complexImIdx (j₁ j₂ : Fin (nrComplexPlaces K)) :
    complexReIdx hdim j₁ ≠ complexImIdx hdim j₂ := fun h ↦ by
  have := congrArg Fin.val h; simp only [complexReIdx_val, complexImIdx_val] at this; omega

/-- Partition of `Fin d` into real coordinates, real parts of complex places, and imaginary
parts of complex places. -/
noncomputable def tailIndexEquiv :
    Fin (nrRealPlaces K - 1) ⊕ (Fin (nrComplexPlaces K) × Fin 2) ≃ Fin d :=
  let hrz := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim
  (Equiv.sumCongr (Equiv.refl _) (twoMulEquiv _)).trans
    (finSumFinEquiv.trans (finCongr hrz))

@[simp] theorem tailIndexEquiv_inl (k : Fin (nrRealPlaces K - 1)) :
    tailIndexEquiv hdim (Sum.inl k) = realIdx hdim k := by
  ext; simp [tailIndexEquiv, finSumFinEquiv_apply_left]

@[simp] theorem tailIndexEquiv_inr_zero (j : Fin (nrComplexPlaces K)) :
    tailIndexEquiv hdim (Sum.inr (j, 0)) = complexReIdx hdim j := by
  ext; simp [tailIndexEquiv, finSumFinEquiv_apply_right, twoMulEquiv_zero]

@[simp] theorem tailIndexEquiv_inr_one (j : Fin (nrComplexPlaces K)) :
    tailIndexEquiv hdim (Sum.inr (j, 1)) = complexImIdx hdim j := by
  ext; simp [tailIndexEquiv, finSumFinEquiv_apply_right, twoMulEquiv_one]; omega

/-- Partition of `Fin (d + 1)` into coordinate `0` (identity real place) and `Fin d`. -/
noncomputable def mixedIndexEquiv :
    Unit ⊕ (Fin (nrRealPlaces K - 1) ⊕ (Fin (nrComplexPlaces K) × Fin 2)) ≃ Fin (d + 1) :=
  (Equiv.sumCongr (Equiv.refl Unit) (tailIndexEquiv hdim)).trans (unitSumEquiv d)

@[simp] theorem mixedIndexEquiv_inl (u : Unit) : mixedIndexEquiv hdim (Sum.inl u) = 0 := by
  simp [mixedIndexEquiv, unitSumEquiv]

@[simp] theorem mixedIndexEquiv_inr (x) :
    mixedIndexEquiv hdim (Sum.inr x) = (tailIndexEquiv hdim x).succ := by
  simp [mixedIndexEquiv, unitSumEquiv]

private noncomputable def evalMixedCoord (x : mixedSpace K) :
    Unit ⊕ (Fin (nrRealPlaces K - 1) ⊕ (Fin (nrComplexPlaces K) × Fin 2)) → ℝ
  | Sum.inl () => x.1 ⟨realPlace K, isReal_realPlace K⟩
  | Sum.inr (Sum.inl k) => x.1 ⟨(otherRealEquiv K k).1, (otherRealEquiv K k).2.1⟩
  | Sum.inr (Sum.inr (j, b)) =>
      if b = 0 then (x.2 (complexEquiv K j)).re else (x.2 (complexEquiv K j)).im

private lemma evalMixedCoord_add (x y : mixedSpace K) :
    evalMixedCoord (x + y) = evalMixedCoord x + evalMixedCoord y := by
  ext u; rcases u with ⟨⟩ | k | ⟨j, b⟩ <;> [rfl; rfl; (dsimp [evalMixedCoord]; split_ifs <;> simp)]

private lemma evalMixedCoord_smul (c : ℝ) (x : mixedSpace K) :
    evalMixedCoord (c • x) = c • evalMixedCoord x := by
  ext u; rcases u with ⟨⟩ | k | ⟨j, b⟩ <;> [rfl; rfl; (dsimp [evalMixedCoord]; split_ifs <;> simp)]

/-- Canonical `ℝ`-linear equivalence `mixedSpace K ≃ₗ[ℝ] (Fin (d + 1) → ℝ)` placing the
identity real embedding at coordinate `0`, the remaining real places at `1 .. r`, and the real
and imaginary parts of the complex places at `r + 1 .. r + 2z`. -/
noncomputable def mixedToRealEquiv : mixedSpace K ≃ₗ[ℝ] (Fin (d + 1) → ℝ) where
  toFun x i := evalMixedCoord x ((mixedIndexEquiv hdim).symm i)
  map_add' x y := by ext i; simp [evalMixedCoord_add]
  map_smul' c x := by ext i; simp [evalMixedCoord_smul]
  invFun v :=
    (fun w ↦ match (realPlaceEquiv K).symm w with
      | Sum.inl () => v 0
      | Sum.inr k => v (realIdx hdim k).succ,
     fun w ↦
      let j := (complexEquiv K).symm w
      ⟨v (complexReIdx hdim j).succ, v (complexImIdx hdim j).succ⟩)
  left_inv x := by
    ext w
    · obtain ⟨u, rfl⟩ := (realPlaceEquiv K).surjective w
      dsimp; rw [Equiv.symm_apply_apply]
      rcases u with ⟨⟩ | k
      · dsimp
        rw [realPlaceEquiv_inl, ← mixedIndexEquiv_inl hdim (), Equiv.symm_apply_apply]; rfl
      · dsimp
        have hk : (realIdx hdim k).succ = mixedIndexEquiv hdim (Sum.inr (Sum.inl k)) := by
          rw [mixedIndexEquiv_inr, tailIndexEquiv_inl]
        rw [realPlaceEquiv_inr, hk, Equiv.symm_apply_apply]; rfl
    · obtain ⟨j, rfl⟩ := (complexEquiv K).surjective w
      dsimp; rw [Equiv.symm_apply_apply]
      have hre : (complexReIdx hdim j).succ =
          mixedIndexEquiv hdim (Sum.inr (Sum.inr (j, 0))) := by
        rw [mixedIndexEquiv_inr, tailIndexEquiv_inr_zero]
      have him : (complexImIdx hdim j).succ =
          mixedIndexEquiv hdim (Sum.inr (Sum.inr (j, 1))) := by
        rw [mixedIndexEquiv_inr, tailIndexEquiv_inr_one]
      apply Complex.ext
      · rw [hre, Equiv.symm_apply_apply]; rfl
      · rw [him, Equiv.symm_apply_apply]; rfl
  right_inv v := by
    ext i; obtain ⟨u, rfl⟩ := (mixedIndexEquiv hdim).surjective i
    dsimp; rw [Equiv.symm_apply_apply]
    rcases u with ⟨⟩ | k | ⟨j, b⟩
    · dsimp [evalMixedCoord]; rw [← realPlaceEquiv_inl K, Equiv.symm_apply_apply]; rfl
    · dsimp [evalMixedCoord]; rw [← realPlaceEquiv_inr K k, Equiv.symm_apply_apply]; simp
    · fin_cases b <;> [
        (dsimp [evalMixedCoord]; rw [Equiv.symm_apply_apply]; simp);
        (dsimp [evalMixedCoord]; rw [Equiv.symm_apply_apply]; simp)]

@[simp] theorem mixedToRealEquiv_apply_zero (x : mixedSpace K) :
    mixedToRealEquiv hdim x 0 = x.1 ⟨realPlace K, isReal_realPlace K⟩ := by
  dsimp [mixedToRealEquiv]; rw [← mixedIndexEquiv_inl hdim (), Equiv.symm_apply_apply]; rfl

@[simp] theorem mixedToRealEquiv_apply_real (x : mixedSpace K) (k : Fin (nrRealPlaces K - 1)) :
    mixedToRealEquiv hdim x (realIdx hdim k).succ =
      x.1 ⟨(otherRealEquiv K k).1, (otherRealEquiv K k).2.1⟩ := by
  dsimp [mixedToRealEquiv]
  rw [show (realIdx hdim k).succ = mixedIndexEquiv hdim (Sum.inr (Sum.inl k)) by simp,
    Equiv.symm_apply_apply]; rfl

@[simp] theorem mixedToRealEquiv_apply_complex_re (x : mixedSpace K)
    (j : Fin (nrComplexPlaces K)) :
    mixedToRealEquiv hdim x (complexReIdx hdim j).succ = (x.2 (complexEquiv K j)).re := by
  dsimp [mixedToRealEquiv]
  rw [show (complexReIdx hdim j).succ = mixedIndexEquiv hdim (Sum.inr (Sum.inr (j, 0))) by simp,
    Equiv.symm_apply_apply]; rfl

@[simp] theorem mixedToRealEquiv_apply_complex_im (x : mixedSpace K)
    (j : Fin (nrComplexPlaces K)) :
    mixedToRealEquiv hdim x (complexImIdx hdim j).succ = (x.2 (complexEquiv K j)).im := by
  dsimp [mixedToRealEquiv]
  rw [show (complexImIdx hdim j).succ = mixedIndexEquiv hdim (Sum.inr (Sum.inr (j, 1))) by simp,
    Equiv.symm_apply_apply]; rfl

@[simp] theorem mixedToRealEquiv_symm_apply_realPlace (v : Fin (d + 1) → ℝ) :
    ((mixedToRealEquiv hdim).symm v).1 ⟨realPlace K, isReal_realPlace K⟩ = v 0 := by
  rw [← mixedToRealEquiv_apply_zero hdim, LinearEquiv.apply_symm_apply]

@[simp] theorem mixedToRealEquiv_symm_apply_otherReal (v : Fin (d + 1) → ℝ)
    (k : Fin (nrRealPlaces K - 1)) :
    ((mixedToRealEquiv hdim).symm v).1
      ⟨(otherRealEquiv K k).1, (otherRealEquiv K k).2.1⟩ = v (realIdx hdim k).succ := by
  rw [← mixedToRealEquiv_apply_real hdim, LinearEquiv.apply_symm_apply]

@[simp] theorem mixedToRealEquiv_symm_apply_complex_re (v : Fin (d + 1) → ℝ)
    (j : Fin (nrComplexPlaces K)) :
    (((mixedToRealEquiv hdim).symm v).2 (complexEquiv K j)).re =
      v (complexReIdx hdim j).succ := by
  rw [← mixedToRealEquiv_apply_complex_re hdim, LinearEquiv.apply_symm_apply]

@[simp] theorem mixedToRealEquiv_symm_apply_complex_im (v : Fin (d + 1) → ℝ)
    (j : Fin (nrComplexPlaces K)) :
    (((mixedToRealEquiv hdim).symm v).2 (complexEquiv K j)).im =
      v (complexImIdx hdim j).succ := by
  rw [← mixedToRealEquiv_apply_complex_im hdim, LinearEquiv.apply_symm_apply]

/-- Diagonal signs `(+1, ..., +1, +2, -2, ..., +2, -2)` translating `traceToEuclidean` into real
Minkowski coordinates. -/
noncomputable def traceSignVec : Fin (d + 1) → ℝ :=
  fun i ↦ match (mixedIndexEquiv hdim).symm i with
    | Sum.inl () => 1
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr (_, b)) => if b = 0 then 2 else -2

@[simp] theorem traceSignVec_zero : traceSignVec hdim 0 = 1 := by
  dsimp [traceSignVec]; rw [← mixedIndexEquiv_inl hdim (), Equiv.symm_apply_apply]

@[simp] theorem traceSignVec_real (k : Fin (nrRealPlaces K - 1)) :
    traceSignVec hdim (realIdx hdim k).succ = 1 := by
  dsimp [traceSignVec]
  rw [show (realIdx hdim k).succ = mixedIndexEquiv hdim (Sum.inr (Sum.inl k)) by simp,
    Equiv.symm_apply_apply]

@[simp] theorem traceSignVec_complex_re (j : Fin (nrComplexPlaces K)) :
    traceSignVec hdim (complexReIdx hdim j).succ = 2 := by
  dsimp [traceSignVec]
  rw [show (complexReIdx hdim j).succ = mixedIndexEquiv hdim (Sum.inr (Sum.inr (j, 0))) by simp,
    Equiv.symm_apply_apply]; rfl

@[simp] theorem traceSignVec_complex_im (j : Fin (nrComplexPlaces K)) :
    traceSignVec hdim (complexImIdx hdim j).succ = -2 := by
  dsimp [traceSignVec]
  rw [show (complexImIdx hdim j).succ = mixedIndexEquiv hdim (Sum.inr (Sum.inr (j, 1))) by simp,
    Equiv.symm_apply_apply]; rfl

/-- In `Fin (d + 1) → ℝ`, the Euclidean dot product coincides with `mixedInner` on
`mixedSpace K`. -/
theorem dotProduct_mixedToRealEquiv (x y : mixedSpace K) :
    (mixedToRealEquiv hdim x) ⬝ᵥ (mixedToRealEquiv hdim y) =
      TauCeti.NumberField.mixedEmbedding.mixedInner K x y := by
  classical
  rw [TauCeti.NumberField.mixedEmbedding.mixedInner_def]
  rw [dotProduct, Fintype.sum_equiv (mixedIndexEquiv hdim).symm _
    (fun u ↦ mixedToRealEquiv hdim x (mixedIndexEquiv hdim u) *
      mixedToRealEquiv hdim y (mixedIndexEquiv hdim u)) (fun _ ↦ by simp)]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, mixedIndexEquiv_inl,
    mixedToRealEquiv_apply_zero, mixedIndexEquiv_inr, Fintype.sum_prod_type, Fin.sum_univ_two,
    tailIndexEquiv_inl, mixedToRealEquiv_apply_real, tailIndexEquiv_inr_zero,
    mixedToRealEquiv_apply_complex_re, tailIndexEquiv_inr_one, mixedToRealEquiv_apply_complex_im]
  rw [← add_assoc]
  congr 1
  · rw [Fintype.sum_equiv (realPlaceEquiv K).symm (fun w ↦ x.1 w * y.1 w)
      (fun u ↦ x.1 (realPlaceEquiv K u) * y.1 (realPlaceEquiv K u)) (fun _ ↦ by simp)]
    simp [Fintype.sum_sum_type, realPlaceEquiv_inl, realPlaceEquiv_inr]
  · rw [Fintype.sum_equiv (complexEquiv K).symm (fun w ↦ (x.2 w * conj (y.2 w)).re)
      (fun j ↦ (x.2 (complexEquiv K j) * conj (y.2 (complexEquiv K j))).re) (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]

/-- `traceToEuclidean K` scales each real Minkowski coordinate by `traceSignVec hdim`. -/
theorem mixedToRealEquiv_traceToEuclidean (x : mixedSpace K) (i : Fin (d + 1)) :
    mixedToRealEquiv hdim (TauCeti.NumberField.mixedEmbedding.traceToEuclidean K x) i =
      traceSignVec hdim i * mixedToRealEquiv hdim x i := by
  obtain ⟨u, rfl⟩ := (mixedIndexEquiv hdim).surjective i
  rcases u with ⟨⟩ | k | ⟨j, b⟩
  · simp
  · simp
  · fin_cases b <;> simp

/-- The real Minkowski embedding `σ : K →ₗ[ℚ] (Fin (d + 1) → ℝ)`. -/
noncomputable def minkowskiEmb : K →ₗ[ℚ] (Fin (d + 1) → ℝ) :=
  (mixedToRealEquiv hdim).toLinearMap.restrictScalars ℚ ∘ₗ
    (mixedEmbedding K).toRatAlgHom.toLinearMap

/-- Definitional unfolding of `minkowskiEmb`. -/
theorem minkowskiEmb_def (β : K) :
    minkowskiEmb hdim β = mixedToRealEquiv hdim (mixedEmbedding K β) := by
  rw [minkowskiEmb]; rfl

@[simp]
theorem minkowskiEmb_zero (β : K) : minkowskiEmb hdim β 0 = (β : ℝ) := by
  rw [minkowskiEmb_def, mixedToRealEquiv_apply_zero, mixedEmbedding_apply_isReal,
    embedding_of_isReal_realPlace]

theorem minkowskiEmb_injective : Function.Injective (minkowskiEmb hdim) :=
  (mixedToRealEquiv hdim).injective.comp (mixedEmbedding_injective K)

/-- The trace form `Tr_{K/ℚ}(x * y)` equals the `traceSignVec`-weighted dot product of the
Minkowski embeddings `σ(x)` and `σ(y)`. -/
theorem dotProduct_traceSignVec_minkowskiEmb (x y : K) :
    (fun k ↦ minkowskiEmb hdim x k * traceSignVec hdim k) ⬝ᵥ minkowskiEmb hdim y =
      (Algebra.trace ℚ K (x * y) : ℝ) := by
  have h1 : (fun k ↦ minkowskiEmb hdim x k * traceSignVec hdim k) ⬝ᵥ minkowskiEmb hdim y =
      mixedToRealEquiv hdim (mixedEmbedding K x) ⬝ᵥ
        mixedToRealEquiv hdim (TauCeti.NumberField.mixedEmbedding.traceToEuclidean K
          (mixedEmbedding K y)) := by
    simp only [dotProduct, minkowskiEmb_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mixedToRealEquiv_traceToEuclidean]; ring
  rw [h1, dotProduct_mixedToRealEquiv,
    TauCeti.NumberField.mixedEmbedding.mixedInner_mixedEmbedding_traceToEuclidean]

private noncomputable def conjTailEquiv :
    Fin (nrRealPlaces K - 1) ⊕ (Fin (nrComplexPlaces K) ⊕ Fin (nrComplexPlaces K)) ≃ Fin d :=
  let hrz2 : (nrRealPlaces K - 1) + (nrComplexPlaces K + nrComplexPlaces K) = d := by
    have := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim; omega
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr hrz2))

private lemma conjTailEquiv_inl (k : Fin (nrRealPlaces K - 1)) :
    conjTailEquiv hdim (Sum.inl k) = realIdx hdim k := by
  ext; simp [conjTailEquiv, finSumFinEquiv_apply_left]

private lemma conjTailEquiv_inr_inl (j : Fin (nrComplexPlaces K)) :
    conjTailEquiv hdim (Sum.inr (Sum.inl j)) = complexPosIdx hdim j := by
  ext; simp [conjTailEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

private lemma conjTailEquiv_inr_inr (j : Fin (nrComplexPlaces K)) :
    conjTailEquiv hdim (Sum.inr (Sum.inr j)) = complexConjIdx hdim j := by
  ext; simp [conjTailEquiv, finSumFinEquiv_apply_right]; omega

/-- Canonical bijection `Fin (d + 1) ≃ (K →+* ℂ)` sending `0` to `(realPlace K).embedding`,
`1 .. r` to the remaining real embeddings, `r + 1 .. r + z` to one embedding per complex place,
and `r + z + 1 .. r + 2z` to their complex conjugates. -/
noncomputable def embeddingsEquiv : Fin (d + 1) ≃ (K →+* ℂ) :=
  let e_all := (Equiv.sumCongr (Equiv.refl Unit) (conjTailEquiv hdim)).trans (unitSumEquiv d)
  let e_idx : Unit ⊕
      (Fin (nrRealPlaces K - 1) ⊕ (Fin (nrComplexPlaces K) ⊕ Fin (nrComplexPlaces K))) ≃
      index K :=
    (Equiv.sumAssoc Unit _ _).symm.trans
      ((realPlaceEquiv K).sumCongr
        ((twoSumEquiv _).trans ((complexEquiv K).prodCongr (Equiv.refl (Fin 2)))))
  e_all.symm.trans (e_idx.trans (indexEquiv K))

private lemma embeddingsEquiv_apply_aux
    (u : Unit ⊕ (Fin (nrRealPlaces K - 1) ⊕ (Fin (nrComplexPlaces K) ⊕ Fin (nrComplexPlaces K)))) :
    embeddingsEquiv hdim (unitSumEquiv d (Equiv.sumCongr (Equiv.refl Unit)
        (conjTailEquiv hdim) u)) =
      indexEquiv K ((realPlaceEquiv K).sumCongr
        ((twoSumEquiv _).trans ((complexEquiv K).prodCongr (Equiv.refl (Fin 2))))
        ((Equiv.sumAssoc Unit _ _).symm u)) := by
  dsimp [embeddingsEquiv]
  rcases u with ⟨⟩ | k | (j | j) <;> simp

@[simp] theorem embeddingsEquiv_zero :
    embeddingsEquiv hdim 0 = (realPlace K).embedding := by
  simpa [unitSumEquiv, realPlaceEquiv_inl] using embeddingsEquiv_apply_aux hdim (Sum.inl ())

/-- The `d` non-identity complex embeddings `σ₁, ..., σ_d : K →+* ℂ`, ordered as `r` real
embeddings followed by `z` complex embeddings and their `z` complex conjugates. -/
noncomputable def sigmaConj : Fin d → (K →+* ℂ) :=
  fun i ↦ embeddingsEquiv hdim i.succ

/-- Definitional unfolding of `sigmaConj`. -/
theorem sigmaConj_def (i : Fin d) :
    sigmaConj hdim i = embeddingsEquiv hdim i.succ := by rw [sigmaConj]

@[simp] theorem embeddingsEquiv_succ (i : Fin d) :
    embeddingsEquiv hdim i.succ = sigmaConj hdim i := by rw [sigmaConj_def]

@[simp] theorem sigmaConj_real (k : Fin (nrRealPlaces K - 1)) :
    sigmaConj hdim (realIdx hdim k) = (otherRealEquiv K k).1.embedding := by
  rw [sigmaConj_def]
  simpa [-embeddingsEquiv_succ, unitSumEquiv, conjTailEquiv_inl, realPlaceEquiv_inr] using
    embeddingsEquiv_apply_aux hdim (Sum.inr (Sum.inl k))

@[simp] theorem sigmaConj_complex_pos (j : Fin (nrComplexPlaces K)) :
    sigmaConj hdim (complexPosIdx hdim j) = (complexEquiv K j).1.embedding := by
  rw [sigmaConj_def]
  simpa [-embeddingsEquiv_succ, unitSumEquiv, conjTailEquiv_inr_inl, twoSumEquiv] using
    embeddingsEquiv_apply_aux hdim (Sum.inr (Sum.inr (Sum.inl j)))

/-- The conjugate half of `sigmaConj`: `σ_{r+z+j} = conj ∘ σ_{r+j}`. -/
theorem sigmaConj_conj (j : Fin (nrComplexPlaces K)) :
    sigmaConj hdim (complexConjIdx hdim j) =
      ComplexEmbedding.conjugate (sigmaConj hdim (complexPosIdx hdim j)) := by
  rw [sigmaConj_def (i := complexConjIdx hdim j)]
  simpa [-embeddingsEquiv_succ, unitSumEquiv, conjTailEquiv_inr_inr, twoSumEquiv] using
    embeddingsEquiv_apply_aux hdim (Sum.inr (Sum.inr (Sum.inr j)))

/-- The real embeddings `σ₁, ..., σ_r` in `sigmaConj` satisfy `ComplexEmbedding.IsReal`. -/
theorem isReal_sigmaConj_real (k : Fin (nrRealPlaces K - 1)) :
    ComplexEmbedding.IsReal (sigmaConj hdim (realIdx hdim k)) := by
  rw [sigmaConj_real, ← isReal_iff]
  exact (otherRealEquiv K k).2.1

@[simp]
theorem minkowskiEmb_succ_real (β : K) (k : Fin (nrRealPlaces K - 1)) :
    minkowskiEmb hdim β (realIdx hdim k).succ = (sigmaConj hdim (realIdx hdim k) β).re := by
  rw [minkowskiEmb_def, mixedToRealEquiv_apply_real, mixedEmbedding_apply_isReal,
    sigmaConj_real]
  exact (congrArg Complex.re (embedding_of_isReal_apply (otherRealEquiv K k).2.1 β)).symm

theorem sigmaConj_real_apply (β : K) (k : Fin (nrRealPlaces K - 1)) :
    sigmaConj hdim (realIdx hdim k) β = (minkowskiEmb hdim β (realIdx hdim k).succ : ℂ) := by
  rw [minkowskiEmb_succ_real]
  exact (Complex.conj_eq_iff_re.mp (congrArg (fun φ : K →+* ℂ ↦ φ β)
    (ComplexEmbedding.isReal_iff.mp (isReal_sigmaConj_real hdim k)))).symm

@[simp]
theorem minkowskiEmb_succ_complex_re (β : K) (j : Fin (nrComplexPlaces K)) :
    minkowskiEmb hdim β (complexReIdx hdim j).succ =
      (sigmaConj hdim (complexPosIdx hdim j) β).re := by
  rw [minkowskiEmb_def, mixedToRealEquiv_apply_complex_re, mixedEmbedding_apply_isComplex,
    sigmaConj_complex_pos]

@[simp]
theorem minkowskiEmb_succ_complex_im (β : K) (j : Fin (nrComplexPlaces K)) :
    minkowskiEmb hdim β (complexImIdx hdim j).succ =
      (sigmaConj hdim (complexPosIdx hdim j) β).im := by
  rw [minkowskiEmb_def, mixedToRealEquiv_apply_complex_im, mixedEmbedding_apply_isComplex,
    sigmaConj_complex_pos]

/-- Complex trace formula: `Tr_{K/ℚ}(β) = β + ∑ i, σ_{i+1}(β)`. -/
theorem trace_eq_coe_add_sum_sigmaConj_complex (β : K) :
    ((Algebra.trace ℚ K β : ℚ) : ℂ) = (β : ℝ) + ∑ i : Fin d, sigmaConj hdim i β := by
  classical
  have htr := _root_.trace_eq_sum_embeddings ℂ (K := ℚ) (x := β)
  rw [eq_ratCast] at htr
  rw [htr, Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ).symm (fun σ : K →ₐ[ℚ] ℂ ↦ σ β)
    (fun φ : K →+* ℂ ↦ φ β) (fun _ ↦ by simp [RingHom.equivRatAlgHom]),
    Fintype.sum_equiv (embeddingsEquiv hdim).symm (fun φ ↦ φ β)
      (fun i ↦ embeddingsEquiv hdim i β) (fun _ ↦ by simp),
    Fin.sum_univ_succ]
  simp

/-- Real trace formula: `Tr_{K/ℚ}(β) = β + ∑ i, Re(σ_{i+1}(β))`. -/
theorem trace_eq_coe_add_sum_sigmaConj (β : K) :
    (Algebra.trace ℚ K β : ℝ) = (β : ℝ) + ∑ i : Fin d, (sigmaConj hdim i β).re := by
  have h := congrArg Complex.re (trace_eq_coe_add_sum_sigmaConj_complex hdim β)
  simpa [Complex.re_sum] using h

/-- Complex norm formula: `N_{K/ℚ}(β) = β * ∏ i, σ_{i+1}(β)`. -/
theorem norm_eq_coe_mul_prod_sigmaConj_complex (β : K) :
    ((Algebra.norm ℚ β : ℚ) : ℂ) = (β : ℝ) * ∏ i : Fin d, sigmaConj hdim i β := by
  classical
  have hnm := Algebra.norm_eq_prod_embeddings ℚ ℂ (x := β)
  rw [eq_ratCast] at hnm
  rw [hnm, Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ).symm (fun σ : K →ₐ[ℚ] ℂ ↦ σ β)
    (fun φ : K →+* ℂ ↦ φ β) (fun _ ↦ by simp [RingHom.equivRatAlgHom]),
    Fintype.prod_equiv (embeddingsEquiv hdim).symm (fun φ ↦ φ β)
      (fun i ↦ embeddingsEquiv hdim i β) (fun _ ↦ by simp),
    Fin.prod_univ_succ]
  simp

/-- Product of absolute values of conjugates equals `|N_{K/ℚ}(β)|`. -/
theorem abs_norm_eq_abs_coe_mul_prod_sigmaConj (β : K) :
    |(Algebra.norm ℚ β : ℝ)| = |(β : ℝ)| * ∏ i : Fin d, ‖sigmaConj hdim i β‖ := by
  have h := congrArg (norm : ℂ → ℝ) (norm_eq_coe_mul_prod_sigmaConj_complex hdim β)
  simpa [Complex.norm_ratCast, Complex.norm_real] using h

end RealCoords

end InfinitePlacesAndMinkowski

end Papers.arxiv_2609_29469
