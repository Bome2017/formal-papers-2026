module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keita Ishizuka, "Classification of binary,
   ternary and quaternary Hermitian LCD codes", arXiv:2610.30561 (v1),
   https://arxiv.org/abs/2610.30561. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30561.Projector

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Puncturing, Shortening, Deletion, and Equivariance of LCD Codes

This file formalizes Section 3.3 (Lemma 3.3 and its binary, ternary, and quaternary corollaries),
Definition 3.4, Lemma 3.5, and Remark 3.10 of Ishizuka (arXiv:2610.30561v1).

## Main definitions

* `Papers.«arxiv-2610.30561».punctureFin`, `Papers.«arxiv-2610.30561».shortenFin`: `Fin n`-indexed
  puncturing and shortening of a code of length `n + 1` at coordinate `i : Fin (n + 1)`.
* `Papers.«arxiv-2610.30561».deletion`: the deletion `δ(X, i)` of coordinate `i` from an LCD code
  `X`, choosing `punctureFin X i` when `(Π_X)_{ii} ≠ 1` and `shortenFin X i` when `(Π_X)_{ii} = 1`
  (Definition 3.4).
* `Papers.«arxiv-2610.30561».IsExtension`: extensions of an LCD code `P` of length `n` to length
  `n + 1` via `[G_P | y]` or `span (P ⊕ {0}, (u, 1))` (Definition 3.4).
* `Papers.«arxiv-2610.30561».coordPerm`, `Papers.«arxiv-2610.30561».deleteCoordMap`: the underlying
  coordinate permutation of a monomial map `g ∈ 𝒢_{n+1}` and the induced map `g_i ∈ 𝒢_n` obtained
  by deleting coordinate `i` in the domain and `coordPerm g i` in the range.

## Main results

* `Papers.«arxiv-2610.30561».det_sub_vecMulVec`: matrix determinant lemma
  `det (M - vecMulVec y z) = det M * (1 - z ⬝ᵥ (M⁻¹ *ᵥ y))`.
* `Papers.«arxiv-2610.30561».isGaloisLCD_punctureAt_iff`,
  `Papers.«arxiv-2610.30561».isGaloisLCD_shortenAt_iff`,
  `Papers.«arxiv-2610.30561».punctureAt_or_shortenAt_isGaloisLCD`: **Lemma 3.3 (`lem:puncture`)**.
* `Papers.«arxiv-2610.30561».xor_punctureAt_shortenAt_isGaloisLCD_binary` and
  `Papers.«arxiv-2610.30561».xor_punctureAt_shortenAt_isGaloisLCD_quaternary`: exact-one dichotomy
  for binary and quaternary Hermitian LCD codes.
* `Papers.«arxiv-2610.30561».isExtension_of_deletion_last`: every LCD code `X` of length `n + 1`
  is an extension of `δ(X, Fin.last n)`.
* `Papers.«arxiv-2610.30561».deletion_map_eq`: **Lemma 3.5 (`lem:compat`)**,
  `(Π_X)_{ii} = (Π_{Xg})_{jj}` and `δ(Xg, j) = δ(X, i) g_i`.
* `Papers.«arxiv-2610.30561».remark_ternary_extension_deletion_ne`: **Remark 3.10**, concrete
  ternary witness where `X` extends `P` by `(u, 1)` yet `(Π_X)_{nn} = 2` so `δ(X, n) ≠ P`.
-/

public section

noncomputable section

open Matrix Module TauCeti

namespace Papers.arxiv_2610_30561

/-! ### 1. Matrix determinant lemma and Lemma 3.3 (`lem:puncture`) -/

section MatrixDetLemma

variable {F κ : Type*} [Field F] [Fintype κ] [DecidableEq κ]

/-- **Matrix determinant lemma** (rank-one subtraction form): for an invertible matrix `M` and
vectors `y, z : κ → F`, `det (M - vecMulVec y z) = det M * (1 - z ⬝ᵥ (M⁻¹ *ᵥ y))`. -/
theorem det_sub_vecMulVec {M : Matrix κ κ F} (hM : M.det ≠ 0) (y z : κ → F) :
    (M - Matrix.vecMulVec y z).det = M.det * (1 - z ⬝ᵥ (M⁻¹ *ᵥ y)) := by
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hfactor : M - Matrix.vecMulVec y z =
      M * (1 + Matrix.replicateCol Unit (-(M⁻¹ *ᵥ y)) * Matrix.replicateRow Unit z) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc]
    have hcol : M * Matrix.replicateCol Unit (-(M⁻¹ *ᵥ y)) =
        Matrix.replicateCol Unit (-y) := by
      ext r u
      simp only [Matrix.mul_apply, Matrix.replicateCol_apply]
      have hmv : M *ᵥ (-(M⁻¹ *ᵥ y)) = -y := by
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit,
          Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct] using congrFun hmv r
    rw [hcol]
    ext r s
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, sub_eq_add_neg]
  rw [hfactor, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow,
    dotProduct_neg, ← sub_eq_add_neg]

end MatrixDetLemma

section LemmaPuncture

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- **Lemma 3.3 (`lem:puncture`), part 1 (puncturing)**: for a `σ`-LCD code `C` (with `σ`
involutive) and a coordinate `i`, the punctured code `C^i = punctureAt C i` is a `σ`-LCD code of
the same dimension `dim C` if and only if `(Π_C)_{ii} ≠ 1`. -/
theorem isGaloisLCD_punctureAt_iff {σ : F ≃+* F} (hσ : Function.Involutive σ)
    {C : LinearCode F ι} (hC : IsGaloisLCD σ C) (i : ι) :
    (IsGaloisLCD σ (punctureAt C i) ∧ Module.finrank F (punctureAt C i) = Module.finrank F C) ↔
      projector σ C i i ≠ 1 := by
  obtain ⟨G, hG, hli⟩ := LinearCode.exists_isGeneratorMatrix C
  have hgen : G.generatedBy = C := (LinearCode.isGeneratorMatrix_def C G).mp hG
  let G' : Matrix (Fin (Module.finrank F C)) ({i}ᶜ : Set ι) F := G.submatrix id Subtype.val
  have hG'gen : G'.generatedBy = punctureAt C i := by
    ext y
    rw [Matrix.mem_generatedBy_iff, mem_punctureAt]
    constructor
    · rintro ⟨a, rfl⟩
      have haC : a ᵥ* G ∈ C := hgen.le (Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩)
      refine ⟨a ᵥ* G, haC, fun j ↦ ?_⟩
      simp [G', vecMul, dotProduct]
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp (hgen.ge hx)
      refine ⟨a, funext fun j ↦ ?_⟩
      simpa [G', vecMul, dotProduct] using hxy j
  have hMdet : (gramMatrix σ G).det ≠ 0 :=
    (isGaloisLCD_iff_det_gramMatrix_ne_zero hσ hG hli).mp hC
  let y : Fin (Module.finrank F C) → F := fun r ↦ G r i
  let z : Fin (Module.finrank F C) → F := fun r ↦ σ (G r i)
  have hgram' : gramMatrix σ G' = gramMatrix σ G - Matrix.vecMulVec y z := by
    ext r s
    simp only [gramMatrix_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, G',
      Matrix.submatrix_apply, id_eq, y, z]
    have hsplit : ∑ j : ι, G r j * σ (G s j) =
        G r i * σ (G s i) + ∑ j : ({i}ᶜ : Set ι), G r j * σ (G s j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      refine Finset.sum_bij (fun (j : ι) (hj : j ∈ Finset.univ.erase i) ↦
          (⟨j, Set.mem_compl_singleton_iff.mpr (Finset.mem_erase.mp hj).1⟩ : ({i}ᶜ : Set ι)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr
          ⟨Set.mem_compl_singleton_iff.mp j.2, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsplit]
    ring
  have hproj_ii : z ⬝ᵥ ((gramMatrix σ G)⁻¹ *ᵥ y) = projector σ C i i := by
    rw [projector_eq_conjTranspose_mul_gram_inv_mul hσ hC hG hli]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.map_apply, y, z, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hdet' : (gramMatrix σ G').det = (gramMatrix σ G).det * (1 - projector σ C i i) := by
    rw [hgram', det_sub_vecMulVec hMdet y z, hproj_ii]
  have hiff1 : (gramMatrix σ G').det ≠ 0 ↔ projector σ C i i ≠ 1 := by
    rw [hdet', mul_ne_zero_iff, and_iff_right hMdet, sub_ne_zero, ne_comm]
  rw [← hiff1, det_gramMatrix_ne_zero_iff_linearIndependent_and_isGaloisLCD hσ G', hG'gen, and_comm]
  refine and_congr_left fun _ ↦ ?_
  constructor
  · intro hdim
    rw [← Matrix.vecMul_injective_iff, ← Matrix.coe_vecMulLinear, LinearMap.ker_eq_bot.symm]
    have hrn := LinearMap.finrank_range_add_finrank_ker G'.vecMulLinear
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    have hrange : Module.finrank F (LinearMap.range G'.vecMulLinear) = Module.finrank F C := by
      rw [← Matrix.generatedBy_def, hG'gen, hdim]
    rw [hrange] at hrn
    exact Submodule.finrank_eq_zero.mp (by omega)
  · intro hli'
    have hinj : Function.Injective G'.vecMulLinear := Matrix.vecMul_injective_iff.mpr hli'
    rw [← hG'gen, Matrix.generatedBy_def]
    simpa [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_range_of_inj hinj

/-- **Lemma 3.3 (`lem:puncture`), part 2 (shortening)**: for a `σ`-LCD code `C` (with `σ`
involutive) and a coordinate `i`, the shortened code `C_i = shortenAt C i` is a `σ`-LCD code of
dimension `dim C - 1` (stated without `ℕ`-subtraction as `finrank C_i + 1 = finrank C`) if and
only if `(Π_C)_{ii} ≠ 0`. -/
theorem isGaloisLCD_shortenAt_iff {σ : F ≃+* F} (hσ : Function.Involutive σ)
    {C : LinearCode F ι} (hC : IsGaloisLCD σ C) (i : ι) :
    (IsGaloisLCD σ (shortenAt C i) ∧ Module.finrank F (shortenAt C i) + 1 = Module.finrank F C) ↔
      projector σ C i i ≠ 0 := by
  have hCd : IsGaloisLCD σ (σ.galoisDual C) := (isGaloisLCD_galoisDual_iff hσ C).mpr hC
  have hpunc := isGaloisLCD_punctureAt_iff hσ hCd i
  rw [projector_galoisDual hσ hC, Matrix.sub_apply, Matrix.one_apply_eq] at hpunc
  have hne : (1 - projector σ C i i ≠ 1) ↔ projector σ C i i ≠ 0 := by
    simp [sub_eq_self]
  rw [hne] at hpunc
  rw [← hpunc]
  have hdual : punctureAt (σ.galoisDual C) i = σ.galoisDual (shortenAt C i) :=
    (galoisDual_shortenAt hσ C i).symm
  rw [hdual, isGaloisLCD_galoisDual_iff hσ]
  refine and_congr_right fun _ ↦ ?_
  have hsum1 := RingEquiv.finrank_add_finrank_galoisDual σ C
  have hsum2 := RingEquiv.finrank_add_finrank_galoisDual σ (shortenAt C i)
  have hcard : Fintype.card ({i}ᶜ : Set ι) + 1 = Fintype.card ι := by
    have h1 : Fintype.card ({i} : Set ι) = 1 := by simp
    have h2 := Fintype.card_compl_set ({i} : Set ι)
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    omega
  omega

/-- **Lemma 3.3 (`lem:puncture`), part 3**: for every coordinate `i` of a `σ`-LCD code `C`, at
least one of `C^i` (as an `[n-1, k]` code) and `C_i` (as an `[n-1, k-1]` code) is `σ`-LCD. -/
theorem punctureAt_or_shortenAt_isGaloisLCD {σ : F ≃+* F} (hσ : Function.Involutive σ)
    {C : LinearCode F ι} (hC : IsGaloisLCD σ C) (i : ι) :
    (IsGaloisLCD σ (punctureAt C i) ∧ Module.finrank F (punctureAt C i) = Module.finrank F C) ∨
      (IsGaloisLCD σ (shortenAt C i) ∧
        Module.finrank F (shortenAt C i) + 1 = Module.finrank F C) := by
  rw [isGaloisLCD_punctureAt_iff hσ hC i, isGaloisLCD_shortenAt_iff hσ hC i]
  by_cases h : projector σ C i i = 1
  · right; rw [h]; exact one_ne_zero
  · left; exact h

/-- Both `C^i` (as `[n-1, k]`) and `C_i` (as `[n-1, k-1]`) are `σ`-LCD if and only if
`(Π_C)_{ii} ∉ {0, 1}` (Section 3.3, lines 388–390). -/
theorem both_punctureAt_and_shortenAt_isGaloisLCD_iff {σ : F ≃+* F} (hσ : Function.Involutive σ)
    {C : LinearCode F ι} (hC : IsGaloisLCD σ C) (i : ι) :
    ((IsGaloisLCD σ (punctureAt C i) ∧ Module.finrank F (punctureAt C i) = Module.finrank F C) ∧
      (IsGaloisLCD σ (shortenAt C i) ∧
        Module.finrank F (shortenAt C i) + 1 = Module.finrank F C)) ↔
      projector σ C i i ≠ 1 ∧ projector σ C i i ≠ 0 := by
  rw [isGaloisLCD_punctureAt_iff hσ hC i, isGaloisLCD_shortenAt_iff hσ hC i]

/-- For a binary LCD code, `(Π_C)_{ii} ∈ {0, 1}`, so **exactly one** of `C^i` (as `[n-1, k]`) and
`C_i` (as `[n-1, k-1]`) is LCD (extending Bouyuklieva 2021, Lemma 4). -/
theorem xor_punctureAt_shortenAt_isGaloisLCD_binary {C : LinearCode (ZMod 2) ι}
    (hC : IsGaloisLCD (RingEquiv.refl (ZMod 2)) C) (i : ι) :
    Xor
      (IsGaloisLCD (RingEquiv.refl (ZMod 2)) (punctureAt C i) ∧
        Module.finrank (ZMod 2) (punctureAt C i) = Module.finrank (ZMod 2) C)
      (IsGaloisLCD (RingEquiv.refl (ZMod 2)) (shortenAt C i) ∧
        Module.finrank (ZMod 2) (shortenAt C i) + 1 = Module.finrank (ZMod 2) C) := by
  have hσ : Function.Involutive (RingEquiv.refl (ZMod 2)) := fun _ ↦ rfl
  rw [Xor, isGaloisLCD_punctureAt_iff hσ hC i, isGaloisLCD_shortenAt_iff hσ hC i]
  have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hcases (projector (RingEquiv.refl (ZMod 2)) C i i) with h0 | h1
  · left; rw [h0]; exact ⟨zero_ne_one, not_not.mpr rfl⟩
  · right; rw [h1]; exact ⟨one_ne_zero, not_not.mpr rfl⟩

/-- For a quaternary Hermitian LCD code, `(Π_C)_{ii}` is fixed by `x ↦ x^2`, hence lies in `{0, 1}`,
so **exactly one** of `C^i` (as `[n-1, k]`) and `C_i` (as `[n-1, k-1]`) is Hermitian LCD
(extending Ishizuka 2023, Theorems 4.2 and 4.5). -/
theorem xor_punctureAt_shortenAt_isGaloisLCD_quaternary [Finite F] [CharP F 2]
    (hF : Nat.card F = 4) {C : LinearCode F ι}
    (hC : IsGaloisLCD (frobeniusEquiv F 2) C) (i : ι) :
    Xor
      (IsGaloisLCD (frobeniusEquiv F 2) (punctureAt C i) ∧
        Module.finrank F (punctureAt C i) = Module.finrank F C)
      (IsGaloisLCD (frobeniusEquiv F 2) (shortenAt C i) ∧
        Module.finrank F (shortenAt C i) + 1 = Module.finrank F C) := by
  have hσ : Function.Involutive (frobeniusEquiv F 2) :=
    TauCeti.FiniteField.frobeniusEquiv_involutive (p := 2) (by simpa using hF)
  rw [Xor, isGaloisLCD_punctureAt_iff hσ hC i, isGaloisLCD_shortenAt_iff hσ hC i]
  have hfix : (projector (frobeniusEquiv F 2) C i i) ^ 2 = projector (frobeniusEquiv F 2) C i i :=
    map_projector_diag hσ hC i
  have hmul : projector (frobeniusEquiv F 2) C i i *
      (projector (frobeniusEquiv F 2) C i i - 1) = 0 := by
    linear_combination hfix
  rcases mul_eq_zero.mp hmul with h0 | h1
  · left; rw [h0]; exact ⟨zero_ne_one, not_not.mpr rfl⟩
  · right; rw [sub_eq_zero.mp h1]; exact ⟨one_ne_zero, not_not.mpr rfl⟩

end LemmaPuncture

/-! ### 2. `Fin`-indexed puncturing, shortening, deletion, and extensions (Definition 3.4) -/

section DeletionAndExtensions

variable {F : Type*} [Field F] {n : ℕ}

/-- The canonical order-preserving bijection `Fin n ≃ ({i}ᶜ : Set (Fin (n + 1)))` given by
`Fin.succAbove i`. -/
def finSuccAboveComplEquiv (i : Fin (n + 1)) : Fin n ≃ ({i}ᶜ : Set (Fin (n + 1))) :=
  Equiv.ofBijective
    (fun k ↦ ⟨i.succAbove k, Set.mem_compl_singleton_iff.mpr (i.succAbove_ne k)⟩)
    ⟨fun k₁ k₂ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h),
     fun j ↦ by
       obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Set.mem_compl_singleton_iff.mp j.2)
       exact ⟨k, Subtype.ext hk⟩⟩

@[simp]
theorem finSuccAboveComplEquiv_apply (i : Fin (n + 1)) (k : Fin n) :
    (finSuccAboveComplEquiv i k : Fin (n + 1)) = i.succAbove k := by rfl

/-- Puncturing a code `X : LinearCode F (Fin (n + 1))` at coordinate `i`, returning a code on
`Fin n`. -/
def punctureFin (X : LinearCode F (Fin (n + 1))) (i : Fin (n + 1)) : LinearCode F (Fin n) :=
  X.map (LinearMap.funLeft F F i.succAbove)

/-- Shortening a code `X : LinearCode F (Fin (n + 1))` at coordinate `i`, returning a code on
`Fin n`. -/
def shortenFin (X : LinearCode F (Fin (n + 1))) (i : Fin (n + 1)) : LinearCode F (Fin n) :=
  (X ⊓ Submodule.pi ({i} : Set (Fin (n + 1))) fun _ ↦ (⊥ : Submodule F F)).map
    (LinearMap.funLeft F F i.succAbove)

@[simp]
theorem mem_punctureFin {X : LinearCode F (Fin (n + 1))} {i : Fin (n + 1)} {y : Fin n → F} :
    y ∈ punctureFin X i ↔ ∃ x ∈ X, ∀ k : Fin n, x (i.succAbove k) = y k := by
  simp [punctureFin, Submodule.mem_map, funext_iff, LinearMap.funLeft_apply]

@[simp]
theorem mem_shortenFin {X : LinearCode F (Fin (n + 1))} {i : Fin (n + 1)} {y : Fin n → F} :
    y ∈ shortenFin X i ↔ ∃ x ∈ X, x i = 0 ∧ ∀ k : Fin n, x (i.succAbove k) = y k := by
  simp only [shortenFin, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi,
    Set.mem_singleton_iff, Submodule.mem_bot, forall_eq, LinearMap.funLeft_apply, funext_iff]
  constructor
  · rintro ⟨x, ⟨hx, hxi⟩, hxy⟩
    exact ⟨x, hx, hxi, hxy⟩
  · rintro ⟨x, hx, hxi, hxy⟩
    exact ⟨x, ⟨hx, hxi⟩, hxy⟩

/-- `punctureFin X i` is `punctureAt X i` reindexed along `finSuccAboveComplEquiv i`. -/
theorem punctureFin_eq_map_punctureAt (X : LinearCode F (Fin (n + 1))) (i : Fin (n + 1)) :
    punctureFin X i =
      (punctureAt X i).map
        (LinearEquiv.funCongrLeft F F (finSuccAboveComplEquiv i) :
          (({i}ᶜ : Set (Fin (n + 1))) → F) →ₗ[F] (Fin n → F)) := by
  ext y
  rw [mem_punctureFin, Submodule.mem_map_equiv]
  simp only [mem_punctureAt, LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply]
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨x, hx, fun j ↦ ?_⟩
    have hj : i.succAbove ((finSuccAboveComplEquiv i).symm j) = j.1 := by
      rw [← finSuccAboveComplEquiv_apply, Equiv.apply_symm_apply]
    simpa [hj] using hxy ((finSuccAboveComplEquiv i).symm j)
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, fun k ↦ by simpa using hxy (finSuccAboveComplEquiv i k)⟩

/-- `shortenFin X i` is `shortenAt X i` reindexed along `finSuccAboveComplEquiv i`. -/
theorem shortenFin_eq_map_shortenAt (X : LinearCode F (Fin (n + 1))) (i : Fin (n + 1)) :
    shortenFin X i =
      (shortenAt X i).map
        (LinearEquiv.funCongrLeft F F (finSuccAboveComplEquiv i) :
          (({i}ᶜ : Set (Fin (n + 1))) → F) →ₗ[F] (Fin n → F)) := by
  ext y
  rw [mem_shortenFin, Submodule.mem_map_equiv]
  simp only [mem_shortenAt, LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply]
  constructor
  · rintro ⟨x, hx, hxi, hxy⟩
    refine ⟨x, hx, hxi, fun j ↦ ?_⟩
    have hj : i.succAbove ((finSuccAboveComplEquiv i).symm j) = j.1 := by
      rw [← finSuccAboveComplEquiv_apply, Equiv.apply_symm_apply]
    simpa [hj] using hxy ((finSuccAboveComplEquiv i).symm j)
  · rintro ⟨x, hx, hxi, hxy⟩
    exact ⟨x, hx, hxi, fun k ↦ by simpa using hxy (finSuccAboveComplEquiv i k)⟩

private theorem isGaloisLCD_map_funCongrLeft_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (σ : F ≃+* F) (C : LinearCode F ι) (e : κ ≃ ι) :
    IsGaloisLCD σ (C.map (LinearEquiv.funCongrLeft F F e : (ι → F) →ₗ[F] (κ → F))) ↔
      IsGaloisLCD σ C := by
  have hdual :
      σ.galoisDual (C.map (LinearEquiv.funCongrLeft F F e : (ι → F) →ₗ[F] (κ → F))) =
        (σ.galoisDual C).map (LinearEquiv.funCongrLeft F F e : (ι → F) →ₗ[F] (κ → F)) := by
    ext y
    obtain ⟨z, rfl⟩ := (LinearEquiv.funCongrLeft F F e).surjective y
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
      RingEquiv.mem_galoisDual, RingEquiv.mem_galoisDual]
    constructor
    · intro h x hx
      have h1 := h (LinearEquiv.funCongrLeft F F e x) (Submodule.mem_map_of_mem hx)
      simpa only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply] using
        (Fintype.sum_equiv e (fun k ↦ x (e k) * σ (z (e k))) (fun i ↦ x i * σ (z i))
          (fun _ ↦ rfl)).symm.trans h1
    · rintro h _ ⟨x, hx, rfl⟩
      have h1 := h x hx
      simpa only [LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
        using (Fintype.sum_equiv e (fun k ↦ x (e k) * σ (z (e k))) (fun i ↦ x i * σ (z i))
          (fun _ ↦ rfl)).trans h1
  rw [isGaloisLCD_iff_galoisHull_eq_bot, isGaloisLCD_iff_galoisHull_eq_bot, galoisHull_def,
    galoisHull_def, hdual, ← Submodule.map_inf _ (LinearEquiv.funCongrLeft F F e).injective,
    Submodule.map_eq_bot_iff]

/-- Lemma 3.3 for `punctureFin`: `punctureFin X i` is `σ`-LCD of dimension `dim X` iff
`(Π_X)_{ii} ≠ 1`. -/
theorem isGaloisLCD_punctureFin_iff {σ : F ≃+* F} (hσ : Function.Involutive σ)
    {X : LinearCode F (Fin (n + 1))} (hX : IsGaloisLCD σ X) (i : Fin (n + 1)) :
    (IsGaloisLCD σ (punctureFin X i) ∧ Module.finrank F (punctureFin X i) = Module.finrank F X) ↔
      projector σ X i i ≠ 1 := by
  rw [punctureFin_eq_map_punctureAt, isGaloisLCD_map_funCongrLeft_iff,
    LinearEquiv.finrank_map_eq, isGaloisLCD_punctureAt_iff hσ hX i]

/-- Lemma 3.3 for `shortenFin`: `shortenFin X i` is `σ`-LCD of dimension `dim X - 1` iff
`(Π_X)_{ii} ≠ 0`. -/
theorem isGaloisLCD_shortenFin_iff {σ : F ≃+* F} (hσ : Function.Involutive σ)
    {X : LinearCode F (Fin (n + 1))} (hX : IsGaloisLCD σ X) (i : Fin (n + 1)) :
    (IsGaloisLCD σ (shortenFin X i) ∧
        Module.finrank F (shortenFin X i) + 1 = Module.finrank F X) ↔
      projector σ X i i ≠ 0 := by
  rw [shortenFin_eq_map_shortenAt, isGaloisLCD_map_funCongrLeft_iff,
    LinearEquiv.finrank_map_eq, isGaloisLCD_shortenAt_iff hσ hX i]

/-- **Definition 3.4 (`def:deletion`), part 1**: the deletion `δ(X, i)` of coordinate `i` from an
LCD code `X` of length `n + 1` is `punctureFin X i` if `(Π_X)_{ii} ≠ 1` and `shortenFin X i` if
`(Π_X)_{ii} = 1`. -/
def deletion (σ : F ≃+* F) (X : LinearCode F (Fin (n + 1))) (i : Fin (n + 1)) :
    LinearCode F (Fin n) :=
  let _ := Classical.dec (projector σ X i i = 1)
  if projector σ X i i ≠ 1 then punctureFin X i else shortenFin X i

theorem deletion_of_ne_one {σ : F ≃+* F} {X : LinearCode F (Fin (n + 1))} {i : Fin (n + 1)}
    (h : projector σ X i i ≠ 1) :
    deletion σ X i = punctureFin X i := by
  simp [deletion, h]

theorem deletion_of_eq_one {σ : F ≃+* F} {X : LinearCode F (Fin (n + 1))} {i : Fin (n + 1)}
    (h : projector σ X i i = 1) :
    deletion σ X i = shortenFin X i := by
  simp [deletion, h]

/-- By Lemma 3.3, the deletion `δ(X, i)` of any `σ`-LCD code `X` is a `σ`-LCD code of length `n`
whose dimension is either `dim X` (when `(Π_X)_{ii} ≠ 1`) or `dim X - 1` (when `(Π_X)_{ii} = 1`). -/
theorem isGaloisLCD_deletion {σ : F ≃+* F} (hσ : Function.Involutive σ)
    {X : LinearCode F (Fin (n + 1))} (hX : IsGaloisLCD σ X) (i : Fin (n + 1)) :
    IsGaloisLCD σ (deletion σ X i) ∧
      (Module.finrank F (deletion σ X i) = Module.finrank F X ∨
        Module.finrank F (deletion σ X i) + 1 = Module.finrank F X) := by
  by_cases h : projector σ X i i = 1
  · rw [deletion_of_eq_one h]
    have h0 : projector σ X i i ≠ 0 := by rw [h]; exact one_ne_zero
    have hs := (isGaloisLCD_shortenFin_iff hσ hX i).mpr h0
    exact ⟨hs.1, Or.inr hs.2⟩
  · rw [deletion_of_ne_one h]
    have hp := (isGaloisLCD_punctureFin_iff hσ hX i).mpr h
    exact ⟨hp.1, Or.inl hp.2⟩

/-- Appending a `0` at the last coordinate `Fin.last n` as a linear map `(Fin n → F) →ₗ[F]
(Fin (n + 1) → F)`. -/
def zeroExtendLastLin (n : ℕ) : (Fin n → F) →ₗ[F] (Fin (n + 1) → F) where
  toFun v := Fin.snoc v 0
  map_add' u v := by
    ext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp
  map_smul' c v := by
    ext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp

@[simp]
theorem zeroExtendLastLin_apply (v : Fin n → F) :
    zeroExtendLastLin (F := F) n v = Fin.snoc v 0 := by rfl

/-- The subcode `P ⊕ {0} ≤ (Fin (n + 1) → F)` obtained by appending `0` to every codeword of `P`. -/
def zeroExtendLast (P : LinearCode F (Fin n)) : LinearCode F (Fin (n + 1)) :=
  P.map (zeroExtendLastLin (F := F) n)

/-- **Definition 3.4 (`def:deletion`), part 2**: a code `X` of length `n + 1` is an *extension* of
`P` of length `n` if either `X` is generated by `[G_P | y]` for a full-row-rank generator matrix
`G_P` of `P` and column `y`, or `X` is spanned by `P ⊕ {0}` and a vector `(u, 1)` for some
`u ∈ F^n`. -/
def IsExtension (P : LinearCode F (Fin n)) (X : LinearCode F (Fin (n + 1))) : Prop :=
  (∃ (G : Matrix (Fin (Module.finrank F P)) (Fin n) F) (y : Fin (Module.finrank F P) → F),
      P.IsGeneratorMatrix G ∧ LinearIndependent F G.row ∧
        X = (Matrix.of fun r (j : Fin (n + 1)) ↦ Fin.lastCases (y r) (G r) j).generatedBy) ∨
  (∃ u : Fin n → F, X = zeroExtendLast P ⊔ Submodule.span F {Fin.snoc u 1})

/-- Equivalence between Definition 3.4 extensions and puncturing/shortening at `Fin.last n` with
the prescribed dimension (Section 3.4, lines 410–414). -/
theorem isExtension_iff (P : LinearCode F (Fin n)) (X : LinearCode F (Fin (n + 1))) :
    IsExtension P X ↔
      (punctureFin X (Fin.last n) = P ∧ Module.finrank F X = Module.finrank F P) ∨
      (shortenFin X (Fin.last n) = P ∧ Module.finrank F X = Module.finrank F P + 1) := by
  constructor
  · rintro (⟨G, y, hG, hli, rfl⟩ | ⟨u, rfl⟩)
    · left
      let G' : Matrix (Fin (Module.finrank F P)) (Fin (n + 1)) F :=
        Matrix.of fun r j ↦ Fin.lastCases (y r) (G r) j
      have hgen : G.generatedBy = P := (LinearCode.isGeneratorMatrix_def P G).mp hG
      have hpunc : punctureFin G'.generatedBy (Fin.last n) = P := by
        ext v
        have hvP : v ∈ P ↔ ∃ a, a ᵥ* G = v :=
          ⟨fun hv ↦ Matrix.mem_generatedBy_iff.mp (hgen.ge hv),
           fun h ↦ hgen.le (Matrix.mem_generatedBy_iff.mpr h)⟩
        rw [mem_punctureFin, hvP]
        constructor
        · rintro ⟨x, hx, hxv⟩
          obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
          refine ⟨a, funext fun k ↦ ?_⟩
          have hk := hxv k
          simpa [G', vecMul, dotProduct, Fin.succAbove_last] using hk
        · rintro ⟨a, rfl⟩
          refine ⟨a ᵥ* G', Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩, fun k ↦ ?_⟩
          simp [G', vecMul, dotProduct, Fin.succAbove_last]
      refine ⟨hpunc, ?_⟩
      have hli' : LinearIndependent F G'.row := by
        rw [← Matrix.vecMul_injective_iff]
        intro a b hab
        apply (Matrix.vecMul_injective_iff.mpr hli)
        ext k
        have := congrFun hab k.castSucc
        simpa [G', vecMul, dotProduct] using this
      have hinj : Function.Injective G'.vecMulLinear := Matrix.vecMul_injective_iff.mpr hli'
      rw [Matrix.generatedBy_def]
      simpa [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_range_of_inj hinj
    · right
      let S : LinearCode F (Fin (n + 1)) := zeroExtendLast P ⊔ Submodule.span F {Fin.snoc u 1}
      have hshort : shortenFin S (Fin.last n) = P := by
        ext v
        rw [mem_shortenFin]
        constructor
        · rintro ⟨x, hx, hxlast, hxv⟩
          rw [Submodule.mem_sup] at hx
          obtain ⟨p0, hp0, s, hs, rfl⟩ := hx
          obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hp0
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs
          simp only [Pi.add_apply, zeroExtendLastLin_apply, Fin.snoc_last, zero_add,
            Pi.smul_apply, smul_eq_mul, mul_one] at hxlast
          subst hxlast
          have hv : v = p := funext fun k ↦ by
            have hk := hxv k
            simpa [Fin.succAbove_last] using hk.symm
          exact hv ▸ hp
        · intro hv
          refine ⟨Fin.snoc v 0, Submodule.mem_sup_left (Submodule.mem_map_of_mem hv),
            by simp, fun k ↦ by simp [Fin.succAbove_last]⟩
      refine ⟨hshort, ?_⟩
      have hex : ∃ x ∈ S, x (Fin.last n) ≠ 0 :=
        ⟨Fin.snoc u 1, Submodule.mem_sup_right (Submodule.subset_span rfl), by simp⟩
      have hdim := finrank_shortenAt_add_one_of_exists_ne_zero S hex
      have hdim' : Module.finrank F (shortenAt S (Fin.last n)) = Module.finrank F P := by
        rw [← hshort, shortenFin_eq_map_shortenAt, LinearEquiv.finrank_map_eq]
      exact (hdim' ▸ hdim).symm
  · rintro (⟨hpunc, hdim⟩ | ⟨hshort, hdim⟩)
    · left
      obtain ⟨G, hG, hli⟩ := LinearCode.exists_isGeneratorMatrix P
      have hgen : G.generatedBy = P := (LinearCode.isGeneratorMatrix_def P G).mp hG
      have hrow : ∀ r : Fin (Module.finrank F P),
          ∃ x ∈ X, ∀ k : Fin n, x (Fin.last n |>.succAbove k) = G r k := fun r ↦ by
        have hr : G.row r ∈ punctureFin X (Fin.last n) :=
          hpunc.symm ▸ hgen.le (Matrix.row_mem_generatedBy G r)
        exact mem_punctureFin.mp hr
      choose rowVec hrowMem hrowEq using hrow
      let y : Fin (Module.finrank F P) → F := fun r ↦ rowVec r (Fin.last n)
      let G' : Matrix (Fin (Module.finrank F P)) (Fin (n + 1)) F :=
        Matrix.of fun r j ↦ Fin.lastCases (y r) (G r) j
      have hrowEq' : ∀ r, G'.row r = rowVec r := fun r ↦ by
        ext j
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp [G', y]
        · simpa [G', Fin.succAbove_last] using (hrowEq r k).symm
      have hle : G'.generatedBy ≤ X := by
        rw [Matrix.generatedBy_le_iff]
        intro r
        rw [hrowEq']
        exact hrowMem r
      have hli' : LinearIndependent F G'.row := by
        rw [← Matrix.vecMul_injective_iff]
        intro a b hab
        apply (Matrix.vecMul_injective_iff.mpr hli)
        ext k
        have := congrFun hab k.castSucc
        simpa [G', vecMul, dotProduct] using this
      have hdimG' : Module.finrank F G'.generatedBy = Module.finrank F P := by
        have hinj : Function.Injective G'.vecMulLinear := Matrix.vecMul_injective_iff.mpr hli'
        rw [Matrix.generatedBy_def]
        simpa [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_range_of_inj hinj
      exact ⟨G, y, hG, hli, (Submodule.eq_of_le_of_finrank_eq hle (hdimG'.trans hdim.symm)).symm⟩
    · right
      have hex : ∃ x ∈ X, x (Fin.last n) ≠ 0 := by
        by_contra hno
        push Not at hno
        have hdim0 := finrank_shortenAt_of_forall_eq_zero X hno
        have hdim' : Module.finrank F (shortenAt X (Fin.last n)) = Module.finrank F P := by
          rw [← hshort, shortenFin_eq_map_shortenAt, LinearEquiv.finrank_map_eq]
        omega
      obtain ⟨x₀, hx₀, hx₀last⟩ := hex
      let w : Fin (n + 1) → F := (x₀ (Fin.last n))⁻¹ • x₀
      have hwMem : w ∈ X := X.smul_mem _ hx₀
      have hwLast : w (Fin.last n) = 1 := by simp [w, hx₀last]
      let u : Fin n → F := fun k ↦ w k.castSucc
      have hwEq : Fin.snoc u 1 = w := by
        ext j
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp [hwLast]
        · simp [u]
      refine ⟨u, ?_⟩
      ext x
      constructor
      · intro hx
        let z : Fin (n + 1) → F := x - x (Fin.last n) • w
        have hzMem : z ∈ X := X.sub_mem hx (X.smul_mem _ hwMem)
        have hzLast : z (Fin.last n) = 0 := by simp [z, hwLast]
        have hzP : (fun k : Fin n ↦ z k.castSucc) ∈ P := by
          rw [← hshort, mem_shortenFin]
          exact ⟨z, hzMem, hzLast, fun k ↦ by simp [Fin.succAbove_last]⟩
        have hzEq : z = zeroExtendLastLin (F := F) n (fun k : Fin n ↦ z k.castSucc) := by
          ext j
          refine Fin.lastCases ?_ (fun k ↦ ?_) j
          · simp [hzLast]
          · simp
        have hxEq : x = z + x (Fin.last n) • Fin.snoc u 1 := by
          rw [hwEq]; simp [z]
        rw [hxEq]
        exact Submodule.add_mem_sup (hzEq ▸ Submodule.mem_map_of_mem hzP)
          (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      · intro hx
        rw [Submodule.mem_sup] at hx
        obtain ⟨p0, hp0, s, hs, rfl⟩ := hx
        obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hp0
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs
        have hpX : zeroExtendLastLin (F := F) n p ∈ X := by
          rw [← hshort, mem_shortenFin] at hp
          obtain ⟨z, hz, hzlast, hzp⟩ := hp
          have hzeq : zeroExtendLastLin (F := F) n p = z := by
            ext j
            refine Fin.lastCases ?_ (fun k ↦ ?_) j
            · simp [hzlast]
            · simpa [Fin.succAbove_last] using (hzp k).symm
          exact hzeq ▸ hz
        rw [hwEq]
        exact X.add_mem hpX (X.smul_mem c hwMem)

/-- Every `σ`-LCD code `X` of length `n + 1` is an extension of `δ(X, Fin.last n)`
(Section 3.4, lines 411–413). -/
theorem isExtension_of_deletion_last {σ : F ≃+* F} (hσ : Function.Involutive σ)
    {X : LinearCode F (Fin (n + 1))} (hX : IsGaloisLCD σ X) :
    IsExtension (deletion σ X (Fin.last n)) X := by
  rw [isExtension_iff]
  by_cases h : projector σ X (Fin.last n) (Fin.last n) = 1
  · right
    rw [deletion_of_eq_one h]
    have h0 : projector σ X (Fin.last n) (Fin.last n) ≠ 0 := by rw [h]; exact one_ne_zero
    have hs := (isGaloisLCD_shortenFin_iff hσ hX (Fin.last n)).mpr h0
    exact ⟨rfl, hs.2.symm⟩
  · left
    rw [deletion_of_ne_one h]
    have hp := (isGaloisLCD_punctureFin_iff hσ hX (Fin.last n)).mpr h
    exact ⟨rfl, hp.2.symm⟩

/-! ### 3. Coordinate deletion of monomial maps and Lemma 3.5 (`lem:compat`) -/

/-- Extract the unique unit scaling `u : ι → Fˣ` and coordinate permutation `e : Equiv.Perm ι` of
a monomial transformation `g ∈ monomialGroup F ι`. -/
theorem existsUnique_monomialEquiv_of_mem {ι : Type*}
    {g : (ι → F) ≃ₗ[F] (ι → F)} (hg : g ∈ monomialGroup F ι) :
    ∃! p : (ι → Fˣ) × Equiv.Perm ι, monomialEquiv p.1 p.2 = g := by
  classical
  obtain ⟨u, e, rfl⟩ := mem_monomialGroup.mp hg
  refine ⟨(u, e), rfl, ?_⟩
  rintro ⟨v, d⟩ hvd
  have heq : ∀ i : ι, (v i : F) • Pi.single (d i) (1 : F) =
      (u i : F) • Pi.single (e i) (1 : F) := fun i ↦ by
    have h1 := congrArg (fun f : (ι → F) ≃ₗ[F] (ι → F) ↦ f (Pi.single i 1)) hvd
    ext j
    have h2 := congrFun h1 j
    simp only [monomialEquiv_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h2 ⊢
    have hL : (v (d.symm j) : F) * (if d.symm j = i then (1 : F) else 0) =
        (v i : F) * (if j = d i then 1 else 0) := by
      by_cases hji : j = d i
      · subst hji; simp
      · have : d.symm j ≠ i := fun h ↦ hji (by simpa using congrArg d h)
        simp [hji, this]
    have hR : (u (e.symm j) : F) * (if e.symm j = i then (1 : F) else 0) =
        (u i : F) * (if j = e i then 1 else 0) := by
      by_cases hji : j = e i
      · subst hji; simp
      · have : e.symm j ≠ i := fun h ↦ hji (by simpa using congrArg e h)
        simp [hji, this]
    rw [← hL, ← hR]
    exact h2
  have hde : d = e := by
    ext i
    by_contra hne
    have hi := congrFun (heq i) (d i)
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
      Pi.single_eq_of_ne hne, mul_zero] at hi
    exact (v i).ne_zero hi
  subst hde
  have hvu : v = u := by
    ext i
    have hi := congrFun (heq i) (d i)
    simpa using hi
  exact Prod.ext hvu rfl

/-- The coordinate permutation `e : Equiv.Perm ι` underlying a monomial transformation `g`. -/
def coordPerm {ι : Type*} {g : (ι → F) ≃ₗ[F] (ι → F)}
    (hg : g ∈ monomialGroup F ι) : Equiv.Perm ι :=
  (Classical.choose (existsUnique_monomialEquiv_of_mem hg)).2

/-- The unit coordinate scaling `u : ι → Fˣ` underlying a monomial transformation `g`. -/
def coordUnits {ι : Type*} {g : (ι → F) ≃ₗ[F] (ι → F)}
    (hg : g ∈ monomialGroup F ι) : ι → Fˣ :=
  (Classical.choose (existsUnique_monomialEquiv_of_mem hg)).1

theorem monomialEquiv_coordUnits_coordPerm {ι : Type*}
    {g : (ι → F) ≃ₗ[F] (ι → F)} (hg : g ∈ monomialGroup F ι) :
    monomialEquiv (coordUnits hg) (coordPerm hg) = g :=
  (Classical.choose_spec (existsUnique_monomialEquiv_of_mem hg)).1

theorem apply_of_mem_monomialGroup {ι : Type*} {g : (ι → F) ≃ₗ[F] (ι → F)}
    (hg : g ∈ monomialGroup F ι) (x : ι → F) (j : ι) :
    g x j = (coordUnits hg ((coordPerm hg).symm j) : F) * x ((coordPerm hg).symm j) := by
  have h := congrFun (congrArg (fun f : (ι → F) ≃ₗ[F] (ι → F) ↦ f x)
    (monomialEquiv_coordUnits_coordPerm hg)) j
  simpa [monomialEquiv_apply] using h.symm

@[simp]
theorem coordPerm_monomialEquiv {ι : Type*} (u : ι → Fˣ) (e : Equiv.Perm ι) :
    coordPerm (monomialEquiv_mem_monomialGroup (R := F) u e) = e := by
  have h := (Classical.choose_spec
    (existsUnique_monomialEquiv_of_mem (monomialEquiv_mem_monomialGroup (R := F) u e))).2 (u, e) rfl
  exact (congrArg Prod.snd h).symm

@[simp]
theorem coordUnits_monomialEquiv {ι : Type*} (u : ι → Fˣ) (e : Equiv.Perm ι) :
    coordUnits (monomialEquiv_mem_monomialGroup (R := F) u e) = u := by
  have h := (Classical.choose_spec
    (existsUnique_monomialEquiv_of_mem (monomialEquiv_mem_monomialGroup (R := F) u e))).2 (u, e) rfl
  exact (congrArg Prod.fst h).symm

theorem coordPerm_mul {ι : Type*} {f g : (ι → F) ≃ₗ[F] (ι → F)}
    (hf : f ∈ monomialGroup F ι) (hg : g ∈ monomialGroup F ι) :
    coordPerm (mul_mem hf hg) = (coordPerm hg).trans (coordPerm hf) := by
  have hmul : monomialEquiv (fun i ↦ coordUnits hg i * coordUnits hf (coordPerm hg i))
      ((coordPerm hg).trans (coordPerm hf)) = f * g := by
    rw [← monomialEquiv_trans, monomialEquiv_coordUnits_coordPerm,
      monomialEquiv_coordUnits_coordPerm]
    rfl
  have h := (Classical.choose_spec (existsUnique_monomialEquiv_of_mem (mul_mem hf hg))).2
    (_, _) hmul
  exact (congrArg Prod.snd h).symm

@[simp]
theorem coordPerm_one {ι : Type*} :
    coordPerm (one_mem (monomialGroup F ι)) = Equiv.refl ι := by
  have h1 : monomialEquiv (1 : ι → Fˣ) (Equiv.refl ι) = (1 : (ι → F) ≃ₗ[F] (ι → F)) := by
    ext x j; simp
  have h := (Classical.choose_spec (existsUnique_monomialEquiv_of_mem
    (one_mem (monomialGroup F ι)))).2 (1, Equiv.refl ι) h1
  exact (congrArg Prod.snd h).symm

theorem coordPerm_inv {ι : Type*} {g : (ι → F) ≃ₗ[F] (ι → F)}
    (hg : g ∈ monomialGroup F ι) :
    coordPerm (inv_mem hg) = (coordPerm hg).symm := by
  have hinv : monomialEquiv (fun j ↦ (coordUnits hg ((coordPerm hg).symm j))⁻¹)
      (coordPerm hg).symm = g⁻¹ := by
    rw [← monomialEquiv_symm, monomialEquiv_coordUnits_coordPerm]
    rfl
  have h := (Classical.choose_spec (existsUnique_monomialEquiv_of_mem (inv_mem hg))).2
    (_, _) hinv
  exact (congrArg Prod.snd h).symm

/-- Given a permutation `e : Equiv.Perm (Fin (n + 1))` and a coordinate `i : Fin (n + 1)`, the
induced permutation `deleteCoordPerm e i : Equiv.Perm (Fin n)` obtained by deleting `i` in the
domain and `e i` in the range. -/
def deleteCoordPerm (e : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) : Equiv.Perm (Fin n) :=
  (finSuccAboveComplEquiv i).trans
    ((Equiv.subtypeEquiv e (fun _ ↦ by simp)).trans (finSuccAboveComplEquiv (e i)).symm)

@[simp]
theorem succAbove_deleteCoordPerm (e : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) (k : Fin n) :
    (e i).succAbove (deleteCoordPerm e i k) = e (i.succAbove k) := by
  simp [deleteCoordPerm, ← finSuccAboveComplEquiv_apply]

@[simp]
theorem succAbove_deleteCoordPerm_symm (e : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1))
    (k : Fin n) :
    i.succAbove ((deleteCoordPerm e i).symm k) = e.symm ((e i).succAbove k) := by
  apply e.injective
  rw [← succAbove_deleteCoordPerm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Given `g ∈ monomialGroup F (Fin (n + 1))` sending `i` to `j = coordPerm hg i`, the induced
monomial transformation `g_i : (Fin n → F) ≃ₗ[F] (Fin n → F)` obtained by deleting coordinate `i`
in the domain and coordinate `j` in the range (Section 3.4, lines 397–399). -/
def deleteCoordMap {g : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F)}
    (hg : g ∈ monomialGroup F (Fin (n + 1))) (i : Fin (n + 1)) :
    (Fin n → F) ≃ₗ[F] (Fin n → F) :=
  monomialEquiv (fun k ↦ coordUnits hg (i.succAbove k)) (deleteCoordPerm (coordPerm hg) i)

theorem deleteCoordMap_def {g : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F)}
    (hg : g ∈ monomialGroup F (Fin (n + 1))) (i : Fin (n + 1)) :
    deleteCoordMap hg i =
      monomialEquiv (fun k ↦ coordUnits hg (i.succAbove k)) (deleteCoordPerm (coordPerm hg) i) := by
  rfl

/-- If `g ∈ codeEquivGroup σ (Fin (n + 1))`, then `g_i ∈ codeEquivGroup σ (Fin n)`. -/
theorem deleteCoordMap_mem_codeEquivGroup {σ : F ≃+* F}
    {g : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F)}
    (hg : g ∈ codeEquivGroup σ (Fin (n + 1))) (i : Fin (n + 1)) :
    deleteCoordMap (codeEquivGroup_le_monomialGroup σ _ hg) i ∈ codeEquivGroup σ (Fin n) := by
  by_cases hU : IsUnitaryMonomial σ
  · rw [codeEquivGroup_of_isUnitaryMonomial hU]
    exact monomialEquiv_mem_monomialGroup _ _
  · have hgM := codeEquivGroup_le_monomialGroup σ _ hg
    rw [codeEquivGroup_of_not_isUnitaryMonomial hU] at hg ⊢
    obtain ⟨e, he⟩ := mem_permutationGroup.mp hg
    have hu1 : coordUnits hgM = 1 := by
      have h1 : monomialEquiv (1 : Fin (n + 1) → Fˣ) e = g := by
        rw [monomialEquiv_one]; exact he
      have hspec := (Classical.choose_spec (existsUnique_monomialEquiv_of_mem hgM)).2 (1, e) h1
      exact (congrArg Prod.fst hspec).symm
    have hmap : deleteCoordMap hgM i =
        LinearEquiv.funCongrLeft F F (deleteCoordPerm (coordPerm hgM) i).symm := by
      rw [deleteCoordMap, hu1]
      exact monomialEquiv_one (R := F) (deleteCoordPerm (coordPerm hgM) i)
    exact hmap ▸ funCongrLeft_mem_permutationGroup _

/-- Puncturing commutes with monomial maps: `(Xg)^j = (X^i) g_i` where `j = coordPerm hg i`. -/
theorem punctureFin_map_monomial {g : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F)}
    (hg : g ∈ monomialGroup F (Fin (n + 1))) (X : LinearCode F (Fin (n + 1))) (i : Fin (n + 1)) :
    punctureFin (X.map (g : (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F))) (coordPerm hg i) =
      (punctureFin X i).map (deleteCoordMap hg i : (Fin n → F) →ₗ[F] (Fin n → F)) := by
  ext y
  rw [mem_punctureFin, Submodule.mem_map_equiv, mem_punctureFin]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hxy⟩
    refine ⟨x, hx, fun k ↦ ?_⟩
    have h1 := hxy (deleteCoordPerm (coordPerm hg) i k)
    rw [LinearEquiv.coe_coe, apply_of_mem_monomialGroup hg, succAbove_deleteCoordPerm,
      Equiv.symm_apply_apply] at h1
    simp only [deleteCoordMap, monomialEquiv_symm_apply]
    simp [← h1]
  · rintro ⟨x, hx, hxy⟩
    refine ⟨g x, Submodule.mem_map_of_mem hx, fun k ↦ ?_⟩
    rw [apply_of_mem_monomialGroup hg]
    have hk := hxy ((deleteCoordPerm (coordPerm hg) i).symm k)
    simp only [deleteCoordMap, monomialEquiv_symm_apply, Equiv.apply_symm_apply] at hk
    rw [← succAbove_deleteCoordPerm_symm (coordPerm hg) i k, hk, ← mul_assoc]
    simp

/-- Shortening commutes with monomial maps: `(Xg)_j = (X_i) g_i` where `j = coordPerm hg i`. -/
theorem shortenFin_map_monomial {g : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F)}
    (hg : g ∈ monomialGroup F (Fin (n + 1))) (X : LinearCode F (Fin (n + 1))) (i : Fin (n + 1)) :
    shortenFin (X.map (g : (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F))) (coordPerm hg i) =
      (shortenFin X i).map (deleteCoordMap hg i : (Fin n → F) →ₗ[F] (Fin n → F)) := by
  ext y
  rw [mem_shortenFin, Submodule.mem_map_equiv, mem_shortenFin]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hx0, hxy⟩
    have hxi : x i = 0 := by
      rw [LinearEquiv.coe_coe, apply_of_mem_monomialGroup hg, Equiv.symm_apply_apply] at hx0
      exact (mul_eq_zero.mp hx0).resolve_left (coordUnits hg i).ne_zero
    refine ⟨x, hx, hxi, fun k ↦ ?_⟩
    have h1 := hxy (deleteCoordPerm (coordPerm hg) i k)
    rw [LinearEquiv.coe_coe, apply_of_mem_monomialGroup hg, succAbove_deleteCoordPerm,
      Equiv.symm_apply_apply] at h1
    simp only [deleteCoordMap, monomialEquiv_symm_apply]
    simp [← h1]
  · rintro ⟨x, hx, hxi, hxy⟩
    refine ⟨g x, Submodule.mem_map_of_mem hx, ?_, fun k ↦ ?_⟩
    · rw [apply_of_mem_monomialGroup hg, Equiv.symm_apply_apply, hxi, mul_zero]
    · rw [apply_of_mem_monomialGroup hg]
      have hk := hxy ((deleteCoordPerm (coordPerm hg) i).symm k)
      simp only [deleteCoordMap, monomialEquiv_symm_apply, Equiv.apply_symm_apply] at hk
      rw [← succAbove_deleteCoordPerm_symm (coordPerm hg) i k, hk, ← mul_assoc]
      simp

/-- **Lemma 3.5 (`lem:compat`), part 1**: for a `σ`-LCD code `X`, `g ∈ codeEquivGroup σ (Fin (n+1))`
sending coordinate `i` to `j = coordPerm hg i`, and `Y = X.map g`, `(Π_X)_{ii} = (Π_Y)_{jj}`. -/
theorem projector_diag_map_eq {σ : F ≃+* F} {X : LinearCode F (Fin (n + 1))}
    (hX : IsGaloisLCD σ X) {g : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F)}
    (hg : g ∈ codeEquivGroup σ (Fin (n + 1))) (i : Fin (n + 1)) :
    projector σ X i i =
      projector σ (X.map (g : (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F)))
        (coordPerm (codeEquivGroup_le_monomialGroup σ _ hg) i)
        (coordPerm (codeEquivGroup_le_monomialGroup σ _ hg) i) := by
  have hgM := codeEquivGroup_le_monomialGroup σ _ hg
  by_cases hU : IsUnitaryMonomial σ
  · have h := projector_map_monomialEquiv_diag hX
      (fun k ↦ (isUnitaryMonomial_def σ).mp hU (coordUnits hgM k)) (coordPerm hgM) i
    rw [monomialEquiv_coordUnits_coordPerm hgM] at h
    exact h.symm
  · rw [codeEquivGroup_of_not_isUnitaryMonomial hU] at hg
    obtain ⟨e, he⟩ := mem_permutationGroup.mp hg
    have hu1 : ∀ k, (coordUnits hgM k : F) * σ (coordUnits hgM k : F) = 1 := by
      have h1 : monomialEquiv (1 : Fin (n + 1) → Fˣ) e = g := by
        rw [monomialEquiv_one]; exact he
      have hspec := (Classical.choose_spec (existsUnique_monomialEquiv_of_mem hgM)).2 (1, e) h1
      have hfst : coordUnits hgM = 1 := (congrArg Prod.fst hspec).symm
      intro k; rw [hfst]; simp
    have h := projector_map_monomialEquiv_diag hX hu1 (coordPerm hgM) i
    rw [monomialEquiv_coordUnits_coordPerm hgM] at h
    exact h.symm

/-- **Lemma 3.5 (`lem:compat`), part 2**: for a `σ`-LCD code `X`, `g ∈ codeEquivGroup σ (Fin (n+1))`
sending coordinate `i` to `j = coordPerm hg i`, and `Y = X.map g`,
`δ(Y, j) = δ(X, i) g_i`. -/
theorem deletion_map_eq {σ : F ≃+* F} {X : LinearCode F (Fin (n + 1))}
    (hX : IsGaloisLCD σ X) {g : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F)}
    (hg : g ∈ codeEquivGroup σ (Fin (n + 1))) (i : Fin (n + 1)) :
    deletion σ (X.map (g : (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F)))
        (coordPerm (codeEquivGroup_le_monomialGroup σ _ hg) i) =
      (deletion σ X i).map
        (deleteCoordMap (codeEquivGroup_le_monomialGroup σ _ hg) i :
          (Fin n → F) →ₗ[F] (Fin n → F)) := by
  have hdiag := projector_diag_map_eq hX hg i
  by_cases h1 : projector σ X i i = 1
  · rw [deletion_of_eq_one h1, deletion_of_eq_one (hdiag.symm.trans h1)]
    exact shortenFin_map_monomial (codeEquivGroup_le_monomialGroup σ _ hg) X i
  · rw [deletion_of_ne_one h1, deletion_of_ne_one (hdiag ▸ h1)]
    exact punctureFin_map_monomial (codeEquivGroup_le_monomialGroup σ _ hg) X i

end DeletionAndExtensions

/-! ### 4. Remark 3.10: Non-redundancy of condition (i) for ternary LCD codes -/

section Remark310

private local instance instFactPrimeThreeRemark : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- **Remark 3.10** (Section 3.4, lines 533–538): over `𝔽_3`, the ternary `[2, 1]` LCD code
`X = ⟨(1, 1)⟩` is an extension of the zero code `P = {0}` of length `1` by `(u, 1) = (1, 1)`, yet
`(Π_X)_{1, 1} = 2 ≠ 1`, so both `X^1` and `X_1 = P` are LCD and `δ(X, 1) = X^1 ≠ P`. -/
theorem remark_ternary_extension_deletion_ne :
    let σ := RingEquiv.refl (ZMod 3)
    let P : LinearCode (ZMod 3) (Fin 1) := ⊥
    let X : LinearCode (ZMod 3) (Fin 2) := Submodule.span (ZMod 3) {![(1 : ZMod 3), 1]}
    IsGaloisLCD σ P ∧ IsGaloisLCD σ X ∧ IsExtension P X ∧
      projector σ X (Fin.last 1) (Fin.last 1) = 2 ∧
      IsGaloisLCD σ (punctureFin X (Fin.last 1)) ∧
      IsGaloisLCD σ (shortenFin X (Fin.last 1)) ∧
      deletion σ X (Fin.last 1) = punctureFin X (Fin.last 1) ∧
      deletion σ X (Fin.last 1) ≠ P := by
  let σ := RingEquiv.refl (ZMod 3)
  let P : LinearCode (ZMod 3) (Fin 1) := ⊥
  let v : Fin 2 → ZMod 3 := ![(1 : ZMod 3), 1]
  let X : LinearCode (ZMod 3) (Fin 2) := Submodule.span (ZMod 3) {v}
  have hP : IsGaloisLCD σ P := isGaloisLCD_bot σ
  have hv_dot : v ⬝ᵥ v = (2 : ZMod 3) := by decide
  have hX : IsGaloisLCD σ X := by
    rw [isGaloisLCD_refl_iff_isLCD, Submodule.isLCD_iff_forall]
    intro x hx hdot
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have h0 := hdot v (Submodule.subset_span rfl)
    have hc : c * (2 : ZMod 3) = 0 := by
      simpa [dotProduct_smul, smul_eq_mul, hv_dot, mul_comm] using h0
    have hc0 : c = 0 := (mul_eq_zero.mp hc).resolve_right (by decide)
    simp [hc0]
  have hExt : IsExtension P X := by
    right
    refine ⟨![1], ?_⟩
    have hbot : zeroExtendLast P = ⊥ := Submodule.map_bot _
    have hsnoc : Fin.snoc (![(1 : ZMod 3)]) 1 = v := by
      ext j; fin_cases j <;> decide
    rw [hbot, bot_sup_eq, hsnoc]
  have hproj : projector σ X = !![(2 : ZMod 3), 2; 2, 2] := by
    refine ((eq_projector_iff hX !![(2 : ZMod 3), 2; 2, 2]).mpr ⟨?_, ?_⟩).symm
    · intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have h4 : (4 : ZMod 3) = 1 := by decide
      ext j
      fin_cases j <;>
        simp [vecMul, dotProduct, v, Fin.sum_univ_two] <;>
        linear_combination c * h4
    · intro y hy
      rw [galoisDual_refl_eq_euclideanDual, Submodule.mem_euclideanDual] at hy
      have hy0 : y 0 + y 1 = 0 := by
        have h := hy v (Submodule.subset_span rfl)
        simpa [dotProduct, v, Fin.sum_univ_two] using h
      ext j
      fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two] <;> linear_combination 2 * hy0
  have hdiag : projector σ X (Fin.last 1) (Fin.last 1) = 2 := by
    rw [hproj]; decide
  have hσ : Function.Involutive σ := fun _ ↦ rfl
  have hpLCD : IsGaloisLCD σ (punctureFin X (Fin.last 1)) :=
    ((isGaloisLCD_punctureFin_iff hσ hX (Fin.last 1)).mpr (by rw [hdiag]; decide)).1
  have hsLCD : IsGaloisLCD σ (shortenFin X (Fin.last 1)) :=
    ((isGaloisLCD_shortenFin_iff hσ hX (Fin.last 1)).mpr (by rw [hdiag]; decide)).1
  have hdel : deletion σ X (Fin.last 1) = punctureFin X (Fin.last 1) :=
    deletion_of_ne_one (by rw [hdiag]; decide)
  have hne : deletion σ X (Fin.last 1) ≠ P := by
    rw [hdel]
    intro heq
    have hmem : (![(1 : ZMod 3)]) ∈ punctureFin X (Fin.last 1) := by
      rw [mem_punctureFin]
      exact ⟨v, Submodule.subset_span rfl, fun k ↦ by fin_cases k; decide⟩
    rw [heq, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrFun hmem 0)
  exact ⟨hP, hX, hExt, hdiag, hpLCD, hsLCD, hdel, hne⟩

end Remark310

end Papers.arxiv_2610_30561
