module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boon Suan Ho, "A new lower bound for the
   kissing number in 19 dimensions", arXiv:2603.10425, https://arxiv.org/abs/2603.10425.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.InformationTheory.Coding.Binary.Golay.Basic
public import TauCeti.InformationTheory.Coding.Duality
public import TauCeti.InformationTheory.Coding.MinimumDistance.Operations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.InformationTheory.Coding.Puncture.Coherence

/-!
# Ambient 5-Punctured Extended Binary Golay Code

Defines the twelve explicit generators `m₁, ..., m₆, s₁, ..., s₄, r₁, r₂` in `F₂¹⁹`, the auxiliary
word `s₅ = {3, 5, 7, 10}`, the subcode `M = span {m₁, ..., m₆}`, the `12 × 19` generator matrix `G`,
the `12 × 5` tail matrix `P`, the `12 × 24` extended matrix `Gtilde = [G | P]`, the ambient
length-`19` code `D`, and the length-`24` code `Dtilde`. Proves that `Dtilde` is a binary
doubly-even self-dual `[24, 12, 8]` code permutation equivalent to `TauCeti.BinaryGolay.code`, and
that `D` is obtained from `Dtilde` by puncturing the last five coordinates, together with the
shortening/puncturing duality identity.

## Main declarations

- `supportWord19`: characteristic binary word of a `1`-based support finset in `Fin 19 → ZMod 2`.
- `mVec`, `sVec`, `s5Word`, `rVec`, `subcodeM`, `ambientCodeD`, `extendedCodeDtilde`: explicit
  generators, matrices (`genMatG`, `matP`, `genMatGtilde`), and linear codes.
- `linearIndependent_genMatG_row`, `finrank_ambientCodeD`, `finrank_extendedCodeDtilde`,
  `isSelfDual_extendedCodeDtilde`, `isDoublyEven_extendedCodeDtilde`,
  `hammingMinDist_extendedCodeDtilde`, `isPermutationEquivalent_extendedCodeDtilde_binaryGolay`,
  `ambientCodeD_eq_puncture_extendedCodeDtilde`, `isPuncturedBinaryGolay_ambientCodeD`: full
  identification of `Dtilde` and `D`.
- `euclideanDual_shorten_binaryGolay`, `ambientCodeD_euclideanDual_eq_shorten`: shortening and
  puncturing duality.

## Source correspondence

- `kissing_v3.tex` (`arXiv:2603.10425v3`): Section 2 (Proposition 2, `prop:golay`, Equation (1),
  `eq:short-punct`).
-/

public section

namespace Papers.arxiv_2603_10425

open Matrix TauCeti

/-! ### Explicit generators in `F₂¹⁹` and code definitions -/

/-- The binary word in `Fin 19 → ZMod 2` with `1`s at the `1`-based positions in `s`. -/
@[expose] def supportWord19 (s : Finset ℕ) : Fin 19 → ZMod 2 :=
  fun i ↦ if i.val + 1 ∈ s then 1 else 0

/-- Evaluation of `supportWord19`. -/
@[simp]
theorem supportWord19_apply (s : Finset ℕ) (i : Fin 19) :
    supportWord19 s i = if i.val + 1 ∈ s then 1 else 0 := rfl

/-- The six generators `m₁, ..., m₆` of the `6`-dimensional subcode `M`. -/
@[expose] def mVec (k : Fin 6) : Fin 19 → ZMod 2 :=
  match k with
  | 0 => supportWord19 {1, 8, 9, 12, 16, 17, 18, 19}
  | 1 => supportWord19 {2, 10, 11, 14, 15, 17, 18}
  | 2 => supportWord19 {3, 7, 9, 13, 15, 16, 17, 19}
  | 3 => supportWord19 {4, 7, 8, 10, 12, 15, 16, 19}
  | 4 => supportWord19 {5, 10, 12, 13, 15, 16, 17, 18}
  | 5 => supportWord19 {6, 7, 8, 9, 10, 13, 16, 18}

/-- The four low-weight coset representatives `s₁, s₂, s₃, s₄` for `K / M`. -/
@[expose] def sVec (k : Fin 4) : Fin 19 → ZMod 2 :=
  match k with
  | 0 => supportWord19 {1, 4, 7, 9}
  | 1 => supportWord19 {1, 5, 6, 18}
  | 2 => supportWord19 {1, 3, 12, 15}
  | 3 => supportWord19 {1, 10, 13, 19}

/-- The fifth low-weight coset representative `s₅ = {3, 5, 7, 10}`. -/
@[expose] def s5Word : Fin 19 → ZMod 2 :=
  supportWord19 {3, 5, 7, 10}

/-- The two coset representatives `r₁, r₂` indexing `D / K`. -/
@[expose] def rVec (k : Fin 2) : Fin 19 → ZMod 2 :=
  match k with
  | 0 => supportWord19 {1, 3, 5, 6, 7, 13, 14, 15, 18}
  | 1 => supportWord19 {2, 4, 6, 7, 8, 13, 14, 16, 17, 18}

/-- The identity `s₅ = s₁ + s₂ + s₃ + s₄ + m₄ + m₆` in `F₂¹⁹`. -/
theorem s5Word_eq_sum :
    s5Word = sVec 0 + sVec 1 + sVec 2 + sVec 3 + mVec 3 + mVec 5 := by
  ext i
  fin_cases i <;> decide

/-- The `6`-dimensional subcode `M = span {m₁, ..., m₆}` of `F₂¹⁹`. -/
def subcodeM : LinearCode (ZMod 2) (Fin 19) :=
  Submodule.span (ZMod 2) (Set.range mVec)

/-- Definitional unfolding of `subcodeM`. -/
theorem subcodeM_def : subcodeM = Submodule.span (ZMod 2) (Set.range mVec) := (rfl)

/-- The `12 × 19` generator matrix `G` with rows `m₁, ..., m₆, s₁, ..., s₄, r₁, r₂`. -/
@[expose] def genMatG : Matrix (Fin 12) (Fin 19) (ZMod 2) :=
  Matrix.of fun i ↦
    if h6 : i.val < 6 then mVec ⟨i.val, h6⟩
    else if h10 : i.val < 10 then sVec ⟨i.val - 6, by omega⟩
    else rVec ⟨i.val - 10, by omega⟩

/-- The `12 × 5` tail matrix `P` extending `G` to length `24`. -/
@[expose] def matP : Matrix (Fin 12) (Fin 5) (ZMod 2) :=
  Matrix.of fun i j ↦
    let row : Fin 5 → ZMod 2 := match i with
      | 0 => ![0, 0, 0, 0, 0]
      | 1 => ![0, 0, 0, 0, 1]
      | 2 => ![0, 0, 0, 0, 0]
      | 3 => ![0, 0, 0, 0, 0]
      | 4 => ![0, 0, 0, 0, 0]
      | 5 => ![0, 0, 0, 0, 0]
      | 6 => ![1, 1, 1, 1, 0]
      | 7 => ![0, 1, 1, 1, 1]
      | 8 => ![1, 0, 1, 1, 1]
      | 9 => ![1, 1, 0, 1, 1]
      | 10 => ![1, 0, 1, 0, 1]
      | 11 => ![0, 0, 1, 1, 0]
    row j

/-- The `12 × 24` extended generator matrix `Gtilde = [G | P]`. -/
@[expose] def genMatGtilde : Matrix (Fin 12) (Fin 24) (ZMod 2) :=
  Matrix.of fun i j ↦
    if h : j.val < 19 then genMatG i ⟨j.val, h⟩
    else matP i ⟨j.val - 19, by omega⟩

/-- Entry formula for `genMatGtilde` on the first `19` coordinates. -/
@[simp]
theorem genMatGtilde_castAdd (i : Fin 12) (j : Fin 19) :
    genMatGtilde i (j.castAdd 5) = genMatG i j := by
  simp [genMatGtilde, j.isLt]

/-- Entry formula for `genMatGtilde` on the last `5` coordinates. -/
@[simp]
theorem genMatGtilde_addNat (i : Fin 12) (j : Fin 5) :
    genMatGtilde i (j.addNat 19) = matP i j := by
  simp [genMatGtilde]

/-- The ambient length-`19` linear code `D` generated by the rows of `G`. -/
def ambientCodeD : LinearCode (ZMod 2) (Fin 19) :=
  genMatG.generatedBy

/-- Definitional unfolding of `ambientCodeD`. -/
theorem ambientCodeD_def : ambientCodeD = genMatG.generatedBy := (rfl)

/-- `ambientCodeD` equals the `F₂`-span of `m₁..m₆, s₁..s₄, r₁, r₂`. -/
theorem ambientCodeD_eq_span :
    ambientCodeD =
      Submodule.span (ZMod 2) (Set.range mVec ∪ Set.range sVec ∪ Set.range rVec) := by
  rw [ambientCodeD_def, Matrix.generatedBy_eq_span_rows]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h6 : i.val < 6
    · left; left; exact ⟨⟨i.val, h6⟩, funext fun j ↦ by simp [genMatG, h6]⟩
    · by_cases h10 : i.val < 10
      · left; right; exact ⟨⟨i.val - 6, by omega⟩, funext fun j ↦ by simp [genMatG, h6, h10]⟩
      · right; exact ⟨⟨i.val - 10, by omega⟩, funext fun j ↦ by simp [genMatG, h6, h10]⟩
  · rintro ((⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩)
    · refine ⟨⟨k.val, by omega⟩, funext fun j ↦ by simp [genMatG, k.isLt]⟩
    · refine ⟨⟨k.val + 6, by omega⟩, funext fun j ↦ ?_⟩
      have h1 : ¬ (k.val + 6 < 6) := by omega
      have h2 : k.val + 6 < 10 := by omega
      simp [genMatG, h1, h2]
    · refine ⟨⟨k.val + 10, by omega⟩, funext fun j ↦ ?_⟩
      have h1 : ¬ (k.val + 10 < 6) := by omega
      have h2 : ¬ (k.val + 10 < 10) := by omega
      simp [genMatG, h1, h2]

/-- Every generator `mVec k` belongs to `ambientCodeD`. -/
theorem mVec_mem_ambientCodeD (k : Fin 6) : mVec k ∈ ambientCodeD := by
  rw [ambientCodeD_eq_span]
  exact Submodule.subset_span (Or.inl (Or.inl ⟨k, rfl⟩))

/-- Every generator `sVec k` belongs to `ambientCodeD`. -/
theorem sVec_mem_ambientCodeD (k : Fin 4) : sVec k ∈ ambientCodeD := by
  rw [ambientCodeD_eq_span]
  exact Submodule.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))

/-- `s5Word` belongs to `ambientCodeD`. -/
theorem s5Word_mem_ambientCodeD : s5Word ∈ ambientCodeD := by
  rw [s5Word_eq_sum]
  exact ambientCodeD.add_mem (ambientCodeD.add_mem (ambientCodeD.add_mem
    (ambientCodeD.add_mem (ambientCodeD.add_mem (sVec_mem_ambientCodeD 0)
      (sVec_mem_ambientCodeD 1)) (sVec_mem_ambientCodeD 2)) (sVec_mem_ambientCodeD 3))
    (mVec_mem_ambientCodeD 3)) (mVec_mem_ambientCodeD 5)

/-- Every generator `rVec k` belongs to `ambientCodeD`. -/
theorem rVec_mem_ambientCodeD (k : Fin 2) : rVec k ∈ ambientCodeD := by
  rw [ambientCodeD_eq_span]
  exact Submodule.subset_span (Or.inr ⟨k, rfl⟩)

/-- `subcodeM` is a subcode of `ambientCodeD`. -/
theorem subcodeM_le_ambientCodeD : subcodeM ≤ ambientCodeD := by
  rw [subcodeM_def, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact mVec_mem_ambientCodeD k

/-- The extended length-`24` linear code `Dtilde` generated by `Gtilde = [G | P]`. -/
def extendedCodeDtilde : LinearCode (ZMod 2) (Fin 24) :=
  genMatGtilde.generatedBy

/-- Definitional unfolding of `extendedCodeDtilde`. -/
theorem extendedCodeDtilde_def : extendedCodeDtilde = genMatGtilde.generatedBy := (rfl)

/-! ### Row-reduction certificate, self-duality, and Golay equivalence -/

/-- Inverse `matT` (`12 × 12`) of the leading `12 × 12` submatrix of `G`. -/
@[expose] def matT : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  Matrix.of fun i j ↦
    let row : Fin 12 → ZMod 2 := match i with
      | 0 => ![1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]
      | 1 => ![1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1]
      | 2 => ![1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0]
      | 3 => ![0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0]
      | 4 => ![1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0]
      | 5 => ![0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0]
      | 6 => ![1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0]
      | 7 => ![0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0]
      | 8 => ![0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0]
      | 9 => ![1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0]
      | 10 => ![0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1]
      | 11 => ![0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0]
    row j

/-- Right-inverse `19 × 12` matrix `R` padding `matT` by zeros so `G * R = I₁₂`. -/
private def matR : Matrix (Fin 19) (Fin 12) (ZMod 2) :=
  Matrix.of fun i j ↦ if h : i.val < 12 then matT ⟨i.val, h⟩ j else 0

private theorem genMatG_mul_matR : genMatG * matR = 1 := by
  decide +kernel

/-- Multiplying on the right by `genMatG` is injective on `Fin 12 → ZMod 2`. -/
theorem vecMul_genMatG_injective : Function.Injective (fun a : Fin 12 → ZMod 2 ↦ a ᵥ* genMatG) :=
  fun a b hab ↦ by
    have h := congrArg (· ᵥ* matR) hab
    simpa only [Matrix.vecMul_vecMul, genMatG_mul_matR, Matrix.vecMul_one] using h

/-- The twelve rows of `G` are linearly independent over `ZMod 2`. -/
theorem linearIndependent_genMatG_row : LinearIndependent (ZMod 2) genMatG.row :=
  Matrix.vecMul_injective_iff.mp vecMul_genMatG_injective

/-- `ambientCodeD` has dimension `12` over `ZMod 2`. -/
@[simp]
theorem finrank_ambientCodeD : Module.finrank (ZMod 2) ambientCodeD = 12 := by
  rw [ambientCodeD_def, Matrix.finrank_generatedBy, linearIndependent_genMatG_row.rank_matrix,
    Fintype.card_fin]

/-- `ambientCodeD` has `4096` codewords. -/
theorem natCard_ambientCodeD : Nat.card ambientCodeD = 4096 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_ambientCodeD]
  norm_num [Nat.card_eq_fintype_card]

/-- Multiplying on the right by `genMatGtilde` is injective on `Fin 12 → ZMod 2`. -/
theorem vecMul_genMatGtilde_injective :
    Function.Injective (fun a : Fin 12 → ZMod 2 ↦ a ᵥ* genMatGtilde) := by
  intro a b hab
  apply vecMul_genMatG_injective
  ext j
  have h := congrFun hab (j.castAdd 5)
  simpa only [Matrix.vecMul, dotProduct, genMatGtilde_castAdd] using h

/-- The twelve rows of `Gtilde` are linearly independent over `ZMod 2`. -/
theorem linearIndependent_genMatGtilde_row : LinearIndependent (ZMod 2) genMatGtilde.row :=
  Matrix.vecMul_injective_iff.mp vecMul_genMatGtilde_injective

/-- `extendedCodeDtilde` has dimension `12` over `ZMod 2`. -/
@[simp]
theorem finrank_extendedCodeDtilde : Module.finrank (ZMod 2) extendedCodeDtilde = 12 := by
  rw [extendedCodeDtilde_def, Matrix.finrank_generatedBy,
    linearIndependent_genMatGtilde_row.rank_matrix, Fintype.card_fin]

/-- `extendedCodeDtilde` has `4096` codewords. -/
theorem natCard_extendedCodeDtilde : Nat.card extendedCodeDtilde = 4096 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_extendedCodeDtilde]
  norm_num [Nat.card_eq_fintype_card]

/-- The Gram matrix of `Gtilde` vanishes: `Gtilde * Gtildeᵀ = 0`. -/
@[simp]
theorem genMatGtilde_mul_transpose : genMatGtilde * genMatGtilde.transpose = 0 := by
  decide +kernel

/-- `extendedCodeDtilde` is Euclidean self-dual. -/
theorem isSelfDual_extendedCodeDtilde : extendedCodeDtilde.IsSelfDual := by
  rw [extendedCodeDtilde_def]
  exact Matrix.generatedBy_isSelfDual_of_mul_transpose_eq_zero_and_card_le genMatGtilde
    genMatGtilde_mul_transpose (by simp [linearIndependent_genMatGtilde_row.rank_matrix])

/-- `extendedCodeDtilde` is doubly even (every codeword weight is divisible by `4`). -/
theorem isDoublyEven_extendedCodeDtilde : BinaryCode.IsDoublyEven extendedCodeDtilde := by
  rw [extendedCodeDtilde_def, BinaryCode.isDoublyEven_generatedBy_iff]
  exact ⟨by decide +kernel, genMatGtilde_mul_transpose⟩

/-- Explicit coordinate permutation on `Fin 24` mapping `extendedCodeDtilde` onto
`TauCeti.BinaryGolay.code`. -/
private def golayPerm : Equiv.Perm (Fin 24) where
  toFun := ![0, 1, 2, 3, 4, 5, 9, 17, 15, 10, 21, 7, 23, 18, 19, 20, 14, 12, 13, 22, 6, 16, 11, 8]
  invFun := ![0, 1, 2, 3, 4, 5, 20, 11, 23, 6, 9, 22, 17, 18, 16, 8, 21, 7, 13, 14, 15, 10, 19, 12]
  left_inv := by decide
  right_inv := by decide

private def tcBlock : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1)
    else if j = 0 then 1
    else if (i.val + j.val - 2) % 11 ∈ ({0, 1, 3, 4, 5, 9} : Finset ℕ) then 1 else 0

private theorem tcBlock_eq : tcBlock = BinaryGolay.block := by
  ext i j
  rw [BinaryGolay.block_apply]
  rfl

private def tcGen : Matrix (Fin 12) (Fin 24) (ZMod 2) :=
  Matrix.of fun i ↦ Fin.append ((1 : Matrix (Fin 12) (Fin 12) (ZMod 2)) i) (tcBlock i)

private theorem tcGen_eq : tcGen = BinaryGolay.generator := by
  ext i j
  refine Fin.addCases (m := 12) (n := 12) (fun k ↦ ?_) (fun k ↦ ?_) j
  · simp only [tcGen, Matrix.of_apply, Fin.append_left, Matrix.one_apply,
      BinaryGolay.generator_castAdd]
  · rw [Fin.natAdd_eq_addNat, BinaryGolay.generator_addNat, ← tcBlock_eq]
    simp only [tcGen, Matrix.of_apply, ← Fin.natAdd_eq_addNat, Fin.append_right]

private theorem tcGen_mul_permuted_Gtilde :
    tcGen * (genMatGtilde.submatrix id golayPerm.symm).transpose = 0 := by
  decide +kernel

private theorem binaryGolay_generator_mul_permuted_Gtilde :
    BinaryGolay.generator * (genMatGtilde.submatrix id golayPerm.symm).transpose = 0 :=
  tcGen_eq ▸ tcGen_mul_permuted_Gtilde

/-- `extendedCodeDtilde` is permutation equivalent to the canonical extended binary Golay code
`TauCeti.BinaryGolay.code`. -/
theorem isPermutationEquivalent_extendedCodeDtilde_binaryGolay :
    IsPermutationEquivalent extendedCodeDtilde BinaryGolay.code := by
  refine isPermutationEquivalent_iff.mpr ⟨golayPerm, ?_⟩
  have hle : extendedCodeDtilde.map
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) golayPerm.symm).toLinearMap ≤
      BinaryGolay.code := by
    rw [extendedCodeDtilde_def, ← Matrix.generatedBy_submatrix_equiv,
      ← BinaryGolay.checkedBy_generator, Matrix.generatedBy_le_checkedBy_iff]
    exact binaryGolay_generator_mul_permuted_Gtilde
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [LinearEquiv.finrank_map_eq, finrank_extendedCodeDtilde, BinaryGolay.finrank_code]

/-- `extendedCodeDtilde` is Type II (doubly even and Euclidean self-dual). -/
theorem isTypeII_extendedCodeDtilde : BinaryCode.IsTypeII extendedCodeDtilde :=
  isDoublyEven_extendedCodeDtilde.isTypeII isSelfDual_extendedCodeDtilde

/-- `extendedCodeDtilde` has minimum distance `8`, so it is a `[24, 12, 8]` doubly-even self-dual
binary code. -/
@[simp]
theorem hammingMinDist_extendedCodeDtilde :
    Set.hammingMinDist (extendedCodeDtilde : Set (Fin 24 → ZMod 2)) = 8 := by
  rw [isPermutationEquivalent_extendedCodeDtilde_binaryGolay.hammingMinDist_eq,
    BinaryGolay.hammingMinDist_code]

/-- Every nonzero codeword of `extendedCodeDtilde` has Hamming weight at least `8`. -/
theorem eight_le_hammingNorm_extendedCodeDtilde {x : Fin 24 → ZMod 2}
    (hx : x ∈ extendedCodeDtilde) (hx0 : x ≠ 0) : 8 ≤ hammingNorm x := by
  simpa using Set.hammingMinDist_le_hammingNorm extendedCodeDtilde.zero_mem hx hx0

/-! ### Puncturing `Dtilde` to `D` and duality with shortening -/

/-- Canonical equivalence between `Fin 19` and `{i : Fin 24 | i.val < 19}`. -/
@[expose] def fin19EquivPunctured : Fin 19 ≃ ({i : Fin 24 | i.val < 19} : Set (Fin 24)) where
  toFun j := ⟨j.castAdd 5, j.isLt⟩
  invFun i := ⟨i.1.val, i.2⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)

/-- Applying `fin19EquivPunctured` recovers `Fin.castAdd 5`. -/
@[simp]
theorem fin19EquivPunctured_apply (j : Fin 19) :
    (fin19EquivPunctured j : Fin 24) = j.castAdd 5 := rfl

/-- Puncturing `extendedCodeDtilde` on the last five coordinates `{20, ..., 24}` (zero-based
`19, ..., 23`) yields `ambientCodeD`. -/
theorem ambientCodeD_eq_puncture_extendedCodeDtilde :
    TauCeti.reindex (TauCeti.puncture extendedCodeDtilde {i : Fin 24 | i.val < 19})
      fin19EquivPunctured = ambientCodeD := by
  ext y
  simp only [mem_reindex, mem_puncture, ambientCodeD_def, Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨z, ⟨x, hx, hxz⟩, hzy⟩
    rw [extendedCodeDtilde_def, Matrix.mem_generatedBy_iff] at hx
    obtain ⟨a, rfl⟩ := hx
    refine ⟨a, funext fun j ↦ ?_⟩
    rw [← hzy j, ← hxz (fin19EquivPunctured j)]
    simp only [Matrix.vecMul, dotProduct, fin19EquivPunctured_apply, genMatGtilde_castAdd]
  · rintro ⟨a, rfl⟩
    refine ⟨fun i ↦ (a ᵥ* genMatGtilde) i.1,
      ⟨a ᵥ* genMatGtilde, extendedCodeDtilde_def ▸ Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩,
        fun _ ↦ rfl⟩,
      fun j ↦ ?_⟩
    simp only [Matrix.vecMul, dotProduct, fin19EquivPunctured_apply, genMatGtilde_castAdd]

/-- `ambientCodeD` is permutation equivalent to a `5`-puncturing of `TauCeti.BinaryGolay.code`. -/
theorem isPuncturedBinaryGolay_ambientCodeD :
    ∃ (s : Set (Fin 24)) (e : Fin 19 ≃ s), s.ncard = 19 ∧ sᶜ.ncard = 5 ∧
      IsPermutationEquivalent ambientCodeD
        (TauCeti.reindex (TauCeti.puncture BinaryGolay.code s) e) := by
  let s₀ : Set (Fin 24) := {i : Fin 24 | i.val < 19}
  let s : Set (Fin 24) := golayPerm.symm ⁻¹' s₀
  have hs0_eq : s₀ = (((Finset.univ : Finset (Fin 19)).image (Fin.castAdd 5) : Finset (Fin 24)) :
      Set (Fin 24)) := by
    ext i
    simp only [s₀, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, by rintro ⟨j, rfl⟩; exact j.isLt⟩
  have hs0_card : s₀.ncard = 19 := by
    rw [hs0_eq, Set.ncard_coe_finset,
      Finset.card_image_of_injective _ (@Fin.castAdd_injective 19 5),
      Finset.card_univ, Fintype.card_fin]
  have hs_card : s.ncard = 19 := by
    have heq : s = golayPerm '' s₀ := by
      ext i
      simp [s]
    rw [heq, Set.ncard_image_of_injective _ golayPerm.injective, hs0_card]
  have hsc_card : sᶜ.ncard = 5 := by
    have hadd := Set.ncard_add_ncard_compl s
    rw [hs_card, Nat.card_eq_fintype_card, Fintype.card_fin] at hadd
    omega
  have hpunc : TauCeti.puncture BinaryGolay.code s =
      TauCeti.reindex (TauCeti.puncture extendedCodeDtilde s₀)
        (golayPerm.symm.subtypeEquiv fun _ ↦ Iff.rfl) := by
    have hmap : extendedCodeDtilde.map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) golayPerm.symm).toLinearMap =
        BinaryGolay.code := by
      have hle : extendedCodeDtilde.map
          (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) golayPerm.symm).toLinearMap ≤
          BinaryGolay.code := by
        rw [extendedCodeDtilde_def, ← Matrix.generatedBy_submatrix_equiv,
          ← BinaryGolay.checkedBy_generator, Matrix.generatedBy_le_checkedBy_iff]
        exact binaryGolay_generator_mul_permuted_Gtilde
      exact Submodule.eq_of_le_of_finrank_eq hle
        (by rw [LinearEquiv.finrank_map_eq, finrank_extendedCodeDtilde, BinaryGolay.finrank_code])
    rw [← hmap, ← reindex_def, TauCeti.puncture_reindex]
  let e : Fin 19 ≃ s :=
    fin19EquivPunctured.trans ((golayPerm.symm.subtypeEquiv fun _ ↦ Iff.rfl).symm)
  refine ⟨s, e, hs_card, hsc_card, ?_⟩
  have heq : TauCeti.reindex (TauCeti.puncture BinaryGolay.code s) e = ambientCodeD := by
    rw [hpunc, reindex_reindex]
    have he' : e.trans (golayPerm.symm.subtypeEquiv fun _ ↦ Iff.rfl) = fin19EquivPunctured := by
      dsimp only [e]
      rw [Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]
    rw [he', ambientCodeD_eq_puncture_extendedCodeDtilde]
  rw [heq]

/-- Duality between `5`-shortened and `5`-punctured extended binary Golay codes. -/
theorem euclideanDual_shorten_binaryGolay (J : Set (Fin 24)) [Fintype (Jᶜ : Set (Fin 24))] :
    (TauCeti.shorten BinaryGolay.code Jᶜ).euclideanDual =
      TauCeti.puncture BinaryGolay.code Jᶜ := by
  rw [euclideanDual_shorten, BinaryGolay.euclideanDual_code]

/-- The Euclidean dual of `ambientCodeD` equals the `5`-shortening of `extendedCodeDtilde` on the
first `19` coordinates. -/
theorem ambientCodeD_euclideanDual_eq_shorten :
    ambientCodeD.euclideanDual =
      TauCeti.reindex (TauCeti.shorten extendedCodeDtilde {i : Fin 24 | i.val < 19})
        fin19EquivPunctured := by
  rw [← ambientCodeD_eq_puncture_extendedCodeDtilde, euclideanDual_reindex, euclideanDual_puncture,
    isSelfDual_extendedCodeDtilde.euclideanDual_eq]

end Papers.arxiv_2603_10425
