module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Yuan Li, "Quantum bootstrap product
   codes", arXiv:2601.22363 (v1), https://arxiv.org/abs/2601.22363. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

/-!
# Chain Complex Representations, 1D Repetition Code, and Global Tensor Product Spaces

Foundational definitions for *Quantum bootstrap product codes* (`arXiv:2601.22363v1`):

1. **Classical codes as length-2 binary chain complexes** (`ClassicalCode`):
   two-term complexes `C₁ →ₗ[ZMod 2] C₀` on bit and check bases, with code subspace
   `codeSubspace = LinearMap.ker δ`, syndrome image `syndromeImage = LinearMap.range δ`,
   parity-check matrix representation, transpose dual `ClassicalCode.dual`, and complementary
   decomposition `ClassicalCode.Decomp` (`C₁ = ker δ ⊕ W`, `C₀ = Q ⊕ range δ`, `W ≃ₗ range δ`).
2. **Length-3 binary CSS complexes and `QuantumCoding.CSSCode` bridge** (`BinaryCSSComplex`):
   length-3 complexes `C₂ → C₁ → C₀` with `d1 ∘ₗ d2 = 0`, bridged directly to
   `QuantumCoding.CSSCode`, identifying `logicalDim` with `Module.finrank (ZMod 2) homology1`.
3. **1D periodic repetition code** (`rep1DCode L`):
   `[n = L, k = 1, d = L]` length-2 complex on `Fin L`, proved equal to `TauCeti.repetitionCode`
   with syndrome image `TauCeti.singleParityCheckCode`, minimum distance `L`, and self-duality
   via coordinate negation.
4. **Extended local spaces and global tensor product** (`LocalSpace`, `extDiff`, `GlobalSpace`):
   local total space `V i = C₁ i × C₀ i` with extended boundary operator `extDiff` satisfying
   `extDiff² = 0` and block-matrix form `fromBlocks 0 0 M_δ 0`, and global tensor product
   `GlobalSpace = ⨂[ZMod 2] i, V i` decomposed into sector submodules `sectorSubmodule S` and
   graded chain groups `tpChainGroup k`.

## Main declarations

* `Papers.arxiv_2601_22363.ClassicalCode` and `Papers.arxiv_2601_22363.ClassicalCode.Decomp`.
* `Papers.arxiv_2601_22363.BinaryCSSComplex`, `toCSSCode`, `homology1`,
  `finrank_homology1_eq_logicalDim`.
* `Papers.arxiv_2601_22363.rep1DCode`, `ker_rep1DCode_eq_repetitionCode`,
  `range_rep1DCode_eq_singleParityCheckCode`, `hammingMinDist_rep1DCode`,
  `finrank_ker_rep1DCode`.
* `Papers.arxiv_2601_22363.LocalSpace`, `extDiff`, `extDiff_comp_extDiff`, `GlobalSpace`,
  `globalBasis`, `sectorSubmodule`, `tpChainGroup`, `finrank_tpChainGroup`.

## Source correspondence

* `QBP20260129.tex:195-197, 207-210`: notations, `C^{1D}`, and graded chain groups `C_k^{TP}`.
* `QBP20260129.tex:1191-1197` (End Matter): length-2 and length-3 chain complexes.
* `QBP20260129.tex:1274-1292` (SM §S2): `V^i = C_1^i ⊕ C_0^i`, block matrix `δ^i_ext`, and
  `V = ⨂_j V^j`.
-/

public section

namespace Papers.arxiv_2601_22363

open Finset Matrix Module PiTensorProduct QuantumCoding
open scoped TensorProduct

/-! ### 1. Classical Linear Codes as Length-2 Binary Chain Complexes -/

/-- A classical binary linear code represented as a length-2 chain complex `C₁ →ₗ[ZMod 2] C₀`
with bit space `Bit → ZMod 2` and check space `Check → ZMod 2`. -/
@[ext]
structure ClassicalCode (Bit Check : Type*) where
  /-- Boundary operator mapping bit vectors to check vectors. -/
  δ : (Bit → ZMod 2) →ₗ[ZMod 2] (Check → ZMod 2)

namespace ClassicalCode

section Basic

variable {Bit Check : Type*}

/-- Construct a `ClassicalCode` from a parity-check matrix `H : Matrix Check Bit (ZMod 2)`. -/
def ofMatrix [Fintype Bit] (H : Matrix Check Bit (ZMod 2)) : ClassicalCode Bit Check where
  δ := H.mulVecLin

/-- Definitional unfolding of `ClassicalCode.ofMatrix`. -/
theorem ofMatrix_def [Fintype Bit] (H : Matrix Check Bit (ZMod 2)) :
    ofMatrix H = ⟨H.mulVecLin⟩ := (rfl)

/-- Evaluation of `(ofMatrix H).δ` on a bit vector. -/
@[simp, grind =]
theorem ofMatrix_δ_apply [Fintype Bit] (H : Matrix Check Bit (ZMod 2)) (x : Bit → ZMod 2) :
    (ofMatrix H).δ x = H *ᵥ x := (rfl)

/-- The classical code subspace `ker δ` inside `Bit → ZMod 2`. -/
noncomputable def codeSubspace (C : ClassicalCode Bit Check) :
    TauCeti.LinearCode (ZMod 2) Bit :=
  LinearMap.ker C.δ

/-- Definitional unfolding of `ClassicalCode.codeSubspace`. -/
theorem codeSubspace_def (C : ClassicalCode Bit Check) :
    C.codeSubspace = LinearMap.ker C.δ := (rfl)

/-- Membership in `C.codeSubspace` is `C.δ x = 0`. -/
@[simp, grind =]
theorem mem_codeSubspace_iff (C : ClassicalCode Bit Check) (x : Bit → ZMod 2) :
    x ∈ C.codeSubspace ↔ C.δ x = 0 :=
  LinearMap.mem_ker

/-- The syndrome image `range δ` inside `Check → ZMod 2`. -/
noncomputable def syndromeImage (C : ClassicalCode Bit Check) :
    Submodule (ZMod 2) (Check → ZMod 2) :=
  LinearMap.range C.δ

/-- Definitional unfolding of `ClassicalCode.syndromeImage`. -/
theorem syndromeImage_def (C : ClassicalCode Bit Check) :
    C.syndromeImage = LinearMap.range C.δ := (rfl)

/-- Parity-check matrix representation of `C.δ` in the standard bases of `Bit` and `Check`. -/
def parityMatrix [DecidableEq Bit] (C : ClassicalCode Bit Check) :
    Matrix Check Bit (ZMod 2) :=
  Matrix.of fun c b ↦ C.δ (Pi.single b 1) c

/-- Definitional unfolding of `ClassicalCode.parityMatrix`. -/
theorem parityMatrix_def [DecidableEq Bit] (C : ClassicalCode Bit Check) :
    C.parityMatrix = Matrix.of fun c b ↦ C.δ (Pi.single b 1) c := (rfl)

/-- Entrywise evaluation of `C.parityMatrix`. -/
@[simp, grind =]
theorem parityMatrix_apply [DecidableEq Bit] (C : ClassicalCode Bit Check)
    (c : Check) (b : Bit) :
    C.parityMatrix c b = C.δ (Pi.single b 1) c := (rfl)

/-- Multiplying `C.parityMatrix` by a bit vector recovers `C.δ`. -/
@[simp]
theorem parityMatrix_mulVec [Fintype Bit] [DecidableEq Bit] (C : ClassicalCode Bit Check)
    (x : Bit → ZMod 2) :
    C.parityMatrix *ᵥ x = C.δ x := by
  have hx : x = ∑ b : Bit, x b • Pi.single b (1 : ZMod 2) := by
    ext b'
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  ext c
  rw [Matrix.mulVec_apply, dotProduct]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.row_apply, parityMatrix_apply, mul_comm]

/-- For a matrix-defined code, `parityMatrix` recovers the matrix. -/
@[simp]
theorem parityMatrix_ofMatrix [Fintype Bit] [DecidableEq Bit]
    (H : Matrix Check Bit (ZMod 2)) :
    (ofMatrix H).parityMatrix = H := by
  ext c b
  simp [Matrix.mulVec_single]

/-- For a matrix-defined code, `codeSubspace` equals `H.checkedBy`. -/
theorem codeSubspace_ofMatrix [Fintype Bit] (H : Matrix Check Bit (ZMod 2)) :
    (ofMatrix H).codeSubspace = H.checkedBy := by
  ext x
  simp [Matrix.mem_checkedBy_iff]

/-- The transpose dual code `C.dual : ClassicalCode Check Bit` with boundary matrix
`(parityMatrix)ᵀ`. Defined without needing `DecidableEq Check`. -/
def dual [Fintype Check] [DecidableEq Bit] (C : ClassicalCode Bit Check) :
    ClassicalCode Check Bit where
  δ := (C.parityMatrixᵀ).mulVecLin

/-- Definitional unfolding of `ClassicalCode.dual`. -/
theorem dual_def [Fintype Check] [DecidableEq Bit] (C : ClassicalCode Bit Check) :
    C.dual = ⟨(C.parityMatrixᵀ).mulVecLin⟩ := (rfl)

/-- Entrywise evaluation of `C.dual.δ`. -/
@[simp, grind =]
theorem dual_δ_apply [Fintype Check] [DecidableEq Bit]
    (C : ClassicalCode Bit Check) (y : Check → ZMod 2) (b : Bit) :
    C.dual.δ y b = ∑ c : Check, C.δ (Pi.single b 1) c * y c := by
  rw [dual_def]
  change (C.parityMatrixᵀ *ᵥ y) b = _
  rw [Matrix.mulVec_transpose, Matrix.vecMul_eq_sum]
  simp [Finset.sum_apply, mul_comm]

/-- Matrix of the dual code is the transpose of the original parity-check matrix. -/
@[simp]
theorem parityMatrix_dual [Fintype Check] [DecidableEq Bit] [DecidableEq Check]
    (C : ClassicalCode Bit Check) :
    C.dual.parityMatrix = C.parityMatrixᵀ := by
  ext b c
  simp [dual_δ_apply, Pi.single_apply, mul_ite]

/-- Double dual recovers `C`. -/
@[simp]
theorem dual_dual [Fintype Bit] [Fintype Check] [DecidableEq Bit] [DecidableEq Check]
    (C : ClassicalCode Bit Check) :
    C.dual.dual = C := by
  refine ClassicalCode.ext (LinearMap.ext fun x ↦ ?_)
  change C.dual.parityMatrixᵀ *ᵥ x = C.δ x
  rw [parityMatrix_dual, Matrix.transpose_transpose, parityMatrix_mulVec]

end Basic

/-! ### 2. Complementary Decomposition of a Classical Binary Code -/

/-- A direct-sum decomposition of `C : ClassicalCode Bit Check` into its kernel `U = ker δ`,
a complement `W` isomorphic via `δ` to `R = range δ`, and a cokernel complement `Q` of `R`. -/
structure Decomp {Bit Check : Type*} (C : ClassicalCode Bit Check) where
  /-- Complement of `C.codeSubspace` in `Bit → ZMod 2`. -/
  W : Submodule (ZMod 2) (Bit → ZMod 2)
  /-- Complement property `IsCompl C.codeSubspace W`. -/
  isCompl_W : IsCompl C.codeSubspace W
  /-- Complement of `C.syndromeImage` in `Check → ZMod 2`. -/
  Q : Submodule (ZMod 2) (Check → ZMod 2)
  /-- Complement property `IsCompl C.syndromeImage Q`. -/
  isCompl_Q : IsCompl C.syndromeImage Q

namespace Decomp

variable {Bit Check : Type*} {C : ClassicalCode Bit Check}

/-- Every `ClassicalCode` admits a complementary decomposition `Decomp C`. -/
noncomputable def ofCode (C : ClassicalCode Bit Check) : Decomp C := by
  classical
  exact
    { W := Classical.choose (Submodule.exists_isCompl C.codeSubspace)
      isCompl_W := Classical.choose_spec (Submodule.exists_isCompl C.codeSubspace)
      Q := Classical.choose (Submodule.exists_isCompl C.syndromeImage)
      isCompl_Q := Classical.choose_spec (Submodule.exists_isCompl C.syndromeImage) }

/-- Linear isomorphism from the complement `D.W` onto `C.syndromeImage` induced by `C.δ`. -/
noncomputable def isoRange (D : Decomp C) : D.W ≃ₗ[ZMod 2] C.syndromeImage := by
  refine LinearEquiv.ofBijective
    ((C.δ.domRestrict D.W).codRestrict C.syndromeImage fun x ↦ ⟨x.1, rfl⟩) ⟨?_, ?_⟩
  · intro x y hxy
    have hdiff : x.1 - y.1 ∈ C.codeSubspace := by
      rw [mem_codeSubspace_iff, map_sub, sub_eq_zero]
      exact congrArg Subtype.val hxy
    have hW : x.1 - y.1 ∈ D.W := D.W.sub_mem x.2 y.2
    have hzero : x.1 - y.1 = 0 :=
      (Submodule.disjoint_def.mp D.isCompl_W.disjoint) (x.1 - y.1) hdiff hW
    exact Subtype.ext (sub_eq_zero.mp hzero)
  · rintro ⟨_, ⟨b, rfl⟩⟩
    have hb : b ∈ C.codeSubspace ⊔ D.W := by
      rw [D.isCompl_W.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨u, hu, w, hw, hsum⟩ := Submodule.mem_sup.mp hb
    refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
    change C.δ w = C.δ b
    rw [← hsum, map_add, (mem_codeSubspace_iff C u).mp hu, zero_add]

/-- Action of `D.isoRange` on `w : D.W` is `C.δ w`. -/
@[simp]
theorem isoRange_apply (D : Decomp C) (w : D.W) :
    (D.isoRange w : Check → ZMod 2) = C.δ w := (rfl)

/-- Applying `C.δ` to `(D.isoRange.symm r : Bit → ZMod 2)` recovers `(r : Check → ZMod 2)`. -/
@[simp]
theorem δ_isoRange_symm (D : Decomp C) (r : C.syndromeImage) :
    C.δ (D.isoRange.symm r : Bit → ZMod 2) = r := by
  have h := congrArg Subtype.val (D.isoRange.apply_symm_apply r)
  rw [isoRange_apply] at h
  exact h

end Decomp

end ClassicalCode

/-! ### 3. Length-3 Binary CSS Complexes and `QuantumCoding.CSSCode` Bridge -/

/-- A length-3 chain complex `C₂ →ₗ[ZMod 2] C₁ →ₗ[ZMod 2] C₀` satisfying `d1 ∘ₗ d2 = 0`,
representing a quantum CSS code. -/
@[ext]
structure BinaryCSSComplex (ZCheck Qubit XCheck : Type*) where
  /-- Second boundary map `∂₂ : C₂ → C₁` mapping each `Z`-check to its qubit support. -/
  d2 : (ZCheck → ZMod 2) →ₗ[ZMod 2] (Qubit → ZMod 2)
  /-- First boundary map `∂₁ : C₁ → C₀` mapping each qubit vector to its `X`-syndrome. -/
  d1 : (Qubit → ZMod 2) →ₗ[ZMod 2] (XCheck → ZMod 2)
  /-- Chain complex condition `∂₁ ∘ ∂₂ = 0`. -/
  chain_cond : d1.comp d2 = 0

namespace BinaryCSSComplex

section Bridge

variable {ZCheck Qubit XCheck : Type*}

/-- Parity-check matrix representation of a linear map `(A → ZMod 2) →ₗ[ZMod 2] (B → ZMod 2)`. -/
def linToMatrix {A B : Type*} [DecidableEq A]
    (f : (A → ZMod 2) →ₗ[ZMod 2] (B → ZMod 2)) : Matrix B A (ZMod 2) :=
  Matrix.of fun b a ↦ f (Pi.single a 1) b

/-- Definitional unfolding of `linToMatrix`. -/
theorem linToMatrix_def {A B : Type*} [DecidableEq A]
    (f : (A → ZMod 2) →ₗ[ZMod 2] (B → ZMod 2)) :
    linToMatrix f = Matrix.of fun b a ↦ f (Pi.single a 1) b := (rfl)

/-- Entrywise evaluation of `linToMatrix`. -/
@[simp, grind =]
theorem linToMatrix_apply {A B : Type*} [DecidableEq A]
    (f : (A → ZMod 2) →ₗ[ZMod 2] (B → ZMod 2)) (b : B) (a : A) :
    linToMatrix f b a = f (Pi.single a 1) b := (rfl)

/-- Matrix-vector multiplication by `linToMatrix f` recovers `f`. -/
@[simp]
theorem linToMatrix_mulVec {A B : Type*} [Fintype A] [DecidableEq A]
    (f : (A → ZMod 2) →ₗ[ZMod 2] (B → ZMod 2)) (x : A → ZMod 2) :
    linToMatrix f *ᵥ x = f x := by
  have hx : x = ∑ a : A, x a • Pi.single a (1 : ZMod 2) := by
    ext a'
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  ext b
  rw [Matrix.mulVec_apply, dotProduct]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.row_apply, linToMatrix_apply, mul_comm]

/-- Left vector-matrix multiplication `y ᵥ* (linToMatrix f)ᵀ` evaluates `f y`. -/
@[simp]
theorem vecMul_linToMatrix_transpose {A B : Type*} [Fintype A] [DecidableEq A]
    (f : (A → ZMod 2) →ₗ[ZMod 2] (B → ZMod 2)) (y : A → ZMod 2) :
    y ᵥ* (linToMatrix f)ᵀ = f y := by
  rw [Matrix.vecMul_transpose, linToMatrix_mulVec]

/-- Matrix multiplication of `linToMatrix g` and `linToMatrix f` represents `g ∘ₗ f`. -/
theorem linToMatrix_mul {A B C : Type*} [DecidableEq A] [Fintype B] [DecidableEq B]
    (g : (B → ZMod 2) →ₗ[ZMod 2] (C → ZMod 2))
    (f : (A → ZMod 2) →ₗ[ZMod 2] (B → ZMod 2)) :
    linToMatrix g * linToMatrix f = linToMatrix (g.comp f) := by
  ext c a
  rw [Matrix.mul_apply, linToMatrix_apply, LinearMap.comp_apply, ← linToMatrix_mulVec,
    Matrix.mulVec_apply, dotProduct]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.row_apply, linToMatrix_apply, linToMatrix_apply, mul_comm]

/-- Convert a `BinaryCSSComplex ZCheck Qubit XCheck` to `QuantumCoding.CSSCode Qubit XCheck ZCheck`
with `hX = linToMatrix K.d1` and `hZ = (linToMatrix K.d2)ᵀ`. -/
def toCSSCode [DecidableEq Qubit] [DecidableEq ZCheck]
    (K : BinaryCSSComplex ZCheck Qubit XCheck) :
    CSSCode Qubit XCheck ZCheck where
  hX := linToMatrix K.d1
  hZ := (linToMatrix K.d2)ᵀ

/-- Definitional unfolding of `BinaryCSSComplex.toCSSCode`. -/
theorem toCSSCode_def [DecidableEq Qubit] [DecidableEq ZCheck]
    (K : BinaryCSSComplex ZCheck Qubit XCheck) :
    K.toCSSCode = ⟨linToMatrix K.d1, (linToMatrix K.d2)ᵀ⟩ := (rfl)

/-- Every `BinaryCSSComplex` yields a commuting `QuantumCoding.CSSCode` via `d1 ∘ₗ d2 = 0`. -/
theorem toCSSCode_commutes [Fintype Qubit] [DecidableEq Qubit] [DecidableEq ZCheck]
    (K : BinaryCSSComplex ZCheck Qubit XCheck) :
    K.toCSSCode.Commutes := by
  rw [CSSCode.commutes_iff, toCSSCode_def, Matrix.transpose_transpose, linToMatrix_mul,
    K.chain_cond]
  ext c a
  simp

/-- The `Z`-normalizer code of `K.toCSSCode` equals `LinearMap.ker K.d1`. -/
@[simp]
theorem toCSSCode_zNormalizerCode [Fintype Qubit] [DecidableEq Qubit] [DecidableEq ZCheck]
    (K : BinaryCSSComplex ZCheck Qubit XCheck) :
    K.toCSSCode.zNormalizerCode = LinearMap.ker K.d1 := by
  ext x
  simp [toCSSCode_def]

/-- The `Z`-stabilizer code of `K.toCSSCode` equals `LinearMap.range K.d2`. -/
@[simp]
theorem toCSSCode_zStabilizerCode [DecidableEq Qubit] [Fintype ZCheck] [DecidableEq ZCheck]
    (K : BinaryCSSComplex ZCheck Qubit XCheck) :
    K.toCSSCode.zStabilizerCode = LinearMap.range K.d2 := by
  ext x
  simp only [CSSCode.mem_zStabilizerCode_iff, toCSSCode_def, LinearMap.mem_range]
  simp

/-- First homology group `H₁(K) = ker ∂₁ / im ∂₂` of a `BinaryCSSComplex`. -/
noncomputable abbrev homology1 (K : BinaryCSSComplex ZCheck Qubit XCheck) : Type _ :=
  LinearMap.ker K.d1 ⧸ (LinearMap.range K.d2).comap (LinearMap.ker K.d1).subtype

/-- The logical qubit count of `K.toCSSCode` equals `Module.finrank (ZMod 2) K.homology1`. -/
theorem finrank_homology1_eq_logicalDim [Fintype Qubit] [DecidableEq Qubit]
    [Finite ZCheck] [DecidableEq ZCheck] (K : BinaryCSSComplex ZCheck Qubit XCheck) :
    Module.finrank (ZMod 2) K.homology1 = K.toCSSCode.logicalDim := by
  let _instZ : Fintype ZCheck := Fintype.ofFinite ZCheck
  rw [K.toCSSCode_commutes.logicalDim_eq_finrank_quotient, K.toCSSCode_zNormalizerCode,
    K.toCSSCode_zStabilizerCode]

/-- Construct a `BinaryCSSComplex` from any commuting `QuantumCoding.CSSCode`. -/
def ofCSSCode [Fintype Qubit] [Fintype ZCheck]
    (C : CSSCode Qubit XCheck ZCheck) (hC : C.Commutes) :
    BinaryCSSComplex ZCheck Qubit XCheck where
  d2 := C.hZᵀ.mulVecLin
  d1 := C.hX.mulVecLin
  chain_cond := by
    refine LinearMap.ext fun x ↦ ?_
    have hmul : C.hX * C.hZᵀ = 0 := hC
    rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, hmul, Matrix.zero_mulVec, LinearMap.zero_apply]

end Bridge

end BinaryCSSComplex

/-! ### 4. The 1D Periodic Repetition Code `C^{1D}(L)` -/

section Rep1D

/-- The 1D periodic repetition code `C^{1D}(L)` of length `L` (`[NeZero L]`): `L` bits on
`Fin L`, `L` checks on `Fin L`, and boundary map `(δ b) v = b v + b (v - 1)`. -/
def rep1DCode (L : ℕ) [NeZero L] : ClassicalCode (Fin L) (Fin L) where
  δ :=
    { toFun := fun b v ↦ b v + b (v - 1)
      map_add' := fun b₁ b₂ ↦ by ext v; simp; ring
      map_smul' := fun r b ↦ by ext v; simp; ring }

/-- Evaluation of `(rep1DCode L).δ` at vertex `v`. -/
@[simp, grind =]
theorem rep1DCode_δ_apply (L : ℕ) [NeZero L] (b : Fin L → ZMod 2) (v : Fin L) :
    (rep1DCode L).δ b v = b v + b (v - 1) := (rfl)

/-- Boundary of a basis bit `Pi.single x 1` in `rep1DCode L`. -/
theorem rep1DCode_δ_single (L : ℕ) [NeZero L] (x v : Fin L) :
    (rep1DCode L).δ (Pi.single x 1) v =
      (if v = x then (1 : ZMod 2) else 0) + (if v = x + 1 then 1 else 0) := by
  have hv : x = v - 1 ↔ v = x + 1 := by rw [eq_comm, sub_eq_iff_eq_add]
  simp [Pi.single_apply, eq_comm, hv]

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  have hneg : -b = b := by fin_cases b <;> rfl
  rw [add_eq_zero_iff_eq_neg, hneg]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma fin_pred_eq_mk {L k : ℕ} [NeZero L] (hk : k + 1 < L) :
    (⟨k + 1, hk⟩ : Fin L) - 1 = ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  refine sub_eq_of_eq_add ?_
  ext
  simp [Fin.val_add, Nat.mod_eq_of_lt hk]

private lemma fin_zero_sub_one_val (L : ℕ) [NeZero L] :
    (0 - 1 : Fin L).1 = L - 1 := by
  have hpos : 0 < L := NeZero.pos L
  have h : (0 - 1 : Fin L) = ⟨L - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
    refine sub_eq_of_eq_add ?_
    ext
    simp [Fin.val_add, Nat.sub_add_cancel hpos]
  rw [h]

private lemma fin_pos_sub_one_val {L : ℕ} [NeZero L] {v : Fin L} (hv : 0 < v.1) :
    (v - 1 : Fin L).1 = v.1 - 1 := by
  have h : v - 1 = ⟨v.1 - 1, by omega⟩ := by
    refine sub_eq_of_eq_add ?_
    ext
    simp [Fin.val_add, Nat.sub_add_cancel hv, Nat.mod_eq_of_lt v.2]
  rw [h]

/-- The code subspace of `rep1DCode L` equals `TauCeti.repetitionCode (ZMod 2) (Fin L)`. -/
theorem ker_rep1DCode_eq_repetitionCode (L : ℕ) [NeZero L] :
    (rep1DCode L).codeSubspace = TauCeti.repetitionCode (ZMod 2) (Fin L) := by
  ext b
  rw [ClassicalCode.mem_codeSubspace_iff, TauCeti.mem_repetitionCode]
  constructor
  · intro hb
    refine ⟨b 0, ?_⟩
    ext ⟨k, hk⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < L := Nat.lt_of_succ_lt hk
      have hsub := fin_pred_eq_mk hk
      have h0 := congrFun hb ⟨k + 1, hk⟩
      dsimp only [Pi.zero_apply] at h0
      rw [rep1DCode_δ_apply, hsub, zmod2_add_eq_zero_iff] at h0
      simpa using (ih hk').trans h0.symm
  · rintro ⟨a, rfl⟩
    ext v
    simp [zmod2_add_self]

/-- The syndrome image of `rep1DCode L` equals `TauCeti.singleParityCheckCode (ZMod 2) (Fin L)`. -/
theorem range_rep1DCode_eq_singleParityCheckCode (L : ℕ) [NeZero L] :
    (rep1DCode L).syndromeImage = TauCeti.singleParityCheckCode (ZMod 2) (Fin L) := by
  classical
  ext c
  rw [ClassicalCode.syndromeImage_def, LinearMap.mem_range, TauCeti.mem_singleParityCheckCode]
  constructor
  · rintro ⟨b, rfl⟩
    simp only [rep1DCode_δ_apply, Finset.sum_add_distrib]
    have hshift : ∑ v : Fin L, b (v - 1) = ∑ v : Fin L, b v :=
      Equiv.sum_comp (Equiv.subRight (1 : Fin L)) b
    rw [hshift, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  · intro hsum
    let b : Fin L → ZMod 2 := fun j ↦ ∑ i : Fin L, if i.1 ≤ j.1 then c i else 0
    refine ⟨b, ?_⟩
    ext v
    rw [rep1DCode_δ_apply]
    rcases eq_or_ne v 0 with rfl | hv0
    · have hb0 : b 0 = c 0 := by
        dsimp only [b]
        refine Finset.sum_eq_single 0 ?_ ?_
        · intro i _ hi0
          have hnle : ¬ i.1 ≤ (0 : Fin L).1 := fun h ↦
            hi0 (Fin.ext (Nat.le_zero.mp h))
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hnle
        · intro hmem
          exact absurd (Finset.mem_univ 0) hmem
      have hbm1 : b (0 - 1) = ∑ i : Fin L, c i := by
        dsimp only [b]
        rw [fin_zero_sub_one_val]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : i.1 ≤ L - 1 := Nat.le_pred_of_lt i.2
        simp [hi]
      rw [hb0, hbm1, hsum, add_zero]
    · have hvpos : 0 < v.1 := Nat.pos_of_ne_zero fun h ↦ hv0 (Fin.ext h)
      have hpred := fin_pos_sub_one_val hvpos
      dsimp only [b]
      rw [hpred]
      have hsplit : ∀ i : Fin L,
          (if i.1 ≤ v.1 then c i else 0) + (if i.1 ≤ v.1 - 1 then c i else 0) =
            if i = v then c i else 0 := by
        intro i
        by_cases hiv : i = v
        · subst hiv
          have hnle : ¬ i.1 ≤ i.1 - 1 := by omega
          simp [hnle]
        · have hne : i.1 ≠ v.1 := fun h ↦ hiv (Fin.ext h)
          by_cases hle : i.1 ≤ v.1 - 1
          · have hle2 : i.1 ≤ v.1 := by omega
            simp [hle, hle2, hiv, zmod2_add_self]
          · have hnle2 : ¬ i.1 ≤ v.1 := by omega
            simp [hle, hnle2, hiv]
      rw [← Finset.sum_add_distrib]
      simp_rw [hsplit]
      simp

/-- The 1D periodic repetition code `rep1DCode L` encodes `k = 1` classical bit. -/
theorem finrank_ker_rep1DCode (L : ℕ) [NeZero L] :
    Module.finrank (ZMod 2) (rep1DCode L).codeSubspace = 1 := by
  have hcard : Nat.card (rep1DCode L).codeSubspace = 2 ^ 1 := by
    rw [ker_rep1DCode_eq_repetitionCode, TauCeti.natCard_repetitionCode]
    simp
  have hfin : Nat.card (rep1DCode L).codeSubspace =
      Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) (rep1DCode L).codeSubspace :=
    Module.natCard_eq_pow_finrank (K := ZMod 2)
  rw [Nat.card_zmod] at hfin
  rw [hfin] at hcard
  exact Nat.pow_right_injective (by decide : 1 < 2) hcard

/-- The 1D periodic repetition code `rep1DCode L` has minimum Hamming distance `d = L`. -/
theorem hammingMinDist_rep1DCode (L : ℕ) [NeZero L] :
    Set.hammingMinDist ((rep1DCode L).codeSubspace : Set (Fin L → ZMod 2)) = L := by
  rw [ker_rep1DCode_eq_repetitionCode, TauCeti.hammingMinDist_repetitionCode, Fintype.card_fin]

/-- The syndrome image of `rep1DCode L` has dimension `L - 1`. -/
theorem finrank_range_rep1DCode (L : ℕ) [NeZero L] :
    Module.finrank (ZMod 2) (rep1DCode L).syndromeImage = L - 1 := by
  have hcard : Nat.card (rep1DCode L).syndromeImage = 2 ^ (L - 1) := by
    rw [range_rep1DCode_eq_singleParityCheckCode, TauCeti.natCard_singleParityCheckCode]
    simp
  have hfin : Nat.card (rep1DCode L).syndromeImage =
      Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) (rep1DCode L).syndromeImage :=
    Module.natCard_eq_pow_finrank (K := ZMod 2)
  rw [Nat.card_zmod] at hfin
  rw [hfin] at hcard
  exact Nat.pow_right_injective (by decide : 1 < 2) hcard

/-- Negating `Fin L` coordinates intertwines `(rep1DCode L).dual.δ` with `(rep1DCode L).δ`,
witnessing self-duality of the 1D periodic repetition complex. -/
theorem rep1DCode_dual_intertwine (L : ℕ) [NeZero L] (y : Fin L → ZMod 2) (b : Fin L) :
    (rep1DCode L).dual.δ y b = (rep1DCode L).δ (fun i ↦ y (-i)) (-b) := by
  rw [ClassicalCode.dual_δ_apply, rep1DCode_δ_apply]
  have h : ∀ c : Fin L, (rep1DCode L).δ (Pi.single b 1) c * y c =
      (if c = b then y c else 0) + (if c = b + 1 then y c else 0) := by
    intro c
    rw [rep1DCode_δ_single, add_mul, ite_mul, one_mul, zero_mul, ite_mul, one_mul, zero_mul]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, neg_neg]
  rw [show -(-b - 1) = b + 1 by abel]

end Rep1D

/-! ### 5. Extended Local Boundary Operators and Global Tensor Product Space -/

section ExtendedAndGlobal

/-- Total local vector space `V = (Bit → ZMod 2) × (Check → ZMod 2)` (direct sum `C₁ ⊕ C₀`). -/
abbrev LocalSpace (Bit Check : Type*) :=
  (Bit → ZMod 2) × (Check → ZMod 2)

/-- Standard basis of `LocalSpace Bit Check` indexed by `Bit ⊕ Check`. -/
noncomputable def localSpaceBasis (Bit Check : Type*) [Finite Bit] [Finite Check] :
    Basis (Bit ⊕ Check) (ZMod 2) (LocalSpace Bit Check) :=
  (Pi.basisFun (ZMod 2) Bit).prod (Pi.basisFun (ZMod 2) Check)

/-- Evaluation of `localSpaceBasis` on a bit basis element `.inl b`. -/
@[simp]
theorem localSpaceBasis_inl (Bit Check : Type*) [Finite Bit] [Finite Check]
    [DecidableEq Bit] (b : Bit) :
    localSpaceBasis Bit Check (.inl b) = (Pi.single b 1, 0) := by
  simp [localSpaceBasis]

/-- Evaluation of `localSpaceBasis` on a check basis element `.inr c`. -/
@[simp]
theorem localSpaceBasis_inr (Bit Check : Type*) [Finite Bit] [Finite Check]
    [DecidableEq Check] (c : Check) :
    localSpaceBasis Bit Check (.inr c) = (0, Pi.single c 1) := by
  simp [localSpaceBasis]

/-- Coordinate evaluation of `localSpaceBasis` on `(b, c)`. -/
@[simp]
theorem localSpaceBasis_repr_apply (Bit Check : Type*) [Finite Bit] [Finite Check]
    (b : Bit → ZMod 2) (c : Check → ZMod 2) (s : Bit ⊕ Check) :
    (localSpaceBasis Bit Check).repr (b, c) s = s.elim b c := by
  classical
  let _ := Fintype.ofFinite Bit
  let _ := Fintype.ofFinite Check
  have heq : (b, c) = (∑ x : Bit, b x • localSpaceBasis Bit Check (.inl x)) +
      ∑ y : Check, c y • localSpaceBasis Bit Check (.inr y) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have hcoord (t : Bit ⊕ Check) :
      (localSpaceBasis Bit Check).repr (localSpaceBasis Bit Check t) s =
        if t = s then 1 else 0 := by
    rw [Basis.repr_self, Finsupp.single_apply, eq_comm]
  rw [← Module.Basis.coord_apply, heq, map_add, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, hcoord]
  cases s <;> simp

/-- Extended boundary operator `δ_ext : V →ₗ[ZMod 2] V` sending `(b, c) ↦ (0, δ b)`. -/
def extDiff {Bit Check : Type*} (C : ClassicalCode Bit Check) :
    LocalSpace Bit Check →ₗ[ZMod 2] LocalSpace Bit Check where
  toFun v := (0, C.δ v.1)
  map_add' u v := by simp
  map_smul' r v := by simp

/-- Definitional unfolding of `extDiff`. -/
theorem extDiff_def {Bit Check : Type*} (C : ClassicalCode Bit Check) (v : LocalSpace Bit Check) :
    extDiff C v = (0, C.δ v.1) := (rfl)

/-- Evaluation of `extDiff` on `(b, c)`. -/
@[simp, grind =]
theorem extDiff_apply {Bit Check : Type*} (C : ClassicalCode Bit Check)
    (b : Bit → ZMod 2) (c : Check → ZMod 2) :
    extDiff C (b, c) = (0, C.δ b) := (rfl)

/-- `extDiff C` annihilates any check vector `(0, c)`. -/
theorem extDiff_check {Bit Check : Type*} (C : ClassicalCode Bit Check) (c : Check → ZMod 2) :
    extDiff C (0, c) = 0 := by
  simp

/-- The extended boundary operator satisfies `(δ_ext)² = 0`. -/
@[simp]
theorem extDiff_comp_extDiff {Bit Check : Type*} (C : ClassicalCode Bit Check) :
    (extDiff C).comp (extDiff C) = 0 := by
  ext v <;> simp

/-- Pointwise form of `(δ_ext)² = 0`. -/
@[simp]
theorem extDiff_extDiff {Bit Check : Type*} (C : ClassicalCode Bit Check)
    (v : LocalSpace Bit Check) :
    extDiff C (extDiff C v) = 0 :=
  LinearMap.congr_fun (extDiff_comp_extDiff C) v

/-- Block-matrix representation of `extDiff C` in `localSpaceBasis` is
`Matrix.fromBlocks 0 0 C.parityMatrix 0` (SM Eq. (S2)). -/
theorem extDiff_matrix_eq_fromBlocks {Bit Check : Type*} [Fintype Bit] [Fintype Check]
    [DecidableEq Bit] [DecidableEq Check] (C : ClassicalCode Bit Check) :
    LinearMap.toMatrix (localSpaceBasis Bit Check) (localSpaceBasis Bit Check) (extDiff C) =
      Matrix.fromBlocks 0 0 C.parityMatrix 0 := by
  ext (b | c) (b' | c') <;>
    simp [LinearMap.toMatrix_apply, localSpaceBasis]

/-- Global tensor product space `V = ⨂[ZMod 2] i : Fin p, LocalSpace (Bit i) (Check i)`. -/
abbrev GlobalSpace {p : ℕ} (Bit Check : Fin p → Type*) :=
  ⨂[ZMod 2] i : Fin p, LocalSpace (Bit i) (Check i)

section GlobalBasis

variable {p : ℕ} {Bit Check : Fin p → Type*}

/-- Canonical product basis of `GlobalSpace Bit Check` indexed by `Π i, Bit i ⊕ Check i`. -/
noncomputable def globalBasis [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] :
    Basis (Π i : Fin p, Bit i ⊕ Check i) (ZMod 2) (GlobalSpace Bit Check) :=
  Basis.piTensorProduct fun i ↦ localSpaceBasis (Bit i) (Check i)

/-- Definitional unfolding of `globalBasis`. -/
theorem globalBasis_def [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] :
    globalBasis (Bit := Bit) (Check := Check) =
      Basis.piTensorProduct fun i ↦ localSpaceBasis (Bit i) (Check i) :=
  (rfl)

/-- Evaluation of `globalBasis` at `x`. -/
@[simp]
theorem globalBasis_apply [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (x : Π i : Fin p, Bit i ⊕ Check i) :
    globalBasis (Bit := Bit) (Check := Check) x =
      ⨂ₜ[ZMod 2] i, localSpaceBasis (Bit i) (Check i) (x i) :=
  Basis.piTensorProduct_apply _ x

/-- Coordinate representation of a pure tensor in `globalBasis`. -/
@[simp]
theorem globalBasis_repr_tprod [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (v : Π i : Fin p, LocalSpace (Bit i) (Check i)) (y : Π i : Fin p, Bit i ⊕ Check i) :
    (globalBasis (Bit := Bit) (Check := Check)).repr (⨂ₜ[ZMod 2] i, v i) y =
      ∏ i : Fin p, (localSpaceBasis (Bit i) (Check i)).repr (v i) (y i) := by
  rw [globalBasis_def, Basis.piTensorProduct_repr_tprod_apply]

/-- The set of coordinates of `x : Π i, Bit i ⊕ Check i` that lie in the bit factor `Bit i`. -/
def bitSupport (x : Π i : Fin p, Bit i ⊕ Check i) : Finset (Fin p) :=
  Finset.univ.filter fun i ↦ (x i).isLeft

/-- Definitional unfolding of `bitSupport`. -/
theorem bitSupport_def (x : Π i : Fin p, Bit i ⊕ Check i) :
    bitSupport x = Finset.univ.filter fun i ↦ (x i).isLeft := (rfl)

/-- Membership in `bitSupport x`. -/
@[simp, grind =]
theorem mem_bitSupport_iff (x : Π i : Fin p, Bit i ⊕ Check i) (i : Fin p) :
    i ∈ bitSupport x ↔ ∃ b : Bit i, x i = .inl b := by
  simp only [bitSupport_def, Finset.mem_filter, Finset.mem_univ, true_and]
  cases x i with
  | inl b => exact ⟨fun _ ↦ ⟨b, rfl⟩, fun _ ↦ rfl⟩
  | inr c => simp

/-- Sector submodule `⊗_{i∈S} C₁^i ⊗ ⊗_{j∉S} C₀^j` spanned by basis tensors with
`bitSupport x = S`. -/
noncomputable def sectorSubmodule (Bit Check : Fin p → Type*)
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] (S : Finset (Fin p)) :
    Submodule (ZMod 2) (GlobalSpace Bit Check) :=
  Submodule.span (ZMod 2)
    (Set.range fun x : {x : Π i : Fin p, Bit i ⊕ Check i // bitSupport x = S} ↦
      globalBasis (Bit := Bit) (Check := Check) x.1)

/-- Definitional unfolding of `sectorSubmodule`. -/
theorem sectorSubmodule_def (Bit Check : Fin p → Type*)
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] (S : Finset (Fin p)) :
    sectorSubmodule Bit Check S =
      Submodule.span (ZMod 2)
        (Set.range fun x : {x : Π i : Fin p, Bit i ⊕ Check i // bitSupport x = S} ↦
          globalBasis (Bit := Bit) (Check := Check) x.1) := (rfl)

/-- Graded `k`-th chain group `C_k^{TP}` of the tensor product complex: direct sum of all
sectors with `#S = k`. -/
noncomputable def tpChainGroup (Bit Check : Fin p → Type*)
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] (k : ℕ) :
    Submodule (ZMod 2) (GlobalSpace Bit Check) :=
  Submodule.span (ZMod 2)
    (Set.range fun x : {x : Π i : Fin p, Bit i ⊕ Check i // (bitSupport x).card = k} ↦
      globalBasis (Bit := Bit) (Check := Check) x.1)

/-- Definitional unfolding of `tpChainGroup`. -/
theorem tpChainGroup_def (Bit Check : Fin p → Type*)
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] (k : ℕ) :
    tpChainGroup Bit Check k =
      Submodule.span (ZMod 2)
        (Set.range fun x : {x : Π i : Fin p, Bit i ⊕ Check i // (bitSupport x).card = k} ↦
          globalBasis (Bit := Bit) (Check := Check) x.1) := (rfl)

/-- `tpChainGroup Bit Check k` is the supremum of `sectorSubmodule Bit Check S` over `#S = k`. -/
theorem tpChainGroup_eq_iSup_sector [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] (k : ℕ) :
    tpChainGroup Bit Check k =
      ⨆ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin p)),
        sectorSubmodule Bit Check S := by
  rw [tpChainGroup_def]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem (bitSupport x) ?_
    refine Submodule.mem_iSup_of_mem (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hx⟩) ?_
    exact Submodule.subset_span ⟨⟨x, rfl⟩, rfl⟩
  · refine iSup₂_le fun S hS ↦ ?_
    rw [sectorSubmodule_def, Submodule.span_le]
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    refine Submodule.subset_span ⟨⟨x, ?_⟩, rfl⟩
    rw [hx]
    exact (Finset.mem_powersetCard.mp hS).2

/-- Membership in `sectorSubmodule S` holds iff all coordinates outside `bitSupport = S` vanish. -/
theorem mem_sectorSubmodule_iff [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (S : Finset (Fin p)) (v : GlobalSpace Bit Check) :
    v ∈ sectorSubmodule Bit Check S ↔
      ∀ x : Π i : Fin p, Bit i ⊕ Check i,
        bitSupport x ≠ S → (globalBasis (Bit := Bit) (Check := Check)).repr v x = 0 := by
  classical
  have hs : sectorSubmodule Bit Check S =
      Submodule.span (ZMod 2)
        ((globalBasis (Bit := Bit) (Check := Check)) '' {x | bitSupport x = S}) := by
    rw [sectorSubmodule_def]
    congr 1
    ext y
    simp only [Set.mem_range, Subtype.exists, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h⟩⟩
  rw [hs, Basis.mem_span_image (globalBasis (Bit := Bit) (Check := Check))]
  simp [Set.subset_def, not_imp_comm]

/-- Membership in `tpChainGroup k` holds iff all basis coordinates with `(bitSupport x).card ≠ k`
vanish. -/
theorem mem_tpChainGroup_iff [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (k : ℕ) (v : GlobalSpace Bit Check) :
    v ∈ tpChainGroup Bit Check k ↔
      ∀ x : Π i : Fin p, Bit i ⊕ Check i,
        (bitSupport x).card ≠ k → (globalBasis (Bit := Bit) (Check := Check)).repr v x = 0 := by
  classical
  have hs : tpChainGroup Bit Check k =
      Submodule.span (ZMod 2)
        ((globalBasis (Bit := Bit) (Check := Check)) '' {x | (bitSupport x).card = k}) := by
    rw [tpChainGroup_def]
    congr 1
    ext y
    simp only [Set.mem_range, Subtype.exists, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h⟩⟩
  rw [hs, Basis.mem_span_image (globalBasis (Bit := Bit) (Check := Check))]
  simp [Set.subset_def, not_imp_comm]

/-- Pure tensor `⨂ₜ i, v i` belongs to `sectorSubmodule S` when every `i ∈ S` has bit component
`(v i).2 = 0` and every `j ∉ S` has check component `(v j).1 = 0`. -/
theorem tprod_mem_sectorSubmodule [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (S : Finset (Fin p)) (v : Π i : Fin p, LocalSpace (Bit i) (Check i))
    (hbit : ∀ i ∈ S, (v i).2 = 0) (hchk : ∀ j ∉ S, (v j).1 = 0) :
    (⨂ₜ[ZMod 2] i, v i) ∈ sectorSubmodule Bit Check S := by
  classical
  rw [mem_sectorSubmodule_iff]
  intro x hx
  simp only [globalBasis, Basis.piTensorProduct_repr_tprod_apply]
  have hbad : ∃ i : Fin p, (localSpaceBasis (Bit i) (Check i)).repr (v i) (x i) = 0 := by
    by_contra hall
    push Not at hall
    apply hx
    ext i
    simp only [mem_bitSupport_iff]
    constructor
    · rintro ⟨b, hb⟩
      by_contra hiS
      have h0 := hchk i hiS
      have hrep : (localSpaceBasis (Bit i) (Check i)).repr (v i) (.inl b) = 0 := by
        simp [localSpaceBasis, h0]
      exact hall i (hb ▸ hrep)
    · intro hiS
      cases hxi : x i with
      | inl b => exact ⟨b, rfl⟩
      | inr c =>
        have h0 := hbit i hiS
        have hrep : (localSpaceBasis (Bit i) (Check i)).repr (v i) (.inr c) = 0 := by
          simp [localSpaceBasis, h0]
        exact absurd hrep (hxi ▸ hall i)
  obtain ⟨i, hi⟩ := hbad
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

/-- Canonical basis of `sectorSubmodule Bit Check S`. -/
noncomputable def sectorBasis [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (S : Finset (Fin p)) :
    Basis {x : Π i : Fin p, Bit i ⊕ Check i // bitSupport x = S} (ZMod 2)
      (sectorSubmodule Bit Check S) :=
  Basis.span ((globalBasis (Bit := Bit) (Check := Check)).linearIndependent.comp
    Subtype.val Subtype.val_injective)

/-- Value of `sectorBasis S x` inside `GlobalSpace Bit Check`. -/
@[simp]
theorem coe_sectorBasis_apply [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (S : Finset (Fin p)) (x : {x : Π i : Fin p, Bit i ⊕ Check i // bitSupport x = S}) :
    (sectorBasis (Bit := Bit) (Check := Check) S x : GlobalSpace Bit Check) =
      globalBasis x.1 :=
  congrArg Subtype.val
    (Basis.span_apply ((globalBasis (Bit := Bit) (Check := Check)).linearIndependent.comp
      Subtype.val Subtype.val_injective) x)

/-- Canonical basis of `tpChainGroup Bit Check k`. -/
noncomputable def tpChainGroupBasis [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (k : ℕ) :
    Basis {x : Π i : Fin p, Bit i ⊕ Check i // (bitSupport x).card = k} (ZMod 2)
      (tpChainGroup Bit Check k) :=
  Basis.span ((globalBasis (Bit := Bit) (Check := Check)).linearIndependent.comp
    Subtype.val Subtype.val_injective)

/-- Value of `tpChainGroupBasis k x` inside `GlobalSpace Bit Check`. -/
@[simp]
theorem coe_tpChainGroupBasis_apply [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (k : ℕ) (x : {x : Π i : Fin p, Bit i ⊕ Check i // (bitSupport x).card = k}) :
    (tpChainGroupBasis (Bit := Bit) (Check := Check) k x : GlobalSpace Bit Check) =
      globalBasis x.1 :=
  congrArg Subtype.val
    (Basis.span_apply ((globalBasis (Bit := Bit) (Check := Check)).linearIndependent.comp
      Subtype.val Subtype.val_injective) x)

/-- The sector submodules form an independent family inside `GlobalSpace`. -/
theorem iSupIndep_sectorSubmodule [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] :
    iSupIndep (sectorSubmodule Bit Check) := by
  classical
  rw [iSupIndep_def]
  intro S
  rw [Submodule.disjoint_def]
  intro v hvS hvs
  rw [mem_sectorSubmodule_iff] at hvS
  have hzero_on_S : ∀ x : Π i : Fin p, Bit i ⊕ Check i,
      bitSupport x = S → (globalBasis (Bit := Bit) (Check := Check)).repr v x = 0 := by
    have hmem : ⨆ T ≠ S, sectorSubmodule Bit Check T ≤
        Submodule.span (ZMod 2)
          ((globalBasis (Bit := Bit) (Check := Check)) '' {x | bitSupport x ≠ S}) := by
      refine iSup₂_le fun T hTS ↦ ?_
      rw [sectorSubmodule_def, Submodule.span_le]
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      exact Submodule.subset_span ⟨x, by simp [hx, hTS], rfl⟩
    have hspan := hmem hvs
    rw [Basis.mem_span_image (globalBasis (Bit := Bit) (Check := Check))] at hspan
    intro x hx
    by_contra hne
    have hbad := hspan (Finsupp.mem_support_iff.mpr hne)
    exact absurd hx hbad
  apply (globalBasis (Bit := Bit) (Check := Check)).repr.injective
  ext x
  by_cases hx : bitSupport x = S
  · exact hzero_on_S x hx
  · exact hvS x hx

/-- The sector submodules span the entire `GlobalSpace`. -/
theorem iSup_sectorSubmodule_eq_top [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] :
    ⨆ S : Finset (Fin p), sectorSubmodule Bit Check S = ⊤ := by
  rw [eq_top_iff, ← (globalBasis (Bit := Bit) (Check := Check)).span_eq, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact Submodule.mem_iSup_of_mem (bitSupport x) (Submodule.subset_span ⟨⟨x, rfl⟩, rfl⟩)

/-- `tpChainGroup k` has finite dimension equal to the number of `k`-bit basis states. -/
theorem finrank_tpChainGroup [∀ i, Fintype (Bit i)] [∀ i, Fintype (Check i)] (k : ℕ) :
    Module.finrank (ZMod 2) (tpChainGroup Bit Check k) =
      Fintype.card {x : Π i : Fin p, Bit i ⊕ Check i // (bitSupport x).card = k} :=
  Module.finrank_eq_card_basis (tpChainGroupBasis (Bit := Bit) (Check := Check) k)

/-- Dimension of `sectorSubmodule S` is `∏ i, if i ∈ S then |Bit i| else |Check i|`. -/
theorem finrank_sectorSubmodule [∀ i, Fintype (Bit i)] [∀ i, Fintype (Check i)]
    (S : Finset (Fin p)) :
    Module.finrank (ZMod 2) (sectorSubmodule Bit Check S) =
      ∏ i : Fin p, if i ∈ S then Fintype.card (Bit i) else Fintype.card (Check i) := by
  classical
  rw [Module.finrank_eq_card_basis (sectorBasis (Bit := Bit) (Check := Check) S)]
  let e : {x : Π i : Fin p, Bit i ⊕ Check i // bitSupport x = S} ≃
      Π i : Fin p, {z : Bit i ⊕ Check i // z.isLeft = decide (i ∈ S)} :=
    { toFun := fun ⟨x, hx⟩ i ↦ ⟨x i, by
        have hm := mem_bitSupport_iff x i
        rw [hx] at hm
        cases hxi : x i with
        | inl b =>
          have hi : i ∈ S := hm.mpr ⟨b, hxi⟩
          simp [hi]
        | inr c =>
          have hi : i ∉ S := fun h ↦ by
            obtain ⟨b, hb⟩ := hm.mp h
            rw [hxi] at hb
            cases hb
          simp [hi]⟩
      invFun := fun y ↦ ⟨fun i ↦ (y i).1, by
        ext i
        rw [mem_bitSupport_iff]
        have hy := (y i).2
        cases h : (y i).1 with
        | inl b =>
          rw [h] at hy
          have hi : i ∈ S := decide_eq_true_eq.mp (Eq.symm (by simpa using hy))
          exact ⟨fun _ ↦ hi, fun _ ↦ ⟨b, rfl⟩⟩
        | inr c =>
          rw [h] at hy
          simp only [Sum.isLeft_inr, false_eq_decide_iff] at hy
          constructor
          · rintro ⟨_, hc⟩
            cases hc
          · exact fun hS ↦ absurd hS hy⟩
      left_inv := fun ⟨x, hx⟩ ↦ by ext i; rfl
      right_inv := fun y ↦ by ext i; rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    let ei : {z : Bit i ⊕ Check i // z.isLeft = decide (i ∈ S)} ≃ Bit i :=
      { toFun := fun ⟨z, hz⟩ ↦ match z, hz with
          | .inl b, _ => b
          | .inr _, hz => absurd hz (by simp [hi])
        invFun := fun b ↦ ⟨.inl b, by simp [hi]⟩
        left_inv := fun ⟨z, hz⟩ ↦ by
          cases z with
          | inl b => rfl
          | inr c => exact absurd hz (by simp [hi])
        right_inv := fun _ ↦ rfl }
    exact Fintype.card_congr ei
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    let ei : {z : Bit i ⊕ Check i // z.isLeft = decide (i ∈ S)} ≃ Check i :=
      { toFun := fun ⟨z, hz⟩ ↦ match z, hz with
          | .inl _, hz => absurd hz (by simp [hi])
          | .inr c, _ => c
        invFun := fun c ↦ ⟨.inr c, by simp [hi]⟩
        left_inv := fun ⟨z, hz⟩ ↦ by
          cases z with
          | inl b => exact absurd hz (by simp [hi])
          | inr c => rfl
        right_inv := fun _ ↦ rfl }
    exact Fintype.card_congr ei

/-- For `p` copies of a code with `L` bits and `L` checks (such as `rep1DCode L`),
`finrank (tpChainGroup k) = Nat.choose p k * L ^ p`. -/
theorem finrank_tpChainGroup_uniform {p L : ℕ} (k : ℕ) :
    Module.finrank (ZMod 2)
      (tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) k) =
      Nat.choose p k * L ^ p := by
  classical
  rw [finrank_tpChainGroup]
  let e : {x : Π _ : Fin p, Fin L ⊕ Fin L // (bitSupport x).card = k} ≃
      {S : Finset (Fin p) // S.card = k} × (Fin p → Fin L) :=
    { toFun := fun ⟨x, hx⟩ ↦ (⟨bitSupport x, hx⟩, fun i ↦ (x i).elim id id)
      invFun := fun ⟨⟨S, hS⟩, y⟩ ↦
        ⟨fun i ↦ if i ∈ S then .inl (y i) else .inr (y i), by
          have hbs : bitSupport (fun i ↦ if i ∈ S then Sum.inl (y i) else Sum.inr (y i)) = S := by
            ext i
            rw [mem_bitSupport_iff]
            by_cases hi : i ∈ S <;> simp [hi]
          rw [hbs, hS]⟩
      left_inv := fun ⟨x, _⟩ ↦ by
        ext i
        cases h : x i with
        | inl b =>
          have hi : i ∈ bitSupport x := (mem_bitSupport_iff x i).mpr ⟨b, h⟩
          simp [hi, h]
        | inr c =>
          have hi : i ∉ bitSupport x := fun hmem ↦ by
            obtain ⟨_, hb⟩ := (mem_bitSupport_iff x i).mp hmem
            rw [h] at hb
            cases hb
          simp [hi, h]
      right_inv := fun ⟨⟨S, hS⟩, y⟩ ↦ by
        ext i
        · simp only [mem_bitSupport_iff]
          by_cases hi : i ∈ S <;> simp [hi]
        · by_cases hi : i ∈ S <;> simp [hi] }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_finset_len, Fintype.card_pi]
  simp [Finset.prod_const]

end GlobalBasis

end ExtendedAndGlobal

end Papers.arxiv_2601_22363
