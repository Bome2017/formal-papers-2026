module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rabsan Galib Ahmed and Graeme Smith,
"No cardinality bound for squashed entanglement", arXiv:2609.14031 (v1),
https://arxiv.org/abs/2609.14031v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import PaperLib.InformationTheory.QuantumEntropy.EntropicSingularity
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Topology.Instances.Matrix

/-!
# Base-2 Entropy Helpers, Tripartite Marginals, and Conditional Mutual Information

This module formalizes the base-2 binary Shannon entropy, block-diagonal and scaling helpers for
`Matrix.vonNeumannEntropyTwo`, tripartite marginals, and quantum conditional mutual information
for Ahmed and Smith, *"No cardinality bound for squashed entanglement"* (`arXiv:2609.14031v1`):

1. **Binary Shannon entropy and base-2 von Neumann entropy helpers** (`binEntropy2`,
   `one_sub_binEntropy2_add_div_two_pos`, `vonNeumannEntropyTwo_conj_of_conjTranspose_mul_self`,
   `vonNeumannEntropyTwo_fromBlocks_zero`, `vonNeumannEntropyTwo_fromBlocks_smul`,
   `vonNeumannEntropyTwo_fromBlocks_half`).
2. **Tripartite marginals and quantum conditional mutual information** (`reducedE`, `reducedAE`,
   `reducedBE`, `condMutualInfo`), preservation of Hermiticity, positive semidefiniteness, trace,
   and density-matrix structure, continuity on Hermitian matrices, and affinity of conditional
   mutual information under direct-sum extensions (`directSumExtension`,
   `condMutualInfo_directSumExtension`).

## Main declarations

* `Papers.arxiv_2609_14031.binEntropy2`,
  `Papers.arxiv_2609_14031.one_sub_binEntropy2_add_div_two_pos`.
* `Papers.arxiv_2609_14031.vonNeumannEntropyTwo_fromBlocks_zero`,
  `Papers.arxiv_2609_14031.vonNeumannEntropyTwo_fromBlocks_smul`,
  `Papers.arxiv_2609_14031.vonNeumannEntropyTwo_fromBlocks_half`.
* `Papers.arxiv_2609_14031.continuousOn_condMutualInfo`.
* `Papers.arxiv_2609_14031.reducedE`, `Papers.arxiv_2609_14031.reducedAE`,
  `Papers.arxiv_2609_14031.reducedBE`, `Papers.arxiv_2609_14031.condMutualInfo`,
  `Papers.arxiv_2609_14031.directSumExtension`,
  `Papers.arxiv_2609_14031.condMutualInfo_directSumExtension`.

## Source correspondence

* `main.tex`, Section 1 (lines 41–44, 83):
  eq. (1) (`condMutualInfo`), line 83 (`Matrix.vonNeumannEntropyTwo`, `binEntropy2`).
* `main.tex`, Section 2 (lines 119, 139–146, 168–175):
  line 119 (`one_sub_binEntropy2_add_div_two_pos`),
  eqs. (14)–(17) (`vonNeumannEntropyTwo_fromBlocks_half`),
  eqs. (26)–(27) (`directSumExtension`, `condMutualInfo_directSumExtension`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Topology Matrix
open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2609_14031

/-! ### Section 1: Binary Shannon Entropy and Base-2 von Neumann Entropy Helpers -/

section Entropy2

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Isometric conjugation `ρ ↦ W * ρ * Wᴴ` (`Wᴴ * W = 1`) preserves
`Matrix.vonNeumannEntropyTwo`. -/
theorem vonNeumannEntropyTwo_conj_of_conjTranspose_mul_self {W : Matrix m n ℂ} (hW : Wᴴ * W = 1)
    (ρ : Matrix n n ℂ) : (W * ρ * Wᴴ).vonNeumannEntropyTwo = ρ.vonNeumannEntropyTwo := by
  simp [Matrix.vonNeumannEntropyTwo_def, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW]

/-- Scaling a Hermitian matrix `ρ` by `c : ℝ` scales `Matrix.vonNeumannEntropyTwo` and adds
`(Real.negMulLog c / Real.log 2) * re (Tr ρ)`. -/
theorem vonNeumannEntropyTwo_smul {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (c : ℝ) :
    (c • ρ).vonNeumannEntropyTwo =
      c * ρ.vonNeumannEntropyTwo + (Real.negMulLog c / Real.log 2) * RCLike.re ρ.trace := by
  rw [Matrix.vonNeumannEntropyTwo_def, Matrix.vonNeumannEntropyTwo_def,
    hρ.vonNeumannEntropy_smul]
  ring

/-- The base-2 von Neumann entropy of a block-diagonal Hermitian matrix `Matrix.fromBlocks A 0 0 B`
is the sum of the base-2 von Neumann entropies of `A` and `B`. -/
theorem vonNeumannEntropyTwo_fromBlocks_zero {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.fromBlocks A 0 0 B).vonNeumannEntropyTwo =
      A.vonNeumannEntropyTwo + B.vonNeumannEntropyTwo := by
  rw [Matrix.vonNeumannEntropyTwo_def, Matrix.vonNeumannEntropy_fromBlocks_zero hA hB, add_div,
    Matrix.vonNeumannEntropyTwo_def, Matrix.vonNeumannEntropyTwo_def]

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- A block-diagonal matrix `Matrix.fromBlocks A 0 0 B` with positive semidefinite diagonal blocks
is positive semidefinite. -/
theorem PosSemidef.fromBlocks_zero [Finite m] [Finite n] {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  classical
  set V₁ : Matrix (m ⊕ n) m ℂ := (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ).submatrix id Sum.inl
  set V₂ : Matrix (m ⊕ n) n ℂ := (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ).submatrix id Sum.inr
  have hdecomp : Matrix.fromBlocks A 0 0 B = V₁ * A * V₁ᴴ + V₂ * B * V₂ᴴ := by
    ext r s; cases r <;> cases s <;> simp [V₁, V₂, Matrix.mul_apply, Matrix.one_apply]
  rw [hdecomp]
  exact (hA.mul_mul_conjTranspose_same V₁).add (hB.mul_mul_conjTranspose_same V₂)

/-- The **binary Shannon entropy** `h₂(p) = Real.binEntropy p / Real.log 2` in bits
(`main.tex` line 83). -/
def binEntropy2 (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

theorem binEntropy2_def (p : ℝ) :
    binEntropy2 p = Real.binEntropy p / Real.log 2 := by rfl

@[simp, grind =] theorem binEntropy2_zero : binEntropy2 0 = 0 := by simp [binEntropy2_def]
@[simp, grind =] theorem binEntropy2_one : binEntropy2 1 = 0 := by simp [binEntropy2_def]

@[simp, grind =] theorem binEntropy2_one_sub (p : ℝ) : binEntropy2 (1 - p) = binEntropy2 p := by
  simp [binEntropy2_def]

theorem binEntropy2_half : binEntropy2 (1 / 2) = 1 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [binEntropy2_def, one_div, Real.binEntropy_two_inv, div_self hlog2]

/-- The binary Shannon entropy `binEntropy2 p` is nonnegative for `p ∈ [0, 1]`. -/
theorem binEntropy2_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : 0 ≤ binEntropy2 p :=
  div_nonneg (Real.binEntropy_nonneg hp₀ hp₁) (Real.log_nonneg one_le_two)

/-- For `p ≠ 1 / 2`, `binEntropy2 p < 1`. -/
theorem binEntropy2_lt_one_of_ne_half {p : ℝ} (hp : p ≠ 1 / 2) :
    binEntropy2 p < 1 := by
  have hlt : Real.binEntropy p < Real.log 2 :=
    Real.binEntropy_lt_log_two.mpr (by simpa [one_div] using hp)
  exact (div_lt_one (Real.log_pos one_lt_two)).mpr hlt

/-- For every `p : ℝ`, `binEntropy2 p ≤ 1`. -/
theorem binEntropy2_le_one (p : ℝ) : binEntropy2 p ≤ 1 :=
  (div_le_one (Real.log_pos one_lt_two)).mpr Real.binEntropy_le_log_two

/-- For `c ≠ 0`, `0 < 1 - binEntropy2 ((1 + c) / 2)` (`main.tex` line 119). -/
theorem one_sub_binEntropy2_add_div_two_pos {c : ℝ} (hc₀ : c ≠ 0) :
    0 < 1 - binEntropy2 ((1 + c) / 2) :=
  sub_pos.mpr (binEntropy2_lt_one_of_ne_half fun h ↦ hc₀ (by linarith))

/-- **Convex direct-sum formula for `Matrix.vonNeumannEntropyTwo`**: for Hermitian
`A : Matrix m m ℂ` and `B : Matrix n n ℂ` of unit real trace and any scalar `p : ℝ`,
`S(p A ⊕ (1 - p) B) = h₂(p) + p S(A) + (1 - p) S(B)`. -/
theorem vonNeumannEntropyTwo_fromBlocks_smul {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (htrA : RCLike.re A.trace = 1) (htrB : RCLike.re B.trace = 1) (p : ℝ) :
    (Matrix.fromBlocks (p • A) 0 0 ((1 - p) • B)).vonNeumannEntropyTwo =
      binEntropy2 p + p * A.vonNeumannEntropyTwo + (1 - p) * B.vonNeumannEntropyTwo := by
  have hpA : (p • A).IsHermitian := hA.smul (IsSelfAdjoint.all p)
  have hpB : ((1 - p) • B).IsHermitian := hB.smul (IsSelfAdjoint.all (1 - p))
  rw [vonNeumannEntropyTwo_fromBlocks_zero hpA hpB, vonNeumannEntropyTwo_smul hA p,
    vonNeumannEntropyTwo_smul hB (1 - p), htrA, htrB, binEntropy2_def,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

/-- **Equal-weight (`1 / 2`) direct-sum formula for `Matrix.vonNeumannEntropyTwo`** (`main.tex`
lines 140, 145): for Hermitian `A` and `B` of unit real trace,
`S((1/2) A ⊕ (1/2) B) = 1 + (1/2) S(A) + (1/2) S(B)`. -/
theorem vonNeumannEntropyTwo_fromBlocks_half {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (htrA : RCLike.re A.trace = 1) (htrB : RCLike.re B.trace = 1) :
    (Matrix.fromBlocks ((1 / 2 : ℝ) • A) 0 0 ((1 / 2 : ℝ) • B)).vonNeumannEntropyTwo =
      1 + (1 / 2 : ℝ) * A.vonNeumannEntropyTwo + (1 / 2 : ℝ) * B.vonNeumannEntropyTwo := by
  have h := vonNeumannEntropyTwo_fromBlocks_smul hA hB htrA htrB (1 / 2 : ℝ)
  rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, binEntropy2_half] at h

private lemma continuousOn_vonNeumannEntropy :
    ContinuousOn (Matrix.vonNeumannEntropy (n := n) (𝕜 := ℂ)) {ρ | ρ.IsHermitian} := by
  have hfun : (Matrix.vonNeumannEntropy (n := n) (𝕜 := ℂ)) =
      (fun M : Matrix n n ℂ ↦ RCLike.re M.trace) ∘ cfc Real.negMulLog := by
    ext ρ; exact ρ.vonNeumannEntropy_def
  rw [hfun]
  have hcont : Continuous (fun M : Matrix n n ℂ ↦ RCLike.re M.trace) :=
    RCLike.continuous_re.comp (continuous_id.matrix_trace)
  exact hcont.comp_continuousOn (TauCeti.continuousOn_matrix_cfc Real.continuous_negMulLog)

private lemma continuousOn_vonNeumannEntropyTwo :
    ContinuousOn (fun ρ : Matrix n n ℂ ↦ ρ.vonNeumannEntropyTwo) {ρ | ρ.IsHermitian} := by
  have hfun : (fun ρ : Matrix n n ℂ ↦ ρ.vonNeumannEntropyTwo) =
      fun ρ : Matrix n n ℂ ↦ ρ.vonNeumannEntropy / Real.log 2 := by
    ext ρ; exact ρ.vonNeumannEntropyTwo_def
  rw [hfun]; exact continuousOn_vonNeumannEntropy.div_const (Real.log 2)

end Entropy2

/-! ### Section 2: Tripartite Marginals and Quantum Conditional Mutual Information -/

section TripartiteCMI

/-- Canonical equivalence `(A × B) × E ≃ (A × E) × B` swapping the second and third factors so that
tracing out the right factor traces out `B`. -/
def equivSwapBC (A B E : Type*) : (A × B) × E ≃ (A × E) × B where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun y := ((y.1.1, y.2), y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivSwapBC_apply (A B E : Type*) (x : (A × B) × E) :
    equivSwapBC A B E x = ((x.1.1, x.2), x.1.2) := by rfl

@[simp, grind =] theorem equivSwapBC_symm_apply (A B E : Type*) (y : (A × E) × B) :
    (equivSwapBC A B E).symm y = ((y.1.1, y.2), y.1.2) := by rfl

/-- Canonical equivalence `(A × B) × E ≃ (B × E) × A` placing `A` on the right so that tracing out
the right factor traces out `A`. -/
def equivCycleBCA (A B E : Type*) : (A × B) × E ≃ (B × E) × A where
  toFun x := ((x.1.2, x.2), x.1.1)
  invFun y := ((y.2, y.1.1), y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivCycleBCA_apply (A B E : Type*) (x : (A × B) × E) :
    equivCycleBCA A B E x = ((x.1.2, x.2), x.1.1) := by rfl

@[simp, grind =] theorem equivCycleBCA_symm_apply (A B E : Type*) (y : (B × E) × A) :
    (equivCycleBCA A B E).symm y = ((y.2, y.1.1), y.1.2) := by rfl

variable {A B E E₁ E₂ : Type*}

section ReducedE

variable [Fintype A] [Fintype B]

/-- The `E` marginal `ω_E = Tr_{AB} ω_{ABE}` of a tripartite matrix on `(A × B) × E`. -/
def reducedE (ω : Matrix ((A × B) × E) ((A × B) × E) ℂ) : Matrix E E ℂ :=
  ω.partialTraceLeft

theorem reducedE_def (ω : Matrix ((A × B) × E) ((A × B) × E) ℂ) :
    reducedE ω = ω.partialTraceLeft := by rfl

@[simp, grind =] theorem reducedE_apply (ω : Matrix ((A × B) × E) ((A × B) × E) ℂ) (e₁ e₂ : E) :
    reducedE ω e₁ e₂ = ∑ x : A × B, ω (x, e₁) (x, e₂) := by simp [reducedE_def]
@[simp, grind =] theorem reducedE_zero :
    reducedE (0 : Matrix ((A × B) × E) ((A × B) × E) ℂ) = 0 := by simp [reducedE_def]
@[simp, grind =] theorem reducedE_add (ω₁ ω₂ : Matrix ((A × B) × E) ((A × B) × E) ℂ) :
    reducedE (ω₁ + ω₂) = reducedE ω₁ + reducedE ω₂ := by simp [reducedE_def]
@[simp, grind =] theorem reducedE_smul {α : Type*} [DistribSMul α ℂ] (c : α)
    (ω : Matrix ((A × B) × E) ((A × B) × E) ℂ) :
    reducedE (c • ω) = c • reducedE ω := by simp [reducedE_def]
@[simp, grind =] theorem reducedE_conjTranspose (ω : Matrix ((A × B) × E) ((A × B) × E) ℂ) :
    reducedE ωᴴ = (reducedE ω)ᴴ := by simp [reducedE_def]
@[simp, grind =] theorem trace_reducedE [Fintype E] (ω : Matrix ((A × B) × E) ((A × B) × E) ℂ) :
    (reducedE ω).trace = ω.trace := by simp [reducedE_def]

theorem IsHermitian.reducedE {ω : Matrix ((A × B) × E) ((A × B) × E) ℂ}
    (hω : ω.IsHermitian) : (Papers.arxiv_2609_14031.reducedE ω).IsHermitian := by
  rw [IsHermitian, ← reducedE_conjTranspose, hω.eq]

theorem PosSemidef.reducedE {ω : Matrix ((A × B) × E) ((A × B) × E) ℂ}
    (hω : ω.PosSemidef) : (Papers.arxiv_2609_14031.reducedE ω).PosSemidef :=
  hω.partialTraceLeft

theorem IsDensityMatrix.reducedE [Fintype E]
    {ω : Matrix ((A × B) × E) ((A × B) × E) ℂ} (hω : ω.IsDensityMatrix) :
    (Papers.arxiv_2609_14031.reducedE ω).IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨hω.posSemidef.partialTraceLeft, (trace_reducedE ω).trans hω.trace⟩

private lemma continuous_reducedE :
    Continuous (reducedE (A := A) (B := B) (E := E)) := by
  apply continuous_matrix; intro e₁ e₂; simp only [reducedE_apply]; fun_prop

end ReducedE

section ReducedAE

variable [Fintype B]

/-- The `AE` marginal `ω_{AE} = Tr_B ω_{ABE}` of a tripartite matrix on `(A × B) × E`. -/
def reducedAE (ω : Matrix ((A × B) × E) ((A × B) × E) ℂ) : Matrix (A × E) (A × E) ℂ :=
  (ω.submatrix (equivSwapBC A B E).symm (equivSwapBC A B E).symm).partialTraceRight

theorem reducedAE_def (ω : Matrix ((A × B) × E) ((A × B) × E) ℂ) :
    reducedAE ω =
      (ω.submatrix (equivSwapBC A B E).symm (equivSwapBC A B E).symm).partialTraceRight := by
  rfl

@[simp, grind =] theorem reducedAE_apply (ω : Matrix ((A × B) × E) ((A × B) × E) ℂ) (x y : A × E) :
    reducedAE ω x y = ∑ b : B, ω ((x.1, b), x.2) ((y.1, b), y.2) := by simp [reducedAE_def]
@[simp, grind =] theorem reducedAE_zero :
    reducedAE (0 : Matrix ((A × B) × E) ((A × B) × E) ℂ) = 0 := by ext; simp
@[simp, grind =] theorem reducedAE_add (ω₁ ω₂ : Matrix ((A × B) × E) ((A × B) × E) ℂ) :
    reducedAE (ω₁ + ω₂) = reducedAE ω₁ + reducedAE ω₂ := by ext; simp [Finset.sum_add_distrib]
@[simp, grind =] theorem reducedAE_smul {α : Type*} [DistribSMul α ℂ] (c : α)
    (ω : Matrix ((A × B) × E) ((A × B) × E) ℂ) :
    reducedAE (c • ω) = c • reducedAE ω := by ext; simp [Finset.smul_sum]
@[simp, grind =] theorem reducedAE_conjTranspose (ω : Matrix ((A × B) × E) ((A × B) × E) ℂ) :
    reducedAE ωᴴ = (reducedAE ω)ᴴ := by ext; simp [star_sum]
@[simp, grind =] theorem trace_reducedAE [Fintype A] [Fintype E]
    (ω : Matrix ((A × B) × E) ((A × B) × E) ℂ) :
    (reducedAE ω).trace = ω.trace := by
  rw [reducedAE_def, trace_partialTraceRight]
  exact Equiv.sum_comp (equivSwapBC A B E).symm fun i ↦ ω i i

theorem IsHermitian.reducedAE {ω : Matrix ((A × B) × E) ((A × B) × E) ℂ}
    (hω : ω.IsHermitian) : (Papers.arxiv_2609_14031.reducedAE ω).IsHermitian := by
  rw [IsHermitian, ← reducedAE_conjTranspose, hω.eq]

theorem PosSemidef.reducedAE {ω : Matrix ((A × B) × E) ((A × B) × E) ℂ}
    (hω : ω.PosSemidef) : (Papers.arxiv_2609_14031.reducedAE ω).PosSemidef :=
  (hω.submatrix (equivSwapBC A B E).symm).partialTraceRight

theorem IsDensityMatrix.reducedAE [Fintype A] [Fintype E]
    {ω : Matrix ((A × B) × E) ((A × B) × E) ℂ} (hω : ω.IsDensityMatrix) :
    (Papers.arxiv_2609_14031.reducedAE ω).IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨PosSemidef.reducedAE hω.posSemidef, (trace_reducedAE ω).trans hω.trace⟩

private lemma continuous_reducedAE :
    Continuous (reducedAE (A := A) (B := B) (E := E)) := by
  apply continuous_matrix; intro x y; simp only [reducedAE_apply]; fun_prop

end ReducedAE

section ReducedBE

variable [Fintype A]

/-- The `BE` marginal `ω_{BE} = Tr_A ω_{ABE}` of a tripartite matrix on `(A × B) × E`. -/
def reducedBE (ω : Matrix ((A × B) × E) ((A × B) × E) ℂ) : Matrix (B × E) (B × E) ℂ :=
  (ω.submatrix (equivCycleBCA A B E).symm (equivCycleBCA A B E).symm).partialTraceRight

theorem reducedBE_def (ω : Matrix ((A × B) × E) ((A × B) × E) ℂ) :
    reducedBE ω =
      (ω.submatrix (equivCycleBCA A B E).symm (equivCycleBCA A B E).symm).partialTraceRight := by
  rfl

@[simp, grind =] theorem reducedBE_apply (ω : Matrix ((A × B) × E) ((A × B) × E) ℂ) (x y : B × E) :
    reducedBE ω x y = ∑ a : A, ω ((a, x.1), x.2) ((a, y.1), y.2) := by simp [reducedBE_def]
@[simp, grind =] theorem reducedBE_zero :
    reducedBE (0 : Matrix ((A × B) × E) ((A × B) × E) ℂ) = 0 := by ext; simp
@[simp, grind =] theorem reducedBE_add (ω₁ ω₂ : Matrix ((A × B) × E) ((A × B) × E) ℂ) :
    reducedBE (ω₁ + ω₂) = reducedBE ω₁ + reducedBE ω₂ := by ext; simp [Finset.sum_add_distrib]
@[simp, grind =] theorem reducedBE_smul {α : Type*} [DistribSMul α ℂ] (c : α)
    (ω : Matrix ((A × B) × E) ((A × B) × E) ℂ) :
    reducedBE (c • ω) = c • reducedBE ω := by ext; simp [Finset.smul_sum]
@[simp, grind =] theorem reducedBE_conjTranspose (ω : Matrix ((A × B) × E) ((A × B) × E) ℂ) :
    reducedBE ωᴴ = (reducedBE ω)ᴴ := by ext; simp [star_sum]
@[simp, grind =] theorem trace_reducedBE [Fintype B] [Fintype E]
    (ω : Matrix ((A × B) × E) ((A × B) × E) ℂ) :
    (reducedBE ω).trace = ω.trace := by
  rw [reducedBE_def, trace_partialTraceRight]
  exact Equiv.sum_comp (equivCycleBCA A B E).symm fun i ↦ ω i i

theorem IsHermitian.reducedBE {ω : Matrix ((A × B) × E) ((A × B) × E) ℂ}
    (hω : ω.IsHermitian) : (Papers.arxiv_2609_14031.reducedBE ω).IsHermitian := by
  rw [IsHermitian, ← reducedBE_conjTranspose, hω.eq]

theorem PosSemidef.reducedBE {ω : Matrix ((A × B) × E) ((A × B) × E) ℂ}
    (hω : ω.PosSemidef) : (Papers.arxiv_2609_14031.reducedBE ω).PosSemidef :=
  (hω.submatrix (equivCycleBCA A B E).symm).partialTraceRight

theorem IsDensityMatrix.reducedBE [Fintype B] [Fintype E]
    {ω : Matrix ((A × B) × E) ((A × B) × E) ℂ} (hω : ω.IsDensityMatrix) :
    (Papers.arxiv_2609_14031.reducedBE ω).IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨PosSemidef.reducedBE hω.posSemidef, (trace_reducedBE ω).trans hω.trace⟩

private lemma continuous_reducedBE :
    Continuous (reducedBE (A := A) (B := B) (E := E)) := by
  apply continuous_matrix; intro x y; simp only [reducedBE_apply]; fun_prop

end ReducedBE

section CMI

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

/-- The **quantum conditional mutual information**
`I(A : B | E)_ω = S(AE) + S(BE) - S(ABE) - S(E)` in base-2 bits (`main.tex` eq. (1), line 43). -/
def condMutualInfo (ω : Matrix ((A × B) × E) ((A × B) × E) ℂ) : ℝ :=
  (reducedAE ω).vonNeumannEntropyTwo + (reducedBE ω).vonNeumannEntropyTwo -
    ω.vonNeumannEntropyTwo - (reducedE ω).vonNeumannEntropyTwo

theorem condMutualInfo_def (ω : Matrix ((A × B) × E) ((A × B) × E) ℂ) :
    condMutualInfo ω =
      (reducedAE ω).vonNeumannEntropyTwo + (reducedBE ω).vonNeumannEntropyTwo -
        ω.vonNeumannEntropyTwo - (reducedE ω).vonNeumannEntropyTwo := by rfl

@[simp, grind =] theorem condMutualInfo_zero :
    condMutualInfo (0 : Matrix ((A × B) × E) ((A × B) × E) ℂ) = 0 := by simp [condMutualInfo_def]

/-- Reindexing the conditioning factor along an equivalence `e : E₁ ≃ E₂` preserves the right
partial trace `Matrix.partialTraceRight`. -/
theorem partialTraceRight_submatrix_prodCongrRight {X E₁ E₂ : Type*}
    [Fintype E₁] [Fintype E₂] (e : E₁ ≃ E₂) (ω : Matrix (X × E₂) (X × E₂) ℂ) :
    (ω.submatrix (Equiv.prodCongrRight fun _ ↦ e)
      (Equiv.prodCongrRight fun _ ↦ e)).partialTraceRight = ω.partialTraceRight := by
  ext x y
  simp only [Matrix.partialTraceRight_apply, Matrix.submatrix_apply, Equiv.prodCongrRight_apply]
  exact Equiv.sum_comp e fun g ↦ ω (x, g) (y, g)

/-- Reindexing the conditioning system `E` along an equivalence `e : E₁ ≃ E₂` preserves
`condMutualInfo`. -/
theorem condMutualInfo_submatrix_prodCongrRight
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂] (e : E₁ ≃ E₂)
    (ω : Matrix ((A × B) × E₂) ((A × B) × E₂) ℂ) :
    condMutualInfo
      (ω.submatrix (Equiv.prodCongrRight fun _ ↦ e) (Equiv.prodCongrRight fun _ ↦ e)) =
      condMutualInfo ω := by
  have hAE : reducedAE
      (ω.submatrix (Equiv.prodCongrRight fun _ ↦ e) (Equiv.prodCongrRight fun _ ↦ e)) =
      (reducedAE ω).submatrix (Equiv.prodCongrRight fun _ ↦ e)
        (Equiv.prodCongrRight fun _ ↦ e) := by ext ⟨a₁, e₁⟩ ⟨a₂, e₂⟩; simp
  have hBE : reducedBE
      (ω.submatrix (Equiv.prodCongrRight fun _ ↦ e) (Equiv.prodCongrRight fun _ ↦ e)) =
      (reducedBE ω).submatrix (Equiv.prodCongrRight fun _ ↦ e)
        (Equiv.prodCongrRight fun _ ↦ e) := by ext ⟨b₁, e₁⟩ ⟨b₂, e₂⟩; simp
  have hE : reducedE
      (ω.submatrix (Equiv.prodCongrRight fun _ ↦ e) (Equiv.prodCongrRight fun _ ↦ e)) =
      (reducedE ω).submatrix e e := by ext e₁ e₂; simp
  simp [condMutualInfo_def, hAE, hBE, hE]

/-- Continuity of `condMutualInfo` on the set of Hermitian tripartite matrices. -/
theorem continuousOn_condMutualInfo :
    ContinuousOn (condMutualInfo (A := A) (B := B) (E := E)) {ω | ω.IsHermitian} := by
  have hfun : (condMutualInfo (A := A) (B := B) (E := E)) =
      fun ω ↦ (reducedAE ω).vonNeumannEntropyTwo + (reducedBE ω).vonNeumannEntropyTwo -
        ω.vonNeumannEntropyTwo - (reducedE ω).vonNeumannEntropyTwo := by
    ext ω; exact condMutualInfo_def ω
  rw [hfun]
  have hAE : ContinuousOn (fun ω : Matrix ((A × B) × E) ((A × B) × E) ℂ ↦
      (reducedAE ω).vonNeumannEntropyTwo) {ω | ω.IsHermitian} :=
    continuousOn_vonNeumannEntropyTwo.comp continuous_reducedAE.continuousOn
      fun _ hω ↦ IsHermitian.reducedAE hω
  have hBE : ContinuousOn (fun ω : Matrix ((A × B) × E) ((A × B) × E) ℂ ↦
      (reducedBE ω).vonNeumannEntropyTwo) {ω | ω.IsHermitian} :=
    continuousOn_vonNeumannEntropyTwo.comp continuous_reducedBE.continuousOn
      fun _ hω ↦ IsHermitian.reducedBE hω
  have hE : ContinuousOn (fun ω : Matrix ((A × B) × E) ((A × B) × E) ℂ ↦
      (reducedE ω).vonNeumannEntropyTwo) {ω | ω.IsHermitian} :=
    continuousOn_vonNeumannEntropyTwo.comp continuous_reducedE.continuousOn
      fun _ hω ↦ IsHermitian.reducedE hω
  exact ((hAE.add hBE).sub continuousOn_vonNeumannEntropyTwo).sub hE

end CMI

/-! ### Direct-Sum Conditioning Property -/

section DirectSumExtension

/-- Canonical distributivity equivalence `X × (E₁ ⊕ E₂) ≃ (X × E₁) ⊕ (X × E₂)`. -/
def prodSumEquiv (X E₁ E₂ : Type*) : X × (E₁ ⊕ E₂) ≃ (X × E₁) ⊕ (X × E₂) where
  toFun | (x, Sum.inl e₁) => Sum.inl (x, e₁) | (x, Sum.inr e₂) => Sum.inr (x, e₂)
  invFun | Sum.inl (x, e₁) => (x, Sum.inl e₁) | Sum.inr (x, e₂) => (x, Sum.inr e₂)
  left_inv | (_, Sum.inl _) => rfl | (_, Sum.inr _) => rfl
  right_inv | Sum.inl (_, _) => rfl | Sum.inr (_, _) => rfl

@[simp, grind =] theorem prodSumEquiv_inl (X E₁ E₂ : Type*) (x : X) (e₁ : E₁) :
    prodSumEquiv X E₁ E₂ (x, Sum.inl e₁) = Sum.inl (x, e₁) := by rfl
@[simp, grind =] theorem prodSumEquiv_inr (X E₁ E₂ : Type*) (x : X) (e₂ : E₂) :
    prodSumEquiv X E₁ E₂ (x, Sum.inr e₂) = Sum.inr (x, e₂) := by rfl
@[simp, grind =] theorem prodSumEquiv_symm_inl (X E₁ E₂ : Type*) (x : X) (e₁ : E₁) :
    (prodSumEquiv X E₁ E₂).symm (Sum.inl (x, e₁)) = (x, Sum.inl e₁) := by rfl
@[simp, grind =] theorem prodSumEquiv_symm_inr (X E₁ E₂ : Type*) (x : X) (e₂ : E₂) :
    (prodSumEquiv X E₁ E₂).symm (Sum.inr (x, e₂)) = (x, Sum.inr e₂) := by rfl

/-- The **direct-sum extension** `p ω₁ ⊕ (1 - p) ω₂` on `(A × B) × (E₁ ⊕ E₂)` of two tripartite
states `ω₁` on `(A × B) × E₁` and `ω₂` on `(A × B) × E₂` (`main.tex` eq. (26), line 168). -/
def directSumExtension (p : ℝ)
    (ω₁ : Matrix ((A × B) × E₁) ((A × B) × E₁) ℂ)
    (ω₂ : Matrix ((A × B) × E₂) ((A × B) × E₂) ℂ) :
    Matrix ((A × B) × (E₁ ⊕ E₂)) ((A × B) × (E₁ ⊕ E₂)) ℂ :=
  (Matrix.fromBlocks (p • ω₁) 0 0 ((1 - p) • ω₂)).submatrix
    (prodSumEquiv (A × B) E₁ E₂) (prodSumEquiv (A × B) E₁ E₂)

theorem directSumExtension_def (p : ℝ)
    (ω₁ : Matrix ((A × B) × E₁) ((A × B) × E₁) ℂ)
    (ω₂ : Matrix ((A × B) × E₂) ((A × B) × E₂) ℂ) :
    directSumExtension p ω₁ ω₂ =
      (Matrix.fromBlocks (p • ω₁) 0 0 ((1 - p) • ω₂)).submatrix
        (prodSumEquiv (A × B) E₁ E₂) (prodSumEquiv (A × B) E₁ E₂) := by rfl

theorem isHermitian_directSumExtension (p : ℝ)
    {ω₁ : Matrix ((A × B) × E₁) ((A × B) × E₁) ℂ}
    {ω₂ : Matrix ((A × B) × E₂) ((A × B) × E₂) ℂ}
    (hω₁ : ω₁.IsHermitian) (hω₂ : ω₂.IsHermitian) :
    (directSumExtension p ω₁ ω₂).IsHermitian := by
  have hfb : (Matrix.fromBlocks (p • ω₁) 0 0 ((1 - p) • ω₂)).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hω₁.eq, hω₂.eq]
  exact hfb.submatrix (prodSumEquiv (A × B) E₁ E₂)

theorem isDensityMatrix_directSumExtension [Fintype A] [Fintype B] [Fintype E₁] [Fintype E₂]
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {ω₁ : Matrix ((A × B) × E₁) ((A × B) × E₁) ℂ}
    {ω₂ : Matrix ((A × B) × E₂) ((A × B) × E₂) ℂ}
    (hω₁ : ω₁.IsDensityMatrix) (hω₂ : ω₂.IsDensityMatrix) :
    (directSumExtension p ω₁ ω₂).IsDensityMatrix := by
  rw [directSumExtension_def, isDensityMatrix_submatrix_equiv, isDensityMatrix_iff]
  refine ⟨PosSemidef.fromBlocks_zero (hω₁.posSemidef.smul hp₀)
    (hω₂.posSemidef.smul (sub_nonneg.mpr hp₁)), ?_⟩
  have htr : (Matrix.fromBlocks (p • ω₁) 0 0 ((1 - p) • ω₂)).trace =
      (p • ω₁).trace + ((1 - p) • ω₂).trace := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [htr, trace_smul, trace_smul, hω₁.trace, hω₂.trace, Complex.real_smul, Complex.real_smul]
  push_cast; ring

@[simp, grind =] theorem partialTraceRight_directSumExtension [Fintype E₁] [Fintype E₂] (p : ℝ)
    (ω₁ : Matrix ((A × B) × E₁) ((A × B) × E₁) ℂ)
    (ω₂ : Matrix ((A × B) × E₂) ((A × B) × E₂) ℂ) :
    (directSumExtension p ω₁ ω₂).partialTraceRight =
      p • ω₁.partialTraceRight + (1 - p) • ω₂.partialTraceRight := by
  ext x y; simp [directSumExtension_def, Fintype.sum_sum_type, Finset.smul_sum]

@[simp, grind =] theorem reducedE_directSumExtension [Fintype A] [Fintype B] (p : ℝ)
    (ω₁ : Matrix ((A × B) × E₁) ((A × B) × E₁) ℂ)
    (ω₂ : Matrix ((A × B) × E₂) ((A × B) × E₂) ℂ) :
    reducedE (directSumExtension p ω₁ ω₂) =
      Matrix.fromBlocks (p • reducedE ω₁) 0 0 ((1 - p) • reducedE ω₂) := by
  ext e₁ e₂; cases e₁ <;> cases e₂ <;> simp [directSumExtension_def, Finset.smul_sum]

@[simp, grind =] theorem reducedAE_directSumExtension [Fintype B] (p : ℝ)
    (ω₁ : Matrix ((A × B) × E₁) ((A × B) × E₁) ℂ)
    (ω₂ : Matrix ((A × B) × E₂) ((A × B) × E₂) ℂ) :
    reducedAE (directSumExtension p ω₁ ω₂) =
      (Matrix.fromBlocks (p • reducedAE ω₁) 0 0 ((1 - p) • reducedAE ω₂)).submatrix
        (prodSumEquiv A E₁ E₂) (prodSumEquiv A E₁ E₂) := by
  ext ⟨a₁, e₁⟩ ⟨a₂, e₂⟩; cases e₁ <;> cases e₂ <;> simp [directSumExtension_def, Finset.smul_sum]

@[simp, grind =] theorem reducedBE_directSumExtension [Fintype A] (p : ℝ)
    (ω₁ : Matrix ((A × B) × E₁) ((A × B) × E₁) ℂ)
    (ω₂ : Matrix ((A × B) × E₂) ((A × B) × E₂) ℂ) :
    reducedBE (directSumExtension p ω₁ ω₂) =
      (Matrix.fromBlocks (p • reducedBE ω₁) 0 0 ((1 - p) • reducedBE ω₂)).submatrix
        (prodSumEquiv B E₁ E₂) (prodSumEquiv B E₁ E₂) := by
  ext ⟨b₁, e₁⟩ ⟨b₂, e₂⟩; cases e₁ <;> cases e₂ <;> simp [directSumExtension_def, Finset.smul_sum]

/-- **Affinity of conditional mutual information on direct-sum extensions** (`main.tex` eq. (27),
line 172): for Hermitian `ω₁` and `ω₂` of unit real trace and any scalar `p : ℝ`, the four binary
entropy terms `h₂(p)` in `S(AE) + S(BE) - S(ABE) - S(E)` cancel, giving
`I(A : B | E₁ ⊕ E₂)_{p ω₁ ⊕ (1 - p) ω₂} = p I(A : B | E₁)_{ω₁} + (1 - p) I(A : B | E₂)_{ω₂}`. -/
theorem condMutualInfo_directSumExtension_of_isHermitian
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂] (p : ℝ)
    {ω₁ : Matrix ((A × B) × E₁) ((A × B) × E₁) ℂ}
    {ω₂ : Matrix ((A × B) × E₂) ((A × B) × E₂) ℂ}
    (hω₁ : ω₁.IsHermitian) (hω₂ : ω₂.IsHermitian)
    (htr₁ : RCLike.re ω₁.trace = 1) (htr₂ : RCLike.re ω₂.trace = 1) :
    condMutualInfo (directSumExtension p ω₁ ω₂) =
      p * condMutualInfo ω₁ + (1 - p) * condMutualInfo ω₂ := by
  have hS_AE : (reducedAE (directSumExtension p ω₁ ω₂)).vonNeumannEntropyTwo =
      binEntropy2 p + p * (reducedAE ω₁).vonNeumannEntropyTwo +
        (1 - p) * (reducedAE ω₂).vonNeumannEntropyTwo := by
    rw [reducedAE_directSumExtension, Matrix.vonNeumannEntropyTwo_submatrix_equiv]
    exact vonNeumannEntropyTwo_fromBlocks_smul (IsHermitian.reducedAE hω₁)
      (IsHermitian.reducedAE hω₂) (by simpa using htr₁) (by simpa using htr₂) p
  have hS_BE : (reducedBE (directSumExtension p ω₁ ω₂)).vonNeumannEntropyTwo =
      binEntropy2 p + p * (reducedBE ω₁).vonNeumannEntropyTwo +
        (1 - p) * (reducedBE ω₂).vonNeumannEntropyTwo := by
    rw [reducedBE_directSumExtension, Matrix.vonNeumannEntropyTwo_submatrix_equiv]
    exact vonNeumannEntropyTwo_fromBlocks_smul (IsHermitian.reducedBE hω₁)
      (IsHermitian.reducedBE hω₂) (by simpa using htr₁) (by simpa using htr₂) p
  have hS_ABE : (directSumExtension p ω₁ ω₂).vonNeumannEntropyTwo =
      binEntropy2 p + p * ω₁.vonNeumannEntropyTwo + (1 - p) * ω₂.vonNeumannEntropyTwo := by
    rw [directSumExtension_def, Matrix.vonNeumannEntropyTwo_submatrix_equiv]
    exact vonNeumannEntropyTwo_fromBlocks_smul hω₁ hω₂ htr₁ htr₂ p
  have hS_E : (reducedE (directSumExtension p ω₁ ω₂)).vonNeumannEntropyTwo =
      binEntropy2 p + p * (reducedE ω₁).vonNeumannEntropyTwo +
        (1 - p) * (reducedE ω₂).vonNeumannEntropyTwo := by
    rw [reducedE_directSumExtension]
    exact vonNeumannEntropyTwo_fromBlocks_smul (IsHermitian.reducedE hω₁)
      (IsHermitian.reducedE hω₂) (by simpa using htr₁) (by simpa using htr₂) p
  rw [condMutualInfo_def, hS_AE, hS_BE, hS_ABE, hS_E, condMutualInfo_def, condMutualInfo_def]
  ring

/-- **Affinity of conditional mutual information on direct-sum extensions of density matrices**
(`main.tex` eq. (27), line 172). -/
theorem condMutualInfo_directSumExtension
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂] (p : ℝ)
    {ω₁ : Matrix ((A × B) × E₁) ((A × B) × E₁) ℂ}
    {ω₂ : Matrix ((A × B) × E₂) ((A × B) × E₂) ℂ}
    (hω₁ : ω₁.IsDensityMatrix) (hω₂ : ω₂.IsDensityMatrix) :
    condMutualInfo (directSumExtension p ω₁ ω₂) =
      p * condMutualInfo ω₁ + (1 - p) * condMutualInfo ω₂ :=
  condMutualInfo_directSumExtension_of_isHermitian p hω₁.isHermitian hω₂.isHermitian
    hω₁.re_trace hω₂.re_trace

end DirectSumExtension

end TripartiteCMI

end Papers.arxiv_2609_14031
