module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rabsan Galib Ahmed and Graeme Smith,
"No cardinality bound for squashed entanglement", arXiv:2609.14031 (v1),
https://arxiv.org/abs/2609.14031v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

import PaperLib.InformationTheory.QuantumEntropy.StrongSubadditivity
public import Papers.arxiv_2609_14031.DephasedBell
public import Papers.arxiv_2609_14031.TraceInequality

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Purification Representation, CMI Positivity, and Symmetrized Extension

Formalizes the purification representation, positivity of conditional mutual information, and
direct-sum symmetrization step from Ahmed and Smith, *"No cardinality bound for squashed
entanglement"* (`arXiv:2609.14031v1`), Section 2 (lines 94–157):

* **Entropy helpers**: `condMutualInfo_nonneg` via `Matrix.IsDensityMatrix.strongSubadditivity`.
* **Purified Bell-subspace states** (`purifiedKraus`, `purifiedState`, `bellSubProdIsometry`):
  density-matrix, marginal, rank, Bell-subspace support, coherence-bound, and CMI formulas.
* **Purification & positivity**: `exists_purification_operators` (`main.tex` lines 94–112),
  `two_mul_one_sub_binEntropy2_le_condMutualInfo`, and
  `condMutualInfo_pos_of_partialTraceRight_dephasedBell` (`main.tex` lines 113–119).
* **Symmetrized extension**: `symmOp`, `condMutualInfo_purifiedState_symmOp`, and
  `exists_symmetrized_operators` (`main.tex` lines 121–157).

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2609_14031

section EntropyHelpers

private lemma vonNeumannEntropyTwo_partialTraceLeft_eq_partialTraceRight_of_rankOne
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (v : Matrix (X × Y) Unit ℂ) :
    (v * vᴴ).partialTraceLeft.vonNeumannEntropyTwo =
      (v * vᴴ).partialTraceRight.vonNeumannEntropyTwo :=
  congrArg (· / Real.log 2)
    (Matrix.vonNeumannEntropy_partialTraceRight_eq_partialTraceLeft_of_pure v).symm

/-- Nonnegativity of quantum conditional mutual information for any tripartite density matrix,
derived from `Matrix.IsDensityMatrix.strongSubadditivity`. -/
theorem condMutualInfo_nonneg {A B E : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {ω : Matrix ((A × B) × E) ((A × B) × E) ℂ} (hω : ω.IsDensityMatrix) :
    0 ≤ condMutualInfo ω := by
  let e : A × E × B ≃ (A × B) × E :=
    ⟨fun (a, e, b) ↦ ((a, b), e), fun ((a, b), e) ↦ (a, e, b),
      fun (_, _, _) ↦ rfl, fun ((_, _), _) ↦ rfl⟩
  let ρ := ω.submatrix e e
  have hssa := div_le_div_of_nonneg_right
    ((Matrix.isDensityMatrix_submatrix_equiv e).mpr hω).strongSubadditivity
    (Real.log_nonneg one_le_two)
  rw [add_div, add_div] at hssa
  have hABE : ρ.vonNeumannEntropy / Real.log 2 = ω.vonNeumannEntropyTwo := by
    rw [← Matrix.vonNeumannEntropyTwo_def, Matrix.vonNeumannEntropyTwo_submatrix_equiv]
  have hE : ρ.partialTraceLeft.partialTraceRight = reducedE ω := by
    ext e₁ e₂
    simp only [ρ, partialTraceRight_apply, partialTraceLeft_apply, submatrix_apply, e,
      Equiv.coe_fn_mk, reducedE_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hAE : (ρ.submatrix (Equiv.prodAssoc A E B) (Equiv.prodAssoc A E B)).partialTraceRight =
      reducedAE ω := by
    ext ⟨a₁, e₁⟩ ⟨a₂, e₂⟩
    simp [ρ, e, partialTraceRight_apply, reducedAE_apply]
  have hBE : ρ.partialTraceLeft =
      (reducedBE ω).submatrix (Equiv.prodComm E B) (Equiv.prodComm E B) := by
    ext ⟨e₁, b₁⟩ ⟨e₂, b₂⟩
    simp [ρ, e, partialTraceLeft_apply, reducedBE_apply]
  have hS_BE : ρ.partialTraceLeft.vonNeumannEntropy / Real.log 2 =
      (reducedBE ω).vonNeumannEntropyTwo := by
    rw [hBE, ← Matrix.vonNeumannEntropyTwo_def, Matrix.vonNeumannEntropyTwo_submatrix_equiv]
  rw [hABE, hE, hAE, hS_BE, ← Matrix.vonNeumannEntropyTwo_def,
    ← Matrix.vonNeumannEntropyTwo_def] at hssa
  rw [condMutualInfo_def]
  linarith

private lemma vonNeumannEntropyTwo_half_one_finTwo :
    ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).vonNeumannEntropyTwo = 1 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simpa [one_div] using
    (Matrix.vonNeumannEntropyTwo_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2)).trans (div_self hlog2)

private lemma vonNeumannEntropyTwo_partialTraceLeft_submatrix_rankOne
    {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X × Y ≃ Z) {ψ : Matrix Z Z ℂ} {v : Matrix Z Unit ℂ} (hψ : ψ = v * vᴴ) :
    (ψ.submatrix e e).partialTraceLeft.vonNeumannEntropyTwo =
      (ψ.submatrix e e).partialTraceRight.vonNeumannEntropyTwo := by
  have hsub : (v * vᴴ).submatrix e e = (v.submatrix e id) * (v.submatrix e id)ᴴ := by
    ext p q; simp [Matrix.mul_apply]
  subst hψ; rw [hsub]
  exact vonNeumannEntropyTwo_partialTraceLeft_eq_partialTraceRight_of_rankOne _

end EntropyHelpers

section PurifiedBellState

/-- Canonical equivalence identifying `Fin 2 × G` with `G ⊕ G`. -/
def finTwoProdEquivSum (G : Type*) : Fin 2 × G ≃ G ⊕ G where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun := Sum.elim (fun g ↦ (0, g)) (fun g ↦ (1, g))
  left_inv := by rintro ⟨i, g⟩; fin_cases i <;> rfl
  right_inv := by rintro (g | g) <;> rfl

theorem finTwoProdEquivSum_def (G : Type*) :
    finTwoProdEquivSum G =
      { toFun := fun p ↦ if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
        invFun := Sum.elim (fun g ↦ (0, g)) (fun g ↦ (1, g))
        left_inv := by rintro ⟨i, g⟩; fin_cases i <;> rfl
        right_inv := by rintro (g | g) <;> rfl } := by rfl

@[simp, grind =] theorem finTwoProdEquivSum_apply_zero (G : Type*) (g : G) :
    finTwoProdEquivSum G (0, g) = Sum.inl g := by rfl
@[simp, grind =] theorem finTwoProdEquivSum_apply_one (G : Type*) (g : G) :
    finTwoProdEquivSum G (1, g) = Sum.inr g := by rfl
@[simp, grind =] theorem finTwoProdEquivSum_symm_inl (G : Type*) (g : G) :
    (finTwoProdEquivSum G).symm (Sum.inl g) = (0, g) := by rfl
@[simp, grind =] theorem finTwoProdEquivSum_symm_inr (G : Type*) (g : G) :
    (finTwoProdEquivSum G).symm (Sum.inr g) = (1, g) := by rfl

/-- The rectangular purification operator `W : Matrix ((Fin 2 × Fin 2) × G) G ℂ` sending
`g ↦ |00⟩ ⊗ P₀ g + |11⟩ ⊗ P₁ g`. -/
def purifiedKraus {G : Type*} (P₀ P₁ : Matrix G G ℂ) :
    Matrix ((Fin 2 × Fin 2) × G) G ℂ :=
  fun ((a, b), g₁) g₂ ↦
    if a = 0 ∧ b = 0 then P₀ g₁ g₂
    else if a = 1 ∧ b = 1 then P₁ g₁ g₂
    else 0

theorem purifiedKraus_def {G : Type*} (P₀ P₁ : Matrix G G ℂ) :
    purifiedKraus P₀ P₁ = fun ((a, b), g₁) g₂ ↦
      if a = 0 ∧ b = 0 then P₀ g₁ g₂
      else if a = 1 ∧ b = 1 then P₁ g₁ g₂
      else 0 := by rfl

@[simp, grind =] theorem purifiedKraus_apply {G : Type*} (P₀ P₁ : Matrix G G ℂ)
    (a b : Fin 2) (g₁ g₂ : G) :
    purifiedKraus P₀ P₁ ((a, b), g₁) g₂ =
      if a = 0 ∧ b = 0 then P₀ g₁ g₂
      else if a = 1 ∧ b = 1 then P₁ g₁ g₂
      else 0 := by rfl

/-- The tripartite Bell-subspace state `W * Wᴴ` on `(Fin 2 × Fin 2) × G` induced by two operators
`P₀, P₁ : Matrix G G ℂ`. -/
def purifiedState {G : Type*} [Fintype G] (P₀ P₁ : Matrix G G ℂ) :
    Matrix ((Fin 2 × Fin 2) × G) ((Fin 2 × Fin 2) × G) ℂ :=
  purifiedKraus P₀ P₁ * (purifiedKraus P₀ P₁)ᴴ

theorem purifiedState_def {G : Type*} [Fintype G] (P₀ P₁ : Matrix G G ℂ) :
    purifiedState P₀ P₁ = purifiedKraus P₀ P₁ * (purifiedKraus P₀ P₁)ᴴ := by rfl

@[simp, grind =] theorem purifiedState_apply {G : Type*} [Fintype G] (P₀ P₁ : Matrix G G ℂ)
    (a₁ b₁ a₂ b₂ : Fin 2) (g₁ g₂ : G) :
    purifiedState P₀ P₁ ((a₁, b₁), g₁) ((a₂, b₂), g₂) =
      if a₁ = 0 ∧ b₁ = 0 then
        if a₂ = 0 ∧ b₂ = 0 then (P₀ * P₀ᴴ) g₁ g₂
        else if a₂ = 1 ∧ b₂ = 1 then (P₀ * P₁ᴴ) g₁ g₂ else 0
      else if a₁ = 1 ∧ b₁ = 1 then
        if a₂ = 0 ∧ b₂ = 0 then (P₁ * P₀ᴴ) g₁ g₂
        else if a₂ = 1 ∧ b₂ = 1 then (P₁ * P₁ᴴ) g₁ g₂ else 0
      else 0 := by
  rw [purifiedState_def, Matrix.mul_apply]
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [Matrix.mul_apply, conjTranspose_apply]

/-- `purifiedState P₀ P₁` is positive semidefinite for any `P₀, P₁ : Matrix G G ℂ`. -/
theorem posSemidef_purifiedState {G : Type*} [Fintype G] (P₀ P₁ : Matrix G G ℂ) :
    (purifiedState P₀ P₁).PosSemidef := by
  rw [purifiedState_def]
  exact posSemidef_self_mul_conjTranspose _

/-- The trace of `purifiedState P₀ P₁` is `Tr(P₀ P₀ᴴ) + Tr(P₁ P₁ᴴ)`. -/
theorem trace_purifiedState {G : Type*} [Fintype G] (P₀ P₁ : Matrix G G ℂ) :
    (purifiedState P₀ P₁).trace = (P₀ * P₀ᴴ).trace + (P₁ * P₁ᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.isValue, purifiedState_apply]
  norm_num

/-- `purifiedState P₀ P₁` is a density matrix whenever `P₀, P₁` are positive semidefinite with
`Tr(P₀²) = 1 / 2` and `Tr(P₁²) = 1 / 2`. -/
theorem isDensityMatrix_purifiedState {G : Type*} [Fintype G] [DecidableEq G]
    {P₀ P₁ : Matrix G G ℂ} (hP₀ : P₀.PosSemidef) (hP₁ : P₁.PosSemidef)
    (htr₀ : (P₀ ^ 2).trace = 1 / 2) (htr₁ : (P₁ ^ 2).trace = 1 / 2) :
    (purifiedState P₀ P₁).IsDensityMatrix := by
  refine isDensityMatrix_iff.mpr ⟨posSemidef_purifiedState P₀ P₁, ?_⟩
  rw [trace_purifiedState, hP₀.isHermitian.eq, hP₁.isHermitian.eq, ← sq, ← sq, htr₀, htr₁]
  norm_num

/-- Tracing out `G` from `purifiedState P₀ P₁` recovers the dephased Bell state with coherence
parameter `2 * Re Tr(P₀ P₁)`. -/
theorem partialTraceRight_purifiedState {G : Type*} [Fintype G] [DecidableEq G]
    {P₀ P₁ : Matrix G G ℂ} (hP₀ : P₀.PosSemidef) (hP₁ : P₁.PosSemidef)
    (htr₀ : (P₀ ^ 2).trace = 1 / 2) (htr₁ : (P₁ ^ 2).trace = 1 / 2) :
    (purifiedState P₀ P₁).partialTraceRight =
      dephasedBell (2 * RCLike.re (P₀ * P₁).trace) := by
  have htr01 : (P₀ * P₁).trace = (RCLike.re (P₀ * P₁).trace : ℂ) :=
    trace_mul_eq_ofReal_re_of_posSemidef hP₀ hP₁
  have htr10 : (P₁ * P₀).trace = (RCLike.re (P₀ * P₁).trace : ℂ) := by
    rw [trace_mul_comm]; exact htr01
  have h00 : (P₀ * P₀ᴴ).trace = 1 / 2 := by rw [hP₀.isHermitian.eq, ← sq, htr₀]
  have h11 : (P₁ * P₁ᴴ).trace = 1 / 2 := by rw [hP₁.isHermitian.eq, ← sq, htr₁]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [partialTraceRight_apply]
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp only [purifiedState_apply, dephasedBell_apply]
  all_goals try (simp; done)
  · simpa [Matrix.trace] using h00
  · rw [hP₁.isHermitian.eq]; simpa [Matrix.trace] using htr01
  · rw [hP₀.isHermitian.eq]; simpa [Matrix.trace] using htr10
  · simpa [Matrix.trace] using h11

/-- For positive semidefinite `P₀, P₁`, `0 ≤ 2 * Re Tr(P₀ P₁)`. -/
theorem two_mul_re_trace_mul_nonneg {G : Type*} [Fintype G]
    {P₀ P₁ : Matrix G G ℂ} (hP₀ : P₀.PosSemidef) (hP₁ : P₁.PosSemidef) :
    0 ≤ 2 * RCLike.re (P₀ * P₁).trace :=
  mul_nonneg zero_le_two (re_trace_mul_nonneg_of_posSemidef hP₀ hP₁)

/-- For positive semidefinite `P₀, P₁` with `Tr(P₀²) = 1 / 2` and `Tr(P₁²) = 1 / 2`,
`2 * Re Tr(P₀ P₁) ≤ 1`. -/
theorem two_mul_re_trace_mul_le_one {G : Type*} [Fintype G] [DecidableEq G]
    {P₀ P₁ : Matrix G G ℂ} (hP₀ : P₀.PosSemidef) (hP₁ : P₁.PosSemidef)
    (htr₀ : (P₀ ^ 2).trace = 1 / 2) (htr₁ : (P₁ ^ 2).trace = 1 / 2) :
    2 * RCLike.re (P₀ * P₁).trace ≤ 1 := by
  have hcs := re_trace_mul_le_sqrt_mul_of_posSemidef hP₀ hP₁
  have hr₀ : RCLike.re (P₀ * P₀).trace = 1 / 2 := by rw [← sq, htr₀]; norm_num
  have hr₁ : RCLike.re (P₁ * P₁).trace = 1 / 2 := by rw [← sq, htr₁]; norm_num
  rw [hr₀, hr₁, ← sq, Real.sqrt_sq (by norm_num)] at hcs
  linarith

/-- For Hermitian `P₀, P₁`, the `AE` marginal of `purifiedState P₀ P₁` is block-diagonal with
diagonal blocks `P₀²` and `P₁²`. -/
theorem reducedAE_purifiedState_submatrix {G : Type*} [Fintype G] [DecidableEq G]
    {P₀ P₁ : Matrix G G ℂ} (hP₀ : P₀.IsHermitian) (hP₁ : P₁.IsHermitian) :
    (reducedAE (purifiedState P₀ P₁)).submatrix (finTwoProdEquivSum G).symm
        (finTwoProdEquivSum G).symm =
      Matrix.fromBlocks (P₀ ^ 2) 0 0 (P₁ ^ 2) := by
  ext (g₁ | g₁) (g₂ | g₂) <;> simp [reducedAE_apply, hP₀.eq, hP₁.eq, sq]

/-- The `BE` marginal of `purifiedState P₀ P₁` equals its `AE` marginal. -/
theorem reducedBE_purifiedState_eq_reducedAE {G : Type*} [Fintype G]
    (P₀ P₁ : Matrix G G ℂ) :
    reducedBE (purifiedState P₀ P₁) = reducedAE (purifiedState P₀ P₁) := by
  ext ⟨b₁, g₁⟩ ⟨b₂, g₂⟩
  fin_cases b₁ <;> fin_cases b₂ <;> simp [reducedBE_apply, reducedAE_apply]

/-- For Hermitian `P₀, P₁`, the `E` marginal of `purifiedState P₀ P₁` equals `P₀² + P₁²`. -/
theorem reducedE_purifiedState {G : Type*} [Fintype G] [DecidableEq G]
    {P₀ P₁ : Matrix G G ℂ} (hP₀ : P₀.IsHermitian) (hP₁ : P₁.IsHermitian) :
    reducedE (purifiedState P₀ P₁) = P₀ ^ 2 + P₁ ^ 2 := by
  ext g₁ g₂
  simp [reducedE_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hP₀.eq, hP₁.eq, sq]

/-- For Hermitian `P₀, P₁`, `(purifiedKraus P₀ P₁)ᴴ * purifiedKraus P₀ P₁ = P₀² + P₁²`. -/
theorem conjTranspose_mul_self_purifiedKraus {G : Type*} [Fintype G] [DecidableEq G]
    {P₀ P₁ : Matrix G G ℂ} (hP₀ : P₀.IsHermitian) (hP₁ : P₁.IsHermitian) :
    (purifiedKraus P₀ P₁)ᴴ * purifiedKraus P₀ P₁ = P₀ ^ 2 + P₁ ^ 2 := by
  ext g₁ g₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp [conjTranspose_apply, ← hP₀.apply _ g₁, ← hP₁.apply _ g₁, sq, Matrix.mul_apply]

/-- The rank of `purifiedState P₀ P₁` is at most `Fintype.card G`. -/
theorem rank_purifiedState_le {G : Type*} [Fintype G] (P₀ P₁ : Matrix G G ℂ) :
    (purifiedState P₀ P₁).rank ≤ Fintype.card G := by
  rw [purifiedState_def]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height _)

/-- Product isometry `bellSubIsometry ⊗ₖ 1` embedding the Bell subspace `Fin 2 × G` into
`(Fin 2 × Fin 2) × G`. -/
def bellSubProdIsometry (G : Type*) [DecidableEq G] :
    Matrix ((Fin 2 × Fin 2) × G) (Fin 2 × G) ℂ :=
  bellSubIsometry ⊗ₖ (1 : Matrix G G ℂ)

theorem bellSubProdIsometry_def (G : Type*) [DecidableEq G] :
    bellSubProdIsometry G = bellSubIsometry ⊗ₖ (1 : Matrix G G ℂ) := by rfl

@[simp, grind =] theorem conjTranspose_mul_self_bellSubProdIsometry (G : Type*) [Fintype G]
    [DecidableEq G] :
    (bellSubProdIsometry G)ᴴ * bellSubProdIsometry G = 1 := by
  rw [bellSubProdIsometry_def, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, conjTranspose_mul_self_bellSubIsometry, Matrix.one_mul,
    one_kronecker_one]

private lemma conj_bellSubProdIsometry_apply {G : Type*} [Fintype G] [DecidableEq G]
    (B : Matrix (Fin 2 × G) (Fin 2 × G) ℂ) (a₁ b₁ a₂ b₂ : Fin 2) (g₁ g₂ : G) :
    (bellSubProdIsometry G * B * (bellSubProdIsometry G)ᴴ) ((a₁, b₁), g₁) ((a₂, b₂), g₂) =
      if a₁ = b₁ then if a₂ = b₂ then B (a₁, g₁) (a₂, g₂) else 0 else 0 := by
  have hentry (a b i : Fin 2) (x y : G) :
      bellSubProdIsometry G ((a, b), x) (i, y) =
        if a = i ∧ b = i ∧ x = y then 1 else 0 := by
    simp only [bellSubProdIsometry_def, kronecker_apply, bellSubIsometry_apply, Matrix.one_apply]
    split_ifs <;> simp_all
  have hconj (i : Fin 2) (y : G) (a b : Fin 2) (x : G) :
      (bellSubProdIsometry G)ᴴ (i, y) ((a, b), x) =
        if a = i ∧ b = i ∧ x = y then 1 else 0 := by
    rw [conjTranspose_apply, hentry]; split_ifs <;> simp
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, hentry, hconj, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp

/-- `purifiedState P₀ P₁` is supported on the Bell subspace `bellSubProdIsometry G`, where its
block restriction is `[P₀², P₀ P₁; P₁ P₀, P₁²]`. -/
theorem purifiedState_eq_conj_bellSub {G : Type*} [Fintype G] [DecidableEq G]
    {P₀ P₁ : Matrix G G ℂ} (hP₀ : P₀.IsHermitian) (hP₁ : P₁.IsHermitian) :
    purifiedState P₀ P₁ =
      bellSubProdIsometry G *
        ((Matrix.fromBlocks (P₀ ^ 2) (P₀ * P₁) (P₁ * P₀) (P₁ ^ 2)).submatrix
          (finTwoProdEquivSum G) (finTwoProdEquivSum G)) *
        (bellSubProdIsometry G)ᴴ := by
  ext ⟨⟨a₁, b₁⟩, g₁⟩ ⟨⟨a₂, b₂⟩, g₂⟩
  rw [conj_bellSubProdIsometry_apply]
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [hP₀.eq, hP₁.eq, sq]

/-- Conditional mutual information of `purifiedState P₀ P₁`:
`I(A : B | G)_φ = 2 S(P₀² ⊕ P₁²) - 2 S(P₀² + P₁²)`. -/
theorem condMutualInfo_purifiedState {G : Type*} [Fintype G] [DecidableEq G]
    {P₀ P₁ : Matrix G G ℂ} (hP₀ : P₀.PosSemidef) (hP₁ : P₁.PosSemidef) :
    condMutualInfo (purifiedState P₀ P₁) =
      2 * (Matrix.fromBlocks (P₀ ^ 2) 0 0 (P₁ ^ 2)).vonNeumannEntropyTwo -
        2 * (P₀ ^ 2 + P₁ ^ 2).vonNeumannEntropyTwo := by
  have hAE : (reducedAE (purifiedState P₀ P₁)).vonNeumannEntropyTwo =
      (Matrix.fromBlocks (P₀ ^ 2) 0 0 (P₁ ^ 2)).vonNeumannEntropyTwo := by
    rw [← Matrix.vonNeumannEntropyTwo_submatrix_equiv (finTwoProdEquivSum G).symm,
      reducedAE_purifiedState_submatrix hP₀.isHermitian hP₁.isHermitian]
  have hBE : (reducedBE (purifiedState P₀ P₁)).vonNeumannEntropyTwo =
      (Matrix.fromBlocks (P₀ ^ 2) 0 0 (P₁ ^ 2)).vonNeumannEntropyTwo := by
    rw [reducedBE_purifiedState_eq_reducedAE, hAE]
  have hABE : (purifiedState P₀ P₁).vonNeumannEntropyTwo =
      (P₀ ^ 2 + P₁ ^ 2).vonNeumannEntropyTwo := by
    rw [purifiedState_def, Matrix.vonNeumannEntropyTwo_def,
      Matrix.vonNeumannEntropy_mul_conjTranspose_eq,
      conjTranspose_mul_self_purifiedKraus hP₀.isHermitian hP₁.isHermitian,
      ← Matrix.vonNeumannEntropyTwo_def]
  have hE : (reducedE (purifiedState P₀ P₁)).vonNeumannEntropyTwo =
      (P₀ ^ 2 + P₁ ^ 2).vonNeumannEntropyTwo := by
    rw [reducedE_purifiedState hP₀.isHermitian hP₁.isHermitian]
  rw [condMutualInfo_def, hAE, hBE, hABE, hE]
  ring

end PurifiedBellState

section PurificationRepresentation

private lemma eq_zero_of_partialTraceRight_dephasedBell {c : ℝ} {D : ℕ}
    {ω : Matrix ((Fin 2 × Fin 2) × Fin D) ((Fin 2 × Fin 2) × Fin D) ℂ}
    (hω : ω.IsDensityMatrix) (htr : ω.partialTraceRight = dephasedBell c)
    {a₁ b₁ a₂ b₂ : Fin 2} (e₁ e₂ : Fin D) (h : a₁ ≠ b₁ ∨ a₂ ≠ b₂) :
    ω ((a₁, b₁), e₁) ((a₂, b₂), e₂) = 0 := by
  have hdiag_zero : ∀ a b : Fin 2, a ≠ b → ∀ e : Fin D, ω ((a, b), e) ((a, b), e) = 0 := by
    intro a b hab e
    have hdb : dephasedBell c (a, b) (a, b) = 0 := by fin_cases a <;> fin_cases b <;> simp_all
    have hsum : ∑ e' : Fin D, ω ((a, b), e') ((a, b), e') = 0 := by
      rw [← partialTraceRight_apply, htr, hdb]
    have hre_nn : ∀ e' : Fin D, 0 ≤ (ω ((a, b), e') ((a, b), e')).re := fun e' ↦
      (RCLike.nonneg_iff.mp hω.posSemidef.diag_nonneg).1
    have him : (ω ((a, b), e) ((a, b), e)).im = 0 :=
      (RCLike.nonneg_iff.mp hω.posSemidef.diag_nonneg).2
    have hre_sum : ∑ e' : Fin D, (ω ((a, b), e') ((a, b), e')).re = 0 := by
      simpa using congrArg Complex.re hsum
    exact Complex.ext ((Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦ hre_nn e').mp
      hre_sum e (Finset.mem_univ e)) him
  have hzero_col : ∀ a b : Fin 2, a ≠ b → ∀ e : Fin D, ∀ q, ω q ((a, b), e) = 0 := by
    intro a b hab e q
    let p : (Fin 2 × Fin 2) × Fin D := ((a, b), e)
    have hq : star (Pi.single p (1 : ℂ)) ⬝ᵥ ω *ᵥ Pi.single p 1 = 0 := by
      simp [p, hdiag_zero a b hab e]
    simpa [p, mulVec_single] using congrFun (hω.posSemidef.dotProduct_mulVec_zero_iff.mp hq) q
  rcases h with h1 | h2
  · have := hω.isHermitian.apply ((a₁, b₁), e₁) ((a₂, b₂), e₂)
    rw [hzero_col a₁ b₁ h1 e₁ ((a₂, b₂), e₂), star_zero] at this
    exact this.symm
  · exact hzero_col a₂ b₂ h2 e₂ ((a₁, b₁), e₁)

/-- Purification representation of any `D`-dimensional extension `ω` of `dephasedBell c`:
constructs operators `M₀, M₁ : Matrix (Fin D) (Fin 2 × Fin D) ℂ` representing the blocks of `ω`,
determines their traces, and expresses `condMutualInfo ω` in terms of `M₀` and `M₁`. -/
theorem exists_purification_operators {c : ℝ} {D : ℕ}
    {ω : Matrix ((Fin 2 × Fin 2) × Fin D) ((Fin 2 × Fin 2) × Fin D) ℂ}
    (hω : ω.IsDensityMatrix) (htr : ω.partialTraceRight = dephasedBell c) :
    ∃ M₀ M₁ : Matrix (Fin D) (Fin 2 × Fin D) ℂ,
      (∀ e₁ e₂, ω ((0, 0), e₁) ((0, 0), e₂) = (M₀ * M₀ᴴ) e₁ e₂) ∧
      (∀ e₁ e₂, ω ((1, 1), e₁) ((1, 1), e₂) = (M₁ * M₁ᴴ) e₁ e₂) ∧
      (∀ e₁ e₂, ω ((0, 0), e₁) ((1, 1), e₂) = (M₀ * M₁ᴴ) e₁ e₂) ∧
      (∀ e₁ e₂, ω ((1, 1), e₁) ((0, 0), e₂) = (M₁ * M₀ᴴ) e₁ e₂) ∧
      (∀ a₁ b₁ a₂ b₂ e₁ e₂, (a₁ ≠ b₁ ∨ a₂ ≠ b₂) → ω ((a₁, b₁), e₁) ((a₂, b₂), e₂) = 0) ∧
      (M₀ * M₀ᴴ).trace = 1 / 2 ∧
      (M₁ * M₁ᴴ).trace = 1 / 2 ∧
      (M₀ * M₁ᴴ).trace = (c : ℂ) / 2 ∧
      condMutualInfo ω =
        2 * (Matrix.fromBlocks (M₀ * M₀ᴴ) 0 0 (M₁ * M₁ᴴ)).vonNeumannEntropyTwo -
          (M₀ᴴ * M₀ + M₁ᴴ * M₁).vonNeumannEntropyTwo -
          (M₀ * M₀ᴴ + M₁ * M₁ᴴ).vonNeumannEntropyTwo := by
  let ι : Fin 2 × Fin D → (Fin 2 × Fin 2) × Fin D := fun (i, e) ↦ ((i, i), e)
  let ωSub : Matrix (Fin 2 × Fin D) (Fin 2 × Fin D) ℂ := ω.submatrix ι ι
  obtain ⟨A, hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp (hω.posSemidef.submatrix ι)
  let X : Matrix (Fin 2 × Fin D) (Fin 2 × Fin D) ℂ := Aᴴ
  have hX : X * Xᴴ = ωSub := by simpa [X] using hA.symm
  let M₀ : Matrix (Fin D) (Fin 2 × Fin D) ℂ := fun e f ↦ X (0, e) f
  let M₁ : Matrix (Fin D) (Fin 2 × Fin D) ℂ := fun e f ↦ X (1, e) f
  have h00 : ∀ e₁ e₂, ω ((0, 0), e₁) ((0, 0), e₂) = (M₀ * M₀ᴴ) e₁ e₂ := fun e₁ e₂ ↦ by
    have h := congrFun (congrFun hX (0, e₁)) (0, e₂); rw [Matrix.mul_apply] at h ⊢; exact h.symm
  have h11 : ∀ e₁ e₂, ω ((1, 1), e₁) ((1, 1), e₂) = (M₁ * M₁ᴴ) e₁ e₂ := fun e₁ e₂ ↦ by
    have h := congrFun (congrFun hX (1, e₁)) (1, e₂); rw [Matrix.mul_apply] at h ⊢; exact h.symm
  have h01 : ∀ e₁ e₂, ω ((0, 0), e₁) ((1, 1), e₂) = (M₀ * M₁ᴴ) e₁ e₂ := fun e₁ e₂ ↦ by
    have h := congrFun (congrFun hX (0, e₁)) (1, e₂); rw [Matrix.mul_apply] at h ⊢; exact h.symm
  have h10 : ∀ e₁ e₂, ω ((1, 1), e₁) ((0, 0), e₂) = (M₁ * M₀ᴴ) e₁ e₂ := fun e₁ e₂ ↦ by
    have h := congrFun (congrFun hX (1, e₁)) (0, e₂); rw [Matrix.mul_apply] at h ⊢; exact h.symm
  have hvanish : ∀ a₁ b₁ a₂ b₂ e₁ e₂, (a₁ ≠ b₁ ∨ a₂ ≠ b₂) →
      ω ((a₁, b₁), e₁) ((a₂, b₂), e₂) = 0 :=
    fun _ _ _ _ e₁ e₂ h ↦ eq_zero_of_partialTraceRight_dephasedBell hω htr e₁ e₂ h
  have htr00 : (M₀ * M₀ᴴ).trace = 1 / 2 := by
    simpa [partialTraceRight_apply, h00, Matrix.trace] using congrFun (congrFun htr (0, 0)) (0, 0)
  have htr11 : (M₁ * M₁ᴴ).trace = 1 / 2 := by
    simpa [partialTraceRight_apply, h11, Matrix.trace] using congrFun (congrFun htr (1, 1)) (1, 1)
  have htr01 : (M₀ * M₁ᴴ).trace = (c : ℂ) / 2 := by
    simpa [partialTraceRight_apply, h01, Matrix.trace] using congrFun (congrFun htr (0, 0)) (1, 1)
  have hω_conj : ω = bellSubProdIsometry (Fin D) * ωSub * (bellSubProdIsometry (Fin D))ᴴ := by
    ext ⟨⟨a₁, b₁⟩, e₁⟩ ⟨⟨a₂, b₂⟩, e₂⟩
    rw [conj_bellSubProdIsometry_apply]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp [ωSub, ι, hvanish]
  have hX_mul : Xᴴ * X = M₀ᴴ * M₀ + M₁ᴴ * M₁ := by
    ext f₁ f₂
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    rfl
  have hS_ABE : ω.vonNeumannEntropyTwo = (M₀ᴴ * M₀ + M₁ᴴ * M₁).vonNeumannEntropyTwo := by
    rw [hω_conj, vonNeumannEntropyTwo_conj_of_conjTranspose_mul_self
      (conjTranspose_mul_self_bellSubProdIsometry (Fin D)), ← hX,
      Matrix.vonNeumannEntropyTwo_def, Matrix.vonNeumannEntropy_mul_conjTranspose_eq, hX_mul,
      ← Matrix.vonNeumannEntropyTwo_def]
  have hAE_sub : (reducedAE ω).submatrix (finTwoProdEquivSum (Fin D)).symm
      (finTwoProdEquivSum (Fin D)).symm = Matrix.fromBlocks (M₀ * M₀ᴴ) 0 0 (M₁ * M₁ᴴ) := by
    ext (e₁ | e₁) (e₂ | e₂) <;> simp [reducedAE_apply, Fin.sum_univ_two, h00, h11, hvanish]
  have hBE_eq : reducedBE ω = reducedAE ω := by
    ext ⟨b₁, e₁⟩ ⟨b₂, e₂⟩
    fin_cases b₁ <;> fin_cases b₂ <;>
      simp [reducedBE_apply, reducedAE_apply, Fin.sum_univ_two, hvanish]
  have hS_AE : (reducedAE ω).vonNeumannEntropyTwo =
      (Matrix.fromBlocks (M₀ * M₀ᴴ) 0 0 (M₁ * M₁ᴴ)).vonNeumannEntropyTwo := by
    rw [← Matrix.vonNeumannEntropyTwo_submatrix_equiv (finTwoProdEquivSum (Fin D)).symm, hAE_sub]
  have hE_eq : reducedE ω = M₀ * M₀ᴴ + M₁ * M₁ᴴ := by
    ext e₁ e₂; simp [reducedE_apply, Fintype.sum_prod_type, Fin.sum_univ_two, h00, h11, hvanish]
  refine ⟨M₀, M₁, h00, h11, h01, h10, hvanish, htr00, htr11, htr01, ?_⟩
  rw [condMutualInfo_def, hBE_eq, hS_AE, hS_ABE, hE_eq]
  ring

/-- Lower bound on conditional mutual information for any extension `ω` of `dephasedBell c`:
`2 * (1 - binEntropy2 ((1 + c) / 2)) ≤ condMutualInfo ω`. -/
theorem two_mul_one_sub_binEntropy2_le_condMutualInfo {c : ℝ} {D : ℕ}
    {ω : Matrix ((Fin 2 × Fin 2) × Fin D) ((Fin 2 × Fin 2) × Fin D) ℂ}
    (hω : ω.IsDensityMatrix) (htr : ω.partialTraceRight = dephasedBell c) :
    2 * (1 - binEntropy2 ((1 + c) / 2)) ≤ condMutualInfo ω := by
  obtain ⟨M₀, M₁, h00, h11, h01, h10, hvanish, -, -, -, -⟩ :=
    exists_purification_operators hω htr
  let v : Matrix (((Fin 2 × Fin 2) × Fin D) × (Fin 2 × Fin D)) Unit ℂ :=
    fun (((a, b), e), f) _ ↦
      if a = 0 ∧ b = 0 then M₀ e f else if a = 1 ∧ b = 1 then M₁ e f else 0
  let ψ : Matrix (((Fin 2 × Fin 2) × Fin D) × (Fin 2 × Fin D))
      (((Fin 2 × Fin 2) × Fin D) × (Fin 2 × Fin D)) ℂ := v * vᴴ
  have hψ_entry (x y) : ψ x y = v x () * star (v y ()) := by
    dsimp only [ψ]; rw [Matrix.mul_apply, Fintype.sum_unique]; rfl
  have hψ_trR : ψ.partialTraceRight = ω := by
    ext ⟨⟨a₁, b₁⟩, e₁⟩ ⟨⟨a₂, b₂⟩, e₂⟩
    rw [partialTraceRight_apply]
    simp_rw [hψ_entry]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [v, h00, h11, h01, h10, hvanish, Matrix.mul_apply, conjTranspose_apply]
  have hψ_dm : ψ.IsDensityMatrix := by
    refine isDensityMatrix_iff.mpr ⟨posSemidef_self_mul_conjTranspose v, ?_⟩
    rw [← trace_partialTraceRight ψ, hψ_trR, hω.trace]
  let eB : (((Fin 2 × Fin D) × (Fin 2 × Fin D)) × Fin 2) ≃
      (((Fin 2 × Fin 2) × Fin D) × (Fin 2 × Fin D)) :=
    ⟨fun (((a, e), f), b) ↦ (((a, b), e), f), fun (((a, b), e), f) ↦ (((a, e), f), b),
      fun (((_, _), _), _) ↦ rfl, fun (((_, _), _), _) ↦ rfl⟩
  let ψAEFB := ψ.submatrix eB eB
  have hψAEFB_dm : ψAEFB.IsDensityMatrix := (isDensityMatrix_submatrix_equiv eB).mpr hψ_dm
  let ψAEF := ψAEFB.partialTraceRight
  have hψAEF_dm : ψAEF.IsDensityMatrix :=
    isDensityMatrix_iff.mpr ⟨hψAEFB_dm.posSemidef.partialTraceRight,
      (trace_partialTraceRight _).trans hψAEFB_dm.trace⟩
  have hψAEFB_L : ψAEFB.partialTraceLeft =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← partialTraceLeft_dephasedBell c]
    ext b₁ b₂
    rw [partialTraceLeft_apply, partialTraceLeft_apply, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← congrFun (congrFun htr (a, b₁)) (a, b₂), partialTraceRight_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simpa [ψAEFB, eB, partialTraceRight_apply] using
      congrFun (congrFun hψ_trR ((a, b₁), e)) ((a, b₂), e)
  have hS_AEF : ψAEF.vonNeumannEntropyTwo = 1 := by
    dsimp only [ψAEF, ψAEFB]
    rw [← vonNeumannEntropyTwo_partialTraceLeft_submatrix_rankOne eB (rfl : ψ = v * vᴴ)]
    exact (congrArg Matrix.vonNeumannEntropyTwo hψAEFB_L).trans
      vonNeumannEntropyTwo_half_one_finTwo
  let eAFE : ((Fin 2 × (Fin 2 × Fin D)) × Fin D) ≃ ((Fin 2 × Fin D) × (Fin 2 × Fin D)) :=
    ⟨fun ((a, f), e) ↦ ((a, e), f), fun ((a, e), f) ↦ ((a, f), e),
      fun ((_, _), _) ↦ rfl, fun ((_, _), _) ↦ rfl⟩
  let ψAFE := ψAEF.submatrix eAFE eAFE
  have hSSA1 := condMutualInfo_nonneg ((isDensityMatrix_submatrix_equiv eAFE).mpr hψAEF_dm)
  have hSSA2 := condMutualInfo_nonneg hψAEF_dm
  have hAFE_AE : reducedAE ψAFE = reducedAE ω := by
    ext ⟨a₁, e₁⟩ ⟨a₂, e₂⟩
    simp only [reducedAE_apply, ψAFE, ψAEF, ψAEFB, submatrix_apply, partialTraceRight_apply,
      eAFE, eB, Equiv.coe_fn_mk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← partialTraceRight_apply, hψ_trR]
  have hAFE_E : reducedE ψAFE = reducedE ω := by
    ext e₁ e₂
    rw [reducedE_apply, reducedE_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [ψAFE, ψAEF, ψAEFB, submatrix_apply, partialTraceRight_apply, eAFE, eB,
      Equiv.coe_fn_mk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← partialTraceRight_apply, hψ_trR]
  have hAFE_BE : reducedBE ψAFE =
      (reducedBE ψAEF).submatrix (Equiv.prodComm (Fin 2 × Fin D) (Fin D))
        (Equiv.prodComm (Fin 2 × Fin D) (Fin D)) := by
    ext ⟨f₁, e₁⟩ ⟨f₂, e₂⟩; simp [reducedBE_apply, ψAFE, eAFE]
  have hS_AFE : ψAFE.vonNeumannEntropyTwo = 1 := by
    rw [Matrix.vonNeumannEntropyTwo_submatrix_equiv, hS_AEF]
  have hS_FE : (reducedBE ψAFE).vonNeumannEntropyTwo =
      (reducedBE ψAEF).vonNeumannEntropyTwo := by
    rw [hAFE_BE, Matrix.vonNeumannEntropyTwo_submatrix_equiv]
  let eBE_AF : ((Fin 2 × Fin D) × (Fin 2 × (Fin 2 × Fin D))) ≃
      (((Fin 2 × Fin 2) × Fin D) × (Fin 2 × Fin D)) :=
    ⟨fun ((b, e), (a, f)) ↦ (((a, b), e), f), fun (((a, b), e), f) ↦ ((b, e), (a, f)),
      fun ((_, _), (_, _)) ↦ rfl, fun (((_, _), _), _) ↦ rfl⟩
  have hψBE_AF_R : (ψ.submatrix eBE_AF eBE_AF).partialTraceRight = reducedBE ω := by
    ext ⟨b₁, e₁⟩ ⟨b₂, e₂⟩
    rw [partialTraceRight_apply, Fintype.sum_prod_type, reducedBE_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simpa [eBE_AF] using congrFun (congrFun hψ_trR ((a, b₁), e₁)) ((a, b₂), e₂)
  have hψBE_AF_L : (ψ.submatrix eBE_AF eBE_AF).partialTraceLeft = reducedAE ψAEF := by
    ext ⟨a₁, f₁⟩ ⟨a₂, f₂⟩
    simp only [partialTraceLeft_apply, submatrix_apply, Fintype.sum_prod_type, eBE_AF,
      Equiv.coe_fn_mk, reducedAE_apply, ψAEF, ψAEFB, partialTraceRight_apply, eB]
    exact Finset.sum_comm
  have hS_AF : (reducedAE ψAEF).vonNeumannEntropyTwo = (reducedBE ω).vonNeumannEntropyTwo := by
    rw [← hψBE_AF_L,
      vonNeumannEntropyTwo_partialTraceLeft_submatrix_rankOne eBE_AF (rfl : ψ = v * vᴴ),
      hψBE_AF_R]
  have hAEF_E : reducedE ψAEF = ψ.partialTraceLeft := by
    ext f₁ f₂
    simp only [reducedE_apply, ψAEF, partialTraceRight_apply, ψAEFB, submatrix_apply, eB,
      Equiv.coe_fn_mk, partialTraceLeft_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  have hS_F : (reducedE ψAEF).vonNeumannEntropyTwo = ω.vonNeumannEntropyTwo := by
    rw [hAEF_E]
    change (v * vᴴ).partialTraceLeft.vonNeumannEntropyTwo = ω.vonNeumannEntropyTwo
    rw [vonNeumannEntropyTwo_partialTraceLeft_eq_partialTraceRight_of_rankOne]
    exact congrArg Matrix.vonNeumannEntropyTwo hψ_trR
  let eAB_EF : ((Fin 2 × Fin 2) × (Fin D × (Fin 2 × Fin D))) ≃
      (((Fin 2 × Fin 2) × Fin D) × (Fin 2 × Fin D)) :=
    ⟨fun ((a, b), (e, f)) ↦ (((a, b), e), f), fun (((a, b), e), f) ↦ ((a, b), (e, f)),
      fun ((_, _), (_, _)) ↦ rfl, fun (((_, _), _), _) ↦ rfl⟩
  have hψAB_EF_R : (ψ.submatrix eAB_EF eAB_EF).partialTraceRight = dephasedBell c := by
    ext x y
    rw [partialTraceRight_apply, Fintype.sum_prod_type, ← htr, partialTraceRight_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simpa [eAB_EF] using congrFun (congrFun hψ_trR (x, e)) (y, e)
  have hψAB_EF_L : (ψ.submatrix eAB_EF eAB_EF).partialTraceLeft = reducedBE ψAEF := by
    ext ⟨e₁, f₁⟩ ⟨e₂, f₂⟩
    simp only [partialTraceLeft_apply, submatrix_apply, Fintype.sum_prod_type, eAB_EF,
      Equiv.coe_fn_mk, reducedBE_apply, ψAEF, ψAEFB, partialTraceRight_apply, eB]
  have hS_EF : (reducedBE ψAEF).vonNeumannEntropyTwo = binEntropy2 ((1 + c) / 2) := by
    rw [← hψAB_EF_L,
      vonNeumannEntropyTwo_partialTraceLeft_submatrix_rankOne eAB_EF (rfl : ψ = v * vᴴ),
      hψAB_EF_R, vonNeumannEntropyTwo_dephasedBell]
  rw [condMutualInfo_def, hAFE_AE, hAFE_E, hS_AFE, hS_FE, hS_EF] at hSSA1
  rw [condMutualInfo_def, hS_AF, hS_F, hS_AEF, hS_EF] at hSSA2
  rw [condMutualInfo_def]
  linarith

/-- Strict positivity of conditional mutual information for any extension `ω` of `dephasedBell c`
when `0 < c`. -/
theorem condMutualInfo_pos_of_partialTraceRight_dephasedBell {c : ℝ} {D : ℕ}
    (hc₀ : 0 < c)
    {ω : Matrix ((Fin 2 × Fin 2) × Fin D) ((Fin 2 × Fin 2) × Fin D) ℂ}
    (hω : ω.IsDensityMatrix) (htr : ω.partialTraceRight = dephasedBell c) :
    0 < condMutualInfo ω :=
  lt_of_lt_of_le (mul_pos zero_lt_two (one_sub_binEntropy2_add_div_two_pos hc₀.ne'))
    (two_mul_one_sub_binEntropy2_le_condMutualInfo hω htr)

end PurificationRepresentation

section Symmetrization

private lemma inv_sqrt_two_mul_self :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul]
  congr 1
  rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]

/-- The direct-sum symmetrization operator `symmOp M = (1 / √2) (√(M Mᴴ) ⊕ √(Mᴴ M))`. -/
def symmOp {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    Matrix.fromBlocks (CFC.sqrt (M * Mᴴ)) 0 0 (CFC.sqrt (Mᴴ * M))

theorem symmOp_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) :
    symmOp M = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      Matrix.fromBlocks (CFC.sqrt (M * Mᴴ)) 0 0 (CFC.sqrt (Mᴴ * M)) := by rfl

/-- `symmOp M` is positive semidefinite for any complex matrix `M`. -/
theorem posSemidef_symmOp {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) : (symmOp M).PosSemidef := by
  have h1 : (CFC.sqrt (M * Mᴴ)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have h2 : (CFC.sqrt (Mᴴ * M)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hsmul : ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      Matrix.fromBlocks (CFC.sqrt (M * Mᴴ)) 0 0 (CFC.sqrt (Mᴴ * M)) =
      (1 / Real.sqrt 2 : ℝ) • Matrix.fromBlocks (CFC.sqrt (M * Mᴴ)) 0 0 (CFC.sqrt (Mᴴ * M)) := by
    ext i j; simp [Complex.real_smul]
  rw [symmOp_def, hsmul]
  exact (PosSemidef.fromBlocks_zero h1 h2).smul (by positivity)

/-- The square of `symmOp M` is `(1 / 2) (M Mᴴ) ⊕ (1 / 2) (Mᴴ M)`. -/
theorem symmOp_sq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) :
    (symmOp M) ^ 2 =
      Matrix.fromBlocks ((1 / 2 : ℝ) • (M * Mᴴ)) 0 0 ((1 / 2 : ℝ) • (Mᴴ * M)) := by
  have hsq1 : CFC.sqrt (M * Mᴴ) * CFC.sqrt (M * Mᴴ) = M * Mᴴ :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose M).nonneg
  have hsq2 : CFC.sqrt (Mᴴ * M) * CFC.sqrt (Mᴴ * M) = Mᴴ * M :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self M).nonneg
  rw [sq, symmOp_def, smul_mul_smul_comm, inv_sqrt_two_mul_self, fromBlocks_multiply, hsq1, hsq2]
  ext (i | i) (j | j) <;> simp [Complex.real_smul]

/-- The trace of `(symmOp M)²` equals `Tr(M Mᴴ)`. -/
theorem trace_symmOp_sq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) :
    ((symmOp M) ^ 2).trace = (M * Mᴴ).trace := by
  rw [symmOp_sq]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁,
    fromBlocks_apply₂₂, Matrix.smul_apply, Complex.real_smul, ← Finset.mul_sum]
  have htr : ∑ x : n, (Mᴴ * M) x x = ∑ x : m, (M * Mᴴ) x x := trace_mul_comm Mᴴ M
  rw [htr]; push_cast; ring

/-- `2 Re Tr(symmOp M₀ * symmOp M₁)` equals the sum of square-root traces. -/
theorem two_mul_re_trace_symmOp_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M₀ M₁ : Matrix m n ℂ) :
    2 * RCLike.re (symmOp M₀ * symmOp M₁).trace =
      RCLike.re (CFC.sqrt (M₀ * M₀ᴴ) * CFC.sqrt (M₁ * M₁ᴴ)).trace +
        RCLike.re (CFC.sqrt (M₀ᴴ * M₀) * CFC.sqrt (M₁ᴴ * M₁)).trace := by
  rw [symmOp_def, symmOp_def, smul_mul_smul_comm, inv_sqrt_two_mul_self, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, trace_smul, smul_eq_mul]
  have htr : (Matrix.fromBlocks (CFC.sqrt (M₀ * M₀ᴴ) * CFC.sqrt (M₁ * M₁ᴴ)) (0 : Matrix m n ℂ)
      (0 : Matrix n m ℂ) (CFC.sqrt (M₀ᴴ * M₀) * CFC.sqrt (M₁ᴴ * M₁))).trace =
      (CFC.sqrt (M₀ * M₀ᴴ) * CFC.sqrt (M₁ * M₁ᴴ)).trace +
        (CFC.sqrt (M₀ᴴ * M₀) * CFC.sqrt (M₁ᴴ * M₁)).trace := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [htr]
  change 2 * Complex.re (((1 / 2 : ℝ) : ℂ) * _) = Complex.re _ + Complex.re _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re]
  ring

/-- By the rectangular trace inequality, `2 ‖Tr(M₀ M₁ᴴ)‖ ≤ 2 Re Tr(symmOp M₀ * symmOp M₁)`. -/
theorem two_mul_norm_trace_mul_conjTranspose_le_two_mul_re_trace_symmOp
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M₀ M₁ : Matrix m n ℂ) :
    2 * ‖(M₀ * M₁ᴴ).trace‖ ≤ 2 * RCLike.re (symmOp M₀ * symmOp M₁).trace := by
  rw [two_mul_re_trace_symmOp_mul]
  exact two_mul_norm_trace_mul_conjTranspose_le M₀ M₁

private lemma vonNeumannEntropyTwo_symmOp_sq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {M : Matrix m n ℂ} (htr : (M * Mᴴ).trace = 1 / 2) :
    ((symmOp M) ^ 2).vonNeumannEntropyTwo = (M * Mᴴ).vonNeumannEntropyTwo + 1 / 2 := by
  have hR : (M * Mᴴ).IsHermitian := (posSemidef_self_mul_conjTranspose M).isHermitian
  have hL : (Mᴴ * M).IsHermitian := (posSemidef_conjTranspose_mul_self M).isHermitian
  have htrR : RCLike.re (M * Mᴴ).trace = 1 / 2 := by rw [htr]; norm_num
  have htrL : RCLike.re (Mᴴ * M).trace = 1 / 2 := by rw [trace_mul_comm, htr]; norm_num
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hhalf_ent : Real.negMulLog (1 / 2) / Real.log 2 * (1 / 2 : ℝ) = 1 / 4 := by
    rw [Real.negMulLog, one_div, Real.log_inv]; field_simp [hlog2]; norm_num
  rw [symmOp_sq, vonNeumannEntropyTwo_fromBlocks_zero (hR.smul (IsSelfAdjoint.all _))
    (hL.smul (IsSelfAdjoint.all _)), vonNeumannEntropyTwo_smul hR,
    vonNeumannEntropyTwo_smul hL, htrR, htrL, Matrix.vonNeumannEntropyTwo_def,
    Matrix.vonNeumannEntropy_mul_conjTranspose_eq M, ← Matrix.vonNeumannEntropyTwo_def, hhalf_ent]
  ring

/-- Conditional mutual information preservation for `purifiedState (symmOp M₀) (symmOp M₁)`. -/
theorem condMutualInfo_purifiedState_symmOp {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {M₀ M₁ : Matrix m n ℂ}
    (htr₀ : (M₀ * M₀ᴴ).trace = 1 / 2) (htr₁ : (M₁ * M₁ᴴ).trace = 1 / 2) :
    condMutualInfo (purifiedState (symmOp M₀) (symmOp M₁)) =
      2 * (Matrix.fromBlocks (M₀ * M₀ᴴ) 0 0 (M₁ * M₁ᴴ)).vonNeumannEntropyTwo -
        (M₀ᴴ * M₀ + M₁ᴴ * M₁).vonNeumannEntropyTwo -
        (M₀ * M₀ᴴ + M₁ * M₁ᴴ).vonNeumannEntropyTwo := by
  have hP₀ : (symmOp M₀).PosSemidef := posSemidef_symmOp M₀
  have hP₁ : (symmOp M₁).PosSemidef := posSemidef_symmOp M₁
  have hM₀R : (M₀ * M₀ᴴ).IsHermitian := (posSemidef_self_mul_conjTranspose M₀).isHermitian
  have hM₀L : (M₀ᴴ * M₀).IsHermitian := (posSemidef_conjTranspose_mul_self M₀).isHermitian
  have hM₁R : (M₁ * M₁ᴴ).IsHermitian := (posSemidef_self_mul_conjTranspose M₁).isHermitian
  have hM₁L : (M₁ᴴ * M₁).IsHermitian := (posSemidef_conjTranspose_mul_self M₁).isHermitian
  have htr₀_re : RCLike.re (M₀ * M₀ᴴ).trace = 1 / 2 := by rw [htr₀]; norm_num
  have htr₁_re : RCLike.re (M₁ * M₁ᴴ).trace = 1 / 2 := by rw [htr₁]; norm_num
  have htr₀L_re : RCLike.re (M₀ᴴ * M₀).trace = 1 / 2 := by rw [trace_mul_comm, htr₀]; norm_num
  have htr₁L_re : RCLike.re (M₁ᴴ * M₁).trace = 1 / 2 := by rw [trace_mul_comm, htr₁]; norm_num
  have hS_blocks :
      (Matrix.fromBlocks ((symmOp M₀) ^ 2) 0 0 ((symmOp M₁) ^ 2)).vonNeumannEntropyTwo =
        (Matrix.fromBlocks (M₀ * M₀ᴴ) 0 0 (M₁ * M₁ᴴ)).vonNeumannEntropyTwo + 1 := by
    rw [vonNeumannEntropyTwo_fromBlocks_zero (hP₀.pow 2).isHermitian (hP₁.pow 2).isHermitian,
      vonNeumannEntropyTwo_fromBlocks_zero hM₀R hM₁R, vonNeumannEntropyTwo_symmOp_sq htr₀,
      vonNeumannEntropyTwo_symmOp_sq htr₁]
    ring
  have hsum_sq : (symmOp M₀) ^ 2 + (symmOp M₁) ^ 2 =
      Matrix.fromBlocks ((1 / 2 : ℝ) • (M₀ * M₀ᴴ + M₁ * M₁ᴴ)) 0 0
        ((1 / 2 : ℝ) • (M₀ᴴ * M₀ + M₁ᴴ * M₁)) := by
    rw [symmOp_sq, symmOp_sq, fromBlocks_add, add_zero, zero_add, smul_add, smul_add]
  have hS_sum : ((symmOp M₀) ^ 2 + (symmOp M₁) ^ 2).vonNeumannEntropyTwo =
      1 + (1 / 2 : ℝ) * (M₀ * M₀ᴴ + M₁ * M₁ᴴ).vonNeumannEntropyTwo +
        (1 / 2 : ℝ) * (M₀ᴴ * M₀ + M₁ᴴ * M₁).vonNeumannEntropyTwo := by
    rw [hsum_sq]
    exact vonNeumannEntropyTwo_fromBlocks_half (hM₀R.add hM₁R) (hM₀L.add hM₁L)
      (by rw [trace_add, map_add, htr₀_re, htr₁_re]; norm_num)
      (by rw [trace_add, map_add, htr₀L_re, htr₁L_re]; norm_num)
  rw [condMutualInfo_purifiedState hP₀ hP₁, hS_blocks, hS_sum]
  ring

/-- Symmetrized operators theorem: given any `D`-dimensional density-matrix extension `ω` of
`dephasedBell c` (`0 < c`), there exist positive semidefinite operators `P₀, P₁` on
`Fin D ⊕ (Fin 2 × Fin D)` satisfying `Tr(P₀²) = Tr(P₁²) = 1 / 2`, `c ≤ 2 Re Tr(P₀ P₁) ≤ 1`,
`I(A : B | G)_{purifiedState P₀ P₁} = I(A : B | E)_ω`, and `0 < I(A : B | E)_ω`. -/
theorem exists_symmetrized_operators {c : ℝ} {D : ℕ} (hc₀ : 0 < c)
    {ω : Matrix ((Fin 2 × Fin 2) × Fin D) ((Fin 2 × Fin 2) × Fin D) ℂ}
    (hω : ω.IsDensityMatrix) (htr : ω.partialTraceRight = dephasedBell c) :
    ∃ P₀ P₁ : Matrix (Fin D ⊕ (Fin 2 × Fin D)) (Fin D ⊕ (Fin 2 × Fin D)) ℂ,
      P₀.PosSemidef ∧ P₁.PosSemidef ∧
      (P₀ ^ 2).trace = 1 / 2 ∧ (P₁ ^ 2).trace = 1 / 2 ∧
      c ≤ 2 * RCLike.re (P₀ * P₁).trace ∧
      2 * RCLike.re (P₀ * P₁).trace ≤ 1 ∧
      condMutualInfo (purifiedState P₀ P₁) = condMutualInfo ω ∧
      0 < condMutualInfo ω := by
  obtain ⟨M₀, M₁, -, -, -, -, -, htr₀, htr₁, htr01, hCMI⟩ :=
    exists_purification_operators hω htr
  let P₀ := symmOp M₀
  let P₁ := symmOp M₁
  have hP₀ : P₀.PosSemidef := posSemidef_symmOp M₀
  have hP₁ : P₁.PosSemidef := posSemidef_symmOp M₁
  have hP₀_tr : (P₀ ^ 2).trace = 1 / 2 := (trace_symmOp_sq M₀).trans htr₀
  have hP₁_tr : (P₁ ^ 2).trace = 1 / 2 := (trace_symmOp_sq M₁).trans htr₁
  have hc_le : c ≤ 2 * RCLike.re (P₀ * P₁).trace := by
    have hnorm : 2 * ‖(M₀ * M₁ᴴ).trace‖ = |c| := by
      rw [htr01, show (c : ℂ) / 2 = ((c / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_two]
      ring
    exact (le_abs_self c).trans <| hnorm ▸
      two_mul_norm_trace_mul_conjTranspose_le_two_mul_re_trace_symmOp M₀ M₁
  refine ⟨P₀, P₁, hP₀, hP₁, hP₀_tr, hP₁_tr, hc_le,
    two_mul_re_trace_mul_le_one hP₀ hP₁ hP₀_tr hP₁_tr,
    (condMutualInfo_purifiedState_symmOp htr₀ htr₁).trans hCMI.symm,
    condMutualInfo_pos_of_partialTraceRight_dephasedBell hc₀ hω htr⟩

end Symmetrization

end Papers.arxiv_2609_14031
