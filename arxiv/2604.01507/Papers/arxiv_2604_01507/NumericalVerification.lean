module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Roldan, "The Quantum Walk
   Characteristic Polynomial Distinguishes All Strongly Regular Graphs of Prime Order",
   arXiv:2604.01507 (v1), https://arxiv.org/abs/2604.01507. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2604_01507.BlockFormula

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Numerical Verification for Prime-Order Paley Graphs (Section 6, Tables 1 and 2)

Formalizes Section 6 and Tables 1 and 2 (`\label{tab:verification}`
and `\label{tab:paley13}`) of `arXiv:2604.01507v1` under standard Lean axioms, building on
`Papers.arxiv_2604_01507.BlockFormula`:

1. **Explicit `Paley(29)` and `Paley(41)` instances and general Paley eigenvalues**:
   `paley29Set`, `paley41Set`, equivalence with `ZMod.quadResidues`, `isSRGWith_paley29`,
   `isSRGWith_paley41`, and closed-form Paley strongly regular graph parameters
   `srgDiscriminant_paley`, `srgEigPos_paley`, `srgEigNeg_paley`, and
   `paley_normalized_eig_mem`.
2. **Verification items (i), (ii), (iii) for `p ∈ {13, 17, 29, 41}`**:
   - Item (i): `offDiagFrobeniusNormSq` and exact vanishing
     `offDiagFrobeniusNormSq_extDFT_conj_eq_zero` specialized to `13, 17, 29, 41`.
   - Item (ii): block characteristic polynomial formulas `charpoly_walkBlock_paley_zero`,
     `charpoly_walkBlock_paley`, `paley_charpoly_walkBlock`, and the concrete specializations for
     `p ∈ {13, 17, 29, 41}`.
   - Item (iii): exact Fourier inversion recovery of `S` directly from block characteristic
     polynomials (`fourier_inversion_from_charpoly_walkBlock`) specialized to
     `p ∈ {13, 17, 29, 41}`.
3. **Table 1 precision bounds**: certified `10⁻⁴` interval bounds for
   the normalized eigenvalues `(√p - 1) / (2k)` and `(-√p - 1) / (2k)` at `p ∈ {13, 17, 29, 41}`.
4. **Table 2 complete `j = 0..12` spectrum for `Paley(13)`**:
   exact cosine evaluation `stdAddChar_re_eq_cos`, strict sign proof
   `0 < (circulantAdjEig 13 paley13Set 1).re`, exact evaluation for all `j : ZMod 13`, `10⁻⁶`
   precision bounds, and connection to recovery from `(walkBlock 13 paley13Set j).charpoly`.

## Main declarations

- `Papers.arxiv_2604_01507.paley29Set`, `Papers.arxiv_2604_01507.paley29Set_eq_quadResidues`,
  `Papers.arxiv_2604_01507.isSymmLoopless_paley29Set`,
  `Papers.arxiv_2604_01507.isSRGWith_paley29`.
- `Papers.arxiv_2604_01507.paley41Set`, `Papers.arxiv_2604_01507.paley41Set_eq_quadResidues`,
  `Papers.arxiv_2604_01507.isSymmLoopless_paley41Set`,
  `Papers.arxiv_2604_01507.isSRGWith_paley41`.
- `Papers.arxiv_2604_01507.srgDiscriminant_paley`,
  `Papers.arxiv_2604_01507.srgEigPos_paley`, `Papers.arxiv_2604_01507.srgEigNeg_paley`,
  `Papers.arxiv_2604_01507.paley_normalized_eig_mem`.
- `Papers.arxiv_2604_01507.offDiagFrobeniusNormSq`,
  `Papers.arxiv_2604_01507.offDiagFrobeniusNormSq_extDFT_conj_eq_zero`,
  `Papers.arxiv_2604_01507.charpoly_walkBlock_paley`,
  `Papers.arxiv_2604_01507.paley_charpoly_walkBlock`,
  `Papers.arxiv_2604_01507.fourier_inversion_from_charpoly_walkBlock`.
- `Papers.arxiv_2604_01507.table1_paley13_eigPos_approx`,
  `Papers.arxiv_2604_01507.table1_paley13_eigNeg_approx`,
  `Papers.arxiv_2604_01507.table1_paley17_eigPos_approx`,
  `Papers.arxiv_2604_01507.table1_paley17_eigNeg_approx`,
  `Papers.arxiv_2604_01507.table1_paley29_eigPos_approx`,
  `Papers.arxiv_2604_01507.table1_paley29_eigNeg_approx`,
  `Papers.arxiv_2604_01507.table1_paley41_eigPos_approx`,
  `Papers.arxiv_2604_01507.table1_paley41_eigNeg_approx`.
- `Papers.arxiv_2604_01507.stdAddChar_re_eq_cos`,
  `Papers.arxiv_2604_01507.circulantAdjEig_paley13_one_re_pos`,
  `Papers.arxiv_2604_01507.circulantAdjEig_paley13_of_mem_qr`,
  `Papers.arxiv_2604_01507.circulantAdjEig_paley13_of_mem_qnr`,
  `Papers.arxiv_2604_01507.table2_paley13_zero`,
  `Papers.arxiv_2604_01507.table2_paley13_qr_approx`,
  `Papers.arxiv_2604_01507.table2_paley13_qnr_approx`.

## Source correspondence

Corresponds to Section 6, Table 1, and
Table 2 of `arXiv:2604.01507v1`:
- Paley graphs `p ∈ {13, 17, 29, 41}` and exact eigenvalues: `paley29Set`, `paley41Set`,
  `isSRGWith_paley29`, `isSRGWith_paley41`, `srgDiscriminant_paley`, `srgEigPos_paley`,
  `srgEigNeg_paley`, `paley_normalized_eig_mem`.
- Verification items (i), (ii), (iii): `offDiagFrobeniusNormSq_extDFT_conj_eq_zero` and
  `offDiagFrobeniusNormSq_paley*`, `charpoly_walkBlock_paley*` and `paley_charpoly_walkBlock`,
  `fourier_inversion_from_charpoly_walkBlock` and `recover_paley*Set_from_charpoly`.
- Table 1: `table1_paley*_eigPos_approx` and
  `table1_paley*_eigNeg_approx`.
- Table 2: `stdAddChar_re_eq_cos`, `circulantAdjEig_paley13_one_re_pos`,
  `circulantAdjEig_paley13_*`, `normalized_eig_paley13_*`, `table2_paley13_zero`,
  `table2_paley13_qr_approx`, `table2_paley13_qnr_approx`.

## Formalization Notes

In Table 1, the column headers `c_j^{(1)}` and `c_j^{(2)}` display
the negative values (`-0.3838`, `-0.3202`, `-0.2280`, `-0.1851`) in the `c_j^{(1)}` column and
the positive values (`0.2171`, `0.1952`, `0.1566`, `0.1351`) in the `c_j^{(2)}` column, which is
the reverse of the text formulas `c_j^{(1)} = (√p - 1)/(2k)` and `c_j^{(2)} = (-√p - 1)/(2k)` on
lines 557–558 of `qwalkRoldan.tex`. Note also that the floating-point off-diagonal Frobenius norms
reported in Table 1 reflect numerical rounding (`~10⁻¹³` to `10⁻¹²`), whereas the exact value is
identically `0`.
-/

public section

open Finset Matrix Polynomial
open scoped Matrix

namespace Papers.arxiv_2604_01507

/-! ### 1. Explicit `Paley(29)` and `Paley(41)` Graphs and General Paley Eigenvalues -/

section PaleyExplicitAndEigenvalues

/-- Nonzero quadratic residues modulo `29`. -/
@[expose]
def paley29Set : Finset (ZMod 29) :=
  {1, 4, 5, 6, 7, 9, 13, 16, 20, 22, 23, 24, 25, 28}

/-- Definitional unfolding of `paley29Set`. -/
theorem paley29Set_def :
    paley29Set = ({1, 4, 5, 6, 7, 9, 13, 16, 20, 22, 23, 24, 25, 28} : Finset (ZMod 29)) :=
  rfl

/-- `paley29Set` coincides with `ZMod.quadResidues 29`. -/
theorem paley29Set_eq_quadResidues : paley29Set = ZMod.quadResidues 29 := by
  ext x
  rw [ZMod.mem_quadResidues,
    @ZMod.isQuadResidue_iff_pow_sub_one_div_two_eq_one 29 ⟨by decide⟩ (by decide) x]
  revert x
  decide

/-- `paley29Set` is symmetric and loopless in `ZMod 29`. -/
theorem isSymmLoopless_paley29Set : IsSymmLoopless 29 paley29Set := by
  rw [paley29Set_eq_quadResidues]
  exact @isSymmLoopless_quadResidues 29 ⟨by decide⟩ (by decide)

/-- The Paley circulant graph over `ZMod 29` is strongly regular with parameters `(29, 14, 6, 7)`.
-/
theorem isSRGWith_paley29
    [DecidableRel (SimpleGraph.circulantGraph (paley29Set : Set (ZMod 29))).Adj] :
    (SimpleGraph.circulantGraph (paley29Set : Set (ZMod 29))).IsSRGWith 29 14 6 7 := by
  have h := @circulantGraph_quadResidues_isSRGWith 29 ⟨by decide⟩ (by decide) _
  simpa only [← paley29Set_eq_quadResidues] using h

/-- Nonzero quadratic residues modulo `41`. -/
@[expose]
def paley41Set : Finset (ZMod 41) :=
  {1, 2, 4, 5, 8, 9, 10, 16, 18, 20, 21, 23, 25, 31, 32, 33, 36, 37, 39, 40}

/-- Definitional unfolding of `paley41Set`. -/
theorem paley41Set_def :
    paley41Set =
      ({1, 2, 4, 5, 8, 9, 10, 16, 18, 20, 21, 23, 25, 31, 32, 33, 36, 37, 39, 40} :
        Finset (ZMod 41)) :=
  rfl

/-- `paley41Set` coincides with `ZMod.quadResidues 41`. -/
theorem paley41Set_eq_quadResidues : paley41Set = ZMod.quadResidues 41 := by
  ext x
  rw [ZMod.mem_quadResidues,
    @ZMod.isQuadResidue_iff_pow_sub_one_div_two_eq_one 41 ⟨by decide⟩ (by decide) x]
  revert x
  decide

/-- `paley41Set` is symmetric and loopless in `ZMod 41`. -/
theorem isSymmLoopless_paley41Set : IsSymmLoopless 41 paley41Set := by
  rw [paley41Set_eq_quadResidues]
  exact @isSymmLoopless_quadResidues 41 ⟨by decide⟩ (by decide)

/-- The Paley circulant graph over `ZMod 41` is strongly regular with parameters
`(41, 20, 9, 10)`. -/
theorem isSRGWith_paley41
    [DecidableRel (SimpleGraph.circulantGraph (paley41Set : Set (ZMod 41))).Adj] :
    (SimpleGraph.circulantGraph (paley41Set : Set (ZMod 41))).IsSRGWith 41 20 9 10 := by
  have h := @circulantGraph_quadResidues_isSRGWith 41 ⟨by decide⟩ (by decide) _
  simpa only [← paley41Set_eq_quadResidues] using h

private lemma paley_param_decomp {p : ℕ} (hp4 : p % 4 = 1) (hp5 : 5 ≤ p) :
    ∃ m : ℕ, 1 ≤ m ∧ p = 4 * m + 1 ∧ (p - 1) / 2 = 2 * m ∧
      (p - 5) / 4 = m - 1 ∧ (p - 1) / 4 = m := by
  refine ⟨(p - 1) / 4, by omega, by omega, by omega, by omega, rfl⟩

/-- Exact discriminant of a Paley strongly regular graph of order `p ≡ 1 [MOD 4]` (`5 ≤ p`):
`SimpleGraph.srgDiscriminant ((p - 1) / 2) ((p - 5) / 4) ((p - 1) / 4) = p`. -/
theorem srgDiscriminant_paley {p : ℕ} (hp4 : p % 4 = 1) (hp5 : 5 ≤ p) :
    SimpleGraph.srgDiscriminant ((p - 1) / 2) ((p - 5) / 4) ((p - 1) / 4) = p := by
  obtain ⟨m, hm1, rfl, hk, hℓ, hμ⟩ := paley_param_decomp hp4 hp5
  rw [SimpleGraph.srgDiscriminant_def, hk, hℓ, hμ]
  have hm_real : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
  rw [hm_real]
  push_cast
  ring

/-- Exact larger restricted eigenvalue of a Paley strongly regular graph of order `p ≡ 1 [MOD 4]`
(`5 ≤ p`):
`SimpleGraph.srgEigPos ((p - 1) / 2) ((p - 5) / 4) ((p - 1) / 4) = (Real.sqrt p - 1) / 2`. -/
theorem srgEigPos_paley {p : ℕ} (hp4 : p % 4 = 1) (hp5 : 5 ≤ p) :
    SimpleGraph.srgEigPos ((p - 1) / 2) ((p - 5) / 4) ((p - 1) / 4) = (Real.sqrt p - 1) / 2 := by
  obtain ⟨m, hm1, hp_eq, hk, hℓ, hμ⟩ := paley_param_decomp hp4 hp5
  rw [SimpleGraph.srgEigPos_def, srgDiscriminant_paley hp4 hp5, hℓ, hμ]
  have hm_real : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
  rw [hm_real]
  ring

/-- Exact smaller restricted eigenvalue of a Paley strongly regular graph of order `p ≡ 1 [MOD 4]`
(`5 ≤ p`):
`SimpleGraph.srgEigNeg ((p - 1) / 2) ((p - 5) / 4) ((p - 1) / 4) = (-Real.sqrt p - 1) / 2`. -/
theorem srgEigNeg_paley {p : ℕ} (hp4 : p % 4 = 1) (hp5 : 5 ≤ p) :
    SimpleGraph.srgEigNeg ((p - 1) / 2) ((p - 5) / 4) ((p - 1) / 4) = (-Real.sqrt p - 1) / 2 := by
  obtain ⟨m, hm1, hp_eq, hk, hℓ, hμ⟩ := paley_param_decomp hp4 hp5
  rw [SimpleGraph.srgEigNeg_def, srgDiscriminant_paley hp4 hp5, hℓ, hμ]
  have hm_real : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
  rw [hm_real]
  ring

private lemma five_le_of_prime_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    5 ≤ p := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  omega

/-- For any prime `p` with `p % 4 = 1` and any `j ≠ 0` in `ZMod p`, the normalized Fourier
coefficient `circulantAdjEig p (ZMod.quadResidues p) j / (ZMod.quadResidues p).card` equals either
`(Real.sqrt p - 1) / (2 * ((p - 1) / 2))` or `(-Real.sqrt p - 1) / (2 * ((p - 1) / 2))`. -/
theorem paley_normalized_eig_mem {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {j : ZMod p} (hj : j ≠ 0) :
    circulantAdjEig p (ZMod.quadResidues p) j / ((ZMod.quadResidues p).card : ℂ) =
        (((Real.sqrt p - 1) / (2 * ((p - 1) / 2 : ℕ)) : ℝ) : ℂ) ∨
      circulantAdjEig p (ZMod.quadResidues p) j / ((ZMod.quadResidues p).card : ℂ) =
        (((-Real.sqrt p - 1) / (2 * ((p - 1) / 2 : ℕ)) : ℝ) : ℂ) := by
  classical
  have hp5 : 5 ≤ p := five_le_of_prime_mod_four_eq_one hp4
  have hS : IsSymmLoopless p (ZMod.quadResidues p) := isSymmLoopless_quadResidues hp4
  have hSRG := circulantGraph_quadResidues_isSRGWith hp4
  have hμ : 0 < (p - 1) / 4 := by omega
  have hkn : (p - 1) / 2 + 1 < p := by omega
  have hcard : (ZMod.quadResidues p).card = (p - 1) / 2 :=
    ZMod.card_quadResidues_prime (by omega)
  have heig := circulantAdjEig_eq_srgEigPos_or_srgEigNeg hS hSRG hμ hkn hj
  rw [srgEigPos_paley hp4 hp5, srgEigNeg_paley hp4 hp5] at heig
  rw [hcard]
  rcases heig with hpos | hneg
  · left
    rw [hpos, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
    congr 1
    ring
  · right
    rw [hneg, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
    congr 1
    ring

end PaleyExplicitAndEigenvalues

/-! ### 2. Verification Items (i), (ii), and (iii) for `Paley(p)` (`p ∈ {13, 17, 29, 41}`) -/

section VerificationItems

/-- Sum of squared norms of entries strictly outside the block diagonal `p₁.1 = p₂.1`. -/
noncomputable def offDiagFrobeniusNormSq {p : ℕ} [NeZero p] (S : Finset (ZMod p))
    (M : Matrix (ZMod p × S) (ZMod p × S) ℂ) : ℝ :=
  ∑ p₁ : ZMod p × S, ∑ p₂ : ZMod p × S, if p₁.1 ≠ p₂.1 then ‖M p₁ p₂‖ ^ 2 else 0

/-- Definitional unfolding of `offDiagFrobeniusNormSq`. -/
theorem offDiagFrobeniusNormSq_def {p : ℕ} [NeZero p] (S : Finset (ZMod p)) :
    offDiagFrobeniusNormSq S =
      fun M : Matrix (ZMod p × S) (ZMod p × S) ℂ ↦
        ∑ p₁ : ZMod p × S, ∑ p₂ : ZMod p × S, if p₁.1 ≠ p₂.1 then ‖M p₁ p₂‖ ^ 2 else 0 := by
  rfl

/-- Evaluation formula for `offDiagFrobeniusNormSq`. -/
@[simp, grind =]
theorem offDiagFrobeniusNormSq_apply {p : ℕ} [NeZero p] (S : Finset (ZMod p))
    (M : Matrix (ZMod p × S) (ZMod p × S) ℂ) :
    offDiagFrobeniusNormSq S M =
      ∑ p₁ : ZMod p × S, ∑ p₂ : ZMod p × S, if p₁.1 ≠ p₂.1 then ‖M p₁ p₂‖ ^ 2 else 0 := by
  rfl

/-- Verification item (i): for any `p ≠ 0` and symmetric loopless `S : Finset (ZMod p)`, the
off-diagonal Frobenius norm squared of `extDFTMatrix p S * circulantQuantumWalk p S *
(extDFTMatrix p S)ᴴ` is identically `0`. -/
theorem offDiagFrobeniusNormSq_extDFT_conj_eq_zero {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) :
    offDiagFrobeniusNormSq S
        (extDFTMatrix p S * circulantQuantumWalk p S * (extDFTMatrix p S)ᴴ) = 0 := by
  rw [extDFTMatrix_conj_circulantQuantumWalk hS, offDiagFrobeniusNormSq_apply]
  refine Finset.sum_eq_zero fun p₁ _ ↦ Finset.sum_eq_zero fun p₂ _ ↦ ?_
  split_ifs with hne
  · rw [blockDiagWalk_apply, ite_eq_right hne, norm_zero, zero_pow two_ne_zero]
  · rfl

/-- Verification item (i) for `Paley(13)`: zero off-diagonal Frobenius norm squared (the Table 1
value `2.6e-13` reflects floating-point rounding of this exact zero). -/
theorem offDiagFrobeniusNormSq_paley13 :
    offDiagFrobeniusNormSq paley13Set
        (extDFTMatrix 13 paley13Set * circulantQuantumWalk 13 paley13Set *
          (extDFTMatrix 13 paley13Set)ᴴ) = 0 :=
  offDiagFrobeniusNormSq_extDFT_conj_eq_zero isSymmLoopless_paley13Set

/-- Verification item (i) for `Paley(17)`: zero off-diagonal Frobenius norm squared (the Table 1
value `6.2e-13` reflects floating-point rounding of this exact zero). -/
theorem offDiagFrobeniusNormSq_paley17 :
    offDiagFrobeniusNormSq paley17Set
        (extDFTMatrix 17 paley17Set * circulantQuantumWalk 17 paley17Set *
          (extDFTMatrix 17 paley17Set)ᴴ) = 0 :=
  offDiagFrobeniusNormSq_extDFT_conj_eq_zero isSymmLoopless_paley17Set

/-- Verification item (i) for `Paley(29)`: zero off-diagonal Frobenius norm squared (the Table 1
value `3.1e-12` reflects floating-point rounding of this exact zero). -/
theorem offDiagFrobeniusNormSq_paley29 :
    offDiagFrobeniusNormSq paley29Set
        (extDFTMatrix 29 paley29Set * circulantQuantumWalk 29 paley29Set *
          (extDFTMatrix 29 paley29Set)ᴴ) = 0 :=
  offDiagFrobeniusNormSq_extDFT_conj_eq_zero isSymmLoopless_paley29Set

/-- Verification item (i) for `Paley(41)`: zero off-diagonal Frobenius norm squared (the Table 1
value `8.2e-12` reflects floating-point rounding of this exact zero). -/
theorem offDiagFrobeniusNormSq_paley41 :
    offDiagFrobeniusNormSq paley41Set
        (extDFTMatrix 41 paley41Set * circulantQuantumWalk 41 paley41Set *
          (extDFTMatrix 41 paley41Set)ᴴ) = 0 :=
  offDiagFrobeniusNormSq_extDFT_conj_eq_zero isSymmLoopless_paley41Set

/-- Verification item (ii) at `j = 0` for any Paley graph of prime order `p ≡ 1 [MOD 4]`. -/
theorem charpoly_walkBlock_paley_zero {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    (walkBlock p (ZMod.quadResidues p) 0).charpoly =
      (Polynomial.X - 1) ^ ((p - 1) / 4 + 1) * (Polynomial.X + 1) ^ ((p - 1) / 4 - 1) := by
  have hp5 : 5 ≤ p := five_le_of_prime_mod_four_eq_one hp4
  have hS : IsSymmLoopless p (ZMod.quadResidues p) := isSymmLoopless_quadResidues hp4
  have hcard : (ZMod.quadResidues p).card = (p - 1) / 2 :=
    ZMod.card_quadResidues_prime (by omega)
  have hk : 2 ≤ (ZMod.quadResidues p).card := by omega
  have h := charpoly_walkBlock_zero hS hk
  rw [hcard, show (p - 1) / 2 / 2 = (p - 1) / 4 by omega] at h
  exact h

/-- Verification item (ii) at `j ≠ 0` for any Paley graph of prime order `p ≡ 1 [MOD 4]`. -/
theorem charpoly_walkBlock_paley {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {j : ZMod p} (hj : j ≠ 0) :
    (walkBlock p (ZMod.quadResidues p) j).charpoly =
      (Polynomial.X - 1) ^ ((p - 5) / 4) * (Polynomial.X + 1) ^ ((p - 5) / 4) *
        (Polynomial.X ^ 2 -
          Polynomial.C (2 * circulantAdjEig p (ZMod.quadResidues p) j /
            (((p - 1) / 2 : ℕ) : ℂ)) * Polynomial.X + 1) := by
  have hp5 : 5 ≤ p := five_le_of_prime_mod_four_eq_one hp4
  have hS : IsSymmLoopless p (ZMod.quadResidues p) := isSymmLoopless_quadResidues hp4
  have hcard : (ZMod.quadResidues p).card = (p - 1) / 2 :=
    ZMod.card_quadResidues_prime (by omega)
  have hk : 2 ≤ (ZMod.quadResidues p).card := by omega
  have h := charpoly_walkBlock hS hk hj
  rw [hcard, show ((p - 1) / 2 - 2) / 2 = (p - 5) / 4 by omega] at h
  exact h

/-- Explicit Paley dichotomy for `(walkBlock p (ZMod.quadResidues p) j).charpoly` (`j ≠ 0`): the
degree-`2` factor has middle coefficient `-2 * c_j` where `c_j` is either `(√p - 1) / (2k)` or
`(-√p - 1) / (2k)`. -/
theorem paley_charpoly_walkBlock {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {j : ZMod p} (hj : j ≠ 0) :
    (walkBlock p (ZMod.quadResidues p) j).charpoly =
        (Polynomial.X - 1) ^ ((p - 5) / 4) * (Polynomial.X + 1) ^ ((p - 5) / 4) *
          (Polynomial.X ^ 2 -
            Polynomial.C (2 * (((Real.sqrt p - 1) / (2 * ((p - 1) / 2 : ℕ)) : ℝ) : ℂ)) *
              Polynomial.X + 1) ∨
      (walkBlock p (ZMod.quadResidues p) j).charpoly =
        (Polynomial.X - 1) ^ ((p - 5) / 4) * (Polynomial.X + 1) ^ ((p - 5) / 4) *
          (Polynomial.X ^ 2 -
            Polynomial.C (2 * (((-Real.sqrt p - 1) / (2 * ((p - 1) / 2 : ℕ)) : ℝ) : ℂ)) *
              Polynomial.X + 1) := by
  have hp5 : 5 ≤ p := five_le_of_prime_mod_four_eq_one hp4
  have hcard : (ZMod.quadResidues p).card = (p - 1) / 2 :=
    ZMod.card_quadResidues_prime (by omega)
  have hmem := paley_normalized_eig_mem hp4 hj
  rw [hcard] at hmem
  have hchar := charpoly_walkBlock_paley hp4 hj
  have hdiv : 2 * circulantAdjEig p (ZMod.quadResidues p) j / (((p - 1) / 2 : ℕ) : ℂ) =
      2 * (circulantAdjEig p (ZMod.quadResidues p) j / (((p - 1) / 2 : ℕ) : ℂ)) := by
    ring
  rw [hdiv] at hchar
  rcases hmem with hpos | hneg
  · left; rwa [hpos] at hchar
  · right; rwa [hneg] at hchar

/-- Verification item (ii) at `j = 0` for `Paley(13)`. -/
theorem charpoly_walkBlock_paley13_zero :
    (walkBlock 13 paley13Set 0).charpoly =
      (Polynomial.X - 1) ^ 4 * (Polynomial.X + 1) ^ 2 := by
  rw [paley13Set_eq_quadResidues]
  exact @charpoly_walkBlock_paley_zero 13 ⟨by decide⟩ (by decide)

/-- Verification item (ii) at `j ≠ 0` for `Paley(13)`. -/
theorem charpoly_walkBlock_paley13 {j : ZMod 13} (hj : j ≠ 0) :
    (walkBlock 13 paley13Set j).charpoly =
      (Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2 *
        (Polynomial.X ^ 2 -
          Polynomial.C (2 * circulantAdjEig 13 paley13Set j / 6) * Polynomial.X + 1) := by
  rw [paley13Set_eq_quadResidues]
  simpa using @charpoly_walkBlock_paley 13 ⟨by decide⟩ (by decide) j hj

/-- Verification item (ii) at `j = 0` for `Paley(17)`. -/
theorem charpoly_walkBlock_paley17_zero :
    (walkBlock 17 paley17Set 0).charpoly =
      (Polynomial.X - 1) ^ 5 * (Polynomial.X + 1) ^ 3 := by
  rw [paley17Set_eq_quadResidues]
  exact @charpoly_walkBlock_paley_zero 17 ⟨by decide⟩ (by decide)

/-- Verification item (ii) at `j ≠ 0` for `Paley(17)`. -/
theorem charpoly_walkBlock_paley17 {j : ZMod 17} (hj : j ≠ 0) :
    (walkBlock 17 paley17Set j).charpoly =
      (Polynomial.X - 1) ^ 3 * (Polynomial.X + 1) ^ 3 *
        (Polynomial.X ^ 2 -
          Polynomial.C (2 * circulantAdjEig 17 paley17Set j / 8) * Polynomial.X + 1) := by
  rw [paley17Set_eq_quadResidues]
  simpa using @charpoly_walkBlock_paley 17 ⟨by decide⟩ (by decide) j hj

/-- Verification item (ii) at `j = 0` for `Paley(29)`. -/
theorem charpoly_walkBlock_paley29_zero :
    (walkBlock 29 paley29Set 0).charpoly =
      (Polynomial.X - 1) ^ 8 * (Polynomial.X + 1) ^ 6 := by
  rw [paley29Set_eq_quadResidues]
  exact @charpoly_walkBlock_paley_zero 29 ⟨by decide⟩ (by decide)

/-- Verification item (ii) at `j ≠ 0` for `Paley(29)`. -/
theorem charpoly_walkBlock_paley29 {j : ZMod 29} (hj : j ≠ 0) :
    (walkBlock 29 paley29Set j).charpoly =
      (Polynomial.X - 1) ^ 6 * (Polynomial.X + 1) ^ 6 *
        (Polynomial.X ^ 2 -
          Polynomial.C (2 * circulantAdjEig 29 paley29Set j / 14) * Polynomial.X + 1) := by
  rw [paley29Set_eq_quadResidues]
  simpa using @charpoly_walkBlock_paley 29 ⟨by decide⟩ (by decide) j hj

/-- Verification item (ii) at `j = 0` for `Paley(41)`. -/
theorem charpoly_walkBlock_paley41_zero :
    (walkBlock 41 paley41Set 0).charpoly =
      (Polynomial.X - 1) ^ 11 * (Polynomial.X + 1) ^ 9 := by
  rw [paley41Set_eq_quadResidues]
  exact @charpoly_walkBlock_paley_zero 41 ⟨by decide⟩ (by decide)

/-- Verification item (ii) at `j ≠ 0` for `Paley(41)`. -/
theorem charpoly_walkBlock_paley41 {j : ZMod 41} (hj : j ≠ 0) :
    (walkBlock 41 paley41Set j).charpoly =
      (Polynomial.X - 1) ^ 9 * (Polynomial.X + 1) ^ 9 *
        (Polynomial.X ^ 2 -
          Polynomial.C (2 * circulantAdjEig 41 paley41Set j / 20) * Polynomial.X + 1) := by
  rw [paley41Set_eq_quadResidues]
  simpa using @charpoly_walkBlock_paley 41 ⟨by decide⟩ (by decide) j hj

/-- Verification item (iii): for any prime `p`, symmetric loopless `S` with `2 ≤ S.card`, and any
`u : ZMod p`, recovering the normalized Fourier coefficients from `(walkBlock p S j).charpoly`
(`j ≠ 0`) via `neg_half_coeff_one_divByMonic_charpoly_walkBlock` and applying Fourier inversion
recovers the indicator `if u ∈ S then 1 else 0`. -/
theorem fourier_inversion_from_charpoly_walkBlock {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) (hk : 2 ≤ S.card) (u : ZMod p) :
    (p : ℂ)⁻¹ *
        ((S.card : ℂ) +
          ∑ j ∈ Finset.univ.erase (0 : ZMod p),
            (S.card : ℂ) *
              (-(((walkBlock p S j).charpoly /ₘ
                ((Polynomial.X - 1) ^ ((S.card - 2) / 2) *
                  (Polynomial.X + 1) ^ ((S.card - 2) / 2))).coeff 1) / 2) *
              ZMod.stdAddChar (-(j * u))) =
      if u ∈ S then 1 else 0 := by
  have hcard_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum :
      (∑ j ∈ Finset.univ.erase (0 : ZMod p),
        (S.card : ℂ) *
          (-(((walkBlock p S j).charpoly /ₘ
            ((Polynomial.X - 1) ^ ((S.card - 2) / 2) *
              (Polynomial.X + 1) ^ ((S.card - 2) / 2))).coeff 1) / 2) *
          ZMod.stdAddChar (-(j * u))) =
      ∑ j ∈ Finset.univ.erase (0 : ZMod p),
        circulantAdjEig p S j * ZMod.stdAddChar (-(j * u)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    rw [neg_half_coeff_one_divByMonic_charpoly_walkBlock hS hk hj0,
      mul_div_cancel₀ _ hcard_ne]
  rw [hsum]
  have hsplit :
      (S.card : ℂ) +
        ∑ j ∈ Finset.univ.erase (0 : ZMod p),
          circulantAdjEig p S j * ZMod.stdAddChar (-(j * u)) =
      ∑ j : ZMod p, circulantAdjEig p S j * ZMod.stdAddChar (-(j * u)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
      circulantAdjEig_zero, zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one]
  rw [hsplit]
  exact fourier_inversion_indicator p S u

/-- Verification item (iii) for `Paley(13)`: exact recovery of `paley13Set` from the block
characteristic polynomials `(walkBlock 13 paley13Set j).charpoly`. -/
theorem recover_paley13Set_from_charpoly (u : ZMod 13) :
    (13 : ℂ)⁻¹ *
        ((6 : ℂ) +
          ∑ j ∈ Finset.univ.erase (0 : ZMod 13),
            (6 : ℂ) *
              (-(((walkBlock 13 paley13Set j).charpoly /ₘ
                ((Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2)).coeff 1) / 2) *
              ZMod.stdAddChar (-(j * u))) =
      if u ∈ paley13Set then 1 else 0 := by
  have hcard : paley13Set.card = 6 := by decide
  have h := @fourier_inversion_from_charpoly_walkBlock 13 ⟨by decide⟩ paley13Set
    isSymmLoopless_paley13Set (by omega) u
  simpa only [hcard, Nat.cast_ofNat, show (6 - 2) / 2 = 2 by decide] using h

/-- Verification item (iii) for `Paley(17)`: exact recovery of `paley17Set` from the block
characteristic polynomials `(walkBlock 17 paley17Set j).charpoly`. -/
theorem recover_paley17Set_from_charpoly (u : ZMod 17) :
    (17 : ℂ)⁻¹ *
        ((8 : ℂ) +
          ∑ j ∈ Finset.univ.erase (0 : ZMod 17),
            (8 : ℂ) *
              (-(((walkBlock 17 paley17Set j).charpoly /ₘ
                ((Polynomial.X - 1) ^ 3 * (Polynomial.X + 1) ^ 3)).coeff 1) / 2) *
              ZMod.stdAddChar (-(j * u))) =
      if u ∈ paley17Set then 1 else 0 := by
  have hcard : paley17Set.card = 8 := by decide
  have h := @fourier_inversion_from_charpoly_walkBlock 17 ⟨by decide⟩ paley17Set
    isSymmLoopless_paley17Set (by omega) u
  simpa only [hcard, Nat.cast_ofNat, show (8 - 2) / 2 = 3 by decide] using h

/-- Verification item (iii) for `Paley(29)`: exact recovery of `paley29Set` from the block
characteristic polynomials `(walkBlock 29 paley29Set j).charpoly`. -/
theorem recover_paley29Set_from_charpoly (u : ZMod 29) :
    (29 : ℂ)⁻¹ *
        ((14 : ℂ) +
          ∑ j ∈ Finset.univ.erase (0 : ZMod 29),
            (14 : ℂ) *
              (-(((walkBlock 29 paley29Set j).charpoly /ₘ
                ((Polynomial.X - 1) ^ 6 * (Polynomial.X + 1) ^ 6)).coeff 1) / 2) *
              ZMod.stdAddChar (-(j * u))) =
      if u ∈ paley29Set then 1 else 0 := by
  have hcard : paley29Set.card = 14 := by decide
  have h := @fourier_inversion_from_charpoly_walkBlock 29 ⟨by decide⟩ paley29Set
    isSymmLoopless_paley29Set (by omega) u
  simpa only [hcard, Nat.cast_ofNat, show (14 - 2) / 2 = 6 by decide] using h

/-- Verification item (iii) for `Paley(41)`: exact recovery of `paley41Set` from the block
characteristic polynomials `(walkBlock 41 paley41Set j).charpoly`. -/
theorem recover_paley41Set_from_charpoly (u : ZMod 41) :
    (41 : ℂ)⁻¹ *
        ((20 : ℂ) +
          ∑ j ∈ Finset.univ.erase (0 : ZMod 41),
            (20 : ℂ) *
              (-(((walkBlock 41 paley41Set j).charpoly /ₘ
                ((Polynomial.X - 1) ^ 9 * (Polynomial.X + 1) ^ 9)).coeff 1) / 2) *
              ZMod.stdAddChar (-(j * u))) =
      if u ∈ paley41Set then 1 else 0 := by
  have hcard : paley41Set.card = 20 := by decide
  have h := @fourier_inversion_from_charpoly_walkBlock 41 ⟨by decide⟩ paley41Set
    isSymmLoopless_paley41Set (by omega) u
  simpa only [hcard, Nat.cast_ofNat, show (20 - 2) / 2 = 9 by decide] using h

end VerificationItems

/-! ### 3. Table 1 Precision Bounds -/

section Table1Bounds

private lemma real_sqrt_bounds {p : ℕ} {a b : ℝ} (ha : 0 ≤ a) (ha2 : a ^ 2 < p)
    (hb : 0 ≤ b) (hb2 : (p : ℝ) < b ^ 2) :
    a < Real.sqrt p ∧ Real.sqrt p < b := by
  refine ⟨?_, (Real.sqrt_lt (Nat.cast_nonneg p) hb).mpr hb2⟩
  rw [← Real.sqrt_sq ha]
  exact Real.sqrt_lt_sqrt (sq_nonneg a) ha2

private lemma sqrt13_bounds : (3.60555 : ℝ) < Real.sqrt 13 ∧ Real.sqrt 13 < 3.605555 :=
  real_sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma sqrt17_bounds : (4.1231 : ℝ) < Real.sqrt 17 ∧ Real.sqrt 17 < 4.1232 :=
  real_sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma sqrt29_bounds : (5.3851 : ℝ) < Real.sqrt 29 ∧ Real.sqrt 29 < 5.3852 :=
  real_sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma sqrt41_bounds : (6.4031 : ℝ) < Real.sqrt 41 ∧ Real.sqrt 41 < 6.4032 :=
  real_sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Table 1 (`p = 13, k = 6`): `(√13 - 1) / 12` matches `0.2171` (displayed in the `c_j^{(2)}`
column due to swapped table headers relative to lines 557–558) within `10⁻⁴`. -/
theorem table1_paley13_eigPos_approx : |(Real.sqrt 13 - 1) / 12 - 0.2171| < 1e-4 := by
  have ⟨hlo, hhi⟩ := sqrt13_bounds
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- Table 1 (`p = 13, k = 6`): `(-√13 - 1) / 12` matches `-0.3838` (displayed in the `c_j^{(1)}`
column due to swapped table headers relative to lines 557–558) within `10⁻⁴`. -/
theorem table1_paley13_eigNeg_approx : |(-Real.sqrt 13 - 1) / 12 - (-0.3838)| < 1e-4 := by
  have ⟨hlo, hhi⟩ := sqrt13_bounds
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- Table 1 (`p = 17, k = 8`): `(√17 - 1) / 16` matches `0.1952` (displayed in the `c_j^{(2)}`
column due to swapped table headers relative to lines 557–558) within `10⁻⁴`. -/
theorem table1_paley17_eigPos_approx : |(Real.sqrt 17 - 1) / 16 - 0.1952| < 1e-4 := by
  have ⟨hlo, hhi⟩ := sqrt17_bounds
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- Table 1 (`p = 17, k = 8`): `(-√17 - 1) / 16` matches `-0.3202` (displayed in the `c_j^{(1)}`
column due to swapped table headers relative to lines 557–558) within `10⁻⁴`. -/
theorem table1_paley17_eigNeg_approx : |(-Real.sqrt 17 - 1) / 16 - (-0.3202)| < 1e-4 := by
  have ⟨hlo, hhi⟩ := sqrt17_bounds
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- Table 1 (`p = 29, k = 14`): `(√29 - 1) / 28` matches `0.1566` (displayed in the `c_j^{(2)}`
column due to swapped table headers relative to lines 557–558) within `10⁻⁴`. -/
theorem table1_paley29_eigPos_approx : |(Real.sqrt 29 - 1) / 28 - 0.1566| < 1e-4 := by
  have ⟨hlo, hhi⟩ := sqrt29_bounds
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- Table 1 (`p = 29, k = 14`): `(-√29 - 1) / 28` matches `-0.2280` (displayed in the `c_j^{(1)}`
column due to swapped table headers relative to lines 557–558) within `10⁻⁴`. -/
theorem table1_paley29_eigNeg_approx : |(-Real.sqrt 29 - 1) / 28 - (-0.2280)| < 1e-4 := by
  have ⟨hlo, hhi⟩ := sqrt29_bounds
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- Table 1 (`p = 41, k = 20`): `(√41 - 1) / 40` matches `0.1351` (displayed in the `c_j^{(2)}`
column due to swapped table headers relative to lines 557–558) within `10⁻⁴`. -/
theorem table1_paley41_eigPos_approx : |(Real.sqrt 41 - 1) / 40 - 0.1351| < 1e-4 := by
  have ⟨hlo, hhi⟩ := sqrt41_bounds
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- Table 1 (`p = 41, k = 20`): `(-√41 - 1) / 40` matches `-0.1851` (displayed in the `c_j^{(1)}`
column due to swapped table headers relative to lines 557–558) within `10⁻⁴`. -/
theorem table1_paley41_eigNeg_approx : |(-Real.sqrt 41 - 1) / 40 - (-0.1851)| < 1e-4 := by
  have ⟨hlo, hhi⟩ := sqrt41_bounds
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

end Table1Bounds

/-! ### 4. Table 2 Complete `j = 0..12` Spectrum for `Paley(13)` -/

section Table2Paley13

/-- Real part of the standard additive character over `ZMod p` in terms of `Real.cos`. -/
theorem stdAddChar_re_eq_cos {p : ℕ} [NeZero p] (x : ZMod p) :
    (ZMod.stdAddChar x : ℂ).re = Real.cos (2 * Real.pi * (x.val : ℝ) / p) := by
  have hx : x = ((x.val : ℤ) : ZMod p) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  conv_lhs => rw [hx, ZMod.stdAddChar_coe]
  have hexp :
      (2 * Real.pi * Complex.I * ((x.val : ℤ) : ℂ) / (p : ℂ)) =
        ((2 * Real.pi * (x.val : ℝ) / p : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]

/-- Exact positivity `(circulantAdjEig 13 paley13Set 1).re > 0`, established via elementary cosine
bounds on `[0, π]`. -/
theorem circulantAdjEig_paley13_one_re_pos :
    0 < (circulantAdjEig 13 paley13Set 1).re := by
  have hset : paley13Set = ({1, 3, 4, 9, 10, 12} : Finset (ZMod 13)) := paley13Set_def
  rw [circulantAdjEig_def, hset]
  simp only [one_mul]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Complex.add_re, stdAddChar_re_eq_cos, Nat.cast_ofNat]
  rw [show (1 : ZMod 13).val = 1 by decide, show (3 : ZMod 13).val = 3 by decide,
    show (4 : ZMod 13).val = 4 by decide, show (9 : ZMod 13).val = 9 by decide,
    show (10 : ZMod 13).val = 10 by decide, show (12 : ZMod 13).val = 12 by decide]
  simp only [Nat.cast_ofNat, Nat.cast_one]
  have hc12 :
      Real.cos (2 * Real.pi * 12 / 13) = Real.cos (2 * Real.pi / 13) := by
    rw [show 2 * Real.pi * 12 / 13 = 2 * Real.pi - 2 * Real.pi / 13 by ring,
      Real.cos_two_pi_sub]
  have hc10 :
      Real.cos (2 * Real.pi * 10 / 13) = Real.cos (6 * Real.pi / 13) := by
    rw [show 2 * Real.pi * 10 / 13 = 2 * Real.pi - 6 * Real.pi / 13 by ring,
      Real.cos_two_pi_sub]
  have hc9 :
      Real.cos (2 * Real.pi * 9 / 13) = -Real.cos (5 * Real.pi / 13) := by
    rw [show 2 * Real.pi * 9 / 13 = 2 * Real.pi - 8 * Real.pi / 13 by ring,
      Real.cos_two_pi_sub,
      show 8 * Real.pi / 13 = Real.pi - 5 * Real.pi / 13 by ring,
      Real.cos_pi_sub]
  have hc3 : 2 * Real.pi * 3 / 13 = 6 * Real.pi / 13 := by ring
  have hc4 : 2 * Real.pi * 4 / 13 = 8 * Real.pi / 13 := by ring
  have hc8 : Real.cos (8 * Real.pi / 13) = -Real.cos (5 * Real.pi / 13) := by
    rw [show 8 * Real.pi / 13 = Real.pi - 5 * Real.pi / 13 by ring, Real.cos_pi_sub]
  rw [hc12, hc10, hc9, hc3, hc4, hc8, mul_one]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hb1 : 1 / 2 < Real.cos (2 * Real.pi / 13) := by
    have hcos_lt : Real.cos (Real.pi / 4) < Real.cos (2 * Real.pi / 13) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    rw [Real.cos_pi_div_four] at hcos_lt
    linarith
  have hb2 : 0 < Real.cos (6 * Real.pi / 13) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hb3 : Real.cos (5 * Real.pi / 13) < 1 / 2 := by
    have hcos_lt : Real.cos (5 * Real.pi / 13) < Real.cos (Real.pi / 3) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
    rwa [Real.cos_pi_div_three] at hcos_lt
  linarith

/-- Principal adjacency eigenvalue of `Paley(13)` at `j = 0`. -/
theorem circulantAdjEig_paley13_zero :
    circulantAdjEig 13 paley13Set 0 = 6 := by
  rw [circulantAdjEig_zero, show paley13Set.card = 6 by decide, Nat.cast_ofNat]

/-- Normalized principal Fourier coefficient of `Paley(13)` at `j = 0`. -/
theorem normalized_eig_paley13_zero :
    circulantAdjEig 13 paley13Set 0 / (paley13Set.card : ℂ) = 1 := by
  rw [circulantAdjEig_paley13_zero, show paley13Set.card = 6 by decide]
  norm_num

private lemma circulantAdjEig_paley13_one :
    circulantAdjEig 13 paley13Set 1 = (((Real.sqrt 13 - 1) / 2 : ℝ) : ℂ) := by
  have heig := circulantAdjEig_eq_srgEigPos_or_srgEigNeg isSymmLoopless_paley13Set
    isSRGWith_paley13 (by norm_num) (by norm_num) (by decide : (1 : ZMod 13) ≠ 0)
  rw [srgEigPos_paley (p := 13) (by decide) (by decide),
    srgEigNeg_paley (p := 13) (by decide) (by decide)] at heig
  rcases heig with hpos | hneg
  · exact hpos
  · exfalso
    have hre := congrArg Complex.re hneg
    rw [Complex.ofReal_re] at hre
    have hpos_re := circulantAdjEig_paley13_one_re_pos
    have ⟨hlo, _⟩ := sqrt13_bounds
    linarith

private lemma paley13Set_image_mul_qr {j : ZMod 13} (hj : j ∈ paley13Set) :
    paley13Set.image (fun s ↦ j * s) = paley13Set := by
  revert j hj
  decide

/-- Exact adjacency eigenvalue of `Paley(13)` for all quadratic residue frequencies
`j ∈ paley13Set = {1, 3, 4, 9, 10, 12}`. -/
theorem circulantAdjEig_paley13_of_mem_qr {j : ZMod 13} (hj : j ∈ paley13Set) :
    circulantAdjEig 13 paley13Set j = (((Real.sqrt 13 - 1) / 2 : ℝ) : ℂ) := by
  have himg := paley13Set_image_mul_qr hj
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hj0 : j ≠ 0 := fun h0 ↦ isSymmLoopless_paley13Set.1 (h0 ▸ hj)
  have hsum : circulantAdjEig 13 paley13Set j = circulantAdjEig 13 paley13Set 1 := by
    rw [circulantAdjEig_def, circulantAdjEig_def]
    simp only [one_mul]
    rw [← Finset.sum_image (f := fun x : ZMod 13 ↦ (ZMod.stdAddChar x : ℂ))
      (g := fun s : ZMod 13 ↦ j * s) (fun s₁ _ s₂ _ h ↦ mul_left_cancel₀ hj0 h), himg]
  exact hsum.trans circulantAdjEig_paley13_one

/-- Normalized Fourier coefficient of `Paley(13)` for all quadratic residue frequencies
`j ∈ paley13Set = {1, 3, 4, 9, 10, 12}`. -/
theorem normalized_eig_paley13_of_mem_qr {j : ZMod 13} (hj : j ∈ paley13Set) :
    circulantAdjEig 13 paley13Set j / (paley13Set.card : ℂ) =
      (((Real.sqrt 13 - 1) / 12 : ℝ) : ℂ) := by
  rw [circulantAdjEig_paley13_of_mem_qr hj, show paley13Set.card = 6 by decide]
  push_cast
  ring

/-- Explicit enumeration of the nonzero quadratic nonresidues modulo `13`. -/
theorem quadNonresidues_13_eq :
    ZMod.quadNonresidues 13 = ({2, 5, 6, 7, 8, 11} : Finset (ZMod 13)) := by
  ext x
  rw [ZMod.mem_quadNonresidues,
    @ZMod.isQuadNonresidue_iff_pow_sub_one_div_two_eq_neg_one 13 ⟨by decide⟩ (by decide) x]
  revert x
  decide

private lemma paley13Set_image_mul_qnr {j : ZMod 13}
    (hj : j ∈ ({2, 5, 6, 7, 8, 11} : Finset (ZMod 13))) :
    paley13Set.image (fun s ↦ j * s) = ({2, 5, 6, 7, 8, 11} : Finset (ZMod 13)) := by
  revert j hj
  decide

private lemma paley13Set_union_qnr :
    paley13Set ∪ ({2, 5, 6, 7, 8, 11} : Finset (ZMod 13)) =
      Finset.univ.erase (0 : ZMod 13) := by
  decide

private lemma paley13Set_disjoint_qnr :
    Disjoint paley13Set ({2, 5, 6, 7, 8, 11} : Finset (ZMod 13)) := by
  decide

/-- Exact adjacency eigenvalue of `Paley(13)` for all quadratic nonresidue frequencies
`j ∈ ZMod.quadNonresidues 13 = {2, 5, 6, 7, 8, 11}`. -/
theorem circulantAdjEig_paley13_of_mem_qnr {j : ZMod 13}
    (hj : j ∈ ZMod.quadNonresidues 13) :
    circulantAdjEig 13 paley13Set j = (((-Real.sqrt 13 - 1) / 2 : ℝ) : ℂ) := by
  have hj_mem : j ∈ ({2, 5, 6, 7, 8, 11} : Finset (ZMod 13)) := by
    rwa [← quadNonresidues_13_eq]
  have himg := paley13Set_image_mul_qnr hj_mem
  have h1ne0 : (1 : ZMod 13) ≠ 0 := by decide
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact ZMod.not_isQuadNonresidue_zero (ZMod.mem_quadNonresidues.mp hj)
  have hsum_all : (∑ x : ZMod 13, (ZMod.stdAddChar x : ℂ)) = 0 := by
    have h := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 13 h1ne0)
    simpa only [AddChar.mulShift_apply, one_mul] using h
  have hsum_erase : (∑ x ∈ Finset.univ.erase (0 : ZMod 13), (ZMod.stdAddChar x : ℂ)) = -1 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : ZMod 13)), hsum_all,
      AddChar.map_zero_eq_one, zero_sub]
  have h1 : circulantAdjEig 13 paley13Set 1 = ∑ s ∈ paley13Set, (ZMod.stdAddChar s : ℂ) := by
    rw [circulantAdjEig_def]
    simp only [one_mul]
  have hj_sum : circulantAdjEig 13 paley13Set j =
      ∑ s ∈ ({2, 5, 6, 7, 8, 11} : Finset (ZMod 13)), (ZMod.stdAddChar s : ℂ) := by
    rw [circulantAdjEig_def, ← himg,
      Finset.sum_image (fun s₁ _ s₂ _ h ↦ mul_left_cancel₀ hj0 h)]
  have hadd : circulantAdjEig 13 paley13Set 1 + circulantAdjEig 13 paley13Set j = -1 := by
    rw [h1, hj_sum, ← Finset.sum_union paley13Set_disjoint_qnr, paley13Set_union_qnr, hsum_erase]
  rw [circulantAdjEig_paley13_one] at hadd
  have hsub : circulantAdjEig 13 paley13Set j = -1 - (((Real.sqrt 13 - 1) / 2 : ℝ) : ℂ) :=
    eq_sub_of_add_eq' hadd
  rw [hsub]
  push_cast
  ring

/-- Normalized Fourier coefficient of `Paley(13)` for all quadratic nonresidue frequencies
`j ∈ ZMod.quadNonresidues 13 = {2, 5, 6, 7, 8, 11}`. -/
theorem normalized_eig_paley13_of_mem_qnr {j : ZMod 13}
    (hj : j ∈ ZMod.quadNonresidues 13) :
    circulantAdjEig 13 paley13Set j / (paley13Set.card : ℂ) =
      (((-Real.sqrt 13 - 1) / 12 : ℝ) : ℂ) := by
  rw [circulantAdjEig_paley13_of_mem_qnr hj, show paley13Set.card = 6 by decide]
  push_cast
  ring

/-- Table 2 (`j = 0`) for `Paley(13)`: both `A_hat(0) / 6` and the value recovered from
`(walkBlock 13 paley13Set 0).charpoly` equal `1`. -/
theorem table2_paley13_zero :
    circulantAdjEig 13 paley13Set 0 / (paley13Set.card : ℂ) = 1 ∧
      -(((walkBlock 13 paley13Set 0).charpoly /ₘ
        ((Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2)).coeff 1) / 2 = 1 := by
  refine ⟨normalized_eig_paley13_zero, ?_⟩
  have hmonic :
      ((Polynomial.X - (1 : Polynomial ℂ)) ^ 2 *
        (Polynomial.X + (1 : Polynomial ℂ)) ^ 2).Monic := by
    refine Polynomial.Monic.mul (Polynomial.Monic.pow (Polynomial.monic_X_sub_C 1) _)
      (Polynomial.Monic.pow ?_ _)
    rw [show (Polynomial.X + (1 : Polynomial ℂ)) = Polynomial.X - Polynomial.C (-1 : ℂ) by
      simp [sub_neg_eq_add]]
    exact Polynomial.monic_X_sub_C (-1)
  have hfac :
      (walkBlock 13 paley13Set 0).charpoly =
        ((Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2) * (Polynomial.X - 1) ^ 2 := by
    rw [charpoly_walkBlock_paley13_zero]
    ring
  rw [hfac, Polynomial.mul_divByMonic_cancel_left _ hmonic,
    show (Polynomial.X - (1 : Polynomial ℂ)) ^ 2 =
      Polynomial.X ^ 2 - Polynomial.C (2 : ℂ) * Polynomial.X + 1 by
        rw [map_ofNat]; ring]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one, Nat.reduceEqDiff,
    ↓reduceIte]
  ring

/-- Table 2 (`j ∈ {1, 3, 4, 9, 10, 12}`) for `Paley(13)`: both the real part of `A_hat(j) / 6`
and the value recovered from `(walkBlock 13 paley13Set j).charpoly` match `0.217129` within
`10⁻⁶`. -/
theorem table2_paley13_qr_approx {j : ZMod 13}
    (hj : j ∈ ({1, 3, 4, 9, 10, 12} : Finset (ZMod 13))) :
    |(circulantAdjEig 13 paley13Set j / (paley13Set.card : ℂ)).re - 0.217129| < 1e-6 ∧
      -(((walkBlock 13 paley13Set j).charpoly /ₘ
        ((Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2)).coeff 1) / 2 =
        circulantAdjEig 13 paley13Set j / (paley13Set.card : ℂ) := by
  have hjS : j ∈ paley13Set := by rwa [paley13Set_def]
  have hj0 : j ≠ 0 := fun h0 ↦ isSymmLoopless_paley13Set.1 (h0 ▸ hjS)
  have hcard : paley13Set.card = 6 := by decide
  refine ⟨?_, ?_⟩
  · rw [normalized_eig_paley13_of_mem_qr hjS, Complex.ofReal_re]
    have ⟨hlo, hhi⟩ := sqrt13_bounds
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  · have h := @neg_half_coeff_one_divByMonic_charpoly_walkBlock 13 ⟨by decide⟩ paley13Set
      isSymmLoopless_paley13Set (by omega) j hj0
    simpa only [hcard, show (6 - 2) / 2 = 2 by decide] using h

/-- Table 2 (`j ∈ {2, 5, 6, 7, 8, 11}`) for `Paley(13)`: both the real part of `A_hat(j) / 6`
and the value recovered from `(walkBlock 13 paley13Set j).charpoly` match `-0.383796` within
`10⁻⁶`. -/
theorem table2_paley13_qnr_approx {j : ZMod 13}
    (hj : j ∈ ({2, 5, 6, 7, 8, 11} : Finset (ZMod 13))) :
    |(circulantAdjEig 13 paley13Set j / (paley13Set.card : ℂ)).re - (-0.383796)| < 1e-6 ∧
      -(((walkBlock 13 paley13Set j).charpoly /ₘ
        ((Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2)).coeff 1) / 2 =
        circulantAdjEig 13 paley13Set j / (paley13Set.card : ℂ) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hjQNR : j ∈ ZMod.quadNonresidues 13 := by rwa [quadNonresidues_13_eq]
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact ZMod.not_isQuadNonresidue_zero (ZMod.mem_quadNonresidues.mp hjQNR)
  have hcard : paley13Set.card = 6 := by decide
  refine ⟨?_, ?_⟩
  · rw [normalized_eig_paley13_of_mem_qnr hjQNR, Complex.ofReal_re]
    have ⟨hlo, hhi⟩ := sqrt13_bounds
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  · have h := @neg_half_coeff_one_divByMonic_charpoly_walkBlock 13 ⟨by decide⟩ paley13Set
      isSymmLoopless_paley13Set (by omega) j hj0
    simpa only [hcard, show (6 - 2) / 2 = 2 by decide] using h

end Table2Paley13

end Papers.arxiv_2604_01507
