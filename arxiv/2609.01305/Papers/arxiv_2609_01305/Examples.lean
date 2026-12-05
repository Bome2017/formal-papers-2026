module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Nourozi, Mohsen Moradi, Roxana
   Smarandache, David G. M. Mitchell, "Lifted-Product QLDPC Codes in the Polynomial Domain",
   arXiv:2609.01305 (v1), https://arxiv.org/abs/2609.01305. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_01305.LiftedProduct

/-!
# Finite-Length Lifted-Product QLDPC Code Examples

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Section IV-C (Example 1: constraint length 7, rate `1/2` NASA convolutional code) and Section V
(`3 × 4` polynomial base matrix family) of Vahid Nourozi, Mohsen Moradi, Roxana Smarandache, and
David G. M. Mitchell, *Lifted-Product QLDPC Codes in the Polynomial Domain* (`arXiv:2609.01305v1`,
`ITW.tex`).

## Main declarations

- **Section IV-C, Example 1 (NASA constraint length 7, rate `1/2` symmetric LP code)**:
  `Papers.arxiv_2609_01305.nasaPoly11`, `Papers.arxiv_2609_01305.nasaPoly12`,
  `Papers.arxiv_2609_01305.nasaBaseMatrix`, `Papers.arxiv_2609_01305.polyConj_nasaPoly11`,
  `Papers.arxiv_2609_01305.polyConj_nasaPoly12`, `Papers.arxiv_2609_01305.nasaPolyCheckX`,
  `Papers.arxiv_2609_01305.nasaPolyCheckZ`,
  `Papers.arxiv_2609_01305.nasaPolyCheckX_eq_explicit`,
  `Papers.arxiv_2609_01305.nasaPolyCheckZ_eq_explicit`,
  `Papers.arxiv_2609_01305.nasaPolyCheckX_mul_matConjTranspose_nasaPolyCheckZ`,
  `Papers.arxiv_2609_01305.nasaBinaryCheckX`, `Papers.arxiv_2609_01305.nasaBinaryCheckZ`,
  `Papers.arxiv_2609_01305.liftPoly_seven_polyConj`,
  `Papers.arxiv_2609_01305.nasaBinaryCheckX_mul_transpose_nasaBinaryCheckZ`,
  `Papers.arxiv_2609_01305.nasaLPCode`,
  `Papers.arxiv_2609_01305.seven_le_logicalQubits_nasaLPCode`,
  `Papers.arxiv_2609_01305.logicalQubits_nasaLPCode_pos`,
  `Papers.arxiv_2609_01305.distX_nasaLPCode_eq_distZ`,
  `Papers.arxiv_2609_01305.minDist_nasaLPCode_pos`.
- **Section V (`3 × 4` polynomial base matrix family)**:
  `Papers.arxiv_2609_01305.numericalBaseMatrix`,
  `Papers.arxiv_2609_01305.numericalPolyCheckX`,
  `Papers.arxiv_2609_01305.numericalPolyCheckZ`,
  `Papers.arxiv_2609_01305.numericalPolyCheckX_mul_matConjTranspose_numericalPolyCheckZ`,
  `Papers.arxiv_2609_01305.numericalBinaryCheckX`,
  `Papers.arxiv_2609_01305.numericalBinaryCheckZ`,
  `Papers.arxiv_2609_01305.numericalBinaryCheckX_mul_transpose_numericalBinaryCheckZ`,
  `Papers.arxiv_2609_01305.numericalLPCode`,
  `Papers.arxiv_2609_01305.le_logicalQubits_numericalLPCode`,
  `Papers.arxiv_2609_01305.logicalQubits_numericalLPCode_pos`,
  `Papers.arxiv_2609_01305.distX_numericalLPCode_eq_distZ`,
  `Papers.arxiv_2609_01305.minDist_numericalLPCode_eq_distX`,
  `Papers.arxiv_2609_01305.distX_numericalLPCode_pos`,
  `Papers.arxiv_2609_01305.distZ_numericalLPCode_pos`,
  `Papers.arxiv_2609_01305.minDist_numericalLPCode_pos`,
  `Papers.arxiv_2609_01305.numericalLPCode17`,
  `Papers.arxiv_2609_01305.numericalLPCode24`,
  `Papers.arxiv_2609_01305.numericalLPCode83`.

## Source correspondence

- `ITW.tex` (`arXiv:2609.01305v1`):
  - Section IV-C, Example 1 (NASA constraint length 7 symmetric LP example): `nasaPoly11`,
    `nasaPoly12`, `nasaBaseMatrix`, `polyConj_nasaPoly11`, `polyConj_nasaPoly12`, `nasaPolyCheckX`,
    `nasaPolyCheckZ`, `nasaPolyCheckX_eq_explicit`, `nasaPolyCheckZ_eq_explicit`,
    `nasaPolyCheckX_mul_matConjTranspose_nasaPolyCheckZ`, `nasaBinaryCheckX`, `nasaBinaryCheckZ`,
    `liftPoly_seven_polyConj`, `nasaBinaryCheckX_mul_transpose_nasaBinaryCheckZ`, `nasaLPCode`,
    `seven_le_logicalQubits_nasaLPCode`, `logicalQubits_nasaLPCode_pos`,
    `distX_nasaLPCode_eq_distZ`, `minDist_nasaLPCode_pos`.
  - Section V:
    - `3 × 4` polynomial base matrix `H(D)` and symmetric LP code family:
      `numericalBaseMatrix`, `numericalPolyCheckX`, `numericalPolyCheckZ`,
      `numericalPolyCheckX_mul_matConjTranspose_numericalPolyCheckZ`, `numericalBinaryCheckX`,
      `numericalBinaryCheckZ`, `numericalBinaryCheckX_mul_transpose_numericalBinaryCheckZ`,
      `numericalLPCode`, `le_logicalQubits_numericalLPCode`, `logicalQubits_numericalLPCode_pos`,
      `distX_numericalLPCode_eq_distZ`, `minDist_numericalLPCode_eq_distX`,
      `distX_numericalLPCode_pos`, `distZ_numericalLPCode_pos`, `minDist_numericalLPCode_pos`,
      `numericalLPCode17`, `numericalLPCode24`, `numericalLPCode83`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_01305

open Matrix

/-! ### Section IV-C, Example 1: NASA Constraint Length 7 Symmetric LP Code -/

/-- First polynomial generator `h₁₁(D) = 1 + D + D^3 + D^4 + D^6` of the constraint length 7,
rate `1/2` NASA convolutional code in `QuotRing 7 = F_2[D] / (D^7 + 1)`. -/
noncomputable def nasaPoly11 : QuotRing 7 :=
  1 + polyGen 7 + polyGen 7 ^ 3 + polyGen 7 ^ 4 + polyGen 7 ^ 6

/-- Second polynomial generator `h₁₂(D) = 1 + D^3 + D^4 + D^5 + D^6` of the constraint length 7,
rate `1/2` NASA convolutional code in `QuotRing 7 = F_2[D] / (D^7 + 1)`. -/
noncomputable def nasaPoly12 : QuotRing 7 :=
  1 + polyGen 7 ^ 3 + polyGen 7 ^ 4 + polyGen 7 ^ 5 + polyGen 7 ^ 6

/-- The `1 × 2` polynomial base matrix `B(D) = [h₁₁(D)  h₁₂(D)]` over `QuotRing 7`. -/
noncomputable def nasaBaseMatrix : Matrix (Fin 1) (Fin 2) (QuotRing 7) :=
  Matrix.of fun _ j ↦ if j = 0 then nasaPoly11 else nasaPoly12

@[simp]
theorem nasaBaseMatrix_apply_zero : nasaBaseMatrix 0 0 = nasaPoly11 :=
  rfl

@[simp]
theorem nasaBaseMatrix_apply_one : nasaBaseMatrix 0 1 = nasaPoly12 :=
  rfl

/-- In `QuotRing 7`, `h₁₁(D) = 1 + D + D^3 + D^4 + D^6` is self-conjugate:
`h₁₁*(D) = h₁₁(D)`. -/
theorem polyConj_nasaPoly11 : polyConj 7 nasaPoly11 = nasaPoly11 := by
  dsimp only [nasaPoly11]
  rw [map_add, map_add, map_add, map_add, map_one, polyConj_gen,
    polyConj_gen_pow, polyConj_gen_pow, polyConj_gen_pow]
  norm_num
  abel

/-- In `QuotRing 7`, the conjugate of `h₁₂(D) = 1 + D^3 + D^4 + D^5 + D^6` is
`h₁₂*(D) = 1 + D + D^2 + D^3 + D^4`. -/
theorem polyConj_nasaPoly12 :
    polyConj 7 nasaPoly12 =
      1 + polyGen 7 + polyGen 7 ^ 2 + polyGen 7 ^ 3 + polyGen 7 ^ 4 := by
  dsimp only [nasaPoly12]
  rw [map_add, map_add, map_add, map_add, map_one,
    polyConj_gen_pow, polyConj_gen_pow, polyConj_gen_pow, polyConj_gen_pow]
  norm_num
  abel

/-- Symmetric polynomial-domain X-type LP check matrix `B_X ∈ R_7^{2 × 5}` for the NASA
constraint length 7 example. -/
noncomputable def nasaPolyCheckX : Matrix (Fin 2) (Fin 5) (QuotRing 7) :=
  lpCheckX nasaBaseMatrix nasaBaseMatrix

/-- Symmetric polynomial-domain Z-type LP check matrix `B_Z ∈ R_7^{2 × 5}` for the NASA
constraint length 7 example. -/
noncomputable def nasaPolyCheckZ : Matrix (Fin 2) (Fin 5) (QuotRing 7) :=
  lpCheckZ nasaBaseMatrix nasaBaseMatrix

/-- Explicit `2 × 5` entrywise formula for `nasaPolyCheckX`:
row 0 is `[h₁₁(D), 0, h₁₂(D), 0, h₁₁*(D)]` and
row 1 is `[0, h₁₁(D), 0, h₁₂(D), h₁₂*(D)]`. -/
theorem nasaPolyCheckX_eq_explicit :
    nasaPolyCheckX =
      Matrix.of fun (r : Fin 2) (c : Fin 5) ↦
        if r = 0 then
          if c = 0 then nasaPoly11
          else if c = 2 then nasaPoly12
          else if c = 4 then polyConj 7 nasaPoly11
          else 0
        else
          if c = 1 then nasaPoly11
          else if c = 3 then nasaPoly12
          else if c = 4 then polyConj 7 nasaPoly12
          else 0 := by
  ext r c
  change TauCeti.lpCheckX nasaBaseMatrix nasaBaseMatrix r c = _
  rw [TauCeti.lpCheckX_apply]
  fin_cases r <;> fin_cases c <;> rfl

/-- Explicit `2 × 5` entrywise formula for `nasaPolyCheckZ`:
row 0 is `[h₁₁(D), h₁₂(D), 0, 0, h₁₁*(D)]` and
row 1 is `[0, 0, h₁₁(D), h₁₂(D), h₁₂*(D)]`. -/
theorem nasaPolyCheckZ_eq_explicit :
    nasaPolyCheckZ =
      Matrix.of fun (r : Fin 2) (c : Fin 5) ↦
        if r = 0 then
          if c = 0 then nasaPoly11
          else if c = 1 then nasaPoly12
          else if c = 4 then polyConj 7 nasaPoly11
          else 0
        else
          if c = 2 then nasaPoly11
          else if c = 3 then nasaPoly12
          else if c = 4 then polyConj 7 nasaPoly12
          else 0 := by
  ext r c
  change TauCeti.lpCheckZ nasaBaseMatrix nasaBaseMatrix r c = _
  rw [TauCeti.lpCheckZ_apply]
  fin_cases r <;> fin_cases c <;> rfl

/-- Polynomial-domain orthogonality `B_X * B_Z* = 0` for the NASA constraint length 7 example. -/
theorem nasaPolyCheckX_mul_matConjTranspose_nasaPolyCheckZ :
    nasaPolyCheckX * matConjTranspose nasaPolyCheckZ = 0 :=
  lpCheckX_mul_matConjTranspose_lpCheckZ nasaBaseMatrix nasaBaseMatrix

/-- Lifted `14 × 35` binary X-type parity-check matrix `H_X = L_7(B_X)` for the NASA example. -/
noncomputable def nasaBinaryCheckX : Matrix (Fin 14) (Fin 35) (ZMod 2) :=
  lpBinaryCheckX nasaBaseMatrix nasaBaseMatrix

/-- Lifted `14 × 35` binary Z-type parity-check matrix `H_Z = L_7(B_Z)` for the NASA example. -/
noncomputable def nasaBinaryCheckZ : Matrix (Fin 14) (Fin 35) (ZMod 2) :=
  lpBinaryCheckZ nasaBaseMatrix nasaBaseMatrix

/-- Standard circulant lifting `L_7` at lifting size `L = 7` is conjugate-compatible:
`L_7(p*(D)) = L_7(p(D))ᵀ` for all `p ∈ R_7`. -/
theorem liftPoly_seven_polyConj (p : QuotRing 7) :
    liftPoly 7 (polyConj 7 p) = (liftPoly 7 p)ᵀ :=
  liftPoly_polyConj p

/-- Binary CSS commutation `H_X * H_Zᵀ = 0` for the `14 × 35` NASA lifted-product parity-check
matrices. -/
theorem nasaBinaryCheckX_mul_transpose_nasaBinaryCheckZ :
    nasaBinaryCheckX * nasaBinaryCheckZᵀ = 0 :=
  lpBinaryCheckX_mul_transpose_eq_zero nasaBaseMatrix nasaBaseMatrix

/-- The `35`-qubit binary CSS quantum code `(H_X, H_Z)` obtained from the NASA constraint length 7
symmetric lifted-product construction at `L = 7`. -/
noncomputable def nasaLPCode : CSSCode 35 14 14 :=
  lpCSSCode nasaBaseMatrix nasaBaseMatrix

/-- The `35`-qubit NASA lifted-product CSS code encodes at least `7` logical qubits. -/
theorem seven_le_logicalQubits_nasaLPCode :
    7 ≤ logicalQubits nasaLPCode :=
  le_logicalQubits_lpCSSCode nasaBaseMatrix nasaBaseMatrix

/-- The `35`-qubit NASA lifted-product CSS code has positive logical dimension (`0 < K`). -/
theorem logicalQubits_nasaLPCode_pos :
    0 < logicalQubits nasaLPCode :=
  Nat.lt_of_lt_of_le (by decide : 0 < 7) seven_le_logicalQubits_nasaLPCode

/-- The symmetric `35`-qubit NASA lifted-product CSS code has balanced X- and Z-distances
(`d_X = d_Z`). -/
theorem distX_nasaLPCode_eq_distZ :
    distX nasaLPCode = distZ nasaLPCode :=
  distX_lpCSSCode_symm_eq_distZ nasaBaseMatrix

/-- The `35`-qubit NASA lifted-product CSS code has positive quantum minimum distance (`0 < d`). -/
theorem minDist_nasaLPCode_pos :
    0 < minDist nasaLPCode :=
  TauCeti.CSSCode.minDist_pos nasaLPCode logicalQubits_nasaLPCode_pos

/-! ### Section V: Numerical Results — `3 × 4` Polynomial Base Matrix Family -/

/-- The `3 × 4` polynomial parity-check base matrix `H(D)` over `QuotRing L` from Section V:
row 0 is `[D^50, D^105, D^74, D^4]`,
row 1 is `[D^8 + D^30, D^7 + D^105, D^80, D^73]`, and
row 2 is `[D^28, D^37, D^73, D^13]`. -/
noncomputable def numericalBaseMatrix (L : ℕ) : Matrix (Fin 3) (Fin 4) (QuotRing L) :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then polyGen L ^ 50
      else if j = 1 then polyGen L ^ 105
      else if j = 2 then polyGen L ^ 74
      else polyGen L ^ 4
    else if i = 1 then
      if j = 0 then polyGen L ^ 8 + polyGen L ^ 30
      else if j = 1 then polyGen L ^ 7 + polyGen L ^ 105
      else if j = 2 then polyGen L ^ 80
      else polyGen L ^ 73
    else
      if j = 0 then polyGen L ^ 28
      else if j = 1 then polyGen L ^ 37
      else if j = 2 then polyGen L ^ 73
      else polyGen L ^ 13

@[simp]
theorem numericalBaseMatrix_00 (L : ℕ) : numericalBaseMatrix L 0 0 = polyGen L ^ 50 := rfl

@[simp]
theorem numericalBaseMatrix_01 (L : ℕ) : numericalBaseMatrix L 0 1 = polyGen L ^ 105 := rfl

@[simp]
theorem numericalBaseMatrix_02 (L : ℕ) : numericalBaseMatrix L 0 2 = polyGen L ^ 74 := rfl

@[simp]
theorem numericalBaseMatrix_03 (L : ℕ) : numericalBaseMatrix L 0 3 = polyGen L ^ 4 := rfl

@[simp]
theorem numericalBaseMatrix_10 (L : ℕ) :
    numericalBaseMatrix L 1 0 = polyGen L ^ 8 + polyGen L ^ 30 := rfl

@[simp]
theorem numericalBaseMatrix_11 (L : ℕ) :
    numericalBaseMatrix L 1 1 = polyGen L ^ 7 + polyGen L ^ 105 := rfl

@[simp]
theorem numericalBaseMatrix_12 (L : ℕ) : numericalBaseMatrix L 1 2 = polyGen L ^ 80 := rfl

@[simp]
theorem numericalBaseMatrix_13 (L : ℕ) : numericalBaseMatrix L 1 3 = polyGen L ^ 73 := rfl

@[simp]
theorem numericalBaseMatrix_20 (L : ℕ) : numericalBaseMatrix L 2 0 = polyGen L ^ 28 := rfl

@[simp]
theorem numericalBaseMatrix_21 (L : ℕ) : numericalBaseMatrix L 2 1 = polyGen L ^ 37 := rfl

@[simp]
theorem numericalBaseMatrix_22 (L : ℕ) : numericalBaseMatrix L 2 2 = polyGen L ^ 73 := rfl

@[simp]
theorem numericalBaseMatrix_23 (L : ℕ) : numericalBaseMatrix L 2 3 = polyGen L ^ 13 := rfl

/-- Symmetric `12 × 25` polynomial-domain X-type LP check matrix `B_X` obtained from
`B₁ = B₂ = H(D)` over `QuotRing L`. -/
noncomputable def numericalPolyCheckX (L : ℕ) : Matrix (Fin 12) (Fin 25) (QuotRing L) :=
  lpCheckX (numericalBaseMatrix L) (numericalBaseMatrix L)

/-- Symmetric `12 × 25` polynomial-domain Z-type LP check matrix `B_Z` obtained from
`B₁ = B₂ = H(D)` over `QuotRing L`. -/
noncomputable def numericalPolyCheckZ (L : ℕ) : Matrix (Fin 12) (Fin 25) (QuotRing L) :=
  lpCheckZ (numericalBaseMatrix L) (numericalBaseMatrix L)

/-- Polynomial-domain orthogonality `B_X * B_Z* = 0` for the Section V `3 × 4` symmetric LP
family at any lifting size `L ≠ 0`. -/
theorem numericalPolyCheckX_mul_matConjTranspose_numericalPolyCheckZ (L : ℕ) [NeZero L] :
    numericalPolyCheckX L * matConjTranspose (numericalPolyCheckZ L) = 0 :=
  lpCheckX_mul_matConjTranspose_lpCheckZ (numericalBaseMatrix L) (numericalBaseMatrix L)

/-- Lifted `(12 * L) × (25 * L)` binary X-type parity-check matrix `H_X = L_L(B_X)` for the
Section V `3 × 4` symmetric LP family. -/
noncomputable def numericalBinaryCheckX (L : ℕ) :
    Matrix (Fin (12 * L)) (Fin (25 * L)) (ZMod 2) :=
  lpBinaryCheckX (numericalBaseMatrix L) (numericalBaseMatrix L)

/-- Lifted `(12 * L) × (25 * L)` binary Z-type parity-check matrix `H_Z = L_L(B_Z)` for the
Section V `3 × 4` symmetric LP family. -/
noncomputable def numericalBinaryCheckZ (L : ℕ) :
    Matrix (Fin (12 * L)) (Fin (25 * L)) (ZMod 2) :=
  lpBinaryCheckZ (numericalBaseMatrix L) (numericalBaseMatrix L)

/-- Binary CSS commutation `H_X * H_Zᵀ = 0` for the Section V `(12 * L) × (25 * L)` symmetric LP
family at any lifting size `L ≠ 0`. -/
theorem numericalBinaryCheckX_mul_transpose_numericalBinaryCheckZ (L : ℕ) [NeZero L] :
    numericalBinaryCheckX L * (numericalBinaryCheckZ L)ᵀ = 0 :=
  lpBinaryCheckX_mul_transpose_eq_zero (numericalBaseMatrix L) (numericalBaseMatrix L)

/-- The `25 * L`-qubit binary CSS quantum code family constructed in Section V (Table I) from the
`3 × 4` polynomial base matrix `B₁(D) = B₂(D) = H(D)` for any lifting size `L ≠ 0`. -/
noncomputable def numericalLPCode (L : ℕ) [NeZero L] :
    CSSCode (25 * L) (12 * L) (12 * L) :=
  lpCSSCode (numericalBaseMatrix L) (numericalBaseMatrix L)

/-- For every lifting size `L ≠ 0`, the Section V symmetric LP CSS code on `25 * L` physical
qubits encodes at least `L` logical qubits (`K ≥ L`). -/
theorem le_logicalQubits_numericalLPCode (L : ℕ) [NeZero L] :
    L ≤ logicalQubits (numericalLPCode L) := by
  change L ≤ logicalQubits (lpCSSCode (numericalBaseMatrix L) (numericalBaseMatrix L))
  simpa using le_logicalQubits_lpCSSCode (numericalBaseMatrix L) (numericalBaseMatrix L)

/-- For every lifting size `L ≠ 0`, the Section V symmetric LP CSS code has strictly positive
logical dimension (`0 < K`). -/
theorem logicalQubits_numericalLPCode_pos (L : ℕ) [NeZero L] :
    0 < logicalQubits (numericalLPCode L) :=
  Nat.lt_of_lt_of_le (NeZero.pos L) (le_logicalQubits_numericalLPCode L)

/-- For every lifting size `L ≠ 0`, the Section V symmetric LP CSS code has balanced X- and
Z-distances (`d_X = d_Z`). -/
theorem distX_numericalLPCode_eq_distZ (L : ℕ) [NeZero L] :
    distX (numericalLPCode L) = distZ (numericalLPCode L) :=
  distX_lpCSSCode_symm_eq_distZ (numericalBaseMatrix L)

/-- For every lifting size `L ≠ 0`, the quantum minimum distance of `numericalLPCode L` equals
`distX (numericalLPCode L)`. -/
theorem minDist_numericalLPCode_eq_distX (L : ℕ) [NeZero L] :
    minDist (numericalLPCode L) = distX (numericalLPCode L) :=
  minDist_lpCSSCode_symm_eq_distX (numericalBaseMatrix L)

/-- For every lifting size `L ≠ 0`, the Section V symmetric LP CSS code has strictly positive
X-distance (`0 < d_X`). -/
theorem distX_numericalLPCode_pos (L : ℕ) [NeZero L] :
    0 < distX (numericalLPCode L) :=
  TauCeti.CSSCode.distX_pos (numericalLPCode L) (logicalQubits_numericalLPCode_pos L)

/-- For every lifting size `L ≠ 0`, the Section V symmetric LP CSS code has strictly positive
Z-distance (`0 < d_Z`). -/
theorem distZ_numericalLPCode_pos (L : ℕ) [NeZero L] :
    0 < distZ (numericalLPCode L) :=
  TauCeti.CSSCode.distZ_pos (numericalLPCode L) (logicalQubits_numericalLPCode_pos L)

/-- For every lifting size `L ≠ 0`, the Section V symmetric LP CSS code has strictly positive
quantum minimum distance (`0 < d`). -/
theorem minDist_numericalLPCode_pos (L : ℕ) [NeZero L] :
    0 < minDist (numericalLPCode L) :=
  TauCeti.CSSCode.minDist_pos (numericalLPCode L) (logicalQubits_numericalLPCode_pos L)

/-- The `N = 425`-qubit (`L = 17`) lifted-product CSS code from Table I and Figure 1. -/
noncomputable abbrev numericalLPCode17 : CSSCode 425 204 204 :=
  numericalLPCode 17

/-- The `N = 600`-qubit (`L = 24`) lifted-product CSS code from Table I and Figure 2. -/
noncomputable abbrev numericalLPCode24 : CSSCode 600 288 288 :=
  numericalLPCode 24

/-- The `N = 2075`-qubit (`L = 83`) lifted-product CSS code from Table I and Figure 3. -/
noncomputable abbrev numericalLPCode83 : CSSCode 2075 996 996 :=
  numericalLPCode 83

end Papers.arxiv_2609_01305
