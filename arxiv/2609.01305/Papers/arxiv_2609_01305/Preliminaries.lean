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

public import PaperLib.InformationTheory.QuantumCode.CSS
public import PaperLib.InformationTheory.QuantumCode.CirculantLifting
public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker

/-!
# Preliminaries and Quotient-Ring Conjugate Transpose

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Sections II and III of Vahid Nourozi, Mohsen Moradi, Roxana Smarandache, and David G. M. Mitchell,
*Lifted-Product QLDPC Codes in the Polynomial Domain* (`arXiv:2609.01305v1`,
`ITW.tex`).

## Main declarations

- **Polynomial and quotient ring structures**: `Papers.arxiv_2609_01305.PolyRing`,
  `Papers.arxiv_2609_01305.QuotRing`, `Papers.arxiv_2609_01305.polyGen`,
  `Papers.arxiv_2609_01305.quotRing_mk_eq_iff`,
  `Papers.arxiv_2609_01305.polyGen_pow_self`,
  `Papers.arxiv_2609_01305.polyGen_pow_mod`,
  `Papers.arxiv_2609_01305.polyGen_mul_pow_sub_one`,
  `Papers.arxiv_2609_01305.existsUnique_poly_rep`,
  `Papers.arxiv_2609_01305.polyConj`, `Papers.arxiv_2609_01305.polyConj_gen`,
  `Papers.arxiv_2609_01305.polyConj_gen_pow`, `Papers.arxiv_2609_01305.polyConj_sum_fin`.
- **Binary CSS quantum codes**: `Papers.arxiv_2609_01305.CSSCode`,
  `Papers.arxiv_2609_01305.isCSSCondition_iff_subspaces`,
  `Papers.arxiv_2609_01305.isCSSCondition_iff_generatedBy_le_checkedBy`,
  `Papers.arxiv_2609_01305.logicalQubits`, `Papers.arxiv_2609_01305.distX`,
  `Papers.arxiv_2609_01305.distZ`, `Papers.arxiv_2609_01305.minDist`,
  `Papers.arxiv_2609_01305.logicalQubits_eq`, `Papers.arxiv_2609_01305.distX_eq`,
  `Papers.arxiv_2609_01305.distZ_eq`, `Papers.arxiv_2609_01305.minDist_eq`.
- **Circulant permutation matrices and lifting**: `Papers.arxiv_2609_01305.circPermMatrix`,
  `Papers.arxiv_2609_01305.circPermMatrix_eq_ite`, `Papers.arxiv_2609_01305.liftPoly`,
  `Papers.arxiv_2609_01305.liftPoly_sum_fin`,
  `Papers.arxiv_2609_01305.liftPoly_sum_fin_apply`,
  `Papers.arxiv_2609_01305.liftPoly_sum_fin_row_zero`,
  `Papers.arxiv_2609_01305.liftPoly_gen`,
  `Papers.arxiv_2609_01305.liftPoly_gen_pow`, `Papers.arxiv_2609_01305.liftPolyMatrix`,
  `Papers.arxiv_2609_01305.liftPolyMatrix_apply`,
  `Papers.arxiv_2609_01305.liftPolyMatrix_zero`, `Papers.arxiv_2609_01305.liftPolyMatrix_one`,
  `Papers.arxiv_2609_01305.liftPolyMatrix_add`, `Papers.arxiv_2609_01305.liftPolyMatrix_mul`,
  `Papers.arxiv_2609_01305.liftPolyMatrix_matConjTranspose`,
  `Papers.arxiv_2609_01305.liftPolyMatrix_fromCols`,
  `Papers.arxiv_2609_01305.liftPolyMatrix_fromRows`,
  `Papers.arxiv_2609_01305.liftPolyBlockMatrix`,
  `Papers.arxiv_2609_01305.liftPolyBlockMatrix_apply`,
  `Papers.arxiv_2609_01305.liftPolyBlockMatrix_zero`,
  `Papers.arxiv_2609_01305.liftPolyBlockMatrix_one`,
  `Papers.arxiv_2609_01305.liftPolyBlockMatrix_add`,
  `Papers.arxiv_2609_01305.liftPolyBlockMatrix_mul`,
  `Papers.arxiv_2609_01305.liftPolyBlockMatrix_matConjTranspose`,
  `Papers.arxiv_2609_01305.liftPolyBlockMatrix_fromCols`,
  `Papers.arxiv_2609_01305.liftPolyBlockMatrix_fromRows`.
- **Polynomial conjugation and matrix conjugate transpose**:
  `Papers.arxiv_2609_01305.polyConj_add`, `Papers.arxiv_2609_01305.polyConj_smul`,
  `Papers.arxiv_2609_01305.polyConj_involutive`, `Papers.arxiv_2609_01305.polyConj_polyConj`,
  `Papers.arxiv_2609_01305.polyConj_mul`, `Papers.arxiv_2609_01305.matConjTranspose`,
  `Papers.arxiv_2609_01305.matConjTranspose_apply`,
  `Papers.arxiv_2609_01305.matConjTranspose_zero`,
  `Papers.arxiv_2609_01305.matConjTranspose_one`,
  `Papers.arxiv_2609_01305.matConjTranspose_add`,
  `Papers.arxiv_2609_01305.matConjTranspose_smul`,
  `Papers.arxiv_2609_01305.matConjTranspose_mul`,
  `Papers.arxiv_2609_01305.matConjTranspose_involutive`,
  `Papers.arxiv_2609_01305.matConjTranspose_fromCols`,
  `Papers.arxiv_2609_01305.matConjTranspose_fromRows`,
  `Papers.arxiv_2609_01305.matConjTranspose_kronecker`,
  `Papers.arxiv_2609_01305.matConjTranspose_kronecker_one`,
  `Papers.arxiv_2609_01305.matConjTranspose_one_kronecker`,
  `Papers.arxiv_2609_01305.matConjTranspose_kroneckerReindex`,
  `Papers.arxiv_2609_01305.matConjTranspose_kroneckerReindex_one`,
  `Papers.arxiv_2609_01305.matConjTranspose_one_kroneckerReindex`.

## Source correspondence

- `ITW.tex` (`arXiv:2609.01305v1`):
  - Section II-A:
    - Definition 1 (Polynomial Ring): `PolyRing`.
    - Definition 2 (Quotient Ring): `QuotRing`, `polyGen`, `quotRing_mk_eq_iff`,
      `polyGen_pow_self`, `polyGen_pow_mod`, `polyGen_mul_pow_sub_one`, `existsUnique_poly_rep`.
    - Definition 3 (Polynomial conjugation, ): `polyConj`, `polyConj_gen`,
      `polyConj_gen_pow`, `polyConj_sum_fin`.
    - Definition 4 (CSS Code): `CSSCode`, `isCSSCondition_iff_subspaces`,
      `isCSSCondition_iff_generatedBy_le_checkedBy`, `logicalQubits`, `distX`, `distZ`, `minDist`,
      `logicalQubits_eq`, `distX_eq`, `distZ_eq`, `minDist_eq`.
  - Section II-B:
    - Definition 5 (Circulant permutation matrix, ): `circPermMatrix`,
      `circPermMatrix_eq_ite`.
    - Definition 6 (Lifting operation for polynomials, ): `liftPoly`,
      `liftPoly_sum_fin`, `liftPoly_sum_fin_apply`, `liftPoly_sum_fin_row_zero`, `liftPoly_gen`,
      `liftPoly_gen_pow`.
    - Definition 7 (Polynomial--circulant correspondence, ):
      `liftPolyMatrix`, `liftPolyBlockMatrix` and their entrywise, arithmetic, block, and
      transpose-compatibility theorems.
  - Section III-B:
    - Lemma 1: `polyConj_add`, `polyConj_smul`,
      `polyConj_involutive`, `polyConj_polyConj`, `polyConj_mul`.
    - Definition 8 (Matrix Conjugate Transpose): `matConjTranspose`, `matConjTranspose_apply`.
    - Proposition 1 (Conjugate Transpose Properties): `matConjTranspose_add`,
      `matConjTranspose_mul`, `matConjTranspose_involutive`, `matConjTranspose_kronecker`,
      `matConjTranspose_kroneckerReindex`, and their identity-matrix specializations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_01305

open Matrix Polynomial PaperLib
open scoped Kronecker

/-! ### Section II-A: Polynomial Rings and Quotient Structures -/

/-- The binary polynomial ring `F_2[D]` over `ZMod 2`. -/
abbrev PolyRing : Type :=
  (ZMod 2)[X]

/-- The binary cyclic quotient ring `R_L = F_2[D] / (D^L + 1)`. -/
abbrev QuotRing (L : ℕ) : Type :=
  TauCeti.BinaryCyclicRing L

/-- The canonical generator `D mod (D^L + 1)` in `QuotRing L`. -/
noncomputable abbrev polyGen (L : ℕ) : QuotRing L :=
  TauCeti.binaryCyclicGen L

/-- Two polynomials `p, q : PolyRing` represent the same class in `QuotRing L` if and only if
`D^L + 1` divides `p - q`. -/
theorem quotRing_mk_eq_iff (L : ℕ) (p q : PolyRing) :
    Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ L + 1} : Set PolyRing)) p =
      Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ L + 1} : Set PolyRing)) q ↔
      (Polynomial.X ^ L + 1 : PolyRing) ∣ p - q := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

/-- In `QuotRing L`, the relation `D^L + 1 = 0` yields `D^L = 1`. -/
theorem polyGen_pow_self (L : ℕ) : polyGen L ^ L = 1 :=
  TauCeti.binaryCyclicGen_pow_self L

/-- In `QuotRing L`, exponents of `polyGen L` reduce modulo `L`: `D^(k mod L) = D^k`. -/
theorem polyGen_pow_mod (L k : ℕ) : polyGen L ^ (k % L) = polyGen L ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k L]
  rw [pow_add, pow_mul, polyGen_pow_self, one_pow, one_mul]

/-- For `L ≠ 0`, `polyGen L ^ (L - 1)` is the multiplicative inverse of `polyGen L` in
`QuotRing L`. -/
theorem polyGen_mul_pow_sub_one (L : ℕ) [NeZero L] :
    polyGen L * polyGen L ^ (L - 1) = 1 :=
  TauCeti.binaryCyclicGen_mul_pow_sub_one L

/-- Every element `p : QuotRing L` (`L ≠ 0`) has a unique canonical polynomial representation
`∑ i : Fin L, a i • polyGen L ^ (i : ℕ)` with coefficients `a : Fin L → ZMod 2`. -/
theorem existsUnique_poly_rep {L : ℕ} [NeZero L] (p : QuotRing L) :
    ∃! a : Fin L → ZMod 2, p = ∑ i : Fin L, a i • polyGen L ^ (i : ℕ) := by
  refine ⟨TauCeti.binaryCyclicRingEquivFin L p,
    TauCeti.eq_sum_binaryCyclicRingEquivFin p, fun a ha ↦ ?_⟩
  have ha' : (TauCeti.binaryCyclicRingEquivFin L).symm a = p := by
    rw [TauCeti.binaryCyclicRingEquivFin_symm_apply]
    exact ha.symm
  exact (TauCeti.binaryCyclicRingEquivFin L).symm_apply_eq.mp ha'

/-- Polynomial conjugation `p(D) ↦ p(D⁻¹)` on `QuotRing L`. -/
noncomputable abbrev polyConj (L : ℕ) : QuotRing L →ₐ[ZMod 2] QuotRing L :=
  TauCeti.polyConj L

/-- Action of `polyConj L` on the canonical generator `polyGen L`. -/
theorem polyConj_gen (L : ℕ) : polyConj L (polyGen L) = polyGen L ^ (L - 1) :=
  TauCeti.polyConj_gen L

/-- Action of `polyConj L` (`L ≠ 0`) on generator powers `polyGen L ^ s`. -/
theorem polyConj_gen_pow (L : ℕ) [NeZero L] (s : ℕ) :
    polyConj L (polyGen L ^ s) = polyGen L ^ ((L - s % L) % L) :=
  TauCeti.polyConj_gen_pow L s

/-- Action of `polyConj L` (`L ≠ 0`) on canonical `Fin L`-indexed polynomial sums:
`(∑ i, a_i D^i)* = ∑ i, a_i D^((L - i) mod L)`. -/
theorem polyConj_sum_fin (L : ℕ) [NeZero L] (a : Fin L → ZMod 2) :
    polyConj L (∑ i : Fin L, a i • polyGen L ^ (i : ℕ)) =
      ∑ i : Fin L, a i • polyGen L ^ ((L - (i : ℕ)) % L) :=
  TauCeti.polyConj_sum_fin L a

/-- A binary `[[N, K, d]]` Calderbank--Shor--Steane (CSS) quantum code on `N` physical qubits
specified by parity-check matrices `checkX : Matrix (Fin rX) (Fin N) (ZMod 2)` and
`checkZ : Matrix (Fin rZ) (Fin N) (ZMod 2)` satisfying `checkX * checkZᵀ = 0`. -/
abbrev CSSCode (N rX rZ : ℕ) : Type :=
  TauCeti.CSSCode (ZMod 2) (Fin N) (Fin rX) (Fin rZ)

/-- The binary CSS orthogonality condition `HX * HZᵀ = 0` holds if and only if
`Im(HXᵀ) ≤ ker(HZ)` and `Im(HZᵀ) ≤ ker(HX)`. -/
theorem isCSSCondition_iff_subspaces {N rX rZ : ℕ}
    (HX : Matrix (Fin rX) (Fin N) (ZMod 2))
    (HZ : Matrix (Fin rZ) (Fin N) (ZMod 2)) :
    HX * HZᵀ = 0 ↔
      LinearMap.range HXᵀ.mulVecLin ≤ LinearMap.ker HZ.mulVecLin ∧
      LinearMap.range HZᵀ.mulVecLin ≤ LinearMap.ker HX.mulVecLin := by
  rw [← TauCeti.isCSSPair_def]
  constructor
  · intro h
    exact ⟨(TauCeti.isCSSPair_iff_range_transpose_le_ker HX HZ).mp h,
      (TauCeti.isCSSPair_iff_range_transpose_le_ker HZ HX).mp
        ((TauCeti.isCSSPair_comm HX HZ).mp h)⟩
  · rintro ⟨h1, _⟩
    exact (TauCeti.isCSSPair_iff_range_transpose_le_ker HX HZ).mpr h1

/-- Equivalent row-code and checked-code characterization of `HX * HZᵀ = 0`:
`HX.generatedBy ≤ HZ.checkedBy` and `HZ.generatedBy ≤ HX.checkedBy`. -/
theorem isCSSCondition_iff_generatedBy_le_checkedBy {N rX rZ : ℕ}
    (HX : Matrix (Fin rX) (Fin N) (ZMod 2))
    (HZ : Matrix (Fin rZ) (Fin N) (ZMod 2)) :
    HX * HZᵀ = 0 ↔ HX.generatedBy ≤ HZ.checkedBy ∧ HZ.generatedBy ≤ HX.checkedBy := by
  rw [← TauCeti.isCSSPair_def]
  exact TauCeti.isCSSPair_iff_generatedBy_le_checkedBy_and HX HZ

/-- Number of encoded logical qubits `K = N - rank(H_X) - rank(H_Z)` of a binary CSS code. -/
noncomputable abbrev logicalQubits {N rX rZ : ℕ} (Q : CSSCode N rX rZ) : ℕ :=
  Q.logicalQubits

/-- X-type minimum distance `d_X` of a binary CSS code. -/
noncomputable abbrev distX {N rX rZ : ℕ} (Q : CSSCode N rX rZ) : ℕ :=
  Q.distX

/-- Z-type minimum distance `d_Z` of a binary CSS code. -/
noncomputable abbrev distZ {N rX rZ : ℕ} (Q : CSSCode N rX rZ) : ℕ :=
  Q.distZ

/-- Quantum minimum distance `d = min(d_X, d_Z)` of a binary CSS code. -/
noncomputable abbrev minDist {N rX rZ : ℕ} (Q : CSSCode N rX rZ) : ℕ :=
  Q.minDist

/-- Explicit dimension formula `logicalQubits Q = N - rank(Q.checkX) - rank(Q.checkZ)`. -/
theorem logicalQubits_eq {N rX rZ : ℕ} (Q : CSSCode N rX rZ) :
    logicalQubits Q = N - Q.checkX.rank - Q.checkZ.rank := by
  change Q.logicalQubits = _
  rw [TauCeti.CSSCode.logicalQubits_def, Fintype.card_fin]

/-- Explicit subspace formula for the X-type minimum distance
`d_X = inf { wt(x) | x ∈ ker(H_Z) \ Im(H_Xᵀ) }`. -/
theorem distX_eq {N rX rZ : ℕ} (Q : CSSCode N rX rZ) :
    distX Q = sInf {d : ℕ | ∃ x ∈ LinearMap.ker Q.checkZ.mulVecLin,
      x ∉ LinearMap.range Q.checkXᵀ.mulVecLin ∧ hammingNorm x = d} := by
  change Q.distX = _
  rw [TauCeti.CSSCode.distX_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, TauCeti.CSSCode.codeX_def, TauCeti.CSSCode.stabX_def,
    Matrix.checkedBy_def, TauCeti.generatedBy_eq_range_transpose_mulVecLin]

/-- Explicit subspace formula for the Z-type minimum distance
`d_Z = inf { wt(z) | z ∈ ker(H_X) \ Im(H_Zᵀ) }`. -/
theorem distZ_eq {N rX rZ : ℕ} (Q : CSSCode N rX rZ) :
    distZ Q = sInf {d : ℕ | ∃ z ∈ LinearMap.ker Q.checkX.mulVecLin,
      z ∉ LinearMap.range Q.checkZᵀ.mulVecLin ∧ hammingNorm z = d} := by
  change Q.distZ = _
  rw [TauCeti.CSSCode.distZ_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, TauCeti.CSSCode.codeZ_def, TauCeti.CSSCode.stabZ_def,
    Matrix.checkedBy_def, TauCeti.generatedBy_eq_range_transpose_mulVecLin]

/-- The quantum minimum distance `minDist Q` equals `min (distX Q) (distZ Q)`. -/
theorem minDist_eq {N rX rZ : ℕ} (Q : CSSCode N rX rZ) :
    minDist Q = min (distX Q) (distZ Q) :=
  TauCeti.CSSCode.minDist_def Q

/-! ### Section II-B: Circulant Matrices and Lifting -/

/-- The `L × L` binary circulant permutation matrix `Circ_L(s)` obtained by cyclically shifting
rows of the identity matrix `s` positions to the right. -/
abbrev circPermMatrix (L s : ℕ) : Matrix (Fin L) (Fin L) (ZMod 2) :=
  TauCeti.circPermMatrix L s

/-- Entrywise evaluation of `circPermMatrix L s`: the `(i, j)` entry is `1` when
`j ≡ i + s (mod L)` and `0` otherwise. -/
theorem circPermMatrix_eq_ite (L s : ℕ) (i j : Fin L) :
    circPermMatrix L s i j = if (j : ℕ) % L = ((i : ℕ) + s) % L then 1 else 0 :=
  TauCeti.circPermMatrix_apply L s i j

/-- Circulant lifting `L_L : QuotRing L →ₐ[ZMod 2] Matrix (Fin L) (Fin L) (ZMod 2)` sending
`∑ s, a_s D^s` to `∑ s, a_s • Circ_L(s)`. -/
noncomputable abbrev liftPoly (L : ℕ) :
    QuotRing L →ₐ[ZMod 2] Matrix (Fin L) (Fin L) (ZMod 2) :=
  TauCeti.circLift L

/-- Action of `liftPoly L` on canonical `Fin L`-indexed polynomial sums:
`L_L(∑ s, a_s D^s) = ∑ s, a_s • Circ_L(s)`. -/
theorem liftPoly_sum_fin (L : ℕ) (a : Fin L → ZMod 2) :
    liftPoly L (∑ s : Fin L, a s • polyGen L ^ (s : ℕ)) =
      ∑ s : Fin L, a s • circPermMatrix L s :=
  TauCeti.circLift_sum_fin L a

/-- Entrywise cyclic-shift evaluation of `liftPoly L (∑ s, a_s D^s)`: the `(i, j)` entry is
`a ((j + L - i) mod L)`, showing that each row is the cyclic right shift of the coefficient
vector. -/
theorem liftPoly_sum_fin_apply {L : ℕ} [NeZero L] (a : Fin L → ZMod 2) (i j : Fin L) :
    liftPoly L (∑ s : Fin L, a s • polyGen L ^ (s : ℕ)) i j =
      a ⟨((j : ℕ) + L - (i : ℕ)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
  rw [liftPoly_sum_fin]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, circPermMatrix_eq_ite]
  let s₀ : Fin L := ⟨((j : ℕ) + L - (i : ℕ)) % L, Nat.mod_lt _ (NeZero.pos L)⟩
  rw [Finset.sum_eq_single s₀]
  · have hmod : ((i : ℕ) + (s₀ : ℕ)) % L = (j : ℕ) % L := by
      simp only [s₀, Nat.add_mod_mod]
      have hadd : (i : ℕ) + ((j : ℕ) + L - (i : ℕ)) = (j : ℕ) + L := by omega
      rw [hadd, Nat.add_mod_right]
    simp [hmod, s₀]
  · intro s _ hs
    have hne : (j : ℕ) % L ≠ ((i : ℕ) + (s : ℕ)) % L := by
      intro heq
      apply hs
      apply Fin.ext
      change (s : ℕ) = ((j : ℕ) + L - (i : ℕ)) % L
      have hL : 0 < L := NeZero.pos L
      have hsL : (s : ℕ) < L := s.isLt
      have hiL : (i : ℕ) < L := i.isLt
      have hjL : (j : ℕ) < L := j.isLt
      rw [Nat.mod_eq_of_lt hjL] at heq
      have h1 : ((i : ℕ) + (s : ℕ)) % L = (j : ℕ) := heq.symm
      by_cases his : (i : ℕ) + (s : ℕ) < L
      · rw [Nat.mod_eq_of_lt his] at h1
        have h2 : (j : ℕ) + L - (i : ℕ) = (s : ℕ) + L := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hsL]
      · have hsub : (i : ℕ) + (s : ℕ) - L < L := by omega
        have h3 : ((i : ℕ) + (s : ℕ)) % L = (i : ℕ) + (s : ℕ) - L := by
          rw [← Nat.mod_eq_of_lt hsub, ← Nat.add_mod_right ((i : ℕ) + (s : ℕ) - L) L]
          congr 1; omega
        rw [h3] at h1
        have h2 : (j : ℕ) + L - (i : ℕ) = (s : ℕ) := by omega
        rw [h2, Nat.mod_eq_of_lt hsL]
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ s₀) hmem

/-- The first row of `liftPoly L (∑ s, a_s D^s)` is exactly the coefficient vector `a`. -/
theorem liftPoly_sum_fin_row_zero {L : ℕ} [NeZero L] (a : Fin L → ZMod 2) (j : Fin L) :
    liftPoly L (∑ s : Fin L, a s • polyGen L ^ (s : ℕ)) ⟨0, NeZero.pos L⟩ j = a j := by
  rw [liftPoly_sum_fin_apply]
  congr 1
  ext
  simp [Nat.mod_eq_of_lt j.isLt]

/-- Circulant lifting sends the generator `polyGen L` to `circPermMatrix L 1`. -/
theorem liftPoly_gen (L : ℕ) : liftPoly L (polyGen L) = circPermMatrix L 1 :=
  TauCeti.circLift_gen L

/-- Circulant lifting sends `polyGen L ^ s` to `circPermMatrix L s`. -/
theorem liftPoly_gen_pow (L s : ℕ) : liftPoly L (polyGen L ^ s) = circPermMatrix L s :=
  TauCeti.circLift_gen_pow L s

/-- Canonically flattened `(m * L) × (n * L)` binary circulant lifting `L_L(B)` of a polynomial
matrix `B : Matrix (Fin m) (Fin n) (QuotRing L)`. -/
noncomputable abbrev liftPolyMatrix {L m n : ℕ}
    (B : Matrix (Fin m) (Fin n) (QuotRing L)) :
    Matrix (Fin (m * L)) (Fin (n * L)) (ZMod 2) :=
  TauCeti.circLiftMatrix B

/-- Block-indexed `(m × Fin L) × (n × Fin L)` binary circulant lifting of a polynomial matrix
`B : Matrix m n (QuotRing L)`. -/
noncomputable abbrev liftPolyBlockMatrix {L : ℕ} {m n : Type*}
    (B : Matrix m n (QuotRing L)) :
    Matrix (m × Fin L) (n × Fin L) (ZMod 2) :=
  TauCeti.circLiftBlockMatrix B

/-- Entrywise evaluation of `liftPolyMatrix` on canonical product indices. -/
theorem liftPolyMatrix_apply {L m n : ℕ} (B : Matrix (Fin m) (Fin n) (QuotRing L))
    (i : Fin m) (u : Fin L) (j : Fin n) (v : Fin L) :
    liftPolyMatrix B (finProdFinEquiv (i, u)) (finProdFinEquiv (j, v)) =
      liftPoly L (B i j) u v :=
  TauCeti.circLiftMatrix_apply B i u j v

/-- `liftPolyMatrix` preserves the zero matrix. -/
theorem liftPolyMatrix_zero {L m n : ℕ} :
    liftPolyMatrix (0 : Matrix (Fin m) (Fin n) (QuotRing L)) = 0 :=
  TauCeti.circLiftMatrix_zero

/-- `liftPolyMatrix` preserves the identity matrix. -/
theorem liftPolyMatrix_one {L n : ℕ} :
    liftPolyMatrix (1 : Matrix (Fin n) (Fin n) (QuotRing L)) = 1 :=
  TauCeti.circLiftMatrix_one

/-- `liftPolyMatrix` preserves matrix addition. -/
theorem liftPolyMatrix_add {L m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) (QuotRing L)) :
    liftPolyMatrix (A + B) = liftPolyMatrix A + liftPolyMatrix B :=
  TauCeti.circLiftMatrix_add A B

/-- `liftPolyMatrix` preserves matrix multiplication. -/
theorem liftPolyMatrix_mul {L l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) (QuotRing L))
    (B : Matrix (Fin m) (Fin n) (QuotRing L)) :
    liftPolyMatrix (A * B) = liftPolyMatrix A * liftPolyMatrix B :=
  TauCeti.circLiftMatrix_mul A B

/-- `liftPolyMatrix` commutes with horizontal block concatenation `Matrix.fromCols` up to
canonical `Fin` sum-product reindexing. -/
theorem liftPolyMatrix_fromCols {L m n₁ n₂ : ℕ}
    (B₁ : Matrix (Fin m) (Fin n₁) (QuotRing L))
    (B₂ : Matrix (Fin m) (Fin n₂) (QuotRing L)) :
    liftPolyMatrix (Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols B₁ B₂)) =
      Matrix.reindex (Equiv.refl _) (finSumFinEquiv.trans (finCongr (Nat.add_mul n₁ n₂ L).symm))
        (Matrix.fromCols (liftPolyMatrix B₁) (liftPolyMatrix B₂)) :=
  TauCeti.circLiftMatrix_fromCols B₁ B₂

/-- `liftPolyMatrix` commutes with vertical block concatenation `Matrix.fromRows` up to
canonical `Fin` sum-product reindexing. -/
theorem liftPolyMatrix_fromRows {L m₁ m₂ n : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n) (QuotRing L))
    (B₂ : Matrix (Fin m₂) (Fin n) (QuotRing L)) :
    liftPolyMatrix (Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B₁ B₂)) =
      Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.add_mul m₁ m₂ L).symm)) (Equiv.refl _)
        (Matrix.fromRows (liftPolyMatrix B₁) (liftPolyMatrix B₂)) :=
  TauCeti.circLiftMatrix_fromRows B₁ B₂

/-- Entrywise evaluation of `liftPolyBlockMatrix`. -/
theorem liftPolyBlockMatrix_apply {L : ℕ} {m n : Type*}
    (B : Matrix m n (QuotRing L)) (i : m × Fin L) (j : n × Fin L) :
    liftPolyBlockMatrix B i j = liftPoly L (B i.1 j.1) i.2 j.2 :=
  TauCeti.circLiftBlockMatrix_apply B i j

/-- `liftPolyBlockMatrix` preserves the zero matrix. -/
theorem liftPolyBlockMatrix_zero {L : ℕ} {m n : Type*} :
    liftPolyBlockMatrix (0 : Matrix m n (QuotRing L)) = 0 :=
  TauCeti.circLiftBlockMatrix_zero

/-- `liftPolyBlockMatrix` preserves the identity matrix. -/
theorem liftPolyBlockMatrix_one {L : ℕ} {n : Type*} [DecidableEq n] :
    liftPolyBlockMatrix (1 : Matrix n n (QuotRing L)) = 1 :=
  TauCeti.circLiftBlockMatrix_one

/-- `liftPolyBlockMatrix` preserves matrix addition. -/
theorem liftPolyBlockMatrix_add {L : ℕ} {m n : Type*}
    (A B : Matrix m n (QuotRing L)) :
    liftPolyBlockMatrix (A + B) = liftPolyBlockMatrix A + liftPolyBlockMatrix B :=
  TauCeti.circLiftBlockMatrix_add A B

/-- `liftPolyBlockMatrix` preserves matrix multiplication. -/
theorem liftPolyBlockMatrix_mul {L : ℕ} {l m n : Type*} [Fintype m]
    (A : Matrix l m (QuotRing L)) (B : Matrix m n (QuotRing L)) :
    liftPolyBlockMatrix (A * B) = liftPolyBlockMatrix A * liftPolyBlockMatrix B :=
  TauCeti.circLiftBlockMatrix_mul A B

/-- `liftPolyBlockMatrix` commutes with horizontal block concatenation `Matrix.fromCols`. -/
theorem liftPolyBlockMatrix_fromCols {L : ℕ} {m n₁ n₂ : Type*}
    (B₁ : Matrix m n₁ (QuotRing L)) (B₂ : Matrix m n₂ (QuotRing L)) :
    liftPolyBlockMatrix (Matrix.fromCols B₁ B₂) =
      Matrix.reindex (Equiv.refl _) (Equiv.sumProdDistrib n₁ n₂ (Fin L)).symm
        (Matrix.fromCols (liftPolyBlockMatrix B₁) (liftPolyBlockMatrix B₂)) :=
  TauCeti.circLiftBlockMatrix_fromCols B₁ B₂

/-- `liftPolyBlockMatrix` commutes with vertical block concatenation `Matrix.fromRows`. -/
theorem liftPolyBlockMatrix_fromRows {L : ℕ} {m₁ m₂ n : Type*}
    (B₁ : Matrix m₁ n (QuotRing L)) (B₂ : Matrix m₂ n (QuotRing L)) :
    liftPolyBlockMatrix (Matrix.fromRows B₁ B₂) =
      Matrix.reindex (Equiv.sumProdDistrib m₁ m₂ (Fin L)).symm (Equiv.refl _)
        (Matrix.fromRows (liftPolyBlockMatrix B₁) (liftPolyBlockMatrix B₂)) :=
  TauCeti.circLiftBlockMatrix_fromRows B₁ B₂

/-! ### Section III-B: Polynomial Conjugation and Matrix Conjugate Transpose -/

/-- Polynomial conjugation on `QuotRing L` is additive: `(p + q)* = p* + q*`. -/
theorem polyConj_add {L : ℕ} (p q : QuotRing L) :
    polyConj L (p + q) = polyConj L p + polyConj L q :=
  map_add (polyConj L) p q

/-- Polynomial conjugation on `QuotRing L` is `ZMod 2`-homogeneous: `(c • p)* = c • p*`. -/
theorem polyConj_smul {L : ℕ} (c : ZMod 2) (p : QuotRing L) :
    polyConj L (c • p) = c • polyConj L p :=
  map_smul (polyConj L) c p

/-- For `L ≠ 0`, polynomial conjugation on `QuotRing L` is an involution: `(p*)* = p`. -/
theorem polyConj_involutive (L : ℕ) [NeZero L] :
    Function.Involutive (polyConj L) :=
  TauCeti.polyConj_involutive L

/-- Pointwise form of `polyConj_involutive`: `(p*)* = p` for `p : QuotRing L` (`L ≠ 0`). -/
theorem polyConj_polyConj {L : ℕ} [NeZero L] (p : QuotRing L) :
    polyConj L (polyConj L p) = p :=
  TauCeti.polyConj_polyConj p

/-- Polynomial conjugation on `QuotRing L` is multiplicative: `(p * q)* = p* * q*`. -/
theorem polyConj_mul {L : ℕ} (p q : QuotRing L) :
    polyConj L (p * q) = polyConj L p * polyConj L q :=
  map_mul (polyConj L) p q

/-- Entrywise conjugate transpose `B*` of a polynomial matrix `B : Matrix m n (QuotRing L)`,
defined by `(B*) i j = (B j i)*`. -/
noncomputable abbrev matConjTranspose {m n : Type*} {L : ℕ}
    (B : Matrix m n (QuotRing L)) : Matrix n m (QuotRing L) :=
  TauCeti.matConjTranspose B

/-- Entrywise evaluation of `matConjTranspose B` at `(i, j)`. -/
theorem matConjTranspose_apply {m n : Type*} {L : ℕ}
    (B : Matrix m n (QuotRing L)) (i : n) (j : m) :
    matConjTranspose B i j = polyConj L (B j i) :=
  TauCeti.matConjTranspose_apply B i j

/-- Conjugate transpose fixes the zero matrix: `(0 : Matrix m n (QuotRing L))* = 0`. -/
theorem matConjTranspose_zero {m n : Type*} {L : ℕ} :
    matConjTranspose (0 : Matrix m n (QuotRing L)) = 0 :=
  TauCeti.matConjTranspose_zero

/-- Conjugate transpose fixes the identity matrix: `(1 : Matrix m m (QuotRing L))* = 1`. -/
theorem matConjTranspose_one {m : Type*} [DecidableEq m] {L : ℕ} :
    matConjTranspose (1 : Matrix m m (QuotRing L)) = 1 :=
  TauCeti.matConjTranspose_one

/-- Conjugate transpose distributes over matrix addition: `(A + B)* = A* + B*`. -/
theorem matConjTranspose_add {m n : Type*} {L : ℕ}
    (A B : Matrix m n (QuotRing L)) :
    matConjTranspose (A + B) = matConjTranspose A + matConjTranspose B :=
  TauCeti.matConjTranspose_add A B

/-- Conjugate transpose commutes with `ZMod 2`-scalar multiplication: `(c • A)* = c • A*`. -/
theorem matConjTranspose_smul {m n : Type*} {L : ℕ}
    (c : ZMod 2) (A : Matrix m n (QuotRing L)) :
    matConjTranspose (c • A) = c • matConjTranspose A :=
  TauCeti.matConjTranspose_smul c A

/-- Conjugate transpose reverses matrix multiplication order: `(A * B)* = B* * A*`. -/
theorem matConjTranspose_mul {l m n : Type*} {L : ℕ} [Fintype m]
    (A : Matrix l m (QuotRing L)) (B : Matrix m n (QuotRing L)) :
    matConjTranspose (A * B) = matConjTranspose B * matConjTranspose A :=
  TauCeti.matConjTranspose_mul A B

/-- For `L ≠ 0`, conjugate transpose on polynomial matrices is involutive: `(A*)* = A`. -/
theorem matConjTranspose_involutive {m n : Type*} {L : ℕ} [NeZero L]
    (A : Matrix m n (QuotRing L)) :
    matConjTranspose (matConjTranspose A) = A :=
  TauCeti.matConjTranspose_involutive A

/-- Conjugate transpose exchanges horizontal and vertical block concatenation:
`[A | B]* = [A* ; B*]`. -/
theorem matConjTranspose_fromCols {m n₁ n₂ : Type*} {L : ℕ}
    (A : Matrix m n₁ (QuotRing L)) (B : Matrix m n₂ (QuotRing L)) :
    matConjTranspose (Matrix.fromCols A B) =
      Matrix.fromRows (matConjTranspose A) (matConjTranspose B) :=
  TauCeti.matConjTranspose_fromCols A B

/-- Conjugate transpose exchanges vertical and horizontal block concatenation:
`[A ; B]* = [A* | B*]`. -/
theorem matConjTranspose_fromRows {m₁ m₂ n : Type*} {L : ℕ}
    (A : Matrix m₁ n (QuotRing L)) (B : Matrix m₂ n (QuotRing L)) :
    matConjTranspose (Matrix.fromRows A B) =
      Matrix.fromCols (matConjTranspose A) (matConjTranspose B) :=
  TauCeti.matConjTranspose_fromRows A B

/-- Conjugate transpose distributes over the Kronecker product: `(A ⊗ₖ B)* = A* ⊗ₖ B*`. -/
theorem matConjTranspose_kronecker {m n p q : Type*} {L : ℕ}
    (A : Matrix m n (QuotRing L)) (B : Matrix p q (QuotRing L)) :
    matConjTranspose (A ⊗ₖ B) = matConjTranspose A ⊗ₖ matConjTranspose B :=
  TauCeti.matConjTranspose_kronecker A B

/-- Special case `(A ⊗ₖ 1)* = A* ⊗ₖ 1` of `matConjTranspose_kronecker`. -/
theorem matConjTranspose_kronecker_one {m n r : Type*} [DecidableEq r] {L : ℕ}
    (A : Matrix m n (QuotRing L)) :
    matConjTranspose (A ⊗ₖ (1 : Matrix r r (QuotRing L))) =
      matConjTranspose A ⊗ₖ (1 : Matrix r r (QuotRing L)) := by
  rw [matConjTranspose_kronecker, matConjTranspose_one]

/-- Special case `(1 ⊗ₖ A)* = 1 ⊗ₖ A*` of `matConjTranspose_kronecker`. -/
theorem matConjTranspose_one_kronecker {r m n : Type*} [DecidableEq r] {L : ℕ}
    (A : Matrix m n (QuotRing L)) :
    matConjTranspose ((1 : Matrix r r (QuotRing L)) ⊗ₖ A) =
      (1 : Matrix r r (QuotRing L)) ⊗ₖ matConjTranspose A := by
  rw [matConjTranspose_kronecker, matConjTranspose_one]

/-- Conjugate transpose commutes with canonical `Fin`-reindexed Kronecker products:
`(Matrix.kroneckerReindex A B)* = Matrix.kroneckerReindex (A*) (B*)`. -/
theorem matConjTranspose_kroneckerReindex {L m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) (QuotRing L))
    (B : Matrix (Fin m₂) (Fin n₂) (QuotRing L)) :
    matConjTranspose (Matrix.kroneckerReindex A B) =
      Matrix.kroneckerReindex (matConjTranspose A) (matConjTranspose B) := by
  ext i j
  rw [matConjTranspose_apply, Matrix.kroneckerReindex_apply, Matrix.kroneckerReindex_apply,
    polyConj_mul, matConjTranspose_apply, matConjTranspose_apply]

/-- Special case `(Matrix.kroneckerReindex A 1)* = Matrix.kroneckerReindex (A*) 1` of
`matConjTranspose_kroneckerReindex`. -/
theorem matConjTranspose_kroneckerReindex_one {L m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) (QuotRing L)) :
    matConjTranspose
        (Matrix.kroneckerReindex A (1 : Matrix (Fin r) (Fin r) (QuotRing L))) =
      Matrix.kroneckerReindex
        (matConjTranspose A) (1 : Matrix (Fin r) (Fin r) (QuotRing L)) := by
  rw [matConjTranspose_kroneckerReindex, matConjTranspose_one]

/-- Special case `(Matrix.kroneckerReindex 1 A)* = Matrix.kroneckerReindex 1 (A*)` of
`matConjTranspose_kroneckerReindex`. -/
theorem matConjTranspose_one_kroneckerReindex {L r m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (QuotRing L)) :
    matConjTranspose
        (Matrix.kroneckerReindex (1 : Matrix (Fin r) (Fin r) (QuotRing L)) A) =
      Matrix.kroneckerReindex
        (1 : Matrix (Fin r) (Fin r) (QuotRing L)) (matConjTranspose A) := by
  rw [matConjTranspose_kroneckerReindex, matConjTranspose_one]

/-- For `L ≠ 0`, `liftPolyMatrix` intertwines `matConjTranspose` with binary matrix transpose. -/
theorem liftPolyMatrix_matConjTranspose {L m n : ℕ} [NeZero L]
    (B : Matrix (Fin m) (Fin n) (QuotRing L)) :
    liftPolyMatrix (matConjTranspose B) = (liftPolyMatrix B)ᵀ :=
  TauCeti.circLiftMatrix_matConjTranspose B

/-- For `L ≠ 0`, `liftPolyBlockMatrix` intertwines `matConjTranspose` with binary matrix
transpose. -/
theorem liftPolyBlockMatrix_matConjTranspose {L : ℕ} {m n : Type*} [NeZero L]
    (B : Matrix m n (QuotRing L)) :
    liftPolyBlockMatrix (matConjTranspose B) = (liftPolyBlockMatrix B)ᵀ :=
  TauCeti.circLiftBlockMatrix_matConjTranspose B

end Papers.arxiv_2609_01305
