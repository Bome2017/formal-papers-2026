module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valeriya Kirova, "Formal Matrix Rings with the Involution Property", arXiv:2610.04709,
https://arxiv.org/abs/2610.04709. Original paper copyright (c) 2026 Valeriya Kirova, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2610_04709/README.md. -/

public import PaperLib.RingTheory.Idempotents.InvolutionClean
public import PaperLib.RingTheory.Morita.FormalMatrix.Block

import Mathlib.Tactic.Abel

/-!
# Formal Matrix Rings of Arbitrary Finite Order with the Involution Property

Formalizes Theorem 1 of Valeriya Kirova, *Formal Matrix Rings with the Involution Property*
(`arXiv:2610.04709`), establishing directly via the paper's Schur-complement factorization
`P * V * Q = 1` and induction on `n` that a formal matrix ring of arbitrary finite order has the
involution property whenever all of its diagonal rings have the involution property, together with
the full matrix ring specialization.

## Main declarations

* `Papers.arxiv_2610_04709.morita_hasInvolutionProperty`: Schur-complement involution lifting for
  `2 × 2` Morita block rings `C.MatrixRing` (`main__2_.tex`, L374--L446).
* `Papers.arxiv_2610_04709.theorem7_hasInvolutionProperty_fin`: Theorem 1 for `Fin n` (formal
  matrix ring of order `n`, with `∀ i, Ring.HasInvolutionProperty (R i)`).
* `Papers.arxiv_2610_04709.theorem7_hasInvolutionProperty`: general finite-index form over any
  `[Fintype ι] [DecidableEq ι]`.
* `Papers.arxiv_2610_04709.theorem7_matrix`: full `n × n` matrix ring specialization.

## Source correspondence

* `main__2_.tex` (`arXiv:2610.04709`):
  * Theorem 1 (L311--L447): `Papers.arxiv_2610_04709.morita_hasInvolutionProperty`,
    `Papers.arxiv_2610_04709.theorem7_hasInvolutionProperty_fin`,
    `Papers.arxiv_2610_04709.theorem7_hasInvolutionProperty`,
    `Papers.arxiv_2610_04709.theorem7_matrix`.
-/

public section

namespace Papers.arxiv_2610_04709

open MulOpposite

universe u v

private lemma morita_schur_complement_unit {R A B P Q : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] [Ring B] [Algebra R B] [AddCommGroup P] [Module R P] [Module A P]
    [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P] [AddCommGroup Q] [Module R Q] [Module B Q]
    [Module Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q] (C : Algebra.MoritaPairing R A B P Q)
    (U : Aˣ) (u : Bˣ) (B₀ : P) (C₀ : Q) :
    IsUnit (⟨(U : A), B₀, C₀, C.sndPairing (op (↑U⁻¹ : A) • C₀) B₀ + (u : B)⟩ : C.MatrixRing) := by
  let V : C.MatrixRing := ⟨(U : A), B₀, C₀, C.sndPairing (op (↑U⁻¹ : A) • C₀) B₀ + (u : B)⟩
  let Pmat : C.MatrixRing := ⟨1, 0, -(op (↑U⁻¹ : A) • C₀), 1⟩
  let Pinv : C.MatrixRing := ⟨1, 0, op (↑U⁻¹ : A) • C₀, 1⟩
  have hP1 : Pinv * Pmat = 1 := by ext <;> simp [Pmat, Pinv]
  have hP2 : Pmat * Pinv = 1 := by ext <;> simp [Pmat, Pinv]
  have hPinvUnit : IsUnit Pinv := ⟨⟨Pinv, Pmat, hP1, hP2⟩, rfl⟩
  have hPV : Pmat * V = ⟨(U : A), B₀, 0, (u : B)⟩ := by
    ext
    · simp [Pmat, V]
    · simp [Pmat, V]
    · simp only [Algebra.MoritaPairing.MatrixRing.mul_bl, Pmat, V, smul_neg, one_smul]
      rw [← mul_smul, ← op_mul, Units.inv_mul, op_one, one_smul, neg_add_cancel]
    · rw [Algebra.MoritaPairing.MatrixRing.mul_br]
      dsimp only [Pmat, V]
      rw [map_neg, LinearMap.neg_apply, one_mul, ← add_assoc, neg_add_cancel, zero_add]
  let Qmat : C.MatrixRing :=
    ⟨(↑U⁻¹ : A), -((↑U⁻¹ : A) • (op (↑u⁻¹ : B) • B₀)), 0, (↑u⁻¹ : B)⟩
  have hPVQ : (Pmat * V) * Qmat = 1 := by
    rw [hPV]
    ext
    · simp [Qmat]
    · simp only [Algebra.MoritaPairing.MatrixRing.mul_tr, Qmat, smul_neg, ← mul_smul,
        Units.mul_inv, one_smul, neg_add_cancel, Algebra.MoritaPairing.MatrixRing.one_tr]
    · simp [Qmat]
    · simp [Qmat]
  have hQPV : Qmat * (Pmat * V) = 1 := by
    rw [hPV]
    ext
    · simp [Qmat]
    · simp only [Algebra.MoritaPairing.MatrixRing.mul_tr, Qmat, smul_neg,
        ← smul_comm (↑U⁻¹ : A) (op (u : B)), ← mul_smul, ← op_mul, Units.inv_mul, op_one,
        one_smul, add_neg_cancel, Algebra.MoritaPairing.MatrixRing.one_tr]
    · simp [Qmat]
    · simp [Qmat]
  have hPVUnit : IsUnit (Pmat * V) := ⟨⟨Pmat * V, Qmat, hPVQ, hQPV⟩, rfl⟩
  have hVeq : V = Pinv * (Pmat * V) := by rw [← mul_assoc, hP1, one_mul]
  change IsUnit V
  rw [hVeq]
  exact hPinvUnit.mul hPVUnit

/-- For any `2 × 2` Morita block ring `C.MatrixRing`, if both diagonal blocks `A` and `B` have
the involution property, then `C.MatrixRing` has the involution property via the decomposition
`M = ⟨U, B₀, C₀, a + u⟩ + ⟨D, 0, 0, v⟩` and `P * V * Q = 1`. -/
theorem morita_hasInvolutionProperty {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P]
    [SMulCommClass A Bᵐᵒᵖ P] [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q]
    [SMulCommClass B Aᵐᵒᵖ Q] (C : Algebra.MoritaPairing R A B P Q)
    [hA : Ring.HasInvolutionProperty A] [hB : Ring.HasInvolutionProperty B] :
    Ring.HasInvolutionProperty C.MatrixRing where
  hasInvolutionDecomp M := by
    obtain ⟨U, D, hU, hD, htl⟩ := hA.hasInvolutionDecomp M.tl
    obtain ⟨Uunit, rfl⟩ := hU
    let a : B := C.sndPairing (op (↑Uunit⁻¹ : A) • M.bl) M.tr
    obtain ⟨u, v, hu, hv, hbr⟩ := hB.hasInvolutionDecomp (M.br - a)
    obtain ⟨uUnit, rfl⟩ := hu
    let V : C.MatrixRing := ⟨(Uunit : A), M.tr, M.bl, a + (uUnit : B)⟩
    let W : C.MatrixRing := ⟨D, 0, 0, v⟩
    have hsum : M = V + W := by
      ext
      · exact htl
      · exact (add_zero M.tr).symm
      · exact (add_zero M.bl).symm
      · have hbr' : M.br = a + (uUnit : B) + v := by
          rw [sub_eq_iff_eq_add.mp hbr]
          abel
        exact hbr'
    have hW : Ring.IsInvolutionElem W := by
      rw [Ring.isInvolutionElem_iff, sq]
      ext <;> simp [W, hD.mul_self, hv.mul_self]
    exact ⟨V, W, morita_schur_complement_unit C Uunit uUnit M.tr M.bl, hW, hsum⟩

/-- If `C` is a formal matrix pairing on `Fin n` whose diagonal rings `R i` all have the
involution property, then `Ring.FormalMatrix C` has the involution property. -/
theorem theorem7_hasInvolutionProperty_fin :
    ∀ {n : ℕ} {R : Fin n → Type u} [∀ i, Ring (R i)] {M : Fin n → Fin n → Type v}
      [∀ i j, AddCommGroup (M i j)] [∀ i j, Module (R i) (M i j)]
      [∀ i j, Module (R j)ᵐᵒᵖ (M i j)] [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)]
      (C : Ring.FormalMatrixPairing R M) [∀ i, Ring.HasInvolutionProperty (R i)],
      Ring.HasInvolutionProperty (Ring.FormalMatrix C)
  | 0, _, _, _, _, _, _, _, _, _ => Ring.instHasInvolutionPropertyOfSubsingleton
  | n + 1, R, _, M, _, _, _, _, C, hR => by
    have instCast : ∀ i : Fin n, Ring.HasInvolutionProperty (R (Fin.castSuccEmb i)) :=
      fun i ↦ hR (Fin.castSuccEmb i)
    have instTopLeft :
        Ring.HasInvolutionProperty (Ring.FormalMatrix (C.restrict Fin.castSuccEmb)) :=
      theorem7_hasInvolutionProperty_fin (C.restrict Fin.castSuccEmb)
    have instLastRing :
        Ring.HasInvolutionProperty (R (Ring.finLastEmb n ())) :=
      hR (Ring.finLastEmb n ())
    have instBotRight :
        Ring.HasInvolutionProperty (Ring.FormalMatrix (C.restrict (Ring.finLastEmb n))) :=
      (Ring.FormalMatrix.uniqueRingEquiv (C.restrict (Ring.finLastEmb n))).hasInvolutionProperty_iff
        |>.mpr instLastRing
    exact (Ring.FormalMatrix.finSuccBlockRingEquiv C).hasInvolutionProperty_iff.mpr
      (morita_hasInvolutionProperty (C.sumMoritaPairing Ring.castSuccEmb_ne_finLastEmb))

/-- If `C` is a formal matrix pairing on `[Fintype ι] [DecidableEq ι]` whose diagonal rings `R i`
all have the involution property, then `Ring.FormalMatrix C` has the involution property. -/
theorem theorem7_hasInvolutionProperty {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ι → Type u} [∀ i, Ring (R i)] {M : ι → ι → Type v} [∀ i j, AddCommGroup (M i j)]
    [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)]
    [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] (C : Ring.FormalMatrixPairing R M)
    [hR : ∀ i, Ring.HasInvolutionProperty (R i)] :
    Ring.HasInvolutionProperty (Ring.FormalMatrix C) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have instReindexDiag : ∀ k : Fin (Fintype.card ι), Ring.HasInvolutionProperty (R (e k)) :=
    fun k ↦ hR (e k)
  have instReindex : Ring.HasInvolutionProperty (Ring.FormalMatrix (C.reindex e)) :=
    @theorem7_hasInvolutionProperty_fin _ _ _ _ _ _ _ _ (C.reindex e) instReindexDiag
  exact (Ring.FormalMatrix.reindexRingEquiv e C).hasInvolutionProperty_iff.mp instReindex

/-- If `A` has the involution property, then `Matrix (Fin n) (Fin n) A` has the involution
property. -/
theorem theorem7_matrix {n : ℕ} {A : Type*} [Ring A] [Ring.HasInvolutionProperty A] :
    Ring.HasInvolutionProperty (Matrix (Fin n) (Fin n) A) :=
  (Ring.FormalMatrix.matrixRingEquiv (ι := Fin n) (A := A)).hasInvolutionProperty_iff.mp
    (theorem7_hasInvolutionProperty_fin (Ring.FormalMatrixPairing.ofMatrix (Fin n) A))

end Papers.arxiv_2610_04709
