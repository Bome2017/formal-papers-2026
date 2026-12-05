module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amine Aouichaoui, Fuad Kittaneh,
   Yicen Ma, "A proof of the Fong--Tsui conjecture", arXiv:2609.16236,
   https://arxiv.org/abs/2609.16236. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.LinearAlgebra.Complex.Module
public import Papers.arxiv_2609_16236.Quadratic
import Mathlib.Tactic.NoncommRing

/-!
# Proof of the Fong--Tsui Conjecture

This module formalizes the main result of Mohamed Amine Aouichaoui, Fuad
Kittaneh, and Yicen Ma, *A proof of the Fong--Tsui conjecture* (`arXiv:2609.16236`): if a bounded
linear operator `T` on a complex Hilbert space `E` satisfies `|T| ≤ |Re T|`, then `T` is
self-adjoint.

## Main declarations

* `Papers.arxiv_2609_16236.fong_tsui`: proves `IsSelfAdjoint T` whenever
  `CFC.abs T ≤ CFC.abs (ℜ T : E →L[ℂ] E)`.
* `Papers.arxiv_2609_16236.fong_tsui_nontrivial_witness`: non-vacuity sanity check instantiating
  `fong_tsui` on a nonzero operator on `EuclideanSpace ℂ (Fin 2)`.

## Source correspondence

* `Papers.arxiv_2609_16236.fong_tsui`:
  `Fong_Tsui_conjecture_proof.tex`,
  Theorem `\label{thm:main}` (lines 90--92) and its proof (lines 265--277).

## Formalization Notes

None.
-/

public section

open scoped ComplexStarModule

namespace Papers.arxiv_2609_16236

/-- For a bounded linear operator `T` on a complex Hilbert space `E`, if
`CFC.abs T ≤ CFC.abs (ℜ T : E →L[ℂ] E)`, then `T` is self-adjoint. -/
theorem fong_tsui {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hT : CFC.abs T ≤ CFC.abs (ℜ T : E →L[ℂ] E)) :
    IsSelfAdjoint T := by
  set A : E →L[ℂ] E := (ℜ T : E →L[ℂ] E)
  set B : E →L[ℂ] E := (ℑ T : E →L[ℂ] E)
  have hA_sa : IsSelfAdjoint A := (ℜ T).2
  have hB_sa : IsSelfAdjoint B := (ℑ T).2
  have hT_decomp : A + Complex.I • B = T := realPart_add_I_smul_imaginaryPart T
  have hT_star : A - Complex.I • B = star T := by
    calc
      A - Complex.I • B = star A + star Complex.I • star B := by
        rw [hA_sa.star_eq, hB_sa.star_eq, Complex.star_def, Complex.conj_I,
          neg_smul, sub_eq_add_neg]
      _ = star (A + Complex.I • B) := by rw [star_add, star_smul]
      _ = star T := by rw [hT_decomp]
  set D : E →L[ℂ] E := CFC.abs A
  set K : E →L[ℂ] E := D - CFC.abs T
  have hK_nonneg : 0 ≤ K := sub_nonneg.mpr hT
  have hK_le : K ≤ (1 : ℝ) • CFC.abs A := by
    rw [one_smul]
    exact sub_le_self D (CFC.abs_nonneg T)
  have hD_sq : D ^ 2 = A ^ 2 := by
    rw [sq, sq, CFC.abs_mul_abs, hA_sa.star_eq]
  have hT_abs_eq : CFC.abs T = D - K := by
    simp [K]
  have hquad_eq : B ^ 2 + Complex.I • (A * B - B * A) + D * K + K * D = K ^ 2 := by
    have h1 : A ^ 2 + B ^ 2 + Complex.I • (A * B - B * A) =
        A ^ 2 - D * K - K * D + K ^ 2 := by
      calc
        A ^ 2 + B ^ 2 + Complex.I • (A * B - B * A) =
            (A - Complex.I • B) * (A + Complex.I • B) := by
          simp only [sq, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
            Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, smul_sub]
          noncomm_ring
        _ = star T * T := by rw [hT_star, hT_decomp]
        _ = CFC.abs T * CFC.abs T := (CFC.abs_mul_abs T).symm
        _ = (D - K) * (D - K) := by rw [hT_abs_eq]
        _ = D ^ 2 - D * K - K * D + K ^ 2 := by
          simp only [sq]
          noncomm_ring
        _ = A ^ 2 - D * K - K * D + K ^ 2 := by rw [hD_sq]
    have h2 := congrArg (fun X ↦ X - A ^ 2 + D * K + K * D) h1
    calc
      B ^ 2 + Complex.I • (A * B - B * A) + D * K + K * D =
          A ^ 2 + B ^ 2 + Complex.I • (A * B - B * A) - A ^ 2 + D * K + K * D := by
        noncomm_ring
      _ = A ^ 2 - D * K - K * D + K ^ 2 - A ^ 2 + D * K + K * D := h2
      _ = K ^ 2 := by noncomm_ring
  have hineq : B ^ 2 + Complex.I • (A * B - B * A) + CFC.abs A * K + K * CFC.abs A ≤ K ^ 2 :=
    le_of_eq hquad_eq
  obtain ⟨hB_zero, -⟩ :=
    quadratic_modulus_eq_zero hA_sa hB_sa hK_nonneg zero_lt_one one_lt_two hK_le hineq
  have hT_eq_A : T = A := by
    rw [← hT_decomp, hB_zero, smul_zero, add_zero]
  rw [hT_eq_A]
  exact hA_sa

/-- Intended-domain non-vacuity sanity check: on the nontrivial complex Hilbert space
`EuclideanSpace ℂ (Fin 2)`, the identity operator satisfies the hypothesis of `fong_tsui`
nontrivially and is self-adjoint. -/
theorem fong_tsui_nontrivial_witness :
    let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
    T ≠ 0 ∧ CFC.abs T ≤ CFC.abs (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
      IsSelfAdjoint T := by
  intro T
  have hT_ne : T ≠ 0 := one_ne_zero
  have hre : (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = T := by
    simp [T, realPart_one]
  have hle : CFC.abs T ≤
      CFC.abs (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [hre]
  exact ⟨hT_ne, hle, fong_tsui T hle⟩

end Papers.arxiv_2609_16236
