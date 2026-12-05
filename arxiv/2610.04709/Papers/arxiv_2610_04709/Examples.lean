module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valeriya Kirova, "Formal Matrix Rings with the Involution Property", arXiv:2610.04709,
https://arxiv.org/abs/2610.04709. Original paper copyright (c) 2026 Valeriya Kirova, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2610_04709/README.md. -/

public import Papers.arxiv_2610_04709.UpperTriangular
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Tactic.NormNum

/-!
# Examples and Counterexamples for the Involution Property

Formalizes Examples 1--2 and Counterexamples 1--2 of Valeriya Kirova, *Formal Matrix Rings with
the Involution Property* (`arXiv:2610.04709`), executing each example and counterexample proof
directly from Proposition 1 (`proposition6_hasInvolutionProperty_iff`) and Lemma 1
(`lemma5_isInvolutionElem_iff`).

## Main declarations

* `Papers.arxiv_2610_04709.example8_witness`,
  `Papers.arxiv_2610_04709.example8_field_char_ne_two`: Example 1 (every field `F` with
  `ringChar F ≠ 2` has the involution property via `(a - 1) + 1` or `2 + (-1)`).
* `Papers.arxiv_2610_04709.example9_upperTriangular_zmod3`,
  `Papers.arxiv_2610_04709.example9_explicit_matrix_decomp`: Example 2 (`T₂(ZMod 3)` has the
  involution property by Proposition 1, with explicit decomposition
  `[[0, 1], [0, 2]] = [[1, 1], [0, 1]] + [[2, 0], [0, 1]]`).
* `Papers.arxiv_2610_04709.counterexample10_zmod2`: Counterexample 1 (`ZMod 2` does not have
  the involution property, and `1` has no involution decomposition).
* `Papers.arxiv_2610_04709.counterexample11_int`,
  `Papers.arxiv_2610_04709.counterexample11_upperTriangular_int`: Counterexample 2 (`ℤ` and
  `FormalTriangular ℤ ℤ ℤ` do not have the involution property).

## Source correspondence

* `main__2_.tex` (`arXiv:2610.04709`):
  * Example 1 (L454--L466): `Papers.arxiv_2610_04709.example8_field_char_ne_two`,
    `Papers.arxiv_2610_04709.example8_witness`.
  * Example 2 (L468--L513): `Papers.arxiv_2610_04709.example9_upperTriangular_zmod3`,
    `Papers.arxiv_2610_04709.example9_explicit_matrix_decomp`.
  * Counterexample 1 (L517--L525): `Papers.arxiv_2610_04709.counterexample10_zmod2`.
  * Counterexample 2 (L527--L545): `Papers.arxiv_2610_04709.counterexample11_int`,
    `Papers.arxiv_2610_04709.counterexample11_upperTriangular_int`.
-/

public section

namespace Papers.arxiv_2610_04709

/-- Explicit involution decomposition in a field `F` with `ringChar F ≠ 2`: for `a ≠ 1`,
`a = (a - 1) + 1`, and for `a = 1`, `1 = 2 + (-1)`. -/
theorem example8_witness {F : Type*} [Field F] (hchar : ringChar F ≠ 2) (a : F) :
    (a ≠ 1 → IsUnit (a - 1) ∧ Ring.IsInvolutionElem (1 : F) ∧ a = (a - 1) + 1) ∧
    (a = 1 → IsUnit (2 : F) ∧ Ring.IsInvolutionElem (-1 : F) ∧ a = 2 + (-1)) := by
  have h2 : (2 : F) ≠ 0 := by
    intro h2z
    have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by exact_mod_cast h2z)
    rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hz
    · rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
      · exact hp.ne_one h1
      · exact hchar h2'
    · rw [hz, zero_dvd_iff] at hdvd
      omega
  refine ⟨fun hne ↦ ⟨Ne.isUnit (sub_ne_zero.mpr hne), Ring.isInvolutionElem_one,
      (sub_add_cancel a 1).symm⟩,
    fun heq ↦ ⟨Ne.isUnit h2, Ring.isInvolutionElem_neg_one, by subst heq; norm_num⟩⟩

/-- Every field `F` of characteristic different from `2` has the involution property. -/
theorem example8_field_char_ne_two (F : Type*) [Field F] (hchar : ringChar F ≠ 2) :
    Ring.HasInvolutionProperty F where
  hasInvolutionDecomp a := by
    by_cases ha : a = 1
    · obtain ⟨hu, hv, hsum⟩ := (example8_witness hchar a).2 ha
      exact ⟨2, -1, hu, hv, hsum⟩
    · obtain ⟨hu, hv, hsum⟩ := (example8_witness hchar a).1 ha
      exact ⟨a - 1, 1, hu, hv, hsum⟩

/-- The upper-triangular matrix ring `FormalTriangular (ZMod 3) (ZMod 3) (ZMod 3)` has the
involution property. -/
theorem example9_upperTriangular_zmod3 :
    Ring.HasInvolutionProperty (FormalTriangular (ZMod 3) (ZMod 3) (ZMod 3)) := by
  have hF3 : Ring.HasInvolutionProperty (ZMod 3) :=
    example8_field_char_ne_two (ZMod 3) (by rw [ZMod.ringChar_zmod_n]; decide)
  exact proposition6_hasInvolutionProperty_iff.mpr ⟨hF3, hF3⟩

/-- Concrete matrix decomposition over `ZMod 3`: `⟨0, 1, 2⟩ = ⟨1, 1, 1⟩ + ⟨2, 0, 1⟩`, where
`⟨1, 1, 1⟩` is a unit and `⟨2, 0, 1⟩` is an involution. -/
theorem example9_explicit_matrix_decomp :
    IsUnit (⟨1, 1, 1⟩ : FormalTriangular (ZMod 3) (ZMod 3) (ZMod 3)) ∧
    Ring.IsInvolutionElem (⟨2, 0, 1⟩ : FormalTriangular (ZMod 3) (ZMod 3) (ZMod 3)) ∧
    (⟨0, 1, 2⟩ : FormalTriangular (ZMod 3) (ZMod 3) (ZMod 3)) = ⟨1, 1, 1⟩ + ⟨2, 0, 1⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨⟨1, 1, 1⟩, ⟨1, -1, 1⟩, ?_, ?_⟩, rfl⟩ <;>
      · rw [FormalTriangular.ext_iff]
        simp [FormalTriangular.mul_fst, FormalTriangular.mul_offDiag, FormalTriangular.mul_snd,
          FormalTriangular.one_fst, FormalTriangular.one_offDiag, FormalTriangular.one_snd]
  · rw [lemma5_isInvolutionElem_iff]
    exact ⟨Ring.isInvolutionElem_iff.mpr (by decide), Ring.isInvolutionElem_one, by simp⟩
  · ext <;> decide

/-- `ZMod 2` does not have the involution property (in fact `1` admits no involution
decomposition). -/
theorem counterexample10_zmod2 :
    ¬ Ring.HasInvolutionProperty (ZMod 2) ∧ ¬ Ring.HasInvolutionDecomp (1 : ZMod 2) := by
  have h1 : ¬ Ring.HasInvolutionDecomp (1 : ZMod 2) := by
    rintro ⟨u, v, hu, hv, hsum⟩
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) u with rfl | rfl
    · exact not_isUnit_zero hu
    · rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) v with rfl | rfl
      · simp [Ring.isInvolutionElem_iff] at hv
      · revert hsum; decide
  exact ⟨fun h ↦ h1 (h.hasInvolutionDecomp 1), h1⟩

/-- `ℤ` does not have the involution property (in fact `1` admits no involution decomposition). -/
theorem counterexample11_int :
    ¬ Ring.HasInvolutionProperty ℤ ∧ ¬ Ring.HasInvolutionDecomp (1 : ℤ) := by
  have h1 : ¬ Ring.HasInvolutionDecomp (1 : ℤ) := by
    rintro ⟨u, v, hu, hv, hsum⟩
    rw [Int.isUnit_iff] at hu
    rw [Ring.isInvolutionElem_iff_eq_one_or_eq_neg_one] at hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega
  exact ⟨fun h ↦ h1 (h.hasInvolutionDecomp 1), h1⟩

/-- The upper-triangular matrix ring `FormalTriangular ℤ ℤ ℤ` does not have the involution
property. -/
theorem counterexample11_upperTriangular_int :
    ¬ Ring.HasInvolutionProperty (FormalTriangular ℤ ℤ ℤ) := by
  rw [proposition6_hasInvolutionProperty_iff]
  exact fun h ↦ counterexample11_int.1 h.1

end Papers.arxiv_2610_04709
