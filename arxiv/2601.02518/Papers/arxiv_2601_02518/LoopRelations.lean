module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carlos A. Cadavid, Paulina Hoyos, Jay Jorgenson, Lejla Smajlović, and J. D. Vélez,
"Diffusion Computation versus Quantum Computation: A Comparative Model for Order Finding and
Factoring", arXiv:2601.02518 (v1), https://arxiv.org/abs/2601.02518. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_02518.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Int.GCD
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Exponent Words, Loop Relations, and Running GCD Divisibility

Formalization of Section 6.1 of Cadavid, Hoyos, Jorgenson, Smajlović,
and Vélez (`arXiv:2601.02518v1`): magnitude bounds on signed dyadic word exponents, loop
differences arising from nontrivial word collisions, divisibility by `orderOf b`, and
factoring/stabilization identities for the running greatest common divisor.

## Main declarations

- `Papers.arxiv_2601_02518.DyadicStep.abs_toInt_le`,
  `Papers.arxiv_2601_02518.abs_wordExponent_le`: exponent magnitude bound
  `|E(w)| ≤ L · 2^M`.
- `Papers.arxiv_2601_02518.loopDiff_of_nontrivialWordCollision`,
  `Papers.arxiv_2601_02518.exists_mul_orderOf_of_nontrivialWordCollision`,
  `Papers.arxiv_2601_02518.loopDiff_of_nontrivialWordCollision_zmod`: divisibility
  `orderOf b ∣ D(w, w')` and bound `0 < |D(w, w')| ≤ 2 L · 2^M` for nontrivial word collisions.
- `Papers.arxiv_2601_02518.dvd_finset_gcd_natAbs`,
  `Papers.arxiv_2601_02518.finset_gcd_natAbs_mul_eq`,
  `Papers.arxiv_2601_02518.finset_gcd_natAbs_mul_eq_self_iff`: divisibility and stabilization
  criterion for the running gcd of loop differences.

## Source correspondence

Corresponds to Subsection 6.1 (, ,
Proposition , Remark ) and the
opening gcd reduction of Subsection 6.2 of
`main_Jan1_PH_final.tex` (`arXiv:2601.02518v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02518

/-- Each dyadic step in `{±2^t : 0 ≤ t ≤ M}` has absolute value at most `2^M`. -/
theorem DyadicStep.abs_toInt_le {M : ℕ} (s : DyadicStep M) :
    |s.toInt| ≤ (2 : ℤ) ^ M := by
  have hpow : (2 : ℤ) ^ s.exp.val ≤ (2 : ℤ) ^ M :=
    pow_le_pow_right₀ (by decide) (Nat.lt_succ_iff.mp s.exp.isLt)
  cases h : s.sign <;> simp [DyadicStep.toInt_def, h, abs_pow, hpow]

/-- The integer exponent of a dyadic word of length `L` with exponents in `{0, ..., M}` satisfies
`|E(w)| ≤ L · 2^M`. -/
theorem abs_wordExponent_le {M : ℕ} (w : List (DyadicStep M)) :
    |wordExponent w| ≤ (w.length : ℤ) * (2 : ℤ) ^ M := by
  induction w with
  | nil => simp
  | cons s w ih =>
    simp only [wordExponent_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc |s.toInt + wordExponent w| ≤ |s.toInt| + |wordExponent w| := abs_add_le _ _
      _ ≤ (2 : ℤ) ^ M + (w.length : ℤ) * (2 : ℤ) ^ M := add_le_add s.abs_toInt_le ih
      _ = ((w.length : ℤ) + 1) * (2 : ℤ) ^ M := by ring

/-- A nontrivial word collision `(w, w')` of words of length at most `L` yields a nonzero loop
difference divisible by `orderOf b` with `0 < |D(w, w')| ≤ 2 L · 2^M`. -/
theorem loopDiff_of_nontrivialWordCollision {M L : ℕ} {G : Type*} [Group G] {b : G}
    {w w' : List (DyadicStep M)} (hw : w.length ≤ L) (hw' : w'.length ≤ L)
    (hcoll : IsNontrivialWordCollision b w w') :
    loopDiff w w' ≠ 0 ∧ (orderOf b : ℤ) ∣ loopDiff w w' ∧
      0 < |loopDiff w w'| ∧ |loopDiff w w'| ≤ 2 * (L : ℤ) * (2 : ℤ) ^ M := by
  rw [isNontrivialWordCollision_iff] at hcoll
  rcases hcoll with ⟨heq, hne⟩
  have hzpow : b ^ loopDiff w w' = 1 := by
    rw [loopDiff_def, zpow_sub]
    have h1 : b ^ wordExponent w = b ^ wordExponent w' := by
      simpa only [wordEndpoint_def] using (isWordCollision_iff b w w').mp heq
    rw [h1, mul_inv_cancel]
  have hdvd : (orderOf b : ℤ) ∣ loopDiff w w' := orderOf_dvd_iff_zpow_eq_one.mpr hzpow
  have hpos : 0 < |loopDiff w w'| := abs_pos.mpr hne
  have h2pow : (0 : ℤ) ≤ (2 : ℤ) ^ M := by positivity
  have hbw : |wordExponent w| ≤ (L : ℤ) * (2 : ℤ) ^ M :=
    (abs_wordExponent_le w).trans (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hw) h2pow)
  have hbw' : |wordExponent w'| ≤ (L : ℤ) * (2 : ℤ) ^ M :=
    (abs_wordExponent_le w').trans (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hw') h2pow)
  have hbound : |loopDiff w w'| ≤ 2 * (L : ℤ) * (2 : ℤ) ^ M :=
    calc |loopDiff w w'| = |wordExponent w - wordExponent w'| := by rw [loopDiff_def]
      _ ≤ |wordExponent w| + |wordExponent w'| := abs_sub _ _
      _ ≤ (L : ℤ) * (2 : ℤ) ^ M + (L : ℤ) * (2 : ℤ) ^ M := add_le_add hbw hbw'
      _ = 2 * (L : ℤ) * (2 : ℤ) ^ M := by ring
  exact ⟨hne, hdvd, hpos, hbound⟩

/-- Equivalent multiplier formulation of a nontrivial word collision: there exists a nonzero integer
`q` such that `D(w, w') = q · orderOf b` and `|q · orderOf b| ≤ 2 L · 2^M`. -/
theorem exists_mul_orderOf_of_nontrivialWordCollision {M L : ℕ} {G : Type*} [Group G] {b : G}
    {w w' : List (DyadicStep M)} (hw : w.length ≤ L) (hw' : w'.length ≤ L)
    (hcoll : IsNontrivialWordCollision b w w') :
    ∃ q : ℤ, q ≠ 0 ∧ loopDiff w w' = q * (orderOf b : ℤ) ∧
      |q * (orderOf b : ℤ)| ≤ 2 * (L : ℤ) * (2 : ℤ) ^ M := by
  obtain ⟨hne, ⟨q, hq⟩, _, hbound⟩ := loopDiff_of_nontrivialWordCollision hw hw' hcoll
  have hq' : loopDiff w w' = q * (orderOf b : ℤ) := by rw [hq, mul_comm]
  exact ⟨q, fun h0 ↦ hne (by rw [hq', h0, zero_mul]), hq', hq' ▸ hbound⟩

/-- Specialization of the loop-difference proposition to a unit `b : (ZMod N)ˣ`. -/
theorem loopDiff_of_nontrivialWordCollision_zmod {N M L : ℕ} {b : (ZMod N)ˣ}
    {w w' : List (DyadicStep M)} (hw : w.length ≤ L) (hw' : w'.length ≤ L)
    (hcoll : IsNontrivialWordCollision b w w') :
    loopDiff w w' ≠ 0 ∧ (orderOf b : ℤ) ∣ loopDiff w w' ∧
      0 < |loopDiff w w'| ∧ |loopDiff w w'| ≤ 2 * (L : ℤ) * (2 : ℤ) ^ M :=
  loopDiff_of_nontrivialWordCollision hw hw' hcoll

/-- If every integer `D i` in an `s`-tuple is divisible by `r : ℕ`, then `r` divides the greatest
common divisor of the absolute values `|D i|`. -/
theorem dvd_finset_gcd_natAbs {s r : ℕ} (D : Fin s → ℤ)
    (hdvd : ∀ i : Fin s, (r : ℤ) ∣ D i) :
    r ∣ Finset.univ.gcd fun i : Fin s ↦ (D i).natAbs :=
  Finset.dvd_gcd fun i _ ↦ Int.ofNat_dvd_left.mp (hdvd i)

/-- Factoring a common positive integer multiplier `r` out of the gcd of an `s`-tuple of absolute
values: `gcd(|q_1 r|, ..., |q_s r|) = r · gcd(|q_1|, ..., |q_s|)`. -/
theorem finset_gcd_natAbs_mul_eq {s r : ℕ} (q : Fin s → ℤ) :
    (Finset.univ.gcd fun i : Fin s ↦ (q i * (r : ℤ)).natAbs) =
      r * Finset.univ.gcd fun i : Fin s ↦ (q i).natAbs := by
  have hfun : (fun i : Fin s ↦ (q i * (r : ℤ)).natAbs) = fun i ↦ r * (q i).natAbs := by
    ext i; rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  rw [hfun, Finset.gcd_mul_left]
  simp only [normalize_eq]

/-- For `r > 0`, the gcd of `|q_i · r|` equals `r` if and only if the multipliers `q_i` have
greatest common divisor `1`. -/
theorem finset_gcd_natAbs_mul_eq_self_iff {s r : ℕ} (hr : 0 < r) (q : Fin s → ℤ) :
    (Finset.univ.gcd fun i : Fin s ↦ (q i * (r : ℤ)).natAbs) = r ↔
      (Finset.univ.gcd fun i : Fin s ↦ (q i).natAbs) = 1 := by
  rw [finset_gcd_natAbs_mul_eq]
  exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left hr (by simpa using h), fun h ↦ by rw [h, mul_one]⟩

end Papers.arxiv_2601_02518
