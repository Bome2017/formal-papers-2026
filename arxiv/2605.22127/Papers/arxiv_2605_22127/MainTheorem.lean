module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkata Subbaiah Yerrapati, Rahul Dixit,
   Ajay Kumar Shukla, "Twisted Frobenius-Schur Indicators and Character Degree Sums in Dihedral
   Groups", arXiv:2605.22127, https://arxiv.org/abs/2605.22127. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22127.Defs
public import Papers.arxiv_2605_22127.DihedralAutomorphisms
public import Papers.arxiv_2605_22127.OrderTwoPrime
public import Papers.arxiv_2605_22127.ExamplesAndErrata

/-!
# Main Classification Theorem and Remark for Groups of Order `p`, `p²`, and `2p`

This module combines the abelian bound (`Defs`), the dihedral inequality
(`DihedralAutomorphisms`), and the classification of groups of order `2 * p` (`OrderTwoPrime`) to
prove the main theorem of `arXiv:2605.22127`: for every finite group `G` of order `2 * p`, `p`, or
`p ^ 2` (`p` prime) and every automorphism `α : MulAut G`, `|S_α| ≤ T(G)`. It also formalizes the
closing remark on finite abelian groups and the general failure of `|S_e| = T(G)`, together with
joint non-vacuity witnesses across all order cases.

## Main declarations

* `final_theorem_count`, `final_theorem`: for any finite group `G` of order `2 * p`, `p`, or
  `p ^ 2` (`p` prime) and any `α : MulAut G`, `m_α ≤ T(G)` (`|S_α| ≤ T(G)`).
* `remark_finite_abelian_and_ne_in_general`: the inequality extends to every finite abelian group,
  whereas `|S_e| = T(G)` fails in general across every universe `Type u`.
* `order_prime_sq_witness`, `order_two_prime_abelian_witness`,
  `final_theorem_nonvacuity_witnesses`: joint non-vacuity witnesses covering all three order cases
  and both abelian and dihedral branches of order `2 * p`.

## Source correspondence

* `main.tex` (Section 2):
  - Theorem `\label{final_theorem}` (lines 302-320): `final_theorem_count`, `final_theorem`.
  - Remark (lines 321-323): `remark_finite_abelian_and_ne_in_general`.
-/

public section

namespace Papers.arxiv_2605_22127

open TauCeti

/-! ### 1. Main Theorem (`|G| ∈ {2p, p, p²}`) -/

section MainTheorem

/-- Main theorem, count form: for any finite group `G` of order
`2 * p`, `p`, or `p ^ 2` (`p` prime) and any `α : MulAut G`, `m_α ≤ T(G)`. -/
theorem final_theorem_count {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : Nat.card G = 2 * p ∨ Nat.card G = p ∨ Nat.card G = p ^ 2) (α : MulAut G) :
    twistedInvolutionCount α ≤ characterDegreeSum G := by
  rcases hG with h2p | hp1 | hp2
  · rcases isMulCommutative_or_nonempty_mulEquiv_dihedralGroup_of_card_eq_two_mul_prime hp h2p with
        hcomm | hnon
    · have : IsMulCommutative G := hcomm
      exact abelian_twistedInvolutionCount_le_characterDegreeSum α
    · obtain ⟨e⟩ := hnon
      have : NeZero p := ⟨hp.ne_zero⟩
      rw [← twistedInvolutionCount_mulAutCongr e α, characterDegreeSum_congr e]
      exact twistedInvolutionCount_le_characterDegreeSum_dihedralGroup (mulAutCongr e α)
  · have : IsMulCommutative G := isMulCommutative_of_card_eq_prime hp hp1
    exact abelian_twistedInvolutionCount_le_characterDegreeSum α
  · have : IsMulCommutative G := isMulCommutative_of_card_eq_prime_sq hp hp2
    exact abelian_twistedInvolutionCount_le_characterDegreeSum α

/-- Main theorem, set-cardinality form: for any finite group `G` of order
`2 * p`, `p`, or `p ^ 2` (`p` prime) and any `α : MulAut G`, `|S_α| ≤ T(G)`. -/
theorem final_theorem {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : Nat.card G = 2 * p ∨ Nat.card G = p ∨ Nat.card G = p ^ 2) (α : MulAut G) :
    Nat.card (twistedInvolutionSet α) ≤ characterDegreeSum G := by
  rw [← twistedInvolutionCount_eq_card_set]
  exact final_theorem_count hp hG α

end MainTheorem

/-! ### 2. Closing Remark on Abelian Groups and Strict Inequality -/

section Remark

universe u

private def uliftMulZModThreeEquiv :
    ULift.{u} (Multiplicative (ZMod 3)) ≃* Multiplicative (ZMod 3) where
  toEquiv := Equiv.ulift
  map_mul' _ _ := rfl

/-- Closing remark (`main.tex:321-323`): `|S_α| ≤ T(G)` holds for every finite abelian group `G`,
whereas equality `|S_e| = T(G)` does not hold in general (in any universe `Type u`). -/
theorem remark_finite_abelian_and_ne_in_general :
    (∀ (G : Type u) [Group G] [Finite G] [IsMulCommutative G] (α : MulAut G),
      Nat.card (twistedInvolutionSet α) ≤ characterDegreeSum G) ∧
    (¬ ∀ (G : Type u) [Group G] [Finite G],
      Nat.card (twistedInvolutionSet (1 : MulAut G)) = characterDegreeSum G) := by
  refine ⟨fun G _ _ _ α ↦ ?_, fun hall ↦ ?_⟩
  · rw [← twistedInvolutionCount_eq_card_set]
    exact abelian_twistedInvolutionCount_le_characterDegreeSum α
  · have h := hall (ULift.{u} (Multiplicative (ZMod 3)))
    rw [← twistedInvolutionCount_eq_card_set] at h
    have he := uliftMulZModThreeEquiv.{u}
    have hcongr : mulAutCongr he (1 : MulAut (ULift.{u} (Multiplicative (ZMod 3)))) = 1 :=
      MulEquiv.ext fun x ↦ by simp
    have h1 := twistedInvolutionCount_mulAutCongr he 1
    rw [hcongr] at h1
    rw [← h1, characterDegreeSum_congr he] at h
    exact twistedInvolutionCount_one_ne_characterDegreeSum_zmod3 h

end Remark

/-! ### 3. Joint Non-Vacuity Witnesses for `final_theorem` -/

section NonVacuity

/-- Non-vacuity witness for the prime-square order branch (`|ℤ₉| = 3²`). -/
theorem order_prime_sq_witness :
    Nontrivial (Multiplicative (ZMod 9)) ∧
      IsMulCommutative (Multiplicative (ZMod 9)) ∧
      Nat.Prime 3 ∧
      Nat.card (Multiplicative (ZMod 9)) = 3 ^ 2 :=
  ⟨⟨⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd 0, by decide⟩⟩, inferInstance, by decide,
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 9)⟩

/-- Non-vacuity witness for the abelian order-`2p` branch (`|ℤ₆| = 2 * 3`). -/
theorem order_two_prime_abelian_witness :
    Nontrivial (Multiplicative (ZMod 6)) ∧
      IsMulCommutative (Multiplicative (ZMod 6)) ∧
      Nat.Prime 3 ∧
      Nat.card (Multiplicative (ZMod 6)) = 2 * 3 :=
  ⟨⟨⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd 0, by decide⟩⟩, inferInstance, by decide,
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 6)⟩

/-- Combined non-vacuity summary showing every case in `final_theorem` (`|G| = p`, `|G| = p²`,
abelian `|G| = 2p`, and non-abelian dihedral `|G| = 2p`) is jointly inhabited on non-degenerate
finite groups. -/
theorem final_theorem_nonvacuity_witnesses :
    (Nontrivial (Multiplicative (ZMod 3)) ∧ Nat.Prime 3 ∧
      Nat.card (Multiplicative (ZMod 3)) = 3) ∧
    (Nontrivial (Multiplicative (ZMod 9)) ∧ Nat.Prime 3 ∧
      Nat.card (Multiplicative (ZMod 9)) = 3 ^ 2) ∧
    (Nontrivial (Multiplicative (ZMod 6)) ∧ IsMulCommutative (Multiplicative (ZMod 6)) ∧
      Nat.Prime 3 ∧ Nat.card (Multiplicative (ZMod 6)) = 2 * 3) ∧
    (Nontrivial (DihedralGroup 3) ∧ ¬ IsMulCommutative (DihedralGroup 3) ∧
      Nat.Prime 3 ∧ Nat.card (DihedralGroup 3) = 2 * 3) :=
  ⟨⟨zmodThree_witness.1, zmodThree_witness.2.2.1, zmodThree_witness.2.2.2⟩,
   ⟨order_prime_sq_witness.1, order_prime_sq_witness.2.2.1, order_prime_sq_witness.2.2.2⟩,
   ⟨order_two_prime_abelian_witness.1, order_two_prime_abelian_witness.2.1,
    order_two_prime_abelian_witness.2.2.1, order_two_prime_abelian_witness.2.2.2⟩,
   ⟨dihedralThree_witness.1, dihedralThree_witness.2.1, by decide, dihedralThree_witness.2.2⟩⟩

end NonVacuity

end Papers.arxiv_2605_22127
