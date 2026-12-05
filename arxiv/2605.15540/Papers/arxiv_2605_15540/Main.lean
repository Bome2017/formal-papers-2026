module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Xu, "Three Quantum Latin Squares of
   Order 6 with Cardinalities 13, 15, and 17", arXiv:2605.15540,
   https://arxiv.org/abs/2605.15540. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15540.Cardinality13
public import Papers.arxiv_2605_15540.Cardinality15
public import Papers.arxiv_2605_15540.Cardinality17

/-!
# Three Quantum Latin Squares of Order 6 with Cardinalities 13, 15, and 17

Combined headline theorems for Zhipeng Xu, "Three Quantum Latin Squares of Order 6 with
Cardinalities 13, 15, and 17" (`arXiv:2605.15540`), uniting the explicit constructions `\Phi_{13}`,
`\Phi_{15}`, and `\Phi_{17}` of order-6 quantum Latin squares from Sections 2--4.

## Main declarations

- `phi13_phi15_phi17_cards`: combined verification that `phi13Array`, `phi15Array`, and
  `phi17Array` are `\mathrm{QLS}(6)` arrays whose bundled `QLS 6` instances `phi13`, `phi15`, and
  `phi17` have cardinalities `13`, `15`, and `17`, respectively.
- `three_qls6_card_13_15_17`: existence of three quantum Latin squares of order `6` with
  cardinalities `13`, `15`, and `17` up to global phase.

## Source correspondence

- `arXiv:2605.15540`, Abstract and Sections 2--4:
  - Combined verification of `\Phi_{13}`, `\Phi_{15}`, and `\Phi_{17}`:
    `phi13_phi15_phi17_cards`, `three_qls6_card_13_15_17`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_15540

/-- The explicit `6 × 6` arrays `phi13Array`, `phi15Array`, and `phi17Array` are quantum Latin
squares of order `6`, and their bundled `QLS 6` instances `phi13`, `phi15`, and `phi17` have
exact cardinalities `13`, `15`, and `17`, respectively, counted up to global phase. -/
theorem phi13_phi15_phi17_cards :
    IsQLS 6 phi13Array ∧ IsQLS 6 phi15Array ∧ IsQLS 6 phi17Array ∧
      qlsCard phi13 = 13 ∧ qlsCard phi15 = 15 ∧ qlsCard phi17 = 17 :=
  ⟨isQLS_phi13Array, isQLS_phi15Array, isQLS_phi17Array, phi13_card, phi15_card, phi17_card⟩

/-- Main existence theorem of `arXiv:2605.15540`: there exist three quantum Latin squares of
order `6` with cardinalities `13`, `15`, and `17`, respectively, counted up to global phase. -/
theorem three_qls6_card_13_15_17 :
    ∃ Φ₁₃ Φ₁₅ Φ₁₇ : QLS 6,
      qlsCard Φ₁₃ = 13 ∧ qlsCard Φ₁₅ = 15 ∧ qlsCard Φ₁₇ = 17 :=
  ⟨phi13, phi15, phi17, phi13_card, phi15_card, phi17_card⟩

end Papers.arxiv_2605_15540
