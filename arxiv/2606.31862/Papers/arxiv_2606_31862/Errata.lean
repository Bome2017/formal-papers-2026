module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Bezhanishvili, Jim de Groot, Lawrence
   S. Moss, "Modal Measurable Logics via a Modal Loomis-Sikorski Representation Theorem",
   arXiv:2606.31862, https://arxiv.org/abs/2606.31862, DOI: https://doi.org/10.4204/EPTCS.447.9.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31862.Completeness

/-!
# Formalization Notes Counterexamples and Sharp Repaired Statements

This module provides compiling Lean 4 counterexamples on genuine carriers for the two source
discrepancies recorded in `README.md#formalization-notes`, together with proofs of the
corresponding repaired statements:

1. **Definition 3.1 (`aiml.tex:353`)**: Falsum is written $\bot := p \vee \neg p$ instead of
   $\bot := \neg(p \vee \neg p)$. On any nontrivial complex algebra such as
   `bernoulliMMMSpace.ComplexAlgebra`, the formula $p \vee \neg p$ evaluates to $\top \ne \bot$,
   whereas the repaired formula `Formula.bot := Formula.neg (Formula.or (.var 0) (.neg (.var 0)))`
   evaluates to $\bot$.
2. **Definition 6.1 (`aiml.tex:759-765`)**: The countable-intersection diamond condition for a
   marked modal measurable space $(X, R, \Sigma, N)$,
   $\bigcap_{n \in \omega} a_n \in N \implies \bigcap_{n \in \omega} \ddiamond a_n \in N$, is
   stated for all countable sequences $(a_n)_{n \in \omega}$ rather than descending chains
   $a_0 \supseteq a_1 \supseteq \cdots$. Even for a two-point discrete modal measurable space
   whose complex algebra is a nontrivial measurable $\sigma$-modal algebra and $N = \{\emptyset\}$,
   an alternating sequence of atoms has empty intersection while the intersection of its diamonds
   is the entire space.

## Source correspondence

- `aiml.tex`:
  - Definition 3.1 (`aiml.tex:353`): `source_bot_formula_eval_eq_top`,
    `source_bot_formula_eval_ne_bot`, `repaired_bot_formula_eval_eq_bot`.
  - Definition 6.1 (`aiml.tex:759-765`): `twoPointUniversalMMS`,
    `twoPointUniversal_complexAlgebra_measurable`,
    `twoPointUniversal_alternating_counterexample`.

## Formalization Notes

- Definition 3.1 (`aiml.tex:353`) and Definition 6.1 (`aiml.tex:759-765`) of `arXiv:2606.31862`,
  formalized and resolved in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2606_31862

/-! ### Erratum 1: Falsum abbreviation in Definition 3.1 (`aiml.tex:353`) -/

/-- The formula $p_0 \vee \neg p_0$ written for $\bot$ in `aiml.tex:353`. -/
def sourceBotFormula : Formula :=
  Formula.or (.var 0) (.neg (.var 0))

/-- Under any valuation into the complex algebra $\mathfrak{F}^\dagger$ of the Bernoulli `mmm`-space
(Example 6.2), `sourceBotFormula` evaluates to $\top$. -/
theorem source_bot_formula_eval_eq_top (v : ℕ → bernoulliMMMSpace.ComplexAlgebra) :
    sourceBotFormula.eval v = ⊤ := by
  simp [sourceBotFormula, sup_compl_eq_top]

/-- Because `bernoulliMMMSpace.ComplexAlgebra` is nontrivial, `sourceBotFormula` does not evaluate
to $\bot$. -/
theorem source_bot_formula_eval_ne_bot (v : ℕ → bernoulliMMMSpace.ComplexAlgebra) :
    sourceBotFormula.eval v ≠ ⊥ := by
  rw [source_bot_formula_eval_eq_top]
  intro htop_bot
  obtain ⟨⟨a, b, hab⟩⟩ := nontrivial_complexAlgebra_bernoulliMMMSpace
  exact hab ((subsingleton_of_bot_eq_top htop_bot.symm).elim a b)

/-- With the repaired definition $\bot := \neg(p_0 \vee \neg p_0)$ (`Formula.bot`), falsum
evaluates to $\bot$ in every $\sigma$-modal algebra. -/
theorem repaired_bot_formula_eval_eq_bot {α : Type*} [SigmaModalAlgebra α] (v : ℕ → α) :
    Formula.bot.eval v = ⊥ :=
  Formula.eval_bot v

/-! ### Erratum 2: Descending-chain hypothesis in Definition 6.1 (`aiml.tex:759-765`) -/

/-- The two-point modal measurable space $(\{0, 1\}, R_{\mathrm{univ}}, \mathcal{P}(\{0, 1\}))$
with universal accessibility relation and discrete $\sigma$-field. -/
def twoPointUniversalMMS : ModalMeasurableSpace where
  Carrier := Bool
  rel _ _ := True
  field :=
    { carrier := Set.univ
      univ_mem' := trivial
      compl_mem' := fun _ _ ↦ trivial
      iUnion_mem' := fun _ _ ↦ trivial
      diamondRel_mem' := fun _ _ ↦ trivial }

/-- The complex algebra of `twoPointUniversalMMS` is a nontrivial measurable $\sigma$-modal algebra
(being finite, every antitone sequence stabilizes). -/
theorem twoPointUniversal_complexAlgebra_measurable :
    ∃ m : MeasurableSigmaModalAlgebra twoPointUniversalMMS.ComplexAlgebra,
      m.toSigmaModalAlgebra = twoPointUniversalMMS.field.instSigmaModalAlgebra ∧
      Nontrivial twoPointUniversalMMS.ComplexAlgebra := by
  refine ⟨{ toSigmaModalAlgebra := twoPointUniversalMMS.field.instSigmaModalAlgebra
            cinf_diamond_eq_bot_of_antitone := fun a hant hbot ↦ ?_ }, rfl, ?_⟩
  · apply Subtype.ext
    rw [ModalSigmaField.coe_cinf, ModalSigmaField.coe_bot]
    have hcoe := congrArg (fun S : twoPointUniversalMMS.field ↦ S.1) hbot
    rw [ModalSigmaField.coe_cinf, ModalSigmaField.coe_bot] at hcoe
    have hf : (false : Bool) ∉ ⋂ n : ℕ, (a n).1 := by
      rw [hcoe]
      exact Set.notMem_empty false
    have ht : (true : Bool) ∉ ⋂ n : ℕ, (a n).1 := by
      rw [hcoe]
      exact Set.notMem_empty true
    obtain ⟨n₁, hn₁⟩ := not_forall.mp (Set.mem_iInter.not.mp hf)
    obtain ⟨n₂, hn₂⟩ := not_forall.mp (Set.mem_iInter.not.mp ht)
    let N := max n₁ n₂
    have hN_empty : (a N).1 = ∅ := by
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      cases y
      · exact fun hmem ↦ hn₁ (hant (le_max_left n₁ n₂) hmem)
      · exact fun hmem ↦ hn₂ (hant (le_max_right n₁ n₂) hmem)
    ext b
    simp only [ModalSigmaField.coe_diamond, Set.mem_iInter, KripkeFrame.mem_diamondRel_iff,
      Set.mem_empty_iff_false, iff_false, not_forall, not_exists, not_and]
    refine ⟨N, fun y hy _ ↦ ?_⟩
    rw [hN_empty] at hy
    exact Set.notMem_empty y hy
  · refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
    have htrue : (true : Bool) ∈ (⊤ : twoPointUniversalMMS.field).1 := trivial
    rw [← h] at htrue
    exact htrue

/-- Counterexample to the unrestricted countable-intersection condition in Definition 6.1: for
$N = \{\emptyset\}$ on `twoPointUniversalMMS`, the alternating sequence
$a_n = \{\mathrm{decide}(n \bmod 2 = 0)\}$ satisfies $\bigcap_{n \in \mathbb{N}} a_n = \emptyset$
while $\bigcap_{n \in \mathbb{N}} \ddiamond a_n = \mathrm{Set.univ} \ne \emptyset$. -/
theorem twoPointUniversal_alternating_counterexample :
    let a : ℕ → twoPointUniversalMMS.field :=
      fun n ↦ ⟨{decide (n % 2 = 0)}, trivial⟩
    (⋂ n : ℕ, (a n).1) = ∅ ∧
      (⋂ n : ℕ, KripkeFrame.diamondRel twoPointUniversalMMS.rel (a n).1) = Set.univ := by
  intro a
  refine ⟨?_, ?_⟩
  · ext b
    simp only [a, Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    cases b
    · exact ⟨0, fun h ↦ by cases h⟩
    · exact ⟨1, fun h ↦ by cases h⟩
  · ext b
    simp only [a, Set.mem_iInter, KripkeFrame.mem_diamondRel_iff, Set.mem_univ, iff_true]
    intro n
    exact ⟨decide (n % 2 = 0), rfl, trivial⟩

end Papers.arxiv_2606_31862
