module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Omar Y. A. A. Taher,
   "Optimizing Proof-Search via Linearization for Gödel-Löb Logic with Tree-Hypersequents",
   arXiv:2606.03484, https://arxiv.org/abs/2606.03484, DOI:
   https://doi.org/10.4204/EPTCS.454.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03484.CompTreeBounds
public import Papers.arxiv_2606_03484.Completeness
public import Papers.arxiv_2606_03484.Complexity
public import Papers.arxiv_2606_03484.Extraction
public import Papers.arxiv_2606_03484.ExtractionExamples
public import Papers.arxiv_2606_03484.LinearNestedCalculus

/-!
# Main Results: Complexity-Optimal Linearized Proof-Search for Gödel–Löb Logic

This module combines the structural proof theory of $\mathsf{CSGL}$, proof and counter-model
extraction from linearized computation trees, linear nested sequent calculus correspondence,
diagonal-formula bounds, and deterministic quartic-space (`Turing.FinTM2`) $\mathrm{PSPACE}$
decidability of Gödel–Löb provability logic $\mathsf{GL}$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_03484.inPSPACE_glSet`: $\mathrm{PSPACE}$ decidability of Gödel–Löb
  validity `GLSet ℕ` via `prove` and its quartic-space stack simulator.
- `Papers.arxiv_2606_03484.linearization_soundness_completeness`: unified characterization of
  $\mathsf{GL}$-validity across $\mathsf{CSGL}$ proofs, line-like end-active $\mathsf{CSGL}$ proofs,
  linear nested sequent (`LNSCalcProof`) derivations, `prove`, and extracted counter-models.
- `Papers.arxiv_2606_03484.linearization_complexity_summary`: combined computation-tree depth
  and size bounds, quartic-space stack-machine simulation, `ComputableInPolySpace`, and `InPSPACE`
  membership for `GLSet ℕ`.
- `Papers.arxiv_2606_03484.gl_linearization_pipeline_witness`: end-to-end non-vacuity sanity
  check exercising the full proof-search, extraction, linear nested, and stack-machine pipeline on
  both a valid Löb axiom instance and an invalid failed-search counter-model witness.

## Source correspondence

- `sec-tree-sequents.tex` and
  `sec-proof-search.tex`:
  `inPSPACE_glSet`, `linearization_soundness_completeness`, `linearization_complexity_summary`,
  and `gl_linearization_pipeline_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_03484

universe u v

/-- Gödel–Löb validity `GLSet ℕ` belongs to `Computability.InPSPACE` via the linearized
proof-search algorithm `prove` and its quartic-space stack-machine implementation. -/
theorem inPSPACE_glSet :
    Computability.InPSPACE encodeFormula (GLSet ℕ) := by
  have heq : GLSet ℕ = {φ : Formula ℕ | prove (TreeSequent.initSequent (0 : ℕ) φ) = true} := by
    ext φ
    rw [mem_glSet_iff, Set.mem_ofPred_eq, prove_initSequent_eq_true_iff_isValid]
  rw [heq]
  exact inPSPACE_proveAccepted 0

/-- Unified soundness, completeness, and extraction characterization linking semantic validity
$\models \varphi$ to $\mathsf{CSGL}$ proofs, line-like end-active $\mathsf{CSGL}$ proofs, linear
nested sequent proofs, `prove`, and extracted finite relational counter-models. -/
theorem linearization_soundness_completeness {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) :
    (φ.IsValid ↔ Nonempty (CSGLProof (TreeSequent.initSequent x φ))) ∧
    (φ.IsValid ↔
      ∃ d : CSGLProof (TreeSequent.initSequent x φ), d.IsLineLike ∧ d.IsEndActive) ∧
    (φ.IsValid ↔ Nonempty (LNSCalcProof (LinearNestedSequent.init φ))) ∧
    (φ.IsValid ↔ prove (TreeSequent.initSequent x φ) = true) ∧
    (¬ φ.IsValid ↔ prove (TreeSequent.initSequent x φ) = false) ∧
    (prove (TreeSequent.initSequent x φ) = false →
      ∃ (S_star : TreeSequent Atm Lab) (M : GLModel.{u, v} Atm),
        S_star.root = x ∧ M.World = { w : Lab // w ∈ S_star.labels } ∧ ¬ M.Models φ) := by
  refine ⟨isValid_iff_nonempty_csglProof_initSequent x φ,
    isValid_iff_exists_lineLike_endActive_csglProof x φ,
    ⟨fun hv ↦ lnsCalcProof_of_prove_eq_true x φ
        ((prove_initSequent_eq_true_iff_isValid x φ).mpr hv),
      fun hLNS ↦ lnsCalc_sound φ hLNS⟩,
    (prove_initSequent_eq_true_iff_isValid x φ).symm,
    (prove_initSequent_eq_false_iff_not_isValid x φ).symm,
    exists_countermodel_of_prove_eq_false x φ⟩

/-- Unified complexity-optimal proof-search theorem combining diagonal-formula depth, sequent-size,
and branch-length bounds on `computationTree`, halting and quartic $O(|\mathsf{sufo}(\varphi)|^4)$
workspace bounds for `dfProveStep`, `ComputableInPolySpace` for `prove`, and `InPSPACE` membership
for `GLSet ℕ`. -/
theorem linearization_complexity_summary (x : ℕ) (φ : Formula ℕ) :
    (∀ S ∈ (computationTree x φ).vertices,
      S.rel.card ≤ φ.subformulas.card ∧
        S.size ≤ 2 * φ.subformulas.card ^ 2 + 3 * φ.subformulas.card) ∧
    (∀ {u : CompTreeNode ℕ ℕ} {p : List (CompTreeNode ℕ ℕ)},
      CompTreeNode.PathFrom (computationTree x φ).tree u p →
        p.length - 1 ≤ 2 * φ.subformulas.card ^ 2 + 3 * φ.subformulas.card - 1) ∧
    (∃ t : ℕ, Computability.WhileHaltsAt dfProveInit dfProveStep φ t ∧
      (∀ s ≤ t, (Computability.whileState dfProveInit dfProveStep φ s).length ≤
        dfSpacePoly.eval φ.subformulas.card) ∧
      Computability.evalWhileBool dfProveInit dfProveStep φ =
        prove (TreeSequent.initSequent x φ)) ∧
    Computability.ComputableInPolySpace encodeFormula Computability.encodeBool
      (fun ψ : Formula ℕ ↦ prove (TreeSequent.initSequent x ψ)) ∧
    Computability.InPSPACE encodeFormula (GLSet ℕ) := by
  refine ⟨fun S hS ↦ ⟨card_rel_le_of_mem_computationTree x φ hS,
      size_le_of_mem_computationTree x φ hS⟩,
    fun {_ _} hp ↦ branch_steps_le_of_computationTree x φ hp,
    ?_, computableInPolySpace_prove_initSequent x, inPSPACE_glSet⟩
  obtain ⟨t, ht, hsp, heq⟩ := exists_whileHaltsAt_dfProve φ
  exact ⟨t, ht, hsp, heq.trans (prove_initSequent_eq_zero x φ).symm⟩

/-- End-to-end non-vacuity sanity witness exercising `prove`, `dfProveStep`, line-like end-active
$\mathsf{CSGL}$ proofs, `LNSCalcProof`, and finite counter-model refutation on concrete valid and
invalid formulas over `ℕ`. -/
theorem gl_linearization_pipeline_witness :
    let lob : Formula ℕ := (((Formula.var (0 : ℕ)).box.imp (.var 0)).box.imp (Formula.var 0).box)
    let fail : Formula ℕ := egFailFormula (0 : ℕ) 1
    (prove (TreeSequent.initSequent (0 : ℕ) lob) = true ∧
      Computability.evalWhileBool dfProveInit dfProveStep lob = true ∧
      lob ∈ GLSet ℕ ∧
      (∃ d : CSGLProof (TreeSequent.initSequent (0 : ℕ) lob), d.IsLineLike ∧ d.IsEndActive) ∧
      Nonempty (LNSCalcProof (LinearNestedSequent.init lob))) ∧
    (prove (TreeSequent.initSequent (0 : ℕ) fail) = false ∧
      Computability.evalWhileBool dfProveInit dfProveStep fail = false ∧
      fail ∉ GLSet ℕ ∧
      ∃ M : GLModel.{0, 0} ℕ, ¬ M.Models fail) := by
  intro lob fail
  have hLobP : prove (TreeSequent.initSequent (0 : ℕ) lob) = true :=
    prove_initSequent_lob_var 0 0
  have hFailP : prove (TreeSequent.initSequent (0 : ℕ) fail) = false :=
    prove_initSequent_egFailFormula_eq_false (0 : ℕ) (by decide)
  have hLobC := linearization_soundness_completeness (Atm := ℕ) (Lab := ℕ) 0 lob
  have hFailC := linearization_soundness_completeness (Atm := ℕ) (Lab := ℕ) 0 fail
  refine ⟨⟨hLobP, (evalWhileBool_dfProve lob).trans hLobP,
      (hLobC.2.2.2.1.mpr hLobP), hLobC.2.1.mp (hLobC.2.2.2.1.mpr hLobP),
      hLobC.2.2.1.mp (hLobC.2.2.2.1.mpr hLobP)⟩,
    ⟨hFailP, (evalWhileBool_dfProve fail).trans hFailP,
      fun hmem ↦ (hFailC.2.2.2.2.1.mpr hFailP) hmem,
      exists_glModel_zero_not_models_of_prove_eq_false 0 fail hFailP⟩⟩

end Papers.arxiv_2606_03484
