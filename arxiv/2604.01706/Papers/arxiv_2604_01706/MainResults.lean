module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Yu. Shaprynskii, "Semiring
   identities in the semigroup $B_2$", arXiv:2604.01706, https://arxiv.org/abs/2604.01706.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01706.Defs
public import Papers.arxiv_2604_01706.EdgeClosure
public import Papers.arxiv_2604_01706.Soundness
public import Papers.arxiv_2604_01706.Completeness

/-!
# Main Results: Characterization of Identities and Finite Basis for $B_2$

This module assembles the soundness and completeness theory from
`Papers.arxiv_2604_01706.Defs`, `EdgeClosure`, `Soundness`, and `Completeness` to prove the
main theorems of Vyacheslav Yu. Shaprynskii, *"Semiring identities in the semigroup $B_2$"*
(`arXiv:2604.01706`), under standard Lean axioms:

1. **Characterization of identities in $B_2$**: `satisfiesEquation_b2_iff_sameB2Invariants`,
   `satisfiesEquation_b2_iff`, `satisfiesEquation_b2_tfae`, and `mem_finEqTheory_b2_iff`,
   showing that a semiring identity $\mathbf{p} \approx \mathbf{q}$ holds in `B2Semiring` if and
   only if $c(\mathbf{p}) = c(\mathbf{q})$, $\rho(\mathbf{p}) = \rho(\mathbf{q})$,
   $\mathrm{Init}(\mathbf{p}) = \mathrm{Init}(\mathbf{q})$, and
   $\mathrm{Term}(\mathbf{p}) = \mathrm{Term}(\mathbf{q})$, together with decidable identity
   checking (`instDecidableSatisfiesEquationB2`, `checkB2Identity`) via the finite edge-closure
   quotient `RhoQuotient p` of size at most $2 |c(\mathbf{p})|$.
2. **Finite identity basis for $B_2$**: `satisfiesEquation_b2_iff_forall_aiSemiring`,
   `isBasisFor_b2BasisAxioms`, `isBasisFor_aiAxioms_union_sigmaAxioms`, `variety_b2_eq`,
   `variety_ulift_b2_eq`, `isFinitelyBased_b2Semiring`, and `isFinitelyBasedClass_variety_b2`,
   proving that `sigmaAxioms` ($\Sigma$, consisting of the rook and crossing identities) forms an
   identity basis for $B_2$ within the variety `aiSemiringClass` of all constant-free ai-semirings.
3. **Derivability of the semigroup basis of $B_2$ from $\Sigma$**: `derivesSigma_periodicity`,
   `derivesSigma_shortening`, and `derivesSigma_sq_comm` (together with their semantic versions
   `mul_sq_eq_cube_of_models_sigma`, `shortening_of_models_sigma`, and
   `sq_comm_of_models_sigma`), establishing that $x^2 \approx x^3$, $xyxyx \approx xyx$, and
   $x^2 y^2 \approx y^2 x^2$ follow from $\Sigma$ in every ai-semiring.
4. **Intended-domain irredundancy and variety separation benchmarks**: strict irredundancy of each
   of the four invariants in `SameB2Invariants` and strict containment of `AddIdempSemiring.variety
   B0Semiring` inside `AddIdempSemiring.variety B2Semiring` via $(xy)^2 \approx x^2 y^2$.

## Main declarations

- `Papers.arxiv_2604_01706.satisfiesEquation_b2_iff_sameB2Invariants`,
  `Papers.arxiv_2604_01706.satisfiesEquation_b2_iff`,
  `Papers.arxiv_2604_01706.derivesSigma_iff_satisfiesEquation_b2`,
  `Papers.arxiv_2604_01706.derivesSigma_iff_sameB2Invariants`,
  `Papers.arxiv_2604_01706.satisfiesEquation_b2_tfae`,
  `Papers.arxiv_2604_01706.mem_finEqTheory_b2_iff`,
  `Papers.arxiv_2604_01706.instDecidableSatisfiesEquationB2`,
  `Papers.arxiv_2604_01706.instDecidableMemFinEqTheoryB2`,
  `Papers.arxiv_2604_01706.checkB2Identity`,
  `Papers.arxiv_2604_01706.checkB2Identity_eq_true_iff`,
  `Papers.arxiv_2604_01706.card_rhoQuotient_le`.
- `Papers.arxiv_2604_01706.satisfiesEquation_b2_iff_forall_aiSemiring`,
  `Papers.arxiv_2604_01706.satisfiesEquation_b2_iff_forall_aiSemiring_univ`,
  `Papers.arxiv_2604_01706.isBasisFor_b2BasisAxioms`,
  `Papers.arxiv_2604_01706.isBasisFor_aiAxioms_union_sigmaAxioms`,
  `Papers.arxiv_2604_01706.variety_b2_eq`,
  `Papers.arxiv_2604_01706.variety_ulift_b2_eq`,
  `Papers.arxiv_2604_01706.isFinitelyBased_b2Semiring`,
  `Papers.arxiv_2604_01706.isFinitelyBasedClass_variety_b2`.
- `Papers.arxiv_2604_01706.derivesSigma_periodicity`,
  `Papers.arxiv_2604_01706.mul_sq_eq_cube_of_models_sigma`,
  `Papers.arxiv_2604_01706.derivesSigma_shortening`,
  `Papers.arxiv_2604_01706.shortening_of_models_sigma`,
  `Papers.arxiv_2604_01706.derivesSigma_sq_comm`,
  `Papers.arxiv_2604_01706.sq_comm_of_models_sigma`.
- `Papers.arxiv_2604_01706.sep_content_var0_var1`,
  `Papers.arxiv_2604_01706.sep_rho_xyz_xyyz`,
  `Papers.arxiv_2604_01706.sep_init_xyx_yxyx`,
  `Papers.arxiv_2604_01706.sep_term_xyx_xyxy`,
  `Papers.arxiv_2604_01706.satisfies_sqProd_b0`,
  `Papers.arxiv_2604_01706.not_satisfies_sqProd_b2`,
  `Papers.arxiv_2604_01706.finEqTheory_b2_ssubset_b0`,
  `Papers.arxiv_2604_01706.variety_b0_ssubset_variety_b2`.

## Source correspondence

- Source file: `B2-id.tex` (`arXiv:2604.01706`).
- Section 1, lines 120–130 and Section 2, line 409:
  `satisfiesEquation_b2_iff_forall_aiSemiring`, `isBasisFor_b2BasisAxioms`,
  `isBasisFor_aiAxioms_union_sigmaAxioms`, `variety_b2_eq`, `isFinitelyBased_b2Semiring`,
  `isFinitelyBasedClass_variety_b2`.
- Section 1, lines 90–98 and
  line 132: `derivesSigma_periodicity`, `mul_sq_eq_cube_of_models_sigma`,
  `derivesSigma_shortening`, `shortening_of_models_sigma`, `derivesSigma_sq_comm`,
  `sq_comm_of_models_sigma`.
- Section 1, line 133: `satisfies_sqProd_b0`, `not_satisfies_sqProd_b2`,
  `finEqTheory_b2_ssubset_b0`, `variety_b0_ssubset_variety_b2`,
  `not_isBasisFor_b2BasisAxioms_b0`.
- Section 1, lines 142–152 and Section 2, line 409:
  `satisfiesEquation_b2_iff_sameB2Invariants`, `satisfiesEquation_b2_iff`,
  `satisfiesEquation_b2_tfae`, `mem_finEqTheory_b2_iff`,
  `instDecidableSatisfiesEquationB2`, `checkB2Identity`, `card_rhoQuotient_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_01706

open FirstOrder FirstOrder.Language

/-! ### 1. Characterization of Identities in $B_2$ and Decidable Equation Checking -/

section Characterization

/-- Characterization of semiring identities in $B_2$: an equation $\mathbf{p} \approx \mathbf{q}$
holds in `B2Semiring` if and only if $\mathbf{p}$ and $\mathbf{q}$ share the four edge-closure
invariants (`SameB2Invariants p q`). -/
theorem satisfiesEquation_b2_iff_sameB2Invariants {α : Type*} [DecidableEq α]
    (p q : addIdempSemiring.Term α) :
    SatisfiesEquation B2Semiring p q ↔ SameB2Invariants p q := by
  refine ⟨sameB2Invariants_of_satisfiesEquation_b2, fun h ↦ ?_⟩
  have hd : DerivesSigma p q := derivesSigma_of_sameB2Invariants h
  rw [derivesSigma_def] at hd
  exact hd.sound fun e he ↦ satisfies_b2BasisAxioms_b2 e (Finset.mem_coe.mp he)

/-- Expanded four-condition characterization of semiring identities in $B_2$: $\mathbf{p} \approx
\mathbf{q}$ holds in `B2Semiring` if and only if $c(\mathbf{p}) = c(\mathbf{q})$,
$\rho(\mathbf{p}) = \rho(\mathbf{q})$, $\mathrm{Init}(\mathbf{p}) = \mathrm{Init}(\mathbf{q})$,
and $\mathrm{Term}(\mathbf{p}) = \mathrm{Term}(\mathbf{q})$. -/
theorem satisfiesEquation_b2_iff {α : Type*} [DecidableEq α]
    (p q : addIdempSemiring.Term α) :
    SatisfiesEquation B2Semiring p q ↔
      content p = content q ∧ rho p = rho q ∧ initClass p = initClass q ∧
        termClass p = termClass q :=
  (satisfiesEquation_b2_iff_sameB2Invariants p q).trans (sameB2Invariants_iff p q)

/-- An arbitrary-variable semiring identity $\mathbf{p} \approx \mathbf{q}$ is derivable from
$\Sigma$ within the variety of constant-free ai-semirings if and only if it holds in `B2Semiring`.
-/
theorem derivesSigma_iff_satisfiesEquation_b2 {α : Type*}
    (p q : addIdempSemiring.Term α) :
    DerivesSigma p q ↔ SatisfiesEquation B2Semiring p q := by
  classical
  constructor
  · intro h
    rw [derivesSigma_def] at h
    exact h.sound fun e he ↦ satisfies_b2BasisAxioms_b2 e (Finset.mem_coe.mp he)
  · intro h
    exact derivesSigma_of_sameB2Invariants ((satisfiesEquation_b2_iff_sameB2Invariants p q).mp h)

/-- Syntactic derivability from $\Sigma$ agrees with equality of the four $B_2$-invariants. -/
theorem derivesSigma_iff_sameB2Invariants {α : Type*} [DecidableEq α]
    (p q : addIdempSemiring.Term α) :
    DerivesSigma p q ↔ SameB2Invariants p q :=
  (derivesSigma_iff_satisfiesEquation_b2 p q).trans (satisfiesEquation_b2_iff_sameB2Invariants p q)

/-- Three-way equivalence between validity in `B2Semiring`, matching edge-closure invariants
`SameB2Invariants p q`, and syntactic derivability `DerivesSigma p q`. -/
theorem satisfiesEquation_b2_tfae {α : Type*} [DecidableEq α]
    (p q : addIdempSemiring.Term α) :
    [SatisfiesEquation B2Semiring p q, SameB2Invariants p q, DerivesSigma p q].TFAE := by
  tfae_have 1 ↔ 2 := satisfiesEquation_b2_iff_sameB2Invariants p q
  tfae_have 3 ↔ 1 := derivesSigma_iff_satisfiesEquation_b2 p q
  tfae_finish

/-- Membership in the finitary equational theory `finEqTheory addIdempSemiring B2Semiring` is
characterized by `SameB2Invariants`. -/
theorem mem_finEqTheory_b2_iff (e : addIdempSemiring.FinEquation) :
    e ∈ finEqTheory addIdempSemiring B2Semiring ↔ SameB2Invariants e.2.1 e.2.2 :=
  mem_finEqTheory_iff.trans (satisfiesEquation_b2_iff_sameB2Invariants e.2.1 e.2.2)

/-- Decidability of `SatisfiesEquation B2Semiring p q` via the finite edge-closure decision
procedure for `SameB2Invariants p q`. -/
instance instDecidableSatisfiesEquationB2 {α : Type*} [DecidableEq α]
    (p q : addIdempSemiring.Term α) :
    Decidable (SatisfiesEquation B2Semiring p q) :=
  decidable_of_iff' (SameB2Invariants p q) (satisfiesEquation_b2_iff_sameB2Invariants p q)

/-- Decidability of membership in `finEqTheory addIdempSemiring B2Semiring`. -/
instance instDecidableMemFinEqTheoryB2 (e : addIdempSemiring.FinEquation) :
    Decidable (e ∈ finEqTheory addIdempSemiring B2Semiring) :=
  decidable_of_iff' (SameB2Invariants e.2.1 e.2.2) (mem_finEqTheory_b2_iff e)

/-- Boolean decision procedure for identity checking in `B2Semiring` via the edge-closure graph
invariants on $c(\mathbf{p}) \times \{1, 2\}$. -/
@[expose] def checkB2Identity {α : Type*} [DecidableEq α]
    (p q : addIdempSemiring.Term α) : Bool :=
  decide (SameB2Invariants p q)

/-- Definitional equality for `checkB2Identity`. -/
theorem checkB2Identity_def {α : Type*} [DecidableEq α] (p q : addIdempSemiring.Term α) :
    checkB2Identity p q = decide (SameB2Invariants p q) := rfl

/-- Soundness and completeness of `checkB2Identity`: `checkB2Identity p q = true` if and only if
`B2Semiring` satisfies $\mathbf{p} \approx \mathbf{q}$. -/
@[grind =] theorem checkB2Identity_eq_true_iff {α : Type*} [DecidableEq α]
    (p q : addIdempSemiring.Term α) :
    checkB2Identity p q = true ↔ SatisfiesEquation B2Semiring p q := by
  rw [checkB2Identity_def, decide_eq_true_eq]
  exact (satisfiesEquation_b2_iff_sameB2Invariants p q).symm

/-- `checkB2Identity p q = false` if and only if `B2Semiring` refutes
$\mathbf{p} \approx \mathbf{q}$. -/
@[grind =] theorem checkB2Identity_eq_false_iff {α : Type*} [DecidableEq α]
    (p q : addIdempSemiring.Term α) :
    checkB2Identity p q = false ↔ ¬ SatisfiesEquation B2Semiring p q := by
  rw [checkB2Identity_def, decide_eq_false_iff_not]
  exact (satisfiesEquation_b2_iff_sameB2Invariants p q).not.symm

/-- Cardinality bound for the edge-closure quotient carrier $(c(\mathbf{p}) \times \{1, 2\}) /
\rho(\mathbf{p})$: it has at most $2 |c(\mathbf{p})|$ elements. -/
theorem card_rhoQuotient_le {α : Type*} [DecidableEq α] (p : addIdempSemiring.Term α) :
    Fintype.card (RhoQuotient p) ≤ 2 * (content p).card := by
  calc
    Fintype.card (RhoQuotient p)
        ≤ Fintype.card ({x : α // x ∈ content p} × EndTag) :=
          Fintype.card_le_of_surjective (rhoQuotMk p) (rhoQuotMk_surjective p)
    _ = Fintype.card {x : α // x ∈ content p} * Fintype.card EndTag := Fintype.card_prod _ _
    _ = (content p).card * 2 := by rw [Fintype.card_coe, EndTag.card]
    _ = 2 * (content p).card := Nat.mul_comm _ _

/-- The edge-closure quotient `RhoQuotient p` is always nonempty (`1 ≤ Fintype.card`). -/
theorem card_rhoQuotient_pos {α : Type*} [DecidableEq α] (p : addIdempSemiring.Term α) :
    1 ≤ Fintype.card (RhoQuotient p) :=
  @Fintype.card_pos (RhoQuotient p) _ ⟨initQuot p⟩

/-- Under syntactic reversal, satisfaction in `B2Semiring` matches `SameB2Invariants`. -/
theorem satisfiesEquation_b2_reverse_iff_sameB2Invariants {α : Type*} [DecidableEq α]
    (p q : addIdempSemiring.Term α) :
    SatisfiesEquation B2Semiring p.reverse q.reverse ↔ SameB2Invariants p q :=
  (satisfiesEquation_b2_reverse_iff p q).trans (satisfiesEquation_b2_iff_sameB2Invariants p q)

end Characterization

/-! ### 2. Finite Identity Basis for $B_2$ Within the Variety of AI-Semirings -/

section FiniteBasis

/-- **Relative identity basis theorem for $B_2$**: an identity $\mathbf{p} \approx \mathbf{q}$
holds in `B2Semiring` if and only if it holds in every constant-free additively idempotent
semiring (`AddIdempSemiring`) satisfying `sigmaAxioms`. -/
theorem satisfiesEquation_b2_iff_forall_aiSemiring {α : Type*}
    (p q : addIdempSemiring.Term α) :
    SatisfiesEquation B2Semiring p q ↔
      ∀ (S : Type) [AddIdempSemiring S],
        (∀ e ∈ sigmaAxioms, SatisfiesEquation S e.2.1 e.2.2) → SatisfiesEquation S p q := by
  refine ⟨fun h S _ hS ↦ ?_, fun h ↦ h B2Semiring satisfies_sigmaAxioms_b2⟩
  have hd : DerivesSigma p q := (derivesSigma_iff_satisfiesEquation_b2 p q).mpr h
  rw [derivesSigma_def] at hd
  refine hd.sound fun e he ↦ ?_
  rw [Finset.mem_coe, b2BasisAxioms_def, Finset.mem_union] at he
  exact he.elim (fun hai ↦ AddIdempSemiring.satisfies_aiAxioms e hai) (fun hsig ↦ hS e hsig)

/-- Universe-polymorphic relative identity basis theorem for $B_2$ over arbitrary universe `u`. -/
theorem satisfiesEquation_b2_iff_forall_aiSemiring_univ.{u} {α : Type*}
    (p q : addIdempSemiring.Term α) :
    SatisfiesEquation B2Semiring p q ↔
      ∀ (S : Type u) [AddIdempSemiring S],
        (∀ e ∈ sigmaAxioms, SatisfiesEquation S e.2.1 e.2.2) → SatisfiesEquation S p q := by
  refine ⟨fun h S _ hS ↦ ?_, fun h ↦ ?_⟩
  · have hd : DerivesSigma p q := (derivesSigma_iff_satisfiesEquation_b2 p q).mpr h
    rw [derivesSigma_def] at hd
    refine hd.sound fun e he ↦ ?_
    rw [Finset.mem_coe, b2BasisAxioms_def, Finset.mem_union] at he
    exact he.elim (fun hai ↦ AddIdempSemiring.satisfies_aiAxioms e hai) (fun hsig ↦ hS e hsig)
  · have hsat : @SatisfiesEquation addIdempSemiring (ULift.{u} B2Semiring)
        AddIdempSemiring.toStructure α p q := by
      refine h (ULift.{u} B2Semiring) fun e he ↦ ?_
      rw [AddIdempSemiring.toStructure_ulift_eq_uliftStructure B2Semiring]
      exact (FirstOrder.Language.Equiv.ulift addIdempSemiring B2Semiring).satisfiesEquation_iff.mpr
        (satisfies_sigmaAxioms_b2 e he)
    rw [AddIdempSemiring.toStructure_ulift_eq_uliftStructure B2Semiring] at hsat
    exact
      (FirstOrder.Language.Equiv.ulift addIdempSemiring B2Semiring).satisfiesEquation_iff.mp hsat

/-- `b2BasisAxioms` is a finite equational basis for `finEqTheory addIdempSemiring B2Semiring`. -/
theorem isBasisFor_b2BasisAxioms :
    IsBasisFor (b2BasisAxioms : Set addIdempSemiring.FinEquation)
      (finEqTheory addIdempSemiring B2Semiring) := by
  refine isBasisFor_iff.mpr ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
  · exact mem_finEqTheory_iff.mpr (satisfies_b2BasisAxioms_b2 e (Finset.mem_coe.mp he))
  · rw [← derivesSigma_def]
    exact (derivesSigma_iff_satisfiesEquation_b2 e.2.1 e.2.2).mpr (mem_finEqTheory_iff.mp he)

/-- `AddIdempSemiring.aiAxioms ∪ sigmaAxioms` is a finite equational basis for
`finEqTheory addIdempSemiring B2Semiring`. -/
theorem isBasisFor_aiAxioms_union_sigmaAxioms :
    IsBasisFor ((AddIdempSemiring.aiAxioms : Set addIdempSemiring.FinEquation) ∪
        (sigmaAxioms : Set addIdempSemiring.FinEquation))
      (finEqTheory addIdempSemiring B2Semiring) := by
  simpa only [← Finset.coe_union, ← b2BasisAxioms_def] using isBasisFor_b2BasisAxioms

/-- The finitary equational theory of `B2Semiring` coincides with the finitary equations
derivable from $\Sigma$ within `aiAxioms`. -/
theorem finEqTheory_b2_eq_derivesSigma :
    finEqTheory addIdempSemiring B2Semiring =
      {e : addIdempSemiring.FinEquation | DerivesSigma e.2.1 e.2.2} := by
  ext e
  rw [mem_finEqTheory_iff, Set.mem_ofPred_eq]
  exact (derivesSigma_iff_satisfiesEquation_b2 e.2.1 e.2.2).symm

/-- **Variety characterization for $B_2$**: inside the equational class `aiSemiringClass` of all
constant-free ai-semirings, the variety `AddIdempSemiring.variety B2Semiring` is cut out by the
finite equational system `sigmaAxioms`. -/
theorem variety_b2_eq :
    AddIdempSemiring.variety B2Semiring =
      FirstOrder.Language.aiSemiringClass.{0} ∩
        modelsFinEquations (sigmaAxioms : Set addIdempSemiring.FinEquation) := by
  have hth :
      finEquationalTheory ({AddIdempSemiring.bundled B2Semiring} :
        Set (CategoryTheory.Bundled.{0} addIdempSemiring.Structure)) =
        finEqTheory addIdempSemiring B2Semiring := by
    rw [AddIdempSemiring.bundled_def]
    exact (finEqTheory_eq_finEquationalTheory_singleton B2Semiring).symm
  have hbasis : IsBasisFor ((AddIdempSemiring.aiAxioms : Set addIdempSemiring.FinEquation) ∪
        (sigmaAxioms : Set addIdempSemiring.FinEquation))
      (finEquationalTheory ({AddIdempSemiring.bundled B2Semiring} :
        Set (CategoryTheory.Bundled.{0} addIdempSemiring.Structure))) := by
    rw [hth]
    exact isBasisFor_aiAxioms_union_sigmaAxioms
  have hmod := (isBasisFor_finEquationalTheory_iff_eq_classHSP.{0, 0, 0}).mp hbasis
  rw [AddIdempSemiring.variety_def, ← hmod, modelsFinEquations_union,
    FirstOrder.Language.aiSemiringClass_def]

/-- Universe-lifted variety characterization for `ULift.{w} B2Semiring` in arbitrary universe
`w`. -/
theorem variety_ulift_b2_eq.{w} :
    AddIdempSemiring.variety (ULift.{w} B2Semiring) =
      FirstOrder.Language.aiSemiringClass.{w} ∩
        modelsFinEquations (sigmaAxioms : Set addIdempSemiring.FinEquation) := by
  have hth :
      finEquationalTheory ({AddIdempSemiring.bundled (ULift.{w} B2Semiring)} :
        Set (CategoryTheory.Bundled.{w} addIdempSemiring.Structure)) =
        finEqTheory addIdempSemiring B2Semiring := by
    rw [AddIdempSemiring.bundled_def, AddIdempSemiring.toStructure_ulift_eq_uliftStructure]
    exact (finEqTheory_eq_finEquationalTheory_singleton (ULift.{w} B2Semiring)).symm.trans
      (finEqTheory_ulift B2Semiring)
  have hbasis : IsBasisFor ((AddIdempSemiring.aiAxioms : Set addIdempSemiring.FinEquation) ∪
        (sigmaAxioms : Set addIdempSemiring.FinEquation))
      (finEquationalTheory ({AddIdempSemiring.bundled (ULift.{w} B2Semiring)} :
        Set (CategoryTheory.Bundled.{w} addIdempSemiring.Structure))) := by
    rw [hth]
    exact isBasisFor_aiAxioms_union_sigmaAxioms
  have hmod := (isBasisFor_finEquationalTheory_iff_eq_classHSP.{0, 0, w}).mp hbasis
  rw [AddIdempSemiring.variety_def, ← hmod, modelsFinEquations_union,
    FirstOrder.Language.aiSemiringClass_def]

/-- Membership characterization for `AddIdempSemiring.variety B2Semiring`: a bundled
`addIdempSemiring`-structure lies in `AddIdempSemiring.variety B2Semiring` if and only if it is
an ai-semiring modeling `sigmaAxioms`. -/
theorem mem_variety_b2_iff {A : CategoryTheory.Bundled.{0} addIdempSemiring.Structure} :
    A ∈ AddIdempSemiring.variety B2Semiring ↔
      A ∈ FirstOrder.Language.aiSemiringClass.{0} ∧
        ∀ e ∈ sigmaAxioms, SatisfiesEquation A e.2.1 e.2.2 := by
  rw [variety_b2_eq, Set.mem_inter_iff, mem_modelsFinEquations_iff]
  simp only [Finset.mem_coe]

/-- `B2Semiring` is finitely based as a constant-free additively idempotent semiring. -/
theorem isFinitelyBased_b2Semiring : IsFinitelyBased addIdempSemiring B2Semiring :=
  ⟨b2BasisAxioms, isBasisFor_b2BasisAxioms⟩

/-- The variety generated by `B2Semiring` is a finitely based equational class. -/
theorem isFinitelyBasedClass_variety_b2 :
    IsFinitelyBasedClass (AddIdempSemiring.variety B2Semiring) :=
  (AddIdempSemiring.isFinitelyBased_iff_isFinitelyBasedClass_variety B2Semiring).mp
    isFinitelyBased_b2Semiring

/-- The universe-lifted variety `AddIdempSemiring.variety (ULift.{w} B2Semiring)` is finitely
based. -/
theorem isFinitelyBasedClass_variety_ulift_b2.{w} :
    IsFinitelyBasedClass (AddIdempSemiring.variety (ULift.{w} B2Semiring)) :=
  (AddIdempSemiring.isFinitelyBasedClass_variety_ulift_iff B2Semiring).mpr
    isFinitelyBasedClass_variety_b2

/-- The multiplicative opposite `B2Semiringᵐᵒᵖ` is also finitely based. -/
theorem isFinitelyBased_b2Semiring_mulOpposite :
    IsFinitelyBased addIdempSemiring B2Semiringᵐᵒᵖ :=
  AddIdempSemiring.isFinitelyBased_mulOpposite_iff.mpr isFinitelyBased_b2Semiring

/-- `B2Monoid` ($B_2^1$) does not belong to `AddIdempSemiring.variety B2Semiring`. -/
theorem b2Monoid_not_mem_variety_b2 :
    AddIdempSemiring.bundled B2Monoid ∉ AddIdempSemiring.variety B2Semiring := by
  rw [AddIdempSemiring.bundled_def, mem_variety_b2_iff]
  rintro ⟨_, hsig⟩
  exact not_satisfies_sigmaAxioms_b2Monoid.2.2 hsig

/-- `RookMonoid 2` ($\mathcal{R}_2$) does not belong to `AddIdempSemiring.variety B2Semiring`. -/
theorem rookMonoid_two_not_mem_variety_b2 :
    AddIdempSemiring.bundled (RookMonoid 2) ∉ AddIdempSemiring.variety B2Semiring := by
  rw [AddIdempSemiring.bundled_def, mem_variety_b2_iff]
  rintro ⟨_, hsig⟩
  exact not_satisfies_sigmaAxioms_rookMonoid_two hsig

end FiniteBasis

/-! ### 3. Derivability of the Semigroup Identity Basis of $B_2$ from $\Sigma$ -/

section SemigroupBasisFromSigma

private lemma satisfies_b2BasisAxioms_of_models_sigma {S : Type*} [AddIdempSemiring S]
    (hS : ∀ e ∈ sigmaAxioms, SatisfiesEquation S e.2.1 e.2.2) :
    ∀ e ∈ (b2BasisAxioms : Set addIdempSemiring.FinEquation), SatisfiesEquation S e.2.1 e.2.2 := by
  intro e he
  rw [Finset.mem_coe, b2BasisAxioms_def, Finset.mem_union] at he
  exact he.elim (fun hai ↦ AddIdempSemiring.satisfies_aiAxioms e hai) (fun hsig ↦ hS e hsig)

/-- Syntactic derivability of periodicity $x^2 \approx x^3$ from $\Sigma$ within ai-semirings. -/
theorem derivesSigma_periodicity {α : Type*} (x : addIdempSemiring.Term α) :
    DerivesSigma (AddIdempSemiring.mulTerm x x)
      (AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm x x) x) := by
  let t₁ : addIdempSemiring.Term (Fin 1) := AddIdempSemiring.mulTerm (.var 0) (.var 0)
  let t₂ : addIdempSemiring.Term (Fin 1) := AddIdempSemiring.mulTerm t₁ (.var 0)
  have hsat : SatisfiesEquation B2Semiring t₁ t₂ := fun v ↦ by
    simp only [t₁, t₂, AddIdempSemiring.realize_mulTerm, Term.realize_var]
    exact b2_mul_sq_eq_cube (v 0)
  have hd : DerivesSigma t₁ t₂ := (derivesSigma_iff_satisfiesEquation_b2 t₁ t₂).mpr hsat
  rw [derivesSigma_def] at hd ⊢
  simpa only [t₁, t₂, AddIdempSemiring.subst_mulTerm, Term.subst] using hd.subst fun _ ↦ x

/-- Every ai-semiring modeling $\Sigma$ satisfies periodicity $x^2 = x^3$. -/
theorem mul_sq_eq_cube_of_models_sigma {S : Type*} [AddIdempSemiring S]
    (hS : ∀ e ∈ sigmaAxioms, SatisfiesEquation S e.2.1 e.2.2) (x : S) :
    x * x = x * x * x := by
  have hd := derivesSigma_periodicity (Term.var (0 : Fin 1))
  rw [derivesSigma_def] at hd
  have hsat := hd.sound (satisfies_b2BasisAxioms_of_models_sigma hS) (fun _ ↦ x)
  simpa only [AddIdempSemiring.realize_mulTerm, Term.realize_var] using hsat

/-- Every member of `AddIdempSemiring.variety B2Semiring` satisfies $x^2 = x^3$. -/
theorem mem_variety_b2_periodicity {S : Type} [AddIdempSemiring S]
    (hmem : AddIdempSemiring.bundled S ∈ AddIdempSemiring.variety B2Semiring) (x : S) :
    x * x = x * x * x := by
  rw [AddIdempSemiring.bundled_def, mem_variety_b2_iff] at hmem
  exact mul_sq_eq_cube_of_models_sigma hmem.2 x

/-- Syntactic derivability of shortening $xyxyx \approx xyx$ from $\Sigma$ within ai-semirings. -/
theorem derivesSigma_shortening {α : Type*} (x y : addIdempSemiring.Term α) :
    DerivesSigma
      (AddIdempSemiring.mulTerm
        (AddIdempSemiring.mulTerm
          (AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm x y) x) y) x)
      (AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm x y) x) := by
  let t₁ : addIdempSemiring.Term (Fin 2) :=
    AddIdempSemiring.mulTerm
      (AddIdempSemiring.mulTerm
        (AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var 0) (.var 1)) (.var 0))
        (.var 1))
      (.var 0)
  let t₂ : addIdempSemiring.Term (Fin 2) :=
    AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var 0) (.var 1)) (.var 0)
  have hsat : SatisfiesEquation B2Semiring t₁ t₂ := fun v ↦ by
    simp only [t₁, t₂, AddIdempSemiring.realize_mulTerm, Term.realize_var]
    exact b2_shortening (v 0) (v 1)
  have hd : DerivesSigma t₁ t₂ := (derivesSigma_iff_satisfiesEquation_b2 t₁ t₂).mpr hsat
  rw [derivesSigma_def] at hd ⊢
  simpa only [t₁, t₂, AddIdempSemiring.subst_mulTerm, Term.subst, Matrix.cons_val_zero,
    Matrix.cons_val_one] using hd.subst ![x, y]

/-- Every ai-semiring modeling $\Sigma$ satisfies shortening $xyxyx = xyx$. -/
theorem shortening_of_models_sigma {S : Type*} [AddIdempSemiring S]
    (hS : ∀ e ∈ sigmaAxioms, SatisfiesEquation S e.2.1 e.2.2) (x y : S) :
    x * y * x * y * x = x * y * x := by
  have hd := derivesSigma_shortening (Term.var (0 : Fin 2)) (.var 1)
  rw [derivesSigma_def] at hd
  have hsat := hd.sound (satisfies_b2BasisAxioms_of_models_sigma hS) ![x, y]
  simpa only [AddIdempSemiring.realize_mulTerm, Term.realize_var, Matrix.cons_val_zero,
    Matrix.cons_val_one] using hsat

/-- Every member of `AddIdempSemiring.variety B2Semiring` satisfies $xyxyx = xyx$. -/
theorem mem_variety_b2_shortening {S : Type} [AddIdempSemiring S]
    (hmem : AddIdempSemiring.bundled S ∈ AddIdempSemiring.variety B2Semiring) (x y : S) :
    x * y * x * y * x = x * y * x := by
  rw [AddIdempSemiring.bundled_def, mem_variety_b2_iff] at hmem
  exact shortening_of_models_sigma hmem.2 x y

/-- Syntactic derivability of commutativity of squares $x^2 y^2 \approx y^2 x^2$ from $\Sigma$
within ai-semirings. -/
theorem derivesSigma_sq_comm {α : Type*} (x y : addIdempSemiring.Term α) :
    DerivesSigma
      (AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm x x) (AddIdempSemiring.mulTerm y y))
      (AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm y y) (AddIdempSemiring.mulTerm x x)) := by
  let t₁ : addIdempSemiring.Term (Fin 2) :=
    AddIdempSemiring.mulTerm
      (AddIdempSemiring.mulTerm (.var 0) (.var 0))
      (AddIdempSemiring.mulTerm (.var 1) (.var 1))
  let t₂ : addIdempSemiring.Term (Fin 2) :=
    AddIdempSemiring.mulTerm
      (AddIdempSemiring.mulTerm (.var 1) (.var 1))
      (AddIdempSemiring.mulTerm (.var 0) (.var 0))
  have hsat : SatisfiesEquation B2Semiring t₁ t₂ := fun v ↦ by
    simp only [t₁, t₂, AddIdempSemiring.realize_mulTerm, Term.realize_var]
    exact b2_sq_comm (v 0) (v 1)
  have hd : DerivesSigma t₁ t₂ := (derivesSigma_iff_satisfiesEquation_b2 t₁ t₂).mpr hsat
  rw [derivesSigma_def] at hd ⊢
  simpa only [t₁, t₂, AddIdempSemiring.subst_mulTerm, Term.subst, Matrix.cons_val_zero,
    Matrix.cons_val_one] using hd.subst ![x, y]

/-- Every ai-semiring modeling $\Sigma$ satisfies commutativity of squares
$(x * x) * (y * y) = (y * y) * (x * x)$. -/
theorem sq_comm_of_models_sigma {S : Type*} [AddIdempSemiring S]
    (hS : ∀ e ∈ sigmaAxioms, SatisfiesEquation S e.2.1 e.2.2) (x y : S) :
    (x * x) * (y * y) = (y * y) * (x * x) := by
  have hd := derivesSigma_sq_comm (Term.var (0 : Fin 2)) (.var 1)
  rw [derivesSigma_def] at hd
  have hsat := hd.sound (satisfies_b2BasisAxioms_of_models_sigma hS) ![x, y]
  simpa only [AddIdempSemiring.realize_mulTerm, Term.realize_var, Matrix.cons_val_zero,
    Matrix.cons_val_one] using hsat

/-- Every member of `AddIdempSemiring.variety B2Semiring` satisfies
$(x * x) * (y * y) = (y * y) * (x * x)$. -/
theorem mem_variety_b2_sq_comm {S : Type} [AddIdempSemiring S]
    (hmem : AddIdempSemiring.bundled S ∈ AddIdempSemiring.variety B2Semiring) (x y : S) :
    (x * x) * (y * y) = (y * y) * (x * x) := by
  rw [AddIdempSemiring.bundled_def, mem_variety_b2_iff] at hmem
  exact sq_comm_of_models_sigma hmem.2 x y

end SemigroupBasisFromSigma

/-! ### 4. Intended-Domain Non-Vacuity and Separation Benchmarks -/

section SeparationBenchmarks

private lemma e21_eq : e21 = b2Unit 1 0 := rfl

private lemma mulFinset_singleton {α : Type*} [DecidableEq α] (u v : FreeSemigroup α) :
    AddIdempSemiring.mulFinset {u} {v} = {u * v} := by
  ext w
  simp [AddIdempSemiring.mem_mulFinset, eq_comm]

private lemma list_infix_pair_cases_fin3 {a b : Fin 3}
    (h : [a, b] <:+: [(0 : Fin 3), 1, 2]) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by
  have hadj : HasAdjPair (FreeSemigroup.of (0 : Fin 3) * FreeSemigroup.of 1 *
      FreeSemigroup.of 2) a b := h
  obtain ⟨i, hi, ha, hb⟩ := (hasAdjPair_iff_exists_index _ a b).mp hadj
  have hlen : i + 1 < 3 := hi
  rcases i with _ | _ | _
  · left; exact ⟨ha.symm, hb.symm⟩
  · right; exact ⟨ha.symm, hb.symm⟩
  · omega

private lemma list_infix_pair_cases_fin3_xyyz {a b : Fin 3}
    (h : [a, b] <:+: [(0 : Fin 3), 1, 1, 2]) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by
  have hadj : HasAdjPair (FreeSemigroup.of (0 : Fin 3) * FreeSemigroup.of 1 *
      FreeSemigroup.of 1 * FreeSemigroup.of 2) a b := h
  obtain ⟨i, hi, ha, hb⟩ := (hasAdjPair_iff_exists_index _ a b).mp hadj
  have hlen : i + 1 < 4 := hi
  rcases i with _ | _ | _ | _
  · left; exact ⟨ha.symm, hb.symm⟩
  · right; left; exact ⟨ha.symm, hb.symm⟩
  · right; right; exact ⟨ha.symm, hb.symm⟩
  · omega

/-- Irredundancy of condition 1 (`content`): $x \approx y$ fails `content` equality and fails in
`B2Semiring`. -/
theorem sep_content_var0_var1 :
    let p : addIdempSemiring.Term (Fin 2) := .var 0
    let q : addIdempSemiring.Term (Fin 2) := .var 1
    content p ≠ content q ∧ ¬ SatisfiesEquation B2Semiring p q := by
  intro p q
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : (0 : Fin 2) ∈ content q := h ▸ by simp [p]
    simp [q] at hmem
  · have hhv := h ![b2Unit 0 0, b2Unit 1 1]
    simp only [p, q, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one, b2Unit_inj] at hhv
    exact Fin.zero_ne_one hhv.1

/-- Irredundancy of condition 2 (`rho`): the polynomials $xyz$ and $xyyz$ over `Fin 3` have
equal `content`, equal `initClass`, and equal `termClass`, while `rho` differs and the identity
$xyz \approx xyyz$ fails in `B2Semiring`. -/
theorem sep_rho_xyz_xyyz :
    let p : addIdempSemiring.Term (Fin 3) :=
      AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var 0) (.var 1)) (.var 2)
    let q : addIdempSemiring.Term (Fin 3) :=
      AddIdempSemiring.mulTerm
        (AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var 0) (.var 1)) (.var 1))
        (.var 2)
    content p = content q ∧ initClass p = initClass q ∧ termClass p = termClass q ∧
      rho p ≠ rho q ∧ ¬ SatisfiesEquation B2Semiring p q := by
  intro p q
  let wp : FreeSemigroup (Fin 3) :=
    FreeSemigroup.of 0 * FreeSemigroup.of 1 * FreeSemigroup.of 2
  let wq : FreeSemigroup (Fin 3) :=
    FreeSemigroup.of 0 * FreeSemigroup.of 1 * FreeSemigroup.of 1 * FreeSemigroup.of 2
  have hwp : p.wordSupport = {wp} := by
    simp only [p, wp, Term.wordSupport_mulTerm, Term.wordSupport_var, mulFinset_singleton]
  have hwq : q.wordSupport = {wq} := by
    simp only [q, wq, Term.wordSupport_mulTerm, Term.wordSupport_var, mulFinset_singleton]
  have hc : content p = content q := by
    ext a
    simp only [p, q, content_mulTerm, content_var, Finset.mem_union, Finset.mem_singleton]
    tauto
  have hp_head : p.headVars = {0} := by
    simp [p]
  have hq_head : q.headVars = {0} := by
    simp [q]
  have hp_last : p.lastVars = {2} := by
    simp [p]
  have hq_last : q.lastVars = {2} := by
    simp [q]
  have hwp_adj : ∀ x y : Fin 3, HasAdjPair wp x y → x ≠ 2 ∧ y ≠ 0 := by
    intro x y hxy
    rw [hasAdjPair_iff] at hxy
    have hcases : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) :=
      list_infix_pair_cases_fin3 (by simpa [wp, FreeSemigroup.toList_mul] using hxy)
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hwq_adj : ∀ x y : Fin 3, HasAdjPair wq x y → x ≠ 2 ∧ y ≠ 0 := by
    intro x y hxy
    rw [hasAdjPair_iff] at hxy
    have hcases : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 1) ∨ (x = 1 ∧ y = 2) :=
      list_infix_pair_cases_fin3_xyyz (by simpa [wq, FreeSemigroup.toList_mul] using hxy)
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hinit_p : ∀ u : Fin 3 × EndTag, u ∈ initClass p ↔ u = (0, .one) := by
    intro u
    rw [mem_initClass_iff_of_mem_wordSupport (w := wp) (by simp [hwp])]
    refine ⟨fun hr ↦ ?_, fun hu ↦ ?_⟩
    · have hinv : ∀ a b : Fin 3 × EndTag,
          Relation.EqvGen (rhoGen p) a b → (a = (0, .one) ↔ b = (0, .one)) := by
        intro a b heqv
        induction heqv with
        | rel x y hxy =>
          rcases (rhoGen_iff p x y).mp hxy with h1 | h2 | h3
          · rw [rho1_iff_mem_headVars, hp_head] at h1
            have hx : x = (0, .one) := Prod.ext (Finset.mem_singleton.mp h1.2.2.1) h1.1
            have hy : y = (0, .one) := Prod.ext (Finset.mem_singleton.mp h1.2.2.2) h1.2.1
            simp [hx, hy]
          · rw [rho2_iff] at h2
            have hx : x ≠ (0, .one) := fun h ↦ by cases (congrArg Prod.snd h).symm.trans h2.1
            have hy : y ≠ (0, .one) := fun h ↦ by cases (congrArg Prod.snd h).symm.trans h2.2.1
            simp [hx, hy]
          · rw [rho3_iff] at h3
            rcases h3 with ⟨hx2, hy1, w, hw, hadj⟩
            rw [hwp, Finset.mem_singleton] at hw
            subst hw
            have hx : x ≠ (0, .one) := fun h ↦ by cases (congrArg Prod.snd h).symm.trans hx2
            have hy : y ≠ (0, .one) := fun h ↦ (hwp_adj x.1 y.1 hadj).2 (congrArg Prod.fst h)
            simp [hx, hy]
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      exact (hinv (wp.head, .one) u hr.2.2).mp rfl
    · subst hu
      have hhd : wp.head = 0 := rfl
      rw [hhd]
      exact rho_refl_of_mem_content (by simp [p])
  have hinit_q : ∀ u : Fin 3 × EndTag, u ∈ initClass q ↔ u = (0, .one) := by
    intro u
    rw [mem_initClass_iff_of_mem_wordSupport (w := wq) (by simp [hwq])]
    refine ⟨fun hr ↦ ?_, fun hu ↦ ?_⟩
    · have hinv : ∀ a b : Fin 3 × EndTag,
          Relation.EqvGen (rhoGen q) a b → (a = (0, .one) ↔ b = (0, .one)) := by
        intro a b heqv
        induction heqv with
        | rel x y hxy =>
          rcases (rhoGen_iff q x y).mp hxy with h1 | h2 | h3
          · rw [rho1_iff_mem_headVars, hq_head] at h1
            have hx : x = (0, .one) := Prod.ext (Finset.mem_singleton.mp h1.2.2.1) h1.1
            have hy : y = (0, .one) := Prod.ext (Finset.mem_singleton.mp h1.2.2.2) h1.2.1
            simp [hx, hy]
          · rw [rho2_iff] at h2
            have hx : x ≠ (0, .one) := fun h ↦ by cases (congrArg Prod.snd h).symm.trans h2.1
            have hy : y ≠ (0, .one) := fun h ↦ by cases (congrArg Prod.snd h).symm.trans h2.2.1
            simp [hx, hy]
          · rw [rho3_iff] at h3
            rcases h3 with ⟨hx2, hy1, w, hw, hadj⟩
            rw [hwq, Finset.mem_singleton] at hw
            subst hw
            have hx : x ≠ (0, .one) := fun h ↦ by cases (congrArg Prod.snd h).symm.trans hx2
            have hy : y ≠ (0, .one) := fun h ↦ (hwq_adj x.1 y.1 hadj).2 (congrArg Prod.fst h)
            simp [hx, hy]
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      exact (hinv (wq.head, .one) u hr.2.2).mp rfl
    · subst hu
      have hhd : wq.head = 0 := rfl
      rw [hhd]
      exact rho_refl_of_mem_content (by simp [q])
  have hterm_p : ∀ u : Fin 3 × EndTag, u ∈ termClass p ↔ u = (2, .two) := by
    intro u
    rw [mem_termClass_iff_of_mem_wordSupport (w := wp) (by simp [hwp])]
    refine ⟨fun hr ↦ ?_, fun hu ↦ ?_⟩
    · have hinv : ∀ a b : Fin 3 × EndTag,
          Relation.EqvGen (rhoGen p) a b → (a = (2, .two) ↔ b = (2, .two)) := by
        intro a b heqv
        induction heqv with
        | rel x y hxy =>
          rcases (rhoGen_iff p x y).mp hxy with h1 | h2 | h3
          · rw [rho1_iff] at h1
            have hx : x ≠ (2, .two) := fun h ↦ by cases (congrArg Prod.snd h).symm.trans h1.1
            have hy : y ≠ (2, .two) := fun h ↦ by cases (congrArg Prod.snd h).symm.trans h1.2.1
            simp [hx, hy]
          · rw [rho2_iff_mem_lastVars, hp_last] at h2
            have hx : x = (2, .two) := Prod.ext (Finset.mem_singleton.mp h2.2.2.1) h2.1
            have hy : y = (2, .two) := Prod.ext (Finset.mem_singleton.mp h2.2.2.2) h2.2.1
            simp [hx, hy]
          · rw [rho3_iff] at h3
            rcases h3 with ⟨hx2, hy1, w, hw, hadj⟩
            rw [hwp, Finset.mem_singleton] at hw
            subst hw
            have hx : x ≠ (2, .two) := fun h ↦ (hwp_adj x.1 y.1 hadj).1 (congrArg Prod.fst h)
            have hy : y ≠ (2, .two) := fun h ↦ by cases (congrArg Prod.snd h).symm.trans hy1
            simp [hx, hy]
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      exact (hinv (wp.last, .two) u hr.2.2).mp
        (by simp [wp, FreeSemigroup.last_mul, FreeSemigroup.last_of])
    · subst hu
      have hlt : wp.last = 2 := by simp [wp, FreeSemigroup.last_mul, FreeSemigroup.last_of]
      rw [hlt]
      exact rho_refl_of_mem_content (by simp [p])
  have hterm_q : ∀ u : Fin 3 × EndTag, u ∈ termClass q ↔ u = (2, .two) := by
    intro u
    rw [mem_termClass_iff_of_mem_wordSupport (w := wq) (by simp [hwq])]
    refine ⟨fun hr ↦ ?_, fun hu ↦ ?_⟩
    · have hinv : ∀ a b : Fin 3 × EndTag,
          Relation.EqvGen (rhoGen q) a b → (a = (2, .two) ↔ b = (2, .two)) := by
        intro a b heqv
        induction heqv with
        | rel x y hxy =>
          rcases (rhoGen_iff q x y).mp hxy with h1 | h2 | h3
          · rw [rho1_iff] at h1
            have hx : x ≠ (2, .two) := fun h ↦ by cases (congrArg Prod.snd h).symm.trans h1.1
            have hy : y ≠ (2, .two) := fun h ↦ by cases (congrArg Prod.snd h).symm.trans h1.2.1
            simp [hx, hy]
          · rw [rho2_iff_mem_lastVars, hq_last] at h2
            have hx : x = (2, .two) := Prod.ext (Finset.mem_singleton.mp h2.2.2.1) h2.1
            have hy : y = (2, .two) := Prod.ext (Finset.mem_singleton.mp h2.2.2.2) h2.2.1
            simp [hx, hy]
          · rw [rho3_iff] at h3
            rcases h3 with ⟨hx2, hy1, w, hw, hadj⟩
            rw [hwq, Finset.mem_singleton] at hw
            subst hw
            have hx : x ≠ (2, .two) := fun h ↦ (hwq_adj x.1 y.1 hadj).1 (congrArg Prod.fst h)
            have hy : y ≠ (2, .two) := fun h ↦ by cases (congrArg Prod.snd h).symm.trans hy1
            simp [hx, hy]
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      exact (hinv (wq.last, .two) u hr.2.2).mp
        (by simp [wq, FreeSemigroup.last_mul, FreeSemigroup.last_of])
    · subst hu
      have hlt : wq.last = 2 := by simp [wq, FreeSemigroup.last_mul, FreeSemigroup.last_of]
      rw [hlt]
      exact rho_refl_of_mem_content (by simp [q])
  have hrho_q11 : rho q (1, .two) (1, .one) := by
    refine rho_of_rho3 ⟨rfl, rfl, wq, by simp [hwq], ?_⟩
    exact (hasAdjPair_iff_exists_index wq 1 1).mpr ⟨1, by decide, rfl, rfl⟩
  let v : Fin 3 → B2Semiring := ![b2Unit 0 0, b2Unit 0 1, b2Unit 1 1]
  have hvp : p.realize v = b2Unit 0 1 := by
    simp only [p, v, AddIdempSemiring.realize_mulTerm, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hv2 : (![b2Unit 0 0, b2Unit 0 1, b2Unit 1 1] : Fin 3 → B2Semiring) 2 = b2Unit 1 1 := rfl
    rw [hv2, b2Unit_mul_b2Unit_same, b2Unit_mul_b2Unit_same]
  have hvq : q.realize v = 0 := by
    simp only [q, v, AddIdempSemiring.realize_mulTerm, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hv2 : (![b2Unit 0 0, b2Unit 0 1, b2Unit 1 1] : Fin 3 → B2Semiring) 2 = b2Unit 1 1 := rfl
    rw [hv2, b2Unit_mul_b2Unit_same, b2Unit_mul_b2Unit_of_ne (by decide : (1 : Fin 2) ≠ 0),
      zero_mul]
  have hnot_sat : ¬ SatisfiesEquation B2Semiring p q := fun hsat ↦ by
    have heq := (hsat v).symm.trans hvp
    rw [hvq] at heq
    exact zero_ne_b2Unit 0 1 heq
  have hnot_rho_p : ¬ rho p (1, .two) (1, .one) := fun hrp ↦ by
    have hvp_nz : p.realize v ≠ 0 := by rw [hvp]; exact b2Unit_ne_zero 0 1
    obtain ⟨φ, hφ⟩ := realize_b2_ne_zero_iff_exists_valPhi.mp hvp_nz
    have h1c : (1 : Fin 3) ∈ content p := by simp [p]
    have hv1 : v 1 = valPhi p φ 1 := hφ 1 h1c
    have hq_eq : rhoQuotMk p (⟨1, h1c⟩, .two) = rhoQuotMk p (⟨1, h1c⟩, .one) :=
      rhoQuotMk_eq_iff.mpr hrp
    have hcol : b2Col (valPhi p φ 1) (valPhi_ne_zero_of_mem_content p φ h1c) =
        b2Row (valPhi p φ 1) (valPhi_ne_zero_of_mem_content p φ h1c) := by
      rw [b2Col_valPhi p φ h1c, b2Row_valPhi p φ h1c, hq_eq]
    have hv1_unit : v 1 = b2Unit 0 1 := rfl
    have h01 : (1 : Fin 2) = 0 := by
      calc (1 : Fin 2) = b2Col (b2Unit 0 1) (b2Unit_ne_zero 0 1) := rfl
        _ = b2Col (valPhi p φ 1) (valPhi_ne_zero_of_mem_content p φ h1c) :=
          b2Col_eq_of_eq _ _ (hv1_unit.symm.trans hv1)
        _ = b2Row (valPhi p φ 1) (valPhi_ne_zero_of_mem_content p φ h1c) := hcol
        _ = b2Row (b2Unit 0 1) (b2Unit_ne_zero 0 1) :=
          b2Row_eq_of_eq _ _ (hv1.symm.trans hv1_unit)
        _ = 0 := rfl
    exact Fin.zero_ne_one h01.symm
  refine ⟨hc, Set.ext fun u ↦ (hinit_p u).trans (hinit_q u).symm,
    Set.ext fun u ↦ (hterm_p u).trans (hterm_q u).symm, fun hr ↦ ?_, hnot_sat⟩
  exact hnot_rho_p (hr ▸ hrho_q11)

private def altClass : Fin 2 × EndTag → Bool
  | (0, .one) => true
  | (1, .two) => true
  | _ => false

private lemma rho_iff_altClass_of {t : addIdempSemiring.Term (Fin 2)}
    (hc : content t = Finset.univ)
    (hhd : ∃ a, t.headVars = {a}) (hlt : ∃ b, t.lastVars = {b})
    (h01 : ∃ w ∈ t.wordSupport, HasAdjPair w 0 1)
    (h10 : ∃ w ∈ t.wordSupport, HasAdjPair w 1 0)
    (hne : ∀ w ∈ t.wordSupport, ∀ x y : Fin 2, HasAdjPair w x y → x ≠ y)
    (u v : Fin 2 × EndTag) :
    rho t u v ↔ altClass u = altClass v := by
  constructor
  · intro hr
    have hinv : ∀ a b : Fin 2 × EndTag,
        Relation.EqvGen (rhoGen t) a b → altClass a = altClass b := by
      intro a b heqv
      induction heqv with
      | rel x y hxy =>
        rcases (rhoGen_iff t x y).mp hxy with h1 | h2 | h3
        · rw [rho1_iff_mem_headVars] at h1
          rcases hhd with ⟨a₀, ha₀⟩
          rw [ha₀, Finset.mem_singleton, Finset.mem_singleton] at h1
          have hx : x = (a₀, .one) := Prod.ext h1.2.2.1 h1.1
          have hy : y = (a₀, .one) := Prod.ext h1.2.2.2 h1.2.1
          rw [hx, hy]
        · rw [rho2_iff_mem_lastVars] at h2
          rcases hlt with ⟨b₀, hb₀⟩
          rw [hb₀, Finset.mem_singleton, Finset.mem_singleton] at h2
          have hx : x = (b₀, .two) := Prod.ext h2.2.2.1 h2.1
          have hy : y = (b₀, .two) := Prod.ext h2.2.2.2 h2.2.1
          rw [hx, hy]
        · rw [rho3_iff] at h3
          rcases h3 with ⟨hx2, hy1, w, hw, hadj⟩
          have hxny := hne w hw x.1 y.1 hadj
          rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
          dsimp only at hx2 hy1 hxny
          subst hx2 hy1
          fin_cases x1 <;> fin_cases y1
          · exact False.elim (hxny rfl)
          · rfl
          · rfl
          · exact False.elim (hxny rfl)
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact hinv u v hr.2.2
  · intro halt
    rcases h01 with ⟨w01, hw01, hadj01⟩
    rcases h10 with ⟨w10, hw10, hadj10⟩
    have hr01 : rho t (0, .two) (1, .one) := rho_of_rho3 ⟨rfl, rfl, w01, hw01, hadj01⟩
    have hr10 : rho t (1, .two) (0, .one) := rho_of_rho3 ⟨rfl, rfl, w10, hw10, hadj10⟩
    have hrefl : ∀ x : Fin 2 × EndTag, rho t x x := fun x ↦
      rho_refl_of_mem_content (hc ▸ Finset.mem_univ x.1)
    rcases u with ⟨ux, ui⟩; rcases v with ⟨vx, vi⟩
    fin_cases ux <;> fin_cases ui <;> fin_cases vx <;> fin_cases vi <;>
      first
        | exact False.elim (by revert halt; decide)
        | exact hrefl _
        | exact hr01
        | exact rho_symm hr01
        | exact hr10
        | exact rho_symm hr10

/-- Irredundancy of condition 3 (`initClass`): the polynomials $xyx$ and $yxyx$ over `Fin 2`
share `content`, `rho`, and `termClass`, while `initClass` differs and $xyx \approx yxyx$ fails
in `B2Semiring`. -/
theorem sep_init_xyx_yxyx :
    let p : addIdempSemiring.Term (Fin 2) :=
      AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var 0) (.var 1)) (.var 0)
    let q : addIdempSemiring.Term (Fin 2) :=
      AddIdempSemiring.mulTerm
        (AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var 1) (.var 0)) (.var 1))
        (.var 0)
    content p = content q ∧ rho p = rho q ∧ termClass p = termClass q ∧
      initClass p ≠ initClass q ∧ ¬ SatisfiesEquation B2Semiring p q := by
  intro p q
  let wp : FreeSemigroup (Fin 2) :=
    FreeSemigroup.of 0 * FreeSemigroup.of 1 * FreeSemigroup.of 0
  let wq : FreeSemigroup (Fin 2) :=
    FreeSemigroup.of 1 * FreeSemigroup.of 0 * FreeSemigroup.of 1 * FreeSemigroup.of 0
  have hwp : p.wordSupport = {wp} := by
    simp only [p, wp, Term.wordSupport_mulTerm, Term.wordSupport_var, mulFinset_singleton]
  have hwq : q.wordSupport = {wq} := by
    simp only [q, wq, Term.wordSupport_mulTerm, Term.wordSupport_var, mulFinset_singleton]
  have hcp : content p = Finset.univ := by
    ext a; fin_cases a <;> simp [p]
  have hcq : content q = Finset.univ := by
    ext a; fin_cases a <;> simp [q]
  have hwp_ne : ∀ w ∈ p.wordSupport, ∀ x y : Fin 2, HasAdjPair w x y → x ≠ y := by
    intro w hw x y hxy
    rw [hwp, Finset.mem_singleton] at hw; subst hw
    obtain ⟨i, hi, hx, hy⟩ := (hasAdjPair_iff_exists_index wp x y).mp hxy
    have hlen : i + 1 < 3 := hi
    rcases i with _ | _ | _
    · rw [← hx, ← hy]
      simp only [wp, FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.cons_append,
        List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ]
      decide
    · rw [← hx, ← hy]
      simp only [wp, FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.cons_append,
        List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ]
      decide
    · omega
  have hwq_ne : ∀ w ∈ q.wordSupport, ∀ x y : Fin 2, HasAdjPair w x y → x ≠ y := by
    intro w hw x y hxy
    rw [hwq, Finset.mem_singleton] at hw; subst hw
    obtain ⟨i, hi, hx, hy⟩ := (hasAdjPair_iff_exists_index wq x y).mp hxy
    have hlen : i + 1 < 4 := hi
    rcases i with _ | _ | _ | _
    · rw [← hx, ← hy]
      simp only [wq, FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.cons_append,
        List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ]
      decide
    · rw [← hx, ← hy]
      simp only [wq, FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.cons_append,
        List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ]
      decide
    · rw [← hx, ← hy]
      simp only [wq, FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.cons_append,
        List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ]
      decide
    · omega
  have hrhop : ∀ u v, rho p u v ↔ altClass u = altClass v :=
    rho_iff_altClass_of hcp ⟨0, by simp [p]⟩ ⟨0, by simp [p]⟩
      ⟨wp, by simp [hwp], (hasAdjPair_iff_exists_index wp 0 1).mpr ⟨0, by decide, rfl, rfl⟩⟩
      ⟨wp, by simp [hwp], (hasAdjPair_iff_exists_index wp 1 0).mpr ⟨1, by decide, rfl, rfl⟩⟩
      hwp_ne
  have hrhoq : ∀ u v, rho q u v ↔ altClass u = altClass v :=
    rho_iff_altClass_of hcq ⟨1, by simp [q]⟩ ⟨0, by simp [q]⟩
      ⟨wq, by simp [hwq], (hasAdjPair_iff_exists_index wq 0 1).mpr ⟨1, by decide, rfl, rfl⟩⟩
      ⟨wq, by simp [hwq], (hasAdjPair_iff_exists_index wq 1 0).mpr ⟨0, by decide, rfl, rfl⟩⟩
      hwq_ne
  have hrho : rho p = rho q :=
    funext fun u ↦ funext fun v ↦ propext ((hrhop u v).trans (hrhoq u v).symm)
  have hterm : termClass p = termClass q := by
    ext u
    rw [mem_termClass_iff_of_mem_wordSupport (w := wp) (by simp [hwp]),
      mem_termClass_iff_of_mem_wordSupport (w := wq) (by simp [hwq]), hrho]
    rfl
  have hinit_ne : initClass p ≠ initClass q := by
    intro heq
    have hmem_p : ((0 : Fin 2), .one) ∈ initClass p := by
      simpa [wp] using head_one_mem_initClass_of_mem_wordSupport (w := wp) (by simp [hwp])
    have hmem_q : ((0 : Fin 2), .one) ∈ initClass q := heq ▸ hmem_p
    have hr := (mem_initClass_iff_of_mem_wordSupport (w := wq) (by simp [hwq])).mp hmem_q
    have halt : altClass (1, .one) = altClass (0, .one) := (hrhoq _ _).mp hr
    revert halt; decide
  have hnot_sat : ¬ SatisfiesEquation B2Semiring p q := fun hsat ↦ by
    have hv := hsat ![b2Unit 0 1, b2Unit 1 0]
    simp only [p, q, AddIdempSemiring.realize_mulTerm, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, b2Unit_mul_b2Unit_same, b2Unit_inj] at hv
    exact Fin.zero_ne_one hv.1
  exact ⟨hcp.trans hcq.symm, hrho, hterm, hinit_ne, hnot_sat⟩

/-- Irredundancy of condition 4 (`termClass`): the polynomials $xyx$ and $xyxy$ over `Fin 2`
share `content`, `rho`, and `initClass`, while `termClass` differs and $xyx \approx xyxy$ fails
in `B2Semiring`. -/
theorem sep_term_xyx_xyxy :
    let p : addIdempSemiring.Term (Fin 2) :=
      AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var 0) (.var 1)) (.var 0)
    let q : addIdempSemiring.Term (Fin 2) :=
      AddIdempSemiring.mulTerm
        (AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var 0) (.var 1)) (.var 0))
        (.var 1)
    content p = content q ∧ rho p = rho q ∧ initClass p = initClass q ∧
      termClass p ≠ termClass q ∧ ¬ SatisfiesEquation B2Semiring p q := by
  intro p q
  let wp : FreeSemigroup (Fin 2) :=
    FreeSemigroup.of 0 * FreeSemigroup.of 1 * FreeSemigroup.of 0
  let wq : FreeSemigroup (Fin 2) :=
    FreeSemigroup.of 0 * FreeSemigroup.of 1 * FreeSemigroup.of 0 * FreeSemigroup.of 1
  have hwp : p.wordSupport = {wp} := by
    simp only [p, wp, Term.wordSupport_mulTerm, Term.wordSupport_var, mulFinset_singleton]
  have hwq : q.wordSupport = {wq} := by
    simp only [q, wq, Term.wordSupport_mulTerm, Term.wordSupport_var, mulFinset_singleton]
  have hcp : content p = Finset.univ := by
    ext a; fin_cases a <;> simp [p]
  have hcq : content q = Finset.univ := by
    ext a; fin_cases a <;> simp [q]
  have hwp_ne : ∀ w ∈ p.wordSupport, ∀ x y : Fin 2, HasAdjPair w x y → x ≠ y := by
    intro w hw x y hxy
    rw [hwp, Finset.mem_singleton] at hw; subst hw
    obtain ⟨i, hi, hx, hy⟩ := (hasAdjPair_iff_exists_index wp x y).mp hxy
    have hlen : i + 1 < 3 := hi
    rcases i with _ | _ | _
    · rw [← hx, ← hy]
      simp only [wp, FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.cons_append,
        List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ]
      decide
    · rw [← hx, ← hy]
      simp only [wp, FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.cons_append,
        List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ]
      decide
    · omega
  have hwq_ne : ∀ w ∈ q.wordSupport, ∀ x y : Fin 2, HasAdjPair w x y → x ≠ y := by
    intro w hw x y hxy
    rw [hwq, Finset.mem_singleton] at hw; subst hw
    obtain ⟨i, hi, hx, hy⟩ := (hasAdjPair_iff_exists_index wq x y).mp hxy
    have hlen : i + 1 < 4 := hi
    rcases i with _ | _ | _ | _
    · rw [← hx, ← hy]
      simp only [wq, FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.cons_append,
        List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ]
      decide
    · rw [← hx, ← hy]
      simp only [wq, FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.cons_append,
        List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ]
      decide
    · rw [← hx, ← hy]
      simp only [wq, FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.cons_append,
        List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ]
      decide
    · omega
  have hrhop : ∀ u v, rho p u v ↔ altClass u = altClass v :=
    rho_iff_altClass_of hcp ⟨0, by simp [p]⟩ ⟨0, by simp [p]⟩
      ⟨wp, by simp [hwp], (hasAdjPair_iff_exists_index wp 0 1).mpr ⟨0, by decide, rfl, rfl⟩⟩
      ⟨wp, by simp [hwp], (hasAdjPair_iff_exists_index wp 1 0).mpr ⟨1, by decide, rfl, rfl⟩⟩
      hwp_ne
  have hrhoq : ∀ u v, rho q u v ↔ altClass u = altClass v :=
    rho_iff_altClass_of hcq ⟨0, by simp [q]⟩ ⟨1, by simp [q]⟩
      ⟨wq, by simp [hwq], (hasAdjPair_iff_exists_index wq 0 1).mpr ⟨0, by decide, rfl, rfl⟩⟩
      ⟨wq, by simp [hwq], (hasAdjPair_iff_exists_index wq 1 0).mpr ⟨1, by decide, rfl, rfl⟩⟩
      hwq_ne
  have hrho : rho p = rho q :=
    funext fun u ↦ funext fun v ↦ propext ((hrhop u v).trans (hrhoq u v).symm)
  have hinit : initClass p = initClass q := by
    ext u
    rw [mem_initClass_iff_of_mem_wordSupport (w := wp) (by simp [hwp]),
      mem_initClass_iff_of_mem_wordSupport (w := wq) (by simp [hwq]), hrho]
    rfl
  have hterm_ne : termClass p ≠ termClass q := by
    intro heq
    have hmem_p : ((0 : Fin 2), .two) ∈ termClass p := by
      simpa [wp] using last_two_mem_termClass_of_mem_wordSupport (w := wp) (by simp [hwp])
    have hmem_q : ((0 : Fin 2), .two) ∈ termClass q := heq ▸ hmem_p
    have hr := (mem_termClass_iff_of_mem_wordSupport (w := wq) (by simp [hwq])).mp hmem_q
    have halt : altClass (1, .two) = altClass (0, .two) := (hrhoq _ _).mp hr
    revert halt; decide
  have hnot_sat : ¬ SatisfiesEquation B2Semiring p q := fun hsat ↦ by
    have hv := hsat ![b2Unit 0 1, b2Unit 1 0]
    simp only [p, q, AddIdempSemiring.realize_mulTerm, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, b2Unit_mul_b2Unit_same, b2Unit_inj] at hv
    exact (by decide : (1 : Fin 2) ≠ 0) hv.2
  exact ⟨hcp.trans hcq.symm, hrho, hinit, hterm_ne, hnot_sat⟩

/-- Left-hand side $(xy)^2$ of the $B_0$-vs-$B_2$ separation identity. -/
@[expose] def sqProdLHS : addIdempSemiring.Term (Fin 2) :=
  AddIdempSemiring.mulTerm
    (AddIdempSemiring.mulTerm (.var 0) (.var 1))
    (AddIdempSemiring.mulTerm (.var 0) (.var 1))

/-- Right-hand side $x^2 y^2$ of the $B_0$-vs-$B_2$ separation identity. -/
@[expose] def sqProdRHS : addIdempSemiring.Term (Fin 2) :=
  AddIdempSemiring.mulTerm
    (AddIdempSemiring.mulTerm (.var 0) (.var 0))
    (AddIdempSemiring.mulTerm (.var 1) (.var 1))

/-- Definitional equality for `sqProdLHS`. -/
theorem sqProdLHS_def :
    sqProdLHS = AddIdempSemiring.mulTerm
      (AddIdempSemiring.mulTerm (.var 0) (.var 1))
      (AddIdempSemiring.mulTerm (.var 0) (.var 1)) := rfl

/-- Definitional equality for `sqProdRHS`. -/
theorem sqProdRHS_def :
    sqProdRHS = AddIdempSemiring.mulTerm
      (AddIdempSemiring.mulTerm (.var 0) (.var 0))
      (AddIdempSemiring.mulTerm (.var 1) (.var 1)) := rfl

/-- The 4-element subsemiring `B0Semiring` ($B_0$) satisfies the identity
$(xy)^2 \approx x^2 y^2$. -/
theorem satisfies_sqProd_b0 : SatisfiesEquation B0Semiring sqProdLHS sqProdRHS := by
  intro v
  apply Subtype.ext
  have hmap : ∀ t : addIdempSemiring.Term (Fin 2),
      (t.realize v).1 = t.realize (fun i ↦ (v i).1) := fun _ ↦
    (HomClass.realize_term b0ToB2.toHom).symm
  rw [hmap sqProdLHS, hmap sqProdRHS]
  simp only [sqProdLHS_def, sqProdRHS_def, AddIdempSemiring.realize_mulTerm, Term.realize_var]
  have ha : (v 0).1 ≠ b2Unit 1 0 := e21_eq ▸ (v 0).2
  have hb : (v 1).1 ≠ b2Unit 1 0 := e21_eq ▸ (v 1).2
  rcases eq_zero_or_exists_b2Unit (v 0).1 with ha0 | ⟨i, j, hai⟩
  · simp [ha0]
  rcases eq_zero_or_exists_b2Unit (v 1).1 with hb0 | ⟨k, l, hbk⟩
  · simp [hb0]
  rw [hai] at ha ⊢
  rw [hbk] at hb ⊢
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first
      | exact absurd rfl ha
      | exact absurd rfl hb
      | simp

/-- `B2Semiring` ($B_2$) refutes $(xy)^2 \approx x^2 y^2$ (evaluated at
$x = e_{12}, y = e_{21}$). -/
theorem not_satisfies_sqProd_b2 : ¬ SatisfiesEquation B2Semiring sqProdLHS sqProdRHS := by
  intro hsat
  have hv := hsat ![b2Unit 0 1, b2Unit 1 0]
  simp only [sqProdLHS_def, sqProdRHS_def, AddIdempSemiring.realize_mulTerm, Term.realize_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, b2Unit_mul_b2Unit_same,
    b2Unit_mul_b2Unit_of_ne (by decide : (1 : Fin 2) ≠ 0),
    b2Unit_mul_b2Unit_of_ne (by decide : (0 : Fin 2) ≠ 1), zero_mul] at hv
  exact b2Unit_ne_zero 0 0 hv

/-- `B0Semiring` satisfies strictly more finitary semiring identities than `B2Semiring`. -/
theorem finEqTheory_b2_ssubset_b0 :
    finEqTheory addIdempSemiring B2Semiring ⊂ finEqTheory addIdempSemiring B0Semiring := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨finEqTheory_subset_of_embedding b0ToB2, fun h ↦ ?_⟩
  have hmem : (⟨2, sqProdLHS, sqProdRHS⟩ : addIdempSemiring.FinEquation) ∈
      finEqTheory addIdempSemiring B0Semiring :=
    mem_finEqTheory_iff.mpr satisfies_sqProd_b0
  rw [← h, mem_finEqTheory_iff] at hmem
  exact not_satisfies_sqProd_b2 hmem

/-- `AddIdempSemiring.variety B0Semiring` is strictly contained in
`AddIdempSemiring.variety B2Semiring`. -/
theorem variety_b0_ssubset_variety_b2 :
    AddIdempSemiring.variety B0Semiring ⊂ AddIdempSemiring.variety B2Semiring := by
  have hsub : AddIdempSemiring.variety B0Semiring ⊆ AddIdempSemiring.variety B2Semiring := by
    conv_lhs => rw [AddIdempSemiring.variety_def]
    rw [classHSP_subset_iff
        (isEquationalVariety_iff_closed.mp (AddIdempSemiring.isEquationalVariety_variety _)).1
        (isEquationalVariety_iff_closed.mp (AddIdempSemiring.isEquationalVariety_variety _)).2.1
        (isEquationalVariety_iff_closed.mp (AddIdempSemiring.isEquationalVariety_variety _)).2.2,
      Set.singleton_subset_iff, AddIdempSemiring.bundled_def, mem_variety_b2_iff]
    exact ⟨AddIdempSemiring.bundled_mem_aiSemiringClass B0Semiring, satisfies_sigmaAxioms_b0⟩
  refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
  have hmem : AddIdempSemiring.bundled B2Semiring ∈ AddIdempSemiring.variety B0Semiring := by
    rw [heq, AddIdempSemiring.variety_def]
    exact subset_classHSP _ (Set.mem_singleton _)
  rw [AddIdempSemiring.mem_variety_iff] at hmem
  exact not_satisfies_sqProd_b2 (hmem ⟨2, sqProdLHS, sqProdRHS⟩ satisfies_sqProd_b0)

/-- `b2BasisAxioms` is not an identity basis for `B0Semiring`, reflecting that $\Sigma$ is a
proper subset of an identity basis for $B_0$. -/
theorem not_isBasisFor_b2BasisAxioms_b0 :
    ¬ IsBasisFor (b2BasisAxioms : Set addIdempSemiring.FinEquation)
      (finEqTheory addIdempSemiring B0Semiring) := by
  intro hbasis
  have hd : Derives (b2BasisAxioms : Set addIdempSemiring.FinEquation) sqProdLHS sqProdRHS :=
    hbasis.2 ⟨2, sqProdLHS, sqProdRHS⟩ (mem_finEqTheory_iff.mpr satisfies_sqProd_b0)
  rw [← derivesSigma_def, derivesSigma_iff_satisfiesEquation_b2] at hd
  exact not_satisfies_sqProd_b2 hd

/-- Concrete `checkB2Identity` checks on the semigroup basis identities (positive) and the
separation benchmarks (negative). -/
theorem checkB2Identity_benchmarks :
    checkB2Identity
        (AddIdempSemiring.mulTerm (.var (0 : Fin 2)) (.var 0))
        (AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var 0) (.var 0)) (.var 0)) = true ∧
      checkB2Identity
        (AddIdempSemiring.mulTerm
          (AddIdempSemiring.mulTerm
            (AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var (0 : Fin 2)) (.var 1))
              (.var 0)) (.var 1)) (.var 0))
        (AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var 0) (.var 1)) (.var 0)) = true ∧
      checkB2Identity
        (AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var (0 : Fin 2)) (.var 0))
          (AddIdempSemiring.mulTerm (.var 1) (.var 1)))
        (AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var (1 : Fin 2)) (.var 1))
          (AddIdempSemiring.mulTerm (.var 0) (.var 0))) = true ∧
      checkB2Identity sqProdLHS sqProdRHS = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (checkB2Identity_eq_true_iff _ _).mpr fun v ↦ by
      simp only [AddIdempSemiring.realize_mulTerm, Term.realize_var]
      exact b2_mul_sq_eq_cube (v 0)
  · exact (checkB2Identity_eq_true_iff _ _).mpr fun v ↦ by
      simp only [AddIdempSemiring.realize_mulTerm, Term.realize_var]
      exact b2_shortening (v 0) (v 1)
  · exact (checkB2Identity_eq_true_iff _ _).mpr fun v ↦ by
      simp only [AddIdempSemiring.realize_mulTerm, Term.realize_var]
      exact b2_sq_comm (v 0) (v 1)
  · exact (checkB2Identity_eq_false_iff _ _).mpr not_satisfies_sqProd_b2

end SeparationBenchmarks

end Papers.arxiv_2604_01706
