module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams",
   arXiv:2603.09580v1, https://arxiv.org/abs/2603.09580v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09580.PauliWebs
public import Papers.arxiv_2603_09580.PauliFlow
import Mathlib.Tactic.Ring

/-!
# Pauli Semiwebs, Defects, and Generating Sets

This module formalizes Section 3 and Appendix B of Kissinger–van de Wetering (`arXiv:2603.09580`):

- **Definition 3.1 (`eq:twist`)**: Pauli semiwebs (`ZXDiagram.IsPauliSemiweb`), defects
  (`ZXDiagram.HasDefect`), and `π`-defects (`ZXDiagram.HasPiDefect`);
- **Theorem 3.2 (`thm:semiweb-cond`)**: combinatorial characterization of Pauli semiwebs via the
  **H** and **all-or-nothing** conditions (`ZXDiagram.isPauliSemiweb_iff_conds`);
- **Corollary 3.3 (`cor:semiweb-product`)**: closure under products (`ZXDiagram.IsPauliSemiweb.mul`)
  and `ZMod 2`-additivity of the spider parity violation bit (`ZXDiagram.parityBit_mul_of_semiweb`);
- **Definition 3.4 (`def:basic-semiweb`)**: basic semiwebs `ZXDiagram.basicSemiweb`, minimality,
  and explicit formula on graph-like diagrams (`ZXDiagram.basicSemiweb_graphLike_symplecticVec`);
- **Definition 3.5 & Theorem 3.6 (`thm:generating-set-of-spiders`)**: edge semiwebs and
  decomposition of every Pauli semiweb under `D.NoAdjacentH` into edge semiwebs and basic semiwebs
  (`ZXDiagram.semiweb_eq_edge_mul_prod_basic`), together with a compiling counterexample when two
  `H`-gates share a wire (`generating_set_adjacentH_counterexample`).

## References

- Aleks Kissinger and John van de Wetering, *ZX-Flow: A Flexible Criterion for Deterministic
  Computation with ZX-Diagrams*, arXiv:2603.09580 (2026), Section 3 and Appendix B.
-/

public section

namespace Papers.arxiv_2603_09580

open InformationTheory.Coding
open scoped Matrix

universe u

namespace ZXDiagram

variable {n m : ℕ}

/-! ### 1. Definition 3.1, Theorem 3.2, and Corollary 3.3 -/

/-- **Definition 3.1 (`eq:twist`)**: a Pauli operator `w` on `D.Wire` is a *Pauli semiweb* if at
every node `ν`, `w_ν |ν⟩ = c • |ν_α⟩` for some nonzero `c ∈ ℂ` and twist angle `α ∈ ℝ`. -/
def IsPauliSemiweb (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) : Prop :=
  ∀ ν : D.Node, ∃ (c : ℂ) (α : ℝ), c ≠ 0 ∧
    (D.restrictToNode ν w).toMatrix *ᵥ D.localState ν = c • D.twistedLocalState ν α

/-- Characterization of `IsPauliSemiweb`. -/
theorem isPauliSemiweb_iff (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) :
    D.IsPauliSemiweb w ↔
      ∀ ν : D.Node, ∃ (c : ℂ) (α : ℝ), c ≠ 0 ∧
        (D.restrictToNode ν w).toMatrix *ᵥ D.localState ν = c • D.twistedLocalState ν α :=
  Iff.rfl

/-- **Definition 3.1** (defect): a node `ν` is a *defect* of a Pauli semiweb `w` if `|ν⟩` is not
an eigenstate of `w_ν` (equivalently for spiders with `≥ 1` leg, the twist angle `α` is not a
multiple of `2π`). -/
def HasDefect (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) (ν : D.Node) : Prop :=
  ¬ D.IsNodeEigenstate ν w

/-- Characterization of `HasDefect`. -/
theorem hasDefect_iff (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) (ν : D.Node) :
    D.HasDefect w ν ↔ ¬ D.IsNodeEigenstate ν w :=
  Iff.rfl

/-- **Definition 3.1** (`π`-defect): a spider `ν` (with at least one leg so the twist angle is
uniquely determined mod `2π`) has a *`π`-defect* under `w` if `w_ν |ν⟩ = c • |ν_π⟩` (`c ≠ 0`). -/
def HasPiDefect (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) (ν : D.Node) : Prop :=
  D.IsSpider ν ∧ (D.adjWires ν).Nonempty ∧
    ∃ c : ℂ, c ≠ 0 ∧
      (D.restrictToNode ν w).toMatrix *ᵥ D.localState ν = c • D.twistedLocalState ν Real.pi

/-- Characterization of `HasPiDefect`. -/
theorem hasPiDefect_iff (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) (ν : D.Node) :
    D.HasPiDefect w ν ↔
      D.IsSpider ν ∧ (D.adjWires ν).Nonempty ∧
        ∃ c : ℂ, c ≠ 0 ∧
          (D.restrictToNode ν w).toMatrix *ᵥ D.localState ν = c • D.twistedLocalState ν Real.pi :=
  Iff.rfl

/-- Every Pauli web is a Pauli semiweb with no defects. -/
theorem IsPauliWeb.isPauliSemiweb {D : ZXDiagram.{u} n m} {w : PauliOp D.Wire}
    (hw : D.IsPauliWeb w) : D.IsPauliSemiweb w := by
  intro ν
  obtain ⟨σ, hσ, heq⟩ := (D.isNodeEigenstate_iff ν w).mp ((D.isPauliWeb_iff w).mp hw ν)
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  exact ⟨σ, 0, hσ_ne, by rwa [D.twistedLocalState_zero ν]⟩

/-- A Pauli operator is a Pauli web iff it is a Pauli semiweb with no defects. -/
theorem isPauliWeb_iff_semiweb_and_no_defects (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) :
    D.IsPauliWeb w ↔ D.IsPauliSemiweb w ∧ ∀ ν : D.Node, ¬ D.HasDefect w ν := by
  constructor
  · intro hw
    exact ⟨hw.isPauliSemiweb, fun ν h ↦ h ((D.isPauliWeb_iff w).mp hw ν)⟩
  · rintro ⟨_, hno⟩
    exact (D.isPauliWeb_iff w).mpr fun ν ↦ not_not.mp (hno ν)

/-- **Theorem 3.2 (`thm:semiweb-cond`)**: a Pauli operator `w ∈ 𝒫_{|W|}` is a Pauli semiweb iff it
satisfies the **H** and **all-or-nothing** conditions from Theorem 2.6. -/
theorem isPauliSemiweb_iff_conds (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) :
    D.IsPauliSemiweb w ↔ D.CondH w ∧ D.CondAllOrNothing w := by
  rw [D.condH_iff, D.condAllOrNothing_iff]
  constructor
  · intro hsw
    refine ⟨?_, ?_⟩
    · intro h w₁ w₂ hh hne hpair
      obtain ⟨c, α, hc, heq⟩ := hsw h
      rw [D.twistedLocalState_H hh] at heq
      exact (D.isNodeEigenstate_H_iff hh hne hpair w).mp
        ((D.isNodeEigenstate_iff_exists_ne_zero h w).mpr ⟨c, hc, heq⟩)
    · intro ν hsp
      obtain ⟨_, _, _, heq⟩ := hsw ν
      exact D.allOrNothing_of_twisted_eq hsp heq
  · rintro ⟨hH, hAON⟩ ν
    rcases D.isSpider_or_isHGate ν with hsp | hh
    · rcases hAON ν hsp with hnoOpp | hfullOpp
      · rcases (D.isSpider_iff ν).mp hsp with hZ | hX
        · exact ⟨1, _, one_ne_zero, by simpa using D.mulVec_localState_Z_of_noOpp hZ hnoOpp⟩
        · exact ⟨1, _, one_ne_zero, by simpa using D.mulVec_localState_X_of_noOpp hX hnoOpp⟩
      · rcases (D.isSpider_iff ν).mp hsp with hZ | hX
        · obtain ⟨c, hc, hmul⟩ := D.mulVec_localState_Z_of_fullOpp hZ hfullOpp
          exact ⟨c, _, hc, hmul⟩
        · obtain ⟨c, hc, hmul⟩ := D.mulVec_localState_X_of_fullOpp hX hfullOpp
          exact ⟨c, _, hc, hmul⟩
    · obtain ⟨w₁, w₂, hne, hpair⟩ := D.exists_pair_adj_H hh
      have heig := (D.isNodeEigenstate_H_iff hh hne hpair w).mpr (hH ν w₁ w₂ hh hne hpair)
      obtain ⟨σ, hσ, heq⟩ := (D.isNodeEigenstate_iff ν w).mp heig
      have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      exact ⟨σ, 0, hσ_ne, by rwa [D.twistedLocalState_zero ν]⟩

/-- Whether `w` is a Pauli semiweb depends only on its symplectic vector. -/
theorem isPauliSemiweb_iff_ofLocalFactors (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) :
    D.IsPauliSemiweb w ↔ D.IsPauliSemiweb (PauliOp.ofLocalFactors 0 w.symplecticVec) := by
  have hopp : ∀ ν e, D.hasOppSupport ν (PauliOp.ofLocalFactors 0 w.symplecticVec) e ↔
      D.hasOppSupport ν w e := fun ν e ↦ by
    cases h : D.nodeType ν with
    | Z => simp [D.hasOppSupport_Z h, hasXSupport_iff_ne_zero, PauliOp.symplecticVec_apply]
    | X => simp [D.hasOppSupport_X h, hasZSupport_iff_ne_zero, PauliOp.symplecticVec_apply]
    | H => simp [D.hasOppSupport_H h]
  rw [D.isPauliSemiweb_iff_conds, D.isPauliSemiweb_iff_conds, D.condH_iff, D.condH_iff,
    D.condAllOrNothing_iff, D.condAllOrNothing_iff]
  simp [hopp, PauliOp.symplecticVec_apply]

/-- The identity Pauli operator `1` is a Pauli semiweb on every ZX-diagram. -/
theorem isPauliSemiweb_one (D : ZXDiagram.{u} n m) : D.IsPauliSemiweb 1 :=
  D.isPauliWeb_one.isPauliSemiweb

/-- **Corollary 3.3 (`cor:semiweb-product`)**: the product of two Pauli semiwebs is a Pauli
semiweb. -/
theorem IsPauliSemiweb.mul {D : ZXDiagram.{u} n m} {w₁ w₂ : PauliOp D.Wire}
    (h₁ : D.IsPauliSemiweb w₁) (h₂ : D.IsPauliSemiweb w₂) :
    D.IsPauliSemiweb (w₁ * w₂) := by
  rw [D.isPauliSemiweb_iff_conds, D.condH_iff, D.condAllOrNothing_iff] at h₁ h₂ ⊢
  refine ⟨?_, ?_⟩
  · intro h w'₁ w'₂ hh hne hpair
    have h1 := h₁.1 h w'₁ w'₂ hh hne hpair
    have h2 := h₂.1 h w'₁ w'₂ hh hne hpair
    simp only [PauliOp.xVec_mul, PauliOp.zVec_mul, Pi.add_apply, h1.1, h1.2, h2.1, h2.2, and_self]
  · intro ν hsp
    rcases (D.isSpider_iff ν).mp hsp with hZ | hX
    · rcases h₁.2 ν hsp with h1no | h1full <;> rcases h₂.2 ν hsp with h2no | h2full
      · left; intro e he
        have a := h1no e he; have b := h2no e he
        rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero, not_not] at a b
        rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero, PauliOp.xVec_mul, Pi.add_apply, a, b]
        simp
      · right; intro e he
        have a := h1no e he; have b := h2full e he
        rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero, not_not] at a
        rw [D.hasOppSupport_Z hZ, hasXSupport_iff_eq_one] at b
        rw [D.hasOppSupport_Z hZ, hasXSupport_iff_eq_one, PauliOp.xVec_mul, Pi.add_apply, a, b,
          zero_add]
      · right; intro e he
        have a := h1full e he; have b := h2no e he
        rw [D.hasOppSupport_Z hZ, hasXSupport_iff_eq_one] at a
        rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero, not_not] at b
        rw [D.hasOppSupport_Z hZ, hasXSupport_iff_eq_one, PauliOp.xVec_mul, Pi.add_apply, a, b,
          add_zero]
      · left; intro e he
        have a := h1full e he; have b := h2full e he
        rw [D.hasOppSupport_Z hZ, hasXSupport_iff_eq_one] at a b
        rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero, PauliOp.xVec_mul, Pi.add_apply, a, b,
          zmod2_add_self]
        simp
    · rcases h₁.2 ν hsp with h1no | h1full <;> rcases h₂.2 ν hsp with h2no | h2full
      · left; intro e he
        have a := h1no e he; have b := h2no e he
        rw [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero, not_not] at a b
        rw [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero, PauliOp.zVec_mul, Pi.add_apply, a, b]
        simp
      · right; intro e he
        have a := h1no e he; have b := h2full e he
        rw [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero, not_not] at a
        rw [D.hasOppSupport_X hX, hasZSupport_iff_eq_one] at b
        rw [D.hasOppSupport_X hX, hasZSupport_iff_eq_one, PauliOp.zVec_mul, Pi.add_apply, a, b,
          zero_add]
      · right; intro e he
        have a := h1full e he; have b := h2no e he
        rw [D.hasOppSupport_X hX, hasZSupport_iff_eq_one] at a
        rw [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero, not_not] at b
        rw [D.hasOppSupport_X hX, hasZSupport_iff_eq_one, PauliOp.zVec_mul, Pi.add_apply, a, b,
          add_zero]
      · left; intro e he
        have a := h1full e he; have b := h2full e he
        rw [D.hasOppSupport_X hX, hasZSupport_iff_eq_one] at a b
        rw [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero, PauliOp.zVec_mul, Pi.add_apply, a, b,
          zmod2_add_self]
        simp

/-! ### 2. Combinatorial defect and parity characterizations for semiwebs -/

/-- `H`-gates never have defects under a Pauli semiweb. -/
theorem not_hasDefect_H_of_semiweb {D : ZXDiagram.{u} n m} {w : PauliOp D.Wire}
    (hsw : D.IsPauliSemiweb w) {h : D.Node} (hh : D.IsHGate h) : ¬ D.HasDefect w h := by
  obtain ⟨c, α, hc, heq⟩ := hsw h
  rw [D.twistedLocalState_H hh] at heq
  rw [D.hasDefect_iff, not_not]
  exact (D.isNodeEigenstate_iff_exists_ne_zero h w).mpr ⟨c, hc, heq⟩

/-- Nodes with no adjacent wires never have defects. -/
theorem not_hasDefect_of_adjWires_empty {D : ZXDiagram.{u} n m} {w : PauliOp D.Wire}
    {ν : D.Node} (hempty : D.adjWires ν = ∅) : ¬ D.HasDefect w ν := by
  rw [D.hasDefect_iff, not_not, D.isNodeEigenstate_iff]
  refine ⟨1, .inl rfl, ?_⟩
  have h1 : D.restrictToNode ν w = 1 := by
    ext e
    · rw [restrictToNode_phase, PauliOp.phase_one]
      exact Finset.sum_eq_zero fun q _ ↦
        (Finset.notMem_empty q.1 (Finset.mem_of_subset hempty.subset q.2)).elim
    · exact (Finset.notMem_empty e.1 (Finset.mem_of_subset hempty.subset e.2)).elim
    · exact (Finset.notMem_empty e.1 (Finset.mem_of_subset hempty.subset e.2)).elim
  rw [h1, PauliOp.toMatrix_one, Matrix.one_mulVec, one_smul]

/-- Every `π`-defect is a defect. -/
theorem HasPiDefect.hasDefect {D : ZXDiagram.{u} n m} {w : PauliOp D.Wire} {ν : D.Node}
    (hpi : D.HasPiDefect w ν) : D.HasDefect w ν := by
  obtain ⟨hsp, hne, c, hc, heq⟩ := hpi
  rw [D.hasDefect_iff]
  intro heig
  obtain ⟨σ, hσ, hσeq⟩ := (D.isNodeEigenstate_iff ν w).mp heig
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hprop : ∃ μ : ℂ, μ ≠ 0 ∧ D.twistedLocalState ν Real.pi = μ • D.twistedLocalState ν 0 := by
    refine ⟨c⁻¹ * σ, mul_ne_zero (inv_ne_zero hc) hσ_ne, ?_⟩
    rw [mul_smul, D.twistedLocalState_zero ν, ← hσeq, heq, inv_smul_smul₀ hc]
  have hexp := (D.twistedLocalState_prop_iff_exp_eq_one hsp hne Real.pi 0).mp hprop
  rw [sub_zero, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I] at hexp
  norm_num at hexp

/-- Combinatorial characterization of `HasDefect` at a spider `ν` of a Pauli semiweb `w`:
a defect occurs iff `ν` has `≥ 1` leg and either **parity** or **Clifford** fails at `ν`. -/
theorem hasDefect_iff_of_semiweb {D : ZXDiagram.{u} n m} {w : PauliOp D.Wire}
    (hsw : D.IsPauliSemiweb w) {ν : D.Node} (hsp : D.IsSpider ν) :
    D.HasDefect w ν ↔
      (D.adjWires ν).Nonempty ∧
        (¬ D.CondParityAt ν w ∨
          ((∀ e ∈ D.adjWires ν, D.hasOppSupport ν w e) ∧ ¬ IsCliffordPhase (D.phase ν))) := by
  have hAON := (D.condAllOrNothing_iff w).mp ((D.isPauliSemiweb_iff_conds w).mp hsw).2 ν hsp
  constructor
  · intro hdef
    have hne : (D.adjWires ν).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      exact D.not_hasDefect_of_adjWires_empty h hdef
    refine ⟨hne, ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨hpar, hclif⟩ := hnot
    apply hdef
    rw [D.isNodeEigenstate_iff_exists_ne_zero]
    rcases hAON with hnoOpp | hfullOpp
    · have hev : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card := by
        by_cases hodd : IsOddHalfPiMultiple (D.phase ν)
        · exact ((D.condParityAt_iff ν w).mp hpar).1 hodd |>.mpr hnoOpp
        · exact ((D.condParityAt_iff ν w).mp hpar).2 hodd
      refine ⟨1, one_ne_zero, ?_⟩
      rcases (D.isSpider_iff ν).mp hsp with hZ | hX
      · rw [D.mulVec_localState_Z_of_noOpp hZ hnoOpp, ite_eq_left hev, one_smul]
        exact D.twistedLocalState_zero ν
      · rw [D.mulVec_localState_X_of_noOpp hX hnoOpp, ite_eq_left hev, one_smul]
        exact D.twistedLocalState_zero ν
    · have hcl : IsCliffordPhase (D.phase ν) := hclif hfullOpp
      rcases (isCliffordPhase_iff _).mp hcl with hpi | hodd
      · have hnotOdd : ¬ IsOddHalfPiMultiple (D.phase ν) :=
          fun h ↦ not_isPiMultiple_and_isOddHalfPiMultiple _ ⟨hpi, h⟩
        have hev : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card :=
          ((D.condParityAt_iff ν w).mp hpar).2 hnotOdd
        have hexp1 : Complex.exp (Complex.I * (((0 - 2 * D.phase ν) - 0 : ℝ) : ℂ)) = 1 := by
          have h2 := (exp_I_two_mul_eq_one_iff _).mpr hpi
          have hinv : Complex.exp (Complex.I * ((2 * D.phase ν : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (((0 - 2 * D.phase ν) - 0 : ℝ) : ℂ)) = 1 := by
            rw [← Complex.exp_add]; convert Complex.exp_zero; push_cast; ring
          rw [h2, one_mul] at hinv; exact hinv
        obtain ⟨μ, hμ, htw⟩ := (D.twistedLocalState_prop_iff_exp_eq_one hsp hne _ 0).mpr hexp1
        rcases (D.isSpider_iff ν).mp hsp with hZ | hX
        · obtain ⟨c, hc, hmul⟩ := D.mulVec_localState_Z_of_fullOpp hZ hfullOpp
          refine ⟨c * μ, mul_ne_zero hc hμ, ?_⟩
          rw [hmul, ite_eq_left hev, htw, smul_smul, D.twistedLocalState_zero ν]
        · obtain ⟨c, hc, hmul⟩ := D.mulVec_localState_X_of_fullOpp hX hfullOpp
          refine ⟨c * μ, mul_ne_zero hc hμ, ?_⟩
          rw [hmul, ite_eq_left hev, htw, smul_smul, D.twistedLocalState_zero ν]
      · have hnotNoOpp : ¬ ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e := by
          obtain ⟨e, he⟩ := hne; intro h; exact h e he (hfullOpp e he)
        have hnotEv : ¬ Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card :=
          fun hev ↦ hnotNoOpp (((D.condParityAt_iff ν w).mp hpar).1 hodd |>.mp hev)
        have hexp1 : Complex.exp (Complex.I * (((Real.pi - 2 * D.phase ν) - 0 : ℝ) : ℂ)) = 1 := by
          have h2 := (exp_I_two_mul_eq_neg_one_iff _).mpr hodd
          have hprod : Complex.exp (Complex.I * ((2 * D.phase ν : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (((Real.pi - 2 * D.phase ν) - 0 : ℝ) : ℂ)) = -1 := by
            rw [← Complex.exp_add]
            have h : Complex.I * ((2 * D.phase ν : ℝ) : ℂ) +
                Complex.I * (((Real.pi - 2 * D.phase ν) - 0 : ℝ) : ℂ) =
                (Real.pi : ℂ) * Complex.I := by push_cast; ring
            rw [h, Complex.exp_pi_mul_I]
          rw [h2] at hprod; linear_combination -hprod
        obtain ⟨μ, hμ, htw⟩ := (D.twistedLocalState_prop_iff_exp_eq_one hsp hne _ 0).mpr hexp1
        rcases (D.isSpider_iff ν).mp hsp with hZ | hX
        · obtain ⟨c, hc, hmul⟩ := D.mulVec_localState_Z_of_fullOpp hZ hfullOpp
          refine ⟨c * μ, mul_ne_zero hc hμ, ?_⟩
          rw [hmul, ite_eq_right_iff.mpr (fun h ↦ (hnotEv h).elim), htw, smul_smul,
            D.twistedLocalState_zero ν]
        · obtain ⟨c, hc, hmul⟩ := D.mulVec_localState_X_of_fullOpp hX hfullOpp
          refine ⟨c * μ, mul_ne_zero hc hμ, ?_⟩
          rw [hmul, ite_eq_right_iff.mpr (fun h ↦ (hnotEv h).elim), htw, smul_smul,
            D.twistedLocalState_zero ν]
  · rintro ⟨hne, hfail⟩ heig
    obtain ⟨σ, hσ, heq⟩ := (D.isNodeEigenstate_iff ν w).mp heig
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have heq0 : (D.restrictToNode ν w).toMatrix *ᵥ D.localState ν =
        σ • D.twistedLocalState ν 0 := by rwa [D.twistedLocalState_zero ν]
    rcases hAON with hnoOpp | hfullOpp
    · have htw : ∃ c : ℂ, c ≠ 0 ∧ D.twistedLocalState ν
          (if Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card then 0 else Real.pi) =
          c • D.twistedLocalState ν 0 := by
        rcases (D.isSpider_iff ν).mp hsp with hZ | hX
        · exact ⟨σ, hσ_ne, (D.mulVec_localState_Z_of_noOpp hZ hnoOpp).symm.trans heq0⟩
        · exact ⟨σ, hσ_ne, (D.mulVec_localState_X_of_noOpp hX hnoOpp).symm.trans heq0⟩
      have hexp := (D.twistedLocalState_prop_iff_exp_eq_one hsp hne _ 0).mp htw
      have hev : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card := by
        by_contra hodd
        simp only [hodd, ↓reduceIte, sub_zero] at hexp
        rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I] at hexp
        norm_num at hexp
      rcases hfail with hnotPar | ⟨hfull, _⟩
      · exact hnotPar ((D.condParityAt_iff ν w).mpr
          ⟨fun _ ↦ ⟨fun _ ↦ hnoOpp, fun _ ↦ hev⟩, fun _ ↦ hev⟩)
      · obtain ⟨e, he⟩ := hne; exact hnoOpp e he (hfull e he)
    · have htw : ∃ c : ℂ, c ≠ 0 ∧ D.twistedLocalState ν
          ((if Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card then 0 else Real.pi) -
            2 * D.phase ν) = c • D.twistedLocalState ν 0 := by
        rcases (D.isSpider_iff ν).mp hsp with hZ | hX
        · obtain ⟨μ, hμ, hmul⟩ := D.mulVec_localState_Z_of_fullOpp hZ hfullOpp
          exact ⟨μ⁻¹ * σ, mul_ne_zero (inv_ne_zero hμ) hσ_ne, by
            rw [mul_smul, ← heq0, hmul, inv_smul_smul₀ hμ]⟩
        · obtain ⟨μ, hμ, hmul⟩ := D.mulVec_localState_X_of_fullOpp hX hfullOpp
          exact ⟨μ⁻¹ * σ, mul_ne_zero (inv_ne_zero hμ) hσ_ne, by
            rw [mul_smul, ← heq0, hmul, inv_smul_smul₀ hμ]⟩
      have hexp := (D.twistedLocalState_prop_iff_exp_eq_one hsp hne _ 0).mp htw
      have hnotNoOpp : ¬ ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e := by
        obtain ⟨e, he⟩ := hne; intro h; exact h e he (hfullOpp e he)
      by_cases hpar : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card
      · simp only [hpar, ↓reduceIte, zero_sub, sub_zero] at hexp
        have hpi : IsPiMultiple (D.phase ν) := by
          rw [← exp_I_two_mul_eq_one_iff]
          have hinv : Complex.exp (Complex.I * ((2 * D.phase ν : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((-(2 * D.phase ν) : ℝ) : ℂ)) = 1 := by
            rw [← Complex.exp_add]; simp
          rw [hexp, mul_one] at hinv; exact hinv
        rcases hfail with hnotPar | ⟨_, hnotClif⟩
        · apply hnotPar; rw [D.condParityAt_iff]
          exact ⟨fun h ↦ (not_isPiMultiple_and_isOddHalfPiMultiple _ ⟨hpi, h⟩).elim, fun _ ↦ hpar⟩
        · exact hnotClif ((isCliffordPhase_iff _).mpr (.inl hpi))
      · simp only [hpar, ↓reduceIte, sub_zero] at hexp
        have hodd : IsOddHalfPiMultiple (D.phase ν) := by
          rw [← exp_I_two_mul_eq_neg_one_iff]
          have hprod : Complex.exp (Complex.I * ((2 * D.phase ν : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((Real.pi - 2 * D.phase ν : ℝ) : ℂ)) = -1 := by
            rw [← Complex.exp_add]
            have h : Complex.I * ((2 * D.phase ν : ℝ) : ℂ) +
                Complex.I * ((Real.pi - 2 * D.phase ν : ℝ) : ℂ) =
                (Real.pi : ℂ) * Complex.I := by push_cast; ring
            rw [h, Complex.exp_pi_mul_I]
          rw [hexp, mul_one] at hprod; exact hprod
        rcases hfail with hnotPar | ⟨_, hnotClif⟩
        · apply hnotPar; rw [D.condParityAt_iff]
          exact ⟨fun _ ↦ ⟨fun h ↦ (hpar h).elim, fun h ↦ (hnotNoOpp h).elim⟩,
            fun h ↦ (h hodd).elim⟩
        · exact hnotClif ((isCliffordPhase_iff _).mpr (.inr hodd))

/-- Combinatorial characterization of `HasPiDefect` for a Pauli semiweb `w` at a spider `ν`. -/
theorem hasPiDefect_iff_of_semiweb {D : ZXDiagram.{u} n m} {w : PauliOp D.Wire}
    (hsw : D.IsPauliSemiweb w) {ν : D.Node} (hsp : D.IsSpider ν) :
    D.HasPiDefect w ν ↔
      (D.adjWires ν).Nonempty ∧ ¬ D.CondParityAt ν w ∧
        (IsCliffordPhase (D.phase ν) ∨ ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e) := by
  have hAON := (D.condAllOrNothing_iff w).mp ((D.isPauliSemiweb_iff_conds w).mp hsw).2 ν hsp
  constructor
  · rintro ⟨_, hne, c, hc, heq⟩
    have hnotNoOpp_of_full : (∀ e ∈ D.adjWires ν, D.hasOppSupport ν w e) →
        ¬ ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e := by
      obtain ⟨e, he⟩ := hne; intro hfull hno; exact hno e he (hfull e he)
    rcases hAON with hnoOpp | hfullOpp
    · have htw : ∃ μ : ℂ, μ ≠ 0 ∧ D.twistedLocalState ν
          (if Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card then 0 else Real.pi) =
          μ • D.twistedLocalState ν Real.pi := by
        rcases (D.isSpider_iff ν).mp hsp with hZ | hX
        · exact ⟨c, hc, (D.mulVec_localState_Z_of_noOpp hZ hnoOpp).symm.trans heq⟩
        · exact ⟨c, hc, (D.mulVec_localState_X_of_noOpp hX hnoOpp).symm.trans heq⟩
      have hexp := (D.twistedLocalState_prop_iff_exp_eq_one hsp hne _ Real.pi).mp htw
      have hnotEv : ¬ Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card := by
        intro hev
        simp only [hev, ↓reduceIte, zero_sub] at hexp
        have h : Complex.I * ((-Real.pi : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
          push_cast; ring
        rw [h, Complex.exp_neg, Complex.exp_pi_mul_I] at hexp
        norm_num at hexp
      refine ⟨hne, fun hpar ↦ ?_, .inr hnoOpp⟩
      by_cases hodd : IsOddHalfPiMultiple (D.phase ν)
      · exact hnotEv (((D.condParityAt_iff ν w).mp hpar).1 hodd |>.mpr hnoOpp)
      · exact hnotEv (((D.condParityAt_iff ν w).mp hpar).2 hodd)
    · have htw : ∃ μ : ℂ, μ ≠ 0 ∧ D.twistedLocalState ν
          ((if Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card then 0 else Real.pi) -
            2 * D.phase ν) = μ • D.twistedLocalState ν Real.pi := by
        rcases (D.isSpider_iff ν).mp hsp with hZ | hX
        · obtain ⟨γ, hγ, hmul⟩ := D.mulVec_localState_Z_of_fullOpp hZ hfullOpp
          exact ⟨γ⁻¹ * c, mul_ne_zero (inv_ne_zero hγ) hc, by
            rw [mul_smul, ← heq, hmul, inv_smul_smul₀ hγ]⟩
        · obtain ⟨γ, hγ, hmul⟩ := D.mulVec_localState_X_of_fullOpp hX hfullOpp
          exact ⟨γ⁻¹ * c, mul_ne_zero (inv_ne_zero hγ) hc, by
            rw [mul_smul, ← heq, hmul, inv_smul_smul₀ hγ]⟩
      have hexp := (D.twistedLocalState_prop_iff_exp_eq_one hsp hne _ Real.pi).mp htw
      by_cases hpar : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card
      · simp only [hpar, ↓reduceIte, zero_sub] at hexp
        have hodd : IsOddHalfPiMultiple (D.phase ν) := by
          rw [← exp_I_two_mul_eq_neg_one_iff]
          have hprod : Complex.exp (Complex.I * ((2 * D.phase ν : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((-(2 * D.phase ν) - Real.pi : ℝ) : ℂ)) = -1 := by
            rw [← Complex.exp_add]
            have h : Complex.I * ((2 * D.phase ν : ℝ) : ℂ) +
                Complex.I * ((-(2 * D.phase ν) - Real.pi : ℝ) : ℂ) =
                -((Real.pi : ℂ) * Complex.I) := by push_cast; ring
            rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
          rw [hexp, mul_one] at hprod; exact hprod
        refine ⟨hne, fun hcpar ↦ hnotNoOpp_of_full hfullOpp
          (((D.condParityAt_iff ν w).mp hcpar).1 hodd |>.mp hpar),
          .inl ((isCliffordPhase_iff _).mpr (.inr hodd))⟩
      · simp only [hpar, ↓reduceIte] at hexp
        have hpi : IsPiMultiple (D.phase ν) := by
          rw [← exp_I_two_mul_eq_one_iff]
          have hinv : Complex.exp (Complex.I * ((2 * D.phase ν : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((Real.pi - 2 * D.phase ν - Real.pi : ℝ) : ℂ)) = 1 := by
            rw [← Complex.exp_add]; convert Complex.exp_zero; push_cast; ring
          rw [hexp, mul_one] at hinv; exact hinv
        have hnotOdd : ¬ IsOddHalfPiMultiple (D.phase ν) :=
          fun h ↦ not_isPiMultiple_and_isOddHalfPiMultiple _ ⟨hpi, h⟩
        refine ⟨hne, fun hcpar ↦ hpar (((D.condParityAt_iff ν w).mp hcpar).2 hnotOdd),
          .inl ((isCliffordPhase_iff _).mpr (.inl hpi))⟩
  · rintro ⟨hne, hnotPar, hcl_or_no⟩
    refine ⟨hsp, hne, ?_⟩
    rcases hAON with hnoOpp | hfullOpp
    · have hnotEv : ¬ Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card := by
        intro hev
        apply hnotPar; rw [D.condParityAt_iff]
        exact ⟨fun _ ↦ ⟨fun _ ↦ hnoOpp, fun _ ↦ hev⟩, fun _ ↦ hev⟩
      refine ⟨1, one_ne_zero, ?_⟩
      rcases (D.isSpider_iff ν).mp hsp with hZ | hX
      · rw [D.mulVec_localState_Z_of_noOpp hZ hnoOpp,
          ite_eq_right_iff.mpr (fun h ↦ (hnotEv h).elim), one_smul]
      · rw [D.mulVec_localState_X_of_noOpp hX hnoOpp,
          ite_eq_right_iff.mpr (fun h ↦ (hnotEv h).elim), one_smul]
    · have hcl : IsCliffordPhase (D.phase ν) :=
        hcl_or_no.resolve_right fun hno ↦ by
          obtain ⟨e, he⟩ := hne; exact hno e he (hfullOpp e he)
      rcases (isCliffordPhase_iff _).mp hcl with hpi | hodd
      · have hnotOdd : ¬ IsOddHalfPiMultiple (D.phase ν) :=
          fun h ↦ not_isPiMultiple_and_isOddHalfPiMultiple _ ⟨hpi, h⟩
        have hnotEv : ¬ Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card := by
          intro hev; apply hnotPar; rw [D.condParityAt_iff]
          exact ⟨fun h ↦ (hnotOdd h).elim, fun _ ↦ hev⟩
        have hexp1 :
            Complex.exp (Complex.I * (((Real.pi - 2 * D.phase ν) - Real.pi : ℝ) : ℂ)) = 1 := by
          have h2 := (exp_I_two_mul_eq_one_iff _).mpr hpi
          have hinv : Complex.exp (Complex.I * ((2 * D.phase ν : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (((Real.pi - 2 * D.phase ν) - Real.pi : ℝ) : ℂ)) = 1 := by
            rw [← Complex.exp_add]; convert Complex.exp_zero; push_cast; ring
          rw [h2, one_mul] at hinv; exact hinv
        obtain ⟨μ, hμ, htw⟩ := (D.twistedLocalState_prop_iff_exp_eq_one hsp hne _ Real.pi).mpr hexp1
        rcases (D.isSpider_iff ν).mp hsp with hZ | hX
        · obtain ⟨c, hc, hmul⟩ := D.mulVec_localState_Z_of_fullOpp hZ hfullOpp
          refine ⟨c * μ, mul_ne_zero hc hμ, ?_⟩
          rw [hmul, ite_eq_right_iff.mpr (fun h ↦ (hnotEv h).elim), htw, smul_smul]
        · obtain ⟨c, hc, hmul⟩ := D.mulVec_localState_X_of_fullOpp hX hfullOpp
          refine ⟨c * μ, mul_ne_zero hc hμ, ?_⟩
          rw [hmul, ite_eq_right_iff.mpr (fun h ↦ (hnotEv h).elim), htw, smul_smul]
      · have hev : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card := by
          by_contra hnotEv
          apply hnotPar; rw [D.condParityAt_iff]
          have hnotNo : ¬ ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e := by
            obtain ⟨e, he⟩ := hne; intro h; exact h e he (hfullOpp e he)
          exact ⟨fun _ ↦ ⟨fun h ↦ (hnotEv h).elim, fun h ↦ (hnotNo h).elim⟩,
            fun h ↦ (h hodd).elim⟩
        have hexp1 : Complex.exp (Complex.I * (((0 - 2 * D.phase ν) - Real.pi : ℝ) : ℂ)) = 1 := by
          have h2 := (exp_I_two_mul_eq_neg_one_iff _).mpr hodd
          have hprod : Complex.exp (Complex.I * ((2 * D.phase ν : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (((0 - 2 * D.phase ν) - Real.pi : ℝ) : ℂ)) = -1 := by
            rw [← Complex.exp_add]
            have h : Complex.I * ((2 * D.phase ν : ℝ) : ℂ) +
                Complex.I * (((0 - 2 * D.phase ν) - Real.pi : ℝ) : ℂ) =
                -((Real.pi : ℂ) * Complex.I) := by push_cast; ring
            rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
          rw [h2] at hprod; linear_combination -hprod
        obtain ⟨μ, hμ, htw⟩ := (D.twistedLocalState_prop_iff_exp_eq_one hsp hne _ Real.pi).mpr hexp1
        rcases (D.isSpider_iff ν).mp hsp with hZ | hX
        · obtain ⟨c, hc, hmul⟩ := D.mulVec_localState_Z_of_fullOpp hZ hfullOpp
          refine ⟨c * μ, mul_ne_zero hc hμ, ?_⟩
          rw [hmul, ite_eq_left hev, htw, smul_smul]
        · obtain ⟨c, hc, hmul⟩ := D.mulVec_localState_X_of_fullOpp hX hfullOpp
          refine ⟨c * μ, mul_ne_zero hc hμ, ?_⟩
          rw [hmul, ite_eq_left hev, htw, smul_smul]

/-- For a Clifford spider `ν` under a semiweb `w`, `HasPiDefect w ν ↔ HasDefect w ν`. -/
theorem hasPiDefect_iff_hasDefect_of_clifford {D : ZXDiagram.{u} n m} {w : PauliOp D.Wire}
    (hsw : D.IsPauliSemiweb w) {ν : D.Node} (hsp : D.IsSpider ν)
    (hcl : IsCliffordPhase (D.phase ν)) :
    D.HasPiDefect w ν ↔ D.HasDefect w ν := by
  rw [D.hasPiDefect_iff_of_semiweb hsw hsp, D.hasDefect_iff_of_semiweb hsw hsp]
  simp [hcl]

/-- The `ZMod 2`-valued parity violation bit at spider `ν`: equals `0` iff `D.CondParityAt ν w`
holds (for any Pauli semiweb `w`), and is additive under semiweb products. -/
noncomputable def parityBit (D : ZXDiagram.{u} n m) (ν : D.Node) (w : PauliOp D.Wire) : ZMod 2 := by
  classical
  exact match D.nodeType ν with
    | .Z => (∑ e ∈ D.adjWires ν, w.zVec e) +
        if IsOddHalfPiMultiple (D.phase ν) ∧ ∃ e ∈ D.adjWires ν, w.xVec e = 1 then 1 else 0
    | .X => (∑ e ∈ D.adjWires ν, w.xVec e) +
        if IsOddHalfPiMultiple (D.phase ν) ∧ ∃ e ∈ D.adjWires ν, w.zVec e = 1 then 1 else 0
    | .H => 0

/-- For any Pauli semiweb `w` and spider `ν`, `CondParityAt ν w` holds iff `D.parityBit ν w = 0`. -/
theorem condParityAt_iff_parityBit_eq_zero {D : ZXDiagram.{u} n m} {w : PauliOp D.Wire}
    (hsw : D.IsPauliSemiweb w) {ν : D.Node} (hsp : D.IsSpider ν) :
    D.CondParityAt ν w ↔ D.parityBit ν w = 0 := by
  classical
  have hAON := (D.condAllOrNothing_iff w).mp ((D.isPauliSemiweb_iff_conds w).mp hsw).2 ν hsp
  rw [D.condParityAt_iff]
  rcases (D.isSpider_iff ν).mp hsp with hZ | hX
  · have heven : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card ↔
        (∑ e ∈ D.adjWires ν, w.zVec e) = 0 := by
      have hf : (D.adjWires ν).filter (D.hasSameSupport ν w) =
          (D.adjWires ν).filter (fun e ↦ w.zVec e ≠ 0) := by
        ext e; simp [D.hasSameSupport_Z hZ, hasZSupport_iff_ne_zero]
      rw [hf, card_filter_ne_zero_even_iff]
    simp only [parityBit, hZ, heven]
    by_cases hodd : IsOddHalfPiMultiple (D.phase ν)
    · rcases hAON with hno | hfull
      · have hno' : ¬ ∃ e ∈ D.adjWires ν, w.xVec e = 1 := by
          rintro ⟨e, he, hx1⟩
          have := hno e he
          rw [D.hasOppSupport_Z hZ, hasXSupport_iff_eq_one] at this; exact this hx1
        simp only [hodd, eq_true hno, eq_false hno', and_false, ↓reduceIte, add_zero, iff_true,
          not_true_eq_false, false_implies, and_true, true_implies]
      · by_cases hne : (D.adjWires ν).Nonempty
        · obtain ⟨e₀, he₀⟩ := hne
          have hx1 : ∃ e ∈ D.adjWires ν, w.xVec e = 1 :=
            ⟨e₀, he₀, (hasXSupport_iff_eq_one w e₀).mp
              ((D.hasOppSupport_Z hZ w e₀).mp (hfull e₀ he₀))⟩
          have hnotNo : ¬ ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e :=
            fun h ↦ h e₀ he₀ (hfull e₀ he₀)
          simp only [hodd, hx1, and_self, ↓reduceIte, hnotNo, iff_false, not_true_eq_false,
            false_implies, and_true, true_implies]
          rcases zmod2_cases (∑ e ∈ D.adjWires ν, w.zVec e) with h0 | h0 <;> rw [h0] <;> decide
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          simp [hne, hodd]
    · simp [hodd]
  · have heven : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card ↔
        (∑ e ∈ D.adjWires ν, w.xVec e) = 0 := by
      have hf : (D.adjWires ν).filter (D.hasSameSupport ν w) =
          (D.adjWires ν).filter (fun e ↦ w.xVec e ≠ 0) := by
        ext e; simp [D.hasSameSupport_X hX, hasXSupport_iff_ne_zero]
      rw [hf, card_filter_ne_zero_even_iff]
    simp only [parityBit, hX, heven]
    by_cases hodd : IsOddHalfPiMultiple (D.phase ν)
    · rcases hAON with hno | hfull
      · have hno' : ¬ ∃ e ∈ D.adjWires ν, w.zVec e = 1 := by
          rintro ⟨e, he, hz1⟩
          have := hno e he
          rw [D.hasOppSupport_X hX, hasZSupport_iff_eq_one] at this; exact this hz1
        simp only [hodd, eq_true hno, eq_false hno', and_false, ↓reduceIte, add_zero, iff_true,
          not_true_eq_false, false_implies, and_true, true_implies]
      · by_cases hne : (D.adjWires ν).Nonempty
        · obtain ⟨e₀, he₀⟩ := hne
          have hz1 : ∃ e ∈ D.adjWires ν, w.zVec e = 1 :=
            ⟨e₀, he₀, (hasZSupport_iff_eq_one w e₀).mp
              ((D.hasOppSupport_X hX w e₀).mp (hfull e₀ he₀))⟩
          have hnotNo : ¬ ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e :=
            fun h ↦ h e₀ he₀ (hfull e₀ he₀)
          simp only [hodd, hz1, and_self, ↓reduceIte, hnotNo, iff_false, not_true_eq_false,
            false_implies, and_true, true_implies]
          rcases zmod2_cases (∑ e ∈ D.adjWires ν, w.xVec e) with h0 | h0 <;> rw [h0] <;> decide
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          simp [hne, hodd]
    · simp [hodd]

/-- On Pauli semiwebs, `parityBit ν` is a `ZMod 2`-homomorphism under multiplication. -/
theorem parityBit_mul_of_semiweb {D : ZXDiagram.{u} n m} {w₁ w₂ : PauliOp D.Wire}
    (h₁ : D.IsPauliSemiweb w₁) (h₂ : D.IsPauliSemiweb w₂) {ν : D.Node} (hsp : D.IsSpider ν) :
    D.parityBit ν (w₁ * w₂) = D.parityBit ν w₁ + D.parityBit ν w₂ := by
  classical
  have hA1 := (D.condAllOrNothing_iff w₁).mp ((D.isPauliSemiweb_iff_conds w₁).mp h₁).2 ν hsp
  have hA2 := (D.condAllOrNothing_iff w₂).mp ((D.isPauliSemiweb_iff_conds w₂).mp h₂).2 ν hsp
  rcases (D.isSpider_iff ν).mp hsp with hZ | hX
  · simp only [parityBit, hZ, PauliOp.zVec_mul, PauliOp.xVec_mul, Pi.add_apply,
      Finset.sum_add_distrib]
    suffices h : (if IsOddHalfPiMultiple (D.phase ν) ∧
          ∃ e ∈ D.adjWires ν, w₁.xVec e + w₂.xVec e = 1 then (1 : ZMod 2) else 0) =
        (if IsOddHalfPiMultiple (D.phase ν) ∧ ∃ e ∈ D.adjWires ν, w₁.xVec e = 1 then 1 else 0) +
        (if IsOddHalfPiMultiple (D.phase ν) ∧ ∃ e ∈ D.adjWires ν, w₂.xVec e = 1 then 1 else 0) by
      rw [h]; ring
    by_cases hodd : IsOddHalfPiMultiple (D.phase ν)
    · by_cases hne : (D.adjWires ν).Nonempty
      · obtain ⟨e₀, he₀⟩ := hne
        have h1_iff : (∃ e ∈ D.adjWires ν, w₁.xVec e = 1) ↔ w₁.xVec e₀ = 1 := by
          rcases hA1 with hno | hfull
          · have h0 : ∀ e ∈ D.adjWires ν, w₁.xVec e ≠ 1 := fun e he hx ↦
              hno e he ((D.hasOppSupport_Z hZ w₁ e).mpr ((hasXSupport_iff_eq_one w₁ e).mpr hx))
            exact ⟨fun ⟨e, he, hx⟩ ↦ (h0 e he hx).elim, fun hx ↦ (h0 e₀ he₀ hx).elim⟩
          · have h1' : ∀ e ∈ D.adjWires ν, w₁.xVec e = 1 := fun e he ↦
              (hasXSupport_iff_eq_one w₁ e).mp ((D.hasOppSupport_Z hZ w₁ e).mp (hfull e he))
            exact ⟨fun _ ↦ h1' e₀ he₀, fun _ ↦ ⟨e₀, he₀, h1' e₀ he₀⟩⟩
        have h2_iff : (∃ e ∈ D.adjWires ν, w₂.xVec e = 1) ↔ w₂.xVec e₀ = 1 := by
          rcases hA2 with hno | hfull
          · have h0 : ∀ e ∈ D.adjWires ν, w₂.xVec e ≠ 1 := fun e he hx ↦
              hno e he ((D.hasOppSupport_Z hZ w₂ e).mpr ((hasXSupport_iff_eq_one w₂ e).mpr hx))
            exact ⟨fun ⟨e, he, hx⟩ ↦ (h0 e he hx).elim, fun hx ↦ (h0 e₀ he₀ hx).elim⟩
          · have h1' : ∀ e ∈ D.adjWires ν, w₂.xVec e = 1 := fun e he ↦
              (hasXSupport_iff_eq_one w₂ e).mp ((D.hasOppSupport_Z hZ w₂ e).mp (hfull e he))
            exact ⟨fun _ ↦ h1' e₀ he₀, fun _ ↦ ⟨e₀, he₀, h1' e₀ he₀⟩⟩
        have h12_iff : (∃ e ∈ D.adjWires ν, w₁.xVec e + w₂.xVec e = 1) ↔
            w₁.xVec e₀ + w₂.xVec e₀ = 1 := by
          have hA12 := (D.condAllOrNothing_iff (w₁ * w₂)).mp
            ((D.isPauliSemiweb_iff_conds _).mp (h₁.mul h₂)).2 ν hsp
          rcases hA12 with hno | hfull
          · have h0 : ∀ e ∈ D.adjWires ν, w₁.xVec e + w₂.xVec e ≠ 1 := fun e he hx ↦
              hno e he ((D.hasOppSupport_Z hZ (w₁ * w₂) e).mpr
                ((hasXSupport_iff_eq_one (w₁ * w₂) e).mpr hx))
            exact ⟨fun ⟨e, he, hx⟩ ↦ (h0 e he hx).elim, fun hx ↦ (h0 e₀ he₀ hx).elim⟩
          · have h1' : ∀ e ∈ D.adjWires ν, w₁.xVec e + w₂.xVec e = 1 := fun e he ↦
              (hasXSupport_iff_eq_one (w₁ * w₂) e).mp
                ((D.hasOppSupport_Z hZ (w₁ * w₂) e).mp (hfull e he))
            exact ⟨fun _ ↦ h1' e₀ he₀, fun _ ↦ ⟨e₀, he₀, h1' e₀ he₀⟩⟩
        simp only [hodd, true_and, h1_iff, h2_iff, h12_iff]
        rcases zmod2_cases (w₁.xVec e₀) with ha | ha <;>
          rcases zmod2_cases (w₂.xVec e₀) with hb | hb <;> rw [ha, hb] <;> decide
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
    · simp [hodd]
  · simp only [parityBit, hX, PauliOp.zVec_mul, PauliOp.xVec_mul, Pi.add_apply,
      Finset.sum_add_distrib]
    suffices h : (if IsOddHalfPiMultiple (D.phase ν) ∧
          ∃ e ∈ D.adjWires ν, w₁.zVec e + w₂.zVec e = 1 then (1 : ZMod 2) else 0) =
        (if IsOddHalfPiMultiple (D.phase ν) ∧ ∃ e ∈ D.adjWires ν, w₁.zVec e = 1 then 1 else 0) +
        (if IsOddHalfPiMultiple (D.phase ν) ∧ ∃ e ∈ D.adjWires ν, w₂.zVec e = 1 then 1 else 0) by
      rw [h]; ring
    by_cases hodd : IsOddHalfPiMultiple (D.phase ν)
    · by_cases hne : (D.adjWires ν).Nonempty
      · obtain ⟨e₀, he₀⟩ := hne
        have h1_iff : (∃ e ∈ D.adjWires ν, w₁.zVec e = 1) ↔ w₁.zVec e₀ = 1 := by
          rcases hA1 with hno | hfull
          · have h0 : ∀ e ∈ D.adjWires ν, w₁.zVec e ≠ 1 := fun e he hz ↦
              hno e he ((D.hasOppSupport_X hX w₁ e).mpr ((hasZSupport_iff_eq_one w₁ e).mpr hz))
            exact ⟨fun ⟨e, he, hz⟩ ↦ (h0 e he hz).elim, fun hz ↦ (h0 e₀ he₀ hz).elim⟩
          · have h1' : ∀ e ∈ D.adjWires ν, w₁.zVec e = 1 := fun e he ↦
              (hasZSupport_iff_eq_one w₁ e).mp ((D.hasOppSupport_X hX w₁ e).mp (hfull e he))
            exact ⟨fun _ ↦ h1' e₀ he₀, fun _ ↦ ⟨e₀, he₀, h1' e₀ he₀⟩⟩
        have h2_iff : (∃ e ∈ D.adjWires ν, w₂.zVec e = 1) ↔ w₂.zVec e₀ = 1 := by
          rcases hA2 with hno | hfull
          · have h0 : ∀ e ∈ D.adjWires ν, w₂.zVec e ≠ 1 := fun e he hz ↦
              hno e he ((D.hasOppSupport_X hX w₂ e).mpr ((hasZSupport_iff_eq_one w₂ e).mpr hz))
            exact ⟨fun ⟨e, he, hz⟩ ↦ (h0 e he hz).elim, fun hz ↦ (h0 e₀ he₀ hz).elim⟩
          · have h1' : ∀ e ∈ D.adjWires ν, w₂.zVec e = 1 := fun e he ↦
              (hasZSupport_iff_eq_one w₂ e).mp ((D.hasOppSupport_X hX w₂ e).mp (hfull e he))
            exact ⟨fun _ ↦ h1' e₀ he₀, fun _ ↦ ⟨e₀, he₀, h1' e₀ he₀⟩⟩
        have h12_iff : (∃ e ∈ D.adjWires ν, w₁.zVec e + w₂.zVec e = 1) ↔
            w₁.zVec e₀ + w₂.zVec e₀ = 1 := by
          have hA12 := (D.condAllOrNothing_iff (w₁ * w₂)).mp
            ((D.isPauliSemiweb_iff_conds _).mp (h₁.mul h₂)).2 ν hsp
          rcases hA12 with hno | hfull
          · have h0 : ∀ e ∈ D.adjWires ν, w₁.zVec e + w₂.zVec e ≠ 1 := fun e he hz ↦
              hno e he ((D.hasOppSupport_X hX (w₁ * w₂) e).mpr
                ((hasZSupport_iff_eq_one (w₁ * w₂) e).mpr hz))
            exact ⟨fun ⟨e, he, hz⟩ ↦ (h0 e he hz).elim, fun hz ↦ (h0 e₀ he₀ hz).elim⟩
          · have h1' : ∀ e ∈ D.adjWires ν, w₁.zVec e + w₂.zVec e = 1 := fun e he ↦
              (hasZSupport_iff_eq_one (w₁ * w₂) e).mp
                ((D.hasOppSupport_X hX (w₁ * w₂) e).mp (hfull e he))
            exact ⟨fun _ ↦ h1' e₀ he₀, fun _ ↦ ⟨e₀, he₀, h1' e₀ he₀⟩⟩
        simp only [hodd, true_and, h1_iff, h2_iff, h12_iff]
        rcases zmod2_cases (w₁.zVec e₀) with ha | ha <;>
          rcases zmod2_cases (w₂.zVec e₀) with hb | hb <;> rw [ha, hb] <;> decide
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
    · simp [hodd]

/-! ### 3. Semiweb equivalence classes, basic semiwebs, edge semiwebs, and Theorem 3.6 -/

/-- Support bit of `w` at `(e, b)`: `X`-support when `b = true`, `Z`-support when `b = false`. -/
@[expose] def hasBit {D : ZXDiagram.{u} n m} (w : PauliOp D.Wire) (p : D.Wire × Bool) : Prop :=
  if p.2 then hasXSupport w p.1 else hasZSupport w p.1

instance instDecidableHasBit {D : ZXDiagram.{u} n m} (w : PauliOp D.Wire) (p : D.Wire × Bool) :
    Decidable (hasBit w p) :=
  show Decidable (if p.2 then hasXSupport w p.1 else hasZSupport w p.1) by infer_instance

/-- `hasBit w (e, true)` holds iff `w.xVec e = 1`. -/
theorem hasBit_true_iff {D : ZXDiagram.{u} n m} (w : PauliOp D.Wire) (e : D.Wire) :
    hasBit w (e, true) ↔ w.xVec e = 1 := by
  simp [hasBit, hasXSupport_iff_eq_one]

/-- `hasBit w (e, false)` holds iff `w.zVec e = 1`. -/
theorem hasBit_false_iff {D : ZXDiagram.{u} n m} (w : PauliOp D.Wire) (e : D.Wire) :
    hasBit w (e, false) ↔ w.zVec e = 1 := by
  simp [hasBit, hasZSupport_iff_eq_one]

/-- One-step coupling relation on `D.Wire × Bool` induced by **H** and **all-or-nothing**. -/
def semiwebStep (D : ZXDiagram.{u} n m) (p q : D.Wire × Bool) : Prop :=
  (∃ h : D.Node, D.IsHGate h ∧ p.1 ≠ q.1 ∧ D.adjWires h = {p.1, q.1} ∧ q.2 = !p.2) ∨
  (∃ ν : D.Node, D.nodeType ν = .Z ∧ p.1 ∈ D.adjWires ν ∧ q.1 ∈ D.adjWires ν ∧
    p.2 = true ∧ q.2 = true) ∨
  (∃ ν : D.Node, D.nodeType ν = .X ∧ p.1 ∈ D.adjWires ν ∧ q.1 ∈ D.adjWires ν ∧
    p.2 = false ∧ q.2 = false)

/-- Equivalence relation on `D.Wire × Bool` generated by `semiwebStep`. -/
def semiwebEquiv (D : ZXDiagram.{u} n m) : (D.Wire × Bool) → (D.Wire × Bool) → Prop :=
  Relation.EqvGen D.semiwebStep

/-- `w` is a Pauli semiweb iff `hasBit w` is invariant under `semiwebEquiv`. -/
theorem isPauliSemiweb_iff_semiwebEquiv_invariant (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) :
    D.IsPauliSemiweb w ↔ ∀ p q, D.semiwebEquiv p q → (hasBit w p ↔ hasBit w q) := by
  have hstep_iff : D.IsPauliSemiweb w ↔ ∀ p q, D.semiwebStep p q → (hasBit w p ↔ hasBit w q) := by
    rw [D.isPauliSemiweb_iff_conds, D.condH_iff, D.condAllOrNothing_iff]
    constructor
    · rintro ⟨hH, hAON⟩ ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ hst
      rcases hst with ⟨h, hh, hne, hpair, hb⟩ | ⟨ν, hZ, h1, h2, hb1, hb2⟩ |
          ⟨ν, hX, h1, h2, hb1, hb2⟩
      · have hEq := hH h e₁ e₂ hh hne hpair
        dsimp only at hb; subst hb
        cases b₁ <;> simp [hasBit, hasXSupport_iff_ne_zero, hasZSupport_iff_ne_zero, hEq.1, hEq.2]
      · dsimp only at hb1 hb2; subst hb1; subst hb2
        have hsp : D.IsSpider ν := (D.isSpider_iff ν).mpr (.inl hZ)
        rcases hAON ν hsp with hno | hfull
        · have a := hno e₁ h1; have b := hno e₂ h2
          rw [D.hasOppSupport_Z hZ] at a b; simp [hasBit, a, b]
        · have a := hfull e₁ h1; have b := hfull e₂ h2
          rw [D.hasOppSupport_Z hZ] at a b; simp [hasBit, a, b]
      · dsimp only at hb1 hb2; subst hb1; subst hb2
        have hsp : D.IsSpider ν := (D.isSpider_iff ν).mpr (.inr hX)
        rcases hAON ν hsp with hno | hfull
        · have a := hno e₁ h1; have b := hno e₂ h2
          rw [D.hasOppSupport_X hX] at a b; simp [hasBit, a, b]
        · have a := hfull e₁ h1; have b := hfull e₂ h2
          rw [D.hasOppSupport_X hX] at a b; simp [hasBit, a, b]
    · intro hinv
      refine ⟨?_, ?_⟩
      · intro h w₁ w₂ hh hne hpair
        have h1 := hinv (w₁, true) (w₂, false) (.inl ⟨h, hh, hne, hpair, rfl⟩)
        have h2 := hinv (w₁, false) (w₂, true) (.inl ⟨h, hh, hne, hpair, rfl⟩)
        simp only [hasBit, ↓reduceIte, Bool.false_eq_true, hasXSupport_iff_eq_one,
          hasZSupport_iff_eq_one] at h1 h2
        constructor
        · rcases zmod2_cases (w.xVec w₁) with ha | ha <;>
            rcases zmod2_cases (w.zVec w₂) with hb | hb
          · rw [ha, hb]
          · exfalso; rw [ha, hb] at h1; exact (by decide : (0 : ZMod 2) ≠ 1) (h1.mpr rfl)
          · exfalso; rw [ha, hb] at h1; exact (by decide : (0 : ZMod 2) ≠ 1) (h1.mp rfl)
          · rw [ha, hb]
        · rcases zmod2_cases (w.zVec w₁) with ha | ha <;>
            rcases zmod2_cases (w.xVec w₂) with hb | hb
          · rw [ha, hb]
          · exfalso; rw [ha, hb] at h2; exact (by decide : (0 : ZMod 2) ≠ 1) (h2.mpr rfl)
          · exfalso; rw [ha, hb] at h2; exact (by decide : (0 : ZMod 2) ≠ 1) (h2.mp rfl)
          · rw [ha, hb]
      · intro ν hsp
        rcases (D.isSpider_iff ν).mp hsp with hZ | hX
        · by_cases hex : ∃ e₀ ∈ D.adjWires ν, D.hasOppSupport ν w e₀
          · obtain ⟨e₀, he₀, h0⟩ := hex
            right; intro e he
            rw [D.hasOppSupport_Z hZ] at h0 ⊢
            have := hinv (e₀, true) (e, true) (.inr (.inl ⟨ν, hZ, he₀, he, rfl, rfl⟩))
            simpa [hasBit] using this.mp h0
          · left; push Not at hex; exact hex
        · by_cases hex : ∃ e₀ ∈ D.adjWires ν, D.hasOppSupport ν w e₀
          · obtain ⟨e₀, he₀, h0⟩ := hex
            right; intro e he
            rw [D.hasOppSupport_X hX] at h0 ⊢
            have := hinv (e₀, false) (e, false) (.inr (.inr ⟨ν, hX, he₀, he, rfl, rfl⟩))
            simpa [hasBit] using this.mp h0
          · left; push Not at hex; exact hex
  rw [hstep_iff]
  constructor
  · intro h p q heqv
    induction heqv with
    | rel _ _ hr => exact h _ _ hr
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h p q hst; exact h p q (Relation.EqvGen.rel _ _ hst)

/-- **Definition 3.4 (`def:basic-semiweb`)**: the *basic semiweb* `b_ν` of a spider `ν` is the
minimal Hermitian Pauli semiweb having opposite-type support on every wire adjacent to `ν`
(and `1` if `ν` is an `H`-gate or has no adjacent wires). -/
noncomputable def basicSemiweb (D : ZXDiagram.{u} n m) (ν : D.Node) : PauliOp D.Wire := by
  classical
  exact PauliOp.ofLocalFactors 0 fun e ↦
    match D.nodeType ν with
    | .Z =>
      (if ∃ e₀ ∈ D.adjWires ν, D.semiwebEquiv (e₀, true) (e, true) then 1 else 0,
       if ∃ e₀ ∈ D.adjWires ν, D.semiwebEquiv (e₀, true) (e, false) then 1 else 0)
    | .X =>
      (if ∃ e₀ ∈ D.adjWires ν, D.semiwebEquiv (e₀, false) (e, true) then 1 else 0,
       if ∃ e₀ ∈ D.adjWires ν, D.semiwebEquiv (e₀, false) (e, false) then 1 else 0)
    | .H => (0, 0)

/-- Characterization of `hasBit (D.basicSemiweb ν) p` for a spider `ν`. -/
theorem hasBit_basicSemiweb_iff (D : ZXDiagram.{u} n m) {ν : D.Node} (hsp : D.IsSpider ν)
    (p : D.Wire × Bool) :
    hasBit (D.basicSemiweb ν) p ↔
      ∃ e₀ ∈ D.adjWires ν, D.semiwebEquiv (e₀, decide (D.nodeType ν = .Z)) p := by
  classical
  rcases p with ⟨e, b⟩
  rcases (D.isSpider_iff ν).mp hsp with hZ | hX
  · cases b <;>
      simp [basicSemiweb, hZ, hasBit, hasXSupport_iff_eq_one, hasZSupport_iff_eq_one]
  · cases b <;>
      simp [basicSemiweb, hX, hasBit, hasXSupport_iff_eq_one, hasZSupport_iff_eq_one]

/-- Every basic semiweb is a Pauli semiweb. -/
theorem basicSemiweb_isPauliSemiweb (D : ZXDiagram.{u} n m) (ν : D.Node) :
    D.IsPauliSemiweb (D.basicSemiweb ν) := by
  rcases D.isSpider_or_isHGate ν with hsp | hh
  · rw [D.isPauliSemiweb_iff_semiwebEquiv_invariant]
    intro p q hpq
    rw [D.hasBit_basicSemiweb_iff hsp p, D.hasBit_basicSemiweb_iff hsp q]
    exact ⟨fun ⟨e₀, he₀, h⟩ ↦ ⟨e₀, he₀, Relation.EqvGen.trans _ _ _ h hpq⟩,
      fun ⟨e₀, he₀, h⟩ ↦ ⟨e₀, he₀, Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hpq)⟩⟩
  · have h1 : D.basicSemiweb ν = 1 := by
      ext e <;> simp [basicSemiweb, (D.isHGate_iff ν).mp hh]
    rw [h1]; exact D.isPauliSemiweb_one

/-- `D.basicSemiweb ν` has opposite-type support on every wire adjacent to spider `ν`. -/
theorem basicSemiweb_hasOppSupport (D : ZXDiagram.{u} n m) {ν : D.Node} (hsp : D.IsSpider ν)
    {e : D.Wire} (he : e ∈ D.adjWires ν) :
    D.hasOppSupport ν (D.basicSemiweb ν) e := by
  rcases (D.isSpider_iff ν).mp hsp with hZ | hX
  · have hb := (D.hasBit_basicSemiweb_iff hsp (e, true)).mpr
      ⟨e, he, by simp [hZ, semiwebEquiv, Relation.EqvGen.refl]⟩
    simpa [D.hasOppSupport_Z hZ, hasBit] using hb
  · have hb := (D.hasBit_basicSemiweb_iff hsp (e, false)).mpr
      ⟨e, he, by simp [hX, semiwebEquiv, Relation.EqvGen.refl]⟩
    simpa [D.hasOppSupport_X hX, hasBit] using hb

/-- **Minimality of `basicSemiweb`** (Definition 3.4): any Pauli semiweb with opposite-type
support on a wire adjacent to spider `ν` contains the entire support of `D.basicSemiweb ν`. -/
theorem basicSemiweb_minimal (D : ZXDiagram.{u} n m) {ν : D.Node} (hsp : D.IsSpider ν)
    {w : PauliOp D.Wire} (hsw : D.IsPauliSemiweb w)
    {e₀ : D.Wire} (he₀ : e₀ ∈ D.adjWires ν) (hopp : D.hasOppSupport ν w e₀) :
    ∀ p : D.Wire × Bool, hasBit (D.basicSemiweb ν) p → hasBit w p := by
  intro p hp
  obtain ⟨e₁, he₁, heqv⟩ := (D.hasBit_basicSemiweb_iff hsp p).mp hp
  have hinv := (D.isPauliSemiweb_iff_semiwebEquiv_invariant w).mp hsw
  rcases (D.isSpider_iff ν).mp hsp with hZ | hX
  · simp only [hZ, decide_true] at heqv
    have h01 : D.semiwebEquiv (e₀, true) (e₁, true) :=
      Relation.EqvGen.rel _ _ (.inr (.inl ⟨ν, hZ, he₀, he₁, rfl, rfl⟩))
    have h0p : D.semiwebEquiv (e₀, true) p := Relation.EqvGen.trans _ _ _ h01 heqv
    rw [D.hasOppSupport_Z hZ] at hopp
    exact (hinv (e₀, true) p h0p).mp (by simpa [hasBit] using hopp)
  · simp only [hX, reduceCtorEq, decide_false] at heqv
    have h01 : D.semiwebEquiv (e₀, false) (e₁, false) :=
      Relation.EqvGen.rel _ _ (.inr (.inr ⟨ν, hX, he₀, he₁, rfl, rfl⟩))
    have h0p : D.semiwebEquiv (e₀, false) p := Relation.EqvGen.trans _ _ _ h01 heqv
    rw [D.hasOppSupport_X hX] at hopp
    exact (hinv (e₀, false) p h0p).mp (by simpa [hasBit] using hopp)

/-- Explicit description of `D.basicSemiweb ν` on a graph-like ZX-diagram:
it has `X`-support precisely on wires adjacent to `ν`, and `Z`-support precisely on the opposite
wires of `H`-gates adjacent to `ν` (Section 3, L308). -/
theorem basicSemiweb_graphLike_hasBit_iff {D : ZXDiagram.{u} n m} (hgl : D.IsGraphLike)
    {ν : D.Node} (hsp : D.IsSpider ν) (p : D.Wire × Bool) :
    hasBit (D.basicSemiweb ν) p ↔
      (p.2 = true ∧ p.1 ∈ D.adjWires ν) ∨
      (p.2 = false ∧ ∃ h e₀, D.IsHGate h ∧ e₀ ∈ D.adjWires ν ∧ e₀ ≠ p.1 ∧
        D.adjWires h = {e₀, p.1}) := by
  have hZ : D.nodeType ν = .Z := hgl.spiders_Z ν hsp
  let P : D.Wire × Bool → Prop := fun q ↦
    (q.2 = true ∧ q.1 ∈ D.adjWires ν) ∨
    (q.2 = false ∧ ∃ h e₀, D.IsHGate h ∧ e₀ ∈ D.adjWires ν ∧ e₀ ≠ q.1 ∧ D.adjWires h = {e₀, q.1})
  have hstep_pres : ∀ a b, D.semiwebStep a b → (P a ↔ P b) := by
    rintro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ hst
    rcases hst with ⟨h, hh, hne, hpair, hb⟩ | ⟨μ, hμZ, h1, h2, hb1, hb2⟩ |
        ⟨μ, hμX, _, _, _, _⟩
    · dsimp only at hb; subst hb
      cases b₁
      · simp only [Bool.not_false, P, Bool.false_eq_true, Bool.true_eq_false, false_and, false_or,
          true_and, or_false]
        constructor
        · rintro ⟨h', e₀, hh', he₀, hne', hpair'⟩
          have heqH : h' = h :=
            (D.noAdjacentH_iff).mp hgl.noAdjacentH e₁ h' h hh' hh
              ((D.mem_adjWires_iff h' e₁).mp (by rw [hpair']; simp))
              ((D.mem_adjWires_iff h e₁).mp (by rw [hpair]; simp))
          subst heqH
          have hmem : e₀ ∈ ({e₁, e₂} : Finset D.Wire) := by rw [← hpair, hpair']; simp
          rcases Finset.mem_insert.mp hmem with rfl | hmem2
          · exact (hne' rfl).elim
          · rw [Finset.mem_singleton.mp hmem2] at he₀; exact he₀
        · intro he₂
          exact ⟨h, e₂, hh, he₂, hne.symm, by rw [hpair, Finset.pair_comm]⟩
      · simp only [Bool.not_true, P, Bool.false_eq_true, Bool.true_eq_false, false_and, or_false,
          true_and, false_or]
        constructor
        · intro he₁; exact ⟨h, e₁, hh, he₁, hne, hpair⟩
        · rintro ⟨h', e₀, hh', he₀, hne', hpair'⟩
          have heqH : h' = h :=
            (D.noAdjacentH_iff).mp hgl.noAdjacentH e₂ h' h hh' hh
              ((D.mem_adjWires_iff h' e₂).mp (by rw [hpair']; simp))
              ((D.mem_adjWires_iff h e₂).mp (by rw [hpair]; simp))
          subst heqH
          have hmem : e₀ ∈ ({e₁, e₂} : Finset D.Wire) := by rw [← hpair, hpair']; simp
          rcases Finset.mem_insert.mp hmem with rfl | hmem2
          · exact he₀
          · exact (hne' (Finset.mem_singleton.mp hmem2)).elim
    · dsimp only at hb1 hb2; subst hb1; subst hb2
      simp only [P, true_and, Bool.true_eq_false, false_and, or_false]
      have hsameNode : ∀ e, e ∈ D.adjWires ν → e ∈ D.adjWires μ → μ = ν := by
        intro e heν heμ
        by_contra hne
        have hnotI : e ∉ D.inputSet := fun hI ↦ by
          have hend := D.wire_endpoints e
          have hcard2 : 2 ≤ (Finset.univ.filter fun x : D.Node ↦ D.adj x e).card := by
            have hsub : ({ν, μ} : Finset D.Node) ⊆ Finset.univ.filter fun x ↦ D.adj x e := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hx with hEq | hEq
              · rw [hEq]; exact (D.mem_adjWires_iff ν e).mp heν
              · rw [hEq]; exact (D.mem_adjWires_iff μ e).mp heμ
            have := Finset.card_le_card hsub
            rw [Finset.card_pair (Ne.symm hne)] at this; exact this
          have hIr : e ∈ Set.range D.inputs := by
            obtain ⟨i, hi⟩ := (D.mem_inputSet_iff e).mp hI; exact ⟨i, hi⟩
          simp only [hIr, ↓reduceIte] at hend; omega
        have hnotO : e ∉ D.outputSet := fun hO ↦ by
          have hend := D.wire_endpoints e
          have hcard2 : 2 ≤ (Finset.univ.filter fun x : D.Node ↦ D.adj x e).card := by
            have hsub : ({ν, μ} : Finset D.Node) ⊆ Finset.univ.filter fun x ↦ D.adj x e := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hx with hEq | hEq
              · rw [hEq]; exact (D.mem_adjWires_iff ν e).mp heν
              · rw [hEq]; exact (D.mem_adjWires_iff μ e).mp heμ
            have := Finset.card_le_card hsub
            rw [Finset.card_pair (Ne.symm hne)] at this; exact this
          have hOr : e ∈ Set.range D.outputs := by
            obtain ⟨j, hj⟩ := (D.mem_outputSet_iff e).mp hO; exact ⟨j, hj⟩
          simp only [hOr, ↓reduceIte] at hend; omega
        obtain ⟨z, h, _, hh, hadj⟩ := hgl.internal_Z_H e hnotI hnotO
        have hhe : D.adj h e := (D.mem_adjNodes_iff e h).mp (by rw [hadj]; simp)
        have hcard3 : 3 ≤ (Finset.univ.filter fun x : D.Node ↦ D.adj x e).card := by
          have hnh1 : h ≠ ν := fun heq ↦ by
            rw [heq, hZ] at hh; nomatch hh
          have hnh2 : h ≠ μ := fun heq ↦ by
            rw [heq, hμZ] at hh; nomatch hh
          have hsub : ({h, ν, μ} : Finset D.Node) ⊆ Finset.univ.filter fun x ↦ D.adj x e := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hx with hEq | hEq | hEq
            · rw [hEq]; exact hhe
            · rw [hEq]; exact (D.mem_adjWires_iff ν e).mp heν
            · rw [hEq]; exact (D.mem_adjWires_iff μ e).mp heμ
          have hc := Finset.card_le_card hsub
          have h3 : ({h, ν, μ} : Finset D.Node).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hnh1, hnh2]), Finset.card_pair (Ne.symm hne)]
          omega
        have hend := D.wire_endpoints e; omega
      exact ⟨fun h1ν ↦ by rw [← hsameNode e₁ h1ν h1]; exact h2,
        fun h2ν ↦ by rw [← hsameNode e₂ h2ν h2]; exact h1⟩
    · have hspμ : D.IsSpider μ := (D.isSpider_iff μ).mpr (.inr hμX)
      have := hgl.spiders_Z μ hspμ; rw [hμX] at this; nomatch this
  rw [D.hasBit_basicSemiweb_iff hsp p]
  simp only [hZ, decide_true]
  constructor
  · rintro ⟨e₀, he₀, heqv⟩
    have hinv : ∀ a b, D.semiwebEquiv a b → (P a ↔ P b) := fun a b hab ↦ by
      induction hab with
      | rel _ _ hr => exact hstep_pres _ _ hr
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact (hinv (e₀, true) p heqv).mp (.inl ⟨rfl, he₀⟩)
  · rintro (⟨hb, hp1⟩ | ⟨hb, h, e₀, hh, he₀, hne, hpair⟩)
    · refine ⟨p.1, hp1, ?_⟩
      rcases p with ⟨e, b⟩; dsimp only at hb; subst hb; exact Relation.EqvGen.refl _
    · refine ⟨e₀, he₀, ?_⟩
      rcases p with ⟨e, b⟩; dsimp only at hb; subst hb
      exact Relation.EqvGen.rel _ _ (.inl ⟨h, hh, hne, hpair, rfl⟩)

/-- **Definition 3.5**: an *edge semiweb* is a Pauli semiweb colouring either a single plain wire
with `Z` or `X`, or the two wires of a single `H`-gate with `X` and `Z`. -/
def IsEdgeSemiweb (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) : Prop :=
  D.IsPauliSemiweb w ∧
    ((∃ e : D.Wire, w.xVec = 0 ∧ w.zVec = Function.update (0 : D.Wire → ZMod 2) e 1) ∨
     (∃ e : D.Wire, w.xVec = Function.update (0 : D.Wire → ZMod 2) e 1 ∧ w.zVec = 0) ∨
     (∃ h w₁ w₂, D.IsHGate h ∧ w₁ ≠ w₂ ∧ D.adjWires h = {w₁, w₂} ∧
        w.xVec = Function.update (0 : D.Wire → ZMod 2) w₁ 1 ∧
        w.zVec = Function.update (0 : D.Wire → ZMod 2) w₂ 1))

/-- Characterization of `IsEdgeSemiweb`. -/
theorem isEdgeSemiweb_iff (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) :
    D.IsEdgeSemiweb w ↔
      D.IsPauliSemiweb w ∧
        ((∃ e : D.Wire, w.xVec = 0 ∧ w.zVec = Function.update (0 : D.Wire → ZMod 2) e 1) ∨
         (∃ e : D.Wire, w.xVec = Function.update (0 : D.Wire → ZMod 2) e 1 ∧ w.zVec = 0) ∨
         (∃ h w₁ w₂, D.IsHGate h ∧ w₁ ≠ w₂ ∧ D.adjWires h = {w₁, w₂} ∧
            w.xVec = Function.update (0 : D.Wire → ZMod 2) w₁ 1 ∧
            w.zVec = Function.update (0 : D.Wire → ZMod 2) w₂ 1)) :=
  Iff.rfl

/-- **Theorem 3.6 (`thm:generating-set-of-spiders`)**: when no two `H`-gates share a wire
(`D.NoAdjacentH`), every Pauli semiweb `w` decomposes (up to global phase) as a product of edge
semiwebs and basic semiwebs `b_ν` for a generating set of spiders `B`. -/
theorem semiweb_eq_edge_mul_prod_basic (D : ZXDiagram.{u} n m) (hnoH : D.NoAdjacentH)
    {w : PauliOp D.Wire} (hsw : D.IsPauliSemiweb w) :
    ∃ (B : List D.Node) (E : List (PauliOp D.Wire)),
      B.Nodup ∧ (∀ ν ∈ B, D.IsSpider ν) ∧ (∀ e ∈ E, D.IsEdgeSemiweb e) ∧
      w.symplecticVec = (E.prod * (B.map D.basicSemiweb).prod).symplecticVec := by
  classical
  have hbit_card_lt : ∀ (u v : PauliOp D.Wire),
      (∀ p, hasBit v p → hasBit u p) → (∃ p₀, hasBit v p₀) →
      (Finset.univ.filter (hasBit (u * v))).card < (Finset.univ.filter (hasBit u)).card := by
    intro u v hsub ⟨p₀, hp₀⟩
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro ⟨e, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_contra hnot
      have hnotv : ¬ hasBit v (e, b) := fun hv ↦ hnot (hsub (e, b) hv)
      cases b
      · simp only [hasBit, Bool.false_eq_true, ↓reduceIte, hasZSupport_iff_ne_zero, not_not,
          PauliOp.zVec_mul, Pi.add_apply] at hp hnot hnotv
        rw [hnot, hnotv, add_zero] at hp; exact hp rfl
      · simp only [hasBit, ↓reduceIte, hasXSupport_iff_ne_zero, not_not,
          PauliOp.xVec_mul, Pi.add_apply] at hp hnot hnotv
        rw [hnot, hnotv, add_zero] at hp; exact hp rfl
    · intro heq
      have hmem : p₀ ∈ Finset.univ.filter (hasBit u) := by
        simp [hsub p₀ hp₀]
      rw [← heq] at hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases p₀ with ⟨e, b⟩
      cases b
      · simp only [hasBit, Bool.false_eq_true, ↓reduceIte, hasZSupport_iff_eq_one,
          PauliOp.zVec_mul, Pi.add_apply] at hp₀ hmem
        have hu := hsub (e, false) (by simpa [hasBit, hasZSupport_iff_eq_one] using hp₀)
        simp only [hasBit, Bool.false_eq_true, ↓reduceIte, hasZSupport_iff_eq_one] at hu
        rw [hu, hp₀, zmod2_add_self] at hmem
        exact (by decide : (0 : ZMod 2) ≠ 1) hmem
      · simp only [hasBit, ↓reduceIte, hasXSupport_iff_eq_one,
          PauliOp.xVec_mul, Pi.add_apply] at hp₀ hmem
        have hu := hsub (e, true) (by simpa [hasBit, hasXSupport_iff_eq_one] using hp₀)
        simp only [hasBit, ↓reduceIte, hasXSupport_iff_eq_one] at hu
        rw [hu, hp₀, zmod2_add_self] at hmem
        exact (by decide : (0 : ZMod 2) ≠ 1) hmem
  have hrec : ∀ k : ℕ, ∀ w : PauliOp D.Wire, D.IsPauliSemiweb w →
      (Finset.univ.filter (hasBit w)).card = k →
      ∃ (B : List D.Node) (E : List (PauliOp D.Wire)),
        B.Nodup ∧ (∀ ν ∈ B, D.IsSpider ν) ∧ (∀ e ∈ E, D.IsEdgeSemiweb e) ∧
        w.symplecticVec = (E.prod * (B.map D.basicSemiweb).prod).symplecticVec := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro w hsw hk
      by_cases hzero : (Finset.univ.filter (hasBit w)).card = 0
      · refine ⟨[], [], List.nodup_nil, fun _ h ↦ (by simp at h), fun _ h ↦ (by simp at h), ?_⟩
        funext e
        have hx0 : w.xVec e = 0 := by
          by_contra hx
          have hmem : (e, true) ∈ Finset.univ.filter (hasBit w) := by
            simp [hasBit, hasXSupport_iff_ne_zero, hx]
          have := Finset.card_pos.mpr ⟨(e, true), hmem⟩; omega
        have hz0 : w.zVec e = 0 := by
          by_contra hz
          have hmem : (e, false) ∈ Finset.univ.filter (hasBit w) := by
            simp [hasBit, hasZSupport_iff_ne_zero, hz]
          have := Finset.card_pos.mpr ⟨(e, false), hmem⟩; omega
        simp [PauliOp.symplecticVec_apply, hx0, hz0]
      · by_cases hex : ∃ ν, D.IsSpider ν ∧ ∃ e₀ ∈ D.adjWires ν, D.hasOppSupport ν w e₀
        · obtain ⟨ν, hsp, e₀, he₀, hopp⟩ := hex
          have hsub := D.basicSemiweb_minimal hsp hsw he₀ hopp
          have hnon : ∃ p₀, hasBit (D.basicSemiweb ν) p₀ := by
            have hb := D.basicSemiweb_hasOppSupport hsp he₀
            rcases (D.isSpider_iff ν).mp hsp with hZ | hX
            · exact ⟨(e₀, true), by simpa [D.hasOppSupport_Z hZ, hasBit] using hb⟩
            · exact ⟨(e₀, false), by simpa [D.hasOppSupport_X hX, hasBit] using hb⟩
          have hlt := hbit_card_lt w (D.basicSemiweb ν) hsub hnon
          rw [hk] at hlt
          obtain ⟨B, E, hnodup, hBsp, hE, heq⟩ :=
            ih _ hlt (w * D.basicSemiweb ν) (hsw.mul (D.basicSemiweb_isPauliSemiweb ν)) rfl
          have hw_eq : w.symplecticVec =
              (E.prod * ((B.map D.basicSemiweb).prod * D.basicSemiweb ν)).symplecticVec := by
            have h1 : w.symplecticVec =
                (w * D.basicSemiweb ν).symplecticVec + (D.basicSemiweb ν).symplecticVec := by
              rw [PauliOp.symplecticVec_mul]
              funext e; ext <;> simp [add_assoc, zmod2_add_self]
            rw [h1, heq, PauliOp.symplecticVec_mul, PauliOp.symplecticVec_mul,
              PauliOp.symplecticVec_mul, add_assoc]
          by_cases hmemB : ν ∈ B
          · refine ⟨B.erase ν, E, hnodup.erase ν,
              fun x hx ↦ hBsp x (List.mem_of_mem_erase hx), hE, ?_⟩
            rw [hw_eq]
            have hlist : ∀ (L : List D.Node),
                (L.map D.basicSemiweb).prod.symplecticVec =
                  (L.map fun x ↦ (D.basicSemiweb x).symplecticVec).sum := by
              intro L; induction L with
              | nil => simp [PauliOp.symplecticVec_one]
              | cons a tl ihL => simp [PauliOp.symplecticVec_mul, ihL]
            have herase : ((B.erase ν).map fun x ↦ (D.basicSemiweb x).symplecticVec).sum =
                (B.map fun x ↦ (D.basicSemiweb x).symplecticVec).sum +
                  (D.basicSemiweb ν).symplecticVec := by
              have hperm := List.perm_cons_erase hmemB
              have hsum := hperm.map (fun x ↦ (D.basicSemiweb x).symplecticVec) |>.sum_eq
              rw [List.map_cons, List.sum_cons] at hsum
              rw [hsum]
              funext e; ext <;> simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add,
                PauliOp.symplecticVec_apply] <;>
                rw [add_right_comm, zmod2_add_self, zero_add]
            rw [PauliOp.symplecticVec_mul, PauliOp.symplecticVec_mul, PauliOp.symplecticVec_mul,
              hlist, hlist, herase]
          · refine ⟨ν :: B, E, List.nodup_cons.mpr ⟨hmemB, hnodup⟩,
              fun x hx ↦ by rcases List.mem_cons.mp hx with rfl | h; exacts [hsp, hBsp x h],
              hE, ?_⟩
            rw [hw_eq]
            simp only [List.map_cons, List.prod_cons, PauliOp.symplecticVec_mul]
            funext e; ext <;> simp [add_comm]
        · push Not at hex
          have hne : (Finset.univ.filter (hasBit w)).Nonempty :=
            Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
          obtain ⟨⟨e₀, b₀⟩, hp₀⟩ := hne
          have hbit0 : hasBit w (e₀, b₀) := (Finset.mem_filter.mp hp₀).2
          by_cases hadjH : ∃ h, D.IsHGate h ∧ e₀ ∈ D.adjWires h
          · obtain ⟨h, hh, he₀h⟩ := hadjH
            obtain ⟨w₁, w₂, hne12, hpair⟩ := D.exists_pair_adj_H hh
            have hmem0 : e₀ ∈ ({w₁, w₂} : Finset D.Wire) := by rwa [← hpair]
            obtain ⟨e₁, hne01, hpair'⟩ : ∃ e₁, e₀ ≠ e₁ ∧ D.adjWires h = {e₀, e₁} := by
              rcases Finset.mem_insert.mp hmem0 with rfl | h2
              · exact ⟨w₂, hne12, hpair⟩
              · have h2' := Finset.mem_singleton.mp h2
                subst h2'
                exact ⟨w₁, hne12.symm, by rw [hpair, Finset.pair_comm]⟩
            let u : PauliOp D.Wire :=
              if b₀ then
                PauliOp.ofLocalFactors 0 fun e ↦ (if e = e₀ then 1 else 0, if e = e₁ then 1 else 0)
              else
                PauliOp.ofLocalFactors 0 fun e ↦ (if e = e₁ then 1 else 0, if e = e₀ then 1 else 0)
            have hHcond := (D.condH_iff w).mp ((D.isPauliSemiweb_iff_conds w).mp hsw).1
              h e₀ e₁ hh hne01 hpair'
            have hbit1 : hasBit w (e₁, !b₀) := by
              cases b₀
              · simp only [hasBit, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                  hasZSupport_iff_ne_zero, hasXSupport_iff_ne_zero] at hbit0 ⊢
                rwa [← hHcond.2]
              · simp only [hasBit, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
                  hasXSupport_iff_ne_zero, hasZSupport_iff_ne_zero] at hbit0 ⊢
                rwa [← hHcond.1]
            have hu_sub : ∀ p, hasBit u p → hasBit w p := by
              rintro ⟨e, b⟩ hp
              cases b₀ <;> cases b <;>
                simp only [u, ↓reduceIte, Bool.false_eq_true, hasBit, hasXSupport_iff_ne_zero,
                  hasZSupport_iff_ne_zero, ofLocalFactors_xVec, ofLocalFactors_zVec] at hp
              · by_cases he : e = e₀
                · subst he; exact hbit0
                · simp [he] at hp
              · by_cases he : e = e₁
                · subst he; exact hbit1
                · simp [he] at hp
              · by_cases he : e = e₁
                · subst he; exact hbit1
                · simp [he] at hp
              · by_cases he : e = e₀
                · subst he; exact hbit0
                · simp [he] at hp
            have hu_sw : D.IsPauliSemiweb u := by
              rw [D.isPauliSemiweb_iff_conds, D.condH_iff, D.condAllOrNothing_iff]
              refine ⟨?_, ?_⟩
              · intro h' a b hh' hneab hpairab
                by_cases hheq : h' = h
                · subst hheq
                  have ha : a ∈ ({e₀, e₁} : Finset D.Wire) := by rw [← hpair', hpairab]; simp
                  have hb : b ∈ ({e₀, e₁} : Finset D.Wire) := by rw [← hpair', hpairab]; simp
                  rcases Finset.mem_insert.mp ha with rfl | ha2 <;>
                    rcases Finset.mem_insert.mp hb with rfl | hb2
                  · exact (hneab rfl).elim
                  · rw [Finset.mem_singleton.mp hb2]; cases b₀ <;> simp [u, hne01, hne01.symm]
                  · rw [Finset.mem_singleton.mp ha2]; cases b₀ <;> simp [u, hne01, hne01.symm]
                  · exact (hneab ((Finset.mem_singleton.mp ha2).trans
                      (Finset.mem_singleton.mp hb2).symm)).elim
                · have hnoH' := (D.noAdjacentH_iff).mp hnoH
                  have ha0 : a ≠ e₀ := fun heq ↦ hheq (hnoH' e₀ h' h hh' hh
                    ((D.mem_adjWires_iff h' e₀).mp (by rw [hpairab, ← heq]; simp))
                    ((D.mem_adjWires_iff h e₀).mp (by rw [hpair']; simp)))
                  have ha1 : a ≠ e₁ := fun heq ↦ hheq (hnoH' e₁ h' h hh' hh
                    ((D.mem_adjWires_iff h' e₁).mp (by rw [hpairab, ← heq]; simp))
                    ((D.mem_adjWires_iff h e₁).mp (by rw [hpair']; simp)))
                  have hb0 : b ≠ e₀ := fun heq ↦ hheq (hnoH' e₀ h' h hh' hh
                    ((D.mem_adjWires_iff h' e₀).mp (by rw [hpairab, ← heq]; simp))
                    ((D.mem_adjWires_iff h e₀).mp (by rw [hpair']; simp)))
                  have hb1 : b ≠ e₁ := fun heq ↦ hheq (hnoH' e₁ h' h hh' hh
                    ((D.mem_adjWires_iff h' e₁).mp (by rw [hpairab, ← heq]; simp))
                    ((D.mem_adjWires_iff h e₁).mp (by rw [hpair']; simp)))
                  cases b₀ <;> simp [u, ha0, ha1, hb0, hb1]
              · intro ν hsp
                left; intro e he hopp
                apply hex ν hsp e he
                rcases (D.isSpider_iff ν).mp hsp with hZ | hX
                · rw [D.hasOppSupport_Z hZ] at hopp ⊢
                  exact hu_sub (e, true) (by simpa [hasBit] using hopp)
                · rw [D.hasOppSupport_X hX] at hopp ⊢
                  exact hu_sub (e, false) (by simpa [hasBit] using hopp)
            have hu_edge : D.IsEdgeSemiweb u := by
              rw [D.isEdgeSemiweb_iff]
              refine ⟨hu_sw, .inr (.inr ?_)⟩
              cases b₀
              · refine ⟨h, e₁, e₀, hh, hne01.symm, by rw [hpair', Finset.pair_comm], ?_, ?_⟩
                · funext e; simp [u, Function.update_apply]
                · funext e; simp [u, Function.update_apply]
              · refine ⟨h, e₀, e₁, hh, hne01, hpair', ?_, ?_⟩
                · funext e; simp [u, Function.update_apply]
                · funext e; simp [u, Function.update_apply]
            have hu_non : ∃ p, hasBit u p := ⟨(e₀, b₀), by
              cases b₀ <;> simp [u, hasBit, hasXSupport_iff_eq_one, hasZSupport_iff_eq_one]⟩
            have hlt := hbit_card_lt w u hu_sub hu_non
            rw [hk] at hlt
            obtain ⟨B, E, hnodup, hBsp, hE, heq⟩ := ih _ hlt (w * u) (hsw.mul hu_sw) rfl
            refine ⟨B, u :: E, hnodup, hBsp, fun x hx ↦ by
              rcases List.mem_cons.mp hx with rfl | hx'; exacts [hu_edge, hE x hx'], ?_⟩
            have h1 : w.symplecticVec = (w * u).symplecticVec + u.symplecticVec := by
              rw [PauliOp.symplecticVec_mul]
              funext e; ext <;> simp [add_assoc, zmod2_add_self]
            rw [h1, heq]
            simp only [List.prod_cons, PauliOp.symplecticVec_mul]
            funext e; ext <;> simp [add_assoc, add_comm, add_left_comm]
          · push Not at hadjH
            let u : PauliOp D.Wire :=
              if b₀ then PauliOp.pauliX (Function.update 0 e₀ 1)
              else PauliOp.pauliZ (Function.update 0 e₀ 1)
            have hu_sub : ∀ p, hasBit u p → hasBit w p := by
              rintro ⟨e, b⟩ hp
              cases b₀ <;> cases b <;>
                simp only [u, ↓reduceIte, Bool.false_eq_true, hasBit, hasXSupport_iff_ne_zero,
                  hasZSupport_iff_ne_zero, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX,
                  PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, Pi.zero_apply, ne_eq,
                  not_true_eq_false] at hp
              · by_cases he : e = e₀
                · subst he; exact hbit0
                · simp [he] at hp
              · by_cases he : e = e₀
                · subst he; exact hbit0
                · simp [he] at hp
            have hu_sw : D.IsPauliSemiweb u := by
              rw [D.isPauliSemiweb_iff_conds, D.condH_iff, D.condAllOrNothing_iff]
              refine ⟨?_, ?_⟩
              · intro h a b hh _ hpair
                have ha : a ≠ e₀ := fun heq ↦ hadjH h hh (by rw [hpair, ← heq]; simp)
                have hb : b ≠ e₀ := fun heq ↦ hadjH h hh (by rw [hpair, ← heq]; simp)
                cases b₀ <;> simp [u, ha, hb]
              · intro ν hsp
                left; intro e he hopp
                apply hex ν hsp e he
                rcases (D.isSpider_iff ν).mp hsp with hZ | hX
                · rw [D.hasOppSupport_Z hZ] at hopp ⊢
                  exact hu_sub (e, true) (by simpa [hasBit] using hopp)
                · rw [D.hasOppSupport_X hX] at hopp ⊢
                  exact hu_sub (e, false) (by simpa [hasBit] using hopp)
            have hu_edge : D.IsEdgeSemiweb u := by
              rw [D.isEdgeSemiweb_iff]
              refine ⟨hu_sw, ?_⟩
              cases b₀
              · left; exact ⟨e₀, by simp [u], by simp [u]⟩
              · right; left; exact ⟨e₀, by simp [u], by simp [u]⟩
            have hu_non : ∃ p, hasBit u p := ⟨(e₀, b₀), by
              cases b₀ <;> simp [u, hasBit, hasXSupport_iff_eq_one, hasZSupport_iff_eq_one]⟩
            have hlt := hbit_card_lt w u hu_sub hu_non
            rw [hk] at hlt
            obtain ⟨B, E, hnodup, hBsp, hE, heq⟩ := ih _ hlt (w * u) (hsw.mul hu_sw) rfl
            refine ⟨B, u :: E, hnodup, hBsp, fun x hx ↦ by
              rcases List.mem_cons.mp hx with rfl | hx'; exacts [hu_edge, hE x hx'], ?_⟩
            have h1 : w.symplecticVec = (w * u).symplecticVec + u.symplecticVec := by
              rw [PauliOp.symplecticVec_mul]
              funext e; ext <;> simp [add_assoc, zmod2_add_self]
            rw [h1, heq]
            simp only [List.prod_cons, PauliOp.symplecticVec_mul]
            funext e; ext <;> simp [add_assoc, add_comm, add_left_comm]
  exact hrec _ w hsw rfl

end ZXDiagram

/-! ### 4. Compiling counterexample to Theorem 3.6 without `NoAdjacentH` -/

/-- A `1 → 1` ZX-diagram with two `H`-gates in series (`w₀ — H₀ — w₁ — H₁ — w₂`) and no spiders. -/
def twoHSeriesDiagram : ZXDiagram.{0} 1 1 where
  Node := Fin 2
  Wire := Fin 3
  adj h e := (h = 0 ∧ (e = 0 ∨ e = 1)) ∨ (h = 1 ∧ (e = 1 ∨ e = 2))
  nodeType _ := .H
  phase _ := 0
  inputs := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  outputs := ⟨fun _ ↦ 2, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  scalar := 1
  phase_H _ _ := rfl
  card_adj_H h _ := by fin_cases h <;> decide
  wire_endpoints e := by
    fin_cases e
    · have h0 : (Finset.univ.filter fun h : Fin 2 ↦
          (h = 0 ∧ (⟨0, by decide⟩ = (0 : Fin 3) ∨ ⟨0, by decide⟩ = (1 : Fin 3))) ∨
          (h = 1 ∧ (⟨0, by decide⟩ = (1 : Fin 3) ∨ ⟨0, by decide⟩ = (2 : Fin 3)))).card = 1 := by
        decide
      have hI : (⟨0, by decide⟩ : Fin 3) ∈ Set.range (⟨fun _ : Fin 1 ↦ (0 : Fin 3),
          fun _ _ _ ↦ Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin 3) := ⟨0, rfl⟩
      have hO : (⟨0, by decide⟩ : Fin 3) ∉ Set.range (⟨fun _ : Fin 1 ↦ (2 : Fin 3),
          fun _ _ _ ↦ Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin 3) := by
        rintro ⟨_, h⟩; exact (by decide : (2 : Fin 3) ≠ 0) h
      simp only [h0, hI, hO, ↓reduceIte]
    · have h0 : (Finset.univ.filter fun h : Fin 2 ↦
          (h = 0 ∧ (⟨1, by decide⟩ = (0 : Fin 3) ∨ ⟨1, by decide⟩ = (1 : Fin 3))) ∨
          (h = 1 ∧ (⟨1, by decide⟩ = (1 : Fin 3) ∨ ⟨1, by decide⟩ = (2 : Fin 3)))).card = 2 := by
        decide
      have hI : (⟨1, by decide⟩ : Fin 3) ∉ Set.range (⟨fun _ : Fin 1 ↦ (0 : Fin 3),
          fun _ _ _ ↦ Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin 3) := by
        rintro ⟨_, h⟩; exact (by decide : (0 : Fin 3) ≠ 1) h
      have hO : (⟨1, by decide⟩ : Fin 3) ∉ Set.range (⟨fun _ : Fin 1 ↦ (2 : Fin 3),
          fun _ _ _ ↦ Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin 3) := by
        rintro ⟨_, h⟩; exact (by decide : (2 : Fin 3) ≠ 1) h
      simp only [h0, hI, hO, ↓reduceIte]
    · have h0 : (Finset.univ.filter fun h : Fin 2 ↦
          (h = 0 ∧ (⟨2, by decide⟩ = (0 : Fin 3) ∨ ⟨2, by decide⟩ = (1 : Fin 3))) ∨
          (h = 1 ∧ (⟨2, by decide⟩ = (1 : Fin 3) ∨ ⟨2, by decide⟩ = (2 : Fin 3)))).card = 1 := by
        decide
      have hI : (⟨2, by decide⟩ : Fin 3) ∉ Set.range (⟨fun _ : Fin 1 ↦ (0 : Fin 3),
          fun _ _ _ ↦ Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin 3) := by
        rintro ⟨_, h⟩; exact (by decide : (0 : Fin 3) ≠ 2) h
      have hO : (⟨2, by decide⟩ : Fin 3) ∈ Set.range (⟨fun _ : Fin 1 ↦ (2 : Fin 3),
          fun _ _ _ ↦ Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin 3) := ⟨0, rfl⟩
      simp only [h0, hI, hO, ↓reduceIte]

/-- **Counterexample to Theorem 3.6 without `NoAdjacentH`**: on `twoHSeriesDiagram` (two `H`-gates
in series, zero spiders), `X₀ Z₁ X₂` is a nontrivial Pauli semiweb, yet no spiders and no edge
semiwebs exist, so it cannot be written as a product of edge semiwebs and basic semiwebs. -/
theorem generating_set_adjacentH_counterexample :
    ∃ w : PauliOp twoHSeriesDiagram.Wire,
      twoHSeriesDiagram.IsPauliSemiweb w ∧
      ¬ ∃ (B : List twoHSeriesDiagram.Node) (E : List (PauliOp twoHSeriesDiagram.Wire)),
          (∀ ν ∈ B, twoHSeriesDiagram.IsSpider ν) ∧
          (∀ e ∈ E, twoHSeriesDiagram.IsEdgeSemiweb e) ∧
          w.symplecticVec =
            (E.prod * (B.map twoHSeriesDiagram.basicSemiweb).prod).symplecticVec := by
  let h0 : twoHSeriesDiagram.Node := (0 : Fin 2)
  let h1 : twoHSeriesDiagram.Node := (1 : Fin 2)
  let e0 : twoHSeriesDiagram.Wire := (0 : Fin 3)
  let e1 : twoHSeriesDiagram.Wire := (1 : Fin 3)
  let e2 : twoHSeriesDiagram.Wire := (2 : Fin 3)
  have hne01 : e0 ≠ e1 := show (0 : Fin 3) ≠ 1 by decide
  have hne02 : e0 ≠ e2 := show (0 : Fin 3) ≠ 2 by decide
  have hne12 : e1 ≠ e2 := show (1 : Fin 3) ≠ 2 by decide
  have hnodes : ∀ h : twoHSeriesDiagram.Node, h = h0 ∨ h = h1 := fun h ↦ by
    rcases h with ⟨k, hk⟩; interval_cases k
    · left; rfl
    · right; rfl
  have hwires : ∀ e : twoHSeriesDiagram.Wire, e = e0 ∨ e = e1 ∨ e = e2 := fun e ↦ by
    rcases e with ⟨k, hk⟩; interval_cases k
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  have hadj0 : twoHSeriesDiagram.adjWires h0 = {e0, e1} := by
    ext e; simp only [ZXDiagram.mem_adjWires_iff, Finset.mem_insert, Finset.mem_singleton]
    rcases hwires e with rfl | rfl | rfl <;>
      simp [twoHSeriesDiagram, h0, e0, e1, e2]
  have hadj1 : twoHSeriesDiagram.adjWires h1 = {e1, e2} := by
    ext e; simp only [ZXDiagram.mem_adjWires_iff, Finset.mem_insert, Finset.mem_singleton]
    rcases hwires e with rfl | rfl | rfl <;>
      simp [twoHSeriesDiagram, h1, e0, e1, e2]
  let w : PauliOp twoHSeriesDiagram.Wire :=
    PauliOp.ofLocalFactors 0 fun e ↦ if e = e1 then (0, 1) else (1, 0)
  have hw_sw : twoHSeriesDiagram.IsPauliSemiweb w := by
    rw [twoHSeriesDiagram.isPauliSemiweb_iff_conds, twoHSeriesDiagram.condH_iff,
      twoHSeriesDiagram.condAllOrNothing_iff]
    refine ⟨?_, fun ν hsp ↦ by
      rcases (twoHSeriesDiagram.isSpider_iff ν).mp hsp with h | h <;> nomatch h⟩
    intro h w₁ w₂ _ hne hpair
    rcases hnodes h with rfl | rfl
    · rw [hadj0] at hpair
      have h1' : w₁ ∈ ({e0, e1} : Finset twoHSeriesDiagram.Wire) := by rw [hpair]; simp
      have h2' : w₂ ∈ ({e0, e1} : Finset twoHSeriesDiagram.Wire) := by rw [hpair]; simp
      rcases Finset.mem_insert.mp h1' with rfl | h1'' <;>
        rcases Finset.mem_insert.mp h2' with rfl | h2''
      · exact (hne rfl).elim
      · rw [Finset.mem_singleton.mp h2'']; simp [w, hne01]
      · rw [Finset.mem_singleton.mp h1'']; simp [w, hne01]
      · exact (hne ((Finset.mem_singleton.mp h1'').trans (Finset.mem_singleton.mp h2'').symm)).elim
    · rw [hadj1] at hpair
      have h1' : w₁ ∈ ({e1, e2} : Finset twoHSeriesDiagram.Wire) := by rw [hpair]; simp
      have h2' : w₂ ∈ ({e1, e2} : Finset twoHSeriesDiagram.Wire) := by rw [hpair]; simp
      rcases Finset.mem_insert.mp h1' with rfl | h1'' <;>
        rcases Finset.mem_insert.mp h2' with rfl | h2''
      · exact (hne rfl).elim
      · rw [Finset.mem_singleton.mp h2'']; simp [w, hne12.symm]
      · rw [Finset.mem_singleton.mp h1'']; simp [w, hne12.symm]
      · exact (hne ((Finset.mem_singleton.mp h1'').trans (Finset.mem_singleton.mp h2'').symm)).elim
  have hnoEdge : ∀ u : PauliOp twoHSeriesDiagram.Wire, ¬ twoHSeriesDiagram.IsEdgeSemiweb u := by
    intro u hu
    rw [twoHSeriesDiagram.isEdgeSemiweb_iff] at hu
    have hH := (twoHSeriesDiagram.condH_iff u).mp
      ((twoHSeriesDiagram.isPauliSemiweb_iff_conds u).mp hu.1).1
    have hc0 := hH h0 e0 e1 ((twoHSeriesDiagram.isHGate_iff h0).mpr rfl) hne01 hadj0
    have hc1 := hH h1 e1 e2 ((twoHSeriesDiagram.isHGate_iff h1).mpr rfl) hne12 hadj1
    rcases hu.2 with ⟨e, hx, hz⟩ | ⟨e, hx, hz⟩ | ⟨h, a, b, _, hneab, hpair, hx, hz⟩
    · rcases hwires e with rfl | rfl | rfl
      · have h2 := hc0.2; rw [hx, hz] at h2; simp at h2
      · have h1' := hc0.1; rw [hx, hz] at h1'; simp at h1'
      · have h1' := hc1.1; rw [hx, hz] at h1'; simp at h1'
    · rcases hwires e with rfl | rfl | rfl
      · have h1' := hc0.1; rw [hx, hz] at h1'; simp at h1'
      · have h2 := hc0.2; rw [hx, hz] at h2; simp at h2
      · have h2 := hc1.2; rw [hx, hz] at h2; simp at h2
    · rcases hnodes h with rfl | rfl
      · rw [hadj0] at hpair
        have ha : a ∈ ({e0, e1} : Finset twoHSeriesDiagram.Wire) := by rw [hpair]; simp
        have hb : b ∈ ({e0, e1} : Finset twoHSeriesDiagram.Wire) := by rw [hpair]; simp
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact hneab rfl
        · rw [Finset.mem_singleton.mp hb'] at hz
          have h1' := hc1.2; rw [hx, hz] at h1'; simp [hne02.symm] at h1'
        · rw [Finset.mem_singleton.mp ha'] at hx
          have h1' := hc1.1; rw [hx, hz] at h1'; simp [hne02.symm] at h1'
        · exact hneab ((Finset.mem_singleton.mp ha').trans (Finset.mem_singleton.mp hb').symm)
      · rw [hadj1] at hpair
        have ha : a ∈ ({e1, e2} : Finset twoHSeriesDiagram.Wire) := by rw [hpair]; simp
        have hb : b ∈ ({e1, e2} : Finset twoHSeriesDiagram.Wire) := by rw [hpair]; simp
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact hneab rfl
        · rw [Finset.mem_singleton.mp hb'] at hz
          have h1' := hc0.2; rw [hx, hz] at h1'; simp [hne02] at h1'
        · rw [Finset.mem_singleton.mp ha'] at hx
          have h1' := hc0.1; rw [hx, hz] at h1'; simp [hne02] at h1'
        · exact hneab ((Finset.mem_singleton.mp ha').trans (Finset.mem_singleton.mp hb').symm)
  refine ⟨w, hw_sw, ?_⟩
  rintro ⟨B, E, hB, hE, heq⟩
  have hBnil : B = [] := by
    cases B with
    | nil => rfl
    | cons ν _ =>
      rcases (twoHSeriesDiagram.isSpider_iff ν).mp (hB ν List.mem_cons_self) with h | h <;>
        nomatch h
  have hEnil : E = [] := by
    cases E with
    | nil => rfl
    | cons e _ => exact (hnoEdge e (hE e List.mem_cons_self)).elim
  subst hBnil; subst hEnil
  have h0' := congrArg Prod.fst (congrFun heq e0)
  simp [w, hne01] at h0'

end Papers.arxiv_2603_09580
