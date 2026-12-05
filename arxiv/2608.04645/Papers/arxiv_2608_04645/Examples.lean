module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Rucy Carneiro Alves de Lima, Victor
   Henrique Cabral Pinheiro, Evgenii Dolzhkov, Joseph Haske, "Towards Datalog on Quantum
   Annealers: Compiling Recursive Logic Programs with Bottom-up Semantics to 2-local Ising
   Models", arXiv:2608.04645, https://arxiv.org/abs/2608.04645. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04645.Ising
public import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Paper Examples and Joint-Hypothesis Non-Vacuity Witnesses

Instantiates every stage and main theorem of `arXiv:2608.04645` on concrete non-degenerate
Datalog programs, matching the examples in Sections 2--3 and the non-vacuity requirements of
Appendix A:

* **Constructive `AuxSupply`**: builds a concrete fuel-bounded fresh-name supply over any finite
  signature extended with `Fin K × Fin (n + 1)` auxiliary predicates.
* **Foundedness on a cycle**: Section 3.5 (`p ← q, q ← p` with empty EDB) — two models
  (`∅` and `{p, q}`), least model `∅`, exact physical Hamiltonian energies `-7` vs `-5` at
  `W = 3, ε = 1`, and unique ground state `∅`.
* **Ancilla tie non-uniqueness**: Section 3.5 (Theorems 1 and 2) — concrete ground binary
  program exhibiting two distinct ground states with identical atom projection and opposite
  `2`-IMPLY ancilla spins.
* **Four-body-atom binarization**: Section 3.1 (`Q(X,W) ← S(X,Y), T(Y,Z), U(Z,W), V(W)`) —
  exact 3-rule right-to-left fold (`excess = 2`), concrete `AuxSupply` consumption, and
  end-to-end ground-state witness exercising both true and false atoms.
* **Transitive closure (`tc_path(4)`)**: Sections 2.1, 2.2, 3.1, 3.2 — minimal model of 9 facts,
  relevant base of 19 atoms, 18 relevant ground rules, and certified ground-state correspondence.
-/

public section

namespace Papers.arxiv_2608_04645

namespace Examples

/-! ### Constructive Fresh Auxiliary Name Supply -/

/-- Extend a base predicate set `BasePred` with `K` fresh auxiliary predicate families of
arities `0, ..., n`, suitable for signatures with variable type `Fin n`. -/
abbrev extendedSignature (BasePred : Type*) [DecidableEq BasePred] [Fintype BasePred]
    (baseArity : BasePred → ℕ) (n : ℕ) (Const : Type*) [DecidableEq Const] [Fintype Const]
    (K : ℕ) : Signature where
  Pred := BasePred ⊕ (Fin K × Fin (n + 1))
  Var := Fin n
  Const := Const
  arity
    | .inl p => baseArity p
    | .inr (_, k) => k.val

/-- Predicate classifier marking `Sum.inr` symbols as auxiliary. -/
@[expose] def isAuxPred {BasePred : Type*} {n K : ℕ} :
    BasePred ⊕ (Fin K × Fin (n + 1)) → Bool
  | .inl _ => false
  | .inr _ => true

/-- Constructive `AuxSupply` for `extendedSignature`: maps `(c, V)` to the auxiliary predicate
`(c, |V|)` applied to the sorted list of variables in `V`. -/
def mkAuxSupply (BasePred : Type*) [DecidableEq BasePred] [Fintype BasePred]
    (baseArity : BasePred → ℕ) (n : ℕ) (Const : Type*) [DecidableEq Const] [Fintype Const]
    (K : ℕ) (hK : 0 < K) :
    AuxSupply (S := extendedSignature BasePred baseArity n Const K) isAuxPred K where
  atom c V :=
    if hc : c < K then
      let vs : List (Fin n) := V.sort (· ≤ ·)
      let k : Fin (n + 1) := ⟨V.card, Nat.lt_succ_of_le (by
        simpa using Finset.card_le_univ V)⟩
      ⟨.inr (⟨c, hc⟩, k), fun i ↦
        .var (vs.get ⟨i.val, by
          have hlen : vs.length = V.card := Finset.length_sort (· ≤ ·)
          exact hlen.symm ▸ i.isLt⟩)⟩
    else
      ⟨.inr (⟨0, hK⟩, ⟨0, Nat.zero_lt_succ n⟩), fun i ↦ Fin.elim0 i⟩
  vars_eq c hc V := by
    dsimp only
    simp only [hc, ↓reduceDIte]
    ext v
    rw [Atom.mem_vars_iff (S := extendedSignature BasePred baseArity n Const K),
      Atom.hasVar_iff]
    constructor
    · rintro ⟨i, hi⟩
      have hveq : (V.sort (· ≤ ·)).get ⟨i.val, by
          have hlen : (V.sort (· ≤ ·)).length = V.card := Finset.length_sort (· ≤ ·)
          have hilt : i.val < V.card := i.isLt
          omega⟩ = v := Term.var.inj hi
      have hmem : v ∈ V.sort (· ≤ ·) := by
        rw [← hveq]
        exact List.get_mem _ _
      exact (Finset.mem_sort (· ≤ ·)).1 hmem
    · intro hv
      have hmem : v ∈ V.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).2 hv
      obtain ⟨j, hj⟩ := List.mem_iff_get.1 hmem
      have hlen : (V.sort (· ≤ ·)).length = V.card := Finset.length_sort (· ≤ ·)
      refine ⟨⟨j.val, by change j.val < V.card; have := j.isLt; omega⟩, ?_⟩
      simpa using congrArg Term.var hj
  is_aux c hc V := by
    dsimp only
    simp only [hc, ↓reduceDIte]
    rfl
  pred_inj c c' hc hc' V V' heq := by
    dsimp only at heq
    simp only [hc, hc', ↓reduceDIte] at heq
    have hpair := Sum.inr.inj heq
    have hfin := congrArg Prod.fst hpair
    exact congrArg Fin.val hfin

/-! ### Example 1: Foundedness on a Cycle (`p ← q, q ← p`, Section 3.5) -/

/-- Predicates for the 2-atom cycle program (`p ← q, q ← p`). -/
inductive CyclePred where
  /-- Predicate `p`. -/
  | p
  /-- Predicate `q`. -/
  | q
  deriving DecidableEq

/-- Finiteness of `CyclePred`. -/
instance instFintypeCyclePred : Fintype CyclePred where
  elems := {.p, .q}
  complete := fun x ↦ by cases x <;> simp

/-- Signature for the propositional cycle program (0-ary predicates `p` and `q`). -/
abbrev cycleSig : Signature where
  Pred := CyclePred
  Var := Empty
  Const := Unit
  arity _ := 0

/-- Ground atom `p`. -/
def cycP : GroundAtom cycleSig := ⟨.p, Fin.elim0⟩

/-- Ground atom `q`. -/
def cycQ : GroundAtom cycleSig := ⟨.q, Fin.elim0⟩

/-- Ground rule `p ← q`. -/
def cycRulePQ : GroundBinaryRule cycleSig := ⟨cycP, {cycQ}, by simp⟩

/-- Ground rule `q ← p`. -/
def cycRuleQP : GroundBinaryRule cycleSig := ⟨cycQ, {cycP}, by simp⟩

/-- The cycle program `{p ← q, q ← p}`. -/
def cycleProg : GroundBinaryProgram cycleSig := {cycRulePQ, cycRuleQP}

/-- Both `∅` and `{p, q}` are models of the cycle program (Section 3.5, lines 572--573). -/
theorem cycle_models :
    IsModel (GroundBinaryProgram.toProgram cycleProg) ∅ ∅ ∧
    IsModel (GroundBinaryProgram.toProgram cycleProg) ∅ {cycP, cycQ} := by
  constructor
  · rw [GroundBinaryProgram.isModel_toProgram_iff (S := cycleSig)]
    refine ⟨Finset.empty_subset _, fun gr hgr ↦ ?_⟩
    rw [GroundBinaryRule.satisfies_iff]
    simp only [cycleProg, Finset.mem_insert, Finset.mem_singleton] at hgr
    rcases hgr with rfl | rfl <;> simp [cycRulePQ, cycRuleQP]
  · rw [GroundBinaryProgram.isModel_toProgram_iff (S := cycleSig)]
    refine ⟨Finset.empty_subset _, fun gr hgr ↦ ?_⟩
    rw [GroundBinaryRule.satisfies_iff]
    simp only [cycleProg, Finset.mem_insert, Finset.mem_singleton] at hgr
    rcases hgr with rfl | rfl <;> simp [cycRulePQ, cycRuleQP]

/-- The minimal model of the cycle program is `∅` (Section 3.5, line 574). -/
theorem cycle_minimalModel :
    minimalModel (GroundBinaryProgram.toProgram cycleProg) ∅ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro g hg
  exact Finset.notMem_empty g (minimalModel_subset_of_isModel cycle_models.1 hg)

private theorem cycP_ne_cycQ : cycP ≠ cycQ := by
  intro h
  have hp := congrArg GroundAtom.pred h
  cases hp

private theorem cycRulePQ_ne_cycRuleQP :
    C3.ruleToClause cycRulePQ ≠ C3.ruleToClause cycRuleQP := by
  intro h
  have hpos := congrArg (C3.posAtoms (S := cycleSig)) h
  rw [C3.posAtoms_ruleToClause (S := cycleSig), C3.posAtoms_ruleToClause (S := cycleSig)] at hpos
  exact cycP_ne_cycQ (Finset.singleton_injective hpos)

private theorem univ_cycleSig :
    (Finset.univ : Finset (GroundAtom cycleSig)) = {cycP, cycQ} := by
  ext g
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  cases g with
  | mk pred args =>
    cases pred
    · left
      refine GroundAtom.ext rfl (heq_of_eq ?_)
      funext i; exact Fin.elim0 i
    · right
      refine GroundAtom.ext rfl (heq_of_eq ?_)
      funext i; exact Fin.elim0 i

/-- Exact physical Hamiltonian values on the cycle program at `W = 3, ε = 1`
(Section 3.5, lines 575--577): `H(∅) = -7` and `H({p, q}) = -5` (gap `2 = 2ε`). -/
theorem cycle_hamiltonian_values :
    C4.hamiltonian (C3.run cycleProg) 3 1 (C4.optConfig ∅) = -7 ∧
    C4.hamiltonian (C3.run cycleProg) 3 1 (C4.optConfig {cycP, cycQ}) = -5 := by
  have hrun : C3.run cycleProg = {C3.ruleToClause cycRulePQ, C3.ruleToClause cycRuleQP} := by
    rw [cycleProg, C3.run_insert (S := cycleSig), C3.run_singleton (S := cycleSig)]
  have hfloor : ∑ c ∈ C3.run cycleProg, (C4.clauseFloor c : ℚ) = -2 := by
    rw [hrun, Finset.sum_pair cycRulePQ_ne_cycRuleQP,
      C4.clauseFloor_ruleToClause_one cycRulePQ rfl,
      C4.clauseFloor_ruleToClause_one cycRuleQP rfl]
    norm_num
  have hcardU : (Fintype.card (GroundAtom cycleSig) : ℚ) = 2 := by
    rw [← Finset.card_univ, univ_cycleSig, Finset.card_pair cycP_ne_cycQ]
    norm_num
  have hsatEmpty : Sat (∅ : Interpretation cycleSig) (C3.run cycleProg) :=
    (C3.sat cycleProg ∅).2 cycle_models.1
  have hsatBoth : Sat ({cycP, cycQ} : Interpretation cycleSig) (C3.run cycleProg) :=
    (C3.sat cycleProg {cycP, cycQ}).2 cycle_models.2
  constructor
  · rw [C4.hamiltonian_optConfig_of_sat cycleProg ∅ hsatEmpty 3 1, hfloor, hcardU]
    norm_num
  · rw [C4.hamiltonian_optConfig_of_sat cycleProg {cycP, cycQ} hsatBoth 3 1, hfloor, hcardU,
      Finset.card_pair cycP_ne_cycQ]
    norm_num

/-- Every ground state of the compiled cycle program at `W = 3` projects onto `∅`
(joint non-vacuity witness for `C4.encode` and `exists_groundState`). -/
theorem cycle_groundState_empty :
    ∃ σ : GroundAtom cycleSig ⊕ Clause cycleSig → Bool,
      IsGroundState (C4.run (C3.run cycleProg) 3) σ ∧
        ∀ g : GroundAtom cycleSig, σ (.inl g) = false := by
  obtain ⟨σ, hσ⟩ := exists_groundState (C4.run (C3.run cycleProg) 3)
  refine ⟨σ, hσ, fun g ↦ ?_⟩
  have hiff := C4.encode cycleProg 2 3
    (by rw [cycle_minimalModel]; simp) (by omega) σ hσ g
  rw [cycle_minimalModel] at hiff
  cases h : σ (.inl g) with
  | false => rfl
  | true => exact False.elim (Finset.notMem_empty g (hiff.1 h))

/-! ### Example 2: Ancilla Tie and Non-Unique Full Ground States (Section 3.5) -/

/-- Predicates for the 3-atom ancilla-tie witness (`a ←`, `h ←`, `h ← a, b`). -/
inductive TiePred where
  /-- Atom `a` (true in minimal model). -/
  | a
  /-- Atom `b` (false in minimal model). -/
  | b
  /-- Head atom `h` (true in minimal model). -/
  | h
  deriving DecidableEq

/-- Finiteness of `TiePred`. -/
instance instFintypeTiePred : Fintype TiePred where
  elems := {.a, .b, .h}
  complete := fun x ↦ by cases x <;> simp

/-- Signature for the ancilla-tie witness. -/
abbrev tieSig : Signature where
  Pred := TiePred
  Var := Empty
  Const := Unit
  arity _ := 0

/-- Ground atom `a`. -/
def tieA : GroundAtom tieSig := ⟨.a, Fin.elim0⟩

/-- Ground atom `b`. -/
def tieB : GroundAtom tieSig := ⟨.b, Fin.elim0⟩

/-- Ground atom `h`. -/
def tieH : GroundAtom tieSig := ⟨.h, Fin.elim0⟩

private theorem tieA_ne_tieB : tieA ≠ tieB := fun h ↦ by cases congrArg GroundAtom.pred h

/-- Fact `a ←`. -/
def tieFactA : GroundBinaryRule tieSig := ⟨tieA, ∅, by simp⟩

/-- Fact `h ←`. -/
def tieFactH : GroundBinaryRule tieSig := ⟨tieH, ∅, by simp⟩

/-- `2`-IMPLY rule `h ← a, b`. -/
def tieRule2 : GroundBinaryRule tieSig := ⟨tieH, {tieA, tieB}, Finset.card_le_two⟩

/-- Program `{a ←, h ←, h ← a, b}` whose minimal model `{a, h}` makes the `2`-IMPLY gate tie
on both ancilla values. -/
def tieProg : GroundBinaryProgram tieSig := {tieFactA, tieFactH, tieRule2}

/-- Minimal model of `tieProg` is `{a, h}`. -/
theorem tieProg_minimalModel :
    minimalModel (GroundBinaryProgram.toProgram tieProg) ∅ = {tieA, tieH} := by
  rw [minimalModel_eq_iff (S := tieSig)]
  constructor
  · rw [GroundBinaryProgram.isModel_toProgram_iff (S := tieSig)]
    refine ⟨Finset.empty_subset _, fun gr hgr ↦ ?_⟩
    rw [GroundBinaryRule.satisfies_iff]
    simp only [tieProg, Finset.mem_insert, Finset.mem_singleton] at hgr
    rcases hgr with rfl | rfl | rfl <;> simp [tieFactA, tieFactH, tieRule2]
  · intro I hI
    have hI' := (GroundBinaryProgram.isModel_toProgram_iff (S := tieSig) tieProg ∅ I).1 hI
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact (GroundBinaryRule.satisfies_iff I tieFactA).1
        (hI'.2 tieFactA (by simp [tieProg])) (by simp [tieFactA])
    · exact (GroundBinaryRule.satisfies_iff I tieFactH).1
        (hI'.2 tieFactH (by simp [tieProg])) (by simp [tieFactH])

/-- Non-uniqueness of full ground-state configurations (Theorems 1 and 2, lines 566--567 and
599--601): there exist two distinct ground states of `C4.run (C3.run tieProg) 4` that share the
exact same atom projection `{a, h}` and differ on the `2`-IMPLY ancilla spin. -/
theorem ancilla_tie_nonunique_groundState :
    ∃ σ₁ σ₂ : GroundAtom tieSig ⊕ Clause tieSig → Bool,
      IsGroundState (C4.run (C3.run tieProg) 4) σ₁ ∧
      IsGroundState (C4.run (C3.run tieProg) 4) σ₂ ∧
      σ₁ ≠ σ₂ ∧
      ∀ g : GroundAtom tieSig, σ₁ (.inl g) = σ₂ (.inl g) := by
  obtain ⟨σ, hσ⟩ := exists_groundState (C4.run (C3.run tieProg) 4)
  have hproj := C4.encode tieProg 3 4
    (by rw [tieProg_minimalModel]; exact Finset.card_le_two.trans (by omega))
    (by omega) σ hσ
  have haT : σ (.inl tieA) = true := (hproj tieA).2 (by rw [tieProg_minimalModel]; simp)
  have hhT : σ (.inl tieH) = true := (hproj tieH).2 (by rw [tieProg_minimalModel]; simp)
  have hbF : σ (.inl tieB) = false := by
    cases hb : σ (.inl tieB) with
    | false => rfl
    | true =>
      have hmem := (hproj tieB).1 hb
      rw [tieProg_minimalModel, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · cases congrArg GroundAtom.pred h1
      · cases congrArg GroundAtom.pred h2
  let c := C3.ruleToClause tieRule2
  let σ₁ := Function.update σ (.inr c) false
  let σ₂ := Function.update σ (.inr c) true
  have he1 : (C4.run (C3.run tieProg) 4).energy σ₁ = (C4.run (C3.run tieProg) 4).energy σ :=
    C4.energy_update_ancilla_of_tie tieProg 4 tieRule2 tieA_ne_tieB rfl σ hhT
      (Or.inl ⟨haT, hbF⟩) false
  have he2 : (C4.run (C3.run tieProg) 4).energy σ₂ = (C4.run (C3.run tieProg) 4).energy σ :=
    C4.energy_update_ancilla_of_tie tieProg 4 tieRule2 tieA_ne_tieB rfl σ hhT
      (Or.inl ⟨haT, hbF⟩) true
  refine ⟨σ₁, σ₂, ?_, ?_, ?_, ?_⟩
  · rw [isGroundState_iff]; intro τ; rw [he1]; exact (isGroundState_iff _ _).1 hσ τ
  · rw [isGroundState_iff]; intro τ; rw [he2]; exact (isGroundState_iff _ _).1 hσ τ
  · intro heq
    have hval := congrFun heq (.inr c)
    simp [σ₁, σ₂] at hval
  · intro g
    simp [σ₁, σ₂]

/-! ### Example 3: Four-Body-Atom Binarization and Full 4-Stage Pipeline Witness -/

/-- Base predicates for the 4-body-atom example of Section 3.1:
`Q(X,W) ← S(X,Y), T(Y,Z), U(Z,W), V(W)`. -/
inductive BinExBasePred where
  /-- Head predicate `Q` (arity 2). -/
  | Q
  /-- Body predicate `S` (arity 2). -/
  | S
  /-- Body predicate `T` (arity 2). -/
  | T
  /-- Body predicate `U` (arity 2). -/
  | U
  /-- Body predicate `V` (arity 1). -/
  | V
  deriving DecidableEq

/-- Finiteness of `BinExBasePred`. -/
instance instFintypeBinExBasePred : Fintype BinExBasePred where
  elems := {.Q, .S, .T, .U, .V}
  complete := fun x ↦ by cases x <;> simp

/-- Arity of base predicates in the 4-body-atom example. -/
@[expose] def binExBaseArity : BinExBasePred → ℕ
  | .V => 1
  | _ => 2

/-- Signature for the 4-body-atom example: 4 variables `X,Y,Z,W : Fin 4`, 4 constants
`Fin 4`, and `K = 2` fresh auxiliary predicate families. -/
abbrev binExSig : Signature :=
  extendedSignature BinExBasePred binExBaseArity 4 (Fin 4) 2

/-- Concrete fuel-2 auxiliary supply for the 4-body-atom example. -/
def binExSupply : AuxSupply (S := binExSig) isAuxPred 2 :=
  mkAuxSupply BinExBasePred binExBaseArity 4 (Fin 4) 2 (by decide)

/-- Atom `Q(X, W)`. -/
def atomQ : Atom binExSig := ⟨.inl .Q, fun i ↦ if i.val = 0 then .var 0 else .var 3⟩
/-- Atom `S(X, Y)`. -/
def atomS : Atom binExSig := ⟨.inl .S, fun i ↦ if i.val = 0 then .var 0 else .var 1⟩
/-- Atom `T(Y, Z)`. -/
def atomT : Atom binExSig := ⟨.inl .T, fun i ↦ if i.val = 0 then .var 1 else .var 2⟩
/-- Atom `U(Z, W)`. -/
def atomU : Atom binExSig := ⟨.inl .U, fun i ↦ if i.val = 0 then .var 2 else .var 3⟩
/-- Atom `V(W)`. -/
def atomV : Atom binExSig := ⟨.inl .V, fun _ ↦ .var 3⟩

private theorem binEx_rule_safe : Safe atomQ {atomS, atomT, atomU, atomV} := by
  rw [safe_iff]
  intro v hv
  obtain ⟨i, hi⟩ := (Atom.hasVar_iff atomQ v).1 hv
  fin_cases i
  · have hveq : v = 0 := (Term.var.inj hi).symm
    subst hveq
    exact ⟨atomS, by simp, (Atom.hasVar_iff atomS 0).2 ⟨⟨0, by decide⟩, rfl⟩⟩
  · have hveq : v = 3 := (Term.var.inj hi).symm
    subst hveq
    exact ⟨atomV, by simp, (Atom.hasVar_iff atomV 3).2 ⟨⟨0, by decide⟩, rfl⟩⟩

/-- The 4-body-atom rule `Q(X,W) ← S(X,Y), T(Y,Z), U(Z,W), V(W)` (Section 3.1, line 292). -/
def binExRule : Rule binExSig := ⟨atomQ, {atomS, atomT, atomU, atomV}, binEx_rule_safe⟩

/-- The 4-body-atom program `{binExRule}`. -/
def binExProg : Program binExSig := {binExRule}

/-- Ground atom `Q(c₁, c₂)`. -/
def binExGroundQ (c₁ c₂ : Fin 4) : GroundAtom binExSig :=
  ⟨.inl .Q, fun i ↦ if i.val = 0 then c₁ else c₂⟩

/-- Ground atom `S(c₁, c₂)`. -/
def binExGroundS (c₁ c₂ : Fin 4) : GroundAtom binExSig :=
  ⟨.inl .S, fun i ↦ if i.val = 0 then c₁ else c₂⟩

/-- Ground atom `T(c₁, c₂)`. -/
def binExGroundT (c₁ c₂ : Fin 4) : GroundAtom binExSig :=
  ⟨.inl .T, fun i ↦ if i.val = 0 then c₁ else c₂⟩

/-- Ground atom `U(c₁, c₂)`. -/
def binExGroundU (c₁ c₂ : Fin 4) : GroundAtom binExSig :=
  ⟨.inl .U, fun i ↦ if i.val = 0 then c₁ else c₂⟩

/-- Ground atom `V(c)`. -/
def binExGroundV (c : Fin 4) : GroundAtom binExSig :=
  ⟨.inl .V, fun _ ↦ c⟩

/-- Ground EDB `{S(0,1), T(1,2), U(2,3), V(3)}`. -/
def binExEDB : Interpretation binExSig :=
  {binExGroundS 0 1, binExGroundT 1 2, binExGroundU 2 3, binExGroundV 3}

/-- The 4-body-atom rule has body cardinality `4`, so
`C1.excess (binExProg ∪ edbRules binExEDB) = 2` (genuinely requiring 2 fresh auxiliary splits). -/
theorem binEx_excess_eq_two :
    C1.excess (binExProg ∪ edbRules binExEDB) = 2 := by
  have hcard : binExRule.body.card = 4 := by
    change ({atomS, atomT, atomU, atomV} : Finset (Atom binExSig)).card = 4
    decide
  have hnotmem : binExRule ∉ edbRules binExEDB := by
    intro hmem
    obtain ⟨g, _, hgf⟩ := (mem_edbRules_iff (S := binExSig)).1 hmem
    have hbody := congrArg Rule.body hgf
    rw [GroundAtom.toFact_body] at hbody
    have h4 : (∅ : Finset (Atom binExSig)).card = 4 := hbody ▸ hcard
    simp at h4
  have hdisj : Disjoint binExProg (edbRules binExEDB) := by
    rw [binExProg, Finset.disjoint_singleton_left]
    exact hnotmem
  rw [C1.excess_union_of_disjoint hdisj, binExProg, C1.excess_singleton,
    C1.excess_edbRules (S := binExSig), hcard]

/-- Exact right-to-left binarization of `Q(X,W) ← S(X,Y), T(Y,Z), U(Z,W), V(W)` (Section 3.1,
lines 295--297): `C1.binarizeOrdered` produces 3 binary rules and consumes 2 fresh names,
with `Aux₁` carrying `{Z, W} = {2, 3}` and `Aux₂` carrying `{Y, W} = {1, 3}`. -/
theorem binEx_ordered_splits :
    let body := [atomS, atomT, atomU, atomV]
    let res := C1.binarizeOrdered binExSupply atomQ body 0
      (by simpa [body] using binEx_rule_safe) (by simp [body])
    res.1.length = 3 ∧ res.2 = 2 ∧
    (res.1.map fun br ↦ br.head.vars) =
      [({2, 3} : Finset (Fin 4)), ({1, 3} : Finset (Fin 4)), ({0, 3} : Finset (Fin 4))] ∧
    (res.1.map fun br ↦ br.head.pred) =
      [(binExSupply.atom 0 ({2, 3} : Finset (Fin 4))).pred,
       (binExSupply.atom 1 ({1, 3} : Finset (Fin 4))).pred,
       atomQ.pred] := by
  have hvarsQ : atomQ.vars = ({0, 3} : Finset (Fin 4)) := by
    ext v; rw [Atom.mem_vars_iff (S := binExSig), Atom.hasVar_iff]
    fin_cases v <;> simp [atomQ, binExBaseArity, Fin.exists_fin_two]
  have hvarsS : atomS.vars = ({0, 1} : Finset (Fin 4)) := by
    ext v; rw [Atom.mem_vars_iff (S := binExSig), Atom.hasVar_iff]
    fin_cases v <;> simp [atomS, binExBaseArity, Fin.exists_fin_two]
  have hvarsT : atomT.vars = ({1, 2} : Finset (Fin 4)) := by
    ext v; rw [Atom.mem_vars_iff (S := binExSig), Atom.hasVar_iff]
    fin_cases v <;> simp [atomT, binExBaseArity, Fin.exists_fin_two]
  have hvarsU : atomU.vars = ({2, 3} : Finset (Fin 4)) := by
    ext v; rw [Atom.mem_vars_iff (S := binExSig), Atom.hasVar_iff]
    fin_cases v <;> simp [atomU, binExBaseArity, Fin.exists_fin_two]
  have hvarsV : atomV.vars = ({3} : Finset (Fin 4)) := by
    ext v; rw [Atom.mem_vars_iff (S := binExSig), Atom.hasVar_iff]
    fin_cases v <;> simp [atomV, binExBaseArity]
  have hfour := C1.binarizeOrdered_four binExSupply atomQ atomS atomT atomU atomV 0
    (by simpa using binEx_rule_safe) (by decide)
  dsimp only at hfour ⊢
  obtain ⟨hlen, hsnd, hheads, _⟩ := hfour
  have hV1 : (atomU.vars ∪ atomV.vars) ∩ (atomQ.vars ∪ (atomS.vars ∪ atomT.vars)) =
      ({2, 3} : Finset (Fin 4)) := by
    rw [hvarsQ, hvarsS, hvarsT, hvarsU, hvarsV]; decide
  have ha1vars : (binExSupply.atom 0 ({2, 3} : Finset (Fin 4))).vars = ({2, 3} : Finset (Fin 4)) :=
    binExSupply.vars_eq 0 (by decide) _
  have hV2 : (atomT.vars ∪ (binExSupply.atom 0 ({2, 3} : Finset (Fin 4))).vars) ∩
      (atomQ.vars ∪ atomS.vars) = ({1, 3} : Finset (Fin 4)) := by
    rw [ha1vars, hvarsQ, hvarsS, hvarsT]; decide
  have ha2vars : (binExSupply.atom 1 ({1, 3} : Finset (Fin 4))).vars = ({1, 3} : Finset (Fin 4)) :=
    binExSupply.vars_eq 1 (by decide) _
  rw [hV1, hV2] at hheads
  refine ⟨hlen, hsnd, ?_, ?_⟩
  · have hmap : ((C1.binarizeOrdered binExSupply atomQ [atomS, atomT, atomU, atomV] 0
        (by simpa using binEx_rule_safe) (by decide)).1.map fun br ↦ br.head.vars) =
        ((C1.binarizeOrdered binExSupply atomQ [atomS, atomT, atomU, atomV] 0
          (by simpa using binEx_rule_safe) (by decide)).1.map fun br ↦ br.head).map
          (Atom.vars (S := binExSig)) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, hheads]
    simp [ha1vars, ha2vars, hvarsQ]
  · have hmap : ((C1.binarizeOrdered binExSupply atomQ [atomS, atomT, atomU, atomV] 0
        (by simpa using binEx_rule_safe) (by decide)).1.map fun br ↦ br.head.pred) =
        ((C1.binarizeOrdered binExSupply atomQ [atomS, atomT, atomU, atomV] 0
          (by simpa using binEx_rule_safe) (by decide)).1.map fun br ↦ br.head).map Atom.pred := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, hheads]
    simp

/-- Minimal model of `(binExProg, binExEDB)` is `insert Q(0,3) binExEDB`. -/
theorem binEx_minimalModel :
    minimalModel binExProg binExEDB = insert (binExGroundQ 0 3) binExEDB := by
  set q03 := binExGroundQ 0 3
  rw [minimalModel_eq_iff (S := binExSig)]
  constructor
  · rw [isModel_iff (S := binExSig)]
    refine ⟨Finset.subset_insert q03 binExEDB, fun r hr ↦ ?_⟩
    rw [binExProg, Finset.mem_singleton] at hr
    subst hr
    rw [Rule.satisfies_iff (S := binExSig)]
    intro θ hbody
    have hS := hbody atomS (by simp [binExRule])
    have hV := hbody atomV (by simp [binExRule])
    have hSmem : atomS.applyOn (binExRule.body_vars_subset (by simp [binExRule])) θ =
        binExGroundS 0 1 := by
      simp only [binExEDB, q03, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with h | h | h | h | h
      · exfalso; have := congrArg GroundAtom.pred h; simp [atomS, binExGroundQ] at this
      · exact h
      · exfalso; have := congrArg GroundAtom.pred h; simp [atomS, binExGroundT] at this
      · exfalso; have := congrArg GroundAtom.pred h; simp [atomS, binExGroundU] at this
      · exfalso; have := congrArg GroundAtom.pred h; simp [atomS, binExGroundV] at this
    have hVmem : atomV.applyOn (binExRule.body_vars_subset (by simp [binExRule])) θ =
        binExGroundV 3 := by
      simp only [binExEDB, q03, Finset.mem_insert, Finset.mem_singleton] at hV
      rcases hV with h | h | h | h | h
      · exfalso; have := congrArg GroundAtom.pred h; simp [atomV, binExGroundQ] at this
      · exfalso; have := congrArg GroundAtom.pred h; simp [atomV, binExGroundS] at this
      · exfalso; have := congrArg GroundAtom.pred h; simp [atomV, binExGroundT] at this
      · exfalso; have := congrArg GroundAtom.pred h; simp [atomV, binExGroundU] at this
      · exact h
    have hv0 : θ ⟨0, binExRule.body_vars_subset (by simp [binExRule])
        (atomS.mem_vars_of_eq_var (i := ⟨0, by decide⟩) rfl)⟩ = 0 := by
      have hval := Atom.applyOn_eq_imp_val_eq (a := atomS)
        (binExRule.body_vars_subset (by simp [binExRule]))
        (binExRule.body_vars_subset (by simp [binExRule]))
        θ (fun v ↦ if v.1 = 0 then 0 else 1) (by
          rw [hSmem]
          symm
          exact Atom.applyOn_eq_mk atomS _ _ _
            (fun i v hv ↦ by
              fin_cases i
              · cases Term.var.inj hv; rfl
              · cases Term.var.inj hv; rfl)
            (fun i c hc ↦ by fin_cases i <;> cases hc))
        0 (atomS.mem_vars_of_eq_var (i := ⟨0, by decide⟩) rfl)
      simpa using hval
    have hv3 : θ ⟨3, binExRule.body_vars_subset (by simp [binExRule])
        (atomV.mem_vars_of_eq_var (i := ⟨0, by decide⟩) rfl)⟩ = 3 := by
      have hval := Atom.applyOn_eq_imp_val_eq (a := atomV)
        (binExRule.body_vars_subset (by simp [binExRule]))
        (binExRule.body_vars_subset (by simp [binExRule]))
        θ (fun _ ↦ 3) (by
          rw [hVmem]
          symm
          exact Atom.applyOn_eq_mk atomV _ _ _
            (fun i v hv ↦ by fin_cases i; cases Term.var.inj hv; rfl)
            (fun i c hc ↦ by fin_cases i; cases hc))
        3 (atomV.mem_vars_of_eq_var (i := ⟨0, by decide⟩) rfl)
      simpa using hval
    have hhead : binExRule.head.applyOn binExRule.head_vars_subset θ = q03 := by
      exact Atom.applyOn_eq_mk atomQ binExRule.head_vars_subset θ _
        (fun i v hv ↦ by
          fin_cases i
          · cases Term.var.inj hv; simpa using hv0
          · cases Term.var.inj hv; simpa using hv3)
        (fun i c hc ↦ by fin_cases i <;> cases hc)
    rw [hhead]
    exact Finset.mem_insert_self q03 binExEDB
  · intro I hI
    have hI' := (isModel_iff binExProg binExEDB I).1 hI
    intro g hg
    rcases Finset.mem_insert.1 hg with rfl | hgE
    · have hsat := (Rule.satisfies_iff I binExRule).1
        (hI'.2 binExRule (Finset.mem_singleton_self _))
      let θ : Valuation binExSig binExRule.vars := fun v ↦ v.1
      have hbody : ∀ a (ha : a ∈ binExRule.body),
          a.applyOn (binExRule.body_vars_subset ha) θ ∈ I := by
        intro a ha
        simp only [binExRule, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · apply hI'.1
          have heq : atomS.applyOn (binExRule.body_vars_subset ha) θ = binExGroundS 0 1 :=
            Atom.applyOn_eq_mk atomS _ θ _
              (fun i v hv ↦ by fin_cases i <;> cases Term.var.inj hv <;> rfl)
              (fun i c hc ↦ by fin_cases i <;> cases hc)
          rw [heq]; simp [binExEDB]
        · apply hI'.1
          have heq : atomT.applyOn (binExRule.body_vars_subset ha) θ = binExGroundT 1 2 :=
            Atom.applyOn_eq_mk atomT _ θ _
              (fun i v hv ↦ by fin_cases i <;> cases Term.var.inj hv <;> rfl)
              (fun i c hc ↦ by fin_cases i <;> cases hc)
          rw [heq]; simp [binExEDB]
        · apply hI'.1
          have heq : atomU.applyOn (binExRule.body_vars_subset ha) θ = binExGroundU 2 3 :=
            Atom.applyOn_eq_mk atomU _ θ _
              (fun i v hv ↦ by fin_cases i <;> cases Term.var.inj hv <;> rfl)
              (fun i c hc ↦ by fin_cases i <;> cases hc)
          rw [heq]; simp [binExEDB]
        · apply hI'.1
          have heq : atomV.applyOn (binExRule.body_vars_subset ha) θ = binExGroundV 3 :=
            Atom.applyOn_eq_mk atomV _ θ _
              (fun i v hv ↦ by fin_cases i; cases Term.var.inj hv; rfl)
              (fun i c hc ↦ by fin_cases i; cases hc)
          rw [heq]; simp [binExEDB]
      have hfire := hsat θ hbody
      have hhead : binExRule.head.applyOn binExRule.head_vars_subset θ = q03 :=
        Atom.applyOn_eq_mk atomQ binExRule.head_vars_subset θ _
          (fun i v hv ↦ by fin_cases i <;> cases Term.var.inj hv <;> rfl)
          (fun i c hc ↦ by fin_cases i <;> cases hc)
      rwa [hhead] at hfire
    · exact hI'.1 hgE

/-- End-to-end joint-hypothesis non-vacuity witness for the full 4-stage pipeline
(`C1.correct`, `C2.correct`, `C3.sat`, `C3.minOnes`, `C4.encode`, `C4.twolocal`,
`C4.pipeline_correct_relevant_edb`, and `exists_groundState`) on the 4-body-atom program
that genuinely consumes 2 fresh auxiliary predicates and exercises both true (`Q(0,3)`)
and false (`Q(3,0)`) ground-state atoms (Appendix A, lines 948--953). -/
theorem binEx_end_to_end_witness :
    ∃ (hP : ∀ ρ ∈ binExProg ∪ edbRules binExEDB,
        isAuxPred ρ.head.pred = false ∧ ∀ a ∈ ρ.body, isAuxPred a.pred = false)
      (hK : C1.excess (binExProg ∪ edbRules binExEDB) ≤ 2)
      (σ : GroundAtom binExSig ⊕ Clause binExSig → Bool),
      let Pgnd := C2.run (C1.run binExSupply (binExProg ∪ edbRules binExEDB) hP hK)
      let W : ℤ := ((C2.relevantBase Pgnd).card : ℤ) + 1
      IsGroundState (C4.run (C3.run Pgnd) W) σ ∧
      IsTwoLocal (fun τ ↦ ((C4.run (C3.run Pgnd) W).energy τ : ℚ)) ∧
      σ (.inl (binExGroundQ 0 3)) = true ∧
      σ (.inl (binExGroundQ 3 0)) = false := by
  have hP : ∀ ρ ∈ binExProg ∪ edbRules binExEDB,
      isAuxPred ρ.head.pred = false ∧ ∀ a ∈ ρ.body, isAuxPred a.pred = false := by
    intro ρ hρ
    rcases Finset.mem_union.1 hρ with h1 | h2
    · rw [binExProg, Finset.mem_singleton] at h1
      subst h1
      refine ⟨rfl, fun a ha ↦ ?_⟩
      simp only [binExRule, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> rfl
    · obtain ⟨g, hg, rfl⟩ := (mem_edbRules_iff (S := binExSig)).1 h2
      refine ⟨?_, fun _ ha ↦ by
        rw [GroundAtom.toFact_body] at ha
        exact False.elim (Finset.notMem_empty _ ha)⟩
      rw [GroundAtom.toFact_head]
      simp only [binExEDB, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> rfl
  have hK : C1.excess (binExProg ∪ edbRules binExEDB) ≤ 2 := by
    rw [binEx_excess_eq_two]
  set Pgnd := C2.run (C1.run binExSupply (binExProg ∪ edbRules binExEDB) hP hK)
  set W : ℤ := ((C2.relevantBase Pgnd).card : ℤ) + 1
  obtain ⟨σ, hσ⟩ := exists_groundState (C4.run (C3.run Pgnd) W)
  have hcor := C4.pipeline_correct_relevant_edb binExSupply binExProg binExEDB hP hK σ hσ
  refine ⟨hP, hK, σ, hσ, C4.twolocal Pgnd W, ?_, ?_⟩
  · exact (hcor (binExGroundQ 0 3) rfl).2
      (by rw [binEx_minimalModel]; exact Finset.mem_insert_self _ _)
  · cases hval : σ (.inl (binExGroundQ 3 0)) with
    | false => rfl
    | true =>
      exfalso
      have hmem := (hcor (binExGroundQ 3 0) rfl).1 hval
      rw [binEx_minimalModel] at hmem
      simp only [binExEDB, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h
      · have h0 := congrFun (GroundAtom.args_eq_of_eq h) ⟨0, by decide⟩
        cases h0
      · cases congrArg GroundAtom.pred h
      · cases congrArg GroundAtom.pred h
      · cases congrArg GroundAtom.pred h
      · cases congrArg GroundAtom.pred h

/-! ### Example 4: Running Transitive Closure Example (`tc_path(4)`, Sections 2--3) -/

/-- Predicates for the transitive closure running example (`Edge`, `Reach`). -/
inductive TCPred where
  /-- Extensional edge relation `Edge`. -/
  | edge
  /-- Intensional reachability relation `Reach`. -/
  | reach
  deriving DecidableEq

/-- Finiteness of `TCPred`. -/
instance instFintypeTCPred : Fintype TCPred where
  elems := {.edge, .reach}
  complete := fun x ↦ by cases x <;> simp

/-- Signature for `tc_path(4)`: binary predicates `Edge, Reach`, 3 variables `X,Y,Z`,
and 4 constants `a,b,c,d : Fin 4`. -/
abbrev tcSig : Signature where
  Pred := TCPred
  Var := Fin 3
  Const := Fin 4
  arity _ := 2

/-- Helper to construct a ground `Edge(x, y)` or `Reach(x, y)` atom. -/
def tcGround (p : TCPred) (x y : Fin 4) : GroundAtom tcSig :=
  ⟨p, fun i ↦ if i.val = 0 then x else y⟩

/-- Helper to construct a variable atom `p(v₁, v₂)` in `tcSig`. -/
def tcAtom (p : TCPred) (v₁ v₂ : Fin 3) : Atom tcSig :=
  ⟨p, fun i ↦ if i.val = 0 then .var v₁ else .var v₂⟩

/-- Base rule `Reach(X, Y) ← Edge(X, Y)` (Section 2.1, line 185). -/
def tcRule1 : BinaryRule tcSig where
  head := tcAtom .reach 0 1
  body := {tcAtom .edge 0 1}
  safe := by
    rw [safe_iff]
    intro v hv
    obtain ⟨i, hi⟩ := (Atom.hasVar_iff _ v).1 hv
    exact ⟨tcAtom .edge 0 1, Finset.mem_singleton_self _, (Atom.hasVar_iff _ v).2 ⟨i, hi⟩⟩
  card_body_le := by simp

/-- Recursive rule `Reach(X, Z) ← Edge(X, Y), Reach(Y, Z)` (Section 2.1, line 187). -/
def tcRule2 : BinaryRule tcSig where
  head := tcAtom .reach 0 2
  body := {tcAtom .edge 0 1, tcAtom .reach 1 2}
  safe := by
    rw [safe_iff]
    intro v hv
    obtain ⟨i, hi⟩ := (Atom.hasVar_iff _ v).1 hv
    fin_cases i
    · have h0 : v = 0 := (Term.var.inj hi).symm
      subst h0
      exact ⟨tcAtom .edge 0 1, by simp, (Atom.hasVar_iff (tcAtom .edge 0 1) 0).2 ⟨0, rfl⟩⟩
    · have h2 : v = 2 := (Term.var.inj hi).symm
      subst h2
      exact ⟨tcAtom .reach 1 2, by simp, (Atom.hasVar_iff (tcAtom .reach 1 2) 2).2 ⟨1, rfl⟩⟩
  card_body_le := Finset.card_le_two

/-- The transitive closure binary program `P_0`. -/
def tcBinProg : BinaryProgram tcSig := {tcRule1, tcRule2}

/-- The path EDB `D_0 = {Edge(0,1), Edge(1,2), Edge(2,3)}` (Section 2.2, line 215). -/
def tcEDB : Interpretation tcSig :=
  {tcGround .edge 0 1, tcGround .edge 1 2, tcGround .edge 2 3}

/-- The 9-atom minimal model of `(P_0, D_0)`: 3 edges + 6 reachability facts
(Section 2.2, lines 216--219). -/
def tcExpectedModel : Interpretation tcSig :=
  {tcGround .edge 0 1, tcGround .edge 1 2, tcGround .edge 2 3,
   tcGround .reach 0 1, tcGround .reach 1 2, tcGround .reach 2 3,
   tcGround .reach 0 2, tcGround .reach 1 3, tcGround .reach 0 3}

/-- `tcExpectedModel` contains exactly 9 facts (3 edges + 6 derived reach facts). -/
theorem tcExpectedModel_card : tcExpectedModel.card = 9 := by
  decide

private theorem tcGround_args_eq {p : TCPred} {x₁ y₁ x₂ y₂ : Fin 4}
    (h : tcGround p x₁ y₁ = tcGround p x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hf := GroundAtom.args_eq_of_eq h
  exact ⟨congrFun hf 0, congrFun hf 1⟩

private theorem tcAtom_applyOn_eq (p : TCPred) (v₁ v₂ : Fin 3) {V : Finset (Fin 3)}
    (ha : (tcAtom p v₁ v₂).vars ⊆ V) (θ : Valuation tcSig V) :
    (tcAtom p v₁ v₂).applyOn ha θ =
      tcGround p
        (θ ⟨v₁, ha ((tcAtom p v₁ v₂).mem_vars_of_eq_var (i := 0) rfl)⟩)
        (θ ⟨v₂, ha ((tcAtom p v₁ v₂).mem_vars_of_eq_var (i := 1) rfl)⟩) := by
  exact Atom.applyOn_eq_mk (tcAtom p v₁ v₂) ha θ _
    (fun i v hv ↦ by
      fin_cases i
      · cases Term.var.inj hv; rfl
      · cases Term.var.inj hv; rfl)
    (fun i c hc ↦ by fin_cases i <;> cases hc)

/-- The minimal model of `tc_path(4)` is `tcExpectedModel` (9 facts). -/
theorem tc_minimalModel :
    minimalModel (BinaryProgram.toProgram tcBinProg) tcEDB = tcExpectedModel := by
  have hmem_iff : ∀ g : GroundAtom tcSig, g ∈ tcExpectedModel ↔
      (g.pred = .edge ∧ (g.args 0).val + 1 = (g.args 1).val) ∨
      (g.pred = .reach ∧ (g.args 0).val < (g.args 1).val) := by
    intro g
    cases g with
    | mk p f =>
      have hf : f = fun i ↦ if i.val = 0 then f 0 else f 1 := by
        funext i; fin_cases i <;> rfl
      rw [hf]
      generalize f 0 = x
      generalize f 1 = y
      cases p <;> fin_cases x <;> fin_cases y <;> decide
  rw [minimalModel_eq_iff (S := tcSig)]
  constructor
  · rw [isModel_iff (S := tcSig)]
    refine ⟨by decide, fun r hr ↦ ?_⟩
    obtain ⟨br, hbr, rfl⟩ := (mem_toProgram_iff (S := tcSig)).1 hr
    simp only [tcBinProg, Finset.mem_insert, Finset.mem_singleton] at hbr
    rcases hbr with rfl | rfl
    · rw [Rule.satisfies_iff (S := tcSig)]
      intro θ hbody
      have he := hbody (tcAtom .edge 0 1) (by simp [tcRule1])
      rw [tcAtom_applyOn_eq] at he
      have hspec := (hmem_iff _).1 he
      have hhead : tcRule1.toRule.head.applyOn tcRule1.toRule.head_vars_subset θ =
          tcGround .reach
            (θ ⟨0, tcRule1.toRule.head_vars_subset
              (by
                rw [BinaryRule.toRule_head]
                exact (tcAtom .reach 0 1).mem_vars_of_eq_var (i := 0) rfl)⟩)
            (θ ⟨1, tcRule1.toRule.head_vars_subset
              (by
                rw [BinaryRule.toRule_head]
                exact (tcAtom .reach 0 1).mem_vars_of_eq_var (i := 1) rfl)⟩) := by
        rw [Atom.applyOn_eq_of_eq (show tcRule1.toRule.head = tcAtom .reach 0 1 from
          tcRule1.toRule_head) _ (by simpa [tcRule1] using tcRule1.toRule.head_vars_subset)]
        exact tcAtom_applyOn_eq .reach 0 1 _ θ
      rw [hhead, hmem_iff]
      rcases hspec with ⟨_, hlt⟩ | ⟨hp, _⟩
      · right
        exact ⟨rfl, Nat.lt_of_succ_le (le_of_eq hlt)⟩
      · cases hp
    · rw [Rule.satisfies_iff (S := tcSig)]
      intro θ hbody
      have he := hbody (tcAtom .edge 0 1) (by simp [tcRule2])
      have hr' := hbody (tcAtom .reach 1 2) (by simp [tcRule2])
      rw [tcAtom_applyOn_eq] at he hr'
      have hspecE := (hmem_iff _).1 he
      have hspecR := (hmem_iff _).1 hr'
      have hhead : tcRule2.toRule.head.applyOn tcRule2.toRule.head_vars_subset θ =
          tcGround .reach
            (θ ⟨0, tcRule2.toRule.head_vars_subset
              (by
                rw [BinaryRule.toRule_head]
                exact (tcAtom .reach 0 2).mem_vars_of_eq_var (i := 0) rfl)⟩)
            (θ ⟨2, tcRule2.toRule.head_vars_subset
              (by
                rw [BinaryRule.toRule_head]
                exact (tcAtom .reach 0 2).mem_vars_of_eq_var (i := 1) rfl)⟩) := by
        rw [Atom.applyOn_eq_of_eq (show tcRule2.toRule.head = tcAtom .reach 0 2 from
          tcRule2.toRule_head) _ (by simpa [tcRule2] using tcRule2.toRule.head_vars_subset)]
        exact tcAtom_applyOn_eq .reach 0 2 _ θ
      rw [hhead, hmem_iff]
      rcases hspecE with ⟨_, hxy⟩ | ⟨hp, _⟩
      · rcases hspecR with ⟨hp', _⟩ | ⟨_, hyz⟩
        · cases hp'
        · right
          refine ⟨rfl, ?_⟩
          have hxy' : (θ ⟨0, _⟩).val + 1 = (θ ⟨1, _⟩).val := hxy
          have hyz' : (θ ⟨1, _⟩).val < (θ ⟨2, _⟩).val := hyz
          change (θ ⟨0, _⟩).val < (θ ⟨2, _⟩).val
          omega
      · cases hp
  · intro I hI
    have hI' := (isModel_iff _ tcEDB I).1 hI
    have hE01 : tcGround .edge 0 1 ∈ I := hI'.1 (by simp [tcEDB])
    have hE12 : tcGround .edge 1 2 ∈ I := hI'.1 (by simp [tcEDB])
    have hE23 : tcGround .edge 2 3 ∈ I := hI'.1 (by simp [tcEDB])
    have fire1 : ∀ x y : Fin 4, tcGround .edge x y ∈ I → tcGround .reach x y ∈ I := by
      intro x y hxy
      have hsat := (Rule.satisfies_iff I tcRule1.toRule).1
        (hI'.2 tcRule1.toRule
          ((mem_toProgram_iff (S := tcSig)).2 ⟨tcRule1, by simp [tcBinProg], rfl⟩))
      let θ : Valuation tcSig tcRule1.toRule.vars := fun v ↦ if v.1 = 0 then x else y
      have hb : ∀ a (ha : a ∈ tcRule1.toRule.body),
          a.applyOn (tcRule1.toRule.body_vars_subset ha) θ ∈ I := by
        intro a ha
        rw [BinaryRule.toRule_body] at ha
        simp only [tcRule1, Finset.mem_singleton] at ha
        subst ha
        rw [tcAtom_applyOn_eq]
        simpa [θ] using hxy
      have hres := hsat θ hb
      have hhead : tcRule1.toRule.head.applyOn tcRule1.toRule.head_vars_subset θ =
          tcGround .reach x y := by
        rw [Atom.applyOn_eq_of_eq (show tcRule1.toRule.head = tcAtom .reach 0 1 from
          tcRule1.toRule_head) _ (by simpa [tcRule1] using tcRule1.toRule.head_vars_subset)]
        simpa [θ] using tcAtom_applyOn_eq .reach 0 1 _ θ
      rwa [hhead] at hres
    have fire2 : ∀ x y z : Fin 4,
        tcGround .edge x y ∈ I → tcGround .reach y z ∈ I → tcGround .reach x z ∈ I := by
      intro x y z hxy hyz
      have hsat := (Rule.satisfies_iff I tcRule2.toRule).1
        (hI'.2 tcRule2.toRule
          ((mem_toProgram_iff (S := tcSig)).2 ⟨tcRule2, by simp [tcBinProg], rfl⟩))
      let θ : Valuation tcSig tcRule2.toRule.vars :=
        fun v ↦ if v.1 = 0 then x else if v.1 = 1 then y else z
      have hb : ∀ a (ha : a ∈ tcRule2.toRule.body),
          a.applyOn (tcRule2.toRule.body_vars_subset ha) θ ∈ I := by
        intro a ha
        rw [BinaryRule.toRule_body] at ha
        simp only [tcRule2, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · rw [tcAtom_applyOn_eq]; simpa [θ] using hxy
        · rw [tcAtom_applyOn_eq]; simpa [θ] using hyz
      have hres := hsat θ hb
      have hhead : tcRule2.toRule.head.applyOn tcRule2.toRule.head_vars_subset θ =
          tcGround .reach x z := by
        rw [Atom.applyOn_eq_of_eq (show tcRule2.toRule.head = tcAtom .reach 0 2 from
          tcRule2.toRule_head) _ (by simpa [tcRule2] using tcRule2.toRule.head_vars_subset)]
        simpa [θ] using tcAtom_applyOn_eq .reach 0 2 _ θ
      rwa [hhead] at hres
    have hR01 := fire1 0 1 hE01
    have hR12 := fire1 1 2 hE12
    have hR23 := fire1 2 3 hE23
    have hR02 := fire2 0 1 2 hE01 hR12
    have hR13 := fire2 1 2 3 hE12 hR23
    have hR03 := fire2 0 1 3 hE01 hR13
    intro g hg
    simp only [tcExpectedModel, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- On `tc_path(4)`, Stage 2 produces a relevant base of exactly 19 atoms (3 edges + 16 ground
`Reach` atoms) and exactly 18 relevant ground rules (3 EDB facts + 3 instances of `r₁` + 12
instances of `r₂`) (Section 3.2, lines 355--360). -/
theorem tc_grounding_counts :
    (C2.relevantBase (C2.runWithEDB tcBinProg tcEDB)).card = 19 ∧
    (C2.runWithEDB tcBinProg tcEDB).card = 18 := by
  let targetRel : Interpretation tcSig :=
    tcEDB ∪ Finset.univ.filter fun g : GroundAtom tcSig ↦ g.pred = .reach
  have hrel : C2.binRelevantBase (tcBinProg ∪ edbBinaryRules tcEDB) = targetRel := by
    ext g
    rw [C2.mem_binRelevantBase_iff (S := tcSig)]
    simp only [targetRel, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨r, hr, hemp, hhead⟩ | ⟨r, hr, hne, hpred⟩)
      · left
        rcases hr with hr1 | hr2
        · simp only [tcBinProg, Finset.mem_insert, Finset.mem_singleton] at hr1
          rcases hr1 with rfl | rfl <;> simp [tcRule1, tcRule2] at hemp
        · obtain ⟨d, hd, rfl⟩ := (mem_edbBinaryRules_iff (S := tcSig)).1 hr2
          rw [GroundAtom.toBinaryFact_head] at hhead
          have hdg : d = g := GroundAtom.toAtom_injective hhead
          rwa [← hdg]
      · right
        rcases hr with hr1 | hr2
        · simp only [tcBinProg, Finset.mem_insert, Finset.mem_singleton] at hr1
          rcases hr1 with rfl | rfl <;> exact hpred.symm
        · obtain ⟨d, _, rfl⟩ := (mem_edbBinaryRules_iff (S := tcSig)).1 hr2
          simp at hne
    · rintro (hgE | hgR)
      · left
        exact ⟨g.toBinaryFact, Or.inr ((mem_edbBinaryRules_iff (S := tcSig)).2 ⟨g, hgE, rfl⟩),
          GroundAtom.toBinaryFact_body g, GroundAtom.toBinaryFact_head g⟩
      · right
        exact ⟨tcRule1, Or.inl (by simp [tcBinProg]),
          by simp only [tcRule1, Finset.singleton_nonempty], hgR.symm⟩
  let facts : GroundBinaryProgram tcSig :=
    {⟨tcGround .edge 0 1, ∅, by simp⟩,
     ⟨tcGround .edge 1 2, ∅, by simp⟩,
     ⟨tcGround .edge 2 3, ∅, by simp⟩}
  let r1s : GroundBinaryProgram tcSig :=
    {⟨tcGround .reach 0 1, {tcGround .edge 0 1}, by simp⟩,
     ⟨tcGround .reach 1 2, {tcGround .edge 1 2}, by simp⟩,
     ⟨tcGround .reach 2 3, {tcGround .edge 2 3}, by simp⟩}
  let r2s : GroundBinaryProgram tcSig :=
    (Finset.univ : Finset (Fin 4)).biUnion fun z ↦
      {⟨tcGround .reach 0 z, {tcGround .edge 0 1, tcGround .reach 1 z}, Finset.card_le_two⟩,
       ⟨tcGround .reach 1 z, {tcGround .edge 1 2, tcGround .reach 2 z}, Finset.card_le_two⟩,
       ⟨tcGround .reach 2 z, {tcGround .edge 2 3, tcGround .reach 3 z}, Finset.card_le_two⟩}
  have hrun_eq : C2.runWithEDB tcBinProg tcEDB = facts ∪ r1s ∪ r2s := by
    ext gr
    rw [C2.mem_runWithEDB_iff (S := tcSig), C2.mem_run_iff (S := tcSig), hrel]
    constructor
    · rintro ⟨⟨r, hr, θ, rfl⟩, hbodyRel, _⟩
      rcases Finset.mem_union.1 hr with hrP | hrE
      · simp only [tcBinProg, Finset.mem_insert, Finset.mem_singleton] at hrP
        rcases hrP with rfl | rfl
        · let x := θ ⟨0, tcRule1.toRule.body_vars_subset (by simp [tcRule1])
            ((tcAtom .edge 0 1).mem_vars_of_eq_var (i := 0) rfl)⟩
          let y := θ ⟨1, tcRule1.toRule.body_vars_subset (by simp [tcRule1])
            ((tcAtom .edge 0 1).mem_vars_of_eq_var (i := 1) rfl)⟩
          have hgrEq : C2.groundInstance tcRule1 θ =
              ⟨tcGround .reach x y, {tcGround .edge x y}, by simp⟩ := by
            apply GroundBinaryRule.ext
            · rw [C2.groundInstance_head (S := tcSig),
                Atom.applyOn_eq_of_eq tcRule1.toRule_head _
                  (by simpa using tcRule1.toRule.head_vars_subset)]
              exact tcAtom_applyOn_eq .reach 0 1 _ θ
            · ext g
              rw [C2.mem_groundInstance_body_iff (S := tcSig)]
              simp only [BinaryRule.toRule_body, tcRule1, Finset.mem_singleton]
              constructor
              · rintro ⟨a, rfl, rfl⟩
                exact tcAtom_applyOn_eq .edge 0 1 _ θ
              · rintro rfl
                exact ⟨tcAtom .edge 0 1, rfl, tcAtom_applyOn_eq .edge 0 1 _ θ⟩
          rw [hgrEq] at hbodyRel ⊢
          have heRel := hbodyRel (tcGround .edge x y) (Finset.mem_singleton_self _)
          rcases Finset.mem_union.1 heRel with heEDB | heR
          · simp only [tcEDB, Finset.mem_insert, Finset.mem_singleton] at heEDB
            rcases heEDB with h | h | h
            · obtain ⟨hx, hy⟩ := tcGround_args_eq h
              rw [hx, hy]
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [r1s]))
            · obtain ⟨hx, hy⟩ := tcGround_args_eq h
              rw [hx, hy]
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [r1s]))
            · obtain ⟨hx, hy⟩ := tcGround_args_eq h
              rw [hx, hy]
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [r1s]))
          · simp [tcGround] at heR
        · let x := θ ⟨0, tcRule2.toRule.body_vars_subset (by simp [tcRule2])
            ((tcAtom .edge 0 1).mem_vars_of_eq_var (i := 0) rfl)⟩
          let y := θ ⟨1, tcRule2.toRule.body_vars_subset (by simp [tcRule2])
            ((tcAtom .edge 0 1).mem_vars_of_eq_var (i := 1) rfl)⟩
          let z := θ ⟨2, tcRule2.toRule.body_vars_subset (by simp [tcRule2])
            ((tcAtom .reach 1 2).mem_vars_of_eq_var (i := 1) rfl)⟩
          have hgrEq : C2.groundInstance tcRule2 θ =
              ⟨tcGround .reach x z, {tcGround .edge x y, tcGround .reach y z},
                Finset.card_le_two⟩ := by
            apply GroundBinaryRule.ext
            · rw [C2.groundInstance_head (S := tcSig),
                Atom.applyOn_eq_of_eq tcRule2.toRule_head _
                  (by simpa using tcRule2.toRule.head_vars_subset)]
              exact tcAtom_applyOn_eq .reach 0 2 _ θ
            · ext g
              rw [C2.mem_groundInstance_body_iff (S := tcSig)]
              simp only [BinaryRule.toRule_body, tcRule2, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨a, rfl | rfl, rfl⟩
                · left; exact tcAtom_applyOn_eq .edge 0 1 _ θ
                · right; exact tcAtom_applyOn_eq .reach 1 2 _ θ
              · rintro (rfl | rfl)
                · exact ⟨tcAtom .edge 0 1, Or.inl rfl, tcAtom_applyOn_eq .edge 0 1 _ θ⟩
                · exact ⟨tcAtom .reach 1 2, Or.inr rfl, tcAtom_applyOn_eq .reach 1 2 _ θ⟩
          rw [hgrEq] at hbodyRel ⊢
          have heRel := hbodyRel (tcGround .edge x y) (Finset.mem_insert_self _ _)
          rcases Finset.mem_union.1 heRel with heEDB | heR
          · simp only [tcEDB, Finset.mem_insert, Finset.mem_singleton] at heEDB
            rcases heEDB with h | h | h
            · obtain ⟨hx, hy⟩ := tcGround_args_eq h
              rw [hx, hy]
              exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z, Finset.mem_univ z, by simp⟩)
            · obtain ⟨hx, hy⟩ := tcGround_args_eq h
              rw [hx, hy]
              exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z, Finset.mem_univ z, by simp⟩)
            · obtain ⟨hx, hy⟩ := tcGround_args_eq h
              rw [hx, hy]
              exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z, Finset.mem_univ z, by simp⟩)
          · simp [tcGround] at heR
      · obtain ⟨d, hd, rfl⟩ := (mem_edbBinaryRules_iff (S := tcSig)).1 hrE
        have hgrEq : C2.groundInstance d.toBinaryFact θ = ⟨d, ∅, by simp⟩ := by
          apply GroundBinaryRule.ext
          · rw [C2.groundInstance_head (S := tcSig),
              Atom.applyOn_eq_of_eq (by simp : d.toBinaryFact.toRule.head = d.toAtom) _
                (by simp)]
            exact Atom.applyOn_toAtom d _ θ
          · ext g
            rw [C2.mem_groundInstance_body_iff (S := tcSig)]
            simp
        rw [hgrEq]
        simp only [tcEDB, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl <;>
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [facts]))
    · intro hmem
      have mkFact : ∀ d ∈ tcEDB,
          (∃ r ∈ tcBinProg ∪ edbBinaryRules tcEDB, ∃ θ,
            C2.groundInstance r θ = ⟨d, ∅, by simp⟩) ∧
          (∀ b ∈ (∅ : Finset (GroundAtom tcSig)), b ∈ targetRel) ∧
          d ∉ (∅ : Finset (GroundAtom tcSig)) := by
        intro d hd
        refine ⟨⟨d.toBinaryFact, Finset.mem_union_right _
          ((mem_edbBinaryRules_iff (S := tcSig)).2 ⟨d, hd, rfl⟩),
          fun _ ↦ 0, ?_⟩, by simp, by simp⟩
        apply GroundBinaryRule.ext
        · rw [C2.groundInstance_head (S := tcSig),
            Atom.applyOn_eq_of_eq (by simp : d.toBinaryFact.toRule.head = d.toAtom) _
              (by simp)]
          exact Atom.applyOn_toAtom d _ _
        · ext g
          rw [C2.mem_groundInstance_body_iff (S := tcSig)]
          simp
      have mkR1 : ∀ x y : Fin 4, tcGround .edge x y ∈ tcEDB →
          (∃ r ∈ tcBinProg ∪ edbBinaryRules tcEDB, ∃ θ,
            C2.groundInstance r θ = ⟨tcGround .reach x y, {tcGround .edge x y}, by simp⟩) ∧
          (∀ b ∈ ({tcGround .edge x y} : Finset (GroundAtom tcSig)), b ∈ targetRel) ∧
          tcGround .reach x y ∉ ({tcGround .edge x y} : Finset (GroundAtom tcSig)) := by
        intro x y hxy
        refine ⟨⟨tcRule1, Finset.mem_union_left _ (by simp [tcBinProg]),
          fun v ↦ if v.1 = 0 then x else y, ?_⟩, ?_, ?_⟩
        · apply GroundBinaryRule.ext
          · rw [C2.groundInstance_head (S := tcSig),
              Atom.applyOn_eq_of_eq (show tcRule1.toRule.head = tcAtom .reach 0 1 from
                tcRule1.toRule_head) _ (by simpa [tcRule1] using tcRule1.toRule.head_vars_subset)]
            simpa using tcAtom_applyOn_eq .reach 0 1 _ (fun v ↦ if v.1 = 0 then x else y)
          · ext g
            rw [C2.mem_groundInstance_body_iff (S := tcSig)]
            simp only [BinaryRule.toRule_body, tcRule1, Finset.mem_singleton]
            constructor
            · rintro ⟨_, rfl, rfl⟩
              simpa using tcAtom_applyOn_eq .edge 0 1 _ (fun v ↦ if v.1 = 0 then x else y)
            · rintro rfl
              exact ⟨tcAtom .edge 0 1, rfl, by
                simpa using tcAtom_applyOn_eq .edge 0 1 _ (fun v ↦ if v.1 = 0 then x else y)⟩
        · intro b hb; rw [Finset.mem_singleton] at hb; subst hb
          exact Finset.mem_union_left _ hxy
        · intro h; rw [Finset.mem_singleton] at h; cases congrArg GroundAtom.pred h
      have mkR2 : ∀ x y z : Fin 4, x ≠ y → tcGround .edge x y ∈ tcEDB →
          (∃ r ∈ tcBinProg ∪ edbBinaryRules tcEDB, ∃ θ,
            C2.groundInstance r θ =
              ⟨tcGround .reach x z, {tcGround .edge x y, tcGround .reach y z},
                Finset.card_le_two⟩) ∧
          (∀ b ∈ ({tcGround .edge x y, tcGround .reach y z} : Finset (GroundAtom tcSig)),
            b ∈ targetRel) ∧
          tcGround .reach x z ∉
            ({tcGround .edge x y, tcGround .reach y z} : Finset (GroundAtom tcSig)) := by
        intro x y z hne hxy
        refine ⟨⟨tcRule2, Finset.mem_union_left _ (by simp [tcBinProg]),
          fun v ↦ if v.1 = 0 then x else if v.1 = 1 then y else z, ?_⟩, ?_, ?_⟩
        · apply GroundBinaryRule.ext
          · rw [C2.groundInstance_head (S := tcSig),
              Atom.applyOn_eq_of_eq (show tcRule2.toRule.head = tcAtom .reach 0 2 from
                tcRule2.toRule_head) _ (by simpa [tcRule2] using tcRule2.toRule.head_vars_subset)]
            simpa using tcAtom_applyOn_eq .reach 0 2 _
              (fun v ↦ if v.1 = 0 then x else if v.1 = 1 then y else z)
          · ext g
            rw [C2.mem_groundInstance_body_iff (S := tcSig)]
            simp only [BinaryRule.toRule_body, tcRule2, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨_, rfl | rfl, rfl⟩
              · left
                simpa using tcAtom_applyOn_eq .edge 0 1 _
                  (fun v ↦ if v.1 = 0 then x else if v.1 = 1 then y else z)
              · right
                simpa using tcAtom_applyOn_eq .reach 1 2 _
                  (fun v ↦ if v.1 = 0 then x else if v.1 = 1 then y else z)
            · rintro (rfl | rfl)
              · exact ⟨tcAtom .edge 0 1, Or.inl rfl, by
                  simpa using tcAtom_applyOn_eq .edge 0 1 _
                    (fun v ↦ if v.1 = 0 then x else if v.1 = 1 then y else z)⟩
              · exact ⟨tcAtom .reach 1 2, Or.inr rfl, by
                  simpa using tcAtom_applyOn_eq .reach 1 2 _
                    (fun v ↦ if v.1 = 0 then x else if v.1 = 1 then y else z)⟩
        · intro b hb
          rcases Finset.mem_insert.1 hb with rfl | hb'
          · exact Finset.mem_union_left _ hxy
          · rw [Finset.mem_singleton] at hb'; subst hb'
            exact Finset.mem_union_right _ (by simp [tcGround])
        · intro h
          rcases Finset.mem_insert.1 h with h1 | h2
          · cases congrArg GroundAtom.pred h1
          · rw [Finset.mem_singleton] at h2
            exact hne (tcGround_args_eq h2).1
      rcases Finset.mem_union.1 hmem with h12 | h3
      · rcases Finset.mem_union.1 h12 with h1 | h2
        · simp only [facts, Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl
          · exact mkFact _ (by simp [tcEDB])
          · exact mkFact _ (by simp [tcEDB])
          · exact mkFact _ (by simp [tcEDB])
        · simp only [r1s, Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl | rfl
          · exact mkR1 0 1 (by simp [tcEDB])
          · exact mkR1 1 2 (by simp [tcEDB])
          · exact mkR1 2 3 (by simp [tcEDB])
      · obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.1 h3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mkR2 0 1 z (by decide) (by simp [tcEDB])
        · exact mkR2 1 2 z (by decide) (by simp [tcEDB])
        · exact mkR2 2 3 z (by decide) (by simp [tcEDB])
  have hrelGnd : C2.relevantBase (facts ∪ r1s ∪ r2s) = targetRel := by
    ext g
    rw [C2.mem_relevantBase_iff (S := tcSig)]
    simp only [targetRel, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨gr, hgr, hemp, rfl⟩ | ⟨gr, hgr, hne, hpred⟩)
      · left
        rcases hgr with (h1 | h2) | h3
        · simp only [facts, Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl <;> simp [tcEDB]
        · simp only [r1s, Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl | rfl <;> simp at hemp
        · obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.1 h3
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> simp at hemp
      · right
        rcases hgr with (h1 | h2) | h3
        · simp only [facts, Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl <;> simp at hne
        · simp only [r1s, Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl | rfl <;> exact hpred.symm
        · obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.1 h3
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> exact hpred.symm
    · rintro (hgE | hgR)
      · left
        simp only [tcEDB, Finset.mem_insert, Finset.mem_singleton] at hgE
        rcases hgE with rfl | rfl | rfl
        · exact ⟨⟨tcGround .edge 0 1, ∅, by simp⟩, Or.inl (Or.inl (by simp [facts])), rfl, rfl⟩
        · exact ⟨⟨tcGround .edge 1 2, ∅, by simp⟩, Or.inl (Or.inl (by simp [facts])), rfl, rfl⟩
        · exact ⟨⟨tcGround .edge 2 3, ∅, by simp⟩, Or.inl (Or.inl (by simp [facts])), rfl, rfl⟩
      · right
        exact ⟨⟨tcGround .reach 0 1, {tcGround .edge 0 1}, by simp⟩,
          Or.inl (Or.inr (by simp [r1s])),
          Finset.singleton_nonempty _, hgR.symm⟩
  rw [hrun_eq, hrelGnd]
  constructor
  · decide
  · decide

/-- End-to-end certified ground-state correspondence on `tc_path(4)` at `W = 20`:
the ground state sets `Reach(0,3)` true and `Reach(3,0)` false, projecting onto the
exact 9-atom minimal model `tcExpectedModel`. -/
theorem tc_groundState_correspondence :
    ∃ σ : GroundAtom tcSig ⊕ Clause tcSig → Bool,
      IsGroundState (C4.run (C3.run (C2.runWithEDB tcBinProg tcEDB)) 20) σ ∧
      (∀ g : GroundAtom tcSig, σ (.inl g) = true ↔ g ∈ tcExpectedModel) ∧
      σ (.inl (tcGround .reach 0 3)) = true ∧
      σ (.inl (tcGround .reach 3 0)) = false := by
  set Pgnd := C2.runWithEDB tcBinProg tcEDB
  obtain ⟨σ, hσ⟩ := exists_groundState (C4.run (C3.run Pgnd) 20)
  have hmin : minimalModel (GroundBinaryProgram.toProgram Pgnd) ∅ = tcExpectedModel := by
    rw [C2.correct_edb_empty (S := tcSig), tc_minimalModel]
  have hproj := C4.encode Pgnd 19 20
    (by rw [hmin, tcExpectedModel_card]; omega) (by omega) σ hσ
  rw [hmin] at hproj
  refine ⟨σ, hσ, hproj, (hproj _).2 (by simp [tcExpectedModel]), ?_⟩
  cases hval : σ (.inl (tcGround .reach 3 0)) with
  | false => rfl
  | true =>
    have hmem := (hproj _).1 hval
    have hnot : tcGround .reach 3 0 ∉ tcExpectedModel := by decide
    exact False.elim (hnot hmem)

end Examples

end Papers.arxiv_2608_04645
