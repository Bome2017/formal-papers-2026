module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran,
   "GPU-Accelerated Search and Certification of Bounded Indistinguishability in Finite Kripke
   Semantics", arXiv:2606.15437, https://arxiv.org/abs/2606.15437. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15437.NNFSmallModel
import Mathlib.Tactic.FinCases

/-! # Single-Formula Frontier and Loose Filtration Bound on the Bounded Corpus

This module formalizes Section 6 (`sec:frontier`, `main.tex:489-534`) of `arXiv:2606.15437`
on top of the unconditional structural 2-world small-model theorem
`constantFree_le_seven_k_frontier` in `NNFSmallModel`.

## Main definitions

* `Papers.arxiv_2606_15437.tautFormula`, `namedAxiomK`, `namedAxiomT`, `namedAxiomD`,
  `namedAxiom4`, `namedAxiom5`, `namedAxiomB`, `namedAxiomCD`, `namedAxiomC4`, `namedAxiomG`,
  `namedAxiomM`, `namedAxiomL`: the canonical modal axioms referenced in Sections 6 and 10.
* `Papers.arxiv_2606_15437.maxFiltrationWitness`: a 7-node constant-free 2-variable formula
  attaining the maximum filtration bound `2^7 = 128`.

## Main results

* `Papers.arxiv_2606_15437.named_nonK_axioms_refutable_le_two`: explicit `≤ 2`-world
  countermodels for all non-`K`-valid named axioms (`T, D, 4, 5, B, CD, C4, G, M, L`).
* `Papers.arxiv_2606_15437.single_formula_frontier`: Proposition 3 (`prop:frontier`,
  `main.tex:518-524`).
* `Papers.arxiv_2606_15437.loose_filtration_bound_on_bounded_corpus`: Corollary 1 (`cor:loose`,
  `main.tex:526-533`).
-/

public section

namespace Papers.arxiv_2606_15437

universe v

/-! ### Named Modal Axioms and Their `≤ 2`-World Countermodels (`prop:frontier`, `tab:backproj`) -/

/-- Propositional tautology `p₀ → p₀` over `Fin 2`. -/
@[expose] def tautFormula : ModalFormula (Fin 2) := .imp (.atom 0) (.atom 0)

/-- Normality axiom K: `□(p₀ → p₁) → (□p₀ → □p₁)`. -/
@[expose] def namedAxiomK : ModalFormula (Fin 2) :=
  .imp (.box (.imp (.atom 0) (.atom 1))) (.imp (.box (.atom 0)) (.box (.atom 1)))

/-- Axiom T: `□p₀ → p₀`. -/
@[expose] def namedAxiomT : ModalFormula (Fin 2) := .imp (.box (.atom 0)) (.atom 0)

/-- Axiom D: `□p₀ → ◇p₀`. -/
@[expose] def namedAxiomD : ModalFormula (Fin 2) := .imp (.box (.atom 0)) (.dia (.atom 0))

/-- Axiom 4: `□p₀ → □□p₀`. -/
@[expose] def namedAxiom4 : ModalFormula (Fin 2) := .imp (.box (.atom 0)) (.box (.box (.atom 0)))

/-- Axiom 5: `◇p₀ → □◇p₀`. -/
@[expose] def namedAxiom5 : ModalFormula (Fin 2) := .imp (.dia (.atom 0)) (.box (.dia (.atom 0)))

/-- Axiom B: `p₀ → □◇p₀`. -/
@[expose] def namedAxiomB : ModalFormula (Fin 2) := .imp (.atom 0) (.box (.dia (.atom 0)))

/-- Axiom CD: `◇p₀ → □p₀`. -/
@[expose] def namedAxiomCD : ModalFormula (Fin 2) := .imp (.dia (.atom 0)) (.box (.atom 0))

/-- Axiom C4: `□□p₀ → □p₀`. -/
@[expose] def namedAxiomC4 : ModalFormula (Fin 2) := .imp (.box (.box (.atom 0))) (.box (.atom 0))

/-- Axiom G (.2): `◇□p₀ → □◇p₀`. -/
@[expose] def namedAxiomG : ModalFormula (Fin 2) :=
  .imp (.dia (.box (.atom 0))) (.box (.dia (.atom 0)))

/-- McKinsey axiom M: `□◇p₀ → ◇□p₀`. -/
@[expose] def namedAxiomM : ModalFormula (Fin 2) :=
  .imp (.box (.dia (.atom 0))) (.dia (.box (.atom 0)))

/-- Gödel–Löb axiom L: `□(□p₀ → p₀) → □p₀`. -/
@[expose] def namedAxiomL : ModalFormula (Fin 2) :=
  .imp (.box (.imp (.box (.atom 0)) (.atom 0))) (.box (.atom 0))

/-- All non-`K`-valid named modal axioms (`T, D, 4, 5, B, CD, C4, G, M, L`) fail on `≤ 2` worlds. -/
theorem named_nonK_axioms_refutable_le_two :
    HasCountermodelOfSize .K 1 namedAxiomT ∧
    HasCountermodelOfSize .K 1 namedAxiomD ∧
    HasCountermodelOfSize .K 2 namedAxiom4 ∧
    HasCountermodelOfSize .K 2 namedAxiom5 ∧
    HasCountermodelOfSize .K 2 namedAxiomB ∧
    HasCountermodelOfSize .K 2 namedAxiomCD ∧
    HasCountermodelOfSize .K 2 namedAxiomC4 ∧
    HasCountermodelOfSize .K 2 namedAxiomG ∧
    HasCountermodelOfSize .K 2 namedAxiomM ∧
    HasCountermodelOfSize .K 1 namedAxiomL := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- T fails on 1-world dead end with `¬p₀`
    refine hasCountermodelOfSize_iff.mpr ⟨⟨fun _ _ => False⟩, trivial, fun _ _ => False, 0, ?_⟩
    intro h; exact h (fun _ hrel => hrel.elim)
  · -- D fails on 1-world dead end
    refine hasCountermodelOfSize_iff.mpr ⟨⟨fun _ _ => False⟩, trivial, fun _ _ => False, 0, ?_⟩
    intro h; obtain ⟨_, hrel, _⟩ := h (fun _ hrel => hrel.elim); exact hrel
  · -- 4 fails on 2-cycle `0 → 1, 1 → 0` with `1 ⊨ p₀, 0 ⊭ p₀`
    refine hasCountermodelOfSize_iff.mpr ⟨⟨fun u v => u ≠ v⟩, trivial, fun u _ => u = 1, 0, ?_⟩
    intro h
    have hBox : Satisfies ⟨⟨fun u v => u ≠ v⟩, fun u _ => u = 1⟩ (0 : Fin 2) (.box (.atom 0)) := by
      intro v hv; fin_cases v
      · exact absurd rfl hv
      · rfl
    have h00 : (0 : Fin 2) = 1 := h hBox 1 (by decide) 0 (by decide)
    exact Fin.zero_ne_one h00
  · -- 5 fails on `0 → 0, 0 → 1` (`1` dead end) with `0 ⊨ p₀`
    refine hasCountermodelOfSize_iff.mpr
      ⟨⟨fun u _ => u = 0⟩, trivial, fun u _ => u = 0, 0, ?_⟩
    intro h
    obtain ⟨_, hv, _⟩ := h ⟨0, rfl, rfl⟩ 1 rfl
    exact Fin.zero_ne_one.symm hv
  · -- B fails on `0 → 1` (`1` dead end) with `0 ⊨ p₀`
    refine hasCountermodelOfSize_iff.mpr
      ⟨⟨fun u v => u = 0 ∧ v = 1⟩, trivial, fun u _ => u = 0, 0, ?_⟩
    intro h
    obtain ⟨_, hv, _⟩ := h rfl 1 ⟨rfl, rfl⟩
    exact Fin.zero_ne_one.symm hv.1
  · -- CD fails on `0 → 0, 0 → 1` with `0 ⊨ p₀, 1 ⊭ p₀`
    refine hasCountermodelOfSize_iff.mpr
      ⟨⟨fun u _ => u = 0⟩, trivial, fun u _ => u = 0, 0, ?_⟩
    intro h
    exact Fin.zero_ne_one.symm (h ⟨0, rfl, rfl⟩ 1 rfl)
  · -- C4 fails on `0 → 1` (`1` dead end) with `1 ⊭ p₀`
    refine hasCountermodelOfSize_iff.mpr
      ⟨⟨fun u v => u = 0 ∧ v = 1⟩, trivial, fun _ _ => False, 0, ?_⟩
    intro h
    have hBB : Satisfies ⟨⟨fun u v => u = 0 ∧ v = 1⟩, fun _ _ => False⟩ (0 : Fin 2)
        (.box (.box (.atom 0))) := by
      intro v hv z hz
      exact Fin.zero_ne_one.symm (hv.2 ▸ hz.1)
    exact h hBB 1 ⟨rfl, rfl⟩
  · -- G fails on `0 → 0, 0 → 1` (`1` dead end): `1 ⊨ □p₀` vacuously so `0 ⊨ ◇□p₀`, `1 ⊭ ◇p₀`
    refine hasCountermodelOfSize_iff.mpr
      ⟨⟨fun u _ => u = 0⟩, trivial, fun _ _ => False, 0, ?_⟩
    intro h
    have hDB : Satisfies ⟨⟨fun u _ => u = 0⟩, fun _ _ => False⟩ (0 : Fin 2)
        (.dia (.box (.atom 0))) :=
      ⟨1, rfl, fun _ hz => Fin.zero_ne_one.symm hz⟩
    obtain ⟨_, hv, _⟩ := h hDB 1 rfl
    exact Fin.zero_ne_one.symm hv
  · -- M fails on total 2-world frame with `0 ⊨ p₀, 1 ⊭ p₀`
    refine hasCountermodelOfSize_iff.mpr
      ⟨⟨fun _ _ => True⟩, trivial, fun u _ => u = 0, 0, ?_⟩
    intro h
    have hBD : Satisfies ⟨⟨fun _ _ => True⟩, fun u _ => u = 0⟩ (0 : Fin 2)
        (.box (.dia (.atom 0))) := fun _ _ => ⟨0, trivial, rfl⟩
    obtain ⟨_, _, hv⟩ := h hBD
    exact Fin.zero_ne_one.symm (hv 1 trivial)
  · -- L fails on 1-world self-loop with `¬p₀`
    refine hasCountermodelOfSize_iff.mpr ⟨⟨fun _ _ => True⟩, trivial, fun _ _ => False, 0, ?_⟩
    intro h
    have hAnt : Satisfies ⟨⟨fun _ _ => True⟩, fun _ _ => False⟩ (0 : Fin 1)
        (.box (.imp (.box (.atom 0)) (.atom 0))) := fun _ _ hBox => hBox 0 trivial
    exact h hAnt 0 trivial

/-- **Proposition 3 (Single-formula frontier, `prop:frontier`, `main.tex:518-524`)**:
1. Every `K`-refutable constant-free formula of at most 7 nodes over 2 variables has a
   countermodel on at most 2 worlds.
2. Any constant-free formula of at most 7 nodes over 2 variables surviving all frames of size `≤ 5`
   (indeed `≤ 2`) is `K`-valid and hence semantically equivalent on every frame to the
   propositional tautology `p₀ → p₀`.
3. Both the propositional tautology `p₀ → p₀` and the normality axiom K are valid on all Kripke
   frames, whereas all other named modal axioms fail on at most 2 worlds. -/
theorem single_formula_frontier :
    (∀ φ : ModalFormula (Fin 2), φ.isConstantFree = true → φ.nodeCount ≤ 7 →
      ¬ValidOnClass .K φ → ∃ n ≤ 2, HasCountermodelOfSize .K n φ) ∧
    (∀ φ : ModalFormula (Fin 2), φ.isConstantFree = true → φ.nodeCount ≤ 7 →
      ValidUpTo .K 5 φ →
        ValidOnClass .K φ ∧ ∀ (W : Type) (F : KripkeFrame W), FrameValid F (φ.iff tautFormula)) ∧
    ValidOnClass .K tautFormula ∧
    ValidOnClass .K namedAxiomK := by
  refine ⟨?_, ?_, imp_self_validOnClass (.atom 0), axiomK_validOnClass (.atom 0) (.atom 1)⟩
  · intro φ hcf hsz hRef
    rcases constantFree_le_seven_k_frontier.{0} φ hcf hsz with hVal | hCM
    · exact absurd hVal hRef
    · exact hCM
  · intro φ hcf hsz hUpTo5
    have hVal : ValidOnClass .K φ := by
      rcases constantFree_le_seven_k_frontier.{0} φ hcf hsz with hV | ⟨n, hn, hCM⟩
      · exact hV
      · exfalso
        exact (validUpTo_iff_no_countermodel .K 5 φ).mp hUpTo5 n (by omega) hCM
    refine ⟨hVal, fun W F => frameValid_iff.mpr fun V w => ?_⟩
    rw [satisfies_iff]
    exact ⟨fun _ h => h, fun _ => frameValid_iff.mp ((validOnClassIn_iff.mp hVal) W F trivial) V w⟩

/-- Concrete 7-node constant-free 2-variable formula attaining the maximum filtration bound
`b_K(φ) = 2^7 = 128` (`□◇□◇(p₀ → p₁)`). -/
@[expose]
def maxFiltrationWitness : ModalFormula (Fin 2) :=
  .box (.dia (.box (.dia (.imp (.atom 0) (.atom 1)))))

/-- Axiom `4` (`□p₀ → □□p₀`, 6 nodes) is a concrete constant-free formula in the corpus whose
exact minimal countermodel size is `2`. -/
theorem namedAxiom4_min_countermodel_two :
    namedAxiom4.isConstantFree = true ∧ namedAxiom4.nodeCount ≤ 7 ∧
    IsMinCountermodelSize .K 2 namedAxiom4 := by
  refine ⟨rfl, by decide, isMinCountermodelSize_succ_iff.mpr ⟨?_,
    named_nonK_axioms_refutable_le_two.2.2.1⟩⟩
  rw [validUpTo_iff]
  intro n hn F _
  rw [frameValid_iff]
  intro V w hBox v hv z _
  have hn1 : n = 1 := by
    have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 w)
    omega
  subst hn1
  rw [Subsingleton.elim z v]
  exact hBox v hv

private lemma nodeCount_le_of_mem_subformulas {Atom : Type v} [DecidableEq Atom]
    {φ ψ : ModalFormula Atom} (h : ψ ∈ φ.subformulas) :
    ψ.nodeCount ≤ φ.nodeCount := by
  induction φ with
  | top | bot | atom _ =>
    simp only [ModalFormula.subformulas_top, ModalFormula.subformulas_bot,
      ModalFormula.subformulas_atom, Finset.mem_singleton] at h
    subst h; exact le_rfl
  | not φ ih | box φ ih | dia φ ih =>
    simp only [ModalFormula.subformulas_not, ModalFormula.subformulas_box,
      ModalFormula.subformulas_dia, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact le_rfl
    · have := ih h
      simp only [ModalFormula.nodeCount_not, ModalFormula.nodeCount_box,
        ModalFormula.nodeCount_dia]; omega
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [ModalFormula.subformulas_and, ModalFormula.subformulas_or,
      ModalFormula.subformulas_imp, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact le_rfl
    · have := ih₁ h
      simp only [ModalFormula.nodeCount_and, ModalFormula.nodeCount_or,
        ModalFormula.nodeCount_imp]; omega
    · have := ih₂ h
      simp only [ModalFormula.nodeCount_and, ModalFormula.nodeCount_or,
        ModalFormula.nodeCount_imp]; omega

private lemma card_subformulas_ge_two_of_proper {Atom : Type v} [DecidableEq Atom]
    {φ : ModalFormula Atom} (ψ : ModalFormula Atom)
    (hMem : ψ ∈ φ.subformulas) (hLt : ψ.nodeCount < φ.nodeCount) :
    2 ≤ φ.subformulas.card := by
  have hNe : ψ ≠ φ := fun h => by subst h; omega
  have hSub : ({ψ, φ} : Finset (ModalFormula Atom)) ⊆ φ.subformulas := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h1 | h2
    · exact h1 ▸ hMem
    · exact h2 ▸ ModalFormula.self_mem_subformulas φ
  calc 2 = ({ψ, φ} : Finset (ModalFormula Atom)).card := (Finset.card_pair hNe).symm
    _ ≤ φ.subformulas.card := Finset.card_le_card hSub

private lemma card_subformulas_box {Atom : Type v} [DecidableEq Atom] (φ : ModalFormula Atom) :
    (ModalFormula.box φ).subformulas.card = φ.subformulas.card + 1 := by
  rw [ModalFormula.subformulas_box, Finset.card_insert_of_notMem]
  intro hMem
  have hLe := nodeCount_le_of_mem_subformulas hMem
  rw [ModalFormula.nodeCount_box] at hLe
  omega

private lemma card_subformulas_dia {Atom : Type v} [DecidableEq Atom] (φ : ModalFormula Atom) :
    (ModalFormula.dia φ).subformulas.card = φ.subformulas.card + 1 := by
  rw [ModalFormula.subformulas_dia, Finset.card_insert_of_notMem]
  intro hMem
  have hLe := nodeCount_le_of_mem_subformulas hMem
  rw [ModalFormula.nodeCount_dia] at hLe
  omega

private lemma filtrationBound_maxFiltrationWitness :
    filtrationBound maxFiltrationWitness = 128 := by
  have hImp : (ModalFormula.imp (.atom (0 : Fin 2)) (.atom 1)).subformulas.card = 3 := by
    have h01 : (ModalFormula.atom (0 : Fin 2)) ≠ .atom 1 := by
      intro h; injection h with h'; exact Fin.zero_ne_one h'
    have hNe0 : ModalFormula.imp (.atom (0 : Fin 2)) (.atom 1) ≠ .atom 0 := by
      intro h; cases h
    have hNe1 : ModalFormula.imp (.atom (0 : Fin 2)) (.atom 1) ≠ .atom 1 := by
      intro h; cases h
    simp only [ModalFormula.subformulas_imp, ModalFormula.subformulas_atom, Finset.singleton_union]
    rw [Finset.card_insert_of_notMem, Finset.card_pair h01]
    simp [hNe0, hNe1]
  have hCard : maxFiltrationWitness.subformulas.card = 7 := by
    simp only [maxFiltrationWitness, card_subformulas_box, card_subformulas_dia, hImp]
  calc filtrationBound maxFiltrationWitness
      = 2 ^ maxFiltrationWitness.subformulas.card := rfl
    _ = 2 ^ 7 := by rw [hCard]
    _ = 128 := by decide

/-- **Corollary 1 (Loose filtration bound on the bounded corpus, `cor:loose`, `main.tex:526-533`)**:
For every constant-free formula `φ` of at most 7 nodes over 2 variables:
1. `b_K(φ) = 2^|Sub(φ)| ≤ 128` (achieved by `maxFiltrationWitness`, which has 7 nodes, 7 distinct
   subformulas, `b_K = 128`, and is `K`-refutable on 1 world).
2. Whenever `φ` is `K`-refutable, its minimal countermodel size `n` satisfies `n ≤ 2` and is
   strictly smaller than `b_K(φ) = 2^|Sub(φ)|` (realised maximum `2`, achieved by `namedAxiom4`).
-/
theorem loose_filtration_bound_on_bounded_corpus :
    (∀ φ : ModalFormula (Fin 2), φ.isConstantFree = true → φ.nodeCount ≤ 7 →
      filtrationBound φ ≤ 128 ∧
      (¬ValidOnClass .K φ →
        ∃ n ≤ 2, IsMinCountermodelSize .K n φ ∧ n < filtrationBound φ)) ∧
    (maxFiltrationWitness.isConstantFree = true ∧
      maxFiltrationWitness.nodeCount = 7 ∧
      filtrationBound maxFiltrationWitness = 128 ∧
      HasCountermodelOfSize .K 1 maxFiltrationWitness) ∧
    (namedAxiom4.isConstantFree = true ∧
      namedAxiom4.nodeCount ≤ 7 ∧
      IsMinCountermodelSize .K 2 namedAxiom4) := by
  refine ⟨?_, ?_, namedAxiom4_min_countermodel_two⟩
  · intro φ hcf hsz
    have hCardLe : φ.subformulas.card ≤ 7 := (φ.card_subformulas_le_nodeCount).trans hsz
    have hFiltLe : filtrationBound φ ≤ 128 := by
      calc filtrationBound φ = 2 ^ φ.subformulas.card := rfl
        _ ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) hCardLe
        _ = 128 := by decide
    refine ⟨hFiltLe, fun hRef => ?_⟩
    obtain ⟨m, hm2, hCM⟩ := single_formula_frontier.1 φ hcf hsz hRef
    obtain ⟨n, hn2, hMin, _⟩ := bounded_decision_minimal_countermodel .K φ 2 ⟨m, hm2, hCM⟩
    refine ⟨n, hn2, hMin, ?_⟩
    have hFour : ∀ {ψ : ModalFormula (Fin 2)},
        2 ≤ ψ.subformulas.card → n < filtrationBound ψ := by
      intro ψ hTwo
      have hPow : 4 ≤ filtrationBound ψ :=
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ ψ.subformulas.card := Nat.pow_le_pow_right (by omega) hTwo
      omega
    cases φ with
    | top | bot => exact Bool.noConfusion hcf
    | atom p =>
      have hCM1 : HasCountermodelOfSize .K 1 (.atom p) :=
        hasCountermodelOfSize_iff.mpr ⟨⟨fun _ _ => False⟩, trivial, fun _ _ => False, 0, id⟩
      have hMin1 : IsMinCountermodelSize .K 1 (.atom p) := by
        refine isMinCountermodelSize_succ_iff.mpr ⟨?_, hCM1⟩
        rw [validUpTo_iff]
        intro k hk F _
        rw [frameValid_iff]
        intro _ w
        obtain rfl : k = 0 := Nat.le_zero.mp hk
        exact Fin.elim0 w
      have hn1 : n = 1 := hMin.unique hMin1
      subst hn1
      have hCardAtom : (ModalFormula.atom p).subformulas.card = 1 := by simp
      calc 1 < 2 ^ 1 := by decide
        _ = filtrationBound (.atom p) := by rw [← hCardAtom]; rfl
    | not ψ =>
      exact hFour (card_subformulas_ge_two_of_proper ψ (by simp) (by simp))
    | box ψ =>
      exact hFour (card_subformulas_ge_two_of_proper ψ (by simp) (by simp))
    | dia ψ =>
      exact hFour (card_subformulas_ge_two_of_proper ψ (by simp) (by simp))
    | and ψ₁ ψ₂ =>
      exact hFour (card_subformulas_ge_two_of_proper ψ₁ (by simp)
        (by have := ψ₂.nodeCount_pos; simp; omega))
    | or ψ₁ ψ₂ =>
      exact hFour (card_subformulas_ge_two_of_proper ψ₁ (by simp)
        (by have := ψ₂.nodeCount_pos; simp; omega))
    | imp ψ₁ ψ₂ =>
      exact hFour (card_subformulas_ge_two_of_proper ψ₁ (by simp)
        (by have := ψ₂.nodeCount_pos; simp; omega))
  · refine ⟨rfl, rfl, filtrationBound_maxFiltrationWitness, ?_⟩
    refine hasCountermodelOfSize_iff.mpr
      ⟨⟨fun _ _ => True⟩, trivial, fun _ a => a = 0, 0, ?_⟩
    intro h
    obtain ⟨_, _, h1⟩ := h 0 trivial
    obtain ⟨_, _, h2⟩ := h1 0 trivial
    exact Fin.zero_ne_one.symm (h2 rfl)

end Papers.arxiv_2606_15437
