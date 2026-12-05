module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melki Bino, "Probabilistic-bit Guided CDCL
   for SAT Solving using Ising Consensus Assumptions", arXiv:2605.04033,
   https://arxiv.org/abs/2605.04033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF.UnitPropagation
public import Papers.arxiv_2605_04033.Consensus
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Assumption-Based Solving, Restricted Subcube Cardinality, and BCP Extension

Formalizes assumption-based CNF solving (`F ∧ a₁ ∧ ⋯ ∧ a_k`), the restricted search subcube
`Ω(ρ_pbit) = {x ∈ {0, 1}^n : x ⊨ ρ_pbit}`, its exact cardinality `2^{n - |ρ_pbit|}`, and
subcube contraction under Boolean constraint propagation (unit propagation) from Sections 2 and
3.2 of Melki Bino, *"Probabilistic-bit Guided CDCL for SAT Solving using Ising Consensus
Assumptions"* (`arXiv:2605.04033`, `main.tex:308-323`, `577-594`).

## Main definitions

* `withAssumptions`: assumption-conjoined CNF formula `F ∧ a₁ ∧ ⋯ ∧ a_k`
  (`main.tex:313`, Eq. 3).
* `solutionSet`: the finite set `𝒮(F) = {x ∈ {0, 1}^n : x ⊨ F}` (`main.tex:578`).
* `restrictedSubcube`: the assumption-restricted subcube
  `Ω(ρ) = {x ∈ {0, 1}^n : x ⊨ ρ}` (`main.tex:582-586`, Eq. 15).

## Main results

* `eval_withAssumptions_iff`, `satisfiable_of_satisfiable_withAssumptions`,
  `not_satisfiable_withAssumptions_iff`: soundness of SAT under assumptions and exact subspace
  characterization of UNSAT under assumptions (`main.tex:316-320`).
* `satisfiable_withAssumptions_iff_restrictList`: equivalence between unit-clause assumptions
  and `Cslib.Logic.PL.CNF.restrictList`.
* `card_restrictedSubcube`, `card_restrictedSubcube_consensus`: `|Ω(ρ)| = 2^{n - |ρ|}` for
  variable-disjoint assumptions, and unconditionally for p-bit consensus assumptions `ρ_pbit`
  (`main.tex:587`).
* `mem_unitTrail_of_mem_singleton_of_not_nil`, `bcp_subcube_subset`,
  `card_bcp_subcube_le`, `bcp_conflict_refutes_subcube`: unit propagation (`CNF.unitPropagate`)
  either detects an empty-clause conflict certifying `𝒮(F) ∩ Ω(ρ) = ∅` or extends `ρ` to a
  variable-disjoint forced trail shrinking the search subcube to size `2^{n - |trail|} ≤
  2^{n - |ρ|}` while preserving all satisfying assignments in `Ω(ρ)` (`main.tex:587-591`).
-/

public section

namespace Papers.arxiv_2605_04033

open Cslib.Logic.PL

/-! ### Assumption-based CNF solving (`main.tex:308-323`, Eq. 3) -/

/-- The assumption-conjoined formula `F ∧ a₁ ∧ ⋯ ∧ a_k`, formed by appending unit clauses `[a]`
for each assumption literal `a ∈ A` (`main.tex:313`, Eq. 3). -/
@[expose] def withAssumptions {V : Type*} (φ : CNF V) (A : List (Literal V)) : CNF V :=
  φ ++ A.map fun l ↦ [l]

/-- An assignment satisfies `F ∧ a₁ ∧ ⋯ ∧ a_k` iff it satisfies `F` and every literal in `A`. -/
theorem eval_withAssumptions_iff {V : Type*} (φ : CNF V) (A : List (Literal V))
    (σ : V → Bool) :
    (withAssumptions φ A).eval σ = true ↔ φ.eval σ = true ∧ ∀ l ∈ A, σ l.1 = l.2 := by
  simp only [withAssumptions, CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff,
    Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_eq_true_iff]

/-- Soundness of assumption-based SAT (`main.tex:316-318`): any model under assumptions `A`
also satisfies the original formula `F`. -/
theorem eval_of_eval_withAssumptions {V : Type*} {φ : CNF V} {A : List (Literal V)}
    {σ : V → Bool} (h : (withAssumptions φ A).eval σ = true) :
    φ.eval σ = true :=
  ((eval_withAssumptions_iff φ A σ).mp h).1

/-- Satisfiability under assumptions implies satisfiability of the original formula `F`
(`main.tex:316-318`). -/
theorem satisfiable_of_satisfiable_withAssumptions {V : Type*} {φ : CNF V}
    {A : List (Literal V)} (h : (withAssumptions φ A).Satisfiable) :
    φ.Satisfiable := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ, eval_of_eval_withAssumptions hσ⟩

/-- Characterization of unsatisfiability under assumptions (`main.tex:318-320`): `F ∧ ⋀ A` is
unsatisfiable iff no assignment agreeing with `A` satisfies `F`. -/
theorem not_satisfiable_withAssumptions_iff {V : Type*} (φ : CNF V) (A : List (Literal V)) :
    ¬(withAssumptions φ A).Satisfiable ↔
      ∀ σ : V → Bool, (∀ l ∈ A, σ l.1 = l.2) → φ.eval σ = false := by
  constructor
  · intro h σ hA
    cases hφ : φ.eval σ
    · rfl
    · exact absurd ⟨σ, (eval_withAssumptions_iff φ A σ).mpr ⟨hφ, hA⟩⟩ h
  · rintro h ⟨σ, hσ⟩
    obtain ⟨hφ, hA⟩ := (eval_withAssumptions_iff φ A σ).mp hσ
    rw [h σ hA] at hφ
    exact Bool.false_ne_true hφ

/-- For variable-disjoint assumptions `A`, satisfiability of `withAssumptions φ A` is equivalent
to satisfiability of the restricted formula `φ.restrictList A`. -/
theorem satisfiable_withAssumptions_iff_restrictList {V : Type*} [DecidableEq V]
    (φ : CNF V) {A : List (Literal V)} (hnd : (A.map Prod.fst).Nodup) :
    (withAssumptions φ A).Satisfiable ↔ (φ.restrictList A).Satisfiable := by
  rw [CNF.satisfiable_restrictList_iff φ hnd]
  exact exists_congr fun σ ↦ by rw [eval_withAssumptions_iff, and_comm]

/-! ### Solution set and restricted subcube `Ω(ρ)` (`main.tex:577-594`, Eq. 15) -/

/-- The set `𝒮(F) = {x ∈ {0, 1}^n : x ⊨ F}` of satisfying assignments of `φ` on `Fin n`
(`main.tex:578`). -/
@[expose] def solutionSet (n : ℕ) (φ : CNF (Fin n)) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x ↦ φ.eval x = true

/-- The restricted subcube `Ω(ρ) = {x ∈ {0, 1}^n : x ⊨ ρ}` selected by assumption list `ρ`
(`main.tex:582-586`, Eq. 15). -/
@[expose] def restrictedSubcube (n : ℕ) (ρ : List (Literal (Fin n))) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x ↦ ∀ l ∈ ρ, x l.1 = l.2

theorem mem_solutionSet_iff {n : ℕ} {φ : CNF (Fin n)} {x : Fin n → Bool} :
    x ∈ solutionSet n φ ↔ φ.eval x = true := by
  simp [solutionSet]

theorem solutionSet_nonempty_iff {n : ℕ} {φ : CNF (Fin n)} :
    (solutionSet n φ).Nonempty ↔ φ.Satisfiable := by
  simp [Finset.Nonempty, mem_solutionSet_iff, CNF.Satisfiable]

theorem mem_restrictedSubcube_iff {n : ℕ} {ρ : List (Literal (Fin n))} {x : Fin n → Bool} :
    x ∈ restrictedSubcube n ρ ↔ ∀ l ∈ ρ, x l.1 = l.2 := by
  simp [restrictedSubcube]

/-- The solutions of `F ∧ ⋀ ρ` are precisely `𝒮(F) ∩ Ω(ρ)`. -/
theorem solutionSet_withAssumptions_eq_inter {n : ℕ} (φ : CNF (Fin n))
    (ρ : List (Literal (Fin n))) :
    solutionSet n (withAssumptions φ ρ) = solutionSet n φ ∩ restrictedSubcube n ρ := by
  ext x
  simp [mem_solutionSet_iff, mem_restrictedSubcube_iff, eval_withAssumptions_iff]

/-- If `ρ` agrees with at least one satisfying assignment `x* ∈ 𝒮(F)`, then `F` is satisfiable
under `ρ` (`main.tex:579-586`). -/
theorem satisfiable_withAssumptions_iff_exists_mem_subcube {n : ℕ} (φ : CNF (Fin n))
    (ρ : List (Literal (Fin n))) :
    (withAssumptions φ ρ).Satisfiable ↔
      ∃ x ∈ solutionSet n φ, x ∈ restrictedSubcube n ρ := by
  rw [← solutionSet_nonempty_iff, solutionSet_withAssumptions_eq_inter]
  simp [Finset.Nonempty]

/-- Helper: `CNF.applyAssignList` leaves variables outside `ρ` unchanged. -/
private theorem applyAssignList_of_notMem_vars {V : Type*} [DecidableEq V]
    (ρ : List (Literal V)) (σ : V → Bool) {v : V} (hv : v ∉ ρ.map Prod.fst) :
    CNF.applyAssignList ρ σ v = σ v := by
  induction ρ with
  | nil => rfl
  | cons l ls ih =>
    rw [List.map_cons, List.mem_cons, not_or] at hv
    rw [CNF.applyAssignList_cons, Function.update_of_ne hv.1]
    exact ih hv.2

/-- Exact subcube cardinality (`main.tex:587`): for any variable-disjoint literal list `ρ` over
`Fin n`, `|Ω(ρ)| = 2^{n - |ρ|}`. -/
theorem card_restrictedSubcube (n : ℕ) {ρ : List (Literal (Fin n))}
    (hnd : (ρ.map Prod.fst).Nodup) :
    (restrictedSubcube n ρ).card = 2 ^ (n - ρ.length) := by
  let fixedVars : Finset (Fin n) := (ρ.map Prod.fst).toFinset
  let freeVars : Finset (Fin n) := Finset.univ \ fixedVars
  have hfixed_card : fixedVars.card = ρ.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  have hfree_card : freeVars.card = n - ρ.length := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ fixedVars), Finset.card_univ,
      Fintype.card_fin, hfixed_card]
  let e : { x : Fin n → Bool // x ∈ restrictedSubcube n ρ } ≃ (freeVars → Bool) :=
    { toFun := fun x v ↦ x.1 v.1
      invFun := fun f ↦
        ⟨CNF.applyAssignList ρ (fun v ↦ if hv : v ∈ freeVars then f ⟨v, hv⟩ else false),
          mem_restrictedSubcube_iff.mpr fun l hl ↦ CNF.applyAssignList_eq_of_nodup hnd _ hl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        funext v
        dsimp only
        by_cases hv : v ∈ freeVars
        · have hvnot : v ∉ ρ.map Prod.fst := by
            have := (Finset.mem_sdiff.mp hv).2
            simpa [fixedVars] using this
          rw [applyAssignList_of_notMem_vars ρ _ hvnot]
          simp [hv]
        · have hvin : v ∈ ρ.map Prod.fst := by
            by_contra hnot
            exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simpa [fixedVars] using hnot⟩)
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hvin
          rw [CNF.applyAssignList_eq_of_nodup hnd _ hl]
          exact ((mem_restrictedSubcube_iff.mp hx) l hl).symm
      right_inv := fun f ↦ by
        funext ⟨v, hv⟩
        dsimp only
        have hvnot : v ∉ ρ.map Prod.fst := by
          have := (Finset.mem_sdiff.mp hv).2
          simpa [fixedVars] using this
        rw [applyAssignList_of_notMem_vars ρ _ hvnot]
        simp [hv] }
  calc (restrictedSubcube n ρ).card
      = Fintype.card { x : Fin n → Bool // x ∈ restrictedSubcube n ρ } :=
        (Fintype.card_coe (restrictedSubcube n ρ)).symm
    _ = Fintype.card (freeVars → Bool) := Fintype.card_congr e
    _ = 2 ^ freeVars.card := by simp
    _ = 2 ^ (n - ρ.length) := by rw [hfree_card]

/-- Unconditional subcube cardinality for the p-bit consensus assumption set `ρ_pbit`
(`main.tex:587`): `|Ω(ρ_pbit)| = 2^{n - |ρ_pbit|}`. -/
theorem card_restrictedSubcube_consensus {n R : ℕ} (φ : CNF (Fin n))
    (samples : Fin R → (Fin n → Bool)) (topK : Finset (Fin R)) (H : ℕ) :
    (restrictedSubcube n (consensusAssumptions φ samples topK H)).card =
      2 ^ (n - (consensusAssumptions φ samples topK H).length) :=
  card_restrictedSubcube n (consensusAssumptions_nodup_vars φ samples topK H)

/-! ### Boolean constraint propagation (BCP) extension (`main.tex:587-591`) -/

/-- Helper: once the empty clause `[]` appears in a CNF, it remains present after any restriction.
-/
private theorem nil_mem_restrict {V : Type*} [DecidableEq V] {φ : CNF V}
    (h : [] ∈ φ) (v : V) (b : Bool) : [] ∈ φ.restrict v b :=
  CNF.mem_restrict.mpr ⟨[], h, by simp, rfl⟩

/-- Helper: fuel independence of `CNF.unitPropagateWithTrailAux`. -/
private theorem unitPropagateWithTrailAux_eq_of_le {V : Type*} [DecidableEq V] (ψ : CNF V) :
    ∀ n m : ℕ, ψ.length ≤ n → ψ.length ≤ m →
      CNF.unitPropagateWithTrailAux n ψ = CNF.unitPropagateWithTrailAux m ψ := by
  induction ψ using CNF.unitPropagate_ind with
  | base ψ hn =>
    intro n m _ _
    cases n <;> cases m <;> simp [CNF.unitPropagateWithTrailAux, hn]
  | step ψ w hs ihψ =>
    intro n m hn hm
    have hp : 0 < ψ.length := List.length_pos_of_mem (CNF.mem_of_findUnit?_eq_some hs)
    have hlw : (ψ.restrict w.1 w.2).length < ψ.length :=
      CNF.length_restrict_lt (CNF.mem_of_findUnit?_eq_some hs) List.mem_cons_self
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp only [CNF.unitPropagateWithTrailAux, hs]
    rw [ihψ n' m' (by omega) (by omega)]

/-- Helper: unfolding `unitTrail` and `unitPropagate` on a unit clause step. -/
private theorem unitPropagate_step_eq {V : Type*} [DecidableEq V] {φ : CNF V} {u : Literal V}
    (hsome : φ.findUnit? = some u) :
    φ.unitTrail = u :: (φ.restrict u.1 u.2).unitTrail ∧
      φ.unitPropagate = (φ.restrict u.1 u.2).unitPropagate := by
  have hpos : 0 < φ.length := List.length_pos_of_mem (CNF.mem_of_findUnit?_eq_some hsome)
  have hlt : (φ.restrict u.1 u.2).length < φ.length :=
    CNF.length_restrict_lt (CNF.mem_of_findUnit?_eq_some hsome) List.mem_cons_self
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : φ.length ≠ 0)
  have hwt : φ.unitPropagateWithTrail =
      (u :: (φ.restrict u.1 u.2).unitTrail, (φ.restrict u.1 u.2).unitPropagate) := by
    rw [CNF.unitPropagateWithTrail, hk]
    simp only [CNF.unitPropagateWithTrailAux, hsome]
    rw [unitPropagateWithTrailAux_eq_of_le (φ.restrict u.1 u.2) k (φ.restrict u.1 u.2).length
      (by omega) le_rfl]
    rfl
  exact ⟨by simp [CNF.unitTrail, hwt], by simp [CNF.unitPropagate, hwt]⟩

/-- Helper: once the empty clause `[]` appears in a CNF, it remains present after iterated unit
propagation. -/
private theorem nil_mem_unitPropagate {V : Type*} [DecidableEq V] {φ : CNF V}
    (h : [] ∈ φ) : [] ∈ φ.unitPropagate := by
  induction φ using CNF.unitPropagate_ind with
  | base φ hnone =>
    have htrail : φ.unitTrail = [] := by
      rw [CNF.unitTrail, CNF.unitPropagateWithTrail]
      cases hlen : φ.length with
      | zero => rfl
      | succ k => simp [CNF.unitPropagateWithTrailAux, hnone]
    have hprop : φ.unitPropagate = φ := by
      rw [CNF.unitPropagate_eq_restrictList, htrail, CNF.restrictList_nil]
    rwa [hprop]
  | step φ u hsome ih =>
    rw [(unitPropagate_step_eq hsome).2]
    exact ih (nil_mem_restrict h u.1 u.2)

/-- Every unit clause `[l]` in `φ` is either forced into `φ.unitTrail` or triggers an
empty-clause conflict in `φ.unitPropagate`. -/
theorem mem_unitTrail_or_nil_mem_unitPropagate {V : Type*} [DecidableEq V] {φ : CNF V}
    {l : Literal V} (hl : [l] ∈ φ) :
    l ∈ φ.unitTrail ∨ [] ∈ φ.unitPropagate := by
  by_cases hnil : [] ∈ φ.unitPropagate
  · exact Or.inr hnil
  · left
    induction φ using CNF.unitPropagate_ind with
    | base φ hnone =>
      exact absurd (CNF.findUnit?_eq_none_iff.mp hnone [l] hl) (by simp)
    | step φ u hsome ih =>
      have hsplit := unitPropagate_step_eq hsome
      rw [hsplit.1, List.mem_cons]
      rw [hsplit.2] at hnil
      by_cases heq : l = u
      · exact Or.inl heq
      · right
        have hnotmem : (u.1, u.2) ∉ ([l] : Clause V) := by
          simp only [List.mem_singleton]
          exact fun h ↦ heq h.symm
        by_cases hvar : l.1 = u.1
        · have hneg : l = (u.1, !u.2) := by
            obtain ⟨lv, lb⟩ := l
            obtain ⟨uv, ub⟩ := u
            simp only at hvar
            subst hvar
            cases lb <;> cases ub <;> simp_all
          have hnil_step : [] ∈ φ.restrict u.1 u.2 :=
            CNF.mem_restrict.mpr ⟨[l], hl, hnotmem, by simp [hneg]⟩
          exact absurd (nil_mem_unitPropagate hnil_step) hnil
        · have hne : l ≠ (u.1, !u.2) := fun h ↦ by
            have := congrArg Prod.fst h
            exact hvar this
          have hl' : [l] ∈ φ.restrict u.1 u.2 :=
            CNF.mem_restrict.mpr ⟨[l], hl, hnotmem, by simp [hne]⟩
          exact ih hl' hnil

/-- Every satisfying assignment of `φ` in `Ω(ρ)` also belongs to the BCP-propagated subcube
`Ω((withAssumptions φ ρ).unitTrail)`. -/
theorem solutionSet_inter_subset_bcp_subcube {n : ℕ} (φ : CNF (Fin n))
    (ρ : List (Literal (Fin n))) :
    solutionSet n φ ∩ restrictedSubcube n ρ ⊆
      restrictedSubcube n (withAssumptions φ ρ).unitTrail := by
  intro x hx
  rw [← solutionSet_withAssumptions_eq_inter, mem_solutionSet_iff,
    ← CNF.eval_unitPropagate_iff] at hx
  exact mem_restrictedSubcube_iff.mpr hx.1

/-- If BCP on `F ∧ ⋀ ρ` derives the empty clause, then `F` has no satisfying assignment in the
subcube `Ω(ρ)`. -/
theorem bcp_conflict_refutes_subcube {n : ℕ} {φ : CNF (Fin n)} {ρ : List (Literal (Fin n))}
    (hconf : [] ∈ (withAssumptions φ ρ).unitPropagate) :
    solutionSet n φ ∩ restrictedSubcube n ρ = ∅ := by
  rw [← solutionSet_withAssumptions_eq_inter, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  exact CNF.not_satisfiable_of_nil_mem_unitPropagate hconf ⟨x, mem_solutionSet_iff.mp hx⟩

/-- When BCP on `F ∧ ⋀ ρ` does not derive a conflict, every assumption literal `l ∈ ρ` belongs
to the forced BCP trail, so `Ω(trail) ⊆ Ω(ρ)` (`main.tex:587-589`). -/
theorem bcp_subcube_subset {n : ℕ} {φ : CNF (Fin n)} {ρ : List (Literal (Fin n))}
    (hnoconf : [] ∉ (withAssumptions φ ρ).unitPropagate) :
    restrictedSubcube n (withAssumptions φ ρ).unitTrail ⊆ restrictedSubcube n ρ := by
  intro x hx
  rw [mem_restrictedSubcube_iff] at hx ⊢
  intro l hl
  have hunit : [l] ∈ withAssumptions φ ρ :=
    List.mem_append_right φ (List.mem_map.mpr ⟨l, hl, rfl⟩)
  have hmem := (mem_unitTrail_or_nil_mem_unitPropagate hunit).resolve_right hnoconf
  exact hx l hmem

/-- Exact BCP subcube cardinality and contraction (`main.tex:587-589`): the BCP-extended subcube
has exact size `2^{n - |trail|}`, and when BCP encounters no conflict it satisfies
`|Ω(trail)| ≤ |Ω(ρ)|` while preserving the exact solution set `𝒮(F) ∩ Ω(ρ)`. -/
theorem card_bcp_subcube_eq (n : ℕ) (φ : CNF (Fin n)) (ρ : List (Literal (Fin n))) :
    (restrictedSubcube n (withAssumptions φ ρ).unitTrail).card =
      2 ^ (n - (withAssumptions φ ρ).unitTrail.length) :=
  card_restrictedSubcube n (CNF.unitTrail_nodup_vars (withAssumptions φ ρ))

/-- Without a BCP conflict, BCP shrinks or preserves the subcube cardinality
`2^{n - |trail|} ≤ 2^{n - |ρ|}` while preserving `𝒮(F) ∩ Ω(trail) = 𝒮(F) ∩ Ω(ρ)`. -/
theorem bcp_extends_subcube {n : ℕ} {φ : CNF (Fin n)} {ρ : List (Literal (Fin n))}
    (hnoconf : [] ∉ (withAssumptions φ ρ).unitPropagate) :
    (restrictedSubcube n (withAssumptions φ ρ).unitTrail).card ≤ (restrictedSubcube n ρ).card ∧
      solutionSet n φ ∩ restrictedSubcube n (withAssumptions φ ρ).unitTrail =
        solutionSet n φ ∩ restrictedSubcube n ρ := by
  have hsub := bcp_subcube_subset hnoconf
  have hsol := solutionSet_inter_subset_bcp_subcube φ ρ
  refine ⟨Finset.card_le_card hsub, ?_⟩
  ext x
  simp only [Finset.mem_inter]
  exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨hx1, hsub hx2⟩,
    fun ⟨hx1, hx2⟩ ↦ ⟨hx1, hsol (Finset.mem_inter.mpr ⟨hx1, hx2⟩)⟩⟩

end Papers.arxiv_2605_04033
