module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Duc Nguyen, Tuyen Van Kieu, Khanh Van
   To, "Compact SAT and MaxSAT Encodings for Business-to-Business Meeting Scheduling with
   Idle-Time Balancing", arXiv:2608.00614, https://arxiv.org/abs/2608.00614. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2608_00614.Defs
public import Papers.arxiv_2608_00614.DomainFiltering
public import Papers.arxiv_2608_00614.IdleTimeEncoding
public import Papers.arxiv_2608_00614.PrecedenceEncoding

/-!
# MaxSAT and Bounded-SAT Optimization Equivalence (Section 5)

This module formalizes Section 5 of `arXiv:2608.00614`, assembling the complete hard CNF `F`
(core feasibility + `Pairwise`/`SparseSuffix` precedence + span-and-range idle-time encoding)
and proving exactness of both optimization approaches:

* **MaxSAT (`UWrMaxSAT`)**: treating `F` as hard clauses and assigning unit weight to each soft
  clause `¬g_k` (`1 ≤ k ≤ U`), the falsified soft-clause count `CNF.countUnsat` equals `Δ_I(S)`.
* **SAT Binary Search (`Non-Incremental SAT` / `Incremental SAT`)**: testing
  `F ∧ CNF(∑_{k=1}^U g_k ≤ B)` via Sinz's sequential counter is exact for `Δ_I(S) ≤ B` and
  monotone in `B`, with `B₀ = 0` immediately optimal.

## Main definitions

* `B2BInstance.embeddedPrecCNF`: precedence CNF embedded into `EncodingVar M P`.
* `B2BInstance.fullHardCNF`: complete hard formula `F`.
* `B2BInstance.softIdleClauses`: unit soft clauses `¬g_k` for `1 ≤ k ≤ U`.
* `B2BInstance.boundedSATCNF`: bounded-SAT decision formula `F ∧ CNF(∑_{k=1}^U g_k ≤ B)`.

## Main results

* `B2BInstance.fullHardCNF_sound`, `B2BInstance.fullHardCNF_complete`: bidirectional model
  correspondence preserving the objective `countUnsat σ (softIdleClauses) = Δ_I(S)`.
* `B2BInstance.maxsat_exact_equivalence`, `B2BInstance.maxsat_reduced_equivalence`: exact
  equivalence between MaxSAT optimization and minimizing `Δ_I(S)` (including end-to-end with
  Algorithm 1 reduced domains).
* `B2BInstance.boundedSAT_satisfiable_iff`, `B2BInstance.boundedSAT_monotone`,
  `B2BInstance.zero_idleRange_optimal`: exactness, monotonicity, and zero-range optimality for
  SAT binary search.
-/

public section

namespace Papers.arxiv_2608_00614

open Cslib.Logic.PL

universe u v

namespace B2BInstance

variable {M : Type u} {P : Type v}
variable [Fintype M] [DecidableEq M] [Fintype P] [DecidableEq P]

/-- Precedence CNF embedded into `EncodingVar M P` for either `Pairwise` or `SparseSuffix`. -/
noncomputable def embeddedPrecCNF (A : M → Finset ℕ) (R : Finset (PrecRel M))
    (precChoice : PrecEncodingChoice) : CNF (EncodingVar M P) :=
  match precChoice with
  | .pairwise => (pairwisePrecCNF A R).relabel liftPrecVar
  | .sparseSuffix => (sparseSuffixPrecCNF A R).relabel liftPrecVar

/-- Complete base hard CNF `F` (Section 5, `main.tex:259`): core feasibility + precedence
(`Pairwise` or `SparseSuffix`) + span-and-range idle-time encoding. -/
noncomputable def fullHardCNF (inst : B2BInstance M P) (A : M → Finset ℕ)
    (R : Finset (PrecRel M)) (precChoice : PrecEncodingChoice) : CNF (EncodingVar M P) :=
  inst.coreFeasCNF A EncodingVar.assign EncodingVar.capReg ++
    embeddedPrecCNF A R precChoice ++
    inst.idleEncodingCNF A

/-- Unit-weight MaxSAT soft clauses `¬g_k` for `1 ≤ k ≤ U` (`main.tex:259`; empty when
`|P★| ≤ 1`). -/
@[expose] def softIdleClauses (inst : B2BInstance M P) (A : M → Finset ℕ) :
    CNF (EncodingVar M P) :=
  if 2 ≤ inst.activeParticipants.card then
    (List.range' 1 (inst.globalIdleUpperBound A)).map fun k ↦ [(.gap k, false)]
  else
    []

/-- The number of falsified soft clauses `¬g_k` equals the number of true gap literals `g_k`. -/
theorem countUnsat_softIdleClauses (inst : B2BInstance M P) (A : M → Finset ℕ)
    (σ : EncodingVar M P → Bool) :
    (inst.softIdleClauses A).countUnsat σ =
      if 2 ≤ inst.activeParticipants.card then
        (List.range' 1 (inst.globalIdleUpperBound A)).countP fun k ↦ σ (.gap k)
      else
        0 := by
  unfold softIdleClauses
  split_ifs with hcard
  · rw [CNF.countUnsat, List.countP_map]
    apply List.countP_congr
    intro k _
    cases h : σ (.gap k) <;> simp [Clause.eval, Literal.eval, h]
  · simp [CNF.countUnsat]

/-- Soundness of the full MaxSAT encoding (`main.tex:259`): every model `σ` of `fullHardCNF`
(for any `R` equivalent to `SatisfiesPrecedence` and `A ⊆ T`) decodes to a feasible schedule `S`
on `A` whose MaxSAT cost `countUnsat σ (softIdleClauses)` equals `Δ_I(S)`. -/
theorem fullHardCNF_sound (inst : B2BInstance M P) {A : M → Finset ℕ}
    (hA : ∀ m, A m ⊆ inst.slots) {R : Finset (PrecRel M)}
    (hRequiv : ∀ S, SatisfiesRelations R S ↔ inst.SatisfiesPrecedence S)
    (precChoice : PrecEncodingChoice) {σ : EncodingVar M P → Bool}
    (hσ : (inst.fullHardCNF A R precChoice).eval σ = true) :
    ∃ S : M → ℕ, inst.IsFeasibleOn A S ∧
      (inst.softIdleClauses A).countUnsat σ = inst.idleRange S := by
  unfold fullHardCNF at hσ
  simp only [CNF.eval_append, Bool.and_eq_true] at hσ
  rcases hσ with ⟨⟨hcore, hprec⟩, hidle⟩
  have hAssignInj : ∀ (m₁ : M) t₁ (m₂ : M) t₂,
      (EncodingVar.assign (P := P) m₁ t₁) = EncodingVar.assign m₂ t₂ → m₁ = m₂ ∧ t₁ = t₂ := by
    intro m₁ t₁ m₂ t₂ h
    cases h
    exact ⟨rfl, rfl⟩
  rcases inst.coreFeasCNF_sound hA hAssignInj hcore with ⟨S, hSA, hS_ind, hno, hcap⟩
  have hprec_S : SatisfiesRelations R S := by
    have hassigned : ∀ m, ∃ t ∈ A m, σ (.assign m t) = true := fun m ↦
      ⟨S m, hSA m, by simp [hS_ind m (S m) (hSA m)]⟩
    have hpw_sig :
        (pairwisePrecCNF A R).eval
          (canonicalSuffixAssign A (fun m t ↦ σ (.assign m t))) = true := by
      cases precChoice with
      | pairwise =>
        simp only [embeddedPrecCNF, CNF.eval_relabel] at hprec
        rw [eval_pairwisePrecCNF_eq_true_iff] at hprec ⊢
        simpa only [Function.comp_apply, liftPrecVar_assign, canonicalSuffixAssign_assign]
          using hprec
      | sparseSuffix =>
        simp only [embeddedPrecCNF, CNF.eval_relabel] at hprec
        exact (suffix_equivalence A R (fun m t ↦ σ (.assign m t)) hassigned).mpr
          ⟨σ ∘ liftPrecVar, fun _ _ ↦ rfl, hprec⟩
    rw [← eval_pairwisePrecCNF_scheduleIndicator_iff A R hSA]
    rw [eval_pairwisePrecCNF_eq_true_iff] at hpw_sig ⊢
    intro r hr t ht u hu hgt
    have h1 := hpw_sig r hr t ht u hu hgt
    simpa only [canonicalSuffixAssign_assign, scheduleIndicator_eq_decide,
      hS_ind r.pred t ht, hS_ind r.succ u hu] using h1
  have hidle_spec := inst.idleEncodingCNF_sound hA hSA hno hS_ind hidle
  refine ⟨S, ⟨hSA, hno, hcap, (hRequiv S).mp hprec_S⟩, ?_⟩
  rw [inst.countUnsat_softIdleClauses]
  split_ifs with hcard
  · exact (hidle_spec.2.2.2 hcard).2
  · exact (inst.idleRange_eq_zero_of_card_le_one S (by omega)).symm

/-- Completeness of the full MaxSAT encoding (`main.tex:259`): every feasible schedule `S` on `A`
extends to a model `σ` of `fullHardCNF` whose MaxSAT cost `countUnsat σ (softIdleClauses)` equals
`Δ_I(S)`. -/
theorem fullHardCNF_complete (inst : B2BInstance M P) {A : M → Finset ℕ}
    (hA : ∀ m, A m ⊆ inst.slots) {R : Finset (PrecRel M)}
    (hRequiv : ∀ S, SatisfiesRelations R S ↔ inst.SatisfiesPrecedence S)
    (precChoice : PrecEncodingChoice) {S : M → ℕ} (hS : inst.IsFeasibleOn A S) :
    ∃ σ : EncodingVar M P → Bool,
      (inst.fullHardCNF A R precChoice).eval σ = true ∧
      (inst.softIdleClauses A).countUnsat σ = inst.idleRange S := by
  have hAssignInj : ∀ (m₁ : M) t₁ (m₂ : M) t₂,
      (EncodingVar.assign (P := P) m₁ t₁) = EncodingVar.assign m₂ t₂ → m₁ = m₂ ∧ t₁ = t₂ := by
    intro m₁ t₁ m₂ t₂ h
    cases h
    exact ⟨rfl, rfl⟩
  have hRegInj : ∀ t₁ i₁ j₁ t₂ i₂ j₂,
      (EncodingVar.capReg (M := M) (P := P) t₁ i₁ j₁) = EncodingVar.capReg t₂ i₂ j₂ →
        t₁ = t₂ ∧ i₁ = i₂ ∧ j₁ = j₂ := by
    intro t₁ i₁ j₁ t₂ i₂ j₂ h
    cases h
    exact ⟨rfl, rfl, rfl⟩
  have hDisj : ∀ (m : M) t t' i j,
      (EncodingVar.capReg (M := M) (P := P) t' i j) ≠ EncodingVar.assign m t := by
    intro _ _ _ _ _ h
    cases h
  let base0 : EncodingVar M P → Bool := fun v ↦
    match v with
    | .assign m t => scheduleIndicator S m t
    | .suffix i c => canonicalSuffixAssign A (scheduleIndicator S) (.suffix i c)
    | _ => false
  let base1 : EncodingVar M P → Bool := inst.canonicalIdleAssign A S base0
  have hbase1_assign : ∀ m t, base1 (.assign m t) = decide (S m = t) := fun m t ↦ by
    simp only [base1, base0, canonicalIdleAssign_assign, scheduleIndicator_eq_decide]
  rcases inst.coreFeasCNF_complete hAssignInj hRegInj hDisj hS.1 hS.2.1 hS.2.2.1 base1 hbase1_assign
    with ⟨σ, hσ_out, hcore_sat⟩
  have hσ_assign : ∀ m t, σ (.assign m t) = decide (S m = t) := fun m t ↦ by
    rw [hσ_out _ fun _ _ _ h ↦ by cases h]
    exact hbase1_assign m t
  have hσ_suffix : ∀ i c,
      σ (.suffix i c) = canonicalSuffixAssign A (scheduleIndicator S) (.suffix i c) := fun i c ↦ by
    rw [hσ_out _ fun _ _ _ h ↦ by cases h]
    simp [base1, base0]
  have hσ_lift : σ ∘ liftPrecVar = canonicalSuffixAssign A (scheduleIndicator S) := by
    funext v
    cases v with
    | assign m t => exact hσ_assign m t
    | suffix i c => exact hσ_suffix i c
  have hprec_sat : (embeddedPrecCNF A R precChoice).eval σ = true := by
    have hR : SatisfiesRelations R S := (hRequiv S).mpr hS.2.2.2
    have hpw : (pairwisePrecCNF A R).eval (canonicalSuffixAssign A (scheduleIndicator S)) = true :=
      (eval_pairwisePrecCNF_scheduleIndicator_iff A R hS.1).mpr hR
    cases precChoice with
    | pairwise =>
      simp only [embeddedPrecCNF, CNF.eval_relabel, hσ_lift]
      exact hpw
    | sparseSuffix =>
      simp only [embeddedPrecCNF, CNF.eval_relabel, hσ_lift]
      have hassigned : ∀ m, ∃ t ∈ A m, scheduleIndicator S m t = true := fun m ↦
        ⟨S m, hS.1 m, scheduleIndicator_self S m⟩
      exact eval_sparseSuffixPrecCNF_canonical_of_pairwise A R (scheduleIndicator S) hassigned hpw
  have hidle_sat : (inst.idleEncodingCNF A).eval σ = true := by
    have hbase_sat := inst.idleEncodingCNF_complete hA hS.1 hS.2.1 base0 (fun _ _ _ ↦ rfl)
    rw [← hbase_sat]
    apply CNF.eval_congr
    intro v hv
    apply hσ_out
    intro t i j heq
    subst heq
    rcases inst.var_of_mem_idleEncodingCNF A hv with ⟨_, _, h⟩ | haux
    · cases h
    · exact haux
  have hfull_sat : (inst.fullHardCNF A R precChoice).eval σ = true := by
    simp [fullHardCNF, hcore_sat, hprec_sat, hidle_sat]
  have hidle_spec := inst.idleEncodingCNF_sound hA hS.1 hS.2.1 (fun m t _ ↦ hσ_assign m t) hidle_sat
  refine ⟨σ, hfull_sat, ?_⟩
  rw [inst.countUnsat_softIdleClauses]
  split_ifs with hcard
  · exact (hidle_spec.2.2.2 hcard).2
  · exact (inst.idleRange_eq_zero_of_card_le_one S (by omega)).symm

/-- **MaxSAT Exactness Theorem (Section 5, `main.tex:259`)**: for any `R` equivalent to
`SatisfiesPrecedence` (such as `Direct-E` or `Closure-E*` for acyclic `E`), either precedence
encoding (`Pairwise` or `SparseSuffix`), and any bound `B : ℕ`, there exists a model `σ` of
`fullHardCNF` with MaxSAT cost `countUnsat σ (softIdleClauses) ≤ B` if and only if there exists
a feasible schedule `S` on `A` with `Δ_I(S) ≤ B`. -/
theorem maxsat_exact_equivalence (inst : B2BInstance M P) {A : M → Finset ℕ}
    (hA : ∀ m, A m ⊆ inst.slots) {R : Finset (PrecRel M)}
    (hRequiv : ∀ S, SatisfiesRelations R S ↔ inst.SatisfiesPrecedence S)
    (precChoice : PrecEncodingChoice) (B : ℕ) :
    (∃ σ : EncodingVar M P → Bool,
      (inst.fullHardCNF A R precChoice).eval σ = true ∧
      (inst.softIdleClauses A).countUnsat σ ≤ B) ↔
    (∃ S : M → ℕ, inst.IsFeasibleOn A S ∧ inst.idleRange S ≤ B) := by
  constructor
  · rintro ⟨σ, hsat, hcost⟩
    rcases inst.fullHardCNF_sound hA hRequiv precChoice hsat with ⟨S, hS, hEq⟩
    exact ⟨S, hS, hEq ▸ hcost⟩
  · rintro ⟨S, hS, hle⟩
    rcases inst.fullHardCNF_complete hA hRequiv precChoice hS with ⟨σ, hsat, hEq⟩
    exact ⟨σ, hsat, hEq.symm ▸ hle⟩

/-- **End-to-End Reduced Compact MaxSAT Equivalence (Sections 4–5)**: combining Algorithm 1
(Proposition 1), `Direct-E`/`Closure-E*` (Proposition 2), `Pairwise`/`SparseSuffix`
(Proposition 3), and the span-based idle-time encoding (`eq:span-threshold`, `eq:range-sum`),
when Algorithm 1 returns reduced domains `D` on an acyclic instance, the compact MaxSAT model
achieves cost `≤ B` if and only if the original B2B instance has a feasible schedule with
`Δ_I(S) ≤ B`. -/
theorem maxsat_reduced_equivalence (inst : B2BInstance M P) [DecidableRel inst.prec.Adj]
    (hacyc : IsAcyclic inst.prec) (filterChoice relChoice : FilterChoice)
    (precChoice : PrecEncodingChoice) {D : M → Finset ℕ}
    (hred : inst.filterDomains filterChoice = .reduced D) (B : ℕ) :
    (∃ σ : EncodingVar M P → Bool,
      (inst.fullHardCNF D (inst.selectedRelations relChoice) precChoice).eval σ = true ∧
      (inst.softIdleClauses D).countUnsat σ ≤ B) ↔
    (∃ S : M → ℕ, inst.IsFeasible S ∧ inst.idleRange S ≤ B) := by
  have hD_sub : ∀ m, D m ⊆ inst.slots := fun m ↦
    (inst.filterDomains_reduced_subset hred m).trans (inst.initDomain_subset m)
  have hRequiv : ∀ S, SatisfiesRelations (inst.selectedRelations relChoice) S ↔
      inst.SatisfiesPrecedence S := by
    intro S
    cases relChoice with
    | direct => exact inst.satisfiesRelations_directRelations_iff S
    | closure =>
      rw [inst.selectedRelations_closure, ← inst.closure_equivalence hacyc]
      exact inst.satisfiesRelations_directRelations_iff S
  rw [inst.maxsat_exact_equivalence hD_sub hRequiv precChoice B]
  constructor
  · rintro ⟨S, hSD, hle⟩
    exact ⟨S, (inst.isFeasibleOn_reduced_iff hred S).mp hSD, hle⟩
  · rintro ⟨S, hS, hle⟩
    exact ⟨S, (inst.isFeasibleOn_reduced_iff hred S).mpr hS, hle⟩

/-- Bounded-SAT formula `F ∧ CNF(∑_{k=1}^U g_k ≤ B)` used by `Non-Incremental SAT` and
`Incremental SAT` binary search (Section 5, `main.tex:259`). -/
noncomputable def boundedSATCNF (inst : B2BInstance M P) (A : M → Finset ℕ)
    (R : Finset (PrecRel M)) (precChoice : PrecEncodingChoice) (B : ℕ) :
    CNF (EncodingVar M P) :=
  inst.fullHardCNF A R precChoice ++
    if 2 ≤ inst.activeParticipants.card then
      seqCounterCNF
        ((List.range' 1 (inst.globalIdleUpperBound A)).map EncodingVar.gap)
        EncodingVar.boundReg B
    else
      []

/-- **Bounded-SAT Exactness (Section 5, `main.tex:259`)**: `F ∧ CNF(∑_{k=1}^U g_k ≤ B)` is
satisfiable if and only if there exists a feasible schedule `S` on `A` with `Δ_I(S) ≤ B`. -/
theorem boundedSAT_satisfiable_iff (inst : B2BInstance M P) {A : M → Finset ℕ}
    (hA : ∀ m, A m ⊆ inst.slots) {R : Finset (PrecRel M)}
    (hRequiv : ∀ S, SatisfiesRelations R S ↔ inst.SatisfiesPrecedence S)
    (precChoice : PrecEncodingChoice) (B : ℕ) :
    (inst.boundedSATCNF A R precChoice B).Satisfiable ↔
      ∃ S : M → ℕ, inst.IsFeasibleOn A S ∧ inst.idleRange S ≤ B := by
  constructor
  · rintro ⟨σ, hsat⟩
    unfold boundedSATCNF at hsat
    rw [CNF.eval_append, Bool.and_eq_true] at hsat
    rcases hsat with ⟨hhard, hbd⟩
    rcases inst.fullHardCNF_sound hA hRequiv precChoice hhard with ⟨S, hS, hcost⟩
    refine ⟨S, hS, ?_⟩
    rw [← hcost, inst.countUnsat_softIdleClauses]
    split_ifs at hbd ⊢ with hcard
    · have hcnt := eval_seqCounterCNF_sound hbd
      simpa [List.countP_map, Function.comp_def] using hcnt
    · exact Nat.zero_le B
  · rintro ⟨S, hS, hle⟩
    rcases inst.fullHardCNF_complete hA hRequiv precChoice hS with ⟨σ₀, hhard0, hcost0⟩
    by_cases hcard : 2 ≤ inst.activeParticipants.card
    · have hcnt_le :
          ((List.range' 1 (inst.globalIdleUpperBound A)).map EncodingVar.gap).countP σ₀ ≤ B := by
        rw [inst.countUnsat_softIdleClauses] at hcost0
        simp only [hcard, ↓reduceIte] at hcost0
        rw [List.countP_map]
        simpa [Function.comp_def, hcost0] using hle
      rcases exists_seqCounterCNF_of_countP_le
        (xs := (List.range' 1 (inst.globalIdleUpperBound A)).map EncodingVar.gap)
        (reg := EncodingVar.boundReg) (K := B) (σ₀ := σ₀)
        (fun x hx _ _ _ _ _ ↦ by
          rw [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; intro h; cases h)
        (fun i₁ j₁ i₂ j₂ _ _ _ _ _ _ h ↦ by cases h; exact ⟨rfl, rfl⟩)
        hcnt_le with ⟨σ, hσ_out, hseq_sat⟩
      refine ⟨σ, ?_⟩
      unfold boundedSATCNF
      rw [CNF.eval_append, Bool.and_eq_true]
      refine ⟨?_, by simp [hcard, hseq_sat]⟩
      rw [← hhard0]
      apply CNF.eval_congr
      intro v hv
      apply hσ_out
      intro i j _ _ _ heq
      subst heq
      rw [CNF.mem_vars] at hv
      rcases hv with ⟨cl, hcl, b, hlb⟩
      unfold fullHardCNF at hcl
      simp only [List.mem_append] at hcl
      rcases hcl with (hcl | hcl) | hcl
      · have hv_core : EncodingVar.boundReg i j ∈
            (inst.coreFeasCNF A EncodingVar.assign EncodingVar.capReg).vars :=
          CNF.mem_vars.mpr ⟨cl, hcl, b, hlb⟩
        rcases inst.var_of_mem_coreFeasCNF A EncodingVar.assign EncodingVar.capReg hv_core with
          ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
      · cases precChoice <;>
          · simp only [embeddedPrecCNF, CNF.relabel, List.mem_map] at hcl
            rcases hcl with ⟨_, _, rfl⟩
            simp only [Clause.relabel, List.mem_map, Prod.map] at hlb
            rcases hlb with ⟨⟨v', _⟩, _, hEq⟩
            cases v' <;> cases hEq
      · have hv_idle : EncodingVar.boundReg i j ∈ (inst.idleEncodingCNF A).vars :=
          CNF.mem_vars.mpr ⟨cl, hcl, b, hlb⟩
        rcases inst.var_of_mem_idleEncodingCNF A hv_idle with ⟨_, _, h⟩ | haux
        · cases h
        · exact haux
    · exact ⟨σ₀, by simp [boundedSATCNF, hcard, hhard0]⟩

/-- **Monotonicity of Bounded-SAT Feasibility (Section 5, `main.tex:259`)**: satisfiability of
`F ∧ CNF(∑_{k=1}^U g_k ≤ B)` is monotone in the bound `B`, justifying binary search over
`B ∈ [0, B₀ - 1]`. -/
theorem boundedSAT_monotone (inst : B2BInstance M P) {A : M → Finset ℕ}
    (hA : ∀ m, A m ⊆ inst.slots) {R : Finset (PrecRel M)}
    (hRequiv : ∀ S, SatisfiesRelations R S ↔ inst.SatisfiesPrecedence S)
    (precChoice : PrecEncodingChoice) {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    (hsat : (inst.boundedSATCNF A R precChoice B₁).Satisfiable) :
    (inst.boundedSATCNF A R precChoice B₂).Satisfiable := by
  rw [inst.boundedSAT_satisfiable_iff hA hRequiv precChoice] at hsat ⊢
  rcases hsat with ⟨S, hS, hle⟩
  exact ⟨S, hS, hle.trans hB⟩

/-- **Optimality of Zero Idle-Time Range (Section 5, `main.tex:259`)**: any feasible schedule
with `Δ_I(S) = 0` is globally optimal. -/
theorem zero_idleRange_optimal (inst : B2BInstance M P) {S : M → ℕ}
    (hzero : inst.idleRange S = 0) (S' : M → ℕ) :
    inst.idleRange S ≤ inst.idleRange S' := by
  rw [hzero]
  exact Nat.zero_le _

end B2BInstance

end Papers.arxiv_2608_00614
