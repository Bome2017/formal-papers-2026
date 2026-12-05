module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joseph Vidal-Rosset,
"A Proof in Coq that Core Logic is not Paraconsistent", arXiv:2606.05953 (2026-07-17),
https://arxiv.org/abs/2606.05953. Original paper copyright (c) 2026 Joseph Vidal-Rosset,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Logic.ProofTheory.RefutationSystem
public import Papers.arxiv_2606_05953.Defs

import Papers.arxiv_2606_05953.Fragment
import Papers.arxiv_2606_05953.Inversion

/-!
# Refutation Systems, Łukasiewicz Correctness vs. Incorrectness, and Antisequent Collapses

Instantiation of the abstract Łukasiewicz–Tiomkin–Goranko refutation framework from
`PaperLib.Logic.ProofTheory.RefutationSystem` on the monotone-pool calculus (`CoreDerivable`)
and Tennant's strict calculus (`StrictCoreDerivable`) for fragment $\mathcal{F}$ of Core logic,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_05953.CoreRefutable`, `claim1RejectAxioms`, `antiDns1InstanceRules`,
  `antiDns1Rules`, `coreRefutable_iff_refutable`, `CoreRefutable.to_general_refutable`,
  `anti_dns1_minimal`, `anti_dns1_holds_minimal`, `refutation_system_LCorrect_minimal`,
  `refutation_system_general_LCorrect_minimal`, `CoreRefutable.not_coreDerivable_minimal`:
  the refutation system $\mathsf{R}$ for $\lnot A, A \nvdash B$, general $\overline{DNS.1}$
  preservation from `DNS.1` invertibility, and Ł-correctness for $\mathcal{F}_{\mathbf{M}}$.
* `Papers.arxiv_2606_05953.refutation_system_LIncorrect_core`,
  `exists_coreRefutable_coreDerivable_core`, `strict_refutation_system_LIncorrect_core`,
  `claim1_false`, `claim1_false_at_0_1`, `strict_claim1_false`, `strict_claim1_false_at_0_1`:
  Ł-incorrectness of $\mathsf{R}$ for $\mathcal{F}_{\mathbb{C}}$ and conditional collapse of
  $\lnot A, A \nvdash B$ under both monotone and strict zero-dilution derivations.
* `Papers.arxiv_2606_05953.claim1_holds_core`, `strict_claim1_holds_core`,
  `anti_dns1_LIncorrect_core`, `core_separation_and_rule_failure`:
  validity of the base antisequent $\lnot A, A \nvdash B$ in $\mathcal{F}_{\mathbb{C}}$, failure
  of $\overline{DNS.1}$ in $\mathcal{F}_{\mathbb{C}}$, separation sequent between
  $\mathcal{F}_{\mathbf{M}}$ and $\mathcal{F}_{\mathbb{C}}$, and rule-failure localization.
* `Papers.arxiv_2606_05953.Claim2Refutable`, `claim2RejectAxioms`,
  `antiDns1Claim2InstanceRules`, `claim2Refutable_iff_refutable`,
  `anti_dns1_claim2_holds_minimal`, `claim2_refutation_system_LCorrect_minimal`,
  `claim2_refutation_system_LIncorrect_core`, `claim2_false`, `claim2_false_at_0_1`,
  `claim2_holds_core`, `strict_claim2_holds_core`, `anti_dns1_claim2_LIncorrect_core`,
  `claim2_core_separation_and_rule_failure`:
  full explicit refutation system and collapse for the negated-conclusion antisequent
  $\lnot A, A \nvdash \lnot B$.
* `Papers.arxiv_2606_05953.joint_nonvacuity_witness_nat`:
  joint non-vacuity witness on `ℕ` verifying consistency, Ł-correctness in
  $\mathcal{F}_{\mathbf{M}}$, validity of both base antisequents in $\mathcal{F}_{\mathbb{C}}$,
  collision derivations, and Ł-incorrectness in $\mathcal{F}_{\mathbb{C}}$.

## Source correspondence

* `core_logic_is_not_paraconsistent.tex`
  (`\label{sec:antidns}`, Block D):
  `CoreRefutable`, `claim1RejectAxioms`, `antiDns1InstanceRules`, `antiDns1Rules`,
  `coreRefutable_iff_refutable`, `CoreRefutable.to_general_refutable`, `anti_dns1_minimal`,
  `anti_dns1_holds_minimal`, `refutation_system_LCorrect_minimal`,
  `refutation_system_general_LCorrect_minimal`, `CoreRefutable.not_coreDerivable_minimal`.
* `core_logic_is_not_paraconsistent.tex`
  (`\label{sec:contradiction}`, Block E):
  `refutation_system_LIncorrect_core`, `exists_coreRefutable_coreDerivable_core`,
  `strict_refutation_system_LIncorrect_core`, `claim1_false`, `claim1_false_at_0_1`,
  `strict_claim1_false`, `strict_claim1_false_at_0_1`.
* `core_logic_is_not_paraconsistent.tex`
  (`\label{sec:contradiction}`, Block F):
  `claim1_holds_core`, `strict_claim1_holds_core`, `anti_dns1_LIncorrect_core`,
  `core_separation_and_rule_failure`.
* `core_logic_is_not_paraconsistent.tex`:
  `Claim2Refutable`, `claim2RejectAxioms`, `antiDns1Claim2InstanceRules`,
  `claim2Refutable_iff_refutable`, `anti_dns1_claim2_holds_minimal`,
  `claim2_refutation_system_LCorrect_minimal`, `claim2_refutation_system_LIncorrect_core`,
  `claim2_false`, `claim2_false_at_0_1`, `claim2_holds_core`, `strict_claim2_holds_core`,
  `anti_dns1_claim2_LIncorrect_core`, `claim2_core_separation_and_rule_failure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05953

open CoreFormula (var)

universe u

/-! ### Refutation System $\mathsf{R}$, $\overline{DNS.1}$, and Ł-Correctness -/

/-- Inductive refutation system $\mathsf{R}$ generated by the atomic rejection axiom
`[var a, ¬(var a)] ⊬ var b` for `a ≠ b` and the atomic contrapositive `DNS.1` refutation
rule. -/
inductive CoreRefutable {α : Type u} :
    List (CoreFormula α) → Option (CoreFormula α) → Prop
  /-- Rejection axiom for distinct atoms `a ≠ b`: `[var a, ¬(var a)] ⊬ var b`. -/
  | claim1Axiom {a b : α} (hab : a ≠ b) :
      CoreRefutable [var a, (var a).neg] (some (var b))
  /-- Atomic refutation step propagating rejection from `[var a, ¬(var a)] ⊢ var b` to
  `[(var a → var b) → var b, ¬(var a)] ⊢ var b`. -/
  | antiDns1 {a b : α} :
      CoreRefutable [var a, (var a).neg] (some (var b)) →
      CoreRefutable [((var a).impl (var b)).impl (var b), (var a).neg] (some (var b))

/-- Set of atomic rejection axioms `{([var a, ¬(var a)], some (var b)) | a ≠ b}`. -/
def claim1RejectAxioms (α : Type u) :
    Set (List (CoreFormula α) × Option (CoreFormula α)) :=
  {s | ∃ a b : α, a ≠ b ∧ s = ([var a, (var a).neg], some (var b))}

/-- Definitional expansion of `claim1RejectAxioms`. -/
lemma claim1RejectAxioms_def (α : Type u) :
    claim1RejectAxioms α =
      {s | ∃ a b : α, a ≠ b ∧ s = ([var a, (var a).neg], some (var b))} := by rfl

/-- Membership characterization for `claim1RejectAxioms`. -/
@[simp, grind =]
theorem mem_claim1RejectAxioms_iff {α : Type u}
    {s : List (CoreFormula α) × Option (CoreFormula α)} :
    s ∈ claim1RejectAxioms α ↔
      ∃ a b : α, a ≠ b ∧ s = ([var a, (var a).neg], some (var b)) := Iff.rfl

/-- Atomic instance rules for contrapositive `DNS.1` over pairs `(Γ, C)`. -/
def antiDns1InstanceRules (α : Type u) :
    Set (ProofTheory.RefutationRule (List (CoreFormula α) × Option (CoreFormula α))) :=
  {r | ∃ a b : α,
    r = ProofTheory.RefutationRule.unary
      ([var a, (var a).neg], some (var b))
      ([((var a).impl (var b)).impl (var b), (var a).neg], some (var b))}

/-- Definitional expansion of `antiDns1InstanceRules`. -/
lemma antiDns1InstanceRules_def (α : Type u) :
    antiDns1InstanceRules α =
      {r | ∃ a b : α,
        r = ProofTheory.RefutationRule.unary
          ([var a, (var a).neg], some (var b))
          ([((var a).impl (var b)).impl (var b), (var a).neg], some (var b))} := by rfl

/-- Membership characterization for `antiDns1InstanceRules`. -/
@[simp, grind =]
theorem mem_antiDns1InstanceRules_iff {α : Type u}
    {r : ProofTheory.RefutationRule (List (CoreFormula α) × Option (CoreFormula α))} :
    r ∈ antiDns1InstanceRules α ↔
      ∃ a b : α,
        r = ProofTheory.RefutationRule.unary
          ([var a, (var a).neg], some (var b))
          ([((var a).impl (var b)).impl (var b), (var a).neg], some (var b)) := Iff.rfl

/-- General contrapositive `DNS.1` unary refutation rule schema over arbitrary formulas and
contexts: `RefutationRule.unary (φ :: Δ, some ψ) (((φ → ψ) → ψ) :: Δ, some ψ)`. -/
def antiDns1Rules (α : Type u) :
    Set (ProofTheory.RefutationRule (List (CoreFormula α) × Option (CoreFormula α))) :=
  {r | ∃ (Δ : List (CoreFormula α)) (φ ψ : CoreFormula α),
    r = ProofTheory.RefutationRule.unary
      (φ :: Δ, some ψ) (((φ.impl ψ).impl ψ) :: Δ, some ψ)}

/-- Definitional expansion of `antiDns1Rules`. -/
lemma antiDns1Rules_def (α : Type u) :
    antiDns1Rules α =
      {r | ∃ (Δ : List (CoreFormula α)) (φ ψ : CoreFormula α),
        r = ProofTheory.RefutationRule.unary
          (φ :: Δ, some ψ) (((φ.impl ψ).impl ψ) :: Δ, some ψ)} := by rfl

/-- Membership characterization for `antiDns1Rules`. -/
@[simp, grind =]
theorem mem_antiDns1Rules_iff {α : Type u}
    {r : ProofTheory.RefutationRule (List (CoreFormula α) × Option (CoreFormula α))} :
    r ∈ antiDns1Rules α ↔
      ∃ (Δ : List (CoreFormula α)) (φ ψ : CoreFormula α),
        r = ProofTheory.RefutationRule.unary
          (φ :: Δ, some ψ) (((φ.impl ψ).impl ψ) :: Δ, some ψ) := Iff.rfl

section MinimalRefutation

variable {α : Type u}

/-- Exact equivalence between inductive `CoreRefutable` and the abstract Łukasiewicz refutation
closure generated by `(claim1RejectAxioms α, antiDns1InstanceRules α)`. -/
theorem coreRefutable_iff_refutable {Γ : List (CoreFormula α)} {C : Option (CoreFormula α)} :
    CoreRefutable Γ C ↔
      ProofTheory.Refutable (claim1RejectAxioms α) (antiDns1InstanceRules α) (Γ, C) := by
  constructor
  · intro h
    induction h with
    | claim1Axiom hab => exact .ax (mem_claim1RejectAxioms_iff.mpr ⟨_, _, hab, rfl⟩)
    | antiDns1 _ ih =>
      exact .step_unary (mem_antiDns1InstanceRules_iff.mpr ⟨_, _, rfl⟩) ih
  · intro h
    have aux : ∀ {s : List (CoreFormula α) × Option (CoreFormula α)},
        ProofTheory.Refutable (claim1RejectAxioms α) (antiDns1InstanceRules α) s →
        CoreRefutable s.1 s.2 := by
      intro s hs
      induction hs with
      | ax ha =>
        rcases mem_claim1RejectAxioms_iff.mp ha with ⟨a, b, hab, rfl⟩
        exact .claim1Axiom hab
      | step hr _ ih =>
        rcases mem_antiDns1InstanceRules_iff.mp hr with ⟨a, b, rfl⟩
        exact .antiDns1 (ih ([var a, (var a).neg], some (var b)) (by simp))
    exact aux h

/-- Any `CoreRefutable` sequent is refutable in the general system with schema
`antiDns1Rules α`. -/
theorem CoreRefutable.to_general_refutable {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} (h : CoreRefutable Γ C) :
    ProofTheory.Refutable (claim1RejectAxioms α) (antiDns1Rules α) (Γ, C) := by
  refine ProofTheory.Refutable.mono Set.Subset.rfl ?_ (coreRefutable_iff_refutable.mp h)
  rintro _ hr
  rcases mem_antiDns1InstanceRules_iff.mp hr with ⟨a, b, rfl⟩
  exact mem_antiDns1Rules_iff.mpr ⟨[(var a).neg], var a, var b, rfl⟩

/-- General unprovability preservation of `antiDns1Rules` in $\mathcal{F}_{\mathbf{M}}$,
derived via `ProofTheory.IsInvertibleUnary.preservesUnprovability_unary` from
`CoreDerivable.invDns1`. -/
theorem anti_dns1_minimal (Δ : List (CoreFormula α)) (φ ψ : CoreFormula α) :
    ProofTheory.PreservesUnprovability
      (fun s : List (CoreFormula α) × Option (CoreFormula α) ↦ CoreDerivable .minimal s.1 s.2)
      (ProofTheory.RefutationRule.unary
        (φ :: Δ, some ψ) (((φ.impl ψ).impl ψ) :: Δ, some ψ)) :=
  ProofTheory.IsInvertibleUnary.preservesUnprovability_unary
    (ProofTheory.isInvertibleUnary_iff.mpr fun hd ↦ CoreDerivable.invDns1 hd)

/-- Atomic instance of contrapositive `DNS.1` unprovability preservation in
$\mathcal{F}_{\mathbf{M}}$. -/
theorem anti_dns1_holds_minimal {a b : α} (hab : a ≠ b)
    (hprem : ¬ CoreDerivable .minimal [var a, (var a).neg] (some (var b))) :
    ¬ CoreDerivable .minimal
      [((var a).impl (var b)).impl (var b), (var a).neg] (some (var b)) :=
  fun hd ↦ hprem (dns1_invertible_at_decisive_instance_minimal hab hd)

/-- Łukasiewicz correctness of the general refutation system
`(claim1RejectAxioms α, antiDns1Rules α)` for $\mathcal{F}_{\mathbf{M}}$. -/
theorem refutation_system_general_LCorrect_minimal :
    ProofTheory.IsLCorrect
      (fun s : List (CoreFormula α) × Option (CoreFormula α) ↦ CoreDerivable .minimal s.1 s.2)
      (claim1RejectAxioms α) (antiDns1Rules α) := by
  refine ProofTheory.isLCorrect_of_preservesUnprovability ?_ ?_
  · rintro _ h
    rcases mem_claim1RejectAxioms_iff.mp h with ⟨a, b, hab, rfl⟩
    exact claim1_holds_minimal hab
  · rintro _ hr
    rcases mem_antiDns1Rules_iff.mp hr with ⟨Δ, φ, ψ, rfl⟩
    exact anti_dns1_minimal Δ φ ψ

/-- Łukasiewicz correctness of `(claim1RejectAxioms α, antiDns1InstanceRules α)` for
$\mathcal{F}_{\mathbf{M}}$. -/
theorem refutation_system_LCorrect_minimal :
    ProofTheory.IsLCorrect
      (fun s : List (CoreFormula α) × Option (CoreFormula α) ↦ CoreDerivable .minimal s.1 s.2)
      (claim1RejectAxioms α) (antiDns1InstanceRules α) := by
  refine ProofTheory.isLCorrect_iff.mpr fun s hs ↦ ?_
  refine ProofTheory.isLCorrect_iff.mp refutation_system_general_LCorrect_minimal s ?_
  refine ProofTheory.Refutable.mono Set.Subset.rfl ?_ hs
  rintro _ hr
  rcases mem_antiDns1InstanceRules_iff.mp hr with ⟨a, b, rfl⟩
  exact mem_antiDns1Rules_iff.mpr ⟨[(var a).neg], var a, var b, rfl⟩

/-- Łukasiewicz correctness of `(claim1RejectAxioms α, antiDns1InstanceRules α)` for Tennant's
strict calculus in $\mathcal{F}_{\mathbf{M}}$, interpreting context lists as assumption sets. -/
theorem strict_refutation_system_LCorrect_minimal :
    ProofTheory.IsLCorrect
      (fun s : List (CoreFormula α) × Option (CoreFormula α) ↦
        StrictCoreDerivable .minimal {χ | χ ∈ s.1} s.2)
      (claim1RejectAxioms α) (antiDns1InstanceRules α) :=
  ProofTheory.isLCorrect_of_antitone
    (fun s hd ↦ hd.toCoreDerivable s.1 fun _ h ↦ h)
    refutation_system_LCorrect_minimal

/-- Direct underivability in $\mathcal{F}_{\mathbf{M}}$ of every `CoreRefutable` sequent. -/
theorem CoreRefutable.not_coreDerivable_minimal {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} (h : CoreRefutable Γ C) :
    ¬ CoreDerivable .minimal Γ C :=
  ProofTheory.isLCorrect_iff.mp refutation_system_LCorrect_minimal
    (Γ, C) (coreRefutable_iff_refutable.mp h)

end MinimalRefutation

/-! ### Ł-Incorrectness and Conditional Contradiction in $\mathcal{F}_{\mathbb{C}}$ -/

section CoreIncorrectness

variable {α : Type u}

/-- Łukasiewicz incorrectness of `(claim1RejectAxioms α, antiDns1InstanceRules α)` for
$\mathcal{F}_{\mathbb{C}}$ whenever `α` has at least two distinct atoms. -/
theorem refutation_system_LIncorrect_core [Nontrivial α] :
    ProofTheory.IsLIncorrect
      (fun s : List (CoreFormula α) × Option (CoreFormula α) ↦ CoreDerivable .core s.1 s.2)
      (claim1RejectAxioms α) (antiDns1InstanceRules α) := by
  rcases exists_pair_ne α with ⟨a, b, hab⟩
  exact ProofTheory.isLIncorrect_iff.mpr
    ⟨_, coreRefutable_iff_refutable.mp (.antiDns1 (.claim1Axiom hab)),
      dns2_collision_core a b⟩

/-- Explicit witness pair `(Γ, C)` that is simultaneously `CoreRefutable` and derivable in
$\mathcal{F}_{\mathbb{C}}$ whenever `Nontrivial α`. -/
theorem exists_coreRefutable_coreDerivable_core [Nontrivial α] :
    ∃ (Γ : List (CoreFormula α)) (C : Option (CoreFormula α)),
      CoreRefutable Γ C ∧ CoreDerivable .core Γ C := by
  rcases exists_pair_ne α with ⟨a, b, hab⟩
  exact ⟨_, _, .antiDns1 (.claim1Axiom hab), dns2_collision_core a b⟩

/-- Strict zero-dilution Łukasiewicz incorrectness of
`(claim1RejectAxioms α, antiDns1InstanceRules α)` for `StrictCoreDerivable .core`, witnessed by
`strict_dns2_collision_core`. -/
theorem strict_refutation_system_LIncorrect_core [Nontrivial α] :
    ProofTheory.IsLIncorrect
      (fun s : List (CoreFormula α) × Option (CoreFormula α) ↦
        StrictCoreDerivable .core {χ | χ ∈ s.1} s.2)
      (claim1RejectAxioms α) (antiDns1InstanceRules α) := by
  rcases exists_pair_ne α with ⟨a, b, hab⟩
  refine ProofTheory.isLIncorrect_iff.mpr
    ⟨_, coreRefutable_iff_refutable.mp (.antiDns1 (.claim1Axiom hab)), ?_⟩
  have hset :
      ({χ | χ ∈ ([((var a).impl (var b)).impl (var b), (var a).neg] :
          List (CoreFormula α))} : Set (CoreFormula α)) =
        {((var a).impl (var b)).impl (var b), (var a).neg} := by
    ext χ
    simp
  dsimp only
  rw [hset]
  exact strict_dns2_collision_core a b

/-- Pure conditional collapse of the atomic Lewis antisequent $\lnot A, A \nvdash B$ in
$\mathcal{F}_{\mathbb{C}}$: assuming the base antisequent for distinct atoms and the
atomic contrapositive `DNS.1` rule for $\mathcal{F}_{\mathbb{C}}$ yields `False`. -/
theorem claim1_false
    (hClaim1 : ∀ a b : α, a ≠ b →
      ¬ CoreDerivable .core [var a, (var a).neg] (some (var b)))
    (hAntiDns1 : ∀ a b : α, a ≠ b →
      ¬ CoreDerivable .core [var a, (var a).neg] (some (var b)) →
      ¬ CoreDerivable .core
        [((var a).impl (var b)).impl (var b), (var a).neg] (some (var b)))
    (a b : α) (hab : a ≠ b) : False :=
  hAntiDns1 a b hab (hClaim1 a b hab) (dns2_collision_core a b)

/-- Closed contradiction instance on `ℕ` at distinct atoms `0` and `1`. -/
theorem claim1_false_at_0_1
    (hClaim1 : ∀ a b : ℕ, a ≠ b →
      ¬ CoreDerivable .core [var a, (var a).neg] (some (var b)))
    (hAntiDns1 : ∀ a b : ℕ, a ≠ b →
      ¬ CoreDerivable .core [var a, (var a).neg] (some (var b)) →
      ¬ CoreDerivable .core
        [((var a).impl (var b)).impl (var b), (var a).neg] (some (var b))) :
    False :=
  claim1_false hClaim1 hAntiDns1 0 1 (by decide)

/-- Strict zero-dilution conditional collapse of $\lnot A, A \nvdash B$ in
`StrictCoreDerivable .core`, using `strict_dns2_collision_core`. -/
theorem strict_claim1_false
    (hClaim1 : ∀ a b : α, a ≠ b →
      ¬ StrictCoreDerivable .core {(var a).neg, var a} (some (var b)))
    (hAntiDns1 : ∀ a b : α, a ≠ b →
      ¬ StrictCoreDerivable .core {(var a).neg, var a} (some (var b)) →
      ¬ StrictCoreDerivable .core
        {((var a).impl (var b)).impl (var b), (var a).neg} (some (var b)))
    (a b : α) (hab : a ≠ b) : False :=
  hAntiDns1 a b hab (hClaim1 a b hab) (strict_dns2_collision_core a b)

/-- Closed strict zero-dilution contradiction instance on `ℕ` at distinct atoms `0` and `1`. -/
theorem strict_claim1_false_at_0_1
    (hClaim1 : ∀ a b : ℕ, a ≠ b →
      ¬ StrictCoreDerivable .core {(var a).neg, var a} (some (var b)))
    (hAntiDns1 : ∀ a b : ℕ, a ≠ b →
      ¬ StrictCoreDerivable .core {(var a).neg, var a} (some (var b)) →
      ¬ StrictCoreDerivable .core
        {((var a).impl (var b)).impl (var b), (var a).neg} (some (var b))) :
    False :=
  strict_claim1_false hClaim1 hAntiDns1 0 1 (by decide)

end CoreIncorrectness

/-! ### Status of the Second Commitment and Rule-Failure Localization -/

section SecondCommitment

variable {α : Type u}

/-- The atomic Lewis antisequent `[var a, ¬(var a)] ⊬ var b` holds outright in
$\mathcal{F}_{\mathbb{C}}$ whenever `a ≠ b`. -/
theorem claim1_holds_core {a b : α} (hab : a ≠ b) :
    ¬ CoreDerivable .core [var a, (var a).neg] (some (var b)) := by
  intro hd
  cases hd with
  | ax _ h =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h1 | h2
    · exact hab (CoreFormula.var.inj h1).symm
    · cases h2
  | impL φ ψ h _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> cases h

/-- Strict zero-dilution validity of `{¬(var a), var a} ⊬ var b` in
`StrictCoreDerivable .core` whenever `a ≠ b`. -/
theorem strict_claim1_holds_core {a b : α} (hab : a ≠ b) :
    ¬ StrictCoreDerivable .core {(var a).neg, var a} (some (var b)) := by
  intro hd
  apply claim1_holds_core hab
  refine hd.toCoreDerivable [var a, (var a).neg] fun χ hχ ↦ ?_
  rcases Set.mem_insert_iff.mp hχ with rfl | hχ'
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [Set.mem_singleton_iff.mp hχ']
    exact List.mem_cons_self

/-- Refutation inside $\mathcal{F}_{\mathbb{C}}$ of the contrapositive `DNS.1` commitment:
whenever `a ≠ b`, the base antisequent holds while the `DNS.1` conclusion is derivable via
`DNS.2`. -/
theorem anti_dns1_LIncorrect_core {a b : α} (hab : a ≠ b) :
    ¬ ((¬ CoreDerivable .core [var a, (var a).neg] (some (var b))) →
      ¬ CoreDerivable .core
        [((var a).impl (var b)).impl (var b), (var a).neg] (some (var b))) :=
  fun h ↦ h (claim1_holds_core hab) (dns2_collision_core a b)

/-- Simultaneous subsystem separation witness between $\mathcal{F}_{\mathbf{M}}$ and
$\mathcal{F}_{\mathbb{C}}$ and explicit localization of the rule in `antiDns1InstanceRules α`
whose unprovability preservation fails in $\mathcal{F}_{\mathbb{C}}$. -/
theorem core_separation_and_rule_failure [Nontrivial α] :
    (∃ s : List (CoreFormula α) × Option (CoreFormula α),
      CoreDerivable .core s.1 s.2 ∧ ¬ CoreDerivable .minimal s.1 s.2) ∧
    (∃ r ∈ antiDns1InstanceRules α,
      (∀ p ∈ r.prems,
        ProofTheory.Refutable (claim1RejectAxioms α) (antiDns1InstanceRules α) p ∧
          ¬ CoreDerivable .core p.1 p.2) ∧
      CoreDerivable .core r.concl.1 r.concl.2) := by
  refine ⟨?_, ?_⟩
  · exact ProofTheory.exists_not_provable_of_isLCorrect_of_isLIncorrect
      refutation_system_LCorrect_minimal refutation_system_LIncorrect_core
  · refine ProofTheory.exists_rule_failure_of_isLIncorrect_of_axioms_unprovable
      refutation_system_LIncorrect_core ?_
    rintro _ ha
    rcases mem_claim1RejectAxioms_iff.mp ha with ⟨a, b, hab, rfl⟩
    exact claim1_holds_core hab

end SecondCommitment

/-! ### Negated-Conclusion Lewis Antisequent Collapse -/

/-- Inductive refutation system for the negated-conclusion Lewis antisequent
`[var a, ¬(var a)] ⊬ ¬(var b)` (`a ≠ b`) and its contrapositive `DNS.1` rule. -/
inductive Claim2Refutable {α : Type u} :
    List (CoreFormula α) → Option (CoreFormula α) → Prop
  /-- Rejection axiom for distinct atoms `a ≠ b`: `[var a, ¬(var a)] ⊬ ¬(var b)`. -/
  | claim2Axiom {a b : α} (hab : a ≠ b) :
      Claim2Refutable [var a, (var a).neg] (some (var b).neg)
  /-- Atomic refutation step propagating rejection from `[var a, ¬(var a)] ⊢ ¬(var b)` to
  `[(var a → ¬(var b)) → ¬(var b), ¬(var a)] ⊢ ¬(var b)`. -/
  | antiDns1 {a b : α} :
      Claim2Refutable [var a, (var a).neg] (some (var b).neg) →
      Claim2Refutable
        [((var a).impl (var b).neg).impl (var b).neg, (var a).neg] (some (var b).neg)

/-- Set of negated-conclusion atomic rejection axioms
`{([var a, ¬(var a)], some (¬(var b))) | a ≠ b}`. -/
def claim2RejectAxioms (α : Type u) :
    Set (List (CoreFormula α) × Option (CoreFormula α)) :=
  {s | ∃ a b : α, a ≠ b ∧ s = ([var a, (var a).neg], some (var b).neg)}

/-- Definitional expansion of `claim2RejectAxioms`. -/
lemma claim2RejectAxioms_def (α : Type u) :
    claim2RejectAxioms α =
      {s | ∃ a b : α, a ≠ b ∧ s = ([var a, (var a).neg], some (var b).neg)} := by rfl

/-- Membership characterization for `claim2RejectAxioms`. -/
@[simp, grind =]
theorem mem_claim2RejectAxioms_iff {α : Type u}
    {s : List (CoreFormula α) × Option (CoreFormula α)} :
    s ∈ claim2RejectAxioms α ↔
      ∃ a b : α, a ≠ b ∧ s = ([var a, (var a).neg], some (var b).neg) := Iff.rfl

/-- Atomic instance rules for contrapositive `DNS.1` on negated conclusions. -/
def antiDns1Claim2InstanceRules (α : Type u) :
    Set (ProofTheory.RefutationRule (List (CoreFormula α) × Option (CoreFormula α))) :=
  {r | ∃ a b : α,
    r = ProofTheory.RefutationRule.unary
      ([var a, (var a).neg], some (var b).neg)
      ([((var a).impl (var b).neg).impl (var b).neg, (var a).neg], some (var b).neg)}

/-- Definitional expansion of `antiDns1Claim2InstanceRules`. -/
lemma antiDns1Claim2InstanceRules_def (α : Type u) :
    antiDns1Claim2InstanceRules α =
      {r | ∃ a b : α,
        r = ProofTheory.RefutationRule.unary
          ([var a, (var a).neg], some (var b).neg)
          ([((var a).impl (var b).neg).impl (var b).neg, (var a).neg],
            some (var b).neg)} := by rfl

/-- Membership characterization for `antiDns1Claim2InstanceRules`. -/
@[simp, grind =]
theorem mem_antiDns1Claim2InstanceRules_iff {α : Type u}
    {r : ProofTheory.RefutationRule (List (CoreFormula α) × Option (CoreFormula α))} :
    r ∈ antiDns1Claim2InstanceRules α ↔
      ∃ a b : α,
        r = ProofTheory.RefutationRule.unary
          ([var a, (var a).neg], some (var b).neg)
          ([((var a).impl (var b).neg).impl (var b).neg, (var a).neg],
            some (var b).neg) := Iff.rfl

section NegatedAntisequent

variable {α : Type u}

/-- Exact equivalence between inductive `Claim2Refutable` and abstract refutability in
`(claim2RejectAxioms α, antiDns1Claim2InstanceRules α)`. -/
theorem claim2Refutable_iff_refutable {Γ : List (CoreFormula α)} {C : Option (CoreFormula α)} :
    Claim2Refutable Γ C ↔
      ProofTheory.Refutable (claim2RejectAxioms α) (antiDns1Claim2InstanceRules α) (Γ, C) := by
  constructor
  · intro h
    induction h with
    | claim2Axiom hab => exact .ax (mem_claim2RejectAxioms_iff.mpr ⟨_, _, hab, rfl⟩)
    | antiDns1 _ ih =>
      exact .step_unary (mem_antiDns1Claim2InstanceRules_iff.mpr ⟨_, _, rfl⟩) ih
  · intro h
    have aux : ∀ {s : List (CoreFormula α) × Option (CoreFormula α)},
        ProofTheory.Refutable (claim2RejectAxioms α) (antiDns1Claim2InstanceRules α) s →
        Claim2Refutable s.1 s.2 := by
      intro s hs
      induction hs with
      | ax ha =>
        rcases mem_claim2RejectAxioms_iff.mp ha with ⟨a, b, hab, rfl⟩
        exact .claim2Axiom hab
      | step hr _ ih =>
        rcases mem_antiDns1Claim2InstanceRules_iff.mp hr with ⟨a, b, rfl⟩
        exact .antiDns1 (ih ([var a, (var a).neg], some (var b).neg) (by simp))
    exact aux h

/-- Any `Claim2Refutable` sequent is refutable under the general `antiDns1Rules α` schema. -/
theorem Claim2Refutable.to_general_refutable {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} (h : Claim2Refutable Γ C) :
    ProofTheory.Refutable (claim2RejectAxioms α) (antiDns1Rules α) (Γ, C) := by
  refine ProofTheory.Refutable.mono Set.Subset.rfl ?_ (claim2Refutable_iff_refutable.mp h)
  rintro _ hr
  rcases mem_antiDns1Claim2InstanceRules_iff.mp hr with ⟨a, b, rfl⟩
  exact mem_antiDns1Rules_iff.mpr ⟨[(var a).neg], var a, (var b).neg, rfl⟩

/-- Negated-conclusion instance of contrapositive `DNS.1` unprovability preservation in
$\mathcal{F}_{\mathbf{M}}$. -/
theorem anti_dns1_claim2_holds_minimal {a b : α} (hab : a ≠ b)
    (hprem : ¬ CoreDerivable .minimal [var a, (var a).neg] (some (var b).neg)) :
    ¬ CoreDerivable .minimal
      [((var a).impl (var b).neg).impl (var b).neg, (var a).neg] (some (var b).neg) :=
  fun hd ↦ hprem (dns1_claim2_invertible_at_decisive_instance_minimal hab hd)

/-- Łukasiewicz correctness of `(claim2RejectAxioms α, antiDns1Claim2InstanceRules α)` for
$\mathcal{F}_{\mathbf{M}}$. -/
theorem claim2_refutation_system_LCorrect_minimal :
    ProofTheory.IsLCorrect
      (fun s : List (CoreFormula α) × Option (CoreFormula α) ↦ CoreDerivable .minimal s.1 s.2)
      (claim2RejectAxioms α) (antiDns1Claim2InstanceRules α) := by
  refine ProofTheory.isLCorrect_of_preservesUnprovability ?_ ?_
  · rintro _ h
    rcases mem_claim2RejectAxioms_iff.mp h with ⟨a, b, hab, rfl⟩
    exact claim2_holds_minimal hab
  · rintro _ hr
    rcases mem_antiDns1Claim2InstanceRules_iff.mp hr with ⟨a, b, rfl⟩
    exact anti_dns1_minimal [(var a).neg] (var a) (var b).neg

/-- Direct underivability in $\mathcal{F}_{\mathbf{M}}$ of every `Claim2Refutable` sequent. -/
theorem Claim2Refutable.not_coreDerivable_minimal {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} (h : Claim2Refutable Γ C) :
    ¬ CoreDerivable .minimal Γ C :=
  ProofTheory.isLCorrect_iff.mp claim2_refutation_system_LCorrect_minimal
    (Γ, C) (claim2Refutable_iff_refutable.mp h)

/-- Łukasiewicz incorrectness of `(claim2RejectAxioms α, antiDns1Claim2InstanceRules α)` for
$\mathcal{F}_{\mathbb{C}}$ whenever `Nontrivial α`. -/
theorem claim2_refutation_system_LIncorrect_core [Nontrivial α] :
    ProofTheory.IsLIncorrect
      (fun s : List (CoreFormula α) × Option (CoreFormula α) ↦ CoreDerivable .core s.1 s.2)
      (claim2RejectAxioms α) (antiDns1Claim2InstanceRules α) := by
  rcases exists_pair_ne α with ⟨a, b, hab⟩
  exact ProofTheory.isLIncorrect_iff.mpr
    ⟨_, claim2Refutable_iff_refutable.mp (.antiDns1 (.claim2Axiom hab)),
      dns2_claim2_collision_core a b⟩

/-- Pure conditional collapse of the negated-conclusion Lewis antisequent
$\lnot A, A \nvdash \lnot B$ in $\mathcal{F}_{\mathbb{C}}$. -/
theorem claim2_false
    (hClaim2 : ∀ a b : α, a ≠ b →
      ¬ CoreDerivable .core [var a, (var a).neg] (some (var b).neg))
    (hAntiDns1 : ∀ a b : α, a ≠ b →
      ¬ CoreDerivable .core [var a, (var a).neg] (some (var b).neg) →
      ¬ CoreDerivable .core
        [((var a).impl (var b).neg).impl (var b).neg, (var a).neg] (some (var b).neg))
    (a b : α) (hab : a ≠ b) : False :=
  hAntiDns1 a b hab (hClaim2 a b hab) (dns2_claim2_collision_core a b)

/-- Closed contradiction instance for the negated-conclusion antisequent on `ℕ` at `0 ≠ 1`. -/
theorem claim2_false_at_0_1
    (hClaim2 : ∀ a b : ℕ, a ≠ b →
      ¬ CoreDerivable .core [var a, (var a).neg] (some (var b).neg))
    (hAntiDns1 : ∀ a b : ℕ, a ≠ b →
      ¬ CoreDerivable .core [var a, (var a).neg] (some (var b).neg) →
      ¬ CoreDerivable .core
        [((var a).impl (var b).neg).impl (var b).neg, (var a).neg] (some (var b).neg)) :
    False :=
  claim2_false hClaim2 hAntiDns1 0 1 (by decide)

/-- The negated-conclusion Lewis antisequent `[var a, ¬(var a)] ⊬ ¬(var b)` holds outright
in $\mathcal{F}_{\mathbb{C}}$ whenever `a ≠ b`. -/
theorem claim2_holds_core {a b : α} (hab : a ≠ b) :
    ¬ CoreDerivable .core [var a, (var a).neg] (some (var b).neg) := by
  intro hd
  cases hd with
  | ax _ h =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h1 | h2
    · cases h1
    · exact hab (CoreFormula.var.inj (CoreFormula.neg.inj h2)).symm
  | impL φ ψ h _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> cases h

/-- Strict zero-dilution validity of `{¬(var a), var a} ⊬ ¬(var b)` in
`StrictCoreDerivable .core` for all `a, b : α` (since the five-rule atomic strict calculus has
atomic axioms and no right-negation rule). -/
theorem strict_claim2_holds_core (a b : α) :
    ¬ StrictCoreDerivable .core {(var a).neg, var a} (some (var b).neg) :=
  not_strictCoreDerivable_neg_succedent (var b)

/-- Refutation inside $\mathcal{F}_{\mathbb{C}}$ of the negated-conclusion contrapositive
`DNS.1` commitment whenever `a ≠ b`. -/
theorem anti_dns1_claim2_LIncorrect_core {a b : α} (hab : a ≠ b) :
    ¬ ((¬ CoreDerivable .core [var a, (var a).neg] (some (var b).neg)) →
      ¬ CoreDerivable .core
        [((var a).impl (var b).neg).impl (var b).neg, (var a).neg] (some (var b).neg)) :=
  fun h ↦ h (claim2_holds_core hab) (dns2_claim2_collision_core a b)

/-- Simultaneous subsystem separation witness and rule-failure localization in
`antiDns1Claim2InstanceRules α` for the negated-conclusion refutation system. -/
theorem claim2_core_separation_and_rule_failure [Nontrivial α] :
    (∃ s : List (CoreFormula α) × Option (CoreFormula α),
      CoreDerivable .core s.1 s.2 ∧ ¬ CoreDerivable .minimal s.1 s.2) ∧
    (∃ r ∈ antiDns1Claim2InstanceRules α,
      (∀ p ∈ r.prems,
        ProofTheory.Refutable (claim2RejectAxioms α) (antiDns1Claim2InstanceRules α) p ∧
          ¬ CoreDerivable .core p.1 p.2) ∧
      CoreDerivable .core r.concl.1 r.concl.2) := by
  refine ⟨?_, ?_⟩
  · exact ProofTheory.exists_not_provable_of_isLCorrect_of_isLIncorrect
      claim2_refutation_system_LCorrect_minimal claim2_refutation_system_LIncorrect_core
  · refine ProofTheory.exists_rule_failure_of_isLIncorrect_of_axioms_unprovable
      claim2_refutation_system_LIncorrect_core ?_
    rintro _ ha
    rcases mem_claim2RejectAxioms_iff.mp ha with ⟨a, b, hab, rfl⟩
    exact claim2_holds_core hab

end NegatedAntisequent

/-! ### Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness on `ℕ`: $\mathcal{F}_{\mathbf{M}}$ is Ł-correct for both
refutation systems, $\mathcal{F}_{\mathbb{C}}$ is consistent, both base antisequents hold in
$\mathcal{F}_{\mathbb{C}}$ at `0 ≠ 1`, the `DNS.2` collision sequents hold in
$\mathcal{F}_{\mathbb{C}}$ (including strictly for the atomic collision), and both refutation
systems are Ł-incorrect for $\mathcal{F}_{\mathbb{C}}$. -/
theorem joint_nonvacuity_witness_nat :
    ProofTheory.IsLCorrect
      (fun s : List (CoreFormula ℕ) × Option (CoreFormula ℕ) ↦ CoreDerivable .minimal s.1 s.2)
      (claim1RejectAxioms ℕ) (antiDns1InstanceRules ℕ) ∧
    ProofTheory.IsLCorrect
      (fun s : List (CoreFormula ℕ) × Option (CoreFormula ℕ) ↦ CoreDerivable .minimal s.1 s.2)
      (claim2RejectAxioms ℕ) (antiDns1Claim2InstanceRules ℕ) ∧
    ¬ CoreDerivable .core ([] : List (CoreFormula ℕ)) none ∧
    ¬ CoreDerivable .core [var (0 : ℕ), (var 0).neg] (some (var 1)) ∧
    ¬ CoreDerivable .core [var (0 : ℕ), (var 0).neg] (some (var 1).neg) ∧
    StrictCoreDerivable .core
      {((var (0 : ℕ)).impl (var 1)).impl (var 1), (var 0).neg} (some (var 1)) ∧
    CoreDerivable .core
      [((var (0 : ℕ)).impl (var 1).neg).impl (var 1).neg, (var 0).neg] (some (var 1).neg) ∧
    ProofTheory.IsLIncorrect
      (fun s : List (CoreFormula ℕ) × Option (CoreFormula ℕ) ↦ CoreDerivable .core s.1 s.2)
      (claim1RejectAxioms ℕ) (antiDns1InstanceRules ℕ) ∧
    ProofTheory.IsLIncorrect
      (fun s : List (CoreFormula ℕ) × Option (CoreFormula ℕ) ↦ CoreDerivable .core s.1 s.2)
      (claim2RejectAxioms ℕ) (antiDns1Claim2InstanceRules ℕ) :=
  ⟨refutation_system_LCorrect_minimal,
    claim2_refutation_system_LCorrect_minimal,
    not_coreDerivable_nil_none .core,
    claim1_holds_core (by decide),
    claim2_holds_core (by decide),
    strict_dns2_collision_core 0 1,
    dns2_claim2_collision_core 0 1,
    refutation_system_LIncorrect_core,
    claim2_refutation_system_LIncorrect_core⟩

end Papers.arxiv_2606_05953
