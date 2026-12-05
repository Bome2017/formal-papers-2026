module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Victor Barroso-Nascimento, Joaquim T.
Waddington, Elaine Pimentel, "Connecting Base-Extension Semantics, Beth Semantics, and Ecumenical
Logic", arXiv:2610.38871 (v1), https://arxiv.org/abs/2610.38871. Original paper copyright (c)
2026 Victor Barroso-Nascimento, Joaquim T. Waddington, Elaine Pimentel, licensed under Creative
Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/,
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs were translated and formalized in
Lean 4; no endorsement by or affiliation with the original authors or copyright holders is
implied. See README.md. -/

public import «Papers».arxiv_2610_38871.BethBridge

/-!
# Source Discrepancy Counterexamples for `arXiv:2610.38871v1`

Formal counterexamples on genuine carriers (`At = ℕ`) documenting two discrepancies in Section 4
of `arXiv:2610.38871v1` (`Ecumenical_Pts.tex`), together with the repaired formulations verified
in `EcumenicalBeS` (`BethBridge.lean`):

1. **Literal Definition 4.6(1)–(2) vs. Theorems 4.8(1) and 4.9(1)** (`Ecumenical_Pts.tex`,
   lines 1237, 1239, 1381, 1398): Definition 4.6(1)–(2) literally writes an implication from
   $\exists S' \in \alpha,\, \vdash_{S'} p$ to $\vdash_S p$ rather than the Beth bar condition
   $\forall \alpha \ni S,\, \exists S' \in \alpha,\, \vdash_{S'} p$ used throughout the proofs of
   Lemma 4.1, Theorem 4.8(1), Theorem 4.9(1), and Theorem 4.10 (and stated explicitly at line 1447).
   Under the literal wording, Theorem 4.8(1) fails at `(∅ : UnrestrictedBase ℕ)` and Theorem 4.9(1)
   fails at the consistent base `contraZeroBase : EcuBase ℕ`.
2. **Infinite chain union membership step in Lemma 4.5** (`Ecumenical_Pts.tex`, line 1342): the
   proof of Lemma 4.5 claims that a totally ordered subfamily $\Theta \subseteq \alpha$ obtained by
   picking one $S^i \in \alpha$ per rule $R^i \in S$ satisfies $\bigcup \Theta \in \Theta$, which
   requires $\Theta$ to be finite and fails for the infinite ascending chain
   $S_n = \{\mathrm{ax}(\mathrm{atom}\ k) \mid k \le n\}$ in `EcuBase ℕ` (while the statement of
   Lemma 4.5 itself holds via Lemma 4.6 and Lemma 4.7, as shown in
   `EcumenicalBeS.exists_superset_mem_maxChain`).
-/

@[expose] public section

namespace EcumenicalBeS

open PaperLib

section LiteralDef46Counterexamples

/-- Literal wording of Definition 4.6(1) (`Ecumenical_Pts.tex`, line 1237): for all maximal
chains $\alpha$ through $F(\varnothing)$, if $S \in \alpha$ and $\exists S' \in \alpha,\,
\vdash_{S'} p$, then $\vdash_S p$. -/
def besBethSupportsRLiteral {At : Type*} (S : UnrestrictedBase At) (p : At) : Prop :=
  ∀ α : Flag (UnrestrictedBase At), S ∈ α →
    (∃ S' ∈ α, BaseExtension.AtomicDerives S' ∅ (.atom p)) →
    BaseExtension.AtomicDerives S ∅ (.atom p)

/-- Literal wording of Definition 4.6(2) (`Ecumenical_Pts.tex`, line 1239): for all maximal
chains $\alpha$ through $C(\varnothing)$, if $S \in \alpha$ and $\exists S' \in \alpha,\,
\vdash_{S'} p$, then $\vdash_S p$. -/
def besBethSupportsCLiteral {At : Type*} (S : EcuBase At) (p : At) : Prop :=
  ∀ α : Flag (EcuBase At), S ∈ α →
    (∃ S' ∈ α, BaseExtension.AtomicDerives S'.rules ∅ (.atom p)) →
    BaseExtension.AtomicDerives S.rules ∅ (.atom p)

/-- Counterexample refuting Theorem 4.8(1) under the literal wording of Definition 4.6(1) on the
empty unrestricted base over `ℕ` at atom `0`. -/
theorem erratum_def46_1_counterexample :
    ¬ besBethSupportsRLiteral (∅ : UnrestrictedBase ℕ) 0 := by
  intro h
  have hchain : IsChain (· ⊆ ·) ({(∅ : UnrestrictedBase ℕ), Set.univ} : Set (UnrestrictedBase ℕ)) :=
    by
      intro x hx y hy _
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Or.inl le_rfl
      · exact Or.inl (Set.empty_subset _)
      · exact Or.inr (Set.empty_subset _)
      · exact Or.inl le_rfl
  obtain ⟨α, hsub⟩ := hchain.exists_subset_flag
  have hder0 : BaseExtension.AtomicDerives (∅ : UnrestrictedBase ℕ) ∅ (.atom 0) := by
    refine h α (hsub (by simp)) ⟨Set.univ, hsub (by simp), ?_⟩
    exact BaseExtension.AtomicDerives.rule
      (r := BaseExtension.AtomicRule.ofAtom (BasicSentence.atom 0))
      (Set.mem_univ _) (fun _ hp ↦ absurd hp List.not_mem_nil)
  exact BaseExtension.not_atomicDerives_empty_empty (BasicSentence.atom 0) hder0

/-- Single-premise rule concluding `.bot` from `.atom 0`. -/
def contraZeroRule : BaseExtension.AtomicRule (BasicSentence ℕ) where
  premises := [⟨∅, Set.finite_empty, .atom 0⟩]
  conclusion := .bot

/-- Consistency of the singleton rule base `{contraZeroRule}`. -/
theorem contraZeroRule_consistent :
    BaseExtension.IsConsistent BasicSentence.bot
      ({contraZeroRule} : Set (BaseExtension.AtomicRule (BasicSentence ℕ))) := by
  have aux : ∀ S Γ q, BaseExtension.AtomicDerives S Γ q →
      S = {contraZeroRule} → (q = .bot → Γ ≠ ∅) ∧ (q = .atom 0 → .atom 0 ∈ Γ) := by
    intro S Γ q hd
    induction hd with
    | @hyp Γ p hp =>
      intro _
      refine ⟨fun _ hΓ ↦ ?_, fun hq ↦ hq ▸ hp⟩
      subst hΓ
      exact hp
    | @rule Γ r hr _ ih =>
      intro hS
      subst hS
      rcases hr with rfl
      refine ⟨fun _ hΓ ↦ ?_, fun hq ↦ by cases hq⟩
      have hprem := (ih ⟨∅, Set.finite_empty, .atom 0⟩ List.mem_cons_self rfl).2 rfl
      rw [hΓ, Set.empty_union] at hprem
      exact hprem
  intro hd
  exact (aux {contraZeroRule} ∅ .bot hd rfl).1 rfl rfl

/-- Consistent base over `ℕ` containing only the rule `atom 0 ⊢ bot`. -/
def contraZeroBase : EcuBase ℕ :=
  ⟨{contraZeroRule}, contraZeroRule_consistent⟩

/-- Counterexample refuting Theorem 4.9(1) under the literal wording of Definition 4.6(2):
`contraZeroBase : EcuBase ℕ` satisfies `besBethSupportsCLiteral contraZeroBase 0` while failing
`ecuSupports contraZeroBase (.atomC 0)`. -/
theorem erratum_def46_2_counterexample :
    besBethSupportsCLiteral contraZeroBase 0 ∧
      ¬ ecuSupports contraZeroBase (.atomC 0) := by
  refine ⟨?_, ?_⟩
  · intro α hmem ⟨S', hS'α, hp⟩
    exfalso
    rcases α.le_or_le hS'α hmem with hle | hge
    · have hp0 : BaseExtension.AtomicDerives contraZeroBase.rules ∅ (.atom 0) :=
        hp.mono_base hle
      have hbot : BaseExtension.AtomicDerives contraZeroBase.rules ∅ .bot := by
        refine BaseExtension.AtomicDerives.rule (r := contraZeroRule)
          (Set.mem_singleton contraZeroRule) (fun prem hprem ↦ ?_)
        simp only [contraZeroRule, List.mem_singleton] at hprem
        subst hprem
        simpa using hp0
      exact contraZeroBase.consistent hbot
    · have hrule : contraZeroRule ∈ S'.rules := hge (Set.mem_singleton contraZeroRule)
      have hbot : BaseExtension.AtomicDerives S'.rules ∅ .bot := by
        refine BaseExtension.AtomicDerives.rule hrule (fun prem hprem ↦ ?_)
        simp only [contraZeroRule, List.mem_singleton] at hprem
        subst hprem
        simpa using hp
      exact S'.consistent hbot
  · rw [ecuSupports_atomC_iff]
    push Not
    refine ⟨contraZeroBase, le_rfl, ?_⟩
    refine BaseExtension.AtomicDerives.rule (r := contraZeroRule)
      (Set.mem_singleton contraZeroRule) (fun prem hprem ↦ ?_)
    simp only [contraZeroRule, List.mem_singleton] at hprem
    subst hprem
    exact BaseExtension.AtomicDerives.hyp (by simp)

/-- Direct refutation of the biconditional stated in Theorem 4.9(1) under the literal wording of
Definition 4.6(2) on `contraZeroBase : EcuBase ℕ`. -/
theorem erratum_def46_2_iff_refutation :
    ¬ (besBethSupportsCLiteral contraZeroBase 0 ↔
        ∀ S' : EcuBase ℕ, contraZeroBase ≤ S' →
          ¬ BaseExtension.AtomicDerives S'.rules {.atom 0} .bot) := by
  intro hiff
  have h1 : besBethSupportsCLiteral contraZeroBase 0 := erratum_def46_2_counterexample.1
  have h2 : ¬ ecuSupports contraZeroBase (.atomC 0) := erratum_def46_2_counterexample.2
  rw [ecuSupports_atomC_iff] at h2
  exact h2 (hiff.mp h1)

end LiteralDef46Counterexamples

section Lemma45ChainCounterexample

/-- Consistency of any base consisting solely of atomic axioms for natural-number atoms. -/
theorem prefixAtomRules_consistent (P : ℕ → Prop) :
    BaseExtension.IsConsistent BasicSentence.bot
      {r : BaseExtension.AtomicRule (BasicSentence ℕ) |
        ∃ k, P k ∧ r = BaseExtension.AtomicRule.ofAtom (.atom k)} := by
  have aux : ∀ S Γ q, BaseExtension.AtomicDerives S Γ q →
      S = {r : BaseExtension.AtomicRule (BasicSentence ℕ) |
        ∃ k, P k ∧ r = BaseExtension.AtomicRule.ofAtom (.atom k)} →
      q = .bot → Γ = ∅ → False := by
    intro S Γ q hd
    induction hd with
    | hyp hp =>
      intro _ _ hΓ
      subst hΓ
      exact hp
    | rule hr _ _ =>
      intro hS hq _
      subst hS
      obtain ⟨k, _, rfl⟩ := hr
      cases hq
  intro hd
  exact aux _ ∅ .bot hd rfl rfl rfl

/-- Consistent base $S_n = \{\mathrm{ax}(\mathrm{atom}\ k) \mid k \le n\}$ over `ℕ`. -/
def prefixAtomBase (n : ℕ) : EcuBase ℕ :=
  ⟨{r | ∃ k, k ≤ n ∧ r = BaseExtension.AtomicRule.ofAtom (.atom k)},
    prefixAtomRules_consistent (· ≤ n)⟩

/-- Consistent base $S_\infty = \{\mathrm{ax}(\mathrm{atom}\ k) \mid k \in \mathbb{N}\}$ equal to
$\bigcup_{n \in \mathbb{N}} S_n$. -/
def infAtomBase : EcuBase ℕ :=
  ⟨{r | ∃ k, True ∧ r = BaseExtension.AtomicRule.ofAtom (.atom k)},
    prefixAtomRules_consistent (fun _ ↦ True)⟩

/-- Counterexample refuting the proof step in Lemma 4.5 (`Ecumenical_Pts.tex`, line 1342) that
claims a totally ordered subfamily $\Theta \subseteq \alpha$ satisfies $\bigcup \Theta \in \Theta$:
the family $\Theta = \mathrm{Set.range}(\mathrm{prefixAtomBase})$ is a chain in `EcuBase ℕ`
(extending to a maximal chain $\alpha$), its union `infAtomBase` is consistent, yet
`infAtomBase ∉ Θ`. -/
theorem erratum_lemma45_proof_step_counterexample :
    IsChain (· ≤ ·) (Set.range prefixAtomBase) ∧
      infAtomBase.rules = (⋃ T ∈ Set.range prefixAtomBase, T.rules) ∧
      infAtomBase ∉ Set.range prefixAtomBase := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
    rcases le_total m n with hmn | hnm
    · left
      rintro r ⟨k, hkm, rfl⟩
      exact ⟨k, hkm.trans hmn, rfl⟩
    · right
      rintro r ⟨k, hkn, rfl⟩
      exact ⟨k, hkn.trans hnm, rfl⟩
  · ext r
    simp only [infAtomBase, prefixAtomBase, Set.mem_iUnion, Set.mem_range, exists_prop,
      exists_exists_eq_and, Set.mem_ofPred_eq, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, k, le_rfl, rfl⟩
    · rintro ⟨_, k, _, rfl⟩
      exact ⟨k, rfl⟩
  · rintro ⟨n, hn⟩
    have hmem : BaseExtension.AtomicRule.ofAtom (BasicSentence.atom (n + 1)) ∈
        infAtomBase.rules := ⟨n + 1, trivial, rfl⟩
    rw [← hn] at hmem
    obtain ⟨k, hkn, heq⟩ := hmem
    have hkeq : n + 1 = k := by
      injection heq with _ hconc
      injection hconc
    omega

end Lemma45ChainCounterexample

end EcumenicalBeS
