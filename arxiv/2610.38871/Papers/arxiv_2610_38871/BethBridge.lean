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

public import «Papers».arxiv_2610_38871.Semantics

/-!
# Connecting Ecumenical Base-Extension Semantics and Beth Semantics

Unrestricted and consistent base frames (`UnrestrictedBase`, `EcuBase`), mixed $\mathsf{BeS}$–Beth
support relations $\Vdash^{\mathfrak{R}}_S$, $\Vdash^{\mathfrak{C}}_S$, and
$\Vdash^{\mathfrak{C}^*}_S$, monotonicity, maximal consistent base extensions, maximal-chain
properties, triviality of $\Vdash^{\mathfrak{R}}_S$, collapse of $\Vdash^{\mathfrak{C}}_S$ and
$\Vdash^{\mathfrak{C}^*}_S$ to ecumenical base-extension semantics $\Vdash_S$, and the
extension-diamond characterizations of classical operators for `arXiv:2610.38871v1`.

## Main declarations

- `EcumenicalBeS.UnrestrictedBase`: unrestricted atomic bases in $\mathcal{P}(\mathscr{R})$.
- `EcumenicalBeS.besBethSupportsR`, `EcumenicalBeS.besBethSupportsC`,
  `EcumenicalBeS.besBethSupportsCStar`: mixed $\mathsf{BeS}$–Beth support relations over
  unrestricted bases $F(\varnothing)$, consistent bases $C(\varnothing)$, and localized consistent
  bases $C(S)$.
- `EcumenicalBeS.besBethSupportsC.mono`, `EcumenicalBeS.besBethEntailsInC.mono`,
  `EcumenicalBeS.besBethSupportsR.mono`: monotonicity over base extensions.
- `EcumenicalBeS.exists_maximalConsistent_extension`,
  `EcumenicalBeS.maximalConsistent_persistency`: existence, syntactic dichotomy, and semantic
  persistency of maximal consistent extensions.
- `EcumenicalBeS.univ_mem_maxChain`, `EcumenicalBeS.exists_superset_mem_maxChain`,
  `EcumenicalBeS.isConsistent_sUnion_maxChain`,
  `EcumenicalBeS.exists_maximalConsistent_mem_maxChain`: maximal-chain properties in
  $F(\varnothing)$ and $C(\varnothing)$.
- `EcumenicalBeS.besBethR_atomB`, `EcumenicalBeS.besBethR_orB`: triviality of Beth-style
  classical operators over unrestricted bases.
- `EcumenicalBeS.besBethC_atomB_iff`, `EcumenicalBeS.besBethC_orB_iff`: equivalence between
  $\Vdash^{\mathfrak{C}}_S$ and consistent $\mathsf{BeS}$ clauses.
- `EcumenicalBeS.besBethC_iff_besBethCStar`, `EcumenicalBeS.besBethCStar_atomB_iff`,
  `EcumenicalBeS.besBethCStar_orB_iff`, `EcumenicalBeS.besBethCStar_impB_iff`: frame-relativization
  and path-free characterizations of $\Vdash^{\mathfrak{C}^*}_S$.
- `EcumenicalBeS.ecuSupports_atomC_iff_forall_exists`,
  `EcumenicalBeS.ecuSupports_orC_iff_forall_exists`,
  `EcumenicalBeS.ecuSupports_impC_iff_forall_exists`,
  `EcumenicalBeS.ecuSupports_toEcuFormula_iff_besBethSupportsC`,
  `EcumenicalBeS.ecuSupports_toEcuFormula_iff_besBethSupportsCStar`: extension-diamond
  characterizations and full translation equivalence with ecumenical base-extension semantics.
-/

@[expose] public section

universe u

namespace EcumenicalBeS

open PaperLib

/-- Unrestricted atomic bases in $\mathcal{P}(\mathscr{R})$ over `BasicSentence At`. -/
abbrev UnrestrictedBase (At : Type u) :=
  Set (BaseExtension.AtomicRule (BasicSentence At))

/-- Mixed $\mathsf{BeS}$–Beth support $\Vdash^{\mathfrak{R}}_S A$ over the frame
$F(\varnothing) = \langle \mathcal{P}(\mathscr{R}), \subseteq \rangle$ of all atomic bases. -/
def besBethSupportsR {At : Type u} (S : UnrestrictedBase At) : BethFormula At → Prop
  | .bot => BaseExtension.AtomicDerives S ∅ .bot
  | .atomI p => BaseExtension.AtomicDerives S ∅ (.atom p)
  | .atomB p =>
      Order.bethClosure (fun T : UnrestrictedBase At ↦ BaseExtension.AtomicDerives T ∅ (.atom p)) S
  | .neg A =>
      ∀ S' : UnrestrictedBase At, S ≤ S' → besBethSupportsR S' A →
        BaseExtension.AtomicDerives S' ∅ .bot
  | .and A B => besBethSupportsR S A ∧ besBethSupportsR S B
  | .orI A B =>
      ∀ S' : UnrestrictedBase At, S ≤ S' → ∀ q : BasicSentence At,
        (∀ S'' : UnrestrictedBase At, S' ≤ S'' → besBethSupportsR S'' A →
          BaseExtension.AtomicDerives S'' ∅ q) →
        (∀ S'' : UnrestrictedBase At, S' ≤ S'' → besBethSupportsR S'' B →
          BaseExtension.AtomicDerives S'' ∅ q) →
        BaseExtension.AtomicDerives S' ∅ q
  | .orB A B =>
      Order.bethClosure
        (fun T : UnrestrictedBase At ↦ besBethSupportsR T A ∨ besBethSupportsR T B) S
  | .impI A B =>
      ∀ S' : UnrestrictedBase At, S ≤ S' → besBethSupportsR S' A → besBethSupportsR S' B
  | .impB A B =>
      ∀ S' : UnrestrictedBase At, S ≤ S' → ∃ S'' : UnrestrictedBase At, S' ≤ S'' ∧
        (∀ S''' : UnrestrictedBase At, S'' ≤ S''' →
          besBethSupportsR S''' A → besBethSupportsR S''' B)

/-- Local semantic consequence $\Gamma \Vdash^{\mathfrak{R}}_S A$ at an unrestricted base `S`. -/
def besBethEntailsInR {At : Type u} (S : UnrestrictedBase At) (Γ : Set (BethFormula At))
    (A : BethFormula At) : Prop :=
  ∀ S' : UnrestrictedBase At, S ≤ S' → (∀ B ∈ Γ, besBethSupportsR S' B) → besBethSupportsR S' A

/-- Mixed $\mathsf{BeS}$–Beth support $\Vdash^{\mathfrak{C}}_S A$ over the frame
$C(\varnothing) = \langle \mathfrak{C}(\mathscr{R}), \subseteq \rangle$ of consistent atomic
bases. -/
def besBethSupportsC {At : Type u} (S : EcuBase At) : BethFormula At → Prop
  | .bot => BaseExtension.AtomicDerives S.rules ∅ .bot
  | .atomI p => BaseExtension.AtomicDerives S.rules ∅ (.atom p)
  | .atomB p =>
      Order.bethClosure (fun T : EcuBase At ↦ BaseExtension.AtomicDerives T.rules ∅ (.atom p)) S
  | .neg A =>
      ∀ S' : EcuBase At, S ≤ S' → besBethSupportsC S' A →
        BaseExtension.AtomicDerives S'.rules ∅ .bot
  | .and A B => besBethSupportsC S A ∧ besBethSupportsC S B
  | .orI A B =>
      ∀ S' : EcuBase At, S ≤ S' → ∀ q : BasicSentence At,
        (∀ S'' : EcuBase At, S' ≤ S'' → besBethSupportsC S'' A →
          BaseExtension.AtomicDerives S''.rules ∅ q) →
        (∀ S'' : EcuBase At, S' ≤ S'' → besBethSupportsC S'' B →
          BaseExtension.AtomicDerives S''.rules ∅ q) →
        BaseExtension.AtomicDerives S'.rules ∅ q
  | .orB A B =>
      Order.bethClosure (fun T : EcuBase At ↦ besBethSupportsC T A ∨ besBethSupportsC T B) S
  | .impI A B => ∀ S' : EcuBase At, S ≤ S' → besBethSupportsC S' A → besBethSupportsC S' B
  | .impB A B =>
      ∀ S' : EcuBase At, S ≤ S' → ∃ S'' : EcuBase At, S' ≤ S'' ∧
        (∀ S''' : EcuBase At, S'' ≤ S''' → besBethSupportsC S''' A → besBethSupportsC S''' B)

/-- Local semantic consequence $\Gamma \Vdash^{\mathfrak{C}}_S A$ at a consistent base `S`. -/
def besBethEntailsInC {At : Type u} (S : EcuBase At) (Γ : Set (BethFormula At))
    (A : BethFormula At) : Prop :=
  ∀ S' : EcuBase At, S ≤ S' → (∀ B ∈ Γ, besBethSupportsC S' B) → besBethSupportsC S' A

/-- Localized mixed $\mathsf{BeS}$–Beth support $\Vdash^{\mathfrak{C}^*}_S A$ defined over paths
in the principal upper-set frame $C(S) = \langle \{S' \in \mathfrak{C}(\mathscr{R}) \mid S \subseteq
S'\}, \subseteq \rangle$. -/
def besBethSupportsCStar {At : Type u} (S : EcuBase At) : BethFormula At → Prop
  | .bot => BaseExtension.AtomicDerives S.rules ∅ .bot
  | .atomI p => BaseExtension.AtomicDerives S.rules ∅ (.atom p)
  | .atomB p =>
      ∀ β : Flag (Set.Ici S), ∃ S' ∈ β, BaseExtension.AtomicDerives S'.1.rules ∅ (.atom p)
  | .neg A =>
      ∀ S' : EcuBase At, S ≤ S' → besBethSupportsCStar S' A →
        BaseExtension.AtomicDerives S'.rules ∅ .bot
  | .and A B => besBethSupportsCStar S A ∧ besBethSupportsCStar S B
  | .orI A B =>
      ∀ S' : EcuBase At, S ≤ S' → ∀ q : BasicSentence At,
        (∀ S'' : EcuBase At, S' ≤ S'' → besBethSupportsCStar S'' A →
          BaseExtension.AtomicDerives S''.rules ∅ q) →
        (∀ S'' : EcuBase At, S' ≤ S'' → besBethSupportsCStar S'' B →
          BaseExtension.AtomicDerives S''.rules ∅ q) →
        BaseExtension.AtomicDerives S'.rules ∅ q
  | .orB A B =>
      ∀ β : Flag (Set.Ici S), ∃ S' ∈ β, besBethSupportsCStar S'.1 A ∨ besBethSupportsCStar S'.1 B
  | .impI A B => ∀ S' : EcuBase At, S ≤ S' → besBethSupportsCStar S' A → besBethSupportsCStar S' B
  | .impB A B =>
      ∀ S' : EcuBase At, S ≤ S' → ∃ S'' : EcuBase At, S' ≤ S'' ∧
        (∀ S''' : EcuBase At, S'' ≤ S''' →
          besBethSupportsCStar S''' A → besBethSupportsCStar S''' B)

/-- Local semantic consequence $\Gamma \Vdash^{\mathfrak{C}^*}_S A$ at a consistent base `S`. -/
def besBethEntailsInCStar {At : Type u} (S : EcuBase At) (Γ : Set (BethFormula At))
    (A : BethFormula At) : Prop :=
  ∀ S' : EcuBase At, S ≤ S' → (∀ B ∈ Γ, besBethSupportsCStar S' B) → besBethSupportsCStar S' A

section Monotonicity

variable {At : Type u}

/-- Monotonicity of $\Vdash^{\mathfrak{C}}_S A$ under consistent base extensions. -/
theorem besBethSupportsC.mono {S S' : EcuBase At} (hSS' : S ≤ S') {A : BethFormula At}
    (hA : besBethSupportsC S A) : besBethSupportsC S' A := by
  induction A generalizing S S' with
  | bot => exact BaseExtension.AtomicDerives.mono_base hA hSS'
  | atomI p => exact BaseExtension.AtomicDerives.mono_base hA hSS'
  | atomB p =>
    refine Order.bethClosure.mono (fun _ _ h hab ↦ hab.mono_base h) hSS' hA
  | neg A => exact fun S'' hS'S'' ↦ hA S'' (hSS'.trans hS'S'')
  | and A B ihA ihB => exact ⟨ihA hSS' hA.1, ihB hSS' hA.2⟩
  | orI A B => exact fun S'' hS'S'' ↦ hA S'' (hSS'.trans hS'S'')
  | orB A B ihA ihB =>
    refine Order.bethClosure.mono (fun _ _ h hab ↦ hab.imp (ihA h) (ihB h)) hSS' hA
  | impI A B => exact fun S'' hS'S'' ↦ hA S'' (hSS'.trans hS'S'')
  | impB A B => exact fun S'' hS'S'' ↦ hA S'' (hSS'.trans hS'S'')

/-- Monotonicity of $\Gamma \Vdash^{\mathfrak{C}}_S A$ under consistent base extensions. -/
theorem besBethEntailsInC.mono {S S' : EcuBase At} (hSS' : S ≤ S')
    {Γ : Set (BethFormula At)} {A : BethFormula At} (h : besBethEntailsInC S Γ A) :
    besBethEntailsInC S' Γ A :=
  fun S'' hS'S'' ↦ h S'' (hSS'.trans hS'S'')

/-- Monotonicity of $\Vdash^{\mathfrak{R}}_S A$ under unrestricted base extensions. -/
theorem besBethSupportsR.mono {S S' : UnrestrictedBase At} (hSS' : S ≤ S') {A : BethFormula At}
    (hA : besBethSupportsR S A) : besBethSupportsR S' A := by
  induction A generalizing S S' with
  | bot => exact BaseExtension.AtomicDerives.mono_base hA hSS'
  | atomI p => exact BaseExtension.AtomicDerives.mono_base hA hSS'
  | atomB p =>
    refine Order.bethClosure.mono (fun _ _ h hab ↦ hab.mono_base h) hSS' hA
  | neg A => exact fun S'' hS'S'' ↦ hA S'' (hSS'.trans hS'S'')
  | and A B ihA ihB => exact ⟨ihA hSS' hA.1, ihB hSS' hA.2⟩
  | orI A B => exact fun S'' hS'S'' ↦ hA S'' (hSS'.trans hS'S'')
  | orB A B ihA ihB =>
    refine Order.bethClosure.mono (fun _ _ h hab ↦ hab.imp (ihA h) (ihB h)) hSS' hA
  | impI A B => exact fun S'' hS'S'' ↦ hA S'' (hSS'.trans hS'S'')
  | impB A B => exact fun S'' hS'S'' ↦ hA S'' (hSS'.trans hS'S'')

end Monotonicity

section MaximalConsistentAndChains

variable {At : Type u}

/-- Every consistent base `S` extends to a maximal consistent base `M` satisfying the syntactic
dichotomy $\vdash_M p \lor p \vdash_M \bot$ for every basic sentence `p`. -/
theorem exists_maximalConsistent_extension (S : EcuBase At) :
    ∃ M : EcuBase At, S ≤ M ∧ M.IsMaximalConsistent ∧
      ∀ p : BasicSentence At,
        BaseExtension.AtomicDerives M.rules ∅ p ∨ BaseExtension.AtomicDerives M.rules {p} .bot := by
  obtain ⟨M, hSM, hM⟩ := S.exists_isMaximalConsistent_superset
  exact ⟨M, hSM, hM, hM.derives_or_derives_bot⟩

/-- Any maximal consistent base `M` agrees with all of its consistent extensions on
$\Vdash^{\mathfrak{C}}$. -/
theorem maximalConsistent_persistency {M : EcuBase At} (hM : M.IsMaximalConsistent)
    {S' : EcuBase At} (hMS' : M ≤ S') (A : BethFormula At) :
    besBethSupportsC M A ↔ besBethSupportsC S' A := by
  rw [hM S' hMS']

/-- Every maximal chain $\alpha$ through $F(\varnothing)$ contains the universal base
$\mathscr{R} = \mathrm{Set.univ}$. -/
theorem univ_mem_maxChain (α : Flag (UnrestrictedBase At)) :
    (Set.univ : UnrestrictedBase At) ∈ α :=
  α.top_mem

/-- Every consistent base `S` contained in the union $\bigcup \alpha$ of a maximal chain $\alpha$
through $C(\varnothing)$ is already contained in some member $T \in \alpha$. -/
theorem exists_superset_mem_maxChain (α : Flag (EcuBase At)) (S : EcuBase At)
    (hsub : S.rules ⊆ ⋃ T ∈ α, T.rules) : ∃ T ∈ α, S ≤ T :=
  BaseExtension.ConsistentBase.exists_superset_mem_flag α S hsub

/-- The union of all bases along a maximal chain $\alpha$ through $C(\varnothing)$ is consistent. -/
theorem isConsistent_sUnion_maxChain (α : Flag (EcuBase At)) :
    BaseExtension.IsConsistent BasicSentence.bot (⋃ T ∈ α, T.rules) :=
  BaseExtension.ConsistentBase.isConsistent_iUnion_flag α

/-- Every maximal chain $\alpha$ through $C(\varnothing)$ contains a maximal consistent base. -/
theorem exists_maximalConsistent_mem_maxChain (α : Flag (EcuBase At)) :
    ∃ M : EcuBase At, M ∈ α ∧ M.IsMaximalConsistent :=
  BaseExtension.ConsistentBase.exists_isMaximalConsistent_mem_flag α

end MaximalConsistentAndChains

section UnrestrictedTriviality

variable {At : Type u}

/-- In the universal base $\mathscr{R} = \mathrm{Set.univ}$, every formula is supported under
$\Vdash^{\mathfrak{R}}$. -/
theorem besBethR_univ (D : BethFormula At) :
    besBethSupportsR (Set.univ : UnrestrictedBase At) D := by
  induction D with
  | bot =>
    exact BaseExtension.AtomicDerives.rule (r := BaseExtension.AtomicRule.ofAtom BasicSentence.bot)
      (Set.mem_univ _) (fun _ hp ↦ absurd hp List.not_mem_nil)
  | atomI p =>
    exact BaseExtension.AtomicDerives.rule
      (r := BaseExtension.AtomicRule.ofAtom (BasicSentence.atom p))
      (Set.mem_univ _) (fun _ hp ↦ absurd hp List.not_mem_nil)
  | atomB p =>
    intro α hmem
    refine ⟨Set.univ, hmem, BaseExtension.AtomicDerives.rule
      (r := BaseExtension.AtomicRule.ofAtom (BasicSentence.atom p)) (Set.mem_univ _)
      (fun _ hp ↦ absurd hp List.not_mem_nil)⟩
  | neg A _ =>
    intro S' hS' _
    exact BaseExtension.AtomicDerives.rule (r := BaseExtension.AtomicRule.ofAtom BasicSentence.bot)
      (hS' (Set.mem_univ _)) (fun _ hp ↦ absurd hp List.not_mem_nil)
  | and A B ihA ihB =>
    exact ⟨ihA, ihB⟩
  | orI A B _ _ =>
    intro S' hS' q _ _
    exact BaseExtension.AtomicDerives.rule (r := BaseExtension.AtomicRule.ofAtom q)
      (hS' (Set.mem_univ _)) (fun _ hp ↦ absurd hp List.not_mem_nil)
  | orB A B ihA _ =>
    intro α hmem
    exact ⟨Set.univ, hmem, Or.inl ihA⟩
  | impI A B _ ihB =>
    intro S' hS' _
    have heq : (Set.univ : UnrestrictedBase At) = S' := (top_unique hS').symm
    rw [← heq]
    exact ihB
  | impB A B _ ihB =>
    intro S' hS'
    refine ⟨S', le_rfl, fun S'' hS'' _ ↦ ?_⟩
    have heq : (Set.univ : UnrestrictedBase At) = S'' := (top_unique (hS'.trans hS'')).symm
    rw [← heq]
    exact ihB

/-- Over unrestricted bases, $\Vdash^{\mathfrak{R}}_S p_b$ holds unconditionally for every base `S`
and atom `p`. -/
theorem besBethR_atomB (S : UnrestrictedBase At) (p : At) :
    besBethSupportsR S (.atomB p) := by
  intro α _
  refine ⟨Set.univ, α.top_mem, BaseExtension.AtomicDerives.rule
    (r := BaseExtension.AtomicRule.ofAtom (BasicSentence.atom p)) (Set.mem_univ _)
    (fun _ hp ↦ absurd hp List.not_mem_nil)⟩

/-- Over unrestricted bases, $\Vdash^{\mathfrak{R}}_S A \lor_b B$ holds unconditionally for every
base `S` and formulas `A`, `B`. -/
theorem besBethR_orB (S : UnrestrictedBase At) (A B : BethFormula At) :
    besBethSupportsR S (.orB A B) := by
  intro α _
  exact ⟨Set.univ, α.top_mem, Or.inl (besBethR_univ A)⟩

end UnrestrictedTriviality

section BethEquivalences

variable {At : Type u}

private lemma le_maximalConsistent_of_mem_flag {α : Flag (EcuBase At)} {S M : EcuBase At}
    (hS : S ∈ α) (hM_mem : M ∈ α) (hM : M.IsMaximalConsistent) : S ≤ M := by
  rcases α.le_or_le hS hM_mem with hSM | hMS
  · exact hSM
  · rw [hM S hMS]

private lemma bethClosure_ecuBase_iff_forall_exists {P : EcuBase At → Prop} (hP : Monotone P)
    (S : EcuBase At) :
    Order.bethClosure P S ↔ ∀ S' : EcuBase At, S ≤ S' → ∃ S'' : EcuBase At, S' ≤ S'' ∧ P S'' := by
  constructor
  · intro h S' hSS'
    have hchain : IsChain (· ≤ ·) ({S, S'} : Set (EcuBase At)) := by
      intro x hx y hy _
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Or.inl le_rfl
      · exact Or.inl hSS'
      · exact Or.inr hSS'
      · exact Or.inl le_rfl
    obtain ⟨α, hsub⟩ := hchain.exists_subset_flag
    obtain ⟨S'', hS''α, hPS''⟩ := h α (hsub (by simp))
    have hS'α : S' ∈ α := hsub (by simp)
    rcases α.le_or_le hS'α hS''α with hle | hge
    · exact ⟨S'', hle, hPS''⟩
    · exact ⟨S', le_rfl, hP hge hPS''⟩
  · intro h α hS
    obtain ⟨M, hM_mem, hM⟩ := exists_maximalConsistent_mem_maxChain α
    have hSM : S ≤ M := le_maximalConsistent_of_mem_flag hS hM_mem hM
    obtain ⟨S'', hMS'', hPS''⟩ := h M hSM
    have heq : M = S'' := hM S'' hMS''
    exact ⟨M, hM_mem, heq ▸ hPS''⟩

/-- Equivalence between the Beth atomic clause $\Vdash^{\mathfrak{C}}_S p_b$ over consistent
bases and the ecumenical $\mathsf{BeS}$ clause $\forall S' \supseteq S,\, p \nvdash_{S'} \bot$. -/
theorem besBethC_atomB_iff (S : EcuBase At) (p : At) :
    besBethSupportsC S (.atomB p) ↔
      ∀ S' : EcuBase At, S ≤ S' → ¬ BaseExtension.AtomicDerives S'.rules {.atom p} .bot := by
  have hmono : Monotone (fun T : EcuBase At ↦ BaseExtension.AtomicDerives T.rules ∅ (.atom p)) :=
    fun _ _ h hab ↦ hab.mono_base h
  change Order.bethClosure
    (fun T : EcuBase At ↦ BaseExtension.AtomicDerives T.rules ∅ (.atom p)) S ↔ _
  rw [bethClosure_ecuBase_iff_forall_exists hmono S]
  constructor
  · intro h S' hSS' hbot
    obtain ⟨S'', hS'S'', hp⟩ := h S' hSS'
    exact S''.consistent ((hbot.mono_base hS'S'').cut (fun x hx ↦ hx ▸ hp))
  · intro h S' hSS'
    obtain ⟨M, hS'M, hM, hdich⟩ := exists_maximalConsistent_extension S'
    refine ⟨M, hS'M, ?_⟩
    rcases hdich (.atom p) with hp | hbot
    · exact hp
    · exact False.elim (h M (hSS'.trans hS'M) hbot)

/-- Equivalence between the Beth disjunction clause $\Vdash^{\mathfrak{C}}_S A \lor_b B$ over
consistent bases and the ecumenical $\mathsf{BeS}$ classical disjunction clause. -/
theorem besBethC_orB_iff (S : EcuBase At) (A B : BethFormula At) :
    besBethSupportsC S (.orB A B) ↔
      ∀ S' : EcuBase At, S ≤ S' →
        besBethEntailsInC S' {A} .bot → besBethEntailsInC S' {B} .bot →
        besBethSupportsC S' .bot := by
  have hmono : Monotone (fun T : EcuBase At ↦ besBethSupportsC T A ∨ besBethSupportsC T B) :=
    fun _ _ h hab ↦ hab.imp (besBethSupportsC.mono h) (besBethSupportsC.mono h)
  change Order.bethClosure (fun T : EcuBase At ↦ besBethSupportsC T A ∨ besBethSupportsC T B) S ↔ _
  rw [bethClosure_ecuBase_iff_forall_exists hmono S]
  constructor
  · intro h S' hSS' hA hB
    obtain ⟨S'', hS'S'', hAB⟩ := h S' hSS'
    exfalso
    rcases hAB with hA'' | hB''
    · exact S''.consistent (hA S'' hS'S'' (fun _ hx ↦ hx ▸ hA''))
    · exact S''.consistent (hB S'' hS'S'' (fun _ hx ↦ hx ▸ hB''))
  · intro h S' hSS'
    obtain ⟨M, hS'M, hM, _⟩ := exists_maximalConsistent_extension S'
    refine ⟨M, hS'M, ?_⟩
    by_contra hnot
    rw [not_or] at hnot
    have hA : besBethEntailsInC M {A} .bot := by
      intro S'' hMS'' hMA
      rw [← hM S'' hMS''] at hMA
      exact False.elim (hnot.1 (hMA A rfl))
    have hB : besBethEntailsInC M {B} .bot := by
      intro S'' hMS'' hMB
      rw [← hM S'' hMS''] at hMB
      exact False.elim (hnot.2 (hMB B rfl))
    exact M.consistent (h M (hSS'.trans hS'M) hA hB)

/-- Equivalence between global consistent-frame Beth support $\Vdash^{\mathfrak{C}}_S A$ and
localized upper-set Beth support $\Vdash^{\mathfrak{C}^*}_S A$. -/
theorem besBethC_iff_besBethCStar (S : EcuBase At) (A : BethFormula At) :
    besBethSupportsC S A ↔ besBethSupportsCStar S A := by
  induction A generalizing S with
  | bot => rfl
  | atomI p => rfl
  | atomB p =>
    have hmono : Monotone (fun T : EcuBase At ↦ BaseExtension.AtomicDerives T.rules ∅ (.atom p)) :=
      fun _ _ h hab ↦ hab.mono_base h
    exact Order.bethClosure_iff_flag_Ici hmono S
  | neg A ihA =>
    simp only [besBethSupportsC, besBethSupportsCStar]
    constructor <;> intro h S' hSS' hA
    · exact h S' hSS' ((ihA S').mpr hA)
    · exact h S' hSS' ((ihA S').mp hA)
  | and A B ihA ihB =>
    exact and_congr (ihA S) (ihB S)
  | orI A B ihA ihB =>
    simp only [besBethSupportsC, besBethSupportsCStar]
    constructor <;> intro h S' hSS' q hA hB
    · refine h S' hSS' q ?_ ?_
      · exact fun S'' hS'S'' hA'' ↦ hA S'' hS'S'' ((ihA S'').mp hA'')
      · exact fun S'' hS'S'' hB'' ↦ hB S'' hS'S'' ((ihB S'').mp hB'')
    · refine h S' hSS' q ?_ ?_
      · exact fun S'' hS'S'' hA'' ↦ hA S'' hS'S'' ((ihA S'').mpr hA'')
      · exact fun S'' hS'S'' hB'' ↦ hB S'' hS'S'' ((ihB S'').mpr hB'')
  | orB A B ihA ihB =>
    have hmono : Monotone (fun T : EcuBase At ↦ besBethSupportsC T A ∨ besBethSupportsC T B) :=
      fun _ _ h hab ↦ hab.imp (besBethSupportsC.mono h) (besBethSupportsC.mono h)
    have hrel := Order.bethClosure_iff_flag_Ici hmono S
    change besBethSupportsC S (.orB A B) ↔
      ∀ β : Flag (Set.Ici S), ∃ S' ∈ β, besBethSupportsCStar S'.1 A ∨ besBethSupportsCStar S'.1 B
    rw [show besBethSupportsC S (.orB A B) =
      Order.bethClosure (fun T : EcuBase At ↦ besBethSupportsC T A ∨ besBethSupportsC T B) S
      from rfl, hrel]
    constructor <;> intro h β <;> obtain ⟨S', hS'β, hAB⟩ := h β <;> refine ⟨S', hS'β, ?_⟩
    · exact hAB.imp (ihA S'.1).mp (ihB S'.1).mp
    · exact hAB.imp (ihA S'.1).mpr (ihB S'.1).mpr
  | impI A B ihA ihB =>
    simp only [besBethSupportsC, besBethSupportsCStar]
    constructor <;> intro h S' hSS' hA
    · exact (ihB S').mp (h S' hSS' ((ihA S').mpr hA))
    · exact (ihB S').mpr (h S' hSS' ((ihA S').mp hA))
  | impB A B ihA ihB =>
    simp only [besBethSupportsC, besBethSupportsCStar]
    constructor <;> intro h S' hSS' <;> obtain ⟨S'', hS'S'', hAB⟩ := h S' hSS' <;>
      refine ⟨S'', hS'S'', fun S''' hS''S''' hA ↦ ?_⟩
    · exact (ihB S''').mp (hAB S''' hS''S''' ((ihA S''').mpr hA))
    · exact (ihB S''').mpr (hAB S''' hS''S''' ((ihA S''').mp hA))

/-- Path-free characterization of $\Vdash^{\mathfrak{C}^*}_S p_b$. -/
theorem besBethCStar_atomB_iff (S : EcuBase At) (p : At) :
    besBethSupportsCStar S (.atomB p) ↔
      ∀ S' : EcuBase At, S ≤ S' →
        ∃ S'' : EcuBase At, S' ≤ S'' ∧ BaseExtension.AtomicDerives S''.rules ∅ (.atom p) := by
  have hmono : Monotone (fun T : EcuBase At ↦ BaseExtension.AtomicDerives T.rules ∅ (.atom p)) :=
    fun _ _ h hab ↦ hab.mono_base h
  rw [← besBethC_iff_besBethCStar]
  exact bethClosure_ecuBase_iff_forall_exists hmono S

/-- Path-free characterization of $\Vdash^{\mathfrak{C}^*}_S A \lor_b B$. -/
theorem besBethCStar_orB_iff (S : EcuBase At) (A B : BethFormula At) :
    besBethSupportsCStar S (.orB A B) ↔
      ∀ S' : EcuBase At, S ≤ S' →
        ∃ S'' : EcuBase At, S' ≤ S'' ∧
          (besBethSupportsCStar S'' A ∨ besBethSupportsCStar S'' B) := by
  have hmono : Monotone (fun T : EcuBase At ↦ besBethSupportsC T A ∨ besBethSupportsC T B) :=
    fun _ _ h hab ↦ hab.imp (besBethSupportsC.mono h) (besBethSupportsC.mono h)
  rw [← besBethC_iff_besBethCStar]
  change Order.bethClosure (fun T : EcuBase At ↦ besBethSupportsC T A ∨ besBethSupportsC T B) S ↔ _
  rw [bethClosure_ecuBase_iff_forall_exists hmono S]
  simp only [besBethC_iff_besBethCStar]

/-- Path-free characterization of $\Vdash^{\mathfrak{C}^*}_S A \to_b B$. -/
theorem besBethCStar_impB_iff (S : EcuBase At) (A B : BethFormula At) :
    besBethSupportsCStar S (.impB A B) ↔
      ∀ S' : EcuBase At, S ≤ S' →
        ∃ S'' : EcuBase At, S' ≤ S'' ∧ besBethEntailsInCStar S'' {A} B := by
  simp only [besBethSupportsCStar, besBethEntailsInCStar]
  constructor <;> intro h S' hSS' <;> obtain ⟨S'', hS'S'', hAB⟩ := h S' hSS' <;>
    refine ⟨S'', hS'S'', ?_⟩
  · exact fun S''' hS''S''' hA ↦ hAB S''' hS''S''' (hA A rfl)
  · exact fun S''' hS''S''' hA ↦ hAB S''' hS''S''' (fun _ hx ↦ hx ▸ hA)

/-- Extension-diamond characterization of classical atomic support $\Vdash_S p_c$. -/
theorem ecuSupports_atomC_iff_forall_exists (S : EcuBase At) (p : At) :
    ecuSupports S (.atomC p) ↔
      ∀ S' : EcuBase At, S ≤ S' →
        ∃ S'' : EcuBase At, S' ≤ S'' ∧ BaseExtension.AtomicDerives S''.rules ∅ (.atom p) := by
  rw [ecuSupports_atomC_iff, ← besBethC_atomB_iff S p]
  have hmono : Monotone (fun T : EcuBase At ↦ BaseExtension.AtomicDerives T.rules ∅ (.atom p)) :=
    fun _ _ h hab ↦ hab.mono_base h
  exact bethClosure_ecuBase_iff_forall_exists hmono S

/-- Extension-diamond characterization of classical disjunction support $\Vdash_S A \lor_c B$. -/
theorem ecuSupports_orC_iff_forall_exists (S : EcuBase At) (A B : EcuFormula At) :
    ecuSupports S (.orC A B) ↔
      ∀ S' : EcuBase At, S ≤ S' →
        ∃ S'' : EcuBase At, S' ≤ S'' ∧ (ecuSupports S'' A ∨ ecuSupports S'' B) := by
  rw [ecuSupports_orC_iff]
  constructor
  · intro h S' hSS'
    obtain ⟨M, hS'M, hM, _⟩ := exists_maximalConsistent_extension S'
    refine ⟨M, hS'M, ?_⟩
    by_contra hnot
    rw [not_or] at hnot
    have hA : ecuEntailsIn M {A} .bot := by
      intro S'' hMS'' hMA
      rw [← hM S'' hMS''] at hMA
      exact False.elim (hnot.1 (hMA A rfl))
    have hB : ecuEntailsIn M {B} .bot := by
      intro S'' hMS'' hMB
      rw [← hM S'' hMS''] at hMB
      exact False.elim (hnot.2 (hMB B rfl))
    exact M.consistent (h M (hSS'.trans hS'M) hA hB)
  · intro h S' hSS' hA hB
    obtain ⟨S'', hS'S'', hAB⟩ := h S' hSS'
    exfalso
    rcases hAB with hA'' | hB''
    · exact S''.consistent (hA S'' hS'S'' (fun _ hx ↦ hx ▸ hA''))
    · exact S''.consistent (hB S'' hS'S'' (fun _ hx ↦ hx ▸ hB''))

/-- Extension-diamond characterization of classical implication support $\Vdash_S A \to_c B$. -/
theorem ecuSupports_impC_iff_forall_exists (S : EcuBase At) (A B : EcuFormula At) :
    ecuSupports S (.impC A B) ↔
      ∀ S' : EcuBase At, S ≤ S' →
        ∃ S'' : EcuBase At, S' ≤ S'' ∧ ecuEntailsIn S'' {A} B := by
  rw [ecuSupports_impC_iff]
  constructor
  · intro h S' hSS'
    obtain ⟨M, hS'M, hM, _⟩ := exists_maximalConsistent_extension S'
    refine ⟨M, hS'M, ?_⟩
    by_contra hnot
    simp only [ecuEntailsIn, not_forall] at hnot
    obtain ⟨S''', hMS''', hMA, hnotB⟩ := hnot
    rw [← hM S''' hMS'''] at hMA hnotB
    have hB : ecuEntailsIn M {B} .bot := by
      intro S'' hMS'' hMB
      rw [← hM S'' hMS''] at hMB
      exact False.elim (hnotB (hMB B rfl))
    exact M.consistent (h M (hSS'.trans hS'M) (hMA A rfl) hB)
  · intro h S' hSS' hA hB
    obtain ⟨S'', hS'S'', hAB⟩ := h S' hSS'
    have hB'' : ecuSupports S'' B := hAB S'' le_rfl (fun _ hx ↦ hx ▸ hA.mono hS'S'')
    exact False.elim (S''.consistent (hB S'' hS'S'' (fun _ hx ↦ hx ▸ hB'')))

/-- Full translation equivalence between ecumenical base-extension support
$\Vdash_S A^{\mathrm{ecu}}$ and consistent-frame $\mathsf{BeS}$–Beth support
$\Vdash^{\mathfrak{C}}_S A$ for every formula `A : BethFormula At`. -/
theorem ecuSupports_toEcuFormula_iff_besBethSupportsC (S : EcuBase At) (A : BethFormula At) :
    ecuSupports S A.toEcuFormula ↔ besBethSupportsC S A := by
  induction A generalizing S with
  | bot => rfl
  | atomI p => rfl
  | atomB p =>
    exact (besBethC_atomB_iff S p).symm
  | neg A ihA =>
    simp only [BethFormula.toEcuFormula, ecuSupports_neg_iff, ecuEntailsIn, besBethSupportsC]
    constructor <;> intro h S' hSS' hA
    · exact h S' hSS' (fun _ hx ↦ hx ▸ (ihA S').mpr hA)
    · exact h S' hSS' ((ihA S').mp (hA A.toEcuFormula rfl))
  | and A B ihA ihB =>
    exact and_congr (ihA S) (ihB S)
  | orI A B ihA ihB =>
    simp only [BethFormula.toEcuFormula, ecuSupports_orI_iff, ecuEntailsIn,
      ecuSupports_toEcuFormula, besBethSupportsC]
    constructor <;> intro h S' hSS' q hA hB
    · refine h S' hSS' q ?_ ?_
      · exact fun S'' hS'S'' hA'' ↦ hA S'' hS'S'' ((ihA S'').mp (hA'' A.toEcuFormula rfl))
      · exact fun S'' hS'S'' hB'' ↦ hB S'' hS'S'' ((ihB S'').mp (hB'' B.toEcuFormula rfl))
    · refine h S' hSS' q ?_ ?_
      · exact fun S'' hS'S'' hA'' ↦ hA S'' hS'S'' (fun _ hx ↦ hx ▸ (ihA S'').mpr hA'')
      · exact fun S'' hS'S'' hB'' ↦ hB S'' hS'S'' (fun _ hx ↦ hx ▸ (ihB S'').mpr hB'')
  | orB A B ihA ihB =>
    rw [BethFormula.toEcuFormula_orB, ecuSupports_orC_iff_forall_exists,
      besBethC_iff_besBethCStar, besBethCStar_orB_iff]
    constructor <;> intro h S' hSS' <;> obtain ⟨S'', hS'S'', hAB⟩ := h S' hSS' <;>
      refine ⟨S'', hS'S'', ?_⟩
    · exact hAB.imp (fun hA ↦ (besBethC_iff_besBethCStar S'' A).mp ((ihA S'').mp hA))
        (fun hB ↦ (besBethC_iff_besBethCStar S'' B).mp ((ihB S'').mp hB))
    · exact hAB.imp (fun hA ↦ (ihA S'').mpr ((besBethC_iff_besBethCStar S'' A).mpr hA))
        (fun hB ↦ (ihB S'').mpr ((besBethC_iff_besBethCStar S'' B).mpr hB))
  | impI A B ihA ihB =>
    simp only [BethFormula.toEcuFormula, ecuSupports_impI_iff, ecuEntailsIn, besBethSupportsC]
    constructor <;> intro h S' hSS' hA
    · exact (ihB S').mp (h S' hSS' (fun _ hx ↦ hx ▸ (ihA S').mpr hA))
    · exact (ihB S').mpr (h S' hSS' ((ihA S').mp (hA A.toEcuFormula rfl)))
  | impB A B ihA ihB =>
    rw [BethFormula.toEcuFormula_impB, ecuSupports_impC_iff_forall_exists]
    simp only [besBethSupportsC, ecuEntailsIn]
    constructor <;> intro h S' hSS' <;> obtain ⟨S'', hS'S'', hAB⟩ := h S' hSS' <;>
      refine ⟨S'', hS'S'', fun S''' hS''S''' hA ↦ ?_⟩
    · exact (ihB S''').mp (hAB S''' hS''S''' (fun _ hx ↦ hx ▸ (ihA S''').mpr hA))
    · exact (ihB S''').mpr (hAB S''' hS''S''' ((ihA S''').mp (hA A.toEcuFormula rfl)))

/-- Full translation equivalence between ecumenical base-extension support
$\Vdash_S A^{\mathrm{ecu}}$ and localized upper-set $\mathsf{BeS}$–Beth support
$\Vdash^{\mathfrak{C}^*}_S A$ for every formula `A : BethFormula At`. -/
theorem ecuSupports_toEcuFormula_iff_besBethSupportsCStar (S : EcuBase At) (A : BethFormula At) :
    ecuSupports S A.toEcuFormula ↔ besBethSupportsCStar S A :=
  (ecuSupports_toEcuFormula_iff_besBethSupportsC S A).trans (besBethC_iff_besBethCStar S A)

/-- Non-vacuity and classicality witness: for any consistent base `S : EcuBase At` and any formula
`A : BethFormula At`, the Beth classical excluded middle `A ∨_b ¬A` is supported under both
$\Vdash^{\mathfrak{C}}_S$ and $\Vdash^{\mathfrak{C}^*}_S$, matching ecumenical $\Vdash_S
A^{\mathrm{ecu}} \lor_c \neg A^{\mathrm{ecu}}$. -/
theorem classical_excluded_middle_beth_valid (S : EcuBase At) (A : BethFormula At) :
    ecuSupports S (.orC A.toEcuFormula (.neg A.toEcuFormula)) ∧
      besBethSupportsC S (.orB A (.neg A)) ∧
      besBethSupportsCStar S (.orB A (.neg A)) := by
  have hsup : ecuSupports S (.orC A.toEcuFormula (.neg A.toEcuFormula)) := by
    rw [ecuSupports_orC_iff]
    intro S' _ hA hnegA
    have hneg : ecuSupports S' (.neg A.toEcuFormula) := by
      rw [ecuSupports_neg_iff]
      exact hA
    exact hnegA S' le_rfl (fun _ hx ↦ hx ▸ hneg)
  have hC : besBethSupportsC S (.orB A (.neg A)) :=
    (ecuSupports_toEcuFormula_iff_besBethSupportsC S (.orB A (.neg A))).mp hsup
  exact ⟨hsup, hC, (besBethC_iff_besBethCStar S (.orB A (.neg A))).mp hC⟩

end BethEquivalences

end EcumenicalBeS
