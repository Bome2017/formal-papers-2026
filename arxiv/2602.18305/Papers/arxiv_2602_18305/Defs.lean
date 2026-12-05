module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krasimir Yordzhev, "On A. V. Anisimov's
   problem for finding a polynomial algorithm checking inclusion of context-free languages in
   group languages", arXiv:2602.18305 (v1), https://arxiv.org/abs/2602.18305, DOI:
   https://doi.org/10.2298/FIL2412157Y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.ContextFree.Basic
public import PaperLib.Computability.ContextFree.Dyck
public import PaperLib.Computability.ContextFree.NormalForm
public import PaperLib.Computability.ContextFree.TransitionDiagram
public import PaperLib.Computability.ContextFree.GroupLanguage
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Data.Fintype.Option

/-!
# Core Definitions for `arXiv:2602.18305v1`

This module provides the Section 1–2 recalls (Definition 1.1, restricted Dyck language,
Theorem 2.1 of Anisimov) and the core Section 3 constructions (Definitions 3.1 and 3.2) of
Krasimir Yordzhev, *"On A. V. Anisimov's problem for finding a polynomial algorithm checking
inclusion of context-free languages in group languages"*, `arXiv:2602.18305v1`
(*Filomat* 38(12), 2024, pp. 4157–4166).

## Main definitions and results

- `groupLanguage`: recall of Definition 1.1 ($\mathfrak{L}(G)$).
- `restrictedDyckLanguage`: recall of the restricted Dyck language $\mathfrak{D}_{2n}$ (Eq. (4)).
- `anisimov_subset_groupLanguage_iff`: recall of Theorem 2.1 (`\label{anisimov}`, Anisimov 1981).
- `UMonoid`, `mkU`: the product monoid $\mathcal{U} = \Sigma^* \times T$ (Definition 3.1).
- `GraphVertex`, `DiagramArc`, `diagramLabel`: the finite transition diagram
  $H_\Gamma = \langle V, R, \mathcal{U}, l \rangle$ (Definition 3.2).
- `walkTerminalWord`, `walkDyckWord`, `prodLabel_diagramLabel_eq_mkU`: projection of walk labels
  in $H_\Gamma$ into terminal words and restricted Dyck words.
-/

public section

namespace Papers.arxiv_2602_18305

open TauCeti
open RestrictedDyckMonoid

/-! ### Section 1 & 2 recalls: Definition 1.1, Equations (3)–(4), and Theorem 2.1 -/

/-- **Definition 1.1**: The group language $\mathfrak{L}(G) \subseteq \Sigma^*$ associated with
a generator valuation `val : A → G` into a group `G`. -/
abbrev groupLanguage {A G : Type*} [Monoid G] (val : A → G) : Language A :=
  Language.groupLanguage val

/-- **Equation (3)**: The monoidal language $\mathfrak{L}(M) \subseteq \Sigma^*$
representing a finitely generated monoid $M$ under generator valuation `val : A → M`.
Note `groupLanguage` is the special case where `M` is a group. -/
abbrev monoidalLanguage {A M : Type*} [Monoid M] (val : A → M) : Language A :=
  Language.groupLanguage val

/-- **Equation (4)**: The restricted Dyck language $\mathfrak{D}_{2n}$ on opening/closing
bracket pairs `α ⊕ α`. -/
abbrev restrictedDyckLanguage (α : Type*) : Language (α ⊕ α) :=
  dyckLanguage α

theorem restrictedDyckLanguage_def (α : Type*) :
    restrictedDyckLanguage α = dyckLanguage α := rfl

theorem mem_restrictedDyckLanguage_iff (α : Type*) (w : List (α ⊕ α)) :
    w ∈ restrictedDyckLanguage α ↔ evalWord w = 1 :=
  mem_dyckLanguage_iff w

/-- **Theorem 2.1 (`\label{anisimov}`, A. V. Anisimov 1981)**: For a reduced context-free
grammar $\Gamma$ and a group $G$ with symmetric generator valuation `val : A → G`,
$L(\Gamma) \subseteq \mathfrak{L}(G)$ if and only if $W_1 = \Omega_1 \cup \Omega_2 \subseteq
\mathfrak{L}(G)$. -/
theorem anisimov_subset_groupLanguage_iff {A G : Type*} [Group G]
    (g : ContextFreeGrammar A) [DecidableEq g.NT] (hg : g.IsReduced)
    (val : A → G) (inv : A → A) (hval : Language.IsSymmVal val inv) :
    g.language ≤ groupLanguage val ↔
      g.anisimovW1 inv
        ((max 2 (g.rules.sup (·.output.length))) ^ (g.rules.image ContextFreeRule.input).card)
        ((max 2 (g.rules.sup (·.output.length))) ^
          ((g.rules.image ContextFreeRule.input).card + 1)) ≤
        groupLanguage val :=
  g.subset_groupLanguage_iff_anisimovW1 hg val inv hval

/-! ### Definition 3.1: The product monoid $\mathcal{U} = \Sigma^* \times T$ -/

/-- The product monoid $\mathcal{U} = \Sigma^* \times T$ from Definition 3.1, where $\Sigma^*$ is
`FreeMonoid T` and $T$ is `RestrictedDyckMonoid 𝒩` with relations $A A' = e$. -/
abbrev UMonoid (T : Type*) (𝒩 : Type*) :=
  FreeMonoid T × RestrictedDyckMonoid 𝒩

/-- Constructor for elements $\langle \alpha, \omega \rangle \in \mathcal{U}$ from a word
`α : List T` and an element `ω : RestrictedDyckMonoid 𝒩`. -/
@[expose] def mkU {T : Type*} {𝒩 : Type*} (α : List T) (ω : RestrictedDyckMonoid 𝒩) :
    UMonoid T 𝒩 :=
  (FreeMonoid.ofList α, ω)

/-- Definitional unfolding of `mkU`. -/
theorem mkU_def {T : Type*} {𝒩 : Type*} (α : List T) (ω : RestrictedDyckMonoid 𝒩) :
    mkU α ω = (FreeMonoid.ofList α, ω) :=
  rfl

/-- The identity element $1_{\mathcal{U}} = \langle \varepsilon, e \rangle$ of $\mathcal{U}$. -/
@[simp]
theorem mkU_one {T : Type*} {𝒩 : Type*} :
    mkU ([] : List T) (1 : RestrictedDyckMonoid 𝒩) = 1 :=
  rfl

/-- Multiplication in $\mathcal{U}$ concatenates words in $\Sigma^*$ and multiplies elements in
$T$ (Equation (6)). -/
@[simp]
theorem mkU_mul {T : Type*} {𝒩 : Type*} (α₁ α₂ : List T) (ω₁ ω₂ : RestrictedDyckMonoid 𝒩) :
    mkU α₁ ω₁ * mkU α₂ ω₂ = mkU (α₁ ++ α₂) (ω₁ * ω₂) :=
  rfl

/-- Injectivity of `mkU`. -/
theorem mkU_inj {T : Type*} {𝒩 : Type*} {α₁ α₂ : List T} {ω₁ ω₂ : RestrictedDyckMonoid 𝒩}
    (h : mkU α₁ ω₁ = mkU α₂ ω₂) : α₁ = α₂ ∧ ω₁ = ω₂ :=
  ⟨congrArg FreeMonoid.toList (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩

/-- Observation following Definition 3.1: a word over $\mathcal{N} \oplus \mathcal{N}$ evaluates
to the identity $e$ in $T$ if and only if it belongs to the restricted Dyck language. -/
theorem evalWord_eq_one_iff_mem_dyckLanguage {𝒩 : Type*} (w : List (𝒩 ⊕ 𝒩)) :
    evalWord w = 1 ↔ w ∈ restrictedDyckLanguage 𝒩 :=
  Iff.rfl

/-! ### Definition 3.2: Transition diagram $H_\Gamma$ of a CNF grammar -/

/-- Vertex set $V = \mathcal{N} \cup \{Z\}$ ($Z \notin \mathcal{N}$) of the transition diagram
$H_\Gamma$, where `some A` represents $A \in \mathcal{N}$ and `none` represents the sink $Z$. -/
abbrev GraphVertex (𝒩 : Type*) :=
  Option 𝒩

/-- Multiset of arcs $R$ of the transition diagram $H_\Gamma$ from Definition 3.2:
- `termArc`: for $A \to a \in \Pi$, an arc $\overrightarrow{AZ}$ labeled $\langle a, e \rangle$;
- `epsArc`: for $A \to \varepsilon \in \Pi$, an arc $\overrightarrow{AZ}$ labeled
  $\langle \varepsilon, e \rangle$;
- `binLeftArc` and `binRightArc`: for $A \to BC \in \Pi$, arcs $\overrightarrow{AB}$
  labeled $\langle \varepsilon, C \rangle$ and $\overrightarrow{ZC}$ labeled
  $\langle \varepsilon, C' \rangle$. -/
inductive DiagramArc {T : Type*} (g : ContextFreeGrammar T) :
    GraphVertex g.NT → GraphVertex g.NT → Type _
  | termArc (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) (a : T)
      (ha : r.output = [.terminal a]) : DiagramArc g (.some r.input) .none
  | epsArc (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules)
      (h0 : r.output = []) : DiagramArc g (.some r.input) .none
  | binLeftArc (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) (B C : g.NT)
      (hBC : r.output = [.nonterminal B, .nonterminal C]) :
      DiagramArc g (.some r.input) (.some B)
  | binRightArc (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) (B C : g.NT)
      (hBC : r.output = [.nonterminal B, .nonterminal C]) :
      DiagramArc g .none (.some C)

/-- Labeling mapping $l : R \to \mathcal{U}$ of $H_\Gamma$ from Definition 3.2. -/
def diagramLabel {T : Type*} (g : ContextFreeGrammar T) :
    TauCeti.Assignment (DiagramArc g) (UMonoid T g.NT)
  | _, _, .termArc _ _ a _ => mkU [a] 1
  | _, _, .epsArc _ _ _ => mkU [] 1
  | _, _, .binLeftArc _ _ _ C _ => mkU [] (openGen C)
  | _, _, .binRightArc _ _ _ C _ => mkU [] (closeGen C)

@[simp]
theorem diagramLabel_termArc {T : Type*} (g : ContextFreeGrammar T)
    (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) (a : T) (ha : r.output = [.terminal a]) :
    diagramLabel g (DiagramArc.termArc r hr a ha) = mkU [a] 1 := by
  rfl

@[simp]
theorem diagramLabel_epsArc {T : Type*} (g : ContextFreeGrammar T)
    (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) (h0 : r.output = []) :
    diagramLabel g (DiagramArc.epsArc r hr h0) = mkU [] 1 := by
  rfl

@[simp]
theorem diagramLabel_binLeftArc {T : Type*} (g : ContextFreeGrammar T)
    (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) (B C : g.NT)
    (hBC : r.output = [.nonterminal B, .nonterminal C]) :
    diagramLabel g (DiagramArc.binLeftArc r hr B C hBC) = mkU [] (openGen C) := by
  rfl

@[simp]
theorem diagramLabel_binRightArc {T : Type*} (g : ContextFreeGrammar T)
    (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) (B C : g.NT)
    (hBC : r.output = [.nonterminal B, .nonterminal C]) :
    diagramLabel g (DiagramArc.binRightArc r hr B C hBC) = mkU [] (closeGen C) := by
  rfl

/-- Every arc set `DiagramArc g u v` is finite because `g.rules : Finset` is finite. -/
instance instFiniteDiagramArc {T : Type*} (g : ContextFreeGrammar T)
    (u v : GraphVertex g.NT) :
    Finite (DiagramArc g u v) := by
  let tag : ∀ {u' v' : GraphVertex g.NT}, DiagramArc g u' v' → { r // r ∈ g.rules } × Fin 4
    | _, _, .termArc r hr _ _ => (⟨r, hr⟩, 0)
    | _, _, .epsArc r hr _ => (⟨r, hr⟩, 1)
    | _, _, .binLeftArc r hr _ _ _ => (⟨r, hr⟩, 2)
    | _, _, .binRightArc r hr _ _ _ => (⟨r, hr⟩, 3)
  have hheq : ∀ {u₁ v₁ u₂ v₂ : GraphVertex g.NT}
      (e₁ : DiagramArc g u₁ v₁) (e₂ : DiagramArc g u₂ v₂),
      tag e₁ = tag e₂ → HEq e₁ e₂ := by
    intro u₁ v₁ u₂ v₂ e₁ e₂ h
    cases e₁ with
    | termArc r₁ hr₁ a₁ ha₁ =>
      cases e₂ with
      | termArc r₂ hr₂ a₂ ha₂ =>
        have hr_eq : r₁ = r₂ := congrArg Subtype.val (Prod.mk.inj h).1
        subst hr_eq
        rw [ha₁] at ha₂
        cases Symbol.terminal.inj (List.cons.inj ha₂).1
        exact HEq.rfl
      | epsArc _ _ _ => simp [tag] at h
      | binLeftArc _ _ _ _ _ => simp [tag] at h
      | binRightArc _ _ _ _ _ => simp [tag] at h
    | epsArc r₁ hr₁ h0₁ =>
      cases e₂ with
      | termArc _ _ _ _ => simp [tag] at h
      | epsArc r₂ hr₂ h0₂ =>
        have hr_eq : r₁ = r₂ := congrArg Subtype.val (Prod.mk.inj h).1
        subst hr_eq
        exact HEq.rfl
      | binLeftArc _ _ _ _ _ => simp [tag] at h
      | binRightArc _ _ _ _ _ => simp [tag] at h
    | binLeftArc r₁ hr₁ B₁ C₁ hBC₁ =>
      cases e₂ with
      | termArc _ _ _ _ => simp [tag] at h
      | epsArc _ _ _ => simp [tag] at h
      | binLeftArc r₂ hr₂ B₂ C₂ hBC₂ =>
        have hr_eq : r₁ = r₂ := congrArg Subtype.val (Prod.mk.inj h).1
        subst hr_eq
        rw [hBC₁] at hBC₂
        cases Symbol.nonterminal.inj (List.cons.inj hBC₂).1
        cases Symbol.nonterminal.inj (List.cons.inj (List.cons.inj hBC₂).2).1
        exact HEq.rfl
      | binRightArc _ _ _ _ _ => simp [tag] at h
    | binRightArc r₁ hr₁ B₁ C₁ hBC₁ =>
      cases e₂ with
      | termArc _ _ _ _ => simp [tag] at h
      | epsArc _ _ _ => simp [tag] at h
      | binLeftArc _ _ _ _ _ => simp [tag] at h
      | binRightArc r₂ hr₂ B₂ C₂ hBC₂ =>
        have hr_eq : r₁ = r₂ := congrArg Subtype.val (Prod.mk.inj h).1
        subst hr_eq
        rw [hBC₁] at hBC₂
        cases Symbol.nonterminal.inj (List.cons.inj hBC₂).1
        cases Symbol.nonterminal.inj (List.cons.inj (List.cons.inj hBC₂).2).1
        exact HEq.rfl
  exact Finite.of_injective (fun e : DiagramArc g u v => tag e) fun e₁ e₂ h =>
    eq_of_heq (hheq e₁ e₂ h)

/-! ### Walk terminal words, Dyck bracket words, and label projections -/

/-- The terminal word $\alpha \in \Sigma^*$ accumulated along a walk in $H_\Gamma$. -/
def walkTerminalWord {T : Type*} {g : ContextFreeGrammar T} {u : GraphVertex g.NT} :
    ∀ {v : GraphVertex g.NT}, ArrowWalk (DiagramArc g) u v → List T
  | _, @Quiver.Path.nil _ .(_) _ => []
  | _, @Quiver.Path.cons _ .(_) _ _ _ p (.termArc _ _ a _) => walkTerminalWord p ++ [a]
  | _, @Quiver.Path.cons _ .(_) _ _ _ p (.epsArc _ _ _) => walkTerminalWord p
  | _, @Quiver.Path.cons _ .(_) _ _ _ p (.binLeftArc _ _ _ _ _) => walkTerminalWord p
  | _, @Quiver.Path.cons _ .(_) _ _ _ p (.binRightArc _ _ _ _ _) => walkTerminalWord p

/-- The Dyck bracket word over $\mathcal{N} \oplus \mathcal{N}$ accumulated along a walk in
$H_\Gamma$. -/
def walkDyckWord {T : Type*} {g : ContextFreeGrammar T} {u : GraphVertex g.NT} :
    ∀ {v : GraphVertex g.NT}, ArrowWalk (DiagramArc g) u v → List (g.NT ⊕ g.NT)
  | _, @Quiver.Path.nil _ .(_) _ => []
  | _, @Quiver.Path.cons _ .(_) _ _ _ p (.termArc _ _ _ _) => walkDyckWord p
  | _, @Quiver.Path.cons _ .(_) _ _ _ p (.epsArc _ _ _) => walkDyckWord p
  | _, @Quiver.Path.cons _ .(_) _ _ _ p (.binLeftArc _ _ _ C _) => walkDyckWord p ++ [.inl C]
  | _, @Quiver.Path.cons _ .(_) _ _ _ p (.binRightArc _ _ _ C _) => walkDyckWord p ++ [.inr C]

@[simp]
theorem walkTerminalWord_nil {T : Type*} (g : ContextFreeGrammar T) (u : GraphVertex g.NT) :
    walkTerminalWord (ArrowWalk.nil u : ArrowWalk (DiagramArc g) u u) = [] := by
  rfl

@[simp]
theorem walkDyckWord_nil {T : Type*} (g : ContextFreeGrammar T) (u : GraphVertex g.NT) :
    walkDyckWord (ArrowWalk.nil u : ArrowWalk (DiagramArc g) u u) = [] := by
  rfl

@[simp]
theorem walkTerminalWord_cons_termArc {T : Type*} {g : ContextFreeGrammar T}
    {u : GraphVertex g.NT} (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) (a : T)
    (ha : r.output = [.terminal a]) (p : ArrowWalk (DiagramArc g) u (.some r.input)) :
    walkTerminalWord (p.cons (DiagramArc.termArc r hr a ha)) = walkTerminalWord p ++ [a] := by
  rfl

@[simp]
theorem walkTerminalWord_cons_epsArc {T : Type*} {g : ContextFreeGrammar T}
    {u : GraphVertex g.NT} (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) (h0 : r.output = [])
    (p : ArrowWalk (DiagramArc g) u (.some r.input)) :
    walkTerminalWord (p.cons (DiagramArc.epsArc r hr h0)) = walkTerminalWord p := by
  rfl

@[simp]
theorem walkTerminalWord_cons_binLeftArc {T : Type*} {g : ContextFreeGrammar T}
    {u : GraphVertex g.NT} (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) (B C : g.NT)
    (hBC : r.output = [.nonterminal B, .nonterminal C])
    (p : ArrowWalk (DiagramArc g) u (.some r.input)) :
    walkTerminalWord (p.cons (DiagramArc.binLeftArc r hr B C hBC)) = walkTerminalWord p := by
  rfl

@[simp]
theorem walkTerminalWord_cons_binRightArc {T : Type*} {g : ContextFreeGrammar T}
    {u : GraphVertex g.NT} (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) (B C : g.NT)
    (hBC : r.output = [.nonterminal B, .nonterminal C])
    (p : ArrowWalk (DiagramArc g) u .none) :
    walkTerminalWord (p.cons (DiagramArc.binRightArc r hr B C hBC)) = walkTerminalWord p := by
  rfl

@[simp]
theorem walkDyckWord_cons_termArc {T : Type*} {g : ContextFreeGrammar T}
    {u : GraphVertex g.NT} (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) (a : T)
    (ha : r.output = [.terminal a]) (p : ArrowWalk (DiagramArc g) u (.some r.input)) :
    walkDyckWord (p.cons (DiagramArc.termArc r hr a ha)) = walkDyckWord p := by
  rfl

@[simp]
theorem walkDyckWord_cons_epsArc {T : Type*} {g : ContextFreeGrammar T}
    {u : GraphVertex g.NT} (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) (h0 : r.output = [])
    (p : ArrowWalk (DiagramArc g) u (.some r.input)) :
    walkDyckWord (p.cons (DiagramArc.epsArc r hr h0)) = walkDyckWord p := by
  rfl

@[simp]
theorem walkDyckWord_cons_binLeftArc {T : Type*} {g : ContextFreeGrammar T}
    {u : GraphVertex g.NT} (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) (B C : g.NT)
    (hBC : r.output = [.nonterminal B, .nonterminal C])
    (p : ArrowWalk (DiagramArc g) u (.some r.input)) :
    walkDyckWord (p.cons (DiagramArc.binLeftArc r hr B C hBC)) = walkDyckWord p ++ [.inl C] := by
  rfl

@[simp]
theorem walkDyckWord_cons_binRightArc {T : Type*} {g : ContextFreeGrammar T}
    {u : GraphVertex g.NT} (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) (B C : g.NT)
    (hBC : r.output = [.nonterminal B, .nonterminal C])
    (p : ArrowWalk (DiagramArc g) u .none) :
    walkDyckWord (p.cons (DiagramArc.binRightArc r hr B C hBC)) = walkDyckWord p ++ [.inr C] := by
  rfl

@[simp]
theorem walkTerminalWord_comp {T : Type*} {g : ContextFreeGrammar T}
    {u v w : GraphVertex g.NT} (p : ArrowWalk (DiagramArc g) u v)
    (q : ArrowWalk (DiagramArc g) v w) :
    walkTerminalWord (p.comp q) = walkTerminalWord p ++ walkTerminalWord q := by
  induction q with
  | nil => simp
  | cons q e ih =>
    cases e <;> simp [ih, List.append_assoc]

@[simp]
theorem walkDyckWord_comp {T : Type*} {g : ContextFreeGrammar T}
    {u v w : GraphVertex g.NT} (p : ArrowWalk (DiagramArc g) u v)
    (q : ArrowWalk (DiagramArc g) v w) :
    walkDyckWord (p.comp q) = walkDyckWord p ++ walkDyckWord q := by
  induction q with
  | nil => simp
  | cons q e ih =>
    cases e <;> simp [ih, List.append_assoc]

/-- The product label of any walk in $H_\Gamma$ equals `mkU` applied to its terminal word and
the evaluation of its Dyck bracket word. -/
theorem prodLabel_diagramLabel_eq_mkU {T : Type*} (g : ContextFreeGrammar T)
    {u v : GraphVertex g.NT} (π : ArrowWalk (DiagramArc g) u v) :
    ArrowWalk.prodLabel (diagramLabel g) π =
      mkU (walkTerminalWord π) (evalWord (walkDyckWord π)) := by
  induction π with
  | nil => rfl
  | cons p e ih =>
    rw [ArrowWalk.prodLabel_cons, ih]
    cases e <;> simp [openGen_def, closeGen_def]

/-- Characterization of walk labels in $H_\Gamma$ matching $\langle \alpha, e \rangle$. -/
theorem prodLabel_diagramLabel_eq_mkU_one_iff {T : Type*} (g : ContextFreeGrammar T)
    {u v : GraphVertex g.NT} (π : ArrowWalk (DiagramArc g) u v) (α : List T) :
    ArrowWalk.prodLabel (diagramLabel g) π = mkU α 1 ↔
      walkTerminalWord π = α ∧ evalWord (walkDyckWord π) = 1 := by
  rw [prodLabel_diagramLabel_eq_mkU]
  exact ⟨mkU_inj, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

/-- Every walk of positive length splits off its first arc. -/
theorem head_decomp_of_pos {V : Type*} {Q : V → V → Type*} {u v : V}
    (π : ArrowWalk Q u v) (hlen : 0 < π.length) :
    ∃ (w : V) (e : Q u w) (π' : ArrowWalk Q w v),
      π = ((ArrowWalk.nil u).cons e).comp π' := by
  induction π with
  | nil => simp at hlen
  | @cons x y p e ih =>
    cases p with
    | nil => exact ⟨y, e, ArrowWalk.nil y, rfl⟩
    | @cons z _ p₀ e₀ =>
      obtain ⟨w, e₁, p', heq⟩ := ih (by simp)
      exact ⟨w, e₁, p'.cons e, by rw [heq]; rfl⟩

end Papers.arxiv_2602_18305
