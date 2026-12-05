module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziano Dalmonte, Jim de Groot,
   "Intuitionistic Monotone Modal Logic: Proof Theory and Semantics", arXiv:2606.31870,
   https://arxiv.org/abs/2606.31870, DOI: https://doi.org/10.4204/EPTCS.447.16. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31870.StructuralCut

/-!
# Sequent Calculi, Soundness, and Weakening for $\mathsf{IM} \oplus \mathrm{Ax}$
($\mathrm{Ax} \subseteq \{\mathsf{N}, \mathsf{P}, \mathsf{D}, \mathsf{T}\}$)

Formalizes the first part of Section 4.1 of Dalmonte and de Groot (`arXiv:2606.31870`): extension
calculi $\mathcal{C}_{\mathsf{IM}\oplus\mathrm{Ax}}$ and
$\mathcal{C}_{\mathsf{WM}\oplus\mathrm{Ax}}$ for
$\mathrm{Ax} \subseteq \{\mathsf{N}, \mathsf{P}, \mathsf{D}, \mathsf{T}\}$ (Def. 4.1), Ex. 4.2,
soundness (Thm. 4.4), height-preserving weakening (`bwk`, `wwk`), and Remark 4.3(2).
Invertibility, contraction, empty-block elimination, cut elimination (Thm. 4.6), and completeness
(Thm. 4.7) are formalized in `ExtensionsNoKCut.lean`.

## Main declarations
- `HasRuleP`, `AddMarkedPair`, `CalcExtDeriv`, `CalcExtDerivLe`, `CalcExtProves`, `CIMExtDeriv`,
  `CIMExtDerivLe`, `CIMExtProves`, `CWMExtDeriv`, `CWMExtDerivLe`, `CWMExtProves`.
- `cimExtProves_axN`, `cimExtProves_axP`, `cimExtProves_axD`, `cimExtProves_axTBox`,
  `cimExtProves_axTDiam`, `cimExtProves_axT`, `cimExtProves_iff_cwmExtProves_of_N`.
- `cimExtDeriv_sound`, `cimExtProves_sound`, `cimExtProves_ofOutForm_sound`,
  `calcExtDeriv_bwk`, `calcExtDerivLe_bwk`, `calcExtDeriv_prependInputs`,
  `calcExtDerivLe_prependInputs`, `calcExtDeriv_wwk`, `calcExtDerivLe_wwk`.

## Source correspondence
`calculus_IM_revision.tex` (Section 4.1, lines 1860--2052).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_31870

universe u v

/-! ### Extension Calculi $\mathcal{C}_{\mathsf{IM}\oplus\mathrm{Ax}}$ (Definition 4.1) -/

section ExtCalculus
variable {P : Type u}

/-- Rule $\mathsf{p}$ condition: $\mathsf{P} \in \mathrm{Ax}$ or $\mathsf{D} \in \mathrm{Ax}$. -/
@[expose] def HasRuleP (Ax : Set ExtAxiom) : Prop := .P ∈ Ax ∨ .D ∈ Ax
/-- Definitional expansion of `HasRuleP`. -/
theorem hasRuleP_def (Ax : Set ExtAxiom) : HasRuleP Ax ↔ (.P ∈ Ax ∨ .D ∈ Ax) := by rfl
/-- Monotonicity of `HasRuleP` under subset of extension axiom sets. -/
theorem hasRuleP_mono {Ax₁ Ax₂ : Set ExtAxiom} (h : Ax₁ ⊆ Ax₂) (hp : HasRuleP Ax₁) :
    HasRuleP Ax₂ := hp.imp (fun hP ↦ h hP) (fun hD ↦ h hD)

/-- Premise sequent `(\Delta, \Lambda)` of rule $\mathsf{d}$ when at most one formula is output. -/
inductive AddMarkedPair : MarkedFormula P → MarkedFormula P → Sequent P → Prop where
  /-- Both marked formulas have input polarity. -/ | inp_inp (φ ψ : Formula P) :
    AddMarkedPair (.mkInp φ) (.mkInp ψ) ⟨{.form φ, .form ψ}, .none⟩
  /-- First is input and second is output. -/ | inp_out (φ ψ : Formula P) :
    AddMarkedPair (.mkInp φ) (.mkOut ψ) ⟨{.form φ}, .form ψ⟩
  /-- First is output and second is input. -/ | out_inp (φ ψ : Formula P) :
    AddMarkedPair (.mkOut φ) (.mkInp ψ) ⟨{.form ψ}, .form φ⟩

/-- Exact-height derivation `CalcExtDeriv m Ax h Γ` in calculus mode `m` with block rules `Ax`. -/
inductive CalcExtDeriv {P : Type u} (m : CalcMode) (Ax : Set ExtAxiom) :
    ℕ → Sequent P → Prop where
  /-- Rule $\bot^\bullet$. -/ | bbot (Γ : Sequent P) : CalcExtDeriv m Ax 0 (Γ.addInpForm .bot)
  /-- Rule $\mathsf{id}$. -/ | id (Λ : InputContext P) (p : P) :
    CalcExtDeriv m Ax 0 ⟨(.form (.var p)) ::ₘ Λ, .form (.var p)⟩
  /-- Rule $\land^\bullet$. -/ | bland {h} {Γ : Sequent P} {φ ψ}
    (hp : CalcExtDeriv m Ax h ((Γ.addInpForm φ).addInpForm ψ)) :
    CalcExtDeriv m Ax (h + 1) (Γ.addInpForm (φ.and ψ))
  /-- Rule $\land^\circ$. -/ | wland {h₁ h₂} {Λ : InputContext P} {φ ψ}
    (hp₁ : CalcExtDeriv m Ax h₁ ⟨Λ, .form φ⟩) (hp₂ : CalcExtDeriv m Ax h₂ ⟨Λ, .form ψ⟩) :
    CalcExtDeriv m Ax (max h₁ h₂ + 1) ⟨Λ, .form (φ.and ψ)⟩
  /-- Rule $\lor^\bullet$. -/ | blor {h₁ h₂} {Γ : Sequent P} {φ ψ}
    (hp₁ : CalcExtDeriv m Ax h₁ (Γ.addInpForm φ)) (hp₂ : CalcExtDeriv m Ax h₂ (Γ.addInpForm ψ)) :
    CalcExtDeriv m Ax (max h₁ h₂ + 1) (Γ.addInpForm (φ.or ψ))
  /-- Left $\lor^\circ$. -/ | wlorL {h} {Λ : InputContext P} {φ ψ : Formula P}
    (hp : CalcExtDeriv m Ax h ⟨Λ, .form φ⟩) : CalcExtDeriv m Ax (h + 1) ⟨Λ, .form (φ.or ψ)⟩
  /-- Right $\lor^\circ$. -/ | wlorR {h} {Λ : InputContext P} {φ ψ : Formula P}
    (hp : CalcExtDeriv m Ax h ⟨Λ, .form ψ⟩) : CalcExtDeriv m Ax (h + 1) ⟨Λ, .form (φ.or ψ)⟩
  /-- Rule $\to^\bullet$. -/ | bimp {h₁ h₂} {Γ : Sequent P} {φ ψ}
    (hp₁ : CalcExtDeriv m Ax h₁ ⟨(.form (φ.imp ψ)) ::ₘ (Γ.ctxOp m).inputs, .form φ⟩)
    (hp₂ : CalcExtDeriv m Ax h₂ (Γ.addInpForm ψ)) :
    CalcExtDeriv m Ax (max h₁ h₂ + 1) (Γ.addInpForm (φ.imp ψ))
  /-- Rule $\to^\circ$. -/ | wimp {h} {Λ : InputContext P} {φ ψ}
    (hp : CalcExtDeriv m Ax h ⟨(.form φ) ::ₘ Λ, .form ψ⟩) :
    CalcExtDeriv m Ax (h + 1) ⟨Λ, .form (φ.imp ψ)⟩
  /-- Rule $\Box^\bullet$. -/ | bbox {h} {Γ : Sequent P} {φ}
    (hp : CalcExtDeriv m Ax h (Γ.addInpBlock (.inp φ))) :
    CalcExtDeriv m Ax (h + 1) (Γ.addInpForm φ.box)
  /-- Rule $\Box^\circ$. -/ | wbox {h} (Λ : InputContext P) (B : InputBlock P) {φ}
    (hp : CalcExtDeriv m Ax h ⟨B.toInputs, .form φ⟩) :
    CalcExtDeriv m Ax (h + 1) ⟨(.block B) ::ₘ Λ, .form φ.box⟩
  /-- Rule $\Diamond^\bullet$. -/ | bdiam {h} {Γ Ω : Sequent P} {φ} {D : Block P}
    (hAdd : AddBlock Γ D Ω) (hp : CalcExtDeriv m Ax h (D.innerSequent.addInpForm φ)) :
    CalcExtDeriv m Ax (h + 1) (Ω.addInpForm φ.diam)
  /-- Rule $\Diamond^\circ$. -/ | wdiam {h} {Λ : InputContext P} {φ}
    (hp : CalcExtDeriv m Ax h ⟨Λ, .block φ⟩) : CalcExtDeriv m Ax (h + 1) ⟨Λ, .form φ.diam⟩
  /-- Rule $\mathsf{n}$ ($\mathsf{N} \in \mathrm{Ax}$). -/ | rulen (hN : .N ∈ Ax) {h}
    {Γ : Sequent P} (hp : CalcExtDeriv m Ax h (Γ.addInpBlock .empty)) : CalcExtDeriv m Ax (h + 1) Γ
  /-- Rule $\mathsf{p}$. -/ | rulep (hP : HasRuleP Ax) {h} {Γ Ω : Sequent P} (mf : MarkedFormula P)
    (hAdd : AddBlock Γ (Block.ofMarked mf) Ω) (hp : CalcExtDeriv m Ax h (Sequent.ofMarked mf)) :
    CalcExtDeriv m Ax (h + 1) Ω
  /-- Rule $\mathsf{d}$. -/ | ruled (hD : .D ∈ Ax) {h} {Γ Ω₁ Ω₂ : Sequent P}
    (mf₁ mf₂ : MarkedFormula P) {S : Sequent P} (hAdd₁ : AddBlock Γ (Block.ofMarked mf₁) Ω₁)
    (hAdd₂ : AddBlock Ω₁ (Block.ofMarked mf₂) Ω₂) (hPair : AddMarkedPair mf₁ mf₂ S)
    (hp : CalcExtDeriv m Ax h S) : CalcExtDeriv m Ax (h + 1) Ω₂
  /-- Input rule $\mathsf{t}$. -/ | rulet_inp (hT : .T ∈ Ax) {h} (Γ : Sequent P) (φ : Formula P)
    (hp : CalcExtDeriv m Ax h ((Γ.addInpBlock (.inp φ)).addInpForm φ)) :
    CalcExtDeriv m Ax (h + 1) (Γ.addInpBlock (.inp φ))
  /-- Output rule $\mathsf{t}$. -/ | rulet_out (hT : .T ∈ Ax) {h} (Λ : InputContext P)
    (φ : Formula P) (hp : CalcExtDeriv m Ax h ⟨(.block .empty) ::ₘ Λ, .form φ⟩) :
    CalcExtDeriv m Ax (h + 1) ⟨Λ, .block φ⟩

/-- Derivability with height at most `h` in `CalcExtDeriv m Ax`. -/
def CalcExtDerivLe (m : CalcMode) (Ax : Set ExtAxiom) (h : ℕ) (Γ : Sequent P) : Prop :=
  ∃ h' ≤ h, CalcExtDeriv m Ax h' Γ
/-- Definitional expansion of `CalcExtDerivLe`. -/
theorem calcExtDerivLe_def (m : CalcMode) (Ax : Set ExtAxiom) (h : ℕ) (Γ : Sequent P) :
    CalcExtDerivLe m Ax h Γ ↔ ∃ h' ≤ h, CalcExtDeriv m Ax h' Γ := by rfl
/-- Derivability (at some height) in `CalcExtDeriv m Ax`. -/
def CalcExtProves (m : CalcMode) (Ax : Set ExtAxiom) (Γ : Sequent P) : Prop :=
  ∃ h : ℕ, CalcExtDeriv m Ax h Γ
/-- Definitional expansion of `CalcExtProves`. -/
theorem calcExtProves_def (m : CalcMode) (Ax : Set ExtAxiom) (Γ : Sequent P) :
    CalcExtProves m Ax Γ ↔ ∃ h : ℕ, CalcExtDeriv m Ax h Γ := by rfl
/-- Exact-height derivation in $\mathcal{C}_{\mathsf{IM}\oplus\mathrm{Ax}}$. -/
abbrev CIMExtDeriv (Ax : Set ExtAxiom) (h : ℕ) (Γ : Sequent P) : Prop := CalcExtDeriv .cim Ax h Γ
/-- Bounded-height derivation in $\mathcal{C}_{\mathsf{IM}\oplus\mathrm{Ax}}$. -/
abbrev CIMExtDerivLe (Ax : Set ExtAxiom) (h : ℕ) (Γ : Sequent P) := CalcExtDerivLe .cim Ax h Γ
/-- Derivability $\vdash_{\mathcal{C}_{\mathsf{IM}\oplus\mathrm{Ax}}} \Gamma$. -/
abbrev CIMExtProves (Ax : Set ExtAxiom) (Γ : Sequent P) : Prop := CalcExtProves .cim Ax Γ
/-- Exact-height derivation in $\mathcal{C}_{\mathsf{WM}\oplus\mathrm{Ax}}$. -/
abbrev CWMExtDeriv (Ax : Set ExtAxiom) (h : ℕ) (Γ : Sequent P) : Prop := CalcExtDeriv .cwm Ax h Γ
/-- Bounded-height derivation in $\mathcal{C}_{\mathsf{WM}\oplus\mathrm{Ax}}$. -/
abbrev CWMExtDerivLe (Ax : Set ExtAxiom) (h : ℕ) (Γ : Sequent P) := CalcExtDerivLe .cwm Ax h Γ
/-- Derivability $\vdash_{\mathcal{C}_{\mathsf{WM}\oplus\mathrm{Ax}}} \Gamma$. -/
abbrev CWMExtProves (Ax : Set ExtAxiom) (Γ : Sequent P) : Prop := CalcExtProves .cwm Ax Γ

/-- Embed an exact-height derivation into a bounded-height derivation. -/
theorem CalcExtDeriv.toLe {m} {Ax : Set ExtAxiom} {h} {Γ : Sequent P}
    (hd : CalcExtDeriv m Ax h Γ) : CalcExtDerivLe m Ax h Γ := ⟨h, le_rfl, hd⟩
/-- Forget the height bound of an exact-height derivation. -/
theorem CalcExtDeriv.toProves {m} {Ax : Set ExtAxiom} {h} {Γ : Sequent P}
    (hd : CalcExtDeriv m Ax h Γ) : CalcExtProves m Ax Γ := ⟨h, hd⟩
/-- Weaken the height bound on a `CalcExtDerivLe` derivation. -/
theorem CalcExtDerivLe.mono {m} {Ax : Set ExtAxiom} {h₁ h₂} {Γ : Sequent P} (hle : h₁ ≤ h₂)
    (hd : CalcExtDerivLe m Ax h₁ Γ) : CalcExtDerivLe m Ax h₂ Γ :=
  let ⟨h', hh', d⟩ := hd; ⟨h', hh'.trans hle, d⟩
/-- Forget the height bound of a `CalcExtDerivLe` derivation. -/
theorem CalcExtDerivLe.toProves {m} {Ax : Set ExtAxiom} {h} {Γ : Sequent P}
    (hd : CalcExtDerivLe m Ax h Γ) : CalcExtProves m Ax Γ := let ⟨_, _, d⟩ := hd; ⟨_, d⟩
/-- Equivalence between unindexed derivability and existence of a bounded-height derivation. -/
theorem calcExtProves_iff_exists_le {m} {Ax : Set ExtAxiom} {Γ : Sequent P} :
    CalcExtProves m Ax Γ ↔ ∃ h, CalcExtDerivLe m Ax h Γ :=
  ⟨fun ⟨h, hd⟩ ↦ ⟨h, hd.toLe⟩, fun ⟨_, hd⟩ ↦ hd.toProves⟩

/-- Monotonicity of `CalcExtDeriv` with respect to extension axiom sets. -/
theorem CalcExtDeriv.mono_ax {m} {Ax₁ Ax₂ : Set ExtAxiom} (hsub : Ax₁ ⊆ Ax₂) {h} {Γ : Sequent P}
    (hd : CalcExtDeriv m Ax₁ h Γ) : CalcExtDeriv m Ax₂ h Γ := by
  induction hd with
  | bbot => exact .bbot _ | id => exact .id _ _ | bland _ a => exact .bland a
  | wland _ _ a b => exact .wland a b | blor _ _ a b => exact .blor a b
  | wlorL _ a => exact .wlorL a | wlorR _ a => exact .wlorR a | wdiam _ a => exact .wdiam a
  | bimp _ _ a b => exact .bimp a b | wimp _ a => exact .wimp a | bbox _ a => exact .bbox a
  | wbox _ B _ a => exact .wbox _ B a | bdiam hA _ a => exact .bdiam hA a
  | rulen hN _ a => exact .rulen (hsub hN) a
  | rulep hP mf hA _ a => exact .rulep (hasRuleP_mono hsub hP) mf hA a
  | ruled hD m₁ m₂ h₁ h₂ hP _ a => exact .ruled (hsub hD) m₁ m₂ h₁ h₂ hP a
  | rulet_inp hT Γ φ _ a => exact .rulet_inp (hsub hT) Γ φ a
  | rulet_out hT Λ φ _ a => exact .rulet_out (hsub hT) Λ φ a
/-- Monotonicity of `CalcExtProves` with respect to extension axiom sets. -/
theorem CalcExtProves.mono_ax {m} {Ax₁ Ax₂ : Set ExtAxiom} (hsub : Ax₁ ⊆ Ax₂) {Γ : Sequent P}
    (hp : CalcExtProves m Ax₁ Γ) : CalcExtProves m Ax₂ Γ := let ⟨_, d⟩ := hp; ⟨_, d.mono_ax hsub⟩

/-- Embedding of base `CalcDeriv m h Γ` into `CalcExtDeriv m Ax h Γ`. -/
theorem CalcDeriv.toCalcExtDeriv {m} (Ax : Set ExtAxiom) {h} {Γ : Sequent P}
    (hd : CalcDeriv m h Γ) : CalcExtDeriv m Ax h Γ := by
  induction hd with
  | bbot => exact .bbot _ | id => exact .id _ _ | bland _ a => exact .bland a
  | wland _ _ a b => exact .wland a b | blor _ _ a b => exact .blor a b
  | wlorL _ a => exact .wlorL a | wlorR _ a => exact .wlorR a | wdiam _ a => exact .wdiam a
  | bimp _ _ a b => exact .bimp a b | wimp _ a => exact .wimp a | bbox _ a => exact .bbox a
  | wbox _ B _ a => exact .wbox _ B a | bdiam hA _ a => exact .bdiam hA a
/-- Embedding of base `CalcProves m Γ` into `CalcExtProves m Ax Γ`. -/
theorem CalcProves.toCalcExtProves {m} (Ax : Set ExtAxiom) {Γ : Sequent P} (hp : CalcProves m Γ) :
    CalcExtProves m Ax Γ := let ⟨_, hd⟩ := (calcProves_def m Γ).mp hp; ⟨_, hd.toCalcExtDeriv Ax⟩

private theorem cCast {m Ax h} {Γ Δ : Sequent P} (d : CalcExtDeriv m Ax h Γ)
    (hi : Γ.inputs = Δ.inputs) (ho : Γ.output = Δ.output) : CalcExtDeriv m Ax h Δ :=
  Sequent.ext hi ho ▸ d
private theorem pCast {m Ax} {Γ Δ : Sequent P} (p : CalcExtProves m Ax Γ)
    (hi : Γ.inputs = Δ.inputs) (ho : Γ.output = Δ.output) : CalcExtProves m Ax Δ :=
  Sequent.ext hi ho ▸ p
private theorem rCast {R : ℕ → Sequent P → Prop} {k} {Γ Δ : Sequent P} (h : R k Γ)
    (hi : Γ.inputs = Δ.inputs) (ho : Γ.output = Δ.output) : R k Δ := Sequent.ext hi ho ▸ h
private theorem abCast {Γ Ω Ω' : Sequent P} {D : Block P} (h : AddBlock Γ D Ω)
    (hi : Ω.inputs = Ω'.inputs) (ho : Ω.output = Ω'.output) : AddBlock Γ D Ω' :=
  Sequent.ext hi ho ▸ h
private theorem inpFEq (φ : Formula P) (Γ : Sequent P) :
    Γ.addInpForm φ = ⟨{.form φ} + Γ.inputs, Γ.output⟩ :=
  Sequent.ext (Multiset.singleton_add _ _).symm rfl
private theorem inpBEq (B : InputBlock P) (Γ : Sequent P) :
    Γ.addInpBlock B = ⟨{.block B} + Γ.inputs, Γ.output⟩ :=
  Sequent.ext (Multiset.singleton_add _ _).symm rfl
private theorem abIn {Γ Ω : Sequent P} {D : Block P} (h : AddBlock Γ D Ω) (x : InputElem P) :
    AddBlock (Γ.addInput x) D (Ω.addInput x) := by cases h with
  | inp Γ B => exact abCast (.inp (Γ.addInput x) B) (Multiset.cons_swap _ _ _) rfl
  | out Λ ψ => exact .out (x ::ₘ Λ) ψ
private theorem abPrep {Γ Ω : Sequent P} {D : Block P} (h : AddBlock Γ D Ω)
    (Λ : InputContext P) : AddBlock (Γ.prependInputs Λ) D (Ω.prependInputs Λ) := by cases h with
  | inp Γ B => exact abCast (.inp (Γ.prependInputs Λ) B) (Multiset.add_cons _ _ _).symm rfl
  | out Ξ ψ => exact .out (Λ + Ξ) ψ
private theorem abInp {Γ Ω : Sequent P} {φ} (h : AddBlock Γ (.inp φ) Ω) :
    Ω = Γ.addInpBlock (.inp φ) := by
  generalize hD : (Block.inp φ : Block P) = D at h
  cases h with | inp _ B => cases B <;> cases hD; rfl | out => cases hD
private theorem abOut {Γ Ω : Sequent P} {φ} (h : AddBlock Γ (.out φ) Ω) :
    Γ.output = .none ∧ Ω = ⟨Γ.inputs, .block φ⟩ := by
  generalize hD : (Block.out φ : Block P) = D at h
  cases h with | inp _ B => cases B <;> cases hD | out => cases hD; exact ⟨rfl, rfl⟩
private theorem abMk {Γ Ω : Sequent P} {mf : MarkedFormula P}
    (h : AddBlock Γ (Block.ofMarked mf) Ω) :
    (∃ φ, mf = .mkInp φ ∧ Ω = Γ.addInpBlock (.inp φ)) ∨
    (∃ φ, mf = .mkOut φ ∧ Γ.output = .none ∧ Ω = ⟨Γ.inputs, .block φ⟩) := by
  rcases mf with ⟨φ, _ | _⟩
  · exact .inl ⟨φ, rfl, abInp h⟩
  · obtain ⟨ho, hΩ⟩ := abOut h; exact .inr ⟨φ, rfl, ho, hΩ⟩
private theorem rdElim {Γ Ω₁ Ω₂ S : Sequent P} {mf₁ mf₂ : MarkedFormula P}
    (h₁ : AddBlock Γ (Block.ofMarked mf₁) Ω₁) (h₂ : AddBlock Ω₁ (Block.ofMarked mf₂) Ω₂)
    (hp : AddMarkedPair mf₁ mf₂ S) :
    (∃ φ ψ, mf₁ = .mkInp φ ∧ mf₂ = .mkInp ψ ∧ S = ⟨{.form φ, .form ψ}, .none⟩ ∧
      Ω₂ = (Γ.addInpBlock (.inp φ)).addInpBlock (.inp ψ)) ∨
    (∃ φ ψ, S = ⟨{.form φ}, .form ψ⟩ ∧ Γ.output = .none ∧
      Ω₂ = ⟨(.block (.inp φ)) ::ₘ Γ.inputs, .block ψ⟩) := by cases hp with
  | inp_inp φ ψ => exact .inl ⟨φ, ψ, rfl, rfl, rfl, (abInp h₁) ▸ abInp h₂⟩
  | inp_out φ ψ => obtain ⟨a, b⟩ := abOut h₂; rw [abInp h₁] at a b; exact .inr ⟨φ, ψ, rfl, a, b⟩
  | out_inp φ ψ =>
    obtain ⟨a, b⟩ := abOut h₁; have c := abInp h₂; rw [b] at c; exact .inr ⟨ψ, φ, rfl, a, c⟩
private theorem rpI {m Ax h} (hP : HasRuleP Ax) (Γ : Sequent P) (φ)
    (d : CalcExtDeriv m Ax h ⟨{.form φ}, .none⟩) :
    CalcExtDeriv m Ax (h + 1) (Γ.addInpBlock (.inp φ)) := .rulep hP (.mkInp φ) (.inp Γ (.inp φ)) d
private theorem rpO {m Ax h} (hP : HasRuleP Ax) (Λ : InputContext P) (φ)
    (d : CalcExtDeriv m Ax h ⟨0, .form φ⟩) : CalcExtDeriv m Ax (h + 1) ⟨Λ, .block φ⟩ :=
  .rulep hP (.mkOut φ) (.out Λ φ) d
private theorem rdII {m Ax h} (hD : .D ∈ Ax) (Γ : Sequent P) (φ ψ)
    (d : CalcExtDeriv m Ax h ⟨{.form φ, .form ψ}, .none⟩) :
    CalcExtDeriv m Ax (h + 1) ((Γ.addInpBlock (.inp φ)).addInpBlock (.inp ψ)) :=
  .ruled hD (.mkInp φ) (.mkInp ψ) (.inp Γ (.inp φ)) (.inp _ (.inp ψ)) (.inp_inp φ ψ) d
private theorem rdIO {m Ax h} (hD : .D ∈ Ax) (Λ : InputContext P) (φ ψ)
    (d : CalcExtDeriv m Ax h ⟨{.form φ}, .form ψ⟩) :
    CalcExtDeriv m Ax (h + 1) ⟨(.block (.inp φ)) ::ₘ Λ, .block ψ⟩ :=
  .ruled hD (.mkInp φ) (.mkOut ψ) (.inp ⟨Λ, .none⟩ (.inp φ)) (.out _ ψ) (.inp_out φ ψ) d

end ExtCalculus

/-! ### Example 4.2: Derivations of Extension Axioms -/

section Example42
variable {P : Type u}

/-- Example 4.2: derivation of $\mathsf{N}^\circ$ when $\mathsf{N} \in \mathrm{Ax}$. -/
theorem cimExtProves_axN {Ax : Set ExtAxiom} (hN : .N ∈ Ax) :
    CIMExtProves Ax (Sequent.ofOutForm (axN : Formula P)) := axN_def ▸ ⟨_, .rulen hN
  (Γ := Sequent.ofOutForm Formula.top.box)
  (.wbox 0 .empty ((calcProves_top (P := P) .cim).toCalcExtProves Ax).choose_spec)⟩
/-- Example 4.2: derivation of $\mathsf{P}^\circ$ when $\mathsf{P} \in \mathrm{Ax}$. -/
theorem cimExtProves_axP {Ax : Set ExtAxiom} (hP : .P ∈ Ax) :
    CIMExtProves Ax (Sequent.ofOutForm (axP : Formula P)) := axP_def ▸ ⟨_, .wdiam
  (rpO (Or.inl hP) 0 .top ((calcProves_top (P := P) .cim).toCalcExtProves Ax).choose_spec)⟩
/-- Example 4.2: derivation of $\mathsf{D}^\circ$ when $\mathsf{D} \in \mathrm{Ax}$. -/
theorem cimExtProves_axD {Ax : Set ExtAxiom} (hD : .D ∈ Ax) (φ : Formula P) :
    CIMExtProves Ax (Sequent.ofOutForm (axD φ)) := axD_def φ ▸ ⟨_, .wimp (.bbox
  (Γ := ⟨0, .form φ.diam⟩) (.wdiam
    (rdIO hD 0 φ φ ((cimProves_gen_ax 0 φ).toCalcExtProves Ax).choose_spec)))⟩
/-- Example 4.2: derivation of $(\mathsf{T}_\Box)^\circ$ when $\mathsf{T} \in \mathrm{Ax}$. -/
theorem cimExtProves_axTBox {Ax : Set ExtAxiom} (hT : .T ∈ Ax) (φ : Formula P) :
    CIMExtProves Ax (Sequent.ofOutForm (axTBox φ)) := axTBox_def φ ▸ ⟨_, .wimp (.bbox
  (Γ := ⟨0, .form φ⟩) (.rulet_inp hT ⟨0, .form φ⟩ φ
    ((cimProves_gen_ax {.block (.inp φ)} φ).toCalcExtProves Ax).choose_spec))⟩
/-- Example 4.2: derivation of $(\mathsf{T}_\Diamond)^\circ$ when $\mathsf{T} \in \mathrm{Ax}$. -/
theorem cimExtProves_axTDiam {Ax : Set ExtAxiom} (hT : .T ∈ Ax) (φ : Formula P) :
    CIMExtProves Ax (Sequent.ofOutForm (axTDiam φ)) := axTDiam_def φ ▸ ⟨_, .wimp (.wdiam
  (.rulet_out hT {.form φ} φ (cCast ((cimProves_gen_ax {.block .empty} φ).toCalcExtProves
    Ax).choose_spec (Multiset.cons_swap _ _ 0) rfl)))⟩
/-- Example 4.2: derivation of $\mathsf{T}^\circ$ when $\mathsf{T} \in \mathrm{Ax}$. -/
theorem cimExtProves_axT {Ax : Set ExtAxiom} (hT : .T ∈ Ax) (φ : Formula P) :
    CIMExtProves Ax (Sequent.ofOutForm (axT φ)) := axT_def φ ▸
  ⟨_, .wland (cimExtProves_axTBox hT φ).choose_spec (cimExtProves_axTDiam hT φ).choose_spec⟩

end Example42

/-! ### Theorem 4.4: Soundness of $\mathcal{C}_{\mathsf{IM}\oplus\mathrm{Ax}}$ -/

section ExtSoundness
variable {P : Type u}
open HilbertProv

private theorem fCons {E : Set (Formula P)} (x : InputElem P) (Λ : InputContext P) :
    HilbertProv E ((Sequent.inputsFint (x ::ₘ Λ)).imp (x.fint.and (Sequent.inputsFint Λ))) :=
  Sequent.inputsFint_def _ ▸ Sequent.inputsFint_def Λ ▸ Multiset.map_cons InputElem.fint x Λ ▸
    multisetBigAnd_cons_mp x.fint _
private theorem fConsR {E : Set (Formula P)} (x : InputElem P) (Λ : InputContext P) :
    HilbertProv E ((x.fint.and (Sequent.inputsFint Λ)).imp (Sequent.inputsFint (x ::ₘ Λ))) := by
  rw [Sequent.inputsFint_def, Sequent.inputsFint_def, Multiset.map_cons]
  exact multisetBigAnd_cons_mpr x.fint _
private theorem fOfC {E : Set (Formula P)} {x : InputElem P} {Λ : InputContext P} {π}
    (h : HilbertProv E ((x.fint.and (Sequent.inputsFint Λ)).imp π)) :
    HilbertProv E ((Sequent.inputsFint (x ::ₘ Λ)).imp π) := (fCons x Λ).imp_trans h
private theorem cOfF {E : Set (Formula P)} {x : InputElem P} {Λ : InputContext P} {π}
    (h : HilbertProv E ((Sequent.inputsFint (x ::ₘ Λ)).imp π)) :
    HilbertProv E ((x.fint.and (Sequent.inputsFint Λ)).imp π) := (fConsR x Λ).imp_trans h
private theorem sElimL {E : Set (Formula P)} {x : InputElem P} {Λ : InputContext P} {π}
    (h : HilbertProv E (x.fint.imp π)) : HilbertProv E ((Sequent.inputsFint (x ::ₘ Λ)).imp π) :=
  fOfC ((axAndElimL _ _).imp_trans h)
private theorem sMp {E : Set (Formula P)} {A φ ψ C : Formula P}
    (h1 : HilbertProv E (A.imp (φ.imp ψ))) (h2 : HilbertProv E (A.imp φ))
    (h3 : HilbertProv E (A.imp (ψ.imp C))) : HilbertProv E (A.imp C) :=
  ((axS_ipl A ψ C).mp h3).mp (((axS_ipl A φ ψ).mp h1).mp h2)
private theorem impOf1 {E : Set (Formula P)} {φ ψ : Formula P}
    (h : HilbertProv E (Sequent.fint ⟨{.form φ}, .form ψ⟩)) : HilbertProv E (φ.imp ψ) :=
  (and_intro_imp (imp_refl φ) (imp_top φ)).imp_trans <| by
    rw [Sequent.fint_def, OutputPart.fint_form] at h
    simpa only [Sequent.inputsFint_zero, InputElem.fint_form] using cOfF (x := .form φ) (Λ := 0) h
private theorem impOf2 {E : Set (Formula P)} {φ ψ : Formula P}
    (h : HilbertProv E (Sequent.fint ⟨{.form φ, .form ψ}, .none⟩)) :
    HilbertProv E ((φ.and ψ).imp .bot) := by
  rw [Sequent.fint_def, OutputPart.fint_none] at h
  exact (and_imp_and (imp_refl φ) ((and_intro_imp (imp_refl ψ) (imp_top ψ)).imp_trans <| by
    simpa [Sequent.inputsFint_zero] using fConsR (.form ψ) 0)).imp_trans
    (cOfF (x := .form φ) (Λ := {.form ψ}) h)
private theorem fBlkBot {E : Set (Formula P)} (Γ : Sequent P) (B : InputBlock P) {χ}
    (h : HilbertProv E ((χ.and B.fint).imp .bot)) :
    HilbertProv E (Sequent.fint ((Γ.addInpBlock B).addInpForm χ)) :=
  Sequent.fint_def _ ▸ fOfC (((and_imp_and (imp_refl χ) (fCons (.block B) Γ.inputs)).imp_trans
    (and_assoc_mpr χ B.fint (Sequent.inputsFint Γ.inputs))).imp_trans
      ((axAndElimL _ _).imp_trans (h.imp_trans (axEfq _))))
private theorem provAxP {Ax : Set ExtAxiom} (hP : HasRuleP Ax) :
    HilbertProv (imExtAxioms Ax) (Formula.top.diam : Formula P) := axP_def ▸ hP.elim
  (fun h ↦ .ax (extAxiomSet_subset_imExtAxioms Ax ((axP_mem_extAxiomSet_iff (P := P)).mpr h)))
  (fun h ↦ (imExtProves_def Ax _).mp (imExtProves_mono (Set.singleton_subset_iff.mpr h)
    im_d_proves_p))
private theorem eextAx {Ax : Set ExtAxiom} {a : ExtAxiom} (ha : a ∈ Ax) {χ : Formula P}
    (hm : χ ∈ extAxiomInstances a) : HilbertProv (imExtAxioms Ax) χ :=
  .ax (extAxiomSet_subset_imExtAxioms Ax (mem_extAxiomSet_iff.mpr ⟨a, ha, hm⟩))

/-- Theorem 4.4: every derivation in `CIMExtDeriv Ax h Γ` yields a
Hilbert derivation of `Γ.fint` in `IMExtProves Ax`. -/
theorem cimExtDeriv_sound (Ax : Set ExtAxiom) {h : ℕ} {Γ : Sequent P}
    (hd : CIMExtDeriv Ax h Γ) : IMExtProves Ax Γ.fint := by
  rw [imExtProves_def]; let E : Set (Formula P) := imExtAxioms Ax
  have hwm : (wmAxioms : Set (Formula P)) ⊆ E :=
    wmAxioms_subset_imAxioms.trans (imAxioms_subset_imExtAxioms Ax)
  have eT (hT : .T ∈ Ax) (φ : Formula P) : HilbertProv E ((φ.box.imp φ).and (φ.imp φ.diam)) :=
    axTBox_def φ ▸ axTDiam_def φ ▸ axT_def φ ▸ eextAx hT (extAxiomInstances_T.symm ▸ ⟨φ, rfl⟩)
  let outF {Λ : InputContext P} {φ : Formula P} (h : HilbertProv E (Sequent.fint ⟨Λ, .form φ⟩)) :=
    Sequent.fint_def ⟨Λ, .form φ⟩ ▸ OutputPart.fint_form φ ▸ h
  let mkF {Λ : InputContext P} {φ : Formula P} (h : HilbertProv E ((Sequent.inputsFint Λ).imp φ)) :=
    (Sequent.fint_def ⟨Λ, .form φ⟩).symm ▸ (OutputPart.fint_form φ).symm ▸ h
  let mkB {Λ : InputContext P} {φ : Formula P} (h : HilbertProv E ((Sequent.inputsFint Λ).imp
    φ.diam)) := (Sequent.fint_def ⟨Λ, .block φ⟩).symm ▸ (OutputPart.fint_block φ).symm ▸ h
  induction hd with
  | bbot _ => exact Sequent.fint_def _ ▸ sElimL (axEfq _)
  | id _ _ => exact mkF (sElimL (imp_refl _))
  | @bland _ Γ φ ψ _ ih =>
    rw [Sequent.fint_def, Sequent.addInpForm_inputs, Sequent.addInpForm_output] at ih ⊢
    rw [Sequent.addInpForm_inputs, Sequent.addInpForm_output] at ih
    exact fOfC ((and_imp_and (and_comm φ ψ) (imp_refl _)).imp_trans ((and_assoc_mp _ _ _).imp_trans
      ((and_imp_and (imp_refl _) (fConsR (.form φ) Γ.inputs)).imp_trans (cOfF ih))))
  | wland _ _ a b => exact mkF (and_intro_imp (outF a) (outF b))
  | blor _ _ a b =>
    rw [Sequent.fint_def, Sequent.addInpForm_inputs, Sequent.addInpForm_output] at a b ⊢
    exact fOfC (uncurry (((axOrElim _ _ _).mp (curry (cOfF a))).mp (curry (cOfF b))))
  | wlorL _ a => exact mkF ((outF a).imp_trans (axOrIntroL _ _))
  | wlorR _ a => exact mkF ((outF a).imp_trans (axOrIntroR _ _))
  | @bimp _ _ Γ φ ψ _ _ a b =>
    have ha := outF a; rw [Sequent.ctxOp_cim] at ha
    rw [Sequent.fint_def, Sequent.addInpForm_inputs, Sequent.addInpForm_output] at b ⊢
    have hψ := imp_swap (curry (cOfF b))
    rcases Γ with ⟨Λ, _ | χ | χ⟩ <;>
      try exact fOfC (sMp (axAndElimL _ _) (cOfF ha) ((axAndElimR _ _).imp_trans hψ))
    rw [Sequent.prune_mk_block] at ha; rw [OutputPart.fint_block] at hψ ⊢
    exact fOfC ((curry (sMp ((axAndElimL _ _).imp_trans (axAndElimL _ _))
      (((and_assoc_mp _ _ _).imp_trans (and_imp_and (imp_refl _) ((and_comm _ _).imp_trans
        (fConsR (.block .empty) Λ)))).imp_trans (cOfF ha))
      ((axAndElimL _ _).imp_trans ((axAndElimR _ _).imp_trans hψ)))).imp_trans
      (axIDiam_def χ ▸ .ax (imAxioms_subset_imExtAxioms Ax (axIDiam_mem_imAxioms χ))))
  | wimp _ a => exact mkF (imp_swap (curry (cOfF (outF a))))
  | bbox _ a | wdiam _ a => simpa [Sequent.fint_def, Sequent.inputsFint_def] using a
  | @wbox _ _ B _ _ a =>
    refine mkF (sElimL (?_ : HilbertProv E (B.fint.imp _)))
    cases B with
    | empty => exact monBox (by simpa [Sequent.inputsFint_zero] using outF a)
    | inp ψ => exact monBox (impOf1 a)
  | @bdiam _ Γ _ φ _ hAdd _ a =>
    have hbd {B : InputBlock P} {α : Formula P} (hB : B.fint = α.box)
        (hb : HilbertProv E ((φ.and α).imp .bot)) :=
      fBlkBot Γ B (hB ▸ (and_comm _ _).imp_trans (str hwm ((and_comm _ _).imp_trans hb)))
    cases hAdd with
    | inp _ B => cases B with
      | empty =>
        rw [InputBlock.toBlock_empty, Block.innerSequent_empty, Sequent.fint_def,
          Sequent.addInpForm_inputs, Sequent.addInpForm_output, OutputPart.fint_none] at a
        exact hbd InputBlock.fint_empty (Sequent.inputsFint_zero ▸ cOfF a)
      | inp ψ =>
        rw [InputBlock.toBlock_inp, Block.innerSequent_inp, Sequent.fint_def,
          Sequent.addInpForm_inputs, Sequent.addInpForm_output] at a
        exact hbd (InputBlock.fint_inp ψ) (impOf2 ((Sequent.fint_def _).symm ▸ a))
    | out _ _ => exact mkB (sElimL (monDiam (impOf1 (by simpa [Sequent.fint_def] using a))))
  | @rulen hN _ Γ _ a =>
    rw [Sequent.fint_def] at a ⊢
    have eN : HilbertProv E (Formula.top.box : Formula P) :=
      axN_def ▸ eextAx hN (extAxiomInstances_N.symm ▸ rfl)
    exact (and_intro_imp ((axK_ipl _ _).mp eN) (imp_refl _)).imp_trans (by simpa using cOfF a)
  | @rulep hP _ Γ Ω mf hAdd _ a =>
    rcases abMk hAdd with ⟨φ, rfl, rfl⟩ | ⟨φ, rfl, _, rfl⟩
    · exact Sequent.fint_def _ ▸ sElimL (efq_imp ((monBox (impOf1 (by
        simpa [Sequent.fint_def] using a))).imp_trans
        ((imp_swap (curry (str hwm (axAndElimL Formula.bot Formula.top)))).mp (provAxP hP))))
    · rw [Sequent.ofMarked_out, Sequent.fint_def, Sequent.inputsFint_zero,
        OutputPart.fint_form] at a
      exact mkB ((axK_ipl _ _).mp ((monDiam ((axK_ipl φ Formula.top).mp (of_top_imp a))).mp
        (provAxP hP)))
  | @ruled hD _ Γ Ω₁ Ω₂ mf₁ mf₂ S h₁ h₂ hPair _ a =>
    rcases rdElim h₁ h₂ hPair with ⟨φ, ψ, rfl, rfl, rfl, rfl⟩ | ⟨φ, ψ, rfl, _, rfl⟩
    · have hrd := rd (Set.union_subset hwm ((extAxiomSet_mono
        (Set.singleton_subset_iff.mpr hD)).trans (extAxiomSet_subset_imExtAxioms Ax))) (impOf2 a)
      exact Sequent.fint_def _ ▸ fOfC ((and_imp_and (imp_refl _) (fCons (.block (.inp φ))
        Γ.inputs)).imp_trans ((and_assoc_mpr _ _ _).imp_trans ((axAndElimL _ _).imp_trans
          (efq_imp ((and_comm _ _).imp_trans hrd)))))
    · have eD : HilbertProv E (φ.box.imp φ.diam) :=
        axD_def φ ▸ eextAx hD (extAxiomInstances_D.symm ▸ ⟨φ, rfl⟩)
      exact mkB (sElimL (eD.imp_trans (monDiam (impOf1 a))))
  | @rulet_inp hT _ Γ φ _ a =>
    rw [Sequent.fint_def] at a ⊢
    exact (and_intro_imp (((fCons (E := E) (.block (.inp φ)) Γ.inputs).imp_trans
      (axAndElimL _ _)).imp_trans (and_elimL (eT hT φ))) (imp_refl _)).imp_trans (cOfF a)
  | @rulet_out hT _ Λ φ _ a =>
    exact mkB (((imp_swap (curry (cOfF (outF a)))).imp_trans
      (imp_post (and_elimR (eT hT φ)))).imp_trans
      (axIDiam_def φ ▸ .ax (imAxioms_subset_imExtAxioms Ax (axIDiam_mem_imAxioms φ))))

/-- Theorem 4.4: soundness of
$\mathcal{C}_{\mathsf{IM}\oplus\mathrm{Ax}}$ with respect to $\mathsf{IM} \oplus \mathrm{Ax}$. -/
theorem cimExtProves_sound (Ax : Set ExtAxiom) {Γ : Sequent P} (h : CIMExtProves Ax Γ) :
    IMExtProves Ax Γ.fint := let ⟨_, hd⟩ := h; cimExtDeriv_sound Ax hd
/-- Soundness of $\mathcal{C}_{\mathsf{IM}\oplus\mathrm{Ax}}$ for output formulas
$\varphi^\circ$. -/
theorem cimExtProves_ofOutForm_sound (Ax : Set ExtAxiom) {φ : Formula P}
    (h : CIMExtProves Ax (Sequent.ofOutForm φ)) : IMExtProves Ax φ := by
  have hs := (imExtProves_def Ax _).mp (cimExtProves_sound Ax h)
  rw [Sequent.fint_def, Sequent.ofOutForm_inputs, Sequent.ofOutForm_output,
    Sequent.inputsFint_zero, OutputPart.fint_form] at hs
  exact (imExtProves_def Ax φ).mpr (of_top_imp hs)

end ExtSoundness

/-! ### Weakening (`bwk`, `wwk`) and Remark 4.3(2) -/

section ExtWeakeningAndRemark
variable {P : Type u}

private theorem ems_swap2 {α : Type*} (x a b : α) (s : Multiset α) :
    x ::ₘ a ::ₘ b ::ₘ s = a ::ₘ b ::ₘ x ::ₘ s := by simp only [← Multiset.singleton_add]; ac_rfl

/-- Exact-height admissibility of input weakening `bwk` in `CalcExtDeriv m Ax`. -/
theorem calcExtDeriv_bwk (m : CalcMode) (Ax : Set ExtAxiom) {h : ℕ} {Γ : Sequent P}
    (x : InputElem P) (hd : CalcExtDeriv m Ax h Γ) : CalcExtDeriv m Ax h (Γ.addInput x) := by
  let sw {k} {a b : InputElem P} {s} {out} (d : CalcExtDeriv m Ax k ⟨a ::ₘ b ::ₘ s, out⟩) :
      CalcExtDeriv m Ax k ⟨b ::ₘ a ::ₘ s, out⟩ := cCast d (Multiset.cons_swap a b s) rfl
  induction hd with
  | bbot Γ => exact sw (.bbot (Γ.addInput x)) | id Λ p => exact sw (.id (x ::ₘ Λ) p)
  | @bland _ Γ _ _ _ a => exact sw (.bland (Γ := Γ.addInput x) (cCast a (ems_swap2 _ _ _ _) rfl))
  | wland _ _ a b => exact .wland a b | wlorL _ a => exact .wlorL a | wlorR _ a => exact .wlorR a
  | wdiam _ a => exact .wdiam a | @wimp _ Λ _ _ _ a => exact .wimp (sw a)
  | @blor _ _ Γ _ _ _ _ a b => exact sw (.blor (Γ := Γ.addInput x) (sw a) (sw b))
  | @bimp _ _ Γ _ _ _ _ a b => exact sw (.bimp (Γ := Γ.addInput x) (cCast a (by
      rw [Sequent.addInput_inputs, Sequent.ctxOp_addInput, Sequent.addInput_inputs,
        Multiset.cons_swap]) rfl) (sw b))
  | @bbox _ Γ _ _ a => exact sw (.bbox (Γ := Γ.addInput x) (sw a))
  | @wbox _ Λ B _ hp => exact sw (.wbox (x ::ₘ Λ) B hp)
  | bdiam hA hp => exact sw (.bdiam (abIn hA x) hp) | @rulen hN _ Γ _ a => exact .rulen hN (sw a)
  | rulep hP mf hA hp => exact .rulep hP mf (abIn hA x) hp
  | ruled hD m₁ m₂ h₁ h₂ hP hp => exact .ruled hD m₁ m₂ (abIn h₁ x) (abIn h₂ x) hP hp
  | @rulet_inp hT _ Γ φ _ a =>
    exact sw (.rulet_inp hT (Γ.addInput x) φ (cCast a (ems_swap2 _ _ _ _) rfl))
  | @rulet_out hT _ Λ φ _ a => exact .rulet_out hT (x ::ₘ Λ) φ (sw a)

/-- Height-preserving admissibility of input weakening `bwk` in `CalcExtDerivLe m Ax`. -/
theorem calcExtDerivLe_bwk (m : CalcMode) (Ax : Set ExtAxiom) {h : ℕ} {Γ : Sequent P}
    (x : InputElem P) (hd : CalcExtDerivLe m Ax h Γ) : CalcExtDerivLe m Ax h (Γ.addInput x) :=
  let ⟨_, hh', d⟩ := hd; ⟨_, hh', calcExtDeriv_bwk m Ax x d⟩

/-- Exact-height admissibility of prepending an input context `Λ` in `CalcExtDeriv m Ax`. -/
theorem calcExtDeriv_prependInputs (m : CalcMode) (Ax : Set ExtAxiom) {h : ℕ} {Δ : Sequent P}
    (Λ : InputContext P) (hd : CalcExtDeriv m Ax h Δ) :
    CalcExtDeriv m Ax h (Δ.prependInputs Λ) := by
  induction Λ using Multiset.induction_on with
  | empty => simpa only [Sequent.prependInputs_zero] using hd
  | cons x Λ ih => exact cCast (calcExtDeriv_bwk m Ax x ih) (Multiset.cons_add _ _ _).symm rfl

/-- Height-preserving admissibility of prepending an input context `Λ` in `CalcExtDerivLe`. -/
theorem calcExtDerivLe_prependInputs (m : CalcMode) (Ax : Set ExtAxiom) {h : ℕ} {Δ : Sequent P}
    (Λ : InputContext P) (hd : CalcExtDerivLe m Ax h Δ) :
    CalcExtDerivLe m Ax h (Δ.prependInputs Λ) :=
  let ⟨_, hh', d⟩ := hd; ⟨_, hh', calcExtDeriv_prependInputs m Ax Λ d⟩

/-- Exact-height admissibility of output weakening `wwk` in `CalcExtDeriv m Ax`. -/
theorem calcExtDeriv_wwk (m : CalcMode) (Ax : Set ExtAxiom) {h : ℕ} {Λ : InputContext P}
    (out : OutputPart P) (hd : CalcExtDeriv m Ax h ⟨Λ, .none⟩) : CalcExtDeriv m Ax h ⟨Λ, out⟩ := by
  generalize hS : (⟨Λ, .none⟩ : Sequent P) = S at hd
  have hi : S.inputs = Λ := (congrArg Sequent.inputs hS).symm
  have ho : S.output = .none := (congrArg Sequent.output hS).symm
  clear hS; induction hd generalizing Λ with
  | bbot Γ => exact cCast (.bbot ⟨Γ.inputs, out⟩) hi rfl
  | id _ _ | wland _ _ | wlorL _ | wlorR _ | wimp _ | wbox _ _ _ | wdiam _ | rulet_out _ _ _ _ =>
    cases ho
  | @bland _ Γ _ _ _ a => exact cCast (.bland (Γ := ⟨Γ.inputs, out⟩) (a rfl ho)) hi rfl
  | @blor _ _ Γ _ _ _ _ a b =>
    exact cCast (.blor (Γ := ⟨Γ.inputs, out⟩) (a rfl ho) (b rfl ho)) hi rfl
  | @bimp h₁ _ Γ φ ψ hp₁ _ _ b =>
    rcases Γ with ⟨Λ', _ | θ | θ⟩ <;> [skip; cases ho; cases ho]
    have hp₁' : CalcExtDeriv m Ax h₁
        ⟨(.form (φ.imp ψ)) ::ₘ ((⟨Λ', out⟩ : Sequent P).ctxOp m).inputs, .form φ⟩ := by
      cases m with
      | cwm => exact hp₁
      | cim => cases out <;> [exact hp₁; exact hp₁;
          exact cCast (calcExtDeriv_bwk .cim Ax (.block .empty) hp₁) (Multiset.cons_swap _ _ _) rfl]
    exact cCast (.bimp (Γ := ⟨Λ', out⟩) hp₁' (b rfl rfl)) hi rfl
  | @bbox _ Γ _ _ a => exact cCast (.bbox (Γ := ⟨Γ.inputs, out⟩) (a rfl ho)) hi rfl
  | @bdiam _ Γ₀ _ _ _ hAdd hp _ =>
    cases hAdd with
    | inp _ B =>
      exact cCast (.bdiam (.inp ⟨Γ₀.inputs, out⟩ B) hp)
        (by simpa only [Sequent.addInpForm_inputs, Sequent.addInpBlock_inputs] using hi) rfl
    | out _ _ => cases ho
  | @rulen hN _ Γ _ a => exact cCast (.rulen hN (Γ := ⟨Γ.inputs, out⟩) (a rfl ho)) hi rfl
  | @rulep hP _ Γ _ mf hAdd hp _ =>
    rcases abMk hAdd with ⟨φ, rfl, rfl⟩ | ⟨_, rfl, _, rfl⟩
    · exact cCast (rpI hP ⟨Γ.inputs, out⟩ φ hp)
        (by simpa only [Sequent.addInpBlock_inputs] using hi) rfl
    · cases ho
  | @ruled hD _ Γ Ω₁ _ mf₁ mf₂ _ h₁ h₂ hPair hp _ =>
    rcases rdElim h₁ h₂ hPair with ⟨φ, ψ, rfl, rfl, rfl, rfl⟩ | ⟨_, _, rfl, _, rfl⟩
    · exact cCast (rdII hD ⟨Γ.inputs, out⟩ φ ψ hp)
        (by simpa only [Sequent.addInpBlock_inputs] using hi) rfl
    · cases ho
  | @rulet_inp hT _ Γ φ _ a => exact cCast (.rulet_inp hT ⟨Γ.inputs, out⟩ φ (a rfl ho)) hi rfl

/-- Height-preserving admissibility of output weakening `wwk` in `CalcExtDerivLe m Ax`. -/
theorem calcExtDerivLe_wwk (m : CalcMode) (Ax : Set ExtAxiom) {h : ℕ} {Λ : InputContext P}
    (out : OutputPart P) (hd : CalcExtDerivLe m Ax h ⟨Λ, .none⟩) :
    CalcExtDerivLe m Ax h ⟨Λ, out⟩ := let ⟨_, hh', d⟩ := hd; ⟨_, hh', calcExtDeriv_wwk m Ax out d⟩

private theorem modeXfer {m₁ m₂ : CalcMode} {Ax : Set ExtAxiom}
    (hb : ∀ (Γ : Sequent P) (φ ψ : Formula P),
      CalcExtProves m₂ Ax ⟨(.form (φ.imp ψ)) ::ₘ (Γ.ctxOp m₁).inputs, .form φ⟩ →
      CalcExtProves m₂ Ax ⟨(.form (φ.imp ψ)) ::ₘ (Γ.ctxOp m₂).inputs, .form φ⟩)
    {h : ℕ} {Γ : Sequent P} (hd : CalcExtDeriv m₁ Ax h Γ) : CalcExtProves m₂ Ax Γ := by
  induction hd with
  | bbot => exact ⟨_, .bbot _⟩ | id => exact ⟨_, .id _ _⟩
  | @bland _ Γ _ _ _ a => exact let ⟨_, d⟩ := a; ⟨_, .bland (Γ := Γ) d⟩
  | wland _ _ a b => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; ⟨_, .wland a b⟩
  | @blor _ _ Γ _ _ _ _ a b => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; ⟨_, .blor (Γ := Γ) a b⟩
  | wlorL _ a => exact let ⟨_, d⟩ := a; ⟨_, .wlorL d⟩
  | wlorR _ a => exact let ⟨_, d⟩ := a; ⟨_, .wlorR d⟩
  | @bimp _ _ Γ φ ψ _ _ a b =>
    exact let ⟨_, a⟩ := hb Γ φ ψ a; let ⟨_, b⟩ := b; ⟨_, .bimp (Γ := Γ) a b⟩
  | wimp _ a => exact let ⟨_, d⟩ := a; ⟨_, .wimp d⟩
  | wdiam _ a => exact let ⟨_, d⟩ := a; ⟨_, .wdiam d⟩
  | @bbox _ Γ _ _ a => exact let ⟨_, d⟩ := a; ⟨_, .bbox (Γ := Γ) d⟩
  | wbox Λ B _ a => exact let ⟨_, d⟩ := a; ⟨_, .wbox Λ B d⟩
  | bdiam hA _ a => exact let ⟨_, d⟩ := a; ⟨_, .bdiam hA d⟩
  | rulen hN' _ a => exact let ⟨_, d⟩ := a; ⟨_, .rulen hN' d⟩
  | rulep hP mf hA _ a => exact let ⟨_, d⟩ := a; ⟨_, .rulep hP mf hA d⟩
  | ruled hD x y h₁ h₂ hp _ a => exact let ⟨_, d⟩ := a; ⟨_, .ruled hD x y h₁ h₂ hp d⟩
  | rulet_inp hT Γ φ _ a => exact let ⟨_, d⟩ := a; ⟨_, .rulet_inp hT Γ φ d⟩
  | rulet_out hT Λ φ _ a => exact let ⟨_, d⟩ := a; ⟨_, .rulet_out hT Λ φ d⟩

/-- Remark 4.3(2): when $\mathsf{N} \in \mathrm{Ax}$, $\mathcal{C}_{\mathsf{IM}\oplus\mathrm{Ax}}$
and $\mathcal{C}_{\mathsf{WM}\oplus\mathrm{Ax}}$ derive the same sequents. -/
theorem cimExtProves_iff_cwmExtProves_of_N {Ax : Set ExtAxiom} (hN : .N ∈ Ax) (Γ : Sequent P) :
    CIMExtProves Ax Γ ↔ CWMExtProves Ax Γ := by
  refine ⟨fun ⟨_, hd⟩ ↦ modeXfer (fun Γ φ ψ ⟨_, d⟩ ↦ ?_) hd,
    fun ⟨_, hd⟩ ↦ modeXfer (fun Γ φ ψ ⟨_, d⟩ ↦ ?_) hd⟩ <;>
  · rcases Γ with ⟨Λ, _ | χ | χ⟩ <;> try exact ⟨_, d⟩
    first
    | exact ⟨_, .rulen hN (Γ := ⟨(.form (φ.imp ψ)) ::ₘ Λ, .form φ⟩)
        (cCast d (Multiset.cons_swap _ _ _) rfl)⟩
    | exact ⟨_, cCast (calcExtDeriv_bwk .cim Ax (.block .empty) d) (Multiset.cons_swap _ _ _) rfl⟩

end ExtWeakeningAndRemark

end Papers.arxiv_2606_31870

end
