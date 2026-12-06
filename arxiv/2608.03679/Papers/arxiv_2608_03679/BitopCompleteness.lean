module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, Filip Jankovec, "The
   pairwise Stone space of an S4 De Morgan algebra", arXiv:2608.03679,
   https://arxiv.org/abs/2608.03679. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03679.Representation
public import Papers.arxiv_2608_03679.AlgebraicCompleteness

/-!
# Bitopological Soundness and Completeness for $\mathrm{G}_{\mathrm{S4\text{-}FDE}}$

This module formalizes bitopological valuations, bitopological semantic entailment on
$\mathbf{PS4D}$-spaces, and the bitopological soundness and completeness theorem for the Gentzen
sequent calculus $\mathrm{G}_{\mathrm{S4\text{-}FDE}}$ from Joseph McDonald and Filip Jankovec,
*The pairwise Stone space of an S4 De Morgan algebra* (`arXiv:2608.03679v1`), proved under
standard Lean axioms strictly inside `namespace Papers.«arxiv-2608.03679»`:

- **Bitopological valuations**:
  - Countable variable carrier `CountableVar` (`ℕ`) alongside universe-polymorphic formula
    valuations `ps4dValuationExt` extending $v_X : \mathrm{Var} \to \mathcal{A}_0(X)$
    inductively across $\bot, \top, \wedge, \vee, \neg, \Diamond$ into the dual $\mathbf{S4}$
    De Morgan algebra `DualS4Algebra B g R hX`.
  - Agreement `ps4dValuationExt_eq_eval` with algebraic formula evaluation `S4Form.eval` and
    carrier-set equations matching $\emptyset$, $X$, $\cap$, $\cup$, $(-)^*$, and $\nabla_R$.
- **Bitopological semantic entailment**:
  - Finite-context intersection `ps4dCtxInter`, empty-context convention `ps4dCtxInter_empty`,
    duality bridge `ps4dCtxInter_eq_coe_inf`, and $(\tau_1, \delta_2)$-biclopenness
    `isBiclopen₁₂_ps4dCtxInter`.
  - Valuation-level entailment `PS4DEntailsAt`, space-level validity `ValidInPS4DSpace`, and
    class-wide validity `ValidInAllPS4DSpaces` across all $\mathbf{PS4D}$-spaces.
- **Bitopological soundness, completeness, and concrete non-derivability**:
  - Universe-polymorphic soundness `gsDeriv_sound_ps4d`, soundness and completeness equivalence
    `gsDeriv_iff_validInAllPS4DSpaces` (and countable specialization
    `gsDeriv_iff_validInAllPS4DSpaces_countable`), plus concrete bitopological countermodels for
    paraconsistent non-explosion `not_gsDeriv_explosion` and non-triviality of $\Diamond$
    `not_gsDeriv_diamond_elim`.

## Main declarations

- `Papers.«arxiv-2608.03679».CountableVar`, `ps4dValuationExt`, `ps4dValuationExt_eq_eval`:
  countable variable set and inductive bitopological valuation extension on
  $\mathbf{PS4D}$-spaces.
- `Papers.«arxiv-2608.03679».ps4dCtxInter`, `isBiclopen₁₂_ps4dCtxInter`, `PS4DEntailsAt`,
  `ValidInPS4DSpace`, `ValidInAllPS4DSpaces`: finite-premise bitopological entailment and
  validity.
- `Papers.«arxiv-2608.03679».gsDeriv_sound_ps4d`, `gsDeriv_iff_validInAllPS4DSpaces`,
  `gsDeriv_iff_validInAllPS4DSpaces_countable`: bitopological soundness and completeness of
  $\mathrm{G}_{\mathrm{S4\text{-}FDE}}$.
- `Papers.«arxiv-2608.03679».not_gsDeriv_explosion`, `not_gsDeriv_diamond_elim`: paraconsistent
  and modal non-derivability witnessed on dual $\mathbf{PS4D}$-spaces.

## Source correspondence

Formalizes Section 5.2, Definitions 5.6 and 5.7 (`main.tex:827-841`), the biclopenness
observation for finite premise intersections (`main.tex:842`), and Theorem 5.8
(`main.tex:844-849`), together with concrete paraconsistent (`main.tex:744`) and modal
non-derivability witnesses from Example 2.5 of `main.tex`
(`arXiv:2608.03679v1`).
-/

public section

universe u v

namespace Papers.arxiv_2608_03679

open BitopologicalSpace InvolutionLattice

/-! ### Bitopological valuations on $\mathbf{PS4D}$-spaces -/

/-- Countable set of propositional variables $\{x_i : i < \omega\}$, modeled by `ℕ`. -/
abbrev CountableVar : Type := ℕ

section BitopologicalValuations

variable {Var : Type*} {X : Type*} {B : BitopologicalSpace X} {g : X → X} {R : X → X → Prop}

/-- Inductive bitopological extension $\widehat{v_X} : \mathrm{S4Form}\,\mathrm{Var} \to
\mathcal{A}_0(X)$ of a variable assignment $v_X : \mathrm{Var} \to \mathcal{A}_0(X)$ into the
dual $\mathbf{S4}$ De Morgan algebra of $(\tau_1, \delta_2)$-biclopen sets of a
$\mathbf{PS4D}$-space. -/
@[expose] def ps4dValuationExt (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) : S4Form Var → DualS4Algebra B g R hX
  | .var x => vX x
  | .bot => ⊥
  | .top => ⊤
  | .conj φ ψ => ps4dValuationExt hX vX φ ⊓ ps4dValuationExt hX vX ψ
  | .disj φ ψ => ps4dValuationExt hX vX φ ⊔ ps4dValuationExt hX vX ψ
  | .neg φ => InvolutionLattice.inv (ps4dValuationExt hX vX φ)
  | .diamond φ => ModalDeMorganAlgebra.nabla (ps4dValuationExt hX vX φ)

/-- Evaluation of `ps4dValuationExt` on a propositional variable `.var x`. -/
@[simp, grind =]
theorem ps4dValuationExt_var (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) (x : Var) :
    ps4dValuationExt hX vX (.var x) = vX x := rfl

/-- Algebra-level equation for `ps4dValuationExt` on `.bot`. -/
theorem ps4dValuationExt_bot (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) :
    ps4dValuationExt hX vX .bot = ⊥ := rfl

/-- Algebra-level equation for `ps4dValuationExt` on `.top`. -/
theorem ps4dValuationExt_top (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) :
    ps4dValuationExt hX vX .top = ⊤ := rfl

/-- Algebra-level equation for `ps4dValuationExt` on `.conj φ ψ`. -/
theorem ps4dValuationExt_conj (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) (φ ψ : S4Form Var) :
    ps4dValuationExt hX vX (.conj φ ψ) =
      ps4dValuationExt hX vX φ ⊓ ps4dValuationExt hX vX ψ := rfl

/-- Algebra-level equation for `ps4dValuationExt` on `.disj φ ψ`. -/
theorem ps4dValuationExt_disj (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) (φ ψ : S4Form Var) :
    ps4dValuationExt hX vX (.disj φ ψ) =
      ps4dValuationExt hX vX φ ⊔ ps4dValuationExt hX vX ψ := rfl

/-- Algebra-level equation for `ps4dValuationExt` on `.neg φ`. -/
theorem ps4dValuationExt_neg (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) (φ : S4Form Var) :
    ps4dValuationExt hX vX (.neg φ) =
      InvolutionLattice.inv (ps4dValuationExt hX vX φ) := rfl

/-- Algebra-level equation for `ps4dValuationExt` on `.diamond φ`. -/
theorem ps4dValuationExt_diamond (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) (φ : S4Form Var) :
    ps4dValuationExt hX vX (.diamond φ) =
      ModalDeMorganAlgebra.nabla (ps4dValuationExt hX vX φ) := rfl

/-- The bitopological valuation extension `ps4dValuationExt hX vX` coincides with algebraic
formula evaluation `S4Form.eval vX` in `DualS4Algebra B g R hX`. -/
theorem ps4dValuationExt_eq_eval (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) :
    ps4dValuationExt hX vX = S4Form.eval vX := by
  funext φ
  induction φ with
  | var _ => rfl
  | bot => rfl
  | top => rfl
  | conj _ _ ih₁ ih₂ => simp [ps4dValuationExt_conj hX, ih₁, ih₂]
  | disj _ _ ih₁ ih₂ => simp [ps4dValuationExt_disj hX, ih₁, ih₂]
  | neg _ ih => simp [ps4dValuationExt_neg hX, ih]
  | diamond _ ih => simp [ps4dValuationExt_diamond hX, ih]

/-- Pointwise agreement between `ps4dValuationExt hX vX φ` and `S4Form.eval vX φ`. -/
theorem ps4dValuationExt_apply_eq_eval (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) (φ : S4Form Var) :
    ps4dValuationExt hX vX φ = S4Form.eval vX φ :=
  congrFun (ps4dValuationExt_eq_eval hX vX) φ

/-- Every bitopological valuation extension `ps4dValuationExt hX vX` is an algebraic formula
homomorphism (`IsS4Evaluation`). -/
theorem isS4Evaluation_ps4dValuationExt (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) :
    IsS4Evaluation (ps4dValuationExt hX vX) := by
  rw [ps4dValuationExt_eq_eval hX vX]
  exact S4Form.isS4Evaluation_eval vX

/-- Carrier-set equation $\widehat{v_X}(\bot) = \emptyset$. -/
@[simp, grind =]
theorem coe_ps4dValuationExt_bot (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) :
    ((ps4dValuationExt hX vX .bot : DualS4Algebra B g R hX) : Set X) = ∅ := rfl

/-- Carrier-set equation $\widehat{v_X}(\top) = X$. -/
@[simp, grind =]
theorem coe_ps4dValuationExt_top (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) :
    ((ps4dValuationExt hX vX .top : DualS4Algebra B g R hX) : Set X) = Set.univ := rfl

/-- Carrier-set equation
$\widehat{v_X}(\varphi \wedge \psi) = \widehat{v_X}(\varphi) \cap \widehat{v_X}(\psi)$. -/
@[simp, grind =]
theorem coe_ps4dValuationExt_conj (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) (φ ψ : S4Form Var) :
    ((ps4dValuationExt hX vX (.conj φ ψ) : DualS4Algebra B g R hX) : Set X) =
      (ps4dValuationExt hX vX φ : Set X) ∩ (ps4dValuationExt hX vX ψ : Set X) := rfl

/-- Carrier-set equation
$\widehat{v_X}(\varphi \vee \psi) = \widehat{v_X}(\varphi) \cup \widehat{v_X}(\psi)$. -/
@[simp, grind =]
theorem coe_ps4dValuationExt_disj (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) (φ ψ : S4Form Var) :
    ((ps4dValuationExt hX vX (.disj φ ψ) : DualS4Algebra B g R hX) : Set X) =
      (ps4dValuationExt hX vX φ : Set X) ∪ (ps4dValuationExt hX vX ψ : Set X) := rfl

/-- Carrier-set equation
$\widehat{v_X}(\neg \varphi) = \widehat{v_X}(\varphi)^* =
(g^{-1}[\widehat{v_X}(\varphi)])^c$. -/
@[simp, grind =]
theorem coe_ps4dValuationExt_neg (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) (φ : S4Form Var) :
    ((ps4dValuationExt hX vX (.neg φ) : DualS4Algebra B g R hX) : Set X) =
      (g ⁻¹' (ps4dValuationExt hX vX φ : Set X))ᶜ := rfl

/-- Carrier-set equation
$\widehat{v_X}(\Diamond \varphi) = \nabla_R \widehat{v_X}(\varphi) =
R[\widehat{v_X}(\varphi)]$. -/
@[simp, grind =]
theorem coe_ps4dValuationExt_diamond (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) (φ : S4Form Var) :
    ((ps4dValuationExt hX vX (.diamond φ) : DualS4Algebra B g R hX) : Set X) =
      relImage R (ps4dValuationExt hX vX φ : Set X) := rfl

/-- Every formula valuation $\widehat{v_X}(\varphi)$ is a $(\tau_1, \delta_2)$-biclopen subset
of $X$. -/
theorem isBiclopen₁₂_ps4dValuationExt (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) (φ : S4Form Var) :
    B.IsBiclopen₁₂ (ps4dValuationExt hX vX φ : Set X) :=
  (ps4dValuationExt hX vX φ).isBiclopen₁₂

end BitopologicalValuations

/-! ### Bitopological semantic entailment and validity -/

section BitopologicalEntailment

variable {Var : Type*} {X : Type*} {B : BitopologicalSpace X} {g : X → X} {R : X → X → Prop}

/-- Finite-context valuation intersection
$\bigcap_{\varphi \in \Gamma} \widehat{v_X}(\varphi) \subseteq X$ on a $\mathbf{PS4D}$-space
(equal to `Set.univ` when $\Gamma = \emptyset$). -/
@[expose] def ps4dCtxInter (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) (Γ : Finset (S4Form Var)) : Set X :=
  ⋂ φ ∈ Γ, (ps4dValuationExt hX vX φ : Set X)

/-- Definitional unfolding of `ps4dCtxInter`. -/
theorem ps4dCtxInter_def (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) (Γ : Finset (S4Form Var)) :
    ps4dCtxInter hX vX Γ = ⋂ φ ∈ Γ, (ps4dValuationExt hX vX φ : Set X) := rfl

/-- Pointwise membership characterization of `ps4dCtxInter`: a point lies in the context
intersection iff it lies in $\widehat{v_X}(\varphi)$ for every $\varphi \in \Gamma$. -/
@[simp, grind =]
theorem mem_ps4dCtxInter_iff {hX : PS4DSpace B g R}
    {vX : Var → DualS4Algebra B g R hX} {Γ : Finset (S4Form Var)} {x : X} :
    x ∈ ps4dCtxInter hX vX Γ ↔ ∀ φ ∈ Γ, x ∈ ps4dValuationExt hX vX φ := by
  simp [ps4dCtxInter_def]

/-- Empty-context convention: $\bigcap_{\varphi \in \emptyset} \widehat{v_X}(\varphi) = X$. -/
@[simp, grind =]
theorem ps4dCtxInter_empty (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) :
    ps4dCtxInter hX vX ∅ = Set.univ := by
  ext x; simp [ps4dCtxInter_def hX]

/-- Singleton-context intersection reduces to the valuation set of its single formula. -/
@[simp, grind =]
theorem ps4dCtxInter_singleton (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) (φ : S4Form Var) :
    ps4dCtxInter hX vX {φ} = (ps4dValuationExt hX vX φ : Set X) := by
  ext x; simp [ps4dCtxInter_def hX]

/-- Context insertion splits off a binary intersection with $\widehat{v_X}(\varphi)$. -/
@[simp, grind =]
theorem ps4dCtxInter_ctxInsert (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) (φ : S4Form Var) (Γ : Finset (S4Form Var)) :
    ps4dCtxInter hX vX (ctxInsert φ Γ) =
      (ps4dValuationExt hX vX φ : Set X) ∩ ps4dCtxInter hX vX Γ := by
  ext x; simp [ps4dCtxInter_def hX]

/-- The set-theoretic intersection `ps4dCtxInter hX vX Γ` coincides with the carrier set of the
finite infimum `Γ.inf (ps4dValuationExt hX vX)` in `DualS4Algebra B g R hX`. -/
theorem ps4dCtxInter_eq_coe_inf (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) (Γ : Finset (S4Form Var)) :
    ps4dCtxInter hX vX Γ =
      ((Γ.inf (ps4dValuationExt hX vX) : DualS4Algebra B g R hX) : Set X) := by
  classical
  induction Γ using Finset.cons_induction with
  | empty => simp [ps4dCtxInter_empty hX vX]
  | cons φ Δ hφ ih =>
    ext x
    rw [Finset.inf_cons, DualS4Algebra.coe_inf, Set.mem_inter_iff, ← ih]
    simp [forall_eq_or_imp]

/-- Because $\Gamma$ is finite, the context intersection
$\bigcap_{\varphi \in \Gamma} \widehat{v_X}(\varphi)$ is $(\tau_1, \delta_2)$-biclopen in
$X$. -/
theorem isBiclopen₁₂_ps4dCtxInter (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) (Γ : Finset (S4Form Var)) :
    B.IsBiclopen₁₂ (ps4dCtxInter hX vX Γ) := by
  rw [ps4dCtxInter_eq_coe_inf]
  exact (Γ.inf (ps4dValuationExt hX vX)).isBiclopen₁₂

/-- Bitopological semantic entailment $\Gamma \models_{X, v_X} \psi$ at a valuation $v_X$ on a
$\mathbf{PS4D}$-space $X$, defined by
$\bigcap_{\varphi \in \Gamma} \widehat{v_X}(\varphi) \subseteq \widehat{v_X}(\psi)$. -/
@[expose] def PS4DEntailsAt (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) (Γ : Finset (S4Form Var)) (ψ : S4Form Var) : Prop :=
  ps4dCtxInter hX vX Γ ⊆ (ps4dValuationExt hX vX ψ : Set X)

/-- Definitional unfolding of `PS4DEntailsAt`. -/
theorem ps4dEntailsAt_def (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) (Γ : Finset (S4Form Var)) (ψ : S4Form Var) :
    PS4DEntailsAt hX vX Γ ψ ↔
      ps4dCtxInter hX vX Γ ⊆ (ps4dValuationExt hX vX ψ : Set X) := by rfl

/-- Empty-antecedent entailment at $v_X$ holds iff $\widehat{v_X}(\psi) = X$. -/
@[simp, grind =]
theorem ps4dEntailsAt_empty_iff (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) (ψ : S4Form Var) :
    PS4DEntailsAt hX vX ∅ ψ ↔
      (ps4dValuationExt hX vX ψ : Set X) = Set.univ := by
  simp [ps4dEntailsAt_def hX, Set.univ_subset_iff]

/-- Singleton-antecedent entailment at $v_X$ reduces to subset inclusion
$\widehat{v_X}(\varphi) \subseteq \widehat{v_X}(\psi)$. -/
@[simp, grind =]
theorem ps4dEntailsAt_singleton_iff (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) (φ ψ : S4Form Var) :
    PS4DEntailsAt hX vX {φ} ψ ↔
      (ps4dValuationExt hX vX φ : Set X) ⊆ (ps4dValuationExt hX vX ψ : Set X) := by
  simp [ps4dEntailsAt_def hX]

/-- Bitopological entailment at $v_X$ is equivalent to the algebraic order inequality
`Γ.inf (S4Form.eval vX) ≤ S4Form.eval vX ψ` in `DualS4Algebra B g R hX`. -/
theorem ps4dEntailsAt_iff_le (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) (Γ : Finset (S4Form Var)) (ψ : S4Form Var) :
    PS4DEntailsAt hX vX Γ ψ ↔ Γ.inf (S4Form.eval vX) ≤ S4Form.eval vX ψ := by
  rw [ps4dEntailsAt_def hX, ps4dCtxInter_eq_coe_inf hX, SetLike.coe_subset_coe,
    ps4dValuationExt_eq_eval hX]

/-- Sequent validity on a fixed $\mathbf{PS4D}$-space $X$ across all bitopological valuations
$v_X : \mathrm{Var} \to \mathcal{A}_0(X)$. -/
@[expose] def ValidInPS4DSpace (hX : PS4DSpace B g R)
    (Γ : Finset (S4Form Var)) (ψ : S4Form Var) : Prop :=
  ∀ vX : Var → DualS4Algebra B g R hX, PS4DEntailsAt hX vX Γ ψ

/-- Definitional unfolding of `ValidInPS4DSpace`. -/
theorem validInPS4DSpace_def (hX : PS4DSpace B g R)
    (Γ : Finset (S4Form Var)) (ψ : S4Form Var) :
    ValidInPS4DSpace hX Γ ψ ↔
      ∀ vX : Var → DualS4Algebra B g R hX, PS4DEntailsAt hX vX Γ ψ := by rfl

/-- Validity on a $\mathbf{PS4D}$-space $X$ coincides with algebraic validity in its dual
$\mathbf{S4}$ De Morgan algebra `DualS4Algebra B g R hX`. -/
theorem validInPS4DSpace_iff_validInAlgebra (hX : PS4DSpace B g R)
    (Γ : Finset (S4Form Var)) (ψ : S4Form Var) :
    ValidInPS4DSpace hX Γ ψ ↔ ValidInAlgebra (DualS4Algebra B g R hX) Γ ψ :=
  forall_congr' fun vX ↦ ps4dEntailsAt_iff_le hX vX Γ ψ

/-- Every $\mathbf{S4}$ De Morgan algebra $A$ validates the exact same sequents as its dual
prime filter $\mathbf{PS4D}$-space `spectrum_isPS4DSpace A`. -/
theorem validInSpectrumPS4DSpace_iff_validInAlgebra (A : Type*) [S4DeMorganAlgebra A]
    (Γ : Finset (S4Form Var)) (ψ : S4Form Var) :
    ValidInPS4DSpace (spectrum_isPS4DSpace A) Γ ψ ↔ ValidInAlgebra A Γ ψ := by
  rw [validInPS4DSpace_iff_validInAlgebra, ← (s4RepresentationEquiv A).validInAlgebra_iff]

end BitopologicalEntailment

/-- Class-wide bitopological validity of a finite-premise sequent $\Gamma \vdash \psi$ across
all $\mathbf{PS4D}$-spaces in `Type u` and all bitopological valuations into their dual biclopen
algebras. -/
@[expose] def ValidInAllPS4DSpaces {Var : Type u}
    (Γ : Finset (S4Form Var)) (ψ : S4Form Var) : Prop :=
  ∀ (X : Type u) (B : BitopologicalSpace X) (g : X → X) (R : X → X → Prop)
    (hX : PS4DSpace B g R) (vX : Var → DualS4Algebra B g R hX),
    PS4DEntailsAt hX vX Γ ψ

/-- Definitional unfolding of `ValidInAllPS4DSpaces`. -/
theorem validInAllPS4DSpaces_def {Var : Type u}
    (Γ : Finset (S4Form Var)) (ψ : S4Form Var) :
    ValidInAllPS4DSpaces Γ ψ ↔
      ∀ (X : Type u) (B : BitopologicalSpace X) (g : X → X) (R : X → X → Prop)
        (hX : PS4DSpace B g R) (vX : Var → DualS4Algebra B g R hX),
        PS4DEntailsAt hX vX Γ ψ := by rfl

/-- Characterization of `ValidInAllPS4DSpaces` in terms of space-level `ValidInPS4DSpace`. -/
theorem validInAllPS4DSpaces_iff_forall_validInPS4DSpace {Var : Type u}
    (Γ : Finset (S4Form Var)) (ψ : S4Form Var) :
    ValidInAllPS4DSpaces Γ ψ ↔
      ∀ (X : Type u) (B : BitopologicalSpace X) (g : X → X) (R : X → X → Prop)
        (hX : PS4DSpace B g R), ValidInPS4DSpace hX Γ ψ := by rfl

/-! ### Bitopological soundness and completeness -/

/-- Equivalence between bitopological validity across all $\mathbf{PS4D}$-spaces and algebraic
validity across all $\mathbf{S4}$ De Morgan algebras, via dual biclopen algebras and the
bitopological representation isomorphism `s4RepresentationEquiv`. -/
theorem validInAllPS4DSpaces_iff_validInAllS4 {Var : Type u}
    (Γ : Finset (S4Form Var)) (ψ : S4Form Var) :
    ValidInAllPS4DSpaces Γ ψ ↔ ValidInAllS4 Γ ψ := by
  constructor
  · intro h A _
    rw [← validInSpectrumPS4DSpace_iff_validInAlgebra A]
    exact fun vX ↦ h (Spectrum A) (spectrumBitop A) spectrumInv spectrumRel
      (spectrum_isPS4DSpace A) vX
  · intro h X B g R hX vX
    exact (ps4dEntailsAt_iff_le hX vX Γ ψ).mpr (h (DualS4Algebra B g R hX) vX)

/-- Universe-polymorphic bitopological soundness of $\mathrm{G}_{\mathrm{S4\text{-}FDE}}$: every
derivable sequent `GSDeriv Γ ψ` holds under every valuation on every $\mathbf{PS4D}$-space
(across arbitrary universes `u` and `v`). -/
theorem gsDeriv_sound_ps4d {Var : Type u} {X : Type v} {B : BitopologicalSpace X}
    {g : X → X} {R : X → X → Prop} (hX : PS4DSpace B g R)
    (vX : Var → DualS4Algebra B g R hX) {Γ : Finset (S4Form Var)} {ψ : S4Form Var}
    (h : GSDeriv Γ ψ) : PS4DEntailsAt hX vX Γ ψ :=
  (ps4dEntailsAt_iff_le hX vX Γ ψ).mpr (gsDeriv_sound h vX)

/-- Bitopological soundness and completeness of $\mathrm{G}_{\mathrm{S4\text{-}FDE}}$: a
finite-premise sequent $\Gamma \vdash \psi$ is derivable in `GSDeriv` if and only if it is valid
with respect to the class of all $\mathbf{PS4D}$-spaces. -/
theorem gsDeriv_iff_validInAllPS4DSpaces {Var : Type u}
    (Γ : Finset (S4Form Var)) (ψ : S4Form Var) :
    GSDeriv Γ ψ ↔ ValidInAllPS4DSpaces Γ ψ := by
  constructor
  · intro h X B g R hX vX
    exact gsDeriv_sound_ps4d hX vX h
  · intro h
    exact (gsDeriv_iff_validInAllS4 Γ ψ).mpr ((validInAllPS4DSpaces_iff_validInAllS4 Γ ψ).mp h)

/-- Bitopological soundness and completeness of $\mathrm{G}_{\mathrm{S4\text{-}FDE}}$ over the
countable variable set `CountableVar` (`ℕ`). -/
theorem gsDeriv_iff_validInAllPS4DSpaces_countable
    (Γ : Finset (S4Form CountableVar)) (ψ : S4Form CountableVar) :
    GSDeriv Γ ψ ↔ ValidInAllPS4DSpaces Γ ψ :=
  gsDeriv_iff_validInAllPS4DSpaces Γ ψ

/-! ### Concrete paraconsistent and modal non-derivability via dual $\mathbf{PS4D}$-spaces -/

/-- Paraconsistent non-explosion in $\mathrm{G}_{\mathrm{S4\text{-}FDE}}$: a contradiction
$x_0 \wedge \neg x_0$ does not derive an unrelated variable $x_1$, witnessed via
`gsDeriv_iff_validInAllPS4DSpaces` on the $\mathbf{PS4D}$-space dual to $\mathrm{DM}_4$
(`DeMorganDiamond`) with discrete $\nabla = \mathrm{id}$, assigning $x_0 \mapsto \mathrm{left}$
and $x_1 \mapsto \bot$. -/
theorem not_gsDeriv_explosion :
    ¬ GSDeriv {S4Form.conj (.var (0 : CountableVar)) (.neg (.var 0))} (.var 1) := by
  intro h
  let _ : S4DeMorganAlgebra DeMorganDiamond :=
    DeMorganAlgebra.toTrivialS4DeMorganAlgebra DeMorganDiamond
  let hX := spectrum_isPS4DSpace DeMorganDiamond
  let v : CountableVar → DeMorganDiamond := fun n ↦ if n = 0 then DM4.left else ⊥
  let vX : CountableVar →
      DualS4Algebra (spectrumBitop DeMorganDiamond) spectrumInv spectrumRel hX :=
    s4RepresentationEquiv DeMorganDiamond ∘ v
  have hent :
      PS4DEntailsAt hX vX {S4Form.conj (.var (0 : CountableVar)) (.neg (.var 0))} (.var 1) :=
    (gsDeriv_iff_validInAllPS4DSpaces _ _).mp h
      (Spectrum DeMorganDiamond) (spectrumBitop DeMorganDiamond) spectrumInv spectrumRel hX vX
  have hle := (ps4dEntailsAt_iff_le hX vX _ _).mp hent
  rw [← S4DeMorganHomClass.map_finset_inf_eval (s4RepresentationEquiv DeMorganDiamond) v,
    ← S4DeMorganHomClass.map_eval (s4RepresentationEquiv DeMorganDiamond) v,
    map_le_map_iff (s4RepresentationEquiv DeMorganDiamond)] at hle
  simp only [Finset.inf_singleton, S4Form.eval_conj, S4Form.eval_var, S4Form.eval_neg, v,
    ↓reduceIte, Nat.one_ne_zero, DM4.inv_left, inf_idem, le_bot_iff] at hle
  exact absurd hle (by decide)

/-- Universe-polymorphic paraconsistent non-explosion for any two distinct propositional
variables `x ≠ y`. -/
theorem not_gsDeriv_explosion_of_ne {Var : Type u} {x y : Var} (hxy : x ≠ y) :
    ¬ GSDeriv {S4Form.conj (.var x) (.neg (.var x))} (.var y) := by
  classical
  intro h
  let _ : S4DeMorganAlgebra DeMorganDiamond :=
    DeMorganAlgebra.toTrivialS4DeMorganAlgebra DeMorganDiamond
  let v : Var → DeMorganDiamond := fun z ↦ if z = x then DM4.left else ⊥
  have hle := gsDeriv_sound (A := DeMorganDiamond) h v
  simp only [Finset.inf_singleton, S4Form.eval_conj, S4Form.eval_var, S4Form.eval_neg, v,
    ↓reduceIte, hxy.symm, DM4.inv_left, inf_idem, le_bot_iff] at hle
  exact absurd hle (by decide)

/-- Non-triviality of the possibility modality $\Diamond$ in
$\mathrm{G}_{\mathrm{S4\text{-}FDE}}$: $\Diamond x_0 \not\vdash x_0$, witnessed via
`gsDeriv_iff_validInAllPS4DSpaces` on the $\mathbf{PS4D}$-space dual to the closed real unit
interval `unitInterval` assigning $x_0 \mapsto 1/2$, where $\nabla(1/2) = 1 \not\le 1/2$. -/
theorem not_gsDeriv_diamond_elim :
    ¬ GSDeriv {S4Form.diamond (.var (0 : CountableVar))} (.var 0) := by
  open scoped Papers.arxiv_2608_03679.UnitInterval in
  intro h
  let hX := spectrum_isPS4DSpace unitInterval
  let v : CountableVar → unitInterval := fun _ ↦ UnitInterval.half
  let vX : CountableVar →
      DualS4Algebra (spectrumBitop unitInterval) spectrumInv spectrumRel hX :=
    s4RepresentationEquiv unitInterval ∘ v
  have hent : PS4DEntailsAt hX vX {S4Form.diamond (.var (0 : CountableVar))} (.var 0) :=
    (gsDeriv_iff_validInAllPS4DSpaces _ _).mp h
      (Spectrum unitInterval) (spectrumBitop unitInterval) spectrumInv spectrumRel hX vX
  have hle := (ps4dEntailsAt_iff_le hX vX _ _).mp hent
  rw [← S4DeMorganHomClass.map_finset_inf_eval (s4RepresentationEquiv unitInterval) v,
    ← S4DeMorganHomClass.map_eval (s4RepresentationEquiv unitInterval) v,
    map_le_map_iff (s4RepresentationEquiv unitInterval)] at hle
  simp only [Finset.inf_singleton, S4Form.eval_diamond, S4Form.eval_var, v,
    UnitInterval.nabla_half] at hle
  rw [← Subtype.coe_le_coe, UnitInterval.coe_half, Set.Icc.coe_one] at hle
  linarith

/-- Universe-polymorphic non-eliminability of $\Diamond$ for any propositional variable `x`. -/
theorem not_gsDeriv_diamond_elim_var {Var : Type u} (x : Var) :
    ¬ GSDeriv {S4Form.diamond (.var x)} (.var x) := by
  open scoped Papers.arxiv_2608_03679.UnitInterval in
  intro h
  have hle := gsDeriv_sound (A := unitInterval) h (fun _ ↦ UnitInterval.half)
  simp only [Finset.inf_singleton, S4Form.eval_diamond, S4Form.eval_var,
    UnitInterval.nabla_half] at hle
  rw [← Subtype.coe_le_coe, UnitInterval.coe_half, Set.Icc.coe_one] at hle
  linarith

end Papers.arxiv_2608_03679
