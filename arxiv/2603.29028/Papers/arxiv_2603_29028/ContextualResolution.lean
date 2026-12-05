module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Dilho Alves, João Carlos Alves
   Barata, "The Contextual Modal Logic of a Wigner's Friend Generalization", arXiv:2603.29028
   (v1), https://arxiv.org/abs/2603.29028v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.VonNeumannAlgebra.FactorType
public import Papers.arxiv_2603_29028.NoGoTheorem

/-!
# Contextual Modal Logic Resolution and Type III von Neumann Algebra Obstructions

This module formalizes the second half of Section IV ("Frauchinger-Renner No-Go Result",
`ArticleQuantumContextualLogic.tex`, lines 438–472, Definitions IV.1–IV.2 and Equations 42–44),
Section V ("Complications of generalizing to QFTs", lines 475–484), and Section VI ("Conclusion",
lines 485–491) of Felipe Dilho Alves and João Carlos Alves Barata, *The Contextual Modal Logic of
a Wigner's Friend Generalization* (`arXiv:2603.29028v1`):

- **Contextual epistemic modality $\mathscr{K}_i\rest{\mathscr{C}}\,\phi$**: realized on the
  canonical multimodal formula carrier `MultiModal.Formula (Agent × Context) Atom` as
  `contextualKnows i C φ := Formula.box (i, C) φ`.
- **Definition IV.1 (Contextual information axiom, lines 446–451, Eq. 42)**:
  `ContextualTrusts M ctx i j` holds if and only if
  $\mathrm{ctx}(i) = \mathrm{ctx}(j) = \mathscr{C}$ and
  $\forall s \in \Sigma, \forall \phi, s \Vdash \mathscr{K}_i\rest{\mathscr{C}}\,
  \mathscr{K}_j\rest{\mathscr{C}}\,\phi \implies s \Vdash \mathscr{K}_i\rest{\mathscr{C}}\,\phi$.
- **Definition IV.2 (Contextual distribution axiom, lines 455–460, Eq. 43)**:
  for the same context $\mathscr{C}$ of agent $i$,
  $s \Vdash (\mathscr{K}_i\rest{\mathscr{C}}\,\phi) \wedge
  (\mathscr{K}_i\rest{\mathscr{C}}\,(\phi \Rightarrow \psi)) \iff
  s \Vdash \mathscr{K}_i\rest{\mathscr{C}}\,(\phi \wedge (\phi \Rightarrow \psi)) \implies
  s \Vdash \mathscr{K}_i\rest{\mathscr{C}}\,\psi$ (`contextual_distribution_iff`,
  `contextual_distribution_axiom`).
- **Quantum context incompatibility and failure of cross-context trust (lines 440–444, 462)**:
  non-commutativity $[P_{\psi \otimes \zeta}, P_\chi] \neq 0$ (`not_commute_projPsiZeta_projChi`)
  showing that the local measurement basis $\mathscr{C}_1$ of $F_1, F_2$ and the entangled
  measurement basis $\mathscr{C}_2$ of $W_1, W_2$ do not generate a common abelian von Neumann
  subalgebra, and immediate derivation of $W_1 \not\trusts_{\mathrm{ctx}} F_2$ and
  $F_1 \not\trusts_{\mathrm{ctx}} W_2$ (`not_contextualTrusts_w1_f2`,
  `not_contextualTrusts_f1_w2`, line 462).
- **Equation (44) and logical inaccessibility of the Frauchiger–Renner contradiction under
  contextuality (lines 462–468)**:
  derivation of Eq. (44) (`valid_contextual_eq44`) from contextualized Eqs. (9), (10), (13) and
  intra-context trust $F_2 \trusts_{\mathrm{ctx}} F_1$ in $\mathscr{C}_1$, together with the
  concrete Kripke model `contextualCountermodel` proving
  `contextual_frauchiger_renner_consistent`: all contextualized protocol premises (including
  Eq. 44, positive and negative introspection, univaluation **(S)**, intra-context trust within
  $\mathscr{C}_1$ and $\mathscr{C}_2$, and the halting scenario) are jointly satisfiable while the
  reduction of Eq. (44) to the contextual analogue of `\label{krabre}` (Eq. 27) fails and no agent
  reaches a contradiction.
- **Section V & VI (Type III von Neumann algebras in QFT and absence of minimal projections /
  sharp states, lines 475–491)**:
  on canonical carriers `StarProjection.starProjectionSet`, `StarProjection.ProjLe`,
  `StarProjection.MurrayVonNeumannEquiv`, `StarProjection.IsInfiniteProjection`,
  `StarProjection.IsMinimalProjection`, `StarProjection.IsDiffuse`, and
  `StarProjection.IsTypeIIIFactor` from
  `PaperLib.Analysis.VonNeumannAlgebra.{ProjectionComparison,FactorType}`:
  logical independence of $p \sim q$ and $u < w$
  (`exists_murrayVonNeumannEquiv_and_not_strictProjOrder`,
  `exists_strictProjOrder_and_not_murrayVonNeumannEquiv`,
  `exists_strictProjOrder_and_murrayVonNeumannEquiv`),
  equivalence of the Type III projection property
  $\forall p \in P(\mathfrak{A}), p \neq 0 \implies \exists q \in P(\mathfrak{A}), q < p \wedge
  q \sim p$ with every nonzero projection being Murray–von Neumann infinite
  (`hasAllNonzeroProjectionsInfinite_iff`), and proof that any $*$-ring with this Type III property
  has no minimal projections (`isDiffuse_of_hasAllNonzeroProjectionsInfinite`).
-/

public section

namespace Papers.arxiv_2603_29028

open MultiModal StarProjection
open scoped ENNReal InnerProductSpace

universe u v z w

/-! ### Definitions IV.1 & IV.2: Contextual Epistemic Modal Logic (lines 446–460) -/

/-- Contextual epistemic operator $\mathscr{K}_i\rest{\mathscr{C}}\,\phi$ ("agent $i$ knows $\phi$
within measurement context $\mathscr{C}$", Section IV, lines 446–460), realized on the canonical
multimodal formula carrier `MultiModal.Formula (Agent × Context) Atom` as
`Formula.box (i, C) φ`. -/
abbrev contextualKnows {Agent : Type u} {Context : Type z} {Atom : Type v}
    (i : Agent) (C : Context) (φ : Formula (Agent × Context) Atom) :
    Formula (Agent × Context) Atom :=
  Formula.box (i, C) φ

/-- **Definition IV.1 (Contextual information axiom)** (`ArticleQuantumContextualLogic.tex`,
Section IV, lines 446–451, Eq. 42):
given a context assignment `ctx : Agent → Context`, agent $i$ is amenable to the information of
agent $j$ ($i \trusts_{\mathrm{ctx}} j$) in a contextual Kripke structure $M$ if and only if the
context $\mathscr{C} = \mathrm{ctx}(i)$ of $i$ is the same as the context $\mathrm{ctx}(j)$ of $j$
and for all $s \in \Sigma$ and $\phi \in \Phi$,
$$s \Vdash \mathscr{K}_i\rest{\mathscr{C}}\;\mathscr{K}_j\rest{\mathscr{C}}\;\phi \implies
s \Vdash \mathscr{K}_i\rest{\mathscr{C}}\;\phi.$$ -/
@[expose]
def ContextualTrusts {Agent : Type u} {Context : Type z} {Atom : Type v}
    (M : EpistemicKripkeModel.{max u z, v, w} (Agent × Context) Atom)
    (ctx : Agent → Context) (i j : Agent) : Prop :=
  ctx i = ctx j ∧
    ∀ (s : M.State) (φ : Formula (Agent × Context) Atom),
      M.Forces s (contextualKnows i (ctx i) (contextualKnows j (ctx i) φ)) →
        M.Forces s (contextualKnows i (ctx i) φ)

@[simp]
theorem contextualTrusts_iff {Agent : Type u} {Context : Type z} {Atom : Type v}
    (M : EpistemicKripkeModel.{max u z, v, w} (Agent × Context) Atom)
    (ctx : Agent → Context) (i j : Agent) :
    ContextualTrusts M ctx i j ↔
      ctx i = ctx j ∧
        ∀ (s : M.State) (φ : Formula (Agent × Context) Atom),
          M.Forces s (contextualKnows i (ctx i) (contextualKnows j (ctx i) φ)) →
            M.Forces s (contextualKnows i (ctx i) φ) := Iff.rfl

/-- If two agents $i$ and $j$ measure in distinct contexts ($\mathrm{ctx}(i) \neq \mathrm{ctx}(j)$),
then by **Definition IV.1** agent $i$ is not amenable to the information of agent $j$
($i \not\trusts_{\mathrm{ctx}} j$). -/
theorem not_contextualTrusts_of_context_ne {Agent : Type u} {Context : Type z} {Atom : Type v}
    (M : EpistemicKripkeModel.{max u z, v, w} (Agent × Context) Atom)
    {ctx : Agent → Context} {i j : Agent} (hne : ctx i ≠ ctx j) :
    ¬ ContextualTrusts M ctx i j :=
  fun h ↦ hne h.1

/-- First equivalence of **Definition IV.2 (Contextual distribution axiom, Section IV,
lines 455–460, Eq. 43)**:
for the same context $\mathscr{C}$ of agent $i$,
$$s \Vdash \bigl(\mathscr{K}_i\rest{\mathscr{C}}\;\phi\bigr) \wedge
\bigl(\mathscr{K}_i\rest{\mathscr{C}}\;(\phi \Rightarrow \psi)\bigr) \iff
s \Vdash \mathscr{K}_i\rest{\mathscr{C}}\;\bigl(\phi \wedge (\phi \Rightarrow \psi)\bigr).$$ -/
theorem contextual_distribution_iff {Agent : Type u} {Context : Type z} {Atom : Type v}
    (M : EpistemicKripkeModel.{max u z, v, w} (Agent × Context) Atom)
    (s : M.State) (i : Agent) (C : Context)
    (φ ψ : Formula (Agent × Context) Atom) :
    M.Forces s ((contextualKnows i C φ).and (contextualKnows i C (φ.imp ψ))) ↔
      M.Forces s (contextualKnows i C (φ.and (φ.imp ψ))) :=
  M.forces_knows_and_knows_imp_iff s (i, C) φ ψ

/-- **Definition IV.2 (Contextual distribution axiom, Section IV, lines 455–460, Eq. 43)**:
for the same context $\mathscr{C}$ of agent $i$,
$$s \Vdash \bigl(\mathscr{K}_i\rest{\mathscr{C}}\;\phi\bigr) \wedge
\bigl(\mathscr{K}_i\rest{\mathscr{C}}\;(\phi \Rightarrow \psi)\bigr) \implies
s \Vdash \mathscr{K}_i\rest{\mathscr{C}}\;\psi.$$ -/
theorem contextual_distribution_axiom {Agent : Type u} {Context : Type z} {Atom : Type v}
    (M : EpistemicKripkeModel.{max u z, v, w} (Agent × Context) Atom)
    (s : M.State) (i : Agent) (C : Context)
    (φ ψ : Formula (Agent × Context) Atom)
    (h : M.Forces s ((contextualKnows i C φ).and (contextualKnows i C (φ.imp ψ)))) :
    M.Forces s (contextualKnows i C ψ) :=
  M.distribution_axiom s (i, C) φ ψ h

/-! ### Quantum Context Incompatibility and Failure of Cross-Context Trust (lines 440–468) -/

/-- Orthogonal projection $P_{\psi \otimes \zeta} : \mathscr{H}_L \toL[\mathbb{C}] \mathscr{H}_L$
onto the local product basis state $\psi \otimes \zeta$ of measurement context $\mathscr{C}_1$. -/
noncomputable def projPsiZeta : LabSpace →L[ℂ] LabSpace :=
  rankOneProj ketPsiZeta

@[simp]
theorem projPsiZeta_apply (v : LabSpace) :
    projPsiZeta v = ⟪ketPsiZeta, v⟫_ℂ • ketPsiZeta :=
  rankOneProj_apply ketPsiZeta v

/-- Action of $P_{\psi \otimes \zeta} P_\chi$ on $\psi \otimes \zeta$ yields
$\frac{1}{2}(\psi \otimes \zeta)$. -/
theorem projPsiZeta_projChi_ketPsiZeta :
    projPsiZeta (projChi ketPsiZeta) = (1 / 2 : ℂ) • ketPsiZeta := by
  have hhalf : (Real.sqrt (1 / 2 : ℝ) : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  rw [projChi_apply, inner_ketChi_ketPsiZeta, projPsiZeta_apply, inner_smul_right,
    inner_ketPsiZeta_ketChi]
  congr 1
  linear_combination hhalf

/-- Action of $P_\chi P_{\psi \otimes \zeta}$ on $\psi \otimes \zeta$ yields
$P_\chi (\psi \otimes \zeta)$, whose $(0, 0)$-component is $-1/2$. -/
theorem projChi_projPsiZeta_ketPsiZeta :
    projChi (projPsiZeta ketPsiZeta) = projChi ketPsiZeta := by
  rw [projPsiZeta_apply, inner_ketPsiZeta_self, one_smul]

/-- **Incompatibility of measurement contexts $\mathscr{C}_1$ and $\mathscr{C}_2$**
(Section IV, lines 440–444 and 462):
the local measurement projector $P_{\psi \otimes \zeta}$ of context $\mathscr{C}_1$ (used by
$F_1, F_2$) and the entangled measurement projector $P_\chi$ of context $\mathscr{C}_2$ (used by
$W_1, W_2$) do not commute ($P_{\psi \otimes \zeta} P_\chi \neq P_\chi P_{\psi \otimes \zeta}$), so
they cannot belong to a common abelian von Neumann subalgebra. -/
theorem not_commute_projPsiZeta_projChi : ¬ Commute projPsiZeta projChi := by
  intro hcomm
  have heval : (projPsiZeta * projChi) ketPsiZeta = (projChi * projPsiZeta) ketPsiZeta :=
    congrArg (fun T : LabSpace →L[ℂ] LabSpace ↦ T ketPsiZeta) hcomm.eq
  simp only [mul_apply_eq_comp,
    projPsiZeta_projChi_ketPsiZeta, projChi_projPsiZeta_ketPsiZeta] at heval
  have h00 := congrArg (fun v : LabSpace ↦ v.ofLp (0, 0)) heval
  simp only [PiLp.smul_apply, ketPsiZeta_ofLp_zero, smul_eq_mul, mul_zero,
    projChi_ketPsiZeta_ofLp_zero] at h00
  norm_num at h00

/-- The two incompatible measurement contexts $\mathscr{C}_1$ (local basis $\{\varphi, \psi\}$ of
$F_1, F_2$) and $\mathscr{C}_2$ (entangled basis containing $\chi$ of $W_1, W_2$) in the
contextualized Frauchiger–Renner analysis (Section IV, lines 462–468). -/
inductive FRContext : Type
  /-- Measurement context $\mathscr{C}_1$ of internal agents $F_1$ and $F_2$. -/
  | C1 : FRContext
  /-- Measurement context $\mathscr{C}_2$ of external agents $W_1$ and $W_2$. -/
  | C2 : FRContext
  deriving DecidableEq, Repr

/-- Context assignment mapping $F_1, F_2 \mapsto \mathscr{C}_1$ and
$W_1, W_2 \mapsto \mathscr{C}_2$ (Section IV, lines 462–466). -/
@[expose]
def frAgentContext : FRAgent → FRContext
  | .F1 | .F2 => .C1
  | .W1 | .W2 => .C2

@[simp] theorem frAgentContext_F1 : frAgentContext .F1 = .C1 := rfl
@[simp] theorem frAgentContext_F2 : frAgentContext .F2 = .C1 := rfl
@[simp] theorem frAgentContext_W1 : frAgentContext .W1 = .C2 := rfl
@[simp] theorem frAgentContext_W2 : frAgentContext .W2 = .C2 := rfl

/-- **Failure of cross-context trust $W_1^{t\ge 2} \not\trusts F_2^{t=2}$**
(Section IV, line 462): because $W_1$ measures in context $\mathscr{C}_2$ while $F_2$ measures in
context $\mathscr{C}_1 \neq \mathscr{C}_2$, Definition IV.1 yields
$W_1 \not\trusts_{\mathrm{ctx}} F_2$ in every contextual Kripke structure $M$. -/
theorem not_contextualTrusts_w1_f2
    (M : EpistemicKripkeModel.{0, 0, w} (FRAgent × FRContext) FRAtom) :
    ¬ ContextualTrusts M frAgentContext .W1 .F2 :=
  not_contextualTrusts_of_context_ne M (by decide)

/-- **Failure of cross-context trust $F_1^{t=4} \not\trusts W_2^{t=3}$**
(Section IV, line 462): because $F_1$ measures in context $\mathscr{C}_1$ while $W_2$ measures in
context $\mathscr{C}_2 \neq \mathscr{C}_1$, Definition IV.1 yields
$F_1 \not\trusts_{\mathrm{ctx}} W_2$ in every contextual Kripke structure $M$. -/
theorem not_contextualTrusts_f1_w2
    (M : EpistemicKripkeModel.{0, 0, w} (FRAgent × FRContext) FRAtom) :
    ¬ ContextualTrusts M frAgentContext .F1 .W2 :=
  not_contextualTrusts_of_context_ne M (by decide)

/-! ### Equation (44) and Contextual Consistency Countermodel (lines 462–468) -/

/-- Contextualized Eq. (9)
(`\label{prop1}`, in contexts $\mathscr{C}_1, \mathscr{C}_2$):
$\mathscr{K}_{F_1}\rest{\mathscr{C}_1}\bigl[\mathscr{K}_{F_1}\rest{\mathscr{C}_1}(S_1 = \psi)
\Rightarrow \mathscr{K}_{W_2}\rest{\mathscr{C}_2}(P_\chi L_2 = 0)\bigr]$. -/
def ctxProp1Formula : Formula (FRAgent × FRContext) FRAtom :=
  contextualKnows .F1 .C1
    ((contextualKnows .F1 .C1 atomS1Psi).imp (contextualKnows .W2 .C2 atomPChiL2EqZero))

/-- Contextualized Eq. (10) (`\label{prop2}`, in context $\mathscr{C}_1$):
$\mathscr{K}_{F_2}\rest{\mathscr{C}_1}\bigl[\mathscr{K}_{F_2}\rest{\mathscr{C}_1}(S_2 = \psi)
\Rightarrow \mathscr{K}_{F_1}\rest{\mathscr{C}_1}(S_1 = \psi)\bigr]$. -/
def ctxProp2Formula : Formula (FRAgent × FRContext) FRAtom :=
  contextualKnows .F2 .C1
    ((contextualKnows .F2 .C1 atomS2Psi).imp (contextualKnows .F1 .C1 atomS1Psi))

/-- Contextualized Eq. (13)
(`\label{prop8}`, in contexts $\mathscr{C}_2, \mathscr{C}_1$):
$\mathscr{K}_{W_1}\rest{\mathscr{C}_2}\bigl[\mathscr{K}_{W_1}\rest{\mathscr{C}_2}
(P_\chi L_1 \neq 0) \Rightarrow \mathscr{K}_{F_2}\rest{\mathscr{C}_1}(S_2 = \psi)\bigr]$. -/
def ctxProp8Formula : Formula (FRAgent × FRContext) FRAtom :=
  contextualKnows .W1 .C2
    ((contextualKnows .W1 .C2 atomPChiL1NeZero).imp (contextualKnows .F2 .C1 atomS2Psi))

/-- **Equation (44) (Contextualized `\label{firstoner}`, Section IV, lines 463–466)**:
$$\mathscr{K}_{W_2^{t=4}}\rest{\mathscr{C}_2}\;\mathscr{K}_{W_1^{t=3}}\rest{\mathscr{C}_2}\;\Bigl[
\bigl[\mathscr{K}_{W_1^{t=3}}\rest{\mathscr{C}_2}(P_\chi L_1 \neq 0) \Rightarrow
\mathscr{K}_{F_2^{t=1,2}}\rest{\mathscr{C}_1}(S_2 = \psi)\bigr] \wedge
\mathscr{K}_{F_2^{t=2}}\rest{\mathscr{C}_1}\bigl[\mathscr{K}_{F_2^{t=1}}\rest{\mathscr{C}_1}
(S_2 = \psi) \Rightarrow \mathscr{K}_{W_2^{t=4}}\rest{\mathscr{C}_2}(P_\chi L_2 = 0)\bigr]\Bigr].$$
-/
def ctxEq44Formula : Formula (FRAgent × FRContext) FRAtom :=
  contextualKnows .W2 .C2 (contextualKnows .W1 .C2
    (((contextualKnows .W1 .C2 atomPChiL1NeZero).imp (contextualKnows .F2 .C1 atomS2Psi)).and
      (contextualKnows .F2 .C1
        ((contextualKnows .F2 .C1 atomS2Psi).imp (contextualKnows .W2 .C2 atomPChiL2EqZero)))))

/-- Contextual analogue of `\label{krabre}` (Eq. 27, Section IV, lines 358 and 467):
$$\mathscr{K}_{W_2^{t=4}}\rest{\mathscr{C}_2}\;\mathscr{K}_{W_1^{t=3}}\rest{\mathscr{C}_2}\;\bigl[
\mathscr{K}_{W_1^{t=3}}\rest{\mathscr{C}_2}(P_\chi L_1 \neq 0) \Rightarrow
\mathscr{K}_{W_2^{t=4}}\rest{\mathscr{C}_2}(P_\chi L_2 = 0)\bigr].$$ -/
def ctxKrabreFormula : Formula (FRAgent × FRContext) FRAtom :=
  contextualKnows .W2 .C2 (contextualKnows .W1 .C2
    ((contextualKnows .W1 .C2 atomPChiL1NeZero).imp (contextualKnows .W2 .C2 atomPChiL2EqZero)))

/-- **Derivation of Equation (44) (Section IV, lines 463–466)**:
since $F_1$ and $F_2$ share the same context $\mathscr{C}_1$, intra-context trust
$F_2 \trusts_{\mathrm{ctx}} F_1$ and the contextual distribution axiom in $\mathscr{C}_1$ still
derive Eq. (44) from the contextualized protocol premises `ctxProp1Formula`, `ctxProp2Formula`, and
`ctxProp8Formula`. -/
theorem valid_contextual_eq44
    {M : EpistemicKripkeModel.{0, 0, w} (FRAgent × FRContext) FRAtom}
    (hF2F1 : ContextualTrusts M frAgentContext .F2 .F1)
    (h1 : M.Valid ctxProp1Formula)
    (h2 : M.Valid ctxProp2Formula)
    (h8 : M.Valid ctxProp8Formula) :
    M.Valid ctxEq44Formula := by
  intro s t hst u htu
  refine ⟨h8 t u htu, ?_⟩
  have h1u : M.Forces u (contextualKnows .F2 .C1
      ((contextualKnows .F1 .C1 atomS1Psi).imp (contextualKnows .W2 .C2 atomPChiL2EqZero))) :=
    hF2F1.2 u
      ((contextualKnows (.F1 : FRAgent) (.C1 : FRContext) atomS1Psi).imp
        (contextualKnows (.W2 : FRAgent) (.C2 : FRContext) atomPChiL2EqZero))
      (fun v _ ↦ h1 v)
  exact M.forces_knows_imp_trans u (.F2, .C1)
    (contextualKnows .F2 .C1 atomS2Psi)
    (contextualKnows .F1 .C1 atomS1Psi)
    (contextualKnows .W2 .C2 atomPChiL2EqZero)
    (fun v huv ↦ ⟨h2 u v huv, h1u v huv⟩)

/-- Concrete 2-state contextual Kripke structure $M_{\mathrm{ctx}}$ on $\Sigma = \mathrm{Fin}\,2$
witnessing that under Definitions IV.1 and IV.2, the Frauchiger–Renner contradiction becomes
logically inaccessible (Section IV, lines 462–468):
- State $0$ is the post-measurement halting scenario in context $\mathscr{C}_2$ where
  $P_\chi L_1 \neq 0$ and $P_\chi L_2 \neq 0$ ($P_\chi L_2 = 0$ is false), while
- State $1$ is the pre-disturbance context-$\mathscr{C}_1$ state where $S_1 = \psi$, $S_2 = \psi$,
  and $P_\chi L_2 = 0$ is true. -/
abbrev contextualCountermodel : EpistemicKripkeModel.{0, 0, 0} (FRAgent × FRContext) FRAtom where
  State := Fin 2
  interp s p :=
    match s, p with
    | 0, .s1EqPsi => true
    | 0, .s2EqPsi => true
    | 0, .pChiL1NeZero => true
    | 0, .pChiL2EqZero => false
    | 1, .s1EqPsi => true
    | 1, .s2EqPsi => true
    | 1, .pChiL1NeZero => false
    | 1, .pChiL2EqZero => true
  rel ac :=
    match ac.2 with
    | .C1 => {p : Fin 2 × Fin 2 | p.2 = 1}
    | .C2 => {p : Fin 2 × Fin 2 | p.2 = p.1}

/-- Every agent-context modality $(A, \mathscr{C})$ in `contextualCountermodel` satisfies the
positive introspection axiom (Definition III.4). -/
theorem contextualCountermodel_positiveIntrospection (ac : FRAgent × FRContext) :
    contextualCountermodel.SatisfiesPositiveIntrospection ac := by
  apply contextualCountermodel.satisfiesPositiveIntrospection_of_transitive
  rintro ⟨s, u⟩ ⟨t, hst, htu⟩
  rcases ac with ⟨a, _ | _⟩
  · exact htu
  · exact htu.trans hst

/-- Every agent-context modality $(A, \mathscr{C})$ in `contextualCountermodel` satisfies the
negative introspection axiom (Definition III.5). -/
theorem contextualCountermodel_negativeIntrospection (ac : FRAgent × FRContext) :
    contextualCountermodel.SatisfiesNegativeIntrospection ac := by
  apply contextualCountermodel.satisfiesNegativeIntrospection_of_euclidean
  intro s t u hst hsu
  rcases ac with ⟨a, _ | _⟩
  · exact hsu
  · exact hsu.trans hst.symm

/-- Every agent-context modality $(A, \mathscr{C})$ in `contextualCountermodel` satisfies epistemic
univaluation **Condition (S)** (seriality). -/
theorem contextualCountermodel_univaluation (ac : FRAgent × FRContext) :
    contextualCountermodel.SatisfiesUnivaluation ac := by
  apply contextualCountermodel.satisfiesUnivaluation_of_serial
  intro s
  rcases ac with ⟨a, _ | _⟩
  · exact ⟨1, rfl⟩
  · exact ⟨s, rfl⟩

/-- Whenever two agents $i$ and $j$ share the same measurement context
($\mathrm{frAgentContext}(i) = \mathrm{frAgentContext}(j)$), $i \trusts_{\mathrm{ctx}} j$ holds in
`contextualCountermodel` (Definition IV.1): in particular $F_2 \trusts_{\mathrm{ctx}} F_1$,
$F_1 \trusts_{\mathrm{ctx}} F_2$, $W_2 \trusts_{\mathrm{ctx}} W_1$,
$W_1 \trusts_{\mathrm{ctx}} W_2$, and $A \trusts_{\mathrm{ctx}} A$ for all $A$. -/
theorem contextualCountermodel_trusts_of_context_eq {i j : FRAgent}
    (hctx : frAgentContext i = frAgentContext j) :
    ContextualTrusts contextualCountermodel frAgentContext i j := by
  refine ⟨hctx, fun s φ h t hst ↦ ?_⟩
  cases hC : frAgentContext i with
  | C1 =>
    have ht1 : t = 1 := by
      change (s, t) ∈ contextualCountermodel.rel (i, frAgentContext i) at hst
      rw [hC] at hst
      exact hst
    subst ht1
    have h11j : ((1 : Fin 2), (1 : Fin 2)) ∈
        contextualCountermodel.rel (j, frAgentContext i) := by
      rw [hC]; rfl
    exact h 1 hst 1 h11j
  | C2 =>
    have hts : t = s := by
      change (s, t) ∈ contextualCountermodel.rel (i, frAgentContext i) at hst
      rw [hC] at hst
      exact hst
    subst hts
    have hssj : (t, t) ∈ contextualCountermodel.rel (j, frAgentContext i) := by
      rw [hC]; rfl
    exact h t hst t hssj

/-- Contextualized Eq. (9) (`ctxProp1Formula`) is valid in `contextualCountermodel`. -/
theorem contextualCountermodel_valid_ctxProp1 :
    contextualCountermodel.Valid ctxProp1Formula := by
  intro s t hst
  have ht1 : t = 1 := hst
  subst ht1
  change contextualCountermodel.Forces 1
    ((contextualKnows .F1 .C1 atomS1Psi).imp (contextualKnows .W2 .C2 atomPChiL2EqZero))
  rw [contextualCountermodel.forces_imp]
  intro _ u h1u
  have hu1 : u = 1 := h1u
  subst hu1
  rfl

/-- Contextualized Eq. (10) (`ctxProp2Formula`) is valid in `contextualCountermodel`. -/
theorem contextualCountermodel_valid_ctxProp2 :
    contextualCountermodel.Valid ctxProp2Formula := by
  intro s t hst
  have ht1 : t = 1 := hst
  subst ht1
  change contextualCountermodel.Forces 1
    ((contextualKnows .F2 .C1 atomS2Psi).imp (contextualKnows .F1 .C1 atomS1Psi))
  rw [contextualCountermodel.forces_imp]
  intro _ u h1u
  have hu1 : u = 1 := h1u
  subst hu1
  rfl

/-- Contextualized Eq. (13) (`ctxProp8Formula`) is valid in `contextualCountermodel`. -/
theorem contextualCountermodel_valid_ctxProp8 :
    contextualCountermodel.Valid ctxProp8Formula := by
  intro s t hst
  have hts : t = s := hst
  subst hts
  change contextualCountermodel.Forces t
    ((contextualKnows .W1 .C2 atomPChiL1NeZero).imp (contextualKnows .F2 .C1 atomS2Psi))
  rw [contextualCountermodel.forces_imp]
  intro _ u htu
  have hu1 : u = 1 := htu
  subst hu1
  rfl

/-- Equation (44) (`ctxEq44Formula`, Section IV, lines 463–466) is valid in
`contextualCountermodel`. -/
theorem contextualCountermodel_valid_ctxEq44 :
    contextualCountermodel.Valid ctxEq44Formula :=
  valid_contextual_eq44 (contextualCountermodel_trusts_of_context_eq rfl)
    contextualCountermodel_valid_ctxProp1
    contextualCountermodel_valid_ctxProp2
    contextualCountermodel_valid_ctxProp8

/-- At state $0 \in \Sigma$ of `contextualCountermodel`, the halting scenario
$0 \Vdash \mathscr{K}_{W_1}\rest{\mathscr{C}_2}(P_\chi L_1 \neq 0) \wedge
\mathscr{K}_{W_2}\rest{\mathscr{C}_2}(P_\chi L_2 \neq 0)$ holds. -/
theorem contextualCountermodel_forces_halting :
    contextualCountermodel.Forces 0
      ((contextualKnows .W1 .C2 atomPChiL1NeZero).and
        (contextualKnows .W2 .C2 formPChiL2NeZero)) := by
  refine ⟨fun t h0t ↦ ?_, fun t h0t ↦ ?_⟩
  · have ht0 : t = 0 := h0t
    subst ht0
    rfl
  · have ht0 : t = 0 := h0t
    subst ht0
    intro h0
    have hfalse : contextualCountermodel.interp 0 .pChiL2EqZero = true := h0
    revert hfalse
    decide

/-- **Contextual Resolution of the Frauchiger–Renner Paradox** (`ArticleQuantumContextualLogic.tex`,
Section IV, lines 462–468):
in `contextualCountermodel`, all contextualized Frauchiger–Renner premises (`ctxProp1Formula`,
`ctxProp2Formula`, `ctxProp8Formula`, and Eq. 44 `ctxEq44Formula`), positive and negative
introspection, univaluation **(S)**, intra-context trust within $\mathscr{C}_1$ and $\mathscr{C}_2$,
and the halting event at state $0$ hold simultaneously, yet the reduction of Eq. (44) to the
contextual analogue of `\label{krabre}` (`ctxKrabreFormula`, Eq. 27) is **refuted** at state $0$
($0 \not\Vdash \mathrm{ctxKrabreFormula}$), and no agent $A \in \{F_1, F_2, W_1, W_2\}$ knows a
contradiction at any state $s \in \Sigma$. -/
theorem contextual_frauchiger_renner_consistent :
    contextualCountermodel.Valid ctxProp1Formula ∧
    contextualCountermodel.Valid ctxProp2Formula ∧
    contextualCountermodel.Valid ctxProp8Formula ∧
    contextualCountermodel.Valid ctxEq44Formula ∧
    ContextualTrusts contextualCountermodel frAgentContext .F2 .F1 ∧
    ContextualTrusts contextualCountermodel frAgentContext .W2 .W1 ∧
    ¬ ContextualTrusts contextualCountermodel frAgentContext .W1 .F2 ∧
    ¬ ContextualTrusts contextualCountermodel frAgentContext .F1 .W2 ∧
    contextualCountermodel.Forces 0
      ((contextualKnows .W1 .C2 atomPChiL1NeZero).and
        (contextualKnows .W2 .C2 formPChiL2NeZero)) ∧
    ¬ contextualCountermodel.Forces 0 ctxKrabreFormula ∧
    ∀ (A : FRAgent) (s : contextualCountermodel.State)
      (φ : Formula (FRAgent × FRContext) FRAtom),
      ¬ contextualCountermodel.Forces s
        (contextualKnows A (frAgentContext A) (φ.and φ.neg)) := by
  refine ⟨contextualCountermodel_valid_ctxProp1,
    contextualCountermodel_valid_ctxProp2,
    contextualCountermodel_valid_ctxProp8,
    contextualCountermodel_valid_ctxEq44,
    contextualCountermodel_trusts_of_context_eq rfl,
    contextualCountermodel_trusts_of_context_eq rfl,
    not_contextualTrusts_w1_f2 contextualCountermodel,
    not_contextualTrusts_f1_w2 contextualCountermodel,
    contextualCountermodel_forces_halting, ?_, ?_⟩
  · intro hkr
    have h0 : contextualCountermodel.Forces 0
        ((contextualKnows .W1 .C2 atomPChiL1NeZero).imp
          (contextualKnows .W2 .C2 atomPChiL2EqZero)) :=
      hkr 0 rfl 0 rfl
    rw [contextualCountermodel.forces_imp] at h0
    have hL2 : contextualCountermodel.Forces 0
        (contextualKnows .W2 .C2 atomPChiL2EqZero) :=
      h0 contextualCountermodel_forces_halting.1
    have hfalse : contextualCountermodel.interp 0 .pChiL2EqZero = true :=
      hL2 0 rfl
    revert hfalse
    decide
  · intro A s φ hbot
    exact (contextualCountermodel_univaluation (A, frAgentContext A)).not_forces_knows_and_neg
      s φ hbot

/-! ### Section V & VI: Type III von Neumann Algebras and Absence of Minimal Projections -/

section TypeIIIVonNeumannAlgebras

/-- Strict projection range ordering $q <_{\mathrm{proj}} p$ (`ProjLe q p ∧ q ≠ p`, Section V,
line 479: "projector ordering relation $u < w$ ... $q < p$ and $q \sim p$"), corresponding to the
strict order of `StarProjection.starProjectionPartialOrder` on $P(\mathfrak{A})$. -/
@[expose]
def StrictProjOrder {M : Type*} [Mul M] (q p : M) : Prop :=
  ProjLe q p ∧ q ≠ p

/-- **Logical independence of Murray–von Neumann equivalence $p \sim q$ and strict projection
ordering $u < w$ — Part 1** (`ArticleQuantumContextualLogic.tex`, Section V, line 479):
there exist projections $p, q \in P(M_2(\mathbb{C}))$ such that $p \sim q$
(`StarProjection.MurrayVonNeumannEquiv p q`) while neither $p <_{\mathrm{proj}} q$ nor
$q <_{\mathrm{proj}} p$ holds (`¬ StrictProjOrder p q ∧ ¬ StrictProjOrder q p`). -/
theorem exists_murrayVonNeumannEquiv_and_not_strictProjOrder :
    ∃ p q : Matrix (Fin 2) (Fin 2) ℂ,
      p ∈ starProjectionSet (Matrix (Fin 2) (Fin 2) ℂ) ∧
      q ∈ starProjectionSet (Matrix (Fin 2) (Fin 2) ℂ) ∧
      MurrayVonNeumannEquiv p q ∧ ¬ StrictProjOrder p q ∧ ¬ StrictProjOrder q p := by
  let p : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  let q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
  let v : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
  have hp : IsStarProjection p := by
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [p, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [p, Matrix.star_apply]
  have hq : IsStarProjection q := by
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [q, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [q, Matrix.star_apply]
  refine ⟨p, q, hp, hq, ⟨v, ?_, ?_⟩, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [v, p, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [v, q, Matrix.mul_apply, Fin.sum_univ_two]
  · intro hlt
    have h00 := congrFun (congrFun hlt.1.mul_eq 0) 0
    simp [p, q, Matrix.mul_apply] at h00
  · intro hlt
    have h11 := congrFun (congrFun hlt.1.mul_eq 1) 1
    simp [p, q, Matrix.mul_apply] at h11

/-- **Logical independence of Murray–von Neumann equivalence $p \sim q$ and strict projection
ordering $u < w$ — Part 2** (`ArticleQuantumContextualLogic.tex`, Section V, line 479):
there exist projections $u, w \in P(M_2(\mathbb{C}))$ such that $u <_{\mathrm{proj}} w$
(`StrictProjOrder u w`) while $u \not\sim w$ (`¬ MurrayVonNeumannEquiv u w`). -/
theorem exists_strictProjOrder_and_not_murrayVonNeumannEquiv :
    ∃ u w : Matrix (Fin 2) (Fin 2) ℂ,
      u ∈ starProjectionSet (Matrix (Fin 2) (Fin 2) ℂ) ∧
      w ∈ starProjectionSet (Matrix (Fin 2) (Fin 2) ℂ) ∧
      StrictProjOrder u w ∧ ¬ MurrayVonNeumannEquiv u w := by
  refine ⟨0, 1, .zero _, .one _, ⟨projLe_zero_left 1, ?_⟩, ?_⟩
  · intro h01
    have h00 := congrFun (congrFun h01 0) 0
    exact zero_ne_one h00
  · intro heq
    have h10 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 :=
      (murrayVonNeumannEquiv_zero_left_iff (.one _)).mp heq
    have h00 := congrFun (congrFun h10 0) 0
    exact one_ne_zero h00

/-- **Logical independence of Murray–von Neumann equivalence $p \sim q$ and strict projection
ordering $u < w$ — Part 3** (`ArticleQuantumContextualLogic.tex`, Section V, line 479):
in $\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$, there exist projections $q, p$ satisfying both
$q <_{\mathrm{proj}} p$ (`StrictProjOrder q p`) and $q \sim p$ (`MurrayVonNeumannEquiv q p`). -/
theorem exists_strictProjOrder_and_murrayVonNeumannEquiv :
    ∃ q p : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      q ∈ starProjectionSet (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∧
      p ∈ starProjectionSet (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∧
      StrictProjOrder q p ∧ MurrayVonNeumannEquiv q p := by
  obtain ⟨hp, q, hq, hqp, heq, hne⟩ :=
    isInfiniteProjection_iff_exists.mp ContinuousLinearMap.isInfiniteProjection_one_lp_two
  exact ⟨q, 1, hq, hp, ⟨hqp, hne⟩, heq.symm⟩

/-- **Type III purely-infinite projection condition** (`ArticleQuantumContextualLogic.tex`,
Section V, line 479):
every nonzero projection $p \in P(\mathfrak{A})$ in the algebra $\mathfrak{A}$ has a proper
subprojection $q \in P(\mathfrak{A})$ satisfying $q <_{\mathrm{proj}} p$ (`StrictProjOrder q p`)
and $q \sim p$ (`MurrayVonNeumannEquiv q p`). -/
def HasAllNonzeroProjectionsInfinite (M : Type*) [Mul M] [Star M] [Zero M] : Prop :=
  ∀ p ∈ starProjectionSet M, p ≠ 0 →
    ∃ q ∈ starProjectionSet M, StrictProjOrder q p ∧ MurrayVonNeumannEquiv q p

/-- Equivalence between the Type III projection formula of Section V (line 479) and the statement
that every nonzero projection $p \in P(\mathfrak{A})$ is Murray–von Neumann infinite
(`StarProjection.IsInfiniteProjection`). -/
theorem hasAllNonzeroProjectionsInfinite_iff (M : Type*) [Mul M] [InvolutiveStar M] [Zero M] :
    HasAllNonzeroProjectionsInfinite M ↔
      ∀ p ∈ starProjectionSet M, p ≠ 0 → IsInfiniteProjection p := by
  refine ⟨fun h p hp hp0 ↦ ?_, fun h p hp hp0 ↦ ?_⟩
  · obtain ⟨q, hq, ⟨hqp, hne⟩, heq⟩ := h p hp hp0
    exact isInfiniteProjection_iff_exists.mpr ⟨hp, q, hq, hqp, heq.symm, hne⟩
  · obtain ⟨_, q, hq, hqp, heq, hne⟩ := isInfiniteProjection_iff_exists.mp (h p hp hp0)
    exact ⟨q, hq, ⟨hqp, hne⟩, heq.symm⟩

/-- **No infinite projection is minimal** (`ArticleQuantumContextualLogic.tex`, Section V,
lines 479–482, and Section VI, line 488):
if $p \in P(\mathfrak{A})$ is Murray–von Neumann infinite ($\exists q \in P(\mathfrak{A}),
q <_{\mathrm{proj}} p \wedge q \sim p$), then $p$ cannot be a minimal projection
(`¬ IsMinimalProjection p`), because $q \sim p$ and $p \neq 0$ force $q \neq 0$ while
$q <_{\mathrm{proj}} p$ forces $q \neq p$. -/
theorem not_isMinimalProjection_of_isInfiniteProjection {M : Type*}
    [NonUnitalSemiring M] [StarRing M] {p : M} (hp : IsInfiniteProjection p) :
    ¬ IsMinimalProjection p := by
  intro hmin
  obtain ⟨_, q, hq, hqp, heq, hne⟩ := isInfiniteProjection_iff_exists.mp hp
  rcases hmin.eq_zero_or_eq_of_projLe hq hqp with rfl | hqp_eq
  · exact hmin.ne_zero ((murrayVonNeumannEquiv_zero_left_iff hmin.isStarProjection).mp heq.symm)
  · exact hne hqp_eq

/-- **Absence of minimal projections (sharp states) in Type III algebras**
(`ArticleQuantumContextualLogic.tex`, Section V, lines 479–482, and Section VI, lines 488–489):
any $*$-ring $\mathfrak{A}$ in which every nonzero projection $p \in P(\mathfrak{A})$ satisfies
$\exists q \in P(\mathfrak{A}), q <_{\mathrm{proj}} p \wedge q \sim p$
(`HasAllNonzeroProjectionsInfinite`) has **no minimal projections** (`StarProjection.IsDiffuse M`).
-/
theorem isDiffuse_of_hasAllNonzeroProjectionsInfinite {M : Type*}
    [NonUnitalSemiring M] [StarRing M] (hIII : HasAllNonzeroProjectionsInfinite M) :
    IsDiffuse M := by
  intro p hmin
  have hinf : IsInfiniteProjection p :=
    (hasAllNonzeroProjectionsInfinite_iff M).mp hIII p hmin.isStarProjection hmin.ne_zero
  exact not_isMinimalProjection_of_isInfiniteProjection hinf hmin

/-- In any Type III factor `(M, D)` (`StarProjection.IsTypeIIIFactor M D`), every nonzero
projection $p \in P(M)$ has dimension $D(p) = \infty$. -/
theorem isTypeIIIFactor_apply_eq_top_of_ne_zero {M : Type*}
    [Add M] [Mul M] [Star M] [Zero M] [One M] {D : M → ℝ≥0∞}
    (hIII : IsTypeIIIFactor M D) {p : M} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    D p = ⊤ := by
  have hmem : D p ∈ typeIIIRange := by
    rw [← hIII.2.2]
    exact ⟨p, hp, rfl⟩
  rcases mem_typeIIIRange_iff.mp hmem with h0 | htop
  · exact False.elim (hp0 ((hIII.2.1.eq_zero_iff hp).mp h0))
  · exact htop

end TypeIIIVonNeumannAlgebras

end Papers.arxiv_2603_29028
