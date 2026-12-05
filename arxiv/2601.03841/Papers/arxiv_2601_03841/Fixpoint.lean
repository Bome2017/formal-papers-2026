module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuele Pollaci, "Fixpoint Semantics for
   DatalogMTL with Negation", EPTCS 439, 2026, pp. 263-277, arXiv:2601.03841,
   https://arxiv.org/abs/2601.03841v1 (doi:10.4204/EPTCS.439.19). Original paper copyright (c)
   2026 S. Pollaci, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2601_03841.Semantics

/-!
# Approximation Fixpoint Semantics for DatalogMTL$^\neg$ (`arXiv:2601.03841v1`)

Formalizes Section 4 of Samuele Pollaci, *Fixpoint Semantics for DatalogMTL with Negation*
(EPTCS 439, 2026, pp. 263–277; `arXiv:2601.03841v1`), strictly scoped inside
`namespace Papers.arxiv_2601_03841`:

1. **Complete Lattice and Precision Monotonicity (`interpretationCompleteLattice`,
   `MetricAtom.evalThreeVal_mono_precision`, `evalThreeValBody_mono_precision`)**:
   - The space of two-valued interpretations $\langle \mathbb{I}, \subseteq \rangle$ is a complete
     lattice, hence $\mathbb{I}^c$ (`Order.ConsistentPair (Interpretation Pred T Const)`) is a
     chain-complete approximation space.
   - Three-valued evaluation of metric atoms, negated literals, and conjunctive rule bodies is
     monotone with respect to the precision order $\le_p$ (`MetricAtom.evalTwoVal_mono` in
     `Papers/arxiv_2601_03841/TwoValSemantics.lean` covers the two-valued case).
2. **Consistent Approximator Theorem (`threeValImmedHom`,
   `isConsistentApproximator_threeValImmed`)**:
   - The three-valued immediate consequence operator $\Psi_{\mathcal{D}, \Pi}$ is precision
     monotone and agrees with $T_{\mathcal{D}, \Pi}$ on exact pairs, making it a consistent
     approximator of $T_{\mathcal{D}, \Pi}$.
3. **AFT Model Semantics (`IsThreeValSupportedModel`, `IsThreeValStableModel`,
   `kripkeKleeneModel`, `wellFoundedModel`, `IsTwoValStableModel`)**:
   - Three-valued supported, three-valued stable, Kripke–Kleene, well-founded, and two-valued
     stable models of $\mathcal{D}$ and $\Pi$, together with existence, leastness, and interval
     revision characterizations.

## Main declarations

- `interpretationCompleteLattice`, `mem_sSup_interpretation_iff`,
  `mem_sInf_interpretation_iff`: complete lattice structure of $\mathbb{I}$.
- `MetricAtom.evalThreeVal_mono_precision`, `BodyLit.evalThreeVal_mono_precision`,
  `evalThreeValBody_mono_precision`: precision monotonicity of three-valued evaluation.
- `threeValImmed_mono`, `threeValImmedHom`, `threeValImmed_exact`,
  `isConsistentApproximator_threeValImmed`, `isExactApproximator_threeValImmed`: consistent
  approximator theorem.
- `IsThreeValSupportedModel`, `IsThreeValStableModel`, `kripkeKleeneModel`,
  `wellFoundedModel`, `IsTwoValStableModel`, `isTwoValStableModel_iff_least_prefixpt`:
  AFT-induced model semantics and leastness theorems.

## Source correspondence

- `main.tex` (`arXiv:2601.03841v1`, Section 4):
  - `\label{prop:lattice}` (`interpretationCompleteLattice`)
  - `\label{lemma:twomonotonicity}` (`MetricAtom.evalTwoVal_mono` in
    `Papers/arxiv_2601_03841/TwoValSemantics.lean`)
  - `\label{lemma:monotonicity}` (`MetricAtom.evalThreeVal_mono_precision`,
    `BodyLit.evalThreeVal_mono_precision`, `evalThreeValBody_mono_precision`)
  - `\label{thm:consistentapprox}` (`threeValImmedHom`, `isConsistentApproximator_threeValImmed`)
  - `\label{def:models}` (`IsThreeValSupportedModel`, `IsThreeValStableModel`,
    `kripkeKleeneModel`, `wellFoundedModel`, `IsTwoValStableModel`)
-/

public section

namespace Papers.arxiv_2601_03841

open PaperLib

section LatticeAndMonotonicity

/-- The space of two-valued interpretations $\langle \mathbb{I}, \subseteq \rangle$ is a
complete lattice. -/
@[instance_reducible]
def interpretationCompleteLattice (Pred : ℕ → Type*) (T Const : Type*) :
    CompleteLattice (Interpretation Pred T Const) :=
  inferInstance

/-- Membership in the supremum `sSup S` of a family of two-valued interpretations. -/
lemma mem_sSup_interpretation_iff {Pred : ℕ → Type*} {T Const : Type*}
    (S : Set (Interpretation Pred T Const)) (t : T) (a : RelAtom Pred Const) :
    a ∈ sSup S t ↔ ∃ I ∈ S, a ∈ I t := by
  constructor
  · intro ha
    by_contra hno
    push Not at hno
    let U : Interpretation Pred T Const := fun s ↦ { b | b ∈ sSup S s ∧ (s = t → b ≠ a) }
    have hle : sSup S ≤ U := sSup_le fun I hI s b hb ↦
      ⟨le_sSup hI s hb, fun hst hba ↦ hno I hI (hst ▸ hba ▸ hb)⟩
    exact (hle t ha).2 rfl rfl
  · rintro ⟨I, hI, ha⟩
    exact le_sSup hI t ha

/-- Membership in the infimum `sInf S` of a family of two-valued interpretations. -/
lemma mem_sInf_interpretation_iff {Pred : ℕ → Type*} {T Const : Type*}
    (S : Set (Interpretation Pred T Const)) (t : T) (a : RelAtom Pred Const) :
    a ∈ sInf S t ↔ ∀ I ∈ S, a ∈ I t := by
  constructor
  · intro ha I hI
    exact sInf_le hI t ha
  · intro ha
    let L : Interpretation Pred T Const := fun s ↦ { b | b ∈ sInf S s ∨ (s = t ∧ b = a) }
    have hle : L ≤ sInf S := le_sInf fun I hI s b hb ↦ by
      rcases hb with hb | ⟨rfl, rfl⟩
      · exact sInf_le hI s hb
      · exact ha I hI
    exact hle t (Or.inr ⟨rfl, rfl⟩)

variable {Pred : ℕ → Type*} {T Const : Type*} [LinearOrder T] [AddCommGroup T]

/-- Precision monotonicity for three-valued evaluation of a ground metric atom:
if $\mathcal{I} \le_p \mathcal{J}$, then
$\llbracket M \rrbracket(\mathcal{I}, t) \le_p \llbracket M \rrbracket(\mathcal{J}, t)$. -/
theorem MetricAtom.evalThreeVal_mono_precision (m : MetricAtom Pred T Const)
    {I J : Order.ConsistentPair (Interpretation Pred T Const)} (hIJ : I ≤ J) (t : T) :
    m.evalThreeVal I t ≤ m.evalThreeVal J t := by
  have hcoord := Order.ConsistentPair.le_iff.mp hIJ
  rw [Order.ConsistentPair.le_iff, fst_evalThreeVal, fst_evalThreeVal,
    snd_evalThreeVal, snd_evalThreeVal]
  exact ⟨m.evalTwoVal_mono hcoord.1 t, m.evalTwoVal_mono hcoord.2 t⟩

/-- Precision monotonicity for three-valued evaluation of a body literal:
if $\mathcal{I} \le_p \mathcal{J}$, then
$\llbracket E \rrbracket(\mathcal{I}, t) \le_p \llbracket E \rrbracket(\mathcal{J}, t)$. -/
theorem BodyLit.evalThreeVal_mono_precision (e : BodyLit Pred T Const)
    {I J : Order.ConsistentPair (Interpretation Pred T Const)} (hIJ : I ≤ J) (t : T) :
    e.evalThreeVal I t ≤ e.evalThreeVal J t := by
  cases e with
  | pos m => exact m.evalThreeVal_mono_precision hIJ t
  | neg m =>
    have hm := Order.ConsistentPair.le_iff.mp (m.evalThreeVal_mono_precision hIJ t)
    rw [MetricAtom.fst_evalThreeVal, MetricAtom.fst_evalThreeVal,
      MetricAtom.snd_evalThreeVal, MetricAtom.snd_evalThreeVal] at hm
    rw [Order.ConsistentPair.le_iff, fst_evalThreeVal_neg, fst_evalThreeVal_neg,
      snd_evalThreeVal_neg, snd_evalThreeVal_neg]
    refine ⟨?_, ?_⟩
    · rw [Bool.le_iff_imp, Bool.not_eq_true', Bool.not_eq_true']
      intro hJ
      exact le_bot_iff.mp (hm.2.trans hJ.le)
    · rw [Bool.le_iff_imp, Bool.not_eq_true', Bool.not_eq_true']
      intro hI
      exact le_bot_iff.mp (hm.1.trans hI.le)

/-- Precision monotonicity for three-valued evaluation of a conjunctive rule body:
if $\mathcal{I} \le_p \mathcal{J}$, then
$\llbracket B \rrbracket(\mathcal{I}, t) \le_p \llbracket B \rrbracket(\mathcal{J}, t)$. -/
theorem evalThreeValBody_mono_precision (B : List (BodyLit Pred T Const))
    {I J : Order.ConsistentPair (Interpretation Pred T Const)} (hIJ : I ≤ J) (t : T) :
    evalThreeValBody B I t ≤ evalThreeValBody B J t := by
  rw [Order.ConsistentPair.le_iff]
  refine ⟨?_, ?_⟩
  · rw [Bool.le_iff_imp, evalThreeValBody_fst_eq_true_iff, evalThreeValBody_fst_eq_true_iff]
    rintro ⟨hpos, hneg⟩
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · have hm_le := (Order.ConsistentPair.le_iff.mp
        ((BodyLit.pos m).evalThreeVal_mono_precision hIJ t)).1
      rw [BodyLit.fst_evalThreeVal_pos, BodyLit.fst_evalThreeVal_pos] at hm_le
      exact top_le_iff.mp ((hpos m hm).symm.trans_le hm_le)
    · have hm_le := (Order.ConsistentPair.le_iff.mp
        ((BodyLit.neg m).evalThreeVal_mono_precision hIJ t)).1
      rw [BodyLit.fst_evalThreeVal_neg, BodyLit.fst_evalThreeVal_neg] at hm_le
      have hneg_t : !(m.evalTwoVal J.snd t) = true :=
        top_le_iff.mp ((by simp [hneg m hm] : !(m.evalTwoVal I.snd t) = true).symm.trans_le hm_le)
      simpa using hneg_t
  · rw [Bool.le_iff_imp, evalThreeValBody_snd_eq_true_iff, evalThreeValBody_snd_eq_true_iff]
    rintro ⟨hpos, hneg⟩
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · have hm_le := (Order.ConsistentPair.le_iff.mp
        ((BodyLit.pos m).evalThreeVal_mono_precision hIJ t)).2
      rw [BodyLit.snd_evalThreeVal_pos, BodyLit.snd_evalThreeVal_pos] at hm_le
      exact top_le_iff.mp ((hpos m hm).symm.trans_le hm_le)
    · have hm_le := (Order.ConsistentPair.le_iff.mp
        ((BodyLit.neg m).evalThreeVal_mono_precision hIJ t)).2
      rw [BodyLit.snd_evalThreeVal_neg, BodyLit.snd_evalThreeVal_neg] at hm_le
      have hneg_t : !(m.evalTwoVal I.fst t) = true :=
        top_le_iff.mp ((by simp [hneg m hm] : !(m.evalTwoVal J.fst t) = true).symm.trans_le hm_le)
      simpa using hneg_t

end LatticeAndMonotonicity

section ConsistentApproximator

variable {Pred : ℕ → Type*} {T Const Var : Type*} [LinearOrder T] [AddCommGroup T]
  [DecidableEq Var]

/-- The three-valued immediate consequence operator $\Psi_{\mathcal{D}, \Pi}$ is monotone with
respect to the precision order $\le_p$. -/
theorem threeValImmed_mono (D : Dataset Pred T Const) (P : Program Pred T Const Var) :
    Monotone (threeValImmed D P) := by
  intro I J hIJ
  rw [Order.ConsistentPair.le_iff, fst_threeValImmed, fst_threeValImmed,
    snd_threeValImmed, snd_threeValImmed]
  refine ⟨fun t a ha ↦ ?_, fun t a ha ↦ ?_⟩
  · rw [mem_threeValImmed₁_iff] at ha ⊢
    rcases ha with hD | ⟨g, hg, t', hB, hexp⟩
    · exact Or.inl hD
    · refine Or.inr ⟨g, hg, t', ?_, hexp⟩
      have hB_le := (Order.ConsistentPair.le_iff.mp
        (evalThreeValBody_mono_precision g.bodyLits hIJ t')).1
      rw [hB, fst_threeValTrue] at hB_le
      have hfst : (evalThreeValBody g.bodyLits J t').fst = true := top_le_iff.mp hB_le
      exact Order.ConsistentPair.ext hfst
        (top_le_iff.mp (hfst.symm.trans_le (evalThreeValBody g.bodyLits J t').le_coord))
  · rw [mem_threeValImmed₂_iff] at ha ⊢
    rcases ha with hD | ⟨g, hg, t', hB, hexp⟩
    · exact Or.inl hD
    · refine Or.inr ⟨g, hg, t', ?_, hexp⟩
      have hB_le := (Order.ConsistentPair.le_iff.mp
        (evalThreeValBody_mono_precision g.bodyLits hIJ t')).2
      have hJsnd : (evalThreeValBody g.bodyLits J t').snd = true := by
        rcases eq_threeVal_cases (evalThreeValBody g.bodyLits J t') with h | h | h
        · exact absurd h hB
        · rw [h, snd_threeValUndef]
        · rw [h, snd_threeValTrue]
      rw [hJsnd] at hB_le
      have hIsnd : (evalThreeValBody g.bodyLits I t').snd = true := top_le_iff.mp hB_le
      intro hIfalse
      rw [hIfalse, snd_threeValFalse] at hIsnd
      cases hIsnd

/-- Bundled $\le_p$-monotone operator
$\Psi_{\mathcal{D}, \Pi} : \mathbb{I}^c \to_o \mathbb{I}^c$. -/
@[expose] def threeValImmedHom (D : Dataset Pred T Const) (P : Program Pred T Const Var) :
    Order.ConsistentPair (Interpretation Pred T Const) →o
      Order.ConsistentPair (Interpretation Pred T Const) where
  toFun := threeValImmed D P
  monotone' := threeValImmed_mono D P

/-- Evaluation of `threeValImmedHom`. -/
@[simp, grind =]
lemma threeValImmedHom_apply (D : Dataset Pred T Const) (P : Program Pred T Const Var)
    (I : Order.ConsistentPair (Interpretation Pred T Const)) :
    threeValImmedHom D P I = threeValImmed D P I :=
  rfl

/-- On every exact interpretation $(I, I)$, the three-valued immediate consequence operator
$\Psi_{\mathcal{D}, \Pi}(I, I)$ equals $(T_{\mathcal{D}, \Pi}(I), T_{\mathcal{D}, \Pi}(I))$. -/
theorem threeValImmed_exact (D : Dataset Pred T Const) (P : Program Pred T Const Var)
    (I : Interpretation Pred T Const) :
    threeValImmed D P (Order.ConsistentPair.exact I) =
      Order.ConsistentPair.exact (twoValImmed D P I) := by
  apply Order.ConsistentPair.ext
  · funext t
    ext a
    rw [fst_threeValImmed]
    rw [Order.ConsistentPair.fst_exact (twoValImmed D P I)]
    rw [mem_threeValImmed₁_iff, mem_twoValImmed_iff]
    have hT : threeValTrue = Order.ConsistentPair.exact true := rfl
    simp only [evalThreeValBody_exact, hT, Order.ConsistentPair.exact_inj]
  · funext t
    ext a
    rw [snd_threeValImmed]
    rw [Order.ConsistentPair.snd_exact (twoValImmed D P I)]
    rw [mem_threeValImmed₂_iff, mem_twoValImmed_iff]
    have hF : threeValFalse = Order.ConsistentPair.exact false := rfl
    simp only [evalThreeValBody_exact, hF, ne_eq, Order.ConsistentPair.exact_inj,
      Bool.not_eq_false]

/-- The three-valued immediate consequence operator $\Psi_{\mathcal{D}, \Pi}$ is a consistent
approximator of the two-valued immediate consequence operator $T_{\mathcal{D}, \Pi}$. -/
theorem isConsistentApproximator_threeValImmed (D : Dataset Pred T Const)
    (P : Program Pred T Const Var) :
    Order.IsConsistentApproximator (threeValImmedHom D P) (twoValImmed D P) :=
  fun I ↦ threeValImmed_exact D P I

/-- The three-valued immediate consequence operator $\Psi_{\mathcal{D}, \Pi}$ is an exact
approximator on $\mathbb{I}^c$. -/
theorem isExactApproximator_threeValImmed (D : Dataset Pred T Const)
    (P : Program Pred T Const Var) :
    Order.IsExactApproximator (threeValImmedHom D P) :=
  (isConsistentApproximator_threeValImmed D P).isExactApproximator

end ConsistentApproximator

section AFTModels

variable {Pred : ℕ → Type*} {T Const Var : Type*} [LinearOrder T] [AddCommGroup T]
  [DecidableEq Var]

/-- A consistent pair $\mathcal{I} \in \mathbb{I}^c$ is a **three-valued supported model** of
$\mathcal{D}$ and $\Pi$ iff $\mathcal{I}$ is a fixpoint of $\Psi_{\mathcal{D}, \Pi}$. -/
def IsThreeValSupportedModel (I : Order.ConsistentPair (Interpretation Pred T Const))
    (D : Dataset Pred T Const) (P : Program Pred T Const Var) : Prop :=
  Order.IsSupportedFixpoint (threeValImmedHom D P) I

/-- Unfolding characterization of `IsThreeValSupportedModel`. -/
@[simp, grind =]
lemma isThreeValSupportedModel_iff (I : Order.ConsistentPair (Interpretation Pred T Const))
    (D : Dataset Pred T Const) (P : Program Pred T Const Var) :
    IsThreeValSupportedModel I D P ↔ threeValImmed D P I = I :=
  Iff.rfl

/-- A consistent pair $\mathcal{I} \in \mathbb{I}^c$ is a **three-valued stable model** of
$\mathcal{D}$ and $\Pi$ iff $\mathcal{I}$ is a stable fixpoint of $\Psi_{\mathcal{D}, \Pi}$. -/
def IsThreeValStableModel (I : Order.ConsistentPair (Interpretation Pred T Const))
    (D : Dataset Pred T Const) (P : Program Pred T Const Var) : Prop :=
  Order.IsStableFixpoint (threeValImmedHom D P) I

/-- Unfolding characterization of `IsThreeValStableModel`. -/
@[simp, grind =]
lemma isThreeValStableModel_iff (I : Order.ConsistentPair (Interpretation Pred T Const))
    (D : Dataset Pred T Const) (P : Program Pred T Const Var) :
    IsThreeValStableModel I D P ↔ Order.IsStableFixpoint (threeValImmedHom D P) I :=
  Iff.rfl

/-- The **Kripke–Kleene model** of $\mathcal{D}$ and $\Pi$: the $\le_p$-least fixpoint of
$\Psi_{\mathcal{D}, \Pi}$. -/
@[expose]
noncomputable def kripkeKleeneModel (D : Dataset Pred T Const) (P : Program Pred T Const Var) :
    Order.ConsistentPair (Interpretation Pred T Const) :=
  Order.kripkeKleeneFixpoint (threeValImmedHom D P)

/-- Definitional characterization of `kripkeKleeneModel`. -/
lemma kripkeKleeneModel_def (D : Dataset Pred T Const) (P : Program Pred T Const Var) :
    kripkeKleeneModel D P = Order.kripkeKleeneFixpoint (threeValImmedHom D P) :=
  rfl

/-- The **well-founded model** of $\mathcal{D}$ and $\Pi$: the unique $\le_p$-least three-valued
stable model of $\mathcal{D}$ and $\Pi$. -/
@[expose]
noncomputable def wellFoundedModel (D : Dataset Pred T Const) (P : Program Pred T Const Var) :
    Order.ConsistentPair (Interpretation Pred T Const) :=
  Order.wellFoundedFixpoint (threeValImmedHom D P) (isExactApproximator_threeValImmed D P)

/-- Definitional characterization of `wellFoundedModel`. -/
lemma wellFoundedModel_def (D : Dataset Pred T Const) (P : Program Pred T Const Var) :
    wellFoundedModel D P =
      Order.wellFoundedFixpoint (threeValImmedHom D P)
        (isExactApproximator_threeValImmed D P) :=
  rfl

/-- A two-valued interpretation $I \in \mathbb{I}$ is a **two-valued stable model** of
$\mathcal{D}$ and $\Pi$ iff $I$ is a two-valued model of $\mathcal{D}$ and $\Pi$ and $(I, I)$ is
a three-valued stable model of $\mathcal{D}$ and $\Pi$. -/
def IsTwoValStableModel (I : Interpretation Pred T Const)
    (D : Dataset Pred T Const) (P : Program Pred T Const Var) : Prop :=
  IsTwoValModel I D P ∧ IsThreeValStableModel (Order.ConsistentPair.exact I) D P

/-- Unfolding characterization of `IsTwoValStableModel`. -/
@[simp, grind =]
lemma isTwoValStableModel_iff (I : Interpretation Pred T Const)
    (D : Dataset Pred T Const) (P : Program Pred T Const Var) :
    IsTwoValStableModel I D P ↔
      IsTwoValModel I D P ∧ IsThreeValStableModel (Order.ConsistentPair.exact I) D P :=
  Iff.rfl

/-- `kripkeKleeneModel D P` is a three-valued supported model of `D` and `P`. -/
theorem isThreeValSupportedModel_kripkeKleeneModel (D : Dataset Pred T Const)
    (P : Program Pred T Const Var) :
    IsThreeValSupportedModel (kripkeKleeneModel D P) D P :=
  Order.isSupportedFixpoint_kripkeKleeneFixpoint (threeValImmedHom D P)

/-- `kripkeKleeneModel D P` is the $\le_p$-least three-valued supported model of `D` and `P`. -/
theorem isLeast_isThreeValSupportedModel_kripkeKleeneModel (D : Dataset Pred T Const)
    (P : Program Pred T Const Var) :
    IsLeast { I : Order.ConsistentPair (Interpretation Pred T Const) |
      IsThreeValSupportedModel I D P } (kripkeKleeneModel D P) :=
  Order.isLeast_isSupportedFixpoint_kripkeKleeneFixpoint (threeValImmedHom D P)

/-- `wellFoundedModel D P` is a three-valued stable model of `D` and `P`. -/
theorem isThreeValStableModel_wellFoundedModel (D : Dataset Pred T Const)
    (P : Program Pred T Const Var) :
    IsThreeValStableModel (wellFoundedModel D P) D P :=
  Order.isStableFixpoint_wellFoundedFixpoint (threeValImmedHom D P)
    (isExactApproximator_threeValImmed D P)

/-- `wellFoundedModel D P` is the $\le_p$-least three-valued stable model of `D` and `P`. -/
theorem isLeast_isThreeValStableModel_wellFoundedModel (D : Dataset Pred T Const)
    (P : Program Pred T Const Var) :
    IsLeast { I : Order.ConsistentPair (Interpretation Pred T Const) |
      IsThreeValStableModel I D P } (wellFoundedModel D P) :=
  Order.isLeast_isStableFixpoint_wellFoundedFixpoint (threeValImmedHom D P)
    (isExactApproximator_threeValImmed D P)

/-- The Kripke–Kleene model always approximates the well-founded model under $\le_p$. -/
theorem kripkeKleeneModel_le_wellFoundedModel (D : Dataset Pred T Const)
    (P : Program Pred T Const Var) :
    kripkeKleeneModel D P ≤ wellFoundedModel D P :=
  Order.kripkeKleeneFixpoint_le_wellFoundedFixpoint (threeValImmedHom D P)
    (isExactApproximator_threeValImmed D P)

/-- A two-valued interpretation $I$ is a two-valued stable model of $\mathcal{D}$ and $\Pi$ iff
$(I, I)$ is a three-valued stable model of $\mathcal{D}$ and $\Pi$. -/
theorem isTwoValStableModel_iff_isThreeValStableModel_exact (I : Interpretation Pred T Const)
    (D : Dataset Pred T Const) (P : Program Pred T Const Var) :
    IsTwoValStableModel I D P ↔ IsThreeValStableModel (Order.ConsistentPair.exact I) D P := by
  rw [isTwoValStableModel_iff]
  refine ⟨And.right, fun hst ↦ ⟨?_, hst⟩⟩
  rw [isTwoValModel_iff_prefixpt]
  have hfix := ((Order.isStableFixpoint_iff (threeValImmedHom D P)
    (Order.ConsistentPair.exact I)).mp
      ((isThreeValStableModel_iff (Order.ConsistentPair.exact I) D P).mp hst)).1
  rw [threeValImmedHom_apply, threeValImmed_exact, Order.ConsistentPair.exact_inj] at hfix
  exact hfix.le

/-- Monotonicity of `threeValImmed₁` in its first argument. -/
lemma threeValImmed₁_mono_left (D : Dataset Pred T Const) (P : Program Pred T Const Var)
    {I₁ I₁' I₂ : Interpretation Pred T Const} (h : I₁ ≤ I₁') :
    threeValImmed₁ D P I₁ I₂ ≤ threeValImmed₁ D P I₁' I₂ := by
  intro t a ha
  rw [mem_threeValImmed₁_apply] at ha ⊢
  rcases ha with hD | ⟨g, hg, t', hpos, hneg, hexp⟩
  · exact Or.inl hD
  · refine Or.inr ⟨g, hg, t', fun m hm ↦ ?_, hneg, hexp⟩
    exact top_le_iff.mp ((hpos m hm).symm.trans_le (m.evalTwoVal_mono h t'))

/-- Interval invariance of `threeValImmed₁ D P · I` on `Set.Iic I` when `I` is a fixpoint of
`twoValImmed D P`. -/
lemma threeValImmed₁_maps_Iic_of_model (D : Dataset Pred T Const) (P : Program Pred T Const Var)
    {I Z : Interpretation Pred T Const} (hfix : twoValImmed D P I ≤ I) (hZ : Z ≤ I) :
    threeValImmed₁ D P Z I ≤ I := by
  have h1 : threeValImmed₁ D P Z I ≤ threeValImmed₁ D P I I :=
    threeValImmed₁_mono_left D P hZ
  have h2 : threeValImmed₁ D P I I = twoValImmed D P I := by
    have h := congrArg Order.ConsistentPair.fst (threeValImmed_exact D P I)
    rwa [fst_threeValImmed, Order.ConsistentPair.fst_exact, Order.ConsistentPair.snd_exact] at h
  exact h1.trans (h2 ▸ hfix)

/-- Characterization of two-valued stable models as fixpoints of $T_{\mathcal{D}, \Pi}$ that
are minimal pre-fixpoints of $\Psi_{\mathcal{D}, \Pi}^1(\cdot, I)$ below $I$. -/
theorem isTwoValStableModel_iff_least_prefixpt (I : Interpretation Pred T Const)
    (D : Dataset Pred T Const) (P : Program Pred T Const Var) :
    IsTwoValStableModel I D P ↔
      twoValImmed D P I = I ∧
        ∀ Z : Interpretation Pred T Const,
          Z ≤ I → threeValImmed₁ D P Z I ≤ Z → I ≤ Z := by
  rw [isTwoValStableModel_iff_isThreeValStableModel_exact, isThreeValStableModel_iff,
    Order.isStableFixpoint_exact_iff (isConsistentApproximator_threeValImmed D P) I]
  simp only [Order.ConsistentPair.lowerEval_def, threeValImmedHom_apply, fst_threeValImmed,
    Order.ConsistentPair.fst_mk', Order.ConsistentPair.snd_mk']

end AFTModels

end Papers.arxiv_2601_03841
