module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Roque Freire, Manuel António
   Martins, "Regular non-normal modal classicalities", arXiv:2602.20287,
   https://arxiv.org/abs/2602.20287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20287.FourValuedCompleteness
public import Papers.arxiv_2602_20287.FourEightDefs

/-!
# Four-Eight Modal Proof Calculi and Classical $K$ Preservation

This module formalizes the Hilbert-style proof systems for the four-eight modal logic over
$\mathcal{L}^{\Box,\circ}$ under standard Lean axioms, proves that all theorems of classical
normal modal logic $K$ are preserved, develops the propositional lifting and `conjImp` /
`conjNonempty` deduction calculus, and establishes syntactic non-contradiction of
`IsModalBallTheorem`.

## Main declarations

- `Papers.arxiv_2602_20287.LiteralModalProves`: the literal rule system printed in the source
  text (with un-repaired `(FC)` and global-premise `(IN)`).
- `Papers.arxiv_2602_20287.IsModalBallTheorem`,
  `Papers.arxiv_2602_20287.ModalBallProves`: theoremhood and global syntactic consequence in
  the sound and complete $(8\text{-}4)$ modal proof system.
- `Papers.arxiv_2602_20287.IsKTheorem`,
  `Papers.arxiv_2602_20287.isModalBallTheorem_toModalBallFormula`: preservation of all theorems
  of classical normal modal logic $K$.
- `Papers.arxiv_2602_20287.isModalBallTheorem_conjImp_of_b4Proves`,
  `Papers.arxiv_2602_20287.modalBallProves_neg_conjNonempty_iff`: propositional lifting and
  iterated-implication / conjunction duality.
- `Papers.arxiv_2602_20287.not_isModalBallTheorem_and_neg`: syntactic consistency of
  `IsModalBallTheorem`.

## Source correspondence

- `main.tex` (`arXiv:2602.20287v1`, Section 4
  `\label{sec:four-eight-logics}`):
  - Rules `(CLM)`–`(IN)` (`\label{clmodal}`–`\label{introduction-necessity}`, lines 443–455):
    `LiteralModalProves`, `IsModalBallTheorem`, `ModalBallProves`.
  - Theorem 4.1 (`\label{ktheorems}`, lines 457–463): `IsKTheorem`,
    `isModalBallTheorem_toModalBallFormula`.

## Formalization Notes

- See `README.md#formalization-notes` and `FourEightCounterexamples.lean` for counterexamples to
  literal `(FC)` and
  global-premise `(IN)` in `LiteralModalProves` and verification of `ModalBallProves`.
-/

public section

namespace Papers.arxiv_2602_20287

universe u

/-! ### Proof calculi: literal rules, $(8\text{-}4)$ modal system, and $K$ preservation -/

/-- The literal modal consequence relation printed in the source text (including un-repaired
`(FC)` and global-premise `(IN)`). -/
inductive LiteralModalProves {Var : Type u} :
    Set (ModalBallFormula Var) → ModalBallFormula Var → Prop
  /-- Hypothesis rule $\varphi \in S \implies S \vdash \varphi$. -/
  | hyp {S : Set (ModalBallFormula Var)} {φ : ModalBallFormula Var} :
      φ ∈ S → LiteralModalProves S φ
  /-- `(CLM)` Propositional $\mathcal{B}_4^\circ$-theorem instances. -/
  | b4Subst (S : Set (ModalBallFormula Var)) (Φ : BallFormula (ModalBallFormula Var)) :
      IsB4Theorem Φ → LiteralModalProves S Φ.substModal
  /-- `(KA)` Modal distribution axiom $\Box(\varphi \to \psi) \to (\Box \varphi \to \Box \psi)$. -/
  | axKModal (S : Set (ModalBallFormula Var)) (φ ψ : ModalBallFormula Var) :
      LiteralModalProves S ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  /-- `(BB)` Ball-and-box rule $\Box \varphi, \circ \Box \varphi \vdash \Box \circ \varphi$. -/
  | ballBox {S : Set (ModalBallFormula Var)} {φ : ModalBallFormula Var} :
      LiteralModalProves S φ.box → LiteralModalProves S φ.box.ball →
        LiteralModalProves S φ.ball.box
  /-- Literal `(FC)` rule $\Diamond \varphi, \Diamond \neg \varphi \vdash \circ \Box \varphi$. -/
  | literalFC {S : Set (ModalBallFormula Var)} {φ : ModalBallFormula Var} :
      LiteralModalProves S φ.dia → LiteralModalProves S φ.neg.dia →
        LiteralModalProves S φ.box.ball
  /-- `(EA)` Existence rule
  $\neg \circ \Box \varphi \vdash \Diamond(\varphi \land \neg \circ \varphi) \veebar
    \Diamond(\neg \varphi \land \neg \circ \varphi)$. -/
  | existenceAx {S : Set (ModalBallFormula Var)} {φ : ModalBallFormula Var} :
      LiteralModalProves S φ.box.ball.neg →
        LiteralModalProves S ((φ.and φ.ball.neg).dia.xor (φ.neg.and φ.ball.neg).dia)
  /-- Modus ponens. -/
  | mp {S : Set (ModalBallFormula Var)} {φ ψ : ModalBallFormula Var} :
      LiteralModalProves S (φ.imp ψ) → LiteralModalProves S φ → LiteralModalProves S ψ
  /-- `(IB)` Introduction of ball on $\emptyset$-theorems. -/
  | introBall {S : Set (ModalBallFormula Var)} {φ : ModalBallFormula Var} :
      LiteralModalProves ∅ φ → LiteralModalProves S φ.ball
  /-- Literal `(IN)` rule with global premise sets $\Lambda \cup \Gamma$. -/
  | literalIN (Λ Γ : Set (ModalBallFormula Var)) (φ : ModalBallFormula Var) :
      LiteralModalProves (Λ ∪ Γ ∪ ballSet Γ) (φ.and φ.ball) →
        LiteralModalProves (Λ ∪ Γ) φ →
        LiteralModalProves (Λ ∪ boxSet Γ) φ.box

/-- Theoremhood (`S = ∅`) in the sound and complete $(8\text{-}4)$ modal proof system. -/
inductive IsModalBallTheorem {Var : Type u} : ModalBallFormula Var → Prop
  /-- `(CLM)` Substitution instances of propositional $\mathcal{B}_4^\circ$-theorems. -/
  | b4Subst (Φ : BallFormula (ModalBallFormula Var)) :
      IsB4Theorem Φ → IsModalBallTheorem Φ.substModal
  /-- `(KA)` Modal distribution $\Box(\varphi \to \psi) \to (\Box \varphi \to \Box \psi)$. -/
  | axKModal (φ ψ : ModalBallFormula Var) :
      IsModalBallTheorem ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  /-- `(BB)` Ball-and-box schema
  $(\Box \varphi \land \circ \Box \varphi) \to \Box \circ \varphi$. -/
  | ballBox (φ : ModalBallFormula Var) :
      IsModalBallTheorem ((φ.box.and φ.box.ball).imp φ.ball.box)
  /-- `(EA)` Existence schema
  $\neg \circ \Box \varphi \to (\Diamond(\varphi \land \neg \circ \varphi) \veebar
    \Diamond(\neg \varphi \land \neg \circ \varphi))$. -/
  | existenceAx (φ : ModalBallFormula Var) :
      IsModalBallTheorem
        (φ.box.ball.neg.imp ((φ.and φ.ball.neg).dia.xor (φ.neg.and φ.ball.neg).dia))
  /-- Repaired `(FC')` false-necessity certainty schema
  $(\Diamond(\varphi \land \neg \circ \varphi) \land \Diamond \neg \varphi) \to
    \circ \Box \varphi$. -/
  | falseCertainty (φ : ModalBallFormula Var) :
      IsModalBallTheorem (((φ.and φ.ball.neg).dia.and φ.neg.dia).imp φ.box.ball)
  /-- `(NB1)` Non-classical necessity lower-bound schema
  $\neg \circ \Box \varphi \to \Box(\circ \varphi \to \varphi)$. -/
  | notBallBox1 (φ : ModalBallFormula Var) :
      IsModalBallTheorem (φ.box.ball.neg.imp (φ.ball.imp φ).box)
  /-- `(NB2)` Non-designated non-classical necessity schema
  $(\neg \Box \varphi \land \neg \circ \Box \varphi) \to \Box(\varphi \to \circ \varphi)$. -/
  | notBallBox2 (φ : ModalBallFormula Var) :
      IsModalBallTheorem ((φ.box.neg.and φ.box.ball.neg).imp (φ.imp φ.ball).box)
  /-- `(NB3)` Non-classical necessity witness schema
  $(\Diamond \neg \varphi \land (\Box(\circ \varphi \to \varphi) \land
    \Box(\varphi \to \circ \varphi))) \to \neg \circ \Box \varphi$. -/
  | notBallBox3 (φ : ModalBallFormula Var) :
      IsModalBallTheorem
        ((φ.neg.dia.and ((φ.ball.imp φ).box.and (φ.imp φ.ball).box)).imp φ.box.ball.neg)
  /-- Modus ponens. -/
  | mp {φ ψ : ModalBallFormula Var} :
      IsModalBallTheorem (φ.imp ψ) → IsModalBallTheorem φ → IsModalBallTheorem ψ
  /-- `(IB)` Introduction of ball on theorems: $\vdash \varphi \implies \vdash \circ \varphi$. -/
  | introBall {φ : ModalBallFormula Var} :
      IsModalBallTheorem φ → IsModalBallTheorem φ.ball
  /-- Repaired `(IN')` introduction of necessity for finite context lists $\Gamma$. -/
  | introNec (Γ : List (ModalBallFormula Var)) (φ : ModalBallFormula Var) :
      IsModalBallTheorem
          (.conjImp (Γ ++ Γ.map ModalBallFormula.ball) (φ.and φ.ball)) →
        IsModalBallTheorem (.conjImp Γ φ) →
        IsModalBallTheorem (.conjImp (Γ.map ModalBallFormula.box) φ.box)

/-- Global syntactic consequence $S \vdash \varphi$ in the sound and complete $(8\text{-}4)$ modal
proof system. -/
inductive ModalBallProves {Var : Type u} (S : Set (ModalBallFormula Var)) :
    ModalBallFormula Var → Prop
  /-- Global premise rule $\varphi \in S \implies S \vdash \varphi$. -/
  | hyp {φ : ModalBallFormula Var} : φ ∈ S → ModalBallProves S φ
  /-- Theorem inclusion $\vdash \varphi \implies S \vdash \varphi$. -/
  | thm {φ : ModalBallFormula Var} : IsModalBallTheorem φ → ModalBallProves S φ
  /-- Modus ponens under global premises $S$. -/
  | mp {φ ψ : ModalBallFormula Var} :
      ModalBallProves S (φ.imp ψ) → ModalBallProves S φ → ModalBallProves S ψ
  /-- Repaired `(IN')` introduction of necessity under global premises $S$. -/
  | introNec (Γ : List (ModalBallFormula Var)) (φ : ModalBallFormula Var) :
      ModalBallProves S
          (.conjImp (Γ ++ Γ.map ModalBallFormula.ball) (φ.and φ.ball)) →
        ModalBallProves S (.conjImp Γ φ) →
        ModalBallProves S (.conjImp (Γ.map ModalBallFormula.box) φ.box)

@[simp, grind =]
theorem modalBallProves_empty_iff {Var : Type u} {φ : ModalBallFormula Var} :
    ModalBallProves ∅ φ ↔ IsModalBallTheorem φ := by
  refine ⟨fun h ↦ ?_, .thm⟩
  induction h with
  | hyp h => cases h
  | thm h => exact h
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | introNec Γ φ _ _ ih₁ ih₂ => exact .introNec Γ φ ih₁ ih₂

theorem ModalBallProves.mono {Var : Type u} {S₁ S₂ : Set (ModalBallFormula Var)} (h : S₁ ⊆ S₂)
    {φ : ModalBallFormula Var} (hp : ModalBallProves S₁ φ) : ModalBallProves S₂ φ := by
  induction hp with
  | hyp hm => exact .hyp (h hm)
  | thm ht => exact .thm ht
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | introNec Γ φ _ _ ih₁ ih₂ => exact .introNec Γ φ ih₁ ih₂

/-- Necessitation rule on theorems: $\vdash \varphi \implies \vdash \Box \varphi$. -/
theorem IsModalBallTheorem.nec {Var : Type u} {φ : ModalBallFormula Var}
    (h : IsModalBallTheorem φ) : IsModalBallTheorem φ.box := by
  have hball : IsModalBallTheorem φ.ball := .introBall h
  have hand_imp : IsModalBallTheorem (φ.imp (φ.ball.imp (φ.and φ.ball))) := by
    simpa using IsModalBallTheorem.b4Subst _ (.andIntro (.var φ) (.var φ.ball))
  have hand : IsModalBallTheorem (φ.and φ.ball) := .mp (.mp hand_imp h) hball
  have hnec := IsModalBallTheorem.introNec [] φ
    (by simpa [ModalBallFormula.conjImp_nil] using hand)
    (by simpa [ModalBallFormula.conjImp_nil] using h)
  simpa [ModalBallFormula.conjImp_nil] using hnec

/-- Hilbert proof system for classical normal modal logic $K$ on `ModalFormula Var`. -/
inductive IsKTheorem {Var : Type u} : ModalFormula Var → Prop
  /-- Constant truth $\top$. -/
  | topAx : IsKTheorem .top
  /-- Explosion from $\bot$: $\bot \to \varphi$. -/
  | botElim (φ : ModalFormula Var) : IsKTheorem (ModalFormula.bot.imp φ)
  /-- Classical schema $\varphi \to (\psi \to \varphi)$. -/
  | axK (φ ψ : ModalFormula Var) : IsKTheorem (φ.imp (ψ.imp φ))
  /-- Classical Frege schema
  $(\varphi \to (\psi \to \chi)) \to ((\varphi \to \psi) \to (\varphi \to \chi))$. -/
  | axS (φ ψ χ : ModalFormula Var) :
      IsKTheorem ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Conjunction left elimination. -/
  | andElimLeft (φ ψ : ModalFormula Var) : IsKTheorem ((φ.and ψ).imp φ)
  /-- Conjunction right elimination. -/
  | andElimRight (φ ψ : ModalFormula Var) : IsKTheorem ((φ.and ψ).imp ψ)
  /-- Conjunction introduction. -/
  | andIntro (φ ψ : ModalFormula Var) : IsKTheorem (φ.imp (ψ.imp (φ.and ψ)))
  /-- Disjunction left introduction. -/
  | orIntroLeft (φ ψ : ModalFormula Var) : IsKTheorem (φ.imp (φ.or ψ))
  /-- Disjunction right introduction. -/
  | orIntroRight (φ ψ : ModalFormula Var) : IsKTheorem (ψ.imp (φ.or ψ))
  /-- Disjunction elimination. -/
  | orElim (φ ψ χ : ModalFormula Var) :
      IsKTheorem ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))
  /-- Double negation elimination. -/
  | dne (φ : ModalFormula Var) : IsKTheorem (φ.neg.neg.imp φ)
  /-- Classical reduction to absurdity. -/
  | reductio (φ ψ : ModalFormula Var) :
      IsKTheorem ((φ.imp ψ).imp ((φ.imp ψ.neg).imp φ.neg))
  /-- Explosion from $\neg \varphi$ and $\varphi$. -/
  | exFalso (φ ψ : ModalFormula Var) : IsKTheorem (φ.neg.imp (φ.imp ψ))
  /-- Excluded middle $\varphi \lor \neg \varphi$. -/
  | em (φ : ModalFormula Var) : IsKTheorem (φ.or φ.neg)
  /-- Modal distribution schema $\Box(\varphi \to \psi) \to (\Box \varphi \to \Box \psi)$. -/
  | boxDist (φ ψ : ModalFormula Var) : IsKTheorem ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  /-- Duality $\Diamond \varphi \to \neg \Box \neg \varphi$. -/
  | diaToBox (φ : ModalFormula Var) : IsKTheorem (φ.dia.imp φ.neg.box.neg)
  /-- Duality $\neg \Box \neg \varphi \to \Diamond \varphi$. -/
  | boxToDia (φ : ModalFormula Var) : IsKTheorem (φ.neg.box.neg.imp φ.dia)
  /-- Modus ponens. -/
  | mp {φ ψ : ModalFormula Var} : IsKTheorem (φ.imp ψ) → IsKTheorem φ → IsKTheorem ψ
  /-- Necessitation $\vdash_K \varphi \implies \vdash_K \Box \varphi$. -/
  | nec {φ : ModalFormula Var} : IsKTheorem φ → IsKTheorem φ.box

/-- Every theorem of classical normal modal logic $K$ is preserved as a theorem of the
$(8\text{-}4)$ modal proof system. -/
theorem isModalBallTheorem_toModalBallFormula {Var : Type u} (p₀ : Var)
    {φ : ModalFormula Var} (h : IsKTheorem φ) :
    IsModalBallTheorem (toModalBallFormula p₀ φ) := by
  induction h with
  | topAx =>
    have hem := IsModalBallTheorem.b4Subst
      ((BallFormula.var (.var p₀)).or (BallFormula.var (.var p₀)).neg) (.em _)
    simpa [ModalBallFormula.verum_def] using hem
  | botElim φ =>
    have hbot : IsB4Theorem
        (((BallFormula.var (.var p₀)).or (BallFormula.var (.var p₀)).neg).neg.imp
          (BallFormula.var (toModalBallFormula p₀ φ))) := by
      rw [← b4Proves_empty_iff, ← b4Proves_insert_iff]
      exact .ex_falso (.thm (.em _)) (.hyp (Set.mem_insert _ _)) _
    simpa [ModalBallFormula.falsum_def, ModalBallFormula.verum_def] using
      (IsModalBallTheorem.b4Subst _ hbot)
  | axK φ ψ =>
    simpa using IsModalBallTheorem.b4Subst _
      (.axK (.var (toModalBallFormula p₀ φ)) (.var (toModalBallFormula p₀ ψ)))
  | axS φ ψ χ =>
    simpa using IsModalBallTheorem.b4Subst _
      (.axS (.var (toModalBallFormula p₀ φ)) (.var (toModalBallFormula p₀ ψ))
        (.var (toModalBallFormula p₀ χ)))
  | andElimLeft φ ψ =>
    simpa using IsModalBallTheorem.b4Subst _
      (.andElimLeft (.var (toModalBallFormula p₀ φ)) (.var (toModalBallFormula p₀ ψ)))
  | andElimRight φ ψ =>
    simpa using IsModalBallTheorem.b4Subst _
      (.andElimRight (.var (toModalBallFormula p₀ φ)) (.var (toModalBallFormula p₀ ψ)))
  | andIntro φ ψ =>
    simpa using IsModalBallTheorem.b4Subst _
      (.andIntro (.var (toModalBallFormula p₀ φ)) (.var (toModalBallFormula p₀ ψ)))
  | orIntroLeft φ ψ =>
    simpa using IsModalBallTheorem.b4Subst _
      (.orIntroLeft (.var (toModalBallFormula p₀ φ)) (.var (toModalBallFormula p₀ ψ)))
  | orIntroRight φ ψ =>
    simpa using IsModalBallTheorem.b4Subst _
      (.orIntroRight (.var (toModalBallFormula p₀ φ)) (.var (toModalBallFormula p₀ ψ)))
  | orElim φ ψ χ =>
    simpa using IsModalBallTheorem.b4Subst _
      (.orElim (.var (toModalBallFormula p₀ φ)) (.var (toModalBallFormula p₀ ψ))
        (.var (toModalBallFormula p₀ χ)))
  | dne φ =>
    simpa using IsModalBallTheorem.b4Subst _ (.dne (.var (toModalBallFormula p₀ φ)))
  | reductio φ ψ =>
    simpa using IsModalBallTheorem.b4Subst _
      (.reductio (.var (toModalBallFormula p₀ φ)) (.var (toModalBallFormula p₀ ψ)))
  | exFalso φ ψ =>
    simpa using IsModalBallTheorem.b4Subst _
      (.exFalso (.var (toModalBallFormula p₀ φ)) (.var (toModalBallFormula p₀ ψ)))
  | em φ =>
    simpa using IsModalBallTheorem.b4Subst _ (.em (.var (toModalBallFormula p₀ φ)))
  | boxDist φ ψ =>
    simpa using IsModalBallTheorem.axKModal (toModalBallFormula p₀ φ) (toModalBallFormula p₀ ψ)
  | diaToBox φ =>
    have hrefl := IsModalBallTheorem.b4Subst _
      (.imp_refl (.var ((toModalBallFormula p₀ φ).dia)))
    simpa [ModalBallFormula.dia_def] using hrefl
  | boxToDia φ =>
    have hrefl := IsModalBallTheorem.b4Subst _
      (.imp_refl (.var ((toModalBallFormula p₀ φ).dia)))
    simpa [ModalBallFormula.dia_def] using hrefl
  | mp _ _ ih₁ ih₂ =>
    rw [toModalBallFormula_imp] at ih₁
    exact .mp ih₁ ih₂
  | nec _ ih =>
    simpa using ih.nec

/-! ### Propositional lifting, `conjImp` calculus, and non-contradiction of theorems -/

section ConjImpCalculus

variable {Var : Type u}

private def b4ConjImp {V : Type*} : List (BallFormula V) → BallFormula V → BallFormula V
  | [], ψ => ψ
  | α :: l, ψ => α.imp (b4ConjImp l ψ)

private def b4ConjNonempty {V : Type*} : BallFormula V → List (BallFormula V) → BallFormula V
  | α, [] => α
  | α, β :: l => α.and (b4ConjNonempty β l)

private lemma substModal_b4ConjImp (l : List (ModalBallFormula Var))
    (Ψ : BallFormula (ModalBallFormula Var)) :
    (b4ConjImp (l.map BallFormula.var) Ψ).substModal =
      ModalBallFormula.conjImp l Ψ.substModal := by
  induction l with
  | nil => simp [b4ConjImp]
  | cons α rest ih => simp [b4ConjImp, ih]

private lemma substModal_b4ConjNonempty (α : ModalBallFormula Var)
    (l : List (ModalBallFormula Var)) :
    (b4ConjNonempty (.var α) (l.map BallFormula.var)).substModal =
      ModalBallFormula.conjNonempty α l := by
  induction l generalizing α with
  | nil => simp [b4ConjNonempty]
  | cons β rest ih => simp [b4ConjNonempty, ih β]

private lemma b4Proves_b4ConjImp_iff {V : Type*} {Γ : Set (BallFormula V)}
    (l : List (BallFormula V)) (ψ : BallFormula V) :
    B4Proves Γ (b4ConjImp l ψ) ↔ B4Proves (Γ ∪ {Φ | Φ ∈ l}) ψ := by
  induction l generalizing Γ with
  | nil =>
    simp [b4ConjImp]
  | cons α rest ih =>
    simp only [b4ConjImp, ← b4Proves_insert_iff, ih]
    have heq : insert α Γ ∪ {Φ | Φ ∈ rest} = Γ ∪ {Φ | Φ ∈ α :: rest} := by
      ext x
      simp [or_assoc, or_left_comm]
    rw [heq]

private lemma b4Proves_b4ConjImp_mp {V : Type*} {Γ : Set (BallFormula V)}
    (m : List (BallFormula V)) {χ : BallFormula V}
    (hm : B4Proves Γ (b4ConjImp m χ)) (hall : ∀ Φ ∈ m, B4Proves Γ Φ) :
    B4Proves Γ χ := by
  induction m with
  | nil => exact hm
  | cons hd tl ih =>
    exact ih (.mp hm (hall hd List.mem_cons_self))
      (fun Φ hΦ ↦ hall Φ (List.mem_cons_of_mem hd hΦ))

private lemma b4Proves_b4ConjNonempty {V : Type*} {Γ : Set (BallFormula V)}
    {α : BallFormula V} {l : List (BallFormula V)}
    (hα : B4Proves Γ α) (hl : ∀ β ∈ l, B4Proves Γ β) :
    B4Proves Γ (b4ConjNonempty α l) := by
  induction l generalizing α with
  | nil => exact hα
  | cons β rest ih =>
    exact .and_intro hα (ih (hl β List.mem_cons_self)
      (fun γ hγ ↦ hl γ (List.mem_cons_of_mem β hγ)))

private lemma b4Proves_mem_of_b4ConjNonempty {V : Type*} {Γ : Set (BallFormula V)}
    {α : BallFormula V} {l : List (BallFormula V)}
    (h : B4Proves Γ (b4ConjNonempty α l)) :
    ∀ β ∈ α :: l, B4Proves Γ β := by
  induction l generalizing α with
  | nil =>
    intro β hβ
    rcases List.mem_singleton.mp hβ with rfl
    exact h
  | cons γ rest ih =>
    intro β hβ
    rcases List.mem_cons.mp hβ with rfl | hmem
    · exact .and_left h
    · exact ih (.and_right h) β hmem

private lemma substModal_b4ConjImp_general
    (l : List (BallFormula (ModalBallFormula Var)))
    (Ψ : BallFormula (ModalBallFormula Var)) :
    (b4ConjImp l Ψ).substModal =
      ModalBallFormula.conjImp (l.map BallFormula.substModal) Ψ.substModal := by
  induction l with
  | nil => simp [b4ConjImp]
  | cons Φ rest ih => simp [b4ConjImp, ih]

/-- Lifting any propositional `B4Proves` derivation from a list `l` of `BallFormula`s to an
iterated implication theorem in `IsModalBallTheorem`. -/
theorem isModalBallTheorem_conjImp_of_b4Proves {l : List (BallFormula (ModalBallFormula Var))}
    {Ψ : BallFormula (ModalBallFormula Var)}
    (h : B4Proves {Φ : BallFormula (ModalBallFormula Var) | Φ ∈ l} Ψ) :
    IsModalBallTheorem (.conjImp (l.map BallFormula.substModal) Ψ.substModal) := by
  have hb : B4Proves (∅ : Set (BallFormula (ModalBallFormula Var))) (b4ConjImp l Ψ) := by
    rw [b4Proves_b4ConjImp_iff]
    simpa using h
  have ht := IsModalBallTheorem.b4Subst _ (b4Proves_empty_iff.mp hb)
  simpa [substModal_b4ConjImp_general] using ht

theorem IsModalBallTheorem.imp_refl (φ : ModalBallFormula Var) :
    IsModalBallTheorem (φ.imp φ) := by
  simpa using IsModalBallTheorem.b4Subst _ (.imp_refl (.var φ))

theorem isModalBallTheorem_axK (φ ψ : ModalBallFormula Var) :
    IsModalBallTheorem (φ.imp (ψ.imp φ)) := by
  simpa using IsModalBallTheorem.b4Subst _ (.axK (.var φ) (.var ψ))

theorem isModalBallTheorem_axS (φ ψ χ : ModalBallFormula Var) :
    IsModalBallTheorem ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))) := by
  simpa using IsModalBallTheorem.b4Subst _ (.axS (.var φ) (.var ψ) (.var χ))

theorem ModalBallProves.and_intro {S : Set (ModalBallFormula Var)} {φ ψ : ModalBallFormula Var}
    (h₁ : ModalBallProves S φ) (h₂ : ModalBallProves S ψ) :
    ModalBallProves S (φ.and ψ) := by
  have ht : IsModalBallTheorem (φ.imp (ψ.imp (φ.and ψ))) := by
    simpa using IsModalBallTheorem.b4Subst _ (.andIntro (.var φ) (.var ψ))
  exact .mp (.mp (.thm ht) h₁) h₂

theorem ModalBallProves.and_left {S : Set (ModalBallFormula Var)} {φ ψ : ModalBallFormula Var}
    (h : ModalBallProves S (φ.and ψ)) : ModalBallProves S φ := by
  have ht : IsModalBallTheorem ((φ.and ψ).imp φ) := by
    simpa using IsModalBallTheorem.b4Subst _ (.andElimLeft (.var φ) (.var ψ))
  exact .mp (.thm ht) h

theorem ModalBallProves.and_right {S : Set (ModalBallFormula Var)} {φ ψ : ModalBallFormula Var}
    (h : ModalBallProves S (φ.and ψ)) : ModalBallProves S ψ := by
  have ht : IsModalBallTheorem ((φ.and ψ).imp ψ) := by
    simpa using IsModalBallTheorem.b4Subst _ (.andElimRight (.var φ) (.var ψ))
  exact .mp (.thm ht) h

theorem ModalBallProves.dne {S : Set (ModalBallFormula Var)} {φ : ModalBallFormula Var}
    (h : ModalBallProves S φ.neg.neg) : ModalBallProves S φ := by
  have ht : IsModalBallTheorem (φ.neg.neg.imp φ) := by
    simpa using IsModalBallTheorem.b4Subst _ (.dne (.var φ))
  exact .mp (.thm ht) h

theorem ModalBallProves.dni {S : Set (ModalBallFormula Var)} {φ : ModalBallFormula Var}
    (h : ModalBallProves S φ) : ModalBallProves S φ.neg.neg := by
  have hb : B4Proves (∅ : Set (BallFormula (ModalBallFormula Var)))
      ((BallFormula.var φ).imp (BallFormula.var φ).neg.neg) := by
    rw [← b4Proves_insert_iff]
    exact .dni (.hyp (Set.mem_insert _ _))
  have hdni : IsModalBallTheorem (φ.imp φ.neg.neg) := by
    simpa using IsModalBallTheorem.b4Subst _ (b4Proves_empty_iff.mp hb)
  exact .mp (.thm hdni) h

theorem ModalBallProves.ex_falso {S : Set (ModalBallFormula Var)} {φ : ModalBallFormula Var}
    (h₁ : ModalBallProves S φ) (h₂ : ModalBallProves S φ.neg) (ψ : ModalBallFormula Var) :
    ModalBallProves S ψ := by
  have ht : IsModalBallTheorem (φ.neg.imp (φ.imp ψ)) := by
    simpa using IsModalBallTheorem.b4Subst _ (.exFalso (.var φ) (.var ψ))
  exact .mp (.mp (.thm ht) h₂) h₁

theorem isModalBallTheorem_conjImp_mem {l : List (ModalBallFormula Var)}
    {α : ModalBallFormula Var} (hα : α ∈ l) :
    IsModalBallTheorem (.conjImp l α) := by
  have hb : B4Proves (∅ : Set (BallFormula (ModalBallFormula Var)))
      (b4ConjImp (l.map BallFormula.var) (.var α)) := by
    rw [b4Proves_b4ConjImp_iff]
    exact .hyp (Or.inr (List.mem_map_of_mem hα))
  have h := IsModalBallTheorem.b4Subst _ (b4Proves_empty_iff.mp hb)
  simpa [substModal_b4ConjImp] using h

theorem ModalBallProves.conjImp_of_proves {S : Set (ModalBallFormula Var)}
    (l : List (ModalBallFormula Var)) {ψ : ModalBallFormula Var}
    (h : ModalBallProves S ψ) : ModalBallProves S (.conjImp l ψ) := by
  induction l with
  | nil => simpa [ModalBallFormula.conjImp_nil] using h
  | cons α rest ih =>
    rw [ModalBallFormula.conjImp_cons]
    exact .mp (.thm (isModalBallTheorem_axK _ α)) ih

theorem ModalBallProves.conjImp_ap {S : Set (ModalBallFormula Var)}
    {l : List (ModalBallFormula Var)} {φ ψ : ModalBallFormula Var}
    (h₁ : ModalBallProves S (.conjImp l (φ.imp ψ)))
    (h₂ : ModalBallProves S (.conjImp l φ)) :
    ModalBallProves S (.conjImp l ψ) := by
  let F₁ := b4ConjImp (l.map BallFormula.var) ((BallFormula.var φ).imp (.var ψ))
  let F₂ := b4ConjImp (l.map BallFormula.var) (.var φ)
  let Γ₀ : Set (BallFormula (ModalBallFormula Var)) :=
    insert F₂ (insert F₁ ∅) ∪ {Φ | Φ ∈ l.map BallFormula.var}
  have hb : B4Proves (∅ : Set (BallFormula (ModalBallFormula Var)))
      (F₁.imp (F₂.imp (b4ConjImp (l.map BallFormula.var) (.var ψ)))) := by
    rw [← b4Proves_insert_iff, ← b4Proves_insert_iff, b4Proves_b4ConjImp_iff]
    change B4Proves Γ₀ (.var ψ)
    have hf : B4Proves Γ₀ F₁ :=
      .hyp (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have hx : B4Proves Γ₀ F₂ :=
      .hyp (Or.inl (Set.mem_insert _ _))
    have hmem : ∀ Φ ∈ l.map BallFormula.var, B4Proves Γ₀ Φ :=
      fun _ hm ↦ .hyp (Or.inr hm)
    exact .mp (b4Proves_b4ConjImp_mp _ hf hmem) (b4Proves_b4ConjImp_mp _ hx hmem)
  have ht := IsModalBallTheorem.b4Subst _ (b4Proves_empty_iff.mp hb)
  simp only [F₁, F₂, BallFormula.substModal_imp, substModal_b4ConjImp,
    BallFormula.substModal_var] at ht
  exact .mp (.mp (.thm ht) h₁) h₂

theorem ModalBallProves.conjImp_mp {S : Set (ModalBallFormula Var)}
    {l : List (ModalBallFormula Var)} {ψ : ModalBallFormula Var}
    (himp : ModalBallProves S (.conjImp l ψ)) (hl : ∀ α ∈ l, ModalBallProves S α) :
    ModalBallProves S ψ := by
  induction l with
  | nil => simpa [ModalBallFormula.conjImp_nil] using himp
  | cons α rest ih =>
    rw [ModalBallFormula.conjImp_cons] at himp
    exact ih (.mp himp (hl α List.mem_cons_self))
      (fun β hβ ↦ hl β (List.mem_cons_of_mem α hβ))

theorem isModalBallTheorem_imp_conjImp_swap (α : ModalBallFormula Var)
    (l : List (ModalBallFormula Var)) (ψ : ModalBallFormula Var) :
    IsModalBallTheorem ((α.imp (.conjImp l ψ)).imp (.conjImp l (α.imp ψ))) := by
  let f : BallFormula (ModalBallFormula Var) :=
    (BallFormula.var α).imp (b4ConjImp (l.map BallFormula.var) (.var ψ))
  let Γ₀ : Set (BallFormula (ModalBallFormula Var)) :=
    insert (BallFormula.var α) (insert f ∅ ∪ {Φ | Φ ∈ l.map BallFormula.var})
  have hb : B4Proves (∅ : Set (BallFormula (ModalBallFormula Var)))
      (f.imp (b4ConjImp (l.map BallFormula.var) ((BallFormula.var α).imp (.var ψ)))) := by
    rw [← b4Proves_insert_iff, b4Proves_b4ConjImp_iff, ← b4Proves_insert_iff]
    change B4Proves Γ₀ (.var ψ)
    have hα : B4Proves Γ₀ (.var α) := .hyp (Set.mem_insert _ _)
    have hf : B4Proves Γ₀ f :=
      .hyp (Set.mem_insert_of_mem _ (Or.inl (Set.mem_insert _ _)))
    exact b4Proves_b4ConjImp_mp _ (.mp hf hα)
      (fun _ hm ↦ .hyp (Set.mem_insert_of_mem _ (Or.inr hm)))
  have ht := IsModalBallTheorem.b4Subst _ (b4Proves_empty_iff.mp hb)
  simpa [f, substModal_b4ConjImp] using ht

theorem ModalBallProves.conjImp_subset {S : Set (ModalBallFormula Var)}
    {l₁ l₂ : List (ModalBallFormula Var)} (hsub : ∀ α ∈ l₁, α ∈ l₂)
    {ψ : ModalBallFormula Var} (h : ModalBallProves S (.conjImp l₁ ψ)) :
    ModalBallProves S (.conjImp l₂ ψ) := by
  induction l₁ generalizing ψ with
  | nil =>
    rw [ModalBallFormula.conjImp_nil] at h
    exact .conjImp_of_proves l₂ h
  | cons α rest ih =>
    rw [ModalBallFormula.conjImp_cons] at h
    have hsw : ModalBallProves S (.conjImp rest (α.imp ψ)) :=
      .mp (.thm (isModalBallTheorem_imp_conjImp_swap α rest ψ)) h
    have h₂ : ModalBallProves S (.conjImp l₂ (α.imp ψ)) :=
      ih (fun β hβ ↦ hsub β (List.mem_cons_of_mem α hβ)) hsw
    exact .conjImp_ap h₂ (.thm (isModalBallTheorem_conjImp_mem (hsub α List.mem_cons_self)))

/-- Equivalence between proving the negation of a nonempty conjunction and proving every formula
under `conjImp`. -/
theorem modalBallProves_neg_conjNonempty_iff {S : Set (ModalBallFormula Var)}
    (α : ModalBallFormula Var) (l : List (ModalBallFormula Var)) :
    ModalBallProves S (ModalBallFormula.conjNonempty α l).neg ↔
      ∀ ψ : ModalBallFormula Var, ModalBallProves S (.conjImp (α :: l) ψ) := by
  refine ⟨fun hneg ψ ↦ ?_, fun hall ↦ ?_⟩
  · let C := b4ConjNonempty (.var α) (l.map BallFormula.var)
    let Γ₀ : Set (BallFormula (ModalBallFormula Var)) :=
      insert C.neg ∅ ∪ {Φ | Φ ∈ (α :: l).map BallFormula.var}
    have hb : B4Proves (∅ : Set (BallFormula (ModalBallFormula Var)))
        (C.neg.imp (b4ConjImp ((α :: l).map BallFormula.var) (.var ψ))) := by
      rw [← b4Proves_insert_iff, b4Proves_b4ConjImp_iff]
      change B4Proves Γ₀ (.var ψ)
      have hc : B4Proves Γ₀ C :=
        b4Proves_b4ConjNonempty
          (.hyp (Or.inr List.mem_cons_self))
          (fun _ hm ↦ .hyp (Or.inr (List.mem_cons_of_mem (BallFormula.var α) hm)))
      exact .ex_falso hc (.hyp (Or.inl (Set.mem_insert _ _))) (.var ψ)
    have ht := IsModalBallTheorem.b4Subst _ (b4Proves_empty_iff.mp hb)
    simp only [C, BallFormula.substModal_imp, BallFormula.substModal_neg,
      substModal_b4ConjNonempty, substModal_b4ConjImp, BallFormula.substModal_var] at ht
    exact .mp (.thm ht) hneg
  · let C := b4ConjNonempty (.var α) (l.map BallFormula.var)
    let F := b4ConjImp ((α :: l).map BallFormula.var) C.neg
    let Γ₀ : Set (BallFormula (ModalBallFormula Var)) := insert F ∅
    have hb : B4Proves (∅ : Set (BallFormula (ModalBallFormula Var))) (F.imp C.neg) := by
      rw [← b4Proves_insert_iff]
      change B4Proves Γ₀ C.neg
      refine B4Proves.by_contra (Γ := Γ₀) (ψ := C) (.dne (.hyp (Set.mem_insert _ _))) ?_
      have hc : B4Proves (insert C.neg.neg Γ₀) C := .dne (.hyp (Set.mem_insert _ _))
      have hf : B4Proves (insert C.neg.neg Γ₀) F :=
        .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      exact b4Proves_b4ConjImp_mp _ hf (b4Proves_mem_of_b4ConjNonempty hc)
    have ht := IsModalBallTheorem.b4Subst _ (b4Proves_empty_iff.mp hb)
    simp only [C, F, BallFormula.substModal_imp, substModal_b4ConjImp,
      BallFormula.substModal_neg, substModal_b4ConjNonempty] at ht
    exact .mp (.thm ht) (hall (ModalBallFormula.conjNonempty α l).neg)

private noncomputable def deadEndEval : ModalBallFormula Var → Bool × Bool
  | .var _ => ⊤
  | .neg α => (deadEndEval α)ᶜ
  | .box _ => ⊤
  | .ball α => ballOp (deadEndEval α)
  | .and α β => deadEndEval α ⊓ deadEndEval β
  | .or α β => deadEndEval α ⊔ deadEndEval β

private lemma deadEndEval_substModal (Φ : BallFormula (ModalBallFormula Var)) :
    deadEndEval Φ.substModal = Φ.eval deadEndEval := by
  induction Φ with
  | var _ => simp [BallFormula.substModal_var, BallFormula.eval_var]
  | neg _ ih => simp [deadEndEval, ih]
  | ball _ ih => simp [deadEndEval, ih]
  | and _ _ ih₁ ih₂ => simp [deadEndEval, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [deadEndEval, ih₁, ih₂]

private lemma deadEndEval_conjImp_eq_top (l : List (ModalBallFormula Var))
    {ψ : ModalBallFormula Var} (hψ : deadEndEval ψ = ⊤) :
    deadEndEval (.conjImp l ψ) = ⊤ := by
  induction l with
  | nil => simpa [ModalBallFormula.conjImp_nil] using hψ
  | cons α rest ih =>
    simp [ModalBallFormula.conjImp_cons, ModalBallFormula.imp_def, deadEndEval, ih]

private lemma deadEndEval_eq_top_of_isModalBallTheorem {φ : ModalBallFormula Var}
    (h : IsModalBallTheorem φ) : deadEndEval φ = ⊤ := by
  induction h with
  | b4Subst Φ hΦ =>
    rw [deadEndEval_substModal]
    exact hΦ.eval_eq_top (by decide) deadEndEval
  | axKModal _ _ => simp [ModalBallFormula.imp_def, deadEndEval]
  | ballBox _ => simp [ModalBallFormula.imp_def, deadEndEval]
  | existenceAx _ => simp [ModalBallFormula.imp_def, ModalBallFormula.dia_def,
      ModalBallFormula.xor_def, deadEndEval]
  | falseCertainty _ => simp [ModalBallFormula.imp_def, ModalBallFormula.dia_def, deadEndEval]
  | notBallBox1 _ => simp [ModalBallFormula.imp_def, deadEndEval]
  | notBallBox2 _ => simp [ModalBallFormula.imp_def, deadEndEval]
  | notBallBox3 _ => simp [ModalBallFormula.imp_def, ModalBallFormula.dia_def, deadEndEval]
  | mp _ _ ih₁ ih₂ =>
    simp only [ModalBallFormula.imp_def, deadEndEval, ih₂, compl_top, bot_sup_eq] at ih₁
    exact ih₁
  | introBall _ ih =>
    simp [deadEndEval, ih]
  | introNec Γ ψ _ _ _ _ =>
    exact deadEndEval_conjImp_eq_top _ rfl

/-- Syntactic consistency of `IsModalBallTheorem`: no formula and its negation are simultaneously
theorems. -/
theorem not_isModalBallTheorem_and_neg (φ : ModalBallFormula Var) :
    ¬ (IsModalBallTheorem φ ∧ IsModalBallTheorem φ.neg) := by
  rintro ⟨h₁, h₂⟩
  have e₁ := deadEndEval_eq_top_of_isModalBallTheorem h₁
  have e₂ := deadEndEval_eq_top_of_isModalBallTheorem h₂
  simp [deadEndEval, e₁] at e₂

end ConjImpCalculus

end Papers.arxiv_2602_20287
