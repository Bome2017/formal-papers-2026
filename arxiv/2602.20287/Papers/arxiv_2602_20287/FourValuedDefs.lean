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

public import PaperLib.Order.BooleanAlgebra.StoneDuality
public import Mathlib.Data.Fintype.Card

/-!
# The $4^\circ$-Valued Boolean Logic: Syntax, Semantics, and Proof System

This module formalizes the syntax, algebraic ultrafilter semantics, and Hilbert-style proof
calculus of the $4^\circ$-valued Boolean logic $\mathcal{B}_4^\circ$ under standard Lean axioms.

Given any Boolean algebra $B$, the consistency operator $\circledcirc : B \to B$ (`ballOp`) maps
$\top$ and $\bot$ to $\top$ and all intermediate elements to $\bot$. Propositional formulas in
$\mathrm{Form}(\mathcal{L}^\circ)$ (`BallFormula`) are evaluated in $B$, with satisfaction and
semantic consequence determined by a Boolean ultrafilter $U$ (`Order.PFilter.IsUltrafilter`).
We formalize the deductive system $\mathcal{B}_4^\circ$ (`IsB4Theorem` and `B4Proves`), establish
the deduction theorem, finitariness, and replacement of provably equivalent formulas under
$\circ$, and define consistent sets and maximally consistent $\mathcal{B}_4^\circ$-extensions.

## Main declarations

- `Papers.arxiv_2602_20287.ballOp`: consistency operator $\circledcirc$ on a Boolean algebra.
- `Papers.arxiv_2602_20287.BallFormula`: formulas of $\mathcal{L}^\circ$ built from variables,
  $\neg$, $\circ$, $\land$, and $\lor$, with derived connectives `imp` and `iff`.
- `Papers.arxiv_2602_20287.IsBallValuation`, `Papers.arxiv_2602_20287.BallFormula.eval`:
  $B^\circ$-valuations and recursive evaluation from variable assignments.
- `Papers.arxiv_2602_20287.SatisfiesVal`, `Papers.arxiv_2602_20287.ValidInBallAlgebra`,
  `Papers.arxiv_2602_20287.SemEntails`: ultrafilter satisfaction, validity, and semantic
  consequence.
- `Papers.arxiv_2602_20287.IsB4Theorem`, `Papers.arxiv_2602_20287.B4Proves`: theoremhood and
  syntactic consequence in the $\mathcal{B}_4^\circ$ calculus (rules `(CL)`, `(DB)`, `(BR)`,
  `(BF)`, `(AwB)`, `(NwB)`, `(NB)`, `(TNB1)`, `(TNB2)`, `(BC)`, `(OV)`, and `(IB)`).
- `Papers.arxiv_2602_20287.IsB4Consistent`, `Papers.arxiv_2602_20287.IsMaxB4Extension`:
  consistent formula sets and maximally consistent $\mathcal{B}_4^\circ$-extensions.

## Source correspondence

- `main.tex` (`arXiv:2602.20287v1`, Section 2 `\label{sec_4-valued}`
  and Subsection 2.1 `\label{4-boolean}`):
  - Lines 131–136: `ballOp`.
  - Definition 2.1 (lines 139–148): `BallFormula`, `IsBallValuation`, `BallFormula.eval`,
    `BallFormula.imp`, `BallFormula.iff`.
  - Definition 2.2 (lines 152–156): `SatisfiesVal`, `ValidInBallAlgebra`, `SemEntails`.
  - Rules (i)–(xii) (`\label{lc}`–`\label{intro-ball}`, lines 165–178): `IsB4Theorem`,
    `B4Proves`.
  - Definitions 2.3–2.4 (lines 189–201): `IsB4Consistent`, `IsMaxB4Extension`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2602_20287

universe u v

/-! ### The consistency operator $\circledcirc$ on Boolean algebras -/

section BallOp

variable {B : Type v} [BooleanAlgebra B]

/-- The consistency operator $\circledcirc$ on a Boolean algebra $B$, sending $\top$ and $\bot$
to $\top$ and every other element to $\bot$. -/
noncomputable def ballOp (x : B) : B := by
  classical exact if x = ⊤ ∨ x = ⊥ then ⊤ else ⊥

@[simp, grind =]
theorem ballOp_top : ballOp (⊤ : B) = ⊤ := by
  classical simp [ballOp]

@[simp, grind =]
theorem ballOp_bot : ballOp (⊥ : B) = ⊤ := by
  classical simp [ballOp]

theorem ballOp_of_ne {x : B} (ht : x ≠ ⊤) (hb : x ≠ ⊥) : ballOp x = ⊥ := by
  classical simp [ballOp, ht, hb]

theorem ballOp_eq_top_or_bot (x : B) : ballOp x = ⊤ ∨ ballOp x = ⊥ := by
  by_cases ht : x = ⊤
  · subst ht; exact Or.inl ballOp_top
  · by_cases hb : x = ⊥
    · subst hb; exact Or.inl ballOp_bot
    · exact Or.inr (ballOp_of_ne ht hb)

@[simp, grind =]
theorem ballOp_ballOp (x : B) : ballOp (ballOp x) = ⊤ := by
  rcases ballOp_eq_top_or_bot x with h | h <;> simp [h]

@[simp, grind =]
theorem ballOp_compl (x : B) : ballOp xᶜ = ballOp x := by
  by_cases ht : x = ⊤
  · subst ht; simp
  · by_cases hb : x = ⊥
    · subst hb; simp
    · rw [ballOp_of_ne ht hb, ballOp_of_ne (compl_eq_top.not.mpr hb) (compl_eq_bot.not.mpr ht)]

theorem ballOp_eq_top_iff [Nontrivial B] {x : B} : ballOp x = ⊤ ↔ x = ⊤ ∨ x = ⊥ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hne
    rw [not_or] at hne
    exact top_ne_bot (h.symm.trans (ballOp_of_ne hne.1 hne.2))
  · rintro (rfl | rfl) <;> simp

theorem ballOp_eq_bot_iff [Nontrivial B] {x : B} : ballOp x = ⊥ ↔ x ≠ ⊤ ∧ x ≠ ⊥ := by
  refine ⟨fun h ↦ ⟨fun ht ↦ ?_, fun hb ↦ ?_⟩, fun ⟨ht, hb⟩ ↦ ballOp_of_ne ht hb⟩
  · subst ht; exact top_ne_bot (ballOp_top.symm.trans h)
  · subst hb; exact top_ne_bot (ballOp_bot.symm.trans h)

end BallOp

/-! ### Propositional syntax $\mathrm{Form}(\mathcal{L}^\circ)$ and algebraic semantics -/

/-- Propositional formulas of the language $\mathcal{L}^\circ$ with unary connectives $\neg$ and
$\circ$ and binary connectives $\land$ and $\lor$. -/
inductive BallFormula (Var : Type u) : Type u
  /-- Atomic propositional variable. -/
  | var (p : Var) : BallFormula Var
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : BallFormula Var) : BallFormula Var
  /-- Consistency operator $\circ \varphi$. -/
  | ball (φ : BallFormula Var) : BallFormula Var
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : BallFormula Var) : BallFormula Var
  /-- Disjunction $\varphi \lor \psi$. -/
  | or (φ ψ : BallFormula Var) : BallFormula Var
  deriving DecidableEq

/-- Inhabitation of `BallFormula Var` when `Var` is inhabited. -/
instance instInhabitedBallFormula {Var : Type u} [Inhabited Var] :
    Inhabited (BallFormula Var) :=
  ⟨.var default⟩

namespace BallFormula

variable {Var : Type u}

/-- Material implication $\varphi \to \psi := \neg \varphi \lor \psi$. -/
def imp (φ ψ : BallFormula Var) : BallFormula Var :=
  (φ.neg).or ψ

lemma imp_def (φ ψ : BallFormula Var) : φ.imp ψ = (φ.neg).or ψ := by rfl

/-- Material biconditional
$\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$. -/
def iff (φ ψ : BallFormula Var) : BallFormula Var :=
  (φ.imp ψ).and (ψ.imp φ)

lemma iff_def (φ ψ : BallFormula Var) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := by rfl

/-- Finite conjunction of a list of $\mathcal{L}^\circ$-formulas, given a fallback formula for
the empty list. -/
def conjList (topForm : BallFormula Var) : List (BallFormula Var) → BallFormula Var
  | [] => topForm
  | φ :: l => φ.and (conjList topForm l)

@[simp]
theorem conjList_nil (topForm : BallFormula Var) : conjList topForm [] = topForm := by rfl

@[simp]
theorem conjList_cons (topForm φ : BallFormula Var) (l : List (BallFormula Var)) :
    conjList topForm (φ :: l) = φ.and (conjList topForm l) := by rfl

section Eval

variable {B : Type v} [BooleanAlgebra B]

/-- Recursive algebraic evaluation of $\mathcal{L}^\circ$-formulas in a Boolean algebra $B$ with
consistency operator $\circledcirc$, extending a variable assignment $v_0 : \mathrm{Var} \to B$. -/
noncomputable def eval (v₀ : Var → B) : BallFormula Var → B
  | .var p => v₀ p
  | .neg φ => (eval v₀ φ)ᶜ
  | .ball φ => ballOp (eval v₀ φ)
  | .and φ ψ => eval v₀ φ ⊓ eval v₀ ψ
  | .or φ ψ => eval v₀ φ ⊔ eval v₀ ψ

@[simp, grind =]
theorem eval_var (v₀ : Var → B) (p : Var) : (var p).eval v₀ = v₀ p := by rfl

@[simp, grind =]
theorem eval_neg (v₀ : Var → B) (φ : BallFormula Var) :
    φ.neg.eval v₀ = (φ.eval v₀)ᶜ := by rfl

@[simp, grind =]
theorem eval_ball (v₀ : Var → B) (φ : BallFormula Var) :
    φ.ball.eval v₀ = ballOp (φ.eval v₀) := by rfl

@[simp, grind =]
theorem eval_and (v₀ : Var → B) (φ ψ : BallFormula Var) :
    (φ.and ψ).eval v₀ = φ.eval v₀ ⊓ ψ.eval v₀ := by rfl

@[simp, grind =]
theorem eval_or (v₀ : Var → B) (φ ψ : BallFormula Var) :
    (φ.or ψ).eval v₀ = φ.eval v₀ ⊔ ψ.eval v₀ := by rfl

@[simp, grind =]
theorem eval_imp (v₀ : Var → B) (φ ψ : BallFormula Var) :
    (φ.imp ψ).eval v₀ = (φ.eval v₀)ᶜ ⊔ ψ.eval v₀ := by rfl

@[simp, grind =]
theorem eval_iff (v₀ : Var → B) (φ ψ : BallFormula Var) :
    (φ.iff ψ).eval v₀ = ((φ.eval v₀)ᶜ ⊔ ψ.eval v₀) ⊓ ((ψ.eval v₀)ᶜ ⊔ φ.eval v₀) := by rfl

end Eval

end BallFormula

section ValuationsAndSemantics

variable {Var : Type u} {B : Type v} [BooleanAlgebra B]

/-- Predicate characterizing a $B^\circ$-valuation $v : \mathrm{Form}(\mathcal{L}^\circ) \to B$
preserving $\neg$, $\circ$, $\lor$, and $\land$. -/
structure IsBallValuation (v : BallFormula Var → B) : Prop where
  /-- Preservation of negation via Boolean complement. -/
  map_neg : ∀ φ, v φ.neg = (v φ)ᶜ
  /-- Preservation of $\circ$ via `ballOp`. -/
  map_ball : ∀ φ, v φ.ball = ballOp (v φ)
  /-- Preservation of disjunction via join. -/
  map_or : ∀ φ ψ, v (φ.or ψ) = v φ ⊔ v ψ
  /-- Preservation of conjunction via meet. -/
  map_and : ∀ φ ψ, v (φ.and ψ) = v φ ⊓ v ψ

/-- Every variable assignment $v_0 : \mathrm{Var} \to B$ induces a $B^\circ$-valuation via
`BallFormula.eval`. -/
theorem isBallValuation_eval (v₀ : Var → B) : IsBallValuation (BallFormula.eval v₀) where
  map_neg _ := by rfl
  map_ball _ := by rfl
  map_or _ _ := by rfl
  map_and _ _ := by rfl

/-- Every $B^\circ$-valuation agrees everywhere with `BallFormula.eval` on its atomic
restriction. -/
theorem IsBallValuation.eq_eval {v : BallFormula Var → B} (hv : IsBallValuation v)
    (φ : BallFormula Var) :
    v φ = φ.eval (fun p ↦ v (.var p)) := by
  induction φ with
  | var _ => rfl
  | neg φ ih => simp [hv.map_neg, ih]
  | ball φ ih => simp [hv.map_ball, ih]
  | and φ ψ ih₁ ih₂ => simp [hv.map_and, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [hv.map_or, ih₁, ih₂]

/-- Satisfaction $v \vDash_B^U \varphi$ of an $\mathcal{L}^\circ$-formula under a variable
assignment $v_0 : \mathrm{Var} \to B$ and an order filter $U$ on $B$. -/
def SatisfiesVal (U : Order.PFilter B) (v₀ : Var → B) (φ : BallFormula Var) : Prop :=
  φ.eval v₀ ∈ U

lemma satisfiesVal_def (U : Order.PFilter B) (v₀ : Var → B) (φ : BallFormula Var) :
    SatisfiesVal U v₀ φ = (φ.eval v₀ ∈ U) := by rfl

@[simp, grind =]
theorem satisfiesVal_iff {U : Order.PFilter B} {v₀ : Var → B} {φ : BallFormula Var} :
    SatisfiesVal U v₀ φ ↔ φ.eval v₀ ∈ U := by rfl

/-- Validity $\vDash_B^U \varphi$ in $(B, U)$ across all valuations $v_0 : \mathrm{Var} \to B$. -/
def ValidInBallAlgebra (U : Order.PFilter B) (φ : BallFormula Var) : Prop :=
  ∀ v₀ : Var → B, SatisfiesVal U v₀ φ

lemma validInBallAlgebra_def (U : Order.PFilter B) (φ : BallFormula Var) :
    ValidInBallAlgebra U φ = ∀ v₀ : Var → B, SatisfiesVal U v₀ φ := by rfl

@[simp, grind =]
theorem validInBallAlgebra_iff {U : Order.PFilter B} {φ : BallFormula Var} :
    ValidInBallAlgebra U φ ↔ ∀ v₀ : Var → B, φ.eval v₀ ∈ U := by
  simp [validInBallAlgebra_def]

/-- Local semantic consequence $\Gamma \vDash_B^U \varphi$ in $(B, U)$: every valuation satisfying
all formulas of $\Gamma$ also satisfies $\varphi$. -/
def SemEntails (U : Order.PFilter B) (Γ : Set (BallFormula Var)) (φ : BallFormula Var) : Prop :=
  ∀ v₀ : Var → B, (∀ γ ∈ Γ, SatisfiesVal U v₀ γ) → SatisfiesVal U v₀ φ

lemma semEntails_def (U : Order.PFilter B) (Γ : Set (BallFormula Var)) (φ : BallFormula Var) :
    SemEntails U Γ φ =
      ∀ v₀ : Var → B, (∀ γ ∈ Γ, SatisfiesVal U v₀ γ) → SatisfiesVal U v₀ φ := by rfl

@[simp, grind =]
theorem semEntails_iff {U : Order.PFilter B} {Γ : Set (BallFormula Var)} {φ : BallFormula Var} :
    SemEntails U Γ φ ↔ ∀ v₀ : Var → B, (∀ γ ∈ Γ, γ.eval v₀ ∈ U) → φ.eval v₀ ∈ U := by
  simp [semEntails_def]

theorem satisfiesVal_and (U : Order.PFilter B) {v₀ : Var → B} {φ ψ : BallFormula Var} :
    SatisfiesVal U v₀ (φ.and ψ) ↔ SatisfiesVal U v₀ φ ∧ SatisfiesVal U v₀ ψ := by
  simp [SatisfiesVal, Order.PFilter.inf_mem_iff]

section UltrafilterSimp

theorem ultrafilter_nontrivial (U : Order.PFilter B) [hU : U.IsUltrafilter] : Nontrivial B := by
  refine ⟨⟨⊤, ⊥, fun h ↦ ?_⟩⟩
  have htop : (⊤ : B) ∈ U := U.top_mem
  rw [h] at htop
  exact (Order.PFilter.isProper_iff_bot_notMem.mp hU.isProper) htop

variable (U : Order.PFilter B) [hU : U.IsUltrafilter]

theorem satisfiesVal_neg {v₀ : Var → B} {φ : BallFormula Var} :
    SatisfiesVal U v₀ φ.neg ↔ ¬ SatisfiesVal U v₀ φ := by
  have hp : U.IsPrime := hU.isPrime
  have h := @Order.PFilter.compl_mem_iff_notMem B _ U hp (φ.eval v₀)
  simpa only [satisfiesVal_def, BallFormula.eval_neg] using h

theorem satisfiesVal_or {v₀ : Var → B} {φ ψ : BallFormula Var} :
    SatisfiesVal U v₀ (φ.or ψ) ↔ SatisfiesVal U v₀ φ ∨ SatisfiesVal U v₀ ψ := by
  have hp : U.IsPrime := hU.isPrime
  have h := @Order.PFilter.sup_mem_iff B _ U hp (φ.eval v₀) (ψ.eval v₀)
  simpa only [satisfiesVal_def, BallFormula.eval_or] using h

theorem satisfiesVal_imp {v₀ : Var → B} {φ ψ : BallFormula Var} :
    SatisfiesVal U v₀ (φ.imp ψ) ↔ (SatisfiesVal U v₀ φ → SatisfiesVal U v₀ ψ) := by
  classical
  rw [BallFormula.imp_def, satisfiesVal_or U, satisfiesVal_neg U, imp_iff_not_or]

theorem satisfiesVal_iff_conn {v₀ : Var → B} {φ ψ : BallFormula Var} :
    SatisfiesVal U v₀ (φ.iff ψ) ↔ (SatisfiesVal U v₀ φ ↔ SatisfiesVal U v₀ ψ) := by
  rw [BallFormula.iff_def, satisfiesVal_and U, satisfiesVal_imp U, satisfiesVal_imp U]
  tauto

theorem satisfiesVal_ball {v₀ : Var → B} {φ : BallFormula Var} :
    SatisfiesVal U v₀ φ.ball ↔ φ.eval v₀ = ⊤ ∨ φ.eval v₀ = ⊥ := by
  have : Nontrivial B := ultrafilter_nontrivial U
  rcases ballOp_eq_top_or_bot (φ.eval v₀) with h | h
  · simp [SatisfiesVal, h, U.top_mem, ballOp_eq_top_iff.mp h]
  · have hbot : (⊥ : B) ∉ U := Order.PFilter.isProper_iff_bot_notMem.mp hU.isProper
    have hne := ballOp_eq_bot_iff.mp h
    simp [SatisfiesVal, h, hbot, hne.1, hne.2]

end UltrafilterSimp

end ValuationsAndSemantics

/-! ### Structure of four-element Boolean algebras and their ultrafilters -/

section FourElementBooleanAlgebra

variable {B : Type v} [BooleanAlgebra B] [Fintype B]

private lemma four_elem_exhaust (hcard : Fintype.card B = 4) {a : B}
    (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥) (x : B) :
    x = ⊤ ∨ x = ⊥ ∨ x = a ∨ x = aᶜ := by
  classical
  have : Nontrivial B := ⟨⟨a, ⊥, ha_bot⟩⟩
  have ha_compl : a ≠ aᶜ := fun h ↦ by
    have h1 : a ⊓ aᶜ = ⊥ := inf_compl_eq_bot
    rw [← h, inf_idem] at h1
    exact ha_bot h1
  have hac_bot : aᶜ ≠ ⊥ := compl_eq_bot.not.mpr ha_top
  have hac_top : aᶜ ≠ ⊤ := compl_eq_top.not.mpr ha_bot
  have h1 : a ∉ ({aᶜ} : Finset B) := by simp [ha_compl]
  have h2 : (⊥ : B) ∉ ({a, aᶜ} : Finset B) := by
    simp [ha_bot.symm, hac_bot.symm]
  have h3 : (⊤ : B) ∉ ({⊥, a, aᶜ} : Finset B) := by
    simp [top_ne_bot, ha_top.symm, hac_top.symm]
  have hfour : ({⊤, ⊥, a, aᶜ} : Finset B).card = 4 := by
    rw [Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h1, Finset.card_singleton]
  have huniv : ({⊤, ⊥, a, aᶜ} : Finset B) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ, hcard, hfour])
  have hx : x ∈ ({⊤, ⊥, a, aᶜ} : Finset B) := huniv ▸ Finset.mem_univ x
  simpa using hx

/-- Every four-element Boolean algebra with an ultrafilter $U$ admits a generator $a \in U$
distinct from $\top$ and $\bot$ such that $B = \{\top, \bot, a, aᶜ\}$ and $U = \{\top, a\}$. -/
theorem exists_ultrafilter_atom_of_card_eq_four (hcard : Fintype.card B = 4)
    (U : Order.PFilter B) [hU : U.IsUltrafilter] :
    ∃ a : B, a ∈ U ∧ a ≠ ⊤ ∧ a ≠ ⊥ ∧
      (∀ x : B, x = ⊤ ∨ x = ⊥ ∨ x = a ∨ x = aᶜ) ∧
      (∀ x : B, x ∈ U ↔ x = ⊤ ∨ x = a) := by
  classical
  have hsub : ({⊤, ⊥} : Finset B).card ≤ 2 := Finset.card_le_two
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({⊤, ⊥} : Finset B)) (t := Finset.univ)
    (by rw [Finset.card_univ, hcard]; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  let a : B := if y ∈ U then y else yᶜ
  have haU : a ∈ U := by
    dsimp [a]
    split_ifs with h
    · exact h
    · exact (hU.mem_or_compl y).resolve_left h
  have ha_top : a ≠ ⊤ := by dsimp [a]; split_ifs <;> simp [hy.1, hy.2]
  have ha_bot : a ≠ ⊥ := by dsimp [a]; split_ifs <;> simp [hy.1, hy.2]
  have hexh : ∀ x : B, x = ⊤ ∨ x = ⊥ ∨ x = a ∨ x = aᶜ :=
    four_elem_exhaust hcard ha_top ha_bot
  have hbotU : (⊥ : B) ∉ U := Order.PFilter.isProper_iff_bot_notMem.mp hU.isProper
  have hacU : aᶜ ∉ U := fun hc ↦ hbotU (by simpa using U.inf_mem haU hc)
  refine ⟨a, haU, ha_top, ha_bot, hexh, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · rcases hexh x with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hx hbotU
    · exact Or.inr rfl
    · exact absurd hx hacU
  · rintro (rfl | rfl)
    · exact U.top_mem
    · exact haU

/-- On any four-element Boolean algebra $B$, every element $a$ with $a \neq \top$ and $a \neq \bot$
generates a principal ultrafilter `Order.PFilter.principal a`. -/
theorem isUltrafilter_principal_of_card_eq_four (hcard : Fintype.card B = 4)
    {a : B} (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥) :
    (Order.PFilter.principal a).IsUltrafilter := by
  refine ⟨Order.PFilter.isProper_iff_bot_notMem.mpr ?_, fun x ↦ ?_⟩
  · rw [Order.PFilter.mem_principal, le_bot_iff]
    exact ha_bot
  · rcases four_elem_exhaust hcard ha_top ha_bot x with rfl | rfl | rfl | rfl <;>
      simp [Order.PFilter.mem_principal]

end FourElementBooleanAlgebra

/-! ### The Hilbert proof system of $\mathcal{B}_4^\circ$ -/

/-- Theoremhood $\vdash_{\mathcal{B}_4^\circ} \varphi$ in the logic of the $4^\circ$-Boolean
algebra, generated by classical propositional axiom schemas `(CL)`, the $\mathcal{B}_4^\circ$
rules `(DB)`, `(BR)`, `(BF)`, `(AwB)`, `(NwB)`, `(NB)`, `(TNB1)`, `(TNB2)`, `(BC)`, `(OV)`,
modus ponens, and the theoremhood rule `(IB)` (`⊢ φ → ⊢ ∘φ`). -/
inductive IsB4Theorem {Var : Type u} : BallFormula Var → Prop
  /-- Classical axiom schema $\varphi \to (\psi \to \varphi)$. -/
  | axK (φ ψ : BallFormula Var) : IsB4Theorem (φ.imp (ψ.imp φ))
  /-- Classical Frege schema
  $(\varphi \to (\psi \to \chi)) \to ((\varphi \to \psi) \to (\varphi \to \chi))$. -/
  | axS (φ ψ χ : BallFormula Var) :
      IsB4Theorem ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Conjunction left elimination $(\varphi \land \psi) \to \varphi$. -/
  | andElimLeft (φ ψ : BallFormula Var) : IsB4Theorem ((φ.and ψ).imp φ)
  /-- Conjunction right elimination $(\varphi \land \psi) \to \psi$. -/
  | andElimRight (φ ψ : BallFormula Var) : IsB4Theorem ((φ.and ψ).imp ψ)
  /-- Conjunction introduction $\varphi \to (\psi \to (\varphi \land \psi))$. -/
  | andIntro (φ ψ : BallFormula Var) : IsB4Theorem (φ.imp (ψ.imp (φ.and ψ)))
  /-- Disjunction left introduction $\varphi \to (\varphi \lor \psi)$. -/
  | orIntroLeft (φ ψ : BallFormula Var) : IsB4Theorem (φ.imp (φ.or ψ))
  /-- Disjunction right introduction $\psi \to (\varphi \lor \psi)$. -/
  | orIntroRight (φ ψ : BallFormula Var) : IsB4Theorem (ψ.imp (φ.or ψ))
  /-- Disjunction elimination
  $(\varphi \to \chi) \to ((\psi \to \chi) \to ((\varphi \lor \psi) \to \chi))$. -/
  | orElim (φ ψ χ : BallFormula Var) :
      IsB4Theorem ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))
  /-- Double negation elimination $\neg \neg \varphi \to \varphi$. -/
  | dne (φ : BallFormula Var) : IsB4Theorem (φ.neg.neg.imp φ)
  /-- Classical reduction to absurdity
  $(\varphi \to \psi) \to ((\varphi \to \neg \psi) \to \neg \varphi)$. -/
  | reductio (φ ψ : BallFormula Var) :
      IsB4Theorem ((φ.imp ψ).imp ((φ.imp ψ.neg).imp φ.neg))
  /-- Explosion principle $\neg \varphi \to (\varphi \to \psi)$. -/
  | exFalso (φ ψ : BallFormula Var) : IsB4Theorem (φ.neg.imp (φ.imp ψ))
  /-- Excluded middle $\varphi \lor \neg \varphi$. -/
  | em (φ : BallFormula Var) : IsB4Theorem (φ.or φ.neg)
  /-- `(DB)` Double ball axiom $\circ \circ \varphi$. -/
  | doubleBall (φ : BallFormula Var) : IsB4Theorem φ.ball.ball
  /-- `(BR)` Ball rule forward $\circ \varphi \to \circ \neg \varphi$. -/
  | ballNeg (φ : BallFormula Var) : IsB4Theorem (φ.ball.imp φ.neg.ball)
  /-- `(BR)` Ball rule backward $\circ \neg \varphi \to \circ \varphi$. -/
  | negBall (φ : BallFormula Var) : IsB4Theorem (φ.neg.ball.imp φ.ball)
  /-- `(BF)` Ball factorization for conjunction
  $\circ \varphi \to (\circ \psi \to \circ (\varphi \land \psi))$. -/
  | ballFactorAnd (φ ψ : BallFormula Var) :
      IsB4Theorem (φ.ball.imp (ψ.ball.imp (φ.and ψ).ball))
  /-- `(BF)` Ball factorization for disjunction
  $\circ \varphi \to (\circ \psi \to \circ (\varphi \lor \psi))$. -/
  | ballFactorOr (φ ψ : BallFormula Var) :
      IsB4Theorem (φ.ball.imp (ψ.ball.imp (φ.or ψ).ball))
  /-- `(AwB)` Affirming with ball $\varphi \to (\circ \varphi \to \circ (\varphi \lor \psi))$. -/
  | affirmBall (φ ψ : BallFormula Var) :
      IsB4Theorem (φ.imp (φ.ball.imp (φ.or ψ).ball))
  /-- `(NwB)` Negating with ball
  $\neg \varphi \to (\circ \varphi \to \circ (\varphi \land \psi))$. -/
  | negateBall (φ ψ : BallFormula Var) :
      IsB4Theorem (φ.neg.imp (φ.ball.imp (φ.and ψ).ball))
  /-- `(NB)` Not ball rule:
  $\neg \circ \varphi \to (\circ \psi \to
    (\neg \circ (\varphi \land \psi) \lor \neg \circ (\varphi \lor \psi)))$. -/
  | notBall (φ ψ : BallFormula Var) :
      IsB4Theorem (φ.ball.neg.imp (ψ.ball.imp (((φ.and ψ).ball.neg).or ((φ.or ψ).ball.neg))))
  /-- `(TNB1)` Two not ball rule 1:
  $\neg \circ \varphi \to (\neg \circ \psi \to
    ((\varphi \land \psi) \to \neg \circ (\varphi \land \psi)))$. -/
  | twoNotBall1 (φ ψ : BallFormula Var) :
      IsB4Theorem (φ.ball.neg.imp (ψ.ball.neg.imp ((φ.and ψ).imp (φ.and ψ).ball.neg)))
  /-- `(TNB2)` Two not ball rule 2:
  $\neg \circ \varphi \to (\neg \circ \psi \to
    (\neg (\varphi \lor \psi) \to \neg \circ (\varphi \land \psi)))$. -/
  | twoNotBall2 (φ ψ : BallFormula Var) :
      IsB4Theorem (φ.ball.neg.imp (ψ.ball.neg.imp ((φ.or ψ).neg.imp (φ.and ψ).ball.neg)))
  /-- `(BC)` Ball and conjunction:
  $\circ (\varphi \land \psi) \to ((\varphi \land \psi) \to (\circ \varphi \land \circ \psi))$. -/
  | ballConj (φ ψ : BallFormula Var) :
      IsB4Theorem ((φ.and ψ).ball.imp ((φ.and ψ).imp (φ.ball.and ψ.ball)))
  /-- `(OV)` Opposite value:
  $(\circ \varphi \leftrightarrow \circ \psi) \to
    ((\varphi \leftrightarrow \neg \psi) \to \circ (\varphi \land \psi))$. -/
  | oppositeValue (φ ψ : BallFormula Var) :
      IsB4Theorem ((φ.ball.iff ψ.ball).imp ((φ.iff ψ.neg).imp (φ.and ψ).ball))
  /-- Modus ponens: from $\varphi \to \psi$ and $\varphi$, infer $\psi$. -/
  | mp {φ ψ : BallFormula Var} : IsB4Theorem (φ.imp ψ) → IsB4Theorem φ → IsB4Theorem ψ
  /-- `(IB)` Introduction of ball: if $\vdash \varphi$, then $\vdash \circ \varphi$. -/
  | introBall {φ : BallFormula Var} : IsB4Theorem φ → IsB4Theorem φ.ball

/-- Consequence relation $\Gamma \vdash_{\mathcal{B}_4^\circ} \varphi$ generated by premises in
$\Gamma$, theorems of $\mathcal{B}_4^\circ$, and modus ponens. -/
inductive B4Proves {Var : Type u} (Γ : Set (BallFormula Var)) : BallFormula Var → Prop
  /-- Hypothesis rule: every $\varphi \in \Gamma$ is derivable from $\Gamma$. -/
  | hyp {φ : BallFormula Var} : φ ∈ Γ → B4Proves Γ φ
  /-- Theorem rule: every $\mathcal{B}_4^\circ$-theorem is derivable from $\Gamma$. -/
  | thm {φ : BallFormula Var} : IsB4Theorem φ → B4Proves Γ φ
  /-- Modus ponens under premises $\Gamma$. -/
  | mp {φ ψ : BallFormula Var} : B4Proves Γ (φ.imp ψ) → B4Proves Γ φ → B4Proves Γ ψ

section B4CalculusAPI

variable {Var : Type u} {Γ Δ : Set (BallFormula Var)}

theorem IsB4Theorem.imp_refl (φ : BallFormula Var) : IsB4Theorem (φ.imp φ) :=
  .mp (.mp (.axS φ (φ.imp φ) φ) (.axK φ (φ.imp φ))) (.axK φ φ)

/-- Derivations from the empty premise set coincide with `IsB4Theorem`. -/
@[simp, grind =]
theorem b4Proves_empty_iff {φ : BallFormula Var} : B4Proves ∅ φ ↔ IsB4Theorem φ := by
  refine ⟨fun h ↦ ?_, .thm⟩
  induction h with
  | hyp h => cases h
  | thm h => exact h
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

theorem B4Proves.mono (hsub : Γ ⊆ Δ) {φ : BallFormula Var} (h : B4Proves Γ φ) :
    B4Proves Δ φ := by
  induction h with
  | hyp h => exact .hyp (hsub h)
  | thm h => exact .thm h
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Classical deduction theorem for $\mathcal{B}_4^\circ$:
$\Gamma \cup \{\varphi\} \vdash \psi \iff \Gamma \vdash \varphi \to \psi$. -/
theorem b4Proves_insert_iff {φ ψ : BallFormula Var} :
    B4Proves (insert φ Γ) ψ ↔ B4Proves Γ (φ.imp ψ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ .mp (h.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ))⟩
  induction h with
  | hyp hm =>
    rcases hm with rfl | hm
    · exact .thm (.imp_refl _)
    · exact .mp (.thm (.axK _ _)) (.hyp hm)
  | thm ht => exact .mp (.thm (.axK _ _)) (.thm ht)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.thm (.axS _ _ _)) ih₁) ih₂

/-- Cut / transitivity of `B4Proves`. -/
theorem B4Proves.cut {φ ψ : BallFormula Var} (hφ : B4Proves Γ φ)
    (hψ : B4Proves (insert φ Γ) ψ) : B4Proves Γ ψ :=
  .mp (b4Proves_insert_iff.mp hψ) hφ

theorem B4Proves.and_intro {φ ψ : BallFormula Var} (h₁ : B4Proves Γ φ) (h₂ : B4Proves Γ ψ) :
    B4Proves Γ (φ.and ψ) :=
  .mp (.mp (.thm (.andIntro φ ψ)) h₁) h₂

theorem B4Proves.and_left {φ ψ : BallFormula Var} (h : B4Proves Γ (φ.and ψ)) : B4Proves Γ φ :=
  .mp (.thm (.andElimLeft φ ψ)) h

theorem B4Proves.and_right {φ ψ : BallFormula Var} (h : B4Proves Γ (φ.and ψ)) : B4Proves Γ ψ :=
  .mp (.thm (.andElimRight φ ψ)) h

theorem B4Proves.or_inl {φ ψ : BallFormula Var} (h : B4Proves Γ φ) : B4Proves Γ (φ.or ψ) :=
  .mp (.thm (.orIntroLeft φ ψ)) h

theorem B4Proves.or_inr {φ ψ : BallFormula Var} (h : B4Proves Γ ψ) : B4Proves Γ (φ.or ψ) :=
  .mp (.thm (.orIntroRight φ ψ)) h

theorem B4Proves.or_elim {φ ψ χ : BallFormula Var} (hor : B4Proves Γ (φ.or ψ))
    (h₁ : B4Proves (insert φ Γ) χ) (h₂ : B4Proves (insert ψ Γ) χ) : B4Proves Γ χ :=
  .mp (.mp (.mp (.thm (.orElim φ ψ χ)) (b4Proves_insert_iff.mp h₁))
    (b4Proves_insert_iff.mp h₂)) hor

theorem B4Proves.dne {φ : BallFormula Var} (h : B4Proves Γ φ.neg.neg) : B4Proves Γ φ :=
  .mp (.thm (.dne φ)) h

theorem B4Proves.dni {φ : BallFormula Var} (h : B4Proves Γ φ) : B4Proves Γ φ.neg.neg := by
  have h1 : B4Proves (insert φ.neg Γ) φ := h.mono (Set.subset_insert _ _)
  have h2 : B4Proves (insert φ.neg Γ) φ.neg := .hyp (Set.mem_insert _ _)
  exact .mp (.mp (.thm (.reductio φ.neg φ)) (b4Proves_insert_iff.mp h1))
    (b4Proves_insert_iff.mp h2)

theorem B4Proves.ex_falso {φ : BallFormula Var} (h₁ : B4Proves Γ φ) (h₂ : B4Proves Γ φ.neg)
    (ψ : BallFormula Var) : B4Proves Γ ψ :=
  .mp (.mp (.thm (.exFalso φ ψ)) h₂) h₁

theorem B4Proves.by_contra {φ : BallFormula Var} {ψ : BallFormula Var}
    (h₁ : B4Proves (insert φ.neg Γ) ψ) (h₂ : B4Proves (insert φ.neg Γ) ψ.neg) :
    B4Proves Γ φ :=
  .dne (.mp (.mp (.thm (.reductio φ.neg ψ)) (b4Proves_insert_iff.mp h₁))
    (b4Proves_insert_iff.mp h₂))

theorem B4Proves.by_cases (φ : BallFormula Var) {ψ : BallFormula Var}
    (hpos : B4Proves (insert φ Γ) ψ) (hneg : B4Proves (insert φ.neg Γ) ψ) : B4Proves Γ ψ :=
  .or_elim (.thm (.em φ)) hpos hneg

theorem B4Proves.iff_intro {φ ψ : BallFormula Var} (h₁ : B4Proves (insert φ Γ) ψ)
    (h₂ : B4Proves (insert ψ Γ) φ) : B4Proves Γ (φ.iff ψ) :=
  .and_intro (b4Proves_insert_iff.mp h₁) (b4Proves_insert_iff.mp h₂)

/-- Finitary character of `B4Proves`: every derivation from $\Gamma$ uses a finite subset of
$\Gamma$. -/
theorem b4Proves_iff_exists_finset {φ : BallFormula Var} :
    B4Proves Γ φ ↔
      ∃ Δ : Finset (BallFormula Var), (Δ : Set (BallFormula Var)) ⊆ Γ ∧
        B4Proves (Δ : Set (BallFormula Var)) φ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨Δ, hsub, hΔ⟩ ↦ hΔ.mono hsub⟩
  induction h with
  | @hyp ψ hψ =>
    exact ⟨{ψ}, by simpa using hψ, .hyp (by simp)⟩
  | thm ht =>
    exact ⟨∅, by simp, .thm ht⟩
  | mp _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, hsub₁, h₁⟩ := ih₁
    obtain ⟨Δ₂, hsub₂, h₂⟩ := ih₂
    refine ⟨Δ₁ ∪ Δ₂, ?_, .mp (h₁.mono ?_) (h₂.mono ?_)⟩
    · rw [Finset.coe_union]; exact Set.union_subset hsub₁ hsub₂
    · rw [Finset.coe_union]; exact Set.subset_union_left
    · rw [Finset.coe_union]; exact Set.subset_union_right

/-- Replacement of provably equivalent formulas under $\circ$: if $\vdash \alpha \to \beta$ and
$\vdash \beta \to \alpha$, then $\vdash \circ \beta \to \circ \alpha$. -/
theorem IsB4Theorem.ball_imp_of_iff {α β : BallFormula Var}
    (hab : IsB4Theorem (α.imp β)) (hba : IsB4Theorem (β.imp α)) :
    IsB4Theorem (β.ball.imp α.ball) := by
  have hor_ball : IsB4Theorem (α.neg.or β).ball := .introBall hab
  have hnot_and : IsB4Theorem (α.neg.and β).neg := by
    rw [← b4Proves_empty_iff]
    refine B4Proves.by_contra (ψ := α) ?_ ?_
    · have hand : B4Proves (insert (α.neg.and β).neg.neg ∅) (α.neg.and β) :=
        .dne (.hyp (Set.mem_insert _ _))
      exact .mp (.thm hba) (.and_right hand)
    · have hand : B4Proves (insert (α.neg.and β).neg.neg ∅) (α.neg.and β) :=
        .dne (.hyp (Set.mem_insert _ _))
      exact .and_left hand
  have hand_ball : IsB4Theorem (α.neg.and β).ball :=
    .mp (.negBall _) (.introBall hnot_and)
  rw [← b4Proves_empty_iff, ← b4Proves_insert_iff]
  refine B4Proves.by_cases α.ball (ψ := α.ball) (.hyp (Set.mem_insert _ _)) ?_
  have hnb_α : B4Proves (insert α.ball.neg (insert β.ball ∅)) α.neg.ball.neg := by
    refine B4Proves.by_contra (ψ := α.ball) ?_ ?_
    · exact .mp (.thm (.negBall α)) (.dne (.hyp (Set.mem_insert _ _)))
    · exact .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hdisj :
      B4Proves (insert α.ball.neg (insert β.ball ∅))
        (((α.neg.and β).ball.neg).or ((α.neg.or β).ball.neg)) :=
    .mp (.mp (.thm (.notBall α.neg β)) hnb_α)
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  refine B4Proves.or_elim hdisj ?_ ?_
  · exact .ex_falso (.thm hand_ball) (.hyp (Set.mem_insert _ _)) α.ball
  · exact .ex_falso (.thm hor_ball) (.hyp (Set.mem_insert _ _)) α.ball

/-- Provable equivalence $\vdash \alpha \leftrightarrow \beta$ lifts to
$\vdash \circ \alpha \leftrightarrow \circ \beta$. -/
theorem IsB4Theorem.ball_iff_of_iff {α β : BallFormula Var}
    (h : IsB4Theorem (α.iff β)) : IsB4Theorem (α.ball.iff β.ball) := by
  have hab : IsB4Theorem (α.imp β) := .mp (.andElimLeft _ _) h
  have hba : IsB4Theorem (β.imp α) := .mp (.andElimRight _ _) h
  exact .mp (.mp (.andIntro _ _) (.ball_imp_of_iff hba hab)) (.ball_imp_of_iff hab hba)

end B4CalculusAPI

/-! ### Consistent sets and maximally consistent $\mathcal{B}_4^\circ$-extensions -/

section Consistency

variable {Var : Type u}

/-- A set $\Gamma \subseteq \mathrm{Form}(\mathcal{L}^\circ)$ is consistent in $\mathcal{B}_4^\circ$
if there exists a formula $\varphi$ not derivable from $\Gamma$. -/
def IsB4Consistent (Γ : Set (BallFormula Var)) : Prop :=
  ∃ φ : BallFormula Var, ¬ B4Proves Γ φ

lemma isB4Consistent_def (Γ : Set (BallFormula Var)) :
    IsB4Consistent Γ = ∃ φ : BallFormula Var, ¬ B4Proves Γ φ := by rfl

@[simp, grind =]
theorem isB4Consistent_iff {Γ : Set (BallFormula Var)} :
    IsB4Consistent Γ ↔ ∃ φ : BallFormula Var, ¬ B4Proves Γ φ := by
  rw [isB4Consistent_def]

/-- Equivalent characterization of $\mathcal{B}_4^\circ$-consistency: no formula $\psi$ satisfies
both $\Gamma \vdash \psi$ and $\Gamma \vdash \neg \psi$ (assuming `Nonempty (BallFormula Var)`). -/
theorem isB4Consistent_iff_forall_not_and_neg [Nonempty (BallFormula Var)]
    {Γ : Set (BallFormula Var)} :
    IsB4Consistent Γ ↔ ∀ ψ : BallFormula Var, ¬ (B4Proves Γ ψ ∧ B4Proves Γ ψ.neg) := by
  refine ⟨fun ⟨φ, hφ⟩ ψ ⟨h₁, h₂⟩ ↦ hφ (.ex_falso h₁ h₂ φ), fun h ↦ ?_⟩
  let φ₀ : BallFormula Var := Classical.arbitrary (BallFormula Var)
  by_cases h0 : B4Proves Γ φ₀
  · exact ⟨φ₀.neg, fun hn ↦ h φ₀ ⟨h0, hn⟩⟩
  · exact ⟨φ₀, h0⟩

/-- A maximally consistent $\mathcal{B}_4^\circ$-extension $\Gamma$ of $S$ satisfies
$S \subseteq \Gamma$, consistency of $\Gamma$, closure under $\mathcal{B}_4^\circ$-consequence,
and maximality among consistent supersets. -/
structure IsMaxB4Extension (S Γ : Set (BallFormula Var)) : Prop where
  /-- Extension property $S \subseteq \Gamma$. -/
  subset : S ⊆ Γ
  /-- Consistency of $\Gamma$ in $\mathcal{B}_4^\circ$. -/
  consistent : IsB4Consistent Γ
  /-- Closure under $\mathcal{B}_4^\circ$-derivability. -/
  closed : ∀ {φ : BallFormula Var}, B4Proves Γ φ → φ ∈ Γ
  /-- Maximality among $\mathcal{B}_4^\circ$-consistent supersets. -/
  maximal : ∀ {Λ : Set (BallFormula Var)}, Γ ⊆ Λ → IsB4Consistent Λ → Γ = Λ

end Consistency

end Papers.arxiv_2602_20287
