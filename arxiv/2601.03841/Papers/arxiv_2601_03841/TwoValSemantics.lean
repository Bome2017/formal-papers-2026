module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuele Pollaci, "Fixpoint Semantics for
   DatalogMTL with Negation", EPTCS 439, 2026, pp. 263-277, arXiv:2601.03841,
   https://arxiv.org/abs/2601.03841v1 (doi:10.4204/EPTCS.439.19). Original paper copyright (c)
   2026 S. Pollaci, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import PaperLib.Order.Lattice.InvolutionLattice
public import Papers.arxiv_2601_03841.Defs

/-!
# Three-Valued Truth Equivalences and Two-Valued Semantics (`arXiv:2601.03841`)

Formalizes the Kleene three-valued truth equivalences, two-valued metric atom and rule body
semantics (Section 2.2), and two-valued monotonicity (Section 4) from Samuele Pollaci,
*Fixpoint Semantics for DatalogMTL with Negation* (EPTCS 439, 2026, pp. 263–277;
`arXiv:2601.03841`), strictly scoped inside `namespace Papers.arxiv_2601_03841`.

## Main declarations

- `fst_threeValFalse`, `snd_threeValFalse`, `fst_threeValUndef`, `snd_threeValUndef`,
  `fst_threeValTrue`, `snd_threeValTrue`, `threeValNeg_involutive`, `eq_threeVal_cases`,
  `threeValInf_eq_true_iff`, `threeValInf_ne_false_iff`: coordinate and lattice lemmas for
  three-valued truth values in `Order.ConsistentPair Bool`.
- `consistentPairBoolEquivKleene`, `consistentPairBoolEquivKleene_trLE_iff`,
  `consistentPairBoolEquivKleene_threeValNeg`, `threeValInterpretationEquiv`,
  `fst_threeValInterpretationEquiv`, `snd_threeValInterpretationEquiv`: canonical equivalences
  between three-valued truth maps into `KleeneThreeChain` and consistent pairs.
- `MetricAtom.evalTwoVal`, `MetricAtom.evalTwoVal_mono`, `BodyLit.evalTwoVal`, `evalTwoValBody`,
  `evalTwoValBody_rule_iff`, `IsTwoValProgramModel`, `IsTwoValModel`: two-valued semantics,
  monotonicity in the interpretation, and two-valued models of datasets and programs.

## Source correspondence

- `main.tex` (`arXiv:2601.03841`, Sections 2.2 and 4):
  - `\label{def:twovaluedsemantics}` and lines 289–291 (`MetricAtom.evalTwoVal`,
    `BodyLit.evalTwoVal`, `evalTwoValBody`, `IsTwoValProgramModel`, `IsTwoValModel`)
  - `\label{lemma:twomonotonicity}` (`MetricAtom.evalTwoVal_mono`)
-/

public section

namespace Papers.arxiv_2601_03841

open PaperLib

section ThreeValTruthLemmas

/-- First coordinate of `threeValFalse`. -/
@[simp, grind =] lemma fst_threeValFalse : threeValFalse.fst = false := rfl

/-- Second coordinate of `threeValFalse`. -/
@[simp, grind =] lemma snd_threeValFalse : threeValFalse.snd = false := rfl

/-- First coordinate of `threeValUndef`. -/
@[simp, grind =] lemma fst_threeValUndef : threeValUndef.fst = false := rfl

/-- Second coordinate of `threeValUndef`. -/
@[simp, grind =] lemma snd_threeValUndef : threeValUndef.snd = true := rfl

/-- First coordinate of `threeValTrue`. -/
@[simp, grind =] lemma fst_threeValTrue : threeValTrue.fst = true := rfl

/-- Second coordinate of `threeValTrue`. -/
@[simp, grind =] lemma snd_threeValTrue : threeValTrue.snd = true := rfl

/-- First coordinate of `threeValNeg`. -/
@[simp, grind =] lemma fst_threeValNeg (v : Order.ConsistentPair Bool) :
    (threeValNeg v).fst = !v.snd := rfl

/-- Second coordinate of `threeValNeg`. -/
@[simp, grind =] lemma snd_threeValNeg (v : Order.ConsistentPair Bool) :
    (threeValNeg v).snd = !v.fst := rfl

/-- Kleene negation sends `threeValFalse` to `threeValTrue`. -/
@[simp] lemma threeValNeg_false : threeValNeg threeValFalse = threeValTrue := rfl

/-- Kleene negation fixes `threeValUndef`. -/
@[simp] lemma threeValNeg_undef : threeValNeg threeValUndef = threeValUndef := rfl

/-- Kleene negation sends `threeValTrue` to `threeValFalse`. -/
@[simp] lemma threeValNeg_true : threeValNeg threeValTrue = threeValFalse := rfl

/-- `threeValNeg` is an involution on `Order.ConsistentPair Bool`. -/
@[simp]
lemma threeValNeg_involutive (v : Order.ConsistentPair Bool) :
    threeValNeg (threeValNeg v) = v := by
  apply Order.ConsistentPair.ext <;> simp

/-- Every element of `Order.ConsistentPair Bool` is one of `threeValFalse`, `threeValUndef`,
or `threeValTrue`. -/
lemma eq_threeVal_cases (v : Order.ConsistentPair Bool) :
    v = threeValFalse ∨ v = threeValUndef ∨ v = threeValTrue := by
  have h := v.le_coord
  cases h1 : v.fst <;> cases h2 : v.snd
  · left; apply Order.ConsistentPair.ext <;> simp [h1, h2]
  · right; left; apply Order.ConsistentPair.ext <;> simp [h1, h2]
  · rw [h1, h2] at h; exact absurd h (by decide)
  · right; right; apply Order.ConsistentPair.ext <;> simp [h1, h2]

/-- First coordinate of `threeValInf`. -/
@[simp, grind =] lemma fst_threeValInf (S : Set (Order.ConsistentPair Bool)) :
    (threeValInf S).fst = sInf (Order.ConsistentPair.fst '' S) := rfl

/-- Second coordinate of `threeValInf`. -/
@[simp, grind =] lemma snd_threeValInf (S : Set (Order.ConsistentPair Bool)) :
    (threeValInf S).snd = sInf (Order.ConsistentPair.snd '' S) := rfl

private lemma bool_sInf_eq_true_iff {A : Set Bool} : sInf A = true ↔ ∀ b ∈ A, b = true := by
  constructor
  · intro h b hb
    have hle := sInf_le hb
    rw [h] at hle
    exact top_le_iff.mp hle
  · intro h
    refine eq_top_iff.mpr (le_sInf fun b hb ↦ ?_)
    rw [h b hb]
    exact le_rfl

/-- `(threeValInf S).fst = true` iff every element of `S` has first coordinate `true`. -/
lemma threeValInf_fst_eq_true (S : Set (Order.ConsistentPair Bool)) :
    (threeValInf S).fst = true ↔ ∀ v ∈ S, v.fst = true := by
  rw [fst_threeValInf, bool_sInf_eq_true_iff]
  exact ⟨fun h v hv ↦ h _ ⟨v, hv, rfl⟩, by rintro h _ ⟨v, hv, rfl⟩; exact h v hv⟩

/-- `(threeValInf S).snd = true` iff every element of `S` has second coordinate `true`. -/
lemma threeValInf_snd_eq_true (S : Set (Order.ConsistentPair Bool)) :
    (threeValInf S).snd = true ↔ ∀ v ∈ S, v.snd = true := by
  rw [snd_threeValInf, bool_sInf_eq_true_iff]
  exact ⟨fun h v hv ↦ h _ ⟨v, hv, rfl⟩, by rintro h _ ⟨v, hv, rfl⟩; exact h v hv⟩

/-- `threeValInf S = threeValTrue` iff every element of `S` equals `threeValTrue`. -/
lemma threeValInf_eq_true_iff (S : Set (Order.ConsistentPair Bool)) :
    threeValInf S = threeValTrue ↔ ∀ v ∈ S, v = threeValTrue := by
  constructor
  · intro h v hv
    have hv1 : v.fst = true := (threeValInf_fst_eq_true S).mp (by rw [h]; rfl) v hv
    have hle := v.le_coord
    rw [hv1] at hle
    exact Order.ConsistentPair.ext hv1 (top_le_iff.mp hle)
  · intro h
    refine Order.ConsistentPair.ext ?_ ?_
    · rw [fst_threeValTrue, threeValInf_fst_eq_true]
      intro v hv; rw [h v hv, fst_threeValTrue]
    · rw [snd_threeValTrue, threeValInf_snd_eq_true]
      intro v hv; rw [h v hv, snd_threeValTrue]

/-- `threeValInf S ≠ threeValFalse` iff every element of `S` is distinct from `threeValFalse`. -/
lemma threeValInf_ne_false_iff (S : Set (Order.ConsistentPair Bool)) :
    threeValInf S ≠ threeValFalse ↔ ∀ v ∈ S, v ≠ threeValFalse := by
  have hfalse : ∀ p : Order.ConsistentPair Bool, p ≠ threeValFalse ↔ p.snd = true := fun p ↦ by
    constructor
    · intro hp
      by_contra h
      have h2 : p.snd = false := Bool.eq_false_iff.mpr h
      have hle := p.le_coord
      rw [h2] at hle
      exact hp (Order.ConsistentPair.ext (le_bot_iff.mp hle) h2)
    · intro h2 hp; rw [hp, snd_threeValFalse] at h2; cases h2
  simp only [hfalse, threeValInf_snd_eq_true]

/-- Canonical truth-preserving equivalence between `Order.ConsistentPair Bool` and the
three-element Kleene chain `KleeneThreeChain`. -/
@[expose] def consistentPairBoolEquivKleene :
    Order.ConsistentPair Bool ≃ KleeneThreeChain where
  toFun v :=
    if v.fst then .top else if v.snd then .mid else .bot
  invFun k :=
    match k with
    | .bot => threeValFalse
    | .mid => threeValUndef
    | .top => threeValTrue
  left_inv v := by
    rcases eq_threeVal_cases v with rfl | rfl | rfl <;> rfl
  right_inv k := by
    cases k <;> rfl

/-- `consistentPairBoolEquivKleene` maps truth order `trLE` to the linear order on
`KleeneThreeChain`. -/
lemma consistentPairBoolEquivKleene_trLE_iff (u v : Order.ConsistentPair Bool) :
    Order.ConsistentPair.trLE u v ↔
      consistentPairBoolEquivKleene u ≤ consistentPairBoolEquivKleene v := by
  rcases eq_threeVal_cases u with rfl | rfl | rfl <;>
    rcases eq_threeVal_cases v with rfl | rfl | rfl <;>
    (rw [Order.ConsistentPair.trLE_iff];
      simp only [fst_threeValFalse, snd_threeValFalse, fst_threeValUndef, snd_threeValUndef,
        fst_threeValTrue, snd_threeValTrue];
      decide)

/-- `consistentPairBoolEquivKleene` intertwines `threeValNeg` with Kleene involution. -/
lemma consistentPairBoolEquivKleene_threeValNeg (v : Order.ConsistentPair Bool) :
    consistentPairBoolEquivKleene (threeValNeg v) =
      InvolutionLattice.inv (consistentPairBoolEquivKleene v) := by
  rcases eq_threeVal_cases v with rfl | rfl | rfl <;> rfl

/-- Canonical equivalence between explicit three-valued functions
`T → RelAtom Pred Const → KleeneThreeChain` and consistent pairs of two-valued interpretations
`Order.ConsistentPair (Interpretation Pred T Const)`. -/
@[expose] noncomputable def threeValInterpretationEquiv (Pred : ℕ → Type*) (T Const : Type*) :
    (T → RelAtom Pred Const → KleeneThreeChain) ≃
      Order.ConsistentPair (Interpretation Pred T Const) where
  toFun F :=
    Order.ConsistentPair.mk'
      (fun t ↦ { a : RelAtom Pred Const | F t a = .top })
      (fun t ↦ { a : RelAtom Pred Const | F t a ≠ .bot })
      (fun t a ha ↦ by
        simp only [Set.mem_ofPred] at ha ⊢
        rw [ha]
        decide)
  invFun I t a :=
    if propBool (a ∈ I.fst t) then .top else if propBool (a ∈ I.snd t) then .mid else .bot
  left_inv F := by
    funext t a
    dsimp only
    split_ifs with h1 h2
    · exact ((propBool_eq_true _).mp h1).symm
    · have hne : F t a ≠ .top := fun h ↦ h1 ((propBool_eq_true _).mpr h)
      have hnbot : F t a ≠ .bot := (propBool_eq_true _).mp h2
      cases h : F t a <;> simp_all
    · have hbot : ¬ (F t a ≠ .bot) := fun h ↦ h2 ((propBool_eq_true _).mpr h)
      exact (not_not.mp hbot).symm
  right_inv I := by
    apply Order.ConsistentPair.ext <;> funext t <;> ext a
    · change (if propBool (a ∈ I.fst t) = true then KleeneThreeChain.top
        else if propBool (a ∈ I.snd t) = true then KleeneThreeChain.mid
        else KleeneThreeChain.bot) = KleeneThreeChain.top ↔ a ∈ I.fst t
      split_ifs with h1 h2
      · exact ⟨fun _ ↦ (propBool_eq_true _).mp h1, fun _ ↦ rfl⟩
      · have ha1 : a ∉ I.fst t := fun h ↦ h1 ((propBool_eq_true _).mpr h)
        exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h ha1⟩
      · have ha1 : a ∉ I.fst t := fun h ↦ h1 ((propBool_eq_true _).mpr h)
        exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h ha1⟩
    · change (if propBool (a ∈ I.fst t) = true then KleeneThreeChain.top
        else if propBool (a ∈ I.snd t) = true then KleeneThreeChain.mid
        else KleeneThreeChain.bot) ≠ KleeneThreeChain.bot ↔ a ∈ I.snd t
      split_ifs with h1 h2
      · exact ⟨fun _ ↦ I.le_coord t ((propBool_eq_true _).mp h1), fun _ ↦ by decide⟩
      · exact ⟨fun _ ↦ (propBool_eq_true _).mp h2, fun _ ↦ by decide⟩
      · have ha2 : a ∉ I.snd t := fun h ↦ h2 ((propBool_eq_true _).mpr h)
        exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h ha2⟩

/-- First coordinate of `threeValInterpretationEquiv Pred T Const F`. -/
@[simp, grind =]
lemma fst_threeValInterpretationEquiv {Pred : ℕ → Type*} {T Const : Type*}
    (F : T → RelAtom Pred Const → KleeneThreeChain) (t : T) :
    (threeValInterpretationEquiv Pred T Const F).fst t =
      { a : RelAtom Pred Const | F t a = .top } :=
  rfl

/-- Second coordinate of `threeValInterpretationEquiv Pred T Const F`. -/
@[simp, grind =]
lemma snd_threeValInterpretationEquiv {Pred : ℕ → Type*} {T Const : Type*}
    (F : T → RelAtom Pred Const → KleeneThreeChain) (t : T) :
    (threeValInterpretationEquiv Pred T Const F).snd t =
      { a : RelAtom Pred Const | F t a ≠ .bot } :=
  rfl

end ThreeValTruthLemmas

section TwoValuedSemantics

variable {Pred : ℕ → Type*} {T Const : Type*} [LinearOrder T] [AddCommGroup T]

/-- Two-valued semantic evaluation $\llbracket M \rrbracket(I, t)$ of a ground metric atom
$M$ at time $t$ under a two-valued interpretation $I$. -/
@[expose] noncomputable def MetricAtom.evalTwoVal (m : MetricAtom Pred T Const)
    (I : Interpretation Pred T Const) (t : T) : Bool :=
  match m with
  | .top => true
  | .bot => false
  | .rel a => propBool (a ∈ I t)
  | .diamondMinus δ m' =>
    propBool (∃ t' : T, t - t' ∈ (δ : MetricInterval T) ∧ m'.evalTwoVal I t' = true)
  | .diamondPlus δ m' =>
    propBool (∃ t' : T, t' - t ∈ (δ : MetricInterval T) ∧ m'.evalTwoVal I t' = true)
  | .boxMinus δ m' =>
    propBool (∀ t' : T, t - t' ∈ (δ : MetricInterval T) → m'.evalTwoVal I t' = true)
  | .boxPlus δ m' =>
    propBool (∀ t' : T, t' - t ∈ (δ : MetricInterval T) → m'.evalTwoVal I t' = true)
  | .sinceOp δ m₁ m₂ =>
    propBool (∃ t' : T, t - t' ∈ (δ : MetricInterval T) ∧ m₂.evalTwoVal I t' = true ∧
      ∀ t'' ∈ Set.Ioo t' t, m₁.evalTwoVal I t'' = true)
  | .untilOp δ m₁ m₂ =>
    propBool (∃ t' : T, t' - t ∈ (δ : MetricInterval T) ∧ m₂.evalTwoVal I t' = true ∧
      ∀ t'' ∈ Set.Ioo t t', m₁.evalTwoVal I t'' = true)

/-- Evaluation of `MetricAtom.top` under two-valued semantics. -/
@[simp] lemma MetricAtom.evalTwoVal_top (I : Interpretation Pred T Const) (t : T) :
    (MetricAtom.top : MetricAtom Pred T Const).evalTwoVal I t = true := rfl

/-- Evaluation of `MetricAtom.bot` under two-valued semantics. -/
@[simp] lemma MetricAtom.evalTwoVal_bot (I : Interpretation Pred T Const) (t : T) :
    (MetricAtom.bot : MetricAtom Pred T Const).evalTwoVal I t = false := rfl

/-- Evaluation of a ground relational atom `MetricAtom.rel a` under two-valued semantics. -/
@[simp] lemma MetricAtom.evalTwoVal_rel_eq_true (a : RelAtom Pred Const)
    (I : Interpretation Pred T Const) (t : T) :
    (MetricAtom.rel a : MetricAtom Pred T Const).evalTwoVal I t = true ↔ a ∈ I t :=
  propBool_eq_true _

/-- Evaluation of $\diamondminus_\delta M$ under two-valued semantics. -/
@[simp] lemma MetricAtom.evalTwoVal_diamondMinus_eq_true (δ : NonnegMetricInterval T)
    (m : MetricAtom Pred T Const) (I : Interpretation Pred T Const) (t : T) :
    (MetricAtom.diamondMinus δ m).evalTwoVal I t = true ↔
      ∃ t' : T, t - t' ∈ (δ : MetricInterval T) ∧ m.evalTwoVal I t' = true :=
  propBool_eq_true _

/-- Evaluation of $\diamondplus_\delta M$ under two-valued semantics. -/
@[simp] lemma MetricAtom.evalTwoVal_diamondPlus_eq_true (δ : NonnegMetricInterval T)
    (m : MetricAtom Pred T Const) (I : Interpretation Pred T Const) (t : T) :
    (MetricAtom.diamondPlus δ m).evalTwoVal I t = true ↔
      ∃ t' : T, t' - t ∈ (δ : MetricInterval T) ∧ m.evalTwoVal I t' = true :=
  propBool_eq_true _

/-- Evaluation of $\boxminus_\delta M$ under two-valued semantics. -/
@[simp] lemma MetricAtom.evalTwoVal_boxMinus_eq_true (δ : NonnegMetricInterval T)
    (m : MetricAtom Pred T Const) (I : Interpretation Pred T Const) (t : T) :
    (MetricAtom.boxMinus δ m).evalTwoVal I t = true ↔
      ∀ t' : T, t - t' ∈ (δ : MetricInterval T) → m.evalTwoVal I t' = true :=
  propBool_eq_true _

/-- Evaluation of $\boxplus_\delta M$ under two-valued semantics. -/
@[simp] lemma MetricAtom.evalTwoVal_boxPlus_eq_true (δ : NonnegMetricInterval T)
    (m : MetricAtom Pred T Const) (I : Interpretation Pred T Const) (t : T) :
    (MetricAtom.boxPlus δ m).evalTwoVal I t = true ↔
      ∀ t' : T, t' - t ∈ (δ : MetricInterval T) → m.evalTwoVal I t' = true :=
  propBool_eq_true _

/-- Evaluation of $M_1 \mathcal{S}_\delta M_2$ under two-valued semantics. -/
@[simp] lemma MetricAtom.evalTwoVal_sinceOp_eq_true (δ : NonnegMetricInterval T)
    (m₁ m₂ : MetricAtom Pred T Const) (I : Interpretation Pred T Const) (t : T) :
    (MetricAtom.sinceOp δ m₁ m₂).evalTwoVal I t = true ↔
      ∃ t' : T, t - t' ∈ (δ : MetricInterval T) ∧ m₂.evalTwoVal I t' = true ∧
        ∀ t'' ∈ Set.Ioo t' t, m₁.evalTwoVal I t'' = true :=
  propBool_eq_true _

/-- Evaluation of $M_1 \mathcal{U}_\delta M_2$ under two-valued semantics. -/
@[simp] lemma MetricAtom.evalTwoVal_untilOp_eq_true (δ : NonnegMetricInterval T)
    (m₁ m₂ : MetricAtom Pred T Const) (I : Interpretation Pred T Const) (t : T) :
    (MetricAtom.untilOp δ m₁ m₂).evalTwoVal I t = true ↔
      ∃ t' : T, t' - t ∈ (δ : MetricInterval T) ∧ m₂.evalTwoVal I t' = true ∧
        ∀ t'' ∈ Set.Ioo t t', m₁.evalTwoVal I t'' = true :=
  propBool_eq_true _

private lemma bool_eq_iff_true_iff (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private lemma bool_sSup_exists_eq_true {α : Type*} (P : α → Prop) (f : α → Bool) :
    (∃ x, P x ∧ f x = true) ↔ sSup { v : Bool | ∃ x, P x ∧ v = f x } = true := by
  constructor
  · rintro ⟨x, hx, hfx⟩
    exact top_le_iff.mp (le_sSup ⟨x, hx, hfx.symm⟩)
  · intro hsup
    by_contra hno
    have hle : sSup { v : Bool | ∃ x, P x ∧ v = f x } ≤ false := by
      refine sSup_le ?_
      rintro v ⟨x, hx, rfl⟩
      exact (Bool.eq_false_iff.mpr fun h ↦ hno ⟨x, hx, h⟩).le
    rw [hsup] at hle
    exact absurd hle (by decide)

/-- Lattice supremum formula for $\llbracket \diamondminus_\delta M \rrbracket(I, t)$. -/
lemma MetricAtom.evalTwoVal_diamondMinus_eq_sSup (δ : NonnegMetricInterval T)
    (m : MetricAtom Pred T Const) (I : Interpretation Pred T Const) (t : T) :
    (MetricAtom.diamondMinus δ m).evalTwoVal I t =
      sSup { v : Bool | ∃ t' : T, t - t' ∈ (δ : MetricInterval T) ∧ v = m.evalTwoVal I t' } :=
  bool_eq_iff_true_iff _ _
    ((evalTwoVal_diamondMinus_eq_true δ m I t).trans (bool_sSup_exists_eq_true _ _))

/-- Lattice supremum formula for $\llbracket \diamondplus_\delta M \rrbracket(I, t)$. -/
lemma MetricAtom.evalTwoVal_diamondPlus_eq_sSup (δ : NonnegMetricInterval T)
    (m : MetricAtom Pred T Const) (I : Interpretation Pred T Const) (t : T) :
    (MetricAtom.diamondPlus δ m).evalTwoVal I t =
      sSup { v : Bool | ∃ t' : T, t' - t ∈ (δ : MetricInterval T) ∧ v = m.evalTwoVal I t' } :=
  bool_eq_iff_true_iff _ _
    ((evalTwoVal_diamondPlus_eq_true δ m I t).trans (bool_sSup_exists_eq_true _ _))

/-- Lattice infimum formula for $\llbracket \boxminus_\delta M \rrbracket(I, t)$. -/
lemma MetricAtom.evalTwoVal_boxMinus_eq_sInf (δ : NonnegMetricInterval T)
    (m : MetricAtom Pred T Const) (I : Interpretation Pred T Const) (t : T) :
    (MetricAtom.boxMinus δ m).evalTwoVal I t =
      sInf { v : Bool | ∃ t' : T, t - t' ∈ (δ : MetricInterval T) ∧ v = m.evalTwoVal I t' } := by
  apply bool_eq_iff_true_iff
  rw [evalTwoVal_boxMinus_eq_true, bool_sInf_eq_true_iff]
  exact ⟨by rintro h v ⟨t', ht', rfl⟩; exact h t' ht', fun h t' ht' ↦ h _ ⟨t', ht', rfl⟩⟩

/-- Lattice infimum formula for $\llbracket \boxplus_\delta M \rrbracket(I, t)$. -/
lemma MetricAtom.evalTwoVal_boxPlus_eq_sInf (δ : NonnegMetricInterval T)
    (m : MetricAtom Pred T Const) (I : Interpretation Pred T Const) (t : T) :
    (MetricAtom.boxPlus δ m).evalTwoVal I t =
      sInf { v : Bool | ∃ t' : T, t' - t ∈ (δ : MetricInterval T) ∧ v = m.evalTwoVal I t' } := by
  apply bool_eq_iff_true_iff
  rw [evalTwoVal_boxPlus_eq_true, bool_sInf_eq_true_iff]
  exact ⟨by rintro h v ⟨t', ht', rfl⟩; exact h t' ht', fun h t' ht' ↦ h _ ⟨t', ht', rfl⟩⟩

/-- Two-valued evaluation of every ground metric atom is monotone in the interpretation $I$. -/
theorem MetricAtom.evalTwoVal_mono (m : MetricAtom Pred T Const)
    {I₁ I₂ : Interpretation Pred T Const} (hI : I₁ ≤ I₂) (t : T) :
    m.evalTwoVal I₁ t ≤ m.evalTwoVal I₂ t := by
  induction m generalizing t with
  | top | bot => exact le_rfl
  | rel a =>
    rw [Bool.le_iff_imp, evalTwoVal_rel_eq_true, evalTwoVal_rel_eq_true]
    exact fun h ↦ hI t h
  | diamondMinus δ m ih =>
    rw [Bool.le_iff_imp, evalTwoVal_diamondMinus_eq_true, evalTwoVal_diamondMinus_eq_true]
    rintro ⟨t', ht', hm⟩
    exact ⟨t', ht', Bool.le_iff_imp.mp (ih t') hm⟩
  | diamondPlus δ m ih =>
    rw [Bool.le_iff_imp, evalTwoVal_diamondPlus_eq_true, evalTwoVal_diamondPlus_eq_true]
    rintro ⟨t', ht', hm⟩
    exact ⟨t', ht', Bool.le_iff_imp.mp (ih t') hm⟩
  | boxMinus δ m ih =>
    rw [Bool.le_iff_imp, evalTwoVal_boxMinus_eq_true, evalTwoVal_boxMinus_eq_true]
    exact fun h t' ht' ↦ Bool.le_iff_imp.mp (ih t') (h t' ht')
  | boxPlus δ m ih =>
    rw [Bool.le_iff_imp, evalTwoVal_boxPlus_eq_true, evalTwoVal_boxPlus_eq_true]
    exact fun h t' ht' ↦ Bool.le_iff_imp.mp (ih t') (h t' ht')
  | sinceOp δ m₁ m₂ ih₁ ih₂ =>
    rw [Bool.le_iff_imp, evalTwoVal_sinceOp_eq_true, evalTwoVal_sinceOp_eq_true]
    rintro ⟨t', ht', hm₂, hm₁⟩
    exact ⟨t', ht', Bool.le_iff_imp.mp (ih₂ t') hm₂,
      fun t'' ht'' ↦ Bool.le_iff_imp.mp (ih₁ t'') (hm₁ t'' ht'')⟩
  | untilOp δ m₁ m₂ ih₁ ih₂ =>
    rw [Bool.le_iff_imp, evalTwoVal_untilOp_eq_true, evalTwoVal_untilOp_eq_true]
    rintro ⟨t', ht', hm₂, hm₁⟩
    exact ⟨t', ht', Bool.le_iff_imp.mp (ih₂ t') hm₂,
      fun t'' ht'' ↦ Bool.le_iff_imp.mp (ih₁ t'') (hm₁ t'' ht'')⟩

end TwoValuedSemantics

section TwoValuedBodyAndModels

variable {Pred : ℕ → Type*} {T Const : Type*} [LinearOrder T] [AddCommGroup T]

/-- Two-valued evaluation of a body literal at time $t$. -/
@[expose] noncomputable def BodyLit.evalTwoVal :
    BodyLit Pred T Const → Interpretation Pred T Const → T → Bool
  | .pos m, I, t => m.evalTwoVal I t
  | .neg m, I, t => !(m.evalTwoVal I t)

/-- Evaluation of a positive body literal under two-valued semantics. -/
@[simp] lemma BodyLit.evalTwoVal_pos (m : MetricAtom Pred T Const)
    (I : Interpretation Pred T Const) (t : T) :
    (BodyLit.pos m).evalTwoVal I t = m.evalTwoVal I t := rfl

/-- Evaluation of a negated body literal under two-valued semantics. -/
@[simp] lemma BodyLit.evalTwoVal_neg (m : MetricAtom Pred T Const)
    (I : Interpretation Pred T Const) (t : T) :
    (BodyLit.neg m).evalTwoVal I t = !(m.evalTwoVal I t) := rfl

/-- Two-valued evaluation $\llbracket E_1 \wedge \dots \wedge E_m \rrbracket(I, t)$ of a
conjunctive rule body at time $t$. -/
@[expose] noncomputable def evalTwoValBody (B : List (BodyLit Pred T Const))
    (I : Interpretation Pred T Const) (t : T) : Bool :=
  sInf { v : Bool | ∃ e ∈ B, v = e.evalTwoVal I t }

/-- Truth condition for `evalTwoValBody`. -/
@[simp]
lemma evalTwoValBody_eq_true_iff (B : List (BodyLit Pred T Const))
    (I : Interpretation Pred T Const) (t : T) :
    evalTwoValBody B I t = true ↔ ∀ e ∈ B, e.evalTwoVal I t = true := by
  rw [evalTwoValBody, bool_sInf_eq_true_iff]
  constructor
  · intro h e he
    exact h _ ⟨e, he, rfl⟩
  · rintro h _ ⟨e, he, rfl⟩
    exact h e he

private lemma mem_bodyLits_pos_iff (r : Rule Pred T Const) (m : MetricAtom Pred T Const) :
    BodyLit.pos m ∈ r.bodyLits ↔ m ∈ r.posBody := by
  change BodyLit.pos m ∈ r.posBody.map BodyLit.pos ++ r.negBody.map BodyLit.neg ↔ m ∈ r.posBody
  simp

private lemma mem_bodyLits_neg_iff (r : Rule Pred T Const) (m : MetricAtom Pred T Const) :
    BodyLit.neg m ∈ r.bodyLits ↔ m ∈ r.negBody := by
  change BodyLit.neg m ∈ r.posBody.map BodyLit.pos ++ r.negBody.map BodyLit.neg ↔ m ∈ r.negBody
  simp

/-- Two-valued body evaluation of a rule holds iff every positive body atom evaluates to `true` and
every negated body atom evaluates to `false`. -/
lemma evalTwoValBody_rule_iff (r : Rule Pred T Const)
    (I : Interpretation Pred T Const) (t : T) :
    evalTwoValBody r.bodyLits I t = true ↔
      (∀ m ∈ r.posBody, m.evalTwoVal I t = true) ∧
      (∀ m ∈ r.negBody, m.evalTwoVal I t = false) := by
  rw [evalTwoValBody_eq_true_iff]
  constructor
  · intro h
    exact ⟨fun m hm ↦ h (.pos m) ((mem_bodyLits_pos_iff r m).mpr hm),
      fun m hm ↦ by simpa using h (.neg m) ((mem_bodyLits_neg_iff r m).mpr hm)⟩
  · rintro ⟨hpos, hneg⟩ e he
    cases e with
    | pos m => exact hpos m ((mem_bodyLits_pos_iff r m).mp he)
    | neg m => simp [hneg m ((mem_bodyLits_neg_iff r m).mp he)]

/-- A two-valued interpretation $I$ is a **two-valued model of a program** $\Pi$ iff for every
ground rule $M \leftarrow B \in \mathsf{ground}(\Pi)$ and every $t \in T$,
$\llbracket B \rrbracket(I, t) \le_\tau \llbracket M \rrbracket(I, t)$. -/
def IsTwoValProgramModel {Var : Type*} [DecidableEq Var]
    (I : Interpretation Pred T Const) (P : Program Pred T Const Var) : Prop :=
  ∀ g ∈ P.ground, ∀ t : T, evalTwoValBody g.bodyLits I t ≤ g.head.toMetricAtom.evalTwoVal I t

/-- Unfolding characterization of `IsTwoValProgramModel`. -/
@[simp, grind =]
lemma isTwoValProgramModel_iff {Var : Type*} [DecidableEq Var]
    (I : Interpretation Pred T Const) (P : Program Pred T Const Var) :
    IsTwoValProgramModel I P ↔
      ∀ g ∈ P.ground, ∀ t : T,
        evalTwoValBody g.bodyLits I t ≤ g.head.toMetricAtom.evalTwoVal I t :=
  Iff.rfl

/-- A two-valued interpretation $I$ is a **two-valued model of $\mathcal{D}$ and $\Pi$** iff it
is a model of both $\Pi$ and $\mathcal{D}$. -/
def IsTwoValModel {Var : Type*} [DecidableEq Var]
    (I : Interpretation Pred T Const) (D : Dataset Pred T Const)
    (P : Program Pred T Const Var) : Prop :=
  IsTwoValProgramModel I P ∧ IsDatasetModel I D

/-- Unfolding characterization of `IsTwoValModel`. -/
@[simp, grind =]
lemma isTwoValModel_iff {Var : Type*} [DecidableEq Var]
    (I : Interpretation Pred T Const) (D : Dataset Pred T Const)
    (P : Program Pred T Const Var) :
    IsTwoValModel I D P ↔ IsTwoValProgramModel I P ∧ IsDatasetModel I D :=
  Iff.rfl

end TwoValuedBodyAndModels

end Papers.arxiv_2601_03841
