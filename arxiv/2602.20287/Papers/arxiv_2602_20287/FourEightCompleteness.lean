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

public import Papers.arxiv_2602_20287.FourEightCanonical
public import Papers.arxiv_2602_20287.FourEightCounterexamples

/-!
# Canonical Truth Lemma and Soundness-Completeness of Four-Eight Modal Logic

This module completes Section 4 under standard Lean axioms by establishing:

1. **Counterexample and sharp repair for canonical $\Box$-non-membership**: on $S = \{p\}$, there
   exists a canonical world $w$ with $\Box p \notin w$ for which $S \cup \{\alpha \mid \Box \alpha
   \in w\} \cup \{\neg p\}$ is locally inconsistent
   (`exists_canonicalWorld_box_notMem_and_insert_neg_inconsistent`), while contraposing repaired
   `(IN')` yields the disjunctive $S$-local consistency lemma `canonical_box_notMem_consistent_or`.
2. **Canonical valuation truth lemmas**: syntactic membership of $\varphi$ and $\circ \varphi$ at
   each world $w = (i, \Lambda)$ characterizes all four truth values $\{1, 0, z_i, -z_i\}$ in both
   the three-subalgebra canonical model `canonicalModel hS` (`evalModalBall_canonicalModel_iff`) and
   the two-subalgebra restriction `twoLatCanonicalModel hS`
   (`evalModalBall_twoLatCanonicalModel_iff`), whose worlds never carry subalgebra $B_2$
   (`twoLatCanonicalFrame_latIdx_ne_two`).
3. **Soundness and completeness**: global derivability `ModalBallProves S φ` is equivalent to
   global semantic consequence `GlobalEntails S φ` (`modalBallProves_iff_globalEntails`), and
   `IsModalBallTheorem φ` is equivalent to validity across all `FourEightModel`s
   (`isModalBallTheorem_iff_forall_valid`).

## Main declarations

- `Papers.arxiv_2602_20287.exists_canonicalWorld_box_notMem_and_insert_neg_inconsistent`:
  canonical-model counterexample to the literal $\Box$-non-membership statement.
- `Papers.arxiv_2602_20287.canonical_box_notMem_consistent_or`: sharp disjunctive $S$-local
  consistency lemma from $\Box \varphi \notin \Lambda$.
- `Papers.arxiv_2602_20287.evalModalBall_canonicalModel_iff`,
  `Papers.arxiv_2602_20287.evalModalBall_twoLatCanonicalModel_iff`: truth lemmas on
  `canonicalModel` and `twoLatCanonicalModel`.
- `Papers.arxiv_2602_20287.GlobalEntails.modalBallProves`,
  `Papers.arxiv_2602_20287.modalBallProves_iff_globalEntails`,
  `Papers.arxiv_2602_20287.isModalBallTheorem_iff_forall_valid`: global and theorem-level
  completeness and soundness-completeness biconditionals.
- `Papers.arxiv_2602_20287.twoLatCanonicalFrame_latIdx_ne_two`,
  `Papers.arxiv_2602_20287.not_exists_three_distinct_lat_twoLatCanonicalFrame`: two-subalgebra
  frame restriction properties.

## Source correspondence

- `main.tex` (`arXiv:2602.20287v1`, Section 4
  `\label{sec:four-eight-logics}`):
  - `\label{boxnotin}` (lines 518–526): `canonical_box_notMem_consistent_or` and
    `exists_canonicalWorld_box_notMem_and_insert_neg_inconsistent`.
  - `\label{valuation_canonical_model}` (lines 528–563): `evalModalBall_canonicalModel_iff`.
  - Remark & `\label{valuation_canonical_model_2lattices}` (lines 565–582):
    `evalModalBall_twoLatCanonicalModel_iff`, `twoLatCanonicalFrame_latIdx_ne_two`,
    `not_exists_three_distinct_lat_twoLatCanonicalFrame`.
  - `\label{sound-complete-modal}` (lines 586–600): `GlobalEntails.modalBallProves`,
    `modalBallProves_iff_globalEntails`, `isModalBallTheorem_iff_forall_valid`.

## Formalization Notes

- Documented in `README.md#formalization-notes` (Item 3c):
  `exists_canonicalWorld_box_notMem_and_insert_neg_inconsistent` and
  `canonical_box_notMem_consistent_or`.
-/

public section

namespace Papers.arxiv_2602_20287

universe u

/-! ### Propositional $\mathcal{B}_4^\circ$-schema helpers via `Bool × Bool` completeness -/

section SchemaHelpers

variable {Var : Type u}

@[simp]
private lemma ballOp_boolPair (a b : Bool) : ballOp (a, b) = (a == b, a == b) := by
  cases a <;> cases b
  · change ballOp (⊥ : Bool × Bool) = ⊤; simp
  · rw [ballOp_of_ne (by decide) (by decide)]; rfl
  · rw [ballOp_of_ne (by decide) (by decide)]; rfl
  · change ballOp (⊤ : Bool × Bool) = ⊤; simp

private lemma boolPair_compl (a b : Bool) : (a, b)ᶜ = (!a, !b) := by
  cases a <;> cases b <;> decide

private lemma boolPair_sup (a b c d : Bool) : (a, b) ⊔ (c, d) = (a || c, b || d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private lemma boolPair_inf (a b c d : Bool) : (a, b) ⊓ (c, d) = (a && c, b && d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private def evalBoolPair {α : Type*} (v : α → Bool × Bool) : BallFormula α → Bool × Bool
  | .var p => v p
  | .neg φ => (!(evalBoolPair v φ).1, !(evalBoolPair v φ).2)
  | .ball φ =>
      let x := evalBoolPair v φ
      (x.1 == x.2, x.1 == x.2)
  | .and φ ψ =>
      let x := evalBoolPair v φ
      let y := evalBoolPair v ψ
      (x.1 && y.1, x.2 && y.2)
  | .or φ ψ =>
      let x := evalBoolPair v φ
      let y := evalBoolPair v ψ
      (x.1 || y.1, x.2 || y.2)

@[simp]
private lemma evalBoolPair_var {α : Type*} (v : α → Bool × Bool) (p : α) :
    evalBoolPair v (.var p) = v p := rfl

@[simp]
private lemma evalBoolPair_neg {α : Type*} (v : α → Bool × Bool) (φ : BallFormula α) :
    evalBoolPair v φ.neg = (!(evalBoolPair v φ).1, !(evalBoolPair v φ).2) := rfl

@[simp]
private lemma evalBoolPair_ball {α : Type*} (v : α → Bool × Bool) (φ : BallFormula α) :
    evalBoolPair v φ.ball =
      ((evalBoolPair v φ).1 == (evalBoolPair v φ).2,
        (evalBoolPair v φ).1 == (evalBoolPair v φ).2) := rfl

@[simp]
private lemma evalBoolPair_and {α : Type*} (v : α → Bool × Bool) (φ ψ : BallFormula α) :
    evalBoolPair v (φ.and ψ) =
      ((evalBoolPair v φ).1 && (evalBoolPair v ψ).1,
        (evalBoolPair v φ).2 && (evalBoolPair v ψ).2) := rfl

@[simp]
private lemma evalBoolPair_or {α : Type*} (v : α → Bool × Bool) (φ ψ : BallFormula α) :
    evalBoolPair v (φ.or ψ) =
      ((evalBoolPair v φ).1 || (evalBoolPair v ψ).1,
        (evalBoolPair v φ).2 || (evalBoolPair v ψ).2) := rfl

@[simp]
private lemma evalBoolPair_imp {α : Type*} (v : α → Bool × Bool) (φ ψ : BallFormula α) :
    evalBoolPair v (φ.imp ψ) =
      (!(evalBoolPair v φ).1 || (evalBoolPair v ψ).1,
        !(evalBoolPair v φ).2 || (evalBoolPair v ψ).2) := by
  rw [BallFormula.imp_def]; rfl

@[simp]
private lemma evalBoolPair_iff {α : Type*} (v : α → Bool × Bool) (φ ψ : BallFormula α) :
    evalBoolPair v (φ.iff ψ) =
      ((!(evalBoolPair v φ).1 || (evalBoolPair v ψ).1) &&
          (!(evalBoolPair v ψ).1 || (evalBoolPair v φ).1),
        (!(evalBoolPair v φ).2 || (evalBoolPair v ψ).2) &&
          (!(evalBoolPair v ψ).2 || (evalBoolPair v φ).2)) := by
  rw [BallFormula.iff_def, evalBoolPair_and, evalBoolPair_imp, evalBoolPair_imp]

private lemma eval_eq_evalBoolPair {α : Type*} (v : α → Bool × Bool) :
    ∀ Φ : BallFormula α, Φ.eval v = evalBoolPair v Φ
  | .var p => by rw [BallFormula.eval_var, evalBoolPair_var]
  | .neg φ => by
      rw [BallFormula.eval_neg, eval_eq_evalBoolPair v φ, evalBoolPair_neg]
      rcases evalBoolPair v φ with ⟨a, b⟩
      exact boolPair_compl a b
  | .ball φ => by
      rw [BallFormula.eval_ball, eval_eq_evalBoolPair v φ, evalBoolPair_ball]
      rcases evalBoolPair v φ with ⟨a, b⟩
      exact ballOp_boolPair a b
  | .and φ ψ => by
      rw [BallFormula.eval_and, eval_eq_evalBoolPair v φ, eval_eq_evalBoolPair v ψ,
        evalBoolPair_and]
      rcases evalBoolPair v φ with ⟨a, b⟩
      rcases evalBoolPair v ψ with ⟨c, d⟩
      exact boolPair_inf a b c d
  | .or φ ψ => by
      rw [BallFormula.eval_or, eval_eq_evalBoolPair v φ, eval_eq_evalBoolPair v ψ,
        evalBoolPair_or]
      rcases evalBoolPair v φ with ⟨a, b⟩
      rcases evalBoolPair v ψ with ⟨c, d⟩
      exact boolPair_sup a b c d

private lemma isModalBallTheorem_subst_of_boolPair
    (Φ : BallFormula (ModalBallFormula Var))
    (hval : ∀ v : ModalBallFormula Var → Bool × Bool, evalBoolPair v Φ = (true, true)) :
    IsModalBallTheorem Φ.substModal := by
  have hvalid : ValidInBallAlgebra boolPairUltrafilter Φ := by
    rw [validInBallAlgebra_iff]
    intro v
    rw [eval_eq_evalBoolPair, hval v]
    exact boolPairUltrafilter.top_mem
  exact .b4Subst Φ
    ((validInBallAlgebra_iff_isB4Theorem (by decide) boolPairUltrafilter).mp hvalid)

private lemma isModalBallTheorem_box_imp_of_imp {α β : ModalBallFormula Var}
    (h : IsModalBallTheorem (α.imp β)) :
    IsModalBallTheorem (α.box.imp β.box) :=
  .mp (.axKModal α β) h.nec

private lemma isModalBallTheorem_not_and_neg (φ : ModalBallFormula Var) :
    IsModalBallTheorem (φ.and φ.neg).neg := by
  simpa using isModalBallTheorem_subst_of_boolPair
    ((BallFormula.var φ).and (BallFormula.var φ).neg).neg
    fun v ↦ by rcases hv : v φ with ⟨_ | _, _ | _⟩ <;> simp [hv]

private lemma isModalBallTheorem_neg_ball_iff (φ : ModalBallFormula Var) :
    IsModalBallTheorem (φ.neg.ball.iff φ.ball) := by
  simpa using isModalBallTheorem_subst_of_boolPair
    ((BallFormula.var φ).neg.ball.iff (BallFormula.var φ).ball)
    fun v ↦ by rcases hv : v φ with ⟨_ | _, _ | _⟩ <;> simp [hv]

private lemma isModalBallTheorem_ball_ball (φ : ModalBallFormula Var) :
    IsModalBallTheorem φ.ball.ball := by
  simpa using isModalBallTheorem_subst_of_boolPair
    (BallFormula.var φ).ball.ball
    fun v ↦ by rcases hv : v φ with ⟨_ | _, _ | _⟩ <;> simp [hv]

private lemma isModalBallTheorem_and_ball_iff (α β : ModalBallFormula Var) :
    let d₁ := α.neg.and α.ball
    let d₂ := β.neg.and β.ball
    let d₃ := α.ball.and β.ball
    let d₄ := (α.ball.neg.and β.ball.neg).and (α.iff β).neg
    IsModalBallTheorem (((α.and β).ball).iff ((d₁.or d₂).or (d₃.or d₄))) := by
  intro d₁ d₂ d₃ d₄
  let a : BallFormula (ModalBallFormula Var) := .var α
  let b : BallFormula (ModalBallFormula Var) := .var β
  let B₁ := a.neg.and a.ball
  let B₂ := b.neg.and b.ball
  let B₃ := a.ball.and b.ball
  let B₄ := (a.ball.neg.and b.ball.neg).and (a.iff b).neg
  simpa [a, b, B₁, B₂, B₃, B₄, d₁, d₂, d₃, d₄] using
    isModalBallTheorem_subst_of_boolPair
      (((a.and b).ball).iff ((B₁.or B₂).or (B₃.or B₄)))
      fun v ↦ by
        rcases hva : v α with ⟨_ | _, _ | _⟩ <;>
          rcases hvb : v β with ⟨_ | _, _ | _⟩ <;>
          simp [a, b, B₁, B₂, B₃, B₄, hva, hvb]

private lemma isModalBallTheorem_or_ball_iff (α β : ModalBallFormula Var) :
    let d₁ := α.and α.ball
    let d₂ := β.and β.ball
    let d₃ := α.ball.and β.ball
    let d₄ := (α.ball.neg.and β.ball.neg).and (α.iff β).neg
    IsModalBallTheorem (((α.or β).ball).iff ((d₁.or d₂).or (d₃.or d₄))) := by
  intro d₁ d₂ d₃ d₄
  let a : BallFormula (ModalBallFormula Var) := .var α
  let b : BallFormula (ModalBallFormula Var) := .var β
  let B₁ := a.and a.ball
  let B₂ := b.and b.ball
  let B₃ := a.ball.and b.ball
  let B₄ := (a.ball.neg.and b.ball.neg).and (a.iff b).neg
  simpa [a, b, B₁, B₂, B₃, B₄, d₁, d₂, d₃, d₄] using
    isModalBallTheorem_subst_of_boolPair
      (((a.or b).ball).iff ((B₁.or B₂).or (B₃.or B₄)))
      fun v ↦ by
        rcases hva : v α with ⟨_ | _, _ | _⟩ <;>
          rcases hvb : v β with ⟨_ | _, _ | _⟩ <;>
          simp [a, b, B₁, B₂, B₃, B₄, hva, hvb]

private lemma isModalBallTheorem_box_iff_neg_neg_box (ψ : ModalBallFormula Var) :
    IsModalBallTheorem (ψ.box.imp ψ.neg.neg.box) ∧
      IsModalBallTheorem (ψ.neg.neg.box.imp ψ.box) := by
  have h₁ : IsModalBallTheorem (ψ.imp ψ.neg.neg) := by
    simpa using isModalBallTheorem_subst_of_boolPair
      ((BallFormula.var ψ).imp (BallFormula.var ψ).neg.neg)
      fun v ↦ by rcases hv : v ψ with ⟨_ | _, _ | _⟩ <;> simp [hv]
  have h₂ : IsModalBallTheorem (ψ.neg.neg.imp ψ) := by
    simpa using isModalBallTheorem_subst_of_boolPair
      ((BallFormula.var ψ).neg.neg.imp (BallFormula.var ψ))
      fun v ↦ by rcases hv : v ψ with ⟨_ | _, _ | _⟩ <;> simp [hv]
  exact ⟨isModalBallTheorem_box_imp_of_imp h₁, isModalBallTheorem_box_imp_of_imp h₂⟩

private lemma isModalBallTheorem_imp_not_neg_and_not_ball (ψ : ModalBallFormula Var) :
    IsModalBallTheorem (ψ.imp (ψ.neg.and ψ.ball.neg).neg) := by
  simpa using isModalBallTheorem_subst_of_boolPair
    ((BallFormula.var ψ).imp ((BallFormula.var ψ).neg.and (BallFormula.var ψ).ball.neg).neg)
    fun v ↦ by rcases hv : v ψ with ⟨_ | _, _ | _⟩ <;> simp [hv]

private lemma isModalBallTheorem_ball_imp_filter_pos (ψ : ModalBallFormula Var) :
    let θ := (ψ.and ψ.ball.neg).neg
    IsModalBallTheorem (ψ.ball.imp (θ.and θ.ball)) := by
  intro θ
  let p : BallFormula (ModalBallFormula Var) := .var ψ
  let t := (p.and p.ball.neg).neg
  simpa [p, t, θ] using isModalBallTheorem_subst_of_boolPair
    (p.ball.imp (t.and t.ball))
    fun v ↦ by rcases hv : v ψ with ⟨_ | _, _ | _⟩ <;> simp [p, t, hv]

private lemma isModalBallTheorem_ball_imp_filter_neg (ψ : ModalBallFormula Var) :
    let θ := (ψ.neg.and ψ.ball.neg).neg
    IsModalBallTheorem (ψ.ball.imp (θ.and θ.ball)) := by
  intro θ
  let p : BallFormula (ModalBallFormula Var) := .var ψ
  let t := (p.neg.and p.ball.neg).neg
  simpa [p, t, θ] using isModalBallTheorem_subst_of_boolPair
    (p.ball.imp (t.and t.ball))
    fun v ↦ by rcases hv : v ψ with ⟨_ | _, _ | _⟩ <;> simp [p, t, hv]

private lemma isModalBallTheorem_nb_diff_classical (ψ : ModalBallFormula Var) :
    IsModalBallTheorem (((ψ.ball.imp ψ).and (ψ.imp ψ.ball).ball).imp (ψ.and ψ.ball)) := by
  let p : BallFormula (ModalBallFormula Var) := .var ψ
  simpa [p] using isModalBallTheorem_subst_of_boolPair
    (((p.ball.imp p).and (p.imp p.ball).ball).imp (p.and p.ball))
    fun v ↦ by rcases hv : v ψ with ⟨_ | _, _ | _⟩ <;> simp [p, hv]

private lemma isModalBallTheorem_ball_imp_self_classical (ψ : ModalBallFormula Var) :
    let θ := ψ.ball.imp ψ
    IsModalBallTheorem (((θ.and θ.ball).neg).imp (ψ.neg.and ψ.ball)) := by
  intro θ
  let p : BallFormula (ModalBallFormula Var) := .var ψ
  let t := p.ball.imp p
  simpa [p, t, θ] using isModalBallTheorem_subst_of_boolPair
    (((t.and t.ball).neg).imp (p.neg.and p.ball))
    fun v ↦ by rcases hv : v ψ with ⟨_ | _, _ | _⟩ <;> simp [p, t, hv]

private lemma isModalBallTheorem_imp_ball_classical (ψ : ModalBallFormula Var) :
    let θ := ψ.imp ψ.ball
    IsModalBallTheorem (ψ.ball.imp (θ.and θ.ball)) := by
  intro θ
  let p : BallFormula (ModalBallFormula Var) := .var ψ
  let t := p.imp p.ball
  simpa [p, t, θ] using isModalBallTheorem_subst_of_boolPair
    (p.ball.imp (t.and t.ball))
    fun v ↦ by rcases hv : v ψ with ⟨_ | _, _ | _⟩ <;> simp [p, t, hv]

end SchemaHelpers

/-! ### Counterexample and sharp repair for canonical $\Box$-non-membership -/

section BoxNotMem

variable {Var : Type u}

private lemma isSigmaLocallyInconsistent_mono {S Δ₁ Δ₂ : Set (ModalBallFormula Var)}
    (hsub : Δ₁ ⊆ Δ₂) (hinc : IsSigmaLocallyInconsistent S Δ₁) :
    IsSigmaLocallyInconsistent S Δ₂ := by
  rw [isSigmaLocallyInconsistent_def] at hinc ⊢
  rcases hinc with hglob | ⟨α, l, hα, hl, hneg⟩
  · exact Or.inl hglob
  · exact Or.inr ⟨α, l, hsub hα, fun β hβ ↦ hsub (hl β hβ), hneg⟩

private lemma isSigmaLocallyConsistent_anti {S Δ₁ Δ₂ : Set (ModalBallFormula Var)}
    (hsub : Δ₁ ⊆ Δ₂) (hcons : IsSigmaLocallyConsistent S Δ₂) :
    IsSigmaLocallyConsistent S Δ₁ := by
  rw [isSigmaLocallyConsistent_def] at hcons ⊢
  exact fun hinc ↦ hcons (isSigmaLocallyInconsistent_mono hsub hinc)

private lemma isMaxSigmaExtension_mono {S Δ₁ Δ₂ Λ : Set (ModalBallFormula Var)}
    (hsub : Δ₁ ⊆ Δ₂) (hΛ : IsMaxSigmaExtension S Δ₂ Λ) :
    IsMaxSigmaExtension S Δ₁ Λ := by
  rw [isMaxSigmaExtension_def] at hΛ ⊢
  exact ⟨hsub.trans hΛ.1, hΛ.2.1, hΛ.2.2⟩

/-- Counterexample to the literal $\Box$-non-membership lemma on the canonical model: for
$S = \{p\}$, there exists an $S$-locally consistent canonical world $w$ with $\Box p \notin w$
such that $S \cup \{\alpha \mid \Box \alpha \in w\} \cup \{\neg p\}$ is both purely locally
inconsistent and $S$-locally inconsistent. -/
theorem exists_canonicalWorld_box_notMem_and_insert_neg_inconsistent (p₀ : Var) :
    let p : ModalBallFormula Var := .var p₀
    let S : Set (ModalBallFormula Var) := {p}
    IsSigmaLocallyConsistent S S ∧
      ∃ w : CanonicalWorld S,
        p.box ∉ w.2.1 ∧
        IsLocallyInconsistent (S ∪ {α | α.box ∈ w.2.1} ∪ {p.neg}) ∧
        IsSigmaLocallyInconsistent S (S ∪ {α | α.box ∈ w.2.1} ∪ {p.neg}) := by
  intro p S
  have hn_proves : ¬ ModalBallProves S p.box :=
    fun hp ↦ not_globalEntails_var_box p₀ hp.globalEntails
  have hcons_ins : IsSigmaLocallyConsistent S (insert p.box.neg S) :=
    isSigmaLocallyConsistent_insert_neg_of_not_proves hn_proves
  have hS : IsSigmaLocallyConsistent S S :=
    isSigmaLocallyConsistent_anti (Set.subset_insert _ _) hcons_ins
  obtain ⟨Λ, hΛ_ins⟩ := exists_isMaxSigmaExtension hcons_ins
  have hΛ : IsMaxSigmaExtension S S Λ :=
    isMaxSigmaExtension_mono (Set.subset_insert p.box.neg S) hΛ_ins
  let w : CanonicalWorld S := (0, ⟨Λ, hΛ⟩)
  have hsub_ins : insert p.box.neg S ⊆ Λ := ((isMaxSigmaExtension_def S _ Λ).mp hΛ_ins).1
  have hbox_notMem : p.box ∉ w.2.1 :=
    hΛ.notMem_iff_neg_mem.mpr (hsub_ins (Set.mem_insert p.box.neg S))
  have hp_mem : p ∈ S ∪ {α | α.box ∈ w.2.1} ∪ {p.neg} :=
    Or.inl (Or.inl (Set.mem_singleton p))
  have hpneg_mem : p.neg ∈ S ∪ {α | α.box ∈ w.2.1} ∪ {p.neg} :=
    Or.inr (Set.mem_singleton p.neg)
  have hloc : IsLocallyInconsistent (S ∪ {α | α.box ∈ w.2.1} ∪ {p.neg}) := by
    rw [isLocallyInconsistent_def]
    refine ⟨p, [p.neg], hp_mem, ?_, ?_⟩
    · intro β hβ
      rcases List.mem_singleton.mp hβ with rfl
      exact hpneg_mem
    · simpa using isModalBallTheorem_not_and_neg p
  have hsig : IsSigmaLocallyInconsistent S (S ∪ {α | α.box ∈ w.2.1} ∪ {p.neg}) := by
    rw [isSigmaLocallyInconsistent_def]
    refine Or.inr ⟨p, [p.neg], hp_mem, ?_, ?_⟩
    · intro β hβ
      rcases List.mem_singleton.mp hβ with rfl
      exact hpneg_mem
    · simpa using ModalBallProves.thm (isModalBallTheorem_not_and_neg p)
  exact ⟨hS, w, hbox_notMem, hloc, hsig⟩

private noncomputable def extractBoxBaseList {P : Set (ModalBallFormula Var)} :
    ∀ l : List (ModalBallFormula Var), (∀ α ∈ l, α ∈ P ∪ ballSet P) →
      List (ModalBallFormula Var)
  | [], _ => []
  | α :: rest, hl => by
      classical
      have hα := hl α List.mem_cons_self
      let tl := extractBoxBaseList rest (fun β hβ ↦ hl β (List.mem_cons_of_mem α hβ))
      exact if hP : α ∈ P then α :: tl
        else (mem_ballSet_iff.mp (hα.resolve_left hP)).choose :: tl

private lemma extractBoxBaseList_mem {P : Set (ModalBallFormula Var)}
    (l : List (ModalBallFormula Var)) (hl : ∀ α ∈ l, α ∈ P ∪ ballSet P) :
    (∀ γ ∈ extractBoxBaseList l hl, γ ∈ P) ∧
      (∀ α ∈ l,
        α ∈ extractBoxBaseList l hl ++ (extractBoxBaseList l hl).map ModalBallFormula.ball) := by
  classical
  induction l with
  | nil => simp [extractBoxBaseList]
  | cons α rest ih =>
    let hrest : ∀ β ∈ rest, β ∈ P ∪ ballSet P :=
      fun β hβ ↦ hl β (List.mem_cons_of_mem α hβ)
    obtain ⟨ihP, ihSub⟩ := ih hrest
    have hα := hl α List.mem_cons_self
    by_cases hP : α ∈ P
    · have heq : extractBoxBaseList (α :: rest) hl = α :: extractBoxBaseList rest hrest := by
        simp [extractBoxBaseList, hP]
      rw [heq]
      refine ⟨?_, ?_⟩
      · intro γ hγ
        rcases List.mem_cons.mp hγ with rfl | hm
        · exact hP
        · exact ihP γ hm
      · intro β hβ
        rcases List.mem_cons.mp hβ with rfl | hm
        · exact List.mem_append_left _ List.mem_cons_self
        · rcases List.mem_append.mp (ihSub β hm) with hm₁ | hm₂
          · exact List.mem_append_left _ (List.mem_cons_of_mem _ hm₁)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm₂)
    · have hex : ∃ γ ∈ P, γ.ball = α := mem_ballSet_iff.mp (hα.resolve_left hP)
      let γ₀ := hex.choose
      have hγ₀P : γ₀ ∈ P := hex.choose_spec.1
      have hγ₀eq : γ₀.ball = α := hex.choose_spec.2
      have heq : extractBoxBaseList (α :: rest) hl = γ₀ :: extractBoxBaseList rest hrest := by
        simp [extractBoxBaseList, hP, γ₀]
      rw [heq]
      refine ⟨?_, ?_⟩
      · intro γ hγ
        rcases List.mem_cons.mp hγ with rfl | hm
        · exact hγ₀P
        · exact ihP γ hm
      · intro β hβ
        rcases List.mem_cons.mp hβ with rfl | hm
        · rw [← hγ₀eq]
          exact List.mem_append_right _ List.mem_cons_self
        · rcases List.mem_append.mp (ihSub β hm) with hm₁ | hm₂
          · exact List.mem_append_left _ (List.mem_cons_of_mem _ hm₁)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm₂)

/-- Sharp disjunctive $S$-local consistency lemma for $\Box$-non-membership: if $\Lambda$ is a
maximal $S$-locally consistent extension and $\Box \varphi \notin \Lambda$, then for
$\Pi = \{\alpha \mid \Box \alpha \in \Lambda\}$, either
$\Pi \cup \circ \Pi \cup \{\neg(\varphi \land \circ \varphi)\}$ is $S$-locally consistent or
$\Pi \cup \{\neg \varphi\}$ is $S$-locally consistent. -/
theorem canonical_box_notMem_consistent_or {S Δ Λ : Set (ModalBallFormula Var)}
    (hΛ : IsMaxSigmaExtension S Δ Λ) {φ : ModalBallFormula Var} (hnot : φ.box ∉ Λ) :
    let boxPre : Set (ModalBallFormula Var) := {α | α.box ∈ Λ}
    IsSigmaLocallyConsistent S (insert (φ.and φ.ball).neg (boxPre ∪ ballSet boxPre)) ∨
      IsSigmaLocallyConsistent S (insert φ.neg boxPre) := by
  intro boxPre
  by_contra hboth
  rw [not_or] at hboth
  have hinc₁ : IsSigmaLocallyInconsistent S
      (insert (φ.and φ.ball).neg (boxPre ∪ ballSet boxPre)) := by
    have h1 := hboth.1
    rwa [isSigmaLocallyConsistent_def, Classical.not_not] at h1
  have hinc₂ : IsSigmaLocallyInconsistent S (insert φ.neg boxPre) := by
    have h2 := hboth.2
    rwa [isSigmaLocallyConsistent_def, Classical.not_not] at h2
  obtain ⟨l₁, hl₁, hp₁⟩ := exists_conjImp_of_insert_neg_inconsistent hinc₁
  obtain ⟨l₂, hl₂, hp₂⟩ := exists_conjImp_of_insert_neg_inconsistent hinc₂
  let Γ₁ := extractBoxBaseList l₁ hl₁
  obtain ⟨hΓ₁_mem, hΓ₁_sub⟩ := extractBoxBaseList_mem l₁ hl₁
  let Γ := Γ₁ ++ l₂
  have hΓ_box : ∀ γ ∈ Γ, γ.box ∈ Λ := by
    intro γ hγ
    rcases List.mem_append.mp hγ with hm₁ | hm₂
    · exact hΓ₁_mem γ hm₁
    · exact hl₂ γ hm₂
  have hsub₁ : ∀ α ∈ l₁, α ∈ Γ ++ Γ.map ModalBallFormula.ball := by
    intro α hα
    rcases List.mem_append.mp (hΓ₁_sub α hα) with hm₁ | hm₂
    · exact List.mem_append_left _ (List.mem_append_left _ hm₁)
    · rw [List.map_append]
      exact List.mem_append_right _ (List.mem_append_left _ hm₂)
  have hsub₂ : ∀ α ∈ l₂, α ∈ Γ := fun α hα ↦ List.mem_append_right _ hα
  have hp₁' : ModalBallProves S
      (.conjImp (Γ ++ Γ.map ModalBallFormula.ball) (φ.and φ.ball)) :=
    .conjImp_subset hsub₁ hp₁
  have hp₂' : ModalBallProves S (.conjImp Γ φ) :=
    .conjImp_subset hsub₂ hp₂
  have hnec := ModalBallProves.introNec Γ φ hp₁' hp₂'
  have hbox_mem : φ.box ∈ Λ := by
    refine hΛ.conjImp_mem ?_ hnec
    intro θ hθ
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hθ
    exact hΓ_box γ hγ
  exact hnot hbox_mem

end BoxNotMem

/-! ### Unified canonical truth lemma and specialization to three- and two-subalgebra models -/

section TruthLemma

variable {Var : Type u}

private def CanonicalTruthAt {Idx : Type} (emb : Idx → Fin 3)
    {S : Set (ModalBallFormula Var)} (M : FourEightModel (Idx × CanonicalExt S) Var)
    (φ : ModalBallFormula Var) (w : Idx × CanonicalExt S) : Prop :=
  (M.evalModalBall w φ = .top ↔ φ ∈ w.2.1 ∧ φ.ball ∈ w.2.1) ∧
  (M.evalModalBall w φ = .bot ↔ φ ∉ w.2.1 ∧ φ.ball ∈ w.2.1) ∧
  (M.evalModalBall w φ = .mid (emb w.1) true ↔ φ ∈ w.2.1 ∧ φ.ball ∉ w.2.1) ∧
  (M.evalModalBall w φ = .mid (emb w.1) false ↔ φ ∉ w.2.1 ∧ φ.ball ∉ w.2.1)

private lemma iff_mem_of_isMaxSigmaExtension {S Δ Λ : Set (ModalBallFormula Var)}
    (hΛ : IsMaxSigmaExtension S Δ Λ) {α β : ModalBallFormula Var} :
    α.iff β ∈ Λ ↔ (α ∈ Λ ↔ β ∈ Λ) := by
  rw [ModalBallFormula.iff_def, hΛ.and_mem_iff, hΛ.imp_mem_iff, hΛ.imp_mem_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun h ↦ ⟨h.mp, h.mpr⟩⟩

private lemma xor_elim_left_of_isMaxSigmaExtension {S Δ Λ : Set (ModalBallFormula Var)}
    (hΛ : IsMaxSigmaExtension S Δ Λ) {α β : ModalBallFormula Var}
    (hxor : α.xor β ∈ Λ) (hnβ : β ∉ Λ) : α ∈ Λ := by
  rw [ModalBallFormula.xor_def, hΛ.or_mem_iff] at hxor
  rcases hxor with h₁ | h₂
  · exact (hΛ.and_mem_iff.mp h₁).1
  · exact absurd (hΛ.and_mem_iff.mp h₂).2 hnβ

private lemma xor_elim_right_of_isMaxSigmaExtension {S Δ Λ : Set (ModalBallFormula Var)}
    (hΛ : IsMaxSigmaExtension S Δ Λ) {α β : ModalBallFormula Var}
    (hxor : α.xor β ∈ Λ) (hnα : α ∉ Λ) : β ∈ Λ := by
  rw [ModalBallFormula.xor_def, hΛ.or_mem_iff] at hxor
  rcases hxor with h₁ | h₂
  · exact absurd (hΛ.and_mem_iff.mp h₁).1 hnα
  · exact (hΛ.and_mem_iff.mp h₂).2

private lemma canonical_four_iff {i : Fin 3} {v : EightFourVal} {P B : Prop}
    (h1 : P → B → v = .top)
    (h2 : ¬ P → B → v = .bot)
    (h3 : P → ¬ B → v = .mid i true)
    (h4 : ¬ P → ¬ B → v = .mid i false) :
    (v = .top ↔ P ∧ B) ∧
    (v = .bot ↔ ¬ P ∧ B) ∧
    (v = .mid i true ↔ P ∧ ¬ B) ∧
    (v = .mid i false ↔ ¬ P ∧ ¬ B) := by
  by_cases hp : P <;> by_cases hb : B
  · have hv := h1 hp hb; simp [hv, hp, hb]
  · have hv := h3 hp hb; simp [hv, hp, hb]
  · have hv := h2 hp hb; simp [hv, hp, hb]
  · have hv := h4 hp hb; simp [hv, hp, hb]

private lemma idxCanonical_and {Idx : Type} {emb : Idx → Fin 3}
    {S : Set (ModalBallFormula Var)} (M : FourEightModel (Idx × CanonicalExt S) Var)
    {α β : ModalBallFormula Var} {w : Idx × CanonicalExt S}
    (ihα : CanonicalTruthAt emb M α w) (ihβ : CanonicalTruthAt emb M β w) :
    CanonicalTruthAt emb M (α.and β) w := by
  have hΛ := w.2.2
  have hball_iff : (α.and β).ball ∈ w.2.1 ↔
      ((α ∉ w.2.1 ∧ α.ball ∈ w.2.1) ∨ (β ∉ w.2.1 ∧ β.ball ∈ w.2.1) ∨
        (α.ball ∈ w.2.1 ∧ β.ball ∈ w.2.1) ∨
        (α.ball ∉ w.2.1 ∧ β.ball ∉ w.2.1 ∧ ¬ (α ∈ w.2.1 ↔ β ∈ w.2.1))) := by
    have ht := (iff_mem_of_isMaxSigmaExtension hΛ).mp
      (hΛ.thm_mem (isModalBallTheorem_and_ball_iff α β))
    rw [ht, hΛ.or_mem_iff, hΛ.or_mem_iff, hΛ.or_mem_iff,
      hΛ.and_mem_iff, hΛ.and_mem_iff, hΛ.and_mem_iff, hΛ.and_mem_iff, hΛ.and_mem_iff,
      ← hΛ.notMem_iff_neg_mem, ← hΛ.notMem_iff_neg_mem, ← hΛ.notMem_iff_neg_mem,
      ← hΛ.notMem_iff_neg_mem, ← hΛ.notMem_iff_neg_mem,
      iff_mem_of_isMaxSigmaExtension hΛ]
    tauto
  obtain ⟨ihα1, ihα2, ihα3, ihα4⟩ := ihα
  obtain ⟨ihβ1, ihβ2, ihβ3, ihβ4⟩ := ihβ
  refine canonical_four_iff ?_ ?_ ?_ ?_ <;> intro hand hband
  all_goals
    rw [FourEightModel.evalModalBall_and_eq]
    by_cases ha : α ∈ w.2.1 <;> by_cases hba : α.ball ∈ w.2.1 <;>
      by_cases hb : β ∈ w.2.1 <;> by_cases hbb : β.ball ∈ w.2.1
    all_goals
      simp only [hΛ.and_mem_iff, hball_iff, ha, hba, hb, hbb, not_true_eq_false,
        not_false_eq_true, and_self, and_true, true_and, and_false, false_and,
        or_true, or_false, false_or, iff_self] at hand hband
    all_goals try contradiction
    all_goals
      try rw [ihα1.mpr ⟨ha, hba⟩]
      try rw [ihα2.mpr ⟨ha, hba⟩]
      try rw [ihα3.mpr ⟨ha, hba⟩]
      try rw [ihα4.mpr ⟨ha, hba⟩]
      try rw [ihβ1.mpr ⟨hb, hbb⟩]
      try rw [ihβ2.mpr ⟨hb, hbb⟩]
      try rw [ihβ3.mpr ⟨hb, hbb⟩]
      try rw [ihβ4.mpr ⟨hb, hbb⟩]
      simp

private lemma idxCanonical_or {Idx : Type} {emb : Idx → Fin 3}
    {S : Set (ModalBallFormula Var)} (M : FourEightModel (Idx × CanonicalExt S) Var)
    {α β : ModalBallFormula Var} {w : Idx × CanonicalExt S}
    (ihα : CanonicalTruthAt emb M α w) (ihβ : CanonicalTruthAt emb M β w) :
    CanonicalTruthAt emb M (α.or β) w := by
  have hΛ := w.2.2
  have hball_iff : (α.or β).ball ∈ w.2.1 ↔
      ((α ∈ w.2.1 ∧ α.ball ∈ w.2.1) ∨ (β ∈ w.2.1 ∧ β.ball ∈ w.2.1) ∨
        (α.ball ∈ w.2.1 ∧ β.ball ∈ w.2.1) ∨
        (α.ball ∉ w.2.1 ∧ β.ball ∉ w.2.1 ∧ ¬ (α ∈ w.2.1 ↔ β ∈ w.2.1))) := by
    have ht := (iff_mem_of_isMaxSigmaExtension hΛ).mp
      (hΛ.thm_mem (isModalBallTheorem_or_ball_iff α β))
    rw [ht, hΛ.or_mem_iff, hΛ.or_mem_iff, hΛ.or_mem_iff,
      hΛ.and_mem_iff, hΛ.and_mem_iff, hΛ.and_mem_iff, hΛ.and_mem_iff, hΛ.and_mem_iff,
      ← hΛ.notMem_iff_neg_mem, ← hΛ.notMem_iff_neg_mem, ← hΛ.notMem_iff_neg_mem,
      iff_mem_of_isMaxSigmaExtension hΛ]
    tauto
  obtain ⟨ihα1, ihα2, ihα3, ihα4⟩ := ihα
  obtain ⟨ihβ1, ihβ2, ihβ3, ihβ4⟩ := ihβ
  refine canonical_four_iff ?_ ?_ ?_ ?_ <;> intro hor hbor
  all_goals
    rw [FourEightModel.evalModalBall_or_eq]
    by_cases ha : α ∈ w.2.1 <;> by_cases hba : α.ball ∈ w.2.1 <;>
      by_cases hb : β ∈ w.2.1 <;> by_cases hbb : β.ball ∈ w.2.1
    all_goals
      simp only [hΛ.or_mem_iff, hball_iff, ha, hba, hb, hbb, not_true_eq_false,
        not_false_eq_true, and_self, and_true, true_and, and_false, false_and,
        or_true, or_false, false_or, iff_self] at hor hbor
    all_goals try contradiction
    all_goals
      try rw [ihα1.mpr ⟨ha, hba⟩]
      try rw [ihα2.mpr ⟨ha, hba⟩]
      try rw [ihα3.mpr ⟨ha, hba⟩]
      try rw [ihα4.mpr ⟨ha, hba⟩]
      try rw [ihβ1.mpr ⟨hb, hbb⟩]
      try rw [ihβ2.mpr ⟨hb, hbb⟩]
      try rw [ihβ3.mpr ⟨hb, hbb⟩]
      try rw [ihβ4.mpr ⟨hb, hbb⟩]
      simp

private lemma idxCanonical_box {Idx : Type} {emb : Idx → Fin 3}
    (hinj : Function.Injective emb)
    (hother : ∀ k : Idx, ∃ k' : Idx, k' ≠ k)
    {S : Set (ModalBallFormula Var)} (M : FourEightModel (Idx × CanonicalExt S) Var)
    (hlatIdx : ∀ u : Idx × CanonicalExt S, M.toMLFrame.latIdx u = emb u.1)
    (hrel : ∀ w u : Idx × CanonicalExt S,
      (w, u) ∈ M.rel ↔ ((emb w.1, w.2), (emb u.1, u.2)) ∈ canonicalRel S)
    {ψ : ModalBallFormula Var}
    (ih : ∀ u : Idx × CanonicalExt S, CanonicalTruthAt emb M ψ u)
    (w : Idx × CanonicalExt S) :
    CanonicalTruthAt emb M ψ.box w := by
  have hΛ := w.2.2
  let i := emb w.1
  let boxPre : Set (ModalBallFormula Var) := {α | α.box ∈ w.2.1}
  obtain ⟨k', hk'_ne⟩ := hother w.1
  have hi_ne : emb w.1 ≠ emb k' := fun h ↦ hk'_ne.symm (hinj h)
  have hrel_same : ∀ Λ' : CanonicalExt S,
      (∀ α ∈ boxPre, α ∈ Λ'.1) → (w, (w.1, Λ')) ∈ M.rel := by
    intro Λ' hsub
    rw [hrel w (w.1, Λ'), mem_canonicalRel_same]
    exact fun α hα ↦ hsub α hα
  have hrel_diff : ∀ Λ' : CanonicalExt S,
      boxPre ∪ ballSet boxPre ⊆ Λ'.1 → (w, (k', Λ')) ∈ M.rel := by
    intro Λ' hsub
    rw [hrel w (k', Λ'), mem_canonicalRel_diff hi_ne]
    intro α hα
    exact Λ'.2.and_mem_iff.mpr
      ⟨hsub (Or.inl hα), hsub (Or.inr (mem_ballSet_iff.mpr ⟨α, hα, rfl⟩))⟩
  have hmk_ext : ∀ {Δ : Set (ModalBallFormula Var)} (hcons : IsSigmaLocallyConsistent S Δ),
      ∃ Λ' : CanonicalExt S, Δ ⊆ Λ'.1 := by
    intro Δ hcons
    obtain ⟨U, hU⟩ := exists_isMaxSigmaExtension hcons
    obtain ⟨hsubU, hconsU, hmaxU⟩ := (isMaxSigmaExtension_def S Δ U).mp hU
    have hSU : IsMaxSigmaExtension S S U := by
      rw [isMaxSigmaExtension_def]
      exact ⟨fun _ hγ ↦ hU.proves_mem (.hyp hγ), hconsU, hmaxU⟩
    exact ⟨⟨U, hSU⟩, hsubU⟩
  refine canonical_four_iff ?_ ?_ ?_ ?_
  · intro hbox hball
    have hball_box : ψ.ball.box ∈ w.2.1 :=
      hΛ.imp_mem_iff.mp (hΛ.thm_mem (.ballBox ψ)) (hΛ.and_mem_iff.mpr ⟨hbox, hball⟩)
    refine le_antisymm le_top (M.le_evalModalBall_box w ψ fun u hu ↦ ?_)
    rw [hlatIdx w]
    by_cases hku : u.1 = w.1
    · have hcan := (hrel w u).mp hu
      rw [hku, mem_canonicalRel_same] at hcan
      have htop : M.evalModalBall u ψ = .top :=
        (ih u).1.mpr ⟨hcan ψ hbox, hcan ψ.ball hball_box⟩
      rw [htop, downInterp_eq_self (mem_eightFourSubalg_iff.mpr (Or.inr (Or.inl rfl)))]
    · have hemb_ne : emb w.1 ≠ emb u.1 := fun h ↦ hku (hinj h).symm
      have hcan := (hrel w u).mp hu
      rw [mem_canonicalRel_diff hemb_ne] at hcan
      obtain ⟨h₁, h₂⟩ := u.2.2.and_mem_iff.mp (hcan ψ hbox)
      have htop : M.evalModalBall u ψ = .top := (ih u).1.mpr ⟨h₁, h₂⟩
      rw [htop, downInterp_eq_self (mem_eightFourSubalg_iff.mpr (Or.inr (Or.inl rfl)))]
  · intro hbox_not hball
    refine le_bot_iff.mp ?_
    rcases canonical_box_notMem_consistent_or hΛ hbox_not with hcons_diff | hcons_same
    · obtain ⟨Λ', hsub⟩ := hmk_ext hcons_diff
      have hu_rel : (w, (k', Λ')) ∈ M.rel :=
        hrel_diff Λ' ((Set.subset_insert _ _).trans hsub)
      have hn_and : ψ.and ψ.ball ∉ Λ'.1 :=
        Λ'.2.notMem_iff_neg_mem.mpr (hsub (Set.mem_insert _ _))
      have hne_top : M.evalModalBall (k', Λ') ψ ≠ .top := by
        intro ht
        obtain ⟨h₁, h₂⟩ := (ih (k', Λ')).1.mp ht
        exact hn_and (Λ'.2.and_mem_iff.mpr ⟨h₁, h₂⟩)
      have hbox_le := M.evalModalBall_box_le hu_rel ψ
      rw [hlatIdx w] at hbox_le
      have hu_mem : M.evalModalBall (k', Λ') ψ ∈ eightFourSubalg (emb k') := by
        rw [← hlatIdx (k', Λ'), M.toMLFrame.eightFourSubalg_latIdx]
        exact M.evalModalBall_mem (k', Λ') ψ
      rw [downInterp_eightFourSubalg_eq_of_ne hi_ne.symm hu_mem] at hbox_le
      split_ifs at hbox_le with htop
      · exact absurd htop hne_top
      · exact hbox_le
    · have hbox_nnp_not : ψ.neg.neg.box ∉ w.2.1 :=
        fun hnnp ↦ hbox_not (hΛ.imp_mem_iff.mp
          (hΛ.thm_mem (isModalBallTheorem_box_iff_neg_neg_box ψ).2) hnnp)
      have hdia_neg : ψ.neg.dia ∈ w.2.1 := by
        rw [ModalBallFormula.dia_def]
        exact hΛ.notMem_iff_neg_mem.mp hbox_nnp_not
      have hnot_both_nb : ¬ ((ψ.ball.imp ψ).box ∈ w.2.1 ∧ (ψ.imp ψ.ball).box ∈ w.2.1) := by
        rintro ⟨hnb1, hnb2⟩
        have hnb3 := hΛ.imp_mem_iff.mp (hΛ.thm_mem (.notBallBox3 ψ))
          (hΛ.and_mem_iff.mpr ⟨hdia_neg, hΛ.and_mem_iff.mpr ⟨hnb1, hnb2⟩⟩)
        exact hΛ.notMem_iff_neg_mem.mpr hnb3 hball
      by_cases hnb1 : (ψ.ball.imp ψ).box ∈ w.2.1
      · have hnb2_not : (ψ.imp ψ.ball).box ∉ w.2.1 := fun h2 ↦ hnot_both_nb ⟨hnb1, h2⟩
        obtain ⟨Λ₂, hsub₂⟩ := hmk_ext hcons_same
        have hu₂_rel : (w, (w.1, Λ₂)) ∈ M.rel :=
          hrel_same Λ₂ fun α hα ↦ hsub₂ (Set.mem_insert_of_mem _ hα)
        have hψ_not₂ : ψ ∉ Λ₂.1 :=
          Λ₂.2.notMem_iff_neg_mem.mpr (hsub₂ (Set.mem_insert _ _))
        have hle₂ : M.evalModalBall w ψ.box ≤ .mid i false := by
          have hbox_le := M.evalModalBall_box_le hu₂_rel ψ
          rw [hlatIdx w] at hbox_le
          by_cases hb₂ : ψ.ball ∈ Λ₂.1
          · have hv₂ : M.evalModalBall (w.1, Λ₂) ψ = .bot :=
              (ih (w.1, Λ₂)).2.1.mpr ⟨hψ_not₂, hb₂⟩
            rw [hv₂, downInterp_eq_self (mem_eightFourSubalg_iff.mpr (Or.inl rfl))] at hbox_le
            exact hbox_le.trans (by simp)
          · have hv₂ : M.evalModalBall (w.1, Λ₂) ψ = .mid i false :=
              (ih (w.1, Λ₂)).2.2.2.mpr ⟨hψ_not₂, hb₂⟩
            rw [hv₂, downInterp_eq_self
              (mem_eightFourSubalg_iff.mpr (Or.inr (Or.inr ⟨false, rfl⟩)))] at hbox_le
            exact hbox_le
        rcases canonical_box_notMem_consistent_or hΛ hnb2_not with h2_diff | h2_same
        · obtain ⟨Λ₁, hsub₁⟩ := hmk_ext h2_diff
          have hu₁_rel : (w, (k', Λ₁)) ∈ M.rel :=
            hrel_diff Λ₁ ((Set.subset_insert _ _).trans hsub₁)
          have hn_theta : ((ψ.imp ψ.ball).and (ψ.imp ψ.ball).ball) ∉ Λ₁.1 :=
            Λ₁.2.notMem_iff_neg_mem.mpr (hsub₁ (Set.mem_insert _ _))
          have hnb_ψ : ψ.ball ∉ Λ₁.1 := fun hb₁ ↦
            hn_theta (Λ₁.2.imp_mem_iff.mp
              (Λ₁.2.thm_mem (isModalBallTheorem_imp_ball_classical ψ)) hb₁)
          have hne_top₁ : M.evalModalBall (k', Λ₁) ψ ≠ .top :=
            fun ht ↦ hnb_ψ ((ih (k', Λ₁)).1.mp ht).2
          have hbox_le := M.evalModalBall_box_le hu₁_rel ψ
          rw [hlatIdx w] at hbox_le
          have hu₁_mem : M.evalModalBall (k', Λ₁) ψ ∈ eightFourSubalg (emb k') := by
            rw [← hlatIdx (k', Λ₁), M.toMLFrame.eightFourSubalg_latIdx]
            exact M.evalModalBall_mem (k', Λ₁) ψ
          rw [downInterp_eightFourSubalg_eq_of_ne hi_ne.symm hu₁_mem] at hbox_le
          split_ifs at hbox_le with htop
          · exact absurd htop hne_top₁
          · exact hbox_le
        · obtain ⟨Λ₁, hsub₁⟩ := hmk_ext h2_same
          have hu₁_rel : (w, (w.1, Λ₁)) ∈ M.rel :=
            hrel_same Λ₁ fun α hα ↦ hsub₁ (Set.mem_insert_of_mem _ hα)
          have hn_imp₁ : ψ.imp ψ.ball ∉ Λ₁.1 :=
            Λ₁.2.notMem_iff_neg_mem.mpr (hsub₁ (Set.mem_insert _ _))
          rw [Λ₁.2.imp_mem_iff] at hn_imp₁
          have hψ₁ : ψ ∈ Λ₁.1 := Classical.not_not.mp fun hn ↦ hn_imp₁ fun h ↦ absurd h hn
          have hnb₁ : ψ.ball ∉ Λ₁.1 := fun hb₁ ↦ hn_imp₁ fun _ ↦ hb₁
          have hv₁ : M.evalModalBall (w.1, Λ₁) ψ = .mid i true :=
            (ih (w.1, Λ₁)).2.2.1.mpr ⟨hψ₁, hnb₁⟩
          have hle₁ : M.evalModalBall w ψ.box ≤ .mid i true := by
            have hbox_le := M.evalModalBall_box_le hu₁_rel ψ
            rw [hlatIdx w, hv₁, downInterp_eq_self
              (mem_eightFourSubalg_iff.mpr (Or.inr (Or.inr ⟨true, rfl⟩)))] at hbox_le
            exact hbox_le
          simpa using le_inf hle₁ hle₂
      · rcases canonical_box_notMem_consistent_or hΛ hnb1 with h1_diff | h1_same
        · obtain ⟨Λ₁, hsub₁⟩ := hmk_ext h1_diff
          have hu₁_rel : (w, (k', Λ₁)) ∈ M.rel :=
            hrel_diff Λ₁ ((Set.subset_insert _ _).trans hsub₁)
          have hneg_theta : ((ψ.ball.imp ψ).and (ψ.ball.imp ψ).ball).neg ∈ Λ₁.1 :=
            hsub₁ (Set.mem_insert _ _)
          obtain ⟨hnψ, hbψ⟩ := Λ₁.2.and_mem_iff.mp
            (Λ₁.2.imp_mem_iff.mp
              (Λ₁.2.thm_mem (isModalBallTheorem_ball_imp_self_classical ψ)) hneg_theta)
          have hv₁ : M.evalModalBall (k', Λ₁) ψ = .bot :=
            (ih (k', Λ₁)).2.1.mpr ⟨Λ₁.2.notMem_iff_neg_mem.mpr hnψ, hbψ⟩
          have hbox_le := M.evalModalBall_box_le hu₁_rel ψ
          rw [hlatIdx w, hv₁,
            downInterp_eq_self (mem_eightFourSubalg_iff.mpr (Or.inl rfl))] at hbox_le
          exact hbox_le
        · obtain ⟨Λ₁, hsub₁⟩ := hmk_ext h1_same
          have hu₁_rel : (w, (w.1, Λ₁)) ∈ M.rel :=
            hrel_same Λ₁ fun α hα ↦ hsub₁ (Set.mem_insert_of_mem _ hα)
          have hn_imp₁ : ψ.ball.imp ψ ∉ Λ₁.1 :=
            Λ₁.2.notMem_iff_neg_mem.mpr (hsub₁ (Set.mem_insert _ _))
          rw [Λ₁.2.imp_mem_iff] at hn_imp₁
          have hb₁ : ψ.ball ∈ Λ₁.1 := Classical.not_not.mp fun hn ↦ hn_imp₁ fun h ↦ absurd h hn
          have hnψ₁ : ψ ∉ Λ₁.1 := fun hψ₁ ↦ hn_imp₁ fun _ ↦ hψ₁
          have hv₁ : M.evalModalBall (w.1, Λ₁) ψ = .bot :=
            (ih (w.1, Λ₁)).2.1.mpr ⟨hnψ₁, hb₁⟩
          have hbox_le := M.evalModalBall_box_le hu₁_rel ψ
          rw [hlatIdx w, hv₁,
            downInterp_eq_self (mem_eightFourSubalg_iff.mpr (Or.inl rfl))] at hbox_le
          exact hbox_le
  · intro hbox hball_not
    have hge : .mid i true ≤ M.evalModalBall w ψ.box := by
      refine M.le_evalModalBall_box w ψ fun u hu ↦ ?_
      rw [hlatIdx w]
      by_cases hku : u.1 = w.1
      · have hcan := (hrel w u).mp hu
        rw [hku, mem_canonicalRel_same] at hcan
        have hψ_u : ψ ∈ u.2.1 := hcan ψ hbox
        by_cases hbu : ψ.ball ∈ u.2.1
        · have htop : M.evalModalBall u ψ = .top := (ih u).1.mpr ⟨hψ_u, hbu⟩
          rw [htop, downInterp_eq_self (mem_eightFourSubalg_iff.mpr (Or.inr (Or.inl rfl)))]
          exact le_top
        · have hmid : M.evalModalBall u ψ = .mid i true := by
            simpa [i, hku] using (ih u).2.2.1.mpr ⟨hψ_u, hbu⟩
          rw [hmid, downInterp_eq_self
            (mem_eightFourSubalg_iff.mpr (Or.inr (Or.inr ⟨true, rfl⟩)))]
      · have hemb_ne : emb w.1 ≠ emb u.1 := fun h ↦ hku (hinj h).symm
        have hcan := (hrel w u).mp hu
        rw [mem_canonicalRel_diff hemb_ne] at hcan
        obtain ⟨h₁, h₂⟩ := u.2.2.and_mem_iff.mp (hcan ψ hbox)
        have htop : M.evalModalBall u ψ = .top := (ih u).1.mpr ⟨h₁, h₂⟩
        rw [htop, downInterp_eq_self (mem_eightFourSubalg_iff.mpr (Or.inr (Or.inl rfl)))]
        exact le_top
    have hball_neg : ψ.box.ball.neg ∈ w.2.1 := hΛ.notMem_iff_neg_mem.mp hball_not
    have hea : ((ψ.and ψ.ball.neg).dia.xor (ψ.neg.and ψ.ball.neg).dia) ∈ w.2.1 :=
      hΛ.imp_mem_iff.mp (hΛ.thm_mem (.existenceAx ψ)) hball_neg
    have hbox_not_neg : (ψ.neg.and ψ.ball.neg).neg.box ∈ w.2.1 :=
      hΛ.imp_mem_iff.mp
        (hΛ.thm_mem (isModalBallTheorem_box_imp_of_imp
          (isModalBallTheorem_imp_not_neg_and_not_ball ψ)))
        hbox
    have hndia2 : (ψ.neg.and ψ.ball.neg).dia ∉ w.2.1 := by
      rw [ModalBallFormula.dia_def]
      intro hneg
      exact hΛ.notMem_iff_neg_mem.mpr hneg hbox_not_neg
    have hdia1 : (ψ.and ψ.ball.neg).dia ∈ w.2.1 :=
      xor_elim_left_of_isMaxSigmaExtension hΛ hea hndia2
    have hbox1_not : (ψ.and ψ.ball.neg).neg.box ∉ w.2.1 := by
      rw [ModalBallFormula.dia_def] at hdia1
      exact hΛ.notMem_iff_neg_mem.mpr hdia1
    rcases canonical_box_notMem_consistent_or hΛ hbox1_not with hcons_diff | hcons_same
    · exfalso
      obtain ⟨Λ', hsub⟩ := hmk_ext hcons_diff
      have hu_rel : (w, (k', Λ')) ∈ M.rel :=
        hrel_diff Λ' ((Set.subset_insert _ _).trans hsub)
      have hcan := (hrel w (k', Λ')).mp hu_rel
      rw [mem_canonicalRel_diff hi_ne] at hcan
      have hbψ : ψ.ball ∈ Λ'.1 := (Λ'.2.and_mem_iff.mp (hcan ψ hbox)).2
      let θ := (ψ.and ψ.ball.neg).neg
      have hθ_both : θ.and θ.ball ∈ Λ'.1 :=
        Λ'.2.imp_mem_iff.mp (Λ'.2.thm_mem (isModalBallTheorem_ball_imp_filter_pos ψ)) hbψ
      exact Λ'.2.notMem_iff_neg_mem.mpr (hsub (Set.mem_insert _ _)) hθ_both
    · obtain ⟨Λ', hsub⟩ := hmk_ext hcons_same
      have hu_rel : (w, (w.1, Λ')) ∈ M.rel :=
        hrel_same Λ' fun α hα ↦ hsub (Set.mem_insert_of_mem _ hα)
      have hnn : (ψ.and ψ.ball.neg).neg.neg ∈ Λ'.1 := hsub (Set.mem_insert _ _)
      have hand_mem : ψ.and ψ.ball.neg ∈ Λ'.1 :=
        Classical.not_not.mp fun hn ↦
          Λ'.2.notMem_iff_neg_mem.mpr hnn (Λ'.2.notMem_iff_neg_mem.mp hn)
      obtain ⟨hψ_u, hnb_u⟩ := Λ'.2.and_mem_iff.mp hand_mem
      have hv_u : M.evalModalBall (w.1, Λ') ψ = .mid i true :=
        (ih (w.1, Λ')).2.2.1.mpr ⟨hψ_u, Λ'.2.notMem_iff_neg_mem.mpr hnb_u⟩
      have hle : M.evalModalBall w ψ.box ≤ .mid i true := by
        have hbox_le := M.evalModalBall_box_le hu_rel ψ
        rw [hlatIdx w, hv_u, downInterp_eq_self
          (mem_eightFourSubalg_iff.mpr (Or.inr (Or.inr ⟨true, rfl⟩)))] at hbox_le
        exact hbox_le
      exact le_antisymm hle hge
  · intro hbox_not hball_not
    have hbox_neg : ψ.box.neg ∈ w.2.1 := hΛ.notMem_iff_neg_mem.mp hbox_not
    have hball_neg : ψ.box.ball.neg ∈ w.2.1 := hΛ.notMem_iff_neg_mem.mp hball_not
    have hnb1 : (ψ.ball.imp ψ).box ∈ w.2.1 :=
      hΛ.imp_mem_iff.mp (hΛ.thm_mem (.notBallBox1 ψ)) hball_neg
    have hnb2 : (ψ.imp ψ.ball).box ∈ w.2.1 :=
      hΛ.imp_mem_iff.mp (hΛ.thm_mem (.notBallBox2 ψ))
        (hΛ.and_mem_iff.mpr ⟨hbox_neg, hball_neg⟩)
    have hge : .mid i false ≤ M.evalModalBall w ψ.box := by
      refine M.le_evalModalBall_box w ψ fun u hu ↦ ?_
      rw [hlatIdx w]
      by_cases hku : u.1 = w.1
      · have hcan := (hrel w u).mp hu
        rw [hku, mem_canonicalRel_same] at hcan
        have hi1 := u.2.2.imp_mem_iff.mp (hcan _ hnb1)
        have hi2 := u.2.2.imp_mem_iff.mp (hcan _ hnb2)
        by_cases hψ_u : ψ ∈ u.2.1
        · have htop : M.evalModalBall u ψ = .top := (ih u).1.mpr ⟨hψ_u, hi2 hψ_u⟩
          rw [htop, downInterp_eq_self (mem_eightFourSubalg_iff.mpr (Or.inr (Or.inl rfl)))]
          exact le_top
        · have hmid : M.evalModalBall u ψ = .mid i false := by
            simpa [i, hku] using (ih u).2.2.2.mpr ⟨hψ_u, mt hi1 hψ_u⟩
          rw [hmid, downInterp_eq_self
            (mem_eightFourSubalg_iff.mpr (Or.inr (Or.inr ⟨false, rfl⟩)))]
      · have hemb_ne : emb w.1 ≠ emb u.1 := fun h ↦ hku (hinj h).symm
        have hcan := (hrel w u).mp hu
        rw [mem_canonicalRel_diff hemb_ne] at hcan
        have h1 := (u.2.2.and_mem_iff.mp (hcan _ hnb1)).1
        have h2 := (u.2.2.and_mem_iff.mp (hcan _ hnb2)).2
        obtain ⟨hψ_u, hb_u⟩ := u.2.2.and_mem_iff.mp
          (u.2.2.imp_mem_iff.mp (u.2.2.thm_mem (isModalBallTheorem_nb_diff_classical ψ))
            (u.2.2.and_mem_iff.mpr ⟨h1, h2⟩))
        have htop : M.evalModalBall u ψ = .top := (ih u).1.mpr ⟨hψ_u, hb_u⟩
        rw [htop, downInterp_eq_self (mem_eightFourSubalg_iff.mpr (Or.inr (Or.inl rfl)))]
        exact le_top
    have hbox_nnp_not : ψ.neg.neg.box ∉ w.2.1 :=
      fun hnnp ↦ hbox_not (hΛ.imp_mem_iff.mp
        (hΛ.thm_mem (isModalBallTheorem_box_iff_neg_neg_box ψ).2) hnnp)
    have hdia_neg : ψ.neg.dia ∈ w.2.1 := by
      rw [ModalBallFormula.dia_def]
      exact hΛ.notMem_iff_neg_mem.mp hbox_nnp_not
    have hndia1 : (ψ.and ψ.ball.neg).dia ∉ w.2.1 := fun hd1 ↦
      hball_not (hΛ.imp_mem_iff.mp (hΛ.thm_mem (.falseCertainty ψ))
        (hΛ.and_mem_iff.mpr ⟨hd1, hdia_neg⟩))
    have hea : ((ψ.and ψ.ball.neg).dia.xor (ψ.neg.and ψ.ball.neg).dia) ∈ w.2.1 :=
      hΛ.imp_mem_iff.mp (hΛ.thm_mem (.existenceAx ψ)) hball_neg
    have hdia2 : (ψ.neg.and ψ.ball.neg).dia ∈ w.2.1 :=
      xor_elim_right_of_isMaxSigmaExtension hΛ hea hndia1
    have hbox2_not : (ψ.neg.and ψ.ball.neg).neg.box ∉ w.2.1 := by
      rw [ModalBallFormula.dia_def] at hdia2
      exact hΛ.notMem_iff_neg_mem.mpr hdia2
    rcases canonical_box_notMem_consistent_or hΛ hbox2_not with hcons_diff | hcons_same
    · exfalso
      obtain ⟨Λ', hsub⟩ := hmk_ext hcons_diff
      have hu_rel : (w, (k', Λ')) ∈ M.rel :=
        hrel_diff Λ' ((Set.subset_insert _ _).trans hsub)
      have hcan := (hrel w (k', Λ')).mp hu_rel
      rw [mem_canonicalRel_diff hi_ne] at hcan
      have h1 := (Λ'.2.and_mem_iff.mp (hcan _ hnb1)).1
      have h2 := (Λ'.2.and_mem_iff.mp (hcan _ hnb2)).2
      have hbψ : ψ.ball ∈ Λ'.1 :=
        (Λ'.2.and_mem_iff.mp
          (Λ'.2.imp_mem_iff.mp (Λ'.2.thm_mem (isModalBallTheorem_nb_diff_classical ψ))
            (Λ'.2.and_mem_iff.mpr ⟨h1, h2⟩))).2
      let θ' := (ψ.neg.and ψ.ball.neg).neg
      have hθ'_both : θ'.and θ'.ball ∈ Λ'.1 :=
        Λ'.2.imp_mem_iff.mp (Λ'.2.thm_mem (isModalBallTheorem_ball_imp_filter_neg ψ)) hbψ
      exact Λ'.2.notMem_iff_neg_mem.mpr (hsub (Set.mem_insert _ _)) hθ'_both
    · obtain ⟨Λ', hsub⟩ := hmk_ext hcons_same
      have hu_rel : (w, (w.1, Λ')) ∈ M.rel :=
        hrel_same Λ' fun α hα ↦ hsub (Set.mem_insert_of_mem _ hα)
      have hnn : (ψ.neg.and ψ.ball.neg).neg.neg ∈ Λ'.1 := hsub (Set.mem_insert _ _)
      have hand_mem : ψ.neg.and ψ.ball.neg ∈ Λ'.1 :=
        Classical.not_not.mp fun hn ↦
          Λ'.2.notMem_iff_neg_mem.mpr hnn (Λ'.2.notMem_iff_neg_mem.mp hn)
      obtain ⟨hnψ_u, hnb_u⟩ := Λ'.2.and_mem_iff.mp hand_mem
      have hv_u : M.evalModalBall (w.1, Λ') ψ = .mid i false :=
        (ih (w.1, Λ')).2.2.2.mpr
          ⟨Λ'.2.notMem_iff_neg_mem.mpr hnψ_u, Λ'.2.notMem_iff_neg_mem.mpr hnb_u⟩
      have hle : M.evalModalBall w ψ.box ≤ .mid i false := by
        have hbox_le := M.evalModalBall_box_le hu_rel ψ
        rw [hlatIdx w, hv_u, downInterp_eq_self
          (mem_eightFourSubalg_iff.mpr (Or.inr (Or.inr ⟨false, rfl⟩)))] at hbox_le
        exact hbox_le
      exact le_antisymm hle hge

private theorem evalModalBall_idxCanonical_iff
    {Idx : Type} {emb : Idx → Fin 3}
    (hinj : Function.Injective emb)
    (hother : ∀ k : Idx, ∃ k' : Idx, k' ≠ k)
    {S : Set (ModalBallFormula Var)} (hS : IsSigmaLocallyConsistent S S)
    (M : FourEightModel (Idx × CanonicalExt S) Var)
    (hlat : ∀ w : Idx × CanonicalExt S, M.lat w = eightFourSubalg (emb w.1))
    (hrel : ∀ w u : Idx × CanonicalExt S,
      (w, u) ∈ M.rel ↔ ((emb w.1, w.2), (emb u.1, u.2)) ∈ canonicalRel S)
    (hval : ∀ (w : Idx × CanonicalExt S) (p : Var),
      M.val w p = canonicalValuation S (emb w.1, w.2) p)
    (φ : ModalBallFormula Var) (w : Idx × CanonicalExt S) :
    CanonicalTruthAt emb M φ w := by
  have hlatIdx : ∀ u : Idx × CanonicalExt S, M.toMLFrame.latIdx u = emb u.1 :=
    fun u ↦ (M.toMLFrame.latIdx_eq_iff u (emb u.1)).mpr (hlat u)
  induction φ generalizing w with
  | var p =>
    refine canonical_four_iff ?_ ?_ ?_ ?_
    · intro hp hb
      rw [MLModel.evalModalBall_var, hval w p, ← canonicalModel_val hS (emb w.1, w.2) p]
      exact canonicalModel_val_eq_top hS (w := (emb w.1, w.2)) hp hb
    · intro hp hb
      rw [MLModel.evalModalBall_var, hval w p, ← canonicalModel_val hS (emb w.1, w.2) p]
      exact canonicalModel_val_eq_bot hS (w := (emb w.1, w.2)) hp hb
    · intro hp hb
      rw [MLModel.evalModalBall_var, hval w p, ← canonicalModel_val hS (emb w.1, w.2) p]
      exact canonicalModel_val_eq_mid_true hS (w := (emb w.1, w.2)) hp hb
    · intro hp hb
      rw [MLModel.evalModalBall_var, hval w p, ← canonicalModel_val hS (emb w.1, w.2) p]
      exact canonicalModel_val_eq_mid_false hS (w := (emb w.1, w.2)) hp hb
  | neg α ih =>
    have hΛ := w.2.2
    have hnb : α.neg.ball ∈ w.2.1 ↔ α.ball ∈ w.2.1 :=
      (iff_mem_of_isMaxSigmaExtension hΛ).mp (hΛ.thm_mem (isModalBallTheorem_neg_ball_iff α))
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih w
    refine canonical_four_iff ?_ ?_ ?_ ?_
    · intro hp hb
      have hα_not : α ∉ w.2.1 := hΛ.notMem_iff_neg_mem.mpr hp
      rw [FourEightModel.evalModalBall_neg_eq, ih2.mpr ⟨hα_not, hnb.mp hb⟩]
      simp
    · intro hp hb
      have hα : α ∈ w.2.1 := Classical.not_not.mp (mt hΛ.notMem_iff_neg_mem.mp hp)
      rw [FourEightModel.evalModalBall_neg_eq, ih1.mpr ⟨hα, hnb.mp hb⟩]
      simp
    · intro hp hb
      have hα_not : α ∉ w.2.1 := hΛ.notMem_iff_neg_mem.mpr hp
      rw [FourEightModel.evalModalBall_neg_eq, ih4.mpr ⟨hα_not, mt hnb.mpr hb⟩]
      simp
    · intro hp hb
      have hα : α ∈ w.2.1 := Classical.not_not.mp (mt hΛ.notMem_iff_neg_mem.mp hp)
      rw [FourEightModel.evalModalBall_neg_eq, ih3.mpr ⟨hα, mt hnb.mpr hb⟩]
      simp
  | ball α ih =>
    have hΛ := w.2.2
    have hbb : α.ball.ball ∈ w.2.1 := hΛ.thm_mem (isModalBallTheorem_ball_ball α)
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih w
    refine canonical_four_iff ?_ ?_ ?_ ?_
    · intro hp _
      by_cases hα : α ∈ w.2.1
      · rw [MLModel.evalModalBall_ball, ih1.mpr ⟨hα, hp⟩]; simp
      · rw [MLModel.evalModalBall_ball, ih2.mpr ⟨hα, hp⟩]; simp
    · intro hp _
      by_cases hα : α ∈ w.2.1
      · rw [MLModel.evalModalBall_ball, ih3.mpr ⟨hα, hp⟩]; simp
      · rw [MLModel.evalModalBall_ball, ih4.mpr ⟨hα, hp⟩]; simp
    · intro _ hb; exact absurd hbb hb
    · intro _ hb; exact absurd hbb hb
  | and α β ihα ihβ => exact idxCanonical_and M (ihα w) (ihβ w)
  | or α β ihα ihβ => exact idxCanonical_or M (ihα w) (ihβ w)
  | box ψ ih => exact idxCanonical_box hinj hother M hlatIdx hrel ih w

/-- Valuation truth lemma for the three-subalgebra canonical $(8\text{-}4)$-model
`canonicalModel hS`: at every world `w = (i, Λ)`, evaluation in `eightFourSubalg i` corresponds
bijectively to membership of $\varphi$ and $\circ \varphi$ in $\Lambda$. -/
theorem evalModalBall_canonicalModel_iff {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) (φ : ModalBallFormula Var)
    (w : CanonicalWorld S) :
    ((canonicalModel hS).evalModalBall w φ = .top ↔ φ ∈ w.2.1 ∧ φ.ball ∈ w.2.1) ∧
    ((canonicalModel hS).evalModalBall w φ = .bot ↔ φ ∉ w.2.1 ∧ φ.ball ∈ w.2.1) ∧
    ((canonicalModel hS).evalModalBall w φ = .mid w.1 true ↔ φ ∈ w.2.1 ∧ φ.ball ∉ w.2.1) ∧
    ((canonicalModel hS).evalModalBall w φ = .mid w.1 false ↔ φ ∉ w.2.1 ∧ φ.ball ∉ w.2.1) :=
  evalModalBall_idxCanonical_iff (emb := id) Function.injective_id
    (fun k ↦ ⟨k + 1, by fin_cases k <;> decide⟩) hS
    (canonicalModel hS) (fun _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun u p ↦ canonicalModel_val hS u p) φ w

/-- Valuation truth lemma for the two-subalgebra canonical $(8\text{-}4)$-model
`twoLatCanonicalModel hS` restricted to subalgebras `B₀` and `B₁`. -/
theorem evalModalBall_twoLatCanonicalModel_iff {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) (φ : ModalBallFormula Var)
    (w : TwoLatCanonicalWorld S) :
    ((twoLatCanonicalModel hS).evalModalBall w φ = .top ↔ φ ∈ w.2.1 ∧ φ.ball ∈ w.2.1) ∧
    ((twoLatCanonicalModel hS).evalModalBall w φ = .bot ↔ φ ∉ w.2.1 ∧ φ.ball ∈ w.2.1) ∧
    ((twoLatCanonicalModel hS).evalModalBall w φ = .mid w.1.castSucc true ↔
      φ ∈ w.2.1 ∧ φ.ball ∉ w.2.1) ∧
    ((twoLatCanonicalModel hS).evalModalBall w φ = .mid w.1.castSucc false ↔
      φ ∉ w.2.1 ∧ φ.ball ∉ w.2.1) :=
  evalModalBall_idxCanonical_iff (emb := Fin.castSucc) (Fin.castSucc_injective 2)
    (fun k ↦ by
      fin_cases k
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩) hS
    (twoLatCanonicalModel hS) (fun _ ↦ by simp)
    (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp) φ w

/-- Satisfaction characterization on `canonicalModel hS`: $w \vDash \varphi \iff \varphi \in w$. -/
theorem satisfies_canonicalModel_iff {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) (w : CanonicalWorld S)
    (φ : ModalBallFormula Var) :
    FourEightModel.Satisfies (canonicalModel hS) w φ ↔ φ ∈ w.2.1 := by
  obtain ⟨h1, h2, h3, h4⟩ := evalModalBall_canonicalModel_iff hS φ w
  rw [FourEightModel.satisfies_iff]
  by_cases hp : φ ∈ w.2.1 <;> by_cases hb : φ.ball ∈ w.2.1
  · rw [h1.mpr ⟨hp, hb⟩]; simp [hp, mem_eightFourDesignated_iff]
  · rw [h3.mpr ⟨hp, hb⟩]; simp [hp, mem_eightFourDesignated_iff]
  · rw [h2.mpr ⟨hp, hb⟩]; simp [hp, mem_eightFourDesignated_iff]
  · rw [h4.mpr ⟨hp, hb⟩]; simp [hp, mem_eightFourDesignated_iff]

/-- Satisfaction characterization on `twoLatCanonicalModel hS`:
$w \vDash \varphi \iff \varphi \in w$. -/
theorem satisfies_twoLatCanonicalModel_iff {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) (w : TwoLatCanonicalWorld S)
    (φ : ModalBallFormula Var) :
    FourEightModel.Satisfies (twoLatCanonicalModel hS) w φ ↔ φ ∈ w.2.1 := by
  obtain ⟨h1, h2, h3, h4⟩ := evalModalBall_twoLatCanonicalModel_iff hS φ w
  rw [FourEightModel.satisfies_iff]
  by_cases hp : φ ∈ w.2.1 <;> by_cases hb : φ.ball ∈ w.2.1
  · rw [h1.mpr ⟨hp, hb⟩]; simp [hp, mem_eightFourDesignated_iff]
  · rw [h3.mpr ⟨hp, hb⟩]; simp [hp, mem_eightFourDesignated_iff]
  · rw [h2.mpr ⟨hp, hb⟩]; simp [hp, mem_eightFourDesignated_iff]
  · rw [h4.mpr ⟨hp, hb⟩]; simp [hp, mem_eightFourDesignated_iff]

/-- Every world of `twoLatCanonicalFrame hS` carries subalgebra index `0` or `1`, never `2`. -/
theorem twoLatCanonicalFrame_latIdx_ne_two {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) (w : TwoLatCanonicalWorld S) :
    (twoLatCanonicalFrame hS).latIdx w ≠ 2 := by
  rcases w with ⟨k, _⟩
  rw [twoLatCanonicalFrame_latIdx]
  dsimp only
  fin_cases k <;> decide

/-- No three worlds in `twoLatCanonicalFrame hS` can carry pairwise distinct Boolean
subalgebras. -/
theorem not_exists_three_distinct_lat_twoLatCanonicalFrame {S : Set (ModalBallFormula Var)}
    (hS : IsSigmaLocallyConsistent S S) :
    ¬ ∃ w w' w'' : TwoLatCanonicalWorld S,
      (twoLatCanonicalFrame hS).lat w ≠ (twoLatCanonicalFrame hS).lat w' ∧
      (twoLatCanonicalFrame hS).lat w ≠ (twoLatCanonicalFrame hS).lat w'' ∧
      (twoLatCanonicalFrame hS).lat w' ≠ (twoLatCanonicalFrame hS).lat w'' := by
  rintro ⟨⟨k₁, _⟩, ⟨k₂, _⟩, ⟨k₃, _⟩, h₁₂, h₁₃, h₂₃⟩
  simp only [twoLatCanonicalFrame_lat] at h₁₂ h₁₃ h₂₃
  have hn₁₂ : k₁ ≠ k₂ := fun h ↦ h₁₂ (by rw [h])
  have hn₁₃ : k₁ ≠ k₃ := fun h ↦ h₁₃ (by rw [h])
  have hn₂₃ : k₂ ≠ k₃ := fun h ↦ h₂₃ (by rw [h])
  fin_cases k₁ <;> fin_cases k₂ <;> fin_cases k₃ <;> simp_all

end TruthLemma

/-! ### Global and theorem-level soundness and completeness -/

section SoundnessAndCompleteness

variable {Var : Type u}

/-- Global completeness of `ModalBallProves`: $S \vDash \varphi \implies S \vdash \varphi$. -/
theorem GlobalEntails.modalBallProves {S : Set (ModalBallFormula Var)}
    {φ : ModalBallFormula Var} (hsem : GlobalEntails S φ) :
    ModalBallProves S φ := by
  by_contra hnot
  have hcons_ins : IsSigmaLocallyConsistent S (insert φ.neg S) :=
    isSigmaLocallyConsistent_insert_neg_of_not_proves hnot
  have hS : IsSigmaLocallyConsistent S S :=
    isSigmaLocallyConsistent_anti (Set.subset_insert _ _) hcons_ins
  obtain ⟨Λ₀, hΛ₀_ins⟩ := exists_isMaxSigmaExtension hcons_ins
  have hΛ₀ : IsMaxSigmaExtension S S Λ₀ :=
    isMaxSigmaExtension_mono (Set.subset_insert φ.neg S) hΛ₀_ins
  have hvalid_S : ∀ γ ∈ S, FourEightModel.Valid (canonicalModel hS) γ := by
    intro γ hγ
    rw [FourEightModel.valid_def, MLModel.validBall_def]
    intro w
    rw [← FourEightModel.satisfies_def, satisfies_canonicalModel_iff]
    exact ((isMaxSigmaExtension_def S S w.2.1).mp w.2.2).1 hγ
  have hvalid_φ : FourEightModel.Valid (canonicalModel hS) φ := by
    rw [globalEntails_def] at hsem
    exact hsem (CanonicalWorld S) (canonicalModel hS) hvalid_S
  rw [FourEightModel.valid_def, MLModel.validBall_def] at hvalid_φ
  let w₀ : CanonicalWorld S := (0, ⟨Λ₀, hΛ₀⟩)
  have hsat₀ : FourEightModel.Satisfies (canonicalModel hS) w₀ φ := by
    rw [FourEightModel.satisfies_def]
    exact hvalid_φ w₀
  have hφ_mem : φ ∈ Λ₀ := (satisfies_canonicalModel_iff hS w₀ φ).mp hsat₀
  have hsub_ins : insert φ.neg S ⊆ Λ₀ := ((isMaxSigmaExtension_def S _ Λ₀).mp hΛ₀_ins).1
  have hφ_neg : φ.neg ∈ Λ₀ := hsub_ins (Set.mem_insert φ.neg S)
  exact hΛ₀.notMem_iff_neg_mem.mpr hφ_neg hφ_mem

/-- Global soundness and completeness of the $(8\text{-}4)$ modal logic:
$S \vdash \varphi \iff S \vDash \varphi$. -/
theorem modalBallProves_iff_globalEntails {S : Set (ModalBallFormula Var)}
    {φ : ModalBallFormula Var} :
    ModalBallProves S φ ↔ GlobalEntails S φ :=
  ⟨ModalBallProves.globalEntails, GlobalEntails.modalBallProves⟩

/-- Theorem-level soundness and completeness: `IsModalBallTheorem φ` holds if and only if $\varphi$
is valid in every `FourEightModel`. -/
theorem isModalBallTheorem_iff_forall_valid {φ : ModalBallFormula Var} :
    IsModalBallTheorem φ ↔
      ∀ (W : Type u) (M : FourEightModel W Var), FourEightModel.Valid M φ := by
  rw [← modalBallProves_empty_iff, modalBallProves_iff_globalEntails, globalEntails_def]
  simp

end SoundnessAndCompleteness

end Papers.arxiv_2602_20287
