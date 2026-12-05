module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Kubyshkina and Mattia Petrolo,
   "Ignorance with(out) Grasping", arXiv:2603.09569 (arXiv:2603.09569v1,
   Ignorance_without_grasping.tex), https://arxiv.org/abs/2603.09569v1. Original paper copyright
   (c) 2026 Ekaterina Kubyshkina and Mattia Petrolo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2603_09569.HIWDefs
public import Papers.arxiv_2603_09569.PropCalc

/-!
# Hyperintensional Ignorance Whether (`HIW`): Incompleteness and Repaired Completeness

Formalizes Appendix A.2 (lines 836–1086) of Ekaterina Kubyshkina and Mattia Petrolo, *Ignorance
with(out) Grasping* (`arXiv:2603.09569v1`) under standard Lean axioms: generalized `k`-premise
non-ignorance (`HIWProves.genA6`), bi-relational S5 soundness and incompleteness of un-repaired
`HIW`, and canonical-model completeness for `HIWRepaired` (adjoining `(□φ ∧ ¬I^w φ̄) → ¬I^w φ`).

## Main declarations
- `hiwOps`, `hiwCalc`, `hiwS5`, `hiwRepairedCalc`, `hiwRepairedS5`, `HIWProves.genA6`,
  `HIWRepairedProves.genA6`: propositional/S5 `□` wiring and `k`-premise non-ignorance implication.
- `HIWBirelSatisfies`, `HIWProves.birelSatisfies`, `hiw_box_iw_isValid`, `not_hiwProves_box_iw`,
  `hiw_incomplete`: bi-relational S5 soundness and incompleteness counterexample for `HIW`.
- `hiwLindenbaum`, `hiwRepairedLindenbaum`, `hiwBoxEquiv_boxSet_eq`,
  `hiwRepairedBoxEquiv_boxSet_eq`, `hiw_neg_iw_bar_iff_forall_varSet`,
  `hiwRepaired_neg_iw_bar_iff_forall_varSet`, `HIWCanonicalWorld`, `hiwCanonicalGraspedSet`,
  `hiwCanonicalModel`, `hiwCanonical_neg_iw_bar_iff_topic_le`, `hiwCanonical_truth_lemma`,
  `hiwRepairedProves_of_isValid`, `hiwRepairedProves_iff_isValid`: canonical completeness.

## Source correspondence
- `Ignorance_without_grasping.tex` (`\label{genA6IW}`, lines 842–1086).

## Formalization Notes
Extending `{χ | ¬I^w χ ∧ ¬I^w (ψ → χ) ∈ Γ} ∪ {ψ}` into `W^C` in `\label{truthIW}` (lines 1055–1068)
requires `Γ[□] ⊆ Γ'`, giving only `□(χ₁ ∧ ... ∧ χₙ → ¬ψ) ∈ Γ`; deriving `¬I^w (χ₁ ∧ ... → ¬ψ) ∈ Γ`
needs `(□φ ∧ ¬I^w φ̄) → ¬I^w φ`, unprovable in `HIW` (`not_hiwProves_box_iw`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_09569

section CalcWiring
universe u
/-- Classical propositional connective operations and Boolean evaluator on `HIWFormula K`. -/
@[expose] def hiwOps {K : Type u} : PropOps (HIWFormula K) :=
  ⟨HIWFormula.neg, HIWFormula.and, HIWFormula.or, HIWFormula.imp, HIWFormula.iff,
    HIWFormula.evalBool⟩
lemma hiwOps_def {K : Type u} : (hiwOps : PropOps (HIWFormula K)) =
    ⟨HIWFormula.neg, HIWFormula.and, HIWFormula.or, HIWFormula.imp, HIWFormula.iff,
      HIWFormula.evalBool⟩ := by rfl
@[simp, grind =] theorem hiwOps_neg {K : Type u} : (hiwOps (K := K)).neg = HIWFormula.neg := by rfl
@[simp, grind =] theorem hiwOps_and {K : Type u} : (hiwOps (K := K)).and = HIWFormula.and := by rfl
@[simp, grind =] theorem hiwOps_or {K : Type u} : (hiwOps (K := K)).or = HIWFormula.or := by rfl
@[simp, grind =] theorem hiwOps_imp {K : Type u} : (hiwOps (K := K)).imp = HIWFormula.imp := by rfl
@[simp, grind =] theorem hiwOps_iff {K : Type u} : (hiwOps (K := K)).iff = HIWFormula.iff := by rfl
@[simp, grind =] theorem hiwOps_evalBool {K : Type u} :
    (hiwOps (K := K)).evalBool = HIWFormula.evalBool := by rfl
/-- Classical propositional calculus laws for un-repaired `HIWProves`. -/
theorem hiwCalc {K : Type u} : IsClassicalCalc (hiwOps (K := K)) HIWProves :=
  ⟨HIWFormula.or_def, HIWFormula.imp_def, HIWFormula.iff_def, HIWFormula.evalBool_neg,
    HIWFormula.evalBool_and, fun ht ↦ .cpl (HIWFormula.isPropTautology_iff.mpr ht), HIWProves.mp⟩
/-- S5 modal laws for `HIWFormula.box` in un-repaired `HIWProves`. -/
theorem hiwS5 {K : Type u} : IsS5BoxCalc (hiwOps (K := K)) HIWProves HIWFormula.box :=
  ⟨HIWProves.k_box, HIWProves.t_box, HIWProves.four_box, HIWProves.five_box, HIWProves.nec_box⟩
/-- Classical propositional calculus laws for repaired `HIWRepairedProves`. -/
theorem hiwRepairedCalc {K : Type u} : IsClassicalCalc (hiwOps (K := K)) HIWRepairedProves :=
  ⟨HIWFormula.or_def, HIWFormula.imp_def, HIWFormula.iff_def, HIWFormula.evalBool_neg,
    HIWFormula.evalBool_and, fun ht ↦ .cpl (HIWFormula.isPropTautology_iff.mpr ht),
    HIWRepairedProves.mp⟩
/-- S5 modal laws for `HIWFormula.box` in repaired `HIWRepairedProves`. -/
theorem hiwRepairedS5 {K : Type u} :
    IsS5BoxCalc (hiwOps (K := K)) HIWRepairedProves HIWFormula.box :=
  ⟨HIWRepairedProves.k_box, HIWRepairedProves.t_box, HIWRepairedProves.four_box,
    HIWRepairedProves.five_box, HIWRepairedProves.nec_box⟩
end CalcWiring

section GenA6
universe u
variable {K : Type u}
private lemma bool_beq_eq_true_iff (a b : Bool) : (a == b) = true ↔ (a = true ↔ b = true) := by
  cases a <;> cases b <;> simp
private lemma bool_not_or_eq_true_iff (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp
private lemma hiw_finConj_neg_iw :
    ∀ {k : ℕ} (θ : Fin (k + 1) → HIWFormula K),
      HIWProves ((HIWFormula.finConj fun j ↦ (θ j).iw.neg).imp (HIWFormula.finConj θ).iw.neg)
  | 0, _ => hiwCalc.cpl fun _ ↦ by simp
  | k + 1, θ => hiwCalc.proves_of_imp₂ (hiw_finConj_neg_iw fun i : Fin (k + 1) ↦ θ i.succ)
      (HIWProves.a3 (θ 0) (HIWFormula.finConj fun i ↦ θ i.succ)) fun ν h1 h2 ↦ by
        simp only [hiwOps_evalBool, HIWFormula.finConj_succ, HIWFormula.evalBool_imp,
          HIWFormula.evalBool_and, bool_not_or_eq_true_iff, Bool.and_eq_true] at h1 h2 ⊢
        exact fun ⟨h0, hrest⟩ ↦ h2 ⟨h0, h1 hrest⟩
private lemma hiw_neg_iw_bar_of_neg_iw (χ : HIWFormula K) :
    HIWProves (χ.iw.neg.imp χ.bar.iw.neg) :=
  hiwCalc.proves_of_imp₁ (HIWProves.a5 χ) fun ν h ↦ by
    simp only [hiwOps_evalBool, HIWFormula.evalBool_imp, HIWFormula.evalBool_neg,
      bool_not_or_eq_true_iff, Bool.not_eq_true'] at h ⊢
    cases h1 : ν χ.bar.iw <;> cases h2 : ν χ.iw <;> simp_all
private lemma hiw_neg_iw_imp_of_iff_of_varSet_sub {χ₁ χ₂ : HIWFormula K}
    (heq : HIWProves (χ₁.iff χ₂)) (hvar : χ₂.varSet ⊆ χ₁.varSet) :
    HIWProves (χ₁.iw.neg.imp χ₂.iw.neg) :=
  hiwCalc.proves_of_imp₃ (HIWProves.re_iw heq) (HIWProves.a7 hvar)
    (hiw_neg_iw_bar_of_neg_iw χ₁) fun ν hre ha7 ha5 ↦ by
      simp only [hiwOps_evalBool, HIWFormula.evalBool_imp, HIWFormula.evalBool_and,
        HIWFormula.evalBool_iff, bool_not_or_eq_true_iff, Bool.and_eq_true,
        bool_beq_eq_true_iff] at hre ha7 ha5 ⊢
      exact fun h1 ↦ (hre ⟨ha5 h1, ha7 (ha5 h1)⟩).mp h1

/-- Generalized `k`-premise non-ignorance implication in `HIW`:
from `¬I^w (⋀_j φ_j → ¬ψ)`, `⋀_j ¬I^w φ_j`, and `⋀_j ¬I^w (ψ → φ_j)`, infer `¬I^w ψ`. -/
theorem HIWProves.genA6 {k : ℕ} (φ : Fin (k + 1) → HIWFormula K) (ψ : HIWFormula K) :
    HIWProves (((((HIWFormula.finConj φ).imp ψ.neg).iw.neg).and
      (HIWFormula.finConj fun j ↦ (φ j).iw.neg)).and
      (HIWFormula.finConj fun j ↦ (ψ.imp (φ j)).iw.neg) |>.imp ψ.iw.neg) := by
  let Φ := HIWFormula.finConj φ
  let χ₁ := HIWFormula.finConj fun j ↦ ψ.imp (φ j)
  let χ₂ := ψ.imp Φ
  have htaut4 : (χ₁.iff χ₂).IsPropTautology := HIWFormula.isPropTautology_iff.mpr fun ν ↦ by
    simp only [HIWFormula.evalBool_iff, bool_beq_eq_true_iff, χ₁, χ₂, Φ,
      HIWFormula.evalBool_finConj, HIWFormula.evalBool_imp, bool_not_or_eq_true_iff]
    exact ⟨fun h hψ j ↦ h j hψ, fun h j hψ ↦ h hψ j⟩
  have hvar6 : χ₂.varSet ⊆ χ₁.varSet := fun p hp ↦ by
    simp only [χ₁, χ₂, Φ, HIWFormula.varSet_finConj, HIWFormula.varSet_imp, Set.mem_iUnion,
      Set.mem_union] at hp ⊢
    exact hp.elim (fun hψ ↦ ⟨0, Or.inl hψ⟩) fun ⟨j, hj⟩ ↦ ⟨j, Or.inr hj⟩
  have hstep11 : HIWProves ((HIWFormula.finConj fun j ↦ (ψ.imp (φ j)).iw.neg).imp χ₂.iw.neg) :=
    hiwCalc.proves_of_imp₂ (hiw_finConj_neg_iw fun j ↦ ψ.imp (φ j))
      (hiw_neg_iw_imp_of_iff_of_varSet_sub (.cpl htaut4) hvar6) fun ν a b ↦ by
        simp only [hiwOps_evalBool, HIWFormula.evalBool_imp, bool_not_or_eq_true_iff] at a b ⊢
        exact fun x ↦ b (a x)
  exact hiwCalc.proves_of_imp₃ (HIWProves.a6 Φ ψ) (hiw_finConj_neg_iw φ) hstep11
    fun ν s1 s2 s11 ↦ by
      simp only [hiwOps_evalBool, HIWFormula.evalBool_imp, HIWFormula.evalBool_and,
        bool_not_or_eq_true_iff, Bool.and_eq_true] at s1 s2 s11 ⊢
      exact fun ⟨⟨h1, h2⟩, h3⟩ ↦ s1 ⟨⟨h1, s2 h2⟩, s11 h3⟩

/-- Generalized `k`-premise non-ignorance implication lifted to `HIWRepairedProves`. -/
theorem HIWRepairedProves.genA6 {k : ℕ} (φ : Fin (k + 1) → HIWFormula K) (ψ : HIWFormula K) :
    HIWRepairedProves (((((HIWFormula.finConj φ).imp ψ.neg).iw.neg).and
      (HIWFormula.finConj fun j ↦ (φ j).iw.neg)).and
      (HIWFormula.finConj fun j ↦ (ψ.imp (φ j)).iw.neg) |>.imp ψ.iw.neg) :=
  (HIWProves.genA6 φ ψ).toRepaired
end GenA6

section BirelIncompleteness
universe u t w
variable {K : Type u}

/-- Bi-relational topic-sensitive satisfaction on `(W, R_box, R_iw, val, topic)`, interpreting
`□` via `R_box` and `I^w` via an independent epistemic relation `R_iw` with global `topic`. -/
def HIWBirelSatisfies {W : Type w} {T : Type t} [SemilatticeSup T]
    (R_box R_iw : SetRel W W) (val : K → Set W) (topic : TopicModel K T) (w : W) :
    HIWFormula K → Prop
  | .var p => w ∈ val p | .neg φ => ¬ HIWBirelSatisfies R_box R_iw val topic w φ
  | .and φ ψ =>
      HIWBirelSatisfies R_box R_iw val topic w φ ∧ HIWBirelSatisfies R_box R_iw val topic w ψ
  | .box φ => ∀ u : W, (w, u) ∈ R_box → HIWBirelSatisfies R_box R_iw val topic u φ
  | .iw φ => ¬ (φ.topic topic.topicAssign ≤ topic.grasped) ∨
      ((∃ u : W, (w, u) ∈ R_iw ∧ HIWBirelSatisfies R_box R_iw val topic u φ) ∧
        (∃ v : W, (w, v) ∈ R_iw ∧ ¬ HIWBirelSatisfies R_box R_iw val topic v φ))

section BirelAPI
variable {W : Type w} {T : Type t} [SemilatticeSup T]
variable (R_box R_iw : SetRel W W) (val : K → Set W) (topic : TopicModel K T)
lemma hiwBirelSatisfies_def (w : W) (φ : HIWFormula K) :
    HIWBirelSatisfies R_box R_iw val topic w φ = match φ with
      | .var p => w ∈ val p | .neg ψ => ¬ HIWBirelSatisfies R_box R_iw val topic w ψ
      | .and ψ χ =>
          HIWBirelSatisfies R_box R_iw val topic w ψ ∧ HIWBirelSatisfies R_box R_iw val topic w χ
      | .box ψ => ∀ u : W, (w, u) ∈ R_box → HIWBirelSatisfies R_box R_iw val topic u ψ
      | .iw ψ => ¬ (ψ.topic topic.topicAssign ≤ topic.grasped) ∨
          ((∃ u : W, (w, u) ∈ R_iw ∧ HIWBirelSatisfies R_box R_iw val topic u ψ) ∧
            (∃ v : W, (w, v) ∈ R_iw ∧ ¬ HIWBirelSatisfies R_box R_iw val topic v ψ)) := by
  cases φ <;> rfl

variable {R_box R_iw val topic} {w : W} {φ ψ : HIWFormula K}
@[simp, grind =] theorem hiwBirelSatisfies_var {p : K} :
    HIWBirelSatisfies R_box R_iw val topic w (.var p) ↔ w ∈ val p := by rfl
@[simp, grind =] theorem hiwBirelSatisfies_neg :
    HIWBirelSatisfies R_box R_iw val topic w φ.neg ↔
      ¬ HIWBirelSatisfies R_box R_iw val topic w φ := by rfl
@[simp, grind =] theorem hiwBirelSatisfies_and :
    HIWBirelSatisfies R_box R_iw val topic w (φ.and ψ) ↔
      HIWBirelSatisfies R_box R_iw val topic w φ ∧
        HIWBirelSatisfies R_box R_iw val topic w ψ := by rfl
@[simp, grind =] theorem hiwBirelSatisfies_or :
    HIWBirelSatisfies R_box R_iw val topic w (φ.or ψ) ↔
      HIWBirelSatisfies R_box R_iw val topic w φ ∨
        HIWBirelSatisfies R_box R_iw val topic w ψ := by
  simp only [HIWFormula.or_def, hiwBirelSatisfies_neg, hiwBirelSatisfies_and]; tauto
@[simp, grind =] theorem hiwBirelSatisfies_imp :
    HIWBirelSatisfies R_box R_iw val topic w (φ.imp ψ) ↔
      (HIWBirelSatisfies R_box R_iw val topic w φ →
        HIWBirelSatisfies R_box R_iw val topic w ψ) := by
  simp only [HIWFormula.imp_def, hiwBirelSatisfies_neg, hiwBirelSatisfies_and]; tauto
@[simp, grind =] theorem hiwBirelSatisfies_iff :
    HIWBirelSatisfies R_box R_iw val topic w (φ.iff ψ) ↔
      (HIWBirelSatisfies R_box R_iw val topic w φ ↔
        HIWBirelSatisfies R_box R_iw val topic w ψ) := by
  simp only [HIWFormula.iff_def, hiwBirelSatisfies_and, hiwBirelSatisfies_imp]; tauto
@[simp, grind =] theorem hiwBirelSatisfies_box :
    HIWBirelSatisfies R_box R_iw val topic w φ.box ↔
      ∀ u : W, (w, u) ∈ R_box → HIWBirelSatisfies R_box R_iw val topic u φ := by rfl
@[simp, grind =] theorem hiwBirelSatisfies_iw :
    HIWBirelSatisfies R_box R_iw val topic w φ.iw ↔
      ¬ (φ.topic topic.topicAssign ≤ topic.grasped) ∨
        ((∃ u : W, (w, u) ∈ R_iw ∧ HIWBirelSatisfies R_box R_iw val topic u φ) ∧
          (∃ v : W, (w, v) ∈ R_iw ∧ ¬ HIWBirelSatisfies R_box R_iw val topic v φ)) := by rfl

private lemma hiwBirelSatisfies_bar (w : W) (φ : HIWFormula K) :
    HIWBirelSatisfies R_box R_iw val topic w φ.bar := by
  rw [HIWFormula.bar_def]
  suffices ∀ (l : List K) (hl : l ≠ []),
      HIWBirelSatisfies R_box R_iw val topic w (HIWFormula.nonemptyConjMap HIWFormula.emVar l hl)
    from this φ.varList φ.varList_ne_nil
  intro l hl; induction l with
  | nil => exact absurd rfl hl
  | cons a tl ih => cases tl with
    | nil => rw [HIWFormula.nonemptyConjMap_singleton]; simp [HIWFormula.emVar_def, Classical.em]
    | cons b tl' =>
      rw [HIWFormula.nonemptyConjMap_cons_cons, hiwBirelSatisfies_and]
      exact ⟨by simp [HIWFormula.emVar_def, Classical.em], ih (List.cons_ne_nil b tl')⟩

private lemma hiwBirelSatisfies_neg_iw_bar_iff (w : W) (φ : HIWFormula K) :
    HIWBirelSatisfies R_box R_iw val topic w φ.bar.iw.neg ↔
      φ.topic topic.topicAssign ≤ topic.grasped := by simp [hiwBirelSatisfies_bar]

private lemma evalBool_decide_iff_birelSatisfies (w : W) (φ : HIWFormula K) :
    φ.evalBool (fun ψ ↦ by
        classical exact decide (HIWBirelSatisfies R_box R_iw val topic w ψ)) = true ↔
      HIWBirelSatisfies R_box R_iw val topic w φ := by
  classical
  induction φ with
  | var | iw | box => simp | neg _ ih => simp [Bool.eq_false_iff, ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
end BirelAPI

/-- Soundness of un-repaired `HIWProves` in every bi-relational model `(W, R_box, R_iw, val, topic)`
whose `□`-relation `R_box` is an equivalence relation (`IsRefl`, `IsSymm`, `IsTrans`). -/
theorem HIWProves.birelSatisfies {W : Type w} {T : Type t} [SemilatticeSup T]
    (R_box R_iw : SetRel W W) [R_box.IsRefl] [R_box.IsSymm] [R_box.IsTrans]
    (val : K → Set W) (topic : TopicModel K T) {φ : HIWFormula K} (h : HIWProves φ) (w : W) :
    HIWBirelSatisfies R_box R_iw val topic w φ := by
  let M : TopicSensitiveModel (HIWFormula K) W T :=
    ⟨R_iw, fun ψ ↦ {u | HIWBirelSatisfies R_box R_iw val topic u ψ},
      ⟨fun ψ ↦ ψ.topic topic.topicAssign, topic.grasped⟩⟩
  induction h generalizing w with
  | cpl ht =>
    rw [← evalBool_decide_iff_birelSatisfies w]; exact HIWFormula.isPropTautology_iff.mp ht _
  | mp _ _ ih₁ ih₂ => exact hiwBirelSatisfies_imp.mp (ih₁ w) (ih₂ w)
  | k_box =>
    simp only [hiwBirelSatisfies_imp, hiwBirelSatisfies_box]; exact fun a b u h ↦ a u h (b u h)
  | t_box => simp only [hiwBirelSatisfies_imp, hiwBirelSatisfies_box]; exact fun h ↦ h w R_box.rfl
  | four_box =>
    simp only [hiwBirelSatisfies_imp, hiwBirelSatisfies_box]
    exact fun h _ a _ b ↦ h _ (R_box.trans a b)
  | five_box =>
    simp only [hiwBirelSatisfies_imp, hiwBirelSatisfies_neg, hiwBirelSatisfies_box]
    exact fun h u hwu hu ↦ h fun v hwv ↦ hu v (R_box.trans (R_box.symm hwu) hwv)
  | nec_box _ ih => simp only [hiwBirelSatisfies_box]; exact fun u _ ↦ ih u
  | iw_iff =>
    simp only [hiwBirelSatisfies_iff, hiwBirelSatisfies_iw, HIWFormula.topic_neg,
      hiwBirelSatisfies_neg, not_not, and_comm]
  | @a1 φ ψ χ =>
    have hM := HIWFormula.validInModel_iff.mp
      ((HIWProves.a1 (.var φ) (.var ψ) (.var χ)).validInModel M) w
    rw [HIWFormula.satisfies_imp, HIWFormula.satisfies_and, HIWFormula.satisfies_and,
      HIWFormula.satisfies_or, HIWFormula.satisfies_neg_iw_bar_iff,
      HIWFormula.satisfies_neg_iw_bar_iff] at hM
    rw [hiwBirelSatisfies_imp, hiwBirelSatisfies_and, hiwBirelSatisfies_and,
      hiwBirelSatisfies_or, hiwBirelSatisfies_neg_iw_bar_iff, hiwBirelSatisfies_neg_iw_bar_iff]
    simpa only [HIWFormula.satisfies_neg, HIWFormula.satisfies_iw, HIWFormula.satisfies_imp,
      HIWFormula.topic_imp, HIWFormula.topic_neg, HIWFormula.topic_var, HIWFormula.satisfies_var,
      hiwBirelSatisfies_neg, hiwBirelSatisfies_iw, hiwBirelSatisfies_imp, Set.mem_ofPred_eq,
      M] using hM
  | @a2 φ =>
    rw [hiwBirelSatisfies_imp, hiwBirelSatisfies_neg_iw_bar_iff, hiwBirelSatisfies_neg,
      hiwBirelSatisfies_iw]
    simp only [HIWFormula.topic_or, HIWFormula.topic_neg, sup_idem, hiwBirelSatisfies_or,
      hiwBirelSatisfies_neg]
    rintro ht (hnt | ⟨_, v, _, hv⟩); · exact hnt ht
    · exact hv (Classical.em _)
  | @a3 φ ψ =>
    simpa only [HIWFormula.satisfies_imp, HIWFormula.satisfies_and, HIWFormula.satisfies_neg,
      HIWFormula.satisfies_iw, HIWFormula.topic_and, HIWFormula.topic_var, HIWFormula.satisfies_var,
      hiwBirelSatisfies_imp, hiwBirelSatisfies_and, hiwBirelSatisfies_neg,
      hiwBirelSatisfies_iw, Set.mem_ofPred_eq, M] using
      HIWFormula.validInModel_iff.mp ((HIWProves.a3 (.var φ) (.var ψ)).validInModel M) w
  | a4 =>
    simp only [hiwBirelSatisfies_imp, hiwBirelSatisfies_box, hiwBirelSatisfies_neg_iw_bar_iff]
    exact fun ht _ _ ↦ ht
  | @a5 φ =>
    rw [hiwBirelSatisfies_imp, hiwBirelSatisfies_iw]; intro hbar
    exact Or.inl fun ht ↦ ((hiwBirelSatisfies_neg_iw_bar_iff w φ).mpr ht |>
      hiwBirelSatisfies_neg.mp) hbar
  | @a6 φ ψ =>
    simpa only [HIWFormula.satisfies_imp, HIWFormula.satisfies_and, HIWFormula.satisfies_neg,
      HIWFormula.satisfies_iw, HIWFormula.topic_imp, HIWFormula.topic_neg, HIWFormula.topic_var,
      HIWFormula.satisfies_var, hiwBirelSatisfies_imp, hiwBirelSatisfies_and,
      hiwBirelSatisfies_neg, hiwBirelSatisfies_iw, Set.mem_ofPred_eq, M] using
      HIWFormula.validInModel_iff.mp ((HIWProves.a6 (.var φ) (.var ψ)).validInModel M) w
  | a7 hsub =>
    simp only [hiwBirelSatisfies_imp, hiwBirelSatisfies_neg_iw_bar_iff]
    exact fun ht ↦ le_trans (HIWFormula.topic_le_of_varSet_subset hsub) ht
  | nec_iw _ ih =>
    rw [hiwBirelSatisfies_imp, hiwBirelSatisfies_neg_iw_bar_iff, hiwBirelSatisfies_neg,
      hiwBirelSatisfies_iw]
    rintro ht (hnt | ⟨_, v, _, hv⟩); · exact hnt ht
    · exact hv (ih v)
  | @re_iw φ ψ _ ih =>
    rw [hiwBirelSatisfies_imp, hiwBirelSatisfies_and, hiwBirelSatisfies_neg_iw_bar_iff,
      hiwBirelSatisfies_neg_iw_bar_iff, hiwBirelSatisfies_iff]
    rintro ⟨htφ, htψ⟩
    have e : ∀ u, HIWBirelSatisfies R_box R_iw val topic u φ ↔
        HIWBirelSatisfies R_box R_iw val topic u ψ := fun u ↦ hiwBirelSatisfies_iff.mp (ih u)
    simp only [hiwBirelSatisfies_neg, hiwBirelSatisfies_iw, htφ, htψ, not_true_eq_false,
      false_or, e]

/-- Universal validity of `(□φ ∧ ¬I^w φ̄) → ¬I^w φ` across all topic-sensitive Kripke models. -/
theorem hiw_box_iw_isValid (φ : HIWFormula K) :
    ((φ.box.and φ.bar.iw.neg).imp φ.iw.neg).IsValid := (HIWRepairedProves.box_iw φ).isValid

/-- Un-repaired `HIW` cannot prove `(□p ∧ ¬I^w p̄) → ¬I^w p` for any propositional variable `p : K`,
refuted on `W = Bool` with `R_box = SetRel.id` and `R_iw = Set.univ`. -/
theorem not_hiwProves_box_iw (p : K) :
    ¬ HIWProves (((HIWFormula.var p).box.and (HIWFormula.var p).bar.iw.neg).imp
      (HIWFormula.var p).iw.neg) := by
  intro hprov
  let T₀ : TopicModel K Bool := TopicModel.ofGraspedSet (Set.univ : Set K)
  have hsat := @HIWProves.birelSatisfies K Bool Bool _ (SetRel.id : SetRel Bool Bool) Set.univ
    (SetRel.id_subset_iff.mp Set.Subset.rfl) inferInstance inferInstance
    (fun _ ↦ ({false} : Set Bool)) T₀ _ hprov false
  rw [hiwBirelSatisfies_imp, hiwBirelSatisfies_and, hiwBirelSatisfies_box,
    hiwBirelSatisfies_neg_iw_bar_iff, hiwBirelSatisfies_neg, hiwBirelSatisfies_iw] at hsat
  have hbox : ∀ u : Bool, (false, u) ∈ (SetRel.id : SetRel Bool Bool) →
      HIWBirelSatisfies SetRel.id Set.univ (fun _ ↦ {false}) T₀ u (.var p) := by
    intro u hu; cases hu; simp
  exact hsat ⟨hbox, by simp [T₀]⟩ (Or.inr ⟨⟨false, trivial, by simp⟩, ⟨true, trivial, by simp⟩⟩)

/-- Over any nonempty variable set `K`, the un-repaired Hilbert system `HIW` is incomplete with
respect to universal topic-sensitive validity `HIWFormula.IsValid`. -/
theorem hiw_incomplete [Nonempty K] : ∃ φ : HIWFormula K, φ.IsValid ∧ ¬ HIWProves φ :=
  let ⟨p⟩ := ‹Nonempty K›
  ⟨((HIWFormula.var p).box.and (HIWFormula.var p).bar.iw.neg).imp (HIWFormula.var p).iw.neg,
    hiw_box_iw_isValid (.var p), not_hiwProves_box_iw p⟩
end BirelIncompleteness

section CanonicalCompleteness
universe u
variable {K : Type u}
/-- Lindenbaum's lemma: every `HIW`-consistent set extends to a maximal `HIW`-consistent set. -/
theorem hiwLindenbaum {Γ : Set (HIWFormula K)} (hΓ : Consistent hiwOps HIWProves Γ) :
    ∃ Δ : Set (HIWFormula K), Γ ⊆ Δ ∧ IsMaxConsistent hiwOps HIWProves Δ :=
  IsClassicalCalc.lindenbaum hΓ
/-- Lindenbaum's lemma: every `HIWRepaired`-consistent set extends to a maximal one. -/
theorem hiwRepairedLindenbaum {Γ : Set (HIWFormula K)}
    (hΓ : Consistent hiwOps HIWRepairedProves Γ) :
    ∃ Δ : Set (HIWFormula K), Γ ⊆ Δ ∧ IsMaxConsistent hiwOps HIWRepairedProves Δ :=
  IsClassicalCalc.lindenbaum hΓ
/-- For any two maximal `HIW`-consistent sets with `Γ[□] ⊆ Δ`, `Γ[□] = Δ[□]`. -/
theorem hiwBoxEquiv_boxSet_eq {Γ Δ : Set (HIWFormula K)}
    (hΓ : IsMaxConsistent hiwOps HIWProves Γ) (hΔ : IsMaxConsistent hiwOps HIWProves Δ)
    (heq : BoxEquiv HIWFormula.box Γ Δ) :
    boxSet HIWFormula.box Γ = boxSet HIWFormula.box Δ :=
  hiwS5.boxSet_eq_of_boxEquiv hiwCalc hΓ hΔ heq
/-- For any two maximal `HIWRepaired`-consistent sets with `Γ[□] ⊆ Δ`, `Γ[□] = Δ[□]`. -/
theorem hiwRepairedBoxEquiv_boxSet_eq {Γ Δ : Set (HIWFormula K)}
    (hΓ : IsMaxConsistent hiwOps HIWRepairedProves Γ)
    (hΔ : IsMaxConsistent hiwOps HIWRepairedProves Δ) (heq : BoxEquiv HIWFormula.box Γ Δ) :
    boxSet HIWFormula.box Γ = boxSet HIWFormula.box Δ :=
  hiwRepairedS5.boxSet_eq_of_boxEquiv hiwRepairedCalc hΓ hΔ heq

private lemma mem_nonemptyConjMap_emVar {proves : HIWFormula K → Prop}
    (hC : IsClassicalCalc hiwOps proves)
    (ha3 : ∀ α β : HIWFormula K, proves ((α.iw.neg.and β.iw.neg).imp (α.and β).iw.neg))
    {Γ : Set (HIWFormula K)} (hΓ : IsMaxConsistent hiwOps proves Γ) :
    ∀ (l : List K) (hl : l ≠ []), (∀ p ∈ l, (HIWFormula.emVar p).iw.neg ∈ Γ) →
      (HIWFormula.nonemptyConjMap HIWFormula.emVar l hl).iw.neg ∈ Γ
  | [p], hl, hall => by
    rw [HIWFormula.nonemptyConjMap_singleton _ p hl]; exact hall p (by simp)
  | a :: b :: tl, hl, hall => by
    rw [HIWFormula.nonemptyConjMap_cons_cons _ a b tl hl]
    have h2 := mem_nonemptyConjMap_emVar hC ha3 hΓ (b :: tl) (List.cons_ne_nil _ _)
      fun p hp ↦ hall p (by simp [hp])
    exact hC.mem_of_imp_mem hΓ (ha3 _ _) ((hC.mem_and_iff hΓ _ _).mpr ⟨hall a (by simp), h2⟩)

/-- In any maximal `HIW`-consistent set `Γ`, `¬I^w φ̄ ∈ Γ` iff `∀ p ∈ φ.varSet, ¬I^w p̄ ∈ Γ`. -/
theorem hiw_neg_iw_bar_iff_forall_varSet {Γ : Set (HIWFormula K)}
    (hΓ : IsMaxConsistent hiwOps HIWProves Γ) (φ : HIWFormula K) :
    φ.bar.iw.neg ∈ Γ ↔ ∀ p ∈ φ.varSet, (HIWFormula.var p).bar.iw.neg ∈ Γ := by
  refine ⟨fun hφ p hp ↦ hiwCalc.mem_of_imp_mem hΓ
    (HIWProves.a7 (by simpa using Set.singleton_subset_iff.mpr hp)) hφ, fun hall ↦ ?_⟩
  rw [HIWFormula.bar_def]
  refine mem_nonemptyConjMap_emVar hiwCalc HIWProves.a3 hΓ φ.varList φ.varList_ne_nil fun p hp ↦ ?_
  rw [HIWFormula.emVar_def, ← HIWFormula.bar_var]; exact hall p (HIWFormula.mem_varSet_iff.mpr hp)

/-- In any maximal `HIWRepaired`-consistent `Γ`, `¬I^w φ̄ ∈ Γ` iff `∀ p ∈ φ.varSet, ¬I^w p̄ ∈ Γ`. -/
theorem hiwRepaired_neg_iw_bar_iff_forall_varSet {Γ : Set (HIWFormula K)}
    (hΓ : IsMaxConsistent hiwOps HIWRepairedProves Γ) (φ : HIWFormula K) :
    φ.bar.iw.neg ∈ Γ ↔ ∀ p ∈ φ.varSet, (HIWFormula.var p).bar.iw.neg ∈ Γ := by
  refine ⟨fun hφ p hp ↦ hiwRepairedCalc.mem_of_imp_mem hΓ
    (HIWRepairedProves.a7 (by simpa using Set.singleton_subset_iff.mpr hp)) hφ, fun hall ↦ ?_⟩
  rw [HIWFormula.bar_def]
  refine mem_nonemptyConjMap_emVar hiwRepairedCalc HIWRepairedProves.a3 hΓ φ.varList
    φ.varList_ne_nil fun p hp ↦ ?_
  rw [HIWFormula.emVar_def, ← HIWFormula.bar_var]; exact hall p (HIWFormula.mem_varSet_iff.mpr hp)

/-- Canonical world carrier `W^C`: maximal `HIWRepaired`-consistent `Γ` with `Γ₀[□] ⊆ Γ`. -/
abbrev HIWCanonicalWorld (Γ₀ : Set (HIWFormula K)) : Type u :=
  {Γ : Set (HIWFormula K) //
    IsMaxConsistent hiwOps HIWRepairedProves Γ ∧ BoxEquiv HIWFormula.box Γ₀ Γ}
/-- Any maximal `HIWRepaired`-consistent `Γ₀` witnesses nonemptiness of `HIWCanonicalWorld Γ₀`. -/
theorem hiwCanonicalWorld_nonempty {Γ₀ : Set (HIWFormula K)}
    (hΓ₀ : IsMaxConsistent hiwOps HIWRepairedProves Γ₀) : Nonempty (HIWCanonicalWorld Γ₀) :=
  ⟨⟨Γ₀, hΓ₀, hiwRepairedS5.boxEquiv_refl hiwRepairedCalc hΓ₀⟩⟩
/-- Canonical set of grasped propositional variables `{p | ¬I^w p̄ ∈ Γ₀}` determined by `Γ₀`. -/
def hiwCanonicalGraspedSet (Γ₀ : Set (HIWFormula K)) : Set K :=
  {p : K | (HIWFormula.var p).bar.iw.neg ∈ Γ₀}
lemma hiwCanonicalGraspedSet_def (Γ₀ : Set (HIWFormula K)) :
    hiwCanonicalGraspedSet Γ₀ = {p : K | (HIWFormula.var p).bar.iw.neg ∈ Γ₀} := by rfl
@[simp, grind =] theorem mem_hiwCanonicalGraspedSet_iff {Γ₀ : Set (HIWFormula K)} {p : K} :
    p ∈ hiwCanonicalGraspedSet Γ₀ ↔ (HIWFormula.var p).bar.iw.neg ∈ Γ₀ := by rfl

/-- Canonical topic-sensitive model `(W^C, R^C, v^C, T^C)` associated with `Γ₀`. -/
noncomputable def hiwCanonicalModel (Γ₀ : Set (HIWFormula K)) :
    TopicSensitiveModel K (HIWCanonicalWorld Γ₀)
      (TwoSetTopic K (hiwCanonicalGraspedSet Γ₀)) where
  rel := {pair | ∃ ψ : HIWFormula K, ψ.bar.iw.neg ∈ pair.1.1 ∧ ψ.iw ∈ pair.1.1 ∧
    ∀ φ : HIWFormula K, φ.iw.neg ∈ pair.1.1 → (ψ.imp φ).iw.neg ∈ pair.1.1 → φ ∈ pair.2.1}
  val p := {Γ | HIWFormula.var p ∈ Γ.1}
  topic := TwoSetTopic.topicModel (hiwCanonicalGraspedSet Γ₀)
lemma hiwCanonicalModel_def (Γ₀ : Set (HIWFormula K)) : hiwCanonicalModel Γ₀ =
    ⟨{pair | ∃ ψ : HIWFormula K, ψ.bar.iw.neg ∈ pair.1.1 ∧ ψ.iw ∈ pair.1.1 ∧
        ∀ φ : HIWFormula K, φ.iw.neg ∈ pair.1.1 → (ψ.imp φ).iw.neg ∈ pair.1.1 → φ ∈ pair.2.1},
      fun p ↦ {Γ | HIWFormula.var p ∈ Γ.1},
      TwoSetTopic.topicModel (hiwCanonicalGraspedSet Γ₀)⟩ := by rfl
@[simp, grind =] theorem mem_hiwCanonicalModel_rel_iff {Γ₀ : Set (HIWFormula K)}
    {Γ Δ : HIWCanonicalWorld Γ₀} : (Γ, Δ) ∈ (hiwCanonicalModel Γ₀).rel ↔
      ∃ ψ : HIWFormula K, ψ.bar.iw.neg ∈ Γ.1 ∧ ψ.iw ∈ Γ.1 ∧
        ∀ φ : HIWFormula K, φ.iw.neg ∈ Γ.1 → (ψ.imp φ).iw.neg ∈ Γ.1 → φ ∈ Δ.1 := by rfl
@[simp, grind =] theorem mem_hiwCanonicalModel_val_iff {Γ₀ : Set (HIWFormula K)} {p : K}
    {Γ : HIWCanonicalWorld Γ₀} :
    Γ ∈ (hiwCanonicalModel Γ₀).val p ↔ HIWFormula.var p ∈ Γ.1 := by rfl
@[simp, grind =] theorem hiwCanonicalModel_topic (Γ₀ : Set (HIWFormula K)) :
    (hiwCanonicalModel Γ₀).topic = TwoSetTopic.topicModel (hiwCanonicalGraspedSet Γ₀) := by rfl

/-- Canonical grasping equivalence: for `Γ ∈ W^C` and `φ`, `¬I^w φ̄ ∈ Γ ↔ t^C(φ) ≤ K^C`. -/
theorem hiwCanonical_neg_iw_bar_iff_topic_le {Γ₀ : Set (HIWFormula K)}
    (hΓ₀ : IsMaxConsistent hiwOps HIWRepairedProves Γ₀)
    (Γ : HIWCanonicalWorld Γ₀) (φ : HIWFormula K) :
    φ.bar.iw.neg ∈ Γ.1 ↔
      φ.topic (hiwCanonicalModel Γ₀).topic.topicAssign ≤
        (hiwCanonicalModel Γ₀).topic.grasped := by
  rw [hiwRepaired_neg_iw_bar_iff_forall_varSet Γ.2.1 φ, hiwCanonicalModel_topic,
    HIWFormula.topic_le_iff_forall_varSet]
  refine forall₂_congr fun p _ ↦ ?_
  rw [TwoSetTopic.topicModel_topicAssign_le_grasped_iff, mem_hiwCanonicalGraspedSet_iff]
  have hsymm := hiwRepairedS5.boxEquiv_symm hiwRepairedCalc hΓ₀ Γ.2.1 Γ.2.2
  exact ⟨fun hp ↦ hsymm (hiwRepairedCalc.mem_of_imp_mem Γ.2.1 (HIWRepairedProves.a4 (.var p)) hp),
    fun hp ↦ Γ.2.2 (hiwRepairedCalc.mem_of_imp_mem hΓ₀ (HIWRepairedProves.a4 (.var p)) hp)⟩

private def listToFin {α : Type*} : α → (xs : List α) → Fin (xs.length + 1) → α
  | x, [] => fun _ ↦ x | x, y :: ys => Fin.cons x (listToFin y ys)
private lemma finConj_listToFin_eq (x : HIWFormula K) (xs : List (HIWFormula K)) :
    HIWFormula.finConj (listToFin x xs) = conjNonempty HIWFormula.and x xs := by
  induction xs generalizing x with
  | nil => rw [HIWFormula.finConj_zero, conjNonempty_nil]; rfl
  | cons y ys ih => rw [HIWFormula.finConj_succ, conjNonempty_cons, ← ih]; rfl
private lemma listToFin_mem (x : HIWFormula K) (xs : List (HIWFormula K)) :
    ∀ j : Fin (xs.length + 1), listToFin x xs j ∈ x :: xs := by
  induction xs generalizing x with
  | nil => intro _; exact List.mem_singleton.mpr rfl
  | cons y ys ih => exact Fin.cases (by simp [listToFin]) fun i ↦ by simp [listToFin, ih y i]
private lemma mem_finConj_of_forall {Γ : Set (HIWFormula K)}
    (hΓ : IsMaxConsistent hiwOps HIWRepairedProves Γ) :
    ∀ {k : ℕ} (θ : Fin (k + 1) → HIWFormula K), (∀ j, θ j ∈ Γ) → HIWFormula.finConj θ ∈ Γ
  | 0, θ, hall => by rw [HIWFormula.finConj_zero]; exact hall 0
  | k + 1, θ, hall => by
    rw [HIWFormula.finConj_succ]; exact (hiwRepairedCalc.mem_and_iff hΓ _ _).mpr
      ⟨hall 0, mem_finConj_of_forall hΓ (fun i : Fin (k + 1) ↦ θ i.succ) fun i ↦ hall i.succ⟩
private lemma hiwRepaired_iw_neg_iff {Γ : Set (HIWFormula K)}
    (hΓ : IsMaxConsistent hiwOps HIWRepairedProves Γ) (ψ : HIWFormula K) :
    ψ.iw.neg ∈ Γ ↔ ψ.neg.iw.neg ∈ Γ := by
  have hiff : HIWRepairedProves (ψ.iw.neg.iff ψ.neg.iw.neg) :=
    hiwRepairedCalc.proves_of_imp₁ (HIWRepairedProves.iw_iff ψ) fun ν h ↦ by
      simp only [hiwOps_evalBool, HIWFormula.evalBool_iff, HIWFormula.evalBool_neg,
        bool_beq_eq_true_iff] at h ⊢
      cases h1 : ν ψ.iw <;> cases h2 : ν ψ.neg.iw <;> simp_all
  exact (hiwRepairedCalc.mem_iff_iff hΓ _ _).mp (hiwRepairedCalc.mem_of_proves hΓ hiff)
private lemma hiwRepaired_contrapos_neg_right (α β : HIWFormula K) :
    HIWRepairedProves ((α.imp β.neg).iw.neg.imp (β.imp α.neg).iw.neg) :=
  (hiw_neg_iw_imp_of_iff_of_varSet_sub (χ₁ := α.imp β.neg) (χ₂ := β.imp α.neg)
    (.cpl (HIWFormula.isPropTautology_iff.mpr fun ν ↦ by
      simp only [HIWFormula.evalBool_iff, HIWFormula.evalBool_imp, HIWFormula.evalBool_neg]
      cases α.evalBool ν <;> cases β.evalBool ν <;> rfl)) (by simp [Set.union_comm])).toRepaired
private lemma hiwRepaired_contrapos_neg_both (α β : HIWFormula K) :
    HIWRepairedProves ((α.neg.imp β.neg).iw.neg.imp (β.imp α).iw.neg) :=
  (hiw_neg_iw_imp_of_iff_of_varSet_sub (χ₁ := α.neg.imp β.neg) (χ₂ := β.imp α)
    (.cpl (HIWFormula.isPropTautology_iff.mpr fun ν ↦ by
      simp only [HIWFormula.evalBool_iff, HIWFormula.evalBool_imp, HIWFormula.evalBool_neg]
      cases α.evalBool ν <;> cases β.evalBool ν <;> rfl)) (by simp [Set.union_comm])).toRepaired

private lemma hiwCanonical_exists_succ {Γ₀ : Set (HIWFormula K)}
    (hΓ₀ : IsMaxConsistent hiwOps HIWRepairedProves Γ₀) (Γ : HIWCanonicalWorld Γ₀)
    {α : HIWFormula K} (hbar : α.bar.iw.neg ∈ Γ.1) (hiw : α.iw ∈ Γ.1) :
    ∃ Δ : HIWCanonicalWorld Γ₀, (Γ, Δ) ∈ (hiwCanonicalModel Γ₀).rel ∧ α ∈ Δ.1 := by
  let S : Set (HIWFormula K) := {χ | χ.iw.neg ∈ Γ.1 ∧ (α.imp χ).iw.neg ∈ Γ.1}
  have hniw_not : α.iw.neg ∉ Γ.1 :=
    fun hmem ↦ (hiwRepairedCalc.mem_neg_iff Γ.2.1 α.iw).mp hmem hiw
  have hcons : Consistent hiwOps HIWRepairedProves (insert α (boxSet HIWFormula.box Γ.1 ∪ S)) := by
    by_contra hinc
    obtain ⟨l, hl, hbox⟩ :=
      hiwRepairedS5.box_imp_of_not_consistent_insert_union hiwRepairedCalc Γ.2.1 hinc
    cases l with
    | nil =>
      rw [chainImp_nil] at hbox
      have hbar_neg := hiwRepairedCalc.mem_of_imp_mem Γ.2.1
        (HIWRepairedProves.a7 (HIWFormula.varSet_neg α).subset) hbar
      have hn1 := hiwRepairedCalc.mem_of_imp_mem Γ.2.1 (HIWRepairedProves.box_iw α.neg)
        ((hiwRepairedCalc.mem_and_iff Γ.2.1 _ _).mpr ⟨hbox, hbar_neg⟩)
      exact hniw_not ((hiwRepaired_iw_neg_iff Γ.2.1 α).mpr hn1)
    | cons χ₀ xs =>
      let φ_vec := listToFin χ₀ xs
      let Φ := HIWFormula.finConj φ_vec
      have himp_box : HIWRepairedProves
          ((chainImp HIWFormula.imp (χ₀ :: xs) α.neg).imp (Φ.imp α.neg)) := by
        have h1 : HIWRepairedProves (hiwOps.imp (chainImp hiwOps.imp (χ₀ :: xs) (hiwOps.neg α))
            (hiwOps.imp (conjNonempty hiwOps.and χ₀ xs) (hiwOps.neg α))) :=
          hiwRepairedCalc.cpl fun ν ↦ by
            rw [hiwRepairedCalc.evalBool_imp_eq_true_iff, hiwRepairedCalc.evalBool_chainImp,
              hiwRepairedCalc.evalBool_imp_eq_true_iff, hiwRepairedCalc.evalBool_conjNonempty]
            exact fun hch ⟨h0, hxs⟩ ↦ hch fun y hy ↦
              (List.mem_cons.mp hy).elim (fun e ↦ e ▸ h0) (hxs y)
        simpa only [Φ, φ_vec, finConj_listToFin_eq, hiwOps_imp, hiwOps_and, hiwOps_neg] using h1
      have hboxΦ := hiwRepairedS5.box_mp_mem hiwRepairedCalc Γ.2.1 himp_box hbox
      have hbarΦ : (Φ.imp α.neg).bar.iw.neg ∈ Γ.1 := by
        rw [hiwRepaired_neg_iw_bar_iff_forall_varSet Γ.2.1]; intro p hp
        simp only [Φ, HIWFormula.varSet_imp, HIWFormula.varSet_finConj, HIWFormula.varSet_neg,
          Set.mem_union, Set.mem_iUnion] at hp
        rcases hp with ⟨j, hj⟩ | hα
        · have hj_bar := hiwRepairedCalc.mem_of_imp_mem Γ.2.1
            (hiw_neg_iw_bar_of_neg_iw (φ_vec j)).toRepaired
            (hl (φ_vec j) (listToFin_mem χ₀ xs j)).1
          exact (hiwRepaired_neg_iw_bar_iff_forall_varSet Γ.2.1 (φ_vec j)).mp hj_bar p hj
        · exact (hiwRepaired_neg_iw_bar_iff_forall_varSet Γ.2.1 α).mp hbar p hα
      have hc1 := hiwRepairedCalc.mem_of_imp_mem Γ.2.1 (HIWRepairedProves.box_iw (Φ.imp α.neg))
        ((hiwRepairedCalc.mem_and_iff Γ.2.1 _ _).mpr ⟨hboxΦ, hbarΦ⟩)
      have hc2 := mem_finConj_of_forall Γ.2.1 _ fun j ↦ (hl (φ_vec j) (listToFin_mem χ₀ xs j)).1
      have hc3 := mem_finConj_of_forall Γ.2.1 _ fun j ↦ (hl (φ_vec j) (listToFin_mem χ₀ xs j)).2
      have hall_conj := (hiwRepairedCalc.mem_and_iff Γ.2.1 _ _).mpr
        ⟨(hiwRepairedCalc.mem_and_iff Γ.2.1 _ _).mpr ⟨hc1, hc2⟩, hc3⟩
      exact hniw_not (hiwRepairedCalc.mem_of_imp_mem Γ.2.1
        (HIWRepairedProves.genA6 φ_vec α) hall_conj)
  obtain ⟨Δ, hsub, hΔ⟩ := hiwRepairedLindenbaum hcons
  have heq_ΓΔ : BoxEquiv HIWFormula.box Γ.1 Δ :=
    fun β hβ ↦ hsub (Set.mem_insert_of_mem _ (Or.inl hβ))
  exact ⟨⟨Δ, hΔ, hiwRepairedS5.boxEquiv_trans hiwRepairedCalc hΓ₀ Γ.2.1 Γ.2.2 heq_ΓΔ⟩,
    ⟨α, hbar, hiw, fun φ h1 h2 ↦ hsub (Set.mem_insert_of_mem _ (Or.inr ⟨h1, h2⟩))⟩,
    hsub (Set.mem_insert _ _)⟩

/-- Truth Lemma for `HIWRepairedProves`: in `hiwCanonicalModel Γ₀`, `(M^C, Γ) ⊨ φ ↔ φ ∈ Γ`. -/
theorem hiwCanonical_truth_lemma {Γ₀ : Set (HIWFormula K)}
    (hΓ₀ : IsMaxConsistent hiwOps HIWRepairedProves Γ₀)
    (φ : HIWFormula K) (Γ : HIWCanonicalWorld Γ₀) :
    φ.Satisfies (hiwCanonicalModel Γ₀) Γ ↔ φ ∈ Γ.1 := by
  induction φ generalizing Γ with
  | var p => simp
  | neg ψ ih =>
    simpa only [HIWFormula.satisfies_neg, ih, hiwOps_neg] using
      (hiwRepairedCalc.mem_neg_iff Γ.2.1 ψ).symm
  | and ψ χ ih₁ ih₂ =>
    simpa only [HIWFormula.satisfies_and, ih₁, ih₂, hiwOps_and] using
      (hiwRepairedCalc.mem_and_iff Γ.2.1 ψ χ).symm
  | box ψ ih =>
    simp only [HIWFormula.satisfies_box, ih]; refine ⟨fun hall ↦ ?_, fun hbox Δ ↦ ?_⟩
    · by_contra hnbox
      obtain ⟨Δ, hΔ, heq, hnψ⟩ :=
        hiwRepairedS5.exists_mcs_boxEquiv_neg_of_not_mem_box hiwRepairedCalc Γ.2.1 hnbox
      exact hnψ (hall ⟨Δ, hΔ, hiwRepairedS5.boxEquiv_trans hiwRepairedCalc hΓ₀ Γ.2.1 Γ.2.2 heq⟩)
    · exact hiwRepairedS5.boxEquiv_trans hiwRepairedCalc Γ.2.1 hΓ₀
        (hiwRepairedS5.boxEquiv_symm hiwRepairedCalc hΓ₀ Γ.2.1 Γ.2.2) Δ.2.2 hbox
  | iw ψ ih =>
    simp only [HIWFormula.satisfies_iw, ih]; constructor
    · rintro (hntopic | ⟨⟨Δ₁, ⟨χ₁, hbχ₁, _, hrel₁⟩, hψ₁⟩, ⟨Δ₂, ⟨χ₂, hbχ₂, _, hrel₂⟩, hnψ₂⟩⟩)
      · have hnbar : ψ.bar.iw.neg ∉ Γ.1 :=
          fun hmem ↦ hntopic ((hiwCanonical_neg_iw_bar_iff_topic_le hΓ₀ Γ ψ).mp hmem)
        have hbar_iw : ψ.bar.iw ∈ Γ.1 := by
          by_contra hnot; exact hnbar ((hiwRepairedCalc.mem_neg_iff Γ.2.1 ψ.bar.iw).mpr hnot)
        exact hiwRepairedCalc.mem_of_imp_mem Γ.2.1 (HIWRepairedProves.a5 ψ) hbar_iw
      · by_contra hniw_out
        have hniw := (hiwRepairedCalc.mem_neg_iff Γ.2.1 ψ.iw).mpr hniw_out
        have hb₁ := hiwRepairedCalc.mem_of_imp_mem Γ.2.1
          (HIWRepairedProves.a7 (HIWFormula.varSet_neg χ₁).subset) hbχ₁
        have hb₂ := hiwRepairedCalc.mem_of_imp_mem Γ.2.1
          (HIWRepairedProves.a7 (HIWFormula.varSet_neg χ₂).subset) hbχ₂
        have ha1_prem := (hiwRepairedCalc.mem_and_iff Γ.2.1 _ _).mpr
          ⟨(hiwRepairedCalc.mem_and_iff Γ.2.1 _ _).mpr ⟨hniw, hb₁⟩, hb₂⟩
        rcases (hiwRepairedCalc.mem_or_iff Γ.2.1 _ _).mp (hiwRepairedCalc.mem_of_imp_mem Γ.2.1
            (HIWRepairedProves.a1 ψ χ₁.neg χ₂.neg) ha1_prem) with hL | hR
        · have hnψ_mem := hrel₁ ψ.neg ((hiwRepaired_iw_neg_iff Γ.2.1 ψ).mp hniw)
            (hiwRepairedCalc.mem_of_imp_mem Γ.2.1 (hiwRepaired_contrapos_neg_right ψ χ₁) hL)
          exact (hiwRepairedCalc.mem_neg_iff Δ₁.2.1 ψ).mp hnψ_mem hψ₁
        · exact hnψ₂ (hrel₂ ψ hniw
            (hiwRepairedCalc.mem_of_imp_mem Γ.2.1 (hiwRepaired_contrapos_neg_both ψ χ₂) hR))
    · intro hiwψ
      by_cases htopic : ψ.topic (hiwCanonicalModel Γ₀).topic.topicAssign ≤
          (hiwCanonicalModel Γ₀).topic.grasped
      · right
        have hbarψ := (hiwCanonical_neg_iw_bar_iff_topic_le hΓ₀ Γ ψ).mpr htopic
        have hbar_nψ := hiwRepairedCalc.mem_of_imp_mem Γ.2.1
          (HIWRepairedProves.a7 (HIWFormula.varSet_neg ψ).subset) hbarψ
        have hiw_nψ := ((hiwRepairedCalc.mem_iff_iff Γ.2.1 _ _).mp
          (hiwRepairedCalc.mem_of_proves Γ.2.1 (HIWRepairedProves.iw_iff ψ))).mp hiwψ
        obtain ⟨Δ₁, hrel₁, hψ₁⟩ := hiwCanonical_exists_succ hΓ₀ Γ hbarψ hiwψ
        obtain ⟨Δ₂, hrel₂, hnψ₂⟩ := hiwCanonical_exists_succ hΓ₀ Γ hbar_nψ hiw_nψ
        exact ⟨⟨Δ₁, hrel₁, hψ₁⟩,
          ⟨Δ₂, hrel₂, (hiwRepairedCalc.mem_neg_iff Δ₂.2.1 ψ).mp hnψ₂⟩⟩
      · exact Or.inl htopic

/-- Completeness of `HIWRepaired`: every universally valid `HIWFormula K` is derivable. -/
theorem hiwRepairedProves_of_isValid {φ : HIWFormula K} (h : φ.IsValid) :
    HIWRepairedProves φ := by
  by_contra hnot
  obtain ⟨Γ₀, hsub₀, hΓ₀⟩ :=
    hiwRepairedLindenbaum (hiwRepairedCalc.consistent_singleton_neg_of_not_proves hnot)
  let w₀ : HIWCanonicalWorld Γ₀ := ⟨Γ₀, hΓ₀, hiwRepairedS5.boxEquiv_refl hiwRepairedCalc hΓ₀⟩
  have hfor := HIWFormula.isValid_iff.mp h
  have hval := @hfor (HIWCanonicalWorld Γ₀) (hiwCanonicalWorld_nonempty hΓ₀) _ _
    (hiwCanonicalModel Γ₀)
  have hmem := (hiwCanonical_truth_lemma hΓ₀ φ w₀).mp (HIWFormula.validInModel_iff.mp hval w₀)
  exact (hiwRepairedCalc.mem_neg_iff hΓ₀ φ).mp (hsub₀ (Set.mem_singleton _)) hmem

/-- Soundness and completeness of `HIWRepaired`: `HIWRepairedProves φ ↔ φ.IsValid`. -/
theorem hiwRepairedProves_iff_isValid {φ : HIWFormula K} :
    HIWRepairedProves φ ↔ φ.IsValid :=
  ⟨HIWRepairedProves.isValid, hiwRepairedProves_of_isValid⟩
end CanonicalCompleteness

end Papers.arxiv_2603_09569
