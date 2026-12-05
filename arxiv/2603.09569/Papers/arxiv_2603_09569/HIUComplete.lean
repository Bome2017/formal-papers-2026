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

public import Papers.arxiv_2603_09569.HIUDefs
public import Papers.arxiv_2603_09569.PropCalc

/-!
# System HIU: Incompleteness of Unrepaired HIU and Repaired Canonical Completeness

Formalizes Appendix B.2 of Ekaterina Kubyshkina and Mattia Petrolo,
*Ignorance with(out) Grasping* (`arXiv:2603.09569v1`), under standard Lean axioms. We prove
`HIUProves.genA7` already in unrepaired `HIUProves`, refute completeness of unrepaired `HIUProves`
via a bi-relational S5 countermodel on `Bool`, and prove canonical-model completeness for
`HIURepairedProves`.

## Main declarations

- `hiuOps`, `hiuCalc`, `hiuS5`, `hiuRepairedCalc`, `hiuRepairedS5`
- `HIUProves.genA7`, `HIURepairedProves.genA7`
- `hiu_box_iu_isValid`, `not_hiuProves_box_iu`, `hiu_incomplete`
- `hiuLindenbaum`, `hiuRepairedLindenbaum`, `hiuBoxEquiv_boxSet_eq`,
  `hiuRepairedBoxEquiv_boxSet_eq`
- `hiuIuSet`, `HIUCanonicalWorld`, `hiuCanonicalModel`, `hiuCanonical_ungrasped_carrier_eq`
- `hiu_neg_iu_bar_iff_forall_varSet`, `hiuRepaired_neg_iu_bar_iff_forall_varSet`,
  `hiuCanonical_neg_iu_bar_iff_topic_le`
- `hiuCanonical_truth_lemma`, `hiuRepairedProves_of_isValid`, `hiuRepairedProves_iff_isValid`

## Source correspondence

- `Ignorance_without_grasping.tex` (Section 3.2, line 509; Appendix B.2,
  lines 1130–1341).

## Formalization Notes

In Appendix B.2 (`\label{TLIU}`, lines 1314–1319), constructing an $R^C$-accessible world inside
$W^C = \{\Gamma \in \mathcal{X}^C \mid \Gamma_0 \sim \Gamma\}$ requires consistency with
$\Gamma[\Box] \cup \Gamma[I^u]$, yielding $\Box((\chi_1 \land \dots \land \chi_n) \to \psi) \in
\Gamma$ rather than global provability. Passing from $\Box\varphi \in \Gamma$ and
$\neg I^u\bar{\varphi} \in \Gamma$ to $\neg I^u\varphi \in \Gamma$ fails in unrepaired `HIUProves`
(`not_hiuProves_box_iu`, `hiu_incomplete`) and is completed in `HIURepairedProves` via
`HIURepairedProves.box_iu`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_09569

universe u

section PropCalcWiring
variable {K : Type u}

/-- Propositional connective bundle `PropOps` for `HIUFormula K`. -/
def hiuOps : PropOps (HIUFormula K) :=
  ⟨HIUFormula.neg, HIUFormula.and, HIUFormula.or, HIUFormula.imp, HIUFormula.iff,
    HIUFormula.evalBool⟩
lemma hiuOps_def : (hiuOps (K := K)) = ⟨HIUFormula.neg, HIUFormula.and, HIUFormula.or,
    HIUFormula.imp, HIUFormula.iff, HIUFormula.evalBool⟩ := by rfl
@[simp, grind =] theorem hiuOps_neg : (hiuOps (K := K)).neg = HIUFormula.neg := by rfl
@[simp, grind =] theorem hiuOps_and : (hiuOps (K := K)).and = HIUFormula.and := by rfl
@[simp, grind =] theorem hiuOps_or : (hiuOps (K := K)).or = HIUFormula.or := by rfl
@[simp, grind =] theorem hiuOps_imp : (hiuOps (K := K)).imp = HIUFormula.imp := by rfl
@[simp, grind =] theorem hiuOps_iff : (hiuOps (K := K)).iff = HIUFormula.iff := by rfl
@[simp, grind =] theorem hiuOps_evalBool :
    (hiuOps (K := K)).evalBool = HIUFormula.evalBool := by rfl

/-- Classical propositional calculus structure on `HIUProves`. -/
theorem hiuCalc : IsClassicalCalc (hiuOps (K := K)) HIUProves :=
  (isClassicalCalc_def (hiuOps (K := K)) HIUProves).mpr ⟨HIUFormula.or_def, HIUFormula.imp_def,
    HIUFormula.iff_def, HIUFormula.evalBool_neg, HIUFormula.evalBool_and,
    fun ht ↦ HIUProves.cpl (HIUFormula.isPropTautology_iff.mpr ht), HIUProves.mp⟩

/-- Modal S5 structure for $\Box$ on `HIUProves`. -/
theorem hiuS5 : IsS5BoxCalc (hiuOps (K := K)) HIUProves HIUFormula.box :=
  (isS5BoxCalc_def (hiuOps (K := K)) HIUProves HIUFormula.box).mpr
    ⟨HIUProves.k_box, HIUProves.t_box, HIUProves.four_box, HIUProves.five_box, HIUProves.nec_box⟩

/-- Classical propositional calculus structure on `HIURepairedProves`. -/
theorem hiuRepairedCalc : IsClassicalCalc (hiuOps (K := K)) HIURepairedProves :=
  (isClassicalCalc_def (hiuOps (K := K)) HIURepairedProves).mpr ⟨HIUFormula.or_def,
    HIUFormula.imp_def, HIUFormula.iff_def, HIUFormula.evalBool_neg, HIUFormula.evalBool_and,
    fun ht ↦ HIURepairedProves.cpl (HIUFormula.isPropTautology_iff.mpr ht), HIURepairedProves.mp⟩

/-- Modal S5 structure for $\Box$ on `HIURepairedProves`. -/
theorem hiuRepairedS5 : IsS5BoxCalc (hiuOps (K := K)) HIURepairedProves HIUFormula.box :=
  (isS5BoxCalc_def (hiuOps (K := K)) HIURepairedProves HIUFormula.box).mpr
    ⟨HIURepairedProves.k_box, HIURepairedProves.t_box, HIURepairedProves.four_box,
      HIURepairedProves.five_box, HIURepairedProves.nec_box⟩

end PropCalcWiring

section GenA7
variable {K : Type u}

private lemma evalBool_finConj {k : ℕ} (ν : HIUFormula K → Bool) (f : Fin (k + 1) → HIUFormula K) :
    (HIUFormula.finConj f).evalBool ν = true ↔ ∀ j : Fin (k + 1), (f j).evalBool ν = true := by
  induction k with
  | zero => simp [Fin.forall_fin_one]
  | succ _ ih =>
    simp only [HIUFormula.finConj_succ, HIUFormula.evalBool_and, Bool.and_eq_true,
      Fin.forall_fin_succ, ih]

private lemma varSet_finConj {k : ℕ} (f : Fin (k + 1) → HIUFormula K) :
    (HIUFormula.finConj f).varSet = ⋃ j : Fin (k + 1), (f j).varSet := by
  induction k with
  | zero => ext p; simp [Fin.exists_fin_one]
  | succ _ ih =>
    ext p; simp only [HIUFormula.finConj_succ, HIUFormula.varSet_and, ih, Set.mem_union,
      Set.mem_iUnion, Fin.exists_fin_succ]

private lemma hiu_finConj_neg_iu {k : ℕ} (f : Fin (k + 1) → HIUFormula K) :
    HIUProves ((HIUFormula.finConj fun j ↦ (f j).iu.neg).imp (HIUFormula.finConj f).iu.neg) := by
  induction k with
  | zero =>
    exact hiuCalc.cpl fun ν ↦ by
      simp only [hiuOps_evalBool, HIUFormula.finConj_zero, HIUFormula.evalBool_imp]
      cases ((f 0).iu.neg).evalBool ν <;> rfl
  | succ _ ih =>
    exact hiuCalc.proves_of_imp₂ (ih fun i ↦ f i.succ)
      (HIUProves.a3 (f 0) (HIUFormula.finConj fun i ↦ f i.succ)) fun ν hs ha ↦ by
      simp only [hiuOps_evalBool, HIUFormula.finConj_succ, HIUFormula.evalBool_imp,
        HIUFormula.evalBool_and, HIUFormula.evalBool_neg, HIUFormula.evalBool_iu] at hs ha ⊢
      cases h0 : ν (f 0).iu <;>
        cases h1 : (HIUFormula.finConj fun i ↦ (f i.succ).iu.neg).evalBool ν <;>
        cases h2 : ν (HIUFormula.finConj fun i ↦ f i.succ).iu <;>
        cases h3 : ν ((f 0).and (HIUFormula.finConj fun i ↦ f i.succ)).iu <;> simp_all

private lemma hiu_finConj_or_iff {k : ℕ} (φ : Fin (k + 1) → HIUFormula K) (ψ : HIUFormula K) :
    HIUProves ((HIUFormula.finConj fun j ↦ (φ j).or ψ).iff ((HIUFormula.finConj φ).or ψ)) := by
  refine hiuCalc.cpl fun ν ↦ ?_
  rw [hiuOps_evalBool, HIUFormula.evalBool_iff, beq_iff_eq]
  have hL : (HIUFormula.finConj fun j ↦ (φ j).or ψ).evalBool ν = true ↔
      (∀ j : Fin (k + 1), (φ j).evalBool ν = true) ∨ ψ.evalBool ν = true := by
    rw [evalBool_finConj]; simp only [HIUFormula.evalBool_or, Bool.or_eq_true]
    exact ⟨fun hall ↦ if hψ : ψ.evalBool ν = true then Or.inr hψ else
        Or.inl fun j ↦ (hall j).resolve_right hψ,
      fun h j ↦ h.elim (fun hall ↦ Or.inl (hall j)) Or.inr⟩
  have hR : ((HIUFormula.finConj φ).or ψ).evalBool ν = true ↔
      (∀ j : Fin (k + 1), (φ j).evalBool ν = true) ∨ ψ.evalBool ν = true := by
    rw [HIUFormula.evalBool_or, Bool.or_eq_true, evalBool_finConj]
  cases h₁ : (HIUFormula.finConj fun j ↦ (φ j).or ψ).evalBool ν <;>
    cases h₂ : ((HIUFormula.finConj φ).or ψ).evalBool ν <;> simp_all

private lemma varSet_finConj_or_eq {k : ℕ} (φ : Fin (k + 1) → HIUFormula K) (ψ : HIUFormula K) :
    (HIUFormula.finConj fun j ↦ (φ j).or ψ).varSet = ((HIUFormula.finConj φ).or ψ).varSet := by
  ext p; simp only [varSet_finConj, HIUFormula.varSet_or, Set.mem_iUnion, Set.mem_union]
  exact ⟨fun ⟨j, hj⟩ ↦ hj.elim (fun hφ ↦ Or.inl ⟨j, hφ⟩) Or.inr,
    fun h ↦ h.elim (fun ⟨j, hφ⟩ ↦ ⟨j, Or.inl hφ⟩) (fun hψ ↦ ⟨0, Or.inr hψ⟩)⟩

private lemma hiu_neg_iu_imp_neg_iu_bar (χ : HIUFormula K) :
    HIUProves (χ.iu.neg.imp χ.bar.iu.neg) :=
  hiuCalc.proves_of_imp₁ (HIUProves.a5 χ) fun ν h ↦ by
    simp only [hiuOps_evalBool, HIUFormula.evalBool_imp, HIUFormula.evalBool_neg,
      HIUFormula.evalBool_iu] at h ⊢
    cases h1 : ν χ.bar.iu <;> cases h2 : ν χ.iu <;> simp_all

/-- Finite-conjunction generalization of axiom `A7` in unrepaired `HIUProves`:
from $\bigwedge_{j=1}^{k+1} \neg I^u(\varphi_j \lor \psi)$ and
$\neg I^u(\bigwedge_{j=1}^{k+1} \varphi_j \to \psi)$, infer $\neg I^u \psi$. -/
theorem HIUProves.genA7 {k : ℕ} (φ : Fin (k + 1) → HIUFormula K) (ψ : HIUFormula K) :
    HIUProves (((HIUFormula.finConj fun j ↦ ((φ j).or ψ).iu.neg).and
      ((HIUFormula.finConj φ).imp ψ).iu.neg).imp ψ.iu.neg) := by
  let Φ := HIUFormula.finConj φ
  let Λ₁ := HIUFormula.finConj fun j ↦ (φ j).or ψ
  let Λ₂ := Φ.or ψ
  let Θ := HIUFormula.finConj fun j ↦ ((φ j).or ψ).iu.neg
  have h1 : HIUProves ((Λ₂.iu.neg.and (Φ.imp ψ).iu.neg).imp ψ.iu.neg) := HIUProves.a7 Φ ψ
  have h2 : HIUProves (Θ.imp Λ₁.iu.neg) := hiu_finConj_neg_iu fun j ↦ (φ j).or ψ
  have h4 : HIUProves ((Λ₁.bar.iu.neg.and Λ₂.bar.iu.neg).imp (Λ₁.iu.neg.iff Λ₂.iu.neg)) :=
    HIUProves.re_iu (hiu_finConj_or_iff φ ψ)
  have h5 : HIUProves (Λ₁.bar.iu.neg.imp Λ₂.bar.iu.neg) :=
    HIUProves.a8 (varSet_finConj_or_eq φ ψ).symm.subset
  have h6 : HIUProves (Λ₁.iu.neg.imp Λ₁.bar.iu.neg) := hiu_neg_iu_imp_neg_iu_bar Λ₁
  have h9 : HIUProves (Λ₁.iu.neg.imp Λ₂.iu.neg) :=
    hiuCalc.proves_of_imp₃ h4 h5 h6 fun ν e4 e5 e6 ↦ by
      simp only [hiuOps_evalBool, HIUFormula.evalBool_imp, HIUFormula.evalBool_and,
        HIUFormula.evalBool_iff, HIUFormula.evalBool_neg, HIUFormula.evalBool_iu] at e4 e5 e6 ⊢
      cases c1 : ν Λ₁.iu <;> cases c2 : ν Λ₂.iu <;>
        cases c3 : ν Λ₁.bar.iu <;> cases c4 : ν Λ₂.bar.iu <;> simp_all
  exact hiuCalc.proves_of_imp₃ h1 h2 h9 fun ν e1 e2 e9 ↦ by
    simp only [hiuOps_evalBool, HIUFormula.evalBool_imp, HIUFormula.evalBool_and,
      HIUFormula.evalBool_neg, HIUFormula.evalBool_iu] at e1 e2 e9 ⊢
    cases c0 : Θ.evalBool ν <;> cases c1 : ν Λ₁.iu <;> cases c2 : ν Λ₂.iu <;>
      cases c3 : ν (Φ.imp ψ).iu <;> cases c4 : ν ψ.iu <;> simp_all

/-- Finite-conjunction generalization of axiom `A7` lifted to `HIURepairedProves`. -/
theorem HIURepairedProves.genA7 {k : ℕ} (φ : Fin (k + 1) → HIUFormula K) (ψ : HIUFormula K) :
    HIURepairedProves (((HIUFormula.finConj fun j ↦ ((φ j).or ψ).iu.neg).and
      ((HIUFormula.finConj φ).imp ψ).iu.neg).imp ψ.iu.neg) :=
  (HIUProves.genA7 φ ψ).toRepaired

end GenA7

section Incompleteness
variable {K : Type u}

/-- For every formula `φ`, $(\Box\varphi \land \neg I^u\bar{\varphi}) \to \neg I^u\varphi$ is
valid across all nonempty topic-sensitive models. -/
theorem hiu_box_iu_isValid (φ : HIUFormula K) : ((φ.box.and φ.bar.iu.neg).imp φ.iu.neg).IsValid :=
  (HIURepairedProves.box_iu φ).isValid

/-- Bi-relational S5-$\Box$ countermodel satisfaction on `Bool` with $R_{\Box} = \mathrm{id}$,
$R_{I^u} = \mathrm{Bool} \times \mathrm{Bool}$, $v(\_) = \{\mathtt{false}\}$, and all topics
grasped. -/
private def biCounterSat (w : Bool) : HIUFormula K → Prop
  | .var _ => w = false | .neg φ => ¬ biCounterSat w φ
  | .and φ ψ => biCounterSat w φ ∧ biCounterSat w ψ
  | .box φ => ∀ w' : Bool, (w, w') ∈ (SetRel.id : SetRel Bool Bool) → biCounterSat w' φ
  | .iu φ =>
      ¬ (φ.topic (TopicModel.ofGraspedSet (Set.univ : Set K)).topicAssign ≤
          (TopicModel.ofGraspedSet (Set.univ : Set K)).grasped) ∨
        (biCounterSat w φ ∧
          ∃ w' : Bool, (w, w') ∈ (Set.univ : SetRel Bool Bool) ∧ ¬ biCounterSat w' φ)

private lemma biCounterSat_or {w : Bool} {φ ψ : HIUFormula K} :
    biCounterSat w (φ.or ψ) ↔ biCounterSat w φ ∨ biCounterSat w ψ := by
  rw [HIUFormula.or_def]; change ¬ (¬ biCounterSat w φ ∧ ¬ biCounterSat w ψ) ↔ _; tauto
private lemma biCounterSat_imp {w : Bool} {φ ψ : HIUFormula K} :
    biCounterSat w (φ.imp ψ) ↔ (biCounterSat w φ → biCounterSat w ψ) := by
  rw [HIUFormula.imp_def]; change ¬ (biCounterSat w φ ∧ ¬ biCounterSat w ψ) ↔ _; tauto
private lemma biCounterSat_iff {w : Bool} {φ ψ : HIUFormula K} :
    biCounterSat w (φ.iff ψ) ↔ (biCounterSat w φ ↔ biCounterSat w ψ) := by
  rw [HIUFormula.iff_def]; change biCounterSat w (φ.imp ψ) ∧ biCounterSat w (ψ.imp φ) ↔ _
  rw [biCounterSat_imp, biCounterSat_imp]; tauto
private lemma evalBool_decide_iff_biCounterSat (w : Bool) (φ : HIUFormula K) :
    φ.evalBool (fun ψ ↦ by classical exact decide (biCounterSat w ψ)) = true ↔
      biCounterSat w φ := by
  classical
  induction φ with
  | var _ | iu _ | box _ => simp
  | neg ψ ih => rw [HIUFormula.evalBool_neg, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ih]; rfl
  | and _ _ ih₁ ih₂ => simp only [HIUFormula.evalBool_and, Bool.and_eq_true, ih₁, ih₂]; rfl
private lemma biCounterSat_topic_le (φ : HIUFormula K) :
    φ.topic (TopicModel.ofGraspedSet (Set.univ : Set K)).topicAssign ≤
      (TopicModel.ofGraspedSet (Set.univ : Set K)).grasped := by
  rw [HIUFormula.topic_le_iff_forall_varSet]; intro _ _; simp
private lemma biCounterSat_bar (w : Bool) (φ : HIUFormula K) : biCounterSat w φ.bar := by
  rw [HIUFormula.bar_def]
  suffices ∀ (l : List K) (hl : l ≠ []), biCounterSat w (HIUFormula.nonemptyConjMap
      HIUFormula.emVar l hl) from this φ.varList φ.varList_ne_nil
  intro l hl; induction l with
  | nil => exact absurd rfl hl
  | cons a tl ih => cases tl with
    | nil =>
      rw [HIUFormula.nonemptyConjMap_singleton, HIUFormula.emVar_def, biCounterSat_or]
      exact Classical.em _
    | cons b tl' =>
      rw [HIUFormula.nonemptyConjMap_cons_cons]
      exact ⟨by rw [HIUFormula.emVar_def, biCounterSat_or]; exact Classical.em _,
        ih (List.cons_ne_nil b tl')⟩
private lemma biCounterSat_neg_iu_bar (w : Bool) (φ : HIUFormula K) :
    biCounterSat w φ.bar.iu.neg := by
  change ¬ (¬ (φ.bar.topic _ ≤ _) ∨ (biCounterSat w φ.bar ∧ ∃ w' : Bool, _ ∧ ¬ biCounterSat w' _))
  push Not; exact ⟨biCounterSat_topic_le φ.bar, fun _ w' _ ↦ biCounterSat_bar w' φ⟩
private lemma biCounterSat_neg_iu_iff {w : Bool} {φ : HIUFormula K} :
    biCounterSat w φ.iu.neg ↔ ¬ biCounterSat w φ ∨ ∀ w' : Bool, biCounterSat w' φ := by
  change ¬ (¬ (φ.topic _ ≤ _) ∨ (biCounterSat w φ ∧
    ∃ w' : Bool, (w, w') ∈ (Set.univ : SetRel Bool Bool) ∧ ¬ biCounterSat w' φ)) ↔ _
  simp only [biCounterSat_topic_le φ, not_true_eq_false, false_or, Set.mem_univ, true_and,
    not_and_or]; push Not; rfl

private lemma hiuProves_biCounterSat {φ : HIUFormula K} (h : HIUProves φ) :
    ∀ w : Bool, biCounterSat w φ := by
  induction h with
  | cpl ht =>
    intro w; rw [← evalBool_decide_iff_biCounterSat w]; exact HIUFormula.isPropTautology_iff.mp ht _
  | mp _ _ ih₁ ih₂ => intro w; exact biCounterSat_imp.mp (ih₁ w) (ih₂ w)
  | k_box _ _ =>
    intro w; rw [biCounterSat_imp]; intro h1; rw [biCounterSat_imp]
    exact fun h2 w' hw' ↦ biCounterSat_imp.mp (h1 w' hw') (h2 w' hw')
  | t_box _ => intro w; rw [biCounterSat_imp]; exact fun hbox ↦ hbox w rfl
  | four_box _ =>
    intro w; rw [biCounterSat_imp]; exact fun hbox _ hw' w'' hw'' ↦ hbox w'' (hw'.trans hw'')
  | five_box _ =>
    intro w; rw [biCounterSat_imp]
    exact fun hnbox _ hw' hbox' ↦ hnbox fun w'' hw'' ↦ hbox' w'' (hw'.symm.trans hw'')
  | nec_box _ ih => exact fun _ w' _ ↦ ih w'
  | a1 ψ =>
    intro w; rw [biCounterSat_imp]
    exact fun ⟨hiu, _⟩ ↦ hiu.elim (fun hnt ↦ absurd (biCounterSat_topic_le ψ) hnt) And.left
  | a2 _ =>
    intro w; rw [biCounterSat_imp]
    exact fun _ ↦ biCounterSat_neg_iu_iff.mpr (Or.inr fun _ ↦ biCounterSat_or.mpr (Classical.em _))
  | a3 _ _ =>
    intro w; rw [biCounterSat_imp]; rintro ⟨hψ, hχ⟩; rw [biCounterSat_neg_iu_iff] at hψ hχ ⊢
    rcases hψ with hnψ | haψ
    · exact Or.inl fun h ↦ hnψ h.1
    · exact hχ.elim (fun hnχ ↦ Or.inl fun h ↦ hnχ h.2) (fun haχ ↦ Or.inr fun u ↦ ⟨haψ u, haχ u⟩)
  | a4 ψ => intro w; rw [biCounterSat_imp]; exact fun _ w' _ ↦ biCounterSat_neg_iu_bar w' ψ
  | a5 ψ =>
    intro w; rw [biCounterSat_imp]; exact fun hbar ↦ absurd hbar (biCounterSat_neg_iu_bar w ψ)
  | a6 ψ χ =>
    intro w; rw [biCounterSat_imp]; rintro ⟨hψ, _, _, hnt | ⟨_, w', _, hnor⟩⟩
    · exact absurd (biCounterSat_topic_le (ψ.or χ)) hnt
    · rw [biCounterSat_or, not_or] at hnor; exact Or.inr ⟨hψ, w', Set.mem_univ _, hnor.1⟩
  | a7 _ χ =>
    intro w; rw [biCounterSat_imp]; rintro ⟨hor, himp⟩; rw [biCounterSat_neg_iu_iff] at hor himp ⊢
    by_cases hχ : biCounterSat w χ
    · refine Or.inr fun w' ↦ ?_
      have hor' := (hor.resolve_left fun hn ↦ hn (biCounterSat_or.mpr (Or.inr hχ))) w'
      have himp' := (himp.resolve_left fun hn ↦ hn (biCounterSat_imp.mpr fun _ ↦ hχ)) w'
      exact (biCounterSat_or.mp hor').elim (biCounterSat_imp.mp himp') id
    · exact Or.inl hχ
  | a8 _ => intro w; rw [biCounterSat_imp]; exact fun _ ↦ biCounterSat_neg_iu_bar w _
  | nec_iu _ ih =>
    intro w; rw [biCounterSat_imp]; exact fun _ ↦ biCounterSat_neg_iu_iff.mpr (Or.inr ih)
  | re_iu _ ih =>
    intro w; rw [biCounterSat_imp]; intro _
    rw [biCounterSat_iff, biCounterSat_neg_iu_iff, biCounterSat_neg_iu_iff]
    have he : ∀ u : Bool, biCounterSat u _ ↔ biCounterSat u _ := fun u ↦ biCounterSat_iff.mp (ih u)
    exact ⟨fun h ↦ h.elim (fun n ↦ Or.inl (n ∘ (he w).mpr))
        (fun a ↦ Or.inr fun u ↦ (he u).mp (a u)),
      fun h ↦ h.elim (fun n ↦ Or.inl (n ∘ (he w).mp))
        (fun a ↦ Or.inr fun u ↦ (he u).mpr (a u))⟩

/-- For any propositional variable `p : K`, the valid formula
$(\Box p \land \neg I^u \bar{p}) \to \neg I^u p$ is not provable in unrepaired `HIUProves`. -/
theorem not_hiuProves_box_iu (p : K) :
    ¬ HIUProves (((HIUFormula.var p).box.and (HIUFormula.var p).bar.iu.neg).imp
      (HIUFormula.var p).iu.neg) := by
  intro hprov
  have hfalse := biCounterSat_imp.mp (hiuProves_biCounterSat hprov false)
  have hbox : biCounterSat false (HIUFormula.var p).box := fun w' hw' ↦ by
    change false = w' at hw'; exact hw'.symm
  rcases biCounterSat_neg_iu_iff.mp
      (hfalse ⟨hbox, biCounterSat_neg_iu_bar false (HIUFormula.var p)⟩) with hnp | hall
  · exact hnp rfl
  · exact Bool.noConfusion (hall true)

/-- Unrepaired `HIUProves` is incomplete over any nonempty propositional variable carrier `K`:
there exists a valid `HIUFormula K` that is not `HIUProves`-derivable. -/
theorem hiu_incomplete [Nonempty K] : ∃ φ : HIUFormula K, φ.IsValid ∧ ¬ HIUProves φ :=
  let ⟨p⟩ := ‹Nonempty K›
  ⟨((HIUFormula.var p).box.and (HIUFormula.var p).bar.iu.neg).imp (HIUFormula.var p).iu.neg,
    hiu_box_iu_isValid (HIUFormula.var p), not_hiuProves_box_iu p⟩

end Incompleteness

section CanonicalCompleteness
variable {K : Type u}

/-- Lindenbaum's lemma for unrepaired `HIUProves`: every `HIUProves`-consistent set extends to a
maximal consistent set. -/
theorem hiuLindenbaum {Γ : Set (HIUFormula K)} (hΓ : Consistent hiuOps HIUProves Γ) :
    ∃ Δ : Set (HIUFormula K), Γ ⊆ Δ ∧ IsMaxConsistent hiuOps HIUProves Δ :=
  IsClassicalCalc.lindenbaum hΓ

/-- Lindenbaum's lemma for `HIURepairedProves`: every `HIURepairedProves`-consistent set extends to
a maximal consistent set. -/
theorem hiuRepairedLindenbaum {Γ : Set (HIUFormula K)}
    (hΓ : Consistent hiuOps HIURepairedProves Γ) :
    ∃ Δ : Set (HIUFormula K), Γ ⊆ Δ ∧ IsMaxConsistent hiuOps HIURepairedProves Δ :=
  IsClassicalCalc.lindenbaum hΓ

/-- Invariance of $\Gamma[\Box]$ across $\Box$-equivalent maximal consistent sets of `HIUProves`. -/
theorem hiuBoxEquiv_boxSet_eq {Γ Δ : Set (HIUFormula K)}
    (hΓ : IsMaxConsistent hiuOps HIUProves Γ) (hΔ : IsMaxConsistent hiuOps HIUProves Δ)
    (heq : BoxEquiv HIUFormula.box Γ Δ) : boxSet HIUFormula.box Γ = boxSet HIUFormula.box Δ :=
  hiuS5.boxSet_eq_of_boxEquiv hiuCalc hΓ hΔ heq

/-- Invariance of $\Gamma[\Box]$ across $\Box$-equivalent maximal consistent sets of
`HIURepairedProves`. -/
theorem hiuRepairedBoxEquiv_boxSet_eq {Γ Δ : Set (HIUFormula K)}
    (hΓ : IsMaxConsistent hiuOps HIURepairedProves Γ)
    (hΔ : IsMaxConsistent hiuOps HIURepairedProves Δ) (heq : BoxEquiv HIUFormula.box Γ Δ) :
    boxSet HIUFormula.box Γ = boxSet HIUFormula.box Δ :=
  hiuRepairedS5.boxSet_eq_of_boxEquiv hiuRepairedCalc hΓ hΔ heq

/-- Canonical $I^u$-projection $\Gamma[I^u] := \{\varphi \mid \forall \psi \in \Gamma,\
(\neg I^u \bar{\psi} \to \neg I^u(\varphi \lor \psi)) \in \Gamma\}$. -/
def hiuIuSet (Γ : Set (HIUFormula K)) : Set (HIUFormula K) :=
  {φ | ∀ ψ ∈ Γ, (ψ.bar.iu.neg.imp (φ.or ψ).iu.neg) ∈ Γ}
lemma hiuIuSet_def (Γ : Set (HIUFormula K)) :
    hiuIuSet Γ = {φ | ∀ ψ ∈ Γ, (ψ.bar.iu.neg.imp (φ.or ψ).iu.neg) ∈ Γ} := by rfl
@[simp, grind =] theorem mem_hiuIuSet_iff {Γ : Set (HIUFormula K)} {φ : HIUFormula K} :
    φ ∈ hiuIuSet Γ ↔ ∀ ψ ∈ Γ, (ψ.bar.iu.neg.imp (φ.or ψ).iu.neg) ∈ Γ := by rfl

/-- Canonical world carrier $W^C := \{\Gamma \in \mathcal{X}^C \mid \Gamma_0 \sim \Gamma\}$ of
`HIURepairedProves`-maximal consistent sets $\Box$-equivalent to `Γ₀`. -/
abbrev HIUCanonicalWorld (Γ₀ : Set (HIUFormula K)) : Type u :=
  {Γ : Set (HIUFormula K) //
    IsMaxConsistent hiuOps HIURepairedProves Γ ∧ BoxEquiv HIUFormula.box Γ₀ Γ}

/-- Canonical topic-sensitive model $\mathcal{M}^C = (W^C, R^C, v^C, \mathcal{T}^C)$ over `Γ₀`,
with $(Γ, Δ) ∈ R^C ↔ Γ[I^u] ⊆ Δ$, atomic valuation $v^C(p) = \{Γ \in W^C \mid p \in Γ\}$, and
two-set topic model over $\{p : K \mid \neg I^u \bar{p} \in \Gamma_0\}$. -/
noncomputable def hiuCanonicalModel (Γ₀ : Set (HIUFormula K)) :
    TopicSensitiveModel K (HIUCanonicalWorld Γ₀)
      (TwoSetTopic K {p : K | (HIUFormula.var p).bar.iu.neg ∈ Γ₀}) where
  rel := {pair | ∀ φ : HIUFormula K,
    (∀ ψ ∈ pair.1.1, (ψ.bar.iu.neg.imp (φ.or ψ).iu.neg) ∈ pair.1.1) → φ ∈ pair.2.1}
  val p := {Γ | HIUFormula.var p ∈ Γ.1}
  topic := TwoSetTopic.topicModel {p : K | (HIUFormula.var p).bar.iu.neg ∈ Γ₀}
lemma hiuCanonicalModel_def (Γ₀ : Set (HIUFormula K)) : hiuCanonicalModel Γ₀ =
    ⟨{pair | ∀ φ : HIUFormula K,
        (∀ ψ ∈ pair.1.1, (ψ.bar.iu.neg.imp (φ.or ψ).iu.neg) ∈ pair.1.1) → φ ∈ pair.2.1},
      fun p ↦ {Γ | HIUFormula.var p ∈ Γ.1},
      TwoSetTopic.topicModel {p : K | (HIUFormula.var p).bar.iu.neg ∈ Γ₀}⟩ := by rfl
@[simp, grind =] theorem mem_hiuCanonicalModel_rel_iff (Γ₀ : Set (HIUFormula K))
    (Γ Δ : HIUCanonicalWorld Γ₀) : (Γ, Δ) ∈ (hiuCanonicalModel Γ₀).rel ↔
      ∀ φ : HIUFormula K, (∀ ψ ∈ Γ.1, (ψ.bar.iu.neg.imp (φ.or ψ).iu.neg) ∈ Γ.1) → φ ∈ Δ.1 := by
  rfl
@[simp, grind =] theorem hiuCanonicalModel_val (Γ₀ : Set (HIUFormula K)) (p : K) :
    (hiuCanonicalModel Γ₀).val p = {Γ | HIUFormula.var p ∈ Γ.1} := by rfl
@[simp, grind =] theorem hiuCanonicalModel_topic (Γ₀ : Set (HIUFormula K)) :
    (hiuCanonicalModel Γ₀).topic =
      TwoSetTopic.topicModel {p : K | (HIUFormula.var p).bar.iu.neg ∈ Γ₀} := by rfl

/-- Canonical accessibility $(Γ, Δ) ∈ R^C$ coincides with inclusion $\Gamma[I^u] \subseteq \Delta$.
-/
theorem hiuCanonicalModel_rel_iff_hiuIuSet_subset (Γ₀ : Set (HIUFormula K))
    (Γ Δ : HIUCanonicalWorld Γ₀) :
    (Γ, Δ) ∈ (hiuCanonicalModel Γ₀).rel ↔ hiuIuSet Γ.1 ⊆ Δ.1 := by rfl

/-- When `Γ₀` is maximal consistent, the ungrasped topic carrier in `hiuCanonicalModel Γ₀` equals
$\{p : K \mid I^u \bar{p} \in \Gamma_0\}$. -/
theorem hiuCanonical_ungrasped_carrier_eq {Γ₀ : Set (HIUFormula K)}
    (hΓ₀ : IsMaxConsistent hiuOps HIURepairedProves Γ₀) :
    (TwoSetTopic.ungrasped {p : K | (HIUFormula.var p).bar.iu.neg ∈ Γ₀}).carrier =
      {p : K | (HIUFormula.var p).bar.iu ∈ Γ₀} := by
  ext p; change (HIUFormula.var p).bar.iu.neg ∉ Γ₀ ↔ (HIUFormula.var p).bar.iu ∈ Γ₀
  rw [show (HIUFormula.var p).bar.iu.neg = hiuOps.neg (HIUFormula.var p).bar.iu from rfl,
    hiuRepairedCalc.mem_neg_iff hΓ₀]; exact not_not

private lemma mcs_neg_iu_bar_iff_forall_varSet {proves : HIUFormula K → Prop}
    (hC : IsClassicalCalc hiuOps proves) (hlift : ∀ {ψ : HIUFormula K}, HIUProves ψ → proves ψ)
    {Γ : Set (HIUFormula K)} (hΓ : IsMaxConsistent hiuOps proves Γ) (φ : HIUFormula K) :
    φ.bar.iu.neg ∈ Γ ↔ ∀ p ∈ φ.varSet, (HIUFormula.var p).bar.iu.neg ∈ Γ := by
  refine ⟨fun hbar p hp ↦ hC.mem_of_imp_mem hΓ (hlift (HIUProves.a8
      (by rw [HIUFormula.varSet_var]; exact Set.singleton_subset_iff.mpr hp))) hbar, fun hall ↦ ?_⟩
  rw [HIUFormula.bar_def]
  suffices ∀ (l : List K) (hl : l ≠ []), (∀ p ∈ l, (HIUFormula.var p).bar.iu.neg ∈ Γ) →
      (HIUFormula.nonemptyConjMap HIUFormula.emVar l hl).iu.neg ∈ Γ from
    this φ.varList φ.varList_ne_nil fun p hp ↦ hall p (HIUFormula.mem_varSet_iff.mpr hp)
  intro l hl hmem; induction l with
  | nil => exact absurd rfl hl
  | cons a tl ih => cases tl with
    | nil =>
      rw [HIUFormula.nonemptyConjMap_singleton, HIUFormula.emVar_eq_bar_var]
      exact hmem a (by simp)
    | cons b tl' =>
      rw [HIUFormula.nonemptyConjMap_cons_cons]
      have ha : (HIUFormula.emVar a).iu.neg ∈ Γ := by
        rw [HIUFormula.emVar_eq_bar_var]; exact hmem a (by simp)
      exact hC.mem_of_imp_mem hΓ
        (hlift (HIUProves.a3 (HIUFormula.emVar a)
          (HIUFormula.nonemptyConjMap HIUFormula.emVar (b :: tl') (List.cons_ne_nil b tl'))))
        ((hC.mem_and_iff hΓ _ _).mpr ⟨ha, ih _ fun p hp ↦ hmem p (by simp [hp])⟩)

/-- Syntactic variable-wise characterization of grasped formulas in any `HIUProves`-maximal
consistent set: $\neg I^u \bar{\varphi} \in \Gamma$ iff $\neg I^u \bar{p} \in \Gamma$ for every
$p \in \mathrm{Var}(\varphi)$. -/
theorem hiu_neg_iu_bar_iff_forall_varSet {Γ : Set (HIUFormula K)}
    (hΓ : IsMaxConsistent hiuOps HIUProves Γ) (φ : HIUFormula K) :
    φ.bar.iu.neg ∈ Γ ↔ ∀ p ∈ φ.varSet, (HIUFormula.var p).bar.iu.neg ∈ Γ :=
  mcs_neg_iu_bar_iff_forall_varSet hiuCalc id hΓ φ

/-- Syntactic variable-wise characterization of grasped formulas in any `HIURepairedProves`-maximal
consistent set: $\neg I^u \bar{\varphi} \in \Gamma$ iff $\neg I^u \bar{p} \in \Gamma$ for every
$p \in \mathrm{Var}(\varphi)$. -/
theorem hiuRepaired_neg_iu_bar_iff_forall_varSet {Γ : Set (HIUFormula K)}
    (hΓ : IsMaxConsistent hiuOps HIURepairedProves Γ) (φ : HIUFormula K) :
    φ.bar.iu.neg ∈ Γ ↔ ∀ p ∈ φ.varSet, (HIUFormula.var p).bar.iu.neg ∈ Γ :=
  mcs_neg_iu_bar_iff_forall_varSet hiuRepairedCalc HIUProves.toRepaired hΓ φ

/-- Canonical topic grasping characterization in `hiuCanonicalModel Γ₀`: for any canonical world
`Γ : HIUCanonicalWorld Γ₀` and formula `φ`, $\neg I^u \bar{\varphi} \in \Gamma$ iff
$t^C(\varphi) \le \mathfrak{K}^C$. -/
theorem hiuCanonical_neg_iu_bar_iff_topic_le {Γ₀ : Set (HIUFormula K)}
    (hΓ₀ : IsMaxConsistent hiuOps HIURepairedProves Γ₀) (Γ : HIUCanonicalWorld Γ₀)
    (φ : HIUFormula K) :
    φ.bar.iu.neg ∈ Γ.1 ↔
      φ.topic (hiuCanonicalModel Γ₀).topic.topicAssign ≤ (hiuCanonicalModel Γ₀).topic.grasped := by
  rw [hiuRepaired_neg_iu_bar_iff_forall_varSet Γ.2.1 φ, HIUFormula.topic_le_iff_forall_varSet]
  refine forall₂_congr fun p _ ↦ ?_
  rw [hiuCanonicalModel_topic, TwoSetTopic.topicModel_topicAssign_le_grasped_iff]
  exact ⟨fun hm ↦ hiuRepairedS5.boxEquiv_symm hiuRepairedCalc hΓ₀ Γ.2.1 Γ.2.2
      (hiuRepairedCalc.mem_of_imp_mem Γ.2.1 (HIURepairedProves.a4 (HIUFormula.var p)) hm),
    fun hm₀ ↦ Γ.2.2
      (hiuRepairedCalc.mem_of_imp_mem hΓ₀ (HIURepairedProves.a4 (HIUFormula.var p)) hm₀)⟩

private lemma finConj_get_eq_conjNonempty (χ₀ : HIUFormula K) (xs : List (HIUFormula K)) :
    HIUFormula.finConj (fun j : Fin (xs.length + 1) ↦ (χ₀ :: xs).get j) =
      conjNonempty HIUFormula.and χ₀ xs := by
  induction xs generalizing χ₀ with
  | nil => rw [HIUFormula.finConj_zero, conjNonempty_nil]; rfl
  | cons y _ ih => rw [HIUFormula.finConj_succ, conjNonempty_cons]; exact congrArg (χ₀.and ·) (ih y)

private lemma mem_finConj_of_forall {Γ : Set (HIUFormula K)}
    (hΓ : IsMaxConsistent hiuOps HIURepairedProves Γ) {k : ℕ}
    {f : Fin (k + 1) → HIUFormula K} (hf : ∀ j : Fin (k + 1), f j ∈ Γ) :
    HIUFormula.finConj f ∈ Γ := by
  induction k with
  | zero => rw [HIUFormula.finConj_zero]; exact hf 0
  | succ _ ih =>
    rw [HIUFormula.finConj_succ]
    exact (hiuRepairedCalc.mem_and_iff hΓ _ _).mpr ⟨hf 0, ih fun i ↦ hf i.succ⟩

private lemma hiuRepaired_consistent_succ {Γ : Set (HIUFormula K)}
    (hΓ : IsMaxConsistent hiuOps HIURepairedProves Γ) {ψ : HIUFormula K}
    (hψ_iu : ψ.iu ∈ Γ) (hψ_bar : ψ.bar.iu.neg ∈ Γ) :
    ψ ∈ Γ ∧ Consistent hiuOps HIURepairedProves
      (insert ψ.neg (boxSet HIUFormula.box Γ ∪ hiuIuSet Γ)) := by
  have hψ : ψ ∈ Γ := hiuRepairedCalc.mem_of_imp_mem hΓ (HIURepairedProves.a1 ψ)
    ((hiuRepairedCalc.mem_and_iff hΓ _ _).mpr ⟨hψ_iu, hψ_bar⟩)
  refine ⟨hψ, ?_⟩; by_contra hinc
  have hn_iu : ψ.iu.neg ∉ Γ := fun hm ↦ (hiuRepairedCalc.mem_neg_iff hΓ ψ.iu).mp hm hψ_iu
  obtain ⟨l, hl, hbox_nn⟩ :=
    hiuRepairedS5.box_imp_of_not_consistent_insert_union hiuRepairedCalc hΓ hinc
  have hnn_imp : HIURepairedProves
      ((chainImp HIUFormula.imp l ψ.neg.neg).imp (chainImp HIUFormula.imp l ψ)) :=
    hiuRepairedCalc.cpl fun ν ↦ by
      rw [← hiuOps_imp, hiuRepairedCalc.evalBool_imp_eq_true_iff]
      have h1 := hiuRepairedCalc.evalBool_chainImp ν l ψ.neg.neg
      have h2 := hiuRepairedCalc.evalBool_chainImp ν l ψ
      simp only [hiuOps_imp, hiuOps_evalBool] at h1 h2 ⊢
      rw [h1, h2]; intro hch hall; have hnn := hch hall
      simp only [HIUFormula.evalBool_neg] at hnn; cases hψv : ψ.evalBool ν <;> simp_all
  have hbox : (chainImp HIUFormula.imp l ψ).box ∈ Γ :=
    hiuRepairedS5.box_mp_mem hiuRepairedCalc hΓ hnn_imp hbox_nn
  cases l with
  | nil =>
    rw [chainImp_nil] at hbox
    exact hn_iu (hiuRepairedCalc.mem_of_imp_mem hΓ (HIURepairedProves.box_iu ψ)
      ((hiuRepairedCalc.mem_and_iff hΓ _ _).mpr ⟨hbox, hψ_bar⟩))
  | cons χ₀ xs =>
    let φ_vec : Fin (xs.length + 1) → HIUFormula K := fun j ↦ (χ₀ :: xs).get j
    let Φ := HIUFormula.finConj φ_vec
    have h_or : ∀ j : Fin (xs.length + 1), ((φ_vec j).or ψ).iu.neg ∈ Γ := fun j ↦
      (hiuRepairedCalc.mem_imp_iff hΓ _ _).mp
        (hl (φ_vec j) (List.get_mem (χ₀ :: xs) j) ψ hψ) hψ_bar
    have h_imp_bar : (Φ.imp ψ).bar.iu.neg ∈ Γ := by
      rw [hiuRepaired_neg_iu_bar_iff_forall_varSet hΓ]; intro p hp
      rcases (HIUFormula.varSet_imp Φ ψ ▸ hp) with hpΦ | hpψ
      · rw [varSet_finConj, Set.mem_iUnion] at hpΦ; obtain ⟨j, hj⟩ := hpΦ
        have hj_bar : ((φ_vec j).or ψ).bar.iu.neg ∈ Γ := hiuRepairedCalc.mem_of_imp_mem hΓ
          (hiu_neg_iu_imp_neg_iu_bar ((φ_vec j).or ψ)).toRepaired (h_or j)
        exact (hiuRepaired_neg_iu_bar_iff_forall_varSet hΓ _).mp hj_bar p
          (HIUFormula.varSet_or (φ_vec j) ψ ▸ Or.inl hj)
      · exact (hiuRepaired_neg_iu_bar_iff_forall_varSet hΓ ψ).mp hψ_bar p hpψ
    have hchain_to_Φ : HIURepairedProves
        ((chainImp HIUFormula.imp (χ₀ :: xs) ψ).imp (Φ.imp ψ)) := by
      rw [show Φ = conjNonempty HIUFormula.and χ₀ xs from finConj_get_eq_conjNonempty χ₀ xs]
      exact hiuRepairedCalc.cpl fun ν ↦ by
        rw [← hiuOps_imp, hiuRepairedCalc.evalBool_imp_eq_true_iff,
          hiuRepairedCalc.evalBool_imp_eq_true_iff]
        have hc1 := hiuRepairedCalc.evalBool_chainImp ν (χ₀ :: xs) ψ
        have hc2 := hiuRepairedCalc.evalBool_conjNonempty ν χ₀ xs
        simp only [hiuOps_imp, hiuOps_and, hiuOps_evalBool] at hc1 hc2 ⊢
        rw [hc1, hc2]; rintro hch ⟨h0, hxs⟩
        exact hch fun y hy ↦ (List.mem_cons.mp hy).elim (fun e ↦ e ▸ h0) (hxs y)
    have h_imp_iu : (Φ.imp ψ).iu.neg ∈ Γ :=
      hiuRepairedCalc.mem_of_imp_mem hΓ (HIURepairedProves.box_iu (Φ.imp ψ))
        ((hiuRepairedCalc.mem_and_iff hΓ _ _).mpr
          ⟨hiuRepairedS5.box_mp_mem hiuRepairedCalc hΓ hchain_to_Φ hbox, h_imp_bar⟩)
    exact hn_iu (hiuRepairedCalc.mem_of_imp_mem hΓ (HIURepairedProves.genA7 φ_vec ψ)
      ((hiuRepairedCalc.mem_and_iff hΓ _ _).mpr ⟨mem_finConj_of_forall hΓ h_or, h_imp_iu⟩))

/-- Truth Lemma for the repaired canonical topic-sensitive model `hiuCanonicalModel Γ₀`: for every
formula `φ : HIUFormula K` and canonical world `Γ : HIUCanonicalWorld Γ₀`,
`(hiuCanonicalModel Γ₀, Γ) ⊨ φ ↔ φ ∈ Γ`. -/
theorem hiuCanonical_truth_lemma {Γ₀ : Set (HIUFormula K)}
    (hΓ₀ : IsMaxConsistent hiuOps HIURepairedProves Γ₀)
    (φ : HIUFormula K) (Γ : HIUCanonicalWorld Γ₀) :
    φ.Satisfies (hiuCanonicalModel Γ₀) Γ ↔ φ ∈ Γ.1 := by
  induction φ generalizing Γ with
  | var p => rw [HIUFormula.satisfies_var, hiuCanonicalModel_val]; rfl
  | neg ψ ih => rw [HIUFormula.satisfies_neg, ih]; exact (hiuRepairedCalc.mem_neg_iff Γ.2.1 ψ).symm
  | and ψ χ ih₁ ih₂ =>
    rw [HIUFormula.satisfies_and, ih₁, ih₂]; exact (hiuRepairedCalc.mem_and_iff Γ.2.1 ψ χ).symm
  | box ψ ih =>
    simp only [HIUFormula.satisfies_box, ih]
    refine ⟨fun hall ↦ ?_, fun hbox Δ ↦ (hiuRepairedS5.boxEquiv_trans hiuRepairedCalc Γ.2.1 hΓ₀
      (hiuRepairedS5.boxEquiv_symm hiuRepairedCalc hΓ₀ Γ.2.1 Γ.2.2) Δ.2.2) hbox⟩
    by_contra hnbox
    obtain ⟨Δ, hΔ, heq, hnψ⟩ :=
      hiuRepairedS5.exists_mcs_boxEquiv_neg_of_not_mem_box hiuRepairedCalc Γ.2.1 hnbox
    exact hnψ (hall ⟨Δ, hΔ, hiuRepairedS5.boxEquiv_trans hiuRepairedCalc hΓ₀ Γ.2.1 Γ.2.2 heq⟩)
  | iu ψ ih =>
    rw [HIUFormula.satisfies_iu]; constructor
    · intro hsat
      by_cases htop :
          ψ.topic (hiuCanonicalModel Γ₀).topic.topicAssign ≤ (hiuCanonicalModel Γ₀).topic.grasped
      · obtain ⟨hψ_sat, Δ, hrel, hnψ_sat⟩ := hsat.resolve_left (not_not.mpr htop)
        have hnot_all : ¬ ∀ χ ∈ Γ.1, (χ.bar.iu.neg.imp (ψ.or χ).iu.neg) ∈ Γ.1 :=
          fun hall ↦ hnψ_sat ((ih Δ).mpr (hrel ψ hall))
        push Not at hnot_all; obtain ⟨χ, _, hnin⟩ := hnot_all
        have hnin' : ¬ (χ.bar.iu.neg ∈ Γ.1 → (ψ.or χ).iu.neg ∈ Γ.1) :=
          (hiuRepairedCalc.mem_imp_iff Γ.2.1 _ _).not.mp hnin
        push Not at hnin'; obtain ⟨hχ_bar, hnot_or⟩ := hnin'
        have hor_iu : (ψ.or χ).iu ∈ Γ.1 := by
          by_contra hnout; exact hnot_or ((hiuRepairedCalc.mem_neg_iff Γ.2.1 (ψ.or χ).iu).mpr hnout)
        have ha6_ant : (ψ.and (ψ.bar.iu.neg.and (χ.bar.iu.neg.and (ψ.or χ).iu))) ∈ Γ.1 :=
          (hiuRepairedCalc.mem_and_iff Γ.2.1 _ _).mpr ⟨(ih Γ).mp hψ_sat,
            (hiuRepairedCalc.mem_and_iff Γ.2.1 _ _).mpr
              ⟨(hiuCanonical_neg_iu_bar_iff_topic_le hΓ₀ Γ ψ).mpr htop,
                (hiuRepairedCalc.mem_and_iff Γ.2.1 _ _).mpr ⟨hχ_bar, hor_iu⟩⟩⟩
        exact hiuRepairedCalc.mem_of_imp_mem Γ.2.1 (HIURepairedProves.a6 ψ χ) ha6_ant
      · have hn_bar := (hiuCanonical_neg_iu_bar_iff_topic_le hΓ₀ Γ ψ).not.mpr htop
        have h_bar_iu : ψ.bar.iu ∈ Γ.1 := by
          by_contra hnout; exact hn_bar ((hiuRepairedCalc.mem_neg_iff Γ.2.1 ψ.bar.iu).mpr hnout)
        exact hiuRepairedCalc.mem_of_imp_mem Γ.2.1 (HIURepairedProves.a5 ψ) h_bar_iu
    · intro hψ_iu
      by_cases htop :
          ψ.topic (hiuCanonicalModel Γ₀).topic.topicAssign ≤ (hiuCanonicalModel Γ₀).topic.grasped
      · obtain ⟨hψ_mem, hcons⟩ := hiuRepaired_consistent_succ Γ.2.1 hψ_iu
          ((hiuCanonical_neg_iu_bar_iff_topic_le hΓ₀ Γ ψ).mpr htop)
        obtain ⟨Δ, hsub, hΔ⟩ := hiuRepairedLindenbaum hcons
        let Δ_w : HIUCanonicalWorld Γ₀ := ⟨Δ, hΔ, hiuRepairedS5.boxEquiv_trans hiuRepairedCalc
          hΓ₀ Γ.2.1 Γ.2.2 fun θ hθ ↦ hsub (Set.mem_insert_of_mem _ (Or.inl hθ))⟩
        refine Or.inr ⟨(ih Γ).mpr hψ_mem, Δ_w,
          fun θ hθ ↦ hsub (Set.mem_insert_of_mem _ (Or.inr hθ)), ?_⟩
        rw [ih Δ_w]; exact (hiuRepairedCalc.mem_neg_iff hΔ ψ).mp (hsub (Set.mem_insert _ _))
      · exact Or.inl htop

/-- Completeness of `HIURepairedProves`: every valid `HIUFormula K` across all nonempty
topic-sensitive models is provable in `HIURepairedProves`. -/
theorem hiuRepairedProves_of_isValid {φ : HIUFormula K} (h : φ.IsValid) :
    HIURepairedProves φ := by
  by_contra hnot
  obtain ⟨Γ₀, hsub₀, hΓ₀⟩ :=
    hiuRepairedLindenbaum (hiuRepairedCalc.consistent_singleton_neg_of_not_proves hnot)
  let w₀ : HIUCanonicalWorld Γ₀ := ⟨Γ₀, hΓ₀, hiuRepairedS5.boxEquiv_refl hiuRepairedCalc hΓ₀⟩
  have hne : Nonempty (HIUCanonicalWorld Γ₀) := ⟨w₀⟩
  let hv := HIUFormula.isValid_iff.mp h
  have hsat : φ.Satisfies (hiuCanonicalModel Γ₀) w₀ :=
    HIUFormula.validInModel_iff.mp (@hv (HIUCanonicalWorld Γ₀) hne _ _ (hiuCanonicalModel Γ₀)) w₀
  exact (hiuRepairedCalc.mem_neg_iff hΓ₀ φ).mp (hsub₀ (Set.mem_singleton _))
    ((hiuCanonical_truth_lemma hΓ₀ φ w₀).mp hsat)

/-- Soundness and completeness of `HIURepairedProves`: `HIURepairedProves φ ↔ φ.IsValid`. -/
theorem hiuRepairedProves_iff_isValid {φ : HIUFormula K} :
    HIURepairedProves φ ↔ φ.IsValid :=
  ⟨HIURepairedProves.isValid, hiuRepairedProves_of_isValid⟩

end CanonicalCompleteness

end Papers.arxiv_2603_09569
