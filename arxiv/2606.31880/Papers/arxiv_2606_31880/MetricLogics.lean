module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Harding and Ilya Shapirovsky, "On Modal Logics of Connectedness in Metric Spaces",
arXiv:2606.31880, https://arxiv.org/abs/2606.31880, EPTCS 447 (2026), pp. 484-499,
doi:10.4204/EPTCS.447.27. Original paper copyright (c) 2026 John Harding and Ilya Shapirovsky,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2606_31880.Syntax
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Metric-Topological Modal Logics, Connectedness Correspondence, and Soundness (`arXiv:2606.31880`)

Languages, axiom systems, metric and topological-metric semantics, connectedness modal
correspondence, soundness theorems, and the combined $cp$-morphism/$p$-morphism invariance lemma
from John Harding and Ilya Shapirovsky, *On Modal Logics of Connectedness in Metric Spaces*
(`arXiv:2606.31880`):

- Metric and topological-metric languages (`AMod`, `ADiaMod`, `AMod.toADiaMod`), axioms and
  logics (`MetrAx`, `MetrLogic`, `MetrDiaAx`, `MetrDiaLogic`, `S4UC1Ax`, `S4UC1Logic`), and
  connectedness formulas (`conGeneral`, `conSymm`, `conTop`, `ACon`, `ADiaCon`).
- Metric frames (`metricRel`, `metricAFrame`), topological-metric satisfaction
  (`TopMetricSatisfies`, `TopMetricValidOnSpace`), graph and metric connectedness
  (`FrameConnected`, `MetricAConnected`), and modal correspondence for connectedness.
- Soundness of `MetrLogic`, `MetrLogic + Con_a`, `MetrDiaLogic`, and `S4UC1Logic`, together with
  `topMetricSatisfies_iff_of_cpMorphism_pMorphism`.

## Main declarations

- `AMod`, `ADiaMod`, `AMod.toADiaMod`, `p0`, `MetrAx`, `MetrLogic`, `MetrDiaAx`, `MetrDiaLogic`,
  `conGeneral`, `conSymm`, `conTop`, `ACon`, `ADiaCon`, `S4UC1Ax`, `S4UC1Logic`.
- `metricRel`, `metricAFrame`, `TopMetricSatisfies`, `TopMetricValidOnSpace`, `FrameConnected`,
  `MetricAConnected`.
- `frameConnected_iff_validOnFrame_conGeneral`, `frameConnected_iff_validOnFrame_conSymm`,
  `frameConnected_iff_validOnFrame_conTop`, `connectedSpace_iff_topMetricValid_conTop`.
- `metrLogic_sound_metricSpace`, `metrLogic_add_con_sound`, `metrDiaLogic_sound_topMetricSpace`,
  `s4uc1Logic_sound_connectedMetricSpace`, `topMetricSatisfies_iff_of_cpMorphism_pMorphism`.

## Source correspondence

- `sections/1-Introduction.tex`: `\label{eq:intro-conn}` (`conTop`).
- `sections/2-AxAndMod.tex`:
  `\label{def:metr-axioms}` (`AMod`, `ADiaMod`, `MetrAx`, `MetrLogic`, `MetrDiaAx`,
  `MetrDiaLogic`); `\label{def:MetricFrame}` (`metricRel`, `metricAFrame`, `TopMetricSatisfies`,
  `TopMetricValidOnSpace`); `\label{eq:conn-general}` (`conGeneral`,
  `frameConnected_iff_validOnFrame_conGeneral`), `conSymm`
  (`frameConnected_iff_validOnFrame_conSymm`, `ACon`), `\label{eq:conn-top}` (`conTop`, `ADiaCon`,
  `frameConnected_iff_validOnFrame_conTop`, `connectedSpace_iff_topMetricValid_conTop`).
- `sections/4-5-MetrComp.tex`:
  `\label{sec:top-conn}` (`S4UC1Ax`, `S4UC1Logic`), `\label{sub:cp}`
  (`topMetricSatisfies_iff_of_cpMorphism_pMorphism`).

## Formalization Notes

None.
-/

@[expose] public section

namespace MetricModalLogic

section MetricModalLanguage

/-- Modality index type for metric logics without topological closure. -/
inductive AMod (A : Set ℝ) : Type where
  /-- Universal modality $\exists$. -/
  | univ : AMod A
  /-- Distance modality $\Diamond_r$ for $r \in A$. -/
  | dist (r : A) : AMod A

/-- Modality index type for metric-topological logics with universal, closure, and distance
modalities. -/
inductive ADiaMod (A : Set ℝ) : Type where
  /-- Universal modality $\exists$. -/
  | univ : ADiaMod A
  /-- Topological closure modality $\Diamond$. -/
  | closure : ADiaMod A
  /-- Distance modality $\Diamond_r$ for $r \in A$. -/
  | dist (r : A) : ADiaMod A

/-- Canonical embedding of `AMod A` into `ADiaMod A`. -/
def AMod.toADiaMod {A : Set ℝ} : AMod A → ADiaMod A
  | .univ => .univ | .dist r => .dist r
lemma AMod.toADiaMod_def {A : Set ℝ} (i : AMod A) :
    i.toADiaMod = match i with | .univ => .univ | .dist r => .dist r := by cases i <;> rfl
@[simp, grind =] theorem AMod.toADiaMod_univ (A : Set ℝ) :
    (AMod.univ : AMod A).toADiaMod = .univ := rfl
@[simp, grind =] theorem AMod.toADiaMod_dist (A : Set ℝ) (r : A) :
    (AMod.dist r : AMod A).toADiaMod = .dist r := rfl

/-- The embedding `AMod.toADiaMod` is injective. -/
theorem AMod.toADiaMod_injective (A : Set ℝ) :
    Function.Injective (AMod.toADiaMod (A := A)) := by
  intro i j h; cases i <;> cases j <;> simp_all

/-- Distinguished propositional variable $p_0$ used in single-variable axiom schemas. -/
def p0 {ι : Type*} : PolyFormula ι ℕ := .var 0
lemma p0_def {ι : Type*} : (p0 : PolyFormula ι ℕ) = .var 0 := rfl

/-- Axioms of the metric $A$-logic $\mathrm{Metr}(A)$ in language `AMod A`. -/
def MetrAx (A : Set ℝ) : Set (PolyFormula (AMod A) ℕ) :=
  {p0.imp (.box .univ (.dia .univ p0)), p0.imp (.dia .univ p0),
   PolyFormula.imp (.dia .univ (.dia .univ p0)) (.dia .univ p0)} ∪
  {φ | ∃ r : A,
    φ = PolyFormula.imp (.dia (.dist r) p0) (.dia .univ p0) ∨
    φ = p0.imp (.box (.dist r) (.dia (.dist r) p0)) ∨
    ∃ l : List A, (l.map Subtype.val).sum ≤ r.val ∧
      φ = (PolyFormula.diaList (l.map AMod.dist) p0).imp (.dia (.dist r) p0)}

lemma metrAx_def (A : Set ℝ) :
    MetrAx A =
      {p0.imp (.box .univ (.dia .univ p0)), p0.imp (.dia .univ p0),
       PolyFormula.imp (.dia .univ (.dia .univ p0)) (.dia .univ p0)} ∪
      {φ | ∃ r : A,
        φ = PolyFormula.imp (.dia (.dist r) p0) (.dia .univ p0) ∨
        φ = p0.imp (.box (.dist r) (.dia (.dist r) p0)) ∨
        ∃ l : List A, (l.map Subtype.val).sum ≤ r.val ∧
          φ = (PolyFormula.diaList (l.map AMod.dist) p0).imp (.dia (.dist r) p0)} := rfl

/-- Normal $A$-logic $\mathrm{Metr}(A)$ generated by `MetrAx A`. -/
def MetrLogic (A : Set ℝ) : Set (PolyFormula (AMod A) ℕ) := NormalLogicGen (MetrAx A)
lemma metrLogic_def (A : Set ℝ) : MetrLogic A = NormalLogicGen (MetrAx A) := rfl

/-- Axioms of the metric-topological $(A, \Diamond)$-logic $\mathrm{Metr}(A, \Diamond)$. -/
def MetrDiaAx (A : Set ℝ) : Set (PolyFormula (ADiaMod A) ℕ) :=
  (MetrAx A).image (PolyFormula.mapMod AMod.toADiaMod) ∪
  {p0.imp (.dia .closure p0),
   PolyFormula.imp (.dia .closure (.dia .closure p0)) (.dia .closure p0),
   PolyFormula.imp (.dia .closure p0) (.dia .univ p0)} ∪
  {φ | ∃ r : A, φ = PolyFormula.imp (.dia (.dist r) (.dia .closure p0)) (.dia (.dist r) p0)}

lemma metrDiaAx_def (A : Set ℝ) :
    MetrDiaAx A =
      (MetrAx A).image (PolyFormula.mapMod AMod.toADiaMod) ∪
      {p0.imp (.dia .closure p0),
       PolyFormula.imp (.dia .closure (.dia .closure p0)) (.dia .closure p0),
       PolyFormula.imp (.dia .closure p0) (.dia .univ p0)} ∪
      {φ | ∃ r : A, φ = PolyFormula.imp (.dia (.dist r) (.dia .closure p0)) (.dia (.dist r) p0)} :=
  rfl

/-- Normal $(A, \Diamond)$-logic $\mathrm{Metr}(A, \Diamond)$ generated by `MetrDiaAx A`. -/
def MetrDiaLogic (A : Set ℝ) : Set (PolyFormula (ADiaMod A) ℕ) := NormalLogicGen (MetrDiaAx A)
lemma metrDiaLogic_def (A : Set ℝ) : MetrDiaLogic A = NormalLogicGen (MetrDiaAx A) := rfl

/-- Embedding of `MetrLogic A` into `MetrDiaLogic A` along `AMod.toADiaMod`. -/
theorem mapMod_mem_metrDiaLogic {A : Set ℝ} {φ : PolyFormula (AMod A) ℕ}
    (h : φ ∈ MetrLogic A) : φ.mapMod AMod.toADiaMod ∈ MetrDiaLogic A :=
  derives_mapMod (fun _ hψ ↦ Or.inl (Or.inl hψ)) h

/-- General frame-connectedness formula $(\exists p_0 \land \exists \neg p_0) \to
\exists ((p_0 \land \Diamond_a \neg p_0) \lor (\neg p_0 \land \Diamond_a p_0))$. -/
def conGeneral {ι : Type*} (u a : ι) : PolyFormula ι ℕ :=
  PolyFormula.imp ((PolyFormula.dia u p0).and (.dia u p0.neg))
    (.dia u ((p0.and (.dia a p0.neg)).or (p0.neg.and (.dia a p0))))
lemma conGeneral_def {ι : Type*} (u a : ι) :
    conGeneral u a = PolyFormula.imp ((PolyFormula.dia u p0).and (.dia u p0.neg))
      (.dia u ((p0.and (.dia a p0.neg)).or (p0.neg.and (.dia a p0)))) := rfl

/-- Symmetric-relation connectedness formula $(\exists p_0 \land \exists \neg p_0) \to
\exists (p_0 \land \Diamond_a \neg p_0)$. -/
def conSymm {ι : Type*} (u a : ι) : PolyFormula ι ℕ :=
  PolyFormula.imp ((PolyFormula.dia u p0).and (.dia u p0.neg)) (.dia u (p0.and (.dia a p0.neg)))
lemma conSymm_def {ι : Type*} (u a : ι) :
    conSymm u a = PolyFormula.imp ((PolyFormula.dia u p0).and (.dia u p0.neg))
      (.dia u (p0.and (.dia a p0.neg))) := rfl

/-- Reflexive/topological connectedness formula $(\exists p_0 \land \exists \neg p_0) \to
\exists (\Diamond_a p_0 \land \Diamond_a \neg p_0)$. -/
def conTop {ι : Type*} (u a : ι) : PolyFormula ι ℕ :=
  PolyFormula.imp ((PolyFormula.dia u p0).and (.dia u p0.neg))
    (.dia u ((PolyFormula.dia a p0).and (.dia a p0.neg)))
lemma conTop_def {ι : Type*} (u a : ι) :
    conTop u a = PolyFormula.imp ((PolyFormula.dia u p0).and (.dia u p0.neg))
      (.dia u ((PolyFormula.dia a p0).and (.dia a p0.neg))) := rfl

/-- Connectedness axiom $\mathrm{Con}_a$ in the language `AMod A` for distance $a \in A$. -/
def ACon (A : Set ℝ) (a : A) : PolyFormula (AMod A) ℕ := conSymm .univ (.dist a)
lemma ACon_def (A : Set ℝ) (a : A) : ACon A a = conSymm .univ (.dist a) := rfl

/-- Connectedness formula $\mathrm{Con}_a$ in `ADiaMod A`. -/
def ADiaCon (A : Set ℝ) : ADiaMod A → PolyFormula (ADiaMod A) ℕ
  | .univ => conSymm .univ .univ | .closure => conTop .univ .closure
  | .dist r => conSymm .univ (.dist r)
lemma ADiaCon_def (A : Set ℝ) (a : ADiaMod A) :
    ADiaCon A a = match a with
      | .univ => conSymm .univ .univ | .closure => conTop .univ .closure
      | .dist r => conSymm .univ (.dist r) := by cases a <;> rfl
@[simp, grind =] theorem ADiaCon_univ (A : Set ℝ) :
    ADiaCon A .univ = conSymm .univ .univ := rfl
@[simp, grind =] theorem ADiaCon_closure (A : Set ℝ) :
    ADiaCon A .closure = conTop .univ .closure := rfl
@[simp, grind =] theorem ADiaCon_dist (A : Set ℝ) (r : A) :
    ADiaCon A (.dist r) = conSymm .univ (.dist r) := rfl

/-- Axiom set of the single-distance connected-metric-space logic $\mathrm{S4UC}_{<1}$. -/
def S4UC1Ax : Set (PolyFormula (ADiaMod {(1 : ℝ)}) ℕ) :=
  MetrDiaAx {(1 : ℝ)} ∪ {conTop .univ .closure}
lemma s4UC1Ax_def : S4UC1Ax = MetrDiaAx {(1 : ℝ)} ∪ {conTop .univ .closure} := rfl

/-- The logic $\mathrm{S4UC}_{<1} = \mathrm{Metr}(\{1\}, \Diamond) + \mathrm{Con}_\Diamond$. -/
def S4UC1Logic : Set (PolyFormula (ADiaMod {(1 : ℝ)}) ℕ) := NormalLogicGen S4UC1Ax
lemma s4UC1Logic_def : S4UC1Logic = NormalLogicGen S4UC1Ax := rfl

end MetricModalLanguage

section MetricAndTopologicalSemantics

variable {P : Type*}

/-- Distance-$r$ accessibility relation $D_r = \{(x, y) \mid d(x, y) < r\}$ on a metric space. -/
def metricRel (X : Type*) [MetricSpace X] (r : ℝ) : X → X → Prop := fun x y ↦ dist x y < r
lemma metricRel_def (X : Type*) [MetricSpace X] (r : ℝ) :
    metricRel X r = fun x y ↦ dist x y < r := rfl
@[simp, grind =] theorem metricRel_iff {X : Type*} [MetricSpace X] {r : ℝ} {x y : X} :
    metricRel X r x y ↔ dist x y < r := Iff.rfl

/-- The metric $A$-frame $(X, (D_r)_{r \in A}, X \times X)$ associated to a metric space `X`. -/
def metricAFrame (X : Type*) [MetricSpace X] (A : Set ℝ) : AMod A → X → X → Prop
  | .univ => fun _ _ ↦ True | .dist r => metricRel X r.val
lemma metricAFrame_def (X : Type*) [MetricSpace X] (A : Set ℝ) (i : AMod A) :
    metricAFrame X A i = match i with
      | .univ => fun _ _ ↦ True | .dist r => metricRel X r.val := by cases i <;> rfl
@[simp, grind =] theorem metricAFrame_univ (X : Type*) [MetricSpace X] (A : Set ℝ) :
    metricAFrame X A .univ = fun _ _ ↦ True := rfl
@[simp, grind =] theorem metricAFrame_dist (X : Type*) [MetricSpace X] (A : Set ℝ) (r : A) :
    metricAFrame X A (.dist r) = metricRel X r.val := rfl

/-- Topological-metric satisfaction on a metric space `X` interpreting `.univ` universally,
`.closure` as topological closure, and `.dist r` as `metricRel X r.val`. -/
def TopMetricSatisfies {X : Type*} [MetricSpace X] {A : Set ℝ} (V : P → Set X) (w : X) :
    PolyFormula (ADiaMod A) P → Prop
  | .var p => w ∈ V p | .bot => False
  | .imp φ ψ => TopMetricSatisfies V w φ → TopMetricSatisfies V w ψ
  | .dia .univ φ => ∃ v : X, TopMetricSatisfies V v φ
  | .dia .closure φ => w ∈ closure {v : X | TopMetricSatisfies V v φ}
  | .dia (.dist r) φ => ∃ v : X, dist w v < r.val ∧ TopMetricSatisfies V v φ

lemma topMetricSatisfies_def {X : Type*} [MetricSpace X] {A : Set ℝ} (V : P → Set X) (w : X)
    (φ : PolyFormula (ADiaMod A) P) :
    TopMetricSatisfies V w φ = match φ with
      | .var p => w ∈ V p | .bot => False
      | .imp ψ χ => TopMetricSatisfies V w ψ → TopMetricSatisfies V w χ
      | .dia .univ ψ => ∃ v : X, TopMetricSatisfies V v ψ
      | .dia .closure ψ => w ∈ closure {v : X | TopMetricSatisfies V v ψ}
      | .dia (.dist r) ψ => ∃ v : X, dist w v < r.val ∧ TopMetricSatisfies V v ψ := by
  cases φ with | dia i _ => cases i <;> rfl | _ => rfl

section TopMetricSimp
variable {X : Type*} [MetricSpace X] {A : Set ℝ} {V : P → Set X} {w : X}
@[simp, grind =] theorem topMetricSatisfies_var (p : P) :
    TopMetricSatisfies (A := A) V w (.var p) ↔ w ∈ V p := Iff.rfl
@[simp, grind =] theorem topMetricSatisfies_bot :
    TopMetricSatisfies (A := A) V w (.bot : PolyFormula (ADiaMod A) P) ↔ False := Iff.rfl
@[simp, grind =] theorem topMetricSatisfies_imp (φ ψ : PolyFormula (ADiaMod A) P) :
    TopMetricSatisfies V w (.imp φ ψ) ↔
      (TopMetricSatisfies V w φ → TopMetricSatisfies V w ψ) := Iff.rfl
@[simp, grind =] theorem topMetricSatisfies_dia_univ (φ : PolyFormula (ADiaMod A) P) :
    TopMetricSatisfies V w (.dia .univ φ) ↔ ∃ v : X, TopMetricSatisfies V v φ := Iff.rfl
@[simp, grind =] theorem topMetricSatisfies_dia_closure (φ : PolyFormula (ADiaMod A) P) :
    TopMetricSatisfies V w (.dia .closure φ) ↔
      w ∈ closure {v : X | TopMetricSatisfies V v φ} := Iff.rfl
@[simp, grind =] theorem topMetricSatisfies_dia_dist (r : A) (φ : PolyFormula (ADiaMod A) P) :
    TopMetricSatisfies V w (.dia (.dist r) φ) ↔
      ∃ v : X, dist w v < r.val ∧ TopMetricSatisfies V v φ := Iff.rfl
@[simp, grind =] theorem topMetricSatisfies_neg (φ : PolyFormula (ADiaMod A) P) :
    TopMetricSatisfies V w φ.neg ↔ ¬ TopMetricSatisfies V w φ := Iff.rfl
@[simp, grind =] theorem topMetricSatisfies_top :
    TopMetricSatisfies (A := A) V w (.top : PolyFormula (ADiaMod A) P) ↔ True := by
  simp [PolyFormula.top_def]
@[simp, grind =] theorem topMetricSatisfies_or (φ ψ : PolyFormula (ADiaMod A) P) :
    TopMetricSatisfies V w (φ.or ψ) ↔
      TopMetricSatisfies V w φ ∨ TopMetricSatisfies V w ψ := by
  classical simp [PolyFormula.or_def, imp_iff_not_or]
@[simp, grind =] theorem topMetricSatisfies_and (φ ψ : PolyFormula (ADiaMod A) P) :
    TopMetricSatisfies V w (φ.and ψ) ↔
      TopMetricSatisfies V w φ ∧ TopMetricSatisfies V w ψ := by
  classical simp [PolyFormula.and_def]
@[simp, grind =] theorem topMetricSatisfies_iff (φ ψ : PolyFormula (ADiaMod A) P) :
    TopMetricSatisfies V w (φ.iff ψ) ↔
      (TopMetricSatisfies V w φ ↔ TopMetricSatisfies V w ψ) := by
  simp [PolyFormula.iff_def, iff_iff_implies_and_implies]
@[simp, grind =] theorem topMetricSatisfies_box_univ (φ : PolyFormula (ADiaMod A) P) :
    TopMetricSatisfies V w (.box .univ φ) ↔ ∀ v : X, TopMetricSatisfies V v φ := by
  classical simp [PolyFormula.box_def]
@[simp, grind =] theorem topMetricSatisfies_box_closure (φ : PolyFormula (ADiaMod A) P) :
    TopMetricSatisfies V w (.box .closure φ) ↔
      w ∉ closure {v : X | ¬ TopMetricSatisfies V v φ} := by
  simp [PolyFormula.box_def]
@[simp, grind =] theorem topMetricSatisfies_box_dist (r : A) (φ : PolyFormula (ADiaMod A) P) :
    TopMetricSatisfies V w (.box (.dist r) φ) ↔
      ∀ v : X, dist w v < r.val → TopMetricSatisfies V v φ := by
  classical simp [PolyFormula.box_def]
end TopMetricSimp

/-- Topological-metric satisfaction of a substituted formula equals satisfaction under the induced
valuation. -/
theorem topMetricSatisfies_subst {X : Type*} [MetricSpace X] {A : Set ℝ} (V : P → Set X) (w : X)
    (σ : P → PolyFormula (ADiaMod A) P) (φ : PolyFormula (ADiaMod A) P) :
    TopMetricSatisfies V w (φ.subst σ) ↔
      TopMetricSatisfies (fun p ↦ {u | TopMetricSatisfies V u (σ p)}) w φ := by
  induction φ generalizing w with
  | var _ | bot => simp
  | imp φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | dia i φ ih =>
    cases i with
    | univ => simp only [PolyFormula.subst_dia, topMetricSatisfies_dia_univ]; exact exists_congr ih
    | closure =>
      simp only [PolyFormula.subst_dia, topMetricSatisfies_dia_closure]
      have hset : {v : X | TopMetricSatisfies V v (φ.subst σ)} =
          {v : X | TopMetricSatisfies (fun p ↦ {u | TopMetricSatisfies V u (σ p)}) v φ} := by
        ext v; exact ih v
      rw [hset]
    | dist r =>
      simp only [PolyFormula.subst_dia, topMetricSatisfies_dia_dist]
      exact exists_congr fun v ↦ and_congr_right fun _ ↦ ih v

/-- Topological-metric satisfaction of `φ.mapMod AMod.toADiaMod` coincides with Kripke
satisfaction on `metricAFrame X A`. -/
theorem topMetricSatisfies_mapMod_toADiaMod {X : Type*} [MetricSpace X] {A : Set ℝ}
    (V : P → Set X) (w : X) (φ : PolyFormula (AMod A) P) :
    TopMetricSatisfies (X := X) (A := A) V w (φ.mapMod AMod.toADiaMod) ↔
      Satisfies (metricAFrame X A) V w φ := by
  induction φ generalizing w with
  | var _ | bot => simp
  | imp φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | dia i φ ih =>
    cases i with
    | univ =>
      simp only [PolyFormula.mapMod_dia, AMod.toADiaMod_univ, topMetricSatisfies_dia_univ,
        satisfies_dia, metricAFrame_univ, true_and]; exact exists_congr ih
    | dist r =>
      simp only [PolyFormula.mapMod_dia, AMod.toADiaMod_dist, topMetricSatisfies_dia_dist,
        satisfies_dia, metricAFrame_dist, metricRel_iff]
      exact exists_congr fun v ↦ and_congr_right fun _ ↦ ih v

/-- Validity of an `(A, ◇)`-formula on a metric space `X` under topological-metric semantics. -/
def TopMetricValidOnSpace (X : Type*) [MetricSpace X] (A : Set ℝ)
    (φ : PolyFormula (ADiaMod A) P) : Prop :=
  ∀ V w, TopMetricSatisfies (X := X) (A := A) V w φ
lemma topMetricValidOnSpace_def (X : Type*) [MetricSpace X] (A : Set ℝ)
    (φ : PolyFormula (ADiaMod A) P) :
    TopMetricValidOnSpace X A φ = ∀ V w, TopMetricSatisfies (X := X) (A := A) V w φ := rfl
@[simp, grind =] theorem topMetricValidOnSpace_iff {X : Type*} [MetricSpace X] {A : Set ℝ}
    {φ : PolyFormula (ADiaMod A) P} :
    TopMetricValidOnSpace X A φ ↔ ∀ V w, TopMetricSatisfies (X := X) (A := A) V w φ := Iff.rfl

end MetricAndTopologicalSemantics

section ConnectednessAndCorrespondence

variable {ι W : Type*}

/-- Graph connectedness of a binary relation `R`: every two points are joined by a finite
non-oriented `R`-path (`Relation.ReflTransGen (fun u v ↦ R u v ∨ R v u)`). -/
def FrameConnected (R : W → W → Prop) : Prop :=
  ∀ x y : W, Relation.ReflTransGen (fun u v ↦ R u v ∨ R v u) x y
lemma frameConnected_def (R : W → W → Prop) :
    FrameConnected R = ∀ x y : W, Relation.ReflTransGen (fun u v ↦ R u v ∨ R v u) x y := rfl
@[simp, grind =] theorem frameConnected_iff {R : W → W → Prop} :
    FrameConnected R ↔ ∀ x y : W, Relation.ReflTransGen (fun u v ↦ R u v ∨ R v u) x y := Iff.rfl

/-- $a$-connectedness of a metric space `X`: the relation $d(x, y) < a$ is graph-connected. -/
def MetricAConnected (X : Type*) [MetricSpace X] (a : ℝ) : Prop := FrameConnected (metricRel X a)
lemma metricAConnected_def (X : Type*) [MetricSpace X] (a : ℝ) :
    MetricAConnected X a = FrameConnected (metricRel X a) := rfl
@[simp, grind =] theorem metricAConnected_iff {X : Type*} [MetricSpace X] {a : ℝ} :
    MetricAConnected X a ↔ FrameConnected (metricRel X a) := Iff.rfl

private lemma exists_boundary_edge_of_reflTransGen {R : W → W → Prop} {S : Set W}
    {x y : W} (hx : x ∈ S) (hy : y ∉ S)
    (hpath : Relation.ReflTransGen (fun u v ↦ R u v ∨ R v u) x y) :
    ∃ s t : W, s ∈ S ∧ t ∉ S ∧ (R s t ∨ R t s) := by
  induction hpath with
  | refl => exact False.elim (hy hx)
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ S
    · exact ⟨b, c, hb, hy, hbc⟩
    · exact ih hb

private lemma reflTransGen_closed_target {R : W → W → Prop} {x : W}
    {S : Set W} (hS : S = {z | Relation.ReflTransGen (fun u v ↦ R u v ∨ R v u) x z})
    {s t : W} (hs : s ∈ S) (hst : R s t ∨ R t s) : t ∈ S := by
  subst hS; exact Relation.ReflTransGen.tail hs hst

/-- Modal correspondence for general frame connectedness: when `R u` is universal,
`FrameConnected (R a)` holds iff `conGeneral u a` is valid on `R`. -/
theorem frameConnected_iff_validOnFrame_conGeneral {R : ι → W → W → Prop} {u a : ι}
    (hu : R u = fun _ _ ↦ True) : FrameConnected (R a) ↔ ValidOnFrame R (conGeneral u a) := by
  constructor
  · intro hconn V w
    simp only [conGeneral, p0, satisfies_imp, satisfies_and, satisfies_dia, satisfies_var,
      satisfies_neg, hu, true_and, satisfies_or]
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    obtain ⟨s, t, hs, ht, hst⟩ := exists_boundary_edge_of_reflTransGen hx hy (hconn x y)
    rcases hst with hst | hts
    · exact ⟨s, Or.inl ⟨hs, t, hst, ht⟩⟩
    · exact ⟨t, Or.inr ⟨ht, s, hts, hs⟩⟩
  · intro hvalid x y
    let S : Set W := {z | Relation.ReflTransGen (fun p q ↦ R a p q ∨ R a q p) x z}
    by_contra hy
    have hsat := hvalid (fun _ ↦ S) x
    simp only [conGeneral, p0, satisfies_imp, satisfies_and, satisfies_dia, satisfies_var,
      satisfies_neg, hu, true_and, satisfies_or] at hsat
    obtain ⟨z, ⟨hz, t, hzt, ht⟩ | ⟨hz, t, hzt, ht⟩⟩ :=
      hsat ⟨⟨x, Relation.ReflTransGen.refl⟩, ⟨y, hy⟩⟩
    · exact ht (reflTransGen_closed_target rfl hz (Or.inl hzt))
    · exact hz (reflTransGen_closed_target rfl ht (Or.inr hzt))

/-- Modal correspondence for connectedness of a symmetric relation: when `R u` is universal and
`R a` is symmetric, `FrameConnected (R a)` holds iff `conSymm u a` is valid on `R`. -/
theorem frameConnected_iff_validOnFrame_conSymm {R : ι → W → W → Prop} {u a : ι}
    (hu : R u = fun _ _ ↦ True) (hsymm : ∀ x y, R a x y → R a y x) :
    FrameConnected (R a) ↔ ValidOnFrame R (conSymm u a) := by
  constructor
  · intro hconn V w
    simp only [conSymm, p0, satisfies_imp, satisfies_and, satisfies_dia, satisfies_var,
      satisfies_neg, hu, true_and]
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    obtain ⟨s, t, hs, ht, hst⟩ := exists_boundary_edge_of_reflTransGen hx hy (hconn x y)
    exact ⟨s, hs, t, hst.elim id (hsymm t s), ht⟩
  · intro hvalid x y
    let S : Set W := {z | Relation.ReflTransGen (fun p q ↦ R a p q ∨ R a q p) x z}
    by_contra hy
    have hsat := hvalid (fun _ ↦ S) x
    simp only [conSymm, p0, satisfies_imp, satisfies_and, satisfies_dia, satisfies_var,
      satisfies_neg, hu, true_and] at hsat
    obtain ⟨z, hz, t, hzt, ht⟩ := hsat ⟨⟨x, Relation.ReflTransGen.refl⟩, ⟨y, hy⟩⟩
    exact ht (reflTransGen_closed_target rfl hz (Or.inl hzt))

/-- Modal correspondence for connectedness of a reflexive relation: when `R u` is universal and
`R a` is reflexive, `FrameConnected (R a)` holds iff `conTop u a` is valid on `R`. -/
theorem frameConnected_iff_validOnFrame_conTop {R : ι → W → W → Prop} {u a : ι}
    (hu : R u = fun _ _ ↦ True) (hrefl : ∀ x, R a x x) :
    FrameConnected (R a) ↔ ValidOnFrame R (conTop u a) := by
  constructor
  · intro hconn V w
    simp only [conTop, p0, satisfies_imp, satisfies_and, satisfies_dia, satisfies_var,
      satisfies_neg, hu, true_and]
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    obtain ⟨s, t, hs, ht, hst⟩ := exists_boundary_edge_of_reflTransGen hx hy (hconn x y)
    rcases hst with hst | hts
    · exact ⟨s, ⟨s, hrefl s, hs⟩, ⟨t, hst, ht⟩⟩
    · exact ⟨t, ⟨s, hts, hs⟩, ⟨t, hrefl t, ht⟩⟩
  · intro hvalid x y
    let S : Set W := {z | Relation.ReflTransGen (fun p q ↦ R a p q ∨ R a q p) x z}
    by_contra hy
    have hsat := hvalid (fun _ ↦ S) x
    simp only [conTop, p0, satisfies_imp, satisfies_and, satisfies_dia, satisfies_var,
      satisfies_neg, hu, true_and] at hsat
    obtain ⟨z, ⟨t₁, hzt₁, ht₁⟩, ⟨t₂, hzt₂, ht₂⟩⟩ :=
      hsat ⟨⟨x, Relation.ReflTransGen.refl⟩, ⟨y, hy⟩⟩
    exact ht₂ (reflTransGen_closed_target rfl
      (reflTransGen_closed_target rfl ht₁ (Or.inr hzt₁)) (Or.inl hzt₂))

/-- Topological connectedness of a nonempty metric space `X` is equivalent to topological-metric
validity of `conTop .univ .closure` on `X`. -/
theorem connectedSpace_iff_topMetricValid_conTop (X : Type*) [MetricSpace X] [Nonempty X]
    (A : Set ℝ) : ConnectedSpace X ↔ TopMetricValidOnSpace X A (conTop .univ .closure) := by
  constructor
  · intro hconn V w
    simp only [conTop, p0, topMetricSatisfies_imp, topMetricSatisfies_and,
      topMetricSatisfies_dia_univ, topMetricSatisfies_dia_closure, topMetricSatisfies_var,
      topMetricSatisfies_neg]
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    by_contra hdisj
    push Not at hdisj
    let C₁ : Set X := closure (V 0)
    let C₂ : Set X := closure {v : X | v ∉ V 0}
    have huniv : Set.univ ⊆ C₁ ∪ C₂ := fun z _ ↦ by
      by_cases hz : z ∈ V 0
      · exact Or.inl (subset_closure hz)
      · exact Or.inr (subset_closure hz)
    have hC₁eq : C₁ = C₂ᶜ := Set.Subset.antisymm (fun z hz1 hz2 ↦ hdisj z hz1 hz2)
      (fun z hz2 ↦ (huniv (Set.mem_univ z)).resolve_right hz2)
    have hC₂eq : C₂ = C₁ᶜ := Set.Subset.antisymm (fun z hz2 hz1 ↦ hdisj z hz1 hz2)
      (fun z hz1 ↦ (huniv (Set.mem_univ z)).resolve_left hz1)
    have hC₁open : IsOpen C₁ := by rw [hC₁eq]; exact isClosed_closure.isOpen_compl
    have hC₂open : IsOpen C₂ := by rw [hC₂eq]; exact isClosed_closure.isOpen_compl
    obtain ⟨z, _, hz1, hz2⟩ := hconn.isPreconnected_univ C₁ C₂ hC₁open hC₂open huniv
      ⟨x, Set.mem_univ x, subset_closure hx⟩ ⟨y, Set.mem_univ y, subset_closure hy⟩
    exact hdisj z hz1 hz2
  · intro hvalid
    rw [connectedSpace_iff_univ]
    refine ⟨Set.univ_nonempty, fun U V hU hV hUV ⟨x, _, hxU⟩ ⟨y, _, hyV⟩ ↦ ?_⟩
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hdisj' : ∀ z, ¬ (z ∈ U ∧ z ∈ V) := fun z hz ↦ by
      have hmem : z ∈ Set.univ ∩ (U ∩ V) := ⟨Set.mem_univ z, hz⟩; rwa [hdisj] at hmem
    have hVeq : Uᶜ = V := by
      ext v; exact ⟨fun hv ↦ (hUV (Set.mem_univ v)).resolve_left hv, fun hv hu ↦ hdisj' v ⟨hu, hv⟩⟩
    have hUclosed : IsClosed U := by rw [← isOpen_compl_iff, hVeq]; exact hV
    have hsat := hvalid (fun _ ↦ U) (Classical.arbitrary X)
    simp only [conTop, p0, topMetricSatisfies_imp, topMetricSatisfies_and,
      topMetricSatisfies_dia_univ, topMetricSatisfies_dia_closure, topMetricSatisfies_var,
      topMetricSatisfies_neg] at hsat
    obtain ⟨z, hz1, hz2⟩ := hsat ⟨⟨x, hxU⟩, ⟨y, fun hyU ↦ hdisj' y ⟨hyU, hyV⟩⟩⟩
    have hUset : {v : X | v ∈ U} = U := rfl
    have hcompl_eq : {v : X | v ∉ U} = Uᶜ := rfl
    rw [hUset, hUclosed.closure_eq] at hz1
    rw [hcompl_eq, hU.isClosed_compl.closure_eq] at hz2
    exact hz2 hz1

end ConnectednessAndCorrespondence

section Soundness

private lemma metricRel_relList_lt {X : Type*} [MetricSpace X] {A : Set ℝ}
    (hA : ∀ r ∈ A, 0 < r) (r : A) (l : List A)
    (hl : (l.map Subtype.val).sum ≤ r.val) {w v : X}
    (hpath : relList (metricAFrame X A) (l.map AMod.dist) w v) : dist w v < r.val := by
  have hsum : ∀ (l : List A) {x y : X},
      relList (metricAFrame X A) (l.map AMod.dist) x y →
        (l = [] ∧ x = y) ∨ (l ≠ [] ∧ dist x y < (l.map Subtype.val).sum) := by
    intro l
    induction l with
    | nil => intro x y h; simp only [List.map_nil, relList_nil] at h; exact Or.inl ⟨rfl, h⟩
    | cons s l ih =>
      intro x y h
      simp only [List.map_cons, relList_cons, relComp_iff, metricAFrame_dist, metricRel_iff] at h
      obtain ⟨z, hxz, hzy⟩ := h
      refine Or.inr ⟨List.cons_ne_nil s l, ?_⟩
      rcases ih hzy with ⟨rfl, rfl⟩ | ⟨_, hzy'⟩
      · simpa using hxz
      · calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
          _ < s.val + (l.map Subtype.val).sum := add_lt_add hxz hzy'
          _ = ((s :: l).map Subtype.val).sum := by simp
  rcases hsum l hpath with ⟨_, rfl⟩ | ⟨_, hlt⟩
  · simpa using hA r.val r.property
  · exact lt_of_lt_of_le hlt hl

private lemma metrAx_validOn_metricAFrame {X : Type*} [MetricSpace X] {A : Set ℝ}
    (hA : ∀ r ∈ A, 0 < r) : ValidSetOnFrame (metricAFrame X A) (MetrAx A) := by
  intro φ hφ V w
  simp only [MetrAx, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq] at hφ
  rcases hφ with (rfl | rfl | rfl) | ⟨r, rfl | rfl | ⟨l, hl, rfl⟩⟩
  · simp only [p0, satisfies_imp, satisfies_var, satisfies_box, satisfies_dia, metricAFrame_univ,
      true_and]
    exact fun hw v _ ↦ ⟨w, hw⟩
  · simp only [p0, satisfies_imp, satisfies_var, satisfies_dia, metricAFrame_univ, true_and]
    exact fun hw ↦ ⟨w, hw⟩
  · simp only [p0, satisfies_imp, satisfies_dia, metricAFrame_univ, true_and, satisfies_var]
    rintro ⟨_, v, hv⟩; exact ⟨v, hv⟩
  · simp only [p0, satisfies_imp, satisfies_dia, metricAFrame_dist, metricRel_iff,
      metricAFrame_univ, true_and, satisfies_var]
    rintro ⟨v, _, hv⟩; exact ⟨v, hv⟩
  · simp only [p0, satisfies_imp, satisfies_var, satisfies_box, satisfies_dia, metricAFrame_dist,
      metricRel_iff]
    exact fun hw v hv ↦ ⟨w, by simpa [dist_comm] using hv, hw⟩
  · simp only [p0, satisfies_imp, satisfies_diaList_iff, satisfies_var, satisfies_dia,
      metricAFrame_dist, metricRel_iff]
    rintro ⟨v, hv, hv0⟩; exact ⟨v, metricRel_relList_lt hA r l hl hv, hv0⟩

/-- Soundness of `MetrLogic A` with respect to all metric $A$-frames when every parameter in `A`
is positive. -/
theorem metrLogic_sound_metricSpace {A : Set ℝ} (hA : ∀ r ∈ A, 0 < r)
    {φ : PolyFormula (AMod A) ℕ} (hφ : φ ∈ MetrLogic A)
    (X : Type*) [MetricSpace X] : ValidOnFrame (metricAFrame X A) φ :=
  soundness_of_validOnFrame (metrAx_validOn_metricAFrame hA) hφ

/-- Soundness of `logicAdd (MetrLogic A) (ACon A a)` with respect to $a$-connected metric spaces
when every parameter in `A` is positive. -/
theorem metrLogic_add_con_sound {A : Set ℝ} (hA : ∀ r ∈ A, 0 < r) (a : A)
    {φ : PolyFormula (AMod A) ℕ} (hφ : φ ∈ logicAdd (MetrLogic A) (ACon A a))
    (X : Type*) [MetricSpace X] (hconn : MetricAConnected X a.val) :
    ValidOnFrame (metricAFrame X A) φ := by
  refine soundness_of_validOnFrame ?_ hφ
  intro ψ hψ
  rcases hψ with hmetr | hcon
  · exact metrLogic_sound_metricSpace hA hmetr X
  · rw [Set.mem_singleton_iff.mp hcon, ACon_def]
    exact (frameConnected_iff_validOnFrame_conSymm (metricAFrame_univ X A)
      (fun x y h ↦ by simpa [dist_comm] using h)).mp hconn

private theorem topMetricSound_of_axioms {X : Type*} [MetricSpace X] {A : Set ℝ}
    {Ax : Set (PolyFormula (ADiaMod A) ℕ)} (hAx : ∀ ψ ∈ Ax, TopMetricValidOnSpace X A ψ)
    {φ : PolyFormula (ADiaMod A) ℕ} (hder : Derives Ax φ) : TopMetricValidOnSpace X A φ := by
  induction hder with
  | ax h => exact hAx _ h
  | taut h =>
    intro V w; classical
    let v : PolyFormula (ADiaMod A) ℕ → Bool := fun ψ ↦ decide (TopMetricSatisfies V w ψ)
    have hvbot : v .bot = false := by simp [v]
    have hvimp : ∀ ψ χ, v (.imp ψ χ) = (!(v ψ) || v χ) := fun ψ χ ↦ by
      by_cases hψ : TopMetricSatisfies V w ψ <;> by_cases hχ : TopMetricSatisfies V w χ <;>
        simp [v, hψ, hχ]
    simpa [v] using h v hvbot hvimp
  | modalK i φ ψ =>
    intro V w
    cases i with
    | univ =>
      simp only [topMetricSatisfies_imp, topMetricSatisfies_box_univ]
      exact fun h1 h2 v ↦ h1 v (h2 v)
    | closure =>
      simp only [topMetricSatisfies_imp, topMetricSatisfies_box_closure]
      intro h1 h2 hw
      have hsub : {v : X | ¬ TopMetricSatisfies V v ψ} ⊆
          {v : X | ¬ (TopMetricSatisfies V v φ → TopMetricSatisfies V v ψ)} ∪
            {v : X | ¬ TopMetricSatisfies V v φ} := fun v hv ↦ by
        by_cases hφv : TopMetricSatisfies V v φ
        · exact Or.inl (fun hImp ↦ hv (hImp hφv))
        · exact Or.inr hφv
      have hw' := closure_mono hsub hw
      rw [closure_union] at hw'
      exact hw'.elim h1 h2
    | dist r =>
      simp only [topMetricSatisfies_imp, topMetricSatisfies_box_dist]
      exact fun h1 h2 v hv ↦ h1 v hv (h2 v hv)
  | mp _ _ ih₁ ih₂ => exact fun V w ↦ ih₁ V w (ih₂ V w)
  | @nec i ψ _ ih =>
    intro V w
    cases i with
    | univ => rw [topMetricSatisfies_box_univ]; exact ih V
    | closure =>
      have hempty : {v : X | ¬ TopMetricSatisfies V v ψ} = ∅ := by ext v; simp [ih V v]
      simp [hempty]
    | dist r => rw [topMetricSatisfies_box_dist]; exact fun v _ ↦ ih V v
  | subst_rule σ _ ih =>
    intro V w
    exact (topMetricSatisfies_subst V w σ _).mpr
      (ih (fun p ↦ {u | TopMetricSatisfies V u (σ p)}) w)
  | dia_neg_neg i φ => intro V w; cases i <;> simp

private lemma metrDiaAx_topMetricValid {X : Type*} [MetricSpace X] {A : Set ℝ}
    (hA : ∀ r ∈ A, 0 < r) : ∀ ψ ∈ MetrDiaAx A, TopMetricValidOnSpace X A ψ := by
  intro ψ hψ V w
  simp only [MetrDiaAx, Set.mem_union, Set.mem_image, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_ofPred_eq] at hψ
  rcases hψ with (⟨φ, hφ, rfl⟩ | (rfl | rfl | rfl)) | ⟨r, rfl⟩
  · exact (topMetricSatisfies_mapMod_toADiaMod V w φ).mpr
      (metrAx_validOn_metricAFrame hA φ hφ V w)
  · simp only [p0, topMetricSatisfies_imp, topMetricSatisfies_var, topMetricSatisfies_dia_closure]
    exact fun hw ↦ subset_closure hw
  · simp only [p0, topMetricSatisfies_imp, topMetricSatisfies_dia_closure, topMetricSatisfies_var]
    intro hw; simpa [closure_closure] using hw
  · simp only [p0, topMetricSatisfies_imp, topMetricSatisfies_dia_closure,
      topMetricSatisfies_dia_univ, topMetricSatisfies_var]
    intro hw; by_contra hne
    have hempty : V 0 = ∅ := by ext v; exact ⟨fun hv ↦ hne ⟨v, hv⟩, False.elim⟩
    simp [hempty] at hw
  · simp only [p0, topMetricSatisfies_imp, topMetricSatisfies_dia_dist,
      topMetricSatisfies_dia_closure, topMetricSatisfies_var]
    rintro ⟨z, hwz, hzcl⟩
    have hzball : z ∈ Metric.ball w r.val := by simpa [Metric.mem_ball, dist_comm] using hwz
    obtain ⟨v, hvball, hv0⟩ := mem_closure_iff.mp hzcl (Metric.ball w r.val)
      Metric.isOpen_ball hzball
    exact ⟨v, by simpa [Metric.mem_ball, dist_comm] using hvball, hv0⟩

/-- Soundness of `MetrDiaLogic A` with respect to all metric spaces under topological-metric
semantics when every parameter in `A` is positive. -/
theorem metrDiaLogic_sound_topMetricSpace {A : Set ℝ} (hA : ∀ r ∈ A, 0 < r)
    {φ : PolyFormula (ADiaMod A) ℕ} (hφ : φ ∈ MetrDiaLogic A)
    (X : Type*) [MetricSpace X] : TopMetricValidOnSpace X A φ :=
  topMetricSound_of_axioms (metrDiaAx_topMetricValid hA) hφ

/-- Soundness of `S4UC1Logic` with respect to all connected metric spaces under
topological-metric semantics. -/
theorem s4uc1Logic_sound_connectedMetricSpace {φ : PolyFormula (ADiaMod {(1 : ℝ)}) ℕ}
    (hφ : φ ∈ S4UC1Logic) (X : Type*) [MetricSpace X] [ConnectedSpace X] :
    TopMetricValidOnSpace X {(1 : ℝ)} φ := by
  refine topMetricSound_of_axioms ?_ hφ
  intro ψ hψ
  rcases hψ with hmetr | hcon
  · exact metrDiaAx_topMetricValid (fun r hr ↦ by rw [Set.mem_singleton_iff.mp hr]; exact one_pos)
      ψ hmetr
  · rw [Set.mem_singleton_iff.mp hcon]
    exact (connectedSpace_iff_topMetricValid_conTop X {(1 : ℝ)}).mp inferInstance

end Soundness

section CombinedMorphism

/-- Combined $cp$-morphism and $p$-morphism invariance lemma: if `f : X → W` is a surjective map
from a metric space `X` onto a finite preorder `W` satisfying the $cp$-morphism closure condition
for `.closure` and the $p$-morphism condition for every distance relation `r : A`, then
`TopMetricSatisfies` at `w : X` under `f ⁻¹' V` coincides with Kripke satisfaction at `f w`
under `V`. -/
theorem topMetricSatisfies_iff_of_cpMorphism_pMorphism {A : Set ℝ} {P : Type*}
    {X : Type*} [MetricSpace X] {W : Type*} [Preorder W] [Finite W]
    {R : ADiaMod A → W → W → Prop}
    (hRuniv : R .univ = fun _ _ ↦ True) (hRcl : R .closure = (· ≤ ·)) {f : X → W}
    (hsurj : Function.Surjective f)
    (hcp : ∀ a : W, closure (f ⁻¹' {a}) = f ⁻¹' (Set.Iic a))
    (hpmorph : ∀ r : A, IsPMorphism (fun (_ : Unit) ↦ metricRel X r.val)
      (fun (_ : Unit) ↦ R (.dist r)) f)
    (V : P → Set W) (w : X) (φ : PolyFormula (ADiaMod A) P) :
    TopMetricSatisfies (fun p ↦ f ⁻¹' V p) w φ ↔ Satisfies R V (f w) φ := by
  induction φ generalizing w with
  | var _ | bot => simp
  | imp φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | dia i φ ih =>
    cases i with
    | univ =>
      simp only [topMetricSatisfies_dia_univ, satisfies_dia, hRuniv, true_and]
      constructor
      · rintro ⟨v, hv⟩; exact ⟨f v, (ih v).mp hv⟩
      · rintro ⟨a, ha⟩; obtain ⟨v, rfl⟩ := hsurj a; exact ⟨v, (ih v).mpr ha⟩
    | closure =>
      simp only [topMetricSatisfies_dia_closure, satisfies_dia, hRcl]
      let S : Set W := {a : W | Satisfies R V a φ}
      have hpre : {v : X | TopMetricSatisfies (fun p ↦ f ⁻¹' V p) v φ} = f ⁻¹' S := by
        ext v; exact ih v
      have hfin : S.Finite := Set.toFinite S
      have hdecomp : f ⁻¹' S = ⋃ a ∈ hfin.toFinset, f ⁻¹' {a} := by ext v; simp [S]
      rw [hpre, hdecomp, Finset.closure_biUnion]
      simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, hcp, Set.mem_preimage, Set.mem_Iic,
        exists_prop]
      exact ⟨fun ⟨a, ha, hle⟩ ↦ ⟨a, hle, ha⟩, fun ⟨a, hle, ha⟩ ↦ ⟨a, ha, hle⟩⟩
    | dist r =>
      simp only [topMetricSatisfies_dia_dist, satisfies_dia]
      constructor
      · rintro ⟨v, hv, hsat⟩; exact ⟨f v, (hpmorph r).forth (i := ()) hv, (ih v).mp hsat⟩
      · rintro ⟨u, hu, hsat⟩
        obtain ⟨v, hv, rfl⟩ := (hpmorph r).back (i := ()) hu
        exact ⟨v, hv, (ih v).mpr hsat⟩

end CombinedMorphism

end MetricModalLogic
