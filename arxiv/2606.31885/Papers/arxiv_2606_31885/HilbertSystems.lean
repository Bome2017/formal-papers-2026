module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoàv Montacute, "Halo Semantics for Modal
   Logic", arXiv:2606.31885, https://arxiv.org/abs/2606.31885, DOI:
   https://doi.org/10.4204/EPTCS.447.35. Original paper copyright (c) 2026 Yoàv Montacute,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Correspondence
public import PaperLib.Logic.Modal.Defs

/-!
# Normal Modal Hilbert Calculi and Kripke Frame Soundness

Hilbert-style deductive systems $\mathsf{S4}$, $\mathsf{K4}$, $\mathsf{wK4}$, and $\mathsf{GL}$
over unimodal formulas `ModalFormula K` for Yoàv Montacute, *Halo Semantics for Modal Logic*
(`arXiv:2606.31885`), together with derived proof rules and Kripke frame soundness for each
system.

## Main declarations

- `biimp`, `boxDual`: derived biconditional $\varphi \leftrightarrow \psi$ and De Morgan dual box
  $\neg \Diamond \neg \varphi$ on `ModalFormula K`.
- `ModalSystem`: the four normal modal systems $\mathsf{S4}$, $\mathsf{K4}$, $\mathsf{wK4}$, and
  $\mathsf{GL}$.
- `IsBoolValuation`, `IsPropTautology`, `ModalProvable`: classical propositional tautology schema
  and Hilbert derivability for $\mathsf{S4}$, $\mathsf{K4}$, $\mathsf{wK4}$, and $\mathsf{GL}$.
- `isWeaklyTrans`: weak transitivity $(x, y) \in R \land (y, z) \in R \implies
  (x, z) \in R \lor x = z$.
- `modalProvable_GL_axiomFour`: derivability of Axiom `4` in Gödel–Löb logic $\mathsf{GL}$.
- `validOnFrame_of_modalProvable_S4`, `validOnFrame_of_modalProvable_K4`,
  `validOnFrame_of_modalProvable_wK4`, `validOnFrame_of_modalProvable_GL`: Kripke frame soundness.

## Source correspondence

- `main.tex` (Section 3.1, lines 283–307): `biimp`, `boxDual`,
  `ModalSystem`, `IsBoolValuation`, `IsPropTautology`, `ModalProvable`.
- `main.tex` (Corollary `\ref{cor:stalexandroff}`, McKinsey–Tarski,
  Theorem `\ref{thm:soundd}`, Theorem `\ref{thm:nscompleteness}`, Theorem `\ref{cor:GLcomplete}`):
  `validOnFrame_of_modalProvable_S4`, `validOnFrame_of_modalProvable_K4`,
  `validOnFrame_of_modalProvable_wK4`, `validOnFrame_of_modalProvable_GL`.
-/

@[expose] public section

namespace Papers.arxiv_2606_31885

universe u w

section DerivedConnectivesAndSystems

variable {K : Type u} {W : Type w}

/-- Derived biconditional $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land
(\psi \to \varphi)$ on `ModalFormula K`. -/
def biimp (φ ψ : ModalFormula K) : ModalFormula K :=
  (φ.imp ψ).and (ψ.imp φ)

/-- Definitional expansion of `biimp`. -/
lemma biimp_def (φ ψ : ModalFormula K) :
    biimp φ ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Tarskian satisfaction clause for `biimp`. -/
@[simp, grind =]
theorem satisfies_biimp {R : SetRel W W} {V : K → Set W} {w : W}
    {φ ψ : ModalFormula K} :
    (biimp φ ψ).Satisfies R V w ↔ (φ.Satisfies R V w ↔ ψ.Satisfies R V w) := by
  simp only [biimp_def, ModalFormula.satisfies_and, ModalFormula.satisfies_imp]
  exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- De Morgan dual box $\neg \Diamond \neg \varphi$ on `ModalFormula K`. -/
def boxDual (φ : ModalFormula K) : ModalFormula K :=
  φ.neg.dia.neg

/-- Definitional expansion of `boxDual`. -/
lemma boxDual_def (φ : ModalFormula K) : boxDual φ = φ.neg.dia.neg := rfl

/-- Tarskian satisfaction clause for `boxDual`. -/
@[simp, grind =]
theorem satisfies_boxDual {R : SetRel W W} {V : K → Set W} {w : W}
    {φ : ModalFormula K} :
    (boxDual φ).Satisfies R V w ↔ φ.box.Satisfies R V w :=
  ModalFormula.satisfies_neg_dia_neg

/-- Enumeration of the four normal modal Hilbert systems
$\mathsf{S4} = \mathsf{K} + \mathsf{T} + \mathsf{4}$,
$\mathsf{K4} = \mathsf{K} + \mathsf{4}$,
$\mathsf{wK4} = \mathsf{K} + \mathsf{w4}$, and
$\mathsf{GL} = \mathsf{K} + \mathsf{L}$. -/
inductive ModalSystem : Type
  | S4
  | K4
  | wK4
  | GL
  deriving DecidableEq, Repr

/-- A Boolean truth assignment `v : ModalFormula K → Bool` respects the classical Boolean
connectives ($\top, \bot, \land, \lor, \neg$), treating atoms and modalized formulas as
propositional variables. -/
def IsBoolValuation (v : ModalFormula K → Bool) : Prop :=
  v .top = true ∧
    v .bot = false ∧
    (∀ φ ψ : ModalFormula K, v (φ.and ψ) = (v φ && v ψ)) ∧
    (∀ φ ψ : ModalFormula K, v (φ.or ψ) = (v φ || v ψ)) ∧
    (∀ φ : ModalFormula K, v φ.neg = !(v φ))

/-- Definitional expansion of `IsBoolValuation`. -/
lemma isBoolValuation_def (v : ModalFormula K → Bool) :
    IsBoolValuation v =
      (v .top = true ∧ v .bot = false ∧
        (∀ φ ψ : ModalFormula K, v (φ.and ψ) = (v φ && v ψ)) ∧
        (∀ φ ψ : ModalFormula K, v (φ.or ψ) = (v φ || v ψ)) ∧
        (∀ φ : ModalFormula K, v φ.neg = !(v φ))) := rfl

/-- A modal formula is a classical propositional tautology if every Boolean valuation respecting
Boolean connectives evaluates it to `true`. -/
def IsPropTautology (φ : ModalFormula K) : Prop :=
  ∀ v : ModalFormula K → Bool, IsBoolValuation v → v φ = true

/-- Definitional expansion of `IsPropTautology`. -/
lemma isPropTautology_def (φ : ModalFormula K) :
    IsPropTautology φ = ∀ v : ModalFormula K → Bool, IsBoolValuation v → v φ = true := rfl

/-- Hilbert-style derivability `ModalProvable S φ` ($\vdash_{\mathsf{S}} \varphi$) for
`S ∈ {S4, K4, wK4, GL}`. -/
inductive ModalProvable {K : Type u} (S : ModalSystem) : ModalFormula K → Prop
  | taut {φ : ModalFormula K} : IsPropTautology φ → ModalProvable S φ
  | boxDual (φ : ModalFormula K) : ModalProvable S (biimp φ.box (boxDual φ))
  | diaDual (φ : ModalFormula K) : ModalProvable S (biimp φ.dia φ.neg.box.neg)
  | axiomK (φ ψ : ModalFormula K) :
      ModalProvable S ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  | axiomT (hS : S = .S4) (φ : ModalFormula K) :
      ModalProvable S (φ.box.imp φ)
  | axiomFour (hS : S = .S4 ∨ S = .K4) (φ : ModalFormula K) :
      ModalProvable S (φ.box.imp φ.box.box)
  | axiomW4 (hS : S = .wK4) (φ : ModalFormula K) :
      ModalProvable S (φ.dia.dia.imp (φ.dia.or φ))
  | axiomL (hS : S = .GL) (φ : ModalFormula K) :
      ModalProvable S ((φ.box.imp φ).box.imp φ.box)
  | mp {φ ψ : ModalFormula K} :
      ModalProvable S (φ.imp ψ) → ModalProvable S φ → ModalProvable S ψ
  | nec {φ : ModalFormula K} :
      ModalProvable S φ → ModalProvable S φ.box

end DerivedConnectivesAndSystems

section HilbertDerivedRules

variable {K : Type u} {S : ModalSystem}

lemma boolVal_imp {v : ModalFormula K → Bool} (hv : IsBoolValuation v)
    (φ ψ : ModalFormula K) : v (φ.imp ψ) = (!(v φ) || v ψ) := by
  rw [ModalFormula.imp_def, hv.2.2.2.1, hv.2.2.2.2]

lemma boolVal_biimp {v : ModalFormula K → Bool} (hv : IsBoolValuation v)
    (φ ψ : ModalFormula K) :
    v (biimp φ ψ) = ((!(v φ) || v ψ) && (!(v ψ) || v φ)) := by
  rw [biimp_def, hv.2.2.1, boolVal_imp hv, boolVal_imp hv]

lemma boolVal_conjList {v : ModalFormula K → Bool} (hv : IsBoolValuation v)
    (l : List (ModalFormula K)) :
    v (ModalFormula.conjList l) = true ↔ ∀ φ ∈ l, v φ = true := by
  induction l with
  | nil => simp [hv.1]
  | cons φ tl ih =>
    simp only [ModalFormula.conjList_cons, hv.2.2.1, Bool.and_eq_true, List.mem_cons,
      forall_eq_or_imp, ih]

lemma provable_imp_of_taut {φ ψ : ModalFormula K}
    (h : ∀ v : ModalFormula K → Bool, IsBoolValuation v → v φ = true → v ψ = true)
    (hφ : ModalProvable S φ) : ModalProvable S ψ := by
  refine ModalProvable.mp (ModalProvable.taut fun v hv ↦ ?_) hφ
  rw [boolVal_imp hv]
  cases h1 : v φ
  · rfl
  · simp [h v hv h1]

lemma provable_imp2_of_taut {φ ψ χ : ModalFormula K}
    (h : ∀ v : ModalFormula K → Bool, IsBoolValuation v →
      v φ = true → v ψ = true → v χ = true)
    (hφ : ModalProvable S φ) (hψ : ModalProvable S ψ) : ModalProvable S χ := by
  refine ModalProvable.mp (provable_imp_of_taut (fun v hv h1 ↦ ?_) hφ) hψ
  rw [boolVal_imp hv]
  cases h2 : v ψ
  · rfl
  · simp [h v hv h1 h2]

lemma provable_imp_trans {φ ψ χ : ModalFormula K}
    (h₁ : ModalProvable S (φ.imp ψ)) (h₂ : ModalProvable S (ψ.imp χ)) :
    ModalProvable S (φ.imp χ) := by
  refine provable_imp2_of_taut (fun v hv h1 h2 ↦ ?_) h₁ h₂
  rw [boolVal_imp hv] at h1 h2 ⊢
  cases hφ : v φ <;> cases hψ : v ψ <;> cases hχ : v χ <;> simp_all

lemma provable_box_mono {φ ψ : ModalFormula K}
    (h : ModalProvable S (φ.imp ψ)) : ModalProvable S (φ.box.imp ψ.box) :=
  ModalProvable.mp (ModalProvable.axiomK φ ψ) (ModalProvable.nec h)

lemma provable_dia_iff_neg_box_neg (φ : ModalFormula K) :
    ModalProvable S (biimp φ.dia φ.neg.box.neg) :=
  ModalProvable.diaDual φ

lemma provable_w4_box (hS : S = .wK4) (φ : ModalFormula K) :
    ModalProvable S ((φ.box.and φ).imp φ.box.box) := by
  have hw4 := ModalProvable.axiomW4 (S := S) hS φ.neg
  have hdual₁ := ModalProvable.boxDual (S := S) φ
  have hdual₂ := ModalProvable.diaDual (S := S) φ.neg.dia
  have hneg_imp : ModalProvable S (φ.neg.dia.neg.imp φ.box) := by
    refine provable_imp_of_taut (fun v hv hd ↦ ?_) hdual₁
    simp only [boolVal_biimp hv, boxDual_def, hv.2.2.2.2] at hd
    rw [boolVal_imp hv, hv.2.2.2.2]
    cases hb : v φ.box <;> cases hd' : v φ.neg.dia <;> simp_all
  have hbox_imp : ModalProvable S (φ.neg.dia.neg.box.imp φ.box.box) := provable_box_mono hneg_imp
  have hcomb1 : ModalProvable S ((biimp φ.box (boxDual φ)).and
      (biimp φ.neg.dia.dia φ.neg.dia.neg.box.neg)) := by
    refine provable_imp2_of_taut (fun v hv d1 d2 ↦ ?_) hdual₁ hdual₂
    rw [hv.2.2.1]; simp [d1, d2]
  have hcomb2 : ModalProvable S ((φ.neg.dia.dia.imp (φ.neg.dia.or φ.neg)).and
      (φ.neg.dia.neg.box.imp φ.box.box)) := by
    refine provable_imp2_of_taut (fun v hv w1 w2 ↦ ?_) hw4 hbox_imp
    rw [hv.2.2.1]; simp [w1, w2]
  refine provable_imp2_of_taut (fun v hv c1 c2 ↦ ?_) hcomb1 hcomb2
  rw [hv.2.2.1, Bool.and_eq_true] at c1 c2
  rcases c1 with ⟨d1, d2⟩
  rcases c2 with ⟨w1, w2⟩
  simp only [boolVal_biimp hv, boxDual_def, hv.2.2.2.2] at d1 d2
  simp only [boolVal_imp hv, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2] at w1 w2 ⊢
  cases hφ : v φ <;> cases hb : v φ.box <;> cases hbb : v φ.box.box <;>
    cases hd : v φ.neg.dia <;> cases he : v φ.neg.dia.neg.box <;>
    cases hdd : v φ.neg.dia.dia <;> simp_all

lemma provable_box_conjList (l : List (ModalFormula K)) :
    ModalProvable S ((ModalFormula.conjList (l.map ModalFormula.box)).imp
      (ModalFormula.conjList l).box) := by
  induction l with
  | nil =>
    simp only [List.map_nil, ModalFormula.conjList_nil]
    refine provable_imp_of_taut (fun v hv htop ↦ ?_)
      (ModalProvable.nec (S := S) (ModalProvable.taut fun v hv ↦ hv.1))
    rw [boolVal_imp hv]; simp [hv.1, htop]
  | cons φ tl ih =>
    simp only [List.map_cons, ModalFormula.conjList_cons]
    have hstep : ModalProvable S (φ.imp ((ModalFormula.conjList tl).imp
        (φ.and (ModalFormula.conjList tl)))) := by
      refine ModalProvable.taut fun v hv ↦ ?_
      rw [boolVal_imp hv, boolVal_imp hv, hv.2.2.1]
      cases h1 : v φ <;> cases h2 : v (ModalFormula.conjList tl) <;> simp
    have hbox₁ : ModalProvable S (φ.box.imp ((ModalFormula.conjList tl).imp
        (φ.and (ModalFormula.conjList tl))).box) := provable_box_mono hstep
    have hbox₂ : ModalProvable S (((ModalFormula.conjList tl).imp
        (φ.and (ModalFormula.conjList tl))).box.imp
        ((ModalFormula.conjList tl).box.imp (φ.and (ModalFormula.conjList tl)).box)) :=
      ModalProvable.axiomK _ _
    have hcomb := provable_imp_trans hbox₁ hbox₂
    refine provable_imp2_of_taut (fun v hv h1 h2 ↦ ?_) ih hcomb
    rw [boolVal_imp hv] at h1 h2 ⊢
    rw [boolVal_imp hv] at h2
    rw [hv.2.2.1]
    cases hA : v (ModalFormula.conjList (tl.map ModalFormula.box)) <;>
      cases hB : v (ModalFormula.conjList tl).box <;>
      cases hC : v φ.box <;>
      cases hD : v (φ.and (ModalFormula.conjList tl)).box <;> simp_all

/-- Axiom `4` ($\Box\varphi \to \Box\Box\varphi$) is derivable in Gödel–Löb logic $\mathsf{GL}$. -/
theorem modalProvable_GL_axiomFour (φ : ModalFormula K) :
    ModalProvable .GL (φ.box.imp φ.box.box) := by
  let ψ : ModalFormula K := φ.and φ.box
  have hproj₁ : ModalProvable .GL (ψ.imp φ) := by
    refine ModalProvable.taut fun v hv ↦ ?_
    rw [boolVal_imp hv]; dsimp [ψ]; rw [hv.2.2.1]
    cases h1 : v φ <;> cases h2 : v φ.box <;> simp
  have hproj₂ : ModalProvable .GL (ψ.imp φ.box) := by
    refine ModalProvable.taut fun v hv ↦ ?_
    rw [boolVal_imp hv]; dsimp [ψ]; rw [hv.2.2.1]
    cases h1 : v φ <;> cases h2 : v φ.box <;> simp
  have hbox₁ : ModalProvable .GL (ψ.box.imp φ.box) := provable_box_mono hproj₁
  have hstep : ModalProvable .GL (φ.imp (ψ.box.imp ψ)) := by
    refine provable_imp_of_taut (fun v hv hb ↦ ?_) hbox₁
    rw [boolVal_imp hv] at hb ⊢
    rw [boolVal_imp hv]; dsimp [ψ] at hb ⊢; rw [hv.2.2.1]
    cases h1 : v φ <;> cases h2 : v φ.box <;> cases h3 : v (φ.and φ.box).box <;> simp_all
  have hbox_step : ModalProvable .GL (φ.box.imp (ψ.box.imp ψ).box) := provable_box_mono hstep
  have hL : ModalProvable .GL ((ψ.box.imp ψ).box.imp ψ.box) := ModalProvable.axiomL rfl ψ
  have hbox₂ : ModalProvable .GL (ψ.box.imp φ.box.box) := provable_box_mono hproj₂
  exact provable_imp_trans (provable_imp_trans hbox_step hL) hbox₂

/-- Uniform substitution of modal formulas for propositional variables. -/
def substFormula {K₁ K₂ : Type*} (f : K₁ → ModalFormula K₂) :
    ModalFormula K₁ → ModalFormula K₂
  | .var k => f k
  | .top => .top
  | .bot => .bot
  | .and φ ψ => (substFormula f φ).and (substFormula f ψ)
  | .or φ ψ => (substFormula f φ).or (substFormula f ψ)
  | .neg φ => (substFormula f φ).neg
  | .box φ => (substFormula f φ).box
  | .dia φ => (substFormula f φ).dia

lemma isPropTautology_substFormula {K₁ K₂ : Type*} (f : K₁ → ModalFormula K₂)
    {φ : ModalFormula K₁} (htaut : IsPropTautology φ) :
    IsPropTautology (substFormula f φ) := by
  intro v hv
  let v' : ModalFormula K₁ → Bool := fun ψ ↦ v (substFormula f ψ)
  have hv' : IsBoolValuation v' :=
    ⟨hv.1, hv.2.1, fun a b ↦ hv.2.2.1 _ _, fun a b ↦ hv.2.2.2.1 _ _, fun a ↦ hv.2.2.2.2 _⟩
  exact htaut v' hv'

lemma modalProvable_substFormula {K₁ K₂ : Type*} (f : K₁ → ModalFormula K₂)
    {S : ModalSystem} {φ : ModalFormula K₁} (hφ : ModalProvable S φ) :
    ModalProvable S (substFormula f φ) := by
  induction hφ with
  | taut htaut => exact ModalProvable.taut (isPropTautology_substFormula f htaut)
  | boxDual ψ => exact ModalProvable.boxDual (substFormula f ψ)
  | diaDual ψ => exact ModalProvable.diaDual (substFormula f ψ)
  | axiomK α β => exact ModalProvable.axiomK (substFormula f α) (substFormula f β)
  | axiomT hS ψ => exact ModalProvable.axiomT hS (substFormula f ψ)
  | axiomFour hS ψ => exact ModalProvable.axiomFour hS (substFormula f ψ)
  | axiomW4 hS ψ => exact ModalProvable.axiomW4 hS (substFormula f ψ)
  | axiomL hS ψ => exact ModalProvable.axiomL hS (substFormula f ψ)
  | mp _ _ ih₁ ih₂ => exact ModalProvable.mp ih₁ ih₂
  | nec _ ih => exact ModalProvable.nec ih

end HilbertDerivedRules

section KripkeSoundness

variable {K : Type u} {W : Type w}

/-- Weak transitivity of an accessibility relation `R : SetRel W W`:
$(x, y) \in R \land (y, z) \in R \implies (x, z) \in R \lor x = z$. -/
def isWeaklyTrans (R : SetRel W W) : Prop :=
  ∀ ⦃x y z : W⦄, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R ∨ x = z

/-- Definitional expansion of `isWeaklyTrans`. -/
lemma isWeaklyTrans_def (R : SetRel W W) :
    isWeaklyTrans R = ∀ ⦃x y z : W⦄, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R ∨ x = z := rfl

/-- Unfolding characterization of `isWeaklyTrans`. -/
@[simp, grind =]
theorem isWeaklyTrans_iff {R : SetRel W W} :
    isWeaklyTrans R ↔ ∀ ⦃x y z : W⦄, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R ∨ x = z := Iff.rfl

private lemma validOnFrame_of_isPropTautology (R : SetRel W W) {φ : ModalFormula K}
    (htaut : IsPropTautology φ) : φ.ValidOnFrame R := by
  classical
  intro V w
  let v : ModalFormula K → Bool := fun ψ ↦ decide (ψ.Satisfies R V w)
  have hv : IsBoolValuation v := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [v]
    · simp [v]
    · intro α β; simp [v, Bool.decide_and]
    · intro α β; simp [v, Bool.decide_or]
    · intro α; simp [v]
  exact decide_eq_true_iff.mp (htaut v hv)

private lemma validOnFrame_axiomW4_of_isWeaklyTrans {R : SetRel W W}
    (hR : isWeaklyTrans R) (φ : ModalFormula K) :
    (φ.dia.dia.imp (φ.dia.or φ)).ValidOnFrame R := by
  intro V w
  rw [ModalFormula.satisfies_imp, ModalFormula.satisfies_dia, ModalFormula.satisfies_or,
    ModalFormula.satisfies_dia]
  rintro ⟨y, hwy, hy⟩
  obtain ⟨z, hyz, hz⟩ := ModalFormula.satisfies_dia.mp hy
  rcases hR hwy hyz with hwz | rfl
  · exact Or.inl ⟨z, hwz, hz⟩
  · exact Or.inr hz

private lemma validOnFrame_axiomL_of_finite_irrefl_trans [Finite W] {R : SetRel W W}
    [R.IsIrrefl] [R.IsTrans] (φ : ModalFormula K) :
    ((φ.box.imp φ).box.imp φ.box).ValidOnFrame R := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  intro V
  suffices h : ∀ (n : ℕ) (w : W),
      Fintype.card {u : W | (w, u) ∈ R} ≤ n → ((φ.box.imp φ).box.imp φ.box).Satisfies R V w from
    fun w ↦ h (Fintype.card {u : W | (w, u) ∈ R}) w le_rfl
  intro n
  induction n with
  | zero =>
    intro w hcard
    rw [ModalFormula.satisfies_imp, ModalFormula.satisfies_box]
    intro _ v hwv
    have hpos : 0 < Fintype.card {u : W | (w, u) ∈ R} :=
      Fintype.card_pos_iff.mpr ⟨⟨v, hwv⟩⟩
    omega
  | succ n ih =>
    intro w hcard
    rw [ModalFormula.satisfies_imp, ModalFormula.satisfies_box]
    intro hlob v hwv
    have hsub : {u : W | (v, u) ∈ R} ⊂ {u : W | (w, u) ∈ R} := by
      refine ⟨fun u hvu ↦ R.trans hwv hvu, fun hsup ↦ ?_⟩
      exact R.irrefl v (hsup hwv)
    have hlt : Fintype.card {u : W | (v, u) ∈ R} < Fintype.card {u : W | (w, u) ∈ R} :=
      Set.card_lt_card hsub
    have hv_lob : (φ.box.imp φ).box.Satisfies R V v := by
      rw [ModalFormula.satisfies_box]
      intro u hvu
      exact ModalFormula.satisfies_box.mp hlob u (R.trans hwv hvu)
    have hv_box : φ.box.Satisfies R V v :=
      ModalFormula.satisfies_imp.mp (ih v (by omega)) hv_lob
    exact ModalFormula.satisfies_imp.mp (ModalFormula.satisfies_box.mp hlob v hwv) hv_box

/-- Kripke frame soundness for $\mathsf{S4}$: every theorem of $\mathsf{S4}$ is valid on every
reflexive, transitive frame. -/
theorem validOnFrame_of_modalProvable_S4 (R : SetRel W W)
    [R.IsRefl] [R.IsTrans]
    {φ : ModalFormula K} (hφ : ModalProvable .S4 φ) : φ.ValidOnFrame R := by
  induction hφ with
  | taut htaut => exact validOnFrame_of_isPropTautology R htaut
  | boxDual ψ => intro V w; exact satisfies_biimp.mpr satisfies_boxDual.symm
  | diaDual ψ => intro V w; exact satisfies_biimp.mpr ModalFormula.satisfies_neg_box_neg.symm
  | axiomK α β => exact ModalFormula.validOnFrame_box_imp_dist R α β
  | axiomT _ ψ => exact ModalFormula.validOnFrame_axiomT_of_isRefl R ψ
  | axiomFour _ ψ => exact ModalFormula.validOnFrame_axiomFour_of_isTrans R ψ
  | axiomW4 hS => cases hS
  | axiomL hS => cases hS
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | nec _ ih => exact ih.box

/-- Kripke frame soundness for $\mathsf{K4}$: every theorem of $\mathsf{K4}$ is valid on every
transitive frame. -/
theorem validOnFrame_of_modalProvable_K4 (R : SetRel W W)
    [R.IsTrans]
    {φ : ModalFormula K} (hφ : ModalProvable .K4 φ) : φ.ValidOnFrame R := by
  induction hφ with
  | taut htaut => exact validOnFrame_of_isPropTautology R htaut
  | boxDual ψ => intro V w; exact satisfies_biimp.mpr satisfies_boxDual.symm
  | diaDual ψ => intro V w; exact satisfies_biimp.mpr ModalFormula.satisfies_neg_box_neg.symm
  | axiomK α β => exact ModalFormula.validOnFrame_box_imp_dist R α β
  | axiomT hS => cases hS
  | axiomFour _ ψ => exact ModalFormula.validOnFrame_axiomFour_of_isTrans R ψ
  | axiomW4 hS => cases hS
  | axiomL hS => cases hS
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | nec _ ih => exact ih.box

/-- Kripke frame soundness for $\mathsf{wK4}$: every theorem of $\mathsf{wK4}$ is valid on every
weakly transitive frame. -/
theorem validOnFrame_of_modalProvable_wK4 (R : SetRel W W)
    (hR : isWeaklyTrans R) {φ : ModalFormula K} (hφ : ModalProvable .wK4 φ) :
    φ.ValidOnFrame R := by
  induction hφ with
  | taut htaut => exact validOnFrame_of_isPropTautology R htaut
  | boxDual ψ => intro V w; exact satisfies_biimp.mpr satisfies_boxDual.symm
  | diaDual ψ => intro V w; exact satisfies_biimp.mpr ModalFormula.satisfies_neg_box_neg.symm
  | axiomK α β => exact ModalFormula.validOnFrame_box_imp_dist R α β
  | axiomT hS => cases hS
  | axiomFour hS => rcases hS with h | h <;> cases h
  | axiomW4 _ ψ => exact validOnFrame_axiomW4_of_isWeaklyTrans hR ψ
  | axiomL hS => cases hS
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | nec _ ih => exact ih.box

/-- Kripke frame soundness for $\mathsf{GL}$: every theorem of $\mathsf{GL}$ is valid on every
finite, irreflexive, transitive frame. -/
theorem validOnFrame_of_modalProvable_GL [Finite W] (R : SetRel W W)
    [R.IsIrrefl] [R.IsTrans]
    {φ : ModalFormula K} (hφ : ModalProvable .GL φ) : φ.ValidOnFrame R := by
  induction hφ with
  | taut htaut => exact validOnFrame_of_isPropTautology R htaut
  | boxDual ψ => intro V w; exact satisfies_biimp.mpr satisfies_boxDual.symm
  | diaDual ψ => intro V w; exact satisfies_biimp.mpr ModalFormula.satisfies_neg_box_neg.symm
  | axiomK α β => exact ModalFormula.validOnFrame_box_imp_dist R α β
  | axiomT hS => cases hS
  | axiomFour hS => rcases hS with h | h <;> cases h
  | axiomW4 hS => cases hS
  | axiomL _ ψ => exact validOnFrame_axiomL_of_finite_irrefl_trans ψ
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | nec _ ih => exact ih.box

end KripkeSoundness

end Papers.arxiv_2606_31885
