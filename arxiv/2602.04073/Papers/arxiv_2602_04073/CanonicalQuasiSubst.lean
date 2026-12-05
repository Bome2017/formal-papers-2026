module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Kocurek, James Walsh, Yale
   Weiss, "Incompleteness in Quantified Conditional Logic", arXiv:2602.04073,
   https://arxiv.org/abs/2602.04073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04073.DSDerivations
public import Mathlib.Basic.Countable.Defs
import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Equiv.List

/-!
# Simultaneous Substitution, Nested Generalization, and `CanSys`

Formalizes $\alpha$-equivalence, simultaneous capture-avoiding variable substitution closure,
admissibility of nested-conditional universal introduction for $\mathsf{QC2}$ and
$\mathsf{QC2_=}$, countability of `Formula s`, and the unified canonical-model interface
`CanSys` for Kocurek, Walsh, and Weiss (`arXiv:2602.04073v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_04073.Formula.AlphaEquiv.qc2_iff`, `QC2Proves.subst`,
  `Formula.AlphaEquiv.qc2Eq_iff`, `QC2EqProves.subst`,
  `Formula.AlphaEquiv.qc2c_iff`, `QC2cProves.subst`: $\alpha$-equivalence and simultaneous
  substitution closure.
* `Papers.arxiv_2602_04073.QC2Proves.allIntroNestedTop`,
  `Papers.arxiv_2602_04073.QC2EqProves.allIntroNestedTop`: nested-conditional universal
  introduction in $\mathsf{QC2}$ and $\mathsf{QC2_=}$.
* `Papers.arxiv_2602_04073.CanSys`, `qc2CanSys`, `qc2EqCanSys`, `qc2vCanSys`, `qc2cCanSys`:
  unified canonical-model interface and instances.
* `Papers.arxiv_2602_04073.instCountableFormula`: countability of `Formula s`.

## Source correspondence

* `arXiv:2602.04073v1`, `main.tex` lines 633–636.
* `arXiv:2602.04073v1`, `main.tex` lines 680–683.
* `arXiv:2602.04073v1`, `main.tex` lines 719–723.
-/

public section

namespace Papers.arxiv_2602_04073

/-! ### Equivalence Replacement, Simultaneous Substitution, and Nested Generalization -/

private theorem qc2Sys : C2Sys QC2Proves :=
  ⟨⟨QC2Proves.pl, QC2Proves.mp⟩, C2Proves.toQC2, QC2Proves.cnec⟩

private theorem qc2EqSys : C2Sys QC2EqProves :=
  ⟨⟨QC2EqProves.pl, QC2EqProves.mp⟩, C2Proves.toQC2Eq, QC2EqProves.cnec⟩

private theorem qc2cSys (vs : VarDomSig) : C2Sys (QC2cProves vs) :=
  ⟨⟨QC2cProves.pl, QC2cProves.mp⟩, C2Proves.toQC2c vs, QC2cProves.cnec⟩

private theorem qc2_all_imp_of_fresh {x₁ x₂ w : ℕ} {φ₁ φ₂ : Formula .base}
    (hw₁ : w ∉ φ₁.freeVars) (hw₂ : w ∉ φ₂.freeVars)
    (h : QC2Proves (.imp (φ₁.substSingle x₁ w) (φ₂.substSingle x₂ w))) :
    QC2Proves (.imp (.all x₁ φ₁) (.all x₂ φ₂)) :=
  QC2Proves.allIntro (fun hm ↦ hw₁ (Finset.mem_of_mem_erase (by simpa using hm)))
    (fun hm ↦ hw₂ (Finset.mem_of_mem_erase (by simpa using hm)))
    (qc2Sys.tr (.allElim x₁ w φ₁) h)

private theorem qc2Eq_all_imp_of_fresh {x₁ x₂ w : ℕ} {φ₁ φ₂ : Formula .withEq}
    (hw₁ : w ∉ φ₁.freeVars) (hw₂ : w ∉ φ₂.freeVars)
    (h : QC2EqProves (.imp (φ₁.substSingle x₁ w) (φ₂.substSingle x₂ w))) :
    QC2EqProves (.imp (.all x₁ φ₁) (.all x₂ φ₂)) :=
  QC2EqProves.allIntro (fun hm ↦ hw₁ (Finset.mem_of_mem_erase (by simpa using hm)))
    (fun hm ↦ hw₂ (Finset.mem_of_mem_erase (by simpa using hm)))
    (qc2EqSys.tr (.allElim x₁ w φ₁) h)

private theorem qc2c_all_imp_of_fresh {vs : VarDomSig} {x₁ x₂ w : ℕ}
    {φ₁ φ₂ : Formula vs.toLangSig} (hw₁ : w ∉ φ₁.freeVars) (hw₂ : w ∉ φ₂.freeVars)
    (h : QC2cProves vs (.imp (φ₁.substSingle x₁ w) (φ₂.substSingle x₂ w))) :
    QC2cProves vs (.imp (.all x₁ φ₁) (.all x₂ φ₂)) := by
  let S := qc2cSys vs
  have hstep := S.andImp (S.tr (.allElim x₁ w φ₁) h)
  rw [← Formula.nestedWould_nil (.imp (vs.exForm w) (φ₂.substSingle x₂ w))] at hstep
  simpa only [Formula.nestedWould_nil] using QC2cProves.allIntro (by simp)
    (fun hm ↦ hw₁ (Finset.mem_of_mem_erase (by simpa using hm)))
    (fun hm ↦ hw₂ (Finset.mem_of_mem_erase (by simpa using hm))) hstep

/-- Every $\alpha$-equivalent pair of $\mathcal{L}$-formulas is provably equivalent in
$\mathsf{QC2}$. -/
theorem Formula.AlphaEquiv.qc2_iff {φ₁ φ₂ : Formula .base} (h : Formula.AlphaEquiv φ₁ φ₂) :
    QC2Proves (φ₁.iff φ₂) :=
  qc2Sys.alphaEquivIff (fun hw₁ hw₂ himp _ ↦ qc2_all_imp_of_fresh hw₁ hw₂ himp) h

/-- Every $\alpha$-equivalent pair of $\mathcal{L}_=$-formulas is provably equivalent in
$\mathsf{QC2_=}$. -/
theorem Formula.AlphaEquiv.qc2Eq_iff {φ₁ φ₂ : Formula .withEq} (h : Formula.AlphaEquiv φ₁ φ₂) :
    QC2EqProves (φ₁.iff φ₂) :=
  qc2EqSys.alphaEquivIff (fun hw₁ hw₂ himp _ ↦ qc2Eq_all_imp_of_fresh hw₁ hw₂ himp) h

/-- Every $\alpha$-equivalent pair of $\mathcal{L}_{E/=}$-formulas is provably equivalent in
$\mathsf{QC2^c_{E/=}}$. -/
theorem Formula.AlphaEquiv.qc2c_iff {vs : VarDomSig} {φ₁ φ₂ : Formula vs.toLangSig}
    (h : Formula.AlphaEquiv φ₁ φ₂) : QC2cProves vs (φ₁.iff φ₂) :=
  (qc2cSys vs).alphaEquivIff (fun hw₁ hw₂ himp _ ↦ qc2c_all_imp_of_fresh hw₁ hw₂ himp) h

private theorem alphaEquiv_subst_fresh {s : LangSig} (ψ : Formula s) (σ : ℕ → ℕ)
    {x y : ℕ} (hy : y ∉ (ψ.freeVars.erase x).image σ) (w : ℕ) :
    Formula.AlphaEquiv ((ψ.subst (Function.update σ x y)).substSingle y w)
      (ψ.subst (Function.update σ x w)) := by
  rw [Formula.substSingle_def]
  refine Formula.alphaEquiv_subst_comp ψ (Function.update σ x y) (Function.update id y w)
    (Function.update σ x w) fun u hu ↦ ?_
  by_cases hux : u = x
  · subst hux; simp
  · have hne : σ u ≠ y := fun heq ↦
      hy (heq ▸ Finset.mem_image_of_mem σ (Finset.mem_erase.mpr ⟨hux, hu⟩))
    simp [Function.update_of_ne hux, Function.update_of_ne hne]

private theorem barcan_subst_helper {s : LangSig} {P : Formula s → Prop} (C : C2Sys P)
    (hae : ∀ {a b : Formula s}, Formula.AlphaEquiv a b → P (a.iff b))
    (hbarcan : ∀ {z : ℕ} {α β : Formula s},
      z ∉ α.freeVars → P (.imp (.all z (.would α β)) (.would α (.all z β))))
    {x : ℕ} {φ ψ : Formula s} (hx : x ∉ φ.freeVars) (σ : ℕ → ℕ) :
    P ((Formula.imp (.all x (.would φ ψ)) (.would φ (.all x ψ))).subst σ) := by
  simp only [Formula.subst_imp, Formula.subst_would]
  rw [Formula.subst_all, Formula.subst_all, Formula.subst_would]
  set x₁ := Formula.freshBoundVar σ x (.would φ ψ)
  let σ₁ := Function.update σ x x₁
  set x₂ := Formula.freshBoundVar σ x ψ
  let σ₂ := Function.update σ x x₂
  have hφ₁ : φ.subst σ₁ = φ.subst σ := Formula.subst_congr fun u hu ↦
    Function.update_of_ne (by rintro rfl; exact hx hu) x₁ σ
  rw [hφ₁]
  have hx₁_img : x₁ ∉ (ψ.freeVars.erase x).image σ := fun hm ↦
    Formula.freshBoundVar_notMem_image σ x (.would φ ψ) (by
      rcases Finset.mem_image.mp hm with ⟨u, hu, heq⟩
      dsimp only [x₁] at heq
      rw [Formula.freeVars_would, ← heq]
      exact Finset.mem_image_of_mem σ (Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hu).1, Finset.mem_union_right _ (Finset.mem_erase.mp hu).2⟩))
  have hx₁φ : x₁ ∉ (φ.subst σ).freeVars := fun hm ↦ by
    rw [Formula.freeVars_subst] at hm
    rcases Finset.mem_image.mp hm with ⟨u, hu, heq⟩
    refine Formula.freshBoundVar_notMem_image σ x (.would φ ψ) ?_
    dsimp only [x₁] at heq
    rw [Formula.freeVars_would, ← heq]
    exact Finset.mem_image_of_mem σ (Finset.mem_erase.mpr
      ⟨by rintro rfl; exact hx hu, Finset.mem_union_left _ hu⟩)
  let avoid := (φ.subst σ).freeVars ∪ (ψ.freeVars.erase x).image σ
  let z := extFresh 0 avoid
  have hnot := extFresh_notMem 0 avoid
  have hzφ : z ∉ (φ.subst σ).freeVars := fun hm ↦
    hnot z (Finset.mem_union_left _ hm) rfl
  have hzψ : z ∉ (ψ.freeVars.erase x).image σ := fun hm ↦
    hnot z (Finset.mem_union_right _ hm) rfl
  let τ := Function.update σ x z
  have hae_lhs : Formula.AlphaEquiv (.all x₁ (.would (φ.subst σ) (ψ.subst σ₁)))
      (.all z (.would (φ.subst σ) (ψ.subst τ))) := by
    refine .all 0 fun w _ ↦ ?_
    rw [Formula.substSingle_def, Formula.substSingle_def, Formula.subst_would,
      Formula.subst_would]
    have h1 : (φ.subst σ).subst (Function.update id x₁ w) = φ.subst σ :=
      (Formula.subst_congr fun u hu ↦
        Function.update_of_ne (by rintro rfl; exact hx₁φ hu) w id).trans (Formula.subst_id _)
    have h2 : (φ.subst σ).subst (Function.update id z w) = φ.subst σ :=
      (Formula.subst_congr fun u hu ↦
        Function.update_of_ne (by rintro rfl; exact hzφ hu) w id).trans (Formula.subst_id _)
    rw [h1, h2, ← Formula.substSingle_def, ← Formula.substSingle_def]
    exact .would (.refl _) ((alphaEquiv_subst_fresh ψ σ hx₁_img w).trans
      (alphaEquiv_subst_fresh ψ σ hzψ w).symm)
  have hae_rhs : Formula.AlphaEquiv (.all z (ψ.subst τ)) (.all x₂ (ψ.subst σ₂)) := by
    refine .all 0 fun w _ ↦ ?_
    exact (alphaEquiv_subst_fresh ψ σ hzψ w).trans
      (Formula.alphaEquiv_subst_substSingle ψ σ x w).symm
  exact C.tr (C.iffMp1 (hae hae_lhs)) (C.tr (hbarcan hzφ)
    (C.iffMp1 (C.iffWould (C.iffRefl _) (hae hae_rhs))))

private theorem qc2Eq_eq_symm (a b : ℕ) :
    QC2EqProves (.imp (.eqPred a b) (.eqPred b a)) := by
  have hsub := QC2EqProves.eqSubst a b (.eqPred b a)
  have heq : (Formula.eqPred b a).substSingle a b = .eqPred b b := by
    rw [Formula.substSingle_def, Formula.subst_eqPred]; by_cases hab : b = a <;> simp [hab]
  rw [heq] at hsub
  exact qc2EqSys.ctxMP (qc2EqSys.wk (.eqPred a b) (.eqRefl b)) (qc2EqSys.ctxIffMp2 hsub)

private theorem qc2c_eq_symm (a b : ℕ) :
    QC2cProves .withEq (.imp (.eqPred a b) (.eqPred b a)) := by
  let S := qc2cSys .withEq
  have hsub := QC2cProves.idExtra (.eqSubst a b (.eqPred b a))
  have heq : (Formula.eqPred b a).substSingle a b = .eqPred b b := by
    rw [Formula.substSingle_def, Formula.subst_eqPred]; by_cases hab : b = a <;> simp [hab]
  rw [heq] at hsub
  exact S.ctxMP (S.wk (.eqPred a b) (.idExtra (.eqRefl b))) (S.ctxIffMp2 hsub)

private theorem qc2Eq_subst_eqSubst (x y : ℕ) (φ : Formula .withEq) (σ : ℕ → ℕ) :
    QC2EqProves ((Formula.imp (.eqPred x y) (φ.iff (φ.substSingle x y))).subst σ) := by
  let υ := Function.update (id : ℕ → ℕ) (σ y) (σ x)
  have hae : Formula.AlphaEquiv ((φ.subst σ).substSingle (σ y) (σ x))
      (((φ.substSingle x y).subst σ).substSingle (σ y) (σ x)) := by
    rw [Formula.substSingle_def, Formula.substSingle_def, Formula.substSingle_def]
    have hc1 := Formula.alphaEquiv_subst_comp φ σ υ (υ ∘ σ) fun _ _ ↦ rfl
    have hc2 := Formula.alphaEquiv_subst_comp (φ.subst (Function.update id x y)) σ υ
      (υ ∘ σ) fun _ _ ↦ rfl
    have hc3 := Formula.alphaEquiv_subst_comp φ (Function.update id x y) (υ ∘ σ)
      (υ ∘ σ) fun u _ ↦ by
        by_cases hux : u = x
        · subst hux; dsimp [Function.comp, υ]; by_cases hsxy : σ u = σ y <;> simp [hsxy]
        · simp [Function.update_of_ne hux]
    exact hc1.trans (hc2.trans hc3).symm
  have hmain : QC2EqProves (.imp (.eqPred (σ x) (σ y))
      ((φ.subst σ).iff ((φ.substSingle x y).subst σ))) :=
    qc2EqSys.tr (qc2Eq_eq_symm (σ x) (σ y)) (qc2EqSys.ctxIffTrans
      (qc2EqSys.ctxIffTrans (.eqSubst (σ y) (σ x) (φ.subst σ)) (qc2EqSys.wk _ hae.qc2Eq_iff))
      (qc2EqSys.ctxIffSymm (.eqSubst (σ y) (σ x) ((φ.substSingle x y).subst σ))))
  simpa [Formula.subst_imp, Formula.subst_eqPred, Formula.subst_iff] using hmain

private theorem allElim_gc_subst {s : LangSig} {P : Formula s → Prop} (C : C2Sys P)
    (hae : ∀ {a b : Formula s}, Formula.AlphaEquiv a b → P (a.iff b))
    (hallElim : ∀ u v ψ, P (.imp (.all u ψ) (ψ.substSingle u v)))
    (x y : ℕ) (φ : Formula s) (σ : ℕ → ℕ) :
    P ((Formula.imp (.all x φ) (φ.substSingle x y)).subst σ) := by
  simp only [Formula.subst_imp]
  set x' := Formula.freshBoundVar σ x φ
  let σ' := Function.update σ x x'
  rw [Formula.subst_all]
  have hl1 := Formula.alphaEquiv_subst_substSingle φ σ x (σ y)
  have hl2 := Formula.alphaEquiv_subst_comp φ (Function.update id x y) σ
    (Function.update σ x (σ y)) fun u _ ↦ by by_cases hux : u = x <;> simp [hux]
  rw [Formula.substSingle_def (φ := φ)]
  exact C.tr (hallElim x' (σ y) (φ.subst σ')) (C.iffMp1 (hae (hl1.trans hl2.symm)))

private theorem allIntro_gc_subst {s : LangSig} {P : Formula s → Prop} (C : C2Sys P)
    (hae : ∀ {a b : Formula s}, Formula.AlphaEquiv a b → P (a.iff b))
    (hallIntro : ∀ {u v : ℕ} {χ α : Formula s},
      v ∉ χ.freeVars → v ∉ (Formula.all u α).freeVars →
      P (.imp χ (α.substSingle u v)) → P (.imp χ (.all u α)))
    {x y : ℕ} {ψ φ : Formula s} (hyψ : y ∉ ψ.freeVars) (hyφ : y ∉ (Formula.all x φ).freeVars)
    (hprem : ∀ τ : ℕ → ℕ, P ((Formula.imp ψ (φ.substSingle x y)).subst τ)) (σ : ℕ → ℕ) :
    P ((Formula.imp ψ (.all x φ)).subst σ) := by
  simp only [Formula.subst_imp]
  set x' := Formula.freshBoundVar σ x φ
  let σ' := Function.update σ x x'
  rw [Formula.subst_all]
  let avoid := (ψ.subst σ).freeVars ∪ (Formula.all x' (φ.subst σ')).freeVars
  let z := extFresh 0 avoid
  have hnot := extFresh_notMem 0 avoid
  have hzψ : z ∉ (ψ.subst σ).freeVars := fun hm ↦ hnot z (Finset.mem_union_left _ hm) rfl
  have hzφ : z ∉ (Formula.all x' (φ.subst σ')).freeVars := fun hm ↦
    hnot z (Finset.mem_union_right _ hm) rfl
  let τ := Function.update σ y z
  have hp := hprem τ
  simp only [Formula.subst_imp] at hp
  have hψeq : ψ.subst τ = ψ.subst σ := Formula.subst_congr fun u hu ↦
    Function.update_of_ne (by rintro rfl; exact hyψ hu) z σ
  rw [hψeq] at hp
  rw [Formula.freeVars_all] at hyφ
  have hl1 := Formula.alphaEquiv_subst_comp φ (Function.update id x y) τ
    (Function.update σ x z) fun u hu ↦ by
      by_cases hux : u = x
      · subst hux; simp [τ]
      · have huy : u ≠ y := by rintro rfl; exact hyφ (Finset.mem_erase.mpr ⟨hux, hu⟩)
        simp [τ, Function.update_of_ne hux, Function.update_of_ne huy]
  rw [Formula.substSingle_def (φ := φ)] at hp
  have hrhs := hae (hl1.trans (Formula.alphaEquiv_subst_substSingle φ σ x z).symm)
  exact hallIntro hzψ hzφ (C.tr hp (C.iffMp1 hrhs))

private theorem c2_subst_cso {s : LangSig} {P : Formula s → Prop} (C : C2Sys P)
    (α β γ : Formula s) (σ : ℕ → ℕ) :
    P ((Formula.imp ((Formula.would α β).and ((Formula.would β α).and (.would α γ)))
      (.would β γ)).subst σ) := by
  simp only [Formula.subst_imp, Formula.subst_and, Formula.subst_would]
  exact C.c2 (.cso (α.subst σ) (β.subst σ) (γ.subst σ))

private theorem c2_subst_cen {s : LangSig} {P : Formula s → Prop} (C : C2Sys P)
    (α β : Formula s) (σ : ℕ → ℕ) :
    P ((Formula.imp (.would α β) (.imp α β)).subst σ) := by
  simp only [Formula.subst_imp, Formula.subst_would]
  exact C.c2 (.cen (α.subst σ) (β.subst σ))

private theorem c2_subst_cem {s : LangSig} {P : Formula s → Prop} (C : C2Sys P)
    (α β : Formula s) (σ : ℕ → ℕ) :
    P (((Formula.would α β).or (.would α (.neg β))).subst σ) := by
  simp only [Formula.subst_or, Formula.subst_would, Formula.subst_neg]
  exact C.c2 (.cem (α.subst σ) (β.subst σ))

private theorem c2_subst_cnec {s : LangSig} {P : Formula s → Prop} (C : C2Sys P)
    (α : Formula s) (ψs : List (Formula s)) (χ : Formula s) (σ : ℕ → ℕ)
    (hprem : P ((Formula.imp (Formula.conjList ψs) χ).subst σ)) :
    P ((Formula.imp (Formula.conjList (ψs.map (Formula.would α))) (.would α χ)).subst σ) := by
  simp only [Formula.subst_imp, Formula.subst_conjList, Formula.subst_would]
  rw [Formula.subst_imp, Formula.subst_conjList] at hprem
  have hmap : (ψs.map (Formula.would α)).map (Formula.subst σ) =
      (ψs.map (Formula.subst σ)).map (Formula.would (α.subst σ)) := by
    rw [List.map_map, List.map_map]; exact List.map_congr_left fun _ _ ↦ by simp
  rw [hmap]; exact C.cnec (α.subst σ) (ψs.map (.subst σ)) (χ.subst σ) hprem

/-- Admissibility of simultaneous capture-avoiding substitution in $\mathsf{QC2}$. -/
theorem QC2Proves.subst {ψ : Formula .base} (h : QC2Proves ψ) (σ : ℕ → ℕ) :
    QC2Proves (ψ.subst σ) := by
  induction h generalizing σ with
  | pl hp => exact .pl (hp.subst σ)
  | idAx φ => rw [Formula.subst_would]; exact .idAx (φ.subst σ)
  | cso α β γ => exact c2_subst_cso qc2Sys α β γ σ
  | cen α β => exact c2_subst_cen qc2Sys α β σ
  | cem α β => exact c2_subst_cem qc2Sys α β σ
  | allElim x y φ => exact allElim_gc_subst qc2Sys Formula.AlphaEquiv.qc2_iff .allElim x y φ σ
  | barcan hx => exact barcan_subst_helper qc2Sys Formula.AlphaEquiv.qc2_iff .barcan hx σ
  | mp _ _ ih₁ ih₂ => have h2 := ih₂ σ; rw [Formula.subst_imp] at h2; exact .mp (ih₁ σ) h2
  | cnec α ψs χ _ ih => exact c2_subst_cnec qc2Sys α ψs χ σ (ih σ)
  | allIntro hyψ hyφ _ ih =>
      exact allIntro_gc_subst qc2Sys Formula.AlphaEquiv.qc2_iff .allIntro hyψ hyφ ih σ

/-- Admissibility of simultaneous capture-avoiding substitution in $\mathsf{QC2_=}$. -/
theorem QC2EqProves.subst {ψ : Formula .withEq} (h : QC2EqProves ψ) (σ : ℕ → ℕ) :
    QC2EqProves (ψ.subst σ) := by
  induction h generalizing σ with
  | pl hp => exact .pl (hp.subst σ)
  | idAx φ => rw [Formula.subst_would]; exact .idAx (φ.subst σ)
  | cso α β γ => exact c2_subst_cso qc2EqSys α β γ σ
  | cen α β => exact c2_subst_cen qc2EqSys α β σ
  | cem α β => exact c2_subst_cem qc2EqSys α β σ
  | allElim x y φ => exact allElim_gc_subst qc2EqSys Formula.AlphaEquiv.qc2Eq_iff .allElim x y φ σ
  | barcan hx => exact barcan_subst_helper qc2EqSys Formula.AlphaEquiv.qc2Eq_iff .barcan hx σ
  | eqRefl x => rw [Formula.subst_eqPred]; exact .eqRefl (σ x)
  | eqSubst x y φ => exact qc2Eq_subst_eqSubst x y φ σ
  | necNeq x y =>
      simp only [Formula.subst_imp, Formula.subst_neg, Formula.subst_nec, Formula.subst_eqPred]
      exact .necNeq (σ x) (σ y)
  | mp _ _ ih₁ ih₂ => have h2 := ih₂ σ; rw [Formula.subst_imp] at h2; exact .mp (ih₁ σ) h2
  | cnec α ψs χ _ ih => exact c2_subst_cnec qc2EqSys α ψs χ σ (ih σ)
  | allIntro hyψ hyφ _ ih =>
      exact allIntro_gc_subst qc2EqSys Formula.AlphaEquiv.qc2Eq_iff .allIntro hyψ hyφ ih σ

private theorem qc2cEq_cast {φ ψ : Formula .withEq} (h : φ = ψ)
    (hp : QC2cProves .withEq ψ) : QC2cProves .withEq φ := h ▸ hp

/-- Admissibility of simultaneous capture-avoiding substitution in $\mathsf{QC2^c_{E/=}}$. -/
theorem QC2cProves.subst {vs : VarDomSig} {ψ : Formula vs.toLangSig}
    (h : QC2cProves vs ψ) (σ : ℕ → ℕ) : QC2cProves vs (ψ.subst σ) := by
  let S := qc2cSys vs
  induction h generalizing σ with
  | pl hp => exact .pl (hp.subst σ)
  | idAx φ => rw [Formula.subst_would]; exact .idAx (φ.subst σ)
  | cso α β γ => exact c2_subst_cso S α β γ σ
  | cen α β => exact c2_subst_cen S α β σ
  | cem α β => exact c2_subst_cem S α β σ
  | allElim x y φ =>
      simp only [Formula.subst_imp, Formula.subst_and]
      set x' := Formula.freshBoundVar σ x φ; let σ' := Function.update σ x x'
      rw [Formula.subst_all]
      have hl1 := Formula.alphaEquiv_subst_substSingle φ σ x (σ y)
      have hl2 := Formula.alphaEquiv_subst_comp φ (Function.update id x y) σ
        (Function.update σ x (σ y)) fun u _ ↦ by by_cases hux : u = x <;> simp [hux]
      rw [Formula.substSingle_def (φ := φ)]
      have hrhs := (hl1.trans hl2.symm).qc2c_iff (vs := vs)
      have hstep1 := QC2cProves.mp (vs.alphaEquiv_subst_exForm σ y).symm.qc2c_iff
        (.mp (.allElim x' (σ y) (φ.subst σ')) (S.taut
          (.imp (.imp (.and .v0 .v1) .v2) (.imp (.iff .v1 .v3) (.imp (.and .v0 .v3) .v2)))
          (.all x' (φ.subst σ')) (vs.exForm (σ y)) ((φ.subst σ').substSingle x' (σ y))
          ((vs.exForm y).subst σ)))
      exact S.tr hstep1 (S.iffMp1 hrhs)
  | nondec x =>
      simp only [Formula.subst_imp, Formula.subst_nec]
      have hex := (vs.alphaEquiv_subst_exForm σ x).qc2c_iff
      have hnec := S.iffWould (S.iffNeg hex) (S.iffRefl .bot)
      rw [← Formula.nec_def, ← Formula.nec_def] at hnec
      exact S.tr (S.iffMp1 hex) (S.tr (.nondec (σ x)) (S.iffMp2 hnec))
  | noninc x =>
      simp only [Formula.subst_imp, Formula.subst_neg, Formula.subst_nec]
      have hex := S.iffNeg (vs.alphaEquiv_subst_exForm σ x).qc2c_iff
      have hnec := S.iffWould (S.iffNeg hex) (S.iffRefl .bot)
      rw [← Formula.nec_def, ← Formula.nec_def] at hnec
      exact S.tr (S.iffMp1 hex) (S.tr (.noninc (σ x)) (S.iffMp2 hnec))
  | idExtra hex => cases hex with
    | eqRefl x => exact qc2cEq_cast (Formula.subst_eqPred σ x x) (.idExtra (.eqRefl _))
    | necNeq x y =>
        exact qc2cEq_cast (by
          change ((Formula.imp (.neg (.eqPred x y)) (.nec (.neg (.eqPred x y)))).subst σ) = _
          simp only [Formula.subst_imp, Formula.subst_neg, Formula.subst_nec,
            Formula.subst_eqPred]; rfl) (.idExtra (.necNeq (σ x) (σ y)))
    | eqSubst x y φ =>
        let φ' : Formula .withEq := φ; let υ := Function.update (id : ℕ → ℕ) (σ y) (σ x)
        have hae : Formula.AlphaEquiv ((φ'.subst σ).substSingle (σ y) (σ x))
            (((φ'.substSingle x y).subst σ).substSingle (σ y) (σ x)) := by
          rw [Formula.substSingle_def, Formula.substSingle_def, Formula.substSingle_def]
          have hc1 := Formula.alphaEquiv_subst_comp φ' σ υ (υ ∘ σ) fun _ _ ↦ rfl
          have hc2 := Formula.alphaEquiv_subst_comp (φ'.subst (Function.update id x y)) σ υ
            (υ ∘ σ) fun _ _ ↦ rfl
          have hc3 := Formula.alphaEquiv_subst_comp φ' (Function.update id x y) (υ ∘ σ)
            (υ ∘ σ) fun u _ ↦ by
              by_cases hux : u = x
              · subst hux; dsimp [Function.comp, υ]; by_cases hsxy : σ u = σ y <;> simp [hsxy]
              · simp [Function.update_of_ne hux]
          exact hc1.trans (hc2.trans hc3).symm
        let E := qc2cSys .withEq
        have hmain : QC2cProves .withEq (.imp (.eqPred (σ x) (σ y))
            ((φ'.subst σ).iff ((φ'.substSingle x y).subst σ))) :=
          E.tr (qc2c_eq_symm (σ x) (σ y)) (E.ctxIffTrans
            (E.ctxIffTrans (.idExtra (.eqSubst (σ y) (σ x) (φ'.subst σ))) (E.wk _ hae.qc2c_iff))
            (E.ctxIffSymm (.idExtra (.eqSubst (σ y) (σ x) ((φ'.substSingle x y).subst σ)))))
        exact qc2cEq_cast (by
          change ((Formula.imp (.eqPred x y) (φ'.iff (φ'.substSingle x y))).subst σ) = _
          simp only [Formula.subst_imp, Formula.subst_eqPred, Formula.subst_iff]; rfl) hmain
  | mp _ _ ih₁ ih₂ => have h2 := ih₂ σ; rw [Formula.subst_imp] at h2; exact .mp (ih₁ σ) h2
  | cnec α ψs χ _ ih => exact c2_subst_cnec S α ψs χ σ (ih σ)
  | @allIntro x y χ αs φ hyα hyχ hyφ _ ih =>
      simp only [Formula.subst_imp, Formula.subst_nestedWould]
      set x' := Formula.freshBoundVar σ x φ; let σ' := Function.update σ x x'
      rw [Formula.subst_all]
      let avoid := ((χ.subst σ).freeVars ∪ (Formula.all x' (φ.subst σ')).freeVars) ∪
        (Formula.conjList (αs.map (Formula.subst σ))).freeVars
      let z := extFresh 0 avoid; have hnot := extFresh_notMem 0 avoid
      have hzχ : z ∉ (χ.subst σ).freeVars := fun hm ↦
        hnot z (Finset.mem_union_left _ (Finset.mem_union_left _ hm)) rfl
      have hzφ : z ∉ (Formula.all x' (φ.subst σ')).freeVars := fun hm ↦
        hnot z (Finset.mem_union_left _ (Finset.mem_union_right _ hm)) rfl
      have hzα : ∀ β ∈ αs.map (Formula.subst σ), z ∉ β.freeVars := fun _ hβ hm ↦
        hnot z (Finset.mem_union_right _ (subset_freeVars_conjList hβ hm)) rfl
      let τ := Function.update σ y z
      have hprem := ih τ; simp only [Formula.subst_imp, Formula.subst_nestedWould] at hprem
      have hχeq : χ.subst τ = χ.subst σ := Formula.subst_congr fun u hu ↦
        Function.update_of_ne (by rintro rfl; exact hyχ hu) z σ
      have hαeq : αs.map (Formula.subst τ) = αs.map (Formula.subst σ) :=
        List.map_congr_left fun α hα ↦ Formula.subst_congr fun u hu ↦
          Function.update_of_ne (by rintro rfl; exact hyα α hα hu) z σ
      rw [hχeq, hαeq] at hprem
      have hex : QC2cProves vs (((vs.exForm y).subst τ).iff (vs.exForm z)) := by
        simpa [τ] using (vs.alphaEquiv_subst_exForm τ y).qc2c_iff
      have hrhs : QC2cProves vs
          (((φ.substSingle x y).subst τ).iff ((φ.subst σ').substSingle x' z)) := by
        rw [Formula.substSingle_def]; rw [Formula.freeVars_all] at hyφ
        have hl1 := Formula.alphaEquiv_subst_comp φ (Function.update id x y) τ
          (Function.update σ x z) fun u hu ↦ by
            by_cases hux : u = x
            · subst hux; simp [τ]
            · have huy : u ≠ y := by rintro rfl; exact hyφ (Finset.mem_erase.mpr ⟨hux, hu⟩)
              simp [τ, Function.update_of_ne hux, Function.update_of_ne huy]
        exact (hl1.trans (Formula.alphaEquiv_subst_substSingle φ σ x z).symm).qc2c_iff
      exact .allIntro hzα hzχ hzφ (S.tr hprem
        (S.nestedWouldMono (αs.map (Formula.subst σ)) (S.iffMp1 (S.iffImp hex hrhs))))

private theorem barcanNestedWould_local {s : LangSig} {P : Formula s → Prop} (C : C2Sys P)
    (hbarcan : ∀ {x : ℕ} {α β : Formula s},
      x ∉ α.freeVars → P (.imp (.all x (.would α β)) (.would α (.all x β))))
    {x : ℕ} : ∀ {αs : List (Formula s)}, (∀ α ∈ αs, x ∉ α.freeVars) → (φ : Formula s) →
      P (.imp (.all x (Formula.nestedWould αs φ)) (Formula.nestedWould αs (.all x φ)))
  | [], _, φ => by simp only [Formula.nestedWould_nil]; exact C.id (.all x φ)
  | α :: αs, hx, φ => by
      simp only [Formula.nestedWould_cons]
      exact C.tr (hbarcan (hx α List.mem_cons_self))
        (C.mono α (barcanNestedWould_local C hbarcan
          (fun β hβ ↦ hx β (List.mem_cons_of_mem α hβ)) φ))

private theorem allIntroNestedTop_helper {s : LangSig} {P : Formula s → Prop} (C : C2Sys P)
    (hallElim : ∀ u v ψ, P (.imp (.all u ψ) (ψ.substSingle u v)))
    (hbarcan : ∀ {z : ℕ} {α β : Formula s},
      z ∉ α.freeVars → P (.imp (.all z (.would α β)) (.would α (.all z β))))
    (hallIntro : ∀ {u v : ℕ} {χ α : Formula s},
      v ∉ χ.freeVars → v ∉ (Formula.all u α).freeVars →
      P (.imp χ (α.substSingle u v)) → P (.imp χ (.all u α)))
    {x y : ℕ} {ψ : Formula s} {αs : List (Formula s)} {φ : Formula s}
    (hyα : ∀ α ∈ αs, y ∉ α.freeVars) (hyψ : y ∉ ψ.freeVars)
    (hyφ : y ∉ (Formula.all x φ).freeVars)
    (h : P (.imp ψ (Formula.nestedWould αs (.imp .top (φ.substSingle x y))))) :
    P (.imp ψ (Formula.nestedWould αs (.all x φ))) := by
  have h1 : P (.imp ψ ((Formula.nestedWould αs (φ.substSingle x y)).substSingle y y)) := by
    rw [Formula.substSingle_self]
    exact C.tr h (C.nestedWouldMono αs (C.mp C.top (C.taut
      (.imp .v0 (.imp (.imp .v0 .v1) .v1)) .top (φ.substSingle x y))))
  have h2 := hallIntro hyψ (by simp) h1
  have h3 := barcanNestedWould_local C hbarcan hyα (φ.substSingle x y)
  have helim := hallElim y y (φ.substSingle x y)
  rw [Formula.substSingle_self] at helim
  have h4 := C.nestedWouldMono αs (hallIntro (by simp) hyφ helim)
  exact C.tr h2 (C.tr h3 h4)

/-- Admissibility of nested-conditional universal introduction in $\mathsf{QC2}$. -/
theorem QC2Proves.allIntroNestedTop {x y : ℕ} {ψ : Formula .base}
    {αs : List (Formula .base)} {φ : Formula .base}
    (hyα : ∀ α ∈ αs, y ∉ α.freeVars) (hyψ : y ∉ ψ.freeVars)
    (hyφ : y ∉ (Formula.all x φ).freeVars)
    (h : QC2Proves (.imp ψ (Formula.nestedWould αs (.imp .top (φ.substSingle x y))))) :
    QC2Proves (.imp ψ (Formula.nestedWould αs (.all x φ))) :=
  allIntroNestedTop_helper qc2Sys .allElim .barcan .allIntro hyα hyψ hyφ h

/-- Admissibility of nested-conditional universal introduction in $\mathsf{QC2_=}$. -/
theorem QC2EqProves.allIntroNestedTop {x y : ℕ} {ψ : Formula .withEq}
    {αs : List (Formula .withEq)} {φ : Formula .withEq}
    (hyα : ∀ α ∈ αs, y ∉ α.freeVars) (hyψ : y ∉ ψ.freeVars)
    (hyφ : y ∉ (Formula.all x φ).freeVars)
    (h : QC2EqProves (.imp ψ (Formula.nestedWould αs (.imp .top (φ.substSingle x y))))) :
    QC2EqProves (.imp ψ (Formula.nestedWould αs (.all x φ))) :=
  allIntroNestedTop_helper qc2EqSys .allElim .barcan .allIntro hyα hyψ hyφ h

/-! ### Unified Canonical Model Interface (`CanSys`) -/

/-- Unified proof-system interface supporting the Henkin Lindenbaum construction and canonical
Stalnakerian quasi-selection model across $\mathsf{QC2}$, $\mathsf{QC2_=}$,
$\mathsf{QC2^v_{E/=}}$, and $\mathsf{QC2^c_{E/=}}$. -/
structure CanSys (s : LangSig) (P : Formula s → Prop) where
  /-- Propositional conditional system $\mathsf{C2}$. -/
  c2 : C2Sys P
  /-- Existence formula $E(x)$ (`fun _ ↦ .top` when `isGlobConst`, else `vs.exForm`). -/
  exForm : ℕ → Formula s
  /-- Whether the system characterizes globally constant domains. -/
  isGlobConst : Bool
  /-- Whether the system enforces locally constant domain axioms. -/
  isLocConst : Prop
  /-- Globally constant systems set `exForm x = .top`. -/
  globConst_exForm : isGlobConst = true → ∀ x, exForm x = .top
  /-- Universal elimination $(\forall x\,\phi \wedge E(y)) \supset \phi[y/x]$. -/
  allElim : ∀ x y φ, P (.imp ((Formula.all x φ).and (exForm y)) (φ.substSingle x y))
  /-- Nested-conditional universal introduction rule. -/
  allIntro : ∀ {x y : ℕ} {ψ : Formula s} {αs : List (Formula s)} {φ : Formula s},
    (∀ α ∈ αs, y ∉ α.freeVars) → y ∉ ψ.freeVars → y ∉ (Formula.all x φ).freeVars →
    P (.imp ψ (Formula.nestedWould αs (.imp (exForm y) (φ.substSingle x y)))) →
    P (.imp ψ (Formula.nestedWould αs (.all x φ)))
  /-- Simultaneous variable substitution admissibility. -/
  subst : ∀ {φ : Formula s}, P φ → ∀ σ : ℕ → ℕ, P (φ.subst σ)
  /-- Provable equivalence of $\alpha$-equivalent formulas. -/
  alphaEquiv : ∀ {φ₁ φ₂ : Formula s}, Formula.AlphaEquiv φ₁ φ₂ → P (φ₁.iff φ₂)
  /-- Substitution compatibility of `exForm` up to $\alpha$-equivalence. -/
  exForm_subst_alphaEquiv : ∀ (σ : ℕ → ℕ) (y : ℕ),
    Formula.AlphaEquiv ((exForm y).subst σ) (exForm (σ y))
  /-- Reflexivity of equality when `s = .withEq`. -/
  eqRefl : ∀ (hs : s = .withEq) (x : ℕ), P (hs ▸ .eqPred x x)
  /-- Substitution of equals when `s = .withEq`. -/
  eqSubst : ∀ (hs : s = .withEq) (x y : ℕ) (φ : Formula .withEq),
    P (hs ▸ .imp (.eqPred x y) (φ.iff (φ.substSingle x y)))
  /-- Necessity of non-identity when `s = .withEq`. -/
  necNeq : ∀ (hs : s = .withEq) (x y : ℕ),
    P (hs ▸ .imp (.neg (.eqPred x y)) (.nec (.neg (.eqPred x y))))
  /-- Locally non-decreasing existence axiom when `isLocConst`. -/
  nondec : isLocConst → ∀ x, P (.imp (exForm x) (.nec (exForm x)))
  /-- Locally non-increasing existence axiom when `isLocConst`. -/
  noninc : isLocConst → ∀ x, P (.imp (.neg (exForm x)) (.nec (.neg (exForm x))))
  /-- Over $\mathcal{L}_E$, `isGlobConst = false` and `exForm x = .exPred x`. -/
  withE_exForm : ∀ (hs : s = .withE) (x : ℕ), isGlobConst = false ∧ exForm x = hs ▸ .exPred x

/-- Canonical interface for $\mathsf{QC2}$. -/
def qc2CanSys : CanSys .base QC2Proves where
  c2 := qc2Sys
  exForm _ := .top
  isGlobConst := true
  isLocConst := False
  globConst_exForm _ _ := rfl
  allElim x y φ := QC2Proves.mp (.allElim x y φ)
    (qc2Sys.taut (.imp (.imp .v0 .v1) (.imp (.and .v0 .top) .v1)) (.all x φ) (φ.substSingle x y))
  allIntro hyα hyψ hyφ h := QC2Proves.allIntroNestedTop hyα hyψ hyφ h
  subst h σ := h.subst σ
  alphaEquiv h := h.qc2_iff
  exForm_subst_alphaEquiv _ _ := by rw [Formula.subst_top]; exact .refl _
  eqRefl hs := nomatch hs
  eqSubst hs := nomatch hs
  necNeq hs := nomatch hs
  nondec h := False.elim h
  noninc h := False.elim h
  withE_exForm hs := nomatch hs

/-- Canonical interface for $\mathsf{QC2_=}$. -/
def qc2EqCanSys : CanSys .withEq QC2EqProves where
  c2 := qc2EqSys
  exForm _ := .top
  isGlobConst := true
  isLocConst := False
  globConst_exForm _ _ := rfl
  allElim x y φ := QC2EqProves.mp (.allElim x y φ)
    (qc2EqSys.taut (.imp (.imp .v0 .v1) (.imp (.and .v0 .top) .v1))
      (.all x φ) (φ.substSingle x y))
  allIntro hyα hyψ hyφ h := QC2EqProves.allIntroNestedTop hyα hyψ hyφ h
  subst h σ := h.subst σ
  alphaEquiv h := h.qc2Eq_iff
  exForm_subst_alphaEquiv _ _ := by rw [Formula.subst_top]; exact .refl _
  eqRefl _ x := .eqRefl x
  eqSubst _ x y φ := .eqSubst x y φ
  necNeq _ x y := .necNeq x y
  nondec h := False.elim h
  noninc h := False.elim h
  withE_exForm hs := nomatch hs

/-- Canonical interface for $\mathsf{QC2^v_{E/=}}$. -/
def qc2vCanSys (vs : VarDomSig) : CanSys vs.toLangSig (QC2vProves vs) where
  c2 := qc2vSys vs
  exForm := vs.exForm
  isGlobConst := false
  isLocConst := False
  globConst_exForm h := by cases h
  allElim := QC2vProves.allElim
  allIntro hyα hyψ hyφ h := QC2vProves.allIntro hyα hyψ hyφ h
  subst h σ := h.subst σ
  alphaEquiv h := h.qc2v_iff
  exForm_subst_alphaEquiv := vs.alphaEquiv_subst_exForm
  eqRefl hs x := by cases vs <;> [cases hs; exact .idExtra (.eqRefl x)]
  eqSubst hs x y φ := by cases vs <;> [cases hs; exact .idExtra (.eqSubst x y φ)]
  necNeq hs x y := by cases vs <;> [cases hs; exact .idExtra (.necNeq x y)]
  nondec h := False.elim h
  noninc h := False.elim h
  withE_exForm hs _ := by
    cases vs
    · rw [VarDomSig.exForm_withE]; exact ⟨rfl, rfl⟩
    · cases hs

/-- Canonical interface for $\mathsf{QC2^c_{E/=}}$. -/
def qc2cCanSys (vs : VarDomSig) : CanSys vs.toLangSig (QC2cProves vs) where
  c2 := qc2cSys vs
  exForm := vs.exForm
  isGlobConst := false
  isLocConst := True
  globConst_exForm h := by cases h
  allElim := QC2cProves.allElim
  allIntro hyα hyψ hyφ h := QC2cProves.allIntro hyα hyψ hyφ h
  subst h σ := h.subst σ
  alphaEquiv h := h.qc2c_iff
  exForm_subst_alphaEquiv := vs.alphaEquiv_subst_exForm
  eqRefl hs x := by cases vs <;> [cases hs; exact .idExtra (.eqRefl x)]
  eqSubst hs x y φ := by cases vs <;> [cases hs; exact .idExtra (.eqSubst x y φ)]
  necNeq hs x y := by cases vs <;> [cases hs; exact .idExtra (.necNeq x y)]
  nondec _ := QC2cProves.nondec
  noninc _ := QC2cProves.noninc
  withE_exForm hs _ := by
    cases vs
    · rw [VarDomSig.exForm_withE]; exact ⟨rfl, rfl⟩
    · cases hs

/-- `qc2CanSys` models globally constant domains. -/
@[simp]
theorem qc2CanSys_isGlobConst : qc2CanSys.isGlobConst = true := by rfl

/-- `qc2EqCanSys` models globally constant domains. -/
@[simp]
theorem qc2EqCanSys_isGlobConst : qc2EqCanSys.isGlobConst = true := by rfl

/-- `qc2cCanSys` models locally constant domains. -/
@[simp]
theorem qc2cCanSys_isLocConst (vs : VarDomSig) : (qc2cCanSys vs).isLocConst := by trivial

/-- Symmetry of identity derived from `CanSys.eqRefl` and `CanSys.eqSubst`. -/
theorem CanSys.eqSymm {P : Formula .withEq → Prop} (S : CanSys .withEq P)
    (x y : ℕ) : P (.imp (.eqPred x y) (.eqPred y x)) := by
  have hsub := S.eqSubst rfl x y (.eqPred y x)
  have heq : (Formula.eqPred y x).substSingle x y = .eqPred y y := by
    rw [Formula.substSingle_def, Formula.subst_eqPred]; by_cases hyx : y = x <;> simp [hyx]
  rw [heq] at hsub
  exact S.c2.ctxMP (S.c2.wk (.eqPred x y) (S.eqRefl rfl y)) (S.c2.ctxIffMp2 hsub)

/-- Transitivity of identity derived in `CanSys`. -/
theorem CanSys.eqTrans {P : Formula .withEq → Prop} (S : CanSys .withEq P)
    (x y z : ℕ) : P (.imp ((Formula.eqPred x y).and (.eqPred y z)) (.eqPred x z)) := by
  by_cases hyz : y = z
  · subst hyz; exact S.c2.taut (.imp (.and .v0 .v1) .v0) (.eqPred x y) (.eqPred y y)
  · have hsub := S.eqSubst rfl y x (.eqPred y z)
    have heq : (Formula.eqPred y z).substSingle y x = .eqPred x z := by
      rw [Formula.substSingle_def, Formula.subst_eqPred]
      simp [Function.update_of_ne (Ne.symm hyz)]
    rw [heq] at hsub
    exact S.c2.impAnd (S.c2.tr (S.eqSymm x y) (S.c2.ctxIffMp1 hsub))

/-- Necessity of identity $x = y \supset \Box(x = y)$ derived in `CanSys`. -/
theorem CanSys.eqImpNec {P : Formula .withEq → Prop} (S : CanSys .withEq P)
    (x y : ℕ) : P (.imp (.eqPred x y) (.nec (.eqPred x y))) := by
  have hst : P (.necST (.eqPred x x)) := by
    rw [Formula.necST_def]
    exact S.c2.mp (S.c2.c2 (.idAx (.neg (.eqPred x x))))
      (S.c2.mono _ (S.c2.wk (.neg (.eqPred x x)) (S.eqRefl rfl x)))
  have hrefl := S.c2.mp hst (S.c2.iffMp1 (S.c2.c2 (C2Proves.necST_iff_nec (.eqPred x x))))
  by_cases hxy : x = y
  · subst hxy; exact S.c2.wk _ hrefl
  · have hsub := S.eqSubst rfl y x (.nec (.eqPred x y))
    have heq : (Formula.nec (.eqPred x y)).substSingle y x = .nec (.eqPred x x) := by
      simp [Formula.substSingle_def, Function.update_of_ne hxy]
    rw [heq] at hsub
    exact S.c2.tr (S.eqSymm x y) (S.c2.ctxMP (S.c2.wk (.eqPred y x) hrefl) (S.c2.ctxIffMp2 hsub))

/-- Substitution of equals at a single updated assignment position in `CanSys`. -/
theorem CanSys.eqSubst_update {P : Formula .withEq → Prop} (S : CanSys .withEq P)
    (σ : ℕ → ℕ) (x a b : ℕ) (φ : Formula .withEq) :
    P (.imp (.eqPred a b)
      ((φ.subst (Function.update σ x a)).iff (φ.subst (Function.update σ x b)))) := by
  let avoid := (φ.freeVars.erase x).image σ ∪ {a, b}
  let z := extFresh 0 avoid
  have hnot := extFresh_notMem 0 avoid
  have hza : z ≠ a := (hnot a (Finset.mem_union_right _ (by simp))).symm
  have hzb : z ≠ b := (hnot b (Finset.mem_union_right _ (by simp))).symm
  have hzimg : z ∉ (φ.freeVars.erase x).image σ := fun hm ↦
    hnot z (Finset.mem_union_left _ hm) rfl
  let ψ := φ.subst (Function.update σ x z)
  have hsub := S.subst (S.eqSubst rfl z a ψ) (Function.update id z b)
  simp only [Formula.subst_imp, Formula.subst_eqPred, Formula.subst_iff,
    Function.update_self, Function.update_of_ne hza.symm, id_eq] at hsub
  have hae1 : Formula.AlphaEquiv (ψ.subst (Function.update id z b))
      (φ.subst (Function.update σ x b)) := by
    rw [← Formula.substSingle_def]; exact alphaEquiv_subst_fresh φ σ hzimg b
  have hae2 : Formula.AlphaEquiv (ψ.substSingle z a) (φ.subst (Function.update σ x a)) :=
    alphaEquiv_subst_fresh φ σ hzimg a
  have hzfree : z ∉ (ψ.substSingle z a).freeVars := by
    rw [Formula.substSingle_def, Formula.freeVars_subst, Finset.mem_image]
    rintro ⟨u, hu, heq⟩
    rw [Formula.freeVars_subst, Finset.mem_image] at hu
    rcases hu with ⟨v, hv, rfl⟩
    by_cases hvx : v = x
    · subst hvx; simp at heq; exact hza heq.symm
    · have hne : σ v ≠ z := fun h ↦
        hzimg (h ▸ Finset.mem_image_of_mem σ (Finset.mem_erase.mpr ⟨hvx, hv⟩))
      change Function.update id z a (Function.update σ x z v) = z at heq
      rw [Function.update_of_ne hvx, Function.update_of_ne hne, id_eq] at heq
      exact hne heq
  have hno : (ψ.substSingle z a).subst (Function.update id z b) = ψ.substSingle z a := by
    rw [← Formula.substSingle_def]; exact Formula.substSingle_of_notMem_freeVars hzfree
  rw [hno] at hsub
  exact S.c2.tr (S.eqSymm a b) (S.c2.ctxIffTrans (S.c2.wk _ (S.alphaEquiv hae2.symm))
    (S.c2.ctxIffTrans (S.c2.ctxIffSymm hsub) (S.c2.wk _ (S.alphaEquiv hae1))))

/-! ### Countability of `Formula s` -/

private theorem nat_pair_inj {a b c d : ℕ} (h : Nat.pair a b = Nat.pair c d) :
    a = c ∧ b = d := by
  simpa [Nat.unpair_pair] using congrArg Nat.unpair h

private def extraAtomEncode {s : LangSig} : ExtraAtom s → ℕ
  | .exAtom x => x
  | .eqAtom x y => Nat.pair x y

private theorem extraAtomEncode_injective {s : LangSig} :
    Function.Injective (@extraAtomEncode s) := by
  intro a b h
  cases a <;> cases b
  · simp only [extraAtomEncode] at h; rw [h]
  · rcases nat_pair_inj h with ⟨h₁, h₂⟩; rw [h₁, h₂]

private noncomputable def formulaEncode {s : LangSig}
    (fpred : (Σ n : ℕ, ℕ × (Fin n → ℕ)) → ℕ) : Formula s → ℕ
  | .pred n i xs => Nat.pair 0 (fpred ⟨n, i, xs⟩)
  | .extra a => Nat.pair 1 (extraAtomEncode a)
  | .neg φ => Nat.pair 2 (formulaEncode fpred φ)
  | .imp φ ψ => Nat.pair 3 (Nat.pair (formulaEncode fpred φ) (formulaEncode fpred ψ))
  | .would φ ψ => Nat.pair 4 (Nat.pair (formulaEncode fpred φ) (formulaEncode fpred ψ))
  | .all x φ => Nat.pair 5 (Nat.pair x (formulaEncode fpred φ))

private theorem formulaEncode_injective {s : LangSig}
    {fpred : (Σ n : ℕ, ℕ × (Fin n → ℕ)) → ℕ} (hf : Function.Injective fpred) :
    Function.Injective (@formulaEncode s fpred) := by
  intro φ₁ φ₂ h
  induction φ₁ generalizing φ₂ with
  | pred n₁ i₁ xs₁ =>
      cases φ₂ <;> simp only [formulaEncode] at h <;>
        rcases nat_pair_inj h with ⟨ht, hrest⟩ <;> try exact absurd ht (by decide)
      have hsig := hf hrest; injection hsig with hn hr; subst hn
      rcases Prod.mk.inj (eq_of_heq hr) with ⟨rfl, rfl⟩; rfl
  | extra a₁ =>
      cases φ₂ <;> simp only [formulaEncode] at h <;>
        rcases nat_pair_inj h with ⟨ht, hrest⟩ <;> try exact absurd ht (by decide)
      rw [extraAtomEncode_injective hrest]
  | neg φ₁ ih =>
      cases φ₂ <;> simp only [formulaEncode] at h <;>
        rcases nat_pair_inj h with ⟨ht, hrest⟩ <;> try exact absurd ht (by decide)
      rw [ih hrest]
  | imp φ₁ ψ₁ ih₁ ih₂ =>
      cases φ₂ <;> simp only [formulaEncode] at h <;>
        rcases nat_pair_inj h with ⟨ht, hrest⟩ <;> try exact absurd ht (by decide)
      rcases nat_pair_inj hrest with ⟨h₁, h₂⟩; rw [ih₁ h₁, ih₂ h₂]
  | would φ₁ ψ₁ ih₁ ih₂ =>
      cases φ₂ <;> simp only [formulaEncode] at h <;>
        rcases nat_pair_inj h with ⟨ht, hrest⟩ <;> try exact absurd ht (by decide)
      rcases nat_pair_inj hrest with ⟨h₁, h₂⟩; rw [ih₁ h₁, ih₂ h₂]
  | all x₁ φ₁ ih =>
      cases φ₂ <;> simp only [formulaEncode] at h <;>
        rcases nat_pair_inj h with ⟨ht, hrest⟩ <;> try exact absurd ht (by decide)
      rcases nat_pair_inj hrest with ⟨h₁, h₂⟩; rw [h₁, ih h₂]

/-- Countability of `Formula s` for every signature `s`. -/
instance instCountableFormula {s : LangSig} : Countable (Formula s) := by
  rcases exists_injective_nat (Σ n : ℕ, ℕ × (Fin n → ℕ)) with ⟨fpred, hfpred⟩
  exact (formulaEncode_injective hfpred).countable

end Papers.arxiv_2602_04073
