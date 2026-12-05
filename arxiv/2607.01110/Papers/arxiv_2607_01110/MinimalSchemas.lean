module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Burrieza, "Definability of
   Functional Properties in the Basic Modal-Temporal Language over Ordered Frames",
   arXiv:2607.01110 (v1), https://arxiv.org/abs/2607.01110. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01110.Defs

/-!
# Positive Defining Schemas over Minimal Functional Frames

This module formalizes the positive frame-validity equivalences, single-formula definability
results, past-oriented mirror schemas, and modal-depth bounds for minimal functional frames in
Sections 4.1, 4.2, and Appendix A.1 of Alfredo Burrieza, *"Definability of Functional Properties
in the Basic Modal-Temporal Language over Ordered Frames"* (`arXiv:2607.01110v1`):

- **Dual past-segment characterisations of order-preserving and order-reversing partial
  functions**: equivalences expressing monotonicity, strict monotonicity, antitonicity, and strict
  antitonicity via images of strict lower segments $f(a\!\downarrow^\ast)$
  (`isDecreasingPFun_iff_strictPred_subset`, `isStrictlyDecreasingPFun_iff_strictPred_subset`,
  `isIncreasingPFun_iff_strictPred_subset`, `isStrictlyIncreasingPFun_iff_strictPred_subset`).
- **Sections 4.1 and 4.2 positive minimal-frame equivalences**: frame-validity characterisations
  and `SingleFormulaDefinesPropIn` / `IsDefinableIn` corollaries over $\mathsf{O}^2$
  (`minimalOrderFrameClass`) under both the standard ($G, H$) and strict ($G^\ast, H^\ast$)
  temporal interpretations for non-totality (`formNtot2`, `formNtot2Circ`), constancy
  (`formCon2`), injectivity (`formInj2`), monotonicity (`formInc2`, `formInc2Strict`),
  antitonicity (`formDec2`, `formDec2Strict`), strict monotonicity (`formInc2`), and strict
  antitonicity (`formDec2`).
- **Appendix A.1 past-oriented mirror schemas**: syntax (`Formula.formInc2Mirror`,
  `Formula.formInc2StrictMirror`, `Formula.formDec2Mirror`, `Formula.formDec2StrictMirror`) and
  their equivalence over minimal frames with the future-oriented schemas.
- **Modal-depth bounds**: verification that every defining schema for multiflow and minimal frames
  has functional modal depth equal to $1$.

## Main declarations

- `Papers.arxiv_2607_01110.isDecreasingPFun_iff_strictPred_subset`,
  `Papers.arxiv_2607_01110.isStrictlyDecreasingPFun_iff_strictPred_subset`,
  `Papers.arxiv_2607_01110.isIncreasingPFun_iff_strictPred_subset`,
  `Papers.arxiv_2607_01110.isStrictlyIncreasingPFun_iff_strictPred_subset`
- `Papers.arxiv_2607_01110.validInFrame_formNtot2_iff_satisfiesFuncProp_nonTotality`,
  `Papers.arxiv_2607_01110.validInFrame_formCon2_iff_satisfiesFuncProp_constancy`,
  `Papers.arxiv_2607_01110.validInFrame_formInj2_standard_iff_satisfiesFuncProp_injectivity`,
  `Papers.arxiv_2607_01110.validInFrame_formInj2_strict_iff_satisfiesFuncProp_injectivity`
- `Papers.arxiv_2607_01110.validInFrame_formInc2_standard_iff_satisfiesFuncProp_monotonicity`,
  `Papers.arxiv_2607_01110.validInFrame_formDec2_standard_iff_satisfiesFuncProp_antitonicity`,
  `Papers.arxiv_2607_01110.isDefinableIn_monotonicity_minimalOrderFrameClass`,
  `Papers.arxiv_2607_01110.isDefinableIn_antitonicity_minimalOrderFrameClass`
- `Papers.arxiv_2607_01110.Formula.formInc2Mirror`,
  `Papers.arxiv_2607_01110.Formula.formInc2StrictMirror`,
  `Papers.arxiv_2607_01110.Formula.formDec2Mirror`,
  `Papers.arxiv_2607_01110.Formula.formDec2StrictMirror`

## Source correspondence

- `Functional_definibilidad_ordered_frames.tex`:
  - `\label{lem:total-surj-const}` (definability of non-totality and constancy in $\mathsf{LO}^2$
    and $\mathsf{sLO}^2$)
  - `\label{lem:injectivity}` (definability of injectivity in $\mathsf{sLO}^2$)
  - `\label{lem:monotonicity}` (definability of monotonicity and antitonicity across all
    $\mathsf{O}^2$)
  - `\label{lem:strictness}` (definability of strict monotonicity and strict antitonicity in
    $\mathsf{sPRE}^2$ and $\mathsf{sLO}^2$)
  - `\label{lem:strict-persistence}` and `\label{lem:strict-gains}` (strict temporal
    interpretation over $\mathsf{O}^2$)
  - `\label{tab:definability-formulas-general}`, and
    Appendix A.1 Remark A.1.1(2) (summary of defining formulas and past-oriented mirror schemas)

## Formalization Notes

None in the positive schema characterisations formalized in this file.
-/

public section

namespace Papers.arxiv_2607_01110

open Set

universe u

/-! ### Past-Segment Dual Characterisations of Order Preservation and Reversal -/

section StrictPredCharacterisations

variable {A B : Type*} {R_A : A → A → Prop} {R_B : B → B → Prop} {f : A →. B}

/-- A partial function $f : A \rightharpoonup B$ between binary relations is decreasing iff for
every $a \in A$ and $b \in f(a)$, $f(a\!\downarrow^\ast) \subseteq b\!\uparrow$. -/
theorem isDecreasingPFun_iff_strictPred_subset :
    IsDecreasingPFun R_A R_B f ↔
      ∀ a : A, ∀ b ∈ f a, f.image (strictPred R_A a) ⊆ weakSucc R_B b := by
  rw [isDecreasingPFun_iff]
  constructor
  · rintro h a b hb b' ⟨a', ha', hb'⟩
    rcases (mem_weakPred R_B).mp (h hb' hb ⟨ha'.1, ha'.2.symm⟩) with hR | hEq
    · exact (mem_weakSucc R_B).mpr (Or.inl hR)
    · exact (mem_weakSucc R_B).mpr (Or.inr hEq.symm)
  · intro h a₁ a₂ b₁ b₂ hb₁ hb₂ ha₂
    rcases (mem_weakSucc R_B).mp (h a₂ b₂ hb₂ ⟨a₁, ⟨ha₂.1, ha₂.2.symm⟩, hb₁⟩) with hR | hEq
    · exact (mem_weakPred R_B).mpr (Or.inl hR)
    · exact (mem_weakPred R_B).mpr (Or.inr hEq.symm)

/-- A partial function $f : A \rightharpoonup B$ between binary relations is strictly decreasing
iff for every $a \in A$ and $b \in f(a)$, $f(a\!\downarrow^\ast) \subseteq b\!\uparrow^\ast$. -/
theorem isStrictlyDecreasingPFun_iff_strictPred_subset :
    IsStrictlyDecreasingPFun R_A R_B f ↔
      ∀ a : A, ∀ b ∈ f a, f.image (strictPred R_A a) ⊆ strictSucc R_B b := by
  rw [isStrictlyDecreasingPFun_iff]
  exact ⟨fun h _ _ hb _ ⟨_, ha', hb'⟩ ↦
    let hres := h hb' hb ⟨ha'.1, ha'.2.symm⟩; ⟨hres.1, hres.2.symm⟩,
    fun h a₁ a₂ b₁ b₂ hb₁ hb₂ ha₂ ↦
      let hres := h a₂ b₂ hb₂ ⟨a₁, ⟨ha₂.1, ha₂.2.symm⟩, hb₁⟩; ⟨hres.1, hres.2.symm⟩⟩

/-- A partial function $f : A \rightharpoonup B$ between binary relations is increasing iff for
every $a \in A$ and $b \in f(a)$, $f(a\!\downarrow^\ast) \subseteq b\!\downarrow$. -/
theorem isIncreasingPFun_iff_strictPred_subset :
    IsIncreasingPFun R_A R_B f ↔
      ∀ a : A, ∀ b ∈ f a, f.image (strictPred R_A a) ⊆ weakPred R_B b := by
  rw [isIncreasingPFun_iff]
  constructor
  · rintro h a b hb b' ⟨a', ha', hb'⟩
    rcases (mem_weakSucc R_B).mp (h hb' hb ⟨ha'.1, ha'.2.symm⟩) with hR | hEq
    · exact (mem_weakPred R_B).mpr (Or.inl hR)
    · exact (mem_weakPred R_B).mpr (Or.inr hEq.symm)
  · intro h a₁ a₂ b₁ b₂ hb₁ hb₂ ha₂
    rcases (mem_weakPred R_B).mp (h a₂ b₂ hb₂ ⟨a₁, ⟨ha₂.1, ha₂.2.symm⟩, hb₁⟩) with hR | hEq
    · exact (mem_weakSucc R_B).mpr (Or.inl hR)
    · exact (mem_weakSucc R_B).mpr (Or.inr hEq.symm)

/-- A partial function $f : A \rightharpoonup B$ between binary relations is strictly increasing
iff for every $a \in A$ and $b \in f(a)$, $f(a\!\downarrow^\ast) \subseteq b\!\downarrow^\ast$. -/
theorem isStrictlyIncreasingPFun_iff_strictPred_subset :
    IsStrictlyIncreasingPFun R_A R_B f ↔
      ∀ a : A, ∀ b ∈ f a, f.image (strictPred R_A a) ⊆ strictPred R_B b := by
  rw [isStrictlyIncreasingPFun_iff]
  exact ⟨fun h _ _ hb _ ⟨_, ha', hb'⟩ ↦
    let hres := h hb' hb ⟨ha'.1, ha'.2.symm⟩; ⟨hres.1, hres.2.symm⟩,
    fun h a₁ a₂ b₁ b₂ hb₁ hb₂ ha₂ ↦
      let hres := h a₂ b₂ hb₂ ⟨a₁, ⟨ha₂.1, ha₂.2.symm⟩, hb₁⟩; ⟨hres.1, hres.2.symm⟩⟩

end StrictPredCharacterisations

/-! ### Past-Oriented Mirror Schemas and Modal-Depth Bounds -/

namespace Formula

variable {V : Type*}

/-- Past-oriented mirror monotonicity formula $\lozenge Hp \to H\square p$. -/
def formInc2Mirror (p : V) : Formula V :=
  .imp (.dia (.H (.var p))) (.H (.box (.var p)))

/-- Past-oriented mirror strict-order monotonicity formula
$\lozenge(p \land Hp) \to H\square p$. -/
def formInc2StrictMirror (p : V) : Formula V :=
  .imp (.dia ((Formula.var p).and (.H (.var p)))) (.H (.box (.var p)))

/-- Past-oriented mirror antitonicity formula $\lozenge Hp \to G\square p$. -/
def formDec2Mirror (p : V) : Formula V :=
  .imp (.dia (.H (.var p))) (.G (.box (.var p)))

/-- Past-oriented mirror strict-order antitonicity formula
$\lozenge(p \land Hp) \to G\square p$. -/
def formDec2StrictMirror (p : V) : Formula V :=
  .imp (.dia ((Formula.var p).and (.H (.var p)))) (.G (.box (.var p)))

lemma formInc2Mirror_eq (p : V) :
    formInc2Mirror p = .imp (.dia (.H (.var p))) (.H (.box (.var p))) := by rfl

lemma formInc2StrictMirror_eq (p : V) :
    formInc2StrictMirror p =
      .imp (.dia ((Formula.var p).and (.H (.var p)))) (.H (.box (.var p))) := by rfl

lemma formDec2Mirror_eq (p : V) :
    formDec2Mirror p = .imp (.dia (.H (.var p))) (.G (.box (.var p))) := by rfl

lemma formDec2StrictMirror_eq (p : V) :
    formDec2StrictMirror p =
      .imp (.dia ((Formula.var p).and (.H (.var p)))) (.G (.box (.var p))) := by rfl

@[simp] theorem modalDepth_formTot (p : V) : (formTot p).modalDepth = 1 := by
  rw [formTot_eq]; simp

@[simp] theorem modalDepth_formTotCirc (p : V) : (formTotCirc p).modalDepth = 1 := by
  rw [formTotCirc_eq]; simp

@[simp] theorem modalDepth_formSurj (p : V) : (formSurj p).modalDepth = 1 := by
  rw [formSurj_eq]; simp

@[simp] theorem modalDepth_formNtot2 : (formNtot2 : Formula V).modalDepth = 1 := by
  rw [formNtot2_eq]; simp

@[simp] theorem modalDepth_formNtot2Circ : (formNtot2Circ : Formula V).modalDepth = 1 := by
  rw [formNtot2Circ_eq]; simp

@[simp] theorem modalDepth_formCon2 (p : V) : (formCon2 p).modalDepth = 1 := by
  rw [formCon2_eq]; simp

@[simp] theorem modalDepth_formInj2 (p : V) : (formInj2 p).modalDepth = 1 := by
  rw [formInj2_eq]; simp

@[simp] theorem modalDepth_formInc2 (p : V) : (formInc2 p).modalDepth = 1 := by
  rw [formInc2_eq]; simp

@[simp] theorem modalDepth_formInc2Strict (p : V) : (formInc2Strict p).modalDepth = 1 := by
  rw [formInc2Strict_eq]; simp

@[simp] theorem modalDepth_formDec2 (p : V) : (formDec2 p).modalDepth = 1 := by
  rw [formDec2_eq]; simp

@[simp] theorem modalDepth_formDec2Strict (p : V) : (formDec2Strict p).modalDepth = 1 := by
  rw [formDec2Strict_eq]; simp

@[simp] theorem modalDepth_formInc2Mirror (p : V) : (formInc2Mirror p).modalDepth = 1 := by
  rw [formInc2Mirror_eq]; simp

@[simp] theorem modalDepth_formInc2StrictMirror (p : V) :
    (formInc2StrictMirror p).modalDepth = 1 := by
  rw [formInc2StrictMirror_eq]; simp

@[simp] theorem modalDepth_formDec2Mirror (p : V) : (formDec2Mirror p).modalDepth = 1 := by
  rw [formDec2Mirror_eq]; simp

@[simp] theorem modalDepth_formDec2StrictMirror (p : V) :
    (formDec2StrictMirror p).modalDepth = 1 := by
  rw [formDec2StrictMirror_eq]; simp

end Formula

/-! ### Internal Helpers for Single-Function Modal-Temporal Translation -/

section InternalHelpers

variable {W : Type u} {V : Type*} {F : FunctionalFrame W}

private lemma validInFrame_standard_iff_strict_of_irrefl
    (hirrefl : ∀ (w : W) (t : F.T w), ¬ F.R w t t) (A : Formula V) :
    A.ValidInFrame .standard F ↔ A.ValidInFrame .strict F := by
  rw [Formula.validInFrame_iff, Formula.validInFrame_iff]
  refine forall_congr' fun M ↦ forall_congr' fun c ↦ ?_
  rw [Formula.truthSet_standard_eq_strict_of_irrefl hirrefl M A]

private lemma mem_truthSet_box_bot_iff_notMem_fwDom
    (sem : TemporalSem) (M : FunctionalModel F V) (w : W) (s : F.T w) :
    (⟨w, s⟩ : F.Coord) ∈ (Formula.box .bot).truthSet sem M ↔ s ∉ F.fwDom w := by
  rw [Formula.mem_truthSet_box, Formula.truthSet_bot, subset_empty_iff,
    F.fwImage_singleton_eq_empty_iff_notMem_fwDom]

private lemma mem_truthSet_G_strict_iff_image_subset
    (M : FunctionalModel F V) (A : Formula V) (w : W) (t : F.T w) :
    (⟨w, t⟩ : F.Coord) ∈ A.G.truthSet .strict M ↔
      F.toCoord w '' strictSucc (F.R w) t ⊆ A.truthSet .strict M := by
  rw [Formula.mem_truthSet_G_strict, image_subset_iff]; rfl

private lemma mem_truthSet_H_strict_iff_image_subset
    (M : FunctionalModel F V) (A : Formula V) (w : W) (t : F.T w) :
    (⟨w, t⟩ : F.Coord) ∈ A.H.truthSet .strict M ↔
      F.toCoord w '' strictPred (F.R w) t ⊆ A.truthSet .strict M := by
  rw [Formula.mem_truthSet_H_strict, image_subset_iff]; rfl

private lemma mem_truthSet_H_and_G_strict_iff_image_subset
    (M : FunctionalModel F V) (A : Formula V) (w : W) (t : F.T w) :
    (⟨w, t⟩ : F.Coord) ∈ (A.H.and A.G).truthSet .strict M ↔
      F.toCoord w '' (strictPred (F.R w) t ∪ strictSucc (F.R w) t) ⊆ A.truthSet .strict M := by
  rw [Formula.mem_truthSet_and, mem_truthSet_H_strict_iff_image_subset,
    mem_truthSet_G_strict_iff_image_subset, image_union, union_subset_iff]

private lemma mem_truthSet_and_G_strict_iff_image_subset
    (M : FunctionalModel F V) (A : Formula V) (w : W) (t : F.T w) :
    (⟨w, t⟩ : F.Coord) ∈ (A.and A.G).truthSet .strict M ↔
      F.toCoord w '' weakSucc (F.R w) t ⊆ A.truthSet .strict M := by
  rw [Formula.mem_truthSet_and, mem_truthSet_G_strict_iff_image_subset,
    weakSucc_eq_strictSucc_union_singleton, image_union, image_singleton, union_subset_iff,
    singleton_subset_iff, and_comm]; rfl

private lemma mem_truthSet_and_H_strict_iff_image_subset
    (M : FunctionalModel F V) (A : Formula V) (w : W) (t : F.T w) :
    (⟨w, t⟩ : F.Coord) ∈ (A.and A.H).truthSet .strict M ↔
      F.toCoord w '' weakPred (F.R w) t ⊆ A.truthSet .strict M := by
  rw [Formula.mem_truthSet_and, mem_truthSet_H_strict_iff_image_subset,
    weakPred_eq_strictPred_union_singleton, image_union, image_singleton, union_subset_iff,
    singleton_subset_iff, and_comm]; rfl

private lemma mem_truthSet_G_standard_iff_image_subset
    (hrefl : ∀ (w : W) (s : F.T w), F.R w s s)
    (M : FunctionalModel F V) (A : Formula V) (w : W) (t : F.T w) :
    (⟨w, t⟩ : F.Coord) ∈ A.G.truthSet .standard M ↔
      F.toCoord w '' weakSucc (F.R w) t ⊆ A.truthSet .standard M := by
  rw [Formula.mem_truthSet_G_standard, weakSucc_eq_relImage_of_refl (F.R w) (hrefl w) t,
    image_subset_iff]; rfl

private lemma mem_truthSet_H_standard_iff_image_subset
    (hrefl : ∀ (w : W) (s : F.T w), F.R w s s)
    (M : FunctionalModel F V) (A : Formula V) (w : W) (t : F.T w) :
    (⟨w, t⟩ : F.Coord) ∈ A.H.truthSet .standard M ↔
      F.toCoord w '' weakPred (F.R w) t ⊆ A.truthSet .standard M := by
  rw [Formula.mem_truthSet_H_standard, weakPred_eq_relPreimage_of_refl (F.R w) (hrefl w) t,
    image_subset_iff]; rfl

private lemma mem_truthSet_H_and_G_standard_iff_image_subset
    (hrefl : ∀ (w : W) (s : F.T w), F.R w s s)
    (M : FunctionalModel F V) (A : Formula V) (w : W) (t : F.T w) :
    (⟨w, t⟩ : F.Coord) ∈ (A.H.and A.G).truthSet .standard M ↔
      F.toCoord w '' (weakPred (F.R w) t ∪ weakSucc (F.R w) t) ⊆ A.truthSet .standard M := by
  rw [Formula.mem_truthSet_and, mem_truthSet_H_standard_iff_image_subset hrefl,
    mem_truthSet_G_standard_iff_image_subset hrefl, image_union, union_subset_iff]

private lemma mem_truthSet_and_G_standard_iff_image_subset
    (hrefl : ∀ (w : W) (s : F.T w), F.R w s s)
    (M : FunctionalModel F V) (A : Formula V) (w : W) (t : F.T w) :
    (⟨w, t⟩ : F.Coord) ∈ (A.and A.G).truthSet .standard M ↔
      F.toCoord w '' weakSucc (F.R w) t ⊆ A.truthSet .standard M := by
  rw [Formula.mem_truthSet_and, mem_truthSet_G_standard_iff_image_subset hrefl,
    and_iff_right_iff_imp]
  exact fun hsub ↦ hsub ⟨t, self_mem_weakSucc (F.R w) t, rfl⟩

private lemma mem_truthSet_and_H_standard_iff_image_subset
    (hrefl : ∀ (w : W) (s : F.T w), F.R w s s)
    (M : FunctionalModel F V) (A : Formula V) (w : W) (t : F.T w) :
    (⟨w, t⟩ : F.Coord) ∈ (A.and A.H).truthSet .standard M ↔
      F.toCoord w '' weakPred (F.R w) t ⊆ A.truthSet .standard M := by
  rw [Formula.mem_truthSet_and, mem_truthSet_H_standard_iff_image_subset hrefl,
    and_iff_right_iff_imp]
  exact fun hsub ↦ hsub ⟨t, self_mem_weakPred (F.R w) t, rfl⟩

private lemma pfun_image_union_ {A B : Type*} (f : A →. B) (X Y : Set A) :
    f.image (X ∪ Y) = f.image X ∪ f.image Y := by
  ext b
  simp only [PFun.mem_image, mem_union]
  exact ⟨fun ⟨a, ha, hb⟩ ↦ ha.elim (fun h ↦ Or.inl ⟨a, h, hb⟩) (fun h ↦ Or.inr ⟨a, h, hb⟩),
    fun h ↦ h.elim (fun ⟨a, ha, hb⟩ ↦ ⟨a, Or.inl ha, hb⟩) (fun ⟨a, ha, hb⟩ ↦ ⟨a, Or.inr ha, hb⟩)⟩

private lemma pfun_image_union_singleton_subset_iff {A B : Type*} {f : A →. B}
    {X : Set A} {Y : Set B} {a : A} {b : B} (hb : b ∈ f a) (hbY : b ∈ Y) :
    f.image (X ∪ {a}) ⊆ Y ↔ f.image X ⊆ Y := by
  rw [pfun_image_union_, pfun_image_singleton_eq_singleton_of_mem f hb, union_subset_iff,
    singleton_subset_iff]
  exact and_iff_left hbY

/-- Master single-function translation for $\lozenge B \to C$ over any minimal frame. -/
private lemma validInFrame_imp_dia_iff_forall_image_subset
    (hM : F.IsMinimal) {sem : TemporalSem} {p : V} {B C : Formula V}
    {srcSeg : ∀ w : W, F.T w → Set (F.T w)}
    {tgtSeg : ∀ w' : W, F.T w' → Set (F.T w')}
    (hB : ∀ (M : FunctionalModel F V) (w' : W) (b : F.T w'),
      (⟨w', b⟩ : F.Coord) ∈ B.truthSet sem M ↔ F.toCoord w' '' tgtSeg w' b ⊆ M.val p)
    (hC : ∀ (M : FunctionalModel F V) (w : W) (t : F.T w),
      (⟨w, t⟩ : F.Coord) ∈ C.truthSet sem M ↔
        F.toCoord w '' srcSeg w t ⊆ (Formula.var p).box.truthSet sem M) :
    (Formula.imp B.dia C).ValidInFrame sem F ↔
      ∀ w w' : W, F.hasFunc w w' →
        ∀ t : F.T w, ∀ b ∈ F.func w w' t,
          (F.func w w').image (srcSeg w t) ⊆ tgtSeg w' b := by
  have h₁ : F.HasAtMostOneFunc := (F.isMinimal_iff.mp hM).2
  rw [Formula.validInFrame_iff]
  constructor
  · intro hval w w' hw' t b hb
    have huniq : ∀ v : W, v ≠ w' → ¬ F.hasFunc w v :=
      fun v hv hfv ↦ hv (F.hasAtMostOneFunc_iff.mp h₁ hfv hw').2
    let M : FunctionalModel F V := ⟨fun _ ↦ F.toCoord w' '' tgtSeg w' b⟩
    have hdia : (⟨w, t⟩ : F.Coord) ∈ B.dia.truthSet sem M :=
      Formula.mem_truthSet_dia.mpr
        ⟨⟨w', b⟩, (F.mem_fwImage_singleton).mpr hb, (hB M w' b).mpr Subset.rfl⟩
    have hCM : (⟨w, t⟩ : F.Coord) ∈ C.truthSet sem M :=
      Formula.mem_truthSet_imp.mp (hval M ⟨w, t⟩) hdia
    have himg : F.singleFuncImage w w' (srcSeg w t) ⊆ F.toCoord w' '' tgtSeg w' b :=
      (F.toCoord_image_subset_truthSet_box_iff_of_unique huniq (srcSeg w t)).mp
        ((hC M w t).mp hCM)
    intro u hu
    rcases himg ((F.toCoord_mem_singleFuncImage).mpr hu) with ⟨u', hu', hEq⟩
    cases hEq
    exact hu'
  · rintro hsub M ⟨w, t⟩
    rw [Formula.mem_truthSet_imp]
    intro hdia
    rcases Formula.mem_truthSet_dia.mp hdia with ⟨⟨w', b⟩, hfw, hbB⟩
    have hb : b ∈ F.func w w' t := (F.mem_fwImage_singleton).mp hfw
    have hw' : F.hasFunc w w' := ⟨t, hb.1⟩
    have huniq : ∀ v : W, v ≠ w' → ¬ F.hasFunc w v :=
      fun v hv hfv ↦ hv (F.hasAtMostOneFunc_iff.mp h₁ hfv hw').2
    have hsingle : F.singleFuncImage w w' (srcSeg w t) ⊆ (Formula.var p).truthSet sem M := by
      rw [F.singleFuncImage_def, Formula.truthSet_var]
      exact (image_mono (hsub w w' hw' t b hb)).trans ((hB M w' b).mp hbB)
    exact (hC M w t).mpr
      ((F.toCoord_image_subset_truthSet_box_iff_of_unique huniq (srcSeg w t)).mpr hsingle)

private lemma singleFormulaDefinesPropIn_minimal_of_iff
    {sem : TemporalSem} {A : Formula V} {P : FuncProp} {O : OrderType}
    (h : ∀ {W : Type u} (F : FunctionalFrame W),
      F.IsOfOrderType O → F.IsMinimal → (A.ValidInFrame sem F ↔ F.SatisfiesFuncProp P)) :
    SingleFormulaDefinesPropIn sem A P (minimalOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_of_forall fun F hS ↦
    let ⟨hF, hM⟩ := mem_minimalOrderFrameClass.mp hS
    (h F hF hM).symm

private lemma orderType_refl_or_irrefl (O : OrderType) :
    (O = .PRE ∨ O = .PO ∨ O = .LO) ∨ (O = .sPRE ∨ O = .sLO) := by
  cases O <;> simp

end InternalHelpers

/-! ### Minimal Frame-Validity Equivalences and Definability Corollaries -/

section MinimalSchemaEquivalences

variable {W : Type u} {V : Type*} {F : FunctionalFrame W}

/-! #### Non-Totality -/

/-- Over minimal linearly ordered or strictly linearly ordered frames, the formula
$P\square\bot \lor \square\bot \lor F\square\bot$ is valid in $\Sigma$ under `sem` iff every
active accessibility function in $\Sigma$ is non-total. -/
theorem validInFrame_formNtot2_iff_satisfiesFuncProp_nonTotality
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (hF : F.IsOfOrderType O)
    (hM : F.IsMinimal) (sem : TemporalSem) :
    (Formula.formNtot2 : Formula V).ValidInFrame sem F ↔
      F.SatisfiesFuncProp .nonTotality := by
  rw [Formula.formNtot2_eq, Formula.validInFrame_iff, F.satisfiesFuncProp_iff]
  constructor
  · intro hval w w' hw'
    rw [FuncProp.holds_nonTotality, isNonTotalPFun_iff_exists]
    let M : FunctionalModel F V := ⟨fun _ ↦ ∅⟩
    obtain ⟨t₀⟩ := F.nonempty_T w
    have hmem := hval M ⟨w, t₀⟩
    have hex : ∃ s : F.T w, (⟨w, s⟩ : F.Coord) ∈ (Formula.box .bot).truthSet sem M := by
      cases sem
      · simp only [Formula.mem_truthSet_or, Formula.mem_truthSet_P_standard,
          Formula.mem_truthSet_F_standard] at hmem
        rcases hmem with ⟨s, _, hs⟩ | hs | ⟨s, _, hs⟩ <;> exact ⟨_, hs⟩
      · simp only [Formula.mem_truthSet_or, Formula.mem_truthSet_P_strict,
          Formula.mem_truthSet_F_strict] at hmem
        rcases hmem with ⟨s, _, hs⟩ | hs | ⟨s, _, hs⟩ <;> exact ⟨_, hs⟩
    rcases hex with ⟨s, hs⟩
    rw [mem_truthSet_box_bot_iff_notMem_fwDom] at hs
    exact ⟨s, fun hdom ↦ hs (F.mem_fwDom.mpr ⟨w', hdom⟩)⟩
  · rintro hntot M ⟨w, t⟩
    by_cases hex : ∃ w' : W, F.hasFunc w w'
    · rcases hex with ⟨w', hw'⟩
      have hdomEq : (F.func w w').Dom = F.fwDom w := hM.isUDom.dom_eq_fwDom hw'
      rcases (isNonTotalPFun_iff_exists (F.func w w')).mp
          (FuncProp.holds_nonTotality.mp (hntot w w' hw')) with ⟨s, hs⟩
      have hs_box : (⟨w, s⟩ : F.Coord) ∈ (Formula.box .bot).truthSet sem M :=
        (mem_truthSet_box_bot_iff_notMem_fwDom sem M w s).mpr (hdomEq ▸ hs)
      by_cases hEq : s = t
      · subst hEq
        simp only [Formula.mem_truthSet_or]
        exact Or.inr (Or.inl hs_box)
      · have hconn := (hF w).toIsLinearConnectedRel hO s t hEq
        cases sem
        · simp only [Formula.mem_truthSet_or, Formula.mem_truthSet_P_standard,
            Formula.mem_truthSet_F_standard]
          exact hconn.elim (fun hst ↦ Or.inl ⟨s, hst, hs_box⟩)
            (fun hts ↦ Or.inr (Or.inr ⟨s, hts, hs_box⟩))
        · simp only [Formula.mem_truthSet_or, Formula.mem_truthSet_P_strict,
            Formula.mem_truthSet_F_strict]
          exact hconn.elim (fun hst ↦ Or.inl ⟨s, ⟨hst, hEq⟩, hs_box⟩)
            (fun hts ↦ Or.inr (Or.inr ⟨s, ⟨hts, hEq⟩, hs_box⟩))
    · push Not at hex
      have ht_box : (⟨w, t⟩ : F.Coord) ∈ (Formula.box .bot).truthSet sem M :=
        (mem_truthSet_box_bot_iff_notMem_fwDom sem M w t).mpr
          (fun h ↦ let ⟨w', hdom⟩ := F.mem_fwDom.mp h; hex w' ⟨t, hdom⟩)
      simp only [Formula.mem_truthSet_or]
      exact Or.inr (Or.inl ht_box)

/-- Over minimal linearly ordered frames ($\mathsf{LO}^2$) under the standard temporal
interpretation, the simplified formula $P\square\bot \lor F\square\bot$ is valid in $\Sigma$ iff
every active accessibility function in $\Sigma$ is non-total. -/
theorem validInFrame_formNtot2Circ_standard_iff_satisfiesFuncProp_nonTotality
    (hF : F.IsOfOrderType .LO) (hM : F.IsMinimal) :
    (Formula.formNtot2Circ : Formula V).ValidInFrame .standard F ↔
      F.SatisfiesFuncProp .nonTotality := by
  rw [Formula.formNtot2Circ_eq, Formula.validInFrame_iff, F.satisfiesFuncProp_iff]
  constructor
  · intro hval w w' hw'
    rw [FuncProp.holds_nonTotality, isNonTotalPFun_iff_exists]
    let M : FunctionalModel F V := ⟨fun _ ↦ ∅⟩
    obtain ⟨t₀⟩ := F.nonempty_T w
    have hmem := hval M ⟨w, t₀⟩
    simp only [Formula.mem_truthSet_or, Formula.mem_truthSet_P_standard,
      Formula.mem_truthSet_F_standard] at hmem
    rcases (show ∃ s : F.T w, (⟨w, s⟩ : F.Coord) ∈ (Formula.box .bot).truthSet .standard M by
      rcases hmem with ⟨s, _, hs⟩ | ⟨s, _, hs⟩ <;> exact ⟨s, hs⟩) with ⟨s, hs⟩
    rw [mem_truthSet_box_bot_iff_notMem_fwDom] at hs
    exact ⟨s, fun hdom ↦ hs (F.mem_fwDom.mpr ⟨w', hdom⟩)⟩
  · rintro hntot M ⟨w, t⟩
    simp only [Formula.mem_truthSet_or, Formula.mem_truthSet_P_standard,
      Formula.mem_truthSet_F_standard]
    by_cases hex : ∃ w' : W, F.hasFunc w w'
    · rcases hex with ⟨w', hw'⟩
      have hdomEq : (F.func w w').Dom = F.fwDom w := hM.isUDom.dom_eq_fwDom hw'
      rcases (isNonTotalPFun_iff_exists (F.func w w')).mp
          (FuncProp.holds_nonTotality.mp (hntot w w' hw')) with ⟨s, hs⟩
      have hs_box : (⟨w, s⟩ : F.Coord) ∈ (Formula.box .bot).truthSet .standard M :=
        (mem_truthSet_box_bot_iff_notMem_fwDom .standard M w s).mpr (hdomEq ▸ hs)
      exact ((hF w).2 s t).elim (fun hst ↦ Or.inl ⟨s, hst, hs_box⟩)
        (fun hts ↦ Or.inr ⟨s, hts, hs_box⟩)
    · push Not at hex
      have ht_box : (⟨w, t⟩ : F.Coord) ∈ (Formula.box .bot).truthSet .standard M :=
        (mem_truthSet_box_bot_iff_notMem_fwDom .standard M w t).mpr
          (fun h ↦ let ⟨w', hdom⟩ := F.mem_fwDom.mp h; hex w' ⟨t, hdom⟩)
      exact Or.inr ⟨t, (hF w).1.1.1 t, ht_box⟩

/-- The formula $(\mathrm{Non\text{-}Tot})^2$ defines non-totality in $\mathsf{LO}^2$ and
$\mathsf{sLO}^2$ under both temporal interpretations. -/
theorem singleFormulaDefinesPropIn_nonTotality_minimalOrderFrameClass
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (sem : TemporalSem) :
    SingleFormulaDefinesPropIn sem (Formula.formNtot2 : Formula V) .nonTotality
      (minimalOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_minimal_of_iff fun _ hF hM ↦
    validInFrame_formNtot2_iff_satisfiesFuncProp_nonTotality hO hF hM sem

/-- The simplified formula $(\mathrm{Non\text{-}Tot})^2_\circ$ defines non-totality in
$\mathsf{LO}^2$ under the standard temporal interpretation. -/
theorem singleFormulaDefinesPropIn_nonTotality_LO_formNtot2Circ :
    SingleFormulaDefinesPropIn .standard (Formula.formNtot2Circ : Formula V) .nonTotality
      (minimalOrderFrameClass.{u} .LO) :=
  singleFormulaDefinesPropIn_minimal_of_iff fun _ hF hM ↦
    validInFrame_formNtot2Circ_standard_iff_satisfiesFuncProp_nonTotality hF hM

/-- Non-totality is definable in $\mathsf{LO}^2$ and $\mathsf{sLO}^2$ under both temporal
interpretations. -/
theorem isDefinableIn_nonTotality_minimalOrderFrameClass
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (sem : TemporalSem) :
    IsDefinableIn sem V .nonTotality (minimalOrderFrameClass.{u} O) :=
  (singleFormulaDefinesPropIn_nonTotality_minimalOrderFrameClass hO sem).isDefinableIn

/-! #### Constancy -/

/-- Over minimal linearly ordered or strictly linearly ordered frames, the formula
$\lozenge p \to (H\square p \land G\square p)$ is valid in $\Sigma$ under `sem` iff every active
accessibility function in $\Sigma$ is constant. -/
theorem validInFrame_formCon2_iff_satisfiesFuncProp_constancy
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (hF : F.IsOfOrderType O)
    (hM : F.IsMinimal) (sem : TemporalSem) (p : V) :
    (Formula.formCon2 p).ValidInFrame sem F ↔ F.SatisfiesFuncProp .constancy := by
  rw [Formula.formCon2_eq, F.satisfiesFuncProp_iff]
  have hB : ∀ {sem' : TemporalSem} (M : FunctionalModel F V) (w' : W) (b : F.T w'),
      (⟨w', b⟩ : F.Coord) ∈ (Formula.var p).truthSet sem' M ↔
        F.toCoord w' '' ({b} : Set (F.T w')) ⊆ M.val p := by
    intro _ _ _ _; simp
  cases sem
  · rcases hO with rfl | rfl
    · have hrefl : ∀ (w : W) (s : F.T w), F.R w s s := fun w s ↦ (hF w).1.1.1 s
      rw [validInFrame_imp_dia_iff_forall_image_subset hM hB
        (fun M w t ↦ mem_truthSet_H_and_G_standard_iff_image_subset hrefl M (.box (.var p)) w t)]
      refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
      rw [FuncProp.holds_constancy, isConstantPFun_iff_subset (hF w).isLinearConnectedRel]
      refine forall_congr' fun t ↦ forall₂_congr fun b hb ↦ ?_
      have hset : weakPred (F.R w) t ∪ weakSucc (F.R w) t =
          (strictPred (F.R w) t ∪ strictSucc (F.R w) t) ∪ {t} := by
        rw [weakPred_eq_strictPred_union_singleton, weakSucc_eq_strictSucc_union_singleton]
        ext s; simp only [mem_union, mem_singleton_iff]; tauto
      rw [hset, pfun_image_union_singleton_subset_iff hb (mem_singleton b), pfun_image_union_]
    · rw [validInFrame_standard_iff_strict_of_irrefl (fun w s ↦ (hF w).1.1 s),
        validInFrame_imp_dia_iff_forall_image_subset hM hB
          (fun M w t ↦ mem_truthSet_H_and_G_strict_iff_image_subset M (.box (.var p)) w t)]
      refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
      rw [FuncProp.holds_constancy, isConstantPFun_iff_subset (hF w).isLinearConnectedRel]
      refine forall_congr' fun t ↦ forall₂_congr fun b _ ↦ ?_
      rw [pfun_image_union_]
  · rw [validInFrame_imp_dia_iff_forall_image_subset hM hB
      (fun M w t ↦ mem_truthSet_H_and_G_strict_iff_image_subset M (.box (.var p)) w t)]
    refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
    rw [FuncProp.holds_constancy, isConstantPFun_iff_subset ((hF w).toIsLinearConnectedRel hO)]
    refine forall_congr' fun t ↦ forall₂_congr fun b _ ↦ ?_
    rw [pfun_image_union_]

/-- The formula $(\mathrm{Con})^2$ defines constancy in $\mathsf{LO}^2$ and $\mathsf{sLO}^2$ under
both temporal interpretations. -/
theorem singleFormulaDefinesPropIn_constancy_minimalOrderFrameClass
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (sem : TemporalSem) (p : V) :
    SingleFormulaDefinesPropIn sem (Formula.formCon2 p) .constancy
      (minimalOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_minimal_of_iff fun _ hF hM ↦
    validInFrame_formCon2_iff_satisfiesFuncProp_constancy hO hF hM sem p

/-- Constancy is definable in $\mathsf{LO}^2$ and $\mathsf{sLO}^2$ under both temporal
interpretations whenever `V` is nonempty. -/
theorem isDefinableIn_constancy_minimalOrderFrameClass [Nonempty V]
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (sem : TemporalSem) :
    IsDefinableIn sem V .constancy (minimalOrderFrameClass.{u} O) :=
  let ⟨p⟩ := ‹Nonempty V›
  (singleFormulaDefinesPropIn_constancy_minimalOrderFrameClass hO sem p).isDefinableIn

/-! #### Injectivity -/

/-- Over minimal linearly ordered or strictly linearly ordered frames under the strict temporal
interpretation ($G^\ast, H^\ast$), the formula
$\lozenge(H^\ast p \land G^\ast p) \to (H^\ast\square p \land G^\ast\square p)$ is valid in
$\Sigma$ iff every active accessibility function in $\Sigma$ is injective. -/
theorem validInFrame_formInj2_strict_iff_satisfiesFuncProp_injectivity
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (hF : F.IsOfOrderType O)
    (hM : F.IsMinimal) (p : V) :
    (Formula.formInj2 p).ValidInFrame .strict F ↔ F.SatisfiesFuncProp .injectivity := by
  rw [Formula.formInj2_eq, F.satisfiesFuncProp_iff,
    validInFrame_imp_dia_iff_forall_image_subset hM
      (fun M w' b ↦ mem_truthSet_H_and_G_strict_iff_image_subset M (.var p) w' b)
      (fun M w t ↦ mem_truthSet_H_and_G_strict_iff_image_subset M (.box (.var p)) w t)]
  refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
  rw [FuncProp.holds_injectivity,
    isInjectivePFun_iff_subset ((hF w).toIsLinearConnectedRel hO)
      ((hF w').toIsLinearConnectedRel hO)]
  refine forall_congr' fun t ↦ forall₂_congr fun b _ ↦ ?_
  rw [pfun_image_union_]

/-- Over minimal strictly linearly ordered frames ($\mathsf{sLO}^2$) under the standard temporal
interpretation, the formula $\lozenge(Hp \land Gp) \to (H\square p \land G\square p)$ is valid in
$\Sigma$ iff every active accessibility function in $\Sigma$ is injective. -/
theorem validInFrame_formInj2_standard_iff_satisfiesFuncProp_injectivity
    (hF : F.IsOfOrderType .sLO) (hM : F.IsMinimal) (p : V) :
    (Formula.formInj2 p).ValidInFrame .standard F ↔ F.SatisfiesFuncProp .injectivity := by
  rw [validInFrame_standard_iff_strict_of_irrefl (fun w s ↦ (hF w).1.1 s)]
  exact validInFrame_formInj2_strict_iff_satisfiesFuncProp_injectivity (Or.inr rfl) hF hM p

/-- The formula $(\mathrm{Inj})^2$ defines injectivity in $\mathsf{sLO}^2$ under the standard
temporal interpretation. -/
theorem singleFormulaDefinesPropIn_injectivity_minimalOrderFrameClass_standard (p : V) :
    SingleFormulaDefinesPropIn .standard (Formula.formInj2 p) .injectivity
      (minimalOrderFrameClass.{u} .sLO) :=
  singleFormulaDefinesPropIn_minimal_of_iff fun _ hF hM ↦
    validInFrame_formInj2_standard_iff_satisfiesFuncProp_injectivity hF hM p

/-- The formula $(\mathrm{Inj})^2_\ast$ defines injectivity in $\mathsf{LO}^2$ and
$\mathsf{sLO}^2$ under the strict temporal interpretation. -/
theorem singleFormulaDefinesPropIn_injectivity_minimalOrderFrameClass_strict
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) (p : V) :
    SingleFormulaDefinesPropIn .strict (Formula.formInj2 p) .injectivity
      (minimalOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_minimal_of_iff fun _ hF hM ↦
    validInFrame_formInj2_strict_iff_satisfiesFuncProp_injectivity hO hF hM p

/-- Injectivity is definable in $\mathsf{sLO}^2$ under the standard temporal interpretation
whenever `V` is nonempty. -/
theorem isDefinableIn_injectivity_minimalOrderFrameClass_standard [Nonempty V] :
    IsDefinableIn .standard V .injectivity (minimalOrderFrameClass.{u} .sLO) :=
  let ⟨p⟩ := ‹Nonempty V›
  (singleFormulaDefinesPropIn_injectivity_minimalOrderFrameClass_standard p).isDefinableIn

/-- Injectivity is definable in $\mathsf{LO}^2$ and $\mathsf{sLO}^2$ under the strict temporal
interpretation whenever `V` is nonempty. -/
theorem isDefinableIn_injectivity_minimalOrderFrameClass_strict [Nonempty V]
    {O : OrderType} (hO : O = .LO ∨ O = .sLO) :
    IsDefinableIn .strict V .injectivity (minimalOrderFrameClass.{u} O) :=
  let ⟨p⟩ := ‹Nonempty V›
  (singleFormulaDefinesPropIn_injectivity_minimalOrderFrameClass_strict hO p).isDefinableIn

/-! #### Monotonicity -/

/-- Over minimal reflexive ordered frames ($\mathsf{PRE}^2, \mathsf{PO}^2, \mathsf{LO}^2$) under
the standard temporal interpretation, $\lozenge Gp \to G\square p$ is valid in $\Sigma$ iff every
active accessibility function in $\Sigma$ is increasing. -/
theorem validInFrame_formInc2_standard_iff_satisfiesFuncProp_monotonicity
    {O : OrderType} (hO : O = .PRE ∨ O = .PO ∨ O = .LO) (hF : F.IsOfOrderType O)
    (hM : F.IsMinimal) (p : V) :
    (Formula.formInc2 p).ValidInFrame .standard F ↔ F.SatisfiesFuncProp .monotonicity := by
  rw [Formula.formInc2_eq, F.satisfiesFuncProp_iff]
  have hrefl : ∀ (w : W) (s : F.T w), F.R w s s := fun w s ↦ (hF w).refl hO s
  rw [validInFrame_imp_dia_iff_forall_image_subset hM
    (fun M w' b ↦ mem_truthSet_G_standard_iff_image_subset hrefl M (.var p) w' b)
    (fun M w t ↦ mem_truthSet_G_standard_iff_image_subset hrefl M (.box (.var p)) w t)]
  refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
  rw [FuncProp.holds_monotonicity, isIncreasingPFun_iff_subset]
  refine forall_congr' fun t ↦ forall₂_congr fun b hb ↦ ?_
  exact pfun_image_union_singleton_subset_iff hb (self_mem_weakSucc (F.R w') b)

/-- Over any minimal frame under the strict temporal interpretation ($G^\ast, H^\ast$),
$\lozenge(p \land G^\ast p) \to G^\ast\square p$ is valid in $\Sigma$ iff every active
accessibility function in $\Sigma$ is increasing. -/
theorem validInFrame_formInc2Strict_strict_iff_satisfiesFuncProp_monotonicity
    (hM : F.IsMinimal) (p : V) :
    (Formula.formInc2Strict p).ValidInFrame .strict F ↔ F.SatisfiesFuncProp .monotonicity := by
  rw [Formula.formInc2Strict_eq, F.satisfiesFuncProp_iff,
    validInFrame_imp_dia_iff_forall_image_subset hM
      (fun M w' b ↦ mem_truthSet_and_G_strict_iff_image_subset M (.var p) w' b)
      (fun M w t ↦ mem_truthSet_G_strict_iff_image_subset M (.box (.var p)) w t)]
  refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
  rw [FuncProp.holds_monotonicity, isIncreasingPFun_iff_subset]

/-- Over minimal strict ordered frames ($\mathsf{sPRE}^2, \mathsf{sLO}^2$) under the standard
temporal interpretation, $\lozenge(p \land Gp) \to G\square p$ is valid in $\Sigma$ iff every
active accessibility function in $\Sigma$ is increasing. -/
theorem validInFrame_formInc2Strict_standard_iff_satisfiesFuncProp_monotonicity
    {O : OrderType} (hO : O = .sPRE ∨ O = .sLO) (hF : F.IsOfOrderType O)
    (hM : F.IsMinimal) (p : V) :
    (Formula.formInc2Strict p).ValidInFrame .standard F ↔ F.SatisfiesFuncProp .monotonicity := by
  rw [validInFrame_standard_iff_strict_of_irrefl (fun w s ↦ (hF w).irrefl hO s)]
  exact validInFrame_formInc2Strict_strict_iff_satisfiesFuncProp_monotonicity hM p

/-- The formula $(\mathrm{Inc})^2$ defines monotonicity in $\mathsf{PRE}^2$, $\mathsf{PO}^2$, and
$\mathsf{LO}^2$ under the standard temporal interpretation. -/
theorem singleFormulaDefinesPropIn_monotonicity_minimalOrderFrameClass_refl
    {O : OrderType} (hO : O = .PRE ∨ O = .PO ∨ O = .LO) (p : V) :
    SingleFormulaDefinesPropIn .standard (Formula.formInc2 p) .monotonicity
      (minimalOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_minimal_of_iff fun _ hF hM ↦
    validInFrame_formInc2_standard_iff_satisfiesFuncProp_monotonicity hO hF hM p

/-- The formula $(\mathrm{Inc})^2_s$ defines monotonicity in $\mathsf{sPRE}^2$ and
$\mathsf{sLO}^2$ under the standard temporal interpretation. -/
theorem singleFormulaDefinesPropIn_monotonicity_minimalOrderFrameClass_irrefl
    {O : OrderType} (hO : O = .sPRE ∨ O = .sLO) (p : V) :
    SingleFormulaDefinesPropIn .standard (Formula.formInc2Strict p) .monotonicity
      (minimalOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_minimal_of_iff fun _ hF hM ↦
    validInFrame_formInc2Strict_standard_iff_satisfiesFuncProp_monotonicity hO hF hM p

/-- The formula $(\mathrm{Inc})^2_s$ defines monotonicity in every minimal order class
$\mathsf{O}^2$ under the strict temporal interpretation. -/
theorem singleFormulaDefinesPropIn_monotonicity_minimalOrderFrameClass_strict
    (O : OrderType) (p : V) :
    SingleFormulaDefinesPropIn .strict (Formula.formInc2Strict p) .monotonicity
      (minimalOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_minimal_of_iff fun _ _ hM ↦
    validInFrame_formInc2Strict_strict_iff_satisfiesFuncProp_monotonicity hM p

/-- Monotonicity is definable in every minimal order class $\mathsf{O}^2$ under both temporal
interpretations whenever `V` is nonempty. -/
theorem isDefinableIn_monotonicity_minimalOrderFrameClass [Nonempty V]
    (O : OrderType) (sem : TemporalSem) :
    IsDefinableIn sem V .monotonicity (minimalOrderFrameClass.{u} O) := by
  obtain ⟨p⟩ := ‹Nonempty V›
  cases sem
  · rcases orderType_refl_or_irrefl O with hO | hO
    · exact
        (singleFormulaDefinesPropIn_monotonicity_minimalOrderFrameClass_refl hO p).isDefinableIn
    · exact
        (singleFormulaDefinesPropIn_monotonicity_minimalOrderFrameClass_irrefl hO p).isDefinableIn
  · exact
      (singleFormulaDefinesPropIn_monotonicity_minimalOrderFrameClass_strict O p).isDefinableIn

/-! #### Antitonicity -/

/-- Over minimal reflexive ordered frames ($\mathsf{PRE}^2, \mathsf{PO}^2, \mathsf{LO}^2$) under
the standard temporal interpretation, $\lozenge Gp \to H\square p$ is valid in $\Sigma$ iff every
active accessibility function in $\Sigma$ is decreasing. -/
theorem validInFrame_formDec2_standard_iff_satisfiesFuncProp_antitonicity
    {O : OrderType} (hO : O = .PRE ∨ O = .PO ∨ O = .LO) (hF : F.IsOfOrderType O)
    (hM : F.IsMinimal) (p : V) :
    (Formula.formDec2 p).ValidInFrame .standard F ↔ F.SatisfiesFuncProp .antitonicity := by
  rw [Formula.formDec2_eq, F.satisfiesFuncProp_iff]
  have hrefl : ∀ (w : W) (s : F.T w), F.R w s s := fun w s ↦ (hF w).refl hO s
  rw [validInFrame_imp_dia_iff_forall_image_subset hM
    (fun M w' b ↦ mem_truthSet_G_standard_iff_image_subset hrefl M (.var p) w' b)
    (fun M w t ↦ mem_truthSet_H_standard_iff_image_subset hrefl M (.box (.var p)) w t)]
  refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
  rw [FuncProp.holds_antitonicity, isDecreasingPFun_iff_strictPred_subset]
  refine forall_congr' fun t ↦ forall₂_congr fun b hb ↦ ?_
  exact pfun_image_union_singleton_subset_iff hb (self_mem_weakSucc (F.R w') b)

/-- Over any minimal frame under the strict temporal interpretation ($G^\ast, H^\ast$),
$\lozenge(p \land G^\ast p) \to H^\ast\square p$ is valid in $\Sigma$ iff every active
accessibility function in $\Sigma$ is decreasing. -/
theorem validInFrame_formDec2Strict_strict_iff_satisfiesFuncProp_antitonicity
    (hM : F.IsMinimal) (p : V) :
    (Formula.formDec2Strict p).ValidInFrame .strict F ↔ F.SatisfiesFuncProp .antitonicity := by
  rw [Formula.formDec2Strict_eq, F.satisfiesFuncProp_iff,
    validInFrame_imp_dia_iff_forall_image_subset hM
      (fun M w' b ↦ mem_truthSet_and_G_strict_iff_image_subset M (.var p) w' b)
      (fun M w t ↦ mem_truthSet_H_strict_iff_image_subset M (.box (.var p)) w t)]
  refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
  rw [FuncProp.holds_antitonicity, isDecreasingPFun_iff_strictPred_subset]

/-- Over minimal strict ordered frames ($\mathsf{sPRE}^2, \mathsf{sLO}^2$) under the standard
temporal interpretation, $\lozenge(p \land Gp) \to H\square p$ is valid in $\Sigma$ iff every
active accessibility function in $\Sigma$ is decreasing. -/
theorem validInFrame_formDec2Strict_standard_iff_satisfiesFuncProp_antitonicity
    {O : OrderType} (hO : O = .sPRE ∨ O = .sLO) (hF : F.IsOfOrderType O)
    (hM : F.IsMinimal) (p : V) :
    (Formula.formDec2Strict p).ValidInFrame .standard F ↔ F.SatisfiesFuncProp .antitonicity := by
  rw [validInFrame_standard_iff_strict_of_irrefl (fun w s ↦ (hF w).irrefl hO s)]
  exact validInFrame_formDec2Strict_strict_iff_satisfiesFuncProp_antitonicity hM p

/-- The formula $(\mathrm{Dec})^2$ defines antitonicity in $\mathsf{PRE}^2$, $\mathsf{PO}^2$, and
$\mathsf{LO}^2$ under the standard temporal interpretation. -/
theorem singleFormulaDefinesPropIn_antitonicity_minimalOrderFrameClass_refl
    {O : OrderType} (hO : O = .PRE ∨ O = .PO ∨ O = .LO) (p : V) :
    SingleFormulaDefinesPropIn .standard (Formula.formDec2 p) .antitonicity
      (minimalOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_minimal_of_iff fun _ hF hM ↦
    validInFrame_formDec2_standard_iff_satisfiesFuncProp_antitonicity hO hF hM p

/-- The formula $(\mathrm{Dec})^2_s$ defines antitonicity in $\mathsf{sPRE}^2$ and
$\mathsf{sLO}^2$ under the standard temporal interpretation. -/
theorem singleFormulaDefinesPropIn_antitonicity_minimalOrderFrameClass_irrefl
    {O : OrderType} (hO : O = .sPRE ∨ O = .sLO) (p : V) :
    SingleFormulaDefinesPropIn .standard (Formula.formDec2Strict p) .antitonicity
      (minimalOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_minimal_of_iff fun _ hF hM ↦
    validInFrame_formDec2Strict_standard_iff_satisfiesFuncProp_antitonicity hO hF hM p

/-- The formula $(\mathrm{Dec})^2_s$ defines antitonicity in every minimal order class
$\mathsf{O}^2$ under the strict temporal interpretation. -/
theorem singleFormulaDefinesPropIn_antitonicity_minimalOrderFrameClass_strict
    (O : OrderType) (p : V) :
    SingleFormulaDefinesPropIn .strict (Formula.formDec2Strict p) .antitonicity
      (minimalOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_minimal_of_iff fun _ _ hM ↦
    validInFrame_formDec2Strict_strict_iff_satisfiesFuncProp_antitonicity hM p

/-- Antitonicity is definable in every minimal order class $\mathsf{O}^2$ under both temporal
interpretations whenever `V` is nonempty. -/
theorem isDefinableIn_antitonicity_minimalOrderFrameClass [Nonempty V]
    (O : OrderType) (sem : TemporalSem) :
    IsDefinableIn sem V .antitonicity (minimalOrderFrameClass.{u} O) := by
  obtain ⟨p⟩ := ‹Nonempty V›
  cases sem
  · rcases orderType_refl_or_irrefl O with hO | hO
    · exact
        (singleFormulaDefinesPropIn_antitonicity_minimalOrderFrameClass_refl hO p).isDefinableIn
    · exact
        (singleFormulaDefinesPropIn_antitonicity_minimalOrderFrameClass_irrefl hO p).isDefinableIn
  · exact
      (singleFormulaDefinesPropIn_antitonicity_minimalOrderFrameClass_strict O p).isDefinableIn

/-! #### Strict Monotonicity -/

/-- Over any minimal frame under the strict temporal interpretation ($G^\ast, H^\ast$),
$\lozenge G^\ast p \to G^\ast\square p$ is valid in $\Sigma$ iff every active accessibility
function in $\Sigma$ is strictly increasing. -/
theorem validInFrame_formInc2_strict_iff_satisfiesFuncProp_strictMonotonicity
    (hM : F.IsMinimal) (p : V) :
    (Formula.formInc2 p).ValidInFrame .strict F ↔ F.SatisfiesFuncProp .strictMonotonicity := by
  rw [Formula.formInc2_eq, F.satisfiesFuncProp_iff,
    validInFrame_imp_dia_iff_forall_image_subset hM
      (fun M w' b ↦ mem_truthSet_G_strict_iff_image_subset M (.var p) w' b)
      (fun M w t ↦ mem_truthSet_G_strict_iff_image_subset M (.box (.var p)) w t)]
  refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
  rw [FuncProp.holds_strictMonotonicity, isStrictlyIncreasingPFun_iff_subset]

/-- Over minimal strict ordered frames ($\mathsf{sPRE}^2, \mathsf{sLO}^2$) under the standard
temporal interpretation, $\lozenge Gp \to G\square p$ is valid in $\Sigma$ iff every active
accessibility function in $\Sigma$ is strictly increasing. -/
theorem validInFrame_formInc2_standard_iff_satisfiesFuncProp_strictMonotonicity
    {O : OrderType} (hO : O = .sPRE ∨ O = .sLO) (hF : F.IsOfOrderType O)
    (hM : F.IsMinimal) (p : V) :
    (Formula.formInc2 p).ValidInFrame .standard F ↔
      F.SatisfiesFuncProp .strictMonotonicity := by
  rw [validInFrame_standard_iff_strict_of_irrefl (fun w s ↦ (hF w).irrefl hO s)]
  exact validInFrame_formInc2_strict_iff_satisfiesFuncProp_strictMonotonicity hM p

/-- The formula $(\mathrm{Inc})^2$ defines strict monotonicity in $\mathsf{sPRE}^2$ and
$\mathsf{sLO}^2$ under the standard temporal interpretation. -/
theorem singleFormulaDefinesPropIn_strictMonotonicity_minimalOrderFrameClass_standard
    {O : OrderType} (hO : O = .sPRE ∨ O = .sLO) (p : V) :
    SingleFormulaDefinesPropIn .standard (Formula.formInc2 p) .strictMonotonicity
      (minimalOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_minimal_of_iff fun _ hF hM ↦
    validInFrame_formInc2_standard_iff_satisfiesFuncProp_strictMonotonicity hO hF hM p

/-- The formula $(\mathrm{Inc})^2_\ast$ defines strict monotonicity in every minimal order class
$\mathsf{O}^2$ under the strict temporal interpretation. -/
theorem singleFormulaDefinesPropIn_strictMonotonicity_minimalOrderFrameClass_strict
    (O : OrderType) (p : V) :
    SingleFormulaDefinesPropIn .strict (Formula.formInc2 p) .strictMonotonicity
      (minimalOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_minimal_of_iff fun _ _ hM ↦
    validInFrame_formInc2_strict_iff_satisfiesFuncProp_strictMonotonicity hM p

/-- Strict monotonicity is definable in $\mathsf{sPRE}^2$ and $\mathsf{sLO}^2$ under the standard
temporal interpretation whenever `V` is nonempty. -/
theorem isDefinableIn_strictMonotonicity_minimalOrderFrameClass_standard [Nonempty V]
    {O : OrderType} (hO : O = .sPRE ∨ O = .sLO) :
    IsDefinableIn .standard V .strictMonotonicity (minimalOrderFrameClass.{u} O) :=
  let ⟨p⟩ := ‹Nonempty V›
  (singleFormulaDefinesPropIn_strictMonotonicity_minimalOrderFrameClass_standard
    hO p).isDefinableIn

/-- Strict monotonicity is definable in every minimal order class $\mathsf{O}^2$ under the strict
temporal interpretation whenever `V` is nonempty. -/
theorem isDefinableIn_strictMonotonicity_minimalOrderFrameClass_strict [Nonempty V]
    (O : OrderType) :
    IsDefinableIn .strict V .strictMonotonicity (minimalOrderFrameClass.{u} O) :=
  let ⟨p⟩ := ‹Nonempty V›
  (singleFormulaDefinesPropIn_strictMonotonicity_minimalOrderFrameClass_strict O p).isDefinableIn

/-! #### Strict Antitonicity -/

/-- Over any minimal frame under the strict temporal interpretation ($G^\ast, H^\ast$),
$\lozenge G^\ast p \to H^\ast\square p$ is valid in $\Sigma$ iff every active accessibility
function in $\Sigma$ is strictly decreasing. -/
theorem validInFrame_formDec2_strict_iff_satisfiesFuncProp_strictAntitonicity
    (hM : F.IsMinimal) (p : V) :
    (Formula.formDec2 p).ValidInFrame .strict F ↔ F.SatisfiesFuncProp .strictAntitonicity := by
  rw [Formula.formDec2_eq, F.satisfiesFuncProp_iff,
    validInFrame_imp_dia_iff_forall_image_subset hM
      (fun M w' b ↦ mem_truthSet_G_strict_iff_image_subset M (.var p) w' b)
      (fun M w t ↦ mem_truthSet_H_strict_iff_image_subset M (.box (.var p)) w t)]
  refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
  rw [FuncProp.holds_strictAntitonicity, isStrictlyDecreasingPFun_iff_strictPred_subset]

/-- Over minimal strict ordered frames ($\mathsf{sPRE}^2, \mathsf{sLO}^2$) under the standard
temporal interpretation, $\lozenge Gp \to H\square p$ is valid in $\Sigma$ iff every active
accessibility function in $\Sigma$ is strictly decreasing. -/
theorem validInFrame_formDec2_standard_iff_satisfiesFuncProp_strictAntitonicity
    {O : OrderType} (hO : O = .sPRE ∨ O = .sLO) (hF : F.IsOfOrderType O)
    (hM : F.IsMinimal) (p : V) :
    (Formula.formDec2 p).ValidInFrame .standard F ↔
      F.SatisfiesFuncProp .strictAntitonicity := by
  rw [validInFrame_standard_iff_strict_of_irrefl (fun w s ↦ (hF w).irrefl hO s)]
  exact validInFrame_formDec2_strict_iff_satisfiesFuncProp_strictAntitonicity hM p

/-- The formula $(\mathrm{Dec})^2$ defines strict antitonicity in $\mathsf{sPRE}^2$ and
$\mathsf{sLO}^2$ under the standard temporal interpretation. -/
theorem singleFormulaDefinesPropIn_strictAntitonicity_minimalOrderFrameClass_standard
    {O : OrderType} (hO : O = .sPRE ∨ O = .sLO) (p : V) :
    SingleFormulaDefinesPropIn .standard (Formula.formDec2 p) .strictAntitonicity
      (minimalOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_minimal_of_iff fun _ hF hM ↦
    validInFrame_formDec2_standard_iff_satisfiesFuncProp_strictAntitonicity hO hF hM p

/-- The formula $(\mathrm{Dec})^2_\ast$ defines strict antitonicity in every minimal order class
$\mathsf{O}^2$ under the strict temporal interpretation. -/
theorem singleFormulaDefinesPropIn_strictAntitonicity_minimalOrderFrameClass_strict
    (O : OrderType) (p : V) :
    SingleFormulaDefinesPropIn .strict (Formula.formDec2 p) .strictAntitonicity
      (minimalOrderFrameClass.{u} O) :=
  singleFormulaDefinesPropIn_minimal_of_iff fun _ _ hM ↦
    validInFrame_formDec2_strict_iff_satisfiesFuncProp_strictAntitonicity hM p

/-- Strict antitonicity is definable in $\mathsf{sPRE}^2$ and $\mathsf{sLO}^2$ under the standard
temporal interpretation whenever `V` is nonempty. -/
theorem isDefinableIn_strictAntitonicity_minimalOrderFrameClass_standard [Nonempty V]
    {O : OrderType} (hO : O = .sPRE ∨ O = .sLO) :
    IsDefinableIn .standard V .strictAntitonicity (minimalOrderFrameClass.{u} O) :=
  let ⟨p⟩ := ‹Nonempty V›
  (singleFormulaDefinesPropIn_strictAntitonicity_minimalOrderFrameClass_standard
    hO p).isDefinableIn

/-- Strict antitonicity is definable in every minimal order class $\mathsf{O}^2$ under the strict
temporal interpretation whenever `V` is nonempty. -/
theorem isDefinableIn_strictAntitonicity_minimalOrderFrameClass_strict [Nonempty V]
    (O : OrderType) :
    IsDefinableIn .strict V .strictAntitonicity (minimalOrderFrameClass.{u} O) :=
  let ⟨p⟩ := ‹Nonempty V›
  (singleFormulaDefinesPropIn_strictAntitonicity_minimalOrderFrameClass_strict O p).isDefinableIn

/-! ### Equivalence of Past-Oriented Mirror Schemas over Minimal Frames -/

/-- Over minimal reflexive ordered frames ($\mathsf{PRE}^2, \mathsf{PO}^2, \mathsf{LO}^2$) under
the standard temporal interpretation, $\lozenge Hp \to H\square p$ is valid in $\Sigma$ iff every
active accessibility function in $\Sigma$ is increasing. -/
theorem validInFrame_formInc2Mirror_standard_iff_monotonicity
    {O : OrderType} (hO : O = .PRE ∨ O = .PO ∨ O = .LO) (hF : F.IsOfOrderType O)
    (hM : F.IsMinimal) (p : V) :
    (Formula.formInc2Mirror p).ValidInFrame .standard F ↔ F.SatisfiesFuncProp .monotonicity := by
  rw [Formula.formInc2Mirror_eq, F.satisfiesFuncProp_iff]
  have hrefl : ∀ (w : W) (s : F.T w), F.R w s s := fun w s ↦ (hF w).refl hO s
  rw [validInFrame_imp_dia_iff_forall_image_subset hM
    (fun M w' b ↦ mem_truthSet_H_standard_iff_image_subset hrefl M (.var p) w' b)
    (fun M w t ↦ mem_truthSet_H_standard_iff_image_subset hrefl M (.box (.var p)) w t)]
  refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
  rw [FuncProp.holds_monotonicity, isIncreasingPFun_iff_strictPred_subset]
  refine forall_congr' fun t ↦ forall₂_congr fun b hb ↦ ?_
  exact pfun_image_union_singleton_subset_iff hb (self_mem_weakPred (F.R w') b)

/-- Over any minimal frame under the strict temporal interpretation ($G^\ast, H^\ast$),
$\lozenge(p \land H^\ast p) \to H^\ast\square p$ is valid in $\Sigma$ iff every active
accessibility function in $\Sigma$ is increasing. -/
theorem validInFrame_formInc2StrictMirror_strict_iff_monotonicity
    (hM : F.IsMinimal) (p : V) :
    (Formula.formInc2StrictMirror p).ValidInFrame .strict F ↔
      F.SatisfiesFuncProp .monotonicity := by
  rw [Formula.formInc2StrictMirror_eq, F.satisfiesFuncProp_iff,
    validInFrame_imp_dia_iff_forall_image_subset hM
      (fun M w' b ↦ mem_truthSet_and_H_strict_iff_image_subset M (.var p) w' b)
      (fun M w t ↦ mem_truthSet_H_strict_iff_image_subset M (.box (.var p)) w t)]
  refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
  rw [FuncProp.holds_monotonicity, isIncreasingPFun_iff_strictPred_subset]

/-- Over minimal strict ordered frames ($\mathsf{sPRE}^2, \mathsf{sLO}^2$) under the standard
temporal interpretation, $\lozenge(p \land Hp) \to H\square p$ is valid in $\Sigma$ iff every
active accessibility function in $\Sigma$ is increasing. -/
theorem validInFrame_formInc2StrictMirror_standard_iff_monotonicity
    {O : OrderType} (hO : O = .sPRE ∨ O = .sLO) (hF : F.IsOfOrderType O)
    (hM : F.IsMinimal) (p : V) :
    (Formula.formInc2StrictMirror p).ValidInFrame .standard F ↔
      F.SatisfiesFuncProp .monotonicity := by
  rw [validInFrame_standard_iff_strict_of_irrefl (fun w s ↦ (hF w).irrefl hO s)]
  exact validInFrame_formInc2StrictMirror_strict_iff_monotonicity hM p

/-- Over minimal reflexive ordered frames ($\mathsf{PRE}^2, \mathsf{PO}^2, \mathsf{LO}^2$) under
the standard temporal interpretation, $\lozenge Hp \to G\square p$ is valid in $\Sigma$ iff every
active accessibility function in $\Sigma$ is decreasing. -/
theorem validInFrame_formDec2Mirror_standard_iff_antitonicity
    {O : OrderType} (hO : O = .PRE ∨ O = .PO ∨ O = .LO) (hF : F.IsOfOrderType O)
    (hM : F.IsMinimal) (p : V) :
    (Formula.formDec2Mirror p).ValidInFrame .standard F ↔ F.SatisfiesFuncProp .antitonicity := by
  rw [Formula.formDec2Mirror_eq, F.satisfiesFuncProp_iff]
  have hrefl : ∀ (w : W) (s : F.T w), F.R w s s := fun w s ↦ (hF w).refl hO s
  rw [validInFrame_imp_dia_iff_forall_image_subset hM
    (fun M w' b ↦ mem_truthSet_H_standard_iff_image_subset hrefl M (.var p) w' b)
    (fun M w t ↦ mem_truthSet_G_standard_iff_image_subset hrefl M (.box (.var p)) w t)]
  refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
  rw [FuncProp.holds_antitonicity, isDecreasingPFun_iff_subset]
  refine forall_congr' fun t ↦ forall₂_congr fun b hb ↦ ?_
  exact pfun_image_union_singleton_subset_iff hb (self_mem_weakPred (F.R w') b)

/-- Over any minimal frame under the strict temporal interpretation ($G^\ast, H^\ast$),
$\lozenge(p \land H^\ast p) \to G^\ast\square p$ is valid in $\Sigma$ iff every active
accessibility function in $\Sigma$ is decreasing. -/
theorem validInFrame_formDec2StrictMirror_strict_iff_antitonicity
    (hM : F.IsMinimal) (p : V) :
    (Formula.formDec2StrictMirror p).ValidInFrame .strict F ↔
      F.SatisfiesFuncProp .antitonicity := by
  rw [Formula.formDec2StrictMirror_eq, F.satisfiesFuncProp_iff,
    validInFrame_imp_dia_iff_forall_image_subset hM
      (fun M w' b ↦ mem_truthSet_and_H_strict_iff_image_subset M (.var p) w' b)
      (fun M w t ↦ mem_truthSet_G_strict_iff_image_subset M (.box (.var p)) w t)]
  refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
  rw [FuncProp.holds_antitonicity, isDecreasingPFun_iff_subset]

/-- Over minimal strict ordered frames ($\mathsf{sPRE}^2, \mathsf{sLO}^2$) under the standard
temporal interpretation, $\lozenge(p \land Hp) \to G\square p$ is valid in $\Sigma$ iff every
active accessibility function in $\Sigma$ is decreasing. -/
theorem validInFrame_formDec2StrictMirror_standard_iff_antitonicity
    {O : OrderType} (hO : O = .sPRE ∨ O = .sLO) (hF : F.IsOfOrderType O)
    (hM : F.IsMinimal) (p : V) :
    (Formula.formDec2StrictMirror p).ValidInFrame .standard F ↔
      F.SatisfiesFuncProp .antitonicity := by
  rw [validInFrame_standard_iff_strict_of_irrefl (fun w s ↦ (hF w).irrefl hO s)]
  exact validInFrame_formDec2StrictMirror_strict_iff_antitonicity hM p

/-- Over any minimal frame under the strict temporal interpretation ($G^\ast, H^\ast$),
$\lozenge H^\ast p \to H^\ast\square p$ is valid in $\Sigma$ iff every active accessibility
function in $\Sigma$ is strictly increasing. -/
theorem validInFrame_formInc2Mirror_strict_iff_strictMonotonicity
    (hM : F.IsMinimal) (p : V) :
    (Formula.formInc2Mirror p).ValidInFrame .strict F ↔
      F.SatisfiesFuncProp .strictMonotonicity := by
  rw [Formula.formInc2Mirror_eq, F.satisfiesFuncProp_iff,
    validInFrame_imp_dia_iff_forall_image_subset hM
      (fun M w' b ↦ mem_truthSet_H_strict_iff_image_subset M (.var p) w' b)
      (fun M w t ↦ mem_truthSet_H_strict_iff_image_subset M (.box (.var p)) w t)]
  refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
  rw [FuncProp.holds_strictMonotonicity, isStrictlyIncreasingPFun_iff_strictPred_subset]

/-- Over minimal strict ordered frames ($\mathsf{sPRE}^2, \mathsf{sLO}^2$) under the standard
temporal interpretation, $\lozenge Hp \to H\square p$ is valid in $\Sigma$ iff every active
accessibility function in $\Sigma$ is strictly increasing. -/
theorem validInFrame_formInc2Mirror_standard_iff_strictMonotonicity
    {O : OrderType} (hO : O = .sPRE ∨ O = .sLO) (hF : F.IsOfOrderType O)
    (hM : F.IsMinimal) (p : V) :
    (Formula.formInc2Mirror p).ValidInFrame .standard F ↔
      F.SatisfiesFuncProp .strictMonotonicity := by
  rw [validInFrame_standard_iff_strict_of_irrefl (fun w s ↦ (hF w).irrefl hO s)]
  exact validInFrame_formInc2Mirror_strict_iff_strictMonotonicity hM p

/-- Over any minimal frame under the strict temporal interpretation ($G^\ast, H^\ast$),
$\lozenge H^\ast p \to G^\ast\square p$ is valid in $\Sigma$ iff every active accessibility
function in $\Sigma$ is strictly decreasing. -/
theorem validInFrame_formDec2Mirror_strict_iff_strictAntitonicity
    (hM : F.IsMinimal) (p : V) :
    (Formula.formDec2Mirror p).ValidInFrame .strict F ↔
      F.SatisfiesFuncProp .strictAntitonicity := by
  rw [Formula.formDec2Mirror_eq, F.satisfiesFuncProp_iff,
    validInFrame_imp_dia_iff_forall_image_subset hM
      (fun M w' b ↦ mem_truthSet_H_strict_iff_image_subset M (.var p) w' b)
      (fun M w t ↦ mem_truthSet_G_strict_iff_image_subset M (.box (.var p)) w t)]
  refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
  rw [FuncProp.holds_strictAntitonicity, isStrictlyDecreasingPFun_iff_subset]

/-- Over minimal strict ordered frames ($\mathsf{sPRE}^2, \mathsf{sLO}^2$) under the standard
temporal interpretation, $\lozenge Hp \to G\square p$ is valid in $\Sigma$ iff every active
accessibility function in $\Sigma$ is strictly decreasing. -/
theorem validInFrame_formDec2Mirror_standard_iff_strictAntitonicity
    {O : OrderType} (hO : O = .sPRE ∨ O = .sLO) (hF : F.IsOfOrderType O)
    (hM : F.IsMinimal) (p : V) :
    (Formula.formDec2Mirror p).ValidInFrame .standard F ↔
      F.SatisfiesFuncProp .strictAntitonicity := by
  rw [validInFrame_standard_iff_strict_of_irrefl (fun w s ↦ (hF w).irrefl hO s)]
  exact validInFrame_formDec2Mirror_strict_iff_strictAntitonicity hM p

/-- Over any minimal ordered frame $\Sigma \in \mathsf{O}^2$ and under both temporal
interpretations, $\lozenge Hp \to H\square p$ and $\lozenge Gp \to G\square p$ are frame-validity
equivalent. -/
theorem validInFrame_formInc2Mirror_iff_formInc2
    {O : OrderType} (hF : F.IsOfOrderType O) (hM : F.IsMinimal)
    (sem : TemporalSem) (p : V) :
    (Formula.formInc2Mirror p).ValidInFrame sem F ↔ (Formula.formInc2 p).ValidInFrame sem F := by
  cases sem
  · rcases orderType_refl_or_irrefl O with hO | hO
    · exact (validInFrame_formInc2Mirror_standard_iff_monotonicity hO hF hM p).trans
        (validInFrame_formInc2_standard_iff_satisfiesFuncProp_monotonicity hO hF hM p).symm
    · exact (validInFrame_formInc2Mirror_standard_iff_strictMonotonicity hO hF hM p).trans
        (validInFrame_formInc2_standard_iff_satisfiesFuncProp_strictMonotonicity hO hF hM p).symm
  · exact (validInFrame_formInc2Mirror_strict_iff_strictMonotonicity hM p).trans
      (validInFrame_formInc2_strict_iff_satisfiesFuncProp_strictMonotonicity hM p).symm

/-- Over any minimal ordered frame $\Sigma \in \mathsf{O}^2$ and under both temporal
interpretations, $\lozenge(p \land Hp) \to H\square p$ and $\lozenge(p \land Gp) \to G\square p$
are frame-validity equivalent. -/
theorem validInFrame_formInc2StrictMirror_iff_formInc2Strict
    {O : OrderType} (hF : F.IsOfOrderType O) (hM : F.IsMinimal)
    (sem : TemporalSem) (p : V) :
    (Formula.formInc2StrictMirror p).ValidInFrame sem F ↔
      (Formula.formInc2Strict p).ValidInFrame sem F := by
  cases sem
  · rcases orderType_refl_or_irrefl O with hO | hO
    · have hrefl : ∀ (w : W) (s : F.T w), F.R w s s := fun w s ↦ (hF w).refl hO s
      have h₁ : (Formula.formInc2StrictMirror p).ValidInFrame .standard F ↔
          F.SatisfiesFuncProp .monotonicity := by
        rw [Formula.formInc2StrictMirror_eq, F.satisfiesFuncProp_iff,
          validInFrame_imp_dia_iff_forall_image_subset hM
            (fun M w' b ↦ mem_truthSet_and_H_standard_iff_image_subset hrefl M (.var p) w' b)
            (fun M w t ↦ mem_truthSet_H_standard_iff_image_subset hrefl M (.box (.var p)) w t)]
        refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
        rw [FuncProp.holds_monotonicity, isIncreasingPFun_iff_strictPred_subset]
        refine forall_congr' fun t ↦ forall₂_congr fun b hb ↦ ?_
        exact pfun_image_union_singleton_subset_iff hb (self_mem_weakPred (F.R w') b)
      have h₂ : (Formula.formInc2Strict p).ValidInFrame .standard F ↔
          F.SatisfiesFuncProp .monotonicity := by
        rw [Formula.formInc2Strict_eq, F.satisfiesFuncProp_iff,
          validInFrame_imp_dia_iff_forall_image_subset hM
            (fun M w' b ↦ mem_truthSet_and_G_standard_iff_image_subset hrefl M (.var p) w' b)
            (fun M w t ↦ mem_truthSet_G_standard_iff_image_subset hrefl M (.box (.var p)) w t)]
        refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
        rw [FuncProp.holds_monotonicity, isIncreasingPFun_iff_subset]
        refine forall_congr' fun t ↦ forall₂_congr fun b hb ↦ ?_
        exact pfun_image_union_singleton_subset_iff hb (self_mem_weakSucc (F.R w') b)
      exact h₁.trans h₂.symm
    · exact (validInFrame_formInc2StrictMirror_standard_iff_monotonicity hO hF hM p).trans
        (validInFrame_formInc2Strict_standard_iff_satisfiesFuncProp_monotonicity hO hF hM p).symm
  · exact (validInFrame_formInc2StrictMirror_strict_iff_monotonicity hM p).trans
      (validInFrame_formInc2Strict_strict_iff_satisfiesFuncProp_monotonicity hM p).symm

/-- Over any minimal ordered frame $\Sigma \in \mathsf{O}^2$ and under both temporal
interpretations, $\lozenge Hp \to G\square p$ and $\lozenge Gp \to H\square p$ are frame-validity
equivalent. -/
theorem validInFrame_formDec2Mirror_iff_formDec2
    {O : OrderType} (hF : F.IsOfOrderType O) (hM : F.IsMinimal)
    (sem : TemporalSem) (p : V) :
    (Formula.formDec2Mirror p).ValidInFrame sem F ↔ (Formula.formDec2 p).ValidInFrame sem F := by
  cases sem
  · rcases orderType_refl_or_irrefl O with hO | hO
    · exact (validInFrame_formDec2Mirror_standard_iff_antitonicity hO hF hM p).trans
        (validInFrame_formDec2_standard_iff_satisfiesFuncProp_antitonicity hO hF hM p).symm
    · exact (validInFrame_formDec2Mirror_standard_iff_strictAntitonicity hO hF hM p).trans
        (validInFrame_formDec2_standard_iff_satisfiesFuncProp_strictAntitonicity hO hF hM p).symm
  · exact (validInFrame_formDec2Mirror_strict_iff_strictAntitonicity hM p).trans
      (validInFrame_formDec2_strict_iff_satisfiesFuncProp_strictAntitonicity hM p).symm

/-- Over any minimal ordered frame $\Sigma \in \mathsf{O}^2$ and under both temporal
interpretations, $\lozenge(p \land Hp) \to G\square p$ and $\lozenge(p \land Gp) \to H\square p$
are frame-validity equivalent. -/
theorem validInFrame_formDec2StrictMirror_iff_formDec2Strict
    {O : OrderType} (hF : F.IsOfOrderType O) (hM : F.IsMinimal)
    (sem : TemporalSem) (p : V) :
    (Formula.formDec2StrictMirror p).ValidInFrame sem F ↔
      (Formula.formDec2Strict p).ValidInFrame sem F := by
  cases sem
  · rcases orderType_refl_or_irrefl O with hO | hO
    · have hrefl : ∀ (w : W) (s : F.T w), F.R w s s := fun w s ↦ (hF w).refl hO s
      have h₁ : (Formula.formDec2StrictMirror p).ValidInFrame .standard F ↔
          F.SatisfiesFuncProp .antitonicity := by
        rw [Formula.formDec2StrictMirror_eq, F.satisfiesFuncProp_iff,
          validInFrame_imp_dia_iff_forall_image_subset hM
            (fun M w' b ↦ mem_truthSet_and_H_standard_iff_image_subset hrefl M (.var p) w' b)
            (fun M w t ↦ mem_truthSet_G_standard_iff_image_subset hrefl M (.box (.var p)) w t)]
        refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
        rw [FuncProp.holds_antitonicity, isDecreasingPFun_iff_subset]
        refine forall_congr' fun t ↦ forall₂_congr fun b hb ↦ ?_
        exact pfun_image_union_singleton_subset_iff hb (self_mem_weakPred (F.R w') b)
      have h₂ : (Formula.formDec2Strict p).ValidInFrame .standard F ↔
          F.SatisfiesFuncProp .antitonicity := by
        rw [Formula.formDec2Strict_eq, F.satisfiesFuncProp_iff,
          validInFrame_imp_dia_iff_forall_image_subset hM
            (fun M w' b ↦ mem_truthSet_and_G_standard_iff_image_subset hrefl M (.var p) w' b)
            (fun M w t ↦ mem_truthSet_H_standard_iff_image_subset hrefl M (.box (.var p)) w t)]
        refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
        rw [FuncProp.holds_antitonicity, isDecreasingPFun_iff_strictPred_subset]
        refine forall_congr' fun t ↦ forall₂_congr fun b hb ↦ ?_
        exact pfun_image_union_singleton_subset_iff hb (self_mem_weakSucc (F.R w') b)
      exact h₁.trans h₂.symm
    · exact (validInFrame_formDec2StrictMirror_standard_iff_antitonicity hO hF hM p).trans
        (validInFrame_formDec2Strict_standard_iff_satisfiesFuncProp_antitonicity hO hF hM p).symm
  · exact (validInFrame_formDec2StrictMirror_strict_iff_antitonicity hM p).trans
      (validInFrame_formDec2Strict_strict_iff_satisfiesFuncProp_antitonicity hM p).symm

end MinimalSchemaEquivalences

end Papers.arxiv_2607_01110
