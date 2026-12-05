module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Hoefnagel, N. Martins-Ferreira, M.
   Sobral, "On the zero-classes of monoid semi-congruences", arXiv:2602.14015,
   https://arxiv.org/abs/2602.14015. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Papers.arxiv_2602_14015.SyntacticRelations

/-!
# Section 4 Subcategories, Clot Word Characterization, and Inclusions

This module defines the full subcategories of `SubmonoidPair` (`𝒞`) from Section 4 of *On the
zero-classes of monoid semi-congruences* (`arXiv:2602.14015`), establishes the syntactic clot word
condition, proves all full subcategory inclusions (`ObjectProperty.ιOfLE`), and proves the
internal-preorder and congruence characterizations of `𝒟_r`, `𝒟_l`, `𝒟_{h,r}`, and `𝒟_{h,l}`.

## Main declarations

- **Full subcategories (`ObjectProperty SubmonoidPair.{u}`)**: `propC1`, `propC2`, `propC3`,
  `propC4`, `propC5`, `propC0`, `propC05`, `propC10`, `propC20`, `propC30`, `propC40`, `propC50`,
  `propD`, `propDr`, `propDl`, `propDhr`, `propDhl`.
- **Clot word condition**: `finProd`, `clotWordProd`, `ClotWordCondition`,
  `isClot_iff_clotWordCondition`, `ClotWordCondition.conditionR`.
- **Inclusions**: `propC5_le_propC4`, `propC4_le_propC3`, `propC3_le_propC2`, `propC2_le_propC1`,
  `propC10_le_propC05`, `propC05_le_propC0`, `propC50_le_propC40`, `propC40_le_propC30`,
  `propC30_le_propC20`, `propC20_le_propC10`, `propC50_le_propC5`, `propC40_le_propC4`,
  `propC30_le_propC3`, `propC20_le_propC2`, `propC10_le_propC1`, `propC10_le_propC0`,
  `propC40_le_propDr`, `propC40_le_propDl`, `propDr_le_propD`, `propDl_le_propD`,
  `propD_le_propC05`, `propDhr_le_propDr`, `propDhl_le_propDl`, `propC50_le_propDhr`,
  `propC50_le_propDhl`.
- **Preorder, divisibility & congruence characterizations**: `propD_iff_forall_mul_mem`,
  `IsInternalPreorder.le_syntacticPreorderRel`, `propDr_iff_isInternalPreorder_rightDivPreorder`,
  `propDl_iff_isInternalPreorder_leftDivPreorder`,
  `propDr_rightDivPreorder_le_syntacticPreorderRel`,
  `propDl_leftDivPreorder_le_syntacticPreorderRel`, `propDhr_iff_rightDivPreorder_congruence`,
  `propDhl_iff_leftDivPreorder_congruence`.

## Source correspondence

- `main.tex`, Section 4 (lines 268–381).

## Formalization notes

- **Section 4 `𝒟_h`** (`main.tex:376–379`): the full subcategory of `𝒟_r` with `M` a group
  (`propDhr`) and the full subcategory of `𝒟_l` with `M` a group (`propDhl`) are distinct;
  the congruence criterion characterizes `rightDivPreorder M` on `propDr`
  (`propDhr_iff_rightDivPreorder_congruence`) and `leftDivPreorder M` on `propDl`
  (`propDhl_iff_leftDivPreorder_congruence`), not `syntacticPreorderRel M`.
-/

public section

namespace Papers.arxiv_2602_14015

open CategoryTheory

universe u

section SubcategoryDefinitions

/-- `𝒞₁`: pairs `(A, M)` where `R_M` is an internal relation (equivalently, semi-congruence). -/
def propC1 : ObjectProperty SubmonoidPair.{u} :=
  fun P ↦ IsMonoidInternalRel (mRel (P.sub : Set P.obj))

/-- `𝒞₂`: pairs `(A, M)` satisfying condition `(*)`. -/
def propC2 : ObjectProperty SubmonoidPair.{u} :=
  fun P ↦ ConditionStar P.sub

/-- `𝒞₃`: pairs `(A, M)` where `A` is a Dedekind finite monoid. -/
def propC3 : ObjectProperty SubmonoidPair.{u} :=
  fun P ↦ IsDedekindFiniteMonoid P.obj

/-- `𝒞₄`: pairs `(A, M)` where `A` is a group (`IsMonoidGroup P.obj`). -/
def propC4 : ObjectProperty SubmonoidPair.{u} :=
  fun P ↦ IsMonoidGroup P.obj

/-- `𝒞₅`: pairs `(A, M)` where both `A` and `M` are groups. -/
def propC5 : ObjectProperty SubmonoidPair.{u} :=
  fun P ↦ IsMonoidGroup P.obj ∧ IsSubmonoidGroup P.sub

/-- `𝒞₀`: pairs `(A, M)` where `M = [1]_{R_M}` (equivalently, `ConditionR M`). -/
def propC0 : ObjectProperty SubmonoidPair.{u} :=
  fun P ↦ (P.sub : Set P.obj) = zeroClass (mRel (P.sub : Set P.obj))

/-- `𝒞_{0.5}`: pairs `(A, M)` where `M` is a clot of `A`. -/
def propC05 : ObjectProperty SubmonoidPair.{u} :=
  fun P ↦ IsClot P.sub

/-- `𝒞_{(1,0)} = 𝒞₁ ⊓ 𝒞₀`. -/
def propC10 : ObjectProperty SubmonoidPair.{u} := propC1 ⊓ propC0

/-- `𝒞_{(2,0)} = 𝒞₂ ⊓ 𝒞₀`. -/
def propC20 : ObjectProperty SubmonoidPair.{u} := propC2 ⊓ propC0

/-- `𝒞_{(3,0)} = 𝒞₃ ⊓ 𝒞₀`. -/
def propC30 : ObjectProperty SubmonoidPair.{u} := propC3 ⊓ propC0

/-- `𝒞_{(4,0)} = 𝒞₄ ⊓ 𝒞₀`. -/
def propC40 : ObjectProperty SubmonoidPair.{u} := propC4 ⊓ propC0

/-- `𝒞_{(5,0)} = 𝒞₅ ⊓ 𝒞₀`. -/
def propC50 : ObjectProperty SubmonoidPair.{u} := propC5 ⊓ propC0

/-- `𝒟`: pairs `(A, M)` where `M` is a positive cone (`M = [1]_{≤_M}`). -/
def propD : ObjectProperty SubmonoidPair.{u} :=
  fun P ↦ IsPositiveCone P.sub

/-- `𝒟_r`: pairs `(A, M)` in `𝒟` where `M` is right homogeneous. -/
def propDr : ObjectProperty SubmonoidPair.{u} :=
  fun P ↦ IsPositiveCone P.sub ∧ IsRightHomogeneous P.sub

/-- `𝒟_l`: pairs `(A, M)` in `𝒟` where `M` is left homogeneous. -/
def propDl : ObjectProperty SubmonoidPair.{u} :=
  fun P ↦ IsPositiveCone P.sub ∧ IsLeftHomogeneous P.sub

/-- `𝒟_{h,r}`: pairs `(A, M)` in `𝒟_r` where `M` is a group. -/
def propDhr : ObjectProperty SubmonoidPair.{u} :=
  fun P ↦ (IsPositiveCone P.sub ∧ IsRightHomogeneous P.sub) ∧ IsSubmonoidGroup P.sub

/-- `𝒟_{h,l}`: pairs `(A, M)` in `𝒟_l` where `M` is a group. -/
def propDhl : ObjectProperty SubmonoidPair.{u} :=
  fun P ↦ (IsPositiveCone P.sub ∧ IsLeftHomogeneous P.sub) ∧ IsSubmonoidGroup P.sub

@[simp, grind =] theorem propC1_apply (P : SubmonoidPair.{u}) :
    propC1 P ↔ IsMonoidInternalRel (mRel (P.sub : Set P.obj)) := by rfl

@[simp, grind =] theorem propC2_apply (P : SubmonoidPair.{u}) :
    propC2 P ↔ ConditionStar P.sub := by rfl

@[simp, grind =] theorem propC3_apply (P : SubmonoidPair.{u}) :
    propC3 P ↔ IsDedekindFiniteMonoid P.obj := by rfl

@[simp, grind =] theorem propC4_apply (P : SubmonoidPair.{u}) :
    propC4 P ↔ IsMonoidGroup P.obj := by rfl

@[simp, grind =] theorem propC5_apply (P : SubmonoidPair.{u}) :
    propC5 P ↔ IsMonoidGroup P.obj ∧ IsSubmonoidGroup P.sub := by rfl

@[simp, grind =] theorem propC0_apply (P : SubmonoidPair.{u}) :
    propC0 P ↔ (P.sub : Set P.obj) = zeroClass (mRel (P.sub : Set P.obj)) := by rfl

@[simp, grind =] theorem propC05_apply (P : SubmonoidPair.{u}) :
    propC05 P ↔ IsClot P.sub := by rfl

@[simp, grind =] theorem propC10_apply (P : SubmonoidPair.{u}) :
    propC10 P ↔ propC1 P ∧ propC0 P := by rfl

@[simp, grind =] theorem propC20_apply (P : SubmonoidPair.{u}) :
    propC20 P ↔ propC2 P ∧ propC0 P := by rfl

@[simp, grind =] theorem propC30_apply (P : SubmonoidPair.{u}) :
    propC30 P ↔ propC3 P ∧ propC0 P := by rfl

@[simp, grind =] theorem propC40_apply (P : SubmonoidPair.{u}) :
    propC40 P ↔ propC4 P ∧ propC0 P := by rfl

@[simp, grind =] theorem propC50_apply (P : SubmonoidPair.{u}) :
    propC50 P ↔ propC5 P ∧ propC0 P := by rfl

@[simp, grind =] theorem propD_apply (P : SubmonoidPair.{u}) :
    propD P ↔ IsPositiveCone P.sub := by rfl

@[simp, grind =] theorem propDr_apply (P : SubmonoidPair.{u}) :
    propDr P ↔ IsPositiveCone P.sub ∧ IsRightHomogeneous P.sub := by rfl

@[simp, grind =] theorem propDl_apply (P : SubmonoidPair.{u}) :
    propDl P ↔ IsPositiveCone P.sub ∧ IsLeftHomogeneous P.sub := by rfl

@[simp, grind =] theorem propDhr_apply (P : SubmonoidPair.{u}) :
    propDhr P ↔ (IsPositiveCone P.sub ∧ IsRightHomogeneous P.sub) ∧ IsSubmonoidGroup P.sub := by
  rfl

@[simp, grind =] theorem propDhl_apply (P : SubmonoidPair.{u}) :
    propDhl P ↔ (IsPositiveCone P.sub ∧ IsLeftHomogeneous P.sub) ∧ IsSubmonoidGroup P.sub := by
  rfl

end SubcategoryDefinitions

section ClotWordCharacterization

/-- Ordered finite product `a 0 * a 1 * ... * a (n - 1)` in an arbitrary monoid `A`. -/
def finProd {A : Type*} [Monoid A] : ∀ {n : ℕ}, (Fin n → A) → A
  | 0, _ => 1
  | _ + 1, a => a 0 * finProd (a ∘ Fin.succ)

@[simp, grind =]
theorem finProd_zero {A : Type*} [Monoid A] (a : Fin 0 → A) : finProd a = 1 := by rfl

@[simp, grind =]
theorem finProd_succ {A : Type*} [Monoid A] {n : ℕ} (a : Fin (n + 1) → A) :
    finProd a = a 0 * finProd (a ∘ Fin.succ) := by rfl

/-- Ordered interleaved product `a 0 * u 0 * a 1 * ... * u (n - 1) * a n` associated to
`a : Fin (n + 1) → A` and `u : Fin n → M`. -/
def clotWordProd {A : Type*} [Monoid A] {M : Submonoid A} :
    ∀ {n : ℕ}, (Fin (n + 1) → A) → (Fin n → M) → A
  | 0, a, _ => a 0
  | _ + 1, a, u => a 0 * (u 0 : A) * clotWordProd (a ∘ Fin.succ) (u ∘ Fin.succ)

@[simp, grind =]
theorem clotWordProd_zero {A : Type*} [Monoid A] {M : Submonoid A}
    (a : Fin 1 → A) (u : Fin 0 → M) : clotWordProd a u = a 0 := by rfl

@[simp, grind =]
theorem clotWordProd_succ {A : Type*} [Monoid A] {M : Submonoid A} {n : ℕ}
    (a : Fin (n + 2) → A) (u : Fin (n + 1) → M) :
    clotWordProd a u = a 0 * (u 0 : A) * clotWordProd (a ∘ Fin.succ) (u ∘ Fin.succ) := by rfl

/-- The syntactic word condition for clots (`\eqref{eq: clot}` in Section 4):
whenever `a₀ a₁ ... aₙ = 1` in `A` and `u₀, ..., u_{n-1} ∈ M`, we have
`a₀ u₀ a₁ ... a_{n-1} u_{n-1} aₙ ∈ M`. -/
def ClotWordCondition {A : Type*} [Monoid A] (M : Submonoid A) : Prop :=
  ∀ n : ℕ, ∀ a : Fin (n + 1) → A, ∀ u : Fin n → M,
    finProd a = 1 → clotWordProd a u ∈ M

private inductive ClotGen {A : Type*} [Monoid A] (M : Submonoid A) : A → A → Prop
  | refl (a : A) : ClotGen M a a
  | one_mem {u : A} (hu : u ∈ M) : ClotGen M 1 u
  | mul {a b a' b' : A} : ClotGen M a b → ClotGen M a' b' → ClotGen M (a * a') (b * b')

private lemma clotGen_isSemiCongruence {A : Type*} [Monoid A] (M : Submonoid A) :
    IsSemiCongruence (ClotGen M) :=
  isSemiCongruence_iff.mpr
    ⟨ClotGen.refl, isMulCompatible_iff.mpr fun _ _ _ _ h₁ h₂ ↦ ClotGen.mul h₁ h₂⟩

private lemma list_rep_append {A : Type*} [Monoid A] {M : Submonoid A}
    (l₁ l₂ : List (A × M)) (t₁ t₂ : A) :
    ∃ l : List (A × M), ∃ t : A,
      (l.map Prod.fst).prod * t = ((l₁.map Prod.fst).prod * t₁) * ((l₂.map Prod.fst).prod * t₂) ∧
      (l.map (fun p ↦ p.1 * (p.2 : A))).prod * t =
        ((l₁.map (fun p ↦ p.1 * (p.2 : A))).prod * t₁) *
          ((l₂.map (fun p ↦ p.1 * (p.2 : A))).prod * t₂) := by
  cases l₂ with
  | nil =>
    refine ⟨l₁, t₁ * t₂, ?_, ?_⟩ <;> simp only [List.map_nil, List.prod_nil, one_mul, mul_assoc]
  | cons p l₂' =>
    refine ⟨l₁ ++ [(t₁ * p.1, p.2)] ++ l₂', t₂, ?_, ?_⟩ <;>
      simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one, mul_assoc]

private lemma clotGen_exists_list {A : Type*} [Monoid A] {M : Submonoid A} {a b : A}
    (h : ClotGen M a b) :
    ∃ l : List (A × M), ∃ t : A,
      (l.map Prod.fst).prod * t = a ∧
      (l.map (fun p ↦ p.1 * (p.2 : A))).prod * t = b := by
  induction h with
  | refl a =>
    exact ⟨[], a, one_mul a, one_mul a⟩
  | one_mem hu =>
    refine ⟨[(1, ⟨_, hu⟩)], 1, ?_, ?_⟩ <;>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul]
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨l₁, t₁, ha₁, hb₁⟩ := ih₁
    obtain ⟨l₂, t₂, ha₂, hb₂⟩ := ih₂
    obtain ⟨l, t, ha, hb⟩ := list_rep_append l₁ l₂ t₁ t₂
    exact ⟨l, t, ha.trans (by rw [ha₁, ha₂]), hb.trans (by rw [hb₁, hb₂])⟩

private lemma list_to_fin_prod {A : Type*} [Monoid A] {M : Submonoid A}
    (l : List (A × M)) (t : A) :
    ∃ (a : Fin (l.length + 1) → A) (u : Fin l.length → M),
      finProd a = (l.map Prod.fst).prod * t ∧
      clotWordProd a u = (l.map (fun p ↦ p.1 * (p.2 : A))).prod * t := by
  induction l with
  | nil =>
    refine ⟨fun _ ↦ t, fun i ↦ Fin.elim0 i, ?_, ?_⟩
    · simp only [finProd_succ, finProd_zero, mul_one, List.map_nil, List.prod_nil, one_mul]
    · simp only [clotWordProd_zero, List.map_nil, List.prod_nil, one_mul]
  | cons p l ih =>
    obtain ⟨a', u', ha', hb'⟩ := ih
    let a : Fin (l.length + 2) → A := Fin.cases p.1 a'
    let u : Fin (l.length + 1) → M := Fin.cases p.2 u'
    have ha0 : a 0 = p.1 := Fin.cases_zero
    have hu0 : u 0 = p.2 := Fin.cases_zero
    have ha_eq : a ∘ Fin.succ = a' := funext fun i ↦ Fin.cases_succ i
    have hu_eq : u ∘ Fin.succ = u' := funext fun i ↦ Fin.cases_succ i
    refine ⟨a, u, ?_, ?_⟩
    · rw [finProd_succ, ha0, ha_eq, ha', List.map_cons, List.prod_cons, mul_assoc]
    · rw [clotWordProd_succ, ha0, hu0, ha_eq, hu_eq, hb',
        List.map_cons, List.prod_cons]
      simp only [mul_assoc]

/-- **Clot word characterization** (`main.tex:309–313`, eq. `\eqref{eq: clot}`): a submonoid `M`
of `A` is a clot if and only if `ClotWordCondition M` holds. -/
theorem isClot_iff_clotWordCondition {A : Type*} [Monoid A] (M : Submonoid A) :
    IsClot M ↔ ClotWordCondition M := by
  constructor
  · intro hClot n a u hprod
    obtain ⟨S, hS, hEq⟩ := isClot_iff.mp hClot
    have hrel : ∀ (m : ℕ) (x : Fin (m + 1) → A) (v : Fin m → M),
        S (finProd x) (clotWordProd x v) := by
      intro m
      induction m with
      | zero =>
        intro x v
        simp only [finProd_succ, finProd_zero, mul_one, clotWordProd_zero]
        exact hS.refl (x 0)
      | succ m ih =>
        intro x v
        rw [finProd_succ, clotWordProd_succ]
        have hv : S 1 (v 0 : A) := mem_zeroClass_iff.mp (hEq ▸ (v 0).2)
        have hhead : S (x 0) (x 0 * (v 0 : A)) := by
          simpa only [mul_one] using hS.mul (hS.refl (x 0)) hv
        exact hS.mul hhead (ih (x ∘ Fin.succ) (v ∘ Fin.succ))
    have hS1 := hrel n a u
    rw [hprod] at hS1
    change clotWordProd a u ∈ (M : Set A)
    rw [hEq, mem_zeroClass_iff]
    exact hS1
  · intro hCond
    refine IsClot.mk (ClotGen M) (clotGen_isSemiCongruence M) ?_
    ext b
    simp only [SetLike.mem_coe, mem_zeroClass_iff]
    refine ⟨fun hb ↦ ClotGen.one_mem hb, fun hgb ↦ ?_⟩
    obtain ⟨l, t, ha, hb⟩ := clotGen_exists_list hgb
    obtain ⟨a, u, hfst, hsnd⟩ := list_to_fin_prod l t
    have hprod1 : finProd a = 1 := hfst.trans ha
    have hmem := hCond l.length a u hprod1
    rw [hsnd, hb] at hmem
    exact hmem

/-- `ClotWordCondition M` implies condition `(R)` (`main.tex:314–318`, eqs. `(4) ⇒ (5)`). -/
theorem ClotWordCondition.conditionR {A : Type*} [Monoid A] {M : Submonoid A}
    (h : ClotWordCondition M) : ConditionR M := by
  refine conditionR_iff.mpr fun x y u hu hxy ↦ ?_
  let a : Fin 2 → A := Fin.cases x (fun _ ↦ y)
  let v : Fin 1 → M := fun _ ↦ ⟨u, hu⟩
  have ha0 : a 0 = x := Fin.cases_zero
  have ha1 : (a ∘ Fin.succ) 0 = y := Fin.cases_succ 0
  have ha_empty : finProd ((a ∘ Fin.succ) ∘ Fin.succ) = 1 := finProd_zero _
  have hprod : finProd a = 1 := by
    rw [finProd_succ, finProd_succ, ha_empty, mul_one, ha0, ha1]
    exact hxy
  have h1 := h 1 a v hprod
  rw [clotWordProd_succ, clotWordProd_zero, ha0, ha1] at h1
  exact h1

end ClotWordCharacterization

section FullSubcategoryInclusions

/-- Inclusion `𝒞₅ ≤ 𝒞₄`. -/
theorem propC5_le_propC4 : propC5.{u} ≤ propC4.{u} := fun _ h ↦ h.1

/-- Inclusion `𝒞₄ ≤ 𝒞₃`: every group is Dedekind finite. -/
theorem propC4_le_propC3 : propC4.{u} ≤ propC3.{u} := fun P h ↦ by
  refine ⟨fun {a b} hab ↦ ?_⟩
  obtain ⟨c, hac, _⟩ := (isMonoidGroup_iff P.obj).mp h b
  have ha : a = c := by
    calc
      a = a * (b * c) := by rw [hac, mul_one]
      _ = (a * b) * c := (mul_assoc a b c).symm
      _ = c := by rw [hab, one_mul]
  rw [← ha] at hac
  exact hac

/-- Inclusion `𝒞₃ ≤ 𝒞₂`: every Dedekind finite monoid satisfies condition `(*)`. -/
theorem propC3_le_propC2 : propC3.{u} ≤ propC2.{u} := fun P h ↦
  let _ : IsDedekindFiniteMonoid P.obj := h
  IsDedekindFiniteMonoid.conditionStar P.sub

/-- Inclusion `𝒞₂ ≤ 𝒞₁`: condition `(*)` implies `R_M` is an internal relation. -/
theorem propC2_le_propC1 : propC2.{u} ≤ propC1.{u} := fun _ h ↦
  (ConditionStar.isSemiCongruence_mRel h).internal

/-- Inclusion `𝒞_{(5,0)} ≤ 𝒞_{(4,0)}`. -/
theorem propC50_le_propC40 : propC50.{u} ≤ propC40.{u} := fun P h ↦
  ⟨propC5_le_propC4 P h.1, h.2⟩

/-- Inclusion `𝒞_{(4,0)} ≤ 𝒞_{(3,0)}`. -/
theorem propC40_le_propC30 : propC40.{u} ≤ propC30.{u} := fun P h ↦
  ⟨propC4_le_propC3 P h.1, h.2⟩

/-- Inclusion `𝒞_{(3,0)} ≤ 𝒞_{(2,0)}`. -/
theorem propC30_le_propC20 : propC30.{u} ≤ propC20.{u} := fun P h ↦
  ⟨propC3_le_propC2 P h.1, h.2⟩

/-- Inclusion `𝒞_{(2,0)} ≤ 𝒞_{(1,0)}`. -/
theorem propC20_le_propC10 : propC20.{u} ≤ propC10.{u} := fun P h ↦
  ⟨propC2_le_propC1 P h.1, h.2⟩

/-- Inclusion `𝒞_{(1,0)} ≤ 𝒞_{0.5}`. -/
theorem propC10_le_propC05 : propC10.{u} ≤ propC05.{u} := fun _ ⟨h₁, h₀⟩ ↦
  isClot_of_isMonoidInternalRel_mRel h₁ h₀

/-- Inclusion `𝒞_{0.5} ≤ 𝒞₀`. -/
theorem propC05_le_propC0 : propC05.{u} ≤ propC0.{u} := fun _ h ↦ h.zeroClass_mRel

/-- Inclusion `𝒞_{(4,0)} ≤ 𝒟_r`. -/
theorem propC40_le_propDr : propC40.{u} ≤ propDr.{u} := fun P ⟨hG, h0⟩ ↦ by
  let _ : Group P.obj :=
    { P.obj.str with
      inv := fun a ↦ Classical.choose ((isMonoidGroup_iff P.obj).mp hG a)
      inv_mul_cancel := fun a ↦ (Classical.choose_spec ((isMonoidGroup_iff P.obj).mp hG a)).2 }
  have hR : ConditionR P.sub := (zeroClass_mRel_eq_iff_conditionR P.sub).mp h0
  obtain ⟨hPre, hEq, hDiv⟩ := groupDivPreorder_isInternalPreorder (G := P.obj) P.sub hR
  refine ⟨IsPositiveCone.mk _ hPre hEq, isRightHomogeneous_iff.mpr fun a u hu ↦ ?_⟩
  obtain ⟨v, hv, hvu⟩ := (hDiv a (a * u)).1.mp ((hDiv a (a * u)).2.mpr ⟨u, hu, rfl⟩)
  exact ⟨v, hv, hvu⟩

/-- Inclusion `𝒞_{(4,0)} ≤ 𝒟_l`. -/
theorem propC40_le_propDl : propC40.{u} ≤ propDl.{u} := fun P ⟨hG, h0⟩ ↦ by
  let _ : Group P.obj :=
    { P.obj.str with
      inv := fun a ↦ Classical.choose ((isMonoidGroup_iff P.obj).mp hG a)
      inv_mul_cancel := fun a ↦ (Classical.choose_spec ((isMonoidGroup_iff P.obj).mp hG a)).2 }
  have hR : ConditionR P.sub := (zeroClass_mRel_eq_iff_conditionR P.sub).mp h0
  obtain ⟨hPre, hEq, hDiv⟩ := groupDivPreorder_isInternalPreorder (G := P.obj) P.sub hR
  refine ⟨IsPositiveCone.mk _ hPre hEq, isLeftHomogeneous_iff.mpr fun a u hu ↦ ?_⟩
  obtain ⟨v, hv, hvu⟩ := (hDiv a (u * a)).2.mp ((hDiv a (u * a)).1.mpr ⟨u, hu, rfl⟩)
  exact ⟨v, hv, hvu⟩

/-- Inclusion `𝒟_r ≤ 𝒟`. -/
theorem propDr_le_propD : propDr.{u} ≤ propD.{u} := fun _ h ↦ h.1

/-- Inclusion `𝒟_l ≤ 𝒟`. -/
theorem propDl_le_propD : propDl.{u} ≤ propD.{u} := fun _ h ↦ h.1

/-- Inclusion `𝒟 ≤ 𝒞_{0.5}`. -/
theorem propD_le_propC05 : propD.{u} ≤ propC05.{u} := fun _ h ↦ by
  obtain ⟨P, hP, hEq⟩ := isPositiveCone_iff.mp h
  exact IsClot.mk P hP.isSemiCongruence hEq

/-- Inclusion `𝒟_{h,r} ≤ 𝒟_r`. -/
theorem propDhr_le_propDr : propDhr.{u} ≤ propDr.{u} := fun _ h ↦ h.1

/-- Inclusion `𝒟_{h,l} ≤ 𝒟_l`. -/
theorem propDhl_le_propDl : propDhl.{u} ≤ propDl.{u} := fun _ h ↦ h.1

/-- Inclusion `𝒞_{(5,0)} ≤ 𝒞₅`. -/
theorem propC50_le_propC5 : propC50.{u} ≤ propC5.{u} := fun _ h ↦ h.1

/-- Inclusion `𝒞_{(4,0)} ≤ 𝒞₄`. -/
theorem propC40_le_propC4 : propC40.{u} ≤ propC4.{u} := fun _ h ↦ h.1

/-- Inclusion `𝒞_{(3,0)} ≤ 𝒞₃`. -/
theorem propC30_le_propC3 : propC30.{u} ≤ propC3.{u} := fun _ h ↦ h.1

/-- Inclusion `𝒞_{(2,0)} ≤ 𝒞₂`. -/
theorem propC20_le_propC2 : propC20.{u} ≤ propC2.{u} := fun _ h ↦ h.1

/-- Inclusion `𝒞_{(1,0)} ≤ 𝒞₁`. -/
theorem propC10_le_propC1 : propC10.{u} ≤ propC1.{u} := fun _ h ↦ h.1

/-- Inclusion `𝒞_{(1,0)} ≤ 𝒞₀`. -/
theorem propC10_le_propC0 : propC10.{u} ≤ propC0.{u} := fun _ h ↦ h.2

/-- Inclusion `𝒞_{(5,0)} ≤ 𝒟_{h,r}`. -/
theorem propC50_le_propDhr : propC50.{u} ≤ propDhr.{u} := fun P h ↦
  ⟨propC40_le_propDr P (propC50_le_propC40 P h), h.1.2⟩

/-- Inclusion `𝒞_{(5,0)} ≤ 𝒟_{h,l}`. -/
theorem propC50_le_propDhl : propC50.{u} ≤ propDhl.{u} := fun P h ↦
  ⟨propC40_le_propDl P (propC50_le_propC40 P h), h.1.2⟩

/-- Canonical full subcategory inclusion functor from `propC5` to `propC4`. -/
abbrev inclC5ToC4 : propC5.{u}.FullSubcategory ⥤ propC4.{u}.FullSubcategory :=
  ObjectProperty.ιOfLE propC5_le_propC4

/-- Canonical full subcategory inclusion functor from `propC4` to `propC3`. -/
abbrev inclC4ToC3 : propC4.{u}.FullSubcategory ⥤ propC3.{u}.FullSubcategory :=
  ObjectProperty.ιOfLE propC4_le_propC3

/-- Canonical full subcategory inclusion functor from `propC3` to `propC2`. -/
abbrev inclC3ToC2 : propC3.{u}.FullSubcategory ⥤ propC2.{u}.FullSubcategory :=
  ObjectProperty.ιOfLE propC3_le_propC2

/-- Canonical full subcategory inclusion functor from `propC2` to `propC1`. -/
abbrev inclC2ToC1 : propC2.{u}.FullSubcategory ⥤ propC1.{u}.FullSubcategory :=
  ObjectProperty.ιOfLE propC2_le_propC1

/-- Canonical full subcategory inclusion functor from `propC10` to `propC05`. -/
abbrev inclC10ToC05 : propC10.{u}.FullSubcategory ⥤ propC05.{u}.FullSubcategory :=
  ObjectProperty.ιOfLE propC10_le_propC05

/-- Canonical full subcategory inclusion functor from `propC05` to `propC0`. -/
abbrev inclC05ToC0 : propC05.{u}.FullSubcategory ⥤ propC0.{u}.FullSubcategory :=
  ObjectProperty.ιOfLE propC05_le_propC0

/-- Canonical full subcategory inclusion functor from `propC40` to `propDr`. -/
abbrev inclC40ToDr : propC40.{u}.FullSubcategory ⥤ propDr.{u}.FullSubcategory :=
  ObjectProperty.ιOfLE propC40_le_propDr

/-- Canonical full subcategory inclusion functor from `propC40` to `propDl`. -/
abbrev inclC40ToDl : propC40.{u}.FullSubcategory ⥤ propDl.{u}.FullSubcategory :=
  ObjectProperty.ιOfLE propC40_le_propDl

/-- Canonical full subcategory inclusion functor from `propDr` to `propD`. -/
abbrev inclDrToD : propDr.{u}.FullSubcategory ⥤ propD.{u}.FullSubcategory :=
  ObjectProperty.ιOfLE propDr_le_propD

/-- Canonical full subcategory inclusion functor from `propDl` to `propD`. -/
abbrev inclDlToD : propDl.{u}.FullSubcategory ⥤ propD.{u}.FullSubcategory :=
  ObjectProperty.ιOfLE propDl_le_propD

/-- Canonical full subcategory inclusion functor from `propD` to `propC05`. -/
abbrev inclDToC05 : propD.{u}.FullSubcategory ⥤ propC05.{u}.FullSubcategory :=
  ObjectProperty.ιOfLE propD_le_propC05

end FullSubcategoryInclusions

section DrDlAndDhCharacterizations

/-- **Section 4 (`main.tex:340–343`)**: `P ∈ 𝒟` (`M = [1]_{≤_M}`) if and only if for all
`a : P.obj`, `a ∈ P.sub ↔ ∀ x y : P.obj, x * y ∈ P.sub → x * a * y ∈ P.sub`. -/
theorem propD_iff_forall_mul_mem (P : SubmonoidPair.{u}) :
    propD P ↔
      ∀ a : P.obj, a ∈ P.sub ↔ ∀ x y : P.obj, x * y ∈ P.sub → x * a * y ∈ P.sub := by
  rw [propD_apply, isPositiveCone_iff_zeroClass_syntacticPreorder, Set.ext_iff]
  refine forall_congr' fun a ↦ ?_
  simp only [SetLike.mem_coe, mem_zeroClass_iff, syntacticPreorderRel_iff, mul_one]

/-- **Section 4 (`main.tex:360`)**: Pin's syntactic preorder `syntacticPreorderRel M` is the
largest internal preorder on `A` having zero-class `M`. -/
theorem IsInternalPreorder.le_syntacticPreorderRel {A : Type*} [Monoid A]
    {M : Submonoid A} {R : A → A → Prop} (hR : IsInternalPreorder R)
    (hM : (M : Set A) = zeroClass R) {a b : A} (hab : R a b) :
    syntacticPreorderRel (M : Set A) a b := by
  refine syntacticPreorderRel_iff.mpr fun x y hxy ↦ ?_
  have h1xay : R 1 (x * a * y) := mem_zeroClass_iff.mp (hM ▸ hxy)
  have hstep : R (x * a * y) (x * b * y) := hR.mul (hR.mul (hR.refl x) hab) (hR.refl y)
  change x * b * y ∈ (M : Set A)
  rw [hM, mem_zeroClass_iff]
  exact hR.trans h1xay hstep

/-- **Section 4 (`main.tex:346`)**: `P ∈ 𝒟_r` iff `rightDivPreorder P.sub` (`b ∈ M * a`) is an
internal preorder on `P.obj` (automatically with positive cone `P.sub`). -/
theorem propDr_iff_isInternalPreorder_rightDivPreorder (P : SubmonoidPair.{u}) :
    propDr P ↔
      IsInternalPreorder (rightDivPreorder (P.sub : Set P.obj)) ∧
        (P.sub : Set P.obj) = zeroClass (rightDivPreorder (P.sub : Set P.obj)) := by
  have hZero : (P.sub : Set P.obj) = zeroClass (rightDivPreorder (P.sub : Set P.obj)) := by
    ext x
    simp only [SetLike.mem_coe, mem_zeroClass_iff, rightDivPreorder_iff, mul_one]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨u, hu, hxu⟩ ↦ hxu ▸ hu⟩
  have hInt_iff : IsInternalPreorder (rightDivPreorder (P.sub : Set P.obj)) ↔
      IsRightHomogeneous P.sub := by
    constructor
    · intro hPre
      refine isRightHomogeneous_iff.mpr fun a u hu ↦ ?_
      have h1u : rightDivPreorder (P.sub : Set P.obj) 1 u :=
        rightDivPreorder_iff.mpr ⟨u, hu, (mul_one u).symm⟩
      have hmul := hPre.mul (hPre.refl a) h1u
      rw [mul_one] at hmul
      exact rightDivPreorder_iff.mp hmul
    · intro hR
      refine isInternalPreorder_iff.mpr ⟨fun a ↦ rightDivPreorder_iff.mpr
          ⟨1, P.sub.one_mem, (one_mul a).symm⟩, ?_, ?_⟩
      · intro a b c hab hbc
        rw [rightDivPreorder_iff] at hab hbc ⊢
        obtain ⟨u, hu, rfl⟩ := hab
        obtain ⟨v, hv, rfl⟩ := hbc
        exact ⟨v * u, P.sub.mul_mem hv hu, (mul_assoc _ _ _).symm⟩
      · refine isMulCompatible_iff.mpr fun a b a' b' hab ha'b' ↦ rightDivPreorder_iff.mpr ?_
        rw [rightDivPreorder_iff] at hab ha'b'
        obtain ⟨u, hu, rfl⟩ := hab
        obtain ⟨u', hu', rfl⟩ := ha'b'
        obtain ⟨v, hv, hv_eq⟩ := (isRightHomogeneous_iff.mp hR) a u' hu'
        refine ⟨u * v, P.sub.mul_mem hu hv, ?_⟩
        calc
          u * a * (u' * a') = u * (a * u') * a' := by simp only [mul_assoc]
          _ = u * (v * a) * a' := by rw [hv_eq]
          _ = (u * v) * (a * a') := by simp only [mul_assoc]
  rw [propDr_apply, hInt_iff]
  constructor
  · rintro ⟨_, hR⟩
    exact ⟨hR, hZero⟩
  · rintro ⟨hR, _⟩
    exact ⟨IsPositiveCone.mk _ (hInt_iff.mpr hR) hZero, hR⟩

/-- **Section 4 (`main.tex:348`)**: `P ∈ 𝒟_l` iff `leftDivPreorder P.sub` (`b ∈ a * M`) is an
internal preorder on `P.obj` (automatically with positive cone `P.sub`). -/
theorem propDl_iff_isInternalPreorder_leftDivPreorder (P : SubmonoidPair.{u}) :
    propDl P ↔
      IsInternalPreorder (leftDivPreorder (P.sub : Set P.obj)) ∧
        (P.sub : Set P.obj) = zeroClass (leftDivPreorder (P.sub : Set P.obj)) := by
  have hZero : (P.sub : Set P.obj) = zeroClass (leftDivPreorder (P.sub : Set P.obj)) := by
    ext x
    simp only [SetLike.mem_coe, mem_zeroClass_iff, leftDivPreorder_iff, one_mul]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨u, hu, hxu⟩ ↦ hxu ▸ hu⟩
  have hInt_iff : IsInternalPreorder (leftDivPreorder (P.sub : Set P.obj)) ↔
      IsLeftHomogeneous P.sub := by
    constructor
    · intro hPre
      refine isLeftHomogeneous_iff.mpr fun a u hu ↦ ?_
      have h1u : leftDivPreorder (P.sub : Set P.obj) 1 u :=
        leftDivPreorder_iff.mpr ⟨u, hu, (one_mul u).symm⟩
      have hmul := hPre.mul h1u (hPre.refl a)
      rw [one_mul] at hmul
      exact leftDivPreorder_iff.mp hmul
    · intro hL
      refine isInternalPreorder_iff.mpr ⟨fun a ↦ leftDivPreorder_iff.mpr
          ⟨1, P.sub.one_mem, (mul_one a).symm⟩, ?_, ?_⟩
      · intro a b c hab hbc
        rw [leftDivPreorder_iff] at hab hbc ⊢
        obtain ⟨u, hu, rfl⟩ := hab
        obtain ⟨v, hv, rfl⟩ := hbc
        exact ⟨u * v, P.sub.mul_mem hu hv, mul_assoc _ _ _⟩
      · refine isMulCompatible_iff.mpr fun a b a' b' hab ha'b' ↦ leftDivPreorder_iff.mpr ?_
        rw [leftDivPreorder_iff] at hab ha'b'
        obtain ⟨u, hu, rfl⟩ := hab
        obtain ⟨u', hu', rfl⟩ := ha'b'
        obtain ⟨v, hv, hv_eq⟩ := (isLeftHomogeneous_iff.mp hL) a' u hu
        refine ⟨v * u', P.sub.mul_mem hv hu', ?_⟩
        calc
          a * u * (a' * u') = a * (u * a') * u' := by simp only [mul_assoc]
          _ = a * (a' * v) * u' := by rw [hv_eq]
          _ = (a * a') * (v * u') := by simp only [mul_assoc]
  rw [propDl_apply, hInt_iff]
  constructor
  · rintro ⟨_, hL⟩
    exact ⟨hL, hZero⟩
  · rintro ⟨hL, _⟩
    exact ⟨IsPositiveCone.mk _ (hInt_iff.mpr hL) hZero, hL⟩

/-- **Section 4 (`main.tex:360`)**: For `P ∈ 𝒟_r`, `rightDivPreorder P.sub` is contained in
Pin's syntactic preorder `syntacticPreorderRel P.sub`. -/
theorem propDr_rightDivPreorder_le_syntacticPreorderRel {P : SubmonoidPair.{u}}
    (hP : propDr P) {a b : P.obj} (hab : rightDivPreorder (P.sub : Set P.obj) a b) :
    syntacticPreorderRel (P.sub : Set P.obj) a b := by
  obtain ⟨hInt, hZero⟩ := (propDr_iff_isInternalPreorder_rightDivPreorder P).mp hP
  exact hInt.le_syntacticPreorderRel hZero hab

/-- **Section 4 (`main.tex:360`)**: For `P ∈ 𝒟_l`, `leftDivPreorder P.sub` is contained in
Pin's syntactic preorder `syntacticPreorderRel P.sub`. -/
theorem propDl_leftDivPreorder_le_syntacticPreorderRel {P : SubmonoidPair.{u}}
    (hP : propDl P) {a b : P.obj} (hab : leftDivPreorder (P.sub : Set P.obj) a b) :
    syntacticPreorderRel (P.sub : Set P.obj) a b := by
  obtain ⟨hInt, hZero⟩ := (propDl_iff_isInternalPreorder_leftDivPreorder P).mp hP
  exact hInt.le_syntacticPreorderRel hZero hab

/-- **Section 4 `𝒟_{h,r}` (`main.tex:376–379`, repaired)**: `P ∈ 𝒟_{h,r}` (`P ∈ 𝒟_r` with
`IsSubmonoidGroup P.sub`) if and only if `rightDivPreorder P.sub` is an internal equivalence
relation (congruence) on `P.obj`. -/
theorem propDhr_iff_rightDivPreorder_congruence (P : SubmonoidPair.{u}) :
    propDhr P ↔ IsInternalEquivalence (rightDivPreorder (P.sub : Set P.obj)) := by
  constructor
  · rintro ⟨hDr, hGrp⟩
    have hPre := ((propDr_iff_isInternalPreorder_rightDivPreorder P).mp hDr).1
    refine isInternalEquivalence_iff.mpr
      ⟨⟨hPre.refl, ?_, fun h₁ h₂ ↦ hPre.trans h₁ h₂⟩,
        isMulCompatible_iff.mpr fun _ _ _ _ h₁ h₂ ↦ hPre.mul h₁ h₂⟩
    intro a b hab
    rw [rightDivPreorder_iff] at hab ⊢
    obtain ⟨u, hu, rfl⟩ := hab
    obtain ⟨v, hv, _, hvu⟩ := (isSubmonoidGroup_iff.mp hGrp) u hu
    refine ⟨v, hv, ?_⟩
    rw [← mul_assoc, hvu, one_mul]
  · intro hEq
    have hZero : (P.sub : Set P.obj) = zeroClass (rightDivPreorder (P.sub : Set P.obj)) := by
      ext x
      simp only [SetLike.mem_coe, mem_zeroClass_iff, rightDivPreorder_iff, mul_one]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨u, hu, hxu⟩ ↦ hxu ▸ hu⟩
    have hDr : propDr P :=
      (propDr_iff_isInternalPreorder_rightDivPreorder P).mpr ⟨hEq.isInternalPreorder, hZero⟩
    refine ⟨hDr, isSubmonoidGroup_iff.mpr fun u hu ↦ ?_⟩
    have h1u : rightDivPreorder (P.sub : Set P.obj) 1 u :=
      rightDivPreorder_iff.mpr ⟨u, hu, (mul_one u).symm⟩
    obtain ⟨v, hv, hv_eq⟩ := rightDivPreorder_iff.mp (hEq.symm h1u)
    have hvu : v * u = 1 := hv_eq.symm
    have h1v : rightDivPreorder (P.sub : Set P.obj) 1 v :=
      rightDivPreorder_iff.mpr ⟨v, hv, (mul_one v).symm⟩
    obtain ⟨w, _, hw_eq⟩ := rightDivPreorder_iff.mp (hEq.symm h1v)
    have hwv : w * v = 1 := hw_eq.symm
    have huw : u = w := by
      calc
        u = (w * v) * u := by rw [hwv, one_mul]
        _ = w * (v * u) := mul_assoc w v u
        _ = w := by rw [hvu, mul_one]
    exact ⟨v, hv, huw ▸ hwv, hvu⟩

/-- **Section 4 `𝒟_{h,l}` (`main.tex:376–379`, repaired)**: `P ∈ 𝒟_{h,l}` (`P ∈ 𝒟_l` with
`IsSubmonoidGroup P.sub`) if and only if `leftDivPreorder P.sub` is an internal equivalence
relation (congruence) on `P.obj`. -/
theorem propDhl_iff_leftDivPreorder_congruence (P : SubmonoidPair.{u}) :
    propDhl P ↔ IsInternalEquivalence (leftDivPreorder (P.sub : Set P.obj)) := by
  constructor
  · rintro ⟨hDl, hGrp⟩
    have hPre := ((propDl_iff_isInternalPreorder_leftDivPreorder P).mp hDl).1
    refine isInternalEquivalence_iff.mpr
      ⟨⟨hPre.refl, ?_, fun h₁ h₂ ↦ hPre.trans h₁ h₂⟩,
        isMulCompatible_iff.mpr fun _ _ _ _ h₁ h₂ ↦ hPre.mul h₁ h₂⟩
    intro a b hab
    rw [leftDivPreorder_iff] at hab ⊢
    obtain ⟨u, hu, rfl⟩ := hab
    obtain ⟨v, hv, huv, _⟩ := (isSubmonoidGroup_iff.mp hGrp) u hu
    refine ⟨v, hv, ?_⟩
    rw [mul_assoc, huv, mul_one]
  · intro hEq
    have hZero : (P.sub : Set P.obj) = zeroClass (leftDivPreorder (P.sub : Set P.obj)) := by
      ext x
      simp only [SetLike.mem_coe, mem_zeroClass_iff, leftDivPreorder_iff, one_mul]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨u, hu, hxu⟩ ↦ hxu ▸ hu⟩
    have hDl : propDl P :=
      (propDl_iff_isInternalPreorder_leftDivPreorder P).mpr ⟨hEq.isInternalPreorder, hZero⟩
    refine ⟨hDl, isSubmonoidGroup_iff.mpr fun u hu ↦ ?_⟩
    have h1u : leftDivPreorder (P.sub : Set P.obj) 1 u :=
      leftDivPreorder_iff.mpr ⟨u, hu, (one_mul u).symm⟩
    obtain ⟨v, hv, hv_eq⟩ := leftDivPreorder_iff.mp (hEq.symm h1u)
    have huv : u * v = 1 := hv_eq.symm
    have h1v : leftDivPreorder (P.sub : Set P.obj) 1 v :=
      leftDivPreorder_iff.mpr ⟨v, hv, (one_mul v).symm⟩
    obtain ⟨w, _, hw_eq⟩ := leftDivPreorder_iff.mp (hEq.symm h1v)
    have hvw : v * w = 1 := hw_eq.symm
    have huw : u = w := by
      calc
        u = u * (v * w) := by rw [hvw, mul_one]
        _ = (u * v) * w := (mul_assoc u v w).symm
        _ = w := by rw [huv, one_mul]
    exact ⟨v, hv, huv, huw ▸ hvw⟩

end DrDlAndDhCharacterizations

end Papers.arxiv_2602_14015
