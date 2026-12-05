module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Jens
Agerberg, Wojciech Chachólski, and Christina Kapatsori, "Choosing the Geometry: valuations, norms,
and contours.", arXiv:2608.14915 (v1), https://arxiv.org/abs/2608.14915v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Basic.NNReal.Basic
public import Papers.arxiv_2608_14915.AbelianValuations

/-!
# Ultra Valuations on Abelian Categories

This module formalizes Section 3 of Agerberg–Chachólski–Kapatsori
(`arXiv:2608.14915v1`), developing `t`-minimal monomorphisms, uniqueness of minimal monomorphisms,
ultra valuations, the `t`-shift functor `X[t]`, and its functoriality and structural properties.

## Main declarations

- `Papers.arxiv_2608_14915.Valuation.IsTMinimal`,
  `Papers.arxiv_2608_14915.Valuation.isTMinimal_zero_iff`: `t`-minimal monomorphisms with respect
  to a valuation `ω` and characterization of `t`-minimality of `0 ⟶ X`.
- `Papers.arxiv_2608_14915.Valuation.IsBiprodMonoLeMax`,
  `Papers.arxiv_2608_14915.Valuation.existsUnique_hom_of_isTMinimal`,
  `Papers.arxiv_2608_14915.Valuation.existsUnique_iso_of_isTMinimal`: uniqueness and comparison
  for `t`-minimal monomorphisms under pull-back non-expansiveness and biproduct max-boundedness
  on monomorphisms.
- `Papers.arxiv_2608_14915.Valuation.IsUltra`, `Papers.arxiv_2608_14915.Valuation.tShiftObj`,
  `Papers.arxiv_2608_14915.Valuation.tShiftHom`,
  `Papers.arxiv_2608_14915.Valuation.tShiftObj_unique_iso`: ultra valuations and `t`-shifts
  `T_X[t] : X[t] ↪ X` unique up to unique isomorphism.
- `Papers.arxiv_2608_14915.Valuation.tShiftMap`,
  `Papers.arxiv_2608_14915.Valuation.tShiftFunctor`,
  `Papers.arxiv_2608_14915.Valuation.tShiftNatTrans`: functoriality of the `t`-shift and
  naturality of `T_X[t]`.
- `Papers.arxiv_2608_14915.Valuation.tShiftBiprodIso`,
  `Papers.arxiv_2608_14915.Valuation.existsUnique_tShiftTransition_of_le`,
  `Papers.arxiv_2608_14915.Valuation.existsUnique_tShiftAddTransition`,
  `Papers.arxiv_2608_14915.Valuation.val_le_iff_exists_mono_factor_tShiftHom`: preservation of
  binary biproducts by `t`-shifts, scale monotonicity, composition bound under
  `IsCompSubadditive`, and factorization characterization of `ω f ≤ t` under `IsMonotone`.

## Source correspondence

* Source file: `arxiv.tex` (`arXiv:2608.14915v1`):
  - `\label{sdgdhjgk}`: `Valuation.IsTMinimal`, `Valuation.isTMinimal_zero_iff`.
  - `\label{asgdsghdfgjh}`: `Valuation.IsBiprodMonoLeMax`,
    `Valuation.existsUnique_hom_of_isTMinimal`, `Valuation.existsUnique_iso_of_isTMinimal`.
  - `\label{adfsgdfghjgukj}`: `Valuation.IsUltra`, `Valuation.tShiftObj`, `Valuation.tShiftHom`,
    `Valuation.tShiftObj_unique_iso`.
  - `\label{sdgdfh}`: `Valuation.tShiftMap`, `Valuation.tShiftFunctor`,
    `Valuation.tShiftNatTrans`.
  - `\label{sadgsdfhsfgh}`: `Valuation.tShiftBiprodIso`,
    `Valuation.existsUnique_tShiftTransition_of_le`,
    `Valuation.existsUnique_tShiftAddTransition`,
    `Valuation.val_le_iff_exists_mono_factor_tShiftHom`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal ENNReal

noncomputable section

namespace Papers.arxiv_2608_14915.Valuation

open CategoryTheory Limits ZeroObject

universe v u

variable {M : Type u} [Category.{v} M] [Abelian M]

/-- A morphism `f : A ⟶ X` is `t`-minimal with respect to `ω` if `f` is a
monomorphism with `ω f ≤ t`, and every monomorphism `g : B ⟶ X` with `ω g ≤ t` through which
`f` factors via `h ≫ f = g` forces `h` to be an isomorphism. -/
structure IsTMinimal (ω : Valuation M) (t : ℝ≥0) {A X : M} (f : A ⟶ X) : Prop where
  /-- `f` is a monomorphism. -/
  mono : Mono f
  /-- `ω f ≤ t`. -/
  val_le : ω f ≤ t
  /-- Minimality against subobjects of valuation at most `t`. -/
  isIso_of_comp :
    ∀ {B : M} (g : B ⟶ X) (h : B ⟶ A), Mono g → ω g ≤ t → h ≫ f = g → IsIso h

lemma isTMinimal_iff (ω : Valuation M) (t : ℝ≥0) {A X : M} (f : A ⟶ X) :
    ω.IsTMinimal t f ↔
      Mono f ∧ ω f ≤ t ∧
        ∀ {B : M} (g : B ⟶ X) (h : B ⟶ A), Mono g → ω g ≤ t → h ≫ f = g → IsIso h :=
  ⟨fun h ↦ ⟨h.mono, h.val_le, h.isIso_of_comp⟩, fun ⟨hm, hv, hi⟩ ↦ ⟨hm, hv, hi⟩⟩

/-- Example: `0 ⟶ X` is `t`-minimal if and only if `ω (0 : 0 ⟶ X) ≤ t`. -/
theorem isTMinimal_zero_iff (ω : Valuation M) (t : ℝ≥0) (X : M) :
    ω.IsTMinimal t (0 : (0 : M) ⟶ X) ↔ ω (0 : (0 : M) ⟶ X) ≤ t := by
  constructor
  · intro h
    exact h.val_le
  · intro ht
    refine ⟨inferInstance, ht, fun {B} g h hg _ hhg ↦ ?_⟩
    have hg0 : g = 0 := by
      rw [← hhg, comp_zero]
    have hB : IsZero B := by
      rw [IsZero.iff_id_eq_zero]
      exact (cancel_mono g).1 (by simp [hg0])
    exact ⟨0, hB.eq_of_src _ _, (isZero_zero M).eq_of_src _ _⟩

/-- Biproduct max-boundedness on monomorphisms (`\label{asgdsghdfgjh}` / `\label{adfsgdfghjgukj}`):
`ω (biprod.map f g) ≤ max (ω f) (ω g)` for all monomorphisms `f` and `g`. -/
def IsBiprodMonoLeMax (ω : Valuation M) : Prop :=
  ∀ {X₀ X₁ Y₀ Y₁ : M} (f : X₀ ⟶ X₁) (g : Y₀ ⟶ Y₁),
    Mono f → Mono g → ω (biprod.map f g) ≤ max (ω f) (ω g)

lemma isBiprodMonoLeMax_iff (ω : Valuation M) :
    ω.IsBiprodMonoLeMax ↔
      ∀ {X₀ X₁ Y₀ Y₁ : M} (f : X₀ ⟶ X₁) (g : Y₀ ⟶ Y₁),
        Mono f → Mono g → ω (biprod.map f g) ≤ max (ω f) (ω g) :=
  Iff.rfl

/-- Proposition: under pull-back non-expansiveness and biproduct
max-boundedness on monomorphisms, a `t`-minimal monomorphism `f : A ⟶ X` factors uniquely through
every monomorphism `g : B ⟶ X` with `ω g ≤ t`. -/
theorem existsUnique_hom_of_isTMinimal (ω : Valuation M) (hpb : ω.IsPullbackNonExpansive)
    (hbip : ω.IsBiprodMonoLeMax) {t : ℝ≥0} {A B X : M} {f : A ⟶ X} {g : B ⟶ X}
    (hf : ω.IsTMinimal t f) (hgMono : Mono g) (hgVal : ω g ≤ t) :
    ∃! h : A ⟶ B, h ≫ g = f := by
  have := hf.mono
  let diag : X ⟶ X ⊞ X := biprod.lift (𝟙 X) (𝟙 X)
  let fg : A ⊞ B ⟶ X ⊞ X := biprod.map f g
  let p : pullback diag fg ⟶ X := pullback.fst diag fg
  let ab : pullback diag fg ⟶ A ⊞ B := pullback.snd diag fg
  let α : pullback diag fg ⟶ A := ab ≫ biprod.fst
  let β : pullback diag fg ⟶ B := ab ≫ biprod.snd
  have hsq : IsPullback p ab diag fg := IsPullback.of_hasPullback diag fg
  have hfgMono : Mono fg := biprod.map_mono f g
  have hpMono : Mono p := hsq.mono_fst_of_mono
  have hα : α ≫ f = p := by
    calc
      α ≫ f = ab ≫ biprod.fst ≫ f := Category.assoc _ _ _
      _ = ab ≫ fg ≫ biprod.fst := by simp [fg]
      _ = (ab ≫ fg) ≫ biprod.fst := (Category.assoc _ _ _).symm
      _ = (p ≫ diag) ≫ biprod.fst := by rw [← pullback.condition]
      _ = p := by simp [diag]
  have hβ : β ≫ g = p := by
    calc
      β ≫ g = ab ≫ biprod.snd ≫ g := Category.assoc _ _ _
      _ = ab ≫ fg ≫ biprod.snd := by simp [fg]
      _ = (ab ≫ fg) ≫ biprod.snd := (Category.assoc _ _ _).symm
      _ = (p ≫ diag) ≫ biprod.snd := by rw [← pullback.condition]
      _ = p := by simp [diag]
  have hpVal : ω p ≤ t := by
    calc
      ω p ≤ ω fg := hpb hsq
      _ ≤ max (ω f) (ω g) := hbip f g hf.mono hgMono
      _ ≤ t := max_le hf.val_le hgVal
  have hIsoα : IsIso α := hf.isIso_of_comp p α hpMono hpVal hα
  refine ⟨inv α ≫ β, ?_, fun h' hh' ↦ ?_⟩
  · simp [hβ, ← hα]
  · exact (cancel_mono g).1 (by simp [hh', hβ, ← hα])

/-- Companion to `\label{asgdsghdfgjh}`: if `f` and `g` are both `t`-minimal monomorphisms into `X`,
then the unique mediating morphism `h : A ⟶ B` with `h ≫ g = f` is an isomorphism. -/
theorem existsUnique_iso_of_isTMinimal (ω : Valuation M) (hpb : ω.IsPullbackNonExpansive)
    (hbip : ω.IsBiprodMonoLeMax) {t : ℝ≥0} {A B X : M} {f : A ⟶ X} {g : B ⟶ X}
    (hf : ω.IsTMinimal t f) (hg : ω.IsTMinimal t g) :
    ∃! h : A ⟶ B, IsIso h ∧ h ≫ g = f := by
  obtain ⟨h, hh, huniq⟩ := existsUnique_hom_of_isTMinimal ω hpb hbip hf hg.mono hg.val_le
  obtain ⟨h', hh', _⟩ := existsUnique_hom_of_isTMinimal ω hpb hbip hg hf.mono hf.val_le
  have hh'₁ : h ≫ h' = 𝟙 A := by
    have := hf.mono
    exact (cancel_mono f).1 (by simp [hh', hh])
  have hh'₂ : h' ≫ h = 𝟙 B := by
    have := hg.mono
    exact (cancel_mono g).1 (by simp [hh, hh'])
  have hiso : IsIso h := ⟨h', hh'₁, hh'₂⟩
  exact ⟨h, ⟨hiso, hh⟩, fun k hk ↦ huniq k hk.2⟩

/-- An ultra valuation on an abelian category `M`: pull-back
non-expansive, satisfying `ω (f ⊕ g) ≤ max (ω f) (ω g)` on monomorphisms, and admitting a
`t`-minimal monomorphism into every object `X` for every `t : ℝ≥0`. -/
structure IsUltra (ω : Valuation M) : Prop where
  /-- Property (0): pull-back non-expansiveness. -/
  pullback_non_exp : ω.IsPullbackNonExpansive
  /-- Property (1): `ω (biprod.map f g) ≤ max (ω f) (ω g)` on monomorphisms. -/
  biprod_mono_le_max : ω.IsBiprodMonoLeMax
  /-- Property (2): existence of a `t`-minimal monomorphism into every object. -/
  exists_tMinimal : ∀ (t : ℝ≥0) (X : M), ∃ (A : M) (f : A ⟶ X), ω.IsTMinimal t f

lemma isUltra_iff (ω : Valuation M) :
    ω.IsUltra ↔
      ω.IsPullbackNonExpansive ∧ ω.IsBiprodMonoLeMax ∧
        ∀ (t : ℝ≥0) (X : M), ∃ (A : M) (f : A ⟶ X), ω.IsTMinimal t f :=
  ⟨fun h ↦ ⟨h.pullback_non_exp, h.biprod_mono_le_max, h.exists_tMinimal⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨h0, h1, h2⟩⟩

section TShift

variable (ω : Valuation M) (hω : ω.IsUltra)

/-- Chosen `t`-shift object `X[t]` for an ultra valuation `ω`. -/
def tShiftObj (X : M) (t : ℝ≥0) : M :=
  (hω.exists_tMinimal t X).choose

/-- Chosen `t`-minimal monomorphism `T_X[t] : X[t] ↪ X`. -/
def tShiftHom (X : M) (t : ℝ≥0) : ω.tShiftObj hω X t ⟶ X :=
  (hω.exists_tMinimal t X).choose_spec.choose

/-- `ω.tShiftHom hω X t` is `t`-minimal with respect to `ω`. -/
theorem tShiftHom_isTMinimal (X : M) (t : ℝ≥0) :
    ω.IsTMinimal t (ω.tShiftHom hω X t) :=
  (hω.exists_tMinimal t X).choose_spec.choose_spec

/-- `ω.tShiftHom hω X t` is a monomorphism. -/
instance instMono_tShiftHom (X : M) (t : ℝ≥0) : Mono (ω.tShiftHom hω X t) :=
  (ω.tShiftHom_isTMinimal hω X t).mono

/-- The `t`-shift inclusion satisfies `ω (T_X[t]) ≤ t`. -/
theorem tShiftHom_val_le (X : M) (t : ℝ≥0) : ω (ω.tShiftHom hω X t) ≤ t :=
  (ω.tShiftHom_isTMinimal hω X t).val_le

/-- Uniqueness of `tShiftObj` up to unique isomorphism. -/
theorem tShiftObj_unique_iso {t : ℝ≥0} {A X : M} {f : A ⟶ X} (hf : ω.IsTMinimal t f) :
    ∃! h : A ⟶ ω.tShiftObj hω X t, IsIso h ∧ h ≫ ω.tShiftHom hω X t = f :=
  existsUnique_iso_of_isTMinimal ω hω.pullback_non_exp hω.biprod_mono_le_max
    hf (ω.tShiftHom_isTMinimal hω X t)

/-- Proposition: for every `f : X ⟶ Y` and `t : ℝ≥0`, there exists a unique
morphism `f[t] : X[t] ⟶ Y[t]` satisfying `f[t] ≫ T_Y[t] = T_X[t] ≫ f`. -/
theorem existsUnique_tShiftMap {X Y : M} (f : X ⟶ Y) (t : ℝ≥0) :
    ∃! g : ω.tShiftObj hω X t ⟶ ω.tShiftObj hω Y t,
      g ≫ ω.tShiftHom hω Y t = ω.tShiftHom hω X t ≫ f := by
  let p : pullback f (ω.tShiftHom hω Y t) ⟶ X := pullback.fst f (ω.tShiftHom hω Y t)
  let q : pullback f (ω.tShiftHom hω Y t) ⟶ ω.tShiftObj hω Y t :=
    pullback.snd f (ω.tShiftHom hω Y t)
  have hsq : IsPullback p q f (ω.tShiftHom hω Y t) :=
    IsPullback.of_hasPullback f (ω.tShiftHom hω Y t)
  have hpMono : Mono p := hsq.mono_fst_of_mono
  have hpVal : ω p ≤ t :=
    le_trans (hω.pullback_non_exp hsq) (ω.tShiftHom_val_le hω Y t)
  obtain ⟨u, hu, _⟩ := existsUnique_hom_of_isTMinimal ω hω.pullback_non_exp
    hω.biprod_mono_le_max (ω.tShiftHom_isTMinimal hω X t) hpMono hpVal
  refine ⟨u ≫ q, ?_, fun g hg ↦ (cancel_mono (ω.tShiftHom hω Y t)).1 ?_⟩
  · calc
      (u ≫ q) ≫ ω.tShiftHom hω Y t = u ≫ q ≫ ω.tShiftHom hω Y t := Category.assoc _ _ _
      _ = u ≫ p ≫ f := by rw [pullback.condition]
      _ = (u ≫ p) ≫ f := (Category.assoc _ _ _).symm
      _ = ω.tShiftHom hω X t ≫ f := by rw [hu]
  · calc
      g ≫ ω.tShiftHom hω Y t = ω.tShiftHom hω X t ≫ f := hg
      _ = (u ≫ p) ≫ f := by rw [hu]
      _ = u ≫ p ≫ f := Category.assoc _ _ _
      _ = u ≫ q ≫ ω.tShiftHom hω Y t := by rw [pullback.condition]
      _ = (u ≫ q) ≫ ω.tShiftHom hω Y t := (Category.assoc _ _ _).symm

/-- Induced morphism `f[t] : X[t] ⟶ Y[t]` on `t`-shifts. -/
def tShiftMap {X Y : M} (f : X ⟶ Y) (t : ℝ≥0) :
    ω.tShiftObj hω X t ⟶ ω.tShiftObj hω Y t :=
  (ω.existsUnique_tShiftMap hω f t).choose

/-- Commutativity of `f[t]` with the shift inclusions. -/
@[reassoc (attr := simp)]
theorem tShiftMap_comp_tShiftHom {X Y : M} (f : X ⟶ Y) (t : ℝ≥0) :
    ω.tShiftMap hω f t ≫ ω.tShiftHom hω Y t = ω.tShiftHom hω X t ≫ f :=
  (ω.existsUnique_tShiftMap hω f t).choose_spec.1

/-- Uniqueness characterization of `f[t]`. -/
theorem tShiftMap_eq_of_comm {X Y : M} (f : X ⟶ Y) (t : ℝ≥0)
    {g : ω.tShiftObj hω X t ⟶ ω.tShiftObj hω Y t}
    (hg : g ≫ ω.tShiftHom hω Y t = ω.tShiftHom hω X t ≫ f) :
    g = ω.tShiftMap hω f t :=
  (ω.existsUnique_tShiftMap hω f t).choose_spec.2 g hg

/-- `(𝟙 X)[t] = 𝟙 (X[t])`. -/
@[simp]
theorem tShiftMap_id (X : M) (t : ℝ≥0) :
    ω.tShiftMap hω (𝟙 X) t = 𝟙 (ω.tShiftObj hω X t) :=
  (ω.tShiftMap_eq_of_comm hω (𝟙 X) t (by simp)).symm

/-- `(f ≫ g)[t] = f[t] ≫ g[t]`. -/
@[simp]
theorem tShiftMap_comp {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z) (t : ℝ≥0) :
    ω.tShiftMap hω (f ≫ g) t = ω.tShiftMap hω f t ≫ ω.tShiftMap hω g t :=
  (ω.tShiftMap_eq_of_comm hω (f ≫ g) t (by simp)).symm

/-- The `t`-shift preserves monomorphisms. -/
instance instMono_tShiftMap {X Y : M} (f : X ⟶ Y) [Mono f] (t : ℝ≥0) :
    Mono (ω.tShiftMap hω f t) := by
  have h : ω.tShiftMap hω f t ≫ ω.tShiftHom hω Y t = ω.tShiftHom hω X t ≫ f :=
    ω.tShiftMap_comp_tShiftHom hω f t
  exact mono_of_mono_fac h

/-- The `t`-shift functor `(-)[t] : M ⥤ M` (`\label{adfsgdfghjgukj}` / `\label{sdgdfh}`). -/
def tShiftFunctor (t : ℝ≥0) : M ⥤ M where
  obj X := ω.tShiftObj hω X t
  map f := ω.tShiftMap hω f t
  map_id X := ω.tShiftMap_id hω X t
  map_comp f g := ω.tShiftMap_comp hω f g t

/-- Natural transformation `T[t] : (-)[t] ⟶ 𝟭 M`. -/
def tShiftNatTrans (t : ℝ≥0) : ω.tShiftFunctor hω t ⟶ 𝟭 M where
  app X := ω.tShiftHom hω X t
  naturality _ _ f := ω.tShiftMap_comp_tShiftHom hω f t

/-- Natural morphism `X[t] ⊞ Y[t] ⟶ (X ⊞ Y)[t]` (`\label{sadgsdfhsfgh}` part 1). -/
def tShiftBiprodHom (X Y : M) (t : ℝ≥0) :
    ω.tShiftObj hω X t ⊞ ω.tShiftObj hω Y t ⟶ ω.tShiftObj hω (X ⊞ Y) t :=
  biprod.desc (ω.tShiftMap hω biprod.inl t) (ω.tShiftMap hω biprod.inr t)

/-- Compatibility of `tShiftBiprodHom` with `T_X[t] ⊕ T_Y[t]` (`\label{sadgsdfhsfgh}` part 1). -/
@[reassoc (attr := simp)]
theorem tShiftBiprodHom_comp_tShiftHom (X Y : M) (t : ℝ≥0) :
    ω.tShiftBiprodHom hω X Y t ≫ ω.tShiftHom hω (X ⊞ Y) t =
      biprod.map (ω.tShiftHom hω X t) (ω.tShiftHom hω Y t) := by
  apply biprod.hom_ext' <;> simp [tShiftBiprodHom]

/-- Proposition (`\label{sadgsdfhsfgh}` part 1): `X[t] ⊞ Y[t] ⟶ (X ⊞ Y)[t]` is an isomorphism. -/
instance isIso_tShiftBiprodHom (X Y : M) (t : ℝ≥0) :
    IsIso (ω.tShiftBiprodHom hω X Y t) := by
  let fg : ω.tShiftObj hω X t ⊞ ω.tShiftObj hω Y t ⟶ X ⊞ Y :=
    biprod.map (ω.tShiftHom hω X t) (ω.tShiftHom hω Y t)
  have hfgMono : Mono fg := biprod.map_mono _ _
  have hfgVal : ω fg ≤ t := by
    calc
      ω fg ≤ max (ω (ω.tShiftHom hω X t)) (ω (ω.tShiftHom hω Y t)) :=
        hω.biprod_mono_le_max _ _ inferInstance inferInstance
      _ ≤ t := max_le (ω.tShiftHom_val_le hω X t) (ω.tShiftHom_val_le hω Y t)
  obtain ⟨invHom, hinv, _⟩ := existsUnique_hom_of_isTMinimal ω hω.pullback_non_exp
    hω.biprod_mono_le_max (ω.tShiftHom_isTMinimal hω (X ⊞ Y) t) hfgMono hfgVal
  refine ⟨invHom, ?_, ?_⟩
  · exact (cancel_mono fg).1 (by simp [fg, hinv])
  · exact (cancel_mono (ω.tShiftHom hω (X ⊞ Y) t)).1 (by simp [fg, hinv])

/-- Canonical isomorphism `X[t] ⊞ Y[t] ≅ (X ⊞ Y)[t]` (`\label{sadgsdfhsfgh}` part 1). -/
def tShiftBiprodIso (X Y : M) (t : ℝ≥0) :
    ω.tShiftObj hω X t ⊞ ω.tShiftObj hω Y t ≅ ω.tShiftObj hω (X ⊞ Y) t :=
  asIso (ω.tShiftBiprodHom hω X Y t)

/-- Proposition (`\label{sadgsdfhsfgh}` part 2): for `s ≤ t`, there is a unique monomorphism
`X[t] ↪ X[s]` commuting with `T_X[s]` and `T_X[t]`. -/
theorem existsUnique_tShiftTransition_of_le {s t : ℝ≥0} (hst : s ≤ t) (X : M) :
    ∃! h : ω.tShiftObj hω X t ⟶ ω.tShiftObj hω X s,
      Mono h ∧ h ≫ ω.tShiftHom hω X s = ω.tShiftHom hω X t := by
  have hsVal : ω (ω.tShiftHom hω X s) ≤ t :=
    le_trans (ω.tShiftHom_val_le hω X s) (ENNReal.coe_le_coe.mpr hst)
  obtain ⟨h, hh, huniq⟩ := existsUnique_hom_of_isTMinimal ω hω.pullback_non_exp
    hω.biprod_mono_le_max (ω.tShiftHom_isTMinimal hω X t) inferInstance hsVal
  have hMono : Mono h := mono_of_mono_fac hh
  exact ⟨h, ⟨hMono, hh⟩, fun k hk ↦ huniq k hk.2⟩

/-- Proposition (`\label{sadgsdfhsfgh}` part 3): under composition sub-additivity, there is a
unique monomorphism `X[s + t] ↪ (X[s])[t]` commuting with the shift inclusions. -/
theorem existsUnique_tShiftAddTransition (hcs : ω.IsCompSubadditive) (s t : ℝ≥0) (X : M) :
    ∃! h : ω.tShiftObj hω X (s + t) ⟶ ω.tShiftObj hω (ω.tShiftObj hω X s) t,
      Mono h ∧ h ≫ ω.tShiftHom hω (ω.tShiftObj hω X s) t ≫ ω.tShiftHom hω X s =
        ω.tShiftHom hω X (s + t) := by
  let g := ω.tShiftHom hω (ω.tShiftObj hω X s) t ≫ ω.tShiftHom hω X s
  have hgMono : Mono g := mono_comp _ _
  have hgVal : ω g ≤ ((s + t : ℝ≥0) : ℝ≥0∞) := by
    calc
      ω g ≤ ω (ω.tShiftHom hω (ω.tShiftObj hω X s) t) + ω (ω.tShiftHom hω X s) := hcs _ _
      _ ≤ (t : ℝ≥0∞) + (s : ℝ≥0∞) :=
        add_le_add (ω.tShiftHom_val_le hω _ t) (ω.tShiftHom_val_le hω X s)
      _ = ((s + t : ℝ≥0) : ℝ≥0∞) := by simp [add_comm]
  obtain ⟨h, hh, huniq⟩ := existsUnique_hom_of_isTMinimal ω hω.pullback_non_exp
    hω.biprod_mono_le_max (ω.tShiftHom_isTMinimal hω X (s + t)) hgMono hgVal
  have hMono : Mono h := mono_of_mono_fac hh
  exact ⟨h, ⟨hMono, hh⟩, fun k hk ↦ huniq k hk.2⟩

/-- Proposition (`\label{sadgsdfhsfgh}` part 4): under monotonicity of `ω`, a monomorphism
`f : Y ↪ X` satisfies `ω f ≤ t` if and only if `T_X[t]` factors through `f` via a monomorphism. -/
theorem val_le_iff_exists_mono_factor_tShiftHom (hmon : ω.IsMonotone)
    {Y X : M} (f : Y ⟶ X) [hf : Mono f] (t : ℝ≥0) :
    ω f ≤ t ↔ ∃ h : ω.tShiftObj hω X t ⟶ Y, Mono h ∧ h ≫ f = ω.tShiftHom hω X t := by
  constructor
  · intro hft
    obtain ⟨h, hh, _⟩ := existsUnique_hom_of_isTMinimal ω hω.pullback_non_exp
      hω.biprod_mono_le_max (ω.tShiftHom_isTMinimal hω X t) hf hft
    exact ⟨h, mono_of_mono_fac hh, hh⟩
  · rintro ⟨h, _, hhf⟩
    calc
      ω f ≤ max (ω h) (ω f) := le_max_right _ _
      _ ≤ ω (h ≫ f) := hmon.le_comp_of_mono h f
      _ = ω (ω.tShiftHom hω X t) := by rw [hhf]
      _ ≤ t := ω.tShiftHom_val_le hω X t

end TShift

end Papers.arxiv_2608_14915.Valuation

end
