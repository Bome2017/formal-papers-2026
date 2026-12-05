module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cohomology of Trivial Linear Cycle Sets", arXiv:2606.05520 (v1),
   https://arxiv.org/abs/2606.05520. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LeftBrace.LinearCycleSet

import Mathlib.Tactic.Abel

/-!
# Extensions of Linear Cycle Sets and Factor-System Construction

This module formalizes Subsections 1.1--1.3 of `arXiv:2606.05520v1`, developing short exact
sequences and extensions of linear cycle sets, equivalence of extensions, normalized sections,
section-independent induced actions when the kernel $I$ is trivial, and the explicit built
extension $I \times_{\beta, f}^{\blackdiamond, \Yleft} H$ associated to an admissible action pair
and a factor system. All declarations are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_05520.IsShortExact`, `Papers.arxiv_2606_05520.Extension`,
  `Papers.arxiv_2606_05520.IsShortExact.bijective_of_hom`,
  `Papers.arxiv_2606_05520.Extension.bijective_of_hom`,
  `Papers.arxiv_2606_05520.Extension.Equiv`, `Papers.arxiv_2606_05520.Extension.setoid`:
  extensions of linear cycle sets, automatic isomorphism of morphisms of extensions, and the
  equivalence setoid on extensions.
- `Papers.arxiv_2606_05520.Extension.IsNormalizedSection`,
  `Papers.arxiv_2606_05520.Extension.exists_isNormalizedSection`,
  `Papers.arxiv_2606_05520.Extension.existsUnique_decomp`,
  `Papers.arxiv_2606_05520.Extension.lcdot_section_ι_eq_of_isTrivial`,
  `Papers.arxiv_2606_05520.Extension.lcdot_ι_section_sub_eq_of_isTrivial`,
  `Papers.arxiv_2606_05520.Extension.HasInducedActions`,
  `Papers.arxiv_2606_05520.ExtWithActions`: normalized sections, unique decomposition,
  section-independence of induced actions when $I$ is trivial, and
  $\mathrm{Ext}_{\blackdiamond, \Yleft}(H; I)$.
- `Papers.arxiv_2606_05520.BuiltExtCarrier`, `Papers.arxiv_2606_05520.expRight`,
  `Papers.arxiv_2606_05520.triangleRight`, `Papers.arxiv_2606_05520.IsAdmissibleAction`,
  `Papers.arxiv_2606_05520.IsFactorSystem`, `Papers.arxiv_2606_05520.builtLinearCycleSet`,
  `Papers.arxiv_2606_05520.builtExtension`,
  `Papers.arxiv_2606_05520.builtExtension_hasInducedActions`: construction of
  $I \times_{\beta, f}^{\blackdiamond, \Yleft} H$ and verification of its induced actions.

## Source correspondence

- Subsection 1.1 (`lines 341--344`): ideals, central ideals, socle, and center are provided by
  `PaperLib.Algebra.LeftBrace.LinearCycleSet`.
- Subsection 1.2 (`lines 345--380`, Notation 1.1): `Extension`, `Extension.Equiv`,
  `Extension.bijective_of_hom`, `Extension.IsNormalizedSection`,
  `Extension.lcdot_section_ι_eq_of_isTrivial`,
  `Extension.lcdot_ι_section_sub_eq_of_isTrivial`, `Extension.HasInducedActions`,
  `ExtWithActions`.
- Subsection 1.3 (`lines 382--416`, equations `(1.5)--(1.8)`): `BuiltExtCarrier`, `builtAdd`,
  `builtLcdot`, `expRight`, `triangleRight`, `IsAdmissibleAction`, `IsFactorSystem`,
  `builtLinearCycleSet`, `builtExtension`, `builtExtension_hasInducedActions`.
-/

public section

namespace Papers.arxiv_2606_05520

open LeftBrace (LinearCycleSet TrivialLinearCycleSet LinearCycleSetHom LinearCycleSetEquiv)

universe u v w w₁ w₂

private lemma eq_of_sub_eq {G : Type*} [AddCommGroup G] {a b c d : G}
    (h : c = d) (hab : a - b = c - d) : a = b := by
  rw [h, sub_self] at hab
  exact sub_eq_zero.mp hab

/-! ### Extensions of linear cycle sets and equivalence -/

/-- A pair of linear cycle set homomorphisms $I \xrightarrow{\iota} B \xrightarrow{\pi} H$ forms
a **short exact sequence** if $\iota$ is injective, $\pi$ is surjective, and
$\mathrm{im}(\iota) = \ker(\pi)$. -/
structure IsShortExact {I : Type u} {B : Type w} {H : Type v}
    [LinearCycleSet I] [LinearCycleSet B] [LinearCycleSet H]
    (ι : LinearCycleSetHom I B) (π : LinearCycleSetHom B H) : Prop where
  /-- Injectivity of $\iota : I \to B$. -/
  injective_ι : Function.Injective ι
  /-- Surjectivity of $\pi : B \to H$. -/
  surjective_π : Function.Surjective π
  /-- Exactness at $B$: $\mathrm{im}(\iota) = \ker(\pi)$. -/
  exact : ∀ b : B, b ∈ ι.range ↔ b ∈ π.ker

/-- Unfolding characterization of `IsShortExact`. -/
@[simp, grind =]
theorem isShortExact_iff {I : Type u} {B : Type w} {H : Type v}
    [LinearCycleSet I] [LinearCycleSet B] [LinearCycleSet H]
    {ι : LinearCycleSetHom I B} {π : LinearCycleSetHom B H} :
    IsShortExact ι π ↔
      Function.Injective ι ∧ Function.Surjective π ∧ (∀ b : B, b ∈ ι.range ↔ b ∈ π.ker) :=
  ⟨fun h ↦ ⟨h.injective_ι, h.surjective_π, h.exact⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Short-five-lemma automatic isomorphism for short exact sequences of linear cycle sets across
arbitrary universes: any homomorphism $\varphi : B_1 \to B_2$ commuting with $\iota$ and $\pi$ is
bijective. -/
theorem IsShortExact.bijective_of_hom {I : Type u} {H : Type v} {B₁ : Type w₁} {B₂ : Type w₂}
    [LinearCycleSet I] [LinearCycleSet H] [LinearCycleSet B₁] [LinearCycleSet B₂]
    {ι₁ : LinearCycleSetHom I B₁} {π₁ : LinearCycleSetHom B₁ H}
    {ι₂ : LinearCycleSetHom I B₂} {π₂ : LinearCycleSetHom B₂ H}
    (hex₁ : IsShortExact ι₁ π₁) (hex₂ : IsShortExact ι₂ π₂)
    {φ : LinearCycleSetHom B₁ B₂} (hπ : π₂.comp φ = π₁) (hι : φ.comp ι₁ = ι₂) :
    Function.Bijective φ := by
  refine ⟨fun b b' hbb' ↦ ?_, fun b₂ ↦ ?_⟩
  · have hsub : φ (b - b') = 0 := by rw [map_sub, hbb', sub_self]
    have hker : b - b' ∈ π₁.ker := by
      rw [LinearCycleSetHom.mem_ker, ← hπ, LinearCycleSetHom.comp_apply, hsub, map_zero]
    obtain ⟨y, hy⟩ := (LinearCycleSetHom.mem_range ι₁).mp ((hex₁.exact (b - b')).mpr hker)
    have hy0 : ι₂ y = ι₂ 0 := by rw [← hι, LinearCycleSetHom.comp_apply, hy, hsub, map_zero]
    exact sub_eq_zero.mp (by rw [← hy, hex₂.injective_ι hy0, map_zero])
  · obtain ⟨b₁, hb₁⟩ := hex₁.surjective_π (π₂ b₂)
    have hker : b₂ - φ b₁ ∈ π₂.ker := by
      rw [LinearCycleSetHom.mem_ker, map_sub, ← LinearCycleSetHom.comp_apply, hπ, hb₁, sub_self]
    obtain ⟨y, hy⟩ := (LinearCycleSetHom.mem_range ι₂).mp ((hex₂.exact (b₂ - φ b₁)).mpr hker)
    exact ⟨ι₁ y + b₁, by rw [map_add, ← LinearCycleSetHom.comp_apply, hι, hy, sub_add_cancel]⟩

/-- An **extension** $(\iota, B, \pi)$ of a linear cycle set $H$ by a linear cycle set $I$ is a
short exact sequence $0 \to I \xrightarrow{\iota} B \xrightarrow{\pi} H \to 0$ of linear cycle
sets with middle carrier in `Type (max u v)`. -/
structure Extension (I : Type u) (H : Type v)
    [LinearCycleSet I] [LinearCycleSet H] : Type (max u v + 1) where
  /-- Underlying carrier of the middle linear cycle set $B$. -/
  B : Type (max u v)
  /-- Linear cycle set structure on $B$. -/
  [instB : LinearCycleSet B]
  /-- Injective linear cycle set homomorphism $\iota : I \to B$. -/
  ι : LinearCycleSetHom I B
  /-- Surjective linear cycle set homomorphism $\pi : B \to H$. -/
  π : LinearCycleSetHom B H
  /-- Injectivity of $\iota$. -/
  injective_ι : Function.Injective ι
  /-- Surjectivity of $\pi$. -/
  surjective_π : Function.Surjective π
  /-- Exactness at $B$: $\mathrm{im}(\iota) = \ker(\pi)$. -/
  exact : ∀ b : B, b ∈ ι.range ↔ b ∈ π.ker

namespace Extension

/-- Canonical `LinearCycleSet` instance on the middle carrier `E.B` of an extension `E`. -/
instance instLinearCycleSetB {I : Type u} {H : Type v} [LinearCycleSet I] [LinearCycleSet H]
    (E : Extension I H) : LinearCycleSet E.B :=
  E.instB

section General

variable {I : Type u} {H : Type v} [LinearCycleSet I] [LinearCycleSet H]

/-- Every `Extension I H` satisfies `IsShortExact`. -/
theorem isShortExact (E : Extension I H) : IsShortExact E.ι E.π :=
  ⟨E.injective_ι, E.surjective_π, E.exact⟩

/-- Exactness in element form: $\pi(b) = 0 \iff \exists y \in I,\; \iota(y) = b$. -/
theorem eq_zero_π_iff_exists_ι (E : Extension I H) (b : E.B) :
    E.π b = 0 ↔ ∃ y : I, E.ι y = b := by
  rw [← LinearCycleSetHom.mem_ker, ← E.exact b, LinearCycleSetHom.mem_range]

/-- Evaluating $\pi$ after $\iota$ yields $0$ in any extension. -/
@[simp, grind =]
theorem π_ι_apply (E : Extension I H) (y : I) : E.π (E.ι y) = 0 :=
  (E.eq_zero_π_iff_exists_ι (E.ι y)).mpr ⟨y, rfl⟩

/-- Two extensions $(\iota_1, B_1, \pi_1)$ and $(\iota_2, B_2, \pi_2)$ of $H$ by $I$ are
**equivalent** if there exists a homomorphism $\varphi : B_1 \to B_2$ of linear cycle sets such
that $\pi_2 \circ \varphi = \pi_1$ and $\varphi \circ \iota_1 = \iota_2$. -/
def Equiv (E₁ E₂ : Extension I H) : Prop :=
  ∃ φ : LinearCycleSetHom E₁.B E₂.B, E₂.π.comp φ = E₁.π ∧ φ.comp E₁.ι = E₂.ι

/-- Definitional equality for `Extension.Equiv`. -/
theorem equiv_def (E₁ E₂ : Extension I H) :
    E₁.Equiv E₂ =
      (∃ φ : LinearCycleSetHom E₁.B E₂.B, E₂.π.comp φ = E₁.π ∧ φ.comp E₁.ι = E₂.ι) := by
  rfl

/-- Unfolding characterization of `Extension.Equiv`. -/
@[simp, grind =]
theorem equiv_iff {E₁ E₂ : Extension I H} :
    E₁.Equiv E₂ ↔
      ∃ φ : LinearCycleSetHom E₁.B E₂.B, E₂.π.comp φ = E₁.π ∧ φ.comp E₁.ι = E₂.ι := by
  rfl

/-- Any morphism of extensions $\varphi : B_1 \to B_2$ is automatically bijective. -/
theorem bijective_of_hom {E₁ E₂ : Extension I H} {φ : LinearCycleSetHom E₁.B E₂.B}
    (hπ : E₂.π.comp φ = E₁.π) (hι : φ.comp E₁.ι = E₂.ι) :
    Function.Bijective φ :=
  E₁.isShortExact.bijective_of_hom E₂.isShortExact hπ hι

/-- Bundled `LinearCycleSetEquiv` upgraded from any morphism of extensions. -/
noncomputable def equivOfHom {E₁ E₂ : Extension I H} (φ : LinearCycleSetHom E₁.B E₂.B)
    (hπ : E₂.π.comp φ = E₁.π) (hι : φ.comp E₁.ι = E₂.ι) :
    LinearCycleSetEquiv E₁.B E₂.B :=
  LinearCycleSetEquiv.ofBijective φ (bijective_of_hom hπ hι)

/-- Evaluation of `Extension.equivOfHom`. -/
@[simp]
theorem equivOfHom_apply {E₁ E₂ : Extension I H} (φ : LinearCycleSetHom E₁.B E₂.B)
    (hπ : E₂.π.comp φ = E₁.π) (hι : φ.comp E₁.ι = E₂.ι) (b : E₁.B) :
    equivOfHom φ hπ hι b = φ b := by
  simp [equivOfHom]

/-- Reflexivity of `Extension.Equiv`. -/
theorem Equiv.refl (E : Extension I H) : E.Equiv E :=
  ⟨LinearCycleSetHom.id E.B, LinearCycleSetHom.comp_id E.π, LinearCycleSetHom.id_comp E.ι⟩

/-- Symmetry of `Extension.Equiv`, deduced from automatic bijectivity of extension morphisms. -/
theorem Equiv.symm {E₁ E₂ : Extension I H} (h : E₁.Equiv E₂) : E₂.Equiv E₁ := by
  obtain ⟨φ, hπ, hι⟩ := h
  let e := equivOfHom φ hπ hι
  refine ⟨e.symm.toLinearCycleSetHom, LinearCycleSetHom.ext fun b₂ ↦ ?_,
    LinearCycleSetHom.ext fun y ↦ ?_⟩
  · have hfb : φ (e.symm b₂) = b₂ := by rw [← equivOfHom_apply φ hπ hι, e.apply_symm_apply]
    rw [LinearCycleSetHom.comp_apply, LinearCycleSetEquiv.toLinearCycleSetHom_apply, ← hπ,
      LinearCycleSetHom.comp_apply, hfb]
  · have hiy : e (E₁.ι y) = E₂.ι y := by rw [equivOfHom_apply, ← LinearCycleSetHom.comp_apply, hι]
    rw [LinearCycleSetHom.comp_apply, LinearCycleSetEquiv.toLinearCycleSetHom_apply, ← hiy,
      e.symm_apply_apply]

/-- Transitivity of `Extension.Equiv`. -/
theorem Equiv.trans {E₁ E₂ E₃ : Extension I H}
    (h₁₂ : E₁.Equiv E₂) (h₂₃ : E₂.Equiv E₃) : E₁.Equiv E₃ := by
  obtain ⟨φ₁, hπ₁, hι₁⟩ := h₁₂
  obtain ⟨φ₂, hπ₂, hι₂⟩ := h₂₃
  exact ⟨φ₂.comp φ₁, by rw [LinearCycleSetHom.comp_assoc, hπ₂, hπ₁],
    by rw [← LinearCycleSetHom.comp_assoc, hι₁, hι₂]⟩

variable (I H) in
/-- Equivalence `Setoid` on `Extension I H` given by `Extension.Equiv`. -/
def setoid : Setoid (Extension I H) where
  r := Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- Relation characterization for `Extension.setoid`. -/
@[simp, grind =]
theorem setoid_r_iff {E₁ E₂ : Extension I H} : (setoid I H).r E₁ E₂ ↔ E₁.Equiv E₂ := by
  rfl

/-! ### Normalized sections and induced actions -/

/-- A map $s : H \to B$ is a **normalized section** of an extension $E = (\iota, B, \pi)$ if
$\pi(s(h)) = h$ for all $h \in H$ and $s(0) = 0$. -/
def IsNormalizedSection (E : Extension I H) (s : H → E.B) : Prop :=
  (∀ h : H, E.π (s h) = h) ∧ s 0 = 0

/-- Definitional equality for `Extension.IsNormalizedSection`. -/
theorem isNormalizedSection_def (E : Extension I H) (s : H → E.B) :
    E.IsNormalizedSection s = ((∀ h : H, E.π (s h) = h) ∧ s 0 = 0) := by
  rfl

/-- Unfolding characterization of `Extension.IsNormalizedSection`. -/
@[simp, grind =]
theorem isNormalizedSection_iff {E : Extension I H} {s : H → E.B} :
    E.IsNormalizedSection s ↔ (∀ h : H, E.π (s h) = h) ∧ s 0 = 0 := by
  rfl

/-- Every extension of linear cycle sets admits a normalized set-theoretic section. -/
theorem exists_isNormalizedSection (E : Extension I H) :
    ∃ s : H → E.B, E.IsNormalizedSection s := by
  classical
  refine ⟨fun h ↦ if h = 0 then 0 else Classical.choose (E.surjective_π h), ⟨fun h ↦ ?_, by simp⟩⟩
  by_cases hh : h = 0 <;> simp [hh, Classical.choose_spec (E.surjective_π h)]

/-- Unique decomposition along a normalized section: for every $b \in B$, there exist unique
$y \in I$ and $h \in H$ such that $b = \iota(y) + s(h)$. -/
theorem existsUnique_decomp (E : Extension I H) {s : H → E.B} (hs : E.IsNormalizedSection s)
    (b : E.B) : ∃! p : I × H, b = E.ι p.1 + s p.2 := by
  have hker : E.π (b - s (E.π b)) = 0 := by rw [map_sub, hs.1 (E.π b), sub_self]
  obtain ⟨y, hy⟩ := (E.eq_zero_π_iff_exists_ι _).mp hker
  refine ⟨(y, E.π b), by dsimp only; rw [hy, sub_add_cancel], ?_⟩
  rintro ⟨y', h'⟩ hb'
  have hh' : h' = E.π b := by
    have hπ := congrArg E.π hb'
    rw [map_add, E.π_ι_apply, zero_add, hs.1 h'] at hπ
    exact hπ.symm
  subst hh'
  exact Prod.ext (E.injective_ι (add_right_cancel (by rw [← hb', hy, sub_add_cancel]))) rfl

/-- For any section $s$ of $\pi$, $s(h) \cdot \iota(y)$ lies in $\mathrm{im}(\iota)$. -/
theorem lcdot_section_ι_mem_range (E : Extension I H) {s : H → E.B}
    (hs : ∀ h : H, E.π (s h) = h) (h : H) (y : I) :
    LinearCycleSet.lcdot (s h) (E.ι y) ∈ E.ι.range := by
  rw [E.exact, LinearCycleSetHom.mem_ker, E.π.map_lcdot, hs h, E.π_ι_apply,
    LinearCycleSet.lcdot_zero]

/-- For any section $s$ of $\pi$, $\iota(y) \cdot s(h) - s(h)$ lies in $\mathrm{im}(\iota)$. -/
theorem lcdot_ι_section_sub_mem_range (E : Extension I H) {s : H → E.B}
    (hs : ∀ h : H, E.π (s h) = h) (y : I) (h : H) :
    LinearCycleSet.lcdot (E.ι y) (s h) - s h ∈ E.ι.range := by
  rw [E.exact, LinearCycleSetHom.mem_ker, map_sub, E.π.map_lcdot, E.π_ι_apply, hs h,
    LinearCycleSet.zero_lcdot, sub_self]

/-- Section-independence of $s(h) \cdot \iota(y)$ when $I$ is a trivial linear cycle set. -/
theorem lcdot_section_ι_eq_of_isTrivial (E : Extension I H) (hI : LinearCycleSet.IsTrivial I)
    {s₁ s₂ : H → E.B} (hs₁ : E.IsNormalizedSection s₁) (hs₂ : E.IsNormalizedSection s₂)
    (h : H) (y : I) :
    LinearCycleSet.lcdot (s₁ h) (E.ι y) = LinearCycleSet.lcdot (s₂ h) (E.ι y) := by
  rw [LinearCycleSet.isTrivial_iff] at hI
  have hdiff : E.π (s₁ h - s₂ h) = 0 := by rw [map_sub, hs₁.1 h, hs₂.1 h, sub_self]
  obtain ⟨x, hx⟩ := (E.eq_zero_π_iff_exists_ι _).mp hdiff
  have hs₁_eq : s₁ h = s₂ h + E.ι x := by rw [hx, add_sub_cancel]
  obtain ⟨x', hx'⟩ := (LinearCycleSetHom.mem_range E.ι).mp (E.lcdot_section_ι_mem_range hs₂.1 h x)
  obtain ⟨y', hy'⟩ := (LinearCycleSetHom.mem_range E.ι).mp (E.lcdot_section_ι_mem_range hs₂.1 h y)
  rw [hs₁_eq, LinearCycleSet.add_lcdot, ← hx', ← hy', ← E.ι.map_lcdot, hI x' y']

/-- Section-independence of $\iota(y) \cdot s(h) - s(h)$ when $I$ is a trivial linear cycle
set. -/
theorem lcdot_ι_section_sub_eq_of_isTrivial (E : Extension I H) (hI : LinearCycleSet.IsTrivial I)
    {s₁ s₂ : H → E.B} (hs₁ : E.IsNormalizedSection s₁) (hs₂ : E.IsNormalizedSection s₂)
    (y : I) (h : H) :
    LinearCycleSet.lcdot (E.ι y) (s₁ h) - s₁ h =
      LinearCycleSet.lcdot (E.ι y) (s₂ h) - s₂ h := by
  rw [LinearCycleSet.isTrivial_iff] at hI
  have hdiff : E.π (s₁ h - s₂ h) = 0 := by rw [map_sub, hs₁.1 h, hs₂.1 h, sub_self]
  obtain ⟨x, hx⟩ := (E.eq_zero_π_iff_exists_ι _).mp hdiff
  have hs₁_eq : s₁ h = E.ι x + s₂ h := by rw [hx, sub_add_cancel]
  rw [hs₁_eq, LinearCycleSet.lcdot_add, ← E.ι.map_lcdot, hI y x]
  abel

/-- An extension $E = (\iota, B, \pi)$ **has induced actions** $(\blackdiamond, \Yleft)$ if every
normalized section $s$ of $\pi$ satisfies $s(h) \cdot \iota(y) = \iota(h \blackdiamond y)$ and
$\iota(y) \cdot s(h) - s(h) = \iota(y \Yleft h)$. -/
def HasInducedActions (E : Extension I H) (actH : H → I → I) (actI : I → H → I) : Prop :=
  ∀ s : H → E.B, E.IsNormalizedSection s →
    (∀ h : H, ∀ y : I, LinearCycleSet.lcdot (s h) (E.ι y) = E.ι (actH h y)) ∧
      (∀ y : I, ∀ h : H, LinearCycleSet.lcdot (E.ι y) (s h) - s h = E.ι (actI y h))

/-- Definitional equality for `Extension.HasInducedActions`. -/
theorem hasInducedActions_def (E : Extension I H) (actH : H → I → I) (actI : I → H → I) :
    E.HasInducedActions actH actI =
      (∀ s : H → E.B, E.IsNormalizedSection s →
        (∀ h : H, ∀ y : I, LinearCycleSet.lcdot (s h) (E.ι y) = E.ι (actH h y)) ∧
          (∀ y : I, ∀ h : H, LinearCycleSet.lcdot (E.ι y) (s h) - s h = E.ι (actI y h))) := by
  rfl

/-- Unfolding characterization of `Extension.HasInducedActions`. -/
@[simp, grind =]
theorem hasInducedActions_iff {E : Extension I H} {actH : H → I → I} {actI : I → H → I} :
    E.HasInducedActions actH actI ↔
      ∀ s : H → E.B, E.IsNormalizedSection s →
        (∀ h : H, ∀ y : I, LinearCycleSet.lcdot (s h) (E.ι y) = E.ι (actH h y)) ∧
          (∀ y : I, ∀ h : H, LinearCycleSet.lcdot (E.ι y) (s h) - s h = E.ι (actI y h)) := by
  rfl

/-- When $I$ is trivial, `HasInducedActions` holds for all normalized sections if and only if it
holds for one normalized section. -/
theorem hasInducedActions_iff_exists_of_isTrivial (E : Extension I H)
    (hI : LinearCycleSet.IsTrivial I) (actH : H → I → I) (actI : I → H → I) :
    E.HasInducedActions actH actI ↔
      ∃ s : H → E.B, E.IsNormalizedSection s ∧
        (∀ h : H, ∀ y : I, LinearCycleSet.lcdot (s h) (E.ι y) = E.ι (actH h y)) ∧
          (∀ y : I, ∀ h : H, LinearCycleSet.lcdot (E.ι y) (s h) - s h = E.ι (actI y h)) := by
  refine ⟨fun hE ↦ ?_, fun ⟨s₀, hs₀, hH, hI_act⟩ s hs ↦ ⟨fun h y ↦ ?_, fun y h ↦ ?_⟩⟩
  · obtain ⟨s, hs⟩ := E.exists_isNormalizedSection
    exact ⟨s, hs, hE s hs⟩
  · rw [E.lcdot_section_ι_eq_of_isTrivial hI hs hs₀ h y, hH h y]
  · rw [E.lcdot_ι_section_sub_eq_of_isTrivial hI hs hs₀ y h, hI_act y h]

/-- Equivalence of extensions preserves `HasInducedActions`. -/
theorem Equiv.hasInducedActions {E₁ E₂ : Extension I H} {actH : H → I → I} {actI : I → H → I}
    (heq : E₁.Equiv E₂) (hE₁ : E₁.HasInducedActions actH actI) :
    E₂.HasInducedActions actH actI := by
  obtain ⟨φ, hπ, hι⟩ := heq
  let e := equivOfHom φ hπ hι
  intro s₂ hs₂
  let s₁ : H → E₁.B := fun h ↦ e.symm (s₂ h)
  have hs_apply : ∀ h : H, φ (s₁ h) = s₂ h := fun h ↦ by
    change φ (e.symm (s₂ h)) = s₂ h
    rw [← equivOfHom_apply φ hπ hι, e.apply_symm_apply]
  have hs₁ : E₁.IsNormalizedSection s₁ :=
    ⟨fun h ↦ by rw [← hπ, LinearCycleSetHom.comp_apply, hs_apply, hs₂.1 h], by simp [s₁, hs₂.2]⟩
  obtain ⟨hH₁, hI₁⟩ := hE₁ s₁ hs₁
  have hι_apply : ∀ x : I, φ (E₁.ι x) = E₂.ι x := fun x ↦ by
    rw [← LinearCycleSetHom.comp_apply, hι]
  exact ⟨fun h y ↦ by rw [← hs_apply, ← hι_apply y, ← φ.map_lcdot, hH₁ h y, hι_apply],
    fun y h ↦ by rw [← hs_apply, ← hι_apply y, ← φ.map_lcdot, ← map_sub, hI₁ y h, hι_apply]⟩

/-- Equivalent extensions induce the exact same actions. -/
theorem Equiv.hasInducedActions_iff {E₁ E₂ : Extension I H} {actH : H → I → I} {actI : I → H → I}
    (heq : E₁.Equiv E₂) :
    E₁.HasInducedActions actH actI ↔ E₂.HasInducedActions actH actI :=
  ⟨heq.hasInducedActions, heq.symm.hasInducedActions⟩

/-- Unique factor maps $(\beta, f)$ extracted from a normalized section $s$ of an extension $E$
with trivial kernel $I$. -/
theorem existsUnique_section_factors (E : Extension I H) (hI : LinearCycleSet.IsTrivial I)
    {actH : H → I → I} {actI : I → H → I} (hE : E.HasInducedActions actH actI)
    {s : H → E.B} (hs : E.IsNormalizedSection s) :
    ∃! bf : (H → H → I) × (H → H → I),
      (∀ y z : I, ∀ h l : H,
        (E.ι y + s h) + (E.ι z + s l) = E.ι (y + z + bf.1 h l) + s (h + l)) ∧
      (∀ y z : I, ∀ h l : H,
        LinearCycleSet.lcdot (E.ι y + s h) (E.ι z + s l) =
          E.ι (actH h z + bf.2 h l + actI (actH h y) (LinearCycleSet.lcdot h l)) +
            s (LinearCycleSet.lcdot h l)) := by
  classical
  rw [LinearCycleSet.isTrivial_iff] at hI
  have hβ_ex : ∀ h l : H, ∃ u : I, E.ι u = s h + s l - s (h + l) := fun h l ↦
    (E.eq_zero_π_iff_exists_ι _).mp (by
      rw [map_sub, map_add, hs.1 h, hs.1 l, hs.1 (h + l), sub_self])
  have hf_ex : ∀ h l : H, ∃ v : I,
      E.ι v = LinearCycleSet.lcdot (s h) (s l) - s (LinearCycleSet.lcdot h l) := fun h l ↦
    (E.eq_zero_π_iff_exists_ι _).mp (by
      rw [map_sub, E.π.map_lcdot, hs.1 h, hs.1 l, hs.1 (LinearCycleSet.lcdot h l), sub_self])
  let β : H → H → I := fun h l ↦ Classical.choose (hβ_ex h l)
  let f : H → H → I := fun h l ↦ Classical.choose (hf_ex h l)
  have hβ : ∀ h l : H, s h + s l = E.ι (β h l) + s (h + l) := fun h l ↦ by
    rw [Classical.choose_spec (hβ_ex h l), sub_add_cancel]
  have hf : ∀ h l : H,
      LinearCycleSet.lcdot (s h) (s l) = E.ι (f h l) + s (LinearCycleSet.lcdot h l) :=
    fun h l ↦ by rw [Classical.choose_spec (hf_ex h l), sub_add_cancel]
  obtain ⟨hH, hI_act⟩ := hE s hs
  refine ⟨(β, f), ⟨fun y z h l ↦ ?_, fun y z h l ↦ ?_⟩, ?_⟩
  · rw [map_add, map_add]
    refine eq_of_sub_eq (hβ h l) ?_
    abel
  · have hcomm : E.ι y + s h = s h + E.ι y := add_comm _ _
    have hI_eq : LinearCycleSet.lcdot (E.ι (actH h y)) (s (LinearCycleSet.lcdot h l)) =
        E.ι (actI (actH h y) (LinearCycleSet.lcdot h l)) + s (LinearCycleSet.lcdot h l) := by
      rw [← hI_act (actH h y) (LinearCycleSet.lcdot h l), sub_add_cancel]
    rw [hcomm, LinearCycleSet.add_lcdot, hH h y, LinearCycleSet.lcdot_add, hH h z, hf h l,
      ← add_assoc, ← map_add E.ι, LinearCycleSet.lcdot_add, ← E.ι.map_lcdot,
      hI (actH h y) (actH h z + f h l), hI_eq]
    dsimp only
    simp only [map_add]
    abel
  · rintro ⟨β', f'⟩ ⟨hβ', hf'⟩
    have hβ_eq : β' = β := funext fun h ↦ funext fun l ↦ E.injective_ι (by
      have h1 := hβ' 0 0 h l
      simp only [map_zero, zero_add] at h1
      exact add_right_cancel (h1.symm.trans (hβ h l)))
    have hf_eq : f' = f := funext fun h ↦ funext fun l ↦ E.injective_ι (by
      have h1 := hf' 0 0 h l
      have hH0 : actH h 0 = 0 := E.injective_ι (by
        rw [← hH h 0, map_zero, LinearCycleSet.lcdot_zero])
      have hI0 : actI 0 (LinearCycleSet.lcdot h l) = 0 := E.injective_ι (by
        rw [← hI_act 0 (LinearCycleSet.lcdot h l), map_zero, LinearCycleSet.zero_lcdot, sub_self])
      simp only [map_zero, zero_add, hH0, hI0, add_zero] at h1
      exact add_right_cancel (h1.symm.trans (hf h l)))
    exact Prod.ext hβ_eq hf_eq

end General

end Extension

/-- The set $\mathrm{Ext}_{\blackdiamond, \Yleft}(H; I)$ of equivalence classes of extensions of
$H$ by $I$ inducing the given actions $(\blackdiamond, \Yleft)$ on every normalized section. -/
@[expose] def ExtWithActions (I : Type u) (H : Type v) [LinearCycleSet I] [LinearCycleSet H]
    (actH : H → I → I) (actI : I → H → I) : Type (max u v + 1) :=
  Quotient
    ((Extension.setoid I H).comap
      (Subtype.val : {E : Extension I H // E.HasInducedActions actH actI} → Extension I H))

namespace ExtWithActions

variable {I : Type u} {H : Type v} [LinearCycleSet I] [LinearCycleSet H]
  {actH : H → I → I} {actI : I → H → I}

/-- Equivalence class in `ExtWithActions I H actH actI` of `(E, hE)`. -/
@[expose] def mk (E : Extension I H) (hE : E.HasInducedActions actH actI) :
    ExtWithActions I H actH actI :=
  Quotient.mk
    ((Extension.setoid I H).comap
      (Subtype.val : {E : Extension I H // E.HasInducedActions actH actI} → Extension I H))
    ⟨E, hE⟩

/-- Definitional equality for `ExtWithActions.mk`. -/
theorem mk_def (E : Extension I H) (hE : E.HasInducedActions actH actI) :
    mk E hE =
      Quotient.mk
        ((Extension.setoid I H).comap
          (Subtype.val : {E : Extension I H // E.HasInducedActions actH actI} → Extension I H))
        ⟨E, hE⟩ :=
  rfl

/-- Two extension classes in `ExtWithActions` are equal if and only if the underlying extensions
are equivalent. -/
@[simp, grind =]
theorem mk_eq_mk_iff {E₁ E₂ : Extension I H}
    {hE₁ : E₁.HasInducedActions actH actI} {hE₂ : E₂.HasInducedActions actH actI} :
    mk E₁ hE₁ = mk E₂ hE₂ ↔ E₁.Equiv E₂ :=
  Quotient.eq

end ExtWithActions

/-! ### Building extensions $I \times_{\beta, f}^{\blackdiamond, \Yleft} H$ and factor systems -/

/-- Lift an action $\blackdiamond : H \to I \to I$ to `TrivialLinearCycleSet I`. -/
@[expose] def liftActH {I : Type u} {H : Type v} (actH : H → I → I)
    (h : H) (y : TrivialLinearCycleSet I) : TrivialLinearCycleSet I :=
  TrivialLinearCycleSet.ofAdd (actH h y.toAdd)

/-- Definitional equality for `liftActH`. -/
theorem liftActH_def {I : Type u} {H : Type v} (actH : H → I → I) :
    liftActH actH = fun h y ↦ TrivialLinearCycleSet.ofAdd (actH h y.toAdd) := rfl

/-- Evaluation of `liftActH`. -/
@[simp, grind =]
theorem liftActH_apply {I : Type u} {H : Type v} (actH : H → I → I)
    (h : H) (y : TrivialLinearCycleSet I) :
    liftActH actH h y = TrivialLinearCycleSet.ofAdd (actH h y.toAdd) := rfl

/-- Lift an action $\Yleft : I \to H \to I$ to `TrivialLinearCycleSet I`. -/
@[expose] def liftActI {I : Type u} {H : Type v} (actI : I → H → I)
    (y : TrivialLinearCycleSet I) (h : H) : TrivialLinearCycleSet I :=
  TrivialLinearCycleSet.ofAdd (actI y.toAdd h)

/-- Definitional equality for `liftActI`. -/
theorem liftActI_def {I : Type u} {H : Type v} (actI : I → H → I) :
    liftActI actI = fun y h ↦ TrivialLinearCycleSet.ofAdd (actI y.toAdd h) := rfl

/-- Evaluation of `liftActI`. -/
@[simp, grind =]
theorem liftActI_apply {I : Type u} {H : Type v} (actI : I → H → I)
    (y : TrivialLinearCycleSet I) (h : H) :
    liftActI actI y h = TrivialLinearCycleSet.ofAdd (actI y.toAdd h) := rfl

/-- Underlying Cartesian product carrier $I \times H$ for the built extension
$I \times_{\beta, f}^{\blackdiamond, \Yleft} H$. -/
structure BuiltExtCarrier (I : Type u) (H : Type v) : Type (max u v) where
  /-- Construct an element $(y, h)$ of $I \times H$. -/
  mk ::
  /-- First coordinate in $I$. -/
  fst : I
  /-- Second coordinate in $H$. -/
  snd : H

namespace BuiltExtCarrier

/-- Extensionality for `BuiltExtCarrier I H`. -/
@[ext]
theorem ext {I : Type u} {H : Type v} {p q : BuiltExtCarrier I H}
    (hfst : p.fst = q.fst) (hsnd : p.snd = q.snd) : p = q := by
  cases p; cases q; cases hfst; cases hsnd; rfl

end BuiltExtCarrier

/-- Parameterized zero $(0, 0)$ on `BuiltExtCarrier I H`. -/
@[expose] def builtZero {I : Type u} {H : Type v} [Zero I] [Zero H] : BuiltExtCarrier I H :=
  ⟨0, 0⟩

/-- Definitional equality for `builtZero`. -/
theorem builtZero_def {I : Type u} {H : Type v} [Zero I] [Zero H] :
    (builtZero : BuiltExtCarrier I H) = ⟨0, 0⟩ := rfl

/-- First coordinate of `builtZero`. -/
@[simp, grind =]
theorem builtZero_fst {I : Type u} {H : Type v} [Zero I] [Zero H] :
    (builtZero : BuiltExtCarrier I H).fst = 0 := rfl

/-- Second coordinate of `builtZero`. -/
@[simp, grind =]
theorem builtZero_snd {I : Type u} {H : Type v} [Zero I] [Zero H] :
    (builtZero : BuiltExtCarrier I H).snd = 0 := rfl

/-- Twisted addition $(y, h) +_\beta (z, l) = (y + z + \beta(h, l), h + l)$ on
`BuiltExtCarrier I H`. -/
@[expose] def builtAdd {I : Type u} {H : Type v} [Add I] [Add H] (β : H → H → I)
    (p q : BuiltExtCarrier I H) : BuiltExtCarrier I H :=
  ⟨p.fst + q.fst + β p.snd q.snd, p.snd + q.snd⟩

/-- Definitional equality for `builtAdd`. -/
theorem builtAdd_def {I : Type u} {H : Type v} [Add I] [Add H] (β : H → H → I) :
    builtAdd β = fun p q : BuiltExtCarrier I H ↦ ⟨p.fst + q.fst + β p.snd q.snd, p.snd + q.snd⟩ :=
  rfl

/-- Evaluation of `builtAdd`. -/
@[simp, grind =]
theorem builtAdd_apply {I : Type u} {H : Type v} [Add I] [Add H] (β : H → H → I)
    (p q : BuiltExtCarrier I H) :
    builtAdd β p q = ⟨p.fst + q.fst + β p.snd q.snd, p.snd + q.snd⟩ := rfl

/-- Twisted negation $-(y, h) = (-y - \beta(h, -h), -h)$ for `builtAdd β`. -/
@[expose] def builtNeg {I : Type u} {H : Type v} [AddGroup I] [Neg H] (β : H → H → I)
    (p : BuiltExtCarrier I H) : BuiltExtCarrier I H :=
  ⟨-p.fst - β p.snd (-p.snd), -p.snd⟩

/-- Definitional equality for `builtNeg`. -/
theorem builtNeg_def {I : Type u} {H : Type v} [AddGroup I] [Neg H] (β : H → H → I) :
    builtNeg β = fun p : BuiltExtCarrier I H ↦ ⟨-p.fst - β p.snd (-p.snd), -p.snd⟩ := rfl

/-- Evaluation of `builtNeg`. -/
@[simp, grind =]
theorem builtNeg_apply {I : Type u} {H : Type v} [AddGroup I] [Neg H] (β : H → H → I)
    (p : BuiltExtCarrier I H) :
    builtNeg β p = ⟨-p.fst - β p.snd (-p.snd), -p.snd⟩ := rfl

/-- Twisted cycle-set product
$(y, h) \cdot (z, l) = (h \blackdiamond z + f(h, l) + (h \blackdiamond y) \Yleft (h \cdot l),
h \cdot l)$ on `BuiltExtCarrier I H`. -/
@[expose] def builtLcdot {I : Type u} {H : Type v} [Add I] [LinearCycleSet H]
    (actH : H → I → I) (actI : I → H → I) (f : H → H → I)
    (p q : BuiltExtCarrier I H) : BuiltExtCarrier I H :=
  ⟨actH p.snd q.fst + f p.snd q.snd +
      actI (actH p.snd p.fst) (LinearCycleSet.lcdot p.snd q.snd),
    LinearCycleSet.lcdot p.snd q.snd⟩

/-- Definitional equality for `builtLcdot`. -/
theorem builtLcdot_def {I : Type u} {H : Type v} [Add I] [LinearCycleSet H]
    (actH : H → I → I) (actI : I → H → I) (f : H → H → I) :
    builtLcdot actH actI f = fun p q : BuiltExtCarrier I H ↦
      ⟨actH p.snd q.fst + f p.snd q.snd +
          actI (actH p.snd p.fst) (LinearCycleSet.lcdot p.snd q.snd),
        LinearCycleSet.lcdot p.snd q.snd⟩ := rfl

/-- Evaluation of `builtLcdot`. -/
@[simp, grind =]
theorem builtLcdot_apply {I : Type u} {H : Type v} [Add I] [LinearCycleSet H]
    (actH : H → I → I) (actI : I → H → I) (f : H → H → I)
    (p q : BuiltExtCarrier I H) :
    builtLcdot actH actI f p q =
      ⟨actH p.snd q.fst + f p.snd q.snd +
          actI (actH p.snd p.fst) (LinearCycleSet.lcdot p.snd q.snd),
        LinearCycleSet.lcdot p.snd q.snd⟩ := rfl

/-- Auxiliary operation $y^h \coloneqq y - y \Yleft h$. -/
@[expose] def expRight {I : Type u} {H : Type v} [Sub I]
    (actI : I → H → I) (y : I) (h : H) : I :=
  y - actI y h

/-- Definitional equality for `expRight`. -/
theorem expRight_def {I : Type u} {H : Type v} [Sub I] (actI : I → H → I) :
    expRight actI = fun y h ↦ y - actI y h := rfl

/-- Evaluation of `expRight`. -/
@[simp, grind =]
theorem expRight_apply {I : Type u} {H : Type v} [Sub I]
    (actI : I → H → I) (y : I) (h : H) :
    expRight actI y h = y - actI y h := rfl

/-- Auxiliary right-triangle operation $y \triangleleft h \coloneqq h \blackdiamond (y - y \Yleft h)
= h \blackdiamond y^h$. -/
@[expose] def triangleRight {I : Type u} {H : Type v} [Sub I]
    (actH : H → I → I) (actI : I → H → I) (y : I) (h : H) : I :=
  actH h (y - actI y h)

/-- Definitional equality for `triangleRight`. -/
theorem triangleRight_def {I : Type u} {H : Type v} [Sub I]
    (actH : H → I → I) (actI : I → H → I) :
    triangleRight actH actI = fun y h ↦ actH h (y - actI y h) := rfl

/-- Evaluation of `triangleRight`. -/
@[simp, grind =]
theorem triangleRight_apply {I : Type u} {H : Type v} [Sub I]
    (actH : H → I → I) (actI : I → H → I) (y : I) (h : H) :
    triangleRight actH actI y h = actH h (y - actI y h) := rfl

/-- `triangleRight` expressed in terms of `expRight`: $y \triangleleft h = h \blackdiamond y^h$. -/
theorem triangleRight_eq_actH_expRight {I : Type u} {H : Type v} [Sub I]
    (actH : H → I → I) (actI : I → H → I) (y : I) (h : H) :
    triangleRight actH actI y h = actH h (expRight actI y h) := rfl

/-- Compatibility conditions for an **admissible action pair**
$(\blackdiamond : H \to I \to I,\; \Yleft : I \to H \to I)$ of a linear cycle set $H$ on an
abelian group $I$ endowed with the trivial linear cycle set structure. -/
structure IsAdmissibleAction {I : Type u} {H : Type v} [AddCommGroup I] [LinearCycleSet H]
    (actH : H → I → I) (actI : I → H → I) : Prop where
  /-- Action of $0 \in H$ on $I$ is the identity: $0 \blackdiamond y = y$. -/
  zero_actH : ∀ y : I, actH 0 y = y
  /-- Each $h \blackdiamond {-}$ is additive. -/
  actH_add : ∀ h : H, ∀ y z : I, actH h (y + z) = actH h y + actH h z
  /-- Each $h \blackdiamond {-}$ is bijective on $I$. -/
  bijective_actH : ∀ h : H, Function.Bijective (actH h)
  /-- Cycle-action law $(h_1 + h_2) \blackdiamond z = (h_1 \cdot h_2) \blackdiamond
  (h_1 \blackdiamond z)$. -/
  add_actH : ∀ h₁ h₂ : H, ∀ z : I,
    actH (h₁ + h₂) z = actH (LinearCycleSet.lcdot h₁ h₂) (actH h₁ z)
  /-- Normalization $y \Yleft 0 = 0$. -/
  actI_zero_right : ∀ y : I, actI y 0 = 0
  /-- Normalization $0 \Yleft h = 0$. -/
  zero_actI : ∀ h : H, actI 0 h = 0
  /-- Left additivity of $\Yleft$. -/
  add_actI : ∀ y₁ y₂ : I, ∀ h : H, actI (y₁ + y₂) h = actI y₁ h + actI y₂ h
  /-- Right additivity of $\Yleft$. -/
  actI_add : ∀ y : I, ∀ l₁ l₂ : H, actI y (l₁ + l₂) = actI y l₁ + actI y l₂
  /-- Intertwining compatibility $(m \blackdiamond w) \Yleft (m \cdot n) =
  m \blackdiamond (w \Yleft n) + (m \blackdiamond (w \Yleft m)) \Yleft (m \cdot n)$. -/
  actI_lcdot : ∀ m n : H, ∀ w : I,
    actI (actH m w) (LinearCycleSet.lcdot m n) =
      actH m (actI w n) + actI (actH m (actI w m)) (LinearCycleSet.lcdot m n)

namespace IsAdmissibleAction

variable {I : Type u} {H : Type v} [AddCommGroup I] [LinearCycleSet H]
  {actH : H → I → I} {actI : I → H → I}

/-- Every admissible left action fixes $0 \in I$: $h \blackdiamond 0 = 0$. -/
theorem actH_zero (hAct : IsAdmissibleAction actH actI) (h : H) : actH h 0 = 0 :=
  (AddMonoidHom.mk' (actH h) (hAct.actH_add h)).map_zero

/-- Every admissible left action commutes with negation. -/
theorem actH_neg (hAct : IsAdmissibleAction actH actI) (h : H) (y : I) :
    actH h (-y) = -actH h y :=
  (AddMonoidHom.mk' (actH h) (hAct.actH_add h)).map_neg y

/-- Every admissible left action distributes over subtraction. -/
theorem actH_sub (hAct : IsAdmissibleAction actH actI) (h : H) (y z : I) :
    actH h (y - z) = actH h y - actH h z :=
  (AddMonoidHom.mk' (actH h) (hAct.actH_add h)).map_sub y z

/-- Left negation law for $\Yleft$: $(-y) \Yleft h = -(y \Yleft h)$. -/
theorem neg_actI (hAct : IsAdmissibleAction actH actI) (y : I) (h : H) :
    actI (-y) h = -actI y h :=
  (AddMonoidHom.mk' (fun x ↦ actI x h) (fun x₁ x₂ ↦ hAct.add_actI x₁ x₂ h)).map_neg y

/-- Left subtraction law for $\Yleft$: $(y_1 - y_2) \Yleft h = y_1 \Yleft h - y_2 \Yleft h$. -/
theorem sub_actI (hAct : IsAdmissibleAction actH actI) (y₁ y₂ : I) (h : H) :
    actI (y₁ - y₂) h = actI y₁ h - actI y₂ h :=
  (AddMonoidHom.mk' (fun x ↦ actI x h) (fun x₁ x₂ ↦ hAct.add_actI x₁ x₂ h)).map_sub y₁ y₂

/-- Right negation law for $\Yleft$: $y \Yleft (-h) = -(y \Yleft h)$. -/
theorem actI_neg (hAct : IsAdmissibleAction actH actI) (y : I) (h : H) :
    actI y (-h) = -actI y h :=
  (AddMonoidHom.mk' (actI y) (hAct.actI_add y)).map_neg h

/-- Right subtraction law for $\Yleft$: $y \Yleft (l_1 - l_2) = y \Yleft l_1 - y \Yleft l_2$. -/
theorem actI_sub (hAct : IsAdmissibleAction actH actI) (y : I) (l₁ l₂ : H) :
    actI y (l₁ - l₂) = actI y l₁ - actI y l₂ :=
  (AddMonoidHom.mk' (actI y) (hAct.actI_add y)).map_sub l₁ l₂

/-- Reformulation of `actI_lcdot` via `triangleRight`:
$(y \triangleleft m) \Yleft (m \cdot n) = m \blackdiamond (y \Yleft n)$. -/
theorem actI_triangleRight_lcdot (hAct : IsAdmissibleAction actH actI)
    (m n : H) (y : I) :
    actI (triangleRight actH actI y m) (LinearCycleSet.lcdot m n) = actH m (actI y n) := by
  rw [triangleRight_apply, hAct.actH_sub, hAct.sub_actI, hAct.actI_lcdot]
  abel

end IsAdmissibleAction

/-- Trivial action pair $h \blackdiamond y = y$, $y \Yleft h = 0$ is admissible for any abelian
group $I$ and linear cycle set $H$. -/
theorem IsAdmissibleAction.trivial (I : Type u) (H : Type v) [AddCommGroup I] [LinearCycleSet H] :
    IsAdmissibleAction (fun (_ : H) (y : I) ↦ y) (fun (_ : I) (_ : H) ↦ (0 : I)) where
  zero_actH _ := rfl
  actH_add _ _ _ := rfl
  bijective_actH _ := Function.bijective_id
  add_actH _ _ _ := rfl
  actI_zero_right _ := rfl
  zero_actI _ := rfl
  add_actI _ _ _ := (add_zero 0).symm
  actI_add _ _ _ := (add_zero 0).symm
  actI_lcdot _ _ _ := (add_zero 0).symm

/-- Factor-system (normalized $2$-cocycle) conditions on $(\beta, f : H \to H \to I)$ relative to
actions $(\blackdiamond, \Yleft)$. -/
structure IsFactorSystem {I : Type u} {H : Type v} [AddCommGroup I] [LinearCycleSet H]
    (actH : H → I → I) (actI : I → H → I) (β f : H → H → I) : Prop where
  /-- Right normalization $\beta(h, 0) = 0$. -/
  β_zero_right : ∀ h : H, β h 0 = 0
  /-- Left normalization $\beta(0, l) = 0$. -/
  zero_β : ∀ l : H, β 0 l = 0
  /-- Right normalization $f(h, 0) = 0$. -/
  f_zero_right : ∀ h : H, f h 0 = 0
  /-- Left normalization $f(0, l) = 0$. -/
  zero_f : ∀ l : H, f 0 l = 0
  /-- Symmetry $\beta(h, l) = \beta(l, h)$. -/
  β_comm : ∀ h l : H, β h l = β l h
  /-- Abelian $2$-cocycle identity
  $\beta(h, l) + \beta(h + l, m) = \beta(l, m) + \beta(h, l + m)$. -/
  β_assoc : ∀ h l m : H, β h l + β (h + l) m = β l m + β h (l + m)
  /-- Left-distributivity compatibility
  $h \blackdiamond \beta(l_1, l_2) + f(h, l_1 + l_2) =
  f(h, l_1) + f(h, l_2) + \beta(h \cdot l_1, h \cdot l_2)$. -/
  lcdot_add_compat : ∀ h l₁ l₂ : H,
    actH h (β l₁ l₂) + f h (l₁ + l₂) =
      f h l₁ + f h l₂ + β (LinearCycleSet.lcdot h l₁) (LinearCycleSet.lcdot h l₂)
  /-- Right-addition compatibility
  $f(h_1 + h_2, l) + ((h_1 + h_2) \blackdiamond \beta(h_1, h_2)) \Yleft ((h_1 + h_2) \cdot l) =
  (h_1 \cdot h_2) \blackdiamond f(h_1, l) + f(h_1 \cdot h_2, h_1 \cdot l) +
  ((h_1 \cdot h_2) \blackdiamond f(h_1, h_2)) \Yleft ((h_1 + h_2) \cdot l)$. -/
  add_lcdot_compat : ∀ h₁ h₂ l : H,
    f (h₁ + h₂) l + actI (actH (h₁ + h₂) (β h₁ h₂)) (LinearCycleSet.lcdot (h₁ + h₂) l) =
      actH (LinearCycleSet.lcdot h₁ h₂) (f h₁ l) +
        f (LinearCycleSet.lcdot h₁ h₂) (LinearCycleSet.lcdot h₁ l) +
        actI (actH (LinearCycleSet.lcdot h₁ h₂) (f h₁ h₂)) (LinearCycleSet.lcdot (h₁ + h₂) l)

/-- The zero pair $(0, 0)$ is a factor system for any admissible action pair. -/
theorem IsAdmissibleAction.zero_isFactorSystem {I : Type u} {H : Type v}
    [AddCommGroup I] [LinearCycleSet H] {actH : H → I → I} {actI : I → H → I}
    (hAct : IsAdmissibleAction actH actI) :
    IsFactorSystem actH actI 0 0 where
  β_zero_right _ := rfl
  zero_β _ := rfl
  f_zero_right _ := rfl
  zero_f _ := rfl
  β_comm _ _ := rfl
  β_assoc _ _ _ := rfl
  lcdot_add_compat h _ _ := by simp [hAct.actH_zero]
  add_lcdot_compat _ _ _ := by simp [hAct.actH_zero, hAct.zero_actI]

section BuiltExtension

variable {I : Type u} {H : Type v} [AddCommGroup I] [LinearCycleSet H]

/-- `AddCommGroup` structure on `BuiltExtCarrier I H` defined by a factor system `hFS`. -/
@[instance_reducible, expose] def builtAddCommGroup
    {actH : H → I → I} {actI : I → H → I} {β f : H → H → I}
    (hFS : IsFactorSystem actH actI β f) : AddCommGroup (BuiltExtCarrier I H) where
  zero := builtZero
  add := builtAdd β
  neg := builtNeg β
  sub p q := builtAdd β p (builtNeg β q)
  nsmul := @nsmulRec (BuiltExtCarrier I H) ⟨builtZero⟩ ⟨builtAdd β⟩
  zsmul := @zsmulRec (BuiltExtCarrier I H) ⟨builtZero⟩ ⟨builtAdd β⟩ ⟨builtNeg β⟩
    (@nsmulRec (BuiltExtCarrier I H) ⟨builtZero⟩ ⟨builtAdd β⟩)
  add_assoc p q r := BuiltExtCarrier.ext
    (by change p.fst + q.fst + β p.snd q.snd + r.fst + β (p.snd + q.snd) r.snd =
          p.fst + (q.fst + r.fst + β q.snd r.snd) + β p.snd (q.snd + r.snd)
        exact eq_of_sub_eq (hFS.β_assoc p.snd q.snd r.snd) (by abel))
    (add_assoc p.snd q.snd r.snd)
  zero_add p := BuiltExtCarrier.ext
    (by change (0 : I) + p.fst + β 0 p.snd = p.fst; rw [zero_add, hFS.zero_β, add_zero])
    (zero_add p.snd)
  add_zero p := BuiltExtCarrier.ext
    (by change p.fst + 0 + β p.snd 0 = p.fst; rw [add_zero, hFS.β_zero_right, add_zero])
    (add_zero p.snd)
  neg_add_cancel p := BuiltExtCarrier.ext
    (by change -p.fst - β p.snd (-p.snd) + p.fst + β (-p.snd) p.snd = 0
        rw [hFS.β_comm (-p.snd) p.snd]; abel)
    (neg_add_cancel p.snd)
  sub_eq_add_neg _ _ := rfl
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_comm p q := BuiltExtCarrier.ext
    (by change p.fst + q.fst + β p.snd q.snd = q.fst + p.fst + β q.snd p.snd
        rw [hFS.β_comm p.snd q.snd]; abel)
    (add_comm p.snd q.snd)

/-- `LinearCycleSet` structure on $I \times_{\beta, f}^{\blackdiamond, \Yleft} H$ constructed from
an admissible action pair `hAct` and a factor system `hFS`. -/
@[instance_reducible, expose] def builtLinearCycleSet
    {actH : H → I → I} {actI : I → H → I} {β f : H → H → I}
    (hAct : IsAdmissibleAction actH actI) (hFS : IsFactorSystem actH actI β f) :
    LinearCycleSet (BuiltExtCarrier I H) where
  toAddCommGroup := builtAddCommGroup hFS
  lcdot := builtLcdot actH actI f
  bijective_lcdot p := by
    refine ⟨fun q₁ q₂ hq ↦ ?_, fun r ↦ ?_⟩
    · have hsnd : q₁.snd = q₂.snd :=
        (LinearCycleSet.bijective_lcdot p.snd).injective (congrArg BuiltExtCarrier.snd hq)
      have hfst_eq := congrArg BuiltExtCarrier.fst hq
      simp only [builtLcdot_apply, hsnd] at hfst_eq
      have hact : actH p.snd q₁.fst = actH p.snd q₂.fst :=
        add_right_cancel (b := f p.snd q₂.snd +
          actI (actH p.snd p.fst) (LinearCycleSet.lcdot p.snd q₂.snd))
          (by simpa [add_assoc] using hfst_eq)
      exact BuiltExtCarrier.ext ((hAct.bijective_actH p.snd).injective hact) hsnd
    · obtain ⟨l, hl⟩ := (LinearCycleSet.bijective_lcdot p.snd).surjective r.snd
      obtain ⟨z, hz⟩ := (hAct.bijective_actH p.snd).surjective
        (r.fst - (f p.snd l + actI (actH p.snd p.fst) r.snd))
      exact ⟨⟨z, l⟩, BuiltExtCarrier.ext (by simp only [builtLcdot_apply, hl, hz]; abel) hl⟩
  lcdot_add p q₁ q₂ := BuiltExtCarrier.ext
    (by change (builtLcdot actH actI f p (builtAdd β q₁ q₂)).fst =
          (builtAdd β (builtLcdot actH actI f p q₁) (builtLcdot actH actI f p q₂)).fst
        simp only [builtLcdot_apply, builtAdd_apply, LinearCycleSet.lcdot_add,
          hAct.actH_add, hAct.actI_add]
        refine eq_of_sub_eq (hFS.lcdot_add_compat p.snd q₁.snd q₂.snd) ?_
        abel)
    (LinearCycleSet.lcdot_add p.snd q₁.snd q₂.snd)
  add_lcdot p₁ p₂ q := BuiltExtCarrier.ext
    (by change (builtLcdot actH actI f (builtAdd β p₁ p₂) q).fst =
          (builtLcdot actH actI f (builtLcdot actH actI f p₁ p₂)
            (builtLcdot actH actI f p₁ q)).fst
        simp only [builtLcdot_apply, builtAdd_apply]
        set m := LinearCycleSet.lcdot p₁.snd p₂.snd
        set n := LinearCycleSet.lcdot p₁.snd q.snd
        have hmn : LinearCycleSet.lcdot (p₁.snd + p₂.snd) q.snd = LinearCycleSet.lcdot m n :=
          LinearCycleSet.add_lcdot p₁.snd p₂.snd q.snd
        rw [hmn, hAct.actH_add, hAct.actH_add, hAct.add_actI, hAct.add_actI,
          hAct.add_actH p₁.snd p₂.snd q.fst, hAct.add_actH p₁.snd p₂.snd p₁.fst,
          hAct.add_actH p₁.snd p₂.snd p₂.fst,
          hAct.actI_lcdot m n (actH p₁.snd p₁.fst)]
        have hcompat := hFS.add_lcdot_compat p₁.snd p₂.snd q.snd
        rw [hmn] at hcompat
        simp only [hAct.actH_add, hAct.add_actI]
        refine eq_of_sub_eq hcompat ?_
        abel)
    (LinearCycleSet.add_lcdot p₁.snd p₂.snd q.snd)

/-- Canonical inclusion $\iota(y) = (y, 0)$ into `BuiltExtCarrier I H`. -/
@[expose] def builtIota {actH : H → I → I} {actI : I → H → I} {β f : H → H → I}
    (hAct : IsAdmissibleAction actH actI) (hFS : IsFactorSystem actH actI β f) :
    @LinearCycleSetHom (TrivialLinearCycleSet I) (BuiltExtCarrier I H)
      inferInstance (builtLinearCycleSet hAct hFS) :=
  @LinearCycleSetHom.mk (TrivialLinearCycleSet I) (BuiltExtCarrier I H)
    inferInstance (builtLinearCycleSet hAct hFS)
    (@AddMonoidHom.mk (TrivialLinearCycleSet I) (BuiltExtCarrier I H)
      inferInstance (builtAddCommGroup hFS).toAddZero
      (@ZeroHom.mk (TrivialLinearCycleSet I) (BuiltExtCarrier I H)
        inferInstance ⟨builtZero⟩ (fun y ↦ ⟨y.toAdd, 0⟩) rfl)
      (fun y z ↦ BuiltExtCarrier.ext
        (by change y.toAdd + z.toAdd = y.toAdd + z.toAdd + β 0 0; rw [hFS.zero_β 0, add_zero])
        (zero_add (0 : H)).symm))
    (fun y z ↦ BuiltExtCarrier.ext
      (by change z.toAdd =
            actH 0 z.toAdd + f 0 0 + actI (actH 0 y.toAdd) (LinearCycleSet.lcdot (0 : H) 0)
          rw [hAct.zero_actH, hFS.zero_f 0, LinearCycleSet.lcdot_zero, hAct.actI_zero_right,
            add_zero, add_zero])
      (LinearCycleSet.lcdot_zero (0 : H)).symm)

/-- Canonical projection $\pi(y, h) = h$ from `BuiltExtCarrier I H` onto $H$. -/
@[expose] def builtPi {actH : H → I → I} {actI : I → H → I} {β f : H → H → I}
    (hAct : IsAdmissibleAction actH actI) (hFS : IsFactorSystem actH actI β f) :
    @LinearCycleSetHom (BuiltExtCarrier I H) H
      (builtLinearCycleSet hAct hFS) inferInstance :=
  @LinearCycleSetHom.mk (BuiltExtCarrier I H) H
    (builtLinearCycleSet hAct hFS) inferInstance
    (@AddMonoidHom.mk (BuiltExtCarrier I H) H
      (builtAddCommGroup hFS).toAddZero inferInstance
      (@ZeroHom.mk (BuiltExtCarrier I H) H ⟨builtZero⟩ inferInstance BuiltExtCarrier.snd rfl)
      (fun _ _ ↦ rfl))
    (fun _ _ ↦ rfl)

/-- The built extension $(\iota, I \times_{\beta, f}^{\blackdiamond, \Yleft} H, \pi)$ associated to
an admissible action pair `hAct` and factor system `hFS`. -/
@[expose] def builtExtension {actH : H → I → I} {actI : I → H → I} {β f : H → H → I}
    (hAct : IsAdmissibleAction actH actI) (hFS : IsFactorSystem actH actI β f) :
    Extension (TrivialLinearCycleSet I) H where
  B := BuiltExtCarrier I H
  instB := builtLinearCycleSet hAct hFS
  ι := builtIota hAct hFS
  π := builtPi hAct hFS
  injective_ι y₁ y₂ hy := TrivialLinearCycleSet.ext (congrArg BuiltExtCarrier.fst hy)
  surjective_π h := ⟨⟨0, h⟩, rfl⟩
  exact b := by
    let _ : LinearCycleSet (BuiltExtCarrier I H) := builtLinearCycleSet hAct hFS
    rw [LinearCycleSetHom.mem_range, LinearCycleSetHom.mem_ker]
    exact ⟨by rintro ⟨y, rfl⟩; rfl,
      fun hb ↦ ⟨TrivialLinearCycleSet.ofAdd b.fst, BuiltExtCarrier.ext rfl hb.symm⟩⟩

/-- Canonical normalized section $w_h = (0, h)$ of `builtExtension hAct hFS`. -/
@[expose] def builtSection (h : H) : BuiltExtCarrier I H :=
  ⟨0, h⟩

omit [LinearCycleSet H] in
/-- Definitional equality for `builtSection`. -/
theorem builtSection_def : (builtSection : H → BuiltExtCarrier I H) = fun h ↦ ⟨0, h⟩ := rfl

omit [LinearCycleSet H] in
/-- Evaluation of `builtSection`. -/
@[simp, grind =]
theorem builtSection_apply (h : H) : (builtSection h : BuiltExtCarrier I H) = ⟨0, h⟩ := rfl

/-- `builtSection` is a normalized section of `builtExtension hAct hFS`. -/
theorem isNormalizedSection_builtSection {actH : H → I → I} {actI : I → H → I}
    {β f : H → H → I} (hAct : IsAdmissibleAction actH actI)
    (hFS : IsFactorSystem actH actI β f) :
    (builtExtension hAct hFS).IsNormalizedSection builtSection :=
  ⟨fun _ ↦ rfl, rfl⟩

/-- `builtExtension hAct hFS` induces the actions `(liftActH actH, liftActI actI)`. -/
theorem builtExtension_hasInducedActions {actH : H → I → I} {actI : I → H → I}
    {β f : H → H → I} (hAct : IsAdmissibleAction actH actI)
    (hFS : IsFactorSystem actH actI β f) :
    (builtExtension hAct hFS).HasInducedActions (liftActH actH) (liftActI actI) := by
  rw [(builtExtension hAct hFS).hasInducedActions_iff_exists_of_isTrivial
    TrivialLinearCycleSet.isTrivial]
  refine ⟨builtSection, isNormalizedSection_builtSection hAct hFS, fun h y ↦ ?_, fun y h ↦ ?_⟩
  · exact BuiltExtCarrier.ext (by
      change actH h y.toAdd + f h 0 + actI (actH h 0) (LinearCycleSet.lcdot h 0) = actH h y.toAdd
      rw [hFS.f_zero_right, LinearCycleSet.lcdot_zero, hAct.actI_zero_right, add_zero, add_zero])
      (LinearCycleSet.lcdot_zero h)
  · exact BuiltExtCarrier.ext (by
      change (builtAdd β (builtLcdot actH actI f ⟨y.toAdd, 0⟩ ⟨0, h⟩)
          (builtNeg β ⟨0, h⟩)).fst = actI y.toAdd h
      simp only [builtAdd_apply, builtLcdot_apply, builtNeg_apply, hAct.actH_zero,
        hFS.zero_f, hAct.zero_actH, LinearCycleSet.zero_lcdot, zero_add]
      rw [hFS.β_comm h (-h)]
      abel)
      (by change LinearCycleSet.lcdot (0 : H) h + -h = 0; rw [LinearCycleSet.zero_lcdot]; simp)

end BuiltExtension

end Papers.arxiv_2606_05520
