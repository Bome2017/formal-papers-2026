module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, Trí Minh Lê,
   "A note on absolutely minimal extensions in finite metric spaces", arXiv:2601.09840,
   https://arxiv.org/abs/2601.09840. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09840.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Remarks and Counterexamples for Discrete Minimal and Absolutely Minimal Extensions

This module formalizes Remarks 2.2, 2.3, 2.4, and 2.5 of Alberto Domínguez Corella and Trí Minh Lê,
*"A note on absolutely minimal extensions in finite metric spaces"*
(`CL_2026_Discrete_AMLE.tex`, arXiv:2601.09840v1):

1. **Remark 2.2 (`FourNodeSpace`, `fourNodeBadBetween`)**: While convex combinations of the
   McShane and Whitney extensions are minimal Lipschitz extensions, not every function lying
   pointwise between `mcShaneExt f` and `whitneyExt f` is a minimal Lipschitz extension. On
   `{0, 1, 3, 4} ⊂ ℝ` with `A = {0, 1}` and `f(0) = 0, f(1) = 1`, the function `(0, 1, -1, 4)`
   lies between `mcShaneExt f = (0, 1, -1, -2)` and `whitneyExt f = (0, 1, 3, 4)` yet has
   Lipschitz constant `5 > 1 = lipschitzSeminorm f`.
2. **Remark 2.3 (`nonUniqueAMLEFamily`)**: On the same four-point metric space, every function
   `h_t = (0, 1, t, t)` with `t ∈ [-1, 3]` is an AMLE of `f` relative to `𝒫 Aᶜ`, showing that
   discrete relative AMLEs need not be unique.
3. **Remark 2.4 (`IsDiscreteInfHarmonic`, `IsCompleteGraphInfHarmonic`,
   `completeGraphInfHarmonicExt`)**: Solutions of the discrete infinity Laplace equation on the
   complete graph with self-loops need not be minimal Lipschitz extensions, as witnessed on the
   four-point space with `A = {x₁, x₃}` and `f(x₁) = 0, f(x₃) = 1`.
4. **Remark 2.5 (`NonEuclideanFivePointSpace`)**: A five-point metric space that does not
   embed isometrically into any real inner product space and admits a two-point boundary datum
   with no AMLE relative to `𝒫 Aᶜ`.

## Main declarations

* `FourNodeSpace`, `fourNodeCoord`, `fourNodeBadBetween`,
  `fourNodeBadBetween_mem_mcShane_whitney`, `not_isMinimalLipschitzExt_fourNodeBadBetween`.
* `nonUniqueAMLEFamily`, `isMinimalLipschitzExt_nonUniqueAMLEFamily`,
  `isRelativeAMLE_nonUniqueAMLEFamily`, `nonUniqueAMLEFamily_ne`.
* `IsDiscreteInfHarmonic`, `IsCompleteGraphInfHarmonic`, `completeGraphInfHarmonicExt`,
  `isCompleteGraphInfHarmonic_completeGraphInfHarmonicExt`,
  `isDiscreteInfHarmonic_top_completeGraphInfHarmonicExt`,
  `not_isMinimalLipschitzExt_fourNodeInfHarmonic`.
* `NonEuclideanFivePointSpace`, `nonEuclideanFivePointDistMatrix`,
  `not_exists_isometry_nonEuclideanFivePoint`, `not_exists_isRelativeAMLE_nonEuclideanFivePoint`.

## Source correspondence

* Remark 2.2: `FourNodeSpace`, `fourNodeBadBetween`, `fourNodeBadBetween_mem_mcShane_whitney`,
  `not_isMinimalLipschitzExt_fourNodeBadBetween`.
* Remark 2.3 (, Figure `\ref{fig:example-graph}`): `nonUniqueAMLEFamily`,
  `isMinimalLipschitzExt_nonUniqueAMLEFamily`, `isRelativeAMLE_nonUniqueAMLEFamily`,
  `nonUniqueAMLEFamily_ne`.
* Remark 2.4: `IsDiscreteInfHarmonic`, `IsCompleteGraphInfHarmonic`,
  `completeGraphInfHarmonicExt`, `isCompleteGraphInfHarmonic_completeGraphInfHarmonicExt`,
  `isDiscreteInfHarmonic_top_completeGraphInfHarmonicExt`,
  `not_isMinimalLipschitzExt_fourNodeInfHarmonic`.
* Remark 2.5 (, Table `\ref{tab:metric-example}`): `NonEuclideanFivePointSpace`,
  `not_exists_isometry_nonEuclideanFivePoint`, `not_exists_isRelativeAMLE_nonEuclideanFivePoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_09840

open Set Metric InnerProductSpace

section FourNodeSpaceSetup

/-- The four-point metric space `{x₁, x₂, x₃, x₄}` realized as `{0, 1, 3, 4} ⊂ ℝ`, whose
pairwise distances match both `{0, 1, 3, 4} ⊂ ℝ` and the weighted graph with `d(x₁, x₂) = 1`,
`d(x₂, x₃) = 2`, `d(x₃, x₄) = 1`, `d(x₁, x₃) = 3`, `d(x₂, x₄) = 3`, and `d(x₁, x₄) = 4`. -/
@[ext]
structure FourNodeSpace where
  /-- Underlying index in `Fin 4`. -/
  val : Fin 4
deriving DecidableEq

/-- Canonical isometric embedding of `FourNodeSpace` onto `{0, 1, 3, 4} ⊂ ℝ`. -/
@[expose] def fourNodeCoord : FourNodeSpace → ℝ
  | ⟨0⟩ => 0 | ⟨1⟩ => 1 | ⟨2⟩ => 3 | ⟨3⟩ => 4

lemma fourNodeCoord_def :
    fourNodeCoord = fun x : FourNodeSpace ↦ match x.val with
      | 0 => (0 : ℝ) | 1 => 1 | 2 => 3 | 3 => 4 := by
  ext ⟨i⟩; fin_cases i <;> rfl

/-- `fourNodeCoord` is injective. -/
theorem fourNodeCoord_injective : Function.Injective fourNodeCoord := by
  intro ⟨i⟩ ⟨j⟩ h
  fin_cases i <;> fin_cases j <;> simp [fourNodeCoord] at h ⊢

noncomputable instance : MetricSpace FourNodeSpace :=
  MetricSpace.induced fourNodeCoord fourNodeCoord_injective inferInstance

instance : Finite FourNodeSpace :=
  Finite.of_equiv (Fin 4) ⟨FourNodeSpace.mk, FourNodeSpace.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

namespace FourNodeSpace

/-- First node `x₁` corresponding to coordinate `0`. -/
@[expose] def x₁ : FourNodeSpace := ⟨0⟩
/-- Second node `x₂` corresponding to coordinate `1`. -/
@[expose] def x₂ : FourNodeSpace := ⟨1⟩
/-- Third node `x₃` corresponding to coordinate `3`. -/
@[expose] def x₃ : FourNodeSpace := ⟨2⟩
/-- Fourth node `x₄` corresponding to coordinate `4`. -/
@[expose] def x₄ : FourNodeSpace := ⟨3⟩

lemma dist_eq (x y : FourNodeSpace) : dist x y = |fourNodeCoord x - fourNodeCoord y| :=
  Real.dist_eq (fourNodeCoord x) (fourNodeCoord y)

/-- Exhaustion of `FourNodeSpace` by its four nodes. -/
theorem eq_cases (x : FourNodeSpace) : x = x₁ ∨ x = x₂ ∨ x = x₃ ∨ x = x₄ := by
  rcases x with ⟨i⟩; fin_cases i <;> simp [x₁, x₂, x₃, x₄]

end FourNodeSpace

end FourNodeSpaceSetup

section Remark22And23

/-- Two-point prescribed subset `A₁₂ = {x₁, x₂}` of `FourNodeSpace`. -/
@[expose] def fourNodeA₁₂ : Set FourNodeSpace := {FourNodeSpace.x₁, FourNodeSpace.x₂}
lemma fourNodeA₁₂_def : fourNodeA₁₂ = {FourNodeSpace.x₁, FourNodeSpace.x₂} := rfl
@[simp, grind =] lemma mem_fourNodeA₁₂_iff {x : FourNodeSpace} :
    x ∈ fourNodeA₁₂ ↔ x = FourNodeSpace.x₁ ∨ x = FourNodeSpace.x₂ := Iff.rfl

/-- Boundary function `f₁₂ : A₁₂ → ℝ` with `f₁₂(x₁) = 0` and `f₁₂(x₂) = 1`. -/
@[expose] def fourNodeF₁₂ (x : fourNodeA₁₂) : ℝ := fourNodeCoord x.1
lemma fourNodeF₁₂_def : fourNodeF₁₂ = fun x : fourNodeA₁₂ ↦ fourNodeCoord x.1 := rfl
@[simp, grind =] lemma fourNodeF₁₂_apply (x : fourNodeA₁₂) :
    fourNodeF₁₂ x = fourNodeCoord x.1 := rfl

private lemma fourNodeF₁₂_lipschitzSeminorm : lipschitzSeminorm fourNodeF₁₂ = 1 := by
  rw [lipschitzSeminorm_pair
    (a := ⟨FourNodeSpace.x₁, Or.inl rfl⟩) (b := ⟨FourNodeSpace.x₂, Or.inr rfl⟩)
    (by decide) (by rintro ⟨z, rfl | rfl⟩; exacts [Or.inl rfl, Or.inr rfl]), FourNodeSpace.dist_eq]
  norm_num [fourNodeF₁₂, FourNodeSpace.x₁, FourNodeSpace.x₂, fourNodeCoord]

private lemma range_fourNodeA₁₂ (g : fourNodeA₁₂ → ℝ) :
    Set.range g = {g ⟨FourNodeSpace.x₁, Or.inl rfl⟩, g ⟨FourNodeSpace.x₂, Or.inr rfl⟩} := by
  ext r; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  exact ⟨by rintro ⟨⟨z, rfl | rfl⟩, rfl⟩; exacts [Or.inl rfl, Or.inr rfl],
    by rintro (rfl | rfl); exacts [⟨⟨FourNodeSpace.x₁, Or.inl rfl⟩, rfl⟩,
      ⟨⟨FourNodeSpace.x₂, Or.inr rfl⟩, rfl⟩]⟩

/-- Explicit formula for the McShane extension of `fourNodeF₁₂` on `FourNodeSpace`. -/
theorem mcShaneExt_fourNodeF₁₂_eq (x : FourNodeSpace) :
    mcShaneExt fourNodeF₁₂ x =
      max (-dist FourNodeSpace.x₁ x) (1 - dist FourNodeSpace.x₂ x) := by
  rw [mcShaneExt_apply, range_fourNodeA₁₂, csSup_pair, fourNodeF₁₂_lipschitzSeminorm]
  simp [FourNodeSpace.x₁, FourNodeSpace.x₂, fourNodeCoord]

/-- Explicit formula for the Whitney extension of `fourNodeF₁₂` on `FourNodeSpace`. -/
theorem whitneyExt_fourNodeF₁₂_eq (x : FourNodeSpace) :
    whitneyExt fourNodeF₁₂ x =
      min (dist FourNodeSpace.x₁ x) (1 + dist FourNodeSpace.x₂ x) := by
  rw [whitneyExt_apply, range_fourNodeA₁₂, csInf_pair, fourNodeF₁₂_lipschitzSeminorm]
  simp [FourNodeSpace.x₁, FourNodeSpace.x₂, fourNodeCoord]

/-- Candidate extension `(0, 1, -1, 4)` on `FourNodeSpace` lying pointwise between
`mcShaneExt fourNodeF₁₂` and `whitneyExt fourNodeF₁₂`. -/
@[expose] def fourNodeBadBetween : FourNodeSpace → ℝ
  | ⟨0⟩ => 0 | ⟨1⟩ => 1 | ⟨2⟩ => -1 | ⟨3⟩ => 4

lemma fourNodeBadBetween_def :
    fourNodeBadBetween = fun x : FourNodeSpace ↦ match x.val with
      | 0 => (0 : ℝ) | 1 => 1 | 2 => -1 | 3 => 4 := by
  ext ⟨i⟩; fin_cases i <;> rfl

/-- `fourNodeBadBetween` lies pointwise between the McShane and Whitney extensions of
`fourNodeF₁₂`. -/
theorem fourNodeBadBetween_mem_mcShane_whitney (x : FourNodeSpace) :
    mcShaneExt fourNodeF₁₂ x ≤ fourNodeBadBetween x ∧
      fourNodeBadBetween x ≤ whitneyExt fourNodeF₁₂ x := by
  rw [mcShaneExt_fourNodeF₁₂_eq, whitneyExt_fourNodeF₁₂_eq]
  rcases FourNodeSpace.eq_cases x with rfl | rfl | rfl | rfl <;>
    simp only [FourNodeSpace.dist_eq] <;>
    norm_num [fourNodeBadBetween, fourNodeCoord, FourNodeSpace.x₁, FourNodeSpace.x₂,
      FourNodeSpace.x₃, FourNodeSpace.x₄]

/-- Remark 2.2: although `fourNodeBadBetween` lies between `mcShaneExt fourNodeF₁₂` and
`whitneyExt fourNodeF₁₂`, it is not a minimal Lipschitz extension of `fourNodeF₁₂`. -/
theorem not_isMinimalLipschitzExt_fourNodeBadBetween :
    ¬ IsMinimalLipschitzExt fourNodeF₁₂ fourNodeBadBetween := by
  intro hmin
  have hdist := (isMinimalLipschitzExt_iff_dist_le.mp hmin).2 FourNodeSpace.x₄ FourNodeSpace.x₃
  rw [fourNodeF₁₂_lipschitzSeminorm, FourNodeSpace.dist_eq] at hdist
  norm_num [fourNodeBadBetween, fourNodeCoord, FourNodeSpace.x₃, FourNodeSpace.x₄] at hdist

/-- One-parameter family `h_t = (0, 1, t, t)` on `FourNodeSpace` from Remark 2.3. -/
@[expose] def nonUniqueAMLEFamily (t : ℝ) : FourNodeSpace → ℝ
  | ⟨0⟩ => 0 | ⟨1⟩ => 1 | ⟨2⟩ => t | ⟨3⟩ => t

lemma nonUniqueAMLEFamily_def (t : ℝ) :
    nonUniqueAMLEFamily t = fun x : FourNodeSpace ↦ match x.val with
      | 0 => (0 : ℝ) | 1 => 1 | 2 => t | 3 => t := by
  ext ⟨i⟩; fin_cases i <;> rfl

/-- For every `t ∈ [-1, 3]`, `nonUniqueAMLEFamily t` is a minimal Lipschitz extension of
`fourNodeF₁₂`. -/
theorem isMinimalLipschitzExt_nonUniqueAMLEFamily {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 3) :
    IsMinimalLipschitzExt fourNodeF₁₂ (nonUniqueAMLEFamily t) := by
  rw [isMinimalLipschitzExt_iff_dist_le]
  refine ⟨by ext ⟨z, rfl | rfl⟩ <;> simp [nonUniqueAMLEFamily, fourNodeCoord,
      FourNodeSpace.x₁, FourNodeSpace.x₂], fun x y ↦ ?_⟩
  rw [fourNodeF₁₂_lipschitzSeminorm, one_mul, FourNodeSpace.dist_eq, abs_le]
  rcases FourNodeSpace.eq_cases x with rfl | rfl | rfl | rfl <;>
    rcases FourNodeSpace.eq_cases y with rfl | rfl | rfl | rfl <;>
    simp only [nonUniqueAMLEFamily, fourNodeCoord, FourNodeSpace.x₁, FourNodeSpace.x₂,
      FourNodeSpace.x₃, FourNodeSpace.x₄] <;>
    norm_num <;> constructor <;> linarith [ht.1, ht.2]

/-- Remark 2.3: for every `t ∈ [-1, 3]`, `nonUniqueAMLEFamily t` is an AMLE of `fourNodeF₁₂`
relative to `𝒫 fourNodeA₁₂ᶜ`. -/
theorem isRelativeAMLE_nonUniqueAMLEFamily {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 3) :
    IsRelativeAMLE (𝒫 fourNodeA₁₂ᶜ) fourNodeF₁₂ (nonUniqueAMLEFamily t) := by
  refine ⟨isMinimalLipschitzExt_nonUniqueAMLEFamily ht, fun U hU g _ _ ↦ ?_⟩
  have hconst : U.domRestrict (nonUniqueAMLEFamily t) = fun _ : U ↦ t := by
    ext ⟨z, hzU⟩
    rcases FourNodeSpace.eq_cases z with rfl | rfl | rfl | rfl
    · exact False.elim (hU hzU (Or.inl rfl))
    · exact False.elim (hU hzU (Or.inr rfl))
    · rfl
    · rfl
  rw [hconst, lipschitzSeminorm_const]
  exact lipschitzSeminorm_nonneg _

/-- Non-uniqueness of discrete relative AMLEs (Remark 2.3): `nonUniqueAMLEFamily 0` and
`nonUniqueAMLEFamily 1` are distinct AMLEs of `fourNodeF₁₂` relative to `𝒫 fourNodeA₁₂ᶜ`. -/
theorem nonUniqueAMLEFamily_ne : nonUniqueAMLEFamily 0 ≠ nonUniqueAMLEFamily 1 := fun h ↦ by
  have h3 := congrFun h FourNodeSpace.x₃
  simp [nonUniqueAMLEFamily, FourNodeSpace.x₃] at h3

end Remark22And23

section Remark24

/-- Discrete infinity Laplace equation on a simple graph `G`: `u` agrees with `f` on `A` and
equals the midrange of `u` over neighbors of `x` for every `x ∉ A`. -/
@[expose] def IsDiscreteInfHarmonic {V : Type*} (G : SimpleGraph V) (A : Set V) (f : A → ℝ)
    (u : V → ℝ) : Prop :=
  A.domRestrict u = f ∧
    ∀ x ∉ A, u x = (1 / 2 : ℝ) *
      (sSup {u y | y ∈ G.neighborSet x} + sInf {u y | y ∈ G.neighborSet x})
lemma isDiscreteInfHarmonic_def {V : Type*} (G : SimpleGraph V) (A : Set V) (f : A → ℝ)
    (u : V → ℝ) : IsDiscreteInfHarmonic G A f u = (A.domRestrict u = f ∧
      ∀ x ∉ A, u x = (1 / 2 : ℝ) *
        (sSup {u y | y ∈ G.neighborSet x} + sInf {u y | y ∈ G.neighborSet x})) := rfl
@[simp, grind =] lemma isDiscreteInfHarmonic_iff {V : Type*} {G : SimpleGraph V} {A : Set V}
    {f : A → ℝ} {u : V → ℝ} : IsDiscreteInfHarmonic G A f u ↔ (A.domRestrict u = f ∧
      ∀ x ∉ A, u x = (1 / 2 : ℝ) *
        (sSup {u y | y ∈ G.neighborSet x} + sInf {u y | y ∈ G.neighborSet x})) := Iff.rfl

/-- Discrete infinity Laplace equation on the complete graph with self-loops `E = X × X`:
`u` agrees with `f` on `A` and equals `(1 / 2) * (sSup (Set.range u) + sInf (Set.range u))`
outside `A`. -/
@[expose] def IsCompleteGraphInfHarmonic {X : Type*} (A : Set X) (f : A → ℝ)
    (u : X → ℝ) : Prop :=
  A.domRestrict u = f ∧
    ∀ x ∉ A, u x = (1 / 2 : ℝ) * (sSup (Set.range u) + sInf (Set.range u))
lemma isCompleteGraphInfHarmonic_def {X : Type*} (A : Set X) (f : A → ℝ) (u : X → ℝ) :
    IsCompleteGraphInfHarmonic A f u = (A.domRestrict u = f ∧
      ∀ x ∉ A, u x = (1 / 2 : ℝ) * (sSup (Set.range u) + sInf (Set.range u))) := rfl
@[simp, grind =] lemma isCompleteGraphInfHarmonic_iff {X : Type*} {A : Set X} {f : A → ℝ}
    {u : X → ℝ} : IsCompleteGraphInfHarmonic A f u ↔ (A.domRestrict u = f ∧
      ∀ x ∉ A, u x = (1 / 2 : ℝ) * (sSup (Set.range u) + sInf (Set.range u))) := Iff.rfl

/-- Candidate solution extending `f : A → ℝ` outside `A` by the midrange
`(1 / 2) * (sSup (Set.range f) + sInf (Set.range f))`. -/
@[expose] noncomputable def completeGraphInfHarmonicExt {X : Type*} (A : Set X)
    (f : A → ℝ) (x : X) : ℝ :=
  @dite ℝ (x ∈ A) (Classical.propDecidable _) (fun hx ↦ f ⟨x, hx⟩)
    (fun _ ↦ (1 / 2 : ℝ) * (sSup (Set.range f) + sInf (Set.range f)))
lemma completeGraphInfHarmonicExt_def {X : Type*} (A : Set X) (f : A → ℝ) :
    completeGraphInfHarmonicExt A f = fun x ↦
      @dite ℝ (x ∈ A) (Classical.propDecidable _) (fun hx ↦ f ⟨x, hx⟩)
        (fun _ ↦ (1 / 2 : ℝ) * (sSup (Set.range f) + sInf (Set.range f))) := rfl
@[simp, grind =] lemma completeGraphInfHarmonicExt_apply {X : Type*} (A : Set X)
    (f : A → ℝ) (x : X) : completeGraphInfHarmonicExt A f x =
      @dite ℝ (x ∈ A) (Classical.propDecidable _) (fun hx ↦ f ⟨x, hx⟩)
        (fun _ ↦ (1 / 2 : ℝ) * (sSup (Set.range f) + sInf (Set.range f))) := rfl

theorem completeGraphInfHarmonicExt_apply_of_mem {X : Type*} {A : Set X}
    (f : A → ℝ) {x : X} (hx : x ∈ A) :
    completeGraphInfHarmonicExt A f x = f ⟨x, hx⟩ := by
  simp only [completeGraphInfHarmonicExt_apply, dite_eq_left_of_eq_true (eq_true hx)]

theorem completeGraphInfHarmonicExt_apply_of_notMem {X : Type*} {A : Set X}
    (f : A → ℝ) {x : X} (hx : x ∉ A) :
    completeGraphInfHarmonicExt A f x =
      (1 / 2 : ℝ) * (sSup (Set.range f) + sInf (Set.range f)) := by
  simp only [completeGraphInfHarmonicExt_apply, dite_eq_right_of_eq_false (eq_false hx)]

private lemma completeGraphInfHarmonicExt_mem_Icc {X : Type*} {A : Set X}
    [Finite A] [Nonempty A] (f : A → ℝ) (y : X) :
    sInf (Set.range f) ≤ completeGraphInfHarmonicExt A f y ∧
      completeGraphInfHarmonicExt A f y ≤ sSup (Set.range f) := by
  have hfin : (Set.range f).Finite := Set.finite_range f
  have hle : sInf (Set.range f) ≤ sSup (Set.range f) :=
    csInf_le_csSup (Set.range_nonempty f) hfin.bddBelow hfin.bddAbove
  by_cases hy : y ∈ A
  · rw [completeGraphInfHarmonicExt_apply_of_mem f hy]
    exact ⟨csInf_le hfin.bddBelow ⟨⟨y, hy⟩, rfl⟩, le_csSup hfin.bddAbove ⟨⟨y, hy⟩, rfl⟩⟩
  · rw [completeGraphInfHarmonicExt_apply_of_notMem f hy]; exact ⟨by linarith, by linarith⟩

private lemma sSup_sInf_eq_of_range_subset {A : Type*} [Finite A] [Nonempty A] (f : A → ℝ)
    {S : Set ℝ} (hsub : Set.range f ⊆ S)
    (hbnds : ∀ r ∈ S, sInf (Set.range f) ≤ r ∧ r ≤ sSup (Set.range f)) :
    sSup S = sSup (Set.range f) ∧ sInf S = sInf (Set.range f) := by
  have hfin : (Set.range f).Finite := Set.finite_range f
  have hne : (Set.range f).Nonempty := Set.range_nonempty f
  have hneF : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
  let M : ℝ := hfin.toFinset.max' hneF
  let m : ℝ := hfin.toFinset.min' hneF
  have hM_mem : M ∈ Set.range f := hfin.mem_toFinset.mp (Finset.max'_mem _ _)
  have hm_mem : m ∈ Set.range f := hfin.mem_toFinset.mp (Finset.min'_mem _ _)
  have hSup_f : sSup (Set.range f) = M := le_antisymm
    (csSup_le hne fun r hr ↦ Finset.le_max' _ r (hfin.mem_toFinset.mpr hr))
    (le_csSup hfin.bddAbove hM_mem)
  have hInf_f : sInf (Set.range f) = m := le_antisymm
    (csInf_le hfin.bddBelow hm_mem)
    (le_csInf hne fun r hr ↦ Finset.min'_le _ r (hfin.mem_toFinset.mpr hr))
  refine ⟨le_antisymm (csSup_le (hne.mono hsub) fun r hr ↦ (hbnds r hr).2)
      (le_csSup ⟨sSup (Set.range f), fun r hr ↦ (hbnds r hr).2⟩ (hsub (hSup_f ▸ hM_mem))),
    le_antisymm
      (csInf_le ⟨sInf (Set.range f), fun r hr ↦ (hbnds r hr).1⟩ (hsub (hInf_f ▸ hm_mem)))
      (le_csInf (hne.mono hsub) fun r hr ↦ (hbnds r hr).1)⟩

/-- For any finite nonempty subset `A ⊆ X` and `f : A → ℝ`, `completeGraphInfHarmonicExt A f`
solves the discrete infinity Laplace equation on the complete graph with self-loops. -/
theorem isCompleteGraphInfHarmonic_completeGraphInfHarmonicExt {X : Type*} {A : Set X}
    [Finite A] [Nonempty A] (f : A → ℝ) :
    IsCompleteGraphInfHarmonic A f (completeGraphInfHarmonicExt A f) := by
  obtain ⟨hSup, hInf⟩ := sSup_sInf_eq_of_range_subset f
    (S := Set.range (completeGraphInfHarmonicExt A f))
    (by rintro _ ⟨a, rfl⟩; exact ⟨a.1, completeGraphInfHarmonicExt_apply_of_mem f a.2⟩)
    (by rintro _ ⟨y, rfl⟩; exact completeGraphInfHarmonicExt_mem_Icc f y)
  refine ⟨by ext a; exact completeGraphInfHarmonicExt_apply_of_mem f a.2, fun x hx ↦ ?_⟩
  rw [completeGraphInfHarmonicExt_apply_of_notMem f hx, hSup, hInf]

/-- On the irreflexive complete graph `⊤ : SimpleGraph X`, `completeGraphInfHarmonicExt A f`
also satisfies `IsDiscreteInfHarmonic (⊤ : SimpleGraph X) A f` whenever `A` is finite and
nonempty. -/
theorem isDiscreteInfHarmonic_top_completeGraphInfHarmonicExt {X : Type*} {A : Set X}
    [Finite A] [Nonempty A] (f : A → ℝ) :
    IsDiscreteInfHarmonic (⊤ : SimpleGraph X) A f (completeGraphInfHarmonicExt A f) := by
  refine ⟨by ext a; exact completeGraphInfHarmonicExt_apply_of_mem f a.2, fun x hx ↦ ?_⟩
  obtain ⟨hSup, hInf⟩ := sSup_sInf_eq_of_range_subset f
    (S := {completeGraphInfHarmonicExt A f y | y ∈ (⊤ : SimpleGraph X).neighborSet x})
    (by rintro _ ⟨a, rfl⟩
        exact ⟨a.1, fun h ↦ hx (h ▸ a.2), completeGraphInfHarmonicExt_apply_of_mem f a.2⟩)
    (by rintro _ ⟨y, _, rfl⟩; exact completeGraphInfHarmonicExt_mem_Icc f y)
  rw [completeGraphInfHarmonicExt_apply_of_notMem f hx, hSup, hInf]

/-- Two-point prescribed subset `A₁₃ = {x₁, x₃}` of `FourNodeSpace` in Remark 2.4. -/
@[expose] def fourNodeA₁₃ : Set FourNodeSpace := {FourNodeSpace.x₁, FourNodeSpace.x₃}
lemma fourNodeA₁₃_def : fourNodeA₁₃ = {FourNodeSpace.x₁, FourNodeSpace.x₃} := rfl
@[simp, grind =] lemma mem_fourNodeA₁₃_iff {x : FourNodeSpace} :
    x ∈ fourNodeA₁₃ ↔ x = FourNodeSpace.x₁ ∨ x = FourNodeSpace.x₃ := Iff.rfl

/-- Boundary function `f₁₃ : A₁₃ → ℝ` with `f₁₃(x₁) = 0` and `f₁₃(x₃) = 1`. -/
@[expose] noncomputable def fourNodeF₁₃ (x : fourNodeA₁₃) : ℝ := fourNodeCoord x.1 / 3
lemma fourNodeF₁₃_def : fourNodeF₁₃ = fun x : fourNodeA₁₃ ↦ fourNodeCoord x.1 / 3 := rfl
@[simp, grind =] lemma fourNodeF₁₃_apply (x : fourNodeA₁₃) :
    fourNodeF₁₃ x = fourNodeCoord x.1 / 3 := rfl

private lemma fourNodeF₁₃_lipschitzSeminorm : lipschitzSeminorm fourNodeF₁₃ = 1 / 3 := by
  rw [lipschitzSeminorm_pair
    (a := ⟨FourNodeSpace.x₁, Or.inl rfl⟩) (b := ⟨FourNodeSpace.x₃, Or.inr rfl⟩)
    (by decide) (by rintro ⟨z, rfl | rfl⟩; exacts [Or.inl rfl, Or.inr rfl]), FourNodeSpace.dist_eq]
  norm_num [fourNodeF₁₃, fourNodeCoord, FourNodeSpace.x₁, FourNodeSpace.x₃]

private lemma range_fourNodeF₁₃ : Set.range fourNodeF₁₃ = {0, 1} := by
  ext r; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨z, rfl | rfl⟩, rfl⟩
    · exact Or.inl (by simp [fourNodeF₁₃, fourNodeCoord, FourNodeSpace.x₁])
    · exact Or.inr (by norm_num [fourNodeF₁₃, fourNodeCoord, FourNodeSpace.x₃])
  · rintro (rfl | rfl)
    · exact ⟨⟨FourNodeSpace.x₁, Or.inl rfl⟩,
        by simp [fourNodeF₁₃, fourNodeCoord, FourNodeSpace.x₁]⟩
    · exact ⟨⟨FourNodeSpace.x₃, Or.inr rfl⟩,
        by norm_num [fourNodeF₁₃, fourNodeCoord, FourNodeSpace.x₃]⟩

/-- Remark 2.4: on `FourNodeSpace` with `A₁₃ = {x₁, x₃}` and `f₁₃(x₁) = 0, f₁₃(x₃) = 1`,
the complete-graph discrete infinity harmonic extension `u` satisfies `u(x₂) = u(x₄) = 1 / 2`
and has Lipschitz seminorm `1 / 2 > 1 / 3 = lipschitzSeminorm f₁₃`, so it is not a minimal
Lipschitz extension. -/
theorem not_isMinimalLipschitzExt_fourNodeInfHarmonic :
    ¬ IsMinimalLipschitzExt fourNodeF₁₃
      (completeGraphInfHarmonicExt fourNodeA₁₃ fourNodeF₁₃) := by
  have hx₂ : FourNodeSpace.x₂ ∉ fourNodeA₁₃ := by rintro (h | h) <;> cases h
  have hu₁ : completeGraphInfHarmonicExt fourNodeA₁₃ fourNodeF₁₃ FourNodeSpace.x₁ = 0 := by
    rw [completeGraphInfHarmonicExt_apply_of_mem fourNodeF₁₃ (Or.inl rfl)]
    simp [fourNodeF₁₃, fourNodeCoord, FourNodeSpace.x₁]
  have hu₂ : completeGraphInfHarmonicExt fourNodeA₁₃ fourNodeF₁₃ FourNodeSpace.x₂ = 1 / 2 := by
    rw [completeGraphInfHarmonicExt_apply_of_notMem fourNodeF₁₃ hx₂, range_fourNodeF₁₃,
      csSup_pair, csInf_pair]
    norm_num
  intro hmin
  have hdist := (isMinimalLipschitzExt_iff_dist_le.mp hmin).2 FourNodeSpace.x₁ FourNodeSpace.x₂
  rw [hu₁, hu₂, fourNodeF₁₃_lipschitzSeminorm, FourNodeSpace.dist_eq] at hdist
  norm_num [fourNodeCoord, FourNodeSpace.x₁, FourNodeSpace.x₂] at hdist

end Remark24

section Remark25

/-- The five-point non-Euclidean metric space `{x₁, x₂, x₃, x₄, x₅}` from Remark 2.5. -/
@[ext]
structure NonEuclideanFivePointSpace where
  /-- Underlying index in `Fin 5`. -/
  val : Fin 5
deriving DecidableEq

/-- Symmetric `5 × 5` distance matrix defining the metric on `NonEuclideanFivePointSpace`. -/
@[expose] noncomputable def nonEuclideanFivePointDistMatrix : Fin 5 → Fin 5 → ℝ
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 3 / 5 | 0, 3 => 11 / 10 | 0, 4 => 17 / 10
  | 1, 0 => 2 | 1, 1 => 0 | 1, 2 => 8 / 5 | 1, 3 => 11 / 10 | 1, 4 => 1 / 2
  | 2, 0 => 3 / 5 | 2, 1 => 8 / 5 | 2, 2 => 0 | 2, 3 => 8 / 5 | 2, 4 => 2
  | 3, 0 => 11 / 10 | 3, 1 => 11 / 10 | 3, 2 => 8 / 5 | 3, 3 => 0 | 3, 4 => 8 / 5
  | 4, 0 => 17 / 10 | 4, 1 => 1 / 2 | 4, 2 => 2 | 4, 3 => 8 / 5 | 4, 4 => 0

noncomputable instance : MetricSpace NonEuclideanFivePointSpace where
  dist x y := nonEuclideanFivePointDistMatrix x.val y.val
  dist_self := by rintro ⟨i⟩; fin_cases i <;> norm_num [nonEuclideanFivePointDistMatrix]
  dist_comm := by
    rintro ⟨i⟩ ⟨j⟩; fin_cases i <;> fin_cases j <;> norm_num [nonEuclideanFivePointDistMatrix]
  dist_triangle := by
    rintro ⟨i⟩ ⟨j⟩ ⟨k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [nonEuclideanFivePointDistMatrix]
  eq_of_dist_eq_zero := by
    rintro ⟨i⟩ ⟨j⟩ h
    fin_cases i <;> fin_cases j <;> norm_num [nonEuclideanFivePointDistMatrix] at h <;> rfl

instance : Finite NonEuclideanFivePointSpace :=
  Finite.of_equiv (Fin 5)
    ⟨NonEuclideanFivePointSpace.mk, NonEuclideanFivePointSpace.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

namespace NonEuclideanFivePointSpace

/-- First point `x₁` of `NonEuclideanFivePointSpace`. -/
@[expose] def x₁ : NonEuclideanFivePointSpace := ⟨0⟩
/-- Second point `x₂` of `NonEuclideanFivePointSpace`. -/
@[expose] def x₂ : NonEuclideanFivePointSpace := ⟨1⟩
/-- Third point `x₃` of `NonEuclideanFivePointSpace`. -/
@[expose] def x₃ : NonEuclideanFivePointSpace := ⟨2⟩
/-- Fourth point `x₄` of `NonEuclideanFivePointSpace`. -/
@[expose] def x₄ : NonEuclideanFivePointSpace := ⟨3⟩
/-- Fifth point `x₅` of `NonEuclideanFivePointSpace`. -/
@[expose] def x₅ : NonEuclideanFivePointSpace := ⟨4⟩

lemma dist_apply (x y : NonEuclideanFivePointSpace) :
    dist x y = nonEuclideanFivePointDistMatrix x.val y.val := rfl

/-- Exhaustion of `NonEuclideanFivePointSpace` by its five points. -/
theorem eq_cases (x : NonEuclideanFivePointSpace) :
    x = x₁ ∨ x = x₂ ∨ x = x₃ ∨ x = x₄ ∨ x = x₅ := by
  rcases x with ⟨i⟩; fin_cases i <;> simp [x₁, x₂, x₃, x₄, x₅]

end NonEuclideanFivePointSpace

/-- Remark 2.5 (non-Euclidean metric property): `NonEuclideanFivePointSpace` does not embed
isometrically into any real inner product space `E`. -/
theorem not_exists_isometry_nonEuclideanFivePoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    ¬ ∃ ι : NonEuclideanFivePointSpace → E, Isometry ι := by
  open NonEuclideanFivePointSpace in
  rintro ⟨ι, hι⟩
  have hd : ∀ a b : NonEuclideanFivePointSpace,
      ‖ι a - ι b‖ = nonEuclideanFivePointDistMatrix a.val b.val := fun a b ↦ by
    rw [← dist_eq_norm, hι.dist_eq]; rfl
  let u : E := ι x₄ - ι x₂
  let v : E := ι x₂ - ι x₅
  let w : E := ι x₁ - ι x₂
  have hu : ‖u‖ = 11 / 10 := by rw [hd]; norm_num [x₄, x₂, nonEuclideanFivePointDistMatrix]
  have hv : ‖v‖ = 1 / 2 := by rw [hd]; norm_num [x₂, x₅, nonEuclideanFivePointDistMatrix]
  have huv : ‖u + v‖ = 8 / 5 := by
    rw [show u + v = ι x₄ - ι x₅ from sub_add_sub_cancel _ _ _, hd]
    norm_num [x₄, x₅, nonEuclideanFivePointDistMatrix]
  have hw : ‖w‖ = 2 := by rw [hd]; norm_num [x₁, x₂, nonEuclideanFivePointDistMatrix]
  have hwu : ‖w - u‖ = 11 / 10 := by
    rw [show w - u = ι x₁ - ι x₄ by simp only [w, u]; abel, hd]
    norm_num [x₁, x₄, nonEuclideanFivePointDistMatrix]
  have hwv : ‖w + v‖ = 17 / 10 := by
    rw [show w + v = ι x₁ - ι x₅ from sub_add_sub_cancel _ _ _, hd]
    norm_num [x₁, x₅, nonEuclideanFivePointDistMatrix]
  have hinner_uv : inner ℝ u v = 11 / 20 := by
    have hsq := norm_add_sq_real u v; rw [huv, hu, hv] at hsq; linarith
  have hcol : (5 : ℝ) • u - (11 : ℝ) • v = 0 := by
    rw [← norm_eq_zero]
    exact sq_eq_zero_iff.mp (by
      rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        Real.norm_ofNat, Real.norm_ofNat, hu, hv, hinner_uv]
      norm_num)
  have hpara :
      5 * ‖w - u‖ ^ 2 + 11 * ‖w + v‖ ^ 2 = 16 * ‖w‖ ^ 2 + 5 * ‖u‖ ^ 2 + 11 * ‖v‖ ^ 2 := by
    have h1 := norm_sub_sq_real w u; have h2 := norm_add_sq_real w v
    have h0 : inner ℝ w ((5 : ℝ) • u - (11 : ℝ) • v) = 0 := by rw [hcol, inner_zero_right]
    rw [inner_sub_right, inner_smul_right, inner_smul_right] at h0; linarith
  rw [hwu, hwv, hw, hu, hv] at hpara; norm_num at hpara

/-- Two-point prescribed subset `A = {x₁, x₂}` of `NonEuclideanFivePointSpace` in Remark 2.5. -/
@[expose] def nonEuclideanA : Set NonEuclideanFivePointSpace :=
  {NonEuclideanFivePointSpace.x₁, NonEuclideanFivePointSpace.x₂}
lemma nonEuclideanA_def :
    nonEuclideanA = {NonEuclideanFivePointSpace.x₁, NonEuclideanFivePointSpace.x₂} := rfl
@[simp, grind =] lemma mem_nonEuclideanA_iff {x : NonEuclideanFivePointSpace} :
    x ∈ nonEuclideanA ↔ x = NonEuclideanFivePointSpace.x₁ ∨ x = NonEuclideanFivePointSpace.x₂ :=
  Iff.rfl

/-- Boundary function `f : nonEuclideanA → ℝ` with `f(x₁) = 0` and `f(x₂) = 2`. -/
@[expose] def nonEuclideanF (x : nonEuclideanA) : ℝ :=
  if x.1 = NonEuclideanFivePointSpace.x₁ then 0 else 2
lemma nonEuclideanF_def :
    nonEuclideanF = fun x : nonEuclideanA ↦ if x.1 = NonEuclideanFivePointSpace.x₁ then 0 else 2 :=
  rfl
@[simp, grind =] lemma nonEuclideanF_apply (x : nonEuclideanA) :
    nonEuclideanF x = if x.1 = NonEuclideanFivePointSpace.x₁ then 0 else 2 := rfl

private lemma nonEuclideanA_nonempty : nonEuclideanA.Nonempty :=
  ⟨NonEuclideanFivePointSpace.x₁, Or.inl rfl⟩

private lemma nonEuclideanF_lipschitzSeminorm : lipschitzSeminorm nonEuclideanF = 1 := by
  rw [lipschitzSeminorm_pair
    (a := ⟨NonEuclideanFivePointSpace.x₁, Or.inl rfl⟩)
    (b := ⟨NonEuclideanFivePointSpace.x₂, Or.inr rfl⟩)
    (by decide) (by rintro ⟨z, rfl | rfl⟩; exacts [Or.inl rfl, Or.inr rfl])]
  norm_num [nonEuclideanF, NonEuclideanFivePointSpace.dist_apply,
    NonEuclideanFivePointSpace.x₁, NonEuclideanFivePointSpace.x₂, nonEuclideanFivePointDistMatrix]

private lemma range_nonEuclideanA (g : nonEuclideanA → ℝ) :
    Set.range g =
      {g ⟨NonEuclideanFivePointSpace.x₁, Or.inl rfl⟩,
        g ⟨NonEuclideanFivePointSpace.x₂, Or.inr rfl⟩} := by
  ext r; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  exact ⟨by rintro ⟨⟨z, rfl | rfl⟩, rfl⟩; exacts [Or.inl rfl, Or.inr rfl],
    by rintro (rfl | rfl); exacts [⟨⟨NonEuclideanFivePointSpace.x₁, Or.inl rfl⟩, rfl⟩,
      ⟨⟨NonEuclideanFivePointSpace.x₂, Or.inr rfl⟩, rfl⟩]⟩

private lemma nonEuclidean_mcShane_whitney_values :
    mcShaneExt nonEuclideanF NonEuclideanFivePointSpace.x₃ = 2 / 5 ∧
      whitneyExt nonEuclideanF NonEuclideanFivePointSpace.x₃ = 3 / 5 ∧
      mcShaneExt nonEuclideanF NonEuclideanFivePointSpace.x₄ = 9 / 10 ∧
      whitneyExt nonEuclideanF NonEuclideanFivePointSpace.x₄ = 11 / 10 ∧
      mcShaneExt nonEuclideanF NonEuclideanFivePointSpace.x₅ = 3 / 2 ∧
      whitneyExt nonEuclideanF NonEuclideanFivePointSpace.x₅ = 17 / 10 := by
  simp only [mcShaneExt_apply, whitneyExt_apply, range_nonEuclideanA, csSup_pair, csInf_pair,
    nonEuclideanF_lipschitzSeminorm, nonEuclideanF_apply, ↓reduceIte, one_mul,
    NonEuclideanFivePointSpace.dist_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [NonEuclideanFivePointSpace.x₁, NonEuclideanFivePointSpace.x₂,
      NonEuclideanFivePointSpace.x₃, NonEuclideanFivePointSpace.x₄,
      NonEuclideanFivePointSpace.x₅, nonEuclideanFivePointDistMatrix]

private lemma nonEuclidean_competitor_of_mem_Icc {h : NonEuclideanFivePointSpace → ℝ}
    (hh : IsMinimalLipschitzExt nonEuclideanF h)
    (hx₃ : h NonEuclideanFivePointSpace.x₃ ∈ Set.Icc (2 / 5 : ℝ) (3 / 5))
    (hx₅ : h NonEuclideanFivePointSpace.x₅ ∈ Set.Icc (3 / 2 : ℝ) (17 / 10))
    {c : ℝ} (hc : c ∈ Set.Icc (9 / 10 : ℝ) (11 / 10)) :
    IsMinimalLipschitzExt nonEuclideanF
      (fun x ↦ if x = NonEuclideanFivePointSpace.x₄ then c else h x) := by
  open NonEuclideanFivePointSpace in
  rw [isMinimalLipschitzExt_iff_dist_le]
  have hdist_h := (isMinimalLipschitzExt_iff_dist_le.mp hh).2
  rw [nonEuclideanF_lipschitzSeminorm] at hdist_h ⊢
  refine ⟨by ext ⟨z, rfl | rfl⟩ <;>
    simp [show x₁ ≠ x₄ by decide, show x₂ ≠ x₄ by decide,
      hh.apply_mem (x := x₁) (Or.inl rfl), hh.apply_mem (x := x₂) (Or.inr rfl)], fun x y ↦ ?_⟩
  have hstep : ∀ z : NonEuclideanFivePointSpace, z ≠ x₄ → |c - h z| ≤ 1 * dist x₄ z := by
    intro z hz
    rw [one_mul, abs_le]
    rcases eq_cases z with rfl | rfl | rfl | rfl | rfl
    · rw [hh.apply_mem (x := x₁) (Or.inl rfl),
        show dist x₄ x₁ = 11 / 10 by norm_num [dist_apply, x₁, x₄, nonEuclideanFivePointDistMatrix],
        show nonEuclideanF ⟨x₁, Or.inl rfl⟩ = 0 by simp [nonEuclideanF]]
      constructor <;> linarith [hc.1, hc.2]
    · rw [hh.apply_mem (x := x₂) (Or.inr rfl),
        show dist x₄ x₂ = 11 / 10 by norm_num [dist_apply, x₂, x₄, nonEuclideanFivePointDistMatrix],
        show nonEuclideanF ⟨x₂, Or.inr rfl⟩ = 2 by
          norm_num [nonEuclideanF, x₁, x₂]]
      constructor <;> linarith [hc.1, hc.2]
    · rw [show dist x₄ x₃ = 8 / 5 by norm_num [dist_apply, x₃, x₄, nonEuclideanFivePointDistMatrix]]
      constructor <;> linarith [hc.1, hc.2, hx₃.1, hx₃.2]
    · exact False.elim (hz rfl)
    · rw [show dist x₄ x₅ = 8 / 5 by norm_num [dist_apply, x₄, x₅, nonEuclideanFivePointDistMatrix]]
      constructor <;> linarith [hc.1, hc.2, hx₅.1, hx₅.2]
  by_cases hx : x = x₄ <;> by_cases hy : y = x₄
  · subst hx hy; simp
  · subst hx; simp only [↓reduceIte, hy]; exact hstep y hy
  · subst hy; simp only [hx, ↓reduceIte]; rw [abs_sub_comm, dist_comm]; exact hstep x hx
  · simp only [hx, hy, ↓reduceIte]; exact hdist_h x y

private lemma nonEuclidean_pair_contradiction {h g : NonEuclideanFivePointSpace → ℝ}
    (hamle : IsRelativeAMLE (𝒫 nonEuclideanAᶜ) nonEuclideanF h)
    {a b : NonEuclideanFivePointSpace} (hab : a ≠ b)
    (hU : ({a, b} : Set NonEuclideanFivePointSpace) ∈ 𝒫 nonEuclideanAᶜ)
    (hg : IsMinimalLipschitzExt nonEuclideanF g)
    (hEq : Set.EqOn g h ({a, b} : Set NonEuclideanFivePointSpace)ᶜ)
    (hpos : 0 < dist a b) (hlt : |g a - g b| < |h a - h b|) : False := by
  have hle := hamle.lipschitzSeminorm_le hU hg hEq
  rw [lipschitzSeminorm_pair_domRestrict hab h, lipschitzSeminorm_pair_domRestrict hab g] at hle
  exact not_lt_of_ge ((div_le_div_iff_of_pos_right hpos).mp hle) hlt

/-- Remark 2.5 (non-existence of relative AMLE): on `NonEuclideanFivePointSpace`, the boundary
function `f` with `f(x₁) = 0` and `f(x₂) = 2` admits no AMLE relative to `𝒫 nonEuclideanAᶜ`. -/
theorem not_exists_isRelativeAMLE_nonEuclideanFivePoint :
    ¬ ∃ h : NonEuclideanFivePointSpace → ℝ,
      IsRelativeAMLE (𝒫 nonEuclideanAᶜ) nonEuclideanF h := by
  open NonEuclideanFivePointSpace in
  rintro ⟨h, hamle⟩
  have hh := hamle.isMinimalLipschitzExt
  obtain ⟨hm₃, hM₃, hm₄, hM₄, hm₅, hM₅⟩ := nonEuclidean_mcShane_whitney_values
  have hx₃ : h x₃ ∈ Set.Icc (2 / 5 : ℝ) (3 / 5) :=
    ⟨hm₃ ▸ hh.mcShaneExt_le nonEuclideanA_nonempty _,
      hM₃ ▸ hh.le_whitneyExt nonEuclideanA_nonempty _⟩
  have hx₄ : h x₄ ∈ Set.Icc (9 / 10 : ℝ) (11 / 10) :=
    ⟨hm₄ ▸ hh.mcShaneExt_le nonEuclideanA_nonempty _,
      hM₄ ▸ hh.le_whitneyExt nonEuclideanA_nonempty _⟩
  have hx₅ : h x₅ ∈ Set.Icc (3 / 2 : ℝ) (17 / 10) :=
    ⟨hm₅ ▸ hh.mcShaneExt_le nonEuclideanA_nonempty _,
      hM₅ ▸ hh.le_whitneyExt nonEuclideanA_nonempty _⟩
  have hx₃₄ : x₃ ≠ x₄ := by decide
  have hx₄₅ : x₄ ≠ x₅ := by decide
  by_cases hgt : 9 / 10 < h x₄
  · refine nonEuclidean_pair_contradiction hamle hx₃₄
      (by rintro z (rfl | rfl) (hz | hz) <;> cases hz)
      (nonEuclidean_competitor_of_mem_Icc hh hx₃ hx₅ ⟨le_rfl, by norm_num⟩)
      (fun x hxU ↦ ite_eq_right_iff.mpr fun h' ↦ False.elim (hxU (Or.inr h')))
      (by norm_num [dist_apply, x₃, x₄, nonEuclideanFivePointDistMatrix]) ?_
    rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (hx₃₄ h'),
      ite_eq_left_iff.mpr fun h' ↦ False.elim (h' rfl),
      abs_of_nonpos (by linarith [hx₃.2]), abs_of_nonpos (by linarith [hx₃.2])]
    linarith
  · have heq₄ : h x₄ = 9 / 10 := le_antisymm (not_lt.mp hgt) hx₄.1
    refine nonEuclidean_pair_contradiction hamle hx₄₅
      (by rintro z (rfl | rfl) (hz | hz) <;> cases hz)
      (nonEuclidean_competitor_of_mem_Icc hh hx₃ hx₅ ⟨by norm_num, le_rfl⟩)
      (fun x hxU ↦ ite_eq_right_iff.mpr fun h' ↦ False.elim (hxU (Or.inl h')))
      (by norm_num [dist_apply, x₄, x₅, nonEuclideanFivePointDistMatrix]) ?_
    rw [ite_eq_left_iff.mpr fun h' ↦ False.elim (h' rfl),
      ite_eq_right_iff.mpr fun h' ↦ False.elim (hx₄₅.symm h'), heq₄,
      abs_of_nonpos (by linarith [hx₅.1]), abs_of_nonpos (by linarith [hx₅.1])]
    linarith

end Remark25

end Papers.arxiv_2601_09840
