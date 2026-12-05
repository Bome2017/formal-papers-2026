module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Albert Chern and Sadashige Ishida, "l'Hôpital rules for complex-valued functions in higher
dimensions", arXiv:2602.09958 (v1), https://arxiv.org/abs/2602.09958v1. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2602_09958.ScaledRotation

import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Core Definitions: Simple Zeros, Derivative Ratios, and Complex Linearity

This module defines the basic notions of Albert Chern and Sadashige Ishida, *l'Hôpital rules for
complex-valued functions in higher dimensions* (`arXiv:2602.09958v1`, Sections 1–4):

- zero sets (`zeroSet`) and simple-zero predicates for 1D and multivariable real- and
  complex-valued functions (`HasRealSimpleZeros1D`, `HasComplexSimpleZeros1D`,
  `HasRealSimpleZeros`, `HasComplexSimpleZeros`, Definition 1);
- closed-complemented kernels of surjective maps into finite-dimensional spaces and the
  kernel-equality theorem at common simple zeros (`ker_fderiv_eq_of_common_zeroSet`);
- the ratio of derivatives `derivRatio` / `derivRatioMatrix` (Definition 2, `eq:DefinitionOfA`,
  `eq:RatioOfDerivatives`) with its existence, uniqueness, invertibility, and coordinate
  invariance;
- the complex linearity relation `ComplexLinearlyRelated` (Definition 3,
  `def:ConformalEquivalence`, `eq:ScaledRotation`) and its characterization via complex scalar
  multiples of derivatives.

## Main declarations

- `Papers.arxiv_2602_09958.zeroSet`, `Papers.arxiv_2602_09958.HasRealSimpleZeros1D`,
  `Papers.arxiv_2602_09958.HasComplexSimpleZeros1D`,
  `Papers.arxiv_2602_09958.HasRealSimpleZeros`,
  `Papers.arxiv_2602_09958.HasComplexSimpleZeros`
- `Papers.arxiv_2602_09958.closedComplemented_ker_of_surjective_finDim`,
  `Papers.arxiv_2602_09958.ker_fderiv_eq_of_common_zeroSet`
- `Papers.arxiv_2602_09958.derivRatio`, `Papers.arxiv_2602_09958.derivRatioMatrix`,
  `Papers.arxiv_2602_09958.existsUnique_derivRatio`,
  `Papers.arxiv_2602_09958.derivRatio_comp_diffeo`
- `Papers.arxiv_2602_09958.ComplexLinearlyRelated`,
  `Papers.arxiv_2602_09958.complexLinearlyRelated_iff_exists_mul`

## Source correspondence

- Section 1 (lines 100, 104–105): `HasRealSimpleZeros1D`, `HasRealSimpleZeros`, `zeroSet`.
- Section 2, Definition 1 (lines 141–146): `HasComplexSimpleZeros`,
  `hasComplexSimpleZeros_iff_finrank_range_eq_two`.
- Section 3, Definition 2 (lines 221–239, `eq:DefinitionOfA`, `eq:RatioOfDerivatives`):
  `derivRatio`, `derivRatioMatrix`, `existsUnique_derivRatio`, `derivRatio_comp_diffeo`.
- Section 4, Definition 3 (lines 258–269, `def:ConformalEquivalence`): `ComplexLinearlyRelated`,
  `complexLinearlyRelated_iff_exists_mul`.

## Formalization Notes

None.
-/

public section

open Filter Function Set
open scoped ContDiff Topology

namespace Papers.arxiv_2602_09958

/-! ### Zero sets and simple-zero predicates -/

/-- The zero set `{a ∈ Ω | f a = 0}` of a function `f` inside a domain `Ω`. -/
def zeroSet {E F : Type*} [Zero F] (f : E → F) (Ω : Set E) : Set E :=
  {a ∈ Ω | f a = 0}

/-- Membership characterization for `zeroSet`. -/
@[simp, grind =]
theorem mem_zeroSet_iff {E F : Type*} [Zero F] {f : E → F} {Ω : Set E} {a : E} :
    a ∈ zeroSet f Ω ↔ a ∈ Ω ∧ f a = 0 := Iff.rfl

/-- `zeroSet f Ω` is a subset of `Ω`. -/
theorem zeroSet_subset {E F : Type*} [Zero F] (f : E → F) (Ω : Set E) :
    zeroSet f Ω ⊆ Ω := fun _ h ↦ h.1

/-- Two functions have the same zero set on `Ω` iff they vanish at the exact same points of `Ω`. -/
theorem zeroSet_eq_iff {E F G : Type*} [Zero F] [Zero G]
    {f : E → F} {g : E → G} {Ω : Set E} :
    zeroSet f Ω = zeroSet g Ω ↔ ∀ a ∈ Ω, f a = 0 ↔ g a = 0 := by
  constructor
  · intro h a ha
    have := Set.ext_iff.mp h a
    simpa [mem_zeroSet_iff, ha] using this
  · intro h
    ext a
    simp only [mem_zeroSet_iff]
    exact and_congr_right fun ha ↦ h a ha

/-- A real-valued function on `I ⊆ ℝ` has simple zeros if `deriv f a ≠ 0` whenever `f a = 0` on
`I`. -/
def HasRealSimpleZeros1D (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ a ∈ I, f a = 0 → deriv f a ≠ 0

/-- Unfolding lemma for `HasRealSimpleZeros1D`. -/
@[simp, grind =]
theorem hasRealSimpleZeros1D_iff {f : ℝ → ℝ} {I : Set ℝ} :
    HasRealSimpleZeros1D f I ↔ ∀ a ∈ I, f a = 0 → deriv f a ≠ 0 := Iff.rfl

/-- A complex-valued function on `I ⊆ ℝ` has simple zeros if `deriv f a ≠ 0` whenever `f a = 0` on
`I`. -/
def HasComplexSimpleZeros1D (f : ℝ → ℂ) (I : Set ℝ) : Prop :=
  ∀ a ∈ I, f a = 0 → deriv f a ≠ 0

/-- Unfolding lemma for `HasComplexSimpleZeros1D`. -/
@[simp, grind =]
theorem hasComplexSimpleZeros1D_iff {f : ℝ → ℂ} {I : Set ℝ} :
    HasComplexSimpleZeros1D f I ↔ ∀ a ∈ I, f a = 0 → deriv f a ≠ 0 := Iff.rfl

/-- A real-valued function on `Ω ⊆ E` has simple zeros if `fderiv ℝ f a ≠ 0` at every zero
`a ∈ Ω`. -/
def HasRealSimpleZeros {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (Ω : Set E) : Prop :=
  ∀ a ∈ Ω, f a = 0 → fderiv ℝ f a ≠ 0

/-- Unfolding lemma for `HasRealSimpleZeros`. -/
@[simp, grind =]
theorem hasRealSimpleZeros_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {Ω : Set E} :
    HasRealSimpleZeros f Ω ↔ ∀ a ∈ Ω, f a = 0 → fderiv ℝ f a ≠ 0 := Iff.rfl

/-- At a simple zero of a real-valued function, the Fréchet derivative is surjective onto `ℝ`. -/
theorem HasRealSimpleZeros.surjective_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {Ω : Set E} (hf : HasRealSimpleZeros f Ω) {a : E} (ha : a ∈ Ω) (hfa : f a = 0) :
    Function.Surjective (fderiv ℝ f a) := by
  have hne : fderiv ℝ f a ≠ 0 := hf a ha hfa
  obtain ⟨v, hv⟩ : ∃ v : E, fderiv ℝ f a v ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (ContinuousLinearMap.ext h)
  intro y
  refine ⟨(y / fderiv ℝ f a v) • v, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ y hv]

/-- Real simple zeros are equivalent to surjectivity of the Fréchet derivative onto `ℝ` at every
zero. -/
theorem hasRealSimpleZeros_iff_surjective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {Ω : Set E} :
    HasRealSimpleZeros f Ω ↔ ∀ a ∈ Ω, f a = 0 → Function.Surjective (fderiv ℝ f a) := by
  refine ⟨fun hf a ha hfa ↦ hf.surjective_fderiv ha hfa, fun hf a ha hfa h0 ↦ ?_⟩
  obtain ⟨v, hv⟩ := hf a ha hfa 1
  simp [h0] at hv

/-- On a Hilbert space (in particular `EuclideanSpace ℝ (Fin n)`), `HasRealSimpleZeros` is
equivalent to non-vanishing of `gradient f` at every zero. -/
theorem hasRealSimpleZeros_iff_gradient_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {Ω : Set E} :
    HasRealSimpleZeros f Ω ↔ ∀ a ∈ Ω, f a = 0 → gradient f a ≠ 0 := by
  simp only [hasRealSimpleZeros_iff, gradient, ne_eq, LinearIsometryEquiv.map_eq_zero_iff]

/-- A complex-valued function `f : E → ℂ` on `Ω ⊆ E` has simple zeros if at every zero `a ∈ Ω`,
the real Fréchet derivative `fderiv ℝ f a : E →L[ℝ] ℂ` is surjective. -/
def HasComplexSimpleZeros {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℂ) (Ω : Set E) : Prop :=
  ∀ a ∈ Ω, f a = 0 → Function.Surjective (fderiv ℝ f a)

/-- Unfolding lemma for `HasComplexSimpleZeros`. -/
@[simp, grind =]
theorem hasComplexSimpleZeros_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {Ω : Set E} :
    HasComplexSimpleZeros f Ω ↔ ∀ a ∈ Ω, f a = 0 → Function.Surjective (fderiv ℝ f a) := Iff.rfl

/-- At a complex simple zero, the range of `fderiv ℝ f a` is `⊤`. -/
theorem HasComplexSimpleZeros.range_fderiv_eq_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℂ} {Ω : Set E} (hf : HasComplexSimpleZeros f Ω) {a : E}
    (ha : a ∈ Ω) (hfa : f a = 0) :
    (fderiv ℝ f a).range = ⊤ :=
  LinearMap.range_eq_top.mpr (hf a ha hfa)

/-- A complex-valued function has simple zeros iff at every zero the real-linear derivative
`fderiv ℝ f a : E →L[ℝ] ℂ` has real rank `2`. -/
theorem hasComplexSimpleZeros_iff_finrank_range_eq_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℂ} {Ω : Set E} :
    HasComplexSimpleZeros f Ω ↔
      ∀ a ∈ Ω, f a = 0 → Module.finrank ℝ (fderiv ℝ f a).range = 2 := by
  simp only [hasComplexSimpleZeros_iff]
  refine forall₃_congr fun a _ _ ↦ ?_
  change Function.Surjective (fderiv ℝ f a).toLinearMap ↔ _
  rw [← LinearMap.range_eq_top]
  have hfin : Module.finrank ℝ ℂ = 2 := by
    simpa using Module.finrank_eq_card_basis Complex.basisOneI
  constructor
  · intro h
    rw [h, finrank_top, hfin]
  · intro h
    exact Submodule.eq_top_of_finrank_eq (h.trans hfin.symm)

/-! ### Closed complements and kernel equality at common simple zeros -/

/-- Every surjective continuous `ℝ`-linear map into a finite-dimensional real normed space has a
closed complemented kernel. -/
theorem closedComplemented_ker_of_surjective_finDim {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {L : E →L[ℝ] F} (hL : Function.Surjective L) :
    L.ker.ClosedComplemented := by
  classical
  let b := Module.finBasis ℝ F
  let v : Fin (Module.finrank ℝ F) → E := fun i ↦ (hL (b i)).choose
  have hv : ∀ i, L (v i) = b i := fun i ↦ (hL (b i)).choose_spec
  let s : F →L[ℝ] E := (b.constr ℝ v).toContinuousLinearMap
  have hLs : L.comp s = ContinuousLinearMap.id ℝ F := by
    apply ContinuousLinearMap.coe_inj.mp
    refine b.ext fun i ↦ ?_
    simp [s, hv]
  let P : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - s.comp L
  have hP_mem : ∀ x : E, P x ∈ L.ker := by
    intro x
    change L (x - s (L x)) = 0
    rw [map_sub]
    have hsx : L (s (L x)) = L x := by
      simpa using DFunLike.congr_fun hLs (L x)
    rw [hsx, sub_self]
  refine ⟨P.codRestrict L.ker hP_mem, ?_⟩
  rintro ⟨x, hx⟩
  ext
  change x - s (L x) = x
  have hx0 : L x = 0 := hx
  simp [hx0]

/-- If two `C¹` functions `f, g : E → F` into a finite-dimensional real normed space share a
common zero set on an open set `Ω` and have surjective derivatives at `a ∈ Ω` with `f a = 0`,
then their derivatives have the same kernel at `a`. -/
theorem ker_fderiv_eq_of_common_zeroSet {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → F}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hzero : zeroSet f Ω = zeroSet g Ω)
    {a : E} (ha : a ∈ Ω) (hfa : f a = 0)
    (hsurj_f : Function.Surjective (fderiv ℝ f a))
    (hsurj_g : Function.Surjective (fderiv ℝ g a)) :
    (fderiv ℝ f a).ker = (fderiv ℝ g a).ker := by
  have hle : ∀ {u v : E → F}, ContDiffOn ℝ 1 u Ω → ContDiffOn ℝ 1 v Ω →
      zeroSet u Ω = zeroSet v Ω → u a = 0 → Function.Surjective (fderiv ℝ v a) →
      (fderiv ℝ v a).ker ≤ (fderiv ℝ u a).ker := by
    intro u v hu hv huv hua hsv
    have hva : v a = 0 := ((zeroSet_eq_iff.mp huv) a ha).mp hua
    have hvs : HasStrictFDerivAt v (fderiv ℝ v a) a :=
      (hv.contDiffAt (hΩ.mem_nhds ha)).hasStrictFDerivAt_fderiv one_ne_zero
    have hker : (fderiv ℝ v a).ker.ClosedComplemented :=
      closedComplemented_ker_of_surjective_finDim hsv
    have hrange : (fderiv ℝ v a).range = ⊤ := LinearMap.range_eq_top.mpr hsv
    let ψ : (fderiv ℝ v a).ker → E :=
      hvs.implicitFunctionOfComplemented v (fderiv ℝ v a) hrange hker (v a)
    have hψ_deriv : HasStrictFDerivAt ψ (fderiv ℝ v a).ker.subtypeL 0 :=
      hvs.to_implicitFunctionOfComplemented hrange hker
    have hψ0 : ψ 0 = a := hvs.implicitFunctionOfComplemented_apply_image hrange hker
    have hψ_v : ∀ᶠ k : (fderiv ℝ v a).ker in 𝓝 0, v (ψ k) = v a := by
      have hslice : ContinuousAt (fun k : (fderiv ℝ v a).ker ↦ (v a, k)) 0 :=
        continuousAt_const.prodMk continuousAt_id
      have hmap := hvs.map_implicitFunctionOfComplemented_eq hrange hker
      exact hslice.tendsto.eventually hmap
    have hψ_mem : ∀ᶠ k : (fderiv ℝ v a).ker in 𝓝 0, ψ k ∈ Ω := by
      have hcont : ContinuousAt ψ 0 := hψ_deriv.continuousAt
      rw [← hψ0] at ha
      exact hcont.preimage_mem_nhds (hΩ.mem_nhds ha)
    have hψ_u : (u ∘ ψ) =ᶠ[𝓝 (0 : (fderiv ℝ v a).ker)] fun _ ↦ (0 : F) := by
      filter_upwards [hψ_v, hψ_mem] with k hkv hkΩ
      exact ((zeroSet_eq_iff.mp huv) (ψ k) hkΩ).mpr (hkv.trans hva)
    have hu_diff : HasFDerivAt u (fderiv ℝ u a) (ψ 0) := by
      rw [hψ0]
      exact ((hu.contDiffAt (hΩ.mem_nhds ha)).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp : HasFDerivAt (u ∘ ψ) ((fderiv ℝ u a).comp (fderiv ℝ v a).ker.subtypeL) 0 :=
      hu_diff.comp 0 hψ_deriv.hasFDerivAt
    have hcomp0 : HasFDerivAt (u ∘ ψ) (0 : (fderiv ℝ v a).ker →L[ℝ] F) 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : F) (0 : (fderiv ℝ v a).ker)).congr_of_eventuallyEq hψ_u
    have heq := hcomp.unique hcomp0
    intro x hx
    change fderiv ℝ u a x = 0
    simpa using DFunLike.congr_fun heq ⟨x, hx⟩
  have hga : g a = 0 := ((zeroSet_eq_iff.mp hzero) a ha).mp hfa
  exact le_antisymm (hle hg hf hzero.symm hga hsurj_f) (hle hf hg hzero hfa hsurj_g)

/-! ### Ratio of derivatives and complex linearity (Definitions 2 and 3) -/

/-- Pure linear-algebra factorization: if `Dg : E →L[ℝ] ℂ` is surjective and `ker Dg ≤ ker Df`,
there is a unique `A : ℂ →L[ℝ] ℂ` such that `Df = A ∘L Dg`. -/
theorem existsUnique_clm_comp_of_ker_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Df Dg : E →L[ℝ] ℂ} (hsurj : Function.Surjective Dg) (hker : Dg.ker ≤ Df.ker) :
    ∃! A : ℂ →L[ℝ] ℂ, Df = A.comp Dg := by
  classical
  let b := Complex.basisOneI
  let v : Fin 2 → E := fun i ↦ (hsurj (b i)).choose
  have hv : ∀ i, Dg (v i) = b i := fun i ↦ (hsurj (b i)).choose_spec
  let s : ℂ →ₗ[ℝ] E := b.constr ℝ v
  have hDgs : ∀ z : ℂ, Dg (s z) = z := by
    have hlin : Dg.toLinearMap.comp s = LinearMap.id := by
      refine b.ext fun i ↦ ?_
      simp [s, hv]
    intro z
    simpa using LinearMap.congr_fun hlin z
  let A : ℂ →L[ℝ] ℂ := (Df.toLinearMap.comp s).toContinuousLinearMap
  refine ⟨A, ?_, ?_⟩
  · ext x
    have hdiff : x - s (Dg x) ∈ Dg.ker := by
      change Dg (x - s (Dg x)) = 0
      rw [map_sub, hDgs, sub_self]
    have hmem : x - s (Dg x) ∈ Df.ker := hker hdiff
    change Df (x - s (Dg x)) = 0 at hmem
    rw [map_sub, sub_eq_zero] at hmem
    exact hmem
  · intro B hB
    ext z
    obtain ⟨x, rfl⟩ := hsurj z
    have h1 := DFunLike.congr_fun hB x
    have h2 : Df x = A (Dg x) := by
      have hdiff : x - s (Dg x) ∈ Dg.ker := by
        change Dg (x - s (Dg x)) = 0
        rw [map_sub, hDgs, sub_self]
      have hmem : Df (x - s (Dg x)) = 0 := hker hdiff
      rw [map_sub, sub_eq_zero] at hmem
      exact hmem
    exact h1.symm.trans h2

/-- Existence and uniqueness of the ratio of derivatives: for `f, g ∈ C¹(Ω; ℂ)` with simple zeros
and a common zero set, at each common zero `a ∈ Ω` there is a unique `A : ℂ →L[ℝ] ℂ` satisfying
`fderiv ℝ f a = A.comp (fderiv ℝ g a)`. -/
theorem existsUnique_derivRatio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℂ}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hfs : HasComplexSimpleZeros f Ω) (hgs : HasComplexSimpleZeros g Ω)
    (hzero : zeroSet f Ω = zeroSet g Ω) {a : E} (ha : a ∈ Ω) (hfa : f a = 0) :
    ∃! A : ℂ →L[ℝ] ℂ, fderiv ℝ f a = A.comp (fderiv ℝ g a) := by
  have hga : g a = 0 := ((zeroSet_eq_iff.mp hzero) a ha).mp hfa
  have hker := ker_fderiv_eq_of_common_zeroSet hΩ hf hg hzero ha hfa (hfs a ha hfa) (hgs a ha hga)
  exact existsUnique_clm_comp_of_ker_le (hgs a ha hga) hker.ge

/-- The ratio of derivatives `(Df / Dg)_a : ℂ →L[ℝ] ℂ`, defined as the unique `ℝ`-linear
endomorphism of `ℂ` satisfying `Df_a = A ∘ Dg_a` when it exists (and `0` otherwise). -/
noncomputable def derivRatio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℂ) (a : E) : ℂ →L[ℝ] ℂ := by
  classical
  exact if h : ∃ A : ℂ →L[ℝ] ℂ, fderiv ℝ f a = A.comp (fderiv ℝ g a) then h.choose else 0

/-- The `2 × 2` real matrix `(Df / Dg)_a ∈ ℝ^{2 × 2}` representing `derivRatio f g a` in the
basis `{1, i}`. -/
noncomputable def derivRatioMatrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℂ) (a : E) : Matrix (Fin 2) (Fin 2) ℝ :=
  toComplexMatrix (derivRatio f g a)

/-- Definitional equation for `derivRatioMatrix`. -/
theorem derivRatioMatrix_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℂ) (a : E) :
    derivRatioMatrix f g a = toComplexMatrix (derivRatio f g a) := by
  rfl

/-- Defining factorization identity `fderiv ℝ f a = (derivRatio f g a).comp (fderiv ℝ g a)` at a
common simple zero. -/
theorem fderiv_eq_derivRatio_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℂ}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hfs : HasComplexSimpleZeros f Ω) (hgs : HasComplexSimpleZeros g Ω)
    (hzero : zeroSet f Ω = zeroSet g Ω) {a : E} (ha : a ∈ Ω) (hfa : f a = 0) :
    fderiv ℝ f a = (derivRatio f g a).comp (fderiv ℝ g a) := by
  classical
  have hex : ∃ A : ℂ →L[ℝ] ℂ, fderiv ℝ f a = A.comp (fderiv ℝ g a) :=
    (existsUnique_derivRatio hΩ hf hg hfs hgs hzero ha hfa).exists
  simpa [derivRatio, hex] using hex.choose_spec

/-- Uniqueness characterization of `derivRatio`: if `fderiv ℝ g a` is surjective and
`fderiv ℝ f a = A.comp (fderiv ℝ g a)`, then `derivRatio f g a = A`. -/
theorem derivRatio_eq_of_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} {a : E} (hsurj : Function.Surjective (fderiv ℝ g a))
    {A : ℂ →L[ℝ] ℂ} (hA : fderiv ℝ f a = A.comp (fderiv ℝ g a)) :
    derivRatio f g a = A := by
  classical
  have hex : ∃ B : ℂ →L[ℝ] ℂ, fderiv ℝ f a = B.comp (fderiv ℝ g a) := ⟨A, hA⟩
  have hspec : fderiv ℝ f a = hex.choose.comp (fderiv ℝ g a) := hex.choose_spec
  change (if h : ∃ B : ℂ →L[ℝ] ℂ, fderiv ℝ f a = B.comp (fderiv ℝ g a) then h.choose else 0) = A
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  ext z
  obtain ⟨v, rfl⟩ := hsurj z
  exact (DFunLike.congr_fun hspec v).symm.trans (DFunLike.congr_fun hA v)

/-- Uniqueness characterization of `derivRatioMatrix`. -/
theorem derivRatioMatrix_eq_of_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} {a : E} (hsurj : Function.Surjective (fderiv ℝ g a))
    {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : fderiv ℝ f a = (ofComplexMatrix M).comp (fderiv ℝ g a)) :
    derivRatioMatrix f g a = M := by
  rw [derivRatioMatrix_def, derivRatio_eq_of_comp hsurj hM, toComplexMatrix_ofComplexMatrix]

/-- At a common simple zero, `derivRatio f g a` is a bijective real-linear endomorphism of `ℂ`. -/
theorem derivRatio_bijective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℂ}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hfs : HasComplexSimpleZeros f Ω) (hgs : HasComplexSimpleZeros g Ω)
    (hzero : zeroSet f Ω = zeroSet g Ω) {a : E} (ha : a ∈ Ω) (hfa : f a = 0) :
    Function.Bijective (derivRatio f g a) := by
  have hcomp := fderiv_eq_derivRatio_comp hΩ hf hg hfs hgs hzero ha hfa
  have hsurj : Function.Surjective (derivRatio f g a) := by
    intro w
    obtain ⟨v, hv⟩ := hfs a ha hfa w
    exact ⟨fderiv ℝ g a v, by simpa [hcomp] using hv⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- At a common simple zero, `derivRatioMatrix f g a` is an invertible `2 × 2` real matrix. -/
theorem isUnit_derivRatioMatrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℂ}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hfs : HasComplexSimpleZeros f Ω) (hgs : HasComplexSimpleZeros g Ω)
    (hzero : zeroSet f Ω = zeroSet g Ω) {a : E} (ha : a ∈ Ω) (hfa : f a = 0) :
    IsUnit (derivRatioMatrix f g a) :=
  (isUnit_toComplexMatrix_iff_bijective _).mpr
    (derivRatio_bijective hΩ hf hg hfs hgs hzero ha hfa)

/-- Coordinate invariance of `derivRatio`: pulling back `f` and `g` along a differentiable map `Φ`
with surjective derivative at `a'` preserves `derivRatio`. -/
theorem derivRatio_comp_diffeo {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℂ}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hfs : HasComplexSimpleZeros f Ω) (hgs : HasComplexSimpleZeros g Ω)
    (hzero : zeroSet f Ω = zeroSet g Ω)
    {Φ : E' → E} {a' : E'} (hΦ : DifferentiableAt ℝ Φ a')
    (hΦ_surj : Function.Surjective (fderiv ℝ Φ a'))
    (hΦa : Φ a' ∈ Ω) (hfa : f (Φ a') = 0) :
    derivRatio (f ∘ Φ) (g ∘ Φ) a' = derivRatio f g (Φ a') := by
  have hga : g (Φ a') = 0 := ((zeroSet_eq_iff.mp hzero) (Φ a') hΦa).mp hfa
  have hf_diff : DifferentiableAt ℝ f (Φ a') :=
    (hf.contDiffAt (hΩ.mem_nhds hΦa)).differentiableAt one_ne_zero
  have hg_diff : DifferentiableAt ℝ g (Φ a') :=
    (hg.contDiffAt (hΩ.mem_nhds hΦa)).differentiableAt one_ne_zero
  have hcomp_f : fderiv ℝ (f ∘ Φ) a' = (fderiv ℝ f (Φ a')).comp (fderiv ℝ Φ a') :=
    fderiv_comp a' hf_diff hΦ
  have hcomp_g : fderiv ℝ (g ∘ Φ) a' = (fderiv ℝ g (Φ a')).comp (fderiv ℝ Φ a') :=
    fderiv_comp a' hg_diff hΦ
  have hsurj_gΦ : Function.Surjective (fderiv ℝ (g ∘ Φ) a') := by
    rw [hcomp_g]
    exact (hgs (Φ a') hΦa hga).comp hΦ_surj
  apply derivRatio_eq_of_comp hsurj_gΦ
  rw [hcomp_f, hcomp_g, ← ContinuousLinearMap.comp_assoc,
    ← fderiv_eq_derivRatio_comp hΩ hf hg hfs hgs hzero hΦa hfa]

/-- Coordinate invariance of `derivRatioMatrix`. -/
theorem derivRatioMatrix_comp_diffeo {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℂ}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hfs : HasComplexSimpleZeros f Ω) (hgs : HasComplexSimpleZeros g Ω)
    (hzero : zeroSet f Ω = zeroSet g Ω)
    {Φ : E' → E} {a' : E'} (hΦ : DifferentiableAt ℝ Φ a')
    (hΦ_surj : Function.Surjective (fderiv ℝ Φ a'))
    (hΦa : Φ a' ∈ Ω) (hfa : f (Φ a') = 0) :
    derivRatioMatrix (f ∘ Φ) (g ∘ Φ) a' = derivRatioMatrix f g (Φ a') := by
  rw [derivRatioMatrix_def, derivRatioMatrix_def,
    derivRatio_comp_diffeo hΩ hf hg hfs hgs hzero hΦ hΦ_surj hΦa hfa]

/-- Complex linearity relation: `f` and `g` are complex linearly related on `Ω` if
`derivRatioMatrix f g a` is a scaled rotation at every zero `a ∈ Ω` of `f`. -/
def ComplexLinearlyRelated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set E) (f g : E → ℂ) : Prop :=
  ∀ a ∈ Ω, f a = 0 → IsScaledRotation (derivRatioMatrix f g a)

/-- Unfolding lemma for `ComplexLinearlyRelated`. -/
@[simp, grind =]
theorem complexLinearlyRelated_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {f g : E → ℂ} :
    ComplexLinearlyRelated Ω f g ↔
      ∀ a ∈ Ω, f a = 0 → IsScaledRotation (derivRatioMatrix f g a) := Iff.rfl

/-- Characterization of `ComplexLinearlyRelated`: for `C¹` functions with simple zeros and a
common zero set, `f` and `g` are complex linearly related iff at every common zero `a ∈ Ω`,
`fderiv ℝ f a` is a complex scalar multiple of `fderiv ℝ g a`. -/
theorem complexLinearlyRelated_iff_exists_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℂ}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hfs : HasComplexSimpleZeros f Ω) (hgs : HasComplexSimpleZeros g Ω)
    (hzero : zeroSet f Ω = zeroSet g Ω) :
    ComplexLinearlyRelated Ω f g ↔
      ∀ a ∈ Ω, f a = 0 → ∃ c : ℂ, fderiv ℝ f a = c • fderiv ℝ g a := by
  constructor
  · intro hclr a ha hfa
    obtain ⟨c, hc⟩ := (isScaledRotation_iff_mulLeft _).mp (hclr a ha hfa)
    refine ⟨c, ?_⟩
    have hcomp := fderiv_eq_derivRatio_comp hΩ hf hg hfs hgs hzero ha hfa
    ext v
    have h1 := DFunLike.congr_fun hcomp v
    have h2 : derivRatio f g a (fderiv ℝ g a v) = c * fderiv ℝ g a v := by
      simpa [derivRatioMatrix_def] using hc (fderiv ℝ g a v)
    simpa [h2] using h1
  · intro hmul a ha hfa
    have hga : g a = 0 := ((zeroSet_eq_iff.mp hzero) a ha).mp hfa
    obtain ⟨c, hc⟩ := hmul a ha hfa
    have hcomp : fderiv ℝ f a = (c • ContinuousLinearMap.id ℝ ℂ).comp (fderiv ℝ g a) := by
      ext v
      simpa using DFunLike.congr_fun hc v
    have hratio : derivRatio f g a = c • ContinuousLinearMap.id ℝ ℂ :=
      derivRatio_eq_of_comp (hgs a ha hga) hcomp
    rw [derivRatioMatrix_def, hratio, toComplexMatrix_complexSmul]
    exact isScaledRotation_scaledRotationMatrix c.re c.im

/-- At a common simple zero of complex linearly related `C¹` functions, the complex multiplier
relating `Df` and `Dg` is nonzero. -/
theorem complex_multiplier_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} {Ω : Set E} (hfs : HasComplexSimpleZeros f Ω)
    {a : E} (ha : a ∈ Ω) (hfa : f a = 0) {c : ℂ} (hc : fderiv ℝ f a = c • fderiv ℝ g a) :
    c ≠ 0 := by
  intro hc0
  rw [hc0, zero_smul] at hc
  obtain ⟨v, hv⟩ := hfs a ha hfa (1 : ℂ)
  simp [hc] at hv

end Papers.arxiv_2602_09958
