module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Fradelizi, Auttawich Manui, Cheikh
   Saliou Ndiaye, Artem Zvavitch, "Volume and Projection Inequalities II: Determinants and
   $L_p$-Sums", arXiv:2608.24081, https://arxiv.org/abs/2608.24081. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LegendreDuality
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2608_24081.DualityMap
public import Papers.arxiv_2608_24081.ZonoidDefs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real

/-!
# Planar Vertical Chord Lengths and Legendre–Fenchel Duality for $L_p$-Zonotopes

This module formalizes the planar vertical chord-length representation and the monotonicity of
the normalized chord-length ratio for $L_p$-zonotopes (`lem:chord-speed-planar-section`) from
Section 2.2 of *Volume and Projection Inequalities II: Determinants and $L_p$-Sums*
(`arXiv:2608.24081`):

1. **Planar coordinates and vertical chord slices (`e₀`, `e₁`, `vec2`, `chordSlice`, `chordLen`)**:
   vertical sections $\{y \in \mathbb{R} : (x, y) \in K\}$, their 1D Lebesgue lengths, Fubini
   volume integration `volume_real_eq_integral_chordLen`, and exact equivalence between support
   normalization $h_K(e_1) = 1$ and horizontal projection length $|P_{\mathbb{R} e_1} K| = 2$ for
   origin-symmetric convex bodies (`projArea_e1_eq_two_mul_innerSupportFun_e0`).
2. **Legendre–Fenchel conjugate representation (`supportSectionFun`,
   `chordSlice_eq_Icc_fenchelConjugate`, `chordLen_eq_neg_fenchelConjugate`)**: for an
   origin-symmetric planar convex body $K$ with $h_K(e_1) = 1$,
   $L(x) = -H^*(x) - H^*(-x)$ where $H(s) = h_K(s, 1)$, yielding continuity of $L$ on $(-1, 1)$
   (`continuousOn_chordLen_Ioo`).
3. **Strict convexity, differentiability, and differential inequality for $L_p$-zonotopes**: for
   $1 < p \le 2$ with Hölder conjugate $q$ and linearly independent coordinate vectors $a, b$,
   $H(s) = \|sa + b\|_p$ is globally differentiable and strictly convex with $(-1, 1) \subseteq
   \mathrm{range}(H')$. Applying `StrictConvexOn.hasGradientAt_fenchelConjugate_toReal` and
   `dualityMap_holder_bound` gives $-L'(x) \ge x^{q-1}(L(x) - x L'(x))$ on $(0, 1)$, hence
   `antitoneOn_chordLen_div_lpZonotope` on $[0, 1)$.

## Main declarations

- `Papers.arxiv_2608_24081.e₀`, `Papers.arxiv_2608_24081.e₁`,
  `Papers.arxiv_2608_24081.vec2`, `Papers.arxiv_2608_24081.e₀_def`,
  `Papers.arxiv_2608_24081.e₁_def`, `Papers.arxiv_2608_24081.inner_e₀_e₁`
- `Papers.arxiv_2608_24081.chordSlice`, `Papers.arxiv_2608_24081.chordLen`
- `Papers.arxiv_2608_24081.volume_real_eq_integral_chordLen`
- `Papers.arxiv_2608_24081.projArea_e1_eq_two_of_innerSupportFun_e0`
- `Papers.arxiv_2608_24081.supportSectionFun`,
  `Papers.arxiv_2608_24081.chordSlice_eq_Icc_fenchelConjugate`,
  `Papers.arxiv_2608_24081.chordLen_eq_neg_fenchelConjugate`,
  `Papers.arxiv_2608_24081.continuousOn_chordLen_Ioo`
- `Papers.arxiv_2608_24081.antitoneOn_chordLen_div_lpZonotope`

## Source correspondence

- Section 2.2 (`lem:chord-speed-planar-section`, `eq:chord-speed-monotone`):
  `chordSlice`, `chordLen`, `chordLen_eq_neg_fenchelConjugate`,
  `antitoneOn_chordLen_div_lpZonotope`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2608_24081

/-! ### Planar coordinates and vertical chord slices -/

/-- The first standard basis vector $e_1 = (1, 0)$ in `EuclideanSpace ℝ (Fin 2)`. -/
def e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- The second standard basis vector $e_2 = (0, 1)$ in `EuclideanSpace ℝ (Fin 2)`. -/
def e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Constructs the planar point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `e₀`. -/
theorem e₀_def : e₀ = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by rfl

/-- Definitional unfolding of `e₁`. -/
theorem e₁_def : e₁ = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by rfl

/-- Definitional unfolding of `vec2`. -/
theorem vec2_def (x y : ℝ) : vec2 x y = WithLp.toLp 2 ![x, y] := by rfl

/-- Coordinates of `e₀`. -/
@[simp]
theorem e₀_apply (i : Fin 2) : e₀ i = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp [e₀_def]

/-- Coordinates of `e₁`. -/
@[simp]
theorem e₁_apply (i : Fin 2) : e₁ i = if i = 1 then 1 else 0 := by
  fin_cases i <;> simp [e₁_def]

/-- First coordinate of `vec2 x y`. -/
@[simp]
theorem vec2_zero (x y : ℝ) : vec2 x y 0 = x := by
  rw [vec2_def]; simp

/-- Second coordinate of `vec2 x y`. -/
@[simp]
theorem vec2_one (x y : ℝ) : vec2 x y 1 = y := by
  rw [vec2_def]; simp

/-- Negation formula for `vec2`. -/
@[simp]
theorem vec2_neg (x y : ℝ) : -vec2 x y = vec2 (-x) (-y) := by
  ext i; fin_cases i <;> simp

/-- Addition formula for `vec2`. -/
@[simp]
theorem vec2_add (x₁ y₁ x₂ y₂ : ℝ) : vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> simp

/-- Scalar multiplication formula for `vec2`. -/
@[simp]
theorem vec2_smul (c x y : ℝ) : c • vec2 x y = vec2 (c * x) (c * y) := by
  ext i; fin_cases i <;> simp

/-- Expansion of any vector in `EuclideanSpace ℝ (Fin 2)` via `vec2`. -/
theorem eq_vec2 (v : EuclideanSpace ℝ (Fin 2)) : v = vec2 (v 0) (v 1) := by
  ext i; fin_cases i <;> simp

/-- Basis expansion `vec2 x y = x • e₀ + y • e₁`. -/
theorem vec2_eq_add_smul (x y : ℝ) : vec2 x y = x • e₀ + y • e₁ := by
  ext i; fin_cases i <;> simp

/-- Inner product of a planar vector with `vec2 s t`. -/
@[simp]
theorem inner_vec2 (v : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    ⟪v, vec2 s t⟫ = v 0 * s + v 1 * t := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

/-- Inner product of two `vec2` vectors. -/
theorem inner_vec2_vec2 (x y s t : ℝ) : ⟪vec2 x y, vec2 s t⟫ = x * s + y * t := by
  simp

/-- Inner product with `e₀` extracts the first coordinate. -/
@[simp]
theorem inner_e₀ (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, e₀⟫ = v 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

/-- Inner product with `e₁` extracts the second coordinate. -/
@[simp]
theorem inner_e₁ (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, e₁⟫ = v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

/-- Unit norm of `e₀`. -/
@[simp]
theorem norm_e₀ : ‖e₀‖ = 1 := by
  simp [e₀_def]

/-- Unit norm of `e₁`. -/
@[simp]
theorem norm_e₁ : ‖e₁‖ = 1 := by
  simp [e₁_def]

/-- Orthogonality of `e₀` and `e₁`. -/
theorem inner_e₀_e₁ : ⟪e₀, e₁⟫ = 0 := by
  simp

/-- Vertical slice `{y : ℝ | (x, y) ∈ K}` of a planar convex body `K`. -/
def chordSlice (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (x : ℝ) : Set ℝ :=
  {y : ℝ | vec2 x y ∈ (K : Set (EuclideanSpace ℝ (Fin 2)))}

/-- Definitional unfolding of `chordSlice`. -/
theorem chordSlice_def (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (x : ℝ) :
    chordSlice K x = {y : ℝ | vec2 x y ∈ (K : Set (EuclideanSpace ℝ (Fin 2)))} := by rfl

/-- Membership characterization for `chordSlice`. -/
@[simp]
theorem mem_chordSlice {K : ConvexBody (EuclideanSpace ℝ (Fin 2))} {x y : ℝ} :
    y ∈ chordSlice K x ↔ vec2 x y ∈ K := Iff.rfl

/-- Length of the vertical chord `{y : ℝ | (x, y) ∈ K}` of a planar convex body `K`. -/
def chordLen (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (x : ℝ) : ℝ :=
  volume.real (chordSlice K x)

/-- Definitional unfolding of `chordLen`. -/
theorem chordLen_def (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (x : ℝ) :
    chordLen K x = volume.real (chordSlice K x) := by rfl

/-- Nonnegativity of `chordLen`. -/
theorem chordLen_nonneg (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (x : ℝ) :
    0 ≤ chordLen K x :=
  measureReal_nonneg

/-- Every vertical slice of a planar convex body is compact. -/
theorem isCompact_chordSlice (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (x : ℝ) :
    IsCompact (chordSlice K x) := by
  have hiso : Isometry (fun y : ℝ ↦ vec2 x y) := Isometry.of_dist_eq fun y₁ y₂ ↦ by
    rw [dist_eq_norm, Real.dist_eq, show vec2 x y₁ - vec2 x y₂ = (y₁ - y₂) • e₁ by
      ext i; fin_cases i <;> simp, norm_smul, norm_e₁, mul_one, Real.norm_eq_abs]
  exact hiso.isClosedEmbedding.isCompact_preimage K.isCompact

/-- Every vertical slice of a planar convex body is convex. -/
theorem convex_chordSlice (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (x : ℝ) :
    Convex ℝ (chordSlice K x) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  change vec2 x (a * y₁ + b * y₂) ∈ (K : Set (EuclideanSpace ℝ (Fin 2)))
  have hcomb : vec2 x (a * y₁ + b * y₂) = a • vec2 x y₁ + b • vec2 x y₂ := by
    ext i; fin_cases i
    · change vec2 x (a * y₁ + b * y₂) 0 = (a • vec2 x y₁ + b • vec2 x y₂) 0
      simp only [vec2_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination x * hab.symm
    · change vec2 x (a * y₁ + b * y₂) 1 = (a • vec2 x y₁ + b • vec2 x y₂) 1
      simp only [vec2_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hcomb]
  exact K.convex hy₁ hy₂ ha hb hab

/-- Negation symmetry of vertical slices for origin-symmetric bodies. -/
theorem chordSlice_neg (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (hsymm : -K = K) (x : ℝ) :
    chordSlice K (-x) = -chordSlice K x := by
  ext y
  simp only [mem_chordSlice, Set.mem_neg]
  have hmem : ∀ v : EuclideanSpace ℝ (Fin 2), v ∈ K → -v ∈ K := fun v hv ↦ by
    have : -v ∈ -K := by simpa using hv
    rwa [hsymm] at this
  constructor
  · intro h
    simpa [vec2_neg] using hmem (vec2 (-x) y) h
  · intro h
    simpa [vec2_neg] using hmem (vec2 x (-y)) h

/-- Evenness of `chordLen` for origin-symmetric bodies. -/
theorem chordLen_neg (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (hsymm : -K = K) (x : ℝ) :
    chordLen K (-x) = chordLen K x := by
  rw [chordLen_def, chordLen_def, chordSlice_neg K hsymm x, measureReal_def, measureReal_def,
    Measure.measure_neg]

private lemma neg_mem_of_neg_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ConvexBody E} (hsymm : -K = K) {v : E} (hv : v ∈ K) : -v ∈ K := by
  have : -v ∈ -K := by simpa using hv
  rwa [hsymm] at this

private lemma innerSupportFun_neg_of_neg_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ConvexBody E} (hsymm : -K = K) (u : E) :
    K.innerSupportFun (-u) = K.innerSupportFun u := by
  have h := congrArg (fun C : ConvexBody E ↦ C.innerSupportFun u) hsymm
  rw [ConvexBody.innerSupportFun_def, ConvexBody.innerSupportFun_def, ConvexBody.coe_neg] at h
  have himg : (fun x : E ↦ ⟪x, u⟫) '' (-(K : Set E)) = (fun x : E ↦ ⟪x, -u⟫) '' (K : Set E) := by
    ext r
    simp only [Set.mem_image, Set.mem_neg]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, hx, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, by simpa using hx, by simp⟩
  rw [ConvexBody.innerSupportFun_def, ← himg]
  simpa [ConvexBody.innerSupportFun_def] using h

private lemma zero_mem_of_neg_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ConvexBody E} (hsymm : -K = K) : (0 : E) ∈ K := by
  obtain ⟨v, hv⟩ := K.nonempty
  have hnv : -v ∈ K := neg_mem_of_neg_eq hsymm hv
  have hcomb := K.convex hv hnv (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hz : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) = 0 := by
    rw [smul_neg, ← sub_eq_add_neg, sub_self]
  rwa [hz] at hcomb

/-- Outside `[-1, 1]`, every vertical slice of an origin-symmetric body with `h_K(e₀) = 1` is
empty. -/
theorem chordSlice_eq_empty_of_abs_gt (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hsymm : -K = K) (he₀ : K.innerSupportFun e₀ = 1) {x : ℝ} (hx : 1 < |x|) :
    chordSlice K x = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  have h1 : x ≤ 1 := by
    have := K.inner_le_innerSupportFun e₀ hy
    simpa [he₀] using this
  have h2 : -x ≤ 1 := by
    have := K.inner_le_innerSupportFun e₀ (neg_mem_of_neg_eq hsymm hy)
    simpa [vec2_neg, he₀] using this
  exact not_le_of_gt hx (abs_le.mpr ⟨by linarith, h1⟩)

/-- Outside `[-1, 1]`, `chordLen K x = 0` when `-K = K` and `K.innerSupportFun e₀ = 1`. -/
theorem chordLen_eq_zero_of_abs_gt (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hsymm : -K = K) (he₀ : K.innerSupportFun e₀ = 1) {x : ℝ} (hx : 1 < |x|) :
    chordLen K x = 0 := by
  rw [chordLen_def, chordSlice_eq_empty_of_abs_gt K hsymm he₀ hx, measureReal_empty]

private lemma volume_eq_lintegral_chordSlice (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    volume (K : Set (EuclideanSpace ℝ (Fin 2))) = ∫⁻ x : ℝ, volume (chordSlice K x) := by
  let φ : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmp : MeasurePreserving φ volume volume :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)).symm _
  have hK_meas : MeasurableSet (K : Set (EuclideanSpace ℝ (Fin 2))) := K.isClosed.measurableSet
  rw [← hmp.measure_preimage hK_meas.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply (hK_meas.preimage hmp.measurable)]
  refine lintegral_congr fun x ↦ ?_
  congr 1

/-- Fubini chord-length formula for the area of an origin-symmetric planar convex body with
`K.innerSupportFun e₀ = 1`. -/
theorem volume_real_eq_integral_chordLen (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hsymm : -K = K) (he₀ : K.innerSupportFun e₀ = 1) :
    volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) =
      ∫ x in Set.Icc (-1 : ℝ) 1, chordLen K x := by
  let φ : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hK_meas : MeasurableSet (K : Set (EuclideanSpace ℝ (Fin 2))) := K.isClosed.measurableSet
  have hslice_meas : Measurable (fun x : ℝ ↦ volume (chordSlice K x)) := by
    have hpre_meas : MeasurableSet (φ ⁻¹' (K : Set (EuclideanSpace ℝ (Fin 2)))) :=
      hK_meas.preimage φ.measurable
    have heq : (fun x : ℝ ↦ volume (chordSlice K x)) =
        fun x : ℝ ↦ volume (Prod.mk x ⁻¹' (φ ⁻¹' (K : Set (EuclideanSpace ℝ (Fin 2))))) := by
      funext x
      congr 1
    rw [heq]
    exact measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hpre_meas
  have hchord_meas : Measurable (chordLen K) :=
    ENNReal.measurable_toReal.comp hslice_meas
  have hvol_eq : volume (K : Set (EuclideanSpace ℝ (Fin 2))) =
      ∫⁻ x in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (chordLen K x) := by
    rw [volume_eq_lintegral_chordSlice]
    have h_ind : (fun x : ℝ ↦ volume (chordSlice K x)) =
        (Set.Icc (-1 : ℝ) 1).indicator (fun x ↦ ENNReal.ofReal (chordLen K x)) := by
      funext x
      by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hx, chordLen_def, measureReal_def,
          ENNReal.ofReal_toReal (isCompact_chordSlice K x).measure_lt_top.ne]
      · rw [Set.indicator_of_notMem hx]
        have habs : 1 < |x| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
          rcases hx with hx | hx <;> [exact lt_abs.mpr (Or.inr (by linarith));
            exact lt_abs.mpr (Or.inl hx)]
        rw [chordSlice_eq_empty_of_abs_gt K hsymm he₀ habs, measure_empty]
    rw [h_ind, lintegral_indicator measurableSet_Icc]
  rw [measureReal_def, hvol_eq,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ chordLen_nonneg K x) hchord_meas.aestronglyMeasurable]

/-- Exact relation `K.projArea e₁ = 2 * K.innerSupportFun e₀` for origin-symmetric planar bodies.
-/
theorem projArea_e1_eq_two_mul_innerSupportFun_e0
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (hsymm : -K = K) :
    K.projArea e₁ = 2 * K.innerSupportFun e₀ := by
  have h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K := zero_mem_of_neg_eq hsymm
  have hh₀ : 0 ≤ K.innerSupportFun e₀ := by
    simpa using K.inner_le_innerSupportFun e₀ h0K
  have horth_mem : ∀ t : ℝ, t • e₀ ∈ (ℝ ∙ e₁)ᗮ := fun t ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_smul_right,
      real_inner_comm, inner_e₀_e₁, mul_zero]
  let ψ : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ e₁)ᗮ :=
    { toFun := fun t ↦ ⟨t • e₀, horth_mem t⟩
      map_add' := fun t₁ t₂ ↦ Subtype.ext (add_smul t₁ t₂ e₀)
      map_smul' := fun c t ↦ Subtype.ext (by simp [smul_smul])
      invFun := fun y ↦ (y : EuclideanSpace ℝ (Fin 2)) 0
      left_inv := fun t ↦ by simp
      right_inv := fun y ↦ by
        apply Subtype.ext
        have hy1 : (y : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
          have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
          rw [real_inner_comm, inner_e₁] at h
          exact h
        ext i; fin_cases i <;> simp [hy1]
      norm_map' := fun t ↦ by
        change ‖t • e₀‖ = ‖t‖
        rw [norm_smul, norm_e₀, mul_one, Real.norm_eq_abs] }
  have hpre : ψ ⁻¹' (Subtype.val ⁻¹' ((ℝ ∙ e₁)ᗮ.starProjection '' (K : Set _)) :
      Set (ℝ ∙ e₁)ᗮ) = Set.Icc (-K.innerSupportFun e₀) (K.innerSupportFun e₀) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_Icc]
    have hstar : ∀ x : EuclideanSpace ℝ (Fin 2),
        (ℝ ∙ e₁)ᗮ.starProjection x = (x 0) • e₀ := fun x ↦ by
      have he₀_orth : e₀ ∈ (ℝ ∙ e₁)ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
        exact inner_e₀_e₁
      conv_lhs => rw [eq_vec2 x, vec2_eq_add_smul]
      rw [map_add, map_smul, map_smul,
        Submodule.starProjection_eq_self_iff.mpr he₀_orth,
        Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
    constructor
    · rintro ⟨x, hx, hx_eq⟩
      have hx0 : x 0 = t := by
        have hval : (x 0) • e₀ = t • e₀ := by
          simpa [ψ, hstar x] using hx_eq
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hval
        simpa using this
      have hle : x 0 ≤ K.innerSupportFun e₀ := by
        simpa using K.inner_le_innerSupportFun e₀ hx
      have hge : -K.innerSupportFun e₀ ≤ x 0 := by
        have := K.inner_le_innerSupportFun e₀ (neg_mem_of_neg_eq hsymm hx)
        simp only [PiLp.neg_apply, inner_e₀] at this
        linarith
      exact ⟨hx0 ▸ hge, hx0 ▸ hle⟩
    · rintro ⟨ht1, ht2⟩
      obtain ⟨w, hw, hw0⟩ := K.exists_mem_inner_eq_innerSupportFun e₀
      have hw_zero : w 0 = K.innerSupportFun e₀ := by simpa using hw0
      have hnw : -w ∈ K := neg_mem_of_neg_eq hsymm hw
      rcases hh₀.eq_or_lt with hh0_eq | hh0_pos
      · have ht0 : t = 0 := by linarith
        refine ⟨0, h0K, ?_⟩
        simp [ψ, hstar, ht0]
      · set a : ℝ := (K.innerSupportFun e₀ + t) / (2 * K.innerSupportFun e₀)
        set b : ℝ := (K.innerSupportFun e₀ - t) / (2 * K.innerSupportFun e₀)
        have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
        have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
        have hab : a + b = 1 := by
          dsimp only [a, b]
          field_simp [hh0_pos.ne']
          ring
        refine ⟨a • w + b • (-w), K.convex hw hnw ha hb hab, ?_⟩
        have hcoord : (a • w + b • (-w)) 0 = t := by
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, hw_zero]
          dsimp only [a, b]
          field_simp [hh0_pos.ne']
          ring
        rw [hstar, hcoord]
        rfl
  rw [ConvexBody.projArea_def, norm_e₁, one_mul, measureReal_def,
    ← ψ.measurePreserving.measure_preimage_equiv (f := ψ.toMeasurableEquiv),
    show ⇑ψ.toMeasurableEquiv = ⇑ψ from rfl, hpre, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]
  ring

/-- For an origin-symmetric planar convex body, `K.innerSupportFun e₀ = 1` implies
`K.projArea e₁ = 2`. -/
theorem projArea_e1_eq_two_of_innerSupportFun_e0
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (hsymm : -K = K)
    (he₀ : K.innerSupportFun e₀ = 1) : K.projArea e₁ = 2 := by
  rw [projArea_e1_eq_two_mul_innerSupportFun_e0 K hsymm, he₀, mul_one]

/-- For an origin-symmetric planar convex body, `K.innerSupportFun e₀ = 1` if and only if
`K.projArea e₁ = 2`. -/
theorem innerSupportFun_e0_eq_one_iff_projArea_e1_eq_two
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (hsymm : -K = K) :
    K.innerSupportFun e₀ = 1 ↔ K.projArea e₁ = 2 := by
  rw [projArea_e1_eq_two_mul_innerSupportFun_e0 K hsymm]
  constructor <;> intro h <;> linarith

/-! ### Legendre–Fenchel conjugate representation of `chordSlice` and `chordLen` -/

/-- Support section function $H(s) = h_K(s, 1)$ of a planar convex body `K`. -/
def supportSectionFun (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (s : ℝ) : ℝ :=
  K.innerSupportFun (vec2 s 1)

/-- Definitional unfolding of `supportSectionFun`. -/
theorem supportSectionFun_def (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (s : ℝ) :
    supportSectionFun K s = K.innerSupportFun (vec2 s 1) := by rfl

/-- Pointwise evaluation of `supportSectionFun`. -/
@[simp]
theorem supportSectionFun_apply (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (s : ℝ) :
    supportSectionFun K s = K.innerSupportFun (vec2 s 1) := by rfl

/-- For an origin-symmetric planar body with `K.innerSupportFun e₀ = 1`, every vertical slice
at `x ∈ [-1, 1]` is nonempty. -/
theorem chordSlice_nonempty_of_mem_Icc (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hsymm : -K = K) (he₀ : K.innerSupportFun e₀ = 1) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (chordSlice K x).Nonempty := by
  obtain ⟨w, hw, hw0⟩ := K.exists_mem_inner_eq_innerSupportFun e₀
  have hw0' : w 0 = 1 := by simpa [he₀] using hw0
  have hnw : -w ∈ K := neg_mem_of_neg_eq hsymm hw
  set a : ℝ := (1 + x) / 2
  set b : ℝ := (1 - x) / 2
  have ha : 0 ≤ a := div_nonneg (by linarith [hx.1]) (by norm_num)
  have hb : 0 ≤ b := div_nonneg (by linarith [hx.2]) (by norm_num)
  have hab : a + b = 1 := by dsimp only [a, b]; ring
  refine ⟨(a - b) * w 1, ?_⟩
  change vec2 x ((a - b) * w 1) ∈ (K : Set (EuclideanSpace ℝ (Fin 2)))
  have heq : vec2 x ((a - b) * w 1) = a • w + b • (-w) := by
    ext i; fin_cases i
    · change vec2 x ((a - b) * w 1) 0 = (a • w + b • (-w)) 0
      simp only [vec2_zero, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, hw0']
      dsimp only [a, b]; ring
    · change vec2 x ((a - b) * w 1) 1 = (a • w + b • (-w)) 1
      simp only [vec2_one, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
      ring
  rw [heq]
  exact K.convex hw hnw ha hb hab

/-- The Fenchel conjugate of `supportSectionFun K` never takes the value `⊥`. -/
theorem fenchelConjugate_supportSectionFun_ne_bot
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (x : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun s ↦ (supportSectionFun K s : EReal)) x ≠ ⊥ :=
  TauCeti.fenchelConjugate_ne_bot (B := innerₗ ℝ)
    (f := fun s ↦ (supportSectionFun K s : EReal)) (x := 0) (EReal.coe_ne_top _) x

/-- The Fenchel conjugate of `supportSectionFun K` is finite (`≠ ⊤`) on `[-1, 1]` when `-K = K`
and `K.innerSupportFun e₀ = 1`. -/
theorem fenchelConjugate_supportSectionFun_ne_top
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (hsymm : -K = K)
    (he₀ : K.innerSupportFun e₀ = 1) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun s ↦ (supportSectionFun K s : EReal)) x ≠ ⊤ := by
  obtain ⟨y₀, hy₀⟩ := chordSlice_nonempty_of_mem_Icc K hsymm he₀ hx
  have hle : TauCeti.fenchelConjugate (innerₗ ℝ) (fun s ↦ (supportSectionFun K s : EReal)) x ≤
      ((-y₀ : ℝ) : EReal) := by
    refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun s ↦ ?_
    have hsup : ⟪vec2 x y₀, vec2 s 1⟫ ≤ K.innerSupportFun (vec2 s 1) :=
      K.inner_le_innerSupportFun (vec2 s 1) hy₀
    simp only [inner_vec2, vec2_zero, vec2_one, mul_one] at hsup
    have hmul : (innerₗ ℝ s x : ℝ) = s * x := by simp [mul_comm]
    rw [← EReal.coe_sub]
    refine EReal.coe_le_coe_iff.mpr ?_
    rw [hmul, supportSectionFun_apply]
    linarith
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle

/-- Exact interval representation of `chordSlice K x` via the Fenchel conjugate of
`supportSectionFun K` for `x ∈ [-1, 1]`. -/
theorem chordSlice_eq_Icc_fenchelConjugate
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (hsymm : -K = K)
    (he₀ : K.innerSupportFun e₀ = 1) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    chordSlice K x = Set.Icc
      ((TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun s ↦ (supportSectionFun K s : EReal)) (-x)).toReal)
      (-(TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun s ↦ (supportSectionFun K s : EReal)) x).toReal) := by
  let fstar : ℝ → EReal :=
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun s ↦ (supportSectionFun K s : EReal))
  have hnx : -x ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hbot_x : fstar x ≠ ⊥ := fenchelConjugate_supportSectionFun_ne_bot K x
  have htop_x : fstar x ≠ ⊤ := fenchelConjugate_supportSectionFun_ne_top K hsymm he₀ hx
  have hbot_nx : fstar (-x) ≠ ⊥ := fenchelConjugate_supportSectionFun_ne_bot K (-x)
  have htop_nx : fstar (-x) ≠ ⊤ := fenchelConjugate_supportSectionFun_ne_top K hsymm he₀ hnx
  ext y
  simp only [mem_chordSlice, Set.mem_Icc]
  constructor
  · intro hy
    have hupper : fstar x ≤ ((-y : ℝ) : EReal) := by
      refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun s ↦ ?_
      have hsup : ⟪vec2 x y, vec2 s 1⟫ ≤ K.innerSupportFun (vec2 s 1) :=
        K.inner_le_innerSupportFun (vec2 s 1) hy
      simp only [inner_vec2, vec2_zero, vec2_one, mul_one] at hsup
      have hmul : (innerₗ ℝ s x : ℝ) = s * x := by simp [mul_comm]
      rw [← EReal.coe_sub]
      refine EReal.coe_le_coe_iff.mpr ?_
      rw [hmul, supportSectionFun_apply]
      linarith
    have hlower : fstar (-x) ≤ (y : EReal) := by
      refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun s ↦ ?_
      have hsup : ⟪-vec2 x y, vec2 s 1⟫ ≤ K.innerSupportFun (vec2 s 1) :=
        K.inner_le_innerSupportFun (vec2 s 1) (neg_mem_of_neg_eq hsymm hy)
      simp only [vec2_neg, inner_vec2, vec2_zero, vec2_one, mul_one] at hsup
      have hmul : (innerₗ ℝ s (-x) : ℝ) = s * (-x) := by simp [mul_comm]
      rw [← EReal.coe_sub]
      refine EReal.coe_le_coe_iff.mpr ?_
      rw [hmul, supportSectionFun_apply]
      linarith
    have h1 : (fstar x).toReal ≤ -y := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop_x hbot_x]
      exact hupper
    have h2 : (fstar (-x)).toReal ≤ y := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop_nx hbot_nx]
      exact hlower
    exact ⟨h2, by linarith⟩
  · rintro ⟨hlower, hupper⟩
    rw [← SetLike.mem_coe, Convex.mem_iff_forall_inner_le_supportFun K.isClosed K.convex
      K.nonempty K.isCompact.isBounded]
    intro u
    rw [Convex.supportFun_eq_innerSupportFun]
    have hx_le : ∀ s : ℝ, s * x + y ≤ supportSectionFun K s := fun s ↦ by
      have hsub := TauCeti.sub_le_fenchelConjugate (B := innerₗ ℝ)
        (fun t ↦ (supportSectionFun K t : EReal)) s x
      have hsub' : ((⟪s, x⟫ : ℝ) : EReal) - (supportSectionFun K s : EReal) ≤ fstar x := hsub
      rw [← EReal.coe_toReal htop_x hbot_x, ← EReal.coe_sub] at hsub'
      have hreal : ⟪s, x⟫ - supportSectionFun K s ≤ (fstar x).toReal :=
        EReal.coe_le_coe_iff.mp hsub'
      have hmul : ⟪s, x⟫ = s * x := by simp [mul_comm]
      linarith
    have hnx_le : ∀ s : ℝ, s * (-x) - y ≤ supportSectionFun K s := fun s ↦ by
      have hsub := TauCeti.sub_le_fenchelConjugate (B := innerₗ ℝ)
        (fun t ↦ (supportSectionFun K t : EReal)) s (-x)
      have hsub' : ((⟪s, -x⟫ : ℝ) : EReal) - (supportSectionFun K s : EReal) ≤ fstar (-x) := hsub
      rw [← EReal.coe_toReal htop_nx hbot_nx, ← EReal.coe_sub] at hsub'
      have hreal : ⟪s, -x⟫ - supportSectionFun K s ≤ (fstar (-x)).toReal :=
        EReal.coe_le_coe_iff.mp hsub'
      have hmul : ⟪s, -x⟫ = s * (-x) := by simp [mul_comm]
      linarith
    rcases lt_trichotomy (u 1) 0 with hu1 | hu1 | hu1
    · set c : ℝ := -u 1
      have hc : 0 < c := neg_pos.mpr hu1
      set s : ℝ := u 0 / u 1
      have hu_eq : u = -(c • vec2 s 1) := by
        ext i; fin_cases i
        · change u 0 = -(c • vec2 s 1) 0
          simp [c, s]; field_simp [hu1.ne]
        · change u 1 = -(c • vec2 s 1) 1
          simp [c]
      rw [hu_eq, innerSupportFun_neg_of_neg_eq hsymm,
        K.innerSupportFun_smul_of_nonneg (vec2 s 1) hc.le, inner_neg_right,
        real_inner_smul_right, inner_vec2, vec2_zero, vec2_one, mul_one]
      have hbnd := hnx_le s
      rw [supportSectionFun_apply] at hbnd
      nlinarith
    · have hu_eq : u = (u 0) • e₀ := by
        ext i; fin_cases i <;> simp [hu1]
      rw [hu_eq, real_inner_smul_right, inner_e₀, vec2_zero]
      rcases le_total 0 (u 0) with hu0 | hu0
      · rw [K.innerSupportFun_smul_of_nonneg e₀ hu0, he₀, mul_one]
        nlinarith [hx.2]
      · have hneg0 : 0 ≤ -u 0 := neg_nonneg.mpr hu0
        have hu_neg : (u 0) • e₀ = (-u 0) • (-e₀) := by rw [smul_neg, neg_smul, neg_neg]
        rw [hu_neg, K.innerSupportFun_smul_of_nonneg (-e₀) hneg0,
          innerSupportFun_neg_of_neg_eq hsymm, he₀, mul_one]
        nlinarith [hx.1]
    · set c : ℝ := u 1
      have hc : 0 < c := hu1
      set s : ℝ := u 0 / u 1
      have hu_eq : u = c • vec2 s 1 := by
        ext i; fin_cases i
        · change u 0 = (c • vec2 s 1) 0
          simp [c, s]; field_simp [show u.ofLp 1 ≠ 0 from hc.ne']
        · change u 1 = (c • vec2 s 1) 1
          simp [c]
      rw [hu_eq, K.innerSupportFun_smul_of_nonneg (vec2 s 1) hc.le, real_inner_smul_right,
        inner_vec2, vec2_zero, vec2_one, mul_one]
      have hbnd := hx_le s
      rw [supportSectionFun_apply] at hbnd
      nlinarith

/-- Ordering between the lower and upper Fenchel conjugate endpoints on `[-1, 1]`. -/
theorem fenchelConjugate_neg_toReal_le_neg_toReal
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (hsymm : -K = K)
    (he₀ : K.innerSupportFun e₀ = 1) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (TauCeti.fenchelConjugate (innerₗ ℝ)
      (fun s ↦ (supportSectionFun K s : EReal)) (-x)).toReal ≤
      -(TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun s ↦ (supportSectionFun K s : EReal)) x).toReal := by
  obtain ⟨y₀, hy₀⟩ := chordSlice_nonempty_of_mem_Icc K hsymm he₀ hx
  rw [chordSlice_eq_Icc_fenchelConjugate K hsymm he₀ hx, Set.mem_Icc] at hy₀
  exact hy₀.1.trans hy₀.2

/-- Exact Legendre–Fenchel conjugate formula for `chordLen K x` on `[-1, 1]`. -/
theorem chordLen_eq_neg_fenchelConjugate
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (hsymm : -K = K)
    (he₀ : K.innerSupportFun e₀ = 1) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    chordLen K x =
      -(TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun s ↦ (supportSectionFun K s : EReal)) x).toReal -
      (TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun s ↦ (supportSectionFun K s : EReal)) (-x)).toReal := by
  have hle := fenchelConjugate_neg_toReal_le_neg_toReal K hsymm he₀ hx
  rw [chordLen_def, chordSlice_eq_Icc_fenchelConjugate K hsymm he₀ hx, measureReal_def,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]

/-- Convexity of `x ↦ (fenchelConjugate (innerₗ ℝ) (supportSectionFun K) x).toReal` on
`[-1, 1]`. -/
theorem convexOn_fenchelConjugate_supportSectionFun_toReal
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (hsymm : -K = K)
    (he₀ : K.innerSupportFun e₀ = 1) :
    ConvexOn ℝ (Set.Icc (-1 : ℝ) 1)
      (fun x ↦ (TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun s ↦ (supportSectionFun K s : EReal)) x).toReal) := by
  let fstar : ℝ → EReal :=
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun s ↦ (supportSectionFun K s : EReal))
  refine ⟨convex_Icc (-1 : ℝ) 1, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  have hxc : a * x₁ + b * x₂ ∈ Set.Icc (-1 : ℝ) 1 :=
    convex_Icc (-1 : ℝ) 1 hx₁ hx₂ ha hb hab
  have hbot_c : fstar (a * x₁ + b * x₂) ≠ ⊥ := fenchelConjugate_supportSectionFun_ne_bot K _
  have htop_c : fstar (a * x₁ + b * x₂) ≠ ⊤ :=
    fenchelConjugate_supportSectionFun_ne_top K hsymm he₀ hxc
  have hbot_1 : fstar x₁ ≠ ⊥ := fenchelConjugate_supportSectionFun_ne_bot K x₁
  have htop_1 : fstar x₁ ≠ ⊤ := fenchelConjugate_supportSectionFun_ne_top K hsymm he₀ hx₁
  have hbot_2 : fstar x₂ ≠ ⊥ := fenchelConjugate_supportSectionFun_ne_bot K x₂
  have htop_2 : fstar x₂ ≠ ⊤ := fenchelConjugate_supportSectionFun_ne_top K hsymm he₀ hx₂
  have hle : fstar (a * x₁ + b * x₂) ≤ ((a * (fstar x₁).toReal + b * (fstar x₂).toReal : ℝ) :
      EReal) := by
    dsimp only [fstar]
    refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun s ↦ ?_
    have h1 : s * x₁ - supportSectionFun K s ≤ (fstar x₁).toReal := by
      have hsub := TauCeti.sub_le_fenchelConjugate (B := innerₗ ℝ)
        (fun t ↦ (supportSectionFun K t : EReal)) s x₁
      have hsub' : ((⟪s, x₁⟫ : ℝ) : EReal) - (supportSectionFun K s : EReal) ≤ fstar x₁ := hsub
      rw [← EReal.coe_toReal htop_1 hbot_1, ← EReal.coe_sub] at hsub'
      have hreal : ⟪s, x₁⟫ - supportSectionFun K s ≤ (fstar x₁).toReal :=
        EReal.coe_le_coe_iff.mp hsub'
      have hmul : ⟪s, x₁⟫ = s * x₁ := by simp [mul_comm]
      linarith
    have h2 : s * x₂ - supportSectionFun K s ≤ (fstar x₂).toReal := by
      have hsub := TauCeti.sub_le_fenchelConjugate (B := innerₗ ℝ)
        (fun t ↦ (supportSectionFun K t : EReal)) s x₂
      have hsub' : ((⟪s, x₂⟫ : ℝ) : EReal) - (supportSectionFun K s : EReal) ≤ fstar x₂ := hsub
      rw [← EReal.coe_toReal htop_2 hbot_2, ← EReal.coe_sub] at hsub'
      have hreal : ⟪s, x₂⟫ - supportSectionFun K s ≤ (fstar x₂).toReal :=
        EReal.coe_le_coe_iff.mp hsub'
      have hmul : ⟪s, x₂⟫ = s * x₂ := by simp [mul_comm]
      linarith
    have hcomb : s * (a * x₁ + b * x₂) - supportSectionFun K s ≤
        a * (fstar x₁).toReal + b * (fstar x₂).toReal := by
      have hs1 := mul_le_mul_of_nonneg_left h1 ha
      have hs2 := mul_le_mul_of_nonneg_left h2 hb
      have hmul : (a + b) * supportSectionFun K s = supportSectionFun K s := by
        rw [hab, one_mul]
      linarith
    have hmul_inner : (innerₗ ℝ s (a * x₁ + b * x₂) : ℝ) = s * (a * x₁ + b * x₂) := by
      simp [mul_comm]
    rw [← EReal.coe_sub]
    refine EReal.coe_le_coe_iff.mpr ?_
    rw [hmul_inner]
    exact hcomb
  change (fstar (a • x₁ + b • x₂)).toReal ≤ a • (fstar x₁).toReal + b • (fstar x₂).toReal
  simp only [smul_eq_mul]
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop_c hbot_c]
  exact hle

/-- Continuity of `chordLen K` on the open interval `(-1, 1)` for origin-symmetric planar bodies
with `K.innerSupportFun e₀ = 1`. -/
theorem continuousOn_chordLen_Ioo (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hsymm : -K = K) (he₀ : K.innerSupportFun e₀ = 1) :
    ContinuousOn (chordLen K) (Set.Ioo (-1 : ℝ) 1) := by
  let g : ℝ → ℝ := fun x ↦
    (TauCeti.fenchelConjugate (innerₗ ℝ) (fun s ↦ (supportSectionFun K s : EReal)) x).toReal
  have hg_conv : ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) g :=
    (convexOn_fenchelConjugate_supportSectionFun_toReal K hsymm he₀).subset
      Set.Ioo_subset_Icc_self (convex_Ioo (-1 : ℝ) 1)
  have hg_cont : ContinuousOn g (Set.Ioo (-1 : ℝ) 1) := hg_conv.continuousOn isOpen_Ioo
  have hg_neg_cont : ContinuousOn (fun x ↦ g (-x)) (Set.Ioo (-1 : ℝ) 1) :=
    hg_cont.comp continuous_neg.continuousOn fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine (hg_cont.neg.sub hg_neg_cont).congr fun x hx ↦ ?_
  exact chordLen_eq_neg_fenchelConjugate K hsymm he₀ (Set.Ioo_subset_Icc_self hx)

/-! ### Differentiability, strict convexity, and monotonicity for $L_p$-zonotopes -/

private lemma lpNorm_smul {m : ℕ} {p : ℝ} (hp : 0 < p) (c : ℝ) (u : Fin m → ℝ) :
    lpNorm p (c • u) = |c| * lpNorm p u := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin m, |u i| ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (u i)) p
  have hsum : ∑ i : Fin m, |(c • u) i| ^ p = |c| ^ p * ∑ i : Fin m, |u i| ^ p := by
    simp_rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      ← Finset.mul_sum]
  rw [lpNorm_def, lpNorm_def, hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) p) hsum_nonneg,
    ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma lpNorm_add_le {m : ℕ} {p : ℝ} (hp : 1 ≤ p) (u v : Fin m → ℝ) :
    lpNorm p (u + v) ≤ lpNorm p u + lpNorm p v := by
  simpa only [lpNorm_def, Pi.add_apply] using Real.Lp_add_le (Finset.univ : Finset (Fin m)) u v hp

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ p) (p * signedPower p t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h_ev : (fun x : ℝ ↦ |x| ^ p) =ᶠ[𝓝 t] fun x ↦ (-x) ^ p :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun x hx ↦ by dsimp only; rw [abs_of_neg hx]
    have hderiv : HasDerivAt (fun x : ℝ ↦ (-x) ^ p) (p * (-t) ^ (p - 1) * (-1)) t := by
      have hpow := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (neg_pos.mpr ht).ne')).comp
        t (hasDerivAt_neg t)
      simpa only [Function.comp_def] using hpow
    rw [signedPower_of_neg p ht]
    refine hderiv.congr_of_eventuallyEq h_ev |>.congr_deriv ?_
    ring
  · rw [signedPower_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hzero : Tendsto (fun h : ℝ ↦ |h| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun h : ℝ ↦ |h| ^ (p - 1)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr hp1.le
      have h0 : Tendsto (fun h : ℝ ↦ |h| ^ (p - 1)) (𝓝 0) (𝓝 (|(0 : ℝ)| ^ (p - 1))) :=
        (hcont.continuousAt (x := (0 : ℝ))).tendsto
      rw [abs_zero, Real.zero_rpow hp1.ne'] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (hzero.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [Real.norm_eq_abs, abs_zero, Real.zero_rpow (zero_lt_one.trans hp).ne', sub_zero,
      zero_add, smul_eq_mul, abs_mul, abs_inv]
    have hpos : 0 < |h| := abs_pos.mpr hh
    rw [show |h| ^ p = |h| * |h| ^ (p - 1) by
      conv_lhs => arg 2; rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add hpos, Real.rpow_one]]
    rw [abs_mul, abs_of_pos hpos, abs_of_pos (Real.rpow_pos_of_pos hpos (p - 1))]
    field_simp [hpos.ne']
  · have h_ev : (fun x : ℝ ↦ |x| ^ p) =ᶠ[𝓝 t] fun x ↦ x ^ p :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun x hx ↦ by dsimp only; rw [abs_of_pos hx]
    have hderiv : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * t ^ (p - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    rw [signedPower_of_pos p ht]
    exact hderiv.congr_of_eventuallyEq h_ev

/-- Derivative of `s ↦ lpNorm p (s • a + b)` when `1 < p` and `a, b` are linearly independent.
-/
theorem hasDerivAt_lpNorm_linear {m : ℕ} {p : ℝ} (hp : 1 < p) (a b : Fin m → ℝ)
    (hIndep : ∀ c : ℝ, b ≠ c • a) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ lpNorm p (t • a + b))
      (∑ i : Fin m, dualityMap p (s • a + b) i * a i) s := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hne : s • a + b ≠ 0 := by
    intro h
    apply hIndep (-s)
    ext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linarith
  have hnorm_pos : 0 < lpNorm p (s • a + b) := lpNorm_pos_of_ne_zero hp_pos hne
  have hG_pos : 0 < ∑ i : Fin m, |(s • a + b) i| ^ p := by
    rw [← lpNorm_rpow_self hp_pos]
    exact Real.rpow_pos_of_pos hnorm_pos p
  have hterm : ∀ i : Fin m,
      HasDerivAt (fun t : ℝ ↦ |(t • a + b) i| ^ p)
        (p * signedPower p ((s • a + b) i) * a i) s := fun i ↦ by
    have haff : HasDerivAt (fun t : ℝ ↦ t * a i + b i) (a i) s := by
      simpa using ((hasDerivAt_id s).mul_const (a i)).add_const (b i)
    have hc := (hasDerivAt_abs_rpow hp ((s • a + b) i)).comp s haff
    simpa only [Function.comp_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] using hc
  have hG : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin m, |(t • a + b) i| ^ p)
      (∑ i : Fin m, p * signedPower p ((s • a + b) i) * a i) s :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  have houter : HasDerivAt (fun u : ℝ ↦ u ^ (1 / p))
      ((1 / p) * (∑ i : Fin m, |(s • a + b) i| ^ p) ^ (1 / p - 1))
      (∑ i : Fin m, |(s • a + b) i| ^ p) :=
    Real.hasDerivAt_rpow_const (Or.inl hG_pos.ne')
  have hcomp := houter.comp s hG
  have hderiv_eq : (1 / p) * (∑ i : Fin m, |(s • a + b) i| ^ p) ^ (1 / p - 1) *
      (∑ i : Fin m, p * signedPower p ((s • a + b) i) * a i) =
      ∑ i : Fin m, dualityMap p (s • a + b) i * a i := by
    have hpow_eq : (∑ i : Fin m, |(s • a + b) i| ^ p) ^ (1 / p - 1) =
        ((lpNorm p (s • a + b)) ^ (p - 1))⁻¹ := by
      rw [← lpNorm_rpow_self hp_pos (s • a + b), ← Real.rpow_mul hnorm_pos.le,
        ← Real.rpow_neg hnorm_pos.le]
      congr 1
      field_simp [hp_pos.ne']
      ring
    rw [hpow_eq]
    have hpull : (∑ i : Fin m, p * signedPower p ((s • a + b) i) * a i) =
        p * ∑ i : Fin m, signedPower p ((s • a + b) i) * a i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hpull, show (1 / p) * ((lpNorm p (s • a + b)) ^ (p - 1))⁻¹ *
        (p * ∑ i : Fin m, signedPower p ((s • a + b) i) * a i) =
        ((lpNorm p (s • a + b)) ^ (p - 1))⁻¹ *
          ∑ i : Fin m, signedPower p ((s • a + b) i) * a i by
      field_simp [hp_pos.ne']]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dualityMap_apply_of_ne_zero p hne i, div_eq_inv_mul]
    ring
  rw [hderiv_eq] at hcomp
  simpa only [Function.comp_def, lpNorm_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hcomp

/-- Global differentiability of `s ↦ lpNorm p (s • a + b)` for `1 < p` and linearly independent
`a, b`. -/
theorem differentiable_lpNorm_linear {m : ℕ} {p : ℝ} (hp : 1 < p) (a b : Fin m → ℝ)
    (hIndep : ∀ c : ℝ, b ≠ c • a) :
    Differentiable ℝ (fun s : ℝ ↦ lpNorm p (s • a + b)) := fun s ↦
  (hasDerivAt_lpNorm_linear hp a b hIndep s).differentiableAt

private lemma strictConvexOn_abs_rpow {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ |t| ^ p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  refine ⟨convex_univ, fun t₁ _ t₂ _ hne α β hα hβ hαβ ↦ ?_⟩
  have htri : |α * t₁ + β * t₂| ≤ α * |t₁| + β * |t₂| := by
    calc |α * t₁ + β * t₂| ≤ |α * t₁| + |β * t₂| := abs_add_le _ _
      _ = α * |t₁| + β * |t₂| := by rw [abs_mul, abs_mul, abs_of_pos hα, abs_of_pos hβ]
  simp only [smul_eq_mul]
  by_cases habs : |t₁| = |t₂|
  · have ht2 : t₂ = -t₁ := by
      rcases abs_eq_abs.mp habs with h | h
      · exact absurd h hne
      · linarith
    have ht1_ne : t₁ ≠ 0 := by
      intro h0
      apply hne
      rw [h0, neg_zero] at ht2
      rw [h0, ht2]
    have hlt_abs : |α * t₁ + β * t₂| < α * |t₁| + β * |t₂| := by
      rw [ht2, show α * t₁ + β * (-t₁) = (α - β) * t₁ by ring, abs_mul, abs_neg,
        show α * |t₁| + β * |t₁| = 1 * |t₁| by linear_combination |t₁| * hαβ]
      refine mul_lt_mul_of_pos_right ?_ (abs_pos.mpr ht1_ne)
      rw [abs_lt]
      constructor <;> linarith
    calc |α * t₁ + β * t₂| ^ p < (α * |t₁| + β * |t₂|) ^ p :=
          Real.rpow_lt_rpow (abs_nonneg _) hlt_abs hp_pos
      _ = (|t₁|) ^ p := by
          rw [← habs, show α * |t₁| + β * |t₁| = (α + β) * |t₁| by ring, hαβ, one_mul]
      _ = α * |t₁| ^ p + β * |t₂| ^ p := by
          rw [← habs, show α * |t₁| ^ p + β * |t₁| ^ p = (α + β) * |t₁| ^ p by ring, hαβ, one_mul]
  · have h1 : |α * t₁ + β * t₂| ^ p ≤ (α * |t₁| + β * |t₂|) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) htri hp_pos.le
    have h2 : (α * |t₁| + β * |t₂|) ^ p < α * |t₁| ^ p + β * |t₂| ^ p := by
      simpa only [smul_eq_mul] using (strictConvexOn_rpow hp).2
        (Set.mem_Ici.mpr (abs_nonneg t₁)) (Set.mem_Ici.mpr (abs_nonneg t₂)) habs hα hβ hαβ
    exact h1.trans_lt h2

/-- Global strict convexity of `s ↦ lpNorm p (s • a + b)` for `1 < p`, `a ≠ 0`, and linearly
independent `a, b`. -/
theorem strictConvexOn_lpNorm_linear {m : ℕ} {p : ℝ} (hp : 1 < p) (a b : Fin m → ℝ)
    (ha : a ≠ 0) (hIndep : ∀ c : ℝ, b ≠ c • a) :
    StrictConvexOn ℝ Set.univ (fun s : ℝ ↦ lpNorm p (s • a + b)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  refine ⟨convex_univ, fun s₁ _ s₂ _ hne α β hα hβ hαβ ↦ ?_⟩
  set u : Fin m → ℝ := s₁ • a + b
  set v : Fin m → ℝ := s₂ • a + b
  have hu_ne : u ≠ 0 := by
    intro hu
    apply hIndep (-s₁)
    ext i
    have hi := congrFun hu i
    simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linarith
  have hv_ne : v ≠ 0 := by
    intro hv
    apply hIndep (-s₂)
    ext i
    have hi := congrFun hv i
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linarith
  have hu_pos : 0 < lpNorm p u := lpNorm_pos_of_ne_zero hp_pos hu_ne
  have hv_pos : 0 < lpNorm p v := lpNorm_pos_of_ne_zero hp_pos hv_ne
  set S : ℝ := α * lpNorm p u + β * lpNorm p v
  have hS_pos : 0 < S := by positivity
  set θ : ℝ := (α * lpNorm p u) / S
  set η : ℝ := (β * lpNorm p v) / S
  have hθ : 0 < θ := div_pos (mul_pos hα hu_pos) hS_pos
  have hη : 0 < η := div_pos (mul_pos hβ hv_pos) hS_pos
  have hθη : θ + η = 1 := by
    dsimp only [θ, η]
    rw [← add_div, div_self hS_pos.ne']
  set u₀ : Fin m → ℝ := (lpNorm p u)⁻¹ • u
  set v₀ : Fin m → ℝ := (lpNorm p v)⁻¹ • v
  have hu₀_norm : lpNorm p u₀ = 1 := by
    rw [lpNorm_smul hp_pos, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
  have hv₀_norm : lpNorm p v₀ = 1 := by
    rw [lpNorm_smul hp_pos, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  have hu₀_ne : u₀ ≠ v₀ := by
    intro h
    set c : ℝ := lpNorm p u / lpNorm p v
    have huv : u = c • v := by
      ext i
      have hi := congrFun h i
      simp only [u₀, v₀, Pi.smul_apply, smul_eq_mul] at hi
      dsimp only [c]
      rw [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_assoc, ← hi, ← mul_assoc,
        mul_inv_cancel₀ hu_pos.ne', one_mul]
    by_cases hc1 : c = 1
    · rw [hc1, one_smul] at huv
      apply hne
      by_contra hs_ne
      have : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hs_ne
      apply ha
      ext i
      have hi := congrFun huv i
      simp only [u, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      have hmul : (s₁ - s₂) * a i = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left this
    · apply hIndep ((c * s₂ - s₁) / (1 - c))
      ext i
      have hi := congrFun huv i
      simp only [u, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
      field_simp [h1c]
      linarith
  have hw_eq : (α • s₁ + β • s₂) • a + b = S • (θ • u₀ + η • v₀) := by
    ext i
    have h1 : S * (θ * u₀ i + η * v₀ i) = α * u i + β * v i := by
      simp only [u₀, v₀, Pi.smul_apply, smul_eq_mul]
      dsimp only [θ, η]
      field_simp [hu_pos.ne', hv_pos.ne', hS_pos.ne']
    have h2 : (α * s₁ + β * s₂) * a i + b i = α * u i + β * v i := by
      simp only [u, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hb_eq : b i = (α + β) * b i := by rw [hαβ, one_mul]
      conv_lhs => arg 2; rw [hb_eq]
      ring
    simpa only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] using h2.trans h1.symm
  have hsc := strictConvexOn_abs_rpow hp
  have hle_i : ∀ i ∈ Finset.univ,
      |(θ • u₀ + η • v₀) i| ^ p ≤ θ * |u₀ i| ^ p + η * |v₀ i| ^ p := fun i _ ↦ by
    simpa only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] using
      hsc.convexOn.2 (Set.mem_univ (u₀ i)) (Set.mem_univ (v₀ i)) hθ.le hη.le hθη
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, u₀ i₀ ≠ v₀ i₀ := by
    by_contra h
    push Not at h
    exact hu₀_ne (funext h)
  have hlt_i₀ : |(θ • u₀ + η • v₀) i₀| ^ p < θ * |u₀ i₀| ^ p + η * |v₀ i₀| ^ p := by
    simpa only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] using
      hsc.2 (Set.mem_univ (u₀ i₀)) (Set.mem_univ (v₀ i₀)) hi₀ hθ hη hθη
  have hsum_lt : ∑ i : Fin m, |(θ • u₀ + η • v₀) i| ^ p < 1 := by
    calc ∑ i : Fin m, |(θ • u₀ + η • v₀) i| ^ p
        < ∑ i : Fin m, (θ * |u₀ i| ^ p + η * |v₀ i| ^ p) :=
          Finset.sum_lt_sum hle_i ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩
      _ = θ * (lpNorm p u₀) ^ p + η * (lpNorm p v₀) ^ p := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            lpNorm_rpow_self hp_pos u₀, lpNorm_rpow_self hp_pos v₀]
      _ = 1 := by simp only [hu₀_norm, hv₀_norm, Real.one_rpow, mul_one, hθη]
  have hnorm_lt : lpNorm p (θ • u₀ + η • v₀) < 1 := by
    rw [lpNorm_def]
    calc (∑ i : Fin m, |(θ • u₀ + η • v₀) i| ^ p) ^ (1 / p)
        < (1 : ℝ) ^ (1 / p) := Real.rpow_lt_rpow
          (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
          hsum_lt (one_div_pos.mpr hp_pos)
      _ = 1 := Real.one_rpow _
  simp only [smul_eq_mul] at hw_eq ⊢
  rw [hw_eq, lpNorm_smul hp_pos, abs_of_pos hS_pos]
  nlinarith

/-- For `1 < p`, `lpNorm p a = 1`, and linearly independent `a, b`, the open interval `(-1, 1)`
is contained in `Set.range (gradient (fun s ↦ lpNorm p (s • a + b)))`. -/
theorem Ioo_subset_range_gradient_lpNorm_linear {m : ℕ} {p : ℝ} (hp : 1 < p)
    (a b : Fin m → ℝ) (ha : lpNorm p a = 1) (hIndep : ∀ c : ℝ, b ≠ c • a) :
    Set.Ioo (-1 : ℝ) 1 ⊆ Set.range (gradient (fun s : ℝ ↦ lpNorm p (s • a + b))) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let H : ℝ → ℝ := fun s ↦ lpNorm p (s • a + b)
  have hH_diff : Differentiable ℝ H := differentiable_lpNorm_linear hp a b hIndep
  have hH_coercive : ∀ s : ℝ, |s| - lpNorm p b ≤ H s := fun s ↦ by
    have htri := lpNorm_add_le hp.le (s • a + b) (-b)
    have heq : (s • a + b) + (-b) = s • a := by abel
    rw [heq, lpNorm_smul hp_pos, ha, mul_one, lpNorm_neg] at htri
    linarith
  intro x hx
  have hx_abs : |x| < 1 := abs_lt.mpr hx
  have h1x_pos : 0 < 1 - |x| := sub_pos.mpr hx_abs
  let φ : ℝ → ℝ := fun s ↦ H s - x * s
  have hφ_cont : Continuous φ := hH_diff.continuous.sub (continuous_const.mul continuous_id)
  set R : ℝ := (H 0 + lpNorm p b + 1) / (1 - |x|)
  have hR_nonneg : 0 ≤ R := by
    have : 0 ≤ H 0 := lpNorm_nonneg _ _
    have : 0 ≤ lpNorm p b := lpNorm_nonneg _ _
    positivity
  obtain ⟨s₀, -, hs₀_min⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMinOn
    ⟨0, ⟨neg_nonpos.mpr hR_nonneg, hR_nonneg⟩⟩ hφ_cont.continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨neg_nonpos.mpr hR_nonneg, hR_nonneg⟩
  have hφ_global : IsMinOn φ Set.univ s₀ := fun s _ ↦ by
    by_cases hs : s ∈ Set.Icc (-R) R
    · exact hs₀_min hs
    · have hs_gt : R < |s| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
        rcases hs with hs | hs
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl hs)
      have hmul : (1 - |x|) * R < (1 - |x|) * |s| := mul_lt_mul_of_pos_left hs_gt h1x_pos
      have hR_eq : (1 - |x|) * R = H 0 + lpNorm p b + 1 := by
        dsimp only [R]; field_simp [h1x_pos.ne']
      have hxs : x * s ≤ |x| * |s| := (le_abs_self _).trans_eq (abs_mul x s)
      have hφ_gt : φ 0 < φ s := by
        dsimp only [φ]
        have := hH_coercive s
        linarith
      exact (hs₀_min h0_mem).trans hφ_gt.le
  have hloc : IsLocalMin φ s₀ := hφ_global.isLocalMin Filter.univ_mem
  have hderiv : HasDerivAt φ (deriv H s₀ - x) s₀ :=
    (hH_diff s₀).hasDerivAt.sub (by simpa using (hasDerivAt_id s₀).const_mul x)
  have hzero : deriv H s₀ - x = 0 := hloc.hasDerivAt_eq_zero hderiv
  refine ⟨s₀, ?_⟩
  rw [gradient_eq_deriv']
  linarith

/-- Monotonicity of `x ↦ chordLen A x / (1 - x ^ q) ^ (1 / q)` on `[0, 1)` for any planar
$L_p$-zonotope `A` with $1 < p \le 2$, Hölder conjugate `q`, and `A.innerSupportFun e₀ = 1`
(`lem:chord-speed-planar-section`). -/
theorem antitoneOn_chordLen_div_lpZonotope {p q : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) {N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin 2))
    (he₀ : (lpZonotope hp.le v).innerSupportFun e₀ = 1) :
    AntitoneOn (fun x : ℝ ↦ chordLen (lpZonotope hp.le v) x / (1 - x ^ q) ^ (1 / q))
      (Set.Ico 0 1) := by
  let A : ConvexBody (EuclideanSpace ℝ (Fin 2)) := lpZonotope hp.le v
  let a : Fin N → ℝ := fun i ↦ v i 0
  let b : Fin N → ℝ := fun i ↦ v i 1
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_gt : 1 < q := hpq.symm.lt
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt
  have ha_norm : lpNorm p a = 1 := by
    have he := innerSupportFun_lpZonotope hp.le v e₀
    rw [he₀] at he
    rw [lpNorm_def]
    have hsum : ∑ i : Fin N, |a i| ^ p = ∑ i : Fin N, |⟪v i, e₀⟫| ^ p :=
      Finset.sum_congr rfl fun i _ ↦ by simp [a]
    rw [hsum, ← he]
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, lpNorm_zero hp_pos] at ha_norm
    norm_num at ha_norm
  by_cases hDep : ∃ c : ℝ, b = c • a
  · rcases hDep with ⟨c, hc⟩
    have hzero : ∀ x : ℝ, chordLen A x = 0 := fun x ↦ by
      let u : EuclideanSpace ℝ (Fin 2) := vec2 (-c) 1
      have hsup_u : A.innerSupportFun u = 0 := by
        dsimp only [A]
        rw [innerSupportFun_lpZonotope hp.le v u]
        have hsum0 : ∑ i : Fin N, |⟪v i, u⟫| ^ p = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hbi : b i = c * a i := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc i
          have hinn : ⟪v i, u⟫ = 0 := by
            simp only [u, inner_vec2, mul_one]
            change a i * (-c) + b i = 0
            linarith
          rw [hinn, abs_zero, Real.zero_rpow hp_pos.ne']
        rw [hsum0, Real.zero_rpow (one_div_ne_zero hp_pos.ne')]
      have hsymm_A : -A = A := (isLpZonotope_lpZonotope hp.le v).isLpZonoid.neg_eq
      have hsup_nu : A.innerSupportFun (-u) = 0 := by
        rw [innerSupportFun_neg_of_neg_eq hsymm_A, hsup_u]
      have hsub : chordSlice A x ⊆ {c * x} := fun y hy ↦ by
        have h1 : ⟪vec2 x y, u⟫ ≤ 0 := hsup_u ▸ A.inner_le_innerSupportFun u hy
        have h2 : ⟪vec2 x y, -u⟫ ≤ 0 := hsup_nu ▸ A.inner_le_innerSupportFun (-u) hy
        simp only [u, inner_vec2, vec2_zero, vec2_one, mul_one, inner_neg_right] at h1 h2
        rw [Set.mem_singleton_iff]
        linarith
      rw [chordLen_def, measureReal_def]
      have hm0 : volume (chordSlice A x) = 0 :=
        measure_mono_null hsub Real.volume_singleton
      rw [hm0, ENNReal.toReal_zero]
    intro x hx y hy hxy
    simp only [A] at hzero
    simp only [hzero, zero_div, le_refl]
  · push Not at hDep
    have hsymm_A : -A = A := (isLpZonotope_lpZonotope hp.le v).isLpZonoid.neg_eq
    let H : ℝ → ℝ := fun s ↦ lpNorm p (s • a + b)
    have hH_eq : ∀ s : ℝ, supportSectionFun A s = H s := fun s ↦ by
      dsimp only [A, H]
      rw [supportSectionFun_apply, innerSupportFun_lpZonotope hp.le v (vec2 s 1), lpNorm_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [a, b, mul_comm s (v i 0)]
    have hH_diff : Differentiable ℝ H := differentiable_lpNorm_linear hp a b hDep
    have hH_strict : StrictConvexOn ℝ Set.univ H :=
      strictConvexOn_lpNorm_linear hp a b ha_ne hDep
    have hrange := Ioo_subset_range_gradient_lpNorm_linear hp a b ha_norm hDep
    have hcont_denom : Continuous (fun x : ℝ ↦ (1 - x ^ q) ^ (1 / q)) :=
      (continuous_const.sub (continuous_id.rpow_const fun _ ↦ Or.inr hq_pos.le)).rpow_const
        fun _ ↦ Or.inr (one_div_nonneg.mpr hq_pos.le)
    have hdenom_ne : ∀ x ∈ Set.Ico (0 : ℝ) 1, (1 - x ^ q) ^ (1 / q) ≠ 0 := fun x hx ↦ by
      have hx_lt : x ^ q < 1 := Real.rpow_lt_one hx.1 hx.2 hq_pos
      exact (Real.rpow_pos_of_pos (sub_pos.mpr hx_lt) _).ne'
    have hcont : ContinuousOn (fun x : ℝ ↦ chordLen A x / (1 - x ^ q) ^ (1 / q))
        (Set.Ico 0 1) := by
      have hL_cont : ContinuousOn (chordLen A) (Set.Ico 0 1) :=
        (continuousOn_chordLen_Ioo A hsymm_A he₀).mono fun x hx ↦
          ⟨by linarith [hx.1], hx.2⟩
      exact hL_cont.div hcont_denom.continuousOn hdenom_ne
    have hderiv_nonpos : ∀ x ∈ interior (Set.Ico (0 : ℝ) 1),
        ∃ d ≤ (0 : ℝ), HasDerivAt (fun t : ℝ ↦ chordLen A t / (1 - t ^ q) ^ (1 / q)) d x := by
      intro x hx
      rw [interior_Ico] at hx
      have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
      have hnx_Ioo : -x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      obtain ⟨s_pos, hs_pos⟩ := hrange hx_Ioo
      obtain ⟨s_neg, hs_neg⟩ := hrange hnx_Ioo
      let fE : ℝ → EReal := fun s ↦ (H s : EReal)
      let fstar : ℝ → EReal := TauCeti.fenchelConjugate (innerₗ ℝ) fE
      have hgrad_pos : HasGradientAt (fun y ↦ (fstar y).toReal) s_pos x := by
        rw [← hs_pos]
        exact hH_strict.hasGradientAt_fenchelConjugate_toReal hH_diff s_pos
      have hgrad_neg : HasGradientAt (fun y ↦ (fstar y).toReal) s_neg (-x) := by
        rw [← hs_neg]
        exact hH_strict.hasGradientAt_fenchelConjugate_toReal hH_diff s_neg
      have hderiv_fstar_pos : HasDerivAt (fun y ↦ (fstar y).toReal) s_pos x :=
        hgrad_pos.hasDerivAt'
      have hderiv_fstar_neg : HasDerivAt (fun y ↦ (fstar (-y)).toReal) (-s_neg) x := by
        refine (hgrad_neg.hasDerivAt'.comp x (hasDerivAt_neg x)).congr_deriv ?_
        ring
      have hL_ev : chordLen A =ᶠ[𝓝 x] fun y ↦ -(fstar y).toReal - (fstar (-y)).toReal := by
        filter_upwards [isOpen_Ioo.mem_nhds hx_Ioo] with y hy
        rw [chordLen_eq_neg_fenchelConjugate A hsymm_A he₀ (Set.Ioo_subset_Icc_self hy)]
        simp only [fstar, fE, hH_eq]
      have hL_deriv : HasDerivAt (chordLen A) (s_neg - s_pos) x := by
        have hd := (hderiv_fstar_pos.neg.sub hderiv_fstar_neg).congr_of_eventuallyEq hL_ev
        simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using hd
      have hstar_val_pos : (fstar x).toReal = s_pos * x - H s_pos := by
        have heq := (hH_strict.fenchelConjugate_eq_iff_gradient_eq (hH_diff s_pos)).2 hs_pos
        have heq' := congrArg EReal.toReal heq
        simp only [EReal.toReal_coe] at heq'
        change (fstar x).toReal = s_pos * x - H s_pos
        rw [heq']
        have hmul : ⟪s_pos, x⟫ = s_pos * x := by simp [mul_comm]
        rw [hmul]
      have hstar_val_neg : (fstar (-x)).toReal = s_neg * (-x) - H s_neg := by
        have heq := (hH_strict.fenchelConjugate_eq_iff_gradient_eq (hH_diff s_neg)).2 hs_neg
        have heq' := congrArg EReal.toReal heq
        simp only [EReal.toReal_coe] at heq'
        change (fstar (-x)).toReal = s_neg * (-x) - H s_neg
        rw [heq']
        have hmul : ⟪s_neg, -x⟫ = s_neg * (-x) := by simp [mul_comm]
        rw [hmul]
      have hLx_eq : chordLen A x = H s_pos + H s_neg - x * (s_pos - s_neg) := by
        rw [chordLen_eq_neg_fenchelConjugate A hsymm_A he₀ (Set.Ioo_subset_Icc_self hx_Ioo)]
        have hsub : (fun s ↦ (supportSectionFun A s : EReal)) = fE := funext fun s ↦ by
          simp only [fE, hH_eq]
        rw [hsub]
        change -(fstar x).toReal - (fstar (-x)).toReal = _
        rw [hstar_val_pos, hstar_val_neg]
        ring
      have hL_comb : chordLen A x - x * (s_neg - s_pos) = H s_pos + H s_neg := by
        rw [hLx_eq]; ring
      have hs_lt : s_neg < s_pos := by
        have hmono : MonotoneOn (deriv H) Set.univ :=
          hH_strict.convexOn.monotoneOn_deriv fun s _ ↦ hH_diff s
        by_contra hle
        push Not at hle
        have hderiv_le : deriv H s_pos ≤ deriv H s_neg :=
          hmono (Set.mem_univ s_pos) (Set.mem_univ s_neg) hle
        rw [← gradient_eq_deriv', ← gradient_eq_deriv', hs_pos, hs_neg] at hderiv_le
        linarith [hx.1]
      set u : Fin N → ℝ := s_pos • a + b
      set w : Fin N → ℝ := s_neg • a + b
      have hu_ne : u ≠ 0 := by
        intro h0
        apply hDep (-s_pos)
        ext i; have hi := congrFun h0 i
        simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linarith
      have hw_ne : w ≠ 0 := by
        intro h0
        apply hDep (-s_neg)
        ext i; have hi := congrFun h0 i
        simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linarith
      have hHs_pos_deriv : ∑ i : Fin N, dualityMap p u i * a i = x := by
        have h1 := (hasDerivAt_lpNorm_linear hp a b hDep s_pos).deriv
        rw [← gradient_eq_deriv', hs_pos] at h1
        exact h1.symm
      have hHs_neg_deriv : ∑ i : Fin N, dualityMap p w i * a i = -x := by
        have h1 := (hasDerivAt_lpNorm_linear hp a b hDep s_neg).deriv
        rw [← gradient_eq_deriv', hs_neg] at h1
        exact h1.symm
      have h2x_eq : 2 * x = ∑ i : Fin N, (dualityMap p u - dualityMap p w) i * a i := by
        simp_rw [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hHs_pos_deriv, hHs_neg_deriv]
        ring
      have hholder : ∑ i : Fin N, (dualityMap p u - dualityMap p w) i * a i ≤
          lpNorm q (dualityMap p u - dualityMap p w) * lpNorm p a := by
        simpa [lpNorm_def] using
          Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin N))
            (dualityMap p u - dualityMap p w) a hpq.symm
      rw [ha_norm, mul_one] at hholder
      have hmazur := dualityMap_holder_bound hp hp2 hpq hu_ne hw_ne
      have huv_sub : lpNorm p (u - w) = s_pos - s_neg := by
        have heq : u - w = (s_pos - s_neg) • a := by
          ext i; simp only [u, w, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [heq, lpNorm_smul hp_pos, abs_of_pos (sub_pos.mpr hs_lt), ha_norm, mul_one]
      have h2x_le : 2 * x ≤ 2 * ((s_pos - s_neg) / (H s_pos + H s_neg)) ^ (p - 1) := by
        calc 2 * x = ∑ i : Fin N, (dualityMap p u - dualityMap p w) i * a i := h2x_eq
          _ ≤ lpNorm q (dualityMap p u - dualityMap p w) := hholder
          _ ≤ 2 * (lpNorm p (u - w) / (lpNorm p u + lpNorm p w)) ^ (p - 1) := hmazur
          _ = 2 * ((s_pos - s_neg) / (H s_pos + H s_neg)) ^ (p - 1) := by rw [huv_sub]
      have hx_le_pow : x ≤ ((s_pos - s_neg) / (H s_pos + H s_neg)) ^ (p - 1) := by linarith
      have hH_sum_pos : 0 < H s_pos + H s_neg :=
        add_pos (lpNorm_pos_of_ne_zero hp_pos hu_ne) (lpNorm_pos_of_ne_zero hp_pos hw_ne)
      have hfrac_nonneg : 0 ≤ (s_pos - s_neg) / (H s_pos + H s_neg) :=
        div_nonneg (sub_pos.mpr hs_lt).le hH_sum_pos.le
      have hq1_pos : 0 < q - 1 := hpq.symm.sub_one_pos
      have hpq_mul : (p - 1) * (q - 1) = 1 := by linarith [hpq.mul_eq_add]
      have hx_q1_le : x ^ (q - 1) ≤ (s_pos - s_neg) / (H s_pos + H s_neg) := by
        calc x ^ (q - 1)
            ≤ (((s_pos - s_neg) / (H s_pos + H s_neg)) ^ (p - 1)) ^ (q - 1) :=
              Real.rpow_le_rpow hx.1.le hx_le_pow hq1_pos.le
          _ = ((s_pos - s_neg) / (H s_pos + H s_neg)) ^ ((p - 1) * (q - 1)) := by
              rw [← Real.rpow_mul hfrac_nonneg]
          _ = (s_pos - s_neg) / (H s_pos + H s_neg) := by rw [hpq_mul, Real.rpow_one]
      have hineq_diff : x ^ (q - 1) * (H s_pos + H s_neg) ≤ s_pos - s_neg :=
        (le_div_iff₀ hH_sum_pos).mp hx_q1_le
      have hineq_L : x ^ (q - 1) * (chordLen A x - x * (s_neg - s_pos)) ≤ -(s_neg - s_pos) := by
        rw [hL_comb]; linarith
      have hxq_lt : x ^ q < 1 := Real.rpow_lt_one hx.1.le hx.2 hq_pos
      have h1xq_pos : 0 < 1 - x ^ q := sub_pos.mpr hxq_lt
      let D : ℝ := (1 - x ^ q) ^ (1 / q)
      have hD_pos : 0 < D := Real.rpow_pos_of_pos h1xq_pos _
      have hinner_deriv : HasDerivAt (fun t : ℝ ↦ 1 - t ^ q) (-q * x ^ (q - 1)) x := by
        have := (Real.hasDerivAt_rpow_const (p := q) (Or.inl hx.1.ne')).const_sub 1
        simpa [neg_mul] using this
      have hD_deriv : HasDerivAt (fun t : ℝ ↦ (1 - t ^ q) ^ (1 / q))
          (-(D / (1 - x ^ q)) * x ^ (q - 1)) x := by
        have houter := Real.hasDerivAt_rpow_const (p := 1 / q) (Or.inl h1xq_pos.ne')
        have hcomp := houter.comp x hinner_deriv
        refine hcomp.congr_deriv ?_
        have hsub_pow : (1 - x ^ q) ^ (1 / q - 1) = D / (1 - x ^ q) := by
          rw [Real.rpow_sub h1xq_pos, Real.rpow_one]
        rw [hsub_pow]
        field_simp [hq_pos.ne']
      have hquot_deriv := hL_deriv.div hD_deriv hD_pos.ne'
      refine ⟨((s_neg - s_pos) * D - chordLen A x * (-(D / (1 - x ^ q)) * x ^ (q - 1))) /
          D ^ 2, ?_, hquot_deriv⟩
      have hxq_split : x ^ q = x ^ (q - 1) * x := by
        conv_lhs => arg 2; rw [show q = (q - 1) + 1 by ring]
        rw [Real.rpow_add hx.1, Real.rpow_one]
      have hnum_eq : (s_neg - s_pos) * D - chordLen A x * (-(D / (1 - x ^ q)) * x ^ (q - 1)) =
          (D / (1 - x ^ q)) *
            ((s_neg - s_pos) + x ^ (q - 1) * (chordLen A x - x * (s_neg - s_pos))) := by
        field_simp [h1xq_pos.ne']
        rw [hxq_split]
        ring
      rw [hnum_eq]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg D)
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hD_pos.le h1xq_pos.le) (by linarith)
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) hcont ?_ ?_
    · intro x hx
      obtain ⟨d, _, hd⟩ := hderiv_nonpos x hx
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨d, hd0, hd⟩ := hderiv_nonpos x hx
      rwa [hd.deriv]

/-- Projection-area normalized version of `antitoneOn_chordLen_div_lpZonotope`: for `1 < p ≤ 2`,
Hölder conjugate `q`, and a planar $L_p$-zonotope `A` with `A.projArea e₁ = 2`, the function
`x ↦ chordLen A x / (1 - x ^ q) ^ (1 / q)` is non-increasing on `[0, 1)`. -/
theorem antitoneOn_chordLen_div_lpZonotope_of_projArea {p q : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) {N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin 2))
    (hproj : (lpZonotope hp.le v).projArea e₁ = 2) :
    AntitoneOn (fun x : ℝ ↦ chordLen (lpZonotope hp.le v) x / (1 - x ^ q) ^ (1 / q))
      (Set.Ico 0 1) := by
  have hsymm : -(lpZonotope hp.le v) = lpZonotope hp.le v :=
    (isLpZonotope_lpZonotope hp.le v).isLpZonoid.neg_eq
  exact antitoneOn_chordLen_div_lpZonotope hp hp2 hpq v
    ((innerSupportFun_e0_eq_one_iff_projArea_e1_eq_two _ hsymm).mpr hproj)

end Papers.arxiv_2608_24081
