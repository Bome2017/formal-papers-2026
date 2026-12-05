module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Bec, Thomas Le Corre, Aurélien
   Garivier, "On Minimum Divergence for Distribution Reconstruction", arXiv:2610.21872,
   https://arxiv.org/abs/2610.21872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Divergence.Bregman.Generators
public import PaperLib.InformationTheory.FDivergence.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Sard.VanishingDerivative
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Strict and $C^2$ $f$-Divergence Generators, Equivalence, and KL Characterization

Scalar generator theory, proportionality equivalence, inverse-derivative calculus, 1D Sard nullity,
and differential characterization of Kullback–Leibler equivalence for $f$-divergences.

## Main declarations

* `IsFDivergenceGenerator`, `IsC2FDivergenceGenerator`:
  strictly convex and $C^2$ strictly convex $f$-divergence generators on $(0, \infty)$ with
  $f(1) = 0$, scaling/affine-shift closure, and derivative regularity APIs.
* `fDiv_const_mul_add_sub_one`, `fDiv_fintype_of_fullSupport`,
  `fDiv_eq_zero_iff_of_fintype_fullSupport`: scaling/shift invariance of `fDiv`,
  finite full-support evaluation, and strict Gibbs zero characterization.
* `FDivEquivalent`, `IsKLEquivalent`,
  `fDivEquivalent_iff_exists_affine`,
  `isKLEquivalent_iff_exists_affine`: equivalence and Csiszár uniqueness.
* `fDerivRange`, `invFDeriv`, `fCriticalSet`,
  `hasStrictDerivAt_invFDeriv`,
  `volume_image_fCriticalSet_eq_zero`: open derivative range, inverse $(f')^{-1}$,
  inverse function theorem off critical values, and 1D Sard theorem.
* `fLegendreDualAux`, `hasStrictDerivAt_perspective_fDiv`,
  `isKLEquivalent_iff_deriv_fLegendreDualAux_const`: $h(x) = f(x) - x f'(x)$,
  perspective derivative, and differential KL characterization.
* `revKLGen`, `hellingerGen`, `chiSqGen`,
  `quarticGen`, `alphaDivGen`,
  `isKLEquivalent_alphaDivGen_iff`: standard $C^2$ generators and benchmarks.

## Source correspondence

* `preprint.tex`: `\label{def:fdiv}`, Sections 2.3, 4, and 5.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory PaperLib.InformationTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2610_21872

/-! ### 1. Strict and $C^2$ $f$-divergence generators -/

section Generators

/-- A strictly convex $f$-divergence generator on $(0, \infty)$ normalized by $f(1) = 0$. -/
def IsFDivergenceGenerator (f : ℝ → ℝ) : Prop := StrictConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0
theorem isFDivergenceGenerator_def (f : ℝ → ℝ) :
    IsFDivergenceGenerator f = (StrictConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0) := by rfl
@[simp, grind =] theorem isFDivergenceGenerator_iff {f : ℝ → ℝ} :
    IsFDivergenceGenerator f ↔ StrictConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 := Iff.rfl

namespace IsFDivergenceGenerator
variable {f : ℝ → ℝ}
theorem strictConvexOn (hf : IsFDivergenceGenerator f) : StrictConvexOn ℝ (Set.Ioi 0) f := hf.1
theorem convexOn (hf : IsFDivergenceGenerator f) : ConvexOn ℝ (Set.Ioi 0) f := hf.1.convexOn
theorem apply_one (hf : IsFDivergenceGenerator f) : f 1 = 0 := hf.2
/-- Closure of `IsFDivergenceGenerator` under $x \mapsto A f(x) + B (x - 1)$ for $A > 0$. -/
theorem const_mul_add_sub_one (hf : IsFDivergenceGenerator f) {A : ℝ} (hA : 0 < A) (B : ℝ) :
    IsFDivergenceGenerator (fun x ↦ A * f x + B * (x - 1)) := by
  refine ⟨⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩, by simp [hf.apply_one]⟩
  have hAh := mul_lt_mul_of_pos_left (hf.strictConvexOn.2 hx hy hxy ha hb hab) hA
  simp only [smul_eq_mul] at hAh ⊢
  have hlin : B * (a * x + b * y - 1) = a * (B * (x - 1)) + b * (B * (y - 1)) := by
    linear_combination B * hab
  linarith
/-- Closure of `IsFDivergenceGenerator` under $x \mapsto f(x) + B (x - 1)$. -/
theorem add_sub_one_mul (hf : IsFDivergenceGenerator f) (B : ℝ) :
    IsFDivergenceGenerator (fun x ↦ f x + B * (x - 1)) := by
  simpa only [one_mul] using hf.const_mul_add_sub_one zero_lt_one B
end IsFDivergenceGenerator

/-- A $C^2$ $f$-divergence generator on $(0, \infty)$: $C^2$, strictly convex, and $f(1) = 0$. -/
def IsC2FDivergenceGenerator (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 f (Set.Ioi 0) ∧ StrictConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0
theorem isC2FDivergenceGenerator_def (f : ℝ → ℝ) :
    IsC2FDivergenceGenerator f =
      (ContDiffOn ℝ 2 f (Set.Ioi 0) ∧ StrictConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0) := by rfl
@[simp, grind =] theorem isC2FDivergenceGenerator_iff {f : ℝ → ℝ} :
    IsC2FDivergenceGenerator f ↔
      ContDiffOn ℝ 2 f (Set.Ioi 0) ∧ StrictConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 := Iff.rfl

namespace IsC2FDivergenceGenerator
variable {f : ℝ → ℝ}
theorem contDiffOn (hf : IsC2FDivergenceGenerator f) : ContDiffOn ℝ 2 f (Set.Ioi 0) := hf.1
theorem strictConvexOn (hf : IsC2FDivergenceGenerator f) : StrictConvexOn ℝ (Set.Ioi 0) f := hf.2.1
theorem convexOn (hf : IsC2FDivergenceGenerator f) : ConvexOn ℝ (Set.Ioi 0) f := hf.2.1.convexOn
theorem apply_one (hf : IsC2FDivergenceGenerator f) : f 1 = 0 := hf.2.2
theorem isFDivergenceGenerator (hf : IsC2FDivergenceGenerator f) : IsFDivergenceGenerator f :=
  ⟨hf.strictConvexOn, hf.apply_one⟩
/-- Closure of `IsC2FDivergenceGenerator` under $x \mapsto A f(x) + B (x - 1)$ for $A > 0$. -/
theorem const_mul_add_sub_one (hf : IsC2FDivergenceGenerator f) {A : ℝ} (hA : 0 < A) (B : ℝ) :
    IsC2FDivergenceGenerator (fun x ↦ A * f x + B * (x - 1)) := by
  have hgen := hf.isFDivergenceGenerator.const_mul_add_sub_one hA B
  have hcd : ContDiffOn ℝ 2 (fun x ↦ A * f x + B * (x - 1)) (Set.Ioi 0) :=
    (contDiffOn_const.mul hf.contDiffOn).add
      (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const))
  exact ⟨hcd, hgen.strictConvexOn, hgen.apply_one⟩
/-- Closure of `IsC2FDivergenceGenerator` under $x \mapsto f(x) + B (x - 1)$. -/
theorem add_sub_one_mul (hf : IsC2FDivergenceGenerator f) (B : ℝ) :
    IsC2FDivergenceGenerator (fun x ↦ f x + B * (x - 1)) := by
  simpa only [one_mul] using hf.const_mul_add_sub_one zero_lt_one B
/-- Slope-centering $x \mapsto f(x) - f'(1)(x - 1)$ preserves `IsC2FDivergenceGenerator`. -/
theorem sub_deriv_one (hf : IsC2FDivergenceGenerator f) :
    IsC2FDivergenceGenerator (fun x ↦ f x - deriv f 1 * (x - 1)) := by
  have h := hf.add_sub_one_mul (-deriv f 1)
  exact ⟨h.contDiffOn.congr fun _ _ ↦ by ring, h.strictConvexOn.congr fun _ _ ↦ by ring,
    by simp [hf.apply_one]⟩
theorem contDiffAt_of_pos (hf : IsC2FDivergenceGenerator f) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 2 f x := hf.contDiffOn.contDiffAt (Ioi_mem_nhds hx)
theorem differentiableAt_of_pos (hf : IsC2FDivergenceGenerator f) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ f x := (hf.contDiffAt_of_pos hx).differentiableAt (by decide)
theorem contDiffOn_deriv (hf : IsC2FDivergenceGenerator f) : ContDiffOn ℝ 1 (deriv f) (Set.Ioi 0) :=
  hf.contDiffOn.deriv_of_isOpen isOpen_Ioi (by decide)
theorem contDiffAt_deriv_of_pos (hf : IsC2FDivergenceGenerator f) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 1 (deriv f) x := hf.contDiffOn_deriv.contDiffAt (Ioi_mem_nhds hx)
theorem differentiableAt_deriv_of_pos (hf : IsC2FDivergenceGenerator f) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (deriv f) x := (hf.contDiffAt_deriv_of_pos hx).differentiableAt one_ne_zero
theorem continuousOn_deriv (hf : IsC2FDivergenceGenerator f) : ContinuousOn (deriv f) (Set.Ioi 0) :=
  hf.contDiffOn_deriv.continuousOn
theorem continuousOn_deriv_deriv (hf : IsC2FDivergenceGenerator f) :
    ContinuousOn (deriv (deriv f)) (Set.Ioi 0) :=
  hf.contDiffOn_deriv.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
/-- Strict monotonicity of `deriv f` on $(0, \infty)$. -/
theorem strictMonoOn_deriv (hf : IsC2FDivergenceGenerator f) : StrictMonoOn (deriv f) (Set.Ioi 0) :=
  hf.strictConvexOn.strictMonoOn_deriv fun _ hx ↦ hf.differentiableAt_of_pos hx
/-- Nonnegativity $f''(x) \ge 0$ at any $x > 0$. -/
theorem deriv2_nonneg (hf : IsC2FDivergenceGenerator f) {x : ℝ} (hx : 0 < x) :
    0 ≤ deriv (deriv f) x := by
  rw [← derivWithin_of_isOpen isOpen_Ioi hx]
  exact hf.strictMonoOn_deriv.monotoneOn.derivWithin_nonneg
end IsC2FDivergenceGenerator

/-- First derivative of $x \mapsto f(x) - f'(1)(x - 1)$ at $x > 0$. -/
theorem deriv_sub_deriv_one_of_pos {f : ℝ → ℝ} (hf : IsC2FDivergenceGenerator f) {x : ℝ}
    (hx : 0 < x) : deriv (fun t ↦ f t - deriv f 1 * (t - 1)) x = deriv f x - deriv f 1 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ deriv f 1 * (t - 1)) (deriv f 1) x := by
    simpa using ((hasDerivAt_id x).sub_const (1 : ℝ)).const_mul (deriv f 1)
  exact (((hf.differentiableAt_of_pos hx).hasDerivAt.sub hlin).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).deriv
/-- Subtracting $f'(1)(x - 1)$ zeroes out the first derivative at $1$. -/
theorem deriv_sub_deriv_one_one {f : ℝ → ℝ} (hf : IsC2FDivergenceGenerator f) :
    deriv (fun t ↦ f t - deriv f 1 * (t - 1)) 1 = 0 := by
  rw [deriv_sub_deriv_one_of_pos hf zero_lt_one, sub_self]
/-- Subtracting $f'(1)(x - 1)$ leaves $f''(x)$ unchanged on $(0, \infty)$. -/
theorem deriv_deriv_sub_deriv_one_of_pos {f : ℝ → ℝ} (hf : IsC2FDivergenceGenerator f) {x : ℝ}
    (hx : 0 < x) : deriv (deriv (fun t ↦ f t - deriv f 1 * (t - 1))) x = deriv (deriv f) x := by
  have hev : deriv (fun t ↦ f t - deriv f 1 * (t - 1)) =ᶠ[𝓝 x] fun t ↦ deriv f t - deriv f 1 := by
    filter_upwards [Ioi_mem_nhds hx] with t ht using deriv_sub_deriv_one_of_pos hf ht
  rw [hev.deriv_eq]; exact ((hf.differentiableAt_deriv_of_pos hx).hasDerivAt.sub_const _).deriv

end Generators

/-! ### 2. Scaling, affine-shift invariance, and finite-space evaluation of `fDiv` -/

section ScalingAndFinite

private lemma fDivIntegrand_congr_Ioi {f g : ℝ → ℝ} (h : ∀ t > 0, f t = g t) (t : ℝ) :
    fDivIntegrand f t = fDivIntegrand g t := by
  have hsub : fDivSubgrad f = fDivSubgrad g := by
    rw [fDivSubgrad_def, fDivSubgrad_def]
    exact congrArg sSup (Set.image_congr fun s hs ↦ by rw [h 1 zero_lt_one, h s hs.1])
  rw [fDivIntegrand_def, fDivIntegrand_def, hsub]
  by_cases ht : 0 < t
  · rw [fDivShifted_of_pos _ _ ht, fDivShifted_of_pos _ _ ht, h t ht]
  · rw [fDivShifted_of_nonpos _ _ (not_lt.mp ht), fDivShifted_of_nonpos _ _ (not_lt.mp ht)]
    exact iSup_congr fun s ↦ by rw [h s s.2.1]

/-- `fDiv` depends only on the values of the generator on $(0, \infty)$. -/
theorem fDiv_congr_Ioi {α : Type*} [MeasurableSpace α] {f g : ℝ → ℝ}
    (h : ∀ t > 0, f t = g t) (ν μ : Measure α) : fDiv f ν μ = fDiv g ν μ := by
  by_cases hνμ : ν ≪ μ
  · rw [fDiv_of_ac f hνμ, fDiv_of_ac g hνμ]
    exact lintegral_congr fun _ ↦ fDivIntegrand_congr_Ioi h _
  · rw [fDiv_of_not_ac f hνμ, fDiv_of_not_ac g hνμ]

/-- Positive scaling and affine-shift law for `fDivSubgrad`. -/
theorem fDivSubgrad_const_mul_add_sub_one {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {A : ℝ} (hA : 0 < A) (B : ℝ) :
    fDivSubgrad (fun t ↦ A * f t + B * (t - 1)) = A * fDivSubgrad f + B := by
  set S : Set ℝ := (fun t ↦ (f 1 - f t) / (1 - t)) '' Set.Ioo (0 : ℝ) 1
  have hS_ne : S.Nonempty := Set.Nonempty.image _ ⟨1 / 2, by norm_num, by norm_num⟩
  have hS_bdd : BddAbove S := by
    refine ⟨f 2, ?_⟩; rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have h1t : 0 < 1 - t := sub_pos.mpr ht1; have h2t : 0 < 2 - t := by linarith
    have hcomb : ((1 : ℝ) / (2 - t)) • t + ((1 - t) / (2 - t)) • (2 : ℝ) = 1 := by
      simp only [smul_eq_mul]; field_simp [h2t.ne']; ring
    have hcvx := hf.2 ht0 zero_lt_two (div_nonneg zero_le_one h2t.le)
      (div_nonneg h1t.le h2t.le) (by field_simp [h2t.ne']; ring)
    rw [hcomb, hf1] at hcvx; simp only [smul_eq_mul] at hcvx
    have hmul := mul_le_mul_of_nonneg_right hcvx h2t.le
    field_simp [h2t.ne'] at hmul; rw [div_le_iff₀ h1t, hf1, zero_sub]; linarith
  let g : ℝ → ℝ := fun t ↦ A * f t + B * (t - 1)
  have himg : ((fun t ↦ (g 1 - g t) / (1 - t)) '' Set.Ioo (0 : ℝ) 1) =
      (fun y ↦ A * y + B) '' S := by
    ext z; simp only [S, mem_image]; constructor
    · rintro ⟨t, ht, rfl⟩; refine ⟨(f 1 - f t) / (1 - t), ⟨t, ht, rfl⟩, ?_⟩
      dsimp [g]; rw [hf1]; field_simp [(sub_pos.mpr ht.2).ne']; ring
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; refine ⟨t, ht, ?_⟩
      dsimp [g]; rw [hf1]; field_simp [(sub_pos.mpr ht.2).ne']; ring
  rw [fDivSubgrad_def, fDivSubgrad_def, himg]
  have hmono : Monotone (fun y : ℝ ↦ A * y + B) :=
    fun _ _ hxy ↦ add_le_add_left (mul_le_mul_of_nonneg_left hxy hA.le) B
  have hcont : Continuous (fun y : ℝ ↦ A * y + B) :=
    (continuous_const.mul continuous_id).add continuous_const
  exact (hmono.map_csSup_of_continuousAt hcont.continuousAt hS_ne hS_bdd).symm

/-- Pointwise scaling and affine-shift invariance of `fDivIntegrand` for $A > 0$. -/
theorem fDivIntegrand_const_mul_add_sub_one {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {A : ℝ} (hA : 0 < A) (B : ℝ) (t : ℝ) :
    fDivIntegrand (fun s ↦ A * f s + B * (s - 1)) t = ENNReal.ofReal A * fDivIntegrand f t := by
  rw [fDivIntegrand_def, fDivIntegrand_def, fDivSubgrad_const_mul_add_sub_one hf hf1 hA B]
  have hpt (s : ℝ) : ENNReal.ofReal (A * f s + B * (s - 1) - (A * fDivSubgrad f + B) * (s - 1)) =
      ENNReal.ofReal A * ENNReal.ofReal (f s - fDivSubgrad f * (s - 1)) := by
    rw [show A * f s + B * (s - 1) - (A * fDivSubgrad f + B) * (s - 1) =
      A * (f s - fDivSubgrad f * (s - 1)) by ring, ENNReal.ofReal_mul hA.le]
  by_cases ht : 0 < t
  · rw [fDivShifted_of_pos _ _ ht, fDivShifted_of_pos _ _ ht, hpt t]
  · rw [fDivShifted_of_nonpos _ _ (not_lt.mp ht), fDivShifted_of_nonpos _ _ (not_lt.mp ht),
      ENNReal.mul_iSup]; exact iSup_congr fun s ↦ hpt s

/-- Positive scaling and affine-shift identity for `fDiv` under $t \mapsto A f(t) + B (t - 1)$. -/
theorem fDiv_const_mul_add_sub_one {α : Type*} [MeasurableSpace α] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {A : ℝ} (hA : 0 < A) (B : ℝ) (ν μ : Measure α) :
    fDiv (fun t ↦ A * f t + B * (t - 1)) ν μ = ENNReal.ofReal A * fDiv f ν μ := by
  by_cases hνμ : ν ≪ μ
  · rw [fDiv_of_ac _ hνμ, fDiv_of_ac _ hνμ,
      lintegral_congr fun _ ↦ fDivIntegrand_const_mul_add_sub_one hf hf1 hA B _,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · rw [fDiv_of_not_ac _ hνμ, fDiv_of_not_ac _ hνμ, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hA).ne']

/-- Affine-shift invariance of `fDiv` under $t \mapsto f(t) + B (t - 1)$. -/
theorem fDiv_add_sub_one {α : Type*} [MeasurableSpace α] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (B : ℝ) (ν μ : Measure α) :
    fDiv (fun t ↦ f t + B * (t - 1)) ν μ = fDiv f ν μ := by
  simpa only [one_mul, ENNReal.ofReal_one] using
    fDiv_const_mul_add_sub_one hf hf1 zero_lt_one B ν μ

/-- For probability measures $\nu$ and $\mu$, `fDiv klGen ν μ = klDiv ν μ`. -/
theorem fDiv_klGen_eq_klDiv {α : Type*} [MeasurableSpace α] (ν μ : Measure α)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] : fDiv klGen ν μ = klDiv ν μ := by
  have hcvx : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ t * Real.log t) :=
    convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  rw [show klGen = fun t : ℝ ↦ t * Real.log t + (-1 : ℝ) * (t - 1) by ext t; rw [klGen_def]; ring,
    fDiv_add_sub_one hcvx (by simp) (-1) ν μ, fDiv_mul_log ν μ]

section FintypeFullSupport

private lemma measureReal_singleton_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {x : α} (hx : μ {x} ≠ 0) : 0 < μ.real {x} :=
  ENNReal.toReal_pos hx (measure_ne_top μ {x})

private lemma term_shifted_nonneg {α : Type*} [MeasurableSpace α] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {ν μ : Measure α} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] (hν : ∀ x : α, ν {x} ≠ 0) (hμ : ∀ x : α, μ {x} ≠ 0) (x : α) :
    0 ≤ μ.real {x} *
      (f (ν.real {x} / μ.real {x}) - fDivSubgrad f * (ν.real {x} / μ.real {x} - 1)) :=
  mul_nonneg (measureReal_singleton_pos (hμ x)).le (sub_nonneg.mpr (fDivSubgrad_spec hf hf1
    (div_pos (measureReal_singleton_pos (hν x)) (measureReal_singleton_pos (hμ x)))))

private lemma sub_fDivSubgrad_pos_of_ne_one {f : ℝ → ℝ} (hf : IsFDivergenceGenerator f) {t : ℝ}
    (ht : 0 < t) (hne : t ≠ 1) : 0 < f t - fDivSubgrad f * (t - 1) := by
  have hg_gen : IsFDivergenceGenerator (fun s ↦ f s - fDivSubgrad f * (s - 1)) := by
    have h := hf.add_sub_one_mul (-fDivSubgrad f)
    exact ⟨h.strictConvexOn.congr fun _ _ ↦ by ring, by simp [hf.apply_one]⟩
  have hg_nn : ∀ s > 0, 0 ≤ f s - fDivSubgrad f * (s - 1) :=
    fun _ hs ↦ sub_nonneg.mpr (fDivSubgrad_spec hf.convexOn hf.apply_one hs)
  by_contra hle; push Not at hle
  have hgt0 : f t - fDivSubgrad f * (t - 1) = 0 := le_antisymm hle (hg_nn t ht)
  have hstrict := hg_gen.strictConvexOn.2 ht zero_lt_one hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, hgt0, hf.apply_one, mul_zero, sub_self] at hstrict
  linarith [hg_nn ((1 / 2 : ℝ) * t + (1 / 2 : ℝ) * 1) (by linarith)]

section WithFintype
variable {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] {f : ℝ → ℝ}

private lemma sum_sub_subgrad_eq (ν μ : Measure α) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (hμ : ∀ x : α, μ {x} ≠ 0) (a : ℝ) :
    ∑ x : α, μ.real {x} * (f (ν.real {x} / μ.real {x}) - a * (ν.real {x} / μ.real {x} - 1)) =
      ∑ x : α, μ.real {x} * f (ν.real {x} / μ.real {x}) := by
  have hprob (ρ : Measure α) [IsProbabilityMeasure ρ] : ∑ x : α, ρ.real {x} = 1 := by
    have h : ∑ x ∈ (Finset.univ : Finset α), ρ {x} = ρ (Finset.univ : Finset α) :=
      sum_measure_singleton
    simp only [Finset.coe_univ, measure_univ] at h
    rw [show ∑ x : α, ρ.real {x} = (∑ x : α, ρ {x}).toReal by
      rw [ENNReal.toReal_sum fun x _ ↦ measure_ne_top ρ {x}]; rfl, h, ENNReal.toReal_one]
  have hlin : ∑ x : α, μ.real {x} * (a * (ν.real {x} / μ.real {x} - 1)) = 0 := by
    have hpt (x : α) : μ.real {x} * (a * (ν.real {x} / μ.real {x} - 1)) =
        a * (ν.real {x} - μ.real {x}) := by field_simp [(measureReal_singleton_pos (hμ x)).ne']
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, hprob ν, hprob μ, sub_self, mul_zero]
  have hsplit : (∑ x : α, μ.real {x} *
        (f (ν.real {x} / μ.real {x}) - a * (ν.real {x} / μ.real {x} - 1))) =
      (∑ x : α, μ.real {x} * f (ν.real {x} / μ.real {x})) -
        ∑ x : α, μ.real {x} * (a * (ν.real {x} / μ.real {x} - 1)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, hlin, sub_zero]

/-- Nonnegativity of $\sum_x \mu(x) f(\nu(x) / \mu(x))$ for full-support probability measures. -/
theorem sum_mul_f_div_nonneg (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {ν μ : Measure α}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hν : ∀ x : α, ν {x} ≠ 0)
    (hμ : ∀ x : α, μ {x} ≠ 0) : 0 ≤ ∑ x : α, μ.real {x} * f (ν.real {x} / μ.real {x}) := by
  rw [← sum_sub_subgrad_eq ν μ hμ (fDivSubgrad f)]
  exact Finset.sum_nonneg fun x _ ↦ term_shifted_nonneg hf hf1 hν hμ x

/-- Finite-sum evaluation of `fDiv f ν μ` for full-support probability measures. -/
theorem fDiv_fintype_of_fullSupport (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {ν μ : Measure α} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hν : ∀ x : α, ν {x} ≠ 0)
    (hμ : ∀ x : α, μ {x} ≠ 0) :
    fDiv f ν μ = ENNReal.ofReal (∑ x : α, μ.real {x} * f (ν.real {x} / μ.real {x})) := by
  rw [fDiv_of_ac f (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hμ), lintegral_fintype]
  have hterm (x : α) : fDivIntegrand f (ν.rnDeriv μ x).toReal * μ {x} =
      ENNReal.ofReal (μ.real {x} * (f (ν.real {x} / μ.real {x}) -
        fDivSubgrad f * (ν.real {x} / μ.real {x} - 1))) := by
    have hrn : (ν.rnDeriv μ x).toReal = ν.real {x} / μ.real {x} := by
      rw [Measure.rnDeriv_eq_measure_singleton_div (hμ x) (measure_ne_top μ {x}),
        ENNReal.toReal_div]; rfl
    rw [hrn, fDivIntegrand_def, fDivShifted_of_pos f _
      (div_pos (measureReal_singleton_pos (hν x)) (measureReal_singleton_pos (hμ x))),
      ← ofReal_measureReal (μ := μ) (s := {x}), mul_comm,
      ENNReal.ofReal_mul (measureReal_singleton_pos (hμ x)).le]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ term_shifted_nonneg hf hf1 hν hμ x,
    sum_sub_subgrad_eq ν μ hμ]

/-- Real-valued finite-sum evaluation of `(fDiv f ν μ).toReal` on a finite space. -/
theorem toReal_fDiv_fintype_of_fullSupport (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {ν μ : Measure α} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hν : ∀ x : α, ν {x} ≠ 0)
    (hμ : ∀ x : α, μ {x} ≠ 0) :
    (fDiv f ν μ).toReal = ∑ x : α, μ.real {x} * f (ν.real {x} / μ.real {x}) := by
  rw [fDiv_fintype_of_fullSupport hf hf1 hν hμ,
    ENNReal.toReal_ofReal (sum_mul_f_div_nonneg hf hf1 hν hμ)]

/-- Strict Gibbs zero characterization for the real finite $f$-divergence sum. -/
theorem sum_mul_f_div_eq_zero_iff_of_fullSupport (hf : IsFDivergenceGenerator f) {ν μ : Measure α}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hν : ∀ x : α, ν {x} ≠ 0)
    (hμ : ∀ x : α, μ {x} ≠ 0) : ∑ x : α, μ.real {x} * f (ν.real {x} / μ.real {x}) = 0 ↔ ν = μ := by
  constructor
  · intro h0; rw [← sum_sub_subgrad_eq ν μ hμ (fDivSubgrad f)] at h0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      fun x _ ↦ term_shifted_nonneg hf.convexOn hf.apply_one hν hμ x).mp h0
    refine Measure.ext_of_singleton fun x ↦ ?_
    have hνx := measureReal_singleton_pos (hν x); have hμx := measureReal_singleton_pos (hμ x)
    have hsub0 := (mul_eq_zero.mp (hall x (Finset.mem_univ x))).resolve_left hμx.ne'
    have hr1 : ν.real {x} / μ.real {x} = 1 := by
      by_contra hne; exact (sub_fDivSubgrad_pos_of_ne_one hf (div_pos hνx hμx) hne).ne' hsub0
    rw [← ofReal_measureReal (μ := ν) (s := {x}), ← ofReal_measureReal (μ := μ) (s := {x}),
      (div_eq_one_iff_eq hμx.ne').mp hr1]
  · rintro rfl; exact Finset.sum_eq_zero fun x _ ↦ by
      rw [div_self (measureReal_singleton_pos (hμ x)).ne', hf.apply_one, mul_zero]

end WithFintype

/-- Finiteness (`≠ ⊤`) of `fDiv f ν μ` for full-support probability measures on a finite space. -/
theorem fDiv_ne_top_of_fintype_fullSupport {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {ν μ : Measure α} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hν : ∀ x : α, ν {x} ≠ 0) (hμ : ∀ x : α, μ {x} ≠ 0) : fDiv f ν μ ≠ ⊤ := by
  cases nonempty_fintype α
  rw [fDiv_fintype_of_fullSupport hf hf1 hν hμ]; exact ENNReal.ofReal_ne_top

/-- Strict Gibbs zero characterization for `fDiv` on finite full-support probability measures. -/
theorem fDiv_eq_zero_iff_of_fintype_fullSupport {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] {f : ℝ → ℝ} (hf : IsFDivergenceGenerator f) {ν μ : Measure α}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hν : ∀ x : α, ν {x} ≠ 0)
    (hμ : ∀ x : α, μ {x} ≠ 0) : fDiv f ν μ = 0 ↔ ν = μ := by
  cases nonempty_fintype α
  rw [fDiv_fintype_of_fullSupport hf.convexOn hf.apply_one hν hμ, ENNReal.ofReal_eq_zero]
  have hnn := sum_mul_f_div_nonneg hf.convexOn hf.apply_one hν hμ
  exact ⟨fun hle ↦ (sum_mul_f_div_eq_zero_iff_of_fullSupport hf hν hμ).mp (le_antisymm hle hnn),
    fun h ↦ ((sum_mul_f_div_eq_zero_iff_of_fullSupport hf hν hμ).mpr h).le⟩

end FintypeFullSupport
end ScalingAndFinite

/-! ### 3. Generator equivalence and Csiszár's affine uniqueness theorem -/

section Equivalence

/-- Proportionality equivalence of $f$-divergence generators on measurable subsets of
$\mathbb{R}$. -/
def FDivEquivalent (f g : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ X : Set ℝ, MeasurableSet X →
    ∀ (ν μ : Measure ↥X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ],
      fDiv g ν μ = ENNReal.ofReal c * fDiv f ν μ
theorem fDivEquivalent_def (f g : ℝ → ℝ) :
    FDivEquivalent f g = (∃ c : ℝ, 0 < c ∧ ∀ X : Set ℝ, MeasurableSet X →
      ∀ (ν μ : Measure ↥X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ],
        fDiv g ν μ = ENNReal.ofReal c * fDiv f ν μ) := by rfl
@[refl] theorem FDivEquivalent.refl (f : ℝ → ℝ) : FDivEquivalent f f :=
  ⟨1, zero_lt_one, fun _ _ _ _ _ _ ↦ by simp⟩
@[symm] theorem FDivEquivalent.symm {f g : ℝ → ℝ} (h : FDivEquivalent f g) :
    FDivEquivalent g f := by
  obtain ⟨c, hc, hfg⟩ := h; refine ⟨c⁻¹, inv_pos.mpr hc, fun X hX ν μ _ _ ↦ ?_⟩
  rw [hfg X hX ν μ, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
    inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
theorem FDivEquivalent.trans {f g h : ℝ → ℝ}
    (hfg : FDivEquivalent f g) (hgh : FDivEquivalent g h) : FDivEquivalent f h := by
  obtain ⟨c₁, hc₁, h₁⟩ := hfg; obtain ⟨c₂, hc₂, h₂⟩ := hgh
  refine ⟨c₂ * c₁, mul_pos hc₂ hc₁, fun X hX ν μ _ _ ↦ ?_⟩
  rw [h₂ X hX ν μ, h₁ X hX ν μ, ← mul_assoc, ← ENNReal.ofReal_mul hc₂.le]

/-- Proportionality equivalence of a generator $f$ to Kullback–Leibler divergence on subsets of
$\mathbb{R}$. -/
def IsKLEquivalent (f : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ X : Set ℝ, MeasurableSet X →
    ∀ (ν μ : Measure ↥X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ],
      fDiv f ν μ = ENNReal.ofReal c * klDiv ν μ
theorem isKLEquivalent_def (f : ℝ → ℝ) :
    IsKLEquivalent f = (∃ c : ℝ, 0 < c ∧ ∀ X : Set ℝ, MeasurableSet X →
      ∀ (ν μ : Measure ↥X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ],
        fDiv f ν μ = ENNReal.ofReal c * klDiv ν μ) := by rfl

/-- Positive scaling and affine perturbation $g(x) = A f(x) + B (x - 1)$ yields $f \sim g$. -/
theorem fDivEquivalent_of_exists_affine {f g : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (h : ∃ A > 0, ∃ B : ℝ, ∀ x > 0, g x = A * f x + B * (x - 1)) :
    FDivEquivalent f g := by
  obtain ⟨A, hA, B, hAB⟩ := h
  exact ⟨A, hA, fun _ _ ν μ _ _ ↦ by
    rw [fDiv_congr_Ioi hAB ν μ, fDiv_const_mul_add_sub_one hf hf1 hA B ν μ]⟩

private lemma two_point_fDiv_slope_eq {f g : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hg : ConvexOn ℝ (Set.Ioi 0) g) (hg1 : g 1 = 0) {c : ℝ} (hc : 0 < c)
    (heq : ∀ X : Set ℝ, MeasurableSet X →
      ∀ (ν μ : Measure ↥X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ],
        fDiv g ν μ = ENNReal.ofReal c * fDiv f ν μ)
    {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hv1 : 1 < v) :
    (g u - c * f u) / (u - 1) = (g v - c * f v) / (v - 1) := by
  classical
  let X : Set ℝ := {(0 : ℝ), 1}; have hX_fin : X.Finite := (Set.finite_singleton 1).insert 0
  let _ : Fintype ↥X := hX_fin.fintype
  let x₀ : ↥X := ⟨0, by simp [X]⟩; let x₁ : ↥X := ⟨1, by simp [X]⟩
  have hx01 : x₀ ≠ x₁ := fun h ↦ zero_ne_one (congrArg Subtype.val h)
  have hx_cases : ∀ x : ↥X, x = x₀ ∨ x = x₁ := fun ⟨r, hr⟩ ↦ by
    rcases Set.mem_insert_iff.mp hr with rfl | hr1
    · exact Or.inl rfl
    · obtain rfl := Set.mem_singleton_iff.mp hr1; exact Or.inr rfl
  have hvu : 0 < v - u := by linarith
  set m₀ : ℝ := (v - 1) / (v - u); set m₁ : ℝ := (1 - u) / (v - u)
  set n₀ : ℝ := u * m₀; set n₁ : ℝ := v * m₁
  have hm₀ : 0 < m₀ := div_pos (sub_pos.mpr hv1) hvu
  have hm₁ : 0 < m₁ := div_pos (sub_pos.mpr hu1) hvu
  have hn₀ : 0 < n₀ := mul_pos hu0 hm₀; have hn₁ : 0 < n₁ := mul_pos (zero_lt_one.trans hv1) hm₁
  let μ : Measure ↥X := ENNReal.ofReal m₀ • Measure.dirac x₀ + ENNReal.ofReal m₁ • Measure.dirac x₁
  let ν : Measure ↥X := ENNReal.ofReal n₀ • Measure.dirac x₀ + ENNReal.ofReal n₁ • Measure.dirac x₁
  have hprob (a₀ a₁ : ℝ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hasum : a₀ + a₁ = 1) :
      IsProbabilityMeasure
        (ENNReal.ofReal a₀ • Measure.dirac x₀ + ENNReal.ofReal a₁ • Measure.dirac x₁) := by
    refine ⟨?_⟩
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ha₀.le ha₁.le, hasum, ENNReal.ofReal_one]
  let _ : IsProbabilityMeasure μ :=
    hprob m₀ m₁ hm₀ hm₁ (by dsimp [m₀, m₁]; field_simp [hvu.ne']; ring)
  let _ : IsProbabilityMeasure ν :=
    hprob n₀ n₁ hn₀ hn₁ (by dsimp [n₀, n₁, m₀, m₁]; field_simp [hvu.ne']; ring)
  have hval_x₀ (a₀ a₁ : ℝ) :
      (ENNReal.ofReal a₀ • Measure.dirac x₀ + ENNReal.ofReal a₁ • Measure.dirac x₁) {x₀} =
        ENNReal.ofReal a₀ := by
    simp [Measure.dirac_apply' _ (measurableSet_singleton x₀), hx01.symm]
  have hval_x₁ (a₀ a₁ : ℝ) :
      (ENNReal.ofReal a₀ • Measure.dirac x₀ + ENNReal.ofReal a₁ • Measure.dirac x₁) {x₁} =
        ENNReal.ofReal a₁ := by simp [Measure.dirac_apply' _ (measurableSet_singleton x₁), hx01]
  have hμ_full : ∀ x : ↥X, μ {x} ≠ 0 := fun x ↦ by
    rcases hx_cases x with rfl | rfl <;> [rw [hval_x₀]; rw [hval_x₁]] <;>
      exact (ENNReal.ofReal_pos.mpr ‹_›).ne'
  have hν_full : ∀ x : ↥X, ν {x} ≠ 0 := fun x ↦ by
    rcases hx_cases x with rfl | rfl <;> [rw [hval_x₀]; rw [hval_x₁]] <;>
      exact (ENNReal.ofReal_pos.mpr ‹_›).ne'
  have hsum_eval (φ : ℝ → ℝ) :
      (∑ x : ↥X, μ.real {x} * φ (ν.real {x} / μ.real {x})) = m₀ * φ u + m₁ * φ v := by
    rw [show (Finset.univ : Finset ↥X) = {x₀, x₁} by ext x; simp [hx_cases x], Finset.sum_pair hx01]
    simp only [μ, ν, Measure.real, hval_x₀, hval_x₁, ENNReal.toReal_ofReal hm₀.le,
      ENNReal.toReal_ofReal hm₁.le, ENNReal.toReal_ofReal hn₀.le, ENNReal.toReal_ofReal hn₁.le]
    dsimp [n₀, n₁]; rw [mul_div_cancel_right₀ u hm₀.ne', mul_div_cancel_right₀ v hm₁.ne']
  have hId := heq X hX_fin.measurableSet ν μ
  rw [fDiv_fintype_of_fullSupport hg hg1 hν_full hμ_full,
    fDiv_fintype_of_fullSupport hf hf1 hν_full hμ_full, ← ENNReal.ofReal_mul hc.le] at hId
  have hreal := congrArg ENNReal.toReal hId
  rw [ENNReal.toReal_ofReal (sum_mul_f_div_nonneg hg hg1 hν_full hμ_full),
    ENNReal.toReal_ofReal (mul_nonneg hc.le (sum_mul_f_div_nonneg hf hf1 hν_full hμ_full)),
    hsum_eval g, hsum_eval f] at hreal
  have hmul2 := congrArg (fun z ↦ (v - u) * z)
    (show m₀ * (g u - c * f u) + m₁ * (g v - c * f v) = 0 by linarith)
  dsimp [m₀, m₁] at hmul2; simp only [mul_zero] at hmul2; field_simp [hvu.ne'] at hmul2
  rw [div_eq_div_iff (sub_neg.mpr hu1).ne (sub_pos.mpr hv1).ne']; linarith

/-- **Csiszár's generator uniqueness theorem**: two $f$-divergence generators $f$ and $g$ satisfy
`FDivEquivalent f g` iff $g(x) = A f(x) + B (x - 1)$ on $(0, \infty)$ for some $A > 0$. -/
theorem fDivEquivalent_iff_exists_affine {f g : ℝ → ℝ}
    (hf : IsFDivergenceGenerator f) (hg : IsFDivergenceGenerator g) :
    FDivEquivalent f g ↔ ∃ A > 0, ∃ B : ℝ, ∀ x > 0, g x = A * f x + B * (x - 1) := by
  refine ⟨?_, fDivEquivalent_of_exists_affine hf.convexOn hf.apply_one⟩
  rintro ⟨c, hc, heq⟩; set B : ℝ := (g 2 - c * f 2) / ((2 : ℝ) - 1)
  have h_half : (g (1 / 2) - c * f (1 / 2)) / ((1 / 2 : ℝ) - 1) = B :=
    two_point_fDiv_slope_eq hf.convexOn hf.apply_one hg.convexOn hg.apply_one hc heq
      (by norm_num) (by norm_num) one_lt_two
  refine ⟨c, hc, B, fun x hx ↦ ?_⟩; rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · have hsl : (g x - c * f x) / (x - 1) = B :=
      two_point_fDiv_slope_eq hf.convexOn hf.apply_one hg.convexOn hg.apply_one hc heq
        hx hlt one_lt_two
    linarith [(div_eq_iff (sub_neg.mpr hlt).ne).mp hsl]
  · simp [hf.apply_one, hg.apply_one]
  · have hsl := two_point_fDiv_slope_eq hf.convexOn hf.apply_one hg.convexOn hg.apply_one hc heq
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hgt
    rw [h_half] at hsl; linarith [(div_eq_iff (sub_pos.mpr hgt).ne').mp hsl.symm]

theorem isKLEquivalent_iff_fDivEquivalent_klGen {f : ℝ → ℝ} :
    IsKLEquivalent f ↔ FDivEquivalent klGen f := by
  rw [isKLEquivalent_def, fDivEquivalent_def]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦
    forall_congr' fun ν ↦ forall_congr' fun μ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
      by rw [fDiv_klGen_eq_klDiv ν μ]

theorem isKLEquivalent_iff_fDivEquivalent_mul_log {f : ℝ → ℝ} :
    IsKLEquivalent f ↔ FDivEquivalent (fun x ↦ x * Real.log x) f := by
  rw [isKLEquivalent_def, fDivEquivalent_def]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦
    forall_congr' fun ν ↦ forall_congr' fun μ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
      by rw [fDiv_mul_log ν μ]

/-- The normalized Kullback–Leibler generator `klGen` is an $f$-divergence generator. -/
theorem isFDivergenceGenerator_klGen : IsFDivergenceGenerator klGen :=
  ⟨isStrictBregmanGenerator_klGen.1.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0), klGen_one⟩

/-- `IsKLEquivalent f` holds iff $f(x) = A \, \mathrm{klGen}(x) + B (x - 1)$ on $(0, \infty)$ for
some $A > 0$ and $B \in \mathbb{R}$. -/
theorem isKLEquivalent_iff_exists_affine {f : ℝ → ℝ} (hf : IsFDivergenceGenerator f) :
    IsKLEquivalent f ↔ ∃ A > 0, ∃ B : ℝ, ∀ x > 0, f x = A * klGen x + B * (x - 1) := by
  rw [isKLEquivalent_iff_fDivEquivalent_klGen,
    fDivEquivalent_iff_exists_affine isFDivergenceGenerator_klGen hf]

/-- `IsKLEquivalent f` holds iff $f(x) = A (x \log x) + B (x - 1)$ on $(0, \infty)$ for some
$A > 0$ and $B \in \mathbb{R}$. -/
theorem isKLEquivalent_iff_exists_affine_mul_log {f : ℝ → ℝ} (hf : IsFDivergenceGenerator f) :
    IsKLEquivalent f ↔ ∃ A > 0, ∃ B : ℝ, ∀ x > 0, f x = A * (x * Real.log x) + B * (x - 1) := by
  have hml : IsFDivergenceGenerator (fun x ↦ x * Real.log x) :=
    ⟨Real.strictConvexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0), by simp⟩
  rw [isKLEquivalent_iff_fDivEquivalent_mul_log, fDivEquivalent_iff_exists_affine hml hf]

universe u in
/-- Universe-polymorphic KL proportionality across arbitrary measurable spaces. -/
theorem IsKLEquivalent.exists_const_mul_klDiv {f : ℝ → ℝ}
    (hkl : IsKLEquivalent f) (hf : IsFDivergenceGenerator f) :
    ∃ c : ℝ, 0 < c ∧ ∀ {α : Type u} [MeasurableSpace α] (ν μ : Measure α)
      [IsProbabilityMeasure ν] [IsProbabilityMeasure μ],
      fDiv f ν μ = ENNReal.ofReal c * klDiv ν μ := by
  obtain ⟨A, hA, B, hAB⟩ := (isKLEquivalent_iff_exists_affine_mul_log hf).mp hkl
  have hcvx : ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ x * Real.log x) :=
    convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  refine ⟨A, hA, fun {_} _ ν μ _ _ ↦ ?_⟩
  rw [fDiv_congr_Ioi hAB ν μ, fDiv_const_mul_add_sub_one hcvx (by simp) hA B ν μ, fDiv_mul_log ν μ]

end Equivalence

/-! ### 4. Derivative range, inverse $(f')^{-1}$, inverse function theorem, and 1D Sard -/

section InverseDerivativeAndSard

/-- The open interval range $f'((0, \infty)) \subseteq \mathbb{R}$ of `deriv f` on $(0, \infty)$. -/
noncomputable def fDerivRange (f : ℝ → ℝ) : Set ℝ := deriv f '' Set.Ioi 0
theorem fDerivRange_def (f : ℝ → ℝ) : fDerivRange f = deriv f '' Set.Ioi 0 := by rfl
@[simp, grind =] theorem mem_fDerivRange_iff {f : ℝ → ℝ} {y : ℝ} :
    y ∈ fDerivRange f ↔ ∃ x > 0, deriv f x = y := by simp [fDerivRange_def]

/-- The inverse $(f')^{-1} : \mathbb{R} \to \mathbb{R}$ of `deriv f` on $(0, \infty)$. -/
noncomputable def invFDeriv (f : ℝ → ℝ) (y : ℝ) : ℝ := Function.invFunOn (deriv f) (Set.Ioi 0) y
theorem invFDeriv_def (f : ℝ → ℝ) (y : ℝ) :
    invFDeriv f y = Function.invFunOn (deriv f) (Set.Ioi 0) y := by rfl

/-- The critical set $Z = \{x \in (0, \infty) : f''(x) = 0\}$ on $(0, \infty)$. -/
noncomputable def fCriticalSet (f : ℝ → ℝ) : Set ℝ := {x ∈ Set.Ioi 0 | deriv (deriv f) x = 0}
theorem fCriticalSet_def (f : ℝ → ℝ) :
    fCriticalSet f = {x ∈ Set.Ioi 0 | deriv (deriv f) x = 0} := by rfl
@[simp, grind =] theorem mem_fCriticalSet_iff {f : ℝ → ℝ} {x : ℝ} :
    x ∈ fCriticalSet f ↔ 0 < x ∧ deriv (deriv f) x = 0 := by simp [fCriticalSet_def]

section ForGen
variable {f : ℝ → ℝ}

theorem deriv_mem_fDerivRange {x : ℝ} (hx : 0 < x) : deriv f x ∈ fDerivRange f :=
  mem_fDerivRange_iff.mpr ⟨x, hx, rfl⟩
/-- For a $C^2$ $f$-divergence generator $f$, `fDerivRange f` is convex in $\mathbb{R}$. -/
theorem convex_fDerivRange (hf : IsC2FDivergenceGenerator f) : Convex ℝ (fDerivRange f) := by
  rw [fDerivRange_def]; exact (isPreconnected_Ioi.image (deriv f) hf.continuousOn_deriv).convex
/-- For a $C^2$ $f$-divergence generator $f$, `fDerivRange f` is open in $\mathbb{R}$. -/
theorem isOpen_fDerivRange (hf : IsC2FDivergenceGenerator f) : IsOpen (fDerivRange f) := by
  rw [isOpen_iff_mem_nhds]; intro y hy; obtain ⟨x, hx, rfl⟩ := mem_fDerivRange_iff.mp hy
  have ha : 0 < x / 2 := half_pos hx
  have hb : 0 < x + 1 := hx.trans (lt_add_of_pos_right x zero_lt_one)
  refine Filter.mem_of_superset (Ioo_mem_nhds (hf.strictMonoOn_deriv ha hx (half_lt_self hx))
    (hf.strictMonoOn_deriv hx hb (lt_add_of_pos_right x zero_lt_one))) fun z hz ↦
    (convex_fDerivRange hf).ordConnected.out
      (deriv_mem_fDerivRange ha) (deriv_mem_fDerivRange hb) ⟨hz.1.le, hz.2.le⟩

theorem invFDeriv_pos {y : ℝ} (hy : y ∈ fDerivRange f) : 0 < invFDeriv f y := by
  rw [invFDeriv_def]; rw [fDerivRange_def] at hy; exact (Function.invFunOn_pos hy).1
@[simp, grind =] theorem deriv_invFDeriv {y : ℝ} (hy : y ∈ fDerivRange f) :
    deriv f (invFDeriv f y) = y := by
  rw [invFDeriv_def]; rw [fDerivRange_def] at hy; exact (Function.invFunOn_pos hy).2
/-- Left-inverse identity `invFDeriv f (deriv f x) = x` for $x > 0$. -/
theorem invFDeriv_deriv (hf : IsC2FDivergenceGenerator f) {x : ℝ} (hx : 0 < x) :
    invFDeriv f (deriv f x) = x :=
  hf.strictMonoOn_deriv.injOn (invFDeriv_pos (deriv_mem_fDerivRange hx)) hx
    (deriv_invFDeriv (deriv_mem_fDerivRange hx))
/-- Strict monotonicity of `invFDeriv f` on `fDerivRange f`. -/
theorem strictMonoOn_invFDeriv (hf : IsC2FDivergenceGenerator f) :
    StrictMonoOn (invFDeriv f) (fDerivRange f) := fun _ hy₁ _ hy₂ hlt ↦ by
  rwa [← hf.strictMonoOn_deriv.lt_iff_lt (invFDeriv_pos hy₁) (invFDeriv_pos hy₂),
    deriv_invFDeriv hy₁, deriv_invFDeriv hy₂]
theorem invFDeriv_lt_invFDeriv_iff (hf : IsC2FDivergenceGenerator f) {y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ fDerivRange f) (hy₂ : y₂ ∈ fDerivRange f) :
    invFDeriv f y₁ < invFDeriv f y₂ ↔ y₁ < y₂ := (strictMonoOn_invFDeriv hf).lt_iff_lt hy₁ hy₂

/-- Continuity of `invFDeriv f` on `fDerivRange f` for a $C^2$ $f$-divergence generator $f$. -/
theorem continuousOn_invFDeriv (hf : IsC2FDivergenceGenerator f) :
    ContinuousOn (invFDeriv f) (fDerivRange f) := by
  intro y hy; rw [Metric.continuousWithinAt_iff]; intro ε hε
  set x := invFDeriv f y; have hx : 0 < x := invFDeriv_pos hy
  set x₁ := max (x / 2) (x - ε / 2); set x₂ := x + ε / 2
  have hx₁_pos : 0 < x₁ := (half_pos hx).trans_le (le_max_left _ _)
  have hx₂_pos : 0 < x₂ := by dsimp [x₂]; linarith
  have hy₁ : deriv f x₁ < y :=
    deriv_invFDeriv hy ▸ hf.strictMonoOn_deriv hx₁_pos hx (max_lt (half_lt_self hx) (by linarith))
  have hy₂ : y < deriv f x₂ :=
    deriv_invFDeriv hy ▸ hf.strictMonoOn_deriv hx hx₂_pos (by dsimp [x₂]; linarith)
  refine ⟨min (y - deriv f x₁) (deriv f x₂ - y), lt_min (sub_pos.mpr hy₁) (sub_pos.mpr hy₂), ?_⟩
  intro z hz hdist; rw [Real.dist_eq, abs_lt] at hdist ⊢
  have hlo : x₁ < invFDeriv f z := invFDeriv_deriv hf hx₁_pos ▸ strictMonoOn_invFDeriv hf
    (deriv_mem_fDerivRange hx₁_pos) hz (by linarith [min_le_left (y - deriv f x₁) (deriv f x₂ - y)])
  have hhi : invFDeriv f z < x₂ := invFDeriv_deriv hf hx₂_pos ▸ strictMonoOn_invFDeriv hf hz
    (deriv_mem_fDerivRange hx₂_pos) (by linarith [min_le_right (y - deriv f x₁) (deriv f x₂ - y)])
  exact ⟨by linarith [le_max_right (x / 2) (x - ε / 2)], by dsimp [x₂] at hhi; linarith⟩

/-- **Inverse function theorem for `invFDeriv`** at a non-critical value $y \in f'((0, \infty))$. -/
theorem hasStrictDerivAt_invFDeriv (hf : IsC2FDivergenceGenerator f) {y : ℝ}
    (hy : y ∈ fDerivRange f) (hcrit : deriv (deriv f) (invFDeriv f y) ≠ 0) :
    HasStrictDerivAt (invFDeriv f) (deriv (deriv f) (invFDeriv f y))⁻¹ y := by
  have hx : 0 < invFDeriv f y := invFDeriv_pos hy
  have hcont : ContinuousAt (invFDeriv f) y :=
    (continuousOn_invFDeriv hf).continuousAt ((isOpen_fDerivRange hf).mem_nhds hy)
  have hstrict : HasStrictDerivAt (deriv f) (deriv (deriv f) (invFDeriv f y)) (invFDeriv f y) :=
    (hf.contDiffAt_deriv_of_pos hx).hasStrictDerivAt
      (hf.differentiableAt_deriv_of_pos hx).hasDerivAt one_ne_zero
  have hright : ∀ᶠ z in 𝓝 y, deriv f (invFDeriv f z) = z := by
    filter_upwards [(isOpen_fDerivRange hf).mem_nhds hy] with z hz using deriv_invFDeriv hz
  exact hstrict.of_local_left_inverse hcont hcrit hright

theorem deriv_invFDeriv_of_ne_zero (hf : IsC2FDivergenceGenerator f) {y : ℝ}
    (hy : y ∈ fDerivRange f) (hcrit : deriv (deriv f) (invFDeriv f y) ≠ 0) :
    deriv (invFDeriv f) y = (deriv (deriv f) (invFDeriv f y))⁻¹ :=
  (hasStrictDerivAt_invFDeriv hf hy hcrit).hasDerivAt.deriv

theorem mem_fDerivRange_sdiff_image_fCriticalSet_iff (hf : IsC2FDivergenceGenerator f) {y : ℝ} :
    y ∈ fDerivRange f \ (deriv f '' fCriticalSet f) ↔
      y ∈ fDerivRange f ∧ 0 < deriv (deriv f) (invFDeriv f y) := by
  constructor
  · rintro ⟨hy, hnot⟩; have hx : 0 < invFDeriv f y := invFDeriv_pos hy
    refine ⟨hy, lt_of_le_of_ne' (hf.deriv2_nonneg hx) fun h0 ↦ hnot ?_⟩
    exact ⟨invFDeriv f y, mem_fCriticalSet_iff.mpr ⟨hx, h0⟩, deriv_invFDeriv hy⟩
  · rintro ⟨hy, hpos⟩; refine ⟨hy, ?_⟩; rintro ⟨x, hx, rfl⟩
    obtain ⟨hx_pos, hx0⟩ := mem_fCriticalSet_iff.mp hx
    rw [invFDeriv_deriv hf hx_pos, hx0] at hpos; exact lt_irrefl 0 hpos

/-- The non-critical derivative range $f'((0, \infty)) \setminus f'(Z)$ is open in $\mathbb{R}$. -/
theorem isOpen_fDerivRange_sdiff_image_fCriticalSet (hf : IsC2FDivergenceGenerator f) :
    IsOpen (fDerivRange f \ (deriv f '' fCriticalSet f)) := by
  have hcomp : ContinuousOn (fun y ↦ deriv (deriv f) (invFDeriv f y)) (fDerivRange f) :=
    hf.continuousOn_deriv_deriv.comp (continuousOn_invFDeriv hf) fun _ hy ↦ invFDeriv_pos hy
  have heq : fDerivRange f \ (deriv f '' fCriticalSet f) =
      fDerivRange f ∩ (fun y ↦ deriv (deriv f) (invFDeriv f y)) ⁻¹' Set.Ioi 0 := by
    ext y; simpa using mem_fDerivRange_sdiff_image_fCriticalSet_iff hf
  rw [heq]; exact hcomp.isOpen_inter_preimage (isOpen_fDerivRange hf) isOpen_Ioi

/-- `invFDeriv f` is $C^1$ on the open non-critical range $f'((0, \infty)) \setminus f'(Z)$. -/
theorem contDiffOn_invFDeriv (hf : IsC2FDivergenceGenerator f) :
    ContDiffOn ℝ 1 (invFDeriv f) (fDerivRange f \ (deriv f '' fCriticalSet f)) := by
  set U := fDerivRange f \ (deriv f '' fCriticalSet f)
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen (isOpen_fDerivRange_sdiff_image_fCriticalSet hf)]
  refine ⟨fun y hy ↦ ?_, by simp, ?_⟩
  · obtain ⟨hy_mem, hpos⟩ := (mem_fDerivRange_sdiff_image_fCriticalSet_iff hf).mp hy
    exact (hasStrictDerivAt_invFDeriv hf hy_mem
      hpos.ne').hasDerivAt.differentiableAt.differentiableWithinAt
  · rw [contDiffOn_zero]
    have hcomp : ContinuousOn (fun y ↦ (deriv (deriv f) (invFDeriv f y))⁻¹) U :=
      ContinuousOn.inv₀ (hf.continuousOn_deriv_deriv.comp
        ((continuousOn_invFDeriv hf).mono Set.sdiff_subset) fun _ hy ↦ invFDeriv_pos hy.1)
        fun _ hy ↦ ((mem_fDerivRange_sdiff_image_fCriticalSet_iff hf).mp hy).2.ne'
    refine hcomp.congr fun y hy ↦ ?_
    obtain ⟨hy_mem, hpos⟩ := (mem_fDerivRange_sdiff_image_fCriticalSet_iff hf).mp hy
    exact deriv_invFDeriv_of_ne_zero hf hy_mem hpos.ne'

/-- **One-dimensional Sard theorem**: $f'(\{x > 0 : f''(x) = 0\})$ has Lebesgue measure zero. -/
theorem volume_image_fCriticalSet_eq_zero (hf : IsC2FDivergenceGenerator f) :
    MeasureTheory.volume (deriv f '' fCriticalSet f) = 0 := by
  refine TauCeti.addHaar_image_eq_zero_of_fderiv_eq_zero MeasureTheory.volume (n := 1) (k := 1)
    (fun x hx ↦ hf.contDiffAt_deriv_of_pos (mem_fCriticalSet_iff.mp hx).1) le_rfl (by simp) ?_
  intro x hx; obtain ⟨hx_pos, hx0⟩ := mem_fCriticalSet_iff.mp hx
  have hdf := (hf.differentiableAt_deriv_of_pos hx_pos).hasDerivAt
  rw [hx0] at hdf; simpa using hdf.hasFDerivAt.fderiv

end ForGen

/-- Almost-everywhere measurability of `x ↦ invFDeriv f (g x)` when `g ∈ fDerivRange f` a.e. -/
theorem aemeasurable_invFDeriv_comp {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℝ → ℝ}
    (hf : IsC2FDivergenceGenerator f) {g : α → ℝ} (hg : AEMeasurable g μ)
    (hmem : ∀ᵐ x ∂μ, g x ∈ fDerivRange f) : AEMeasurable (fun x ↦ invFDeriv f (g x)) μ := by
  classical
  let φ : ℝ → ℝ := (fDerivRange f).piecewise (invFDeriv f) 0
  have hφ : Measurable φ := (continuousOn_invFDeriv hf).measurable_piecewise
    continuousOn_const (isOpen_fDerivRange hf).measurableSet
  refine (hφ.comp_aemeasurable hg).congr ?_
  filter_upwards [hmem] with x hx using Set.piecewise_eq_of_mem _ _ _ hx

/-- The normalized Kullback–Leibler generator `klGen` is a $C^2$ $f$-divergence generator. -/
theorem isC2FDivergenceGenerator_klGen : IsC2FDivergenceGenerator klGen := by
  have hcd_mul : ContDiffOn ℝ 2 (fun u : ℝ ↦ u * Real.log u) (Set.Ioi 0) :=
    contDiffOn_id.mul (Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx)
  have hcd : ContDiffOn ℝ 2 klGen (Set.Ioi 0) :=
    ((hcd_mul.sub contDiffOn_id).add (contDiffOn_const (c := (1 : ℝ)))).congr
      fun u _ ↦ klGen_def u
  exact ⟨hcd, isFDivergenceGenerator_klGen.strictConvexOn, klGen_one⟩
@[simp, grind =] theorem fDerivRange_klGen : fDerivRange klGen = Set.univ := by
  ext y; simp only [mem_fDerivRange_iff, Set.mem_univ, iff_true]
  exact ⟨Real.exp y, Real.exp_pos y, by rw [deriv_klGen_of_pos (Real.exp_pos y), Real.log_exp]⟩
@[simp, grind =] theorem invFDeriv_klGen (y : ℝ) : invFDeriv klGen y = Real.exp y :=
  calc invFDeriv klGen y
      = invFDeriv klGen (deriv klGen (Real.exp y)) := by
          rw [deriv_klGen_of_pos (Real.exp_pos y), Real.log_exp]
    _ = Real.exp y := invFDeriv_deriv isC2FDivergenceGenerator_klGen (Real.exp_pos y)

end InverseDerivativeAndSard

/-! ### 5. Legendre auxiliary function $h(x) = f(x) - x f'(x)$ and KL characterization -/

section LegendreDualAux

/-- The auxiliary function $h(x) = f(x) - x f'(x)$ associated with a generator $f$. -/
noncomputable def fLegendreDualAux (f : ℝ → ℝ) (x : ℝ) : ℝ := f x - x * deriv f x
theorem fLegendreDualAux_def (f : ℝ → ℝ) (x : ℝ) :
    fLegendreDualAux f x = f x - x * deriv f x := by rfl

section ForGen
variable {f : ℝ → ℝ}

/-- For a $C^2$ $f$-divergence generator $f$ and $x > 0$, $h'(x) = -x f''(x)$. -/
theorem hasDerivAt_fLegendreDualAux (hf : IsC2FDivergenceGenerator f) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fLegendreDualAux f) (-x * deriv (deriv f) x) x := by
  have hf' : HasDerivAt f (deriv f x) x := (hf.differentiableAt_of_pos hx).hasDerivAt
  have hprod : HasDerivAt (fun t ↦ t * deriv f t) (1 * deriv f x + x * deriv (deriv f) x) x :=
    (hasDerivAt_id x).mul (hf.differentiableAt_deriv_of_pos hx).hasDerivAt
  exact ((hf'.sub hprod).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [fLegendreDualAux_def])).congr_deriv (by ring)
theorem deriv_fLegendreDualAux (hf : IsC2FDivergenceGenerator f) {x : ℝ} (hx : 0 < x) :
    deriv (fLegendreDualAux f) x = -x * deriv (deriv f) x :=
  (hasDerivAt_fLegendreDualAux hf hx).deriv
/-- $C^1$ regularity of `fLegendreDualAux f` on $(0, \infty)$. -/
theorem contDiffOn_fLegendreDualAux (hf : IsC2FDivergenceGenerator f) :
    ContDiffOn ℝ 1 (fLegendreDualAux f) (Set.Ioi 0) :=
  ((hf.contDiffOn.of_le (by decide)).sub (contDiffOn_id.mul hf.contDiffOn_deriv)).congr
    fun x _ ↦ fLegendreDualAux_def f x

/-- **Perspective strict derivative**: $t \mapsto f(q / t) \, t$ has strict derivative
`fLegendreDualAux f (q / p)` at $p > 0$ for $q > 0$. -/
theorem hasStrictDerivAt_perspective_fDiv (hf : IsC2FDivergenceGenerator f) {q p : ℝ}
    (hq : 0 < q) (hp : 0 < p) :
    HasStrictDerivAt (fun t ↦ f (q / t) * t) (fLegendreDualAux f (q / p)) p := by
  have hqp : 0 < q / p := div_pos hq hp
  have hf_s : HasStrictDerivAt f (deriv f (q / p)) (q / p) :=
    (hf.contDiffAt_of_pos hqp).hasStrictDerivAt
      (hf.differentiableAt_of_pos hqp).hasDerivAt two_ne_zero
  have hdiv_s : HasStrictDerivAt (fun t ↦ q / t) (-q / p ^ 2) p :=
    (((hasStrictDerivAt_inv hp.ne').const_mul q).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (div_eq_mul_inv q t).symm)).congr_deriv (by ring)
  have hmul := (hf_s.comp p hdiv_s).mul (hasStrictDerivAt_id p)
  exact (hmul.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by dsimp only [Function.comp_apply, id]; rw [fLegendreDualAux_def]; field_simp [hp.ne']; ring)

private lemma eq_apply_one_of_hasDerivAt_zero_Ioi {g : ℝ → ℝ}
    (hg : ∀ x > 0, HasDerivAt g 0 x) {x : ℝ} (hx : 0 < x) : g x = g 1 := by
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) hlt
      (fun y hy ↦ (hg y (hx.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy ↦ hg y (hx.trans hy.1))
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_pos.mpr hlt).ne']
  · rfl
  · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) hgt
      (fun y hy ↦ (hg y (zero_lt_one.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy ↦ hg y (zero_lt_one.trans hy.1))
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_pos.mpr hgt).ne']

/-- **Differential characterization of KL equivalence (sufficiency)**: if $f$ is a $C^2$
$f$-divergence generator and `deriv (fLegendreDualAux f)` is constant on $(0, \infty)$, then
`IsKLEquivalent f`. -/
theorem isKLEquivalent_of_deriv_fLegendreDualAux_const (hf : IsC2FDivergenceGenerator f)
    (hconst : ∀ s > 0, ∀ u > 0, deriv (fLegendreDualAux f) s = deriv (fLegendreDualAux f) u) :
    IsKLEquivalent f := by
  set A : ℝ := -deriv (fLegendreDualAux f) 1
  have hxf'' (x : ℝ) (hx : 0 < x) : x * deriv (deriv f) x = A := by
    have h := hconst x hx 1 zero_lt_one; rw [deriv_fLegendreDualAux hf hx] at h; dsimp [A]; linarith
  have hf'' (x : ℝ) (hx : 0 < x) : deriv (deriv f) x = A * x⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff hx.ne', mul_comm, hxf'' x hx]
  have hA_pos : 0 < A := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f)) one_lt_two
      (fun y hy ↦ (hf.differentiableAt_deriv_of_pos
        (zero_lt_one.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hf.differentiableAt_deriv_of_pos (zero_lt_one.trans hy.1)).hasDerivAt)
    have hdiff := sub_pos.mpr (hf.strictMonoOn_deriv zero_lt_one zero_lt_two one_lt_two)
    rw [← hxf'' c (zero_lt_one.trans hc.1)]
    exact mul_pos (zero_lt_one.trans hc.1) (by rw [hslope]; linarith)
  let ψ : ℝ → ℝ := fun x ↦ deriv f x - A * Real.log x
  have hψ_deriv (x : ℝ) (hx : 0 < x) : HasDerivAt ψ 0 x :=
    ((((hf.differentiableAt_deriv_of_pos hx).hasDerivAt).sub
      ((Real.hasDerivAt_log hx.ne').const_mul A)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [ψ])).congr_deriv (by rw [hf'' x hx, sub_self])
  have hψ_eq (x : ℝ) (hx : 0 < x) : deriv f x - A * Real.log x = deriv f 1 := by
    simpa [ψ] using eq_apply_one_of_hasDerivAt_zero_Ioi hψ_deriv hx
  set B : ℝ := deriv f 1; let φ : ℝ → ℝ := fun x ↦ f x - A * klGen x - B * (x - 1)
  have hφ_deriv (x : ℝ) (hx : 0 < x) : HasDerivAt φ 0 x := by
    have hd_lin : HasDerivAt (fun t : ℝ ↦ B * (t - 1)) B x := by
      simpa using ((hasDerivAt_id x).sub_const (1 : ℝ)).const_mul B
    have hd0 := (((hf.differentiableAt_of_pos hx).hasDerivAt).sub
      ((hasDerivAt_klGen hx).const_mul A)).sub hd_lin
    exact (hd0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by dsimp [B]; linarith [hψ_eq x hx])
  have hφ_eq (x : ℝ) (hx : 0 < x) : f x = A * klGen x + B * (x - 1) := by
    have h := eq_apply_one_of_hasDerivAt_zero_Ioi hφ_deriv hx
    dsimp [φ] at h; rw [hf.apply_one, klGen_one] at h; linarith
  exact (isKLEquivalent_iff_exists_affine hf.isFDivergenceGenerator).mpr ⟨A, hA_pos, B, hφ_eq⟩

/-- **Differential characterization of KL equivalence**: `IsKLEquivalent f` holds iff
`deriv (fLegendreDualAux f)` is constant on $(0, \infty)$. -/
theorem isKLEquivalent_iff_deriv_fLegendreDualAux_const (hf : IsC2FDivergenceGenerator f) :
    IsKLEquivalent f ↔ ∃ c : ℝ, ∀ x > 0, deriv (fLegendreDualAux f) x = c := by
  refine ⟨fun hkl ↦ ?_, fun ⟨c, hc⟩ ↦ isKLEquivalent_of_deriv_fLegendreDualAux_const hf
    fun s hs u hu ↦ (hc s hs).trans (hc u hu).symm⟩
  obtain ⟨A, _, B, hAB⟩ := (isKLEquivalent_iff_exists_affine hf.isFDivergenceGenerator).mp hkl
  refine ⟨-A, fun x hx ↦ ?_⟩
  have hd1_ev : deriv f =ᶠ[𝓝 x] fun t ↦ A * Real.log t + B := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    have hf_ev : f =ᶠ[𝓝 t] fun s ↦ A * klGen s + B * (s - 1) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using hAB s hs
    rw [hf_ev.deriv_eq]
    have hd_lin : HasDerivAt (fun s : ℝ ↦ B * (s - 1)) B t := by
      simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul B
    exact ((((hasDerivAt_klGen ht).const_mul A).add hd_lin).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).deriv
  have hd2 : deriv (deriv f) x = A * x⁻¹ := by
    rw [hd1_ev.deriv_eq]; exact (((Real.hasDerivAt_log hx.ne').const_mul A).add_const B).deriv
  rw [deriv_fLegendreDualAux hf hx, hd2]; field_simp [hx.ne']

/-- Curvature characterization of KL equivalence: `IsKLEquivalent f` holds iff $x \mapsto x f''(x)$
is constant on $(0, \infty)$. -/
theorem isKLEquivalent_iff_mul_deriv2_const (hf : IsC2FDivergenceGenerator f) :
    IsKLEquivalent f ↔ ∃ c : ℝ, ∀ x > 0, x * deriv (deriv f) x = c := by
  rw [isKLEquivalent_iff_deriv_fLegendreDualAux_const hf]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨-c, fun x hx ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨-c, fun x hx ↦ ?_⟩⟩
  · have h := hc x hx; rw [deriv_fLegendreDualAux hf hx] at h; linarith
  · rw [deriv_fLegendreDualAux hf hx]; linarith [hc x hx]

end ForGen

theorem deriv_deriv_klGen_of_pos {x : ℝ} (hx : 0 < x) : deriv (deriv klGen) x = x⁻¹ := by
  have hev : deriv klGen =ᶠ[𝓝 x] Real.log := by
    filter_upwards [Ioi_mem_nhds hx] with t ht using deriv_klGen_of_pos ht
  rw [hev.deriv_eq, Real.deriv_log]
theorem fLegendreDualAux_klGen_of_pos {x : ℝ} (hx : 0 < x) : fLegendreDualAux klGen x = 1 - x := by
  rw [fLegendreDualAux_def, klGen_def, deriv_klGen_of_pos hx]; ring
theorem deriv_fLegendreDualAux_klGen_of_pos {x : ℝ} (hx : 0 < x) :
    deriv (fLegendreDualAux klGen) x = -1 := by
  rw [deriv_fLegendreDualAux isC2FDivergenceGenerator_klGen hx, deriv_deriv_klGen_of_pos hx]
  field_simp [hx.ne']

end LegendreDualAux

/-! ### 6. Standard named generators and non-KL-equivalence benchmarks -/

section StandardGenerators

private lemma not_isKLEquivalent_of_mul_deriv2_ne {f : ℝ → ℝ} (hf : IsC2FDivergenceGenerator f)
    (hne : 1 * deriv (deriv f) 1 ≠ 2 * deriv (deriv f) 2) : ¬ IsKLEquivalent f := by
  rw [isKLEquivalent_iff_mul_deriv2_const hf]
  exact fun ⟨c, hc⟩ ↦ hne ((hc 1 zero_lt_one).trans (hc 2 zero_lt_two).symm)

/-- The normalized Kullback–Leibler generator `klGen` satisfies `IsKLEquivalent klGen`. -/
theorem isKLEquivalent_klGen : IsKLEquivalent klGen :=
  ⟨1, zero_lt_one, fun _ _ _ _ _ _ ↦ by simp [fDiv_klGen_eq_klDiv]⟩

/-- The reverse Kullback–Leibler generator $f(t) = -\log t$. -/
noncomputable def revKLGen (t : ℝ) : ℝ := -Real.log t
theorem revKLGen_def (t : ℝ) : revKLGen t = -Real.log t := by rfl
@[simp, grind =] theorem revKLGen_one : revKLGen 1 = 0 := by simp [revKLGen_def]
theorem isC2FDivergenceGenerator_revKLGen : IsC2FDivergenceGenerator revKLGen :=
  ⟨(Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx).neg, strictConcaveOn_log_Ioi.neg, revKLGen_one⟩
theorem isFDivergenceGenerator_revKLGen : IsFDivergenceGenerator revKLGen :=
  isC2FDivergenceGenerator_revKLGen.isFDivergenceGenerator
private lemma deriv_deriv_revKLGen_of_pos {x : ℝ} (hx : 0 < x) :
    deriv (deriv revKLGen) x = (x ^ 2)⁻¹ := by
  have hd1 : deriv revKLGen =ᶠ[𝓝 x] fun t ↦ -t⁻¹ := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact ((Real.hasDerivAt_log ht.ne').neg.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ revKLGen_def s)).deriv
  rw [hd1.deriv_eq]
  exact (((hasDerivAt_inv hx.ne').neg.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (neg_neg _)).deriv
/-- The reverse Kullback–Leibler generator `revKLGen` is not KL-equivalent. -/
theorem not_isKLEquivalent_revKLGen : ¬ IsKLEquivalent revKLGen :=
  not_isKLEquivalent_of_mul_deriv2_ne isC2FDivergenceGenerator_revKLGen (by
    rw [deriv_deriv_revKLGen_of_pos zero_lt_one, deriv_deriv_revKLGen_of_pos zero_lt_two]; norm_num)

/-- The Hellinger $f$-divergence generator $f(t) = \frac{1}{2}(\sqrt{t} - 1)^2$. -/
noncomputable def hellingerGen (t : ℝ) : ℝ := (Real.sqrt t - 1) ^ 2 / 2
theorem hellingerGen_def (t : ℝ) : hellingerGen t = (Real.sqrt t - 1) ^ 2 / 2 := by rfl
@[simp, grind =] theorem hellingerGen_one : hellingerGen 1 = 0 := by simp [hellingerGen_def]
theorem isC2FDivergenceGenerator_hellingerGen : IsC2FDivergenceGenerator hellingerGen := by
  have hbase : IsFDivergenceGenerator (fun t ↦ (Real.sqrt t - 1) ^ 2) :=
    ⟨isStrictBregmanGenerator_sqrt_sub_one_sq.1.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0),
      by simp⟩
  have hgen : StrictConvexOn ℝ (Set.Ioi 0) hellingerGen :=
    (hbase.const_mul_add_sub_one (by norm_num : (0 : ℝ) < 1 / 2) 0).strictConvexOn.congr
      fun _ _ ↦ by rw [hellingerGen_def]; ring
  have hsqrt : ContDiffOn ℝ 2 Real.sqrt (Set.Ioi 0) :=
    (contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt hx).congr fun t _ ↦ Real.sqrt_eq_rpow t
  have hcd : ContDiffOn ℝ 2 hellingerGen (Set.Ioi 0) :=
    (((hsqrt.sub contDiffOn_const).pow 2).div_const 2).congr fun t _ ↦ (hellingerGen_def t).symm
  exact ⟨hcd, hgen, hellingerGen_one⟩
theorem isFDivergenceGenerator_hellingerGen : IsFDivergenceGenerator hellingerGen :=
  isC2FDivergenceGenerator_hellingerGen.isFDivergenceGenerator
/-- The Hellinger generator `hellingerGen` is not KL-equivalent. -/
theorem not_isKLEquivalent_hellingerGen : ¬ IsKLEquivalent hellingerGen := by
  rw [isKLEquivalent_iff_exists_affine_mul_log isFDivergenceGenerator_hellingerGen]
  rintro ⟨A, _, B, hAB⟩
  have h4 := hAB 4 (by norm_num); have h16 := hAB 16 (by norm_num)
  have hq := hAB (1 / 4) (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; ring
  rw [hellingerGen_def, show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], hlog4] at h4
  rw [hellingerGen_def, show Real.sqrt 16 = 4 by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], hlog16] at h16
  rw [hellingerGen_def, show Real.sqrt (1 / 4) = 1 / 2 by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    show Real.log (1 / 4) = -(2 * Real.log 2) by rw [one_div, Real.log_inv, hlog4]] at hq
  linarith

/-- The Pearson $\chi^2$ $f$-divergence generator $f(t) = \frac{1}{2}(t - 1)^2$. -/
noncomputable def chiSqGen (t : ℝ) : ℝ := (t - 1) ^ 2 / 2
theorem chiSqGen_def (t : ℝ) : chiSqGen t = (t - 1) ^ 2 / 2 := by rfl
@[simp, grind =] theorem chiSqGen_one : chiSqGen 1 = 0 := by simp [chiSqGen_def]
theorem isC2FDivergenceGenerator_chiSqGen : IsC2FDivergenceGenerator chiSqGen := by
  have hbase : IsFDivergenceGenerator (fun t ↦ (t - 1) ^ 2) :=
    ⟨isStrictBregmanGenerator_sub_one_sq.1.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0), by simp⟩
  have hsc : StrictConvexOn ℝ (Set.Ioi 0) chiSqGen :=
    (hbase.const_mul_add_sub_one (by norm_num : (0 : ℝ) < 1 / 2) 0).strictConvexOn.congr
      fun _ _ ↦ by rw [chiSqGen_def]; ring
  have hcd : ContDiffOn ℝ 2 chiSqGen (Set.Ioi 0) :=
    ((((contDiff_id.sub contDiff_const).pow 2).div_const 2).contDiffOn).congr
      fun t _ ↦ (chiSqGen_def t).symm
  exact ⟨hcd, hsc, chiSqGen_one⟩
theorem isFDivergenceGenerator_chiSqGen : IsFDivergenceGenerator chiSqGen :=
  isC2FDivergenceGenerator_chiSqGen.isFDivergenceGenerator
private lemma deriv_deriv_chiSqGen (t : ℝ) : deriv (deriv chiSqGen) t = 1 := by
  have hd1 : deriv chiSqGen = fun s ↦ s - 1 := by
    ext s
    have hp := ((((hasDerivAt_id s).sub_const (1 : ℝ)).pow 2).div_const 2).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (chiSqGen_def u).symm)
    exact (hp.congr_deriv (by dsimp only [id]; ring)).deriv
  rw [hd1]; exact ((hasDerivAt_id t).sub_const (1 : ℝ)).deriv
/-- The Pearson $\chi^2$ generator `chiSqGen` is not KL-equivalent. -/
theorem not_isKLEquivalent_chiSqGen : ¬ IsKLEquivalent chiSqGen :=
  not_isKLEquivalent_of_mul_deriv2_ne isC2FDivergenceGenerator_chiSqGen
    (by rw [deriv_deriv_chiSqGen, deriv_deriv_chiSqGen]; norm_num)

/-- The centered quartic $f$-divergence generator $f(t) = (t - 1)^4$. -/
def quarticGen (t : ℝ) : ℝ := (t - 1) ^ 4
theorem quarticGen_def (t : ℝ) : quarticGen t = (t - 1) ^ 4 := by rfl
@[simp, grind =] theorem quarticGen_one : quarticGen 1 = 0 := by simp [quarticGen_def]
theorem isC2FDivergenceGenerator_quarticGen : IsC2FDivergenceGenerator quarticGen := by
  have hcd : ContDiffOn ℝ 2 quarticGen (Set.Ioi 0) :=
    (((contDiff_id.sub contDiff_const).pow 4).contDiffOn).congr fun t _ ↦ (quarticGen_def t).symm
  have hsc : StrictConvexOn ℝ (Set.Ioi 0) quarticGen :=
    (isStrictBregmanGenerator_sub_one_pow_four.1.subset
      (Ioi_subset_Ici le_rfl) (convex_Ioi 0)).congr fun t _ ↦ (quarticGen_def t).symm
  exact ⟨hcd, hsc, quarticGen_one⟩
theorem isFDivergenceGenerator_quarticGen : IsFDivergenceGenerator quarticGen :=
  isC2FDivergenceGenerator_quarticGen.isFDivergenceGenerator
theorem deriv_deriv_quarticGen (t : ℝ) : deriv (deriv quarticGen) t = 12 * (t - 1) ^ 2 := by
  have hd1 : deriv quarticGen = fun s ↦ 4 * (s - 1) ^ 3 := by
    ext s
    have hp := (((hasDerivAt_id s).sub_const (1 : ℝ)).pow 4).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (quarticGen_def u).symm)
    exact (hp.congr_deriv (by dsimp only [id]; ring)).deriv
  rw [hd1]; have hp := (((hasDerivAt_id t).sub_const (1 : ℝ)).pow 3).const_mul 4
  exact (hp.congr_deriv (by dsimp only [id]; ring)).deriv
@[simp, grind =] theorem deriv_deriv_quarticGen_one : deriv (deriv quarticGen) 1 = 0 := by
  rw [deriv_deriv_quarticGen]; norm_num
/-- The quartic generator `quarticGen` is not KL-equivalent. -/
theorem not_isKLEquivalent_quarticGen : ¬ IsKLEquivalent quarticGen :=
  not_isKLEquivalent_of_mul_deriv2_ne isC2FDivergenceGenerator_quarticGen
    (by rw [deriv_deriv_quarticGen_one, deriv_deriv_quarticGen]; norm_num)

/-- The $\alpha$-divergence generator family $f_\alpha : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def alphaDivGen (α : ℝ) : ℝ → ℝ :=
  if α = 0 then fun u ↦ -Real.log u + u - 1
  else if α = 1 then klGen
  else fun u ↦ (u ^ α - α * u + α - 1) / (α * (α - 1))
theorem alphaDivGen_def (α : ℝ) :
    alphaDivGen α =
      if α = 0 then fun u ↦ -Real.log u + u - 1
      else if α = 1 then klGen
      else fun u ↦ (u ^ α - α * u + α - 1) / (α * (α - 1)) := by rfl
@[simp, grind =]
theorem alphaDivGen_zero : alphaDivGen 0 = fun u ↦ -Real.log u + u - 1 := by simp [alphaDivGen_def]
@[simp, grind =] theorem alphaDivGen_one : alphaDivGen 1 = klGen := by simp [alphaDivGen_def]
theorem alphaDivGen_of_ne {α : ℝ} (h0 : α ≠ 0) (h1 : α ≠ 1) (u : ℝ) :
    alphaDivGen α u = (u ^ α - α * u + α - 1) / (α * (α - 1)) := by
  rw [alphaDivGen_def, ite_eq_right h0, ite_eq_right h1]
@[simp, grind =] theorem alphaDivGen_apply_one (α : ℝ) : alphaDivGen α 1 = 0 := by
  by_cases h0 : α = 0; · subst h0; simp
  by_cases h1 : α = 1; · subst h1; simp
  rw [alphaDivGen_of_ne h0 h1, Real.one_rpow]; ring

private lemma hasDerivAt_alphaDivGen_of_ne {α : ℝ} (h0 : α ≠ 0) (h1 : α ≠ 1) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (alphaDivGen α) ((u ^ (α - 1) - 1) / (α - 1)) u := by
  have heq : alphaDivGen α = fun t ↦ (t ^ α - α * t + α - 1) / (α * (α - 1)) :=
    funext (alphaDivGen_of_ne h0 h1)
  rw [heq]; have h1' : α - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hrpow := Real.hasDerivAt_rpow_const (x := u) (p := α) (Or.inl hu.ne')
  have hlin : HasDerivAt (fun t : ℝ ↦ α * t) α u := by simpa using (hasDerivAt_id u).const_mul α
  have hnum : HasDerivAt (fun t : ℝ ↦ t ^ α - α * t + α - 1) (α * u ^ (α - 1) - α) u :=
    ((((hrpow.sub hlin).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).add_const
      α).sub_const (1 : ℝ))
  exact (hnum.div_const (α * (α - 1))).congr_deriv (by field_simp [h0, h1'])

@[simp, grind =] theorem deriv_alphaDivGen_one (α : ℝ) : deriv (alphaDivGen α) 1 = 0 := by
  by_cases h0 : α = 0
  · subst h0; rw [alphaDivGen_zero]
    have hd := ((((Real.hasDerivAt_log one_ne_zero).neg.add (hasDerivAt_id 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).sub_const (1 : ℝ))
    exact hd.deriv.trans (by ring)
  by_cases h1 : α = 1; · subst h1; simp [deriv_klGen_of_pos zero_lt_one]
  simpa using (hasDerivAt_alphaDivGen_of_ne h0 h1 zero_lt_one).deriv

/-- Uniform second-derivative power law: $f_\alpha''(u) = u^{\alpha - 2}$ for $u > 0$. -/
theorem deriv_deriv_alphaDivGen_of_pos (α : ℝ) {u : ℝ} (hu : 0 < u) :
    deriv (deriv (alphaDivGen α)) u = u ^ (α - 2) := by
  by_cases h0 : α = 0
  · subst h0
    have hd1 : deriv (alphaDivGen 0) =ᶠ[𝓝 u] fun t ↦ -t⁻¹ + 1 := by
      filter_upwards [Ioi_mem_nhds hu] with t ht; rw [alphaDivGen_zero]
      exact (((((Real.hasDerivAt_log ht.ne').neg.add (hasDerivAt_id t)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).sub_const (1 : ℝ))).deriv
    rw [hd1.deriv_eq]
    have hd2 : HasDerivAt (fun t : ℝ ↦ -t⁻¹ + 1) ((u ^ 2)⁻¹) u :=
      ((((hasDerivAt_inv hu.ne').neg.congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).add_const (1 : ℝ))).congr_deriv (by ring)
    rw [hd2.deriv, zero_sub, Real.rpow_neg hu.le, Real.rpow_two]
  by_cases h1 : α = 1
  · subst h1; rw [alphaDivGen_one, deriv_deriv_klGen_of_pos hu]; norm_num [Real.rpow_neg_one]
  have h1' : α - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hd1 : deriv (alphaDivGen α) =ᶠ[𝓝 u] fun t ↦ (t ^ (α - 1) - 1) / (α - 1) := by
    filter_upwards [Ioi_mem_nhds hu] with t ht using (hasDerivAt_alphaDivGen_of_ne h0 h1 ht).deriv
  rw [hd1.deriv_eq]
  have hd2 := ((Real.hasDerivAt_rpow_const (x := u) (p := α - 1)
    (Or.inl hu.ne')).sub_const (1 : ℝ)).div_const (α - 1)
  exact (hd2.congr_deriv
    (by rw [mul_div_cancel_left₀ _ h1', show α - 1 - 1 = α - 2 by ring])).deriv

/-- For every $\alpha \in \mathbb{R}$, `alphaDivGen α` is a $C^2$ $f$-divergence generator. -/
theorem isC2FDivergenceGenerator_alphaDivGen (α : ℝ) :
    IsC2FDivergenceGenerator (alphaDivGen α) := by
  by_cases h0 : α = 0
  · subst h0; have h := isC2FDivergenceGenerator_revKLGen.add_sub_one_mul 1
    have heq : (fun x ↦ revKLGen x + 1 * (x - 1)) = alphaDivGen 0 := by
      ext x; rw [alphaDivGen_zero, revKLGen_def]; ring
    rwa [heq] at h
  by_cases h1 : α = 1; · subst h1; simpa using isC2FDivergenceGenerator_klGen
  have heq : alphaDivGen α = fun u ↦ (u ^ α - α * u + α - 1) / (α * (α - 1)) :=
    funext (alphaDivGen_of_ne h0 h1)
  have hcd : ContDiffOn ℝ 2 (alphaDivGen α) (Set.Ioi 0) := by
    rw [heq]
    have hrpow : ContDiffOn ℝ 2 (fun u : ℝ ↦ u ^ α) (Set.Ioi 0) :=
      contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt hx
    exact ((((hrpow.sub (contDiffOn_const.mul contDiffOn_id)).add contDiffOn_const).sub
      contDiffOn_const).div_const (α * (α - 1)))
  have hsc : StrictConvexOn ℝ (Set.Ioi 0) (alphaDivGen α) := by
    refine strictConvexOn_of_deriv2_pos (convex_Ioi 0) hcd.continuousOn fun x hx ↦ ?_
    rw [interior_Ioi] at hx; change 0 < deriv (deriv (alphaDivGen α)) x
    rw [deriv_deriv_alphaDivGen_of_pos α hx]; exact Real.rpow_pos_of_pos hx (α - 2)
  exact ⟨hcd, hsc, alphaDivGen_apply_one α⟩

theorem isFDivergenceGenerator_alphaDivGen (α : ℝ) : IsFDivergenceGenerator (alphaDivGen α) :=
  (isC2FDivergenceGenerator_alphaDivGen α).isFDivergenceGenerator

/-- Within the $\alpha$-divergence family, `IsKLEquivalent (alphaDivGen α) ↔ α = 1`. -/
theorem isKLEquivalent_alphaDivGen_iff {α : ℝ} :
    IsKLEquivalent (alphaDivGen α) ↔ α = 1 := by
  refine ⟨fun hkl ↦ ?_, fun h ↦ h ▸ by simpa only [alphaDivGen_one] using isKLEquivalent_klGen⟩
  obtain ⟨c, hc⟩ :=
    (isKLEquivalent_iff_mul_deriv2_const (isC2FDivergenceGenerator_alphaDivGen α)).mp hkl
  have h1 := hc 1 zero_lt_one; have h2 := hc 2 zero_lt_two
  rw [deriv_deriv_alphaDivGen_of_pos α zero_lt_one, Real.one_rpow, mul_one] at h1
  rw [deriv_deriv_alphaDivGen_of_pos α zero_lt_two, ← h1] at h2
  have hpow : (2 : ℝ) ^ (α - 1) = 1 := by
    have hmul : (2 : ℝ) * (2 : ℝ) ^ (α - 2) = (2 : ℝ) ^ (1 + (α - 2)) := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one]
    rwa [hmul, show 1 + (α - 2) = α - 1 by ring] at h2
  have hlog := congrArg Real.log hpow
  rw [Real.log_rpow zero_lt_two, Real.log_one] at hlog
  linarith [(mul_eq_zero.mp hlog).resolve_right (Real.log_pos one_lt_two).ne']

end StandardGenerators

end Papers.arxiv_2610_21872
