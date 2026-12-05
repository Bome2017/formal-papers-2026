module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Lilu Sahu, "Well-posedness
   for a class of $n\times n$ hyperbolic systems and shock stability for the viscous
   approximation", arXiv:2609.13989, https://arxiv.org/abs/2609.13989. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ParabolicCauchyRegularity.ParabolicCalculus
public import PaperLib.Analysis.ParabolicCauchyRegularity.WeightedSobolev
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2609_13989.Defs

import all Papers.arxiv_2609_13989.Defs
import PaperLib.Analysis.ParabolicCauchyRegularity.DiffusionMollification
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2609_13989.ViscousDecoupling
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Calculus, Stampacchia, Weight `ϑ`, and `W`-Equation Helpers (`arxiv-2609.13989`)

Modular supporting lemmas for Lemma 4.1 (`lemma: L1_compact`) in Section 4 of Rahul Barthwal &
Lilu Sahu (2026), *"Well-posedness for a class of $n\times n$ hyperbolic systems and shock
stability for the viscous approximation"*, `arXiv:2609.13989`:
- Euclidean coordinate partial calculus, compact-support IBP, and product Laplacian rules.
- Smooth `sign` / `abs` Stampacchia regularizations and `∫ sign(f) f' = |f(t)| - |f(0)|`.
- Exponential weight `ϑ(x) = exp(-√(1 + ‖x‖²))` bounds `(4.5)` and integrability.
- Transformed scalar PDE `W = V^(1/k)` (`W_pde_identity`), `B_scalar`, and `F_scalar` bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_13989

open MeasureTheory Set Filter Topology InnerProductSpace Metric
open scoped ContDiff Gradient ENNReal Interval

/-! ### 1. Calculus, Integration by Parts, and Stampacchia Helpers -/

section Helpers

lemma coordPartial_eq_partialDeriv {d : ℕ} (j : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial j f x = TauCeti.PDE.partialDeriv j f x := by
  rw [coordPartial_apply, TauCeti.PDE.partialDeriv_apply]

lemma continuous_coordPartial {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (j : Fin d) : Continuous (coordPartial j f) :=
  ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).congr fun x ↦
    (coordPartial_apply j f x).symm

lemma hasCompactSupport_coordPartial {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasCompactSupport f) (j : Fin d) : HasCompactSupport (coordPartial j f) :=
  hf.mono' fun _ hx ↦ by_contra fun hnx ↦
    hx (by rw [coordPartial_apply, fderiv_of_notMem_tsupport ℝ hnx, _root_.zero_apply])

private lemma hasCompactSupport_finset_sum {ι E : Type*} [TopologicalSpace E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasCompactSupport]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma hasCompactSupport_laplacian {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hf_supp : HasCompactSupport f) :
    HasCompactSupport (Laplacian.laplacian f) := by
  have heq : Laplacian.laplacian f = fun x ↦ ∑ j : Fin d, coordPartial j (coordPartial j f) x :=
    funext fun x ↦ laplacian_eq_sum_coordPartial hf x
  rw [heq]
  exact hasCompactSupport_finset_sum Finset.univ fun j _ ↦
    hasCompactSupport_coordPartial (hasCompactSupport_coordPartial hf_supp j) j

lemma contDiff_coordPartial_of_two {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (j : Fin d) : ContDiff ℝ 1 (coordPartial j f) := by
  have hpf : coordPartial j f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1) := by
    ext y; simp [coordPartial_apply]
  rw [hpf]; exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma integral_mul_coordPartial_eq_neg {d : ℕ} (j : Fin d)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) (hf_supp : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) :
    ∫ x, f x * coordPartial j g x = -∫ x, coordPartial j f x * g x := by
  simp_rw [coordPartial_eq_partialDeriv]
  refine TauCeti.PDE.integral_mul_partialDeriv_eq_neg j ?_ ?_ ?_
    (hf.differentiable one_ne_zero) (hg.differentiable one_ne_zero)
  · simp_rw [← coordPartial_eq_partialDeriv]
    exact ((continuous_coordPartial hf j).mul hg.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_coordPartial hf_supp j).mul_right
  · simp_rw [← coordPartial_eq_partialDeriv]
    exact (hf.continuous.mul (continuous_coordPartial hg j)).integrable_of_hasCompactSupport
      hf_supp.mul_right
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hf_supp.mul_right

lemma integral_laplacian_mul_eq {d : ℕ} {f ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hψ : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ) :
    ∫ x, Laplacian.laplacian f x * ψ x = ∫ x, f x * Laplacian.laplacian ψ x := by
  have hL1 : (fun x ↦ Laplacian.laplacian f x * ψ x) =
      fun x ↦ ∑ j : Fin d, ψ x * coordPartial j (coordPartial j f) x := by
    ext x; rw [laplacian_eq_sum_coordPartial hf x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hL2 : (fun x ↦ f x * Laplacian.laplacian ψ x) =
      fun x ↦ ∑ j : Fin d, coordPartial j (coordPartial j ψ) x * f x := by
    ext x; rw [laplacian_eq_sum_coordPartial hψ x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hdf : ∀ j : Fin d, ContDiff ℝ 1 (coordPartial j f) := contDiff_coordPartial_of_two hf
  have hdψ : ∀ j : Fin d, ContDiff ℝ 1 (coordPartial j ψ) := contDiff_coordPartial_of_two hψ
  rw [hL1, hL2]
  rw [integral_finsetSum (s := Finset.univ)
      (f := fun j x ↦ ψ x * coordPartial j (coordPartial j f) x) fun j _ ↦
        (hψ.continuous.mul (continuous_coordPartial (hdf j) j)).integrable_of_hasCompactSupport
          hψ_supp.mul_right,
    integral_finsetSum (s := Finset.univ)
      (f := fun j x ↦ coordPartial j (coordPartial j ψ) x * f x) fun j _ ↦
        ((continuous_coordPartial (hdψ j) j).mul hf.continuous).integrable_of_hasCompactSupport
          ((hasCompactSupport_coordPartial
            (hasCompactSupport_coordPartial hψ_supp j) j).mul_right)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_coordPartial_eq_neg j hψ1 hψ_supp (hdf j),
    integral_mul_coordPartial_eq_neg j (hdψ j) (hasCompactSupport_coordPartial hψ_supp j) hf1]
  ring

lemma laplacian_mul {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    Laplacian.laplacian (fun y ↦ f y * g y) x =
      f x * Laplacian.laplacian g x +
        2 * ∑ j : Fin d, coordPartial j f x * coordPartial j g x +
        Laplacian.laplacian f x * g x := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hf_diff : ∀ y, DifferentiableAt ℝ f y := fun y ↦ (hf1.differentiable one_ne_zero) y
  have hg_diff : ∀ y, DifferentiableAt ℝ g y := fun y ↦ (hg1.differentiable one_ne_zero) y
  have hdf1 : ∀ j, ContDiff ℝ 1 (coordPartial j f) := contDiff_coordPartial_of_two hf
  have hdg1 : ∀ j, ContDiff ℝ 1 (coordPartial j g) := contDiff_coordPartial_of_two hg
  rw [laplacian_eq_sum_coordPartial (hf.mul hg) x, laplacian_eq_sum_coordPartial hg x,
    laplacian_eq_sum_coordPartial hf x, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  have hterm : ∀ j : Fin d,
      coordPartial j (coordPartial j (fun y ↦ f y * g y)) x =
        f x * coordPartial j (coordPartial j g) x +
          2 * (coordPartial j f x * coordPartial j g x) +
          coordPartial j (coordPartial j f) x * g x := fun j ↦ by
    have hev : coordPartial j (fun y ↦ f y * g y) =
        fun y ↦ f y * coordPartial j g y + coordPartial j f y * g y := funext fun y ↦ by
      rw [coordPartial_eq_partialDeriv, TauCeti.PDE.partialDeriv_mul j (hf_diff y) (hg_diff y),
        ← coordPartial_eq_partialDeriv, ← coordPartial_eq_partialDeriv]
    rw [hev, coordPartial_eq_partialDeriv,
      TauCeti.PDE.partialDeriv_add j
        (f := fun y ↦ f y * coordPartial j g y)
        (g := fun y ↦ coordPartial j f y * g y)
        ((hf_diff x).mul ((hdg1 j).differentiable one_ne_zero x))
        (((hdf1 j).differentiable one_ne_zero x).mul (hg_diff x)),
      TauCeti.PDE.partialDeriv_mul j (hf_diff x) ((hdg1 j).differentiable one_ne_zero x),
      TauCeti.PDE.partialDeriv_mul j ((hdf1 j).differentiable one_ne_zero x) (hg_diff x)]
    simp_rw [← coordPartial_eq_partialDeriv]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]

/-- Smooth regularization `q / √(q² + δ²)` of `Real.sign`. -/
def smoothSign (δ q : ℝ) : ℝ := q / √(q ^ 2 + δ ^ 2)

/-- Smooth convex regularization `√(q² + δ²) - δ` of `|q|`. -/
def smoothAbs (δ q : ℝ) : ℝ := √(q ^ 2 + δ ^ 2) - δ

lemma smoothAbs_nonneg {δ : ℝ} (hδ : 0 < δ) (q : ℝ) : 0 ≤ smoothAbs δ q := by
  dsimp only [smoothAbs]
  have hle : δ ≤ √(q ^ 2 + δ ^ 2) := by
    calc δ = √(δ ^ 2) := (Real.sqrt_sq hδ.le).symm
      _ ≤ √(q ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg q])
  linarith

lemma smoothAbs_le_abs {δ : ℝ} (hδ : 0 < δ) (q : ℝ) : smoothAbs δ q ≤ |q| := by
  dsimp only [smoothAbs]
  have hsq : √(q ^ 2 + δ ^ 2) ≤ |q| + δ := by
    calc √(q ^ 2 + δ ^ 2) ≤ √((|q| + δ) ^ 2) := Real.sqrt_le_sqrt (by
          rw [← sq_abs q]; nlinarith [abs_nonneg q])
      _ = |q| + δ := Real.sqrt_sq (by positivity)
  linarith

lemma abs_smoothSign_le_one {δ : ℝ} (hδ : 0 < δ) (q : ℝ) : |smoothSign δ q| ≤ 1 := by
  dsimp only [smoothSign]
  have hden : 0 < √(q ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hden, div_le_one hden, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])

lemma hasDerivAt_smoothAbs {δ : ℝ} (hδ : 0 < δ) (q : ℝ) :
    HasDerivAt (smoothAbs δ) (smoothSign δ q) q := by
  have hq : HasDerivAt (fun r : ℝ ↦ r ^ 2 + δ ^ 2) (2 * q) q := by
    simpa using ((hasDerivAt_pow 2 q).add_const (δ ^ 2))
  have hsqrt := hq.sqrt (by positivity : q ^ 2 + δ ^ 2 ≠ 0)
  refine (hsqrt.sub_const δ).congr_deriv ?_
  dsimp only [smoothSign]
  have hden : √(q ^ 2 + δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hden]

lemma hasDerivAt_smoothSign {δ : ℝ} (hδ : 0 < δ) (q : ℝ) :
    HasDerivAt (smoothSign δ) (δ ^ 2 / √(q ^ 2 + δ ^ 2) ^ 3) q := by
  have hq : HasDerivAt (fun r : ℝ ↦ r ^ 2 + δ ^ 2) (2 * q) q := by
    simpa using ((hasDerivAt_pow 2 q).add_const (δ ^ 2))
  have hsqrt := hq.sqrt (by positivity : q ^ 2 + δ ^ 2 ≠ 0)
  have hden : √(q ^ 2 + δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hdiv := (hasDerivAt_id' q).div hsqrt hden
  refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hsq : √(q ^ 2 + δ ^ 2) ^ 2 = q ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
  have h3 : √(q ^ 2 + δ ^ 2) ^ 3 = √(q ^ 2 + δ ^ 2) ^ 2 * √(q ^ 2 + δ ^ 2) := by ring
  rw [h3, hsq]
  field_simp [hden, hsq]
  rw [hsq]; ring

lemma contDiff_smoothAbs {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (smoothAbs δ) := by
  have h1 : ContDiff ℝ 1 (fun q : ℝ ↦ q ^ 2 + δ ^ 2) := (contDiff_id.pow 2).add contDiff_const
  exact (h1.sqrt fun q ↦ by positivity).sub contDiff_const

lemma contDiff_smoothSign {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (smoothSign δ) := by
  have h1 : ContDiff ℝ 1 (fun q : ℝ ↦ q ^ 2 + δ ^ 2) := (contDiff_id.pow 2).add contDiff_const
  exact contDiff_id.div (h1.sqrt fun q ↦ by positivity) fun q ↦
    (Real.sqrt_pos.mpr (by positivity)).ne'

lemma tendsto_smoothSign (q : ℝ) :
    Tendsto (fun n : ℕ ↦ smoothSign (1 / ((n : ℝ) + 1)) q) atTop (𝓝 (Real.sign q)) := by
  have hδ0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hδ : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
    simpa [zero_pow two_ne_zero] using hδ0.pow 2
  have hsqrt : Tendsto (fun n : ℕ ↦ √(q ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) atTop (𝓝 |q|) := by
    convert ((tendsto_const_nhds (x := q ^ 2)).add hδ).sqrt using 2
    rw [add_zero, Real.sqrt_sq_eq_abs]
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · rw [Real.sign_of_neg hq]
    have hdiv := (tendsto_const_nhds (x := q)).div hsqrt (abs_ne_zero.mpr hq.ne)
    rw [abs_of_neg hq, div_neg, div_self hq.ne] at hdiv
    exact hdiv.congr fun _ ↦ rfl
  · simp [smoothSign]
  · rw [Real.sign_of_pos hq]
    have hdiv := (tendsto_const_nhds (x := q)).div hsqrt (abs_ne_zero.mpr hq.ne')
    rw [abs_of_pos hq, div_self hq.ne'] at hdiv
    exact hdiv.congr fun _ ↦ rfl

lemma intervalIntegral_sign_mul_deriv_eq {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn f (Icc 0 t)) (hd : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ f s)
    (hdc : ContinuousOn (deriv f) (Icc 0 t)) :
    ∫ s in (0 : ℝ)..t, Real.sign (f s) * deriv f s = |f t| - |f 0| := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ : ∀ n : ℕ, 0 < δ n := fun n ↦ by positivity
  have hftc : ∀ n : ℕ,
      ∫ s in (0 : ℝ)..t, smoothSign (δ n) (f s) * deriv f s =
        smoothAbs (δ n) (f t) - smoothAbs (δ n) (f 0) := fun n ↦ by
    have hint : IntervalIntegrable (fun s ↦ smoothSign (δ n) (f s) * deriv f s) volume 0 t :=
      ContinuousOn.intervalIntegrable_of_Icc ht
        (((contDiff_smoothSign (hδ n)).continuous.comp_continuousOn hc).mul hdc)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      ((contDiff_smoothAbs (hδ n)).continuous.comp_continuousOn hc) (fun s hs ↦ ?_) hint
    exact (hasDerivAt_smoothAbs (hδ n) (f s)).comp s (hd s (Ioo_subset_Icc_self hs)).hasDerivAt
  have hlim_rhs : Tendsto (fun n : ℕ ↦ smoothAbs (δ n) (f t) - smoothAbs (δ n) (f 0))
      atTop (𝓝 (|f t| - |f 0|)) := by
    have h0 : Tendsto δ atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hpt : ∀ q : ℝ, Tendsto (fun n : ℕ ↦ smoothAbs (δ n) q) atTop (𝓝 |q|) := fun q ↦ by
      have h0sq : Tendsto (fun n : ℕ ↦ (δ n) ^ 2) atTop (𝓝 0) := by
        simpa [zero_pow two_ne_zero] using h0.pow 2
      have hs : Tendsto (fun n : ℕ ↦ √(q ^ 2 + (δ n) ^ 2)) atTop (𝓝 |q|) := by
        convert ((tendsto_const_nhds (x := q ^ 2)).add h0sq).sqrt using 2
        rw [add_zero, Real.sqrt_sq_eq_abs]
      simpa [smoothAbs, sub_zero] using hs.sub h0
    exact (hpt (f t)).sub (hpt (f 0))
  have hlim_lhs : Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..t, smoothSign (δ n) (f s) * deriv f s)
      atTop (𝓝 (∫ s in (0 : ℝ)..t, Real.sign (f s) * deriv f s)) := by
    have hbound : IntervalIntegrable (fun s ↦ ‖deriv f s‖) volume 0 t :=
      hdc.norm.intervalIntegrable_of_Icc ht
    have hm : ∀ n : ℕ, AEStronglyMeasurable
        (fun s ↦ smoothSign (δ n) (f s) * deriv f s) (volume.restrict (Ι 0 t)) := fun n ↦ by
      rw [uIoc_of_le ht]
      exact ((((contDiff_smoothSign (hδ n)).continuous.comp_continuousOn hc).mul hdc).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun s ↦ ‖deriv f s‖) (Eventually.of_forall hm) (Eventually.of_forall fun n ↦ ?_)
      hbound ?_
    · refine ae_of_all _ fun s _ ↦ ?_
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_smoothSign_le_one (hδ n) (f s))
    · refine ae_of_all _ fun s _ ↦ (tendsto_smoothSign (f s)).mul tendsto_const_nhds
  exact tendsto_nhds_unique (hlim_lhs.congr fun n ↦ hftc n) hlim_rhs

lemma real_sign_eq_of_strictMono {f : ℝ → ℝ} (hf : StrictMonoOn f (Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Real.sign (f a - f b) = Real.sign (a - b) := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · have hf_lt : f a < f b := hf ha hb hab
    rw [Real.sign_of_neg (sub_neg.mpr hf_lt), Real.sign_of_neg (sub_neg.mpr hab)]
  · simp
  · have hf_lt : f b < f a := hf hb ha hab
    rw [Real.sign_of_pos (sub_pos.mpr hf_lt), Real.sign_of_pos (sub_pos.mpr hab)]

end Helpers

/-! ### 2. Exponential Weight `ϑ(x) = exp(-√(1 + ‖x‖²))` -/

section ExponentialWeight

/-- Exponential decay weight `ϑ(x) = exp(-√(1 + ‖x‖²))` from `(4.5)`. -/
def vartheta {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-TauCeti.PDE.japaneseBracket x)

@[simp]
theorem vartheta_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    vartheta x = Real.exp (-TauCeti.PDE.japaneseBracket x) := by
  simp [vartheta]

theorem vartheta_pos {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 < vartheta x :=
  Real.exp_pos _

theorem vartheta_le_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : vartheta x ≤ 1 := by
  rw [vartheta_apply, Real.exp_le_one_iff, neg_nonpos]
  exact TauCeti.PDE.japaneseBracket_nonneg x

theorem contDiff_vartheta {d : ℕ} : ContDiff ℝ ∞ (vartheta (d := d)) := by
  have hjb : (TauCeti.PDE.japaneseBracket (E := EuclideanSpace ℝ (Fin d))) =
      fun x ↦ √(1 + ‖x‖ ^ 2) := funext TauCeti.PDE.japaneseBracket_apply
  have hcd : ContDiff ℝ ∞ (TauCeti.PDE.japaneseBracket (E := EuclideanSpace ℝ (Fin d))) := by
    rw [hjb]
    exact (contDiff_const.add (contDiff_norm_sq (n := ∞) ℝ)).sqrt fun x ↦ by positivity
  exact hcd.neg.exp

private lemma hasFDerivAt_japaneseBracket {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (TauCeti.PDE.japaneseBracket (E := EuclideanSpace ℝ (Fin d)))
      ((1 / TauCeti.PDE.japaneseBracket x) • innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖w‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    have h0 := (((contDiff_norm_sq (n := 1) ℝ
      (E := EuclideanSpace ℝ (Fin d))).differentiable one_ne_zero x).hasFDerivAt).const_add 1
    rw [fderiv_norm_sq_apply] at h0
    have h2 : (2 : ℕ) • innerSL ℝ x = (2 : ℝ) • innerSL ℝ x := by ext y; simp [two_smul]
    rwa [h2] at h0
  have hs := hsq.sqrt (by positivity : (1 + ‖x‖ ^ 2 : ℝ) ≠ 0)
  refine hs.congr_fderiv ?_
  ext y
  simp only [TauCeti.PDE.japaneseBracket_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

private lemma coordPartial_vartheta_eq {d : ℕ} (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial j vartheta x = -(x j / TauCeti.PDE.japaneseBracket x) * vartheta x := by
  have hv_fderiv : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-TauCeti.PDE.japaneseBracket w))
      (Real.exp (-TauCeti.PDE.japaneseBracket x) •
        -((1 / TauCeti.PDE.japaneseBracket x) • innerSL ℝ x)) x :=
    (hasFDerivAt_japaneseBracket x).neg.exp
  have hv_eq : vartheta (d := d) = fun w ↦ Real.exp (-TauCeti.PDE.japaneseBracket w) := rfl
  rw [coordPartial_apply, hv_eq, hv_fderiv.fderiv]
  simp only [smul_apply, neg_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, conj_trivial, ← vartheta_apply]
  ring

theorem abs_coordPartial_vartheta_le {d : ℕ} (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : |coordPartial j vartheta x| ≤ vartheta x := by
  rw [coordPartial_vartheta_eq, abs_mul, abs_neg, abs_div,
    abs_of_pos (TauCeti.PDE.japaneseBracket_pos x), abs_of_pos (vartheta_pos x)]
  refine mul_le_of_le_one_left (vartheta_pos x).le ?_
  rw [div_le_one (TauCeti.PDE.japaneseBracket_pos x)]
  have hxj : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  exact hxj.trans (TauCeti.PDE.norm_le_japaneseBracket x)

theorem abs_laplacian_vartheta_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    |Laplacian.laplacian vartheta x| ≤ ((d : ℝ) + 2) * vartheta x := by
  have hcd2 : ContDiff ℝ 2 (vartheta (d := d)) := contDiff_vartheta.of_le (by simp)
  have hr : ∀ y : EuclideanSpace ℝ (Fin d), 0 < TauCeti.PDE.japaneseBracket y :=
    TauCeti.PDE.japaneseBracket_pos
  have hr_diff : ∀ y : EuclideanSpace ℝ (Fin d),
      DifferentiableAt ℝ (TauCeti.PDE.japaneseBracket (E := EuclideanSpace ℝ (Fin d))) y :=
    fun y ↦ (hasFDerivAt_japaneseBracket y).differentiableAt
  have hv_diff : ∀ y : EuclideanSpace ℝ (Fin d), DifferentiableAt ℝ (vartheta (d := d)) y :=
    fun y ↦ (contDiff_vartheta.differentiable (by simp)) y
  have hcp_fun : ∀ j : Fin d,
      coordPartial j vartheta =
        fun y ↦ -(y j / TauCeti.PDE.japaneseBracket y) * vartheta y :=
    fun j ↦ funext (coordPartial_vartheta_eq j)
  have hterm : ∀ j : Fin d,
      coordPartial j (coordPartial j vartheta) x =
        (-(1 / TauCeti.PDE.japaneseBracket x) +
          (x j) ^ 2 / TauCeti.PDE.japaneseBracket x ^ 3 +
          (x j) ^ 2 / TauCeti.PDE.japaneseBracket x ^ 2) * vartheta x := fun j ↦ by
    rw [hcp_fun j]
    let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ -(y j / TauCeti.PDE.japaneseBracket y)
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -(y j))
        (-EuclideanSpace.proj (𝕜 := ℝ) j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.neg
    have hinv_fd : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦ (TauCeti.PDE.japaneseBracket y)⁻¹) _ x :=
      (hasDerivAt_inv (hr x).ne').comp_hasFDerivAt x (hasFDerivAt_japaneseBracket x)
    have hq_fd : HasFDerivAt q _ x :=
      (hp.mul hinv_fd).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        simp [q, div_eq_mul_inv])
    have hq_diff : DifferentiableAt ℝ q x := hq_fd.differentiableAt
    have hq_deriv : coordPartial j q x =
        -(1 / TauCeti.PDE.japaneseBracket x) + (x j) ^ 2 / TauCeti.PDE.japaneseBracket x ^ 3 := by
      have hev := congr_arg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single j 1)) hq_fd.fderiv
      change coordPartial j q x = _
      rw [coordPartial_apply, hev]
      simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, PiLp.proj_apply,
        innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, PiLp.single_apply,
        ↓reduceIte]
      have hne : TauCeti.PDE.japaneseBracket x ≠ 0 := (hr x).ne'
      field_simp [hne]; ring
    rw [coordPartial_eq_partialDeriv,
      TauCeti.PDE.partialDeriv_mul j hq_diff (hv_diff x),
      ← coordPartial_eq_partialDeriv, ← coordPartial_eq_partialDeriv,
      hq_deriv, coordPartial_vartheta_eq j x]
    dsimp only [q]
    have hne : TauCeti.PDE.japaneseBracket x ≠ 0 := (hr x).ne'
    field_simp [hne]; ring
  rw [laplacian_eq_sum_coordPartial hcd2 x]
  simp_rw [hterm, ← Finset.sum_mul]
  have hnorm_sq : ∑ j : Fin d, (x j) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hsum : ∑ j : Fin d, (-(1 / TauCeti.PDE.japaneseBracket x) +
        (x j) ^ 2 / TauCeti.PDE.japaneseBracket x ^ 3 +
        (x j) ^ 2 / TauCeti.PDE.japaneseBracket x ^ 2) =
      -(d : ℝ) / TauCeti.PDE.japaneseBracket x +
        ‖x‖ ^ 2 / TauCeti.PDE.japaneseBracket x ^ 3 +
        ‖x‖ ^ 2 / TauCeti.PDE.japaneseBracket x ^ 2 := by
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_div, hnorm_sq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum, abs_mul, abs_of_pos (vartheta_pos x)]
  refine mul_le_mul_of_nonneg_right ?_ (vartheta_pos x).le
  have hr1 : 1 ≤ TauCeti.PDE.japaneseBracket x := TauCeti.PDE.one_le_japaneseBracket x
  have hnx : ‖x‖ ^ 2 ≤ TauCeti.PDE.japaneseBracket x ^ 2 := by
    rw [TauCeti.PDE.japaneseBracket_sq]; linarith
  have h1 : (d : ℝ) / TauCeti.PDE.japaneseBracket x ≤ d := div_le_self (Nat.cast_nonneg d) hr1
  have h2 : ‖x‖ ^ 2 / TauCeti.PDE.japaneseBracket x ^ 3 ≤ 1 := by
    calc ‖x‖ ^ 2 / TauCeti.PDE.japaneseBracket x ^ 3
        ≤ TauCeti.PDE.japaneseBracket x ^ 2 / TauCeti.PDE.japaneseBracket x ^ 3 := by gcongr
      _ = (TauCeti.PDE.japaneseBracket x)⁻¹ := by
          have hne : TauCeti.PDE.japaneseBracket x ≠ 0 := (hr x).ne'
          field_simp [hne]
      _ ≤ 1 := inv_le_one_of_one_le₀ hr1
  have h3 : ‖x‖ ^ 2 / TauCeti.PDE.japaneseBracket x ^ 2 ≤ 1 := by
    rw [div_le_one (pow_pos (hr x) 2)]; exact hnx
  have hnn1 : 0 ≤ (d : ℝ) / TauCeti.PDE.japaneseBracket x := by positivity
  have hnn2 : 0 ≤ ‖x‖ ^ 2 / TauCeti.PDE.japaneseBracket x ^ 3 := by positivity
  have hnn3 : 0 ≤ ‖x‖ ^ 2 / TauCeti.PDE.japaneseBracket x ^ 2 := by positivity
  rw [abs_le, neg_div]; constructor <;> linarith

theorem integrable_vartheta {d : ℕ} : Integrable (vartheta (d := d)) volume := by
  let C : ℝ := ((d + 1).factorial : ℝ)
  refine TauCeti.PDE.integrable_of_abs_le_japaneseBracket_neg (C := C) (r := (d : ℝ) + 1)
    (by linarith) contDiff_vartheta.continuous.aestronglyMeasurable fun x ↦ ?_
  rw [abs_of_pos (vartheta_pos x), vartheta_apply]
  have hr : 0 ≤ TauCeti.PDE.japaneseBracket x := TauCeti.PDE.japaneseBracket_nonneg x
  have hexp : TauCeti.PDE.japaneseBracket x ^ (d + 1) / ((d + 1).factorial : ℝ) ≤
      Real.exp (TauCeti.PDE.japaneseBracket x) :=
    Real.pow_div_factorial_le_exp _ hr (d + 1)
  have hfac : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hle : TauCeti.PDE.japaneseBracket x ^ (d + 1) ≤
      C * Real.exp (TauCeti.PDE.japaneseBracket x) :=
    ((div_le_iff₀ hfac).mp hexp).trans_eq (mul_comm _ _)
  have hrpow : TauCeti.PDE.japaneseBracket x ^ (-((d : ℝ) + 1)) =
      (TauCeti.PDE.japaneseBracket x ^ (d + 1))⁻¹ := by
    rw [Real.rpow_neg hr, ← Real.rpow_natCast]; congr 1; norm_cast
  rw [hrpow, Real.exp_neg]
  calc (Real.exp (TauCeti.PDE.japaneseBracket x))⁻¹
      ≤ C * (TauCeti.PDE.japaneseBracket x ^ (d + 1))⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _),
          ← div_eq_mul_inv C _, div_mul_eq_mul_div, one_le_div
            (pow_pos (TauCeti.PDE.japaneseBracket_pos x) _)]
        linarith

end ExponentialWeight

/-! ### 3. `W`-Equation Helpers, Fubini-Swap, and Scalar Flux/Diffusion Bounds -/

section WEquationHelpers

lemma contDiff_rpow_pos {d : ℕ} {n : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ n f) (hpos : ∀ x, 0 < f x) (p : ℝ) :
    ContDiff ℝ n (fun x ↦ f x ^ p) := by
  have heq : (fun x ↦ f x ^ p) = fun x ↦ Real.exp (Real.log (f x) * p) :=
    funext fun x ↦ Real.rpow_def_of_pos (hpos x) p
  rw [heq]
  exact ((hf.log fun x ↦ (hpos x).ne').mul contDiff_const).exp

lemma fderiv_comp_scalar {d : ℕ} {F : ℝ → ℝ} {F' : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hF : HasDerivAt F F' (f x)) (hf : DifferentiableAt ℝ f x) (j : Fin d) :
    coordPartial j (fun y ↦ F (f y)) x = F' * coordPartial j f x := by
  have hcomp : (fun y ↦ F (f y)) = F ∘ f := rfl
  rw [coordPartial_apply, coordPartial_apply, hcomp,
    (hF.comp_hasFDerivAt x hf.hasFDerivAt).fderiv, smul_apply, smul_eq_mul]

lemma sum_coordPartial_sq_eq_norm_gradient_sq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    ∑ j : Fin d, (coordPartial j f x) ^ 2 = ‖gradient f x‖ ^ 2 := by
  simp_rw [coordPartial_eq_partialDeriv]
  exact TauCeti.PDE.sum_partialDeriv_sq_eq_norm_gradient_sq hf

lemma coordPartial_comp_add_right {d : ℕ} (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (_ : DifferentiableAt ℝ f (x + y)) :
    coordPartial j (fun z ↦ f (z + y)) x = coordPartial j f (x + y) := by
  rw [coordPartial_apply, coordPartial_apply, fderiv_comp_add_right]

lemma laplacian_comp_add_right {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (x y : EuclideanSpace ℝ (Fin d)) :
    Laplacian.laplacian (fun z ↦ f (z + y)) x = Laplacian.laplacian f (x + y) := by
  have hcd : ContDiff ℝ 2 (fun z ↦ f (z + y)) := hf.comp (contDiff_id.add contDiff_const)
  rw [laplacian_eq_sum_coordPartial hcd x, laplacian_eq_sum_coordPartial hf (x + y)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdf : ContDiff ℝ 1 (coordPartial j f) := contDiff_coordPartial_of_two hf j
  have hfn : coordPartial j (fun z ↦ f (z + y)) = fun z ↦ coordPartial j f (z + y) :=
    funext fun z ↦ coordPartial_comp_add_right j ((hf.differentiable (by norm_num)) (z + y))
  rw [hfn]
  exact coordPartial_comp_add_right j ((hdf.differentiable one_ne_zero) (x + y))

lemma coordPartial_comp_smul {d : ℕ} (j : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) (hf : DifferentiableAt ℝ f (c • x)) :
    coordPartial j (fun z ↦ f (c • z)) x = c * coordPartial j f (c • x) := by
  have hcomp : (fun z ↦ f (c • z)) = f ∘ (c • ·) := rfl
  have hfd := (hf.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)).fderiv
  rw [coordPartial_apply, coordPartial_apply, hcomp, hfd]
  simp [smul_eq_mul]

lemma continuousOn_setIntegral_of_compact {d : ℕ} {a b : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S)
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2) (Icc a b ×ˢ S)) :
    ContinuousOn (fun t ↦ ∫ x in S, g t x) (Icc a b) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hS).bddAbove_image hg.norm
  have hfin : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hS.measure_lt_top⟩
  refine continuousOn_of_dominated (μ := volume.restrict S) (F := g)
    (bound := fun _ ↦ max M 0) (fun t ht ↦ ((hg.comp (continuous_const.prodMk
      continuous_id).continuousOn fun x hx ↦ ⟨ht, hx⟩).integrableOn_compact
      (μ := volume) hS).aestronglyMeasurable) (fun t ht ↦ ?_) (integrable_const _) ?_
  · filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    have hle : ‖g t x‖ ≤ M := by simpa [Real.norm_eq_abs] using hM ⟨(t, x), ⟨ht, hx⟩, rfl⟩
    exact hle.trans (le_max_left M 0)
  · filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    exact hg.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht ↦ ⟨ht, hx⟩

lemma continuousOn_integral_of_compactSupport_Icc {d : ℕ} {a b : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S)
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2) (Icc a b ×ˢ univ))
    (hg_supp : ∀ t ∈ Icc a b, ∀ x ∉ S, g t x = 0) :
    ContinuousOn (fun t ↦ ∫ x, g t x) (Icc a b) :=
  (continuousOn_setIntegral_of_compact hS (hg.mono (prod_mono le_rfl (subset_univ _)))).congr
    fun t ht ↦ (setIntegral_eq_integral_of_forall_compl_eq_zero (hg_supp t ht)).symm

lemma integral_intervalIntegral_swap_Icc {d : ℕ} {a b : ℝ} (hab : a ≤ b)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S)
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2) (Icc a b ×ˢ univ))
    (hg_supp : ∀ t ∈ Icc a b, ∀ x ∉ S, g t x = 0) :
    ∫ t in a..b, ∫ x, g t x = ∫ x, ∫ t in a..b, g t x := by
  have hint_on : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict S)) := by
    have h1 := (hg.mono (prod_mono le_rfl (subset_univ _))).integrableOn_compact
      (μ := (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d)))) (isCompact_Icc.prod hS)
    have h2 := h1.mono_set (prod_mono Ioc_subset_Icc_self le_rfl)
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2
  have hswap := (integral_prod (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2)
    hint_on).symm.trans (integral_prod_symm
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2) hint_on)
  rw [intervalIntegral.integral_of_le hab]
  have hlhs : ∫ t in Ioc a b, ∫ x, g t x = ∫ t in Ioc a b, ∫ x in S, g t x :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      (setIntegral_eq_integral_of_forall_compl_eq_zero (hg_supp t (Ioc_subset_Icc_self ht))).symm
  have hrhs : ∫ x, ∫ t in a..b, g t x = ∫ x in S, ∫ t in Ioc a b, g t x := by
    have hzero : ∀ x ∉ S, ∫ t in a..b, g t x = 0 := fun x hx ↦ by
      rw [intervalIntegral.integral_of_le hab]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        hg_supp t (Ioc_subset_Icc_self ht) x hx
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    exact setIntegral_congr_fun hS.measurableSet fun x _ ↦ intervalIntegral.integral_of_le hab
  rw [hlhs, hrhs]; exact hswap

/-- Nonlinear scalar diffusion `B(w) = (k / (k + 1)) * w ^ (k + 1)` in `(4.4)`. -/
def B_scalar (k w : ℝ) : ℝ := (k / (k + 1)) * w ^ (k + 1)

@[simp]
theorem B_scalar_apply (k w : ℝ) : B_scalar k w = (k / (k + 1)) * w ^ (k + 1) := by
  simp [B_scalar]

/-- Scalar flux potential `F(w) = w ^ (k + 1)` in `(4.4)`. -/
def F_scalar (k w : ℝ) : ℝ := w ^ (k + 1)

@[simp]
theorem F_scalar_apply (k w : ℝ) : F_scalar k w = w ^ (k + 1) := by
  simp [F_scalar]

lemma F_scalar_eq_mul_B_scalar {k : ℝ} (hk : 0 < k) (w : ℝ) :
    F_scalar k w = ((k + 1) / k) * B_scalar k w := by
  dsimp [F_scalar, B_scalar]
  have hk1 : k + 1 ≠ 0 := by linarith
  field_simp [hk.ne', hk1]

lemma strictMonoOn_B_scalar {k : ℝ} (hk : 0 < k) : StrictMonoOn (B_scalar k) (Ioi 0) := by
  intro a ha b hb hab
  dsimp [B_scalar]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt ha) hab (by linarith)) (by positivity)

lemma abs_B_scalar_sub_le {k m₀ M₀ a b : ℝ} (hk : 0 < k) (hm₀ : 0 < m₀)
    (hm₀M₀ : m₀ ≤ M₀) (ha : a ∈ Icc (m₀ ^ (1 / k)) (M₀ ^ (1 / k)))
    (hb : b ∈ Icc (m₀ ^ (1 / k)) (M₀ ^ (1 / k))) :
    |B_scalar k a - B_scalar k b| ≤ (k * M₀) * |a - b| := by
  have hwlo : 0 < m₀ ^ (1 / k) := Real.rpow_pos_of_pos hm₀ _
  have hd : ∀ x ∈ Icc (m₀ ^ (1 / k)) (M₀ ^ (1 / k)),
      HasDerivWithinAt (B_scalar k) (k * x ^ k) (Icc (m₀ ^ (1 / k)) (M₀ ^ (1 / k))) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hwlo hx.1
    have hr := (Real.hasDerivAt_rpow_const (p := k + 1) (Or.inl hxpos.ne')).const_mul
      (k / (k + 1))
    have heq : B_scalar k = fun w ↦ (k / (k + 1)) * w ^ (k + 1) := rfl
    rw [heq]
    refine (hr.congr_deriv ?_).hasDerivWithinAt
    have hk1 : k + 1 ≠ 0 := by linarith
    rw [add_sub_cancel_right]; field_simp [hk1]
  have hbd : ∀ x ∈ Icc (m₀ ^ (1 / k)) (M₀ ^ (1 / k)), ‖k * x ^ k‖ ≤ k * M₀ := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hwlo hx.1
    rw [Real.norm_of_nonneg (by positivity)]
    have hxk : x ^ k ≤ (M₀ ^ (1 / k)) ^ k := Real.rpow_le_rpow hxpos.le hx.2 hk.le
    rw [← Real.rpow_mul (hm₀.trans_le hm₀M₀).le, one_div_mul_cancel hk.ne', Real.rpow_one] at hxk
    exact mul_le_mul_of_nonneg_left hxk hk.le
  have hmvt := (convex_Icc (m₀ ^ (1 / k))
    (M₀ ^ (1 / k))).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd hb ha
  simpa [Real.norm_eq_abs] using hmvt

lemma abs_rpow_sub_le {k w_lo w_hi a b : ℝ} (hk : 0 < k) (hlo : 0 < w_lo)
    (ha : a ∈ Icc w_lo w_hi) (hb : b ∈ Icc w_lo w_hi) :
    |a ^ k - b ^ k| ≤ (k * max (w_lo ^ (k - 1)) (w_hi ^ (k - 1))) * |a - b| := by
  have hd : ∀ x ∈ Icc w_lo w_hi,
      HasDerivWithinAt (fun w : ℝ ↦ w ^ k) (k * x ^ (k - 1)) (Icc w_lo w_hi) x := fun x hx ↦
    (Real.hasDerivAt_rpow_const (p := k) (Or.inl (hlo.trans_le hx.1).ne')).hasDerivWithinAt
  have hbd : ∀ x ∈ Icc w_lo w_hi,
      ‖k * x ^ (k - 1)‖ ≤ k * max (w_lo ^ (k - 1)) (w_hi ^ (k - 1)) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hlo hx.1
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    by_cases hk1 : 0 ≤ k - 1
    · exact (Real.rpow_le_rpow hxpos.le hx.2 hk1).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hlo hx.1 (not_le.mp hk1).le).trans (le_max_left _ _)
  have hmvt := (convex_Icc w_lo w_hi).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd hb ha
  simpa [Real.norm_eq_abs] using hmvt

/-- Conservative scalar PDE `(4.4)` for `W = V^(1/k)` derived from `IsScalarVelocitySol`. -/
theorem W_pde_identity {d : ℕ} {ε k T : ℝ} (hk : 0 < k)
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsScalarVelocitySol ε k T V₀ Vsol) (x : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let W := fun y s ↦ Vsol y s ^ (1 / k)
    deriv (fun s ↦ W x s) t + ∑ j : Fin d, coordPartial j (fun y ↦ F_scalar k (W y t)) x =
      ε * Laplacian.laplacian (fun y ↦ B_scalar k (W y t)) x := by
  intro W
  let v := fun y ↦ Vsol y t
  have hcd2 : ContDiff ℝ 2 v := hsol.2.1 t ht
  have hcd1 : ContDiff ℝ 1 v := hcd2.of_le (by norm_num)
  have hdiff_v : ∀ y, DifferentiableAt ℝ v y := fun y ↦ (hcd1.differentiable one_ne_zero) y
  have hpos : ∀ y, 0 < v y := fun y ↦ hsol.2.2.2.2.1 y t ht
  have hk1 : k + 1 ≠ 0 := by linarith
  have hWt : deriv (fun s ↦ W x s) t =
      (1 / k) * Vsol x t ^ (1 / k - 1) * deriv (fun s ↦ Vsol x s) t :=
    ((Real.hasDerivAt_rpow_const (p := 1 / k) (Or.inl (hpos x).ne')).comp t
      (hsol.2.2.2.1 x t ht).hasDerivAt).deriv
  have hF_eq : (fun y ↦ F_scalar k (W y t)) = fun y ↦ v y ^ ((k + 1) / k) := by
    ext y; dsimp [F_scalar, W, v]
    rw [← Real.rpow_mul (hpos y).le, show (1 / k) * (k + 1) = (k + 1) / k by ring]
  have hB_eq : (fun y ↦ B_scalar k (W y t)) = fun y ↦ (k / (k + 1)) * v y ^ ((k + 1) / k) := by
    ext y; dsimp [B_scalar, W, v]
    rw [← Real.rpow_mul (hpos y).le, show (1 / k) * (k + 1) = (k + 1) / k by ring]
  have hF_cp : ∀ j : Fin d, coordPartial j (fun y ↦ F_scalar k (W y t)) x =
      ((k + 1) / k) * v x ^ (1 / k) * coordPartial j v x := fun j ↦ by
    rw [hF_eq]
    have hd := Real.hasDerivAt_rpow_const (p := (k + 1) / k) (x := v x) (Or.inl (hpos x).ne')
    rw [show (k + 1) / k - 1 = 1 / k by field_simp [hk.ne']; ring] at hd
    exact fderiv_comp_scalar hd (hdiff_v x) j
  have hB_cp1 : ∀ y, ∀ j : Fin d, coordPartial j (fun z ↦ B_scalar k (W z t)) y =
      v y ^ (1 / k) * coordPartial j v y := fun y j ↦ by
    rw [hB_eq]
    have hd := (Real.hasDerivAt_rpow_const (p := (k + 1) / k)
      (x := v y) (Or.inl (hpos y).ne')).const_mul (k / (k + 1))
    rw [show (k + 1) / k - 1 = 1 / k by field_simp [hk.ne']; ring] at hd
    refine (fderiv_comp_scalar hd (hdiff_v y) j).trans ?_
    have hc : (k / (k + 1)) * ((k + 1) / k) = 1 := by field_simp [hk.ne', hk1]
    rw [← mul_assoc, hc, one_mul]
  have hB_cd2 : ContDiff ℝ 2 (fun y ↦ B_scalar k (W y t)) := by
    rw [hB_eq]; exact contDiff_const.mul (contDiff_rpow_pos hcd2 hpos ((k + 1) / k))
  have hB_cp2 : ∀ j : Fin d,
      coordPartial j (coordPartial j (fun y ↦ B_scalar k (W y t))) x =
        v x ^ (1 / k) * coordPartial j (coordPartial j v) x +
          (1 / k) * v x ^ (1 / k - 1) * (coordPartial j v x) ^ 2 := fun j ↦ by
    rw [show coordPartial j (fun y ↦ B_scalar k (W y t)) =
      fun y ↦ v y ^ (1 / k) * coordPartial j v y from funext fun y ↦ hB_cp1 y j]
    have hdv1 : DifferentiableAt ℝ (fun y ↦ v y ^ (1 / k)) x :=
      (hdiff_v x).rpow_const (p := 1 / k) (Or.inl (hpos x).ne')
    have hdv2 := ((contDiff_coordPartial_of_two hcd2 j).differentiable one_ne_zero) x
    rw [coordPartial_eq_partialDeriv, TauCeti.PDE.partialDeriv_mul j hdv1 hdv2,
      ← coordPartial_eq_partialDeriv, ← coordPartial_eq_partialDeriv,
      fderiv_comp_scalar (Real.hasDerivAt_rpow_const (p := 1 / k) (Or.inl (hpos x).ne'))
        (hdiff_v x) j]
    ring
  have hLap : Laplacian.laplacian (fun y ↦ B_scalar k (W y t)) x =
      v x ^ (1 / k) * Laplacian.laplacian v x +
        (1 / k) * v x ^ (1 / k - 1) * ‖gradient v x‖ ^ 2 := by
    rw [laplacian_eq_sum_coordPartial hB_cd2 x, laplacian_eq_sum_coordPartial hcd2 x]
    simp_rw [hB_cp2, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← sum_coordPartial_sq_eq_norm_gradient_sq (hdiff_v x), Finset.mul_sum]
  simp_rw [hWt, hF_cp, hLap, ← Finset.mul_sum]
  have hrpow : v x ^ (1 / k) = v x ^ (1 / k - 1) * v x := by
    calc v x ^ (1 / k) = v x ^ ((1 / k - 1) + 1) := by ring_nf
      _ = v x ^ (1 / k - 1) * v x ^ (1 : ℝ) := Real.rpow_add (hpos x) _ _
      _ = v x ^ (1 / k - 1) * v x := by rw [Real.rpow_one]
  have hpde := hsol.2.2.2.2.2 x t ht
  dsimp only [v] at hrpow hLap ⊢
  rw [hrpow]
  have hcoeff : (1 / k) * Vsol x t ^ (1 / k - 1) *
        (ε * (k * Vsol x t * Laplacian.laplacian (fun y ↦ Vsol y t) x +
          ‖gradient (fun y ↦ Vsol y t) x‖ ^ 2)) =
      ε * (Vsol x t ^ (1 / k - 1) * Vsol x t * Laplacian.laplacian (fun y ↦ Vsol y t) x +
        (1 / k) * Vsol x t ^ (1 / k - 1) * ‖gradient (fun y ↦ Vsol y t) x‖ ^ 2) := by
    field_simp [hk.ne']
  have hmain := (congr_arg (((1 / k) * Vsol x t ^ (1 / k - 1)) * ·) hpde).trans hcoeff
  linear_combination hmain

end WEquationHelpers

end Papers.arxiv_2609_13989
