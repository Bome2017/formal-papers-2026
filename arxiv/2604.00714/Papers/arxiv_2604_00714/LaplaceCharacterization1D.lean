module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Papers.arxiv_2604_00714.RiemannLiouville1D

import PaperLib.Analysis.LaplaceTransform.AbelianTheorem
import PaperLib.Analysis.LaplaceTransform.Quadrant.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Weierstrass
import Papers.arxiv_2604_00714.CauchyFunctional
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# One-Dimensional Laplace Characterizations of the Riemann–Liouville Integral

One-dimensional Laplace-transform characterizations of the left-sided Riemann–Liouville fractional
integral on $(0, \infty)$ for *Characterizations of fractional operators via integral transforms*
(`arXiv:2604.00714v2`) by Daniel Cao Labora and Marc Jornet, proved in Lean with standard axioms.

## Main declarations

* `IsLaplaceTransformable1D`, `laplace1D`, `rlKernel1D`, `halfLineConv`: 1D Laplace
  transformability on $(0, \infty)$, local $L^1(0, T)$ integrability, benchmark transforms, and
  causal half-line convolution with Fubini closure and the Laplace convolution identity.
* `LaplaceSpace1D`, `laplaceSpaceTransform1D`, `laplaceConstOne1D`, `rlKernelElem1D`,
  `laplaceSpaceConv1D`, `halfLineRLOp`: the $\mathbb{R}$-submodule $\mathcal{L}$, Laplace
  uniqueness, bilinear causal convolution, and the half-line Riemann–Liouville semigroup.
* `convolution_laplace_continuity_iff`, `halfLine_convolution_rl_characterization`,
  `halfLine_convolution_rl_characterization_rat`: convolution characterizations on $\mathcal{L}$.
* `restrictLaplaceToL1`, `laplaceL1Seminorm1D`, `IsLocallyL1Continuous1D`,
  `halfLine_general_rl_characterization`, `halfLine_general_rl_characterization_rat`: local
  $L^1(0, T)$ continuity equivalences and non-convolution characterizations on $\mathcal{L}$.
* `halfLineRLOp_satisfies_hypotheses`, `piecewiseGluingOp1D`, `piecewiseGluing_not_index_law`:
  joint hypothesis satisfiability and Hamel-basis counterexample to naive piecewise gluing.

## Source correspondence

* Section 4 (`formato_plano_sin_color.tex` lines 286–295): `IsLaplaceTransformable1D`, `laplace1D`,
  `rlKernel1D`, `halfLineConv`, `LaplaceSpace1D`, `halfLineRLOp`.
* Section 4.1, Theorem 4.1 (`\label{th1}`, `formato_plano_sin_color.tex` lines 298–309):
  `convolution_laplace_continuity_iff`, `halfLine_convolution_rl_characterization`.
* Section 4.2, Theorem 4.2 & Remark 4.4 (`\label{rm_QQ}`,
  `formato_plano_sin_color.tex` lines 316–340): `laplaceL1Seminorm1D`,
  `IsLocallyL1Continuous1D`, `halfLine_general_rl_characterization`,
  `halfLine_convolution_rl_characterization_rat`, `halfLine_general_rl_characterization_rat`.
* Section 4.2 context (`formato_plano_sin_color.tex` lines 349–406): `piecewiseGluingOp1D` and
  `piecewiseGluing_not_index_law` show why naive piecewise extension fails the index law,
  motivating `v2`'s Lemma 4.6 scalar-factor extension $G^\alpha = c_\alpha
  I^\alpha$.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2604_00714

/-! ### 1D Laplace Transformability, Benchmark Formulas, and Causal Half-Line Convolution -/

/-- Laplace transformability on $(0, \infty)$: $s \mapsto f(s)\mathrm{e}^{-s x}$ is integrable on
$(0, \infty)$ for every $x > 0$. -/
def IsLaplaceTransformable1D (f : ℝ → ℝ) : Prop :=
  ∀ x > 0, IntegrableOn (fun s ↦ f s * Real.exp (-(s * x))) (Ioi 0) volume
/-- Definitional expansion of `IsLaplaceTransformable1D`. -/
theorem isLaplaceTransformable1D_def (f : ℝ → ℝ) : IsLaplaceTransformable1D f =
    (∀ x > 0, IntegrableOn (fun s ↦ f s * Real.exp (-(s * x))) (Ioi 0) volume) := by rfl
/-- Unfolding equivalence for `IsLaplaceTransformable1D`. -/
@[simp, grind =] theorem isLaplaceTransformable1D_iff {f : ℝ → ℝ} : IsLaplaceTransformable1D f ↔
    ∀ x > 0, IntegrableOn (fun s ↦ f s * Real.exp (-(s * x))) (Ioi 0) volume := by rfl

/-- Pointwise 1D Laplace transform $\widehat{f}(x) = \int_{(0, \infty)} f(s)
\mathrm{e}^{-s x}\,\mathrm{d}s$. -/
noncomputable def laplace1D (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), f s * Real.exp (-(s * x))
/-- Definitional expansion of `laplace1D`. -/
theorem laplace1D_def (f : ℝ → ℝ) :
    laplace1D f = fun x ↦ ∫ s in Ioi (0 : ℝ), f s * Real.exp (-(s * x)) := by rfl
/-- Pointwise evaluation of `laplace1D`. -/
@[simp, grind =] theorem laplace1D_apply (f : ℝ → ℝ) (x : ℝ) :
    laplace1D f x = ∫ s in Ioi (0 : ℝ), f s * Real.exp (-(s * x)) := by rfl

/-- Every Laplace-transformable function is a.e. strongly measurable on $(0, \infty)$. -/
theorem IsLaplaceTransformable1D.aestronglyMeasurable {f : ℝ → ℝ}
    (hf : IsLaplaceTransformable1D f) : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
  rw [show f = fun s : ℝ ↦ Real.exp s * (f s * Real.exp (-(s * 1))) by
    ext s; rw [mul_one, mul_comm (f s), ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_mul]]
  exact (Continuous.aestronglyMeasurable (by fun_prop)).mul (hf 1 zero_lt_one).aestronglyMeasurable
/-- Every Laplace-transformable function $f \in \mathcal{L}$ belongs to $L^1(0, T)$ for $T > 0$. -/
theorem IsLaplaceTransformable1D.integrableOn_Ioo {f : ℝ → ℝ}
    (hf : IsLaplaceTransformable1D f) {T : ℝ} (hT : 0 < T) : IntegrableOn f (Ioo 0 T) volume := by
  have h1 : IntegrableOn (fun s ↦ f s * Real.exp (-s)) (Ioo 0 T) volume := by
    simpa using (hf 1 zero_lt_one).mono_set Ioo_subset_Ioi_self
  refine (h1.norm.const_mul (Real.exp T)).mono'
    (hf.aestronglyMeasurable.mono_set Ioo_subset_Ioi_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-s))]
  calc |f s| = Real.exp s * (|f s| * Real.exp (-s)) := by
        rw [mul_comm |f s|, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp T * (|f s| * Real.exp (-s)) :=
        mul_le_mul (Real.exp_le_exp.mpr hs.2.le) le_rfl
          (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
          (zero_le_one.trans (Real.one_le_exp hT.le))

/-- `IsLaplaceTransformable1D` is invariant under a.e. equality on $(0, \infty)$. -/
theorem IsLaplaceTransformable1D.congr_ae {f g : ℝ → ℝ} (hf : IsLaplaceTransformable1D f)
    (hfg : f =ᵐ[volume.restrict (Ioi 0)] g) : IsLaplaceTransformable1D g :=
  fun x hx ↦ (hf x hx).congr (hfg.mono fun _ hs ↦ by dsimp only; rw [hs])
/-- Functions agreeing a.e. on $(0, \infty)$ have equal Laplace transforms. -/
theorem laplace1D_congr_ae {f g : ℝ → ℝ} (hfg : f =ᵐ[volume.restrict (Ioi 0)] g) (x : ℝ) :
    laplace1D f x = laplace1D g x := integral_congr_ae (hfg.mono fun _ hs ↦ by dsimp only; rw [hs])
/-- The zero function is Laplace-transformable on $(0, \infty)$. -/
theorem isLaplaceTransformable1D_zero : IsLaplaceTransformable1D 0 :=
  fun _ _ ↦ by simp [IntegrableOn]
/-- `IsLaplaceTransformable1D` is closed under addition. -/
theorem IsLaplaceTransformable1D.add {f g : ℝ → ℝ} (hf : IsLaplaceTransformable1D f)
    (hg : IsLaplaceTransformable1D g) : IsLaplaceTransformable1D (f + g) := fun x hx ↦
  IntegrableOn.congr_fun ((hf x hx).add (hg x hx)) (fun _ _ ↦ by simp [add_mul]) measurableSet_Ioi
/-- `IsLaplaceTransformable1D` is closed under real scalar multiplication. -/
theorem IsLaplaceTransformable1D.smul {f : ℝ → ℝ} (c : ℝ) (hf : IsLaplaceTransformable1D f) :
    IsLaplaceTransformable1D (c • f) := fun x hx ↦
  IntegrableOn.congr_fun ((hf x hx).const_mul c) (fun _ _ ↦ by simp [mul_assoc]) measurableSet_Ioi
/-- `laplace1D` maps `0` to `0`. -/
theorem laplace1D_zero (x : ℝ) : laplace1D 0 x = 0 := by simp [laplace1D]
/-- `laplace1D` commutes with scalar multiplication. -/
theorem laplace1D_smul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) : laplace1D (c • f) x = c * laplace1D f x := by
  rw [laplace1D_apply, laplace1D_apply, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [mul_assoc]
/-- `laplace1D` preserves addition at every $x > 0$ for Laplace-transformable functions. -/
theorem laplace1D_add {f g : ℝ → ℝ} (hf : IsLaplaceTransformable1D f)
    (hg : IsLaplaceTransformable1D g) {x : ℝ} (hx : 0 < x) :
    laplace1D (f + g) x = laplace1D f x + laplace1D g x := by
  rw [laplace1D_apply, laplace1D_apply, laplace1D_apply, ← integral_add (hf x hx) (hg x hx)]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [add_mul]

/-- 1D Riemann–Liouville power kernel $k_\alpha(s) = s^{\alpha - 1} / \Gamma(\alpha)$. -/
noncomputable def rlKernel1D (α s : ℝ) : ℝ := s ^ (α - 1) / Real.Gamma α
/-- Definitional expansion of `rlKernel1D`. -/
theorem rlKernel1D_def (α : ℝ) : rlKernel1D α = fun s ↦ s ^ (α - 1) / Real.Gamma α := by rfl
/-- Pointwise evaluation of `rlKernel1D`. -/
@[simp, grind =] theorem rlKernel1D_apply (α s : ℝ) :
    rlKernel1D α s = s ^ (α - 1) / Real.Gamma α := by rfl
/-- At order $\alpha = 1$, `rlKernel1D 1` is identically $1$. -/
theorem rlKernel1D_one (s : ℝ) : rlKernel1D 1 s = 1 := by simp [rlKernel1D]

/-- Every constant function $s \mapsto c$ is Laplace-transformable on $(0, \infty)$. -/
theorem isLaplaceTransformable1D_const (c : ℝ) : IsLaplaceTransformable1D (fun _ ↦ c) := fun _ hx ↦
  IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_Ioi hx).const_mul c)
    (fun s _ ↦ by dsimp only; rw [mul_comm _ s]) measurableSet_Ioi
/-- Laplace transform of the constant function $1$: for $x > 0$, $\widehat{1}(x) = 1 / x$. -/
theorem laplace1D_const_one {x : ℝ} (hx : 0 < x) : laplace1D (fun _ ↦ 1) x = 1 / x := by
  rw [show laplace1D (fun _ ↦ 1) x = ∫ s in Ioi (0 : ℝ), Real.exp (-(x * s)) from
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simp [mul_comm s x],
    integral_exp_neg_mul_Ioi hx]
/-- For every $\alpha > 0$, `rlKernel1D α` is Laplace-transformable on $(0, \infty)$. -/
theorem isLaplaceTransformable1D_rlKernel1D {α : ℝ} (hα : 0 < α) :
    IsLaplaceTransformable1D (rlKernel1D α) := fun x hx ↦ by
  refine IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := α - 1)
    (by linarith) zero_lt_one hx).div_const (Real.Gamma α)) (fun s _ ↦ ?_) measurableSet_Ioi
  dsimp only [rlKernel1D]; rw [Real.rpow_one, neg_mul, mul_comm x s, div_mul_eq_mul_div]
/-- Laplace transform of `rlKernel1D α`: $\widehat{k_\alpha}(x) = 1 / x^\alpha$. -/
theorem laplace1D_rlKernel1D {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    laplace1D (rlKernel1D α) x = 1 / x ^ α := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  rw [show laplace1D (rlKernel1D α) x =
      (Real.Gamma α)⁻¹ * ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * Real.exp (-(x * s)) by
      rw [laplace1D_apply, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        simp only [rlKernel1D, mul_comm s x]; ring,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hα hx, Real.div_rpow zero_le_one hx.le, Real.one_rpow]
  field_simp [hG.ne']
/-- Every real polynomial $s \mapsto P(s)$ is Laplace-transformable on $(0, \infty)$. -/
theorem isLaplaceTransformable1D_polynomial (P : Polynomial ℝ) :
    IsLaplaceTransformable1D (fun s ↦ P.eval s) := fun x hx ↦ by
  rw [show (fun s : ℝ ↦ P.eval s * Real.exp (-(s * x))) = fun s ↦ ∑ k ∈ Finset.range
      (P.natDegree + 1), P.coeff k * (s ^ k * Real.exp (-(x * s))) by
    ext s; rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm s x, mul_assoc]]
  exact integrable_finsetSum _ fun k _ ↦
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k hx).const_mul (P.coeff k)
/-- Exact Laplace transform of any real polynomial $P \in \mathbb{R}[X]$ for $x > 0$. -/
theorem laplace1D_polynomial (P : Polynomial ℝ) {x : ℝ} (hx : 0 < x) :
    laplace1D (fun s ↦ P.eval s) x =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * ((k.factorial : ℝ) / x ^ (k + 1)) := by
  rw [laplace1D_apply, show (fun s : ℝ ↦ P.eval s * Real.exp (-(s * x))) = fun s ↦
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (s ^ k * Real.exp (-(x * s))) by
    ext s; rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm s x, mul_assoc],
    integral_finsetSum _ fun k _ ↦
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k hx).const_mul (P.coeff k)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi k hx]
/-- Every function $f \in L^1(0, T)$ extended by $0$ outside $(0, T)$ belongs to $\mathcal{L}$. -/
theorem isLaplaceTransformable1D_indicator_Ioo {f : ℝ → ℝ} {T : ℝ}
    (hf : IntegrableOn f (Ioo 0 T) volume) : IsLaplaceTransformable1D ((Ioo 0 T).indicator f) := by
  intro x hx
  have hind : Integrable ((Ioo 0 T).indicator f) (volume.restrict (Ioi 0)) :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr hf).restrict
  refine hind.norm.mono'
    (hind.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hs]))
/-- Laplace transform of a function supported on $(0, T)$ reduces to the integral over $(0, T)$. -/
theorem laplace1D_indicator_Ioo (f : ℝ → ℝ) (T x : ℝ) :
    laplace1D ((Ioo 0 T).indicator f) x = ∫ s in Ioo 0 T, f s * Real.exp (-(s * x)) := by
  rcases le_or_gt T 0 with hT | _
  · simp [Ioo_eq_empty_of_le hT, laplace1D]
  · rw [laplace1D_apply, show (fun s : ℝ ↦ (Ioo 0 T).indicator f s * Real.exp (-(s * x))) =
        (Ioo 0 T).indicator (fun s ↦ f s * Real.exp (-(s * x))) by
      ext s; by_cases hs : s ∈ Ioo 0 T <;> simp [hs],
      integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]

/-- Causal half-line convolution $(K \ast f)(t) = \int_{(0, t)} K(t - s) f(s)\,\mathrm{d}s$. -/
noncomputable def halfLineConv (K f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in Ioo 0 t, K (t - s) * f s
/-- Definitional expansion of `halfLineConv`. -/
theorem halfLineConv_def (K f : ℝ → ℝ) :
    halfLineConv K f = fun t ↦ ∫ s in Ioo 0 t, K (t - s) * f s := by rfl
/-- Pointwise evaluation of `halfLineConv`. -/
@[simp, grind =] theorem halfLineConv_apply (K f : ℝ → ℝ) (t : ℝ) :
    halfLineConv K f t = ∫ s in Ioo 0 t, K (t - s) * f s := by rfl
/-- Commutativity of causal half-line convolution: $(K \ast f)(t) = (f \ast K)(t)$ for $t \ge 0$. -/
theorem halfLineConv_comm (K f : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    halfLineConv K f t = halfLineConv f K t := by
  rw [halfLineConv_apply, halfLineConv_apply, ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
    ← intervalIntegral.integral_of_le ht]
  have hcomp :=
    intervalIntegral.integral_comp_sub_left (fun u ↦ f (t - u) * K u) t (a := 0) (b := t)
  simp only [sub_self, sub_zero, sub_sub_cancel] at hcomp; rw [← hcomp]
  exact intervalIntegral.integral_congr fun s _ ↦ mul_comm (K (t - s)) (f s)
/-- Pointwise congruence of `halfLineConv` under a.e. equality on $(0, \infty)$. -/
theorem halfLineConv_congr_ae_pointwise {K₁ K₂ f₁ f₂ : ℝ → ℝ}
    (hK : K₁ =ᵐ[volume.restrict (Ioi 0)] K₂) (hf : f₁ =ᵐ[volume.restrict (Ioi 0)] f₂) (t : ℝ) :
    halfLineConv K₁ f₁ t = halfLineConv K₂ f₂ t := by
  rcases le_or_gt t 0 with ht | _
  · simp [halfLineConv, Ioo_eq_empty_of_le ht]
  · have hmp : MeasurePreserving (fun s : ℝ ↦ t - s)
        (volume.restrict (Ioo 0 t)) (volume.restrict (Ioo 0 t)) := by
      have hpre : (fun s : ℝ ↦ t - s) ⁻¹' Ioo 0 t = Ioo 0 t := by
        ext s; simp only [mem_preimage, mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      have hsub_mp : MeasurePreserving (fun s : ℝ ↦ t - s) volume volume := by
        rw [show (fun s : ℝ ↦ t - s) = (fun u ↦ t + u) ∘ Neg.neg from
          funext fun s ↦ sub_eq_add_neg t s]
        exact (measurePreserving_add_left volume t).comp (Measure.measurePreserving_neg volume)
      have hmp0 := hsub_mp.restrict_preimage_emb
        (Homeomorph.subLeft t).isClosedEmbedding.measurableEmbedding (Ioo 0 t)
      rwa [hpre] at hmp0
    refine integral_congr_ae ?_
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp
      (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hK),
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hf] with _ hsK hsf
    dsimp only [Function.comp_apply] at hsK; rw [hsK, hsf]

private def shearHomeo : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1 + p.2, p.2); invFun q := (q.1 - q.2, q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
private lemma measurePreserving_shearHomeo : MeasurePreserving shearHomeo volume volume := by
  refine ⟨shearHomeo.continuous.measurable, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply shearHomeo.continuous.measurable hE, Measure.volume_eq_prod,
    Measure.prod_apply_symm (hE.preimage shearHomeo.continuous.measurable),
    Measure.prod_apply_symm hE]
  exact lintegral_congr fun s ↦ (measurePreserving_add_right volume s).measure_preimage
    (hE.preimage (continuous_id.prodMk continuous_const).measurable).nullMeasurableSet
private def causalTriangle : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}
private lemma measurableSet_causalTriangle : MeasurableSet causalTriangle :=
  (isOpen_lt continuous_const continuous_snd).measurableSet.inter
    (isOpen_lt continuous_snd continuous_fst).measurableSet

private lemma halfLineConv_laplace_fubini_measurable {K f : ℝ → ℝ}
    (_hK_meas : Measurable K) (_hf_meas : Measurable f)
    (hK : IsLaplaceTransformable1D K) (hf : IsLaplaceTransformable1D f) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t ↦ halfLineConv K f t * Real.exp (-(t * x))) (Ioi 0) volume ∧
      laplace1D (halfLineConv K f) x = laplace1D K x * laplace1D f x := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let G : ℝ × ℝ → ℝ := fun p ↦ (K p.1 * Real.exp (-(p.1 * x))) * (f p.2 * Real.exp (-(p.2 * x)))
  let H : ℝ × ℝ → ℝ := fun q ↦ K (q.1 - q.2) * f q.2 * Real.exp (-(q.1 * x))
  have hG_int : Integrable G (μ.prod μ) := Integrable.mul_prod (hK x hx) (hf x hx)
  have hG_int_eq : ∫ p, G p ∂(μ.prod μ) = laplace1D K x * laplace1D f x := by
    simpa [G, laplace1D, μ] using integral_prod_mul
      (fun u ↦ K u * Real.exp (-(u * x))) (fun s ↦ f s * Real.exp (-(s * x)))
  have hpre : shearHomeo ⁻¹' causalTriangle = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    ext ⟨u, s⟩; change 0 < s ∧ s < u + s ↔ 0 < u ∧ 0 < s
    exact ⟨fun ⟨hs, hus⟩ ↦ ⟨by linarith, hs⟩, fun ⟨hu, hs⟩ ↦ ⟨hs, by linarith⟩⟩
  have hmp_Δ : MeasurePreserving shearHomeo (μ.prod μ) (volume.restrict causalTriangle) := by
    rw [show μ.prod μ = volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) by
      rw [Measure.volume_eq_prod, Measure.prod_restrict], ← hpre]
    exact measurePreserving_shearHomeo.restrict_preimage_emb shearHomeo.measurableEmbedding _
  have hcomp : H ∘ shearHomeo = G := by
    ext ⟨u, s⟩; change K ((u + s) - s) * f s * Real.exp (-((u + s) * x)) = _
    rw [add_sub_cancel_right, add_mul, neg_add, Real.exp_add]; ring
  have hH_int_Δ : Integrable H (volume.restrict causalTriangle) :=
    (hmp_Δ.integrable_comp_emb shearHomeo.measurableEmbedding).mp (hcomp.symm ▸ hG_int)
  have hH_int_eq : ∫ q in causalTriangle, H q = laplace1D K x * laplace1D f x := by
    rw [← hmp_Δ.integral_comp shearHomeo.measurableEmbedding H]
    change ∫ p, (H ∘ shearHomeo) p ∂(μ.prod μ) = _; rw [hcomp, hG_int_eq]
  have hind_int : Integrable (causalTriangle.indicator H) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff measurableSet_causalTriangle).mpr hH_int_Δ
  have hslice_eq : ∀ t : ℝ, (∫ s : ℝ, causalTriangle.indicator H (t, s)) =
      (Ioi (0 : ℝ)).indicator (fun t ↦ halfLineConv K f t * Real.exp (-(t * x))) t := fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · have hzero : ∀ s : ℝ, causalTriangle.indicator H (t, s) = 0 := fun s ↦
        indicator_of_notMem (fun hmem : (t, s) ∈ causalTriangle ↦ by linarith [hmem.1, hmem.2]) H
      simp [hzero, indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from not_lt.mpr ht)]
    · rw [indicator_of_mem ht, show (fun s : ℝ ↦ causalTriangle.indicator H (t, s)) =
          (Ioo 0 t).indicator (fun s ↦ (K (t - s) * f s) * Real.exp (-(t * x))) by
        ext s; by_cases hs : s ∈ Ioo 0 t
        · simp [show (t, s) ∈ causalTriangle from ⟨hs.1, hs.2⟩, hs, H, mul_assoc]
        · simp [show (t, s) ∉ causalTriangle from fun hmem ↦ hs ⟨hmem.1, hmem.2⟩, hs],
        integral_indicator measurableSet_Ioo, integral_mul_const, halfLineConv_apply]
  have hout_int := hind_int.integral_prod_left
  rw [funext hslice_eq, integrable_indicator_iff measurableSet_Ioi] at hout_int
  have hfub := (integral_prod _ hind_int).symm
  rw [funext hslice_eq, integral_indicator measurableSet_Ioi, ← Measure.volume_eq_prod,
    integral_indicator measurableSet_causalTriangle, hH_int_eq] at hfub
  exact ⟨hout_int, by simpa [laplace1D] using hfub⟩

/-- Causal half-line convolution preserves `IsLaplaceTransformable1D`. -/
theorem isLaplaceTransformable1D_halfLineConv {K f : ℝ → ℝ}
    (hK : IsLaplaceTransformable1D K) (hf : IsLaplaceTransformable1D f) :
    IsLaplaceTransformable1D (halfLineConv K f) := by
  have hK₀ := hK.aestronglyMeasurable.ae_eq_mk; have hf₀ := hf.aestronglyMeasurable.ae_eq_mk
  rw [funext (halfLineConv_congr_ae_pointwise hK₀ hf₀)]
  exact fun _ hx ↦ (halfLineConv_laplace_fubini_measurable
    hK.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    (hK.congr_ae hK₀) (hf.congr_ae hf₀) hx).1
/-- **Laplace Convolution Theorem on $(0, \infty)$**: $\widehat{K \ast f}(x) =
\widehat{K}(x)\,\widehat{f}(x)$ for $K, f \in \mathcal{L}$ and $x > 0$. -/
theorem laplace1D_halfLineConv {K f : ℝ → ℝ}
    (hK : IsLaplaceTransformable1D K) (hf : IsLaplaceTransformable1D f) {x : ℝ} (hx : 0 < x) :
    laplace1D (halfLineConv K f) x = laplace1D K x * laplace1D f x := by
  have hK₀ := hK.aestronglyMeasurable.ae_eq_mk; have hf₀ := hf.aestronglyMeasurable.ae_eq_mk
  rw [funext (halfLineConv_congr_ae_pointwise hK₀ hf₀), laplace1D_congr_ae hK₀ x,
    laplace1D_congr_ae hf₀ x]
  exact (halfLineConv_laplace_fubini_measurable
    hK.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    (hK.congr_ae hK₀) (hf.congr_ae hf₀) hx).2

/-- Young's $L^1(0, T)$ inequality for causal half-line convolution. -/
theorem halfLineConv_integrableOn_and_norm_le {K f : ℝ → ℝ} {T : ℝ}
    (hK : IntegrableOn K (Ioo 0 T) volume) (hf : IntegrableOn f (Ioo 0 T) volume) :
    IntegrableOn (halfLineConv K f) (Ioo 0 T) volume ∧
      (∫ t in Ioo 0 T, |halfLineConv K f t|) ≤
        (∫ u in Ioo 0 T, |K u|) * (∫ s in Ioo 0 T, |f s|) := by
  rcases le_or_gt T 0 with hT | hT
  · simp [Ioo_eq_empty_of_le hT, IntegrableOn]
  · have hconv_int : IntegrableOn (halfLineConv K f) (Ioo 0 T) volume :=
      ((isLaplaceTransformable1D_halfLineConv (isLaplaceTransformable1D_indicator_Ioo hK)
        (isLaplaceTransformable1D_indicator_Ioo hf)).integrableOn_Ioo hT).congr_fun
          (fun t ht ↦ setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
            simp [indicator_of_mem (show t - s ∈ Ioo 0 T from ⟨by linarith [hs.2],
              by linarith [hs.1, ht.2]⟩), indicator_of_mem (show s ∈ Ioo 0 T from
              ⟨hs.1, hs.2.trans ht.2⟩)]) measurableSet_Ioo
    refine ⟨hconv_int, ?_⟩
    have h_abs : ∀ {g : ℝ → ℝ}, IntegrableOn g (Ioo 0 T) volume →
        IntegrableOn (fun u ↦ |g u|) (Ioo 0 T) volume := fun hg ↦
      IntegrableOn.congr_fun hg.norm (fun _ _ ↦ Real.norm_eq_abs _) measurableSet_Ioo
    let KA := (Ioo 0 T).indicator fun u ↦ |K u|; let fA := (Ioo 0 T).indicator fun s ↦ |f s|
    have hKA_lap := isLaplaceTransformable1D_indicator_Ioo (h_abs hK)
    have hfA_lap := isLaplaceTransformable1D_indicator_Ioo (h_abs hf)
    have h_ind_le : ∀ {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T) volume) {x : ℝ}, 0 < x →
        laplace1D ((Ioo 0 T).indicator fun u ↦ |g u|) x ≤ ∫ u in Ioo 0 T, |g u| :=
      fun {g} hg {x} hx ↦ by
        rw [laplace1D_indicator_Ioo]
        refine integral_mono_ae
          ((((isLaplaceTransformable1D_indicator_Ioo (h_abs hg)) x hx).mono_set
            Ioo_subset_Ioi_self).congr_fun (fun u hu ↦ by simp [indicator_of_mem hu])
            measurableSet_Ioo) (h_abs hg).integrable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [hu.1]))
    have hpt : ∀ t ∈ Ioo 0 T, |halfLineConv K f t| ≤ halfLineConv KA fA t := fun t ht ↦
      (Real.norm_eq_abs _).symm.trans_le <| (norm_integral_le_integral_norm _).trans_eq <|
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          simp [KA, fA, indicator_of_mem (show t - s ∈ Ioo 0 T from ⟨by linarith [hs.2],
            by linarith [hs.1, ht.2]⟩), indicator_of_mem (show s ∈ Ioo 0 T from
            ⟨hs.1, hs.2.trans ht.2⟩)]
    have hconvA_nn : ∀ t : ℝ, 0 ≤ halfLineConv KA fA t := fun t ↦ integral_nonneg fun s ↦
      mul_nonneg (by by_cases h1 : t - s ∈ Ioo 0 T <;> simp [KA, h1])
        (by by_cases h2 : s ∈ Ioo 0 T <;> simp [fA, h2])
    let M := (∫ u in Ioo 0 T, |K u|) * (∫ s in Ioo 0 T, |f s|)
    have hbound_x : ∀ x : ℝ, 0 < x →
        (∫ t in Ioo 0 T, |halfLineConv K f t|) ≤ Real.exp (T * x) * M := fun x hx ↦ by
      have hlhs : Real.exp (-(T * x)) * (∫ t in Ioo 0 T, |halfLineConv K f t|) ≤
          laplace1D (halfLineConv KA fA) x := by
        rw [← integral_const_mul]
        refine (integral_mono_ae ((h_abs hconv_int).integrable.const_mul _)
          (((isLaplaceTransformable1D_halfLineConv hKA_lap hfA_lap) x hx).mono_set
            Ioo_subset_Ioi_self) ?_).trans
          (setIntegral_mono_set ((isLaplaceTransformable1D_halfLineConv hKA_lap hfA_lap) x hx)
            (Eventually.of_forall fun t ↦ mul_nonneg (hconvA_nn t) (Real.exp_pos _).le)
            (Eventually.of_forall fun _ ht ↦ Ioo_subset_Ioi_self ht))
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [mul_comm _ (Real.exp (-(t * x)))]
        exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [ht.2])) (hpt t ht)
          (abs_nonneg _) (Real.exp_pos _).le
      have hprod_le : laplace1D (halfLineConv KA fA) x ≤ M := by
        rw [laplace1D_halfLineConv hKA_lap hfA_lap hx]
        exact mul_le_mul (h_ind_le hK hx) (h_ind_le hf hx) (by
          rw [laplace1D_indicator_Ioo]
          exact integral_nonneg fun s : ℝ ↦ mul_nonneg (abs_nonneg (f s)) (Real.exp_pos _).le)
          (integral_nonneg fun u : ℝ ↦ abs_nonneg (K u))
      have hmul := mul_le_mul_of_nonneg_left (hlhs.trans hprod_le) (Real.exp_pos (T * x)).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    have hc : ContinuousAt (fun x : ℝ ↦ Real.exp (T * x) * M) 0 := by fun_prop
    have ht : Tendsto (fun n : ℕ ↦ Real.exp (T * ((n : ℝ) + 1)⁻¹) * M) atTop (𝓝 M) := by
      simpa [Function.comp_def] using hc.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    exact ge_of_tendsto ht (Eventually.of_forall fun n : ℕ ↦ hbound_x _ (by positivity))

/-! ### Canonical Half-Line Laplace Space `LaplaceSpace1D` and Riemann–Liouville Semigroup -/

/-- The canonical $\mathbb{R}$-submodule $\mathcal{L} \subseteq L^0((0, \infty))$ of a.e.
equivalence classes on $(0, \infty)$ of Laplace-transformable real functions. -/
noncomputable def LaplaceSpace1D : Submodule ℝ (ℝ →ₘ[volume.restrict (Ioi (0 : ℝ))] ℝ) where
  carrier := {u | IsLaplaceTransformable1D u}
  zero_mem' := isLaplaceTransformable1D_zero.congr_ae AEEqFun.coeFn_zero.symm
  add_mem' {u v} hu hv := (hu.add hv).congr_ae (AEEqFun.coeFn_add u v).symm
  smul_mem' c {u} hu := (hu.smul c).congr_ae (AEEqFun.coeFn_smul c u).symm
/-- Membership in `LaplaceSpace1D` is characterized by `IsLaplaceTransformable1D`. -/
@[simp, grind =] theorem mem_laplaceSpace1D_iff {u : ℝ →ₘ[volume.restrict (Ioi (0 : ℝ))] ℝ} :
    u ∈ LaplaceSpace1D ↔ IsLaplaceTransformable1D u := by rfl
/-- Constructor lifting a Laplace-transformable function to `LaplaceSpace1D`. -/
noncomputable def mkLaplaceSpace1D (f : ℝ → ℝ) (hf : IsLaplaceTransformable1D f) : LaplaceSpace1D :=
  ⟨AEEqFun.mk f hf.aestronglyMeasurable,
    hf.congr_ae (AEEqFun.coeFn_mk f hf.aestronglyMeasurable).symm⟩
/-- Almost-everywhere agreement on $(0, \infty)$ for `mkLaplaceSpace1D`. -/
theorem coeFn_mkLaplaceSpace1D (f : ℝ → ℝ) (hf : IsLaplaceTransformable1D f) :
    ((mkLaplaceSpace1D f hf).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] f :=
  AEEqFun.coeFn_mk f hf.aestronglyMeasurable
/-- Extensionality on `LaplaceSpace1D` via a.e. equality on $(0, \infty)$. -/
theorem laplaceSpace1D_ext_iff {u v : LaplaceSpace1D} :
    u = v ↔ (u.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] (v.1 : ℝ → ℝ) :=
  Subtype.ext_iff.trans AEEqFun.ext_iff

/-- Laplace transform on `LaplaceSpace1D`. -/
noncomputable def laplaceSpaceTransform1D (u : LaplaceSpace1D) (x : ℝ) : ℝ :=
  laplace1D (u.1 : ℝ → ℝ) x
/-- Definitional expansion of `laplaceSpaceTransform1D`. -/
theorem laplaceSpaceTransform1D_def (u : LaplaceSpace1D) :
    laplaceSpaceTransform1D u = laplace1D (u.1 : ℝ → ℝ) := by rfl
/-- Pointwise evaluation of `laplaceSpaceTransform1D`. -/
@[grind =] theorem laplaceSpaceTransform1D_apply (u : LaplaceSpace1D) (x : ℝ) :
    laplaceSpaceTransform1D u x = laplace1D (u.1 : ℝ → ℝ) x := by rfl
/-- `laplaceSpaceTransform1D` on `mkLaplaceSpace1D f hf` equals `laplace1D f`. -/
@[simp, grind =] theorem laplaceSpaceTransform1D_mkLaplaceSpace1D (f : ℝ → ℝ)
    (hf : IsLaplaceTransformable1D f) (x : ℝ) :
    laplaceSpaceTransform1D (mkLaplaceSpace1D f hf) x = laplace1D f x :=
  laplace1D_congr_ae (coeFn_mkLaplaceSpace1D f hf) x
/-- `laplaceSpaceTransform1D` maps `0` to `0`. -/
@[simp] theorem laplaceSpaceTransform1D_zero (x : ℝ) : laplaceSpaceTransform1D 0 x = 0 := by
  rw [laplaceSpaceTransform1D_apply, Submodule.coe_zero,
    laplace1D_congr_ae AEEqFun.coeFn_zero x, laplace1D_zero]
/-- `laplaceSpaceTransform1D` commutes with real scalar multiplication. -/
theorem laplaceSpaceTransform1D_smul (c : ℝ) (u : LaplaceSpace1D) (x : ℝ) :
    laplaceSpaceTransform1D (c • u) x = c * laplaceSpaceTransform1D u x := by
  rw [laplaceSpaceTransform1D_apply, Submodule.coe_smul,
    laplace1D_congr_ae (AEEqFun.coeFn_smul c u.1) x, laplace1D_smul, laplaceSpaceTransform1D_apply]
/-- `laplaceSpaceTransform1D` preserves addition for all $x > 0$. -/
theorem laplaceSpaceTransform1D_add (u v : LaplaceSpace1D) {x : ℝ} (hx : 0 < x) :
    laplaceSpaceTransform1D (u + v) x =
      laplaceSpaceTransform1D u x + laplaceSpaceTransform1D v x := by
  rw [laplaceSpaceTransform1D_apply, Submodule.coe_add,
    laplace1D_congr_ae (AEEqFun.coeFn_add u.1 v.1) x,
    laplace1D_add u.2 v.2 hx, laplaceSpaceTransform1D_apply, laplaceSpaceTransform1D_apply]

/-- **Laplace Uniqueness on `LaplaceSpace1D`**: if $\widehat{u} = \widehat{v}$ on $(0, \infty)$,
then $u = v$. -/
theorem eq_of_laplaceSpaceTransform1D_eq {u v : LaplaceSpace1D}
    (h : ∀ x > 0, laplaceSpaceTransform1D u x = laplaceSpaceTransform1D v x) : u = v := by
  rw [← sub_eq_zero]; let w : LaplaceSpace1D := u - v; change w = 0; rw [laplaceSpace1D_ext_iff]
  refine (ae_eq_zero_of_laplace_eq_zero_nat (s₀ := 1) ?_ ?_).trans AEEqFun.coeFn_zero.symm
  · exact IntegrableOn.congr_fun (w.2 1 zero_lt_one) (fun _ _ ↦ by simp [mul_comm])
      measurableSet_Ioi
  · intro n; have hn_pos : 0 < (1 : ℝ) + (n : ℝ) := by positivity
    have hw_zero : laplaceSpaceTransform1D w (1 + n) = 0 := by
      rw [show w = u + (-1 : ℝ) • v by simp [w, sub_eq_add_neg],
        laplaceSpaceTransform1D_add _ _ hn_pos, laplaceSpaceTransform1D_smul,
        h (1 + n) hn_pos]; ring
    exact (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [mul_comm]).trans hw_zero
private lemma mkLaplaceSpace1D_congr_ae {f g : ℝ → ℝ} (hf : IsLaplaceTransformable1D f)
    (hg : IsLaplaceTransformable1D g) (hfg : f =ᵐ[volume.restrict (Ioi 0)] g) :
    mkLaplaceSpace1D f hf = mkLaplaceSpace1D g hg :=
  eq_of_laplaceSpaceTransform1D_eq fun x _ ↦ by
    rw [laplaceSpaceTransform1D_mkLaplaceSpace1D, laplaceSpaceTransform1D_mkLaplaceSpace1D,
      laplace1D_congr_ae hfg x]

/-- Constant-$1$ element in `LaplaceSpace1D`. -/
noncomputable def laplaceConstOne1D : LaplaceSpace1D :=
  mkLaplaceSpace1D (fun _ ↦ 1) (isLaplaceTransformable1D_const 1)
/-- Laplace transform of `laplaceConstOne1D`: $\widehat{1}(x) = 1 / x$ for $x > 0$. -/
@[simp] theorem laplaceSpaceTransform1D_laplaceConstOne1D {x : ℝ} (hx : 0 < x) :
    laplaceSpaceTransform1D laplaceConstOne1D x = 1 / x := by
  rw [laplaceConstOne1D, laplaceSpaceTransform1D_mkLaplaceSpace1D, laplace1D_const_one hx]
/-- Element of `LaplaceSpace1D` representing $s^{\alpha - 1} / \Gamma(\alpha)$ for $\alpha > 0$,
totalized by $0$ for $\alpha \le 0$. -/
noncomputable def rlKernelElem1D (α : ℝ) : LaplaceSpace1D :=
  if hα : 0 < α then mkLaplaceSpace1D (rlKernel1D α) (isLaplaceTransformable1D_rlKernel1D hα) else 0
/-- For $\alpha \le 0$, `rlKernelElem1D α = 0` by totalization. -/
@[simp] theorem rlKernelElem1D_of_nonpos {α : ℝ} (hα : α ≤ 0) : rlKernelElem1D α = 0 := by
  unfold rlKernelElem1D; split_ifs <;> first | linarith | rfl
/-- For $\alpha > 0$, `rlKernelElem1D α` agrees a.e. on $(0, \infty)$ with `rlKernel1D α`. -/
theorem coeFn_rlKernelElem1D_of_pos {α : ℝ} (hα : 0 < α) :
    ((rlKernelElem1D α).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] rlKernel1D α := by
  have heq : rlKernelElem1D α = mkLaplaceSpace1D (rlKernel1D α)
      (isLaplaceTransformable1D_rlKernel1D hα) := by unfold rlKernelElem1D; split_ifs; rfl
  exact heq ▸ coeFn_mkLaplaceSpace1D _ _
/-- Laplace transform of `rlKernelElem1D α`: $\widehat{k_\alpha}(x) = 1 / x^\alpha$. -/
theorem laplaceSpaceTransform1D_rlKernelElem1D {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    laplaceSpaceTransform1D (rlKernelElem1D α) x = 1 / x ^ α := by
  have heq : rlKernelElem1D α = mkLaplaceSpace1D (rlKernel1D α)
      (isLaplaceTransformable1D_rlKernel1D hα) := by unfold rlKernelElem1D; split_ifs; rfl
  rw [heq, laplaceSpaceTransform1D_mkLaplaceSpace1D, laplace1D_rlKernel1D hα hx]
/-- At order $\alpha = 1$, `rlKernelElem1D 1 = laplaceConstOne1D`. -/
@[simp] theorem rlKernelElem1D_one : rlKernelElem1D 1 = laplaceConstOne1D :=
  eq_of_laplaceSpaceTransform1D_eq fun _ hx ↦ by
    rw [laplaceSpaceTransform1D_rlKernelElem1D zero_lt_one hx, Real.rpow_one,
      laplaceSpaceTransform1D_laplaceConstOne1D hx]
private noncomputable def rawSpaceConv1D (u v : LaplaceSpace1D) : LaplaceSpace1D :=
  mkLaplaceSpace1D (halfLineConv (u.1 : ℝ → ℝ) (v.1 : ℝ → ℝ))
    (isLaplaceTransformable1D_halfLineConv u.2 v.2)
private lemma laplaceSpaceTransform1D_rawSpaceConv1D (u v : LaplaceSpace1D) {x : ℝ} (hx : 0 < x) :
    laplaceSpaceTransform1D (rawSpaceConv1D u v) x =
      laplaceSpaceTransform1D u x * laplaceSpaceTransform1D v x := by
  rw [rawSpaceConv1D, laplaceSpaceTransform1D_mkLaplaceSpace1D,
    laplace1D_halfLineConv u.2 v.2 hx, laplaceSpaceTransform1D_apply, laplaceSpaceTransform1D_apply]
/-- Bilinear causal half-line convolution on `LaplaceSpace1D`. -/
noncomputable def laplaceSpaceConv1D : LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1D :=
  LinearMap.mk₂ ℝ rawSpaceConv1D
    (fun _ _ _ ↦ eq_of_laplaceSpaceTransform1D_eq fun _ hx ↦ by
      simp only [laplaceSpaceTransform1D_rawSpaceConv1D _ _ hx,
        laplaceSpaceTransform1D_add _ _ hx, add_mul])
    (fun _ _ _ ↦ eq_of_laplaceSpaceTransform1D_eq fun _ hx ↦ by
      simp only [laplaceSpaceTransform1D_rawSpaceConv1D _ _ hx,
        laplaceSpaceTransform1D_smul, mul_assoc])
    (fun _ _ _ ↦ eq_of_laplaceSpaceTransform1D_eq fun _ hx ↦ by
      simp only [laplaceSpaceTransform1D_rawSpaceConv1D _ _ hx,
        laplaceSpaceTransform1D_add _ _ hx, mul_add])
    (fun _ _ _ ↦ eq_of_laplaceSpaceTransform1D_eq fun _ hx ↦ by
      simp only [laplaceSpaceTransform1D_rawSpaceConv1D _ _ hx,
        laplaceSpaceTransform1D_smul, mul_left_comm])
/-- Almost-everywhere evaluation of `laplaceSpaceConv1D u v` on $(0, \infty)$. -/
theorem coeFn_laplaceSpaceConv1D (u v : LaplaceSpace1D) :
    ((laplaceSpaceConv1D u v).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      halfLineConv (u.1 : ℝ → ℝ) (v.1 : ℝ → ℝ) :=
  coeFn_mkLaplaceSpace1D _ (isLaplaceTransformable1D_halfLineConv u.2 v.2)
/-- **Laplace Convolution Identity on `LaplaceSpace1D`**: $\widehat{u \ast v}(x) =
\widehat{u}(x)\,\widehat{v}(x)$ for $u, v \in \mathcal{L}$ and $x > 0$. -/
@[simp] theorem laplaceSpaceTransform1D_conv (u v : LaplaceSpace1D) {x : ℝ} (hx : 0 < x) :
    laplaceSpaceTransform1D (laplaceSpaceConv1D u v) x =
      laplaceSpaceTransform1D u x * laplaceSpaceTransform1D v x :=
  laplaceSpaceTransform1D_rawSpaceConv1D u v hx
/-- Commutativity of `laplaceSpaceConv1D`. -/
theorem laplaceSpaceConv1D_comm (u v : LaplaceSpace1D) :
    laplaceSpaceConv1D u v = laplaceSpaceConv1D v u :=
  eq_of_laplaceSpaceTransform1D_eq fun _ hx ↦ by
    rw [laplaceSpaceTransform1D_conv u v hx, laplaceSpaceTransform1D_conv v u hx, mul_comm]

/-- Half-line Riemann–Liouville fractional integral $I^\alpha : \mathcal{L} \to \mathcal{L}$. -/
noncomputable def halfLineRLOp (α : ℝ) : LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1D :=
  laplaceSpaceConv1D (rlKernelElem1D α)
/-- Definitional expansion of `halfLineRLOp`. -/
theorem halfLineRLOp_def (α : ℝ) : halfLineRLOp α = laplaceSpaceConv1D (rlKernelElem1D α) := by rfl
/-- For $\alpha > 0$, `halfLineRLOp α u` agrees a.e. on $(0, \infty)$ with
`MeasureTheory.riemannLiouvilleIntegral α 0 u`. -/
theorem coeFn_halfLineRLOp_of_pos {α : ℝ} (hα : 0 < α) (u : LaplaceSpace1D) :
    ((halfLineRLOp α u).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      riemannLiouvilleIntegral α 0 (u.1 : ℝ → ℝ) := by
  refine (coeFn_laplaceSpaceConv1D (rlKernelElem1D α) u).trans (Eventually.of_forall fun t ↦ ?_)
  rw [halfLineConv_congr_ae_pointwise (coeFn_rlKernelElem1D_of_pos hα) EventuallyEq.rfl t,
    halfLineConv_apply, riemannLiouvilleIntegral_def]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp [rlKernel1D, smul_eq_mul]
/-- Laplace transform of `halfLineRLOp α u`: $\widehat{I^\alpha u}(x) = \widehat{u}(x) / x^\alpha$
for $\alpha, x > 0$. -/
theorem laplaceSpaceTransform1D_halfLineRLOp {α x : ℝ} (hα : 0 < α) (hx : 0 < x)
    (u : LaplaceSpace1D) :
    laplaceSpaceTransform1D (halfLineRLOp α u) x = laplaceSpaceTransform1D u x / x ^ α := by
  rw [halfLineRLOp_def, laplaceSpaceTransform1D_conv _ _ hx,
    laplaceSpaceTransform1D_rlKernelElem1D hα hx, one_div_mul_eq_div]
/-- **Fractional Semigroup Law on `LaplaceSpace1D`**: $I^{\alpha + \beta} = I^\alpha \circ I^\beta$
for $\alpha, \beta > 0$. -/
theorem halfLineRLOp_add {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    halfLineRLOp (α + β) = (halfLineRLOp α).comp (halfLineRLOp β) :=
  LinearMap.ext fun u ↦ eq_of_laplaceSpaceTransform1D_eq fun _ hx ↦ by
    rw [LinearMap.comp_apply, laplaceSpaceTransform1D_halfLineRLOp (add_pos hα hβ) hx,
      laplaceSpaceTransform1D_halfLineRLOp hα hx, laplaceSpaceTransform1D_halfLineRLOp hβ hx,
      div_div, ← Real.rpow_add hx, add_comm β α]
/-- **Injectivity of `halfLineRLOp 1` on `LaplaceSpace1D`**: if $I^1 u = I^1 v$, then $u = v$. -/
theorem halfLineRLOp_one_injective : Function.Injective (halfLineRLOp 1) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu
  refine eq_of_laplaceSpaceTransform1D_eq fun x hx ↦ ?_
  have h1 := congrArg (fun w ↦ laplaceSpaceTransform1D w x) (LinearMap.mem_ker.mp hu)
  rw [laplaceSpaceTransform1D_halfLineRLOp zero_lt_one hx, Real.rpow_one,
    laplaceSpaceTransform1D_zero, div_eq_zero_iff] at h1
  rw [h1.resolve_right hx.ne', laplaceSpaceTransform1D_zero]

/-! ### Convolution Operator Characterization on `LaplaceSpace1D` -/

/-- Equivalence of single-point Laplace continuity for $K_\alpha$ and for $J^\alpha f$. -/
theorem convolution_laplace_continuity_iff {K : ℝ → LaplaceSpace1D}
    {J : ℝ → LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1D}
    (hJ : ∀ α > 0, J α = laplaceSpaceConv1D (K α)) {x : ℝ} (hx : 0 < x) :
    (∃ α₀ > 0, ContinuousWithinAt (fun α ↦ laplaceSpaceTransform1D (K α) x) (Ioi 0) α₀) ↔
      (∀ f : LaplaceSpace1D, ∃ α₀ > 0,
        ContinuousWithinAt (fun α ↦ laplaceSpaceTransform1D (J α f) x) (Ioi 0) α₀) := by
  constructor
  · rintro ⟨α₀, hα₀, hcont⟩ f
    exact ⟨α₀, hα₀, (hcont.mul_const (laplaceSpaceTransform1D f x)).congr
      (fun α hα ↦ by rw [hJ α hα, laplaceSpaceTransform1D_conv _ _ hx])
      (by rw [hJ α₀ hα₀, laplaceSpaceTransform1D_conv _ _ hx])⟩
  · intro hf; obtain ⟨α₀, hα₀, hcont⟩ := hf laplaceConstOne1D
    refine ⟨α₀, hα₀, (hcont.const_mul x).congr (fun α hα ↦ ?_) ?_⟩
    · rw [hJ α hα, laplaceSpaceTransform1D_conv _ _ hx,
        laplaceSpaceTransform1D_laplaceConstOne1D hx]; field_simp [hx.ne']
    · rw [hJ α₀ hα₀, laplaceSpaceTransform1D_conv _ _ hx,
        laplaceSpaceTransform1D_laplaceConstOne1D hx]; field_simp [hx.ne']

private lemma exp_neg_log_mul_eq_one_div_rpow {x α : ℝ} (hx : 0 < x) :
    Real.exp (-Real.log x * α) = 1 / x ^ α := by
  rw [one_div, Real.rpow_def_of_pos hx, ← Real.exp_neg, neg_mul]
private lemma pos_and_log_add_of_mul_Ioi {a : ℝ} (ha : 0 ≤ a) {Q : ℝ → ℝ}
    (hQu : 0 < Q (a + 1)) (hmul : ∀ A > a, ∀ B > a, Q (A + B) = Q A * Q B) :
    (∀ A > a, 0 < Q A) ∧
      ∀ A > a, ∀ B > a, Real.log (Q (A + B)) = Real.log (Q A) + Real.log (Q B) := by
  have hQ_nat : ∀ k : ℕ, Q (((k : ℝ) + 1) * (a + 1)) = Q (a + 1) ^ (k + 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : a < ((m : ℝ) + 1) * (a + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
      rw [show (((m + 1 : ℕ) : ℝ) + 1) * (a + 1) = ((m : ℝ) + 1) * (a + 1) + (a + 1) by
          push_cast; ring, hmul _ hm (a + 1) (by linarith), ih, ← pow_succ]
  have hQ_ne : ∀ A > a, Q A ≠ 0 := fun A hA ↦ by
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (A + a)
    have hrem : a < ((k₀ : ℝ) + 1) * (a + 1) - A := by nlinarith [Nat.cast_nonneg (α := ℝ) k₀]
    have hprod : Q A * Q (((k₀ : ℝ) + 1) * (a + 1) - A) = Q (a + 1) ^ (k₀ + 1) := by
      rw [← hmul A hA _ hrem, add_sub_cancel, hQ_nat k₀]
    exact left_ne_zero_of_mul (hprod ▸ pow_ne_zero _ hQu.ne')
  have hQ_gt2 : ∀ B > 2 * a, 0 < Q B := fun B hB ↦ by
    have hB2 : a < B / 2 := by linarith
    have hsq : Q B = Q (B / 2) ^ 2 := by
      conv_lhs => rw [show B = B / 2 + B / 2 by ring]
      rw [hmul _ hB2 _ hB2, sq]
    exact hsq ▸ sq_pos_of_ne_zero (hQ_ne _ hB2)
  have hQ_pos : ∀ A > a, 0 < Q A := fun A hA ↦ by
    have hpos_sum : 0 < Q (A + (a + 1)) := hQ_gt2 _ (by linarith)
    rwa [hmul A hA (a + 1) (by linarith), mul_pos_iff_of_pos_right hQu] at hpos_sum
  exact ⟨hQ_pos, fun A hA B hB ↦ by
    rw [hmul A hA B hB, Real.log_mul (hQ_pos A hA).ne' (hQ_pos B hB).ne']⟩
private lemma pos_and_log_cauchy_of_conv_index {K : ℝ → LaplaceSpace1D}
    {J : ℝ → LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1D}
    (hJ : ∀ α > 0, J α = laplaceSpaceConv1D (K α)) (hid : K 1 = laplaceConstOne1D)
    (hindex : ∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β)) {x : ℝ} (hx : 0 < x) :
    (∀ γ > 0, 0 < laplaceSpaceTransform1D (K γ) x) ∧
      (∀ α > 0, ∀ β > 0, Real.log (laplaceSpaceTransform1D (K (α + β)) x) =
        Real.log (laplaceSpaceTransform1D (K α) x) + Real.log (laplaceSpaceTransform1D (K β) x)) ∧
      Real.log (laplaceSpaceTransform1D (K 1) x) = -Real.log x := by
  let R : ℝ → ℝ := fun α ↦ laplaceSpaceTransform1D (K α) x
  have hR1 : R 1 = 1 / x := by simp [R, hid, hx]
  have hmul : ∀ α > 0, ∀ β > 0, R (α + β) = R α * R β := fun α hα β hβ ↦ by
    have hev := congrArg (fun w ↦ laplaceSpaceTransform1D (w laplaceConstOne1D) x)
      (hindex α hα β hβ)
    simp only [LinearMap.comp_apply, hJ (α + β) (add_pos hα hβ), hJ α hα, hJ β hβ,
      laplaceSpaceTransform1D_conv _ _ hx, laplaceSpaceTransform1D_laplaceConstOne1D hx] at hev
    exact mul_right_cancel₀ (one_div_ne_zero hx.ne') (by simpa [R, mul_assoc] using hev)
  obtain ⟨hpos, hlog⟩ := pos_and_log_add_of_mul_Ioi le_rfl (by rw [zero_add, hR1]; positivity) hmul
  exact ⟨hpos, hlog, by change Real.log (R 1) = -Real.log x; rw [hR1, one_div, Real.log_inv]⟩

/-- **Rational-Order Convolution Characterization on `LaplaceSpace1D`**. -/
theorem halfLine_convolution_rl_characterization_rat {K : ℝ → LaplaceSpace1D}
    {J : ℝ → LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1D}
    (hJ : ∀ α > 0, J α = laplaceSpaceConv1D (K α)) (hid : K 1 = laplaceConstOne1D)
    (hindex : ∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β)) :
    (∀ q : ℚ, 0 < q → K (q : ℝ) = rlKernelElem1D (q : ℝ)) ∧
      (∀ q : ℚ, 0 < q → J (q : ℝ) = halfLineRLOp (q : ℝ)) := by
  have hK_eq : ∀ q : ℚ, 0 < q → K (q : ℝ) = rlKernelElem1D (q : ℝ) := fun q hq ↦ by
    have hqR : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
    refine eq_of_laplaceSpaceTransform1D_eq fun x hx ↦ ?_
    obtain ⟨hR_pos, hlog_add, hlog1⟩ := pos_and_log_cauchy_of_conv_index hJ hid hindex hx
    have hlog_q : Real.log (laplaceSpaceTransform1D (K (q : ℝ)) x) = -Real.log x * (q : ℝ) := by
      rw [cauchy_Ioi_apply_rat (h := fun α ↦ Real.log (laplaceSpaceTransform1D (K α) x))
        hlog_add hq, hlog1]
    rw [← Real.exp_log (hR_pos (q : ℝ) hqR), hlog_q, exp_neg_log_mul_eq_one_div_rpow hx,
      laplaceSpaceTransform1D_rlKernelElem1D hqR hx]
  exact ⟨hK_eq, fun q hq ↦ by rw [hJ (q : ℝ) (Rat.cast_pos.mpr hq), hK_eq q hq, halfLineRLOp_def]⟩
/-- **1D Convolution Characterization of the Riemann–Liouville Integral**: if $J^\alpha =
K_\alpha \ast \cdot$ on `LaplaceSpace1D` satisfies $K_1 = 1$, $J^{\alpha + \beta} =
J^\alpha \circ J^\beta$, and single-point Laplace continuity, then $K_\alpha = k_\alpha$ and
$J^\alpha = I^\alpha$ for all $\alpha > 0$. -/
theorem halfLine_convolution_rl_characterization {K : ℝ → LaplaceSpace1D}
    {J : ℝ → LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1D}
    (hJ : ∀ α > 0, J α = laplaceSpaceConv1D (K α)) (hid : K 1 = laplaceConstOne1D)
    (hindex : ∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β))
    (hcont : ∀ x > 0, ∃ α₀ > 0,
      ContinuousWithinAt (fun α ↦ laplaceSpaceTransform1D (K α) x) (Ioi 0) α₀) :
    (∀ α > 0, K α = rlKernelElem1D α) ∧ (∀ α > 0, J α = halfLineRLOp α) := by
  have hK_eq : ∀ α > 0, K α = rlKernelElem1D α := fun α hα ↦ by
    refine eq_of_laplaceSpaceTransform1D_eq fun x hx ↦ ?_
    obtain ⟨hR_pos, hlog_add, hlog1⟩ := pos_and_log_cauchy_of_conv_index hJ hid hindex hx
    obtain ⟨α₀, hα₀, hR_cont⟩ := hcont x hx
    have hlog_cont : ContinuousWithinAt
        (fun γ ↦ Real.log (laplaceSpaceTransform1D (K γ) x)) (Ioi 0) α₀ :=
      ContinuousAt.comp_continuousWithinAt (f := fun γ ↦ laplaceSpaceTransform1D (K γ) x)
        (Real.continuousAt_log (hR_pos α₀ hα₀).ne') hR_cont
    obtain ⟨c, hc⟩ := exists_eq_mul_of_cauchy_Ioi le_rfl
      (fun γ hγ β hβ ↦ hlog_add γ hγ β hβ) ⟨α₀, hα₀, hlog_cont⟩
    have hc_eq : c = -Real.log x := by
      have h1 := hc 1 zero_lt_one; rw [hlog1, mul_one] at h1; exact h1.symm
    rw [← Real.exp_log (hR_pos α hα), hc α hα, hc_eq, exp_neg_log_mul_eq_one_div_rpow hx,
      laplaceSpaceTransform1D_rlKernelElem1D hα hx]
  exact ⟨hK_eq, fun α hα ↦ by rw [hJ α hα, hK_eq α hα, halfLineRLOp_def]⟩

/-! ### Local $L^1(0, T)$ Continuity and General Non-Convolution Characterization -/

/-- Linear restriction map $f \mapsto f|_{(0, T)}$ from `LaplaceSpace1D` into $L^1(0, T)$. -/
noncomputable def restrictLaplaceToL1 (T : ℝ) (hT : 0 < T) :
    LaplaceSpace1D →ₗ[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)) where
  toFun u := (memLp_one_iff_integrable.mpr (u.2.integrableOn_Ioo hT)).toLp (u.1 : ℝ → ℝ)
  map_add' u v := by
    rw [Lp.ext_iff]
    let hu := memLp_one_iff_integrable.mpr (u.2.integrableOn_Ioo hT)
    let hv := memLp_one_iff_integrable.mpr (v.2.integrableOn_Ioo hT)
    let huv := memLp_one_iff_integrable.mpr ((u + v).2.integrableOn_Ioo hT)
    let fu := hu.toLp (u.1 : ℝ → ℝ); let fv := hv.toLp (v.1 : ℝ → ℝ)
    let fuv := huv.toLp ((u + v).1 : ℝ → ℝ)
    filter_upwards [huv.coeFn_toLp,
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self (AEEqFun.coeFn_add u.1 v.1),
      Lp.coeFn_add fu fv, hu.coeFn_toLp, hv.coeFn_toLp] with t h1 h2 h3 h4 h5
    change (fuv : ℝ → ℝ) t = ((fu + fv : Lp ℝ 1 _) : ℝ → ℝ) t
    rw [h1, Submodule.coe_add, h2, Pi.add_apply, h3, Pi.add_apply,
      show (fu : ℝ → ℝ) t = _ from h4, show (fv : ℝ → ℝ) t = _ from h5]
  map_smul' c u := by
    simp only [RingHom.id_apply, Lp.ext_iff]
    let hu := memLp_one_iff_integrable.mpr (u.2.integrableOn_Ioo hT)
    let hcu := memLp_one_iff_integrable.mpr ((c • u).2.integrableOn_Ioo hT)
    let fu := hu.toLp (u.1 : ℝ → ℝ); let fcu := hcu.toLp ((c • u).1 : ℝ → ℝ)
    filter_upwards [hcu.coeFn_toLp,
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self (AEEqFun.coeFn_smul c u.1),
      Lp.coeFn_smul c fu, hu.coeFn_toLp] with t h1 h2 h3 h4
    change (fcu : ℝ → ℝ) t = ((c • fu : Lp ℝ 1 _) : ℝ → ℝ) t
    rw [h1, Submodule.coe_smul, h2, Pi.smul_apply, h3, Pi.smul_apply,
      show (fu : ℝ → ℝ) t = _ from h4]
/-- `restrictLaplaceToL1 T hT u` agrees a.e. on $(0, T)$ with `u`. -/
theorem coeFn_restrictLaplaceToL1 (T : ℝ) (hT : 0 < T) (u : LaplaceSpace1D) :
    (restrictLaplaceToL1 T hT u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)] (u.1 : ℝ → ℝ) :=
  (memLp_one_iff_integrable.mpr (u.2.integrableOn_Ioo hT)).coeFn_toLp
/-- Local $L^1(0, T)$ seminorm $\|u\|_{L^1(0, T)} = \int_{(0, T)} |u(s)|\,\mathrm{d}s$ on
`LaplaceSpace1D`. -/
noncomputable def laplaceL1Seminorm1D (T : ℝ) (u : LaplaceSpace1D) : ℝ :=
  ∫ s in Ioo 0 T, |(u.1 : ℝ → ℝ) s|
/-- Definitional expansion of `laplaceL1Seminorm1D`. -/
theorem laplaceL1Seminorm1D_def (T : ℝ) (u : LaplaceSpace1D) :
    laplaceL1Seminorm1D T u = ∫ s in Ioo 0 T, |(u.1 : ℝ → ℝ) s| := by rfl
/-- Pointwise evaluation of `laplaceL1Seminorm1D`. -/
@[simp, grind =] theorem laplaceL1Seminorm1D_apply (T : ℝ) (u : LaplaceSpace1D) :
    laplaceL1Seminorm1D T u = ∫ s in Ioo 0 T, |(u.1 : ℝ → ℝ) s| := by rfl
/-- For $T > 0$, `laplaceL1Seminorm1D T u` equals `‖restrictLaplaceToL1 T hT u‖`. -/
theorem laplaceL1Seminorm1D_eq_norm_restrictLaplaceToL1 {T : ℝ} (hT : 0 < T) (u : LaplaceSpace1D) :
    laplaceL1Seminorm1D T u = ‖restrictLaplaceToL1 T hT u‖ := by
  rw [L1.norm_eq_integral_norm, laplaceL1Seminorm1D_apply]; refine integral_congr_ae ?_
  filter_upwards [coeFn_restrictLaplaceToL1 T hT u] with s hs
  change |(u.1 : ℝ → ℝ) s| = ‖(restrictLaplaceToL1 T hT u : ℝ → ℝ) s‖; rw [hs, Real.norm_eq_abs]
/-- Nonnegativity of `laplaceL1Seminorm1D`. -/
theorem laplaceL1Seminorm1D_nonneg (T : ℝ) (u : LaplaceSpace1D) : 0 ≤ laplaceL1Seminorm1D T u :=
  integral_nonneg fun s : ℝ ↦ abs_nonneg ((u.1 : ℝ → ℝ) s)
/-- `laplaceL1Seminorm1D` maps `0` to `0`. -/
theorem laplaceL1Seminorm1D_zero (T : ℝ) : laplaceL1Seminorm1D T 0 = 0 := by
  rcases le_or_gt T 0 with hT | hT
  · simp [laplaceL1Seminorm1D, Ioo_eq_empty_of_le hT]
  · rw [laplaceL1Seminorm1D_eq_norm_restrictLaplaceToL1 hT, map_zero, norm_zero]
/-- Scalar homogeneity of `laplaceL1Seminorm1D`. -/
theorem laplaceL1Seminorm1D_smul (T c : ℝ) (u : LaplaceSpace1D) :
    laplaceL1Seminorm1D T (c • u) = |c| * laplaceL1Seminorm1D T u := by
  rcases le_or_gt T 0 with hT | hT
  · simp [laplaceL1Seminorm1D, Ioo_eq_empty_of_le hT]
  · rw [laplaceL1Seminorm1D_eq_norm_restrictLaplaceToL1 hT,
      laplaceL1Seminorm1D_eq_norm_restrictLaplaceToL1 hT, map_smul, norm_smul, Real.norm_eq_abs]
/-- Subadditivity of `laplaceL1Seminorm1D`. -/
theorem laplaceL1Seminorm1D_add_le (T : ℝ) (u v : LaplaceSpace1D) :
    laplaceL1Seminorm1D T (u + v) ≤ laplaceL1Seminorm1D T u + laplaceL1Seminorm1D T v := by
  rcases le_or_gt T 0 with hT | hT
  · simp [laplaceL1Seminorm1D, Ioo_eq_empty_of_le hT]
  · simp only [laplaceL1Seminorm1D_eq_norm_restrictLaplaceToL1 hT, map_add]; exact norm_add_le _ _
/-- Submultiplicativity of `laplaceL1Seminorm1D` under causal convolution for $T > 0$. -/
theorem laplaceL1Seminorm1D_conv_le {T : ℝ} (hT : 0 < T) (u v : LaplaceSpace1D) :
    laplaceL1Seminorm1D T (laplaceSpaceConv1D u v) ≤
      laplaceL1Seminorm1D T u * laplaceL1Seminorm1D T v := by
  rw [show laplaceL1Seminorm1D T (laplaceSpaceConv1D u v) =
      ∫ t in Ioo 0 T, |halfLineConv (u.1 : ℝ → ℝ) (v.1 : ℝ → ℝ) t| from integral_congr_ae
    ((ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self
      (coeFn_laplaceSpaceConv1D u v)).mono fun _ ht ↦ by dsimp only; rw [ht])]
  exact (halfLineConv_integrableOn_and_norm_le (u.2.integrableOn_Ioo hT)
    (v.2.integrableOn_Ioo hT)).2
/-- If $\|u\|_{L^1(0, T)} = 0$ for every $T > 0$, then $u = 0$ in `LaplaceSpace1D`. -/
theorem eq_zero_of_forall_laplaceL1Seminorm1D_eq_zero {u : LaplaceSpace1D}
    (h : ∀ T > 0, laplaceL1Seminorm1D T u = 0) : u = 0 := by
  rw [laplaceSpace1D_ext_iff, Submodule.coe_zero]
  have hn_ae : ∀ n : ℕ, ∀ᵐ s : ℝ ∂volume,
      s ∈ Ioo (0 : ℝ) ((n : ℝ) + 1) → (u.1 : ℝ → ℝ) s = 0 := fun n ↦ by
    have hn_pos : 0 < (n : ℝ) + 1 := by positivity
    have hz : restrictLaplaceToL1 ((n : ℝ) + 1) hn_pos u = 0 :=
      norm_eq_zero.mp ((laplaceL1Seminorm1D_eq_norm_restrictLaplaceToL1 hn_pos u).symm.trans
        (h _ hn_pos))
    exact (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp
      ((coeFn_restrictLaplaceToL1 _ hn_pos u).symm.trans
        (hz ▸ Lp.coeFn_zero ℝ 1 (volume.restrict (Ioo 0 ((n : ℝ) + 1)))))
  refine (?_ : (u.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun _ ↦ (0 : ℝ)).trans
    AEEqFun.coeFn_zero.symm
  rw [EventuallyEq, ae_restrict_iff' (μ := volume) measurableSet_Ioi]
  filter_upwards [ae_all_iff.mpr hn_ae] with s hs hs0
  exact hs ⌊s⌋₊ ⟨hs0, Nat.lt_floor_add_one s⟩

/-- Local $L^1(0, T)$ continuity of a linear operator $L : \mathcal{L} \to \mathcal{L}$. -/
def IsLocallyL1Continuous1D (L : LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1D) : Prop :=
  ∀ T > 0, ∀ ε > 0, ∃ δ > 0, ∀ f₁ f₂ : LaplaceSpace1D,
    laplaceL1Seminorm1D T (f₁ - f₂) < δ → laplaceL1Seminorm1D T (L f₁ - L f₂) < ε
/-- Definitional expansion of `IsLocallyL1Continuous1D`. -/
theorem isLocallyL1Continuous1D_def (L : LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1D) :
    IsLocallyL1Continuous1D L = (∀ T > 0, ∀ ε > 0, ∃ δ > 0, ∀ f₁ f₂ : LaplaceSpace1D,
      laplaceL1Seminorm1D T (f₁ - f₂) < δ → laplaceL1Seminorm1D T (L f₁ - L f₂) < ε) := by rfl
/-- Unfolding equivalence for `IsLocallyL1Continuous1D`. -/
@[simp, grind =] theorem isLocallyL1Continuous1D_iff {L : LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1D} :
    IsLocallyL1Continuous1D L ↔ ∀ T > 0, ∀ ε > 0, ∃ δ > 0, ∀ f₁ f₂ : LaplaceSpace1D,
      laplaceL1Seminorm1D T (f₁ - f₂) < δ → laplaceL1Seminorm1D T (L f₁ - L f₂) < ε := by rfl

/-- Sequential convergence characterization of `IsLocallyL1Continuous1D`. -/
theorem isLocallyL1Continuous1D_iff_tendsto (L : LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1D) :
    IsLocallyL1Continuous1D L ↔
      ∀ T > 0, ∀ (u : ℕ → LaplaceSpace1D) (v : LaplaceSpace1D),
        Tendsto (fun k ↦ laplaceL1Seminorm1D T (u k - v)) atTop (𝓝 0) →
        Tendsto (fun k ↦ laplaceL1Seminorm1D T (L (u k) - L v)) atTop (𝓝 0) := by
  constructor
  · intro hL T hT u v htend; rw [Metric.tendsto_nhds] at htend ⊢; intro ε hε
    obtain ⟨δ, hδ, hstep⟩ := hL T hT ε hε; filter_upwards [htend δ hδ] with k hk
    rw [Real.dist_0_eq_abs, abs_of_nonneg (laplaceL1Seminorm1D_nonneg T _)] at hk ⊢
    exact hstep (u k) v hk
  · intro hseq; by_contra hnot; rw [IsLocallyL1Continuous1D] at hnot; push Not at hnot
    obtain ⟨T, hT, ε, hε, hbad⟩ := hnot
    have hex : ∀ k : ℕ, ∃ w : LaplaceSpace1D,
        laplaceL1Seminorm1D T w < 1 / ((k : ℝ) + 1) ∧ ε ≤ laplaceL1Seminorm1D T (L w) := fun k ↦ by
      obtain ⟨f₁, f₂, hlt, hge⟩ := hbad (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨f₁ - f₂, hlt, by rwa [map_sub]⟩
    choose u hu_lt hu_ge using hex
    have hu_tend : Tendsto (fun k ↦ laplaceL1Seminorm1D T (u k - 0)) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ by rw [sub_zero]; exact laplaceL1Seminorm1D_nonneg T (u k))
        (fun k ↦ by rw [sub_zero]; exact (hu_lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hLu := hseq T hT u 0 hu_tend; rw [Metric.tendsto_nhds] at hLu
    obtain ⟨k, hk⟩ := (hLu ε hε).exists
    rw [map_zero, sub_zero, Real.dist_0_eq_abs,
      abs_of_nonneg (laplaceL1Seminorm1D_nonneg T _)] at hk
    linarith [hu_ge k]

/-- Seminorm boundedness characterization of `IsLocallyL1Continuous1D`. -/
theorem isLocallyL1Continuous1D_iff_exists_bound (L : LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1D) :
    IsLocallyL1Continuous1D L ↔ ∀ T > 0, ∃ C ≥ 0, ∀ f : LaplaceSpace1D,
      laplaceL1Seminorm1D T (L f) ≤ C * laplaceL1Seminorm1D T f := by
  constructor
  · intro hL T hT; obtain ⟨δ, hδ, hstep⟩ := hL T hT 1 zero_lt_one
    have hsmall : ∀ g : LaplaceSpace1D, laplaceL1Seminorm1D T g < δ →
        laplaceL1Seminorm1D T (L g) < 1 := fun g hg ↦ by simpa using hstep g 0 (by simpa using hg)
    refine ⟨2 / δ, by positivity, fun f ↦ ?_⟩
    rcases eq_or_lt_of_le (laplaceL1Seminorm1D_nonneg T f) with hp0 | hp_pos
    · rw [← hp0, mul_zero]; by_contra! hLf_pos
      let r := 2 / laplaceL1Seminorm1D T (L f); have hr_pos : 0 < r := div_pos zero_lt_two hLf_pos
      have hlt := hsmall (r • f) (by rw [laplaceL1Seminorm1D_smul, ← hp0, mul_zero]; exact hδ)
      rw [map_smul, laplaceL1Seminorm1D_smul, abs_of_pos hr_pos] at hlt
      linarith [div_mul_cancel₀ (2 : ℝ) hLf_pos.ne']
    · let r := δ / (2 * laplaceL1Seminorm1D T f)
      have hr_pos : 0 < r := div_pos hδ (by positivity)
      have hr_lt : laplaceL1Seminorm1D T (r • f) < δ := by
        rw [laplaceL1Seminorm1D_smul, abs_of_pos hr_pos]
        have hhalf : r * laplaceL1Seminorm1D T f = δ / 2 := by dsimp [r]; field_simp [hp_pos.ne']
        linarith
      have hlt := hsmall (r • f) hr_lt
      rw [map_smul, laplaceL1Seminorm1D_smul, abs_of_pos hr_pos] at hlt
      refine ((lt_div_iff₀' hr_pos).mpr hlt).le.trans_eq ?_
      dsimp [r]; field_simp [hδ.ne', hp_pos.ne']
  · intro hbd T hT ε hε; obtain ⟨C, _, hle⟩ := hbd T hT
    refine ⟨ε / (C + 1), div_pos hε (by positivity), fun f₁ f₂ hlt ↦ ?_⟩; rw [← map_sub]
    calc laplaceL1Seminorm1D T (L (f₁ - f₂))
        ≤ C * laplaceL1Seminorm1D T (f₁ - f₂) := hle (f₁ - f₂)
      _ ≤ (C + 1) * laplaceL1Seminorm1D T (f₁ - f₂) :=
          mul_le_mul_of_nonneg_right (by linarith) (laplaceL1Seminorm1D_nonneg T _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Every causal convolution operator `laplaceSpaceConv1D K` is locally $L^1$-continuous. -/
theorem isLocallyL1Continuous1D_conv (K : LaplaceSpace1D) :
    IsLocallyL1Continuous1D (laplaceSpaceConv1D K) :=
  (isLocallyL1Continuous1D_iff_exists_bound _).mpr fun T hT ↦
    ⟨laplaceL1Seminorm1D T K, laplaceL1Seminorm1D_nonneg T K, laplaceL1Seminorm1D_conv_le hT K⟩
/-- Every half-line Riemann–Liouville operator `halfLineRLOp α` is locally $L^1$-continuous. -/
theorem isLocallyL1Continuous1D_halfLineRLOp (α : ℝ) : IsLocallyL1Continuous1D (halfLineRLOp α) :=
  isLocallyL1Continuous1D_conv (rlKernelElem1D α)

private noncomputable def polyElem1D (P : Polynomial ℝ) : LaplaceSpace1D :=
  mkLaplaceSpace1D (fun s ↦ P.eval s) (isLaplaceTransformable1D_polynomial P)
private lemma polyElem1D_eq_sum_rlKernelElem1D (P : Polynomial ℝ) :
    polyElem1D P = ∑ k ∈ Finset.range (P.natDegree + 1),
      (P.coeff k * (k.factorial : ℝ)) • rlKernelElem1D ((k : ℝ) + 1) := by
  refine eq_of_laplaceSpaceTransform1D_eq fun x hx ↦ ?_
  have hsum : ∀ n : ℕ, laplaceSpaceTransform1D (∑ k ∈ Finset.range n,
      (P.coeff k * (k.factorial : ℝ)) • rlKernelElem1D ((k : ℝ) + 1)) x =
      ∑ k ∈ Finset.range n, laplaceSpaceTransform1D
        ((P.coeff k * (k.factorial : ℝ)) • rlKernelElem1D ((k : ℝ) + 1)) x := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ,
        laplaceSpaceTransform1D_add _ _ hx, ih]
  rw [polyElem1D, laplaceSpaceTransform1D_mkLaplaceSpace1D, laplace1D_polynomial P hx, hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [laplaceSpaceTransform1D_smul, laplaceSpaceTransform1D_rlKernelElem1D (by positivity) hx,
    show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]; ring
private lemma exists_polynomial_laplaceL1Seminorm1D_sub_lt (h : LaplaceSpace1D) {T ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε) :
    ∃ P : Polynomial ℝ, laplaceL1Seminorm1D T (h - polyElem1D P) < ε := by
  let μ := volume.restrict (Ioo 0 T); let hLp := restrictLaplaceToL1 T hT h
  have hdense := BoundedContinuousFunction.toLp_denseRange (E := ℝ) (p := 1) μ ℝ ENNReal.one_ne_top
  obtain ⟨y, ⟨g, rfl⟩, hy_dist⟩ := Metric.mem_closure_iff.mp (hdense hLp) (ε / 2) (half_pos hε)
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 T g g.continuous.continuousOn
    (ε / (2 * T)) (div_pos hε (by positivity))
  refine ⟨P, ?_⟩
  let gLp := BoundedContinuousFunction.toLp 1 μ ℝ g
  let PLp := restrictLaplaceToL1 T hT (polyElem1D P)
  rw [laplaceL1Seminorm1D_eq_norm_restrictLaplaceToL1 hT, map_sub]; rw [dist_eq_norm] at hy_dist
  have h2 : ‖gLp - PLp‖ ≤ ε / 2 := by
    rw [L1.norm_eq_integral_norm]
    have hgP_int : IntegrableOn (fun s ↦ |g s - P.eval s|) (Ioo 0 T) volume :=
      ((g.continuous.continuousOn.sub P.continuous.continuousOn).abs.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    have hP_coe : ((polyElem1D P).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] fun s ↦ P.eval s :=
      coeFn_mkLaplaceSpace1D _ _
    rw [show (∫ s, ‖(gLp - PLp : Lp ℝ 1 μ) s‖ ∂μ) = ∫ s in Ioo 0 T, |g s - P.eval s| by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub gLp PLp, BoundedContinuousFunction.coeFn_toLp 1 μ ℝ g,
          coeFn_restrictLaplaceToL1 T hT (polyElem1D P),
          ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hP_coe] with s hsub hg1 hP1 hP2
        rw [hsub, Pi.sub_apply, hg1, show (PLp : ℝ → ℝ) s = _ from hP1, hP2, Real.norm_eq_abs],
      ← show (∫ _ in Ioo 0 T, ε / (2 * T)) = ε / 2 by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, sub_zero, max_eq_left hT.le]
        field_simp [hT.ne']]
    refine setIntegral_mono_on hgP_int (integrableOn_const (by simp)) measurableSet_Ioo
      fun s hs ↦ ?_
    rw [abs_sub_comm]; exact (hP s (Ioo_subset_Icc_self hs)).le
  linarith [norm_sub_le_norm_sub_add_norm_sub hLp gLp PLp]
private lemma comm_conv_of_locallyL1Continuous {J : ℝ → LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1D}
    (hcont_L1 : ∀ α > 0, IsLocallyL1Continuous1D (J α)) (hid : J 1 = halfLineRLOp 1)
    (hindex : ∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β))
    {α : ℝ} (hα : 0 < α) (h f : LaplaceSpace1D) :
    J α (laplaceSpaceConv1D h f) = laplaceSpaceConv1D h (J α f) := by
  have hJ_nat : ∀ k : ℕ, J ((k : ℝ) + 1) = halfLineRLOp ((k : ℝ) + 1) := fun k ↦ by
    induction k with
    | zero => simpa using hid
    | succ m ih =>
      have hm1 : 0 < (m : ℝ) + 1 := by positivity
      rw [show ((m + 1 : ℕ) : ℝ) + 1 = ((m : ℝ) + 1) + 1 by push_cast; ring,
        hindex _ hm1 1 zero_lt_one, ih, hid, ← halfLineRLOp_add hm1 zero_lt_one]
  have hcomm_nat : ∀ k : ℕ, J α (laplaceSpaceConv1D (rlKernelElem1D ((k : ℝ) + 1)) f) =
      laplaceSpaceConv1D (rlKernelElem1D ((k : ℝ) + 1)) (J α f) := fun k ↦ by
    have hk1 : 0 < (k : ℝ) + 1 := by positivity
    change J α (halfLineRLOp ((k : ℝ) + 1) f) = halfLineRLOp ((k : ℝ) + 1) (J α f)
    rw [← hJ_nat k, ← LinearMap.comp_apply, ← hindex α hα _ hk1, add_comm,
      hindex _ hk1 α hα, LinearMap.comp_apply]
  have hcomm_poly : ∀ P : Polynomial ℝ,
      J α (laplaceSpaceConv1D (polyElem1D P) f) = laplaceSpaceConv1D (polyElem1D P) (J α f) :=
    fun P ↦ by
      rw [polyElem1D_eq_sum_rlKernelElem1D P, map_sum, LinearMap.sum_apply, map_sum,
        LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, hcomm_nat k]
  rw [← sub_eq_zero]; refine eq_zero_of_forall_laplaceL1Seminorm1D_eq_zero fun T hT ↦ ?_
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (laplaceL1Seminorm1D_nonneg T _)
  rw [zero_add]
  obtain ⟨C, hC, hJ_bd⟩ := (isLocallyL1Continuous1D_iff_exists_bound (J α)).mp (hcont_L1 α hα) T hT
  let M := C * laplaceL1Seminorm1D T f + laplaceL1Seminorm1D T (J α f) + 1
  have hM_pos : 0 < M := by
    have := laplaceL1Seminorm1D_nonneg T f; have := laplaceL1Seminorm1D_nonneg T (J α f); positivity
  obtain ⟨P, hP⟩ := exists_polynomial_laplaceL1Seminorm1D_sub_lt h hT (div_pos hε hM_pos)
  let rem := laplaceSpaceConv1D (h - polyElem1D P) (J α f)
  have hsplit : J α (laplaceSpaceConv1D h f) - laplaceSpaceConv1D h (J α f) =
      J α (laplaceSpaceConv1D (h - polyElem1D P) f) + (-1 : ℝ) • rem := by
    dsimp [rem]; simp only [map_sub, LinearMap.sub_apply, hcomm_poly P, neg_one_smul]; abel
  calc laplaceL1Seminorm1D T (J α (laplaceSpaceConv1D h f) - laplaceSpaceConv1D h (J α f))
      ≤ laplaceL1Seminorm1D T (J α (laplaceSpaceConv1D (h - polyElem1D P) f)) +
          laplaceL1Seminorm1D T rem := by
        rw [hsplit]; refine (laplaceL1Seminorm1D_add_le T _ _).trans_eq ?_
        rw [laplaceL1Seminorm1D_smul, abs_neg, abs_one, one_mul]
    _ ≤ C * (laplaceL1Seminorm1D T (h - polyElem1D P) * laplaceL1Seminorm1D T f) +
          laplaceL1Seminorm1D T (h - polyElem1D P) * laplaceL1Seminorm1D T (J α f) :=
        add_le_add ((hJ_bd _).trans
          (mul_le_mul_of_nonneg_left (laplaceL1Seminorm1D_conv_le hT _ _) hC))
          (laplaceL1Seminorm1D_conv_le hT _ _)
    _ ≤ laplaceL1Seminorm1D T (h - polyElem1D P) * M := by
        have := laplaceL1Seminorm1D_nonneg T (h - polyElem1D P); dsimp [M]; nlinarith
    _ ≤ (ε / M) * M := mul_le_mul_of_nonneg_right hP.le hM_pos.le
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'
private noncomputable def shiftedLaplace1D
    (J : ℝ → LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1D) (x A : ℝ) : ℝ :=
  laplaceSpaceTransform1D (J (A - 1) laplaceConstOne1D) x
private lemma shifted_kernel_pos_and_log_cauchy {J : ℝ → LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1D}
    (hcont_L1 : ∀ α > 0, IsLocallyL1Continuous1D (J α)) (hid : J 1 = halfLineRLOp 1)
    (hindex : ∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β)) :
    (∀ α > 0, ∀ f : LaplaceSpace1D,
      halfLineRLOp 1 (J α f) = laplaceSpaceConv1D (J α laplaceConstOne1D) f) ∧
    ∀ x > 0, (∀ A > 1, 0 < shiftedLaplace1D J x A) ∧
      (∀ A > 1, ∀ B > 1, Real.log (shiftedLaplace1D J x (A + B)) =
        Real.log (shiftedLaplace1D J x A) + Real.log (shiftedLaplace1D J x B)) ∧
      Real.log (shiftedLaplace1D J x 2) = -2 * Real.log x := by
  have h1_conv : halfLineRLOp 1 = laplaceSpaceConv1D laplaceConstOne1D := by
    rw [halfLineRLOp_def, rlKernelElem1D_one]
  have hΛ_conv : ∀ α > 0, ∀ f : LaplaceSpace1D,
      halfLineRLOp 1 (J α f) = laplaceSpaceConv1D (J α laplaceConstOne1D) f := fun α hα f ↦ by
    have hcomm1 : halfLineRLOp 1 (J α f) = J α (halfLineRLOp 1 f) := by
      rw [← hid, ← LinearMap.comp_apply, ← hindex 1 zero_lt_one α hα, add_comm,
        hindex α hα 1 zero_lt_one, LinearMap.comp_apply]
    rw [hcomm1, h1_conv, laplaceSpaceConv1D_comm laplaceConstOne1D f,
      comm_conv_of_locallyL1Continuous hcont_L1 hid hindex hα f laplaceConstOne1D,
      laplaceSpaceConv1D_comm]
  refine ⟨hΛ_conv, fun x hx ↦ ?_⟩
  have hK_shift : ∀ α > 0, ∀ β > 0, J (α + β + 1) laplaceConstOne1D =
      laplaceSpaceConv1D (J α laplaceConstOne1D) (J β laplaceConstOne1D) := fun α hα β hβ ↦ by
    have heq : J (α + β + 1) = (J α).comp ((J 1).comp (J β)) := by
      rw [← hindex 1 zero_lt_one β hβ, ← hindex α hα (1 + β) (by linarith),
        show α + β + 1 = α + (1 + β) by ring]
    rw [heq, LinearMap.comp_apply, LinearMap.comp_apply, hid, h1_conv,
      laplaceSpaceConv1D_comm laplaceConstOne1D _,
      comm_conv_of_locallyL1Continuous hcont_L1 hid hindex hα _ laplaceConstOne1D,
      laplaceSpaceConv1D_comm]
  have hQ_mul : ∀ A > 1, ∀ B > 1,
      shiftedLaplace1D J x (A + B) = shiftedLaplace1D J x A * shiftedLaplace1D J x B :=
    fun A hA B hB ↦ by
      dsimp only [shiftedLaplace1D]
      rw [show A + B - 1 = (A - 1) + (B - 1) + 1 by ring,
        hK_shift _ (sub_pos.mpr hA) _ (sub_pos.mpr hB), laplaceSpaceTransform1D_conv _ _ hx]
  have hQ2 : shiftedLaplace1D J x 2 = 1 / x ^ 2 := by
    dsimp only [shiftedLaplace1D]
    rw [show (2 : ℝ) - 1 = 1 by ring, hid, laplaceSpaceTransform1D_halfLineRLOp zero_lt_one hx,
      laplaceSpaceTransform1D_laplaceConstOne1D hx, Real.rpow_one, div_div, ← sq]
  obtain ⟨hpos, hlog⟩ := pos_and_log_add_of_mul_Ioi zero_le_one
    (by rw [show (1 : ℝ) + 1 = 2 by ring, hQ2]; positivity) hQ_mul
  exact ⟨hpos, hlog, by rw [hQ2, one_div, Real.log_inv, Real.log_pow, Nat.cast_ofNat]; ring⟩

/-- **Rational-Order General Characterization on `LaplaceSpace1D`**. -/
theorem halfLine_general_rl_characterization_rat {J : ℝ → LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1D}
    (hcont_L1 : ∀ α > 0, IsLocallyL1Continuous1D (J α)) (hid : J 1 = halfLineRLOp 1)
    (hindex : ∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β)) :
    ∀ q : ℚ, 0 < q → J (q : ℝ) = halfLineRLOp (q : ℝ) := by
  obtain ⟨hΛ_conv, hQ_all⟩ := shifted_kernel_pos_and_log_cauchy hcont_L1 hid hindex
  intro q hq; have hqR : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
  refine LinearMap.ext fun f ↦ halfLineRLOp_one_injective (eq_of_laplaceSpaceTransform1D_eq ?_)
  intro x hx; obtain ⟨hQ_pos, hlog_add, hlog2⟩ := hQ_all x hx
  let g : ℝ → ℝ := fun A ↦ Real.log (shiftedLaplace1D J x A)
  let H : ℝ → ℝ := fun y ↦ g (y + 2) - g 2
  have hH_add : ∀ u > 0, ∀ v > 0, H (u + v) = H u + H v := fun u hu v hv ↦ by
    have h1 : g ((u + v + 2) + 2) = g (u + v + 2) + g 2 := hlog_add _ (by linarith) 2 one_lt_two
    have h2 : g ((u + 2) + (v + 2)) = g (u + 2) + g (v + 2) :=
      hlog_add _ (by linarith) _ (by linarith)
    rw [show (u + v + 2) + 2 = (u + 2) + (v + 2) by ring] at h1; dsimp [H]; linarith
  have hH1 : H 1 = -Real.log x := by
    have h11 := hH_add 1 zero_lt_one 1 zero_lt_one
    have h22 : g (2 + 2) = g 2 + g 2 := hlog_add 2 one_lt_two 2 one_lt_two
    have heq : H (1 + 1) = g (2 + 2) - g 2 := by dsimp [H]; ring_nf
    have hg2 : g 2 = -2 * Real.log x := hlog2; linarith
  have hlog_1q : Real.log (shiftedLaplace1D J x (1 + (q : ℝ))) = -Real.log x * (1 + (q : ℝ)) := by
    have hshift : g ((1 + (q : ℝ)) + 2) = g (1 + (q : ℝ)) + g 2 :=
      hlog_add _ (by linarith) 2 one_lt_two
    have hrat := cauchy_Ioi_apply_rat (h := H) hH_add (by positivity : (0 : ℚ) < 1 + q)
    rw [Rat.cast_add, Rat.cast_one, hH1] at hrat; dsimp [H, g] at hrat hshift ⊢; linarith
  have h1q_gt1 : (1 : ℝ) < 1 + (q : ℝ) := by linarith
  have hRq : laplaceSpaceTransform1D (J (q : ℝ) laplaceConstOne1D) x = 1 / x ^ (1 + (q : ℝ)) := by
    rw [show laplaceSpaceTransform1D (J (q : ℝ) laplaceConstOne1D) x =
        shiftedLaplace1D J x (1 + (q : ℝ)) by dsimp [shiftedLaplace1D]; rw [add_sub_cancel_left],
      ← Real.exp_log (hQ_pos _ h1q_gt1), hlog_1q, exp_neg_log_mul_eq_one_div_rpow hx]
  rw [hΛ_conv (q : ℝ) hqR f, laplaceSpaceTransform1D_conv _ _ hx, hRq, ← LinearMap.comp_apply,
    ← halfLineRLOp_add zero_lt_one hqR,
    laplaceSpaceTransform1D_halfLineRLOp (by positivity) hx, one_div_mul_eq_div]
/-- **1D General Non-Convolution Characterization of the Riemann–Liouville Integral**: if a family
$(J^\alpha)_{\alpha > 0}$ of locally $L^1$-continuous linear operators on `LaplaceSpace1D`
satisfies $J^1 = I^1$, $J^{\alpha + \beta} = J^\alpha \circ J^\beta$, and single-point Laplace
continuity of $\alpha \mapsto \widehat{J^\alpha 1}(x)$, then $J^\alpha = I^\alpha$. -/
theorem halfLine_general_rl_characterization {J : ℝ → LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1D}
    (hcont_L1 : ∀ α > 0, IsLocallyL1Continuous1D (J α)) (hid : J 1 = halfLineRLOp 1)
    (hindex : ∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β))
    (hcont : ∀ x > 0, ∃ α₀ > 0, ContinuousWithinAt
      (fun α ↦ laplaceSpaceTransform1D (J α laplaceConstOne1D) x) (Ioi 0) α₀) :
    ∀ α > 0, J α = halfLineRLOp α := by
  obtain ⟨hΛ_conv, hQ_all⟩ := shifted_kernel_pos_and_log_cauchy hcont_L1 hid hindex; intro α hα
  refine LinearMap.ext fun f ↦ halfLineRLOp_one_injective (eq_of_laplaceSpaceTransform1D_eq ?_)
  intro x hx; obtain ⟨hQ_pos, hlog_add, hlog2⟩ := hQ_all x hx
  obtain ⟨α₀, hα₀, hR_cont⟩ := hcont x hx
  have hQ_cont : ContinuousWithinAt (shiftedLaplace1D J x) (Ioi 1) (α₀ + 1) :=
    ContinuousWithinAt.comp (g := fun γ ↦ laplaceSpaceTransform1D (J γ laplaceConstOne1D) x)
      (f := fun A : ℝ ↦ A - 1) (by rwa [add_sub_cancel_right])
      (continuous_id.sub continuous_const).continuousWithinAt (fun _ hA ↦ sub_pos.mpr hA)
  have hA₀ : 1 < α₀ + 1 := by linarith
  have hlog_cont : ContinuousWithinAt (fun A ↦ Real.log (shiftedLaplace1D J x A))
      (Ioi 1) (α₀ + 1) := ContinuousAt.comp_continuousWithinAt (f := shiftedLaplace1D J x)
      (Real.continuousAt_log (hQ_pos (α₀ + 1) hA₀).ne') hQ_cont
  obtain ⟨c, hc⟩ := exists_eq_mul_of_cauchy_Ioi zero_le_one
    (fun A hA B hB ↦ hlog_add A hA B hB) ⟨α₀ + 1, hA₀, hlog_cont⟩
  have hc_eq : c = -Real.log x := by have h2 := hc 2 one_lt_two; rw [hlog2] at h2; linarith
  have h1α : 1 < 1 + α := by linarith
  have hRα : laplaceSpaceTransform1D (J α laplaceConstOne1D) x = 1 / x ^ (1 + α) := by
    rw [show laplaceSpaceTransform1D (J α laplaceConstOne1D) x = shiftedLaplace1D J x (1 + α) by
        dsimp [shiftedLaplace1D]; rw [add_sub_cancel_left],
      ← Real.exp_log (hQ_pos _ h1α), hc _ h1α, hc_eq, exp_neg_log_mul_eq_one_div_rpow hx]
  rw [hΛ_conv α hα f, laplaceSpaceTransform1D_conv _ _ hx, hRα, ← LinearMap.comp_apply,
    ← halfLineRLOp_add zero_lt_one hα,
    laplaceSpaceTransform1D_halfLineRLOp (by positivity) hx, one_div_mul_eq_div]

/-! ### Joint Hypothesis Non-Vacuity and Piecewise-Gluing Counterexample -/

/-- Joint intended-domain non-vacuity: `(rlKernelElem1D, halfLineRLOp)` satisfies all hypotheses of
both `halfLine_convolution_rl_characterization` and `halfLine_general_rl_characterization`. -/
theorem halfLineRLOp_satisfies_hypotheses :
    (∀ α > 0, halfLineRLOp α = laplaceSpaceConv1D (rlKernelElem1D α)) ∧
    rlKernelElem1D 1 = laplaceConstOne1D ∧
    (∀ α > 0, IsLocallyL1Continuous1D (halfLineRLOp α)) ∧
    halfLineRLOp 1 = halfLineRLOp 1 ∧
    (∀ α > 0, ∀ β > 0, halfLineRLOp (α + β) = (halfLineRLOp α).comp (halfLineRLOp β)) ∧
    (∀ x > 0, ∃ α₀ > 0,
      ContinuousWithinAt (fun α ↦ laplaceSpaceTransform1D (rlKernelElem1D α) x) (Ioi 0) α₀) ∧
    (∀ x > 0, ∃ α₀ > 0, ContinuousWithinAt
      (fun α ↦ laplaceSpaceTransform1D (halfLineRLOp α laplaceConstOne1D) x) (Ioi 0) α₀) := by
  refine ⟨fun _ _ ↦ rfl, rlKernelElem1D_one, fun α _ ↦ isLocallyL1Continuous1D_halfLineRLOp α,
    rfl, fun _ hα _ hβ ↦ halfLineRLOp_add hα hβ, fun x hx ↦ ⟨1, zero_lt_one, ?_⟩,
    fun x hx ↦ ⟨1, zero_lt_one, ?_⟩⟩
  · have hc : ContinuousAt (fun α : ℝ ↦ 1 / x ^ α) 1 :=
      continuousAt_const.div (continuousAt_const.rpow continuousAt_id (Or.inl hx.ne'))
        (Real.rpow_pos_of_pos hx 1).ne'
    exact hc.continuousWithinAt.congr (fun _ hα ↦ laplaceSpaceTransform1D_rlKernelElem1D hα hx)
      (laplaceSpaceTransform1D_rlKernelElem1D zero_lt_one hx)
  · have hc : ContinuousAt (fun α : ℝ ↦ (1 / x) / x ^ α) 1 :=
      continuousAt_const.div (continuousAt_const.rpow continuousAt_id (Or.inl hx.ne'))
        (Real.rpow_pos_of_pos hx 1).ne'
    exact hc.continuousWithinAt.congr
      (fun _ hα ↦ by rw [laplaceSpaceTransform1D_halfLineRLOp hα hx,
        laplaceSpaceTransform1D_laplaceConstOne1D hx])
      (by rw [laplaceSpaceTransform1D_halfLineRLOp zero_lt_one hx,
        laplaceSpaceTransform1D_laplaceConstOne1D hx])
private lemma mkLaplaceSpace1D_add {f g : ℝ → ℝ} (hf : IsLaplaceTransformable1D f)
    (hg : IsLaplaceTransformable1D g) :
    mkLaplaceSpace1D (f + g) (hf.add hg) = mkLaplaceSpace1D f hf + mkLaplaceSpace1D g hg :=
  eq_of_laplaceSpaceTransform1D_eq fun _ hx ↦ by
    rw [laplaceSpaceTransform1D_mkLaplaceSpace1D, laplace1D_add hf hg hx,
      laplaceSpaceTransform1D_add _ _ hx, laplaceSpaceTransform1D_mkLaplaceSpace1D,
      laplaceSpaceTransform1D_mkLaplaceSpace1D]
private lemma mkLaplaceSpace1D_smul (c : ℝ) {f : ℝ → ℝ} (hf : IsLaplaceTransformable1D f) :
    mkLaplaceSpace1D (c • f) (hf.smul c) = c • mkLaplaceSpace1D f hf :=
  eq_of_laplaceSpaceTransform1D_eq fun _ _ ↦ by
    rw [laplaceSpaceTransform1D_mkLaplaceSpace1D, laplace1D_smul,
      laplaceSpaceTransform1D_smul, laplaceSpaceTransform1D_mkLaplaceSpace1D]
private lemma isLaplaceTransformable1D_indicator_measurable {f : ℝ → ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (hf : IsLaplaceTransformable1D f) :
    IsLaplaceTransformable1D (S.indicator f) := fun x hx ↦ by
  refine (hf x hx).norm.mono'
    ((hf.aestronglyMeasurable.indicator hS).mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
  by_cases hs : s ∈ S
  · simp [hs]
  · simp only [hs, not_false_eq_true, indicator_of_notMem, zero_mul, norm_zero, Real.norm_eq_abs]
    positivity
private lemma isLaplaceTransformable1D_rawGluing (T : ℝ) (hT : 0 < T)
    (J : Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)))
    (α : ℝ) (f : LaplaceSpace1D) :
    IsLaplaceTransformable1D ((Ioo 0 T).indicator (J (restrictLaplaceToL1 T hT f) : ℝ → ℝ) +
      (Ioi T).indicator ((halfLineRLOp α f).1 : ℝ → ℝ)) :=
  (isLaplaceTransformable1D_indicator_Ioo (L1.integrable_coeFn _)).add
    (isLaplaceTransformable1D_indicator_measurable measurableSet_Ioi (halfLineRLOp α f).2)
/-- Piecewise-glued linear operator family $G^\alpha : \mathcal{L} \to \mathcal{L}$ agreeing with
$J^\alpha(f|_{(0, T)})$ on $(0, T)$ and with $I^\alpha f$ on $(T, \infty)$. -/
noncomputable def piecewiseGluingOp1D (T : ℝ) (hT : 0 < T)
    (J : ℝ → Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)))
    (α : ℝ) : LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1D where
  toFun f := mkLaplaceSpace1D _ (isLaplaceTransformable1D_rawGluing T hT (J α) α f)
  map_add' f₁ f₂ := by
    rw [← mkLaplaceSpace1D_add]; refine mkLaplaceSpace1D_congr_ae _ _ ?_
    have hLp_add : (J α (restrictLaplaceToL1 T hT (f₁ + f₂)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)]
        (J α (restrictLaplaceToL1 T hT f₁) : ℝ → ℝ) +
          (J α (restrictLaplaceToL1 T hT f₂) : ℝ → ℝ) := by
      rw [map_add, map_add]; exact Lp.coeFn_add _ _
    have hR : ((halfLineRLOp α (f₁ + f₂)).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
        ((halfLineRLOp α f₁).1 : ℝ → ℝ) + ((halfLineRLOp α f₂).1 : ℝ → ℝ) := by
      rw [map_add, Submodule.coe_add]; exact AEEqFun.coeFn_add _ _
    filter_upwards [ae_restrict_of_ae (μ := volume) (s := Ioi 0)
      ((ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp hLp_add), hR] with t htL htR
    dsimp only [Pi.add_apply] at htL htR ⊢
    have p1 : (Ioo 0 T).indicator (J α (restrictLaplaceToL1 T hT (f₁ + f₂)) : ℝ → ℝ) t =
        (Ioo 0 T).indicator (J α (restrictLaplaceToL1 T hT f₁) : ℝ → ℝ) t +
          (Ioo 0 T).indicator (J α (restrictLaplaceToL1 T hT f₂) : ℝ → ℝ) t := by
      by_cases hm : t ∈ Ioo 0 T
      · simp only [hm, indicator_of_mem]; exact htL hm
      · simp [hm]
    have p2 : (Ioi T).indicator ((halfLineRLOp α (f₁ + f₂)).1 : ℝ → ℝ) t =
        (Ioi T).indicator ((halfLineRLOp α f₁).1 : ℝ → ℝ) t +
          (Ioi T).indicator ((halfLineRLOp α f₂).1 : ℝ → ℝ) t := by
      by_cases hm : t ∈ Ioi T
      · rw [indicator_of_mem hm, indicator_of_mem hm, indicator_of_mem hm]; exact htR
      · simp [hm]
    linarith
  map_smul' c f := by
    simp only [RingHom.id_apply, ← mkLaplaceSpace1D_smul]; refine mkLaplaceSpace1D_congr_ae _ _ ?_
    have hLp_sm : (J α (restrictLaplaceToL1 T hT (c • f)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)]
        c • (J α (restrictLaplaceToL1 T hT f) : ℝ → ℝ) := by
      rw [map_smul, map_smul]; exact Lp.coeFn_smul c _
    have hR : ((halfLineRLOp α (c • f)).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
        c • ((halfLineRLOp α f).1 : ℝ → ℝ) := by
      rw [map_smul, Submodule.coe_smul]; exact AEEqFun.coeFn_smul c _
    filter_upwards [ae_restrict_of_ae (μ := volume) (s := Ioi 0)
      ((ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp hLp_sm), hR] with t htL htR
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at htL htR ⊢
    have p1 : (Ioo 0 T).indicator (J α (restrictLaplaceToL1 T hT (c • f)) : ℝ → ℝ) t =
        c * (Ioo 0 T).indicator (J α (restrictLaplaceToL1 T hT f) : ℝ → ℝ) t := by
      by_cases hm : t ∈ Ioo 0 T
      · simp only [hm, indicator_of_mem]; exact htL hm
      · simp [hm]
    have p2 : (Ioi T).indicator ((halfLineRLOp α (c • f)).1 : ℝ → ℝ) t =
        c * (Ioi T).indicator ((halfLineRLOp α f).1 : ℝ → ℝ) t := by
      by_cases hm : t ∈ Ioi T
      · rw [indicator_of_mem hm, indicator_of_mem hm]; exact htR
      · simp [hm]
    linarith
/-- On $(0, T)$, `piecewiseGluingOp1D T hT J α f` agrees a.e. with $J^\alpha(f|_{(0, T)})$. -/
theorem coeFn_piecewiseGluingOp1D_Ioo (T : ℝ) (hT : 0 < T)
    (J : ℝ → Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)))
    (α : ℝ) (f : LaplaceSpace1D) :
    ((piecewiseGluingOp1D T hT J α f).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)]
      (J α (restrictLaplaceToL1 T hT f) : ℝ → ℝ) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae_restrict_of_subset
    Ioo_subset_Ioi_self (coeFn_mkLaplaceSpace1D _
      (isLaplaceTransformable1D_rawGluing T hT (J α) α f))] with t ht h1
  change ((mkLaplaceSpace1D _ (isLaplaceTransformable1D_rawGluing T hT (J α) α f)).1 : ℝ → ℝ) t = _
  rw [h1, Pi.add_apply, indicator_of_mem ht,
    indicator_of_notMem (show t ∉ Ioi T from not_lt.mpr ht.2.le), add_zero]
/-- On $(T, \infty)$, `piecewiseGluingOp1D T hT J α f` agrees a.e. with `halfLineRLOp α f`. -/
theorem coeFn_piecewiseGluingOp1D_Ioi (T : ℝ) (hT : 0 < T)
    (J : ℝ → Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)))
    (α : ℝ) (f : LaplaceSpace1D) :
    ((piecewiseGluingOp1D T hT J α f).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioi T)]
      ((halfLineRLOp α f).1 : ℝ → ℝ) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae_restrict_of_subset
    (Ioi_subset_Ioi hT.le) (coeFn_mkLaplaceSpace1D _
      (isLaplaceTransformable1D_rawGluing T hT (J α) α f))] with t ht h1
  change ((mkLaplaceSpace1D _ (isLaplaceTransformable1D_rawGluing T hT (J α) α f)).1 : ℝ → ℝ) t = _
  rw [h1, Pi.add_apply, indicator_of_notMem (show t ∉ Ioo 0 T from fun h ↦ not_lt.mpr ht.le h.2),
    indicator_of_mem ht, zero_add]

/-- **Piecewise-Gluing Index-Law Counterexample**: there exists $(J^\alpha)_{\alpha > 0}$ on
$L^1(0, 1)$ satisfying $J^1 = I^1$ and $J^{\alpha + \beta} = J^\alpha \circ J^\beta$, such that
$G^\alpha$ on `LaplaceSpace1D` is locally $L^1$-continuous and $G^1 = I^1$, yet
$G^{\pi + \pi} 1 \ne G^\pi (G^\pi 1)$. This explains why naive piecewise extension fails the
index law and motivates `v2`'s Lemma 4.6 extension $G^\alpha = c_\alpha
I^\alpha$. -/
theorem piecewiseGluing_not_index_law :
    ∃ J : ℝ → Lp ℝ 1 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ]
        Lp ℝ 1 (volume.restrict (Ioo (0 : ℝ) 1)),
      let G := piecewiseGluingOp1D 1 zero_lt_one J
      J 1 = unitalRLOp1D 0 1 zero_lt_one 1 ∧
      (∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β)) ∧
      (∀ α > 0, IsLocallyL1Continuous1D (G α)) ∧ G 1 = halfLineRLOp 1 ∧
      G (Real.pi + Real.pi) laplaceConstOne1D ≠ G Real.pi (G Real.pi laplaceConstOne1D) := by
  obtain ⟨φ, hφ_rat, hφ_pi, _, _⟩ := exists_hamel_rat_hom_pi
  let c : ℝ → ℝ := fun α ↦ (2 : ℝ) ^ (φ α : ℝ)
  let J : ℝ → Lp ℝ 1 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 1 (volume.restrict (Ioo (0 : ℝ) 1)) := fun α ↦ c α • unitalRLOp1D 0 1 zero_lt_one α
  let G := piecewiseGluingOp1D 1 zero_lt_one J
  have hc1 : c 1 = 1 := by dsimp [c]; rw [show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num, hφ_rat 1]; simp
  have hJ1 : J 1 = unitalRLOp1D 0 1 zero_lt_one 1 := by dsimp [J]; rw [hc1, one_smul]
  have hJ_add : ∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β) := fun α hα β hβ ↦
    ContinuousLinearMap.ext fun g ↦ by
      change (c (α + β) • unitalRLOp1D 0 1 zero_lt_one (α + β)) g =
        (c α • unitalRLOp1D 0 1 zero_lt_one α) ((c β • unitalRLOp1D 0 1 zero_lt_one β) g)
      rw [smul_apply, smul_apply, smul_apply, map_smul, smul_smul,
        unitalRLOp1D_add zero_lt_one hα.le hβ.le]
      dsimp only [c, ContinuousLinearMap.comp_apply]
      rw [map_add, Rat.cast_add, Real.rpow_add zero_lt_two]
  have hG_Ioo : ∀ {α : ℝ}, 0 < α → ∀ f : LaplaceSpace1D,
      ((G α f).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun t ↦ c α * ((halfLineRLOp α f).1 : ℝ → ℝ) t := fun {α} hα f ↦ by
    let f₁ := restrictLaplaceToL1 1 zero_lt_one f
    have h_ind : (Ioo (0 : ℝ) 1).indicator (f₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
        (Ioo (0 : ℝ) 1).indicator (f.1 : ℝ → ℝ) := by
      have hae := (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp
        (coeFn_restrictLaplaceToL1 1 zero_lt_one f)
      filter_upwards [ae_restrict_of_ae (μ := volume) (s := Ioi 0) hae] with s hs
      by_cases hm : s ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem hm, indicator_of_mem hm]; exact hs hm
      · simp [hm]
    have hrl_eq : EqOn (riemannLiouvilleIntegral α 0 (f₁ : ℝ → ℝ))
        (riemannLiouvilleIntegral α 0 (f.1 : ℝ → ℝ)) (Ioo (0 : ℝ) 1) := fun t ht ↦ by
      have hconv := halfLineConv_congr_ae_pointwise (EventuallyEq.refl _ (rlKernel1D α)) h_ind t
      have hl : ∀ g : ℝ → ℝ, riemannLiouvilleIntegral α 0 g t =
          halfLineConv (rlKernel1D α) ((Ioo (0 : ℝ) 1).indicator g) t := fun g ↦ by
        rw [riemannLiouvilleIntegral_def, halfLineConv_apply]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        rw [indicator_of_mem (show s ∈ Ioo (0 : ℝ) 1 from ⟨hs.1, hs.2.trans ht.2⟩)]
        simp [rlKernel1D, smul_eq_mul]
      rw [hl (f₁ : ℝ → ℝ), hl (f.1 : ℝ → ℝ), hconv]
    filter_upwards [coeFn_piecewiseGluingOp1D_Ioo 1 zero_lt_one J α f,
      Lp.coeFn_smul (c α) (unitalRLOp1D 0 1 zero_lt_one α f₁),
      coeFn_unitalRLOp1D_of_pos zero_lt_one hα f₁, ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self (coeFn_halfLineRLOp_of_pos hα f)]
      with t h1 h2 h3 ht h4
    rw [h1, show J α f₁ = c α • unitalRLOp1D 0 1 zero_lt_one α f₁ from rfl, h2,
      Pi.smul_apply, smul_eq_mul, h3, hrl_eq ht, h4]
  have hae_split : ∀ {u v : ℝ → ℝ}, u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v →
      u =ᵐ[volume.restrict (Ioi (1 : ℝ))] v → u =ᵐ[volume.restrict (Ioi (0 : ℝ))] v :=
    fun h1 h2 ↦ by
      rw [EventuallyEq, ae_restrict_iff' (μ := volume) measurableSet_Ioi]
      filter_upwards [(ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp h1,
        (ae_restrict_iff' (μ := volume) measurableSet_Ioi).mp h2,
        (ae_iff.mpr (by simp) : ∀ᵐ t : ℝ ∂volume, t ≠ 1)] with t ht1 ht2 hne ht0
      rcases lt_trichotomy t 1 with hlt | rfl | hgt
      · exact ht1 ⟨ht0, hlt⟩
      · exact (hne rfl).elim
      · exact ht2 hgt
  have hG1 : G 1 = halfLineRLOp 1 := LinearMap.ext fun f ↦ laplaceSpace1D_ext_iff.mpr <|
    hae_split ((hG_Ioo zero_lt_one f).trans
      (Eventually.of_forall fun _ ↦ by dsimp; rw [hc1, one_mul]))
      (coeFn_piecewiseGluingOp1D_Ioi 1 zero_lt_one J 1 f)
  have hG_cont : ∀ α > 0, IsLocallyL1Continuous1D (G α) := fun α hα ↦ by
    rw [isLocallyL1Continuous1D_iff_exists_bound]; intro S hS
    obtain ⟨C, hC, hRL_bd⟩ := (isLocallyL1Continuous1D_iff_exists_bound (halfLineRLOp α)).mp
      (isLocallyL1Continuous1D_halfLineRLOp α) S hS
    let K_c := max (|c α|) 1; have hKc_nn : 0 ≤ K_c := le_max_of_le_right zero_le_one
    refine ⟨K_c * C, mul_nonneg hKc_nn hC, fun f ↦ ?_⟩
    have h_ae_le : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        |((G α f).1 : ℝ → ℝ) t| ≤ K_c * |((halfLineRLOp α f).1 : ℝ → ℝ) t| := by
      rw [ae_restrict_iff' (μ := volume) measurableSet_Ioi]
      filter_upwards [(ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp (hG_Ioo hα f),
        (ae_restrict_iff' (μ := volume) measurableSet_Ioi).mp
          (coeFn_piecewiseGluingOp1D_Ioi 1 zero_lt_one J α f),
        (ae_iff.mpr (by simp) : ∀ᵐ t : ℝ ∂volume, t ≠ 1)] with t ht1 ht2 hne ht0
      rcases lt_trichotomy t 1 with hlt | rfl | hgt
      · rw [ht1 ⟨ht0, hlt⟩, abs_mul]
        exact mul_le_mul_of_nonneg_right (le_max_left |c α| 1) (abs_nonneg _)
      · exact (hne rfl).elim
      · rw [ht2 hgt]; exact le_mul_of_one_le_left (abs_nonneg _) (le_max_right |c α| 1)
    have hGf_int : Integrable (fun t ↦ |((G α f).1 : ℝ → ℝ) t|) (volume.restrict (Ioo 0 S)) :=
      IntegrableOn.congr_fun ((G α f).2.integrableOn_Ioo hS).norm (fun _ _ ↦ Real.norm_eq_abs _)
        measurableSet_Ioo
    have hRLf_int : Integrable (fun t ↦ |((halfLineRLOp α f).1 : ℝ → ℝ) t|)
        (volume.restrict (Ioo 0 S)) :=
      IntegrableOn.congr_fun ((halfLineRLOp α f).2.integrableOn_Ioo hS).norm
        (fun _ _ ↦ Real.norm_eq_abs _) measurableSet_Ioo
    calc laplaceL1Seminorm1D S (G α f)
        ≤ ∫ t in Ioo 0 S, K_c * |((halfLineRLOp α f).1 : ℝ → ℝ) t| :=
          integral_mono_ae hGf_int (hRLf_int.const_mul K_c)
            (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self h_ae_le)
      _ = K_c * laplaceL1Seminorm1D S (halfLineRLOp α f) := integral_const_mul K_c _
      _ ≤ K_c * (C * laplaceL1Seminorm1D S f) := mul_le_mul_of_nonneg_left (hRL_bd f) hKc_nn
      _ = (K_c * C) * laplaceL1Seminorm1D S f := (mul_assoc _ _ _).symm
  refine ⟨J, hJ1, hJ_add, hG_cont, hG1, fun h_eq ↦ ?_⟩
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hc_pi : c Real.pi = 2 := by dsimp [c]; rw [hφ_pi, Rat.cast_one, Real.rpow_one]
  let u_pi := halfLineRLOp Real.pi laplaceConstOne1D
  have hu_ae : (u_pi.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun s ↦ s ^ Real.pi / Real.Gamma (Real.pi + 1) := by
    filter_upwards [coeFn_laplaceSpaceConv1D (rlKernelElem1D Real.pi) laplaceConstOne1D,
      ae_restrict_mem measurableSet_Ioi] with s hs hs_pos
    have hconv : halfLineConv ((rlKernelElem1D Real.pi).1 : ℝ → ℝ)
        (laplaceConstOne1D.1 : ℝ → ℝ) s = halfLineConv (rlKernel1D Real.pi) (fun _ ↦ (1 : ℝ)) s :=
      halfLineConv_congr_ae_pointwise (coeFn_rlKernelElem1D_of_pos hpi_pos)
        (coeFn_mkLaplaceSpace1D (fun _ ↦ 1) (isLaplaceTransformable1D_const 1)) s
    have hrl : halfLineConv (rlKernel1D Real.pi) (fun _ ↦ (1 : ℝ)) s =
        riemannLiouvilleIntegral Real.pi 0 (fun _ ↦ (1 : ℝ)) s :=
      setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp [rlKernel1D]
    change ((laplaceSpaceConv1D (rlKernelElem1D Real.pi) laplaceConstOne1D).1 : ℝ → ℝ) s = _
    rw [hs, hconv, hrl, riemannLiouvilleIntegral_const hpi_pos (mem_Ioi.mp hs_pos).le (1 : ℝ),
      smul_eq_mul, mul_one, sub_zero]
  let g_ind : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator (fun s ↦ s ^ Real.pi / Real.Gamma (Real.pi + 1))
  have hg_int : IntegrableOn (fun s : ℝ ↦ s ^ Real.pi / Real.Gamma (Real.pi + 1)) (Ioo 0 1) :=
    ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hpi_pos.le).div_const _).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  let v := mkLaplaceSpace1D g_ind (isLaplaceTransformable1D_indicator_Ioo hg_int)
  have hv_ae : (v.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] g_ind := coeFn_mkLaplaceSpace1D _ _
  have hw_eq : G Real.pi laplaceConstOne1D = u_pi + v := by
    rw [laplaceSpace1D_ext_iff, Submodule.coe_add]
    have h1 : ((G Real.pi laplaceConstOne1D).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        ((u_pi.1 + v.1 : ℝ →ₘ[_] ℝ) : ℝ → ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hG_Ioo hpi_pos laplaceConstOne1D,
        ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self (AEEqFun.coeFn_add u_pi.1 v.1),
        ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hu_ae,
        ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hv_ae] with t ht ht1 hadd hu hv
      rw [ht1, hc_pi, hadd, Pi.add_apply, show (v.1 : ℝ → ℝ) t = _ from hv]
      dsimp only [g_ind]; rw [indicator_of_mem ht, ← show (u_pi.1 : ℝ → ℝ) t = _ from hu, two_mul]
    have h2 : ((G Real.pi laplaceConstOne1D).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioi (1 : ℝ))]
        ((u_pi.1 + v.1 : ℝ →ₘ[_] ℝ) : ℝ → ℝ) := by
      have hsub_set : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        coeFn_piecewiseGluingOp1D_Ioi 1 zero_lt_one J Real.pi laplaceConstOne1D,
        ae_restrict_of_ae_restrict_of_subset hsub_set (AEEqFun.coeFn_add u_pi.1 v.1),
        ae_restrict_of_ae_restrict_of_subset hsub_set hv_ae] with t ht ht1 hadd hv
      rw [ht1, hadd, Pi.add_apply, show (v.1 : ℝ → ℝ) t = _ from hv]; dsimp only [g_ind]
      rw [indicator_of_notMem (show t ∉ Ioo (0 : ℝ) 1 from fun h ↦ not_lt.mpr ht.le h.2), add_zero]
    exact hae_split h1 h2
  have hdiff_zero_Ioi1 : ((halfLineRLOp Real.pi v).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioi (1 : ℝ))]
      (fun _ ↦ (0 : ℝ)) := by
    have hsub : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
    have hlhs := coeFn_piecewiseGluingOp1D_Ioi 1 zero_lt_one J (Real.pi + Real.pi) laplaceConstOne1D
    have hrhs := coeFn_piecewiseGluingOp1D_Ioi 1 zero_lt_one J Real.pi (G Real.pi laplaceConstOne1D)
    have heq_ae : ((G (Real.pi + Real.pi) laplaceConstOne1D).1 : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioi (1 : ℝ))] ((G Real.pi (G Real.pi laplaceConstOne1D)).1 : ℝ → ℝ) :=
      by rw [h_eq]
    have hsum_eq : halfLineRLOp Real.pi (G Real.pi laplaceConstOne1D) =
        halfLineRLOp (Real.pi + Real.pi) laplaceConstOne1D + halfLineRLOp Real.pi v := by
      rw [hw_eq, map_add, halfLineRLOp_add hpi_pos hpi_pos, LinearMap.comp_apply]
    filter_upwards [hlhs, hrhs, heq_ae, ae_restrict_of_ae_restrict_of_subset hsub
      (AEEqFun.coeFn_add (halfLineRLOp (Real.pi + Real.pi) laplaceConstOne1D).1
        (halfLineRLOp Real.pi v).1)] with t h1 h2 h3 hadd
    have h4 : ((halfLineRLOp Real.pi (G Real.pi laplaceConstOne1D)).1 : ℝ → ℝ) t =
        ((halfLineRLOp (Real.pi + Real.pi) laplaceConstOne1D).1 : ℝ → ℝ) t +
          ((halfLineRLOp Real.pi v).1 : ℝ → ℝ) t := by rw [hsum_eq, Submodule.coe_add]; exact hadd
    change ((halfLineRLOp Real.pi v).1 : ℝ → ℝ) t = 0; linarith
  have hsub_32 : Ioo (3 / 2 : ℝ) 2 ⊆ Ioi (1 : ℝ) := fun _ ht ↦ lt_trans (by norm_num) ht.1
  have hIpi_v_eq : ∀ᵐ t ∂volume.restrict (Ioo (3 / 2 : ℝ) 2),
      ((halfLineRLOp Real.pi v).1 : ℝ → ℝ) t = halfLineConv (rlKernel1D Real.pi) g_ind t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ lt_trans (by norm_num) ht.1)
      (coeFn_laplaceSpaceConv1D (rlKernelElem1D Real.pi) v)] with t ht
    rw [halfLineRLOp_def, ht,
      halfLineConv_congr_ae_pointwise (coeFn_rlKernelElem1D_of_pos hpi_pos) hv_ae t]
  have hzero_sub := ae_restrict_of_ae_restrict_of_subset hsub_32 hdiff_zero_Ioi1
  have hneBot : (ae (volume.restrict (Ioo (3 / 2 : ℝ) 2))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]; norm_num
  obtain ⟨t₀, ⟨ht₀_mem, ht₀_eq⟩, ht₀_zero⟩ :=
    (((ae_restrict_mem measurableSet_Ioo).and hIpi_v_eq).and hzero_sub).exists
  have hpos_t₀ : 0 < halfLineConv (rlKernel1D Real.pi) g_ind t₀ := by
    have hG1 : 0 < Real.Gamma Real.pi := Real.Gamma_pos_of_pos hpi_pos
    have hG2 : 0 < Real.Gamma (Real.pi + 1) := Real.Gamma_pos_of_pos (by linarith)
    let c₀ : ℝ := ((1 / 2 : ℝ) ^ (Real.pi - 1) / Real.Gamma Real.pi) *
      ((1 / 2 : ℝ) ^ Real.pi / Real.Gamma (Real.pi + 1))
    have hc₀_pos : 0 < c₀ := by positivity
    have hsub_s : Ioo (1 / 2 : ℝ) 1 ⊆ Ioo 0 t₀ := fun s hs ↦
      ⟨lt_trans (by norm_num) hs.1, lt_trans hs.2 (lt_trans (by norm_num) ht₀_mem.1)⟩
    have hint_t₀ : IntegrableOn (fun s ↦ rlKernel1D Real.pi (t₀ - s) * g_ind s) (Ioo 0 t₀) := by
      have hcont_k : ContinuousOn (fun s ↦ rlKernel1D Real.pi (t₀ - s)) (Icc 0 1) :=
        (((continuousOn_const (s := Icc 0 1)).sub continuousOn_id).rpow_const fun s hs ↦
          Or.inl (by change t₀ - s ≠ 0; linarith [hs.2, ht₀_mem.1])).div_const _
      have hind_int : Integrable ((Ioo (0 : ℝ) 1).indicator fun s ↦
          rlKernel1D Real.pi (t₀ - s) * (s ^ Real.pi / Real.Gamma (Real.pi + 1))) volume :=
        (integrable_indicator_iff measurableSet_Ioo).mpr ((hcont_k.mul
          ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hpi_pos.le).div_const _)).integrableOn_Icc
          |>.mono_set Ioo_subset_Icc_self)
      refine hind_int.integrableOn.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
      by_cases hm : s ∈ Ioo (0 : ℝ) 1 <;> simp [g_ind, hm]
    have hle1 : (1 / 2) * c₀ ≤ ∫ s in Ioo (1 / 2 : ℝ) 1, rlKernel1D Real.pi (t₀ - s) * g_ind s := by
      rw [← show (∫ _ in Ioo (1 / 2 : ℝ) 1, c₀) = (1 / 2) * c₀ by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo]; norm_num]
      refine setIntegral_mono_on (integrableOn_const (by simp)) (hint_t₀.mono_set hsub_s)
        measurableSet_Ioo fun s hs ↦ ?_
      simp only [g_ind, indicator_of_mem (show s ∈ Ioo (0 : ℝ) 1 from
        ⟨lt_trans (by norm_num) hs.1, hs.2⟩), rlKernel1D, c₀]
      exact mul_le_mul
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by norm_num)
          (by linarith [hs.2, ht₀_mem.1]) (by linarith [Real.two_le_pi])) hG1.le)
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by norm_num) hs.1.le hpi_pos.le) hG2.le)
        (by positivity) (div_nonneg (Real.rpow_nonneg (by linarith [hs.2, ht₀_mem.1]) _) hG1.le)
    have hle2 : (∫ s in Ioo (1 / 2 : ℝ) 1, rlKernel1D Real.pi (t₀ - s) * g_ind s) ≤
        halfLineConv (rlKernel1D Real.pi) g_ind t₀ := by
      rw [halfLineConv_apply]
      refine setIntegral_mono_set hint_t₀ (Eventually.of_forall fun s ↦ ?_)
        (Eventually.of_forall hsub_s)
      by_cases hm : s ∈ Ioo (0 : ℝ) 1
      · simp only [g_ind, indicator_of_mem hm, rlKernel1D]
        exact mul_nonneg (div_nonneg (Real.rpow_nonneg (by linarith [hm.2, ht₀_mem.1]) _) hG1.le)
          (div_nonneg (Real.rpow_nonneg hm.1.le _) hG2.le)
      · simp [g_ind, hm]
    linarith
  change ((halfLineRLOp Real.pi v).1 : ℝ → ℝ) t₀ = 0 at ht₀_zero; linarith

end Papers.arxiv_2604_00714
