module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Luiz de Oliveira Madeira, Marcel
   Ortgiese, Sarah Penington, "Can deleterious mutations surf deterministic population waves?",
   arXiv:2607.12864, https://arxiv.org/abs/2607.12864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2607_12864.SolutionDefs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.BoundedContinuous
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Gradient
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.HeatEquation
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Holder
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Spatial Muller's Ratchet: Parabolic Schauder Regularity and Classical PDE Bridge

One-dimensional parabolic Schauder regularity and classical PDE bridge for the speed-$m$ heat
semigroup and Duhamel variation-of-constants representation (`arXiv:2607.12864`), proved under
standard Lean axioms via the Euclidean heat-kernel and Duhamel-potential theory in `TauCeti`.

## Main declarations

* `IsContDiffTimeOneSpaceTwo.add`, `IsContDiffTimeOneSpaceTwo.const_mul`: linear closure of
  $\mathscr{C}^{1,2}((0, \infty) \times \mathbb{R}; \mathbb{R})$.
* `isContDiffTimeOneSpaceTwo_heatSemigroupReal`: $\mathscr{C}^{1,2}$ regularity and homogeneous
  speed-$m$ heat equation $\partial_t w = \frac{m}{2} \partial_{xx} w$ for $P_t f$ with bounded
  continuous initial data $f$.
* `isContDiffTimeOneSpaceTwo_and_pde_of_duhamel_holder`: parabolic Schauder $\mathscr{C}^{1,2}$
  regularity and pointwise classical PDE $\partial_t u = \frac{m}{2} \partial_{xx} u + g$ on
  $(0, \infty) \times \mathbb{R}$ from the speed-$m$ Duhamel representation with locally parabolic
  Hölder forcing $g$.

## Source correspondence

* `main.tex` (`arXiv:2607.12864`):
  * Proof of `\label{Paper02_smoothness_mild_solution}` (lines 863–889, assertions (iv)–(v)):
    `isContDiffTimeOneSpaceTwo_and_pde_of_duhamel_holder`.
  * Proof of `\label{Paper02_basic_properties_linear_parabolic_pdes_tracer}` (lines 1948–1971,
    assertion (iv)): `isContDiffTimeOneSpaceTwo_and_pde_of_duhamel_holder`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_12864

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set
open scoped BoundedContinuousFunction Convolution ContDiff NNReal Topology

/-! ### 1. Linear Closure of $\mathscr{C}^{1,2}$ and One-Dimensional Calculus Bridges -/

/-- Sum of two functions in $\mathscr{C}^{1,2}((0, \infty) \times \mathbb{R}; \mathbb{R})$. -/
theorem IsContDiffTimeOneSpaceTwo.add {u v : ℝ → ℝ → ℝ}
    (hu : IsContDiffTimeOneSpaceTwo u) (hv : IsContDiffTimeOneSpaceTwo v) :
    IsContDiffTimeOneSpaceTwo (fun t x ↦ u t x + v t x) where
  continuousOn := hu.continuousOn.add hv.continuousOn
  differentiableAt_time t ht x :=
    (hu.differentiableAt_time t ht x).add (hv.differentiableAt_time t ht x)
  continuousOn_deriv_time :=
    (hu.continuousOn_deriv_time.add hv.continuousOn_deriv_time).congr fun p hp ↦
      deriv_add (hu.differentiableAt_time p.1 hp.1 p.2) (hv.differentiableAt_time p.1 hp.1 p.2)
  contDiff_space t ht := (hu.contDiff_space t ht).add (hv.contDiff_space t ht)
  continuousOn_deriv_space :=
    (hu.continuousOn_deriv_space.add hv.continuousOn_deriv_space).congr fun p hp ↦
      deriv_add ((hu.contDiff_space p.1 hp.1).differentiable (by norm_num) p.2)
        ((hv.contDiff_space p.1 hp.1).differentiable (by norm_num) p.2)
  continuousOn_deriv2_space :=
    (hu.continuousOn_deriv2_space.add hv.continuousOn_deriv2_space).congr fun p hp ↦ by
      have hderiv : deriv (fun x ↦ u p.1 x + v p.1 x) = deriv (u p.1) + deriv (v p.1) := by
        ext y
        exact deriv_add ((hu.contDiff_space p.1 hp.1).differentiable (by norm_num) y)
          ((hv.contDiff_space p.1 hp.1).differentiable (by norm_num) y)
      rw [hderiv]
      have hu1 : Differentiable ℝ (deriv (u p.1)) := by
        simpa [iteratedDeriv_one] using
          (hu.contDiff_space p.1 hp.1).differentiable_iteratedDeriv' 1
      have hv1 : Differentiable ℝ (deriv (v p.1)) := by
        simpa [iteratedDeriv_one] using
          (hv.contDiff_space p.1 hp.1).differentiable_iteratedDeriv' 1
      exact deriv_add (hu1 p.2) (hv1 p.2)

/-- Scalar multiple of a function in $\mathscr{C}^{1,2}((0, \infty) \times \mathbb{R};
\mathbb{R})$. -/
theorem IsContDiffTimeOneSpaceTwo.const_mul {u : ℝ → ℝ → ℝ}
    (hu : IsContDiffTimeOneSpaceTwo u) (c : ℝ) :
    IsContDiffTimeOneSpaceTwo (fun t x ↦ c * u t x) where
  continuousOn := continuousOn_const.mul hu.continuousOn
  differentiableAt_time t ht x := (hu.differentiableAt_time t ht x).const_mul c
  continuousOn_deriv_time :=
    (continuousOn_const.mul hu.continuousOn_deriv_time).congr fun p hp ↦
      deriv_const_mul c (hu.differentiableAt_time p.1 hp.1 p.2)
  contDiff_space t ht := contDiff_const.mul (hu.contDiff_space t ht)
  continuousOn_deriv_space :=
    (continuousOn_const.mul hu.continuousOn_deriv_space).congr fun p hp ↦
      deriv_const_mul c ((hu.contDiff_space p.1 hp.1).differentiable (by norm_num) p.2)
  continuousOn_deriv2_space :=
    (continuousOn_const.mul hu.continuousOn_deriv2_space).congr fun p hp ↦ by
      have hderiv : deriv (fun x ↦ c * u p.1 x) = fun x ↦ c * deriv (u p.1) x := by
        ext y
        exact deriv_const_mul c ((hu.contDiff_space p.1 hp.1).differentiable (by norm_num) y)
      rw [hderiv]
      have hu1 : Differentiable ℝ (deriv (u p.1)) := by
        simpa [iteratedDeriv_one] using
          (hu.contDiff_space p.1 hp.1).differentiable_iteratedDeriv' 1
      exact deriv_const_mul c (hu1 p.2)

private lemma deriv_eq_fderiv_one (φ : ℝ → ℝ) (x : ℝ) :
    deriv φ x = fderiv ℝ φ x 1 := by
  simp [← toSpanSingleton_deriv]

private lemma deriv_deriv_eq_iteratedFDeriv_two (φ : ℝ → ℝ) (x : ℝ) :
    deriv (deriv φ) x = (iteratedFDeriv ℝ 2 φ x : (Fin 2 → ℝ) → ℝ) (fun _ ↦ 1) := by
  have h2 : deriv (deriv φ) = iteratedDeriv 2 φ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2, iteratedDeriv_eq_iteratedFDeriv]

private lemma laplacian_real_eq_deriv_deriv (φ : ℝ → ℝ) (x : ℝ) :
    Δ φ x = deriv (deriv φ) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]

private lemma heatSemigroupReal_eq_heatKernel_convolution {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (h : ℝ → ℝ) (x : ℝ) :
    heatSemigroupReal m r h x = (TauCeti.heatKernel (m * r / 2) ⋆ h) x := by
  rw [heatSemigroupReal_of_pos hr, MeasureTheory.convolution_lsmul_swap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [gaussianKernel_eq_heatKernel hm hr (x - y), smul_eq_mul]

/-! ### 2. Homogeneous Speed-$m$ Semigroup Regularity -/

/-- Local $\mathscr{C}^{1,2}$ regularity and homogeneous PDE on $(a, \infty) \times \mathbb{R}$ for
`w(t, x) = heatSemigroupReal m (t - δ) h x` whenever $a > \delta$ and $h$ is bounded and
continuous. -/
private theorem local_regularity_homogeneous {m δ a M₀ : ℝ} (hm : 0 < m) (hδa : δ < a)
    {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_bdd : ∀ x : ℝ, |h x| ≤ M₀) :
    let w : ℝ → ℝ → ℝ := fun t x ↦ heatSemigroupReal m (t - δ) h x
    ContinuousOn (Function.uncurry w) (Ioi a ×ˢ univ) ∧
      (∀ t > a, ContDiff ℝ 2 (w t)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (w p.1) p.2) (Ioi a ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (w p.1)) p.2) (Ioi a ×ˢ univ) ∧
      ∀ t > a, ∀ x : ℝ,
        HasDerivAt (fun s ↦ w s x) ((m / 2) * deriv (deriv (w t)) x) t := by
  intro w
  let r₀ : ℝ := m * (a - δ) / 2
  have hr₀ : 0 < r₀ := by
    have : 0 < a - δ := sub_pos.mpr hδa
    positivity
  have hh_norm : ∀ x : ℝ, ‖h x‖ ≤ M₀ := fun x ↦ by
    rw [Real.norm_eq_abs]
    exact hh_bdd x
  let hBCF : ℝ →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup h hh_cont M₀ hh_norm
  have hhBCF_eq : (hBCF : ℝ → ℝ) = h := rfl
  let φBCF : ℝ →ᵇ ℝ := TauCeti.heatCauchyPotentialBCF r₀ hBCF
  let φ : ℝ → ℝ := φBCF
  have hφ_conv : φ = TauCeti.heatKernel r₀ ⋆ h := by
    ext x
    have hc := congrFun (TauCeti.coe_heatCauchyPotentialBCF_of_pos hr₀ hBCF) x
    simpa [φ, φBCF, hhBCF_eq] using hc
  have hφ_cd_infty : ContDiff ℝ ∞ φ := by
    rw [hφ_conv]
    exact TauCeti.contDiff_heatKernel_convolution hr₀ (Filter.Eventually.of_forall hh_norm)
  have hφ_cd2 : ContDiff ℝ 2 φ := hφ_cd_infty.of_le (by simp)
  have hφ_cd1 : ContDiff ℝ 1 φ := hφ_cd2.of_le one_le_two
  have hB₀ : ∀ y : ℝ, ‖φ y‖ ≤ M₀ := fun y ↦ by
    rw [hφ_conv]
    exact TauCeti.norm_heatKernel_convolution_le hr₀ (Filter.Eventually.of_forall hh_norm) y
  let B₁ : ℝ := (∫ z : ℝ, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel r₀ : ℝ → ℝ) z‖) * M₀
  have hB₁ : ∀ y : ℝ, ‖fderiv ℝ φ y‖ ≤ B₁ := fun y ↦ by
    rw [← norm_iteratedFDeriv_one φ, hφ_conv]
    exact TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hr₀
      (Filter.Eventually.of_forall hh_norm) 1 y
  let B₂ : ℝ := (∫ z : ℝ, ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel r₀ : ℝ → ℝ) z‖) * M₀
  have hB₂ : ∀ y : ℝ, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ B₂ := fun y ↦ by
    rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
      LinearIsometryEquiv.norm_map, hφ_conv]
    exact TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hr₀
      (Filter.Eventually.of_forall hh_norm) 2 y
  have hBΔ : ∀ y : ℝ, ‖Δ φ y‖ ≤ (Module.finrank ℝ ℝ : ℝ) * B₂ := fun y ↦
    (TauCeti.norm_laplacian_le φ y).trans
      (mul_le_mul_of_nonneg_left (hB₂ y) (Nat.cast_nonneg _))
  let σ : ℝ → ℝ := fun t ↦ m * (t - a) / 2
  have hσ_cont : Continuous σ := by fun_prop
  have hw_eq_fun : ∀ {t : ℝ}, a < t → w t = TauCeti.heatCauchyPotential φ (σ t) := by
    intro t ht
    ext x
    have htδ : 0 < t - δ := by linarith
    have hσ_pos : 0 < σ t := by
      have : 0 < t - a := sub_pos.mpr ht
      dsimp [σ]
      positivity
    have hsplit : m * (t - δ) / 2 = σ t + r₀ := by
      dsimp [σ, r₀]
      ring
    calc
      w t x = (TauCeti.heatKernel (m * (t - δ) / 2) ⋆ h) x :=
        heatSemigroupReal_eq_heatKernel_convolution hm htδ h x
      _ = TauCeti.heatCauchyPotentialBCF (σ t + r₀) hBCF x := by
        rw [hsplit]
        exact (congrFun
          (TauCeti.coe_heatCauchyPotentialBCF_of_pos (add_pos hσ_pos hr₀) hBCF) x).symm
      _ = TauCeti.heatCauchyPotentialBCF (σ t) (TauCeti.heatCauchyPotentialBCF r₀ hBCF) x := by
        rw [TauCeti.heatCauchyPotentialBCF_add hσ_pos.le hr₀.le]
        rfl
      _ = TauCeti.heatCauchyPotential φ (σ t) x :=
        TauCeti.heatCauchyPotentialBCF_apply (σ t) φBCF x
  have h_val_cont : ContinuousOn (Function.uncurry w) (Ioi a ×ˢ univ) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ TauCeti.heatCauchyPotential φ (σ p.1) p.2) :=
      (TauCeti.continuous_heatCauchyPotential hφ_cd2.continuous hB₀).comp
        ((hσ_cont.comp continuous_fst).prodMk continuous_snd)
    exact hcont.continuousOn.congr fun p hp ↦ congrFun (hw_eq_fun hp.1) p.2
  have h_cd2 : ∀ t > a, ContDiff ℝ 2 (w t) := by
    intro t ht
    have htδ : 0 < t - δ := by linarith
    have hfn : w t = TauCeti.heatKernel (m * (t - δ) / 2) ⋆ h :=
      funext (heatSemigroupReal_eq_heatKernel_convolution hm htδ h)
    rw [hfn]
    exact (TauCeti.contDiff_heatKernel_convolution (by positivity)
      (Filter.Eventually.of_forall hh_norm)).of_le (by simp)
  have h_dx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (w p.1) p.2) (Ioi a ×ˢ univ) := by
    have hcont_fderiv :
        Continuous (fun p : ℝ × ℝ ↦ TauCeti.heatCauchyPotential (fderiv ℝ φ) (σ p.1) p.2 1) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp <|
        (TauCeti.continuous_heatCauchyPotential (hφ_cd1.continuous_fderiv one_ne_zero) hB₁).comp
          ((hσ_cont.comp continuous_fst).prodMk continuous_snd)
    refine hcont_fderiv.continuousOn.congr fun p hp ↦ ?_
    rw [hw_eq_fun hp.1, deriv_eq_fderiv_one, TauCeti.fderiv_heatCauchyPotential hφ_cd1 hB₁]
  have h_dxx_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (w p.1)) p.2) (Ioi a ×ˢ univ) := by
    have hcont_lap :
        Continuous (fun p : ℝ × ℝ ↦ TauCeti.heatCauchyPotential (Δ φ) (σ p.1) p.2) :=
      (TauCeti.continuous_heatCauchyPotential hφ_cd2.continuous_laplacian hBΔ).comp
        ((hσ_cont.comp continuous_fst).prodMk continuous_snd)
    refine hcont_lap.continuousOn.congr fun p hp ↦ ?_
    rw [hw_eq_fun hp.1, ← laplacian_real_eq_deriv_deriv,
      TauCeti.laplacian_heatCauchyPotential hφ_cd2 hB₁ hB₂]
  have h_dt : ∀ t > a, ∀ x : ℝ,
      HasDerivAt (fun s ↦ w s x) ((m / 2) * deriv (deriv (w t)) x) t := by
    intro t ht x
    have hσ_pos : 0 < σ t := by
      have : 0 < t - a := sub_pos.mpr ht
      dsimp [σ]
      positivity
    have hσ_deriv : HasDerivAt σ (m / 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (m / 2) * (s - a)) ((m / 2) * 1) t :=
        ((hasDerivAt_id t).sub_const a).const_mul (m / 2)
      convert h1 using 1
      · ext s
        dsimp [σ]
        ring
      · ring
    have hmain :=
      (TauCeti.hasDerivAt_heatCauchyPotential hφ_cd2 hB₀ hB₁ hB₂ hσ_pos x).comp t hσ_deriv
    have htarget :
        TauCeti.heatCauchyPotential (Δ φ) (σ t) x * (m / 2) =
          (m / 2) * deriv (deriv (w t)) x := by
      rw [hw_eq_fun ht, ← laplacian_real_eq_deriv_deriv,
        TauCeti.laplacian_heatCauchyPotential hφ_cd2 hB₁ hB₂, mul_comm]
    rw [htarget] at hmain
    exact hmain.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ congrFun (hw_eq_fun hs) x)
  exact ⟨h_val_cont, h_cd2, h_dx_cont, h_dxx_cont, h_dt⟩

/-- For bounded continuous initial data $f : \mathbb{R} \to \mathbb{R}$, the speed-$m$ heat
semigroup $(t, x) \mapsto (P_t f)(x)$ belongs to $\mathscr{C}^{1,2}((0, \infty) \times \mathbb{R};
\mathbb{R})$ and satisfies the homogeneous heat equation
$\partial_t w = \frac{m}{2} \partial_{xx} w$ on $(0, \infty) \times \mathbb{R}$. -/
theorem isContDiffTimeOneSpaceTwo_heatSemigroupReal {m M₀ : ℝ} (hm : 0 < m) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_bdd : ∀ x : ℝ, |f x| ≤ M₀) :
    IsContDiffTimeOneSpaceTwo (fun t x ↦ heatSemigroupReal m t f x) ∧
      ∀ t > 0, ∀ x : ℝ,
        deriv (fun s ↦ heatSemigroupReal m s f x) t =
          (m / 2) * deriv (deriv (heatSemigroupReal m t f)) x := by
  let w : ℝ → ℝ → ℝ := fun t x ↦ heatSemigroupReal m t f x
  have hloc : ∀ t₀ > 0,
      ContinuousOn (Function.uncurry w) (Ioi (t₀ / 2) ×ˢ univ) ∧
        (∀ t > t₀ / 2, ContDiff ℝ 2 (w t)) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (w p.1) p.2) (Ioi (t₀ / 2) ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (w p.1)) p.2) (Ioi (t₀ / 2) ×ˢ univ) ∧
        ∀ t > t₀ / 2, ∀ x : ℝ,
          HasDerivAt (fun s ↦ w s x) ((m / 2) * deriv (deriv (w t)) x) t := by
    intro t₀ ht₀
    simpa [w, sub_zero] using
      local_regularity_homogeneous hm (half_pos ht₀) hf_cont hf_bdd
  have hpde : ∀ t > 0, ∀ x : ℝ,
      deriv (fun s ↦ w s x) t = (m / 2) * deriv (deriv (w t)) x := fun t ht x ↦
    ((hloc t ht).2.2.2.2 t (half_lt_self ht) x).deriv
  have hdxx : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (w p.1)) p.2) (Ioi (0 : ℝ) ×ˢ univ) := by
    intro p hp
    have hnhds : Ioi (p.1 / 2) ×ˢ (univ : Set ℝ) ∈ 𝓝 p :=
      (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨half_lt_self hp.1, trivial⟩
    exact (((hloc p.1 hp.1).2.2.2.1).continuousAt hnhds).continuousWithinAt
  refine ⟨?_, hpde⟩
  refine
    { continuousOn := fun p hp ↦ ?_
      differentiableAt_time := fun t ht x ↦
        ((hloc t ht).2.2.2.2 t (half_lt_self ht) x).differentiableAt
      continuousOn_deriv_time :=
        (continuousOn_const.mul hdxx).congr fun p hp ↦ hpde p.1 hp.1 p.2
      contDiff_space := fun t ht ↦ (hloc t ht).2.1 t (half_lt_self ht)
      continuousOn_deriv_space := fun p hp ↦ ?_
      continuousOn_deriv2_space := hdxx }
  · have hnhds : Ioi (p.1 / 2) ×ˢ (univ : Set ℝ) ∈ 𝓝 p :=
      (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨half_lt_self hp.1, trivial⟩
    exact (((hloc p.1 hp.1).1).continuousAt hnhds).continuousWithinAt
  · have hnhds : Ioi (p.1 / 2) ×ˢ (univ : Set ℝ) ∈ 𝓝 p :=
      (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨half_lt_self hp.1, trivial⟩
    exact (((hloc p.1 hp.1).2.2.1).continuousAt hnhds).continuousWithinAt

/-! ### 3. Inhomogeneous Speed-$m$ Duhamel Potential Regularity -/

/-- Rescaling identity identifying the speed-$m$ Duhamel integral on $[\delta, t]$ with
`TauCeti.heatDuhamelPotential` of a clamped, time-rescaled forcing term on $(\delta, T)$. -/
private lemma duhamel_integral_eq_heatDuhamelPotential {m δ T : ℝ} (hm : 0 < m)
    {g : ℝ → ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioo δ T) (x : ℝ) :
    let S : ℝ := m * (T - δ) / 2
    let fTil : ℝ → ℝ → ℝ := fun r y ↦ (2 / m) * g (δ + (2 / m) * max 0 (min S r)) y
    (∫ τ in Icc δ t, heatSemigroupReal m (t - τ) (g τ) x) =
      TauCeti.heatDuhamelPotential fTil (m * (t - δ) / 2) x := by
  intro S fTil
  let s : ℝ := m * (t - δ) / 2
  have hs_pos : 0 < s := by
    have : 0 < t - δ := sub_pos.mpr ht.1
    dsimp [s]
    positivity
  have hs_lt_S : s < S := by
    dsimp [s, S]
    have hm2 : 0 < m / 2 := by positivity
    nlinarith [ht.2]
  let c : ℝ := 2 / m
  let H : ℝ → ℝ := fun τ ↦ heatSemigroupReal m (t - τ) (g τ) x
  have hcongr : ∀ r ∈ Ioo (0 : ℝ) s,
      (TauCeti.heatKernel (s - r) ⋆ fTil r) x = c * H (c * r + δ) := by
    intro r hr
    have hrS : r < S := hr.2.trans hs_lt_S
    have hclamp : max 0 (min S r) = r := by
      rw [min_eq_right hrS.le, max_eq_right hr.1.le]
    have hτ_lt : c * r + δ < t := by
      have hsr : (2 / m) * r < t - δ := by
        calc
          (2 / m) * r < (2 / m) * s := mul_lt_mul_of_pos_left hr.2 (by positivity)
          _ = t - δ := by
            dsimp [s]
            field_simp [hm.ne']
      dsimp [c]
      linarith
    have htτ_pos : 0 < t - (c * r + δ) := sub_pos.mpr hτ_lt
    have htime_eq : s - r = m * (t - (c * r + δ)) / 2 := by
      dsimp [s, c]
      have hm_ne : m ≠ 0 := hm.ne'
      field_simp [hm_ne]
      ring
    have hfTil_eq : fTil r = fun y ↦ c * g (c * r + δ) y := by
      ext y
      dsimp [fTil, c]
      rw [hclamp, add_comm δ]
    have hint_eq :
        (fun y : ℝ ↦ TauCeti.heatKernel (m * (t - (c * r + δ)) / 2) (x - y) •
            (c * g (c * r + δ) y)) =
          fun y : ℝ ↦ c * (TauCeti.heatKernel (m * (t - (c * r + δ)) / 2) (x - y) *
            g (c * r + δ) y) := by
      ext y
      simp only [smul_eq_mul]
      ring
    rw [hfTil_eq, htime_eq, MeasureTheory.convolution_lsmul_swap, hint_eq,
      MeasureTheory.integral_const_mul]
    congr 1
    dsimp [H]
    rw [heatSemigroupReal_eq_heatKernel_convolution hm htτ_pos (g (c * r + δ)) x,
      MeasureTheory.convolution_lsmul_swap]
    rfl
  calc
    (∫ τ in Icc δ t, H τ) = ∫ τ in Ioc δ t, H τ := MeasureTheory.integral_Icc_eq_integral_Ioc
    _ = ∫ τ in δ..t, H τ := (intervalIntegral.integral_of_le ht.1.le).symm
    _ = ∫ τ in (c * 0 + δ)..(c * s + δ), H τ := by
      have hcs : c * s + δ = t := by
        dsimp [c, s]
        have hm_ne : m ≠ 0 := hm.ne'
        field_simp [hm_ne]
        ring
      rw [mul_zero, zero_add, hcs]
    _ = c * ∫ r in (0 : ℝ)..s, H (c * r + δ) :=
      (intervalIntegral.mul_integral_comp_mul_add c δ).symm
    _ = ∫ r in (0 : ℝ)..s, c * H (c * r + δ) :=
      (intervalIntegral.integral_const_mul c _).symm
    _ = ∫ r in Ioo (0 : ℝ) s, c * H (c * r + δ) := by
      rw [intervalIntegral.integral_of_le hs_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    _ = ∫ r in Ioo (0 : ℝ) s, (TauCeti.heatKernel (s - r) ⋆ fTil r) x :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ (hcongr r hr).symm
    _ = TauCeti.heatDuhamelPotential fTil s x := by
      rw [TauCeti.heatDuhamelPotential_def, intervalIntegral.integral_of_le hs_pos.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Local $\mathscr{C}^{1,2}$ regularity and inhomogeneous PDE on $(\delta, T) \times \mathbb{R}$
for the speed-$m$ Duhamel integral $w_2(t, x) = \int_\delta^t (P_{t-\tau} g(\tau, \cdot))(x)\,d\tau$
when $g$ is bounded, jointly continuous, and parabolically Hölder on $[\delta, T] \times
\mathbb{R}$. -/
private theorem local_regularity_inhomogeneous {m δ T M C : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hδT : δ < T) (hM₀ : 0 ≤ M) (hC₀ : 0 ≤ C) {g : ℝ → ℝ → ℝ}
    (hg_cont : ContinuousOn (Function.uncurry g) (Ioi (0 : ℝ) ×ˢ univ))
    (hg_bdd : ∀ t ∈ Icc δ T, ∀ x : ℝ, |g t x| ≤ M)
    (hg_holder : ∀ t₁ ∈ Icc δ T, ∀ t₂ ∈ Icc δ T, ∀ x₁ x₂ : ℝ,
      |g t₁ x₁ - g t₂ x₂| ≤ C * (|x₁ - x₂| + |t₁ - t₂| ^ ((1 : ℝ) / 2))) :
    let w₂ : ℝ → ℝ → ℝ := fun t x ↦ ∫ τ in Icc δ t, heatSemigroupReal m (t - τ) (g τ) x
    ContinuousOn (Function.uncurry w₂) (Ioo δ T ×ˢ univ) ∧
      (∀ t ∈ Ioo δ T, ContDiff ℝ 2 (w₂ t)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (w₂ p.1) p.2) (Ioo δ T ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (w₂ p.1)) p.2) (Ioo δ T ×ˢ univ) ∧
      ∀ t ∈ Ioo δ T, ∀ x : ℝ,
        HasDerivAt (fun s ↦ w₂ s x) ((m / 2) * deriv (deriv (w₂ t)) x + g t x) t := by
  intro w₂
  let S : ℝ := m * (T - δ) / 2
  have hS_pos : 0 < S := by
    have : 0 < T - δ := sub_pos.mpr hδT
    dsimp [S]
    positivity
  let Snn : ℝ≥0 := ⟨S, hS_pos.le⟩
  let τMap : ℝ → ℝ := fun r ↦ δ + (2 / m) * max 0 (min S r)
  have hτ_cont : Continuous τMap := by fun_prop
  have hτ_mem : ∀ r : ℝ, τMap r ∈ Icc δ T := by
    intro r
    have h0 : 0 ≤ max 0 (min S r) := le_max_left 0 _
    have hS : max 0 (min S r) ≤ S := max_le hS_pos.le (min_le_left S r)
    refine ⟨?_, ?_⟩
    · have hnonneg : 0 ≤ (2 / m) * max 0 (min S r) := mul_nonneg (by positivity) h0
      dsimp [τMap]
      linarith
    · dsimp [τMap]
      calc
        δ + (2 / m) * max 0 (min S r) ≤ δ + (2 / m) * S := by gcongr
        _ = T := by
          dsimp [S]
          have hm_ne : m ≠ 0 := hm.ne'
          field_simp [hm_ne]
          ring
  let fTil : ℝ → ℝ → ℝ := fun r y ↦ (2 / m) * g (τMap r) y
  have hfTil_cont : Continuous (Function.uncurry fTil) := by
    have hg_comp : Continuous (fun p : ℝ × ℝ ↦ Function.uncurry g (τMap p.1, p.2)) :=
      hg_cont.comp_continuous ((hτ_cont.comp continuous_fst).prodMk continuous_snd) fun p ↦
        ⟨lt_of_lt_of_le hδ (hτ_mem p.1).1, trivial⟩
    exact continuous_const.mul hg_comp
  have hfTil_meas : StronglyMeasurable (Function.uncurry fTil) := hfTil_cont.stronglyMeasurable
  let Bnn : ℝ≥0 := ⟨(2 / m) * M, by positivity⟩
  have hfTil_bdd : ∀ r y : ℝ, ‖fTil r y‖ ≤ (Bnn : ℝ) := by
    intro r y
    rw [Real.norm_eq_abs]
    dsimp [fTil, Bnn]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / m)]
    exact mul_le_mul_of_nonneg_left (hg_bdd (τMap r) (hτ_mem r) y) (by positivity)
  let Lnn : ℝ≥0 := ⟨(2 / m) * C, by positivity⟩
  let Hnn : ℝ≥0 := Lnn + 2 * Bnn
  let α : ℝ≥0 := 1 / 2
  have hα₀ : 0 < α := by norm_num [α]
  have hα₁ : α < 1 := by norm_num [α]
  have hα₂ : α < 2 := by norm_num [α]
  have hfTil_holder : ∀ r : ℝ, HolderWith Hnn α (fTil r) := by
    intro r
    have hlip : LipschitzWith Lnn (fTil r) :=
      LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
        change dist (fTil r x₁) (fTil r x₂) ≤ ((2 / m) * C) * dist x₁ x₂
        rw [Real.dist_eq, Real.dist_eq]
        dsimp [fTil]
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 / m)]
        have hh := hg_holder (τMap r) (hτ_mem r) (τMap r) (hτ_mem r) x₁ x₂
        rw [sub_self, abs_zero, Real.zero_rpow (by norm_num), add_zero] at hh
        exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)
    exact holderOnWith_univ.mp
      ((lipschitzOnWith_univ.mpr hlip).holderOnWith_of_norm_le
        (fun x _ ↦ hfTil_bdd r x) (by norm_num [α]))
  let sMap : ℝ → ℝ := fun t ↦ m * (t - δ) / 2
  have hsMap_cont : Continuous sMap := by fun_prop
  have hsMap_mem : ∀ {t : ℝ}, t ∈ Ioo δ T → sMap t ∈ Ioo 0 S := by
    intro t ht
    refine ⟨?_, ?_⟩
    · have : 0 < t - δ := sub_pos.mpr ht.1
      dsimp [sMap]
      positivity
    · dsimp [sMap, S]
      have hm2 : 0 < m / 2 := by positivity
      nlinarith [ht.2]
  have hw₂_eq_fun : ∀ {t : ℝ}, t ∈ Ioo δ T →
      w₂ t = TauCeti.heatDuhamelPotential fTil (sMap t) := by
    intro t ht
    ext x
    exact duhamel_integral_eq_heatDuhamelPotential hm ht x
  have hslab_map : ContinuousOn
      (fun p : ℝ × ℝ ↦
        TauCeti.ParabolicSpaceTime.slabMk (a := 0) (b := (Snn : ℝ)) p.2
          ⟨max 0 (min S (sMap p.1)),
            le_max_left 0 _, max_le hS_pos.le (min_le_left S _)⟩)
      (Ioo δ T ×ˢ univ) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦
        (p.2, (⟨max 0 (min S (sMap p.1)),
          le_max_left 0 _, max_le hS_pos.le (min_le_left S _)⟩ : Icc (0 : ℝ) Snn))) :=
      continuous_snd.prodMk (Continuous.subtype_mk (by fun_prop) _)
    exact (TauCeti.ParabolicSpaceTime.continuous_slabMk.comp hc).continuousOn
  have h_val_cont : ContinuousOn (Function.uncurry w₂) (Ioo δ T ×ˢ univ) := by
    have hhold := TauCeti.holderWith_heatDuhamelPotential hfTil_meas
      (T := Snn) (M := Bnn) (fun r _ y ↦ hfTil_bdd r y)
      (fun r _ ↦ hfTil_holder r) hα₀ hα₂.le
    have hcont_slab := (hhold.continuous hα₀).continuousOn.comp hslab_map (mapsTo_univ _ _)
    refine hcont_slab.congr fun p hp ↦ ?_
    have hs := hsMap_mem hp.1
    have hclamp : max 0 (min S (sMap p.1)) = sMap p.1 := by
      rw [min_eq_right hs.2.le, max_eq_right hs.1.le]
    simp only [Function.comp_def, TauCeti.ParabolicSpaceTime.time_slabMk,
      TauCeti.ParabolicSpaceTime.space_slabMk, hclamp]
    exact congrFun (hw₂_eq_fun hp.1) p.2
  have h_cd2 : ∀ t ∈ Ioo δ T, ContDiff ℝ 2 (w₂ t) := by
    intro t ht
    have hs := hsMap_mem ht
    rw [hw₂_eq_fun ht]
    exact TauCeti.contDiff_heatDuhamelPotential_of_holderWith hfTil_meas
      (Filter.Eventually.of_forall fun r ↦ Filter.Eventually.of_forall fun y ↦ hfTil_bdd r y)
      (Filter.Eventually.of_forall hfTil_holder) hα₀ hs.1
  have h_dx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (w₂ p.1) p.2) (Ioo δ T ×ˢ univ) := by
    have hfderiv_cont :=
      TauCeti.continuousOn_fderiv_heatDuhamelPotential hfTil_cont hfTil_bdd
    have hcomp : ContinuousOn
        (fun p : ℝ × ℝ ↦ fderiv ℝ (TauCeti.heatDuhamelPotential fTil (sMap p.1)) p.2 1)
        (Ioo δ T ×ˢ univ) := by
      refine (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn ?_
      exact hfderiv_cont.comp ((hsMap_cont.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun p hp ↦ ⟨(hsMap_mem hp.1).1.le, trivial⟩
    refine hcomp.congr fun p hp ↦ ?_
    rw [hw₂_eq_fun hp.1, deriv_eq_fderiv_one]
  have h_dxx_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (w₂ p.1)) p.2) (Ioo δ T ×ˢ univ) := by
    obtain ⟨C₂, hC₂⟩ :=
      TauCeti.exists_holderWith_iteratedFDeriv_two_heatDuhamelPotential_slab
        (E := ℝ) (F := ℝ) hα₀ hα₁
    have hhold := hC₂ (T := (Snn : ℝ)) hfTil_meas
      (Filter.Eventually.of_forall fun r ↦ Filter.Eventually.of_forall fun y ↦ hfTil_bdd r y)
      (Filter.Eventually.of_forall hfTil_holder)
    let evalOne : (ℝ [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ) ℝ (fun _ ↦ 1)
    have hcont_slab :=
      evalOne.continuous.comp_continuousOn
        ((hhold.continuous hα₀).continuousOn.comp hslab_map (mapsTo_univ _ _))
    refine hcont_slab.congr fun p hp ↦ ?_
    have hs := hsMap_mem hp.1
    have hclamp : max 0 (min S (sMap p.1)) = sMap p.1 := by
      rw [min_eq_right hs.2.le, max_eq_right hs.1.le]
    simp only [Function.comp_def, evalOne, ContinuousMultilinearMap.apply_apply,
      TauCeti.ParabolicSpaceTime.time_slabMk, TauCeti.ParabolicSpaceTime.space_slabMk, hclamp]
    rw [hw₂_eq_fun hp.1, deriv_deriv_eq_iteratedFDeriv_two]
  have h_dt : ∀ t ∈ Ioo δ T, ∀ x : ℝ,
      HasDerivAt (fun s ↦ w₂ s x) ((m / 2) * deriv (deriv (w₂ t)) x + g t x) t := by
    intro t ht x
    have hs := hsMap_mem ht
    have hs_deriv : HasDerivAt sMap (m / 2) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ (m / 2) * (τ - δ)) ((m / 2) * 1) t :=
        ((hasDerivAt_id t).sub_const δ).const_mul (m / 2)
      convert h1 using 1
      · ext τ
        dsimp [sMap]
        ring
      · ring
    have hf_slice_cont : ContinuousAt (fun r : ℝ ↦ fTil r x) (sMap t) :=
      (hfTil_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
    have hmain :=
      (TauCeti.hasDerivAt_heatDuhamelPotential hfTil_meas
        (Filter.Eventually.of_forall fun r ↦ Filter.Eventually.of_forall fun y ↦ hfTil_bdd r y)
        (Filter.Eventually.of_forall hfTil_holder) hα₀ hα₂ hs hf_slice_cont).comp t hs_deriv
    have hclamp : max 0 (min S (sMap t)) = sMap t := by
      rw [min_eq_right hs.2.le, max_eq_right hs.1.le]
    have hτ_eq : τMap (sMap t) = t := by
      dsimp [τMap, sMap]
      rw [hclamp]
      have hm_ne : m ≠ 0 := hm.ne'
      field_simp [hm_ne]
      ring
    have hfTil_val : fTil (sMap t) x * (m / 2) = g t x := by
      dsimp [fTil]
      rw [hτ_eq]
      have hm_ne : m ≠ 0 := hm.ne'
      field_simp [hm_ne]
    have htarget :
        (Δ (TauCeti.heatDuhamelPotential fTil (sMap t)) x + fTil (sMap t) x) * (m / 2) =
          (m / 2) * deriv (deriv (w₂ t)) x + g t x := by
      rw [add_mul, hfTil_val, ← hw₂_eq_fun ht, laplacian_real_eq_deriv_deriv, mul_comm]
    rw [htarget] at hmain
    exact hmain.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun τ hτ ↦ congrFun (hw₂_eq_fun hτ) x)
  exact ⟨h_val_cont, h_cd2, h_dx_cont, h_dxx_cont, h_dt⟩

/-! ### 4. Global Parabolic Schauder Regularity and Classical PDE Bridge -/

/-- Parabolic Schauder regularity and pointwise classical PDE bridge for functions satisfying the
speed-$m$ Duhamel representation on $(\delta, \infty) \times \mathbb{R}$ with bounded continuous
time slices and locally bounded, jointly continuous, parabolically Hölder forcing $g$. -/
theorem isContDiffTimeOneSpaceTwo_and_pde_of_duhamel_holder {m : ℝ} (hm : 0 < m)
    {u g : ℝ → ℝ → ℝ}
    (hu_bdd : ∀ δ > 0, ∃ M₀ ≥ 0, (∀ x : ℝ, |u δ x| ≤ M₀) ∧ Continuous (u δ))
    (hg_cont : ContinuousOn (Function.uncurry g) (Ioi (0 : ℝ) ×ˢ univ))
    (hg_bdd : ∀ δ > 0, ∀ T > δ, ∃ M ≥ 0, ∀ t ∈ Icc δ T, ∀ x : ℝ, |g t x| ≤ M)
    (hg_holder : ∀ δ > 0, ∀ T > δ, ∃ C ≥ 0,
      ∀ t₁ ∈ Icc δ T, ∀ t₂ ∈ Icc δ T, ∀ x₁ x₂ : ℝ,
        |g t₁ x₁ - g t₂ x₂| ≤ C * (|x₁ - x₂| + |t₁ - t₂| ^ ((1 : ℝ) / 2)))
    (h_duhamel : ∀ δ > 0, ∀ t > δ, ∀ x : ℝ,
      u t x = heatSemigroupReal m (t - δ) (u δ) x +
        ∫ τ in Icc δ t, heatSemigroupReal m (t - τ) (g τ) x) :
    IsContDiffTimeOneSpaceTwo u ∧
      ∀ t > 0, ∀ x : ℝ,
        deriv (fun s ↦ u s x) t = (m / 2) * deriv (deriv (u t)) x + g t x := by
  have hloc : ∀ t₀ > 0,
      let a : ℝ := 3 * t₀ / 4
      let b : ℝ := t₀ + 1
      ContinuousOn (Function.uncurry u) (Ioo a b ×ˢ univ) ∧
        (∀ t ∈ Ioo a b, ContDiff ℝ 2 (u t)) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (Ioo a b ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (u p.1)) p.2) (Ioo a b ×ˢ univ) ∧
        ∀ t ∈ Ioo a b, ∀ x : ℝ,
          HasDerivAt (fun s ↦ u s x) ((m / 2) * deriv (deriv (u t)) x + g t x) t := by
    intro t₀ ht₀
    let δ : ℝ := t₀ / 2
    let a : ℝ := 3 * t₀ / 4
    let b : ℝ := t₀ + 1
    have hδ : 0 < δ := half_pos ht₀
    have hδa : δ < a := by dsimp [δ, a]; linarith
    have hab : a < b := by dsimp [a, b]; linarith
    have hδb : δ < b := hδa.trans hab
    obtain ⟨M₀, -, huδ_bdd, huδ_cont⟩ := hu_bdd δ hδ
    obtain ⟨M, hM₀, hg_M⟩ := hg_bdd δ hδ b hδb
    obtain ⟨C, hC₀, hg_C⟩ := hg_holder δ hδ b hδb
    let w₁ : ℝ → ℝ → ℝ := fun t x ↦ heatSemigroupReal m (t - δ) (u δ) x
    let w₂ : ℝ → ℝ → ℝ := fun t x ↦ ∫ τ in Icc δ t, heatSemigroupReal m (t - τ) (g τ) x
    obtain ⟨hw₁_val, hw₁_cd2, hw₁_dx, hw₁_dxx, hw₁_dt⟩ :=
      local_regularity_homogeneous hm hδa huδ_cont huδ_bdd
    obtain ⟨hw₂_val, hw₂_cd2, hw₂_dx, hw₂_dxx, hw₂_dt⟩ :=
      local_regularity_inhomogeneous hm hδ hδb hM₀ hC₀ hg_cont hg_M hg_C
    have hsub_a : Ioo a b ×ˢ (univ : Set ℝ) ⊆ Ioi a ×ˢ univ :=
      prod_mono Ioo_subset_Ioi_self Subset.rfl
    have hsub_δ : Ioo a b ×ˢ (univ : Set ℝ) ⊆ Ioo δ b ×ˢ univ :=
      prod_mono (Ioo_subset_Ioo_left hδa.le) Subset.rfl
    have hu_eq_fun : ∀ {t : ℝ}, t ∈ Ioo a b → u t = fun x ↦ w₁ t x + w₂ t x := by
      intro t ht
      ext x
      exact h_duhamel δ hδ t (hδa.trans ht.1) x
    have hu_dx_eq : ∀ {t : ℝ}, t ∈ Ioo a b → ∀ x : ℝ,
        deriv (u t) x = deriv (w₁ t) x + deriv (w₂ t) x := by
      intro t ht x
      rw [hu_eq_fun ht]
      exact deriv_add ((hw₁_cd2 t ht.1).differentiable (by norm_num) x)
        ((hw₂_cd2 t ⟨hδa.trans ht.1, ht.2⟩).differentiable (by norm_num) x)
    have hu_dxx_eq : ∀ {t : ℝ}, t ∈ Ioo a b → ∀ x : ℝ,
        deriv (deriv (u t)) x = deriv (deriv (w₁ t)) x + deriv (deriv (w₂ t)) x := by
      intro t ht x
      have h1 : deriv (u t) = fun y ↦ deriv (w₁ t) y + deriv (w₂ t) y :=
        funext (hu_dx_eq ht)
      rw [h1]
      have hw₁_d1 : Differentiable ℝ (deriv (w₁ t)) := by
        simpa [iteratedDeriv_one] using (hw₁_cd2 t ht.1).differentiable_iteratedDeriv' 1
      have hw₂_d1 : Differentiable ℝ (deriv (w₂ t)) := by
        simpa [iteratedDeriv_one] using
          (hw₂_cd2 t ⟨hδa.trans ht.1, ht.2⟩).differentiable_iteratedDeriv' 1
      exact deriv_add (hw₁_d1 x) (hw₂_d1 x)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact ((hw₁_val.mono hsub_a).add (hw₂_val.mono hsub_δ)).congr fun p hp ↦
        congrFun (hu_eq_fun hp.1) p.2
    · intro t ht
      rw [hu_eq_fun ht]
      exact (hw₁_cd2 t ht.1).add (hw₂_cd2 t ⟨hδa.trans ht.1, ht.2⟩)
    · exact ((hw₁_dx.mono hsub_a).add (hw₂_dx.mono hsub_δ)).congr fun p hp ↦
        hu_dx_eq hp.1 p.2
    · exact ((hw₁_dxx.mono hsub_a).add (hw₂_dxx.mono hsub_δ)).congr fun p hp ↦
        hu_dxx_eq hp.1 p.2
    · intro t ht x
      have hsum := (hw₁_dt t ht.1 x).add (hw₂_dt t ⟨hδa.trans ht.1, ht.2⟩ x)
      have htarget :
          (m / 2) * deriv (deriv (w₁ t)) x + ((m / 2) * deriv (deriv (w₂ t)) x + g t x) =
            (m / 2) * deriv (deriv (u t)) x + g t x := by
        rw [hu_dxx_eq ht x]
        ring
      rw [htarget] at hsum
      exact hsum.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
          congrFun (hu_eq_fun hs) x)
  have hmem_self : ∀ t : ℝ, 0 < t → t ∈ Ioo (3 * t / 4) (t + 1) := fun t ht ↦
    ⟨by linarith, by linarith⟩
  have hpde : ∀ t > 0, ∀ x : ℝ,
      deriv (fun s ↦ u s x) t = (m / 2) * deriv (deriv (u t)) x + g t x := fun t ht x ↦
    ((hloc t ht).2.2.2.2 t (hmem_self t ht) x).deriv
  have hdxx : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (u p.1)) p.2) (Ioi (0 : ℝ) ×ˢ univ) := by
    intro p hp
    have hnhds : Ioo (3 * p.1 / 4) (p.1 + 1) ×ˢ (univ : Set ℝ) ∈ 𝓝 p :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hmem_self p.1 hp.1, trivial⟩
    exact (((hloc p.1 hp.1).2.2.2.1).continuousAt hnhds).continuousWithinAt
  refine ⟨?_, hpde⟩
  refine
    { continuousOn := fun p hp ↦ ?_
      differentiableAt_time := fun t ht x ↦
        ((hloc t ht).2.2.2.2 t (hmem_self t ht) x).differentiableAt
      continuousOn_deriv_time :=
        ((continuousOn_const.mul hdxx).add hg_cont).congr fun p hp ↦ hpde p.1 hp.1 p.2
      contDiff_space := fun t ht ↦ (hloc t ht).2.1 t (hmem_self t ht)
      continuousOn_deriv_space := fun p hp ↦ ?_
      continuousOn_deriv2_space := hdxx }
  · have hnhds : Ioo (3 * p.1 / 4) (p.1 + 1) ×ˢ (univ : Set ℝ) ∈ 𝓝 p :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hmem_self p.1 hp.1, trivial⟩
    exact (((hloc p.1 hp.1).1).continuousAt hnhds).continuousWithinAt
  · have hnhds : Ioo (3 * p.1 / 4) (p.1 + 1) ×ˢ (univ : Set ℝ) ∈ 𝓝 p :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hmem_self p.1 hp.1, trivial⟩
    exact (((hloc p.1 hp.1).2.2.1).continuousAt hnhds).continuousWithinAt

end Papers.arxiv_2607_12864
