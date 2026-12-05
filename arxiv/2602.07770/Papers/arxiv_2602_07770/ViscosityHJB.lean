module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Kunisch, Donato Vásquez-Varas,
   "Structure Preserving Approximation of Semiconcave Functions", arXiv:2602.07770 (v2),
   https://arxiv.org/abs/2602.07770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Viscosity.Semijet
public import Papers.arxiv_2602_07770.Defs
public import Papers.arxiv_2602_07770.GradientConvergence
public import Papers.arxiv_2602_07770.ProbabilisticActive

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2602_07770.SemiconcaveRep
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Reachable Gradients, Clarke Upper-Differential Hull, and Viscosity HJB Evaluation

Formalization of the nonsmooth reachable-gradient characterization and first-order Hamilton–Jacobi–
Bellman viscosity evaluation from Section 3 of
*Structure Preserving Approximation of Semiconcave Functions* (`arXiv:2602.07770v2`) in Lean with
standard Lean axioms:

1. **Closure gradient**: `gradWithin`, matching `∇` on `Ω` and continuous on `closure Ω` for
   `C¹(closure Ω)` functions.
2. **Reachable gradients and Clarke upper-differential hull**: nonemptiness, compactness, and
   `upperDiff v x = convexHull ℝ (reachableGradient Ω v x)` (`D^+ v(x) = co D^* v(x)`).
3. **Viscosity HJB evaluation and Corollary 3.1**: `IsViscosityFirstOrderSolOn`,
   `IsViscosityFirstOrderHJSolOn`, vanishing on differentiability points and reachable gradients,
   subsolution bound on `upperDiff`, and Hamiltonian limits for `smoothMinEnvelope` and Log-Sum-Exp.

## Main declarations

* `Papers.«arxiv-2602.07770».gradWithin`,
  `Papers.«arxiv-2602.07770».continuousOn_gradWithin`,
  `Papers.«arxiv-2602.07770».gradWithin_add`
* `Papers.«arxiv-2602.07770».reachableGradient_nonempty`,
  `Papers.«arxiv-2602.07770».isCompact_reachableGradient`,
  `Papers.«arxiv-2602.07770».upperDiff_eq_convexHull_reachableGradient`
* `Papers.«arxiv-2602.07770».IsViscosityFirstOrderSolOn`,
  `Papers.«arxiv-2602.07770».IsViscosityFirstOrderHJSolOn`,
  `Papers.«arxiv-2602.07770».isViscosityFirstOrderSolOn_eq_zero_of_differentiableAt`,
  `Papers.«arxiv-2602.07770».isViscosityFirstOrderSolOn_eq_zero_on_reachableGradient`,
  `Papers.«arxiv-2602.07770».isViscosityFirstOrderSolOn_le_zero_on_upperDiff`,
  `Papers.«arxiv-2602.07770».tendsto_gradient_smoothMinEnvelope_eq_active`,
  `Papers.«arxiv-2602.07770».tendsto_hamiltonian_smoothMinEnvelope_eq_zero`,
  `Papers.«arxiv-2602.07770».tendsto_hamiltonian_logSumExpMinEnvelope_le_zero`

## Source correspondence

Corresponds to Corollary 3.1 (`main.tex:727–730`), `rem:prob:HJB` (`main.tex:734–759`), and
`rem:kk2` (`main.tex:845–890`) in Section 3 of `main.tex`
(`arXiv:2602.07770v2`), together with `D^+ v(x) = co D^* v(x)` (`Cannarsa2004`, Theorem 3.3.6).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_07770

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

private lemma toDual_symm_innerSL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v : E) : (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ v) = v := by
  have heq : innerSL ℝ v = InnerProductSpace.toDual ℝ E v :=
    ContinuousLinearMap.ext fun w ↦ by simp [InnerProductSpace.toDual_apply_apply]
  rw [heq, LinearIsometryEquiv.symm_apply_apply]

/-! ### Closure gradient `gradWithin` and envelope semiconcavity helper -/

section GradWithin

/-- Gradient within `closure Ω` obtained by Riesz-dualizing `fderivWithin ℝ f (closure Ω) x`. -/
def gradWithin {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    (fderivWithin ℝ f (closure Ω) x)

/-- Definitional unfolding of `gradWithin`. -/
theorem gradWithin_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradWithin Ω f x = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (fderivWithin ℝ f (closure Ω) x) := rfl

/-- On an open set `Ω`, `gradWithin Ω f x` coincides with the unrestricted gradient `∇ f x`. -/
@[simp, grind =]
theorem gradWithin_eq_gradient {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) : gradWithin Ω f x = ∇ f x := by
  rw [gradWithin_def, fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hx) subset_closure)]
  rfl

/-- On an admissible domain `Ω`, `gradWithin Ω f x = ∇ f x` at every `x ∈ closure Ω` where `f`
is differentiable. -/
theorem gradWithin_eq_gradient_of_differentiableAt {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) (hf : DifferentiableAt ℝ f x) :
    gradWithin Ω f x = ∇ f x := by
  rw [gradWithin_def, hf.hasFDerivAt.hasFDerivWithinAt.fderivWithin
    (hΩ.uniqueDiffOn_closure x hx)]; rfl

/-- For `f ∈ C¹(closure Ω)` on an admissible domain `Ω`, `gradWithin Ω f` is continuous on
`closure Ω`. -/
theorem continuousOn_gradWithin {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ 1 f (closure Ω)) : ContinuousOn (gradWithin Ω f) (closure Ω) :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
    (hf.continuousOn_fderivWithin hΩ.uniqueDiffOn_closure le_rfl)).congr
    fun x _ ↦ (gradWithin_def Ω f x).symm

/-- Additivity of `gradWithin Ω` at points of `closure Ω` for functions differentiable within
`closure Ω`. -/
theorem gradWithin_add {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω)
    (hf : DifferentiableWithinAt ℝ f (closure Ω) x)
    (hg : DifferentiableWithinAt ℝ g (closure Ω) x) :
    gradWithin Ω (f + g) x = gradWithin Ω f x + gradWithin Ω g x := by
  simp only [gradWithin_def, ← map_add]
  exact congrArg _ (fderivWithin_add (hΩ.uniqueDiffOn_closure x hx) hf hg)

/-- Negation of `gradWithin Ω` at points of `closure Ω`. -/
theorem gradWithin_neg {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    gradWithin Ω (-f) x = -gradWithin Ω f x := by
  simp only [gradWithin_def, ← map_neg]
  exact congrArg _ (fderivWithin_neg (hΩ.uniqueDiffOn_closure x hx))

/-- Subtraction of `gradWithin Ω` at points of `closure Ω`. -/
theorem gradWithin_sub {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω)
    (hf : DifferentiableWithinAt ℝ f (closure Ω) x)
    (hg : DifferentiableWithinAt ℝ g (closure Ω) x) :
    gradWithin Ω (f - g) x = gradWithin Ω f x - gradWithin Ω g x := by
  simp only [gradWithin_def, ← map_sub]
  exact congrArg _ (fderivWithin_sub (hΩ.uniqueDiffOn_closure x hx) hf hg)

/-- `‖gradWithin Ω f x‖ = ‖fderivWithin ℝ f (closure Ω) x‖`. -/
@[simp]
theorem norm_gradWithin {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradWithin Ω f x‖ = ‖fderivWithin ℝ f (closure Ω) x‖ := by
  rw [gradWithin_def, LinearIsometryEquiv.norm_map]

end GradWithin

/-! ### Reachable gradients and Clarke upper-differential hull -/

section UpperDiffHull

private lemma exists_differentiableAt_in_open_ball {d : ℕ} {C : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsOpen Ω) (hv_sc : TauCeti.IsSemiConcaveOn C Ω v)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ Ω ∩ ball x r, DifferentiableAt ℝ v y := by
  obtain ⟨z, hz_Ω, hz_ball⟩ := Metric.mem_closure_iff.1 hx r hr
  have hmeas := (hΩ.inter isOpen_ball).measure_ne_zero volume
    ⟨z, hz_Ω, by rwa [mem_ball, dist_comm]⟩
  by_contra hno; push Not at hno
  have hae : ∀ᵐ y ∂volume, y ∉ Ω ∩ ball x r :=
    (hv_sc.ae_existsUnique_isSymmetric_isLittleO (μ := volume) hΩ).mono fun y hy ⟨hyΩ, hyb⟩ ↦
      hno y ⟨hyΩ, hyb⟩ (hy hyΩ).1
  exact hmeas (measure_eq_zero_iff_ae_notMem.2 hae)

/-- At every point `x ∈ closure Ω` of a Lipschitz semiconcave function on an admissible domain
`Ω`, the reachable gradient set `reachableGradient Ω v x` is nonempty. -/
theorem reachableGradient_nonempty {d : ℕ} {C : ℝ} {L : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsPaperDomain Ω) (hv_lip : LipschitzOnWith L v Ω)
    (hv_sc : TauCeti.IsSemiConcaveOn C Ω v) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    (reachableGradient Ω v x).Nonempty := by
  choose xs hxs_mem hxs_diff using fun k : ℕ ↦
    exists_differentiableAt_in_open_ball hΩ.isOpen hv_sc hx (by positivity : (0 : ℝ) < 1 / (k + 1))
  obtain ⟨p, _, φ, hφ_mono, hp_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) L).tendsto_subseq fun k ↦ by
      rw [mem_closedBall, dist_zero_right]
      exact norm_gradient_le_of_lipschitzOnWith hΩ.isOpen hv_lip (xs k) (hxs_mem k).1
  refine ⟨p, mem_reachableGradient_iff.2 ⟨xs ∘ φ, fun m ↦ ⟨(hxs_mem (φ m)).1,
    hxs_diff (φ m)⟩, Metric.tendsto_nhds.2 fun ε hε ↦ ?_, hp_lim⟩⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [hφ_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop N)] with m hm
  exact ((mem_ball.1 (hxs_mem (φ m)).2).trans_le
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm))).trans hN

/-- On an open set `Ω`, every reachable gradient of an `L`-Lipschitz function lies in
`closedBall 0 L`. -/
theorem reachableGradient_subset_closedBall {d : ℕ} {L : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsOpen Ω) (hv_lip : LipschitzOnWith L v Ω) (x : EuclideanSpace ℝ (Fin d)) :
    reachableGradient Ω v x ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) L := fun p hp ↦ by
  obtain ⟨xs, hxs, _, hlim⟩ := mem_reachableGradient_iff.1 hp
  refine isClosed_closedBall.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
  rw [mem_closedBall, dist_zero_right]
  exact norm_gradient_le_of_lipschitzOnWith hΩ hv_lip (xs k) (hxs k).1

/-- On an open set `Ω`, `reachableGradient Ω v x` is compact whenever `v` is Lipschitz on `Ω`. -/
theorem isCompact_reachableGradient {d : ℕ} {L : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsOpen Ω) (hv_lip : LipschitzOnWith L v Ω) (x : EuclideanSpace ℝ (Fin d)) :
    IsCompact (reachableGradient Ω v x) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) L).of_isClosed_subset
    (isClosed_reachableGradient Ω v x) (reachableGradient_subset_closedBall hΩ hv_lip x)

/-- The upper differential `upperDiff v x` is convex for every function `v` and point `x`. -/
theorem convex_upperDiff {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Convex ℝ (upperDiff v x) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab; rw [mem_upperDiff_iff] at hp₁ hp₂ ⊢; intro ε hε
  filter_upwards [hp₁ ε hε, hp₂ ε hε] with y hy₁ hy₂
  have h1 := mul_le_mul_of_nonneg_left hy₁ ha
  have h2 := mul_le_mul_of_nonneg_left hy₂ hb
  have hcomb : a * (v y - v x - ⟪p₁, y - x⟫_ℝ) + b * (v y - v x - ⟪p₂, y - x⟫_ℝ) =
      v y - v x - ⟪a • p₁ + b • p₂, y - x⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc a * (v y - v x - ⟪p₁, y - x⟫_ℝ) + b * (v y - v x - ⟪p₂, y - x⟫_ℝ)
        = (a + b) * (v y - v x) - (a * ⟪p₁, y - x⟫_ℝ + b * ⟪p₂, y - x⟫_ℝ) := by ring
      _ = v y - v x - (a * ⟪p₁, y - x⟫_ℝ + b * ⟪p₂, y - x⟫_ℝ) := by rw [hab, one_mul]
  have hrhs : a * (ε * ‖y - x‖) + b * (ε * ‖y - x‖) = ε * ‖y - x‖ := by
    calc a * (ε * ‖y - x‖) + b * (ε * ‖y - x‖) = (a + b) * (ε * ‖y - x‖) := by ring
      _ = ε * ‖y - x‖ := by rw [hab, one_mul]
  linarith

/-- The upper differential `upperDiff v x` is closed for every function `v` and point `x`. -/
theorem isClosed_upperDiff {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : IsClosed (upperDiff v x) := by
  rw [← isSeqClosed_iff_isClosed]; intro ps p hps hp_lim
  rw [mem_upperDiff_iff]; intro ε hε
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 hp_lim (ε / 2) (half_pos hε)).exists
  rw [dist_eq_norm] at hk
  filter_upwards [(mem_upperDiff_iff.1 (hps k)) (ε / 2) (half_pos hε)] with y hy
  have hcs := (real_inner_le_norm (ps k - p) (y - x)).trans
    (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))
  rw [inner_sub_left] at hcs; linarith

/-- At an interior point `x ∈ Ω` of an open convex set on which `v` is `C`-semiconcave, every
reachable gradient belongs to `upperDiff v x`. -/
theorem reachableGradient_subset_upperDiff {d : ℕ} {C : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hv_sc : TauCeti.IsSemiConcaveOn C Ω v)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    reachableGradient Ω v x ⊆ upperDiff v x := fun p hp ↦ by
  obtain ⟨xs, hxs, hxlim, hgrad⟩ := mem_reachableGradient_iff.1 hp
  have hv_cont : ContinuousOn v Ω := by
    have hq : ContinuousOn (fun z : EuclideanSpace ℝ (Fin d) ↦ (C / 2) * ‖z‖ ^ 2) Ω :=
      (continuous_const.mul (continuous_norm.pow 2)).continuousOn
    have hu : ContinuousOn (fun z ↦ (C / 2) * ‖z‖ ^ 2 - v z) Ω := by
      simpa only [hΩo.interior_eq] using
        (hv_sc.convexOn_half_mul_norm_sq_sub hΩc).continuousOn_interior
    exact (hq.sub hu).congr fun z _ ↦
      show v z = (C / 2) * ‖z‖ ^ 2 - ((C / 2) * ‖z‖ ^ 2 - v z) from by ring
  refine (mem_upperDiff_iff_forall_paraboloid hΩo hΩc hv_sc hx).2 fun y hy ↦ ?_
  have hrhs : Tendsto
      (fun k ↦ v (xs k) + ⟪∇ v (xs k), y - xs k⟫_ℝ + (C / 2) * ‖y - xs k‖ ^ 2)
      atTop (𝓝 (v x + ⟪p, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2)) :=
    (((hv_cont.continuousAt (hΩo.mem_nhds hx)).tendsto.comp hxlim).add
      (hgrad.inner (tendsto_const_nhds.sub hxlim))).add
      (tendsto_const_nhds.mul ((tendsto_const_nhds.sub hxlim).norm.pow 2))
  exact ge_of_tendsto hrhs (Eventually.of_forall fun k ↦ by
    obtain ⟨pk, hpk⟩ := hv_sc (xs k) (hxs k).1
    exact (TauCeti.eq_gradient_of_paraboloid (hxs k).2
      (eventually_of_mem (hΩo.mem_nhds (hxs k).1) hpk)) ▸ hpk y hy)

/-- At an interior point `x ∈ Ω`, the convex hull of `reachableGradient Ω v x` is contained in
`upperDiff v x`. -/
theorem convexHull_reachableGradient_subset_upperDiff {d : ℕ} {C : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hv_sc : TauCeti.IsSemiConcaveOn C Ω v)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    convexHull ℝ (reachableGradient Ω v x) ⊆ upperDiff v x :=
  convexHull_min (reachableGradient_subset_upperDiff hΩo hΩc hv_sc hx) (convex_upperDiff v x)

private lemma exists_ball_inner_gt_of_hahn_banach {d : ℕ} {L : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsPaperDomain Ω) (hv_lip : LipschitzOnWith L v Ω)
    {x w : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) {u : ℝ}
    (hu : ∀ q ∈ reachableGradient Ω v x, u < ⟪w, q⟫_ℝ) :
    ∃ δ > 0, ball x (2 * δ) ⊆ Ω ∧
      ∀ z ∈ ball x (2 * δ), DifferentiableAt ℝ v z → u < ⟪w, ∇ v z⟫_ℝ := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.1 hΩ.isOpen x hx
  have hex : ∃ r > 0, r ≤ r₀ ∧ ∀ z ∈ ball x r, DifferentiableAt ℝ v z → u < ⟪w, ∇ v z⟫_ℝ := by
    by_contra hno; push Not at hno
    choose zs hzs_ball hzs_diff hzs_le using fun k : ℕ ↦
      hno (min r₀ (1 / ((k : ℝ) + 1))) (by positivity) (min_le_left _ _)
    have hzs_Ω : ∀ k, zs k ∈ Ω := fun k ↦
      hball₀ ((mem_ball.1 (hzs_ball k)).trans_le (min_le_left _ _))
    obtain ⟨q, _, φ, hφ_mono, hq_lim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) L).tendsto_subseq fun k ↦ by
        rw [mem_closedBall, dist_zero_right]
        exact norm_gradient_le_of_lipschitzOnWith hΩ.isOpen hv_lip (zs k) (hzs_Ω k)
    have hzs_lim : Tendsto (zs ∘ φ) atTop (𝓝 x) := by
      refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      filter_upwards [hφ_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop N)] with m hm
      exact (((mem_ball.1 (hzs_ball (φ m))).trans_le (min_le_right _ _)).trans_le
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm))).trans hN
    linarith [hu q (mem_reachableGradient_iff.2 ⟨zs ∘ φ, fun m ↦ ⟨hzs_Ω (φ m), hzs_diff (φ m)⟩,
      hzs_lim, hq_lim⟩), le_of_tendsto (tendsto_const_nhds.inner hq_lim)
      (Eventually.of_forall fun m ↦ hzs_le (φ m))]
  obtain ⟨r, hr, hrr₀, hr_gt⟩ := hex
  refine ⟨r / 2, half_pos hr, ?_, fun z hz ↦ hr_gt z (by rwa [two_mul, add_halves] at hz)⟩
  rw [two_mul, add_halves]; exact (ball_subset_ball hrr₀).trans hball₀

/-- At an interior point `x ∈ Ω` of an admissible domain, `upperDiff v x` is contained in
`convexHull ℝ (reachableGradient Ω v x)` for any Lipschitz semiconcave function `v`. -/
theorem upperDiff_subset_convexHull_reachableGradient {d : ℕ} {C : ℝ} {L : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsPaperDomain Ω) (hv_lip : LipschitzOnWith L v Ω)
    (hv_sc : TauCeti.IsSemiConcaveOn C Ω v) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    upperDiff v x ⊆ convexHull ℝ (reachableGradient Ω v x) := by
  intro p hp; by_contra hp_not
  have hcomp : IsCompact (convexHull ℝ (reachableGradient Ω v x)) :=
    (isCompact_reachableGradient hΩ.isOpen hv_lip x).convexHull
  obtain ⟨f, u, hfp, hfu⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (reachableGradient Ω v x)) hcomp.isClosed hp_not
  set w : EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
  have hwf : ∀ z, ⟪w, z⟫_ℝ = f z := fun z ↦ InnerProductSpace.toDual_symm_apply
  obtain ⟨q₀, hq₀⟩ := reachableGradient_nonempty hΩ hv_lip hv_sc (subset_closure hx)
  have hwp_lt : ⟪w, p⟫_ℝ < u := by rwa [hwf]
  have hu_lt : ∀ q ∈ reachableGradient Ω v x, u < ⟪w, q⟫_ℝ := fun q hq ↦ by
    rw [hwf]; exact hfu q (subset_convexHull ℝ _ hq)
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have h0 := hwp_lt; have h1 := hu_lt q₀ hq₀
    simp only [hw0, inner_zero_left] at h0 h1; linarith
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
  obtain ⟨δ, hδ, hball_Ω, hball_gt⟩ := exists_ball_inner_gt_of_hahn_banach hΩ hv_lip hx hu_lt
  set m : ℝ := (⟪w, p⟫_ℝ + u) / 2
  have hm_gt : ⟪w, p⟫_ℝ < m := by dsimp [m]; linarith
  have hm_lt : m < u := by dsimp [m]; linarith
  set η : ℝ := (m - ⟪w, p⟫_ℝ) / (2 * ‖w‖)
  have hη : 0 < η := by positivity
  obtain ⟨ρ, hρ, hball_up⟩ := Metric.mem_nhdsWithin_iff.1 ((mem_upperDiff_iff.1 hp) η hη)
  set t : ℝ := min (ρ / 2) (δ / 2) / ‖w‖
  have ht_pos : 0 < t := by positivity
  have htw_lt_ρ : t * ‖w‖ < ρ := by
    rw [show t * ‖w‖ = min (ρ / 2) (δ / 2) from div_mul_cancel₀ _ hw_pos.ne']
    exact (min_le_left _ _).trans_lt (half_lt_self hρ)
  have htw_lt_δ : t * ‖w‖ < δ := by
    rw [show t * ‖w‖ = min (ρ / 2) (δ / 2) from div_mul_cancel₀ _ hw_pos.ne']
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hxt_ball : x + t • w ∈ ball x ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact htw_lt_ρ
  have hup := hball_up ⟨hxt_ball, by simp [ht_pos.ne', hw_ne]⟩
  simp only [Set.mem_ofPred_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
    real_inner_smul_right] at hup
  have hinc_x : v (x + t • w) - v x < m * t := by
    have hη_simp : η * (t * ‖w‖) = ((m - ⟪w, p⟫_ℝ) / 2) * t := by
      simp only [η]; field_simp [hw_pos.ne']
    have hinner_comm : ⟪p, w⟫_ℝ = ⟪w, p⟫_ℝ := real_inner_comm w p
    nlinarith
  have hcont_diff : ContinuousAt (fun y ↦ v (y + t • w) - v y) x := by
    have hx_t_Ω : x + t • w ∈ Ω := hball_Ω (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      linarith)
    exact ((hv_lip.continuousOn.continuousAt (hΩ.isOpen.mem_nhds hx_t_Ω)).comp_of_eq
      ((continuous_id.add continuous_const).continuousAt) (by simp)).sub
      (hv_lip.continuousOn.continuousAt (hΩ.isOpen.mem_nhds hx))
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ :=
    Metric.eventually_nhds_iff.1 (hcont_diff.tendsto.eventually (Iio_mem_nhds hinc_x))
  set δ₂ : ℝ := min δ δ₁; have hδ₂ : 0 < δ₂ := lt_min hδ hδ₁
  set D : Set (EuclideanSpace ℝ (Fin d)) := {z ∈ Ω | ¬ DifferentiableAt ℝ v z}
  have hD_null : volume D = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hv_sc.ae_existsUnique_isSymmetric_isLittleO (μ := volume) hΩ.isOpen]
      with z hz hDz
    exact hDz.2 (hz hDz.1).1
  obtain ⟨N, hDN, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hD_null
  set S : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {q | q.1 + q.2 • w ∈ N}
  have hS_meas : MeasurableSet S :=
    hN_meas.preimage (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
  have hS_zero : (volume.prod (volume : Measure ℝ)) S = 0 := by
    rw [Measure.prod_apply_symm hS_meas]
    have hslice : ∀ s : ℝ, (volume : Measure (EuclideanSpace ℝ (Fin d)))
        ((fun y ↦ (y, s)) ⁻¹' S) = 0 := fun s ↦
      ((measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (s • w)).measure_preimage hN_meas.nullMeasurableSet).trans hN_zero
    simp_rw [hslice, lintegral_zero]
  have hae_prod : ∀ᵐ q ∂(volume.prod (volume : Measure ℝ)), q.1 + q.2 • w ∉ N :=
    ae_iff.2 (by
      have heq : {a : EuclideanSpace ℝ (Fin d) × ℝ | ¬a.1 + a.2 • w ∉ N} = S := by
        ext a; simp [S]
      rw [heq]; exact hS_zero)
  have hae_y : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ᵐ s ∂(volume : Measure ℝ), y + s • w ∉ N :=
    Measure.ae_ae_of_ae_prod hae_prod
  obtain ⟨y, hy_ball, hy_ae⟩ : ∃ y ∈ ball x δ₂, ∀ᵐ s ∂(volume : Measure ℝ), y + s • w ∉ N := by
    by_contra hno; push Not at hno
    have hsub : ball x δ₂ ⊆ {y | ¬ ∀ᵐ s ∂(volume : Measure ℝ), y + s • w ∉ N} := hno
    exact (isOpen_ball.measure_ne_zero volume ⟨x, mem_ball_self hδ₂⟩)
      (measure_mono_null hsub (ae_iff.1 hae_y))
  have hy_seg : ∀ s ∈ Icc (0 : ℝ) t, y + s • w ∈ ball x (2 * δ) := fun s hs ↦ by
    rw [mem_ball]
    calc dist (y + s • w) x ≤ dist (y + s • w) y + dist y x := dist_triangle _ _ _
      _ = s * ‖w‖ + dist y x := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      _ ≤ t * ‖w‖ + dist y x := by gcongr; exact hs.2
      _ < δ + δ := add_lt_add htw_lt_δ ((mem_ball.1 hy_ball).trans_le (min_le_left _ _))
      _ = 2 * δ := by ring
  set g : ℝ → ℝ := fun s ↦ v (y + s • w)
  have hg_lip : LipschitzOnWith (L * ‖w‖₊) g (uIcc 0 t) := by
    rw [uIcc_of_le ht_pos.le]
    refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
    have hd := hv_lip.dist_le_mul _ (hball_Ω (hy_seg s₁ hs₁)) _ (hball_Ω (hy_seg s₂ hs₂))
    have hdiff : dist (y + s₁ • w) (y + s₂ • w) = ‖w‖ * dist s₁ s₂ := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
        Real.dist_eq, mul_comm]
    rw [hdiff] at hd; rw [NNReal.coe_mul, coe_nnNorm]; linarith [hd]
  have hg_ac := hg_lip.absolutelyContinuousOnInterval
  have hg_deriv_ae : ∀ᵐ s ∂(volume.restrict (Icc 0 t)), u ≤ deriv g s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hy_ae] with s hs hsN
    have hs_ball := hy_seg s hs
    have hs_diff : DifferentiableAt ℝ v (y + s • w) := by
      by_contra hnd; exact hsN (hDN ⟨hball_Ω hs_ball, hnd⟩)
    have hline : HasDerivAt (fun t : ℝ ↦ y + t • w) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_add y
    have hdg0 := hs_diff.hasGradientAt.hasFDerivAt.comp_hasDerivAt s hline
    have hdg : HasDerivAt g ⟪∇ v (y + s • w), w⟫_ℝ s := by
      simpa [g, Function.comp_def, InnerProductSpace.toDual_apply_apply] using hdg0
    rw [hdg.deriv, real_inner_comm]; exact (hball_gt (y + s • w) hs_ball hs_diff).le
  have hint_le : u * t ≤ g t - g 0 := by
    have hconst : ∫ _ in (0 : ℝ)..t, u = u * t := by simp [smul_eq_mul, mul_comm]
    rw [← hconst, ← hg_ac.integral_deriv_eq_sub]
    exact intervalIntegral.integral_mono_ae_restrict ht_pos.le
      intervalIntegrable_const hg_ac.intervalIntegrable_deriv hg_deriv_ae
  have hgt_lt : g t - g 0 < m * t := by
    simpa [g] using hδ₁_sub ((mem_ball.1 hy_ball).trans_le (min_le_right _ _))
  nlinarith

/-- **Clarke–Cannarsa–Sinestrari convex-hull representation**: at every interior point `x ∈ Ω` of
an admissible domain, the upper differential of a Lipschitz semiconcave function equals the convex
hull of its reachable gradients (`D^+ v(x) = co D^* v(x)`). -/
theorem upperDiff_eq_convexHull_reachableGradient {d : ℕ} {C : ℝ} {L : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsPaperDomain Ω) (hv_lip : LipschitzOnWith L v Ω)
    (hv_sc : TauCeti.IsSemiConcaveOn C Ω v) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    upperDiff v x = convexHull ℝ (reachableGradient Ω v x) :=
  Subset.antisymm (upperDiff_subset_convexHull_reachableGradient hΩ hv_lip hv_sc hx)
    (convexHull_reachableGradient_subset_upperDiff hΩ.isOpen hΩ.convex hv_sc hx)

end UpperDiffHull

/-! ### Viscosity HJB evaluation and Corollary 3.1 -/

section ViscosityHJB

/-- Viscosity solution of the first-order PDE `F(x, ∇ v(x)) = 0` on `Ω` tested against `C¹`
functions touching `v` from above and below via `TauCeti.PDE.TouchesFromAboveOn` and
`TauCeti.PDE.TouchesFromBelowOn`. -/
def IsViscosityFirstOrderSolOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Ω : Set E) (F : E → E → ℝ) (v : E → ℝ) : Prop :=
  (∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 1 φ x →
    TauCeti.PDE.TouchesFromAboveOn Ω v φ x → F x (∇ φ x) ≤ 0) ∧
  (∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 1 φ x →
    TauCeti.PDE.TouchesFromBelowOn Ω v φ x → 0 ≤ F x (∇ φ x))

/-- Definitional unfolding of `IsViscosityFirstOrderSolOn`. -/
theorem isViscosityFirstOrderSolOn_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (Ω : Set E) (F : E → E → ℝ) (v : E → ℝ) :
    IsViscosityFirstOrderSolOn Ω F v =
      ((∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 1 φ x →
        TauCeti.PDE.TouchesFromAboveOn Ω v φ x → F x (∇ φ x) ≤ 0) ∧
      (∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 1 φ x →
        TauCeti.PDE.TouchesFromBelowOn Ω v φ x → 0 ≤ F x (∇ φ x))) := rfl

/-- Characterization of `IsViscosityFirstOrderSolOn`. -/
@[simp, grind =]
theorem isViscosityFirstOrderSolOn_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {F : E → E → ℝ} {v : E → ℝ} :
    IsViscosityFirstOrderSolOn Ω F v ↔
      (∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 1 φ x →
        TauCeti.PDE.TouchesFromAboveOn Ω v φ x → F x (∇ φ x) ≤ 0) ∧
      (∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 1 φ x →
        TauCeti.PDE.TouchesFromBelowOn Ω v φ x → 0 ≤ F x (∇ φ x)) := Iff.rfl

/-- Viscosity solution of a first-order Hamilton–Jacobi equation `H(∇ v(x), v(x)) = 0` on `Ω`,
tested against `C¹` functions touching `v` from above and below. -/
def IsViscosityFirstOrderHJSolOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Ω : Set E) (H : E → ℝ → ℝ) (v : E → ℝ) : Prop :=
  IsViscosityFirstOrderSolOn Ω (fun x p ↦ H p (v x)) v

/-- Definitional unfolding of `IsViscosityFirstOrderHJSolOn`. -/
theorem isViscosityFirstOrderHJSolOn_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (Ω : Set E) (H : E → ℝ → ℝ) (v : E → ℝ) :
    IsViscosityFirstOrderHJSolOn Ω H v =
      IsViscosityFirstOrderSolOn Ω (fun x p ↦ H p (v x)) v := rfl

@[simp, grind =]
theorem isViscosityFirstOrderHJSolOn_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {H : E → ℝ → ℝ} {v : E → ℝ} :
    IsViscosityFirstOrderHJSolOn Ω H v ↔
      IsViscosityFirstOrderSolOn Ω (fun x p ↦ H p (v x)) v := Iff.rfl

/-- Subsolution bridge to `TauCeti.PDE.tfae_viscositySubsolution`. -/
theorem IsViscosityFirstOrderSolOn.to_tfae_subsolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {F : E → E → ℝ} {v : E → ℝ}
    (hF : Continuous (fun q : E × E ↦ F q.1 q.2))
    (hsol : IsViscosityFirstOrderSolOn Ω F v) :
    ∀ x ∈ Ω, ∀ p : E, ∀ X : E →L[ℝ] E,
      (p, X) ∈ TauCeti.PDE.closedUpperSemijet Ω v x → F x p ≤ 0 := by
  let F' : E → ℝ → E → (E →L[ℝ] E) → ℝ := fun x _ p _ ↦ F x p
  have hF' : Continuous fun q : E × ℝ × E × (E →L[ℝ] E) ↦ F' q.1 q.2.1 q.2.2.1 q.2.2.2 :=
    hF.comp (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have h1 : ∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x →
      TauCeti.PDE.TouchesFromAboveOn Ω v φ x →
      F' x (v x) (∇ φ x) (TauCeti.hessianOperator φ x) ≤ 0 := fun x hx φ hφ ht ↦
    hsol.1 x hx φ (hφ.of_le (by simp)) ht
  exact ((TauCeti.PDE.tfae_viscositySubsolution (Ω := Ω) (u := v) hF').out 1 4).1 h1

/-- Supersolution bridge to `TauCeti.PDE.tfae_viscositySupersolution`. -/
theorem IsViscosityFirstOrderSolOn.to_tfae_supersolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {F : E → E → ℝ} {v : E → ℝ}
    (hF : Continuous (fun q : E × E ↦ F q.1 q.2))
    (hsol : IsViscosityFirstOrderSolOn Ω F v) :
    ∀ x ∈ Ω, ∀ p : E, ∀ X : E →L[ℝ] E,
      (p, X) ∈ TauCeti.PDE.closedLowerSemijet Ω v x → 0 ≤ F x p := by
  let F' : E → ℝ → E → (E →L[ℝ] E) → ℝ := fun x _ p _ ↦ F x p
  have hF' : Continuous fun q : E × ℝ × E × (E →L[ℝ] E) ↦ F' q.1 q.2.1 q.2.2.1 q.2.2.2 :=
    hF.comp (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have h1 : ∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x →
      TauCeti.PDE.TouchesFromBelowOn Ω v φ x →
      0 ≤ F' x (v x) (∇ φ x) (TauCeti.hessianOperator φ x) := fun x hx φ hφ ht ↦
    hsol.2 x hx φ (hφ.of_le (by simp)) ht
  exact ((TauCeti.PDE.tfae_viscositySupersolution (Ω := Ω) (u := v) hF').out 1 4).1 h1

private lemma exists_decreasing_err_radii {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : E → ℝ) (x : E) (hr0 : r x = 0) (hr_deriv : HasFDerivAt r (0 : E →L[ℝ] ℝ) x) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ (∀ n, δ (n + 1) ≤ δ n / 2) ∧
      ∀ n, ∀ y ∈ ball x (δ n), |r y| ≤ (1 / ((2 : ℝ) ^ (n + 2))) * ‖y - x‖ := by
  choose ρ hρ_pos hρ_bd using fun n : ℕ ↦ show ∃ ρ > 0, ∀ y ∈ ball x ρ,
      |r y| ≤ (1 / ((2 : ℝ) ^ (n + 2))) * ‖y - x‖ from by
    obtain ⟨ρ, hρ, hbd⟩ := Metric.mem_nhds_iff.1
      (hr_deriv.isLittleO.bound (show (0 : ℝ) < 1 / ((2 : ℝ) ^ (n + 2)) by positivity))
    exact ⟨ρ, hρ, fun y hy ↦ by simpa [hr0, Real.norm_eq_abs] using hbd hy⟩
  let δ : ℕ → ℝ := Nat.rec (ρ 0) fun n d_n ↦ min (d_n / 2) (ρ (n + 1))
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by
    induction n with | zero => exact hρ_pos 0 | succ n ih => exact lt_min (half_pos ih) (hρ_pos _)
  have hδ_le_ρ : ∀ n, δ n ≤ ρ n := fun n ↦ by
    cases n with | zero => exact le_rfl | succ n => exact min_le_right _ _
  exact ⟨δ, hδ_pos, fun n ↦ min_le_left _ _, fun n y hy ↦
    hρ_bd n y (ball_subset_ball (hδ_le_ρ n) hy)⟩

private lemma exists_contDiff_one_envelope_of_hasFDerivAt_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : E → ℝ} {x : E} (hr0 : r x = 0) (hr_deriv : HasFDerivAt r (0 : E →L[ℝ] ℝ) x) :
    ∃ ψ : E → ℝ, ContDiff ℝ 1 ψ ∧ ψ x = 0 ∧ fderiv ℝ ψ x = 0 ∧
      ∀ᶠ y in 𝓝 x, |r y| ≤ ψ y := by
  obtain ⟨δ, hδ_pos, hδ_half, hδ_bd⟩ := exists_decreasing_err_radii r x hr0 hr_deriv
  let η : ℝ → ℝ := fun t ↦ ∑' n : ℕ, (1 / (2 : ℝ) ^ n) * Real.smoothTransition (t / δ (n + 1))
  have hη_bd : ∀ n t, ‖(1 / (2 : ℝ) ^ n) * Real.smoothTransition (t / δ (n + 1))‖ ≤
      (1 / 2 : ℝ) ^ n := fun n t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg zero_le_one (by positivity)),
      abs_of_nonneg (Real.smoothTransition.nonneg _), one_div_pow]
    exact mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)
  have hη_sum : ∀ t, Summable fun n : ℕ ↦
      (1 / (2 : ℝ) ^ n) * Real.smoothTransition (t / δ (n + 1)) := fun t ↦
    Summable.of_norm_bounded summable_geometric_two (fun n ↦ hη_bd n t)
  have hη_cont : Continuous η := continuous_tsum (fun n ↦ continuous_const.mul
    (Real.smoothTransition.continuous.comp (continuous_id.div_const _)))
    summable_geometric_two hη_bd
  have hη_nonneg : ∀ t, 0 ≤ η t := fun t ↦
    tsum_nonneg fun n ↦ mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
  have hη_zero : η 0 = 0 := by simp [η, Real.smoothTransition.zero]
  let h : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, η t
  have hh_deriv : ∀ s, HasDerivAt h (η s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hη_cont.intervalIntegrable 0 s)
      (hη_cont.stronglyMeasurableAtFilter _ _) hη_cont.continuousAt
  have hh_zero : h 0 = 0 := by simp [h]
  let ψ : E → ℝ := fun y ↦ h ‖y - x‖
  have hψ_x : HasFDerivAt ψ (0 : E →L[ℝ] ℝ) x := by
    rw [hasFDerivAt_iff_isLittleO]; refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    obtain ⟨ρ, hρ, hρ_lt⟩ := Metric.eventually_nhds_iff.1
      ((hη_cont.tendsto 0).eventually (Iio_mem_nhds (by rwa [hη_zero])))
    filter_upwards [Metric.ball_mem_nhds x hρ] with y hy
    have hbd_int : ∀ t ∈ Icc (0 : ℝ) ‖y - x‖, η t ≤ ε := fun t ht ↦
      (hρ_lt (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
                 exact ht.2.trans_lt (by simpa [dist_eq_norm] using hy))).le
    have h0 : 0 ≤ ∫ t in (0 : ℝ)..‖y - x‖, η t :=
      intervalIntegral.integral_nonneg (norm_nonneg (y - x)) fun t _ ↦ hη_nonneg t
    have hle := intervalIntegral.integral_mono_on (norm_nonneg (y - x))
      (hη_cont.intervalIntegrable (μ := volume) 0 ‖y - x‖)
      (intervalIntegrable_const (μ := volume)) hbd_int
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hle
    change ψ y ≤ ε * ‖y - x‖ at hle
    dsimp only [ψ]
    rw [sub_self, norm_zero, hh_zero, zero_apply, sub_zero, sub_zero,
      Real.norm_eq_abs, abs_of_nonneg h0]
    exact hle
  have hnorm_fderiv : ∀ {y : E}, y ≠ x →
      HasFDerivAt (fun z : E ↦ ‖z - x‖) (‖y - x‖⁻¹ • innerSL ℝ (y - x)) y := fun {y} hyx ↦ by
    have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
    have hsq0 : ((fun z : E ↦ ‖z‖ ^ 2) ∘ fun z : E ↦ z - x) y ≠ 0 := by
      simp only [Function.comp_def]; positivity
    have hsq := ((hasStrictFDerivAt_norm_sq (y - x)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const x)).sqrt hsq0
    rw [show (fun z : E ↦ ‖z - x‖) = fun z ↦ Real.sqrt (((fun w ↦ ‖w‖ ^ 2) ∘ fun w ↦ w - x) z)
      from funext fun z ↦ (Real.sqrt_sq (norm_nonneg _)).symm]
    refine hsq.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Function.comp_def, id_eq]
    rw [Real.sqrt_sq hpos.le]; field_simp [hpos.ne']
  have hψ_ne : ∀ {y : E}, y ≠ x →
      HasFDerivAt ψ ((η ‖y - x‖ * ‖y - x‖⁻¹) • innerSL ℝ (y - x)) y := fun {y} hyx ↦ by
    change HasFDerivAt (h ∘ fun z ↦ ‖z - x‖) _ y
    refine ((hh_deriv ‖y - x‖).comp_hasFDerivAt y (hnorm_fderiv hyx)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hψ_diff : Differentiable ℝ ψ := fun y ↦ by
    by_cases h : y = x
    · exact h ▸ hψ_x.differentiableAt
    · exact (hψ_ne h).differentiableAt
  have hψ_cd : ContDiff ℝ 1 ψ := by
    rw [contDiff_one_iff_fderiv]; refine ⟨hψ_diff, continuous_iff_continuousAt.2 fun y₀ ↦ ?_⟩
    by_cases hyx : y₀ = x
    · subst hyx
      refine Metric.continuousAt_iff.2 fun ε hε ↦ ?_
      have hev := ((hη_cont.comp (continuous_id.sub
        (continuous_const : Continuous fun _ : E ↦ y₀)).norm).tendsto y₀).eventually
        (Iio_mem_nhds (by simpa [hη_zero] using hε))
      obtain ⟨r, hr, hr_lt⟩ := Metric.eventually_nhds_iff.1 hev
      refine ⟨r, hr, fun {y} hy ↦ ?_⟩
      rw [dist_eq_norm, hψ_x.fderiv, sub_zero]
      by_cases hy0 : y = y₀
      · subst hy0; simpa [hψ_x.fderiv] using hε
      · rw [(hψ_ne hy0).fderiv]
        have hpos : 0 < ‖y - y₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hy0)
        have hop : ‖innerSL ℝ (y - y₀)‖ ≤ ‖y - y₀‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
            rw [innerSL_apply_apply, Real.norm_eq_abs]; exact abs_real_inner_le_norm _ v
        have hbd : ‖(η ‖y - y₀‖ * ‖y - y₀‖⁻¹) • innerSL ℝ (y - y₀)‖ ≤ η ‖y - y₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hη_nonneg _) (inv_nonneg.2 hpos.le))]
          calc η ‖y - y₀‖ * ‖y - y₀‖⁻¹ * ‖innerSL ℝ (y - y₀)‖
              ≤ η ‖y - y₀‖ * ‖y - y₀‖⁻¹ * ‖y - y₀‖ :=
                mul_le_mul_of_nonneg_left hop (mul_nonneg (hη_nonneg _) (inv_nonneg.2 hpos.le))
            _ = η ‖y - y₀‖ := by field_simp [hpos.ne']
        exact hbd.trans_lt (hr_lt hy)
    · have hf_eq : fderiv ℝ ψ =ᶠ[𝓝 y₀] fun y ↦ (η ‖y - x‖ * ‖y - x‖⁻¹) • innerSL ℝ (y - x) :=
        eventually_of_mem (isOpen_ne.mem_nhds hyx) fun y hy ↦ (hψ_ne hy).fderiv
      have hsub : ContinuousAt (fun y : E ↦ y - x) y₀ :=
        (continuous_id.sub (continuous_const : Continuous fun _ : E ↦ x)).continuousAt
      have hnorm_c : ContinuousAt (fun y : E ↦ ‖y - x‖) y₀ := hsub.norm
      have hcont_rhs : ContinuousAt
          (fun y : E ↦ (η ‖y - x‖ * ‖y - x‖⁻¹) • innerSL ℝ (y - x)) y₀ :=
        ((hη_cont.continuousAt.comp hnorm_c).mul
          (hnorm_c.inv₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hyx)))).smul
          ((innerSL ℝ (E := E)).continuous.continuousAt.comp hsub)
      exact hcont_rhs.congr_of_eventuallyEq hf_eq
  have hδ_le_pow : ∀ k : ℕ, δ k ≤ δ 0 / (2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc δ (k + 1) ≤ δ k / 2 := hδ_half k
        _ ≤ (δ 0 / 2 ^ k) / 2 := by gcongr
        _ = δ 0 / 2 ^ (k + 1) := by rw [pow_succ]; ring
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hδ_pos k).le) hδ_le_pow <| by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
  refine ⟨ψ, hψ_cd, by simp [ψ, hh_zero], hψ_x.fderiv, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x (hδ_pos 1)] with y hy
  by_cases hyx : y = x
  · subst hyx; simp [hr0, ψ, hh_zero]
  set s : ℝ := ‖y - x‖
  have hs_pos : 0 < s := norm_pos_iff.2 (sub_ne_zero.2 hyx)
  have hs_lt1 : s < δ 1 := by simpa [s, dist_eq_norm] using hy
  have hex_k : ∃ k : ℕ, δ k ≤ s := (hδ_tend.eventually (Iic_mem_nhds hs_pos)).exists
  classical
  let k₀ : ℕ := Nat.find hex_k
  have hk₀_le : δ k₀ ≤ s := Nat.find_spec hex_k
  have hk₀_ne0 : k₀ ≠ 0 := fun h0 ↦ by have h := hk₀_le; rw [h0] at h; linarith [hδ_half 0]
  have hk₀_ne1 : k₀ ≠ 1 := fun h1 ↦ by have h := hk₀_le; rw [h1] at h; linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k₀ = n + 2 := ⟨k₀ - 2, by omega⟩
  have hsn2 : δ (n + 2) ≤ s := hn ▸ hk₀_le
  have hs_bd : |r y| ≤ (1 / (2 : ℝ) ^ (n + 3)) * s := by
    simpa [s, add_assoc] using hδ_bd (n + 1) y
      (by simpa [s, mem_ball, dist_eq_norm] using not_le.1 (Nat.find_min hex_k (by omega)))
  have hη_lower : ∀ t ∈ Icc (s / 2) s, (1 / (2 : ℝ) ^ (n + 2)) ≤ η t := fun t ht ↦ by
    have ht_ge : δ (n + 3) ≤ t := (hδ_half (n + 2)).trans (by linarith [ht.1, hsn2])
    have htrans := Real.smoothTransition.one_of_one_le ((one_le_div (hδ_pos (n + 3))).2 ht_ge)
    have hle := (hη_sum t).le_tsum (n + 2) fun k _ ↦
      mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
    rwa [htrans, mul_one] at hle
  have hsplit : (∫ t in (0 : ℝ)..(s / 2), η t) + (∫ t in (s / 2)..s, η t) =
      ∫ t in (0 : ℝ)..s, η t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hη_cont.intervalIntegrable 0 (s / 2)) (hη_cont.intervalIntegrable (s / 2) s)
  have hint1 : 0 ≤ ∫ t in (0 : ℝ)..(s / 2), η t :=
    intervalIntegral.integral_nonneg (by positivity : 0 ≤ s / 2) fun t _ ↦ hη_nonneg t
  have hint2 : (s / 2) * (1 / (2 : ℝ) ^ (n + 2)) ≤ ∫ t in (s / 2)..s, η t := by
    have hconst : ∫ _ in (s / 2)..s, (1 / (2 : ℝ) ^ (n + 2)) =
        (s / 2) * (1 / (2 : ℝ) ^ (n + 2)) := by simp [smul_eq_mul]; ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_const (μ := volume))
      (hη_cont.intervalIntegrable (μ := volume) (s / 2) s) hη_lower
  have hpow_eq : (s / 2) * (1 / (2 : ℝ) ^ (n + 2)) = (1 / (2 : ℝ) ^ (n + 3)) * s := by
    rw [pow_succ]; ring
  have hhs : (1 / (2 : ℝ) ^ (n + 3)) * s ≤ h s := by
    change (1 / (2 : ℝ) ^ (n + 3)) * s ≤ ∫ t in (0 : ℝ)..s, η t
    rw [← hpow_eq, ← hsplit]; linarith
  exact hs_bd.trans hhs

/-- At every differentiability point `x ∈ Ω` of a viscosity solution `v` of `F(x, ∇ v(x)) = 0` on
open `Ω`, the PDE holds classically: `F x (∇ v x) = 0`. -/
theorem isViscosityFirstOrderSolOn_eq_zero_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {F : E → E → ℝ} {v : E → ℝ}
    (hΩ : IsOpen Ω) (hsol : IsViscosityFirstOrderSolOn Ω F v) {x : E} (hx : x ∈ Ω)
    (hv : DifferentiableAt ℝ v x) : F x (∇ v x) = 0 := by
  let r : E → ℝ := fun y ↦ v y - (v x + ⟪∇ v x, y - x⟫_ℝ)
  have hlin_fderiv : fderiv ℝ (fun y : E ↦ v x + ⟪∇ v x, y - x⟫_ℝ) x = innerSL ℝ (∇ v x) :=
    (((innerSL ℝ (∇ v x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const x)).const_add (v x)).fderiv.trans (by ext w; simp)
  have hv_fderiv : fderiv ℝ v x = innerSL ℝ (∇ v x) := ContinuousLinearMap.ext fun w ↦ by
    rw [hv.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
    simp [innerSL_apply_apply]
  have hr_deriv : HasFDerivAt r (0 : E →L[ℝ] ℝ) x := by
    have h1 : HasFDerivAt (fun y : E ↦ v x + ⟪∇ v x, y - x⟫_ℝ) (innerSL ℝ (∇ v x)) x := by
      simpa using ((innerSL ℝ (∇ v x)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const x)).const_add (v x)
    have hsub := hv.hasFDerivAt.sub h1
    rw [← hv_fderiv, sub_self] at hsub; exact hsub
  obtain ⟨ψ, hψ_cd, hψ0, hψ_fderiv, hψ_bd⟩ :=
    exists_contDiff_one_envelope_of_hasFDerivAt_zero (by simp [r]) hr_deriv
  let φ_up : E → ℝ := fun y ↦ v x + ⟪∇ v x, y - x⟫_ℝ + ψ y
  let φ_lo : E → ℝ := fun y ↦ v x + ⟪∇ v x, y - x⟫_ℝ - ψ y
  have hlin_cd : ContDiff ℝ 1 (fun y : E ↦ v x + ⟪∇ v x, y - x⟫_ℝ) :=
    contDiff_const.add ((innerSL ℝ (∇ v x)).contDiff.comp (contDiff_id.sub contDiff_const))
  have hup_grad : ∇ φ_up x = ∇ v x := by
    have hfd : fderiv ℝ φ_up x = innerSL ℝ (∇ v x) := by
      change fderiv ℝ (fun y ↦ (v x + ⟪∇ v x, y - x⟫_ℝ) + ψ y) x = _
      rw [fderiv_fun_add (hlin_cd.differentiable one_ne_zero x)
        (hψ_cd.differentiable one_ne_zero x), hlin_fderiv, hψ_fderiv, add_zero]
    rw [gradient, hfd, toDual_symm_innerSL]
  have hlo_grad : ∇ φ_lo x = ∇ v x := by
    have hfd : fderiv ℝ φ_lo x = innerSL ℝ (∇ v x) := by
      change fderiv ℝ (fun y ↦ (v x + ⟪∇ v x, y - x⟫_ℝ) - ψ y) x = _
      rw [fderiv_fun_sub (hlin_cd.differentiable one_ne_zero x)
        (hψ_cd.differentiable one_ne_zero x), hlin_fderiv, hψ_fderiv, sub_zero]
    rw [gradient, hfd, toDual_symm_innerSL]
  have hnhds : 𝓝[Ω] x = 𝓝 x := nhdsWithin_eq_nhds.2 (hΩ.mem_nhds hx)
  have hsub := hsol.1 x hx φ_up (hlin_cd.add hψ_cd).contDiffAt (TauCeti.PDE.touchesFromAboveOn_iff.2
    ⟨hx, by simp [φ_up, hψ0], hnhds ▸ hψ_bd.mono fun y hy ↦ by
      have hle := (abs_le.1 hy).2; dsimp [r, φ_up] at hle ⊢; linarith⟩)
  have hsup := hsol.2 x hx φ_lo (hlin_cd.sub hψ_cd).contDiffAt (TauCeti.PDE.touchesFromBelowOn_iff.2
    ⟨hx, by simp [φ_lo, hψ0], hnhds ▸ hψ_bd.mono fun y hy ↦ by
      have hge := (abs_le.1 hy).1; dsimp [r, φ_lo] at hge ⊢; linarith⟩)
  rw [hup_grad] at hsub; rw [hlo_grad] at hsup; exact le_antisymm hsub hsup

/-- For a continuous Hamiltonian `F` and a viscosity solution `v` on open `Ω`, `F x p = 0` holds
at every `x : ℝ^d` and every reachable gradient `p ∈ reachableGradient Ω v x`. -/
theorem isViscosityFirstOrderSolOn_eq_zero_on_reachableGradient {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : IsOpen Ω)
    (hF : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F q.1 q.2))
    (hsol : IsViscosityFirstOrderSolOn Ω F v) {x : EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ reachableGradient Ω v x) : F x p = 0 := by
  obtain ⟨xs, hxs, hxlim, hglim⟩ := mem_reachableGradient_iff.1 hp
  have heq : ∀ k, F (xs k) (∇ v (xs k)) = 0 := fun k ↦
    isViscosityFirstOrderSolOn_eq_zero_of_differentiableAt hΩ hsol (hxs k).1 (hxs k).2
  have hpair : Tendsto (fun k ↦ (xs k, ∇ v (xs k))) atTop (𝓝 (x, p)) := by
    simpa [nhds_prod_eq] using hxlim.prodMk hglim
  exact tendsto_nhds_unique ((hF.tendsto (x, p)).comp hpair)
    (tendsto_const_nhds.congr fun k ↦ (heq k).symm)

/-- If `F` is continuous and convex in the gradient variable and `v` is a Lipschitz semiconcave
viscosity solution on an admissible domain `Ω`, then `F x p ≤ 0` for all `x ∈ Ω` and all
`p ∈ upperDiff v x`. -/
theorem isViscosityFirstOrderSolOn_le_zero_on_upperDiff {d : ℕ} {C : ℝ} {L : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : IsPaperDomain Ω) (hv_lip : LipschitzOnWith L v Ω)
    (hv_sc : TauCeti.IsSemiConcaveOn C Ω v)
    (hF_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F q.1 q.2))
    (hF_conv : ∀ x ∈ Ω, ConvexOn ℝ Set.univ (fun p ↦ F x p))
    (hsol : IsViscosityFirstOrderSolOn Ω F v) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ upperDiff v x) : F x p ≤ 0 := by
  rw [upperDiff_eq_convexHull_reachableGradient hΩ hv_lip hv_sc hx] at hp
  exact convexHull_min (fun q hq ↦
    (isViscosityFirstOrderSolOn_eq_zero_on_reachableGradient hΩ.isOpen hF_cont hsol hq).le)
    (by simpa using (hF_conv x hx).convex_le 0) hp

/-- Active-gradient concentration interface: under `IsPositivePartApprox`,
`IsPositivePartUpperBound`, and `HasLeftZeroGradLimit`, all probability weights concentrate at
`maxActiveIndex` and `∇ (smoothMinEnvelope (g ε) φ) x → ∇ (φ (maxActiveIndex ...)) x` as
`ε → 0⁺`. -/
theorem tendsto_gradient_smoothMinEnvelope_eq_active {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω))
    {g : ℝ → ℝ → ℝ} (hg : IsPositivePartApprox g)
    (hupper : ∀ ε > 0, IsPositivePartUpperBound (g ε)) (hleft : HasLeftZeroGradLimit g)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    let a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ φ k x
    let iHat : Fin n := maxActiveIndex hn a
    (∀ j : Fin n, Tendsto (fun ε ↦ probWeight (g ε) n j a) (𝓝[>] 0)
      (𝓝 (if j = iHat then (1 : ℝ) else 0))) ∧
    Tendsto (fun ε ↦ ∇ (smoothMinEnvelope (g ε) φ) x) (𝓝[>] 0) (𝓝 (∇ (φ iHat) x)) :=
  ⟨fun j ↦ tendsto_probWeight_indicator_maxActiveIndex hg hupper hleft hn j _,
    tendsto_gradient_smoothMinEnvelope hΩ hn hφ hg hupper hleft hx⟩

/-- When the maximal active gradient `∇ (φ (maxActiveIndex ...)) x` belongs to the reachable
gradient set of the viscosity solution `minEnvelope φ`, the Hamiltonian evaluation along
`smoothMinEnvelope (g ε) φ` converges to `0` as `ε → 0⁺`. -/
theorem tendsto_hamiltonian_smoothMinEnvelope_eq_zero {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω))
    {g : ℝ → ℝ → ℝ} (hg : IsPositivePartApprox g)
    (hupper : ∀ ε > 0, IsPositivePartUpperBound (g ε)) (hleft : HasLeftZeroGradLimit g)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F q.1 q.2))
    (hsol : IsViscosityFirstOrderSolOn Ω F (minEnvelope φ))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω)
    (hact : ∇ (φ (maxActiveIndex hn (WithLp.toLp 2 fun k ↦ φ k x))) x ∈
      reachableGradient Ω (minEnvelope φ) x) :
    Tendsto (fun ε ↦ F x (∇ (smoothMinEnvelope (g ε) φ) x)) (𝓝[>] 0) (𝓝 0) := by
  set p₀ := ∇ (φ (maxActiveIndex hn (WithLp.toLp 2 fun k ↦ φ k x))) x
  have hzero := isViscosityFirstOrderSolOn_eq_zero_on_reachableGradient hΩ.isOpen hF_cont hsol hact
  have hpair : Tendsto (fun ε ↦ (x, ∇ (smoothMinEnvelope (g ε) φ) x)) (𝓝[>] 0) (𝓝 (x, p₀)) := by
    simpa [nhds_prod_eq] using (tendsto_const_nhds (x := x)).prodMk
      (tendsto_gradient_smoothMinEnvelope hΩ hn hφ hg hupper hleft hx)
  have hlim := (hF_cont.tendsto (x, p₀)).comp hpair
  rwa [hzero] at hlim

/-- Shared Lipschitz and semiconcavity helper for `minEnvelope φ` of a finite `C²(closure Ω)`
family on an admissible domain. -/
theorem exists_lip_isSemiConcaveOn_minEnvelope {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) :
    ∃ (L : ℝ≥0) (C : ℝ), 0 < C ∧ LipschitzOnWith L (minEnvelope φ) (closure Ω) ∧
      TauCeti.IsSemiConcaveOn C Ω (minEnvelope φ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  choose M₁ hM₁ using fun i : Fin n ↦ show ∃ M₁ : ℝ, ∀ x ∈ closure Ω,
      ‖fderivWithin ℝ (φ i) (closure Ω) x‖ ≤ M₁ from by
    obtain ⟨M₁, hM₁⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
      ((hφ i).continuousOn_fderivWithin hΩ.uniqueDiffOn_closure (by norm_num)).norm
    exact ⟨M₁, fun x hx ↦ (le_abs_self _).trans (hM₁ x hx)⟩
  choose M₂ hM₂ using fun i : Fin n ↦ show ∃ M₂ : ℝ, ∀ x ∈ closure Ω,
      ‖iteratedFDerivWithin ℝ 2 (φ i) (closure Ω) x‖ ≤ M₂ from by
    obtain ⟨M₂, hM₂⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
      ((hφ i).continuousOn_iteratedFDerivWithin le_rfl hΩ.uniqueDiffOn_closure).norm
    exact ⟨M₂, fun x hx ↦ (le_abs_self _).trans (hM₂ x hx)⟩
  set L₀ := Finset.univ.sup' Finset.univ_nonempty M₁
  set C₀ := max (1 : ℝ) (Finset.univ.sup' Finset.univ_nonempty M₂)
  have hL₀_nn : 0 ≤ L₀ := (norm_nonneg _).trans
    ((hM₁ ⟨0, hn⟩ _ hΩ.closure_nonempty.some_mem).trans (Finset.le_sup' M₁ (Finset.mem_univ _)))
  obtain ⟨_, hv_lip, hv_sc⟩ := isSemiConcaveOn_of_c2_family (L := L₀.toNNReal) hΩ hφ
    (fun i x hx ↦ (Real.coe_toNNReal _ hL₀_nn).symm ▸
      (hM₁ i x hx).trans (Finset.le_sup' M₁ (Finset.mem_univ i)))
    (fun i x hx ↦ by
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn_closure
        ((hφ i).contDiffAt (mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure))
        (subset_closure hx)]
      exact (hM₂ i x (subset_closure hx)).trans
        ((Finset.le_sup' M₂ (Finset.mem_univ i)).trans
          (le_max_right (1 : ℝ) (Finset.univ.sup' Finset.univ_nonempty M₂))))
    (fun _ _ ↦ (Set.finite_range _).bddBelow) fun x _ ↦ le_antisymm
      (le_ciInf fun i ↦ minEnvelope_le φ x i)
      (le_minEnvelope hn fun i ↦ ciInf_le (Set.finite_range _).bddBelow i)
  exact ⟨L₀.toNNReal, C₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hv_lip, hv_sc⟩

/-- For Log-Sum-Exp smoothing of `minEnvelope φ`, the Hamiltonian evaluation converges to
`F x (|I|⁻¹ ∑_{i ∈ I} ∇ φ_i(x))`, which is `≤ 0` when `F` is continuous and convex in the
gradient variable, though not necessarily `0`. -/
theorem tendsto_hamiltonian_logSumExpMinEnvelope_le_zero {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω))
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F q.1 q.2))
    (hF_conv : ∀ y ∈ Ω, ConvexOn ℝ Set.univ (fun p ↦ F y p))
    (hsol : IsViscosityFirstOrderSolOn Ω F (minEnvelope φ))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    let a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ φ k x
    let I : Finset (Fin n) := activeIndices a
    let p_avg : EuclideanSpace ℝ (Fin d) := (1 / (I.card : ℝ)) • ∑ i ∈ I, ∇ (φ i) x
    Tendsto (fun ε ↦ F x (∇ (fun y ↦ logSumExpMin ε n (WithLp.toLp 2 fun k ↦ φ k y)) x))
      (𝓝[>] 0) (𝓝 (F x p_avg)) ∧ F x p_avg ≤ 0 := by
  intro a I p_avg
  have hpair : Tendsto
      (fun ε ↦ (x, ∇ (fun y ↦ logSumExpMin ε n (WithLp.toLp 2 fun k ↦ φ k y)) x))
      (𝓝[>] 0) (𝓝 (x, p_avg)) := by
    have hprod := (tendsto_const_nhds (x := x)).prodMk
      (tendsto_gradient_logSumExpMinEnvelope hΩ hn hφ hx)
    rw [← nhds_prod_eq] at hprod; exact hprod
  refine ⟨(hF_cont.tendsto (x, p_avg)).comp hpair, ?_⟩
  obtain ⟨L, C, _, hv_lip, hv_sc⟩ := exists_lip_isSemiConcaveOn_minEnvelope hΩ hn hφ
  have hmem_i : ∀ i ∈ I, ∇ (φ i) x ∈ upperDiff (minEnvelope φ) x := fun i hi ↦ by
    have hi_eq : φ i x = minEnvelope φ x := by
      simpa [a, minEnvelope_def] using ((mem_activeIndices_iff a i).1 hi).symm
    have hdiff_i := ((hφ i).mono subset_closure).differentiableOn (by norm_num) x hx
      |>.differentiableAt (hΩ.isOpen.mem_nhds hx)
    rw [mem_upperDiff_iff]; intro η hη
    filter_upwards [((hasGradientAt_iff_isLittleO.1 hdiff_i.hasGradientAt).bound hη).filter_mono
      nhdsWithin_le_nhds] with y hy
    have hle : φ i y - φ i x - ⟪∇ (φ i) x, y - x⟫_ℝ ≤ η * ‖y - x‖ := by
      simpa [Real.norm_eq_abs] using (abs_le.1 hy).2
    linarith [minEnvelope_le φ y i]
  have hcard_pos : (0 : ℝ) < I.card := Nat.cast_pos.2 (activeIndices_nonempty hn a).card_pos
  have hp_mem : p_avg ∈ upperDiff (minEnvelope φ) x := by
    have hsum := (convex_upperDiff (minEnvelope φ) x).sum_mem (t := I)
      (w := fun _ ↦ (1 / (I.card : ℝ))) (z := fun i ↦ ∇ (φ i) x) (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']) hmem_i
    simpa [p_avg, Finset.smul_sum] using hsum
  exact isViscosityFirstOrderSolOn_le_zero_on_upperDiff hΩ (hv_lip.mono subset_closure) hv_sc
    hF_cont hF_conv hsol hx hp_mem

end ViscosityHJB

end Papers.arxiv_2602_07770
