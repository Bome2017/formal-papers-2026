module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Xin, Yan Xie, Shihua Gong, "A
   Geometry-Robust Ne\v{c}as-Type Inequality for Stokes Preconditioning", arXiv:2611.11442 (v2),
   https://arxiv.org/abs/2611.11442v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.Analysis.Sobolev.VisualBoundary
public import PaperLib.Analysis.Sobolev.WeightedSpace.Local
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Mathematical Setting for the Distance-Weighted Nečas Inequality

Defines the core objects from Section 2 of Xin--Xie--Gong
(`arXiv:2611.11442v2`) on an open set `Ω ⊆ ℝ^d` (`EuclideanSpace ℝ (Fin d)`):

* `boundaryDist Ω x`: `dist(x, ∂Ω)`.
* `gradNegNorm Ω q`: `‖∇q‖_{-1,Ω}` dual to `H¹₀(Ω)^d`.
* `IsWeightedEnergy Ω φ`: membership in `ℋ_δ(Ω)`.
* `kDeltaNormSq Ω q` and `kDeltaNorm Ω q`: distance-weighted
  `K`-functional norm `‖q‖_{K_δ}`.
* `AdmitsBoundaryHardy Ω CH`: boundary Hardy inequality on `H¹₀(Ω)`.
* `norm_sobolevDivH10L_le_sobolevGradL`: the div--curl bound `‖∇·v‖_{L²} ≤ ‖∇v‖_{L²}` for
  `v ∈ H¹₀(Ω)^d`.
* `kDeltaNorm_add_const` and `eq_zero_of_mem_l2ZeroMeanSubmodule_of_kDeltaNorm_eq_zero`:
  constant-shift invariance and definiteness on `L²₀(Ω)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11442

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace WeightedSobolev
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Real

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section CoreDefinitions

variable {d : ℕ}

/-- Boundary distance `δ(x) = dist(x, ∂Ω)` on `ℝ^d`. -/
def boundaryDist (Ω : Opens (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Metric.infDist x (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Unfolding identity for `boundaryDist`. -/
theorem boundaryDist_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    boundaryDist Ω x = Metric.infDist x (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  unfold boundaryDist; rfl

/-- `boundaryDist` is everywhere nonnegative. -/
theorem boundaryDist_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ boundaryDist Ω x :=
  Metric.infDist_nonneg

/-- Strict positivity of `boundaryDist Ω x` on a proper open set `Ω`. -/
theorem boundaryDist_pos {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_proper : (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ Set.univ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    0 < boundaryDist Ω x :=
  Metric.infDist_frontier_pos Ω.isOpen hΩ_proper hx

/-- On a bounded open set in `ℝ^d` (`0 < d`), `boundaryDist` is strictly positive on `Ω`. -/
theorem boundaryDist_pos_of_isBounded (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    0 < boundaryDist Ω x := by
  have hproper : (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ Set.univ := by
    intro hu
    have hbu : IsBounded (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := hu ▸ hΩ_bdd
    obtain ⟨R, hR⟩ := hbu.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    have hmem := hR (Set.mem_univ (EuclideanSpace.single ⟨0, hd⟩ (|R| + 1)))
    rw [mem_closedBall, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at hmem
    linarith [le_abs_self R]
  exact boundaryDist_pos hproper hx

/-- `boundaryDist Ω` is `1`-Lipschitz on `ℝ^d`. -/
theorem abs_boundaryDist_sub_le (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) :
    |boundaryDist Ω x - boundaryDist Ω y| ≤ dist x y := by
  by_cases hfr : (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))).Nonempty
  · have h1 : boundaryDist Ω x ≤ boundaryDist Ω y + dist x y := by
      simpa [boundaryDist, add_comm] using
        (Metric.infDist_le_infDist_add_dist (x := x) (y := y)
          (s := frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    have h2 : boundaryDist Ω y ≤ boundaryDist Ω x + dist x y := by
      simpa [boundaryDist, dist_comm, add_comm] using
        (Metric.infDist_le_infDist_add_dist (x := y) (y := x)
          (s := frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    rw [abs_sub_le_iff]
    exact ⟨sub_le_iff_le_add'.mpr h1, sub_le_iff_le_add'.mpr h2⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hfr
    simp [boundaryDist, hfr, dist_nonneg]

/-- `boundaryDist Ω` is continuous on `ℝ^d`. -/
theorem continuous_boundaryDist (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Continuous (boundaryDist Ω) :=
  Metric.continuous_infDist_pt _

/-- Any point within distance `< boundaryDist Ω x` of `x ∈ Ω` belongs to `Ω`. -/
theorem ball_subset_of_le_boundaryDist {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {r : ℝ} (hr : r ≤ boundaryDist Ω x) :
    Metric.ball x r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  Metric.ball_subset_of_le_infDist_frontier Ω.isOpen hx hr

/-- Helper embedding a vector of scalar `W¹'²₀(Ω)` components into `SobolevH10Vec Ω`. -/
def sobolevH10VecOfTest (Ω : Opens (EuclideanSpace ℝ (Fin d))) (φ : Fin d → 𝓓(Ω, ℝ)) :
    SobolevH10Vec Ω :=
  WithLp.toLp 2 (fun i : Fin d ↦
    ⟨W1p.ofTestFunctionₗ volume Ω 2 (φ i), W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ i)⟩)

@[simp]
theorem sobolevH10VecOfTest_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (φ : Fin d → 𝓓(Ω, ℝ)) (i : Fin d) :
    sobolevH10VecOfTest Ω φ i =
      ⟨W1p.ofTestFunctionₗ volume Ω 2 (φ i), W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ i)⟩ := by
  unfold sobolevH10VecOfTest; rfl

/-- Test-function vector fields are dense in `SobolevH10Vec Ω`. -/
theorem denseRange_sobolevH10VecOfTest (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    DenseRange (sobolevH10VecOfTest Ω) := by
  intro u
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨sobolevH10VecOfTest Ω Fin.elim0, ⟨Fin.elim0, rfl⟩, ?_⟩
    have hu0 : u = sobolevH10VecOfTest Ω Fin.elim0 := PiLp.ext fun i ↦ Fin.elim0 i
    simpa [hu0] using hε
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    have : Nonempty (Fin d) := ⟨⟨0, hdpos⟩⟩
    have hcomp : ∀ i : Fin d, ∃ ψ : 𝓓(Ω, ℝ),
        dist (u i) ⟨W1p.ofTestFunctionₗ volume Ω 2 ψ,
          W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩ < ε / Real.sqrt d := by
      intro i
      have hmem : ((u i : W1p0 volume Ω 2) : W1p volume Ω 2) ∈
          closure (Set.range (W1p.ofTestFunctionₗ (mu := (volume : Measure _)) Ω 2)) := by
        rw [← coe_w1p0Submodule]
        exact (u i).2
      have hδ : 0 < ε / Real.sqrt d := div_pos hε (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hdpos))
      obtain ⟨w, hw_range, hw_dist⟩ := Metric.mem_closure_iff.mp hmem (ε / Real.sqrt d) hδ
      rcases hw_range with ⟨ψ, rfl⟩
      exact ⟨ψ, hw_dist⟩
    choose ψ hψ using hcomp
    refine ⟨sobolevH10VecOfTest Ω ψ, ⟨ψ, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, PiLp.norm_sq_eq_of_L2]
    have hsum : (∑ i : Fin d, ‖u i - sobolevH10VecOfTest Ω ψ i‖ ^ 2) <
        ∑ _i : Fin d, (ε / Real.sqrt d) ^ 2 := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
      rw [← dist_eq_norm]
      exact pow_lt_pow_left₀ (hψ i) dist_nonneg (by norm_num)
    refine hsum.trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
      Real.sq_sqrt (Nat.cast_nonneg d)]
    have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    field_simp [hdne]

end CoreDefinitions

section DivCurlEstimate

variable {d : ℕ}

private lemma testFunction_finset_sum_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} (s : Finset ι) (f : ι → 𝓓(Ω, ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    ((∑ i ∈ s, f i : 𝓓(Ω, ℝ)) : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∑ i ∈ s, (f i : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma lp_finset_sum_ae {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ]
      fun x ↦ ∑ i ∈ s, (f i : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [Finset.sum_empty, hx, Pi.zero_apply, Finset.sum_empty]
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [Finset.sum_insert ha, hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

private def testVecCoordCLM {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : Fin d → 𝓓(Ω, ℝ)) : 𝓓(Ω, EuclideanSpace ℝ (Fin d)) :=
  ∑ i : Fin d, TestFunction.postcompCLM
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))) (φ i)

private lemma divergence_testVecCoordCLM {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : Fin d → 𝓓(Ω, ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    TestFunction.divergenceCLM (testVecCoordCLM φ) x =
      ∑ i : Fin d, lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single i (1 : ℝ)) := by
  unfold testVecCoordCLM
  rw [map_sum, testFunction_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TestFunction.divergenceCLM_postcompCLM_toSpanSingleton,
    TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivCLM_apply_of_le le_top]

private lemma sobolevDivH10L_ofTest {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : Fin d → 𝓓(Ω, ℝ)) :
    sobolevDivH10L (sobolevH10VecOfTest Ω φ) =
      testFunctionLp (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) 2
        (TestFunction.divergenceCLM (testVecCoordCLM φ)) := by
  rw [sobolevDivH10L_apply, sobolevDivL_apply]
  simp_rw [sobolevH10VecInclL_apply]
  apply Lp.ext
  have hsum_ae := lp_finset_sum_ae (Finset.univ : Finset (Fin d)) (fun i : Fin d ↦
    w1pPartialDerivL i ((sobolevH10VecOfTest Ω φ i : W1p0 volume Ω 2) : W1p volume Ω 2))
  have hcomp_ae : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict Ω,
      (w1pPartialDerivL i ((sobolevH10VecOfTest Ω φ i : W1p0 volume Ω 2) :
        W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) x =
      lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i (1 : ℝ)) := by
    intro i
    have hp := w1pPartialDerivL_apply_ae i
      ((sobolevH10VecOfTest Ω φ i : W1p0 volume Ω 2) : W1p volume Ω 2)
    have hgr := W1p.gradient_ofTestFunctionₗ (mu := (volume : Measure _)) (Omega := Ω) (p := 2)
      (φ i)
    have hg_ae : ∀ᵐ x ∂volume.restrict Ω,
        W1p.gradient ((sobolevH10VecOfTest Ω φ i : W1p0 volume Ω 2) : W1p volume Ω 2) x =
          _root_.gradient (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      change ∀ᵐ x ∂volume.restrict Ω,
        W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 (φ i)) x = _
      rw [hgr]
      exact gradientTestFunctionLp_apply_ae 2 (φ i)
    filter_upwards [hp, hg_ae] with x hpx hgx
    rw [hpx, hgx, inner_gradient_left]
    exact ((φ i).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv.symm
  filter_upwards [hsum_ae, ae_all_iff.2 hcomp_ae,
    testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2
      (TestFunction.divergenceCLM (testVecCoordCLM φ))] with x h1 h2 h3
  rw [h1, h3, divergence_testVecCoordCLM]
  exact Finset.sum_congr rfl fun i _ ↦ h2 i

private lemma lineDeriv_eq_coe_lineDerivCLM {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (f : 𝓓(Ω, ℝ)) (v : EuclideanSpace ℝ (Fin d)) :
    (fun x ↦ lineDeriv ℝ (f : EuclideanSpace ℝ (Fin d) → ℝ) x v) =
      ((TestFunction.lineDerivCLM ℝ v f : 𝓓(Ω, ℝ)) : EuclideanSpace ℝ (Fin d) → ℝ) :=
  (TestFunction.coe_lineDerivCLM f v).symm

private lemma integral_lineDeriv_mul_comm {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (f g : 𝓓(Ω, ℝ)) (v w : EuclideanSpace ℝ (Fin d)) :
    ∫ x, lineDeriv ℝ (f : EuclideanSpace ℝ (Fin d) → ℝ) x v *
        lineDeriv ℝ (g : EuclideanSpace ℝ (Fin d) → ℝ) x w =
      ∫ x, lineDeriv ℝ (f : EuclideanSpace ℝ (Fin d) → ℝ) x w *
        lineDeriv ℝ (g : EuclideanSpace ℝ (Fin d) → ℝ) x v := by
  let gv : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ v g
  let gw : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ w g
  have hw_gw := hasWeakFDerivOn_iff.mp (hasWeakFDerivOn_testFunction (μ := volume) gw) v
  have hw_gv := hasWeakFDerivOn_iff.mp (hasWeakFDerivOn_testFunction (μ := volume) gv) w
  have hibp1 := (hasWeakLineDerivOn_iff_testFunction.mp hw_gw).2.2.2 f
  have hibp2 := (hasWeakLineDerivOn_iff_testFunction.mp hw_gv).2.2.2 f
  have hsymm : ∀ x,
      ⟪_root_.gradient (gw : EuclideanSpace ℝ (Fin d) → ℝ) x, v⟫_ℝ =
        ⟪_root_.gradient (gv : EuclideanSpace ℝ (Fin d) → ℝ) x, w⟫_ℝ := by
    intro x
    rw [inner_gradient_left, inner_gradient_left]
    have h2 : ContDiffAt ℝ 2 (g : EuclideanSpace ℝ (Fin d) → ℝ) x :=
      (g.contDiff.contDiffAt).of_le (by simp)
    have hsym := h2.isSymmSndFDerivAt (by norm_num)
    have hl : ∀ u₁ u₂ : EuclideanSpace ℝ (Fin d),
        fderiv ℝ (TestFunction.lineDerivCLM ℝ u₁ g : 𝓓(Ω, ℝ)) x u₂ =
          fderiv ℝ (fderiv ℝ (g : EuclideanSpace ℝ (Fin d) → ℝ)) x u₂ u₁ := by
      intro u₁ u₂
      have hfd : ((TestFunction.lineDerivCLM ℝ u₁ g : 𝓓(Ω, ℝ)) :
          EuclideanSpace ℝ (Fin d) → ℝ) =
          fun y ↦ fderiv ℝ (g : EuclideanSpace ℝ (Fin d) → ℝ) y u₁ := by
        funext y
        rw [TestFunction.coe_lineDerivCLM]
        exact (g.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
      rw [hfd]
      have hd1 : DifferentiableAt ℝ (fderiv ℝ (g : EuclideanSpace ℝ (Fin d) → ℝ)) x :=
        ((g.contDiff.fderiv_right (m := 1) (by simp)).differentiable (by simp)) x
      have hd2 : HasFDerivAt (fun y ↦ fderiv ℝ (g : EuclideanSpace ℝ (Fin d) → ℝ) y u₁)
          ((fderiv ℝ (fderiv ℝ (g : EuclideanSpace ℝ (Fin d) → ℝ)) x).flip u₁) x := by
        simpa using (hd1.hasFDerivAt.clm_apply (hasFDerivAt_const u₁ x))
      rw [hd2.fderiv]; rfl
    rw [hl w v, hl v w]
    exact hsym.eq v w
  have heq1 : ∫ x, lineDeriv ℝ (f : EuclideanSpace ℝ (Fin d) → ℝ) x v *
      lineDeriv ℝ (g : EuclideanSpace ℝ (Fin d) → ℝ) x w =
      -∫ x, (f : EuclideanSpace ℝ (Fin d) → ℝ) x *
        ⟪_root_.gradient (gw : EuclideanSpace ℝ (Fin d) → ℝ) x, v⟫_ℝ := by
    refine ((integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans hibp1).trans
      (congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)))
    · change _ = lineDeriv ℝ (f : EuclideanSpace ℝ (Fin d) → ℝ) x v •
        (gw : EuclideanSpace ℝ (Fin d) → ℝ) x
      rw [smul_eq_mul, TestFunction.coe_lineDerivCLM]
    · simp [smul_eq_mul, innerSL_apply_apply]
  have heq2 : ∫ x, lineDeriv ℝ (f : EuclideanSpace ℝ (Fin d) → ℝ) x w *
      lineDeriv ℝ (g : EuclideanSpace ℝ (Fin d) → ℝ) x v =
      -∫ x, (f : EuclideanSpace ℝ (Fin d) → ℝ) x *
        ⟪_root_.gradient (gv : EuclideanSpace ℝ (Fin d) → ℝ) x, w⟫_ℝ := by
    refine ((integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans hibp2).trans
      (congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)))
    · change _ = lineDeriv ℝ (f : EuclideanSpace ℝ (Fin d) → ℝ) x w •
        (gv : EuclideanSpace ℝ (Fin d) → ℝ) x
      rw [smul_eq_mul, TestFunction.coe_lineDerivCLM]
    · simp [smul_eq_mul, innerSL_apply_apply]
  rw [heq1, heq2]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hsymm x])

private lemma norm_sq_testFunctionLp_div {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : Fin d → 𝓓(Ω, ℝ)) :
    ‖testFunctionLp (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) 2
        (TestFunction.divergenceCLM (testVecCoordCLM φ))‖ ^ 2 =
      ∫ x, (∑ i : Fin d, lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single i (1 : ℝ))) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  have hae : (fun x ↦ ‖(testFunctionLp (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) 2
      (TestFunction.divergenceCLM (testVecCoordCLM φ))) x‖ ^ 2) =ᵐ[volume.restrict Ω]
      (fun x ↦ (∑ i : Fin d, lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single i (1 : ℝ))) ^ 2) := by
    filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2
      (TestFunction.divergenceCLM (testVecCoordCLM φ))] with x hx
    rw [hx, divergence_testVecCoordCLM, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hae]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    have h0 : ∀ i : Fin d, lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single i (1 : ℝ)) = 0 := fun i ↦ by
      have hsub :=
        (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i (1 : ℝ)) (φ i) :
          𝓓(Ω, ℝ)).tsupport_subset
      rw [← congrFun (TestFunction.coe_lineDerivCLM (φ i) (EuclideanSpace.single i (1 : ℝ))) x]
      exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hsub hmem)
    simp [h0]

private lemma sum_norm_sq_gradient_ofTest {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : Fin d → 𝓓(Ω, ℝ)) :
    ∑ i : Fin d, ‖W1p.gradient
        ((sobolevH10VecOfTest Ω φ i : W1p0 volume Ω 2) : W1p volume Ω 2)‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, ∫ x,
        (lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x
          (EuclideanSpace.single j (1 : ℝ))) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sum_norm_sq_w1pPartialDerivL_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  have hp := w1pPartialDerivL_apply_ae j
    ((sobolevH10VecOfTest Ω φ i : W1p0 volume Ω 2) : W1p volume Ω 2)
  have hgr := W1p.gradient_ofTestFunctionₗ (mu := (volume : Measure _)) (Omega := Ω) (p := 2)
    (φ i)
  have hg_ae : ∀ᵐ x ∂volume.restrict Ω,
      W1p.gradient ((sobolevH10VecOfTest Ω φ i : W1p0 volume Ω 2) : W1p volume Ω 2) x =
        _root_.gradient (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    change ∀ᵐ x ∂volume.restrict Ω, W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 (φ i)) x = _
    rw [hgr]
    exact gradientTestFunctionLp_apply_ae 2 (φ i)
  have hae : (fun x ↦ ‖w1pPartialDerivL j
      ((sobolevH10VecOfTest Ω φ i : W1p0 volume Ω 2) : W1p volume Ω 2) x‖ ^ 2) =ᵐ[
      volume.restrict Ω]
      (fun x ↦ (lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single j (1 : ℝ))) ^ 2) := by
    filter_upwards [hp, hg_ae] with x hpx hgx
    rw [hpx, hgx, inner_gradient_left,
      ((φ i).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hae]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    have h0 : lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single j (1 : ℝ)) = 0 := by
      have hsub :=
        (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j (1 : ℝ)) (φ i) :
          𝓓(Ω, ℝ)).tsupport_subset
      rw [← congrFun (TestFunction.coe_lineDerivCLM (φ i) (EuclideanSpace.single j (1 : ℝ))) x]
      exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hsub hmem)
    simp [h0]

private lemma norm_sobolevDivH10L_le_sobolevGradL_ofTest {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : Fin d → 𝓓(Ω, ℝ)) :
    ‖sobolevDivH10L (sobolevH10VecOfTest Ω φ)‖ ≤
      ‖sobolevGradL (sobolevH10VecInclL (sobolevH10VecOfTest Ω φ))‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sobolevDivH10L_ofTest, norm_sobolevGradL_sq_eq]
  simp_rw [sobolevH10VecInclL_apply]
  rw [norm_sq_testFunctionLp_div, sum_norm_sq_gradient_ofTest]
  have hint_prod (i j : Fin d) : Integrable (fun x ↦
      lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i (1 : ℝ)) *
      lineDeriv ℝ (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j (1 : ℝ))) := by
    let ψi : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i (1 : ℝ)) (φ i)
    let ψj : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j (1 : ℝ)) (φ j)
    have hcoe : (fun x ↦
        lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i (1 : ℝ)) *
        lineDeriv ℝ (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j (1 : ℝ))) =
        fun x ↦ (ψi : EuclideanSpace ℝ (Fin d) → ℝ) x *
          (ψj : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      funext x
      rw [congrFun (TestFunction.coe_lineDerivCLM (φ i) _) x,
        congrFun (TestFunction.coe_lineDerivCLM (φ j) _) x]
    rw [hcoe]
    exact Continuous.integrable_of_hasCompactSupport (ψi.continuous.mul ψj.continuous)
      ψi.hasCompactSupport.mul_right
  have hint_cross (i j : Fin d) : Integrable (fun x ↦
      lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j (1 : ℝ)) *
      lineDeriv ℝ (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i (1 : ℝ))) := by
    let ψi : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j (1 : ℝ)) (φ i)
    let ψj : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i (1 : ℝ)) (φ j)
    have hcoe : (fun x ↦
        lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j (1 : ℝ)) *
        lineDeriv ℝ (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i (1 : ℝ))) =
        fun x ↦ (ψi : EuclideanSpace ℝ (Fin d) → ℝ) x *
          (ψj : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      funext x
      rw [congrFun (TestFunction.coe_lineDerivCLM (φ i) _) x,
        congrFun (TestFunction.coe_lineDerivCLM (φ j) _) x]
    rw [hcoe]
    exact Continuous.integrable_of_hasCompactSupport (ψi.continuous.mul ψj.continuous)
      ψi.hasCompactSupport.mul_right
  have hint_sq (i j : Fin d) : Integrable (fun x ↦
      (lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single j (1 : ℝ))) ^ 2) := by
    let ψij : 𝓓(Ω, ℝ) :=
      TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j (1 : ℝ)) (φ i)
    have hcoe : (fun x ↦ (lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single j (1 : ℝ))) ^ 2) =
        fun x ↦ (ψij : EuclideanSpace ℝ (Fin d) → ℝ) x *
          (ψij : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      funext x; rw [sq, TestFunction.coe_lineDerivCLM]
    rw [hcoe]
    exact Continuous.integrable_of_hasCompactSupport (ψij.continuous.mul ψij.continuous)
      ψij.hasCompactSupport.mul_right
  have hexpand : ∫ x, (∑ i : Fin d, lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single i (1 : ℝ))) ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, ∫ x,
        lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i (1 : ℝ)) *
        lineDeriv ℝ (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j (1 : ℝ)) := by
    have hpt : (fun x ↦ (∑ i : Fin d, lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x
          (EuclideanSpace.single i (1 : ℝ))) ^ 2) =
        fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
          lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i (1 : ℝ)) *
          lineDeriv ℝ (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j (1 : ℝ)) := by
      funext x
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hpt]
    trans ∑ i : Fin d, ∫ x, ∑ j : Fin d,
        lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i (1 : ℝ)) *
        lineDeriv ℝ (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j (1 : ℝ))
    · exact integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_prod i j
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact integral_finsetSum Finset.univ fun j _ ↦ hint_prod i j
  have hswap_sum : (∑ i : Fin d, ∑ j : Fin d, ∫ x,
      lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i (1 : ℝ)) *
      lineDeriv ℝ (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j (1 : ℝ))) =
      ∑ i : Fin d, ∑ j : Fin d, ∫ x,
        lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j (1 : ℝ)) *
        lineDeriv ℝ (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i (1 : ℝ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact integral_lineDeriv_mul_comm (φ i) (φ j) (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)
  rw [hexpand, hswap_sum]
  have hterm_le (i j : Fin d) :
      ∫ x, lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j (1 : ℝ)) *
        lineDeriv ℝ (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i (1 : ℝ)) ≤
      (1 / 2 : ℝ) * ((∫ x, (lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x
          (EuclideanSpace.single j (1 : ℝ))) ^ 2) +
        (∫ x, (lineDeriv ℝ (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x
          (EuclideanSpace.single i (1 : ℝ))) ^ 2)) := by
    rw [← integral_add (hint_sq i j) (hint_sq j i), ← integral_const_mul]
    refine integral_mono (hint_cross i j)
      (((hint_sq i j).add (hint_sq j i)).const_mul _) fun x ↦ ?_
    nlinarith [sq_nonneg (lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single j (1 : ℝ)) -
      lineDeriv ℝ (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i (1 : ℝ)))]
  calc ∑ i : Fin d, ∑ j : Fin d, ∫ x,
        lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j (1 : ℝ)) *
        lineDeriv ℝ (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i (1 : ℝ))
      ≤ ∑ i : Fin d, ∑ j : Fin d, (1 / 2 : ℝ) *
          ((∫ x, (lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x
              (EuclideanSpace.single j (1 : ℝ))) ^ 2) +
            (∫ x, (lineDeriv ℝ (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x
              (EuclideanSpace.single i (1 : ℝ))) ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le i j
    _ = ∑ i : Fin d, ∑ j : Fin d, ∫ x,
          (lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x
            (EuclideanSpace.single j (1 : ℝ))) ^ 2 := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hcomm : (∑ i : Fin d, ∑ j : Fin d, ∫ x,
            (lineDeriv ℝ (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x
              (EuclideanSpace.single i (1 : ℝ))) ^ 2) =
            ∑ i : Fin d, ∑ j : Fin d, ∫ x,
            (lineDeriv ℝ (φ i : EuclideanSpace ℝ (Fin d) → ℝ) x
              (EuclideanSpace.single j (1 : ℝ))) ^ 2 := Finset.sum_comm
        rw [hcomm]
        ring

/-- **Div--curl inequality on `H¹₀(Ω)^d`**: `‖∇·v‖_{L²(Ω)} ≤ ‖∇v‖_{L²(Ω)}` for every
`v ∈ H¹₀(Ω)^d`. -/
theorem norm_sobolevDivH10L_le_sobolevGradL {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (v : SobolevH10Vec Ω) :
    ‖sobolevDivH10L v‖ ≤ ‖sobolevGradL (sobolevH10VecInclL v)‖ := by
  let S : Set (SobolevH10Vec Ω) :=
    {u | ‖sobolevDivH10L u‖ ≤ ‖sobolevGradL (sobolevH10VecInclL u)‖}
  have hS : IsClosed S := isClosed_le sobolevDivH10L.continuous.norm
    (sobolevGradL.comp sobolevH10VecInclL).continuous.norm
  have hsub : Set.range (sobolevH10VecOfTest Ω) ⊆ S := by
    rintro _ ⟨φ, rfl⟩
    exact norm_sobolevDivH10L_le_sobolevGradL_ofTest φ
  have hcl : closure (Set.range (sobolevH10VecOfTest Ω)) ⊆ S := hS.closure_subset_iff.mpr hsub
  rw [(denseRange_sobolevH10VecOfTest Ω).closure_eq] at hcl
  exact hcl (Set.mem_univ v)

end DivCurlEstimate

section NegativeNormAndKFunctional

variable {d : ℕ}

/-- The negative norm `‖∇q‖_{-1,Ω}` for `q ∈ L²(Ω)`. -/
def gradNegNorm (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℝ :=
  sSup {r : ℝ | ∃ v : SobolevH10Vec Ω,
    sobolevGradL (sobolevH10VecInclL v) ≠ 0 ∧
    r = |⟪q, sobolevDivH10L v⟫_ℝ| / ‖sobolevGradL (sobolevH10VecInclL v)‖}

/-- Unfolding identity for `gradNegNorm`. -/
theorem gradNegNorm_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    gradNegNorm Ω q = sSup {r : ℝ | ∃ v : SobolevH10Vec Ω,
      sobolevGradL (sobolevH10VecInclL v) ≠ 0 ∧
      r = |⟪q, sobolevDivH10L v⟫_ℝ| / ‖sobolevGradL (sobolevH10VecInclL v)‖} := by
  unfold gradNegNorm; rfl

private theorem gradNegNorm_set_bddAbove (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    BddAbove {r : ℝ | ∃ v : SobolevH10Vec Ω,
      sobolevGradL (sobolevH10VecInclL v) ≠ 0 ∧
      r = |⟪q, sobolevDivH10L v⟫_ℝ| / ‖sobolevGradL (sobolevH10VecInclL v)‖} := by
  refine ⟨‖q‖, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  have hpos : 0 < ‖sobolevGradL (sobolevH10VecInclL v)‖ := norm_pos_iff.mpr hv
  rw [div_le_iff₀ hpos]
  calc |⟪q, sobolevDivH10L v⟫_ℝ|
      ≤ ‖q‖ * ‖sobolevDivH10L v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖q‖ * ‖sobolevGradL (sobolevH10VecInclL v)‖ :=
        mul_le_mul_of_nonneg_left (norm_sobolevDivH10L_le_sobolevGradL v) (norm_nonneg q)

/-- `gradNegNorm Ω q` is nonnegative. -/
theorem gradNegNorm_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    0 ≤ gradNegNorm Ω q := by
  by_cases hne : ({r : ℝ | ∃ v : SobolevH10Vec Ω,
      sobolevGradL (sobolevH10VecInclL v) ≠ 0 ∧
      r = |⟪q, sobolevDivH10L v⟫_ℝ| / ‖sobolevGradL (sobolevH10VecInclL v)‖}).Nonempty
  · rcases hne with ⟨r, v, _, rfl⟩
    exact (div_nonneg (abs_nonneg _) (norm_nonneg _)).trans
      (le_csSup (gradNegNorm_set_bddAbove Ω q) ⟨v, ‹_›, rfl⟩)
  · rw [gradNegNorm_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- For every `v ∈ H¹₀(Ω)^d`, `|⟪q, div v⟫| ≤ ‖∇q‖_{-1,Ω} * ‖∇v‖_{L²}`. -/
theorem abs_inner_sobolevDivH10L_le (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (v : SobolevH10Vec Ω) :
    |⟪q, sobolevDivH10L v⟫_ℝ| ≤ gradNegNorm Ω q * ‖sobolevGradL (sobolevH10VecInclL v)‖ := by
  by_cases hv : sobolevGradL (sobolevH10VecInclL v) = 0
  · have hdiv : sobolevDivH10L v = 0 := by
      rw [← norm_le_zero_iff]
      exact (norm_sobolevDivH10L_le_sobolevGradL v).trans (by rw [hv, norm_zero])
    simp [hv, hdiv]
  · have hpos : 0 < ‖sobolevGradL (sobolevH10VecInclL v)‖ := norm_pos_iff.mpr hv
    rw [← div_le_iff₀ hpos]
    exact le_csSup (gradNegNorm_set_bddAbove Ω q) ⟨v, hv, rfl⟩

/-- Bound `‖∇q‖_{-1,Ω} ≤ C` from the bilinear bound `|⟪q, div v⟫| ≤ C * ‖∇v‖` for all
`v ∈ H¹₀(Ω)^d`. -/
theorem gradNegNorm_le_of_bound (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : SobolevH10Vec Ω,
      |⟪q, sobolevDivH10L v⟫_ℝ| ≤ C * ‖sobolevGradL (sobolevH10VecInclL v)‖) :
    gradNegNorm Ω q ≤ C := by
  by_cases hne : ({r : ℝ | ∃ v : SobolevH10Vec Ω,
      sobolevGradL (sobolevH10VecInclL v) ≠ 0 ∧
      r = |⟪q, sobolevDivH10L v⟫_ℝ| / ‖sobolevGradL (sobolevH10VecInclL v)‖}).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (div_le_iff₀ (norm_pos_iff.mpr hv)).2 (h v)
  · rw [gradNegNorm_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hC

/-- Unconditional upper bound `‖∇q‖_{-1,Ω} ≤ ‖q‖_{L²(Ω)}`. -/
theorem gradNegNorm_le_norm (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    gradNegNorm Ω q ≤ ‖q‖ :=
  gradNegNorm_le_of_bound Ω q (norm_nonneg q) fun v ↦
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_sobolevDivH10L_le_sobolevGradL v) (norm_nonneg q))

/-- On a bounded open domain, `sobolevGradL (sobolevH10VecInclL v) = 0` iff `v = 0`. -/
theorem sobolevGradL_sobolevH10VecInclL_eq_zero_iff
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (v : SobolevH10Vec Ω) :
    sobolevGradL (sobolevH10VecInclL v) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨C, hC, hP⟩ := poincare_sobolevH10Vec hΩ_bdd
  have h0 := hP v
  rw [h, norm_zero, zero_pow (by norm_num)] at h0
  have hv0 : ‖v‖ ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg ‖v‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hv0 (sq_nonneg _)))

/-- Membership in the natural weighted energy space `ℋ_δ(Ω)`:
`φ ∈ L²(Ω)`, `φ ∈ H¹_loc(Ω)`, and `δ ∇φ ∈ L²(Ω)^d`. -/
def IsWeightedEnergy (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  MemLp φ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
  MemW1pLoc 2 Ω φ ∧
  MemLp (fun x ↦ boundaryDist Ω x • locWeakGrad Ω φ x) 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Characterization of `IsWeightedEnergy`. -/
theorem isWeightedEnergy_iff (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsWeightedEnergy Ω φ ↔
      MemLp φ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      MemW1pLoc 2 Ω φ ∧
      MemLp (fun x ↦ boundaryDist Ω x • locWeakGrad Ω φ x) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := Iff.rfl

/-- Zero belongs to `ℋ_δ(Ω)`. -/
theorem isWeightedEnergy_zero (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    IsWeightedEnergy Ω 0 := by
  refine ⟨MemLp.zero, memW1pLoc_zero 2 Ω, ?_⟩
  have hloc : locWeakGrad Ω (fun _ ↦ (0 : ℝ)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 :=
    locWeakGrad_const_ae Ω 0
  refine MemLp.zero.ae_eq ?_
  filter_upwards [hloc] with x hx
  change (0 : EuclideanSpace ℝ (Fin d)) =
    boundaryDist Ω x • locWeakGrad Ω (fun _ ↦ (0 : ℝ)) x
  simp [hx]

/-- Constants belong to `ℋ_δ(Ω)` on a bounded open set `Ω`. -/
theorem isWeightedEnergy_const {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (c : ℝ) :
    IsWeightedEnergy Ω (fun _ ↦ c) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 hΩ_bdd.measure_lt_top.ne
  refine ⟨memLp_const c, memW1pLoc_const 2 Ω c, ?_⟩
  refine MemLp.zero.ae_eq ?_
  filter_upwards [locWeakGrad_const_ae Ω c] with x hx
  simp [hx]

/-- `ℋ_δ(Ω)` is closed under addition. -/
theorem IsWeightedEnergy.add {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsWeightedEnergy Ω φ) (hψ : IsWeightedEnergy Ω ψ) :
    IsWeightedEnergy Ω (φ + ψ) := by
  refine ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1, ?_⟩
  have hgrad : locWeakGrad Ω (φ + ψ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      locWeakGrad Ω φ + locWeakGrad Ω ψ :=
    locWeakGrad_ae_eq_of_hasWeakFDerivOn <|
      (hφ.2.1.hasWeakFDerivOn.add hψ.2.1.hasWeakFDerivOn).congr_ae_deriv
        (Eventually.of_forall fun _ ↦ by simp)
  refine (hφ.2.2.add hψ.2.2).ae_eq ?_
  filter_upwards [hgrad] with x hx
  simp [hx, smul_add]

/-- `ℋ_δ(Ω)` is closed under scalar multiplication. -/
theorem IsWeightedEnergy.const_smul {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsWeightedEnergy Ω φ) (c : ℝ) :
    IsWeightedEnergy Ω (c • φ) := by
  refine ⟨hφ.1.const_smul c, hφ.2.1.const_smul c, ?_⟩
  have hgrad : locWeakGrad Ω (c • φ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      c • locWeakGrad Ω φ :=
    locWeakGrad_ae_eq_of_hasWeakFDerivOn <|
      (hφ.2.1.hasWeakFDerivOn.const_smul c).congr_ae_deriv
        (Eventually.of_forall fun _ ↦ by simp)
  refine (hφ.2.2.const_smul c).ae_eq ?_
  filter_upwards [hgrad] with x hx
  rw [hx]
  simp only [Pi.smul_apply, smul_smul, mul_comm]

/-- Squared distance-weighted `K`-functional `‖q‖_{K_δ}^2`. -/
def kDeltaNormSq (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℝ :=
  sInf {r : ℝ | ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsWeightedEnergy Ω φ ∧
    r = (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ x) ^ 2) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2)}

/-- The distance-weighted `K`-functional norm `‖q‖_{K_δ}`. -/
def kDeltaNorm (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℝ :=
  Real.sqrt (kDeltaNormSq Ω q)

/-- Unfolding identity for `kDeltaNormSq`. -/
theorem kDeltaNormSq_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    kDeltaNormSq Ω q = sInf {r : ℝ | ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsWeightedEnergy Ω φ ∧
      r = (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ x) ^ 2) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2)} := by
  unfold kDeltaNormSq; rfl

/-- Unfolding identity for `kDeltaNorm`. -/
theorem kDeltaNorm_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    kDeltaNorm Ω q = Real.sqrt (kDeltaNormSq Ω q) := by
  unfold kDeltaNorm; rfl

private theorem kDeltaNormSq_set_nonempty (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ({r : ℝ | ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsWeightedEnergy Ω φ ∧
      r = (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ x) ^ 2) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2)}).Nonempty :=
  ⟨_, 0, isWeightedEnergy_zero Ω, rfl⟩

private theorem kDeltaNormSq_set_bddBelow (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    BddBelow {r : ℝ | ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsWeightedEnergy Ω φ ∧
      r = (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ x) ^ 2) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2)} := by
  refine ⟨0, ?_⟩
  rintro r ⟨φ, _, rfl⟩
  exact add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- `kDeltaNormSq Ω q` is nonnegative. -/
theorem kDeltaNormSq_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    0 ≤ kDeltaNormSq Ω q :=
  le_csInf (kDeltaNormSq_set_nonempty Ω q) fun _ ⟨_, _, hr⟩ ↦
    hr ▸ add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- `kDeltaNorm Ω q` is nonnegative. -/
theorem kDeltaNorm_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    0 ≤ kDeltaNorm Ω q :=
  Real.sqrt_nonneg _

/-- Any competitor `φ ∈ ℋ_δ(Ω)` bounds `‖q‖_{K_δ}^2`. -/
theorem kDeltaNormSq_le_of_isWeightedEnergy (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsWeightedEnergy Ω φ) :
    kDeltaNormSq Ω q ≤
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ x) ^ 2) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2) :=
  csInf_le (kDeltaNormSq_set_bddBelow Ω q) ⟨φ, hφ, rfl⟩

/-- Any competitor `φ ∈ ℋ_δ(Ω)` bounds `‖q‖_{K_δ}`. -/
theorem kDeltaNorm_le_sqrt_of_isWeightedEnergy (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsWeightedEnergy Ω φ) :
    kDeltaNorm Ω q ≤ Real.sqrt
      ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ x) ^ 2) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2)) :=
  Real.sqrt_le_sqrt (kDeltaNormSq_le_of_isWeightedEnergy Ω q hφ)

/-- `(kDeltaNorm Ω q)^2 = kDeltaNormSq Ω q`. -/
@[simp]
theorem sq_kDeltaNorm (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    kDeltaNorm Ω q ^ 2 = kDeltaNormSq Ω q :=
  Real.sq_sqrt (kDeltaNormSq_nonneg Ω q)

/-- `‖q‖_{K_δ} ≤ ‖q‖_{L²(Ω)}`. -/
theorem kDeltaNorm_le_norm (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    kDeltaNorm Ω q ≤ ‖q‖ := by
  have hle := kDeltaNormSq_le_of_isWeightedEnergy Ω q (isWeightedEnergy_zero Ω)
  have hloc : locWeakGrad Ω (fun _ ↦ (0 : ℝ)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 :=
    locWeakGrad_const_ae Ω 0
  have h2_ae : (fun x ↦
      ‖boundaryDist Ω x • locWeakGrad Ω (0 : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hloc] with x hx
    change ‖boundaryDist Ω x • locWeakGrad Ω (fun _ ↦ (0 : ℝ)) x‖ ^ 2 = 0
    simp [hx]
  have h2 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖boundaryDist Ω x • locWeakGrad Ω (0 : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2) = 0 := by
    rw [integral_congr_ae h2_ae, integral_zero]
  have h1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (q x - (0 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) = ‖q‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq q]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [Real.norm_eq_abs, sq_abs]
  rw [h1, h2, add_zero] at hle
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg q))

/-- Predicate asserting that `Ω` satisfies the boundary Hardy inequality `\label{eq:hardy}` with
constant `CH > 0`. -/
def AdmitsBoundaryHardy (Ω : Opens (EuclideanSpace ℝ (Fin d))) (CH : ℝ) : Prop :=
  0 < CH ∧ ∀ u : W1p0 volume Ω 2,
    Integrable (fun x ↦ (W1p.value (u : W1p volume Ω 2) x / boundaryDist Ω x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (W1p.value (u : W1p volume Ω 2) x / boundaryDist Ω x) ^ 2) ≤
      CH ^ 2 * ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2

/-- Characterization of `AdmitsBoundaryHardy`. -/
theorem admitsBoundaryHardy_iff (Ω : Opens (EuclideanSpace ℝ (Fin d))) (CH : ℝ) :
    AdmitsBoundaryHardy Ω CH ↔
      0 < CH ∧ ∀ u : W1p0 volume Ω 2,
        Integrable (fun x ↦ (W1p.value (u : W1p volume Ω 2) x / boundaryDist Ω x) ^ 2)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (W1p.value (u : W1p volume Ω 2) x / boundaryDist Ω x) ^ 2) ≤
          CH ^ 2 * ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 := Iff.rfl

end NegativeNormAndKFunctional

section KFunctionalProperties

variable {d : ℕ}

private theorem isWeightedEnergy_const_of_isFiniteMeasure
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] (c : ℝ) :
    IsWeightedEnergy Ω (fun _ ↦ c) := by
  refine ⟨memLp_const c, memW1pLoc_const 2 Ω c, ?_⟩
  refine MemLp.zero.ae_eq ?_
  filter_upwards [locWeakGrad_const_ae Ω c] with x hx
  simp [hx]

/-- Constant-shift invariance (`sec:problem`, L289-291): `‖q + c‖_{K_δ} = ‖q‖_{K_δ}` on any
finite-measure (e.g. bounded) open set `Ω`. -/
theorem kDeltaNorm_add_const {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (c : ℝ) :
    kDeltaNorm Ω (q + Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) c) =
      kDeltaNorm Ω q := by
  rw [kDeltaNorm_def, kDeltaNorm_def]
  congr 1
  let qc := q + Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) c
  have shift_eq (r₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
      (r₁ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
      (k : ℝ) (hk : (r₁ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ r₀ x + k)
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : IsWeightedEnergy Ω φ) :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (r₁ x - (φ x + k)) ^ 2) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖boundaryDist Ω x • locWeakGrad Ω (fun y ↦ φ y + k) x‖ ^ 2) =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (r₀ x - φ x) ^ 2) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2) := by
    have h1 : (fun x ↦ (r₁ x - (φ x + k)) ^ 2) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ (r₀ x - φ x) ^ 2 := by
      filter_upwards [hk] with x hx
      rw [hx]; ring
    have hgrad : locWeakGrad Ω (fun y ↦ φ y + k) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] locWeakGrad Ω φ :=
      locWeakGrad_ae_eq_of_hasWeakFDerivOn <|
        (hφ.2.1.hasWeakFDerivOn.add (memW1pLoc_const 2 Ω k).hasWeakFDerivOn).congr_ae_deriv
          ((locWeakGrad_const_ae Ω k).mono fun x hx ↦ by simp [hx])
    have h2 : (fun x ↦ ‖boundaryDist Ω x • locWeakGrad Ω (fun y ↦ φ y + k) x‖ ^ 2) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ ‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2 := by
      filter_upwards [hgrad] with x hx
      rw [hx]
    rw [integral_congr_ae h1, integral_congr_ae h2]
  have hqc_ae : (qc : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ q x + c := by
    filter_upwards [Lp.coeFn_add q
        (Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) c),
      Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) c] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2]; rfl
  have hq_ae : (q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ qc x + (-c) := by
    filter_upwards [hqc_ae] with x hx
    linarith
  refine le_antisymm ?_ ?_
  · refine le_csInf (kDeltaNormSq_set_nonempty Ω q) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    have hφc : IsWeightedEnergy Ω (fun y ↦ φ y + c) :=
      hφ.add (isWeightedEnergy_const_of_isFiniteMeasure c)
    exact (kDeltaNormSq_le_of_isWeightedEnergy Ω qc hφc).trans_eq
      (shift_eq q qc c hqc_ae φ hφ)
  · refine le_csInf (kDeltaNormSq_set_nonempty Ω qc) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    have hφc : IsWeightedEnergy Ω (fun y ↦ φ y + (-c)) :=
      hφ.add (isWeightedEnergy_const_of_isFiniteMeasure (-c))
    exact (kDeltaNormSq_le_of_isWeightedEnergy Ω q hφc).trans_eq
      (shift_eq qc q (-c) hq_ae φ hφ)

private lemma abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact sq_integral_mul_le_integral_sq_mul_integral_sq hf hg

/-- **Definiteness of `‖·‖_{K_δ}` (`sec:problem`, L292-298)**: if `Ω` is bounded and connected open
and `‖q‖_{K_δ} = 0`, then `q` is a.e. constant on `Ω`. -/
theorem eq_const_ae_of_kDeltaNorm_eq_zero (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_conn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hq : kDeltaNorm Ω q = 0) :
    ∃ c : ℝ, (q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ c := by
  have hsq0 : kDeltaNormSq Ω q = 0 := by
    have := congrArg (· ^ 2) hq
    simpa [sq_kDeltaNorm] using this
  have hseq : ∀ n : ℕ, ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsWeightedEnergy Ω φ ∧
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ x) ^ 2) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_contra hno
    push Not at hno
    have hle : 1 / ((n : ℝ) + 1) ≤ kDeltaNormSq Ω q :=
      le_csInf (kDeltaNormSq_set_nonempty Ω q) fun r ⟨φ, hφ, hr⟩ ↦ hr ▸ hno φ hφ
    linarith
  choose φ hφ_mem hφ_lt using hseq
  have hq_loc : LocallyIntegrableOn (q : EuclideanSpace ℝ (Fin d) → ℝ) Ω volume :=
    (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).2 fun K hKΩ hK ↦
      have : IsFiniteMeasure (volume.restrict K) :=
        isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
      ((Lp.memLp q).mono_measure (Measure.restrict_mono hKΩ le_rfl)).integrable one_le_two
  have hweak0 : HasWeakFDerivOn volume Ω (q : EuclideanSpace ℝ (Fin d) → ℝ) 0 := by
    rw [hasWeakFDerivOn_iff]
    intro v
    rw [hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, hq_loc, locallyIntegrableOn_zero, fun ψ ↦ ?_⟩
    simp only [Pi.zero_apply, zero_apply, smul_zero, integral_zero, neg_zero]
    -- `tsupport ψ ⊆ Ω` is compact, so `δ ≥ δ₀ > 0` on `tsupport ψ`.
    let K : Set (EuclideanSpace ℝ (Fin d)) := tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    have hK_comp : IsCompact K := ψ.hasCompactSupport
    have hK_sub : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) := ψ.tsupport_subset
    have hδ_min : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ x ∈ K, δ₀ ≤ boundaryDist Ω x := by
      by_cases hKne : K.Nonempty
      · obtain ⟨x₀, hx₀, hx₀_min⟩ := hK_comp.exists_isMinOn hKne
          (continuous_boundaryDist Ω).continuousOn
        exact ⟨boundaryDist Ω x₀, boundaryDist_pos_of_isBounded hd hΩ_bdd (hK_sub hx₀),
          fun x hx ↦ hx₀_min hx⟩
      · exact ⟨1, zero_lt_one, fun x hx ↦ absurd ⟨x, hx⟩ hKne⟩
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hδ_min
    let L : ℝ := ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v * q x
    suffices hL0 : |L| ≤ 0 by
      have habs0 : |L| = 0 := le_antisymm hL0 (abs_nonneg _)
      have hLzero : L = 0 := abs_eq_zero.mp habs0
      dsimp only [L] at hLzero
      rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (w := (q : _ → ℝ)) ψ v]
      simpa [smul_eq_mul] using hLzero
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let C₁ : ℝ := Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v) ^ 2)
    let C₂ : ℝ := Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ((ψ : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) * ‖v‖ / δ₀
    have hC₁_nn : 0 ≤ C₁ := Real.sqrt_nonneg _
    have hC₂_nn : 0 ≤ C₂ := by positivity
    obtain ⟨n, hn⟩ := exists_nat_gt ((C₁ + C₂ + 1) ^ 2 / ε ^ 2)
    have hinv_lt : 1 / ((n : ℝ) + 1) < ε ^ 2 / (C₁ + C₂ + 1) ^ 2 := by
      have hpos_den : 0 < (C₁ + C₂ + 1) ^ 2 := by positivity
      have hn' : (C₁ + C₂ + 1) ^ 2 / ε ^ 2 < (n : ℝ) + 1 := lt_trans hn (lt_add_one _)
      rw [div_lt_div_iff₀ (by positivity) hpos_den, one_mul]
      rw [div_lt_iff₀ (sq_pos_of_pos hε)] at hn'
      linarith
    have hsq_err : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ n x) ^ 2) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖boundaryDist Ω x • locWeakGrad Ω (φ n) x‖ ^ 2) <
        ε ^ 2 / (C₁ + C₂ + 1) ^ 2 := (hφ_lt n).trans hinv_lt
    have h1_nn : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ n x) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h2_nn : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖boundaryDist Ω x • locWeakGrad Ω (φ n) x‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h_qφ_norm : Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ n x) ^ 2) ≤
        ε / (C₁ + C₂ + 1) := by
      have h1_le : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ n x) ^ 2) ≤
          ε ^ 2 / (C₁ + C₂ + 1) ^ 2 := by linarith
      refine (Real.sqrt_le_sqrt h1_le).trans_eq ?_
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hε.le, Real.sqrt_sq (by positivity)]
    have h_dφ_norm : Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖boundaryDist Ω x • locWeakGrad Ω (φ n) x‖ ^ 2) ≤ ε / (C₁ + C₂ + 1) := by
      have h2_le : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖boundaryDist Ω x • locWeakGrad Ω (φ n) x‖ ^ 2) ≤ ε ^ 2 / (C₁ + C₂ + 1) ^ 2 := by
        linarith
      refine (Real.sqrt_le_sqrt h2_le).trans_eq ?_
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hε.le, Real.sqrt_sq (by positivity)]
    classical
    have hw_line := ((hasWeakFDerivOn_iff.mp (hφ_mem n).2.1.hasWeakFDerivOn) v)
    have h_ibp := (hasWeakLineDerivOn_iff_testFunction.mp hw_line).2.2.2 ψ
    -- `L = ∫ ∂_v ψ * (q - φ_n) + ∫ ∂_v ψ * φ_n = ∫ ∂_v ψ * (q - φ_n) - ∫ ψ * ⟨∇φ_n, v⟩`
    have hml_diff : MemLp (fun x ↦ q x - φ n x) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      (Lp.memLp q).sub (hφ_mem n).1
    let dψ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ v ψ
    have hdψ_coe : (fun x ↦ lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v) =
        (dψ : EuclideanSpace ℝ (Fin d) → ℝ) :=
      (TestFunction.coe_lineDerivCLM ψ v).symm
    have hint_dψ : Integrable (fun x ↦
        (lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v) ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      have hsq : (fun x ↦ (lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v) ^ 2) =
          fun x ↦ (dψ : EuclideanSpace ℝ (Fin d) → ℝ) x *
            (dψ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
        funext x; rw [sq, congrFun hdψ_coe x]
      rw [hsq]
      exact (Continuous.integrable_of_hasCompactSupport
        (dψ.continuous.mul dψ.continuous) dψ.hasCompactSupport.mul_right).integrableOn
    have hml_dψ : MemLp (fun x ↦ lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      refine (memLp_two_iff_integrable_sq ?_).2 hint_dψ
      rw [hdψ_coe]
      exact dψ.continuous.aestronglyMeasurable
    have hint_prod_q : Integrable (fun x ↦
        lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v * q x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      integrable_lineDeriv_smul_of_locallyIntegrableOn hq_loc ψ v |>.integrableOn
    have hint_prod_φ : Integrable (fun x ↦
        lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v * φ n x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      integrable_lineDeriv_smul_of_locallyIntegrableOn
        ((hφ_mem n).2.1.locallyIntegrableOn one_le_two) ψ v |>.integrableOn
    have hL_eq : L = (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v * (q x - φ n x)) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x * ⟪locWeakGrad Ω (φ n) x, v⟫_ℝ) := by
      dsimp only [L]
      have hsub_int : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v * (q x - φ n x)) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v * q x) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v * φ n x) := by
        rw [← integral_sub hint_prod_q hint_prod_φ]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      have hibp_set : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v * φ n x) =
        -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x * ⟪locWeakGrad Ω (φ n) x, v⟫_ℝ) := by
        have h1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v * φ n x) =
            ∫ x, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v • φ n x := by
          rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (w := φ n) ψ v]
          simp_rw [smul_eq_mul]
        have h2 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x * ⟪locWeakGrad Ω (φ n) x, v⟫_ℝ) =
            ∫ x, (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x •
              ((innerSL ℝ (locWeakGrad Ω (φ n) x)) v) := by
          rw [← setIntegral_smul_eq_integral_smul
            (w := fun x ↦ ((innerSL ℝ (locWeakGrad Ω (φ n) x)) v)) ψ]
          simp_rw [smul_eq_mul, innerSL_apply_apply]
        rw [h1, h2, h_ibp]
      linarith
    have hterm1 : |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v * (q x - φ n x)| ≤
        C₁ * Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ n x) ^ 2) := by
      have hcs := abs_integral_mul_le_sqrt_mul_sqrt hml_dψ hml_diff
      exact hcs.trans_eq rfl
    have hint_ψsq : Integrable (fun x ↦ ((ψ : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      have hsq : (fun x ↦ ((ψ : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) =
          fun x ↦ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x *
            (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
        funext x; rw [sq]
      rw [hsq]
      exact (Continuous.integrable_of_hasCompactSupport
        (ψ.continuous.mul ψ.continuous) ψ.hasCompactSupport.mul_right).integrableOn
    have hml_ψ : MemLp (ψ : EuclideanSpace ℝ (Fin d) → ℝ) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      (memLp_two_iff_integrable_sq ψ.continuous.aestronglyMeasurable).2 hint_ψsq
    have hmeas_grad : AEStronglyMeasurable
        (fun x ↦ if x ∈ K then ⟪locWeakGrad Ω (φ n) x, v⟫_ℝ else 0)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      (((hφ_mem n).2.1.locallyIntegrableOn_locWeakGrad one_le_two).aestronglyMeasurable
        |>.inner (aestronglyMeasurable_const (b := v))).indicator hK_comp.measurableSet |>.congr
        (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ K <;> simp [hx])
    have hbound_grad : ∀ x : EuclideanSpace ℝ (Fin d),
        (if x ∈ K then ⟪locWeakGrad Ω (φ n) x, v⟫_ℝ else 0) ^ 2 ≤
          (‖v‖ / δ₀) ^ 2 * ‖boundaryDist Ω x • locWeakGrad Ω (φ n) x‖ ^ 2 := by
      intro x
      split_ifs with hxK
      · have hδx : δ₀ ≤ boundaryDist Ω x := hδ₀ x hxK
        have hδx_pos : 0 < boundaryDist Ω x := lt_of_lt_of_le hδ₀_pos hδx
        have hcs : |⟪locWeakGrad Ω (φ n) x, v⟫_ℝ| ≤
            ‖locWeakGrad Ω (φ n) x‖ * ‖v‖ := abs_real_inner_le_norm _ _
        have hsm : ‖boundaryDist Ω x • locWeakGrad Ω (φ n) x‖ =
            boundaryDist Ω x * ‖locWeakGrad Ω (φ n) x‖ := by
          rw [norm_smul, Real.norm_of_nonneg hδx_pos.le]
        have hle : |⟪locWeakGrad Ω (φ n) x, v⟫_ℝ| ≤
            (‖v‖ / δ₀) * ‖boundaryDist Ω x • locWeakGrad Ω (φ n) x‖ := by
          rw [hsm]
          calc |⟪locWeakGrad Ω (φ n) x, v⟫_ℝ|
              ≤ ‖locWeakGrad Ω (φ n) x‖ * ‖v‖ := hcs
            _ = (‖v‖ / boundaryDist Ω x) * (boundaryDist Ω x * ‖locWeakGrad Ω (φ n) x‖) := by
                field_simp [hδx_pos.ne']
            _ ≤ (‖v‖ / δ₀) * (boundaryDist Ω x * ‖locWeakGrad Ω (φ n) x‖) := by
                gcongr
        simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hle 2
      · rw [zero_pow (by norm_num)]
        positivity
    have hint_gradsq : Integrable (fun x ↦
        (if x ∈ K then ⟪locWeakGrad Ω (φ n) x, v⟫_ℝ else 0) ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      refine ((hφ_mem n).2.2.norm.integrable_sq.const_mul ((‖v‖ / δ₀) ^ 2)).mono'
        (hmeas_grad.pow 2) ?_
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hbound_grad x
    have hml_grad : MemLp (fun x ↦ if x ∈ K then ⟪locWeakGrad Ω (φ n) x, v⟫_ℝ else 0) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      (memLp_two_iff_integrable_sq hmeas_grad).2 hint_gradsq
    have hterm2 : |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x * ⟪locWeakGrad Ω (φ n) x, v⟫_ℝ| ≤
        C₂ * Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖boundaryDist Ω x • locWeakGrad Ω (φ n) x‖ ^ 2) := by
      have heq_K : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x * ⟪locWeakGrad Ω (φ n) x, v⟫_ℝ) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x *
              (if x ∈ K then ⟪locWeakGrad Ω (φ n) x, v⟫_ℝ else 0) := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hxK : x ∈ K
        · simp [hxK]
        · have hψ0 : (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
            image_eq_zero_of_notMem_tsupport hxK
          simp [hxK, hψ0]
      rw [heq_K]
      have hcs := abs_integral_mul_le_sqrt_mul_sqrt hml_ψ hml_grad
      refine hcs.trans ?_
      have hsq_le : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (if x ∈ K then ⟪locWeakGrad Ω (φ n) x, v⟫_ℝ else 0) ^ 2) ≤
          (‖v‖ / δ₀) ^ 2 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ‖boundaryDist Ω x • locWeakGrad Ω (φ n) x‖ ^ 2 := by
        rw [← integral_const_mul]
        exact integral_mono_ae hint_gradsq
          ((hφ_mem n).2.2.norm.integrable_sq.const_mul ((‖v‖ / δ₀) ^ 2))
          (Eventually.of_forall hbound_grad)
      have hsqrt_le : Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (if x ∈ K then ⟪locWeakGrad Ω (φ n) x, v⟫_ℝ else 0) ^ 2) ≤
          (‖v‖ / δ₀) * Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ‖boundaryDist Ω x • locWeakGrad Ω (φ n) x‖ ^ 2) := by
        refine (Real.sqrt_le_sqrt hsq_le).trans_eq ?_
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      calc Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              ((ψ : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) *
            Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              (if x ∈ K then ⟪locWeakGrad Ω (φ n) x, v⟫_ℝ else 0) ^ 2)
          ≤ Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              ((ψ : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) *
              ((‖v‖ / δ₀) * Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
                ‖boundaryDist Ω x • locWeakGrad Ω (φ n) x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
        _ = C₂ * Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              ‖boundaryDist Ω x • locWeakGrad Ω (φ n) x‖ ^ 2) := by
            dsimp only [C₂]; ring
    calc |L|
        ≤ |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v * (q x - φ n x)| +
          |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x * ⟪locWeakGrad Ω (φ n) x, v⟫_ℝ| := by
          rw [hL_eq]; exact abs_sub _ _
      _ ≤ C₁ * (ε / (C₁ + C₂ + 1)) + C₂ * (ε / (C₁ + C₂ + 1)) :=
          add_le_add (hterm1.trans (mul_le_mul_of_nonneg_left h_qφ_norm hC₁_nn))
            (hterm2.trans (mul_le_mul_of_nonneg_left h_dφ_norm hC₂_nn))
      _ = (C₁ + C₂) / (C₁ + C₂ + 1) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).2 (by linarith)) hε.le
      _ = 0 + ε := by ring
  obtain ⟨w, hw_val, hw_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn (Lp.memLp q) MemLp.zero
      (by simpa using hweak0)
  have hw_grad0 : W1p.gradient w = 0 := by
    apply Lp.ext
    filter_upwards [hw_grad,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx1 hx2
    rw [hx1, hx2, Pi.zero_apply, Pi.zero_apply, map_zero]
  obtain ⟨c, hc⟩ :=
    TauCeti.W1p.exists_value_ae_eq_const_of_gradient_eq_zero hΩ_conn.isPreconnected hw_grad0
  refine ⟨c, ?_⟩
  filter_upwards [hw_val, hc] with x hx1 hx2
  exact hx1.symm.trans hx2

/-- **Norm definiteness on `L²₀(Ω)` (`sec:problem`, L298)**: for `q ∈ L²₀(Ω)` on a bounded
connected open set `Ω ⊆ ℝ^d` (`d ≥ 1`), `‖q‖_{K_δ} = 0` implies `q = 0`. -/
theorem eq_zero_of_mem_l2ZeroMeanSubmodule_of_kDeltaNorm_eq_zero (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_conn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hq0 : q ∈ l2ZeroMeanSubmodule Ω) (hqk : kDeltaNorm Ω q = 0) :
    q = 0 := by
  obtain ⟨c, hc⟩ := eq_const_ae_of_kDeltaNorm_eq_zero hd hΩ_bdd hΩ_conn hqk
  have hint0 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q : _ → ℝ) x = 0 :=
    (mem_l2ZeroMeanSubmodule_iff q).mp hq0 |>.2
  have hc_int : c * (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal = 0 := by
    calc c * (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal
        = (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal • c := by
            rw [smul_eq_mul, mul_comm]
      _ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), c := by
            rw [← Measure.real_def, setIntegral_const]
      _ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q : _ → ℝ) x :=
            (integral_congr_ae hc).symm
      _ = 0 := hint0
  have hvol_pos : 0 < (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_conn.nonempty).ne' hΩ_bdd.measure_lt_top.ne
  have hc0 : c = 0 := (mul_eq_zero.mp hc_int).resolve_right hvol_pos.ne'
  apply Lp.ext
  filter_upwards [hc,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx1 hx2
  rw [hx1, hx2, hc0]
  rfl

end KFunctionalProperties

end Papers.arxiv_2611_11442
