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

public import Papers.arxiv_2611_11442.BoundaryHardy
public import Papers.arxiv_2611_11442.Defs
public import Papers.arxiv_2611_11442.WeightedNecas

import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Reverse Hardy Estimate and Distance-Weighted Norm Equivalence

Formalizes Section 3.4 (`main.tex:502-607`) of Xin--Xie--Gong (`arXiv:2611.11442v2`) under
standard Lean axioms:

* `gradNegNorm_le_of_admitsBoundaryHardy` and `lem_hardy_reverse`
  (`lem:hardy_reverse`): on any bounded open domain `Ω ⊆ ℝ^d`
  (`0 < d`) satisfying the boundary Hardy inequality `AdmitsBoundaryHardy Ω CH`,
  `‖∇q‖_{-1,Ω} ≤ √(1 + CH²) ‖q‖_{K_δ}`.
* `cor_delta_equivalence` (`cor:delta_equivalence`):
  combining `thm_weighted_necas` and `lem_hardy_reverse` gives the two-sided equivalence
  `c_d ‖q‖_{K_δ} ≤ ‖∇q‖_{-1,Ω} ≤ √(1 + CH²) ‖q‖_{K_δ}` for all `q ∈ L²₀(Ω)`.
* `cor_delta_equivalence_of_isBoundedLipschitzDomain`,
  `cor_delta_equivalence_hardy_le_two`, `cor_delta_equivalence_hardy_le_four`, and
  `ball_norm_equivalence_nonvacuous` (`rem:uniform_hardy`): Lipschitz-domain corollary,
  convex/planar specializations (`√5`, `√17`), and non-vacuity on Euclidean balls.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11442

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
  WeightedSobolev
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Real

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section HardyReverse

variable {d : ℕ}

private lemma continuous_inner_divH10L
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Continuous (fun u : SobolevH10Vec Ω ↦ ‖⟪q, sobolevDivH10L u⟫_ℝ‖) :=
  ((innerSL ℝ q).comp (sobolevDivH10L (Ω := Ω))).continuous.norm

private lemma continuous_gradInclL
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Continuous (fun u : SobolevH10Vec Ω ↦ ‖sobolevGradL (sobolevH10VecInclL u)‖) :=
  (sobolevGradL.comp (sobolevH10VecInclL (Ω := Ω))).continuous.norm

private lemma sobolevH10Vec_density_abs_inner_le
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (C : ℝ)
    (h : ∀ ψ : Fin d → 𝓓(Ω, ℝ),
      |⟪q, sobolevDivH10L (sobolevH10VecOfTest Ω ψ)⟫_ℝ| ≤
        C * ‖sobolevGradL (sobolevH10VecInclL (sobolevH10VecOfTest Ω ψ))‖)
    (v : SobolevH10Vec Ω) :
    |⟪q, sobolevDivH10L v⟫_ℝ| ≤ C * ‖sobolevGradL (sobolevH10VecInclL v)‖ := by
  let S : Set (SobolevH10Vec Ω) :=
    {u | ‖⟪q, sobolevDivH10L u⟫_ℝ‖ ≤ C * ‖sobolevGradL (sobolevH10VecInclL u)‖}
  have hS : IsClosed S := isClosed_le (continuous_inner_divH10L q)
    (continuous_const.mul (continuous_gradInclL Ω))
  have hsub : Set.range (sobolevH10VecOfTest Ω) ⊆ S := by
    rintro _ ⟨ψ, rfl⟩
    simpa [S, Real.norm_eq_abs] using h ψ
  have hcl := hS.closure_subset_iff.mpr hsub
  rw [(denseRange_sobolevH10VecOfTest Ω).closure_eq] at hcl
  simpa [S, Real.norm_eq_abs] using hcl (Set.mem_univ v)

private lemma lp_finset_sum_ae_restrict {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} (s : Finset ι)
    (f : ι → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ((∑ i ∈ s, f i : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ∑ i ∈ s, (f i : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with
      x hx
    rw [Finset.sum_empty, hx, Pi.zero_apply, Finset.sum_empty]
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [Finset.sum_insert ha, hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

private lemma sobolevDivH10L_ofTest_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ψ : Fin d → 𝓓(Ω, ℝ)) :
    (sobolevDivH10L (sobolevH10VecOfTest Ω ψ) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ∑ i : Fin d,
        lineDeriv ℝ (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i (1 : ℝ)) := by
  rw [sobolevDivH10L_apply, sobolevDivL_apply]
  simp_rw [sobolevH10VecInclL_apply]
  have hsum_ae := lp_finset_sum_ae_restrict (Finset.univ : Finset (Fin d))
    (fun i : Fin d ↦ w1pPartialDerivL i
      ((sobolevH10VecOfTest Ω ψ i : W1p0 volume Ω 2) : W1p volume Ω 2))
  have hcomp_ae : ∀ i : Fin d,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (w1pPartialDerivL i
          ((sobolevH10VecOfTest Ω ψ i : W1p0 volume Ω 2) : W1p volume Ω 2) :
            EuclideanSpace ℝ (Fin d) → ℝ) x =
          lineDeriv ℝ (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x
            (EuclideanSpace.single i (1 : ℝ)) := by
    intro i
    have hp := w1pPartialDerivL_apply_ae i
      ((sobolevH10VecOfTest Ω ψ i : W1p0 volume Ω 2) : W1p volume Ω 2)
    have hgr := W1p.gradient_ofTestFunctionₗ (mu := (volume : Measure _)) (Omega := Ω) (p := 2)
      (ψ i)
    have hg_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.gradient
          ((sobolevH10VecOfTest Ω ψ i : W1p0 volume Ω 2) : W1p volume Ω 2) x =
          _root_.gradient (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      rw [sobolevH10VecOfTest_apply]
      change ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 (ψ i)) x = _
      rw [hgr]
      exact gradientTestFunctionLp_apply_ae 2 (ψ i)
    filter_upwards [hp, hg_ae] with x hpx hgx
    rw [hpx, hgx, inner_gradient_left]
    exact ((ψ i).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv.symm
  filter_upwards [hsum_ae, ae_all_iff.2 hcomp_ae] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun i _ ↦ h2 i

private lemma testFunction_mul_integrable {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (η : 𝓓(Ω, ℝ)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LocallyIntegrableOn f (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) :
    Integrable (fun x ↦ (η : EuclideanSpace ℝ (Fin d) → ℝ) x * f x) volume ∧
      IntegrableOn (fun x ↦ (η : EuclideanSpace ℝ (Fin d) → ℝ) x * f x)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (η : EuclideanSpace ℝ (Fin d) → ℝ) x * f x) =
        ∫ x, (η : EuclideanSpace ℝ (Fin d) → ℝ) x * f x := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := tsupport (η : EuclideanSpace ℝ (Fin d) → ℝ)
  have hK : IsCompact K := η.hasCompactSupport
  have hKΩ : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) := η.tsupport_subset
  have hfK : IntegrableOn f K volume := hf.integrableOn_compact_subset hKΩ hK
  have hmulK : IntegrableOn (fun x ↦ (η : EuclideanSpace ℝ (Fin d) → ℝ) x * f x) K volume :=
    IntegrableOn.continuousOn_mul η.continuous.continuousOn hfK hK
  have hzero : ∀ x ∉ K, (η : EuclideanSpace ℝ (Fin d) → ℝ) x * f x = 0 := fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hint_vol : Integrable (fun x ↦ (η : EuclideanSpace ℝ (Fin d) → ℝ) x * f x) volume :=
    (integrableOn_iff_integrable_of_support_subset
      (fun x hx ↦ by_contra fun hxK ↦ hx (hzero x hxK))).mp hmulK
  refine ⟨hint_vol, hint_vol.integrableOn, ?_⟩
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  exact hzero x fun hxK ↦ hx (hKΩ hxK)

private lemma inner_weightedEnergy_div_ofTest {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsWeightedEnergy Ω φ)
    (ψ : Fin d → 𝓓(Ω, ℝ)) :
    ⟪((isWeightedEnergy_iff Ω φ).mp hφ).1.toLp φ,
        sobolevDivH10L (sobolevH10VecOfTest Ω ψ)⟫_ℝ =
      -∑ i : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x *
          ⟪locWeakGrad Ω φ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
  obtain ⟨hφ_memLp, hφ_w1p, _⟩ := (isWeightedEnergy_iff Ω φ).mp hφ
  have hφ_loc : LocallyIntegrableOn φ (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    hφ_w1p.locallyIntegrableOn one_le_two
  have hgrad_loc : LocallyIntegrableOn (locWeakGrad Ω φ)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    hφ_w1p.locallyIntegrableOn_locWeakGrad one_le_two
  have hdiv_ae := sobolevDivH10L_ofTest_ae ψ
  have htoLp_ae := hφ_memLp.coeFn_toLp
  have hint_terms : ∀ i : Fin d,
      IntegrableOn (fun x ↦
          lineDeriv ℝ (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i (1 : ℝ)) *
            φ x)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := fun i ↦ by
    let dψ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i (1 : ℝ)) (ψ i)
    have hfun : (fun x ↦ lineDeriv ℝ (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x
          (EuclideanSpace.single i (1 : ℝ)) * φ x) =
        fun x ↦ (dψ : EuclideanSpace ℝ (Fin d) → ℝ) x * φ x := by
      funext x
      rw [TestFunction.coe_lineDerivCLM]
    rw [hfun]
    exact (testFunction_mul_integrable dψ hφ_loc).2.1
  have hweak := hφ_w1p.hasWeakFDerivOn
  rw [L2.inner_def]
  have hcongr : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪(hφ_memLp.toLp φ : EuclideanSpace ℝ (Fin d) → ℝ) x,
          (sobolevDivH10L (sobolevH10VecOfTest Ω ψ) :
            EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i : Fin d,
          lineDeriv ℝ (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i (1 : ℝ)) *
            φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hdiv_ae, htoLp_ae] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  rw [hcongr, integral_finsetSum _ fun i _ ↦ hint_terms i]
  have hterm_eq : ∀ i : Fin d,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          lineDeriv ℝ (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i (1 : ℝ)) *
            φ x) =
        -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x *
            ⟪locWeakGrad Ω φ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := fun i ↦ by
    let dψ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i (1 : ℝ)) (ψ i)
    have h1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          lineDeriv ℝ (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i (1 : ℝ)) *
            φ x) =
        ∫ x, lineDeriv ℝ (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x
          (EuclideanSpace.single i (1 : ℝ)) • φ x := by
      have heq : (fun x ↦ lineDeriv ℝ (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x
            (EuclideanSpace.single i (1 : ℝ)) * φ x) =
          fun x ↦ (dψ : EuclideanSpace ℝ (Fin d) → ℝ) x * φ x := by
        funext x; rw [TestFunction.coe_lineDerivCLM]
      rw [heq]
      refine (testFunction_mul_integrable dψ hφ_loc).2.2.trans ?_
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [TestFunction.coe_lineDerivCLM, smul_eq_mul]
    have hwd := (hasWeakLineDerivOn_iff_testFunction.mp
      (hasWeakFDerivOn_iff.mp hweak (EuclideanSpace.single i (1 : ℝ)))).2.2.2 (ψ i)
    have hloc_i : LocallyIntegrableOn
        (fun x ↦ ⟪locWeakGrad Ω φ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
      have heq : (fun x ↦ ⟪locWeakGrad Ω φ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) =
          fun x ↦ (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) (locWeakGrad Ω φ x) := by
        funext x; rw [innerSL_apply_apply, real_inner_comm]
      rw [heq]
      exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).locallyIntegrableOn_comp hgrad_loc
    have h2 : (∫ x, (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x •
          (innerSL ℝ (locWeakGrad Ω φ x)) (EuclideanSpace.single i (1 : ℝ))) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x *
            ⟪locWeakGrad Ω φ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
      rw [(testFunction_mul_integrable (ψ i) hloc_i).2.2]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [smul_eq_mul, innerSL_apply_apply]
    rw [h1, hwd, h2]
  simp_rw [hterm_eq, Finset.sum_neg_distrib]

private lemma abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact sq_integral_mul_le_integral_sq_mul_integral_sq hf hg

private lemma inner_single_one_eq_apply (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ⟪w, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = w i := by
  simp [PiLp.inner_apply]

private lemma norm_sq_sobolevGradL_ofTest {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ψ : Fin d → 𝓓(Ω, ℝ)) :
    ‖sobolevGradL (sobolevH10VecInclL (sobolevH10VecOfTest Ω ψ))‖ ^ 2 =
      ∑ i : Fin d, ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 (ψ i))‖ ^ 2 := by
  rw [norm_sobolevGradL_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sobolevH10VecInclL_apply, sobolevH10VecOfTest_apply]

private lemma abs_sum_integral_grad_mul_test_le (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {CH : ℝ} (hHardy : AdmitsBoundaryHardy Ω CH)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsWeightedEnergy Ω φ)
    (ψ : Fin d → 𝓓(Ω, ℝ)) :
    |∑ i : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x *
          ⟪locWeakGrad Ω φ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ| ≤
      CH * Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2) *
        ‖sobolevGradL (sobolevH10VecInclL (sobolevH10VecOfTest Ω ψ))‖ := by
  obtain ⟨hCH_pos, hH⟩ := (admitsBoundaryHardy_iff Ω CH).mp hHardy
  obtain ⟨_, _, hδgrad_memLp⟩ := (isWeightedEnergy_iff Ω φ).mp hφ
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let A : Fin d → ℝ := fun i ↦
    Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ((ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2)
  let B : Fin d → ℝ := fun i ↦
    Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ((boundaryDist Ω x • locWeakGrad Ω φ x) i) ^ 2)
  have hcomp : ∀ i : Fin d,
      |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x *
            ⟪locWeakGrad Ω φ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ| ≤ A i * B i := by
    intro i
    let u_i : W1p0 volume Ω 2 :=
      ⟨W1p.ofTestFunctionₗ volume Ω 2 (ψ i), W1p.ofTestFunctionₗ_mem_w1p0Submodule (ψ i)⟩
    have hH_i := hH u_i
    have hval_ae : W1p.value (u_i : W1p volume Ω 2) =ᵐ[μ]
        (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) :=
      W1p.value_ofTestFunctionₗ_ae (ψ i)
    have hint_sq_f : Integrable
        (fun x ↦ ((ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2) μ := by
      refine hH_i.1.congr ?_
      filter_upwards [hval_ae] with x hx
      simp [hx]
    have hmeas_f : AEStronglyMeasurable
        (fun x ↦ (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) μ :=
      ((ψ i).continuous.measurable.div (continuous_boundaryDist Ω).measurable).aestronglyMeasurable
    have hf_memLp : MemLp
        (fun x ↦ (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) 2 μ :=
      (memLp_two_iff_integrable_sq hmeas_f).2 hint_sq_f
    have hg_memLp : MemLp (fun x ↦ (boundaryDist Ω x • locWeakGrad Ω φ x) i) 2 μ := by
      have hmeas_g : AEStronglyMeasurable
          (fun x ↦ (boundaryDist Ω x • locWeakGrad Ω φ x) i) μ := by
        have heq : (fun x ↦ (boundaryDist Ω x • locWeakGrad Ω φ x) i) =
            fun x ↦ (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))
              (boundaryDist Ω x • locWeakGrad Ω φ x) := by
          funext x; rw [innerSL_apply_apply, real_inner_comm, inner_single_one_eq_apply]
        rw [heq]
        exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp_aestronglyMeasurable
          hδgrad_memLp.aestronglyMeasurable
      exact hδgrad_memLp.mono hmeas_g (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact PiLp.norm_apply_le (boundaryDist Ω x • locWeakGrad Ω φ x) i)
    have hsplit : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x *
            ⟪locWeakGrad Ω φ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) *
            ((boundaryDist Ω x • locWeakGrad Ω φ x) i) := by
      refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
      have hδpos : 0 < boundaryDist Ω x := boundaryDist_pos_of_isBounded hd hΩ_bdd hx
      rw [PiLp.smul_apply, smul_eq_mul, inner_single_one_eq_apply]
      field_simp [hδpos.ne']
    rw [hsplit]
    exact abs_integral_mul_le_sqrt_mul_sqrt hf_memLp hg_memLp
  have hsum_abs : |∑ i : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x *
          ⟪locWeakGrad Ω φ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ| ≤
      ∑ i : Fin d, A i * B i :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hcomp i)
  have hCS_fin : ∑ i : Fin d, A i * B i ≤
      Real.sqrt (∑ i : Fin d, A i ^ 2) * Real.sqrt (∑ i : Fin d, B i ^ 2) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A B
  let G : ℝ := ‖sobolevGradL (sobolevH10VecInclL (sobolevH10VecOfTest Ω ψ))‖
  have hA_sq : ∑ i : Fin d, A i ^ 2 ≤ CH ^ 2 * G ^ 2 := by
    have hA_term : ∀ i : Fin d, A i ^ 2 ≤
        CH ^ 2 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 (ψ i))‖ ^ 2 := by
      intro i
      let u_i : W1p0 volume Ω 2 :=
        ⟨W1p.ofTestFunctionₗ volume Ω 2 (ψ i), W1p.ofTestFunctionₗ_mem_w1p0Submodule (ψ i)⟩
      have hH_i := hH u_i
      have hval_ae : W1p.value (u_i : W1p volume Ω 2) =ᵐ[μ]
          (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) :=
        W1p.value_ofTestFunctionₗ_ae (ψ i)
      have heq_int : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ((ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (W1p.value (u_i : W1p volume Ω 2) x / boundaryDist Ω x) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hval_ae] with x hx
        rw [hx]
      rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), heq_int]
      exact hH_i.2
    calc ∑ i : Fin d, A i ^ 2
        ≤ ∑ i : Fin d,
            CH ^ 2 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 (ψ i))‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hA_term i
      _ = CH ^ 2 * ∑ i : Fin d,
            ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 (ψ i))‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ = CH ^ 2 * G ^ 2 := by rw [← norm_sq_sobolevGradL_ofTest ψ]
  have hB_sq : ∑ i : Fin d, B i ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2 := by
    have hint_comp : ∀ i : Fin d, Integrable
        (fun x ↦ ((boundaryDist Ω x • locWeakGrad Ω φ x) i) ^ 2) μ := fun i ↦ by
      have hmeas_g : AEStronglyMeasurable
          (fun x ↦ (boundaryDist Ω x • locWeakGrad Ω φ x) i) μ := by
        have heq : (fun x ↦ (boundaryDist Ω x • locWeakGrad Ω φ x) i) =
            fun x ↦ (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))
              (boundaryDist Ω x • locWeakGrad Ω φ x) := by
          funext x; rw [innerSL_apply_apply, real_inner_comm, inner_single_one_eq_apply]
        rw [heq]
        exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp_aestronglyMeasurable
          hδgrad_memLp.aestronglyMeasurable
      have hg_memLp : MemLp (fun x ↦ (boundaryDist Ω x • locWeakGrad Ω φ x) i) 2 μ :=
        hδgrad_memLp.mono hmeas_g (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          exact PiLp.norm_apply_le (boundaryDist Ω x • locWeakGrad Ω φ x) i)
      exact (memLp_two_iff_integrable_sq hmeas_g).1 hg_memLp
    have hB_term : ∀ i : Fin d, B i ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((boundaryDist Ω x • locWeakGrad Ω φ x) i) ^ 2 := fun i ↦
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    simp_rw [hB_term]
    rw [← integral_finsetSum _ fun i _ ↦ hint_comp i]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hA_rt : Real.sqrt (∑ i : Fin d, A i ^ 2) ≤ CH * G := by
    refine (Real.sqrt_le_sqrt hA_sq).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg CH), Real.sqrt_sq hCH_pos.le, Real.sqrt_sq (norm_nonneg _)]
  calc |∑ i : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x *
            ⟪locWeakGrad Ω φ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ|
      ≤ ∑ i : Fin d, A i * B i := hsum_abs
    _ ≤ Real.sqrt (∑ i : Fin d, A i ^ 2) * Real.sqrt (∑ i : Fin d, B i ^ 2) := hCS_fin
    _ ≤ (CH * G) * Real.sqrt (∑ i : Fin d, B i ^ 2) :=
        mul_le_mul_of_nonneg_right hA_rt (Real.sqrt_nonneg _)
    _ = CH * Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2) * G := by rw [hB_sq]; ring

private lemma abs_inner_div_ofTest_le
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (q q_diff q_phi : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hq : q = q_diff + q_phi)
    {a b CH : ℝ} (ha : ‖q_diff‖ = a) (ha_nn : 0 ≤ a)
    (ψ : Fin d → 𝓓(Ω, ℝ))
    (h2 : |⟪q_phi, sobolevDivH10L (sobolevH10VecOfTest Ω ψ)⟫_ℝ| ≤
      (CH * b) * ‖sobolevGradL (sobolevH10VecInclL (sobolevH10VecOfTest Ω ψ))‖) :
    |⟪q, sobolevDivH10L (sobolevH10VecOfTest Ω ψ)⟫_ℝ| ≤
      (a + CH * b) * ‖sobolevGradL (sobolevH10VecInclL (sobolevH10VecOfTest Ω ψ))‖ := by
  let div_v := sobolevDivH10L (sobolevH10VecOfTest Ω ψ)
  let G : ℝ := ‖sobolevGradL (sobolevH10VecInclL (sobolevH10VecOfTest Ω ψ))‖
  have hdiv_le : ‖div_v‖ ≤ G := norm_sobolevDivH10L_le_sobolevGradL _
  have h1 : |⟪q_diff, div_v⟫_ℝ| ≤ a * G := by
    calc |⟪q_diff, div_v⟫_ℝ| ≤ ‖q_diff‖ * ‖div_v‖ := abs_real_inner_le_norm _ _
      _ ≤ a * G := by rw [ha]; exact mul_le_mul_of_nonneg_left hdiv_le ha_nn
  have hinner_split : ⟪q, div_v⟫_ℝ = ⟪q_diff, div_v⟫_ℝ + ⟪q_phi, div_v⟫_ℝ := by
    conv_lhs => rw [hq]
    exact inner_add_left _ _ _
  calc |⟪q, div_v⟫_ℝ| = |⟪q_diff, div_v⟫_ℝ + ⟪q_phi, div_v⟫_ℝ| := by rw [hinner_split]
    _ ≤ |⟪q_diff, div_v⟫_ℝ| + |⟪q_phi, div_v⟫_ℝ| := abs_add_le _ _
    _ ≤ a * G + (CH * b) * G := add_le_add h1 h2
    _ = (a + CH * b) * G := by ring

/-- **Sharp reverse Hardy estimate** (`lem:hardy_reverse`):
for `0 < d`, any bounded open domain `Ω ⊆ ℝ^d` satisfying `AdmitsBoundaryHardy Ω CH`, and
every `q ∈ L²(Ω)`, `‖∇q‖_{-1,Ω} ≤ √(1 + CH²) ‖q‖_{K_δ}`. -/
theorem gradNegNorm_le_of_admitsBoundaryHardy (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {CH : ℝ} (hHardy : AdmitsBoundaryHardy Ω CH)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    gradNegNorm Ω q ≤ Real.sqrt (1 + CH ^ 2) * kDeltaNorm Ω q := by
  have hCH_pos : 0 < CH := ((admitsBoundaryHardy_iff Ω CH).mp hHardy).1
  have hcomp : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsWeightedEnergy Ω φ →
      gradNegNorm Ω q ≤ Real.sqrt (1 + CH ^ 2) * Real.sqrt
        ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ x) ^ 2) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2)) := by
    intro φ hφ
    let hφ_memLp := ((isWeightedEnergy_iff Ω φ).mp hφ).1
    let a : ℝ := Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ x) ^ 2)
    let b : ℝ := Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2)
    let q_diff : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      q - hφ_memLp.toLp φ
    have hq_split : q = q_diff + hφ_memLp.toLp φ := by simp [q_diff]
    have hdiff_norm : ‖q_diff‖ = a := by
      have hsq : ‖q_diff‖ ^ 2 = a ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq q_diff,
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub q (hφ_memLp.toLp φ), hφ_memLp.coeFn_toLp] with
          x hx1 hx2
        rw [hx1, Pi.sub_apply, hx2, Real.norm_eq_abs, sq_abs]
      exact le_antisymm (le_of_sq_le_sq hsq.le (Real.sqrt_nonneg _))
        (le_of_sq_le_sq hsq.ge (norm_nonneg _))
    have htest : ∀ ψ : Fin d → 𝓓(Ω, ℝ),
        |⟪q, sobolevDivH10L (sobolevH10VecOfTest Ω ψ)⟫_ℝ| ≤
          (a + CH * b) * ‖sobolevGradL (sobolevH10VecInclL (sobolevH10VecOfTest Ω ψ))‖ :=
      fun ψ ↦ abs_inner_div_ofTest_le q q_diff (hφ_memLp.toLp φ) hq_split
        hdiff_norm (Real.sqrt_nonneg _) ψ (by
          rw [inner_weightedEnergy_div_ofTest hφ ψ, abs_neg]
          exact abs_sum_integral_grad_mul_test_le hd hΩ_bdd hHardy hφ ψ)
    have hall : ∀ v : SobolevH10Vec Ω,
        |⟪q, sobolevDivH10L v⟫_ℝ| ≤
          (a + CH * b) * ‖sobolevGradL (sobolevH10VecInclL v)‖ :=
      sobolevH10Vec_density_abs_inner_le q (a + CH * b) htest
    have hgn : gradNegNorm Ω q ≤ a + CH * b :=
      gradNegNorm_le_of_bound Ω q
        (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hCH_pos.le (Real.sqrt_nonneg _))) hall
    have hCS2 : a + CH * b ≤ Real.sqrt (1 + CH ^ 2) * Real.sqrt
        ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ x) ^ 2) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2)) := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
          (integral_nonneg fun _ ↦ sq_nonneg _))]
      have ha_sq : a ^ 2 = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x - φ x) ^ 2 :=
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
      have hb_sq : b ^ 2 = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖boundaryDist Ω x • locWeakGrad Ω φ x‖ ^ 2 :=
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
      rw [← ha_sq, ← hb_sq]
      nlinarith [sq_nonneg (CH * a - b)]
    exact hgn.trans hCS2
  have h1CH_pos : 0 < 1 + CH ^ 2 := by positivity
  have hsq : gradNegNorm Ω q ^ 2 / (1 + CH ^ 2) ≤ kDeltaNormSq Ω q := by
    rw [kDeltaNormSq_def]
    refine le_csInf ⟨_, 0, isWeightedEnergy_zero Ω, rfl⟩ ?_
    rintro _ ⟨φ, hφ, rfl⟩
    rw [div_le_iff₀ h1CH_pos, mul_comm]
    have hφ_le := hcomp φ hφ
    have hsq_le := pow_le_pow_left₀ (gradNegNorm_nonneg Ω q) hφ_le 2
    rwa [mul_pow, Real.sq_sqrt h1CH_pos.le,
      Real.sq_sqrt (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _))] at hsq_le
  rw [div_le_iff₀ h1CH_pos, mul_comm] at hsq
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (kDeltaNorm_nonneg Ω q))
  rwa [mul_pow, Real.sq_sqrt h1CH_pos.le, sq_kDeltaNorm]

/-- **Lemma `lem:hardy_reverse` (`\label{eq:hardy_reverse}`, `main.tex:502-569`)**:
for any bounded connected open set `Ω ⊆ ℝ^d` (`0 < d`) satisfying `AdmitsBoundaryHardy Ω CH`,
`‖∇q‖_{-1,Ω} ≤ √(1 + CH²) ‖q‖_{K_δ}` for all `q ∈ L²₀(Ω)`. -/
theorem lem_hardy_reverse (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {CH : ℝ} (hHardy : AdmitsBoundaryHardy Ω CH)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (_hq : q ∈ l2ZeroMeanSubmodule Ω) :
    gradNegNorm Ω q ≤ Real.sqrt (1 + CH ^ 2) * kDeltaNorm Ω q :=
  gradNegNorm_le_of_admitsBoundaryHardy hd hΩ_bdd hHardy q

end HardyReverse

section Equivalence

/-- **Corollary `cor:delta_equivalence` (`\label{eq:delta_equivalence}`, `main.tex:571-590`)**:
for every `d ≥ 2`, there exists `c_d > 0` depending only on `d` such that for any bounded
connected open domain `Ω ⊆ ℝ^d` satisfying `AdmitsBoundaryHardy Ω CH` and every `q ∈ L²₀(Ω)`,
`c_d ‖q‖_{K_δ} ≤ ‖∇q‖_{-1,Ω} ≤ √(1 + CH²) ‖q‖_{K_δ}`. -/
theorem cor_delta_equivalence (d : ℕ) (hd : 2 ≤ d) :
    ∃ c_d : ℝ, 0 < c_d ∧
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d))),
        IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        ∀ {CH : ℝ}, AdmitsBoundaryHardy Ω CH →
        ∀ q ∈ l2ZeroMeanSubmodule Ω,
          c_d * kDeltaNorm Ω q ≤ gradNegNorm Ω q ∧
            gradNegNorm Ω q ≤ Real.sqrt (1 + CH ^ 2) * kDeltaNorm Ω q := by
  have hd0 : 0 < d := Nat.lt_of_lt_of_le (by decide : 0 < 2) hd
  refine ⟨(weightedNecasConst d)⁻¹, inv_pos.mpr (weightedNecasConst_pos d), ?_⟩
  intro Ω hΩ_bdd _ CH hHardy q _
  refine ⟨?_, gradNegNorm_le_of_admitsBoundaryHardy hd0 hΩ_bdd hHardy q⟩
  have hnecas := kDeltaNorm_le_weightedNecasConst hd0 hΩ_bdd q
  rw [inv_mul_le_iff₀ (weightedNecasConst_pos d)]
  exact hnecas

/-- Specialization of `cor_delta_equivalence` to bounded connected Lipschitz domains via
`lem_boundary_hardy` (`main.tex:583-584`). -/
theorem cor_delta_equivalence_of_isBoundedLipschitzDomain (d : ℕ) (hd : 2 ≤ d) :
    ∃ c_d : ℝ, 0 < c_d ∧
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d))),
        IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        ∃ CH : ℝ, 0 < CH ∧ AdmitsBoundaryHardy Ω CH ∧
          ∀ q ∈ l2ZeroMeanSubmodule Ω,
            c_d * kDeltaNorm Ω q ≤ gradNegNorm Ω q ∧
              gradNegNorm Ω q ≤ Real.sqrt (1 + CH ^ 2) * kDeltaNorm Ω q := by
  obtain ⟨c_d, hc_pos, hequiv⟩ := cor_delta_equivalence d hd
  refine ⟨c_d, hc_pos, fun Ω hΩ_lip hΩ_conn ↦ ?_⟩
  obtain ⟨CH, hCH_pos, hHardy⟩ := lem_boundary_hardy hΩ_lip
  exact ⟨CH, hCH_pos, hHardy, fun q hq ↦
    hequiv Ω (isBoundedLipschitzDomain_iff.mp hΩ_lip).1 hΩ_conn hHardy q hq⟩

/-- Specialization under `CH ≤ 2` (`rem:uniform_hardy`, e.g. bounded convex domains):
the upper constant is at most `√5`. -/
theorem cor_delta_equivalence_hardy_le_two {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {CH : ℝ} (hHardy : AdmitsBoundaryHardy Ω CH) (hCH : CH ≤ 2)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (weightedNecasConst d)⁻¹ * kDeltaNorm Ω q ≤ gradNegNorm Ω q ∧
      gradNegNorm Ω q ≤ Real.sqrt 5 * kDeltaNorm Ω q := by
  have hd0 : 0 < d := Nat.lt_of_lt_of_le (by decide : 0 < 2) hd
  have hCH_pos : 0 < CH := ((admitsBoundaryHardy_iff Ω CH).mp hHardy).1
  refine ⟨?_, ?_⟩
  · rw [inv_mul_le_iff₀ (weightedNecasConst_pos d)]
    exact kDeltaNorm_le_weightedNecasConst hd0 hΩ_bdd q
  · have hup := gradNegNorm_le_of_admitsBoundaryHardy hd0 hΩ_bdd hHardy q
    have hsqrt : Real.sqrt (1 + CH ^ 2) ≤ Real.sqrt 5 := by
      refine Real.sqrt_le_sqrt ?_
      have hsq : CH ^ 2 ≤ 4 := by nlinarith
      linarith
    exact hup.trans (mul_le_mul_of_nonneg_right hsqrt (kDeltaNorm_nonneg Ω q))

/-- Specialization under `CH ≤ 4` (`rem:uniform_hardy`, e.g. bounded simply connected planar
domains): the upper constant is at most `√17`. -/
theorem cor_delta_equivalence_hardy_le_four {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {CH : ℝ} (hHardy : AdmitsBoundaryHardy Ω CH) (hCH : CH ≤ 4)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (weightedNecasConst d)⁻¹ * kDeltaNorm Ω q ≤ gradNegNorm Ω q ∧
      gradNegNorm Ω q ≤ Real.sqrt 17 * kDeltaNorm Ω q := by
  have hd0 : 0 < d := Nat.lt_of_lt_of_le (by decide : 0 < 2) hd
  have hCH_pos : 0 < CH := ((admitsBoundaryHardy_iff Ω CH).mp hHardy).1
  refine ⟨?_, ?_⟩
  · rw [inv_mul_le_iff₀ (weightedNecasConst_pos d)]
    exact kDeltaNorm_le_weightedNecasConst hd0 hΩ_bdd q
  · have hup := gradNegNorm_le_of_admitsBoundaryHardy hd0 hΩ_bdd hHardy q
    have hsqrt : Real.sqrt (1 + CH ^ 2) ≤ Real.sqrt 17 := by
      refine Real.sqrt_le_sqrt ?_
      have hsq : CH ^ 2 ≤ 16 := by nlinarith
      linarith
    exact hup.trans (mul_le_mul_of_nonneg_right hsqrt (kDeltaNorm_nonneg Ω q))

/-- Non-vacuity witness for `cor_delta_equivalence_of_isBoundedLipschitzDomain`: the Euclidean unit
ball `Metric.ball 0 1` in `ℝ^d` (`2 ≤ d`) jointly satisfies boundedness, connectedness,
Lipschitz regularity, and the two-sided norm equivalence. -/
theorem ball_norm_equivalence_nonvacuous (d : ℕ) (hd : 2 ≤ d) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∃ CH : ℝ, 0 < CH ∧ AdmitsBoundaryHardy Ω CH ∧
        ∀ q ∈ l2ZeroMeanSubmodule Ω,
          (weightedNecasConst d)⁻¹ * kDeltaNorm Ω q ≤ gradNegNorm Ω q ∧
            gradNegNorm Ω q ≤ Real.sqrt (1 + CH ^ 2) * kDeltaNorm Ω q := by
  have hd0 : 0 < d := Nat.lt_of_lt_of_le (by decide : 0 < 2) hd
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) := Metric.isBounded_ball
  have hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin d)) 1).isConnected
      (Metric.nonempty_ball.mpr zero_lt_one)
  have hlip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    isBoundedLipschitzDomain_ball hd0 0 zero_lt_one
  obtain ⟨CH, hCH_pos, hHardy⟩ := lem_boundary_hardy hlip
  refine ⟨hbdd, hconn, hlip, CH, hCH_pos, hHardy, fun q _ ↦ ?_⟩
  refine ⟨?_, gradNegNorm_le_of_admitsBoundaryHardy hd0 hbdd hHardy q⟩
  rw [inv_mul_le_iff₀ (weightedNecasConst_pos d)]
  exact kDeltaNorm_le_weightedNecasConst hd0 hbdd q

end Equivalence

end Papers.arxiv_2611_11442
