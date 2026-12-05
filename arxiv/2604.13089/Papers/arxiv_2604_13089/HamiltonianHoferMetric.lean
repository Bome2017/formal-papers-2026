module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import PaperLib.Geometry.SymplecticFloer.HoferCocycle.Defs
public import PaperLib.Geometry.SymplecticFloer.ArnoldConjecture

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Hamiltonian Diffeomorphisms with the Hofer Pseudometric

This module defines the group `HamiltonianDiff σ` of smooth Hamiltonian diffeomorphisms on a closed
symplectic manifold `(M, σ)` equipped with the canonical Hofer `PseudoMetricSpace` built from
`TauCeti.Floer.hoferOscillation` (`main.tex:283–284`):

- **`HamiltonianDiff` (`one`)**: smooth Hamiltonian diffeomorphisms
  (`SmoothTwoForm.IsHamiltonianDiffeomorphism`) together with the identity element
  `HamiltonianDiff.one`.
- **`hoferDist` (`instPseudoMetricSpaceHamiltonianDiff`)**: the infimal Hofer oscillation
  `TauCeti.Floer.hoferOscillation` over time-dependent smooth Hamiltonians generating `ψ ∘ φ⁻¹`,
  proved symmetric (`H_rev(t, x) = -H(1 - t, x)`) and subadditive under smooth time-reparameterized
  concatenation.
- **Non-vacuity (`hamiltonianDiff_sphere_nontrivial`)**: witnesses nontriviality on
  `(S², TauCeti.sphereAreaForm)` using `TauCeti.sphereZRotation 1`.

## Main declarations

- `Papers.«arxiv-2604.13089».HamiltonianDiff`,
  `Papers.«arxiv-2604.13089».HamiltonianDiff.one`,
  `Papers.«arxiv-2604.13089».hoferDist`,
  `Papers.«arxiv-2604.13089».instPseudoMetricSpaceHamiltonianDiff`,
  `Papers.«arxiv-2604.13089».hamiltonianDiff_sphere_nontrivial`.

## Source correspondence

- `main.tex`, Section 1.7 (`lines 281–284`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Manifold ContDiff Topology Pointwise

namespace Papers.arxiv_2604_13089

/-- The group `HamiltonianDiff σ` of smooth Hamiltonian diffeomorphisms of a closed symplectic
manifold `(M, σ)` (`main.tex:283–284`). -/
@[ext]
structure HamiltonianDiff {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (σ : TauCeti.SmoothTwoForm I M) where
  /-- Underlying diffeomorphism of `M`. -/
  toFun : M → M
  /-- Witness that `toFun` is a Hamiltonian diffeomorphism with respect to `σ`. -/
  isHamiltonian : σ.IsHamiltonianDiffeomorphism toFun

namespace HamiltonianDiff

instance instCoeFun {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {σ : TauCeti.SmoothTwoForm I M} :
    CoeFun (HamiltonianDiff σ) (fun _ ↦ M → M) where
  coe φ := φ.toFun

/-- Identity Hamiltonian diffeomorphism on `(M, σ)`. -/
noncomputable def one {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [IsManifold I ∞ M] (σ : TauCeti.SmoothTwoForm I M) [Fact σ.IsSymplectic] :
    HamiltonianDiff σ :=
  ⟨id, (Fact.out : σ.IsSymplectic).isNondegenerate.isHamiltonianDiffeomorphism_id⟩

end HamiltonianDiff

private lemma spatialOscillation_of_isEmpty {M : Type*} [IsEmpty M] (f : M → ℝ) :
    TauCeti.Floer.spatialOscillation f = 0 := by
  rw [TauCeti.Floer.spatialOscillation_def, Set.range_eq_empty, Real.sSup_empty, Real.sInf_empty,
    sub_self]

private lemma continuous_sSup_uncurry {N : Type*} [TopologicalSpace N] [CompactSpace N]
    [Nonempty N] {F : ℝ → N → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun t : ℝ ↦ sSup (Set.range (F t))) := by
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  have hopen : ∀ x : N, ∃ δ > 0, ∃ U : Set N, IsOpen U ∧ x ∈ U ∧
      ∀ t ∈ Metric.ball t₀ δ, ∀ y ∈ U, |F t y - F t₀ y| < ε / 2 := by
    intro x
    have hcont := hF.continuousAt (x := (t₀, x))
    rw [ContinuousAt, Metric.tendsto_nhds] at hcont
    have hnhds := hcont (ε / 4) (by linarith)
    rw [nhds_prod_eq, Filter.eventually_iff, Filter.mem_prod_iff] at hnhds
    rcases hnhds with ⟨V, hV, U, hU, hsub⟩
    rw [Metric.mem_nhds_iff] at hV
    rcases hV with ⟨δ, hδ_pos, hδ⟩
    obtain ⟨U₀, hU₀_sub, hU₀_open, hxU₀⟩ := mem_nhds_iff.mp hU
    refine ⟨δ, hδ_pos, U₀, hU₀_open, hxU₀, fun t ht y hy ↦ ?_⟩
    have ht1 := hsub (Set.mk_mem_prod (hδ ht) (hU₀_sub hy))
    have ht0 := hsub (Set.mk_mem_prod (hδ (Metric.mem_ball_self hδ_pos)) (hU₀_sub hy))
    dsimp only [Set.mem_ofPred_eq] at ht1 ht0
    rw [Real.dist_eq] at ht1 ht0
    calc |F t y - F t₀ y|
        = |(F t y - F t₀ x) - (F t₀ y - F t₀ x)| := by ring_nf
      _ ≤ |F t y - F t₀ x| + |F t₀ y - F t₀ x| := abs_sub _ _
      _ < ε / 4 + ε / 4 := add_lt_add ht1 ht0
      _ = ε / 2 := by ring
  choose δ hδ_pos U hU_open hxU hbd using hopen
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, hxU x⟩
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hs
    obtain ⟨x⟩ := (‹Nonempty N› : Nonempty N)
    have hx := hs (Set.mem_univ x)
    simp at hx
  let δmin : ℝ := s.inf' hs_ne δ
  have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff hs_ne).mpr fun x _ ↦ hδ_pos x
  refine ⟨δmin, hδmin_pos, fun t ht ↦ ?_⟩
  have hpt : ∀ y : N, |F t y - F t₀ y| < ε / 2 := by
    intro y
    have hy := hs (Set.mem_univ y)
    simp only [Set.mem_iUnion, exists_prop] at hy
    rcases hy with ⟨x, hxs, hyx⟩
    exact hbd x t (Metric.ball_subset_ball (Finset.inf'_le δ hxs) ht) y hyx
  have hbdd_at : ∀ r : ℝ, BddAbove (Set.range (F r)) := fun r ↦ by
    simpa [Set.image_univ] using
      (isCompact_univ.image (f := fun y ↦ F r y)
        (hF.comp (continuous_const.prodMk continuous_id))).bddAbove
  have hb_t : BddAbove (Set.range (F t)) := hbdd_at t
  have hb_t0 : BddAbove (Set.range (F t₀)) := hbdd_at t₀
  have hle1 : sSup (Set.range (F t)) ≤ sSup (Set.range (F t₀)) + ε / 2 := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    have hy := le_csSup hb_t0 (Set.mem_range_self y)
    linarith [(abs_lt.mp (hpt y)).2]
  have hle2 : sSup (Set.range (F t₀)) ≤ sSup (Set.range (F t)) + ε / 2 := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    have hy := le_csSup hb_t (Set.mem_range_self y)
    linarith [(abs_lt.mp (hpt y)).1]
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma continuous_spatialOscillation {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {H_fn : ℝ → M → ℝ} (hH : Continuous (Function.uncurry H_fn)) :
    Continuous (fun t : ℝ ↦ TauCeti.Floer.spatialOscillation (H_fn t)) := by
  by_cases hM : Nonempty M
  · have hsup : Continuous (fun t : ℝ ↦ sSup (Set.range (H_fn t))) :=
      continuous_sSup_uncurry hH
    have hsup_neg : Continuous (fun t : ℝ ↦ sSup (Set.range (fun x : M ↦ -H_fn t x))) :=
      continuous_sSup_uncurry hH.neg
    have hinf : Continuous (fun t : ℝ ↦ sInf (Set.range (H_fn t))) := by
      refine hsup_neg.neg.congr fun t ↦ ?_
      have hr : Set.range (fun x : M ↦ -H_fn t x) = -Set.range (H_fn t) := by
        rw [show (fun x : M ↦ -H_fn t x) = Neg.neg ∘ H_fn t from rfl, Set.range_comp,
          Set.image_neg_eq_neg]
      change -sSup (Set.range (fun x : M ↦ -H_fn t x)) = sInf (Set.range (H_fn t))
      rw [hr, Real.sSup_neg, neg_neg]
    exact (hsup.sub hinf).congr fun t ↦ (TauCeti.Floer.spatialOscillation_def _).symm
  · have : IsEmpty M := not_nonempty_iff.mp hM
    have hconst : (fun t : ℝ ↦ TauCeti.Floer.spatialOscillation (H_fn t)) = fun _ ↦ 0 :=
      funext fun t ↦ spatialOscillation_of_isEmpty (H_fn t)
    rw [hconst]
    exact continuous_const

private lemma hoferOscillation_nonneg_of_smooth {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {H_fn : ℝ → M → ℝ} (hH : Continuous (Function.uncurry H_fn)) :
    0 ≤ TauCeti.Floer.hoferOscillation H_fn := by
  by_cases hM : Nonempty M
  · refine TauCeti.Floer.hoferOscillation_nonneg (fun t _ ↦ ?_) (fun t _ ↦ ?_)
    · simpa [Set.image_univ] using
        (isCompact_univ.image (f := fun x ↦ H_fn t x)
          (hH.comp (continuous_const.prodMk continuous_id))).bddAbove
    · simpa [Set.image_univ] using
        (isCompact_univ.image (f := fun x ↦ H_fn t x)
          (hH.comp (continuous_const.prodMk continuous_id))).bddBelow
  · have : IsEmpty M := not_nonempty_iff.mp hM
    have hconst : (fun t : ℝ ↦ TauCeti.Floer.spatialOscillation (H_fn t)) = fun _ ↦ 0 :=
      funext fun t ↦ spatialOscillation_of_isEmpty (H_fn t)
    rw [TauCeti.Floer.hoferOscillation_def, hconst, intervalIntegral.integral_zero]

section HoferPseudoMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] {σ : TauCeti.SmoothTwoForm I M} [Fact σ.IsSymplectic]

private lemma hamiltonianSuspension_complete {H_fn : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H_fn)) :
    TauCeti.IsCompleteVectorField
      (TauCeti.timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H_fn t)) := by
  have hnd := (Fact.out : σ.IsSymplectic).isNondegenerate
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H_fn p.1) p.2⟩ :
        TangentBundle I M)) :=
    hnd.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) (hH.of_le (by simp))
  exact TauCeti.isCompleteVectorField_timeDependentSuspensionField hX isCompact_univ
    fun _ _ hy ↦ absurd (Set.mem_univ _) hy

private lemma reverseHamiltonian_spec {H_fn : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H_fn)) :
    let H_rev : ℝ → M → ℝ := fun t x ↦ -H_fn (1 - t) x
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H_rev) ∧
    (∀ x : M, TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H_rev t)) 0 1
      (TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H_fn t)) 0 1 x) = x) ∧
    (∀ x : M, TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H_fn t)) 0 1
      (TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H_rev t)) 0 1 x) = x) ∧
    TauCeti.Floer.hoferOscillation H_rev = TauCeti.Floer.hoferOscillation H_fn := by
  intro H_rev
  have hH_rev : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H_rev) :=
    (hH.comp ((contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd)).neg
  have hnd := (Fact.out : σ.IsSymplectic).isNondegenerate
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H_fn p.1) p.2⟩ :
        TangentBundle I M)) :=
    hnd.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) (hH.of_le (by simp))
  have hX_rev : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H_rev p.1) p.2⟩ :
        TangentBundle I M)) :=
    hnd.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) (hH_rev.of_le (by simp))
  have hcomp := hamiltonianSuspension_complete (σ := σ) hH
  have hleft : ∀ x : M,
      TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H_rev t)) 0 1
        (TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H_fn t)) 0 1 x) = x := by
    intro x
    let γ : ℝ → M := fun t ↦
      TauCeti.timeDependentFlowOf (fun s ↦ σ.hamiltonianVectorField (H_fn s)) 0 (1 - t) x
    have hγ : ∀ u ∈ Set.Ioo (-1 : ℝ) 2, HasMFDerivAt 𝓘(ℝ, ℝ) I γ u
        ((1 : ℝ →L[ℝ] ℝ).smulRight (σ.hamiltonianVectorField (H_rev u) (γ u))) := by
      intro u _
      have hd_flow :=
        TauCeti.hasMFDerivAt_timeDependentFlowOf hX
          (TauCeti.timeDependentFlowDomain_eq_univ hcomp ▸ Set.mem_univ ((0, 1 - u), x))
      have hd_sub : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ 1 - t) u
          (-ContinuousLinearMap.id ℝ ℝ) :=
        hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id u).const_sub 1)
      refine (hd_flow.comp u hd_sub).congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
      let r' : ℝ := r
      change (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (σ.hamiltonianVectorField (H_fn (1 - u)) (γ u)))
          ((-ContinuousLinearMap.id ℝ ℝ) r') =
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (σ.hamiltonianVectorField (-H_fn (1 - u)) (γ u))) r'
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
        neg_apply, ContinuousLinearMap.id_apply, map_neg,
        TauCeti.SmoothTwoForm.hamiltonianVectorField_neg, neg_smul, smul_neg]
    have heq := TauCeti.timeDependentFlowOf_eq_of_hasMFDerivAt hX_rev hγ
      (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 2)
      (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Ioo (-1) 2)
    simpa [γ] using heq
  have hright : ∀ x : M,
      TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H_fn t)) 0 1
        (TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H_rev t)) 0 1 x) = x := by
    intro x
    let φd := TauCeti.timeDependentFlowDiffeomorph hcomp le_rfl hX 0 1
    obtain ⟨y, hy⟩ := φd.surjective x
    have hy' : TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H_fn t)) 0 1 y = x :=
      (TauCeti.timeDependentFlowDiffeomorph_apply hcomp le_rfl hX 0 1 y).symm.trans hy
    rw [← hy', hleft y]
  have hosc : TauCeti.Floer.hoferOscillation H_rev = TauCeti.Floer.hoferOscillation H_fn := by
    have hsp : ∀ t : ℝ, TauCeti.Floer.spatialOscillation (H_rev t) =
        TauCeti.Floer.spatialOscillation (H_fn (1 - t)) := fun t ↦ by
      change TauCeti.Floer.spatialOscillation (-H_fn (1 - t)) = _
      exact TauCeti.Floer.spatialOscillation_neg _
    rw [TauCeti.Floer.hoferOscillation_def, TauCeti.Floer.hoferOscillation_def]
    simp_rw [hsp]
    simpa using intervalIntegral.integral_comp_sub_left
      (f := fun t ↦ TauCeti.Floer.spatialOscillation (H_fn t)) (1 : ℝ) (a := 0) (b := 1)
  exact ⟨hH_rev, hleft, hright, hosc⟩

private lemma concatHamiltonian_spec {H₁ H₂ : ℝ → M → ℝ}
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H₁))
    (hH₂ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H₂)) :
    let θ₁ : ℝ → ℝ := fun t ↦ Real.smoothTransition (3 * t)
    let θ₂ : ℝ → ℝ := fun t ↦ Real.smoothTransition (3 * t - 2)
    let H_cat : ℝ → M → ℝ := fun t x ↦ deriv θ₁ t * H₁ (θ₁ t) x + deriv θ₂ t * H₂ (θ₂ t) x
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H_cat) ∧
    (∀ x : M, TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H_cat t)) 0 1 x =
      TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₂ t)) 0 1
        (TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 0 1 x)) ∧
    TauCeti.Floer.hoferOscillation H_cat =
      TauCeti.Floer.hoferOscillation H₁ + TauCeti.Floer.hoferOscillation H₂ := by
  intro θ₁ θ₂ H_cat
  have hθ₁_cd : ContDiff ℝ ∞ θ₁ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hθ₂_cd : ContDiff ℝ ∞ θ₂ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hdθ₁_cd : ContDiff ℝ ∞ (deriv θ₁) := (contDiff_infty_iff_deriv.mp hθ₁_cd).2
  have hdθ₂_cd : ContDiff ℝ ∞ (deriv θ₂) := (contDiff_infty_iff_deriv.mp hθ₂_cd).2
  have hH_cat : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H_cat) := by
    have h1 := (hdθ₁_cd.contMDiff.comp contMDiff_fst).mul
      (hH₁.comp ((hθ₁_cd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    have h2 := (hdθ₂_cd.contMDiff.comp contMDiff_fst).mul
      (hH₂.comp ((hθ₂_cd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    exact h1.add h2
  have hnd := (Fact.out : σ.IsSymplectic).isNondegenerate
  have hX₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H₁ p.1) p.2⟩ : TangentBundle I M)) :=
    hnd.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) (hH₁.of_le (by simp))
  have hX₂ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H₂ p.1) p.2⟩ : TangentBundle I M)) :=
    hnd.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) (hH₂.of_le (by simp))
  have hXc : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H_cat p.1) p.2⟩ :
        TangentBundle I M)) :=
    hnd.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) (hH_cat.of_le (by simp))
  have hcomp₁ := hamiltonianSuspension_complete (σ := σ) hH₁
  have hcomp₂ := hamiltonianSuspension_complete (σ := σ) hH₂
  have hcompc := hamiltonianSuspension_complete (σ := σ) hH_cat
  have hdθ₁_nonneg : ∀ t, 0 ≤ deriv θ₁ t :=
    fun _ ↦ (Real.smoothTransition.monotone.comp fun _ _ h ↦ by linarith).deriv_nonneg
  have hdθ₂_nonneg : ∀ t, 0 ≤ deriv θ₂ t :=
    fun _ ↦ (Real.smoothTransition.monotone.comp fun _ _ h ↦ by linarith).deriv_nonneg
  have hdθ₂_zero : ∀ u < (2 / 3 : ℝ), deriv θ₂ u = 0 := fun u hu ↦ by
    have hev : θ₂ =ᶠ[𝓝 u] fun _ ↦ 0 :=
      (gt_mem_nhds hu).mono fun s hs ↦ Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hev.deriv_eq, deriv_const]
  have hdθ₁_zero : ∀ u > (1 / 3 : ℝ), deriv θ₁ u = 0 := fun u hu ↦ by
    have hev : θ₁ =ᶠ[𝓝 u] fun _ ↦ 1 :=
      (lt_mem_nhds hu).mono fun s hs ↦ Real.smoothTransition.one_of_one_le (by linarith)
    rw [hev.deriv_eq, deriv_const]
  have hflow_eq : ∀ x : M,
      TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H_cat t)) 0 1 x =
        TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₂ t)) 0 1
          (TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 0 1 x) := by
    intro x
    have hfirst :
        TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H_cat t)) 0 (1 / 2) x =
          TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 0 1 x := by
      let γ₁ : ℝ → M := fun t ↦
        TauCeti.timeDependentFlowOf (fun s ↦ σ.hamiltonianVectorField (H₁ s)) 0 (θ₁ t) x
      have hγ₁ : ∀ u ∈ Set.Ioo (-1 : ℝ) (2 / 3), HasMFDerivAt 𝓘(ℝ, ℝ) I γ₁ u
          ((1 : ℝ →L[ℝ] ℝ).smulRight (σ.hamiltonianVectorField (H_cat u) (γ₁ u))) := by
        intro u hu
        have hτ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ₁ u
            ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv θ₁ u)) := by
          have hd := (hθ₁_cd.differentiable (by simp) u).hasDerivAt.hasFDerivAt
          exact (hasMFDerivAt_iff_hasFDerivAt.mpr hd).congr_mfderiv
            (ContinuousLinearMap.ext fun _ ↦ rfl)
        have hcomp_d := TauCeti.hasMFDerivAt_timeDependentFlowOf_comp hcomp₁
          (hX₁.of_le le_rfl) hτ (hasMFDerivAt_const x u) 0
        have hcat_u : H_cat u = (deriv θ₁ u) • H₁ (θ₁ u) := by
          ext z; simp [H_cat, hdθ₂_zero u hu.2]
        refine hcomp_d.congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
        let r' : ℝ := r
        rw [hcat_u, TauCeti.SmoothTwoForm.hamiltonianVectorField_const_smul,
          add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add]
        change ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv θ₁ u)).smulRight
            (σ.hamiltonianVectorField (H₁ (θ₁ u)) (γ₁ u))) r' =
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (deriv θ₁ u • σ.hamiltonianVectorField (H₁ (θ₁ u)) (γ₁ u))) r'
        simp only [ContinuousLinearMap.smulRight_apply, smul_eq_mul, smul_smul]
      have heq := TauCeti.timeDependentFlowOf_eq_of_hasMFDerivAt hXc hγ₁
        (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Ioo (-1) (2 / 3))
        (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (-1) (2 / 3))
      have hθ0 : θ₁ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
      have hθhalf : θ₁ (1 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
      dsimp [γ₁] at heq
      rw [hθ0, TauCeti.timeDependentFlowOf_self, hθhalf] at heq
      exact heq
    have hsecond : ∀ y : M,
        TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H_cat t)) (1 / 2) 1 y =
          TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₂ t)) 0 1 y := by
      intro y
      let γ₂ : ℝ → M := fun t ↦
        TauCeti.timeDependentFlowOf (fun s ↦ σ.hamiltonianVectorField (H₂ s)) 0 (θ₂ t) y
      have hγ₂ : ∀ u ∈ Set.Ioo (1 / 3 : ℝ) 2, HasMFDerivAt 𝓘(ℝ, ℝ) I γ₂ u
          ((1 : ℝ →L[ℝ] ℝ).smulRight (σ.hamiltonianVectorField (H_cat u) (γ₂ u))) := by
        intro u hu
        have hτ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ₂ u
            ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv θ₂ u)) := by
          have hd := (hθ₂_cd.differentiable (by simp) u).hasDerivAt.hasFDerivAt
          exact (hasMFDerivAt_iff_hasFDerivAt.mpr hd).congr_mfderiv
            (ContinuousLinearMap.ext fun _ ↦ rfl)
        have hcomp_d := TauCeti.hasMFDerivAt_timeDependentFlowOf_comp hcomp₂
          (hX₂.of_le le_rfl) hτ (hasMFDerivAt_const y u) 0
        have hcat_u : H_cat u = (deriv θ₂ u) • H₂ (θ₂ u) := by
          ext z; simp [H_cat, hdθ₁_zero u hu.1]
        refine hcomp_d.congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
        let r' : ℝ := r
        rw [hcat_u, TauCeti.SmoothTwoForm.hamiltonianVectorField_const_smul,
          add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add]
        change ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv θ₂ u)).smulRight
            (σ.hamiltonianVectorField (H₂ (θ₂ u)) (γ₂ u))) r' =
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (deriv θ₂ u • σ.hamiltonianVectorField (H₂ (θ₂ u)) (γ₂ u))) r'
        simp only [ContinuousLinearMap.smulRight_apply, smul_eq_mul, smul_smul]
      have heq := TauCeti.timeDependentFlowOf_eq_of_hasMFDerivAt hXc hγ₂
        (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (1 / 3) 2)
        (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Ioo (1 / 3) 2)
      have hθhalf : θ₂ (1 / 2) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
      have hθ1 : θ₂ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
      dsimp [γ₂] at heq
      rw [hθhalf, TauCeti.timeDependentFlowOf_self, hθ1] at heq
      exact heq
    rw [← hfirst, ← hsecond]
    exact (TauCeti.timeDependentFlowOf_trans hcompc hXc 0 (1 / 2) 1 x).symm
  have hosc : TauCeti.Floer.hoferOscillation H_cat =
      TauCeti.Floer.hoferOscillation H₁ + TauCeti.Floer.hoferOscillation H₂ := by
    have hcontc := continuous_spatialOscillation hH_cat.continuous
    have hsplit : TauCeti.Floer.hoferOscillation H_cat =
        (∫ t in (0 : ℝ)..(1 / 2), TauCeti.Floer.spatialOscillation (H_cat t)) +
          (∫ t in (1 / 2 : ℝ)..1, TauCeti.Floer.spatialOscillation (H_cat t)) := by
      rw [TauCeti.Floer.hoferOscillation_def]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcontc.intervalIntegrable _ _) (hcontc.intervalIntegrable _ _)).symm
    have hL : (∫ t in (0 : ℝ)..(1 / 2), TauCeti.Floer.spatialOscillation (H_cat t)) =
        TauCeti.Floer.hoferOscillation H₁ := by
      have hcongr : (∫ t in (0 : ℝ)..(1 / 2), TauCeti.Floer.spatialOscillation (H_cat t)) =
          ∫ t in (0 : ℝ)..(1 / 2),
            TauCeti.Floer.spatialOscillation (H₁ (θ₁ t)) * deriv θ₁ t := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at ht
        have hcat_t : H_cat t = fun z ↦ deriv θ₁ t * H₁ (θ₁ t) z := by
          ext z; simp [H_cat, hdθ₂_zero t (by linarith [ht.2])]
        rw [hcat_t, TauCeti.Floer.spatialOscillation_smul, abs_of_nonneg (hdθ₁_nonneg t), mul_comm]
      rw [hcongr]
      have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (f := θ₁)
        (f' := deriv θ₁) (g := fun s ↦ TauCeti.Floer.spatialOscillation (H₁ s))
        (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
        hθ₁_cd.continuous.continuousOn
        (fun x _ ↦ (hθ₁_cd.differentiable (by simp) x).hasDerivAt)
        (fun x _ ↦ hdθ₁_nonneg x)
      have h0 : θ₁ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
      have h1 : θ₁ (1 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
      rw [TauCeti.Floer.hoferOscillation_def]
      change (∫ x in (0 : ℝ)..(1 / 2),
          ((fun s ↦ TauCeti.Floer.spatialOscillation (H₁ s)) ∘ θ₁) x * deriv θ₁ x) = _
      rw [hsub, h0, h1]
    have hR : (∫ t in (1 / 2 : ℝ)..1, TauCeti.Floer.spatialOscillation (H_cat t)) =
        TauCeti.Floer.hoferOscillation H₂ := by
      have hcongr : (∫ t in (1 / 2 : ℝ)..1, TauCeti.Floer.spatialOscillation (H_cat t)) =
          ∫ t in (1 / 2 : ℝ)..1,
            TauCeti.Floer.spatialOscillation (H₂ (θ₂ t)) * deriv θ₂ t := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at ht
        have hcat_t : H_cat t = fun z ↦ deriv θ₂ t * H₂ (θ₂ t) z := by
          ext z; simp [H_cat, hdθ₁_zero t (by linarith [ht.1])]
        rw [hcat_t, TauCeti.Floer.spatialOscillation_smul, abs_of_nonneg (hdθ₂_nonneg t), mul_comm]
      rw [hcongr]
      have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (f := θ₂)
        (f' := deriv θ₂) (g := fun s ↦ TauCeti.Floer.spatialOscillation (H₂ s))
        (a := (1 / 2 : ℝ)) (b := (1 : ℝ))
        hθ₂_cd.continuous.continuousOn
        (fun x _ ↦ (hθ₂_cd.differentiable (by simp) x).hasDerivAt)
        (fun x _ ↦ hdθ₂_nonneg x)
      have h0 : θ₂ (1 / 2) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
      have h1 : θ₂ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
      rw [TauCeti.Floer.hoferOscillation_def]
      change (∫ x in (1 / 2 : ℝ)..1,
          ((fun s ↦ TauCeti.Floer.spatialOscillation (H₂ s)) ∘ θ₂) x * deriv θ₂ x) = _
      rw [hsub, h0, h1]
    rw [hsplit, hL, hR]
  exact ⟨hH_cat, hflow_eq, hosc⟩

/-- The Hofer pseudodistance on `HamiltonianDiff σ` (`main.tex:283–284`), defined as the infimal
`TauCeti.Floer.hoferOscillation` among smooth time-dependent Hamiltonians generating `ψ ∘ φ⁻¹`. -/
noncomputable def hoferDist (φ ψ : HamiltonianDiff σ) : ℝ :=
  sInf { TauCeti.Floer.hoferOscillation H_fn |
    (H_fn : ℝ → M → ℝ) (_ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H_fn))
      (_ : TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H_fn t)) 0 1 ∘ φ = ψ) }

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [Fact σ.IsSymplectic] in
/-- Definitional unfolding of `hoferDist`. -/
theorem hoferDist_def (φ ψ : HamiltonianDiff σ) :
    hoferDist φ ψ =
      sInf { TauCeti.Floer.hoferOscillation H_fn |
        (H_fn : ℝ → M → ℝ) (_ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H_fn))
          (_ : TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H_fn t)) 0 1 ∘
            φ = ψ) } := rfl

private lemma nonempty_hoferDistSet (φ ψ : HamiltonianDiff σ) :
    { TauCeti.Floer.hoferOscillation H_fn |
      (H_fn : ℝ → M → ℝ) (_ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H_fn))
        (_ : TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H_fn t)) 0 1 ∘
          φ = ψ) }.Nonempty := by
  obtain ⟨H₁, hH₁, -, hfl₁⟩ :=
    TauCeti.SmoothTwoForm.isHamiltonianDiffeomorphism_iff.mp φ.isHamiltonian
  obtain ⟨H₂, hH₂, -, hfl₂⟩ :=
    TauCeti.SmoothTwoForm.isHamiltonianDiffeomorphism_iff.mp ψ.isHamiltonian
  obtain ⟨hH₁_rev, hleft₁, -, -⟩ := reverseHamiltonian_spec (σ := σ) hH₁
  obtain ⟨hH_cat, hcat_flow, -⟩ := concatHamiltonian_spec (σ := σ) hH₁_rev hH₂
  refine ⟨_, _, hH_cat, ?_, rfl⟩
  ext x
  change TauCeti.timeDependentFlowOf _ 0 1 (φ x) = ψ x
  rw [hcat_flow]
  have hfx : TauCeti.timeDependentFlowOf
      (fun t ↦ σ.hamiltonianVectorField (fun x ↦ -H₁ (1 - t) x)) 0 1 (φ x) = x := by
    rw [← congrFun hfl₁ x]
    exact hleft₁ x
  rw [hfx]
  exact congrFun hfl₂ x

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [Fact σ.IsSymplectic] in
private lemma bddBelow_hoferDistSet (φ ψ : HamiltonianDiff σ) :
    BddBelow { TauCeti.Floer.hoferOscillation H_fn |
      (H_fn : ℝ → M → ℝ) (_ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H_fn))
        (_ : TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H_fn t)) 0 1 ∘
          φ = ψ) } :=
  ⟨0, by
    rintro _ ⟨H_fn, hH, -, rfl⟩
    exact hoferOscillation_nonneg_of_smooth hH.continuous⟩

private lemma sInf_le_sInf_add_sInf_hofer {A B C : Set ℝ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hbC : BddBelow C)
    (h : ∀ a ∈ A, ∀ b ∈ B, ∃ c ∈ C, c ≤ a + b) :
    sInf C ≤ sInf A + sInf B := by
  have h1 : ∀ b ∈ B, sInf C - b ≤ sInf A := fun b hb ↦
    le_csInf hA fun a ha ↦ by
      obtain ⟨c, hc, hcab⟩ := h a ha b hb
      linarith [csInf_le hbC hc]
  rw [← sub_le_iff_le_add']
  refine le_csInf hB fun b hb ↦ ?_
  linarith [h1 b hb]

/-- Canonical Hofer `PseudoMetricSpace` instance on `HamiltonianDiff σ` (`main.tex:283–284`). -/
noncomputable instance instPseudoMetricSpaceHamiltonianDiff :
    PseudoMetricSpace (HamiltonianDiff σ) where
  dist := hoferDist
  dist_self φ := by
    apply le_antisymm
    · have h0_mem : TauCeti.Floer.hoferOscillation (fun (_ : ℝ) (_ : M) ↦ (0 : ℝ)) ∈
          { TauCeti.Floer.hoferOscillation H_fn |
            (H_fn : ℝ → M → ℝ) (_ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H_fn))
              (_ : TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H_fn t))
                0 1 ∘ φ = φ) } := by
        refine ⟨fun _ _ ↦ (0 : ℝ), contMDiff_const, ?_, rfl⟩
        ext x
        have hnd := (Fact.out : σ.IsSymplectic).isNondegenerate
        have hH0 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2
            (Function.uncurry fun (_ : ℝ) (_ : M) ↦ (0 : ℝ)) := contMDiff_const
        have hX0 : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
            (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (fun _ ↦ 0) p.2⟩ :
              TangentBundle I M)) :=
          hnd.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) hH0
        exact TauCeti.timeDependentFlowOf_eq_self_of_forall_eq_zero hX0
          (fun _ ↦ by simp [TauCeti.SmoothTwoForm.hamiltonianVectorField_const]) 0 1
      exact (csInf_le (bddBelow_hoferDistSet φ φ) h0_mem).trans_eq
        (by change TauCeti.Floer.hoferOscillation 0 = 0
            exact TauCeti.Floer.hoferOscillation_zero)
    · refine le_csInf (nonempty_hoferDistSet φ φ) ?_
      rintro _ ⟨_, hH, _, rfl⟩
      exact hoferOscillation_nonneg_of_smooth hH.continuous
  dist_comm φ ψ := by
    apply le_antisymm
    · refine le_csInf (nonempty_hoferDistSet ψ φ) ?_
      rintro _ ⟨H_fn, hH, hcomp, rfl⟩
      obtain ⟨hH_rev, hleft, -, hosc⟩ := reverseHamiltonian_spec (σ := σ) hH
      rw [← hosc]
      refine csInf_le (bddBelow_hoferDistSet φ ψ) ⟨_, hH_rev, ?_, rfl⟩
      ext x
      have hx := congrFun hcomp x
      dsimp at hx ⊢
      rw [← hx]
      exact hleft (ψ x)
    · refine le_csInf (nonempty_hoferDistSet φ ψ) ?_
      rintro _ ⟨H_fn, hH, hcomp, rfl⟩
      obtain ⟨hH_rev, hleft, -, hosc⟩ := reverseHamiltonian_spec (σ := σ) hH
      rw [← hosc]
      refine csInf_le (bddBelow_hoferDistSet ψ φ) ⟨_, hH_rev, ?_, rfl⟩
      ext x
      have hx := congrFun hcomp x
      dsimp at hx ⊢
      rw [← hx]
      exact hleft (φ x)
  dist_triangle φ χ ψ := by
    refine sInf_le_sInf_add_sInf_hofer (nonempty_hoferDistSet φ χ) (nonempty_hoferDistSet χ ψ)
      (bddBelow_hoferDistSet φ ψ) ?_
    rintro _ ⟨H₁, hH₁, hcomp₁, rfl⟩ _ ⟨H₂, hH₂, hcomp₂, rfl⟩
    obtain ⟨hH_cat, hcat_flow, hosc⟩ := concatHamiltonian_spec (σ := σ) hH₁ hH₂
    refine ⟨_, ⟨_, hH_cat, ?_, rfl⟩, hosc.le⟩
    ext x
    change TauCeti.timeDependentFlowOf _ 0 1 (φ x) = ψ x
    rw [hcat_flow]
    rw [show TauCeti.timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 0 1 (φ x) = χ x
        from congrFun hcomp₁ x]
    exact congrFun hcomp₂ x

/-- Characterization of `dist` on `HamiltonianDiff σ`. -/
theorem HamiltonianDiff.dist_eq (φ ψ : HamiltonianDiff σ) : dist φ ψ = hoferDist φ ψ := rfl

end HoferPseudoMetric

private instance instFactIsSymplecticSphere : Fact TauCeti.sphereAreaForm.IsSymplectic :=
  ⟨TauCeti.isSymplectic_sphereAreaForm⟩

/-- Non-vacuous witness on `(S², TauCeti.sphereAreaForm)` showing `HamiltonianDiff` is nontrivial
and satisfies positive tangent dimension using `TauCeti.sphereZRotation 1`. -/
theorem hamiltonianDiff_sphere_nontrivial :
    Nontrivial (HamiltonianDiff TauCeti.sphereAreaForm) ∧
      0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  let rot : HamiltonianDiff TauCeti.sphereAreaForm :=
    ⟨TauCeti.sphereZRotation 1,
      (TauCeti.SmoothTwoForm.isNondegenerateHamiltonianDiffeomorphism_iff.mp
        TauCeti.isNondegenerateHamiltonianDiffeomorphism_sphereZRotation_one).1⟩
  have hne : rot ≠ HamiltonianDiff.one TauCeti.sphereAreaForm := by
    intro h
    let eqPt : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨WithLp.toLp 2 ![1, 0, 0], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp⟩
    have he := congrArg (fun g : HamiltonianDiff TauCeti.sphereAreaForm ↦
      ((g eqPt : EuclideanSpace ℝ (Fin 3)) 0)) h
    have hcos : Real.cos 1 < 1 :=
      (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩ zero_lt_one).trans_eq Real.cos_zero
    have hval := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0)
      (TauCeti.coe_sphereZRotation 1 eqPt)
    change (TauCeti.sphereZRotation 1 eqPt : EuclideanSpace ℝ (Fin 3)) 0 =
      (eqPt : EuclideanSpace ℝ (Fin 3)) 0 at he
    rw [hval] at he
    norm_num [eqPt] at he
    linarith
  exact ⟨⟨⟨rot, HamiltonianDiff.one TauCeti.sphereAreaForm, hne⟩⟩, by simp⟩

end Papers.arxiv_2604_13089
