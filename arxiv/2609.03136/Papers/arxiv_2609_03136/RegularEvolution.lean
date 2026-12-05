/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Cissé, "Structural Compatibility and
   Uniform Stability of Temporally Degenerate Parabolic Systems", arXiv:2609.03136 (v1),
   https://arxiv.org/abs/2609.03136. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03136.Defs
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.GrowthBound

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Structural Analysis of the Regular Evolution (Section 5)

Formalization of Section 5 of Amadou Cissé, *Structural Compatibility and Uniform Stability of
Temporally Degenerate Parabolic Systems* (`arXiv:2609.03136v1`):

1. Generation of frozen `C₀`-semigroups for `-d A₀ - L` (in particular the frozen open-loop
   and closed-loop operators `𝒜(d)` and `𝒜_{K₁}(d)`) and bridge to `IsRegularEvolutionFamily`
   for constant parameter trajectories `d(t) ≡ d₀`.
2. Persistence of common invisible dynamics (, repaired under the
   reducing hypothesis `IsCommonInvisibleReducingSubspace`) and the resulting dynamic obstruction
   to uniform stabilization.
3. Frozen-family Hautus spectral necessary conditions (,
   equations  and ).

## Main declarations

* `Papers.arxiv_2609_03136.isDissipative_neg_smul_principal`,
  `Papers.arxiv_2609_03136.isMDissipative_neg_smul_principal`,
  `Papers.arxiv_2609_03136.exists_frozen_semigroup`,
  `Papers.arxiv_2609_03136.existsUnique_frozen_semigroup`,
  `Papers.arxiv_2609_03136.exists_frozenOpenLoop_semigroup`,
  `Papers.arxiv_2609_03136.exists_frozenClosedLoop_semigroup`,
  `Papers.arxiv_2609_03136.isRegularEvolutionFamily_of_generator_eq`
* `Papers.arxiv_2609_03136.frozenClosedLoop_eq_frozenOpenLoop_of_mem_invisible`,
  `Papers.arxiv_2609_03136.persistence_of_common_invisible_dynamics`,
  `Papers.arxiv_2609_03136.persistence_of_common_invisible_frozen_semigroup`,
  `Papers.arxiv_2609_03136.uniform_stability_implies_open_loop_on_invisible`,
  `Papers.arxiv_2609_03136.dynamic_obstruction_of_common_invisible_reducing`,
  `Papers.arxiv_2609_03136.dynamic_obstruction_const_of_common_invisible_reducing`
* `Papers.arxiv_2609_03136.frozen_semigroup_output_hautus`,
  `Papers.arxiv_2609_03136.frozen_semigroup_input_hautus`,
  `Papers.arxiv_2609_03136.frozen_family_hautus_necessary_conditions`

## Source correspondence

Corresponds to `sn-article.tex` (`arXiv:2609.03136v1`),
Section 5: ,
, and .

## Formalization Notes

Under the literal `IsCommonInvisibleSubspace` assumption alone,  and
 fail for unbounded `A₀` whose domain does not split across
`𝒱` (see `README.md#formalization-notes`). They hold under the repaired reducing hypothesis
`IsCommonInvisibleReducingSubspace`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_03136

open Filter MeasureTheory Set Submodule Topology WithLp
open scoped InnerProductSpace LinearPMap

/-! ### Frozen `C₀`-semigroup generation and regular evolution bridge -/

section FrozenSemigroups

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- If `A₀` is a principal operator and `0 ≤ d`, then `-(d • A₀)` is dissipative. -/
theorem isDissipative_neg_smul_principal {A₀ : X →ₗ.[ℝ] X} (hA₀ : IsPrincipalOperator A₀)
    {d : ℝ} (hd : 0 ≤ d) :
    TauCeti.Semigroups.IsDissipative (-(d • A₀)) := by
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]
  intro x
  have hx : (x : X) ∈ A₀.domain := x.2
  have hnn : 0 ≤ ⟪(x : X), A₀ ⟨(x : X), hx⟩⟫_ℝ := hA₀.isNonnegative.re_inner_nonneg ⟨(x : X), hx⟩
  change ⟪-(d • A₀ ⟨(x : X), hx⟩), (x : X)⟫_ℝ ≤ 0
  rw [inner_neg_left, real_inner_smul_left, real_inner_comm]
  exact neg_nonpos.mpr (mul_nonneg hd hnn)

/-- If `A₀` is a principal operator and `0 < d`, then `-(d • A₀)` is m-dissipative. -/
theorem isMDissipative_neg_smul_principal {A₀ : X →ₗ.[ℝ] X} (hA₀ : IsPrincipalOperator A₀)
    {d : ℝ} (hd : 0 < d) :
    TauCeti.Semigroups.IsMDissipative (-(d • A₀)) := by
  refine (isDissipative_neg_smul_principal hA₀ hd.le).isMDissipative (lambda := d) hd fun y ↦ ?_
  have hm1 : (-1 : ℝ) ∈ A₀.resolventSet :=
    LinearPMap.IsSelfAdjoint.neg_one_mem_resolventSet_of_isNonnegative
      hA₀.isSelfAdjoint hA₀.isNonnegative
  obtain ⟨x, hx⟩ := (A₀.smul_sub_bijective hm1).surjective ((-d⁻¹) • y)
  refine ⟨⟨(x : X), x.2⟩, ?_⟩
  have hval : d • (x : X) - (-(d • A₀)) ⟨(x : X), x.2⟩ = (-d) • ((-1 : ℝ) • (x : X) - A₀ x) := by
    simp only [LinearPMap.neg_apply, LinearPMap.smul_apply]
    module
  change (fun u : (-(d • A₀)).domain ↦ d • (u : X) - (-(d • A₀)) u) ⟨(x : X), x.2⟩ = y
  dsimp only
  dsimp only at hx
  rw [hval, hx, smul_smul, neg_mul_neg, mul_inv_cancel₀ hd.ne', one_smul]

/-- Existence of the frozen `C₀`-semigroup generated by `-d A₀ - L` for `0 < d` and bounded `L`. -/
theorem exists_frozen_semigroup {A₀ : X →ₗ.[ℝ] X} (hA₀ : IsPrincipalOperator A₀)
    (L : X →L[ℝ] X) {d : ℝ} (hd : 0 < d) :
    ∃ S : TauCeti.Semigroups.StronglyContinuousSemigroup X,
      S.generator = ((-L : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ (-(d • A₀)) ∧
        S.HasGrowthBound ‖L‖ 1 := by
  have hmd := isMDissipative_neg_smul_principal hA₀ hd
  have hdense : Dense ((-(d • A₀)).domain : Set X) := hA₀.dense_domain
  obtain ⟨S, hgen, hbound⟩ := hmd.exists_stronglyContinuousSemigroup_generator_eq_vadd hdense (-L)
  refine ⟨S, ?_, ?_⟩
  · simpa using hgen
  · simpa using hbound

/-- Uniqueness (with existence) of the frozen `C₀`-semigroup generated by `-d A₀ - L`. -/
theorem existsUnique_frozen_semigroup {A₀ : X →ₗ.[ℝ] X} (hA₀ : IsPrincipalOperator A₀)
    (L : X →L[ℝ] X) {d : ℝ} (hd : 0 < d) :
    ∃! S : TauCeti.Semigroups.StronglyContinuousSemigroup X,
      S.generator = ((-L : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ (-(d • A₀)) := by
  obtain ⟨S, hgen, -⟩ := exists_frozen_semigroup hA₀ L hd
  exact ⟨S, hgen, fun T hT ↦ TauCeti.Semigroups.StronglyContinuousSemigroup.eq_of_generator_eq
    (hT.trans hgen.symm)⟩

/-- Existence of the frozen open-loop semigroup generated by `frozenOpenLoop A₀ Aᵣ d`. -/
theorem exists_frozenOpenLoop_semigroup {A₀ : X →ₗ.[ℝ] X} (hA₀ : IsPrincipalOperator A₀)
    (Aᵣ : X →L[ℝ] X) {d : ℝ} (hd : 0 < d) :
    ∃ S : TauCeti.Semigroups.StronglyContinuousSemigroup X,
      S.generator = frozenOpenLoop A₀ Aᵣ d ∧ S.HasGrowthBound ‖Aᵣ‖ 1 := by
  rw [frozenOpenLoop_def]
  exact exists_frozen_semigroup hA₀ Aᵣ hd

/-- Existence of the frozen closed-loop semigroup generated by
`frozenClosedLoop A₀ Aᵣ B C K₁ d`. -/
theorem exists_frozenClosedLoop_semigroup {m p : ℕ} {A₀ : X →ₗ.[ℝ] X}
    (hA₀ : IsPrincipalOperator A₀) (Aᵣ : X →L[ℝ] X)
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)) {d : ℝ} (hd : 0 < d) :
    ∃ S : TauCeti.Semigroups.StronglyContinuousSemigroup X,
      S.generator = frozenClosedLoop A₀ Aᵣ B C K₁ d ∧
        S.HasGrowthBound ‖regularFeedbackOp Aᵣ B C K₁‖ 1 := by
  rw [frozenClosedLoop_def]
  exact exists_frozen_semigroup hA₀ (regularFeedbackOp Aᵣ B C K₁) hd

/-- A `C₀`-semigroup `S` generated by `-d₀ A₀ - L` defines a regular evolution family
`𝒰(t, s) = S(t - s)` for the constant parameter trajectory `d(t) ≡ d₀`. -/
theorem isRegularEvolutionFamily_of_generator_eq {A₀ : X →ₗ.[ℝ] X} {L : X →L[ℝ] X}
    {d₀ : ℝ} {S : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    (hgen : S.generator = ((-L : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ (-(d₀ • A₀))) :
    IsRegularEvolutionFamily (fun _ ↦ d₀) A₀ L (fun t s ↦ S.realOperator (t - s)) := by
  rw [isRegularEvolutionFamily_def]
  refine ⟨fun s _ ↦ ?_, fun r s t _ hrs hst ↦ ?_, fun s _ x ↦ ?_, fun s T _ hsT ↦ ?_⟩
  · simp [S.realOperator_zero]
  · have hsum : t - r = (t - s) + (s - r) := by ring
    rw [hsum, S.realOperator_add (t - s) (s - r) (sub_nonneg.mpr hst) (sub_nonneg.mpr hrs)]
  · exact ((S.continuous_realOperator_apply x).comp (continuous_sub_right s)).continuousOn
  · refine ⟨(S.domain : Set X), S.dense_domain, fun x hx ↦ ?_⟩
    obtain ⟨_, u', hu'_cont, hu'_sol⟩ :=
      TauCeti.Semigroups.isClassicalSolution_iff.mp (S.isClassicalSolution_realOperator ⟨x, hx⟩)
    let z : ℝ → X := fun t ↦ S.realOperator (t - s) x
    let z' : ℝ → X := fun t ↦ u' (t - s)
    have hz_cont : Continuous z := (S.continuous_realOperator_apply x).comp (continuous_sub_right s)
    have hz'_cont : ContinuousOn z' (Set.Icc s T) :=
      hu'_cont.comp (continuous_sub_right s).continuousOn fun t ht ↦ sub_nonneg.mpr ht.1
    have hz_int : IntegrableOn z (Set.Ioo s T) volume :=
      (hz_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hz'_int : IntegrableOn z' (Set.Ioo s T) volume :=
      (hz'_cont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo s T, isOpen_Ioo⟩ z z' 1 := by
      refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        (hz_int.locallyIntegrableOn) (hz'_int.locallyIntegrableOn) fun t ht ↦ ?_
      obtain ⟨_, hdw, _⟩ := hu'_sol (t - s) (sub_nonneg.mpr ht.1.le)
      have hda : HasDerivAt (fun τ ↦ S.realOperator τ x) (u' (t - s)) (t - s) :=
        hdw.hasDerivAt (Ici_mem_nhds (sub_pos.mpr ht.1))
      have hdz : HasDerivAt z (z' t) t := by
        simpa only [Function.comp_def, id_eq, one_smul] using
          hda.scomp t ((hasDerivAt_id t).sub_const s)
      simpa using hdz.hasFDerivAt.hasLineDerivAt 1
    refine ⟨z', ?_⟩
    rw [isStrongRegularSolutionOn_def]
    refine ⟨hsT, hz_cont.continuousOn, hz_int, hz'_int, hweak, ?_⟩
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
    obtain ⟨hut, -, heq⟩ := hu'_sol (t - s) (sub_nonneg.mpr ht.1.le)
    have hdom : z t ∈ A₀.domain := by
      have hut' : z t ∈ S.generator.domain := hut
      rw [hgen] at hut'
      exact hut'
    refine ⟨hdom, ?_⟩
    have hgen_eq : S.generator ⟨z t, hut⟩ =
        (((-L : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ (-(d₀ • A₀))) ⟨z t, hdom⟩ :=
      LinearPMap.congr_fun hgen hut hdom
    have hval : z' t = -L (z t) - d₀ • A₀ ⟨z t, hdom⟩ := by
      calc z' t = u' (t - s) := rfl
        _ = S.generator ⟨z t, hut⟩ := heq
        _ = (((-L : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ (-(d₀ • A₀))) ⟨z t, hdom⟩ := hgen_eq
        _ = (-L) (z t) + -(d₀ • A₀ ⟨z t, hdom⟩) := rfl
        _ = -L (z t) - d₀ • A₀ ⟨z t, hdom⟩ := by
          rw [neg_apply, sub_eq_add_neg]
    rw [hval]
    abel

end FrozenSemigroups

/-! ### Persistence of common invisible dynamics and dynamic obstruction -/

section InvisibleDynamics

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- On `A₀.domain ∩ 𝒱` for a common invisible subspace `𝒱`, the frozen closed-loop operator
agrees with the frozen open-loop operator and preserves `𝒱`. -/
theorem frozenClosedLoop_eq_frozenOpenLoop_of_mem_invisible {m p : ℕ}
    {A₀ : X →ₗ.[ℝ] X} {Aᵣ : X →L[ℝ] X}
    {B : EuclideanSpace ℝ (Fin m) →L[ℝ] X} {C : X →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {𝒱 : Submodule ℝ X} (h𝒱 : IsCommonInvisibleSubspace A₀ Aᵣ C 𝒱)
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)) (d : ℝ)
    (x : A₀.domain) (hx : (x : X) ∈ 𝒱) :
    frozenClosedLoop A₀ Aᵣ B C K₁ d ⟨(x : X), (frozenClosedLoop_domain A₀ Aᵣ B C K₁ d).symm ▸ x.2⟩
        = frozenOpenLoop A₀ Aᵣ d ⟨(x : X), (frozenOpenLoop_domain A₀ Aᵣ d).symm ▸ x.2⟩ ∧
      frozenClosedLoop A₀ Aᵣ B C K₁ d
        ⟨(x : X), (frozenClosedLoop_domain A₀ Aᵣ B C K₁ d).symm ▸ x.2⟩ ∈ 𝒱 := by
  rw [isCommonInvisibleSubspace_def] at h𝒱
  have hCx : C (x : X) = 0 := LinearMap.mem_ker.mp (h𝒱.2.1 hx)
  have hAx : A₀ x ∈ 𝒱 := h𝒱.2.2.2 x hx
  have hArx : Aᵣ (x : X) ∈ 𝒱 := h𝒱.2.2.1 (x : X) hx
  rw [frozenClosedLoop_apply, frozenOpenLoop_apply, hCx, map_zero, map_zero, add_zero]
  refine ⟨by rw [neg_smul]; abel, ?_⟩
  rw [neg_smul]
  exact 𝒱.sub_mem (𝒱.neg_mem (𝒱.smul_mem d hAx)) hArx

omit [CompleteSpace X] in
private lemma reducing_orthogonal_projection_props {m p : ℕ}
    {A₀ : X →ₗ.[ℝ] X} {Aᵣ : X →L[ℝ] X}
    {B : EuclideanSpace ℝ (Fin m) →L[ℝ] X} {C : X →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {𝒱 : Submodule ℝ X} [𝒱.HasOrthogonalProjection]
    (h𝒱 : IsCommonInvisibleReducingSubspace A₀ Aᵣ C 𝒱)
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    (∀ x : A₀.domain, ∃ hx : 𝒱ᗮ.starProjection (x : X) ∈ A₀.domain,
      A₀ ⟨𝒱ᗮ.starProjection (x : X), hx⟩ = 𝒱ᗮ.starProjection (A₀ x)) ∧
    (∀ x : X, C (𝒱ᗮ.starProjection x) = C x) ∧
    (∀ x : X, 𝒱ᗮ.starProjection (regularFeedbackOp Aᵣ B C K₁ x) =
      𝒱ᗮ.starProjection (regularFeedbackOp Aᵣ B C K₁ (𝒱ᗮ.starProjection x))) := by
  rw [isCommonInvisibleReducingSubspace_def, isCommonInvisibleSubspace_def] at h𝒱
  have hP_C (x : X) : C (𝒱.starProjection x) = 0 :=
    LinearMap.mem_ker.mp (h𝒱.1.2.1 (𝒱.starProjection_apply_mem x))
  have hP_Ar (x : X) : 𝒱ᗮ.starProjection (Aᵣ (𝒱.starProjection x)) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero
      (h𝒱.1.2.2.1 _ (𝒱.starProjection_apply_mem x))
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨hx, hAx⟩ := h𝒱.2 x
    have hQx_dom : 𝒱ᗮ.starProjection (x : X) ∈ A₀.domain := by
      rw [Submodule.starProjection_orthogonal_val]
      exact A₀.domain.sub_mem x.2 hx
    refine ⟨hQx_dom, ?_⟩
    have hsub : (⟨𝒱ᗮ.starProjection (x : X), hQx_dom⟩ : A₀.domain) =
        x - ⟨𝒱.starProjection (x : X), hx⟩ := by
      ext1
      change 𝒱ᗮ.starProjection (x : X) = (x : X) - 𝒱.starProjection (x : X)
      rw [Submodule.starProjection_orthogonal_val]
    rw [hsub, A₀.map_sub, hAx, Submodule.starProjection_orthogonal_val]
  · rw [Submodule.starProjection_orthogonal_val, map_sub, hP_C, sub_zero]
  · have hsplit : x = 𝒱.starProjection x + 𝒱ᗮ.starProjection x :=
      (Submodule.starProjection_add_starProjection_orthogonal x).symm
    have hP_L : 𝒱ᗮ.starProjection (regularFeedbackOp Aᵣ B C K₁ (𝒱.starProjection x)) = 0 := by
      rw [regularFeedbackOp_apply, hP_C, map_zero, map_zero, sub_zero, hP_Ar]
    conv_lhs => rw [hsplit]
    rw [map_add, map_add, hP_L, zero_add]

omit [CompleteSpace X] in
private lemma norm_sq_sub_eq_integral_inner {s r T : ℝ} {γ γ' : ℝ → X}
    (hsr : s ≤ r) (hrT : r ≤ T)
    (hγ_cont : ContinuousOn γ (Set.Icc s T))
    (hγ'_int : IntegrableOn γ' (Set.Ioo s T) volume)
    (hweak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo s T, isOpen_Ioo⟩ γ γ' 1) :
    ‖γ r‖ ^ 2 - ‖γ s‖ ^ 2 = ∫ τ in s..r, 2 * ⟪γ τ, γ' τ⟫_ℝ := by
  have hsT : s ≤ T := hsr.trans hrT
  have hac : AbsolutelyContinuousOnInterval γ s r :=
    (hweak.absolutelyContinuousOnInterval hγ'_int hγ_cont EventuallyEq.rfl hsT).mono
      (by rw [uIcc_of_le hsr, uIcc_of_le hsT]; exact Set.Icc_subset_Icc_right hrT)
  have hae : ∀ᵐ τ, τ ∈ uIoc s r → HasDerivAt γ (γ' τ) τ := by
    have h1 := hweak.ae_hasDerivAt (hγ_cont.mono Set.Ioo_subset_Icc_self) EventuallyEq.rfl hsT
    filter_upwards [h1] with τ hτ hmem
    refine hτ ?_
    rw [uIoc_of_le hsr] at hmem
    rw [uIoc_of_le hsT]
    exact ⟨hmem.1, hmem.2.trans hrT⟩
  have hftc := hac.integral_fderiv_apply_eq_sub hae (contDiff_norm_sq ℝ (n := 1))
  calc ‖γ r‖ ^ 2 - ‖γ s‖ ^ 2
      = ∫ τ in s..r, fderiv ℝ (fun x : X ↦ ‖x‖ ^ 2) (γ τ) (γ' τ) := hftc.symm
    _ = ∫ τ in s..r, 2 * ⟪γ τ, γ' τ⟫_ℝ := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [fderiv_norm_sq_apply (γ τ), smul_apply, innerSL_apply_apply, two_smul, ← two_mul]

omit [CompleteSpace X] in
private lemma intervalIntegrable_two_mul_inner {s r T : ℝ} {γ γ' : ℝ → X}
    (hsr : s ≤ r) (hrT : r ≤ T)
    (hγ_cont : ContinuousOn γ (Set.Icc s T))
    (hγ'_int : IntegrableOn γ' (Set.Ioo s T) volume) :
    IntervalIntegrable (fun τ ↦ 2 * ⟪γ τ, γ' τ⟫_ℝ) volume s r := by
  have hsT : s ≤ T := hsr.trans hrT
  have hsub : Set.Ioc s r ⊆ Set.Ioc s T := Set.Ioc_subset_Ioc_right hrT
  have hγ'_ioc : IntegrableOn γ' (Set.Ioc s T) volume :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hγ'_int
  have hγ'_sub : IntegrableOn γ' (Set.Ioc s r) volume := hγ'_ioc.mono_set hsub
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hγ_cont.norm).bddAbove
  have hbound : ∀ τ ∈ Set.Icc s T, ‖γ τ‖ ≤ M := fun τ hτ ↦
    hM ⟨τ, hτ, rfl⟩
  have hγ_aem : AEStronglyMeasurable γ (volume.restrict (Set.Ioc s r)) :=
    (hγ_cont.mono (Set.Ioc_subset_Icc_self.trans
      (Set.Icc_subset_Icc_right hrT))).aestronglyMeasurable measurableSet_Ioc
  have haesm : AEStronglyMeasurable (fun τ ↦ 2 * ⟪γ τ, γ' τ⟫_ℝ) (volume.restrict (Set.Ioc s r)) :=
    (hγ_aem.inner hγ'_sub.aestronglyMeasurable).const_mul 2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsr]
  refine (hγ'_sub.norm.const_mul (2 * M)).mono' haesm ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_
  have hτIcc : τ ∈ Set.Icc s T := ⟨hτ.1.le, hτ.2.trans hrT⟩
  calc ‖2 * ⟪γ τ, γ' τ⟫_ℝ‖
      = 2 * |⟪γ τ, γ' τ⟫_ℝ| := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
    _ ≤ 2 * (‖γ τ‖ * ‖γ' τ‖) := by
      gcongr
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (γ τ) (γ' τ)
    _ ≤ 2 * (M * ‖γ' τ‖) := by gcongr; exact hbound τ hτIcc
    _ = 2 * M * ‖γ' τ‖ := by ring

private lemma norm_sq_orthogonal_le_of_strong_solution {m p : ℕ}
    {A₀ : X →ₗ.[ℝ] X} (hA₀ : IsPrincipalOperator A₀) {Aᵣ : X →L[ℝ] X}
    {B : EuclideanSpace ℝ (Fin m) →L[ℝ] X} {C : X →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {𝒱 : Submodule ℝ X} [𝒱.HasOrthogonalProjection]
    (h𝒱 : IsCommonInvisibleReducingSubspace A₀ Aᵣ C 𝒱)
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus) {d : ℝ → ℝ}
    (hd : IsAdmissibleTrajectory dMinus dPlus d) {s T : ℝ} (hs : 0 ≤ s)
    {z z' : ℝ → X}
    (hsol : IsStrongRegularSolutionOn s T d A₀ (regularFeedbackOp Aᵣ B C K₁) z z') :
    ∀ r ∈ Set.Icc s T,
      ‖𝒱ᗮ.starProjection (z r)‖ ^ 2 ≤
        ‖𝒱ᗮ.starProjection (z s)‖ ^ 2 *
          Real.exp (2 * ‖regularFeedbackOp Aᵣ B C K₁‖ * (r - s)) := by
  let Q := 𝒱ᗮ.starProjection
  let L_K := regularFeedbackOp Aᵣ B C K₁
  obtain ⟨hQA₀, -, hQL⟩ := reducing_orthogonal_projection_props (B := B) h𝒱 K₁
  rw [isStrongRegularSolutionOn_def] at hsol
  obtain ⟨hsT, hz_cont, _, hz'_int, hweak, hpde⟩ := hsol
  let w : ℝ → X := fun τ ↦ Q (z τ)
  let w' : ℝ → X := fun τ ↦ Q (z' τ)
  have hw_cont : ContinuousOn w (Set.Icc s T) := Q.continuous.comp_continuousOn hz_cont
  have hw'_int : IntegrableOn w' (Set.Ioo s T) volume := Q.integrableOn_comp hz'_int
  have hweak_w : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo s T, isOpen_Ioo⟩ w w' 1 :=
    hweak.clm_comp Q
  have hderiv_bound :
      ∀ᵐ τ ∂(volume.restrict (Set.Ioo s T)), 2 * ⟪w τ, w' τ⟫_ℝ ≤ (2 * ‖L_K‖) * ‖w τ‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hpde] with τ hτ ⟨hdom, heq⟩
    obtain ⟨hQdom, hAQ⟩ := hQA₀ ⟨z τ, hdom⟩
    have hQ_eq : Q (z' τ) + d τ • Q (A₀ ⟨z τ, hdom⟩) + Q (L_K (z τ)) = 0 := by
      have h0 := congrArg Q heq
      simpa only [map_add, map_smul, map_zero] using h0
    have hw'_eq : w' τ = -(d τ • A₀ ⟨w τ, hQdom⟩) - Q (L_K (w τ)) := by
      apply eq_of_sub_eq_zero
      dsimp only [w, w', Q, L_K] at hQ_eq ⊢
      rw [← hAQ, hQL (z τ)] at hQ_eq
      calc 𝒱ᗮ.starProjection (z' τ) -
            (-(d τ • A₀ ⟨𝒱ᗮ.starProjection (z τ), hQdom⟩) -
              𝒱ᗮ.starProjection (regularFeedbackOp Aᵣ B C K₁ (𝒱ᗮ.starProjection (z τ))))
          = 𝒱ᗮ.starProjection (z' τ) + d τ • A₀ ⟨𝒱ᗮ.starProjection (z τ), hQdom⟩ +
              𝒱ᗮ.starProjection (regularFeedbackOp Aᵣ B C K₁ (𝒱ᗮ.starProjection (z τ))) := by
            abel
        _ = 0 := hQ_eq
    have hd_nonneg : 0 ≤ d τ := hdMinus.le.trans (hd.mem_Icc (hs.trans hτ.1.le)).1
    have hA_nonneg : 0 ≤ ⟪w τ, A₀ ⟨w τ, hQdom⟩⟫_ℝ := hA₀.isNonnegative.re_inner_nonneg ⟨w τ, hQdom⟩
    have hL_bound : -⟪w τ, Q (L_K (w τ))⟫_ℝ ≤ ‖L_K‖ * ‖w τ‖ ^ 2 := by
      have h1 : |⟪w τ, Q (L_K (w τ))⟫_ℝ| ≤ ‖w τ‖ * ‖Q (L_K (w τ))‖ := abs_real_inner_le_norm _ _
      have h2 : ‖Q (L_K (w τ))‖ ≤ ‖L_K‖ * ‖w τ‖ := by
        calc ‖Q (L_K (w τ))‖ ≤ ‖Q‖ * ‖L_K (w τ)‖ := Q.le_opNorm _
          _ ≤ 1 * (‖L_K‖ * ‖w τ‖) :=
            mul_le_mul (Submodule.starProjection_norm_le (K := 𝒱ᗮ) : ‖Q‖ ≤ 1)
              (L_K.le_opNorm _) (norm_nonneg _) zero_le_one
          _ = ‖L_K‖ * ‖w τ‖ := one_mul _
      nlinarith [neg_le_abs (⟪w τ, Q (L_K (w τ))⟫_ℝ), norm_nonneg (w τ)]
    have hinner : ⟪w τ, w' τ⟫_ℝ = -(d τ * ⟪w τ, A₀ ⟨w τ, hQdom⟩⟫_ℝ) - ⟪w τ, Q (L_K (w τ))⟫_ℝ := by
      rw [hw'_eq, inner_sub_right, inner_neg_right, real_inner_smul_right]
    linarith [mul_nonneg hd_nonneg hA_nonneg]
  have hint_all : ∀ r ∈ Set.Icc s T,
      ‖w r‖ ^ 2 ≤ ‖w s‖ ^ 2 + (2 * ‖L_K‖) * ∫ τ in s..r, ‖w τ‖ ^ 2 := by
    intro r hr
    have hftc := norm_sq_sub_eq_integral_inner hr.1 hr.2 hw_cont hw'_int hweak_w
    have hsubIcc : uIcc s r ⊆ Set.Icc s T := by
      rw [uIcc_of_le hr.1]
      exact Set.Icc_subset_Icc_right hr.2
    have hi1 : IntervalIntegrable (fun τ ↦ 2 * ⟪w τ, w' τ⟫_ℝ) volume s r :=
      intervalIntegrable_two_mul_inner hr.1 hr.2 hw_cont hw'_int
    have hi2 : IntervalIntegrable (fun τ ↦ (2 * ‖L_K‖) * ‖w τ‖ ^ 2) volume s r :=
      ((continuousOn_const.mul (hw_cont.norm.pow 2)).mono hsubIcc).intervalIntegrable
    have hi1_ioc : IntegrableOn (fun τ ↦ 2 * ⟪w τ, w' τ⟫_ℝ) (Set.Ioc s r) volume := by
      rw [← uIoc_of_le hr.1]
      exact hi1.def'
    have hi2_ioc : IntegrableOn (fun τ ↦ (2 * ‖L_K‖) * ‖w τ‖ ^ 2) (Set.Ioc s r) volume := by
      rw [← uIoc_of_le hr.1]
      exact hi2.def'
    have hmono : ∫ τ in s..r, 2 * ⟪w τ, w' τ⟫_ℝ ≤ ∫ τ in s..r, (2 * ‖L_K‖) * ‖w τ‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
      refine setIntegral_mono_ae_restrict hi1_ioc hi2_ioc ?_
      have h_oo : ∀ᵐ τ ∂(volume.restrict (Set.Ioo s r)),
          2 * ⟪w τ, w' τ⟫_ℝ ≤ (2 * ‖L_K‖) * ‖w τ‖ ^ 2 :=
        ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right hr.2) hderiv_bound
      exact (ae_restrict_congr_set Ioo_ae_eq_Ioc).mp h_oo
    conv_rhs at hmono => rw [intervalIntegral.integral_const_mul]
    linarith
  exact TauCeti.le_mul_exp_of_le_add_mul_integral (hw_cont.norm.pow 2) (by positivity) hint_all

private lemma norm_sq_diff_le_of_strong_solutions {m p : ℕ}
    {A₀ : X →ₗ.[ℝ] X} (hA₀ : IsPrincipalOperator A₀) {Aᵣ : X →L[ℝ] X}
    {B : EuclideanSpace ℝ (Fin m) →L[ℝ] X} {C : X →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {𝒱 : Submodule ℝ X} [𝒱.HasOrthogonalProjection]
    (h𝒱 : IsCommonInvisibleReducingSubspace A₀ Aᵣ C 𝒱)
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus) {d : ℝ → ℝ}
    (hd : IsAdmissibleTrajectory dMinus dPlus d) {s T : ℝ} (hs : 0 ≤ s)
    {z_cl z_cl' z_ol z_ol' : ℝ → X}
    (hcl : IsStrongRegularSolutionOn s T d A₀ (regularFeedbackOp Aᵣ B C K₁) z_cl z_cl')
    (hol : IsStrongRegularSolutionOn s T d A₀ Aᵣ z_ol z_ol') :
    let K_e := 2 * ‖Aᵣ‖ + 1
    let C₂ := ‖B.comp (K₁.comp C)‖ ^ 2 * (T - s) *
      Real.exp (2 * ‖regularFeedbackOp Aᵣ B C K₁‖ * (T - s))
    ‖z_cl T - z_ol T‖ ^ 2 ≤
      (‖z_cl s - z_ol s‖ ^ 2 + C₂ * ‖𝒱ᗮ.starProjection (z_cl s)‖ ^ 2) *
        Real.exp (K_e * (T - s)) := by
  let Q := 𝒱ᗮ.starProjection
  let F := B.comp (K₁.comp C)
  let K_e := 2 * ‖Aᵣ‖ + 1
  let C₂ := ‖F‖ ^ 2 * (T - s) * Real.exp (2 * ‖regularFeedbackOp Aᵣ B C K₁‖ * (T - s))
  obtain ⟨-, hC_Q, -⟩ := reducing_orthogonal_projection_props (B := B) h𝒱 K₁
  have hQ_bound := norm_sq_orthogonal_le_of_strong_solution hA₀ h𝒱 K₁ hdMinus hd hs hcl
  rw [isStrongRegularSolutionOn_def] at hcl hol
  obtain ⟨hsT, hzc_cont, _, hzc'_int, hweak_c, hpde_c⟩ := hcl
  obtain ⟨-, hzo_cont, _, hzo'_int, hweak_o, hpde_o⟩ := hol
  let e : ℝ → X := fun τ ↦ z_cl τ - z_ol τ
  let e' : ℝ → X := fun τ ↦ z_cl' τ - z_ol' τ
  have he_cont : ContinuousOn e (Set.Icc s T) := hzc_cont.sub hzo_cont
  have he'_int : IntegrableOn e' (Set.Ioo s T) volume := hzc'_int.sub hzo'_int
  have hweak_e : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo s T, isOpen_Ioo⟩ e e' 1 :=
    hweak_c.sub hweak_o
  have hderiv_bound : ∀ᵐ τ ∂(volume.restrict (Set.Ioo s T)),
      2 * ⟪e τ, e' τ⟫_ℝ ≤ K_e * ‖e τ‖ ^ 2 + ‖F‖ ^ 2 * ‖Q (z_cl τ)‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hpde_c, hpde_o] with τ hτ
      ⟨hc_dom, heq_c⟩ ⟨ho_dom, heq_o⟩
    have hdom_e : e τ ∈ A₀.domain := A₀.domain.sub_mem hc_dom ho_dom
    have hAe : A₀ ⟨e τ, hdom_e⟩ = A₀ ⟨z_cl τ, hc_dom⟩ - A₀ ⟨z_ol τ, ho_dom⟩ := by
      have hsub : (⟨e τ, hdom_e⟩ : A₀.domain) = ⟨z_cl τ, hc_dom⟩ - ⟨z_ol τ, ho_dom⟩ := rfl
      rw [hsub, A₀.map_sub]
    have he'_eq : e' τ = -(d τ • A₀ ⟨e τ, hdom_e⟩) - Aᵣ (e τ) + F (Q (z_cl τ)) := by
      have hF : F (Q (z_cl τ)) = B (K₁ (C (z_cl τ))) := by
        change B (K₁ (C (Q (z_cl τ)))) = B (K₁ (C (z_cl τ)))
        rw [hC_Q (z_cl τ)]
      rw [hF]
      apply eq_of_sub_eq_zero
      have hreg : regularFeedbackOp Aᵣ B C K₁ (z_cl τ) = Aᵣ (z_cl τ) - B (K₁ (C (z_cl τ))) :=
        regularFeedbackOp_apply Aᵣ B C K₁ (z_cl τ)
      rw [hreg] at heq_c
      calc e' τ - (-(d τ • A₀ ⟨e τ, hdom_e⟩) - Aᵣ (e τ) + B (K₁ (C (z_cl τ))))
          = (z_cl' τ - z_ol' τ) + d τ • (A₀ ⟨z_cl τ, hc_dom⟩ - A₀ ⟨z_ol τ, ho_dom⟩) +
              Aᵣ (z_cl τ - z_ol τ) - B (K₁ (C (z_cl τ))) := by
            rw [hAe]
            dsimp only [e, e']
            abel
        _ = (z_cl' τ + d τ • A₀ ⟨z_cl τ, hc_dom⟩ + (Aᵣ (z_cl τ) - B (K₁ (C (z_cl τ))))) -
              (z_ol' τ + d τ • A₀ ⟨z_ol τ, ho_dom⟩ + Aᵣ (z_ol τ)) := by
            rw [map_sub, smul_sub]
            abel
        _ = 0 := by rw [heq_c, heq_o, sub_self]
    have hd_nonneg : 0 ≤ d τ := hdMinus.le.trans (hd.mem_Icc (hs.trans hτ.1.le)).1
    have hA_nonneg : 0 ≤ ⟪e τ, A₀ ⟨e τ, hdom_e⟩⟫_ℝ :=
      hA₀.isNonnegative.re_inner_nonneg ⟨e τ, hdom_e⟩
    have hAr_bound : -⟪e τ, Aᵣ (e τ)⟫_ℝ ≤ ‖Aᵣ‖ * ‖e τ‖ ^ 2 := by
      have h1 : |⟪e τ, Aᵣ (e τ)⟫_ℝ| ≤ ‖e τ‖ * ‖Aᵣ (e τ)‖ := abs_real_inner_le_norm _ _
      have h2 : ‖Aᵣ (e τ)‖ ≤ ‖Aᵣ‖ * ‖e τ‖ := Aᵣ.le_opNorm _
      nlinarith [neg_le_abs (⟪e τ, Aᵣ (e τ)⟫_ℝ), norm_nonneg (e τ)]
    have hF_bound : 2 * ⟪e τ, F (Q (z_cl τ))⟫_ℝ ≤ ‖e τ‖ ^ 2 + ‖F‖ ^ 2 * ‖Q (z_cl τ)‖ ^ 2 := by
      have h1 : |⟪e τ, F (Q (z_cl τ))⟫_ℝ| ≤ ‖e τ‖ * ‖F (Q (z_cl τ))‖ := abs_real_inner_le_norm _ _
      have h2 : ‖F (Q (z_cl τ))‖ ≤ ‖F‖ * ‖Q (z_cl τ)‖ := F.le_opNorm _
      have hsq : 2 * (‖e τ‖ * (‖F‖ * ‖Q (z_cl τ)‖)) ≤ ‖e τ‖ ^ 2 + (‖F‖ * ‖Q (z_cl τ)‖) ^ 2 := by
        nlinarith [sq_nonneg (‖e τ‖ - ‖F‖ * ‖Q (z_cl τ)‖)]
      have h3 : ⟪e τ, F (Q (z_cl τ))⟫_ℝ ≤ ‖e τ‖ * (‖F‖ * ‖Q (z_cl τ)‖) := by
        calc ⟪e τ, F (Q (z_cl τ))⟫_ℝ ≤ |⟪e τ, F (Q (z_cl τ))⟫_ℝ| := le_abs_self _
          _ ≤ ‖e τ‖ * ‖F (Q (z_cl τ))‖ := h1
          _ ≤ ‖e τ‖ * (‖F‖ * ‖Q (z_cl τ)‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      nlinarith
    have hinner : ⟪e τ, e' τ⟫_ℝ =
        -(d τ * ⟪e τ, A₀ ⟨e τ, hdom_e⟩⟫_ℝ) - ⟪e τ, Aᵣ (e τ)⟫_ℝ + ⟪e τ, F (Q (z_cl τ))⟫_ℝ := by
      rw [he'_eq, inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right]
    have hA_term : -(d τ * ⟪e τ, A₀ ⟨e τ, hdom_e⟩⟫_ℝ) ≤ 0 :=
      neg_nonpos.mpr (mul_nonneg hd_nonneg hA_nonneg)
    dsimp only [K_e]
    linarith
  have hQ_int_bound : ∀ r ∈ Set.Icc s T,
      ‖F‖ ^ 2 * ∫ τ in s..r, ‖Q (z_cl τ)‖ ^ 2 ≤ C₂ * ‖Q (z_cl s)‖ ^ 2 := by
    intro r hr
    have hQ_const : ∀ τ ∈ Set.Ioc s r,
        ‖Q (z_cl τ)‖ ^ 2 ≤
          ‖Q (z_cl s)‖ ^ 2 * Real.exp (2 * ‖regularFeedbackOp Aᵣ B C K₁‖ * (T - s)) := by
      intro τ hτ
      have hτIcc : τ ∈ Set.Icc s T := ⟨hτ.1.le, hτ.2.trans hr.2⟩
      refine (hQ_bound τ hτIcc).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hτIcc.2 s) (by positivity)
    have hsubIcc : uIcc s r ⊆ Set.Icc s T := by
      rw [uIcc_of_le hr.1]
      exact Set.Icc_subset_Icc_right hr.2
    have hQ_int : IntervalIntegrable (fun τ ↦ ‖Q (z_cl τ)‖ ^ 2) volume s r :=
      (((Q.continuous.comp_continuousOn hzc_cont).norm.pow 2).mono hsubIcc).intervalIntegrable
    have hQ_ioc : IntegrableOn (fun τ ↦ ‖Q (z_cl τ)‖ ^ 2) (Set.Ioc s r) volume := by
      rw [← uIoc_of_le hr.1]
      exact hQ_int.def'
    have h_le : ∫ τ in s..r, ‖Q (z_cl τ)‖ ^ 2 ≤
        (r - s) * (‖Q (z_cl s)‖ ^ 2 * Real.exp (2 * ‖regularFeedbackOp Aᵣ B C K₁‖ * (T - s))) := by
      rw [intervalIntegral.integral_of_le hr.1]
      calc ∫ τ in Set.Ioc s r, ‖Q (z_cl τ)‖ ^ 2
          ≤ ∫ τ in Set.Ioc s r,
              ‖Q (z_cl s)‖ ^ 2 * Real.exp (2 * ‖regularFeedbackOp Aᵣ B C K₁‖ * (T - s)) := by
            refine setIntegral_mono_on hQ_ioc (integrableOn_const (by simp))
              measurableSet_Ioc hQ_const
        _ = (r - s) * (‖Q (z_cl s)‖ ^ 2 *
              Real.exp (2 * ‖regularFeedbackOp Aᵣ B C K₁‖ * (T - s))) := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le hr.1, smul_eq_mul]
    have h_le' : ∫ τ in s..r, ‖Q (z_cl τ)‖ ^ 2 ≤
        (T - s) * (‖Q (z_cl s)‖ ^ 2 * Real.exp (2 * ‖regularFeedbackOp Aᵣ B C K₁‖ * (T - s))) := by
      refine h_le.trans ?_
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right hr.2 s) (by positivity)
    calc ‖F‖ ^ 2 * ∫ τ in s..r, ‖Q (z_cl τ)‖ ^ 2
        ≤ ‖F‖ ^ 2 * ((T - s) *
            (‖Q (z_cl s)‖ ^ 2 * Real.exp (2 * ‖regularFeedbackOp Aᵣ B C K₁‖ * (T - s)))) :=
          mul_le_mul_of_nonneg_left h_le' (sq_nonneg _)
      _ = C₂ * ‖Q (z_cl s)‖ ^ 2 := by dsimp only [C₂]; ring
  have hint_all : ∀ r ∈ Set.Icc s T,
      ‖e r‖ ^ 2 ≤ (‖e s‖ ^ 2 + C₂ * ‖Q (z_cl s)‖ ^ 2) + K_e * ∫ τ in s..r, ‖e τ‖ ^ 2 := by
    intro r hr
    have hftc := norm_sq_sub_eq_integral_inner hr.1 hr.2 he_cont he'_int hweak_e
    have hsubIcc : uIcc s r ⊆ Set.Icc s T := by
      rw [uIcc_of_le hr.1]
      exact Set.Icc_subset_Icc_right hr.2
    have hi1 : IntervalIntegrable (fun τ ↦ 2 * ⟪e τ, e' τ⟫_ℝ) volume s r :=
      intervalIntegrable_two_mul_inner hr.1 hr.2 he_cont he'_int
    have hi_e : IntervalIntegrable (fun τ ↦ K_e * ‖e τ‖ ^ 2) volume s r :=
      ((continuousOn_const.mul (he_cont.norm.pow 2)).mono hsubIcc).intervalIntegrable
    have hi_Q : IntervalIntegrable (fun τ ↦ ‖F‖ ^ 2 * ‖Q (z_cl τ)‖ ^ 2) volume s r :=
      ((continuousOn_const.mul ((Q.continuous.comp_continuousOn hzc_cont).norm.pow 2)).mono
        hsubIcc).intervalIntegrable
    have hi1_ioc : IntegrableOn (fun τ ↦ 2 * ⟪e τ, e' τ⟫_ℝ) (Set.Ioc s r) volume := by
      rw [← uIoc_of_le hr.1]
      exact hi1.def'
    have hi_sum_ioc :
        IntegrableOn (fun τ ↦ K_e * ‖e τ‖ ^ 2 + ‖F‖ ^ 2 * ‖Q (z_cl τ)‖ ^ 2)
          (Set.Ioc s r) volume := by
      rw [← uIoc_of_le hr.1]
      exact (hi_e.add hi_Q).def'
    have hmono : ∫ τ in s..r, 2 * ⟪e τ, e' τ⟫_ℝ ≤
        ∫ τ in s..r, (K_e * ‖e τ‖ ^ 2 + ‖F‖ ^ 2 * ‖Q (z_cl τ)‖ ^ 2) := by
      rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
      refine setIntegral_mono_ae_restrict hi1_ioc hi_sum_ioc ?_
      have h_oo : ∀ᵐ τ ∂(volume.restrict (Set.Ioo s r)),
          2 * ⟪e τ, e' τ⟫_ℝ ≤ K_e * ‖e τ‖ ^ 2 + ‖F‖ ^ 2 * ‖Q (z_cl τ)‖ ^ 2 :=
        ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right hr.2) hderiv_bound
      exact (ae_restrict_congr_set Ioo_ae_eq_Ioc).mp h_oo
    conv_rhs at hmono =>
      rw [intervalIntegral.integral_add hi_e hi_Q, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    linarith [hQ_int_bound r hr]
  exact TauCeti.le_mul_exp_of_le_add_mul_integral (he_cont.norm.pow 2) (by positivity) hint_all
    T ⟨hsT, le_rfl⟩

/-- **Persistence of Common Invisible Dynamics** (, repaired under
`IsCommonInvisibleReducingSubspace`): for any admissible trajectory `d`, any regular closed-loop
evolution family `𝒰_cl`, any regular open-loop evolution family `𝒰_ol`, all `0 ≤ s ≤ t`, and
all `z₀ ∈ 𝒱`, `𝒰_cl t s z₀` stays in `𝒱` and coincides with `𝒰_ol t s z₀`. -/
theorem persistence_of_common_invisible_dynamics {m p : ℕ}
    {A₀ : X →ₗ.[ℝ] X} (hA₀ : IsPrincipalOperator A₀) {Aᵣ : X →L[ℝ] X}
    {B : EuclideanSpace ℝ (Fin m) →L[ℝ] X} {C : X →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {𝒱 : Submodule ℝ X} [𝒱.HasOrthogonalProjection]
    (h𝒱 : IsCommonInvisibleReducingSubspace A₀ Aᵣ C 𝒱)
    {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus) {d : ℝ → ℝ}
    (hd : IsAdmissibleTrajectory dMinus dPlus d)
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {𝒰_cl 𝒰_ol : ℝ → ℝ → X →L[ℝ] X}
    (h𝒰_cl : IsRegularEvolutionFamily d A₀ (regularFeedbackOp Aᵣ B C K₁) 𝒰_cl)
    (h𝒰_ol : IsRegularEvolutionFamily d A₀ Aᵣ 𝒰_ol)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {z₀ : X} (hz₀ : z₀ ∈ 𝒱) :
    𝒰_cl t s z₀ ∈ 𝒱 ∧ 𝒰_cl t s z₀ = 𝒰_ol t s z₀ := by
  let Q := 𝒱ᗮ.starProjection
  have hQ_z₀ : Q z₀ = 0 := Submodule.starProjection_orthogonal_apply_eq_zero hz₀
  rw [isRegularEvolutionFamily_def] at h𝒰_cl h𝒰_ol
  obtain ⟨S_cl, hS_cl_dense, hS_cl_sol⟩ := h𝒰_cl.2.2.2 s t hs hst
  obtain ⟨S_ol, hS_ol_dense, hS_ol_sol⟩ := h𝒰_ol.2.2.2 s t hs hst
  have hQ_all : ∀ x : X,
      ‖Q (𝒰_cl t s x)‖ ^ 2 ≤
        ‖Q x‖ ^ 2 * Real.exp (2 * ‖regularFeedbackOp Aᵣ B C K₁‖ * (t - s)) := by
    have hdense_le : ∀ x ∈ S_cl,
        ‖Q (𝒰_cl t s x)‖ ^ 2 ≤
          ‖Q x‖ ^ 2 * Real.exp (2 * ‖regularFeedbackOp Aᵣ B C K₁‖ * (t - s)) := by
      intro x hx
      obtain ⟨z_cl', hsol⟩ := hS_cl_sol x hx
      have h1 := norm_sq_orthogonal_le_of_strong_solution hA₀ h𝒱 K₁ hdMinus hd hs hsol
        t ⟨hst, le_rfl⟩
      simpa only [h𝒰_cl.1 s hs, ContinuousLinearMap.id_apply] using h1
    have hclosed : IsClosed {x : X |
        ‖Q (𝒰_cl t s x)‖ ^ 2 ≤
          ‖Q x‖ ^ 2 * Real.exp (2 * ‖regularFeedbackOp Aᵣ B C K₁‖ * (t - s))} :=
      isClosed_le ((Q.comp (𝒰_cl t s)).continuous.norm.pow 2)
        ((Q.continuous.norm.pow 2).mul continuous_const)
    exact fun x ↦ hclosed.closure_subset (hS_cl_dense.closure_eq ▸ Set.mem_univ x |> fun h ↦
      closure_mono (fun y hy ↦ hdense_le y hy) h)
  have hmem : 𝒰_cl t s z₀ ∈ 𝒱 := by
    have h0 : ‖Q (𝒰_cl t s z₀)‖ ^ 2 ≤ 0 := by
      simpa [hQ_z₀] using hQ_all z₀
    have hQ_zero : Q (𝒰_cl t s z₀) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
    have hmem_orth : 𝒰_cl t s z₀ ∈ 𝒱ᗮᗮ :=
      (Submodule.starProjection_apply_eq_zero_iff (K := 𝒱ᗮ)).mp hQ_zero
    rwa [Submodule.orthogonal_orthogonal] at hmem_orth
  let K_e := 2 * ‖Aᵣ‖ + 1
  let C₂ := ‖B.comp (K₁.comp C)‖ ^ 2 * (t - s) *
    Real.exp (2 * ‖regularFeedbackOp Aᵣ B C K₁‖ * (t - s))
  have hdiff_all : ∀ p : X × X,
      ‖𝒰_cl t s p.1 - 𝒰_ol t s p.2‖ ^ 2 ≤
        (‖p.1 - p.2‖ ^ 2 + C₂ * ‖Q p.1‖ ^ 2) * Real.exp (K_e * (t - s)) := by
    have hdense_le : ∀ p ∈ S_cl ×ˢ S_ol,
        ‖𝒰_cl t s p.1 - 𝒰_ol t s p.2‖ ^ 2 ≤
          (‖p.1 - p.2‖ ^ 2 + C₂ * ‖Q p.1‖ ^ 2) * Real.exp (K_e * (t - s)) := by
      rintro ⟨x_cl, x_ol⟩ ⟨hx_cl, hx_ol⟩
      obtain ⟨z_cl', hcl⟩ := hS_cl_sol x_cl hx_cl
      obtain ⟨z_ol', hol⟩ := hS_ol_sol x_ol hx_ol
      have h1 := norm_sq_diff_le_of_strong_solutions hA₀ h𝒱 K₁ hdMinus hd hs hcl hol
      simpa only [h𝒰_cl.1 s hs, h𝒰_ol.1 s hs, ContinuousLinearMap.id_apply] using h1
    have hclosed : IsClosed {p : X × X |
        ‖𝒰_cl t s p.1 - 𝒰_ol t s p.2‖ ^ 2 ≤
          (‖p.1 - p.2‖ ^ 2 + C₂ * ‖Q p.1‖ ^ 2) * Real.exp (K_e * (t - s))} := by
      refine isClosed_le ?_ ?_
      · exact ((((𝒰_cl t s).continuous.comp continuous_fst).sub
          ((𝒰_ol t s).continuous.comp continuous_snd)).norm.pow 2)
      · exact ((((continuous_fst.sub continuous_snd).norm.pow 2).add
          (continuous_const.mul ((Q.continuous.comp continuous_fst).norm.pow 2))).mul
          continuous_const)
    have hprod_dense : Dense (S_cl ×ˢ S_ol) := hS_cl_dense.prod hS_ol_dense
    exact fun p ↦ hclosed.closure_subset (hprod_dense.closure_eq ▸ Set.mem_univ p |> fun h ↦
      closure_mono (fun q hq ↦ hdense_le q hq) h)
  have heq : 𝒰_cl t s z₀ = 𝒰_ol t s z₀ := by
    have h0 : ‖𝒰_cl t s z₀ - 𝒰_ol t s z₀‖ ^ 2 ≤ 0 := by
      simpa [hQ_z₀] using hdiff_all (z₀, z₀)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))))
  exact ⟨hmem, heq⟩

/-- Frozen-semigroup specialization of `persistence_of_common_invisible_dynamics`. -/
theorem persistence_of_common_invisible_frozen_semigroup {m p : ℕ}
    {A₀ : X →ₗ.[ℝ] X} (hA₀ : IsPrincipalOperator A₀) {Aᵣ : X →L[ℝ] X}
    {B : EuclideanSpace ℝ (Fin m) →L[ℝ] X} {C : X →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {𝒱 : Submodule ℝ X} [𝒱.HasOrthogonalProjection]
    (h𝒱 : IsCommonInvisibleReducingSubspace A₀ Aᵣ C 𝒱)
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    {S_cl S_ol : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    (hS_cl : S_cl.generator = frozenClosedLoop A₀ Aᵣ B C K₁ d₀)
    (hS_ol : S_ol.generator = frozenOpenLoop A₀ Aᵣ d₀)
    {t : ℝ} (ht : 0 ≤ t) {z₀ : X} (hz₀ : z₀ ∈ 𝒱) :
    S_cl.realOperator t z₀ ∈ 𝒱 ∧ S_cl.realOperator t z₀ = S_ol.realOperator t z₀ := by
  have hS_cl' : S_cl.generator =
      ((-regularFeedbackOp Aᵣ B C K₁ : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ (-(d₀ • A₀)) := by
    rwa [← frozenClosedLoop_def A₀ Aᵣ B C K₁ d₀]
  have hS_ol' : S_ol.generator = ((-Aᵣ : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ (-(d₀ • A₀)) := by
    rwa [← frozenOpenLoop_def A₀ Aᵣ d₀]
  have h1 := persistence_of_common_invisible_dynamics hA₀ h𝒱 hd₀
    (isAdmissibleTrajectory_const (Set.left_mem_Icc.mpr le_rfl)) K₁
    (isRegularEvolutionFamily_of_generator_eq hS_cl')
    (isRegularEvolutionFamily_of_generator_eq hS_ol') le_rfl ht hz₀
  simpa only [sub_zero] using h1

/-- If a regular closed-loop evolution family satisfies a uniform exponential bound `(M, ω)`, then
any regular open-loop evolution family satisfies the same exponential bound on `𝒱`. -/
theorem uniform_stability_implies_open_loop_on_invisible {m p : ℕ}
    {A₀ : X →ₗ.[ℝ] X} (hA₀ : IsPrincipalOperator A₀) {Aᵣ : X →L[ℝ] X}
    {B : EuclideanSpace ℝ (Fin m) →L[ℝ] X} {C : X →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {𝒱 : Submodule ℝ X} [𝒱.HasOrthogonalProjection]
    (h𝒱 : IsCommonInvisibleReducingSubspace A₀ Aᵣ C 𝒱)
    {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus) {d : ℝ → ℝ}
    (hd : IsAdmissibleTrajectory dMinus dPlus d)
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {𝒰_cl 𝒰_ol : ℝ → ℝ → X →L[ℝ] X}
    (h𝒰_cl : IsRegularEvolutionFamily d A₀ (regularFeedbackOp Aᵣ B C K₁) 𝒰_cl)
    (h𝒰_ol : IsRegularEvolutionFamily d A₀ Aᵣ 𝒰_ol)
    {M ω : ℝ} (hstab : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖𝒰_cl t s‖ ≤ M * Real.exp (-ω * (t - s)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {z₀ : X} (hz₀ : z₀ ∈ 𝒱) :
    ‖𝒰_ol t s z₀‖ ≤ M * Real.exp (-ω * (t - s)) * ‖z₀‖ := by
  have heq := (persistence_of_common_invisible_dynamics hA₀ h𝒱 hdMinus hd K₁ h𝒰_cl h𝒰_ol hs hst
    hz₀).2
  rw [← heq]
  exact ((𝒰_cl t s).le_opNorm z₀).trans
    (mul_le_mul_of_nonneg_right (hstab s t hs hst) (norm_nonneg z₀))

/-- **Dynamic Obstruction to Uniform Stabilization** (, repaired
under `IsCommonInvisibleReducingSubspace`): if an open-loop regular evolution family fails uniform
exponential decay on some `z₀ ∈ 𝒱`, no regular closed-loop evolution family for the same
trajectory can satisfy uniform exponential stability. -/
theorem dynamic_obstruction_of_common_invisible_reducing {m p : ℕ}
    {A₀ : X →ₗ.[ℝ] X} (hA₀ : IsPrincipalOperator A₀) {Aᵣ : X →L[ℝ] X}
    {B : EuclideanSpace ℝ (Fin m) →L[ℝ] X} {C : X →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {𝒱 : Submodule ℝ X} [𝒱.HasOrthogonalProjection]
    (h𝒱 : IsCommonInvisibleReducingSubspace A₀ Aᵣ C 𝒱)
    {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus) {d : ℝ → ℝ}
    (hd : IsAdmissibleTrajectory dMinus dPlus d)
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {𝒰_cl 𝒰_ol : ℝ → ℝ → X →L[ℝ] X}
    (h𝒰_cl : IsRegularEvolutionFamily d A₀ (regularFeedbackOp Aᵣ B C K₁) 𝒰_cl)
    (h𝒰_ol : IsRegularEvolutionFamily d A₀ Aᵣ 𝒰_ol)
    {z₀ : X} (hz₀ : z₀ ∈ 𝒱)
    (hunstable : ¬ ∃ (M ω : ℝ), 0 < M ∧ 0 < ω ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖𝒰_ol t s z₀‖ ≤ M * Real.exp (-ω * (t - s)) * ‖z₀‖) :
    ¬ ∃ (M ω : ℝ), 0 < M ∧ 0 < ω ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖𝒰_cl t s‖ ≤ M * Real.exp (-ω * (t - s)) := by
  rintro ⟨M, ω, hM, hω, hstab⟩
  exact hunstable ⟨M, ω, hM, hω, fun s t hs hst ↦
    uniform_stability_implies_open_loop_on_invisible hA₀ h𝒱 hdMinus hd K₁ h𝒰_cl h𝒰_ol
      hstab hs hst hz₀⟩

/-- Unconditional frozen-trajectory obstruction: if for some
constant `d₀ ∈ [dMinus, dPlus]` and `z₀ ∈ 𝒱` the frozen open-loop semigroup fails exponential
decay on `z₀`, then no feedback `K₁` can uniformly exponentially stabilize every regular
closed-loop evolution family across all admissible trajectories. -/
theorem dynamic_obstruction_const_of_common_invisible_reducing {m p : ℕ}
    {A₀ : X →ₗ.[ℝ] X} (hA₀ : IsPrincipalOperator A₀) {Aᵣ : X →L[ℝ] X}
    {B : EuclideanSpace ℝ (Fin m) →L[ℝ] X} {C : X →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {𝒱 : Submodule ℝ X} [𝒱.HasOrthogonalProjection]
    (h𝒱 : IsCommonInvisibleReducingSubspace A₀ Aᵣ C 𝒱)
    {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus)
    {d₀ : ℝ} (hd₀ : d₀ ∈ Set.Icc dMinus dPlus)
    {S_ol : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    (hS_ol : S_ol.generator = frozenOpenLoop A₀ Aᵣ d₀)
    {z₀ : X} (hz₀ : z₀ ∈ 𝒱)
    (hunstable : ¬ ∃ (M ω : ℝ), 0 < M ∧ 0 < ω ∧
      ∀ t : ℝ, 0 ≤ t → ‖S_ol.realOperator t z₀‖ ≤ M * Real.exp (-ω * t) * ‖z₀‖) :
    ¬ ∃ (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)) (M ω : ℝ),
      0 < M ∧ 0 < ω ∧ ∀ (d : ℝ → ℝ) (𝒰 : ℝ → ℝ → X →L[ℝ] X),
        IsAdmissibleTrajectory dMinus dPlus d →
        IsRegularEvolutionFamily d A₀ (regularFeedbackOp Aᵣ B C K₁) 𝒰 →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖𝒰 t s‖ ≤ M * Real.exp (-ω * (t - s)) := by
  rintro ⟨K₁, M, ω, hM, hω, hstab⟩
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le hdMinus hd₀.1
  obtain ⟨S_cl, hS_cl, -⟩ := exists_frozenClosedLoop_semigroup hA₀ Aᵣ B C K₁ hd₀_pos
  have h_traj := isAdmissibleTrajectory_const hd₀
  have h_fam : IsRegularEvolutionFamily (fun _ ↦ d₀) A₀ (regularFeedbackOp Aᵣ B C K₁)
      (fun t s ↦ S_cl.realOperator (t - s)) :=
    isRegularEvolutionFamily_of_generator_eq
      ((frozenClosedLoop_def A₀ Aᵣ B C K₁ d₀).symm.trans hS_cl.symm).symm
  refine hunstable ⟨M, ω, hM, hω, fun t ht ↦ ?_⟩
  have heq := (persistence_of_common_invisible_frozen_semigroup hA₀ h𝒱 K₁ hd₀_pos hS_cl hS_ol
    ht hz₀).2
  have hbound : ‖S_cl.realOperator t‖ ≤ M * Real.exp (-ω * t) := by
    simpa only [sub_zero] using hstab (fun _ ↦ d₀) (fun t s ↦ S_cl.realOperator (t - s))
      h_traj h_fam 0 t le_rfl ht
  rw [← heq]
  exact ((S_cl.realOperator t).le_opNorm z₀).trans
    (mul_le_mul_of_nonneg_right hbound (norm_nonneg z₀))

end InvisibleDynamics

/-! ### Frozen-family Hautus spectral necessary conditions -/

private def ofRealL2CLM (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    X →L[ℝ] WithLp 2 (TauCeti.Complexification X) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (TauCeti.Complexification.ofReal v)
      map_add' := fun u v ↦ by
        apply WithLp.ofLp_injective 2
        ext <;> simp
      map_smul' := fun r v ↦ by
        apply WithLp.ofLp_injective 2
        ext <;> simp }
    1 fun v ↦ by simp

section FrozenHautus

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private lemma complexifyL2_norm_zero_of_exp_decay {M ω a : ℝ} (hω : 0 < ω) (ha : 0 ≤ a)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hbound : ∀ t : ℝ, 0 ≤ t → Real.exp (2 * a * t) * c ≤ (M * Real.exp (-ω * t)) ^ 2 * c) :
    c = 0 := by
  by_contra hcne
  have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hcne)
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 ≤ M ^ 2 * Real.exp (-2 * ω * t) := fun t ht ↦ by
    have hle := (mul_le_mul_iff_left₀ hcpos).mp (hbound t ht)
    have hexp1 : 1 ≤ Real.exp (2 * a * t) := Real.one_le_exp (by positivity)
    have hsq : (M * Real.exp (-ω * t)) ^ 2 = M ^ 2 * Real.exp (-2 * ω * t) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      ring_nf
    exact hexp1.trans (hle.trans_eq hsq)
  have htend : Tendsto (fun t : ℝ ↦ M ^ 2 * Real.exp (-2 * ω * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ (-2 * ω) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hlin).const_mul (M ^ 2)
  have hle0 : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (eventually_atTop.2 ⟨(0 : ℝ), h1⟩)
  linarith

omit [CompleteSpace X] in
private lemma classicalSolution_of_real_rotation
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} {x y : X}
    (hx : x ∈ S.generator.domain) (hy : y ∈ S.generator.domain) (a b : ℝ)
    (hAx : S.generator ⟨x, hx⟩ = a • x - b • y)
    (hAy : S.generator ⟨y, hy⟩ = b • x + a • y) :
    TauCeti.Semigroups.IsClassicalSolution S.generator x
      (fun t ↦ Real.exp (a * t) • (Real.cos (b * t) • x - Real.sin (b * t) • y)) := by
  let u : ℝ → X := fun t ↦ Real.exp (a * t) • (Real.cos (b * t) • x - Real.sin (b * t) • y)
  let u' : ℝ → X := fun t ↦ Real.exp (a * t) •
    ((a * Real.cos (b * t) - b * Real.sin (b * t)) • x -
      (a * Real.sin (b * t) + b * Real.cos (b * t)) • y)
  rw [TauCeti.Semigroups.isClassicalSolution_iff]
  refine ⟨by simp, u', ?_, fun t _ ↦ ?_⟩
  · have hc1 : Continuous (fun t : ℝ ↦ Real.exp (a * t)) := by fun_prop
    have hc2 : Continuous (fun t : ℝ ↦ a * Real.cos (b * t) - b * Real.sin (b * t)) := by fun_prop
    have hc3 : Continuous (fun t : ℝ ↦ a * Real.sin (b * t) + b * Real.cos (b * t)) := by fun_prop
    exact (hc1.smul ((hc2.smul continuous_const).sub (hc3.smul continuous_const))).continuousOn
  · have hut : u t ∈ S.generator.domain :=
      S.generator.domain.smul_mem _
        (S.generator.domain.sub_mem (S.generator.domain.smul_mem _ hx)
          (S.generator.domain.smul_mem _ hy))
    have hmul_a : HasDerivAt (fun τ : ℝ ↦ a * τ) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (a * τ)) (a * Real.exp (a * t)) t := by
      simpa only [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (a * t)).comp t hmul_a
    have hmul_b : HasDerivAt (fun τ : ℝ ↦ b * τ) b t := by
      simpa using (hasDerivAt_id t).const_mul b
    have hcos : HasDerivAt (fun τ : ℝ ↦ Real.cos (b * τ)) (-b * Real.sin (b * t)) t := by
      simpa only [Function.comp_def, mul_neg, neg_mul, mul_comm] using
        (Real.hasDerivAt_cos (b * t)).comp t hmul_b
    have hsin : HasDerivAt (fun τ : ℝ ↦ Real.sin (b * τ)) (b * Real.cos (b * t)) t := by
      simpa only [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_sin (b * t)).comp t hmul_b
    have hvec : HasDerivAt (fun τ : ℝ ↦ Real.cos (b * τ) • x - Real.sin (b * τ) • y)
        ((-b * Real.sin (b * t)) • x - (b * Real.cos (b * t)) • y) t :=
      (hcos.smul_const x).sub (hsin.smul_const y)
    have hderiv : HasDerivAt u (u' t) t := by
      convert (hexp.smul hvec).hasDerivWithinAt.hasDerivAt Filter.univ_mem using 1
      dsimp only [u']
      rw [smul_sub, smul_sub, ← smul_assoc, smul_eq_mul, smul_smul, smul_smul]
      simp only [smul_smul]
      module
    have hgen : u' t = S.generator ⟨u t, hut⟩ := by
      have hsub : (⟨u t, hut⟩ : S.generator.domain) = Real.exp (a * t) •
          (Real.cos (b * t) • ⟨x, hx⟩ - Real.sin (b * t) • ⟨y, hy⟩) := by
        ext1; rfl
      rw [hsub, S.generator.map_smul, S.generator.map_sub, S.generator.map_smul,
        S.generator.map_smul, hAx, hAy]
      dsimp only [u']
      simp only [smul_sub, smul_add, smul_smul]
      module
    exact ⟨hut, hderiv.hasDerivWithinAt, hgen⟩

/-- Output Hautus condition for a single exponentially
decaying frozen closed-loop semigroup. -/
theorem frozen_semigroup_output_hautus {m p : ℕ}
    {A₀ : X →ₗ.[ℝ] X} {Aᵣ : X →L[ℝ] X}
    {B : EuclideanSpace ℝ (Fin m) →L[ℝ] X} {C : X →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {d₀ : ℝ} {S : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    (hS : S.generator = frozenClosedLoop A₀ Aᵣ B C K₁ d₀)
    {M ω : ℝ} (hω : 0 < ω)
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (-ω * t))
    {lam : ℂ} (hlam : 0 ≤ lam.re)
    (v : (frozenOpenLoop A₀ Aᵣ d₀).complexifyL2.domain)
    (hv_eig : (frozenOpenLoop A₀ Aᵣ d₀).complexifyL2 v =
      lam • (v : WithLp 2 (TauCeti.Complexification X)))
    (hv_ker : C.complexifyL2 (v : WithLp 2 (TauCeti.Complexification X)) = 0) :
    (v : WithLp 2 (TauCeti.Complexification X)) = 0 := by
  let x : X := (v : WithLp 2 (TauCeti.Complexification X)).ofLp.re
  let y : X := (v : WithLp 2 (TauCeti.Complexification X)).ofLp.im
  have hv_dom := ((frozenOpenLoop A₀ Aᵣ d₀).mem_complexifyL2_domain _).1 v.property
  have hx_ol : x ∈ (frozenOpenLoop A₀ Aᵣ d₀).domain := hv_dom.1
  have hy_ol : y ∈ (frozenOpenLoop A₀ Aᵣ d₀).domain := hv_dom.2
  have hx_A₀ : x ∈ A₀.domain := by rw [← frozenOpenLoop_domain A₀ Aᵣ d₀]; exact hx_ol
  have hy_A₀ : y ∈ A₀.domain := by rw [← frozenOpenLoop_domain A₀ Aᵣ d₀]; exact hy_ol
  have hx_cl : x ∈ S.generator.domain := by
    rw [hS, frozenClosedLoop_domain]; exact hx_A₀
  have hy_cl : y ∈ S.generator.domain := by
    rw [hS, frozenClosedLoop_domain]; exact hy_A₀
  have hCx : C x = 0 := by
    have h0 := congrArg (fun z : WithLp 2 (TauCeti.Complexification (EuclideanSpace ℝ (Fin p))) ↦
      z.ofLp.re) hv_ker
    simpa [x] using h0
  have hCy : C y = 0 := by
    have h0 := congrArg (fun z : WithLp 2 (TauCeti.Complexification (EuclideanSpace ℝ (Fin p))) ↦
      z.ofLp.im) hv_ker
    simpa [y] using h0
  have hSx : S.generator ⟨x, hx_cl⟩ = lam.re • x - lam.im • y := by
    have hcl_eq : S.generator ⟨x, hx_cl⟩ = frozenOpenLoop A₀ Aᵣ d₀ ⟨x, hx_ol⟩ := by
      have h1 : S.generator ⟨x, hx_cl⟩ =
          frozenClosedLoop A₀ Aᵣ B C K₁ d₀
            ⟨x, (frozenClosedLoop_domain A₀ Aᵣ B C K₁ d₀).symm ▸ hx_A₀⟩ :=
        LinearPMap.congr_fun hS hx_cl _
      have h2 : frozenOpenLoop A₀ Aᵣ d₀ ⟨x, hx_ol⟩ =
          frozenOpenLoop A₀ Aᵣ d₀ ⟨x, (frozenOpenLoop_domain A₀ Aᵣ d₀).symm ▸ hx_A₀⟩ := rfl
      rw [h1, h2, frozenClosedLoop_apply A₀ Aᵣ B C K₁ d₀ ⟨x, hx_A₀⟩,
        frozenOpenLoop_apply A₀ Aᵣ d₀ ⟨x, hx_A₀⟩, hCx, map_zero, map_zero, add_zero, neg_smul]
      abel
    have hre := congrArg (fun z : WithLp 2 (TauCeti.Complexification X) ↦ z.ofLp.re) hv_eig
    simpa [x, y, hcl_eq] using hre
  have hSy : S.generator ⟨y, hy_cl⟩ = lam.im • x + lam.re • y := by
    have hcl_eq : S.generator ⟨y, hy_cl⟩ = frozenOpenLoop A₀ Aᵣ d₀ ⟨y, hy_ol⟩ := by
      have h1 : S.generator ⟨y, hy_cl⟩ =
          frozenClosedLoop A₀ Aᵣ B C K₁ d₀
            ⟨y, (frozenClosedLoop_domain A₀ Aᵣ B C K₁ d₀).symm ▸ hy_A₀⟩ :=
        LinearPMap.congr_fun hS hy_cl _
      have h2 : frozenOpenLoop A₀ Aᵣ d₀ ⟨y, hy_ol⟩ =
          frozenOpenLoop A₀ Aᵣ d₀ ⟨y, (frozenOpenLoop_domain A₀ Aᵣ d₀).symm ▸ hy_A₀⟩ := rfl
      rw [h1, h2, frozenClosedLoop_apply A₀ Aᵣ B C K₁ d₀ ⟨y, hy_A₀⟩,
        frozenOpenLoop_apply A₀ Aᵣ d₀ ⟨y, hy_A₀⟩, hCy, map_zero, map_zero, add_zero, neg_smul]
      abel
    have him := congrArg (fun z : WithLp 2 (TauCeti.Complexification X) ↦ z.ofLp.im) hv_eig
    simpa [x, y, hcl_eq] using him
  have hsol_x := classicalSolution_of_real_rotation hx_cl hy_cl lam.re lam.im hSx hSy
  have hy_neg_dom : -x ∈ S.generator.domain := S.generator.domain.neg_mem hx_cl
  have hSy' : S.generator ⟨y, hy_cl⟩ = lam.re • y - lam.im • (-x) := by
    rw [hSy, smul_neg, sub_neg_eq_add, add_comm]
  have hSnegx : S.generator ⟨-x, hy_neg_dom⟩ = lam.im • y + lam.re • (-x) := by
    have hneg : (⟨-x, hy_neg_dom⟩ : S.generator.domain) = -⟨x, hx_cl⟩ := by ext1; rfl
    rw [hneg, S.generator.map_neg, hSx, smul_neg, neg_sub, sub_eq_add_neg, add_comm]
  have hsol_y := classicalSolution_of_real_rotation hy_cl hy_neg_dom lam.re lam.im hSy' hSnegx
  have hnorm_decay : ∀ t : ℝ, 0 ≤ t →
      Real.exp (2 * lam.re * t) * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤
        (M * Real.exp (-ω * t)) ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    intro t ht
    have hux : S.realOperator t x = Real.exp (lam.re * t) •
        (Real.cos (lam.im * t) • x - Real.sin (lam.im * t) • y) :=
      (hsol_x.eq_realOperator ht).symm
    have huy : S.realOperator t y = Real.exp (lam.re * t) •
        (Real.cos (lam.im * t) • y - Real.sin (lam.im * t) • (-x)) :=
      (hsol_y.eq_realOperator ht).symm
    have hpyth : ‖S.realOperator t x‖ ^ 2 + ‖S.realOperator t y‖ ^ 2 =
        Real.exp (2 * lam.re * t) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      rw [hux, huy, norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow,
        mul_pow, ← mul_add, smul_neg, sub_neg_eq_add]
      have hid :
          ‖Real.cos (lam.im * t) • x - Real.sin (lam.im * t) • y‖ ^ 2 +
            ‖Real.cos (lam.im * t) • y + Real.sin (lam.im * t) • x‖ ^ 2 =
          ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_add_sq_real]
        simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
          real_inner_smul_right]
        rw [real_inner_comm y x]
        linear_combination ‖x‖ ^ 2 * Real.cos_sq_add_sin_sq (lam.im * t) +
          ‖y‖ ^ 2 * Real.cos_sq_add_sin_sq (lam.im * t)
      rw [hid, ← Real.exp_nat_mul]
      ring_nf
    have hupper : ‖S.realOperator t x‖ ^ 2 + ‖S.realOperator t y‖ ^ 2 ≤
        (M * Real.exp (-ω * t)) ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have hx_le := pow_le_pow_left₀ (norm_nonneg _)
        (((S.realOperator t).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg x))) 2
      have hy_le := pow_le_pow_left₀ (norm_nonneg _)
        (((S.realOperator t).le_opNorm y).trans
          (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg y))) 2
      rw [mul_pow] at hx_le hy_le
      nlinarith
    rwa [← hpyth]
  have hxy0 : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 0 :=
    complexifyL2_norm_zero_of_exp_decay hω hlam (by positivity) hnorm_decay
  have hvnorm : ‖(v : WithLp 2 (TauCeti.Complexification X))‖ ^ 2 = 0 := by
    rw [WithLp.complexification_norm_sq_eq]
    exact hxy0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hvnorm)

/-- Input Hautus condition for a single exponentially
decaying frozen closed-loop semigroup. -/
theorem frozen_semigroup_input_hautus {m p : ℕ}
    {A₀ : X →ₗ.[ℝ] X} (hdense : Dense (A₀.domain : Set X)) {Aᵣ : X →L[ℝ] X}
    {B : EuclideanSpace ℝ (Fin m) →L[ℝ] X} {C : X →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {d₀ : ℝ} {S : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    (hS : S.generator = frozenClosedLoop A₀ Aᵣ B C K₁ d₀)
    {M ω : ℝ} (hω : 0 < ω)
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (-ω * t))
    {lam : ℂ} (hlam : 0 ≤ lam.re)
    (ψ : (frozenOpenLoop A₀ Aᵣ d₀).complexifyL2.adjoint.domain)
    (hψ_eig : (frozenOpenLoop A₀ Aᵣ d₀).complexifyL2.adjoint ψ =
      star lam • (ψ : WithLp 2 (TauCeti.Complexification X)))
    (hψ_ker : B.complexifyL2.adjoint (ψ : WithLp 2 (TauCeti.Complexification X)) = 0) :
    (ψ : WithLp 2 (TauCeti.Complexification X)) = 0 := by
  let ψv : WithLp 2 (TauCeti.Complexification X) := ψ
  let L_ψ : X →L[ℝ] ℂ := ((innerSL ℂ ψv).restrictScalars ℝ).comp (ofRealL2CLM X)
  have hL_ψ (x : X) : L_ψ x = ⟪ψv, WithLp.toLp 2 (TauCeti.Complexification.ofReal x)⟫_ℂ := rfl
  have hdense_c : Dense ((frozenOpenLoop A₀ Aᵣ d₀).complexifyL2.domain :
      Set (WithLp 2 (TauCeti.Complexification X))) := by
    rw [LinearPMap.dense_domain_complexifyL2_iff, frozenOpenLoop_domain]
    exact hdense
  have hdom_inner : ∀ x ∈ A₀.domain, L_ψ x = 0 := by
    intro x hx
    have hx_S : x ∈ S.domain := by
      rw [← S.generator_domain, hS, frozenClosedLoop_domain]
      exact hx
    obtain ⟨_, u', _, hu'_sol⟩ :=
      TauCeti.Semigroups.isClassicalSolution_iff.mp (S.isClassicalSolution_realOperator ⟨x, hx_S⟩)
    let u : ℝ → X := fun t ↦ S.realOperator t x
    let f : ℝ → ℂ := fun t ↦ L_ψ (u t)
    have hf_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f (lam * f t) (Set.Ici 0) t := by
      intro t ht
      obtain ⟨hut, hdu, heq⟩ := hu'_sol t ht
      have hut_A₀ : u t ∈ A₀.domain := by
        rw [hS, frozenClosedLoop_domain] at hut
        exact hut
      have hut_ol : u t ∈ (frozenOpenLoop A₀ Aᵣ d₀).domain := by
        rw [frozenOpenLoop_domain]; exact hut_A₀
      have h_inner_deriv : HasDerivWithinAt f (L_ψ (u' t)) (Set.Ici 0) t :=
        L_ψ.hasFDerivAt.comp_hasDerivWithinAt t hdu
      have hgen_split : u' t = frozenOpenLoop A₀ Aᵣ d₀ ⟨u t, hut_ol⟩ + B (K₁ (C (u t))) := by
        have h1 : S.generator ⟨u t, hut⟩ =
            frozenClosedLoop A₀ Aᵣ B C K₁ d₀
              ⟨u t, (frozenClosedLoop_domain A₀ Aᵣ B C K₁ d₀).symm ▸ hut_A₀⟩ :=
          LinearPMap.congr_fun hS hut _
        have h2 : frozenOpenLoop A₀ Aᵣ d₀ ⟨u t, hut_ol⟩ =
            frozenOpenLoop A₀ Aᵣ d₀ ⟨u t, (frozenOpenLoop_domain A₀ Aᵣ d₀).symm ▸ hut_A₀⟩ := rfl
        rw [heq, h1, h2, frozenClosedLoop_apply A₀ Aᵣ B C K₁ d₀ ⟨u t, hut_A₀⟩,
          frozenOpenLoop_apply A₀ Aᵣ d₀ ⟨u t, hut_A₀⟩, neg_smul]
        abel
      have hB_zero : L_ψ (B (K₁ (C (u t)))) = 0 := by
        rw [hL_ψ, ← ContinuousLinearMap.complexifyL2_toLp_ofReal,
          ← ContinuousLinearMap.adjoint_inner_left, hψ_ker, inner_zero_left]
      have hA_val : L_ψ (frozenOpenLoop A₀ Aᵣ d₀ ⟨u t, hut_ol⟩) = lam * f t := by
        have hc_mem : WithLp.toLp 2 (TauCeti.Complexification.ofReal (u t)) ∈
            (frozenOpenLoop A₀ Aᵣ d₀).complexifyL2.domain := by
          rw [LinearPMap.mem_complexifyL2_domain]
          exact ⟨by simpa using hut_ol, by simp⟩
        have hc_eq : (frozenOpenLoop A₀ Aᵣ d₀).complexifyL2
            ⟨WithLp.toLp 2 (TauCeti.Complexification.ofReal (u t)), hc_mem⟩ =
            WithLp.toLp 2 (TauCeti.Complexification.ofReal
              (frozenOpenLoop A₀ Aᵣ d₀ ⟨u t, hut_ol⟩)) :=
          LinearPMap.complexifyL2_ofReal (frozenOpenLoop A₀ Aᵣ d₀) ⟨u t, hut_ol⟩
        rw [hL_ψ, ← hc_eq]
        have hfa := (LinearPMap.adjoint_isFormalAdjoint hdense_c) ψ
          ⟨WithLp.toLp 2 (TauCeti.Complexification.ofReal (u t)), hc_mem⟩
        rw [← hfa, hψ_eig, inner_smul_left, starRingEnd_apply, star_star]
        rfl
      have hL_val : L_ψ (u' t) = lam * f t := by
        rw [hgen_split, map_add, hA_val, hB_zero, add_zero]
      exact hL_val ▸ h_inner_deriv
    let g : ℝ → ℂ := fun t ↦ Complex.exp (-lam * (t : ℂ)) * f t
    have hg_cont : ∀ t : ℝ, 0 ≤ t → ContinuousOn g (Set.Icc 0 t) := fun t _ ↦ by
      have hc1 : Continuous (fun τ : ℝ ↦ Complex.exp (-lam * (τ : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hc2 : Continuous f := L_ψ.continuous.comp (S.continuous_realOperator_apply x)
      exact (hc1.mul hc2).continuousOn
    have hg_deriv : ∀ τ : ℝ, 0 ≤ τ → HasDerivWithinAt g 0 (Set.Ici τ) τ := by
      intro τ hτ
      have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp (-lam * (r : ℂ)))
          (-lam * Complex.exp (-lam * (τ : ℂ))) τ := by
        have hlin : HasDerivAt (fun r : ℝ ↦ -lam * (r : ℂ)) (-lam) τ := by
          have := (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul (-lam)
          simpa using this
        simpa [mul_comm] using hlin.cexp
      have hf' := (hf_deriv τ hτ).mono (Set.Ici_subset_Ici.mpr hτ)
      have hmul := (hexp.hasDerivWithinAt (s := Set.Ici τ)).mul hf'
      convert hmul using 1
      ring
    have hg_eq : ∀ t : ℝ, 0 ≤ t → g t = g 0 := fun t ht ↦
      constant_of_has_deriv_right_zero (hg_cont t ht) (fun τ hτ ↦ hg_deriv τ hτ.1) t
        (Set.right_mem_Icc.mpr ht)
    have hf_norm_decay : ∀ t : ℝ, 0 ≤ t →
        Real.exp (2 * lam.re * t) * ‖f 0‖ ^ 2 ≤ (M * Real.exp (-ω * t)) ^ 2 * (‖ψv‖ * ‖x‖) ^ 2 := by
      intro t ht
      have hgt : Complex.exp (-lam * (t : ℂ)) * f t = f 0 := by
        simpa [g] using hg_eq t ht
      have hft_eq : f t = Complex.exp (lam * (t : ℂ)) * f 0 := by
        calc f t = Complex.exp (lam * (t : ℂ)) * (Complex.exp (-lam * (t : ℂ)) * f t) := by
              rw [← mul_assoc, ← Complex.exp_add]
              simp
          _ = Complex.exp (lam * (t : ℂ)) * f 0 := by rw [hgt]
      have hnorm_ft : ‖f t‖ = Real.exp (lam.re * t) * ‖f 0‖ := by
        rw [hft_eq, norm_mul, Complex.norm_exp]
        simp
      have hupper : ‖f t‖ ≤ M * Real.exp (-ω * t) * (‖ψv‖ * ‖x‖) := by
        calc ‖f t‖
            = ‖⟪ψv, WithLp.toLp 2 (TauCeti.Complexification.ofReal (S.realOperator t x))⟫_ℂ‖ :=
              rfl
          _ ≤ ‖ψv‖ * ‖WithLp.toLp 2 (TauCeti.Complexification.ofReal (S.realOperator t x))‖ :=
              norm_inner_le_norm _ _
          _ = ‖ψv‖ * ‖S.realOperator t x‖ := by rw [WithLp.complexification_norm_toLp_ofReal]
          _ ≤ ‖ψv‖ * (‖S.realOperator t‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left ((S.realOperator t).le_opNorm x) (norm_nonneg _)
          _ ≤ ‖ψv‖ * ((M * Real.exp (-ω * t)) * ‖x‖) := by
              gcongr; exact hbound t ht
          _ = M * Real.exp (-ω * t) * (‖ψv‖ * ‖x‖) := by ring
      have hsq : Real.exp (2 * lam.re * t) * ‖f 0‖ ^ 2 ≤
          (M * Real.exp (-ω * t)) ^ 2 * (‖ψv‖ * ‖x‖) ^ 2 := by
        have hsq' := pow_le_pow_left₀ (norm_nonneg (f t)) hupper 2
        rw [hnorm_ft, mul_pow, mul_pow, ← Real.exp_nat_mul] at hsq'
        simpa [mul_assoc, mul_left_comm, mul_comm] using hsq'
      exact hsq
    have hnorm_zero : ‖f 0‖ = 0 := by
      by_contra hfne
      have hfpos : 0 < ‖f 0‖ ^ 2 :=
        sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfne))
      have h1 : ∀ t : ℝ, 0 ≤ t →
          1 ≤ M ^ 2 * Real.exp (-2 * ω * t) * ((‖ψv‖ * ‖x‖) ^ 2 / ‖f 0‖ ^ 2) := by
        intro t ht
        have hle := hf_norm_decay t ht
        have hexp1 : 1 ≤ Real.exp (2 * lam.re * t) := Real.one_le_exp (by positivity)
        have hsq : (M * Real.exp (-ω * t)) ^ 2 = M ^ 2 * Real.exp (-2 * ω * t) := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
        rw [hsq] at hle
        have hdiv : Real.exp (2 * lam.re * t) ≤
            M ^ 2 * Real.exp (-2 * ω * t) * ((‖ψv‖ * ‖x‖) ^ 2 / ‖f 0‖ ^ 2) := by
          rw [← mul_div_assoc, le_div_iff₀ hfpos]
          linarith
        exact hexp1.trans hdiv
      have htend : Tendsto
          (fun t : ℝ ↦ M ^ 2 * Real.exp (-2 * ω * t) * ((‖ψv‖ * ‖x‖) ^ 2 / ‖f 0‖ ^ 2))
          atTop (𝓝 0) := by
        have hlin : Tendsto (fun t : ℝ ↦ (-2 * ω) * t) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
        simpa only [Function.comp_def, mul_zero, zero_mul] using
          ((Real.tendsto_exp_atBot.comp hlin).const_mul (M ^ 2)).mul_const _
      have hle0 : (1 : ℝ) ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds htend (eventually_atTop.2 ⟨(0 : ℝ), h1⟩)
      linarith
    have hf0 : f 0 = 0 := norm_eq_zero.mp hnorm_zero
    simpa [f, u, S.realOperator_zero_apply] using hf0
  have hall : ∀ x : X, L_ψ x = 0 := by
    have hclosed : IsClosed {x : X | L_ψ x = 0} := isClosed_eq L_ψ.continuous continuous_const
    exact fun x ↦ hclosed.closure_subset (hdense.closure_eq ▸ Set.mem_univ x |> fun h ↦
      closure_mono (fun y hy ↦ hdom_inner y hy) h)
  have hre : ψv.ofLp.re = 0 := by
    have h0 := congrArg Complex.re (hall ψv.ofLp.re)
    have hinner : (⟪ψv, WithLp.toLp 2 (TauCeti.Complexification.ofReal ψv.ofLp.re)⟫_ℂ).re =
        ‖ψv.ofLp.re‖ ^ 2 := by
      rw [WithLp.complexification_re_inner]
      simp
    rw [hL_ψ, hinner] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have him : ψv.ofLp.im = 0 := by
    have h0 := congrArg Complex.im (hall ψv.ofLp.im)
    have hinner : (⟪ψv, WithLp.toLp 2 (TauCeti.Complexification.ofReal ψv.ofLp.im)⟫_ℂ).im =
        -‖ψv.ofLp.im‖ ^ 2 := by
      rw [WithLp.complexification_im_inner]
      simp
    rw [hL_ψ, hinner] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (neg_eq_zero.mp h0))
  apply WithLp.ofLp_injective 2
  ext <;> simp [ψv, hre, him]

/-- **Spectral Necessary Conditions for Uniform Stabilization**: if a feedback `K₁` uniformly
exponentially stabilizes every
regular evolution family across all admissible trajectories `d(t) ∈ [dMinus, dPlus]`, then for
every `d₀ ∈ [dMinus, dPlus]` and every `λ ∈ ℂ` with `0 ≤ λ.re`, both the frozen output Hautus
condition  and the frozen input Hautus condition
 hold. -/
theorem frozen_family_hautus_necessary_conditions {m p : ℕ}
    {A₀ : X →ₗ.[ℝ] X} (hA₀ : IsPrincipalOperator A₀) {Aᵣ : X →L[ℝ] X}
    {B : EuclideanSpace ℝ (Fin m) →L[ℝ] X} {C : X →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {dMinus dPlus : ℝ} (hdMinus : 0 < dMinus)
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {M ω : ℝ} (hω : 0 < ω)
    (hstab : ∀ (d : ℝ → ℝ) (𝒰 : ℝ → ℝ → X →L[ℝ] X),
      IsAdmissibleTrajectory dMinus dPlus d →
      IsRegularEvolutionFamily d A₀ (regularFeedbackOp Aᵣ B C K₁) 𝒰 →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖𝒰 t s‖ ≤ M * Real.exp (-ω * (t - s))) :
    (∀ d₀ ∈ Set.Icc dMinus dPlus, ∀ lam : ℂ, 0 ≤ lam.re →
      ∀ v : (frozenOpenLoop A₀ Aᵣ d₀).complexifyL2.domain,
        (frozenOpenLoop A₀ Aᵣ d₀).complexifyL2 v =
          lam • (v : WithLp 2 (TauCeti.Complexification X)) →
        C.complexifyL2 (v : WithLp 2 (TauCeti.Complexification X)) = 0 →
        (v : WithLp 2 (TauCeti.Complexification X)) = 0) ∧
    (∀ d₀ ∈ Set.Icc dMinus dPlus, ∀ lam : ℂ, 0 ≤ lam.re →
      ∀ ψ : (frozenOpenLoop A₀ Aᵣ d₀).complexifyL2.adjoint.domain,
        (frozenOpenLoop A₀ Aᵣ d₀).complexifyL2.adjoint ψ =
          star lam • (ψ : WithLp 2 (TauCeti.Complexification X)) →
        B.complexifyL2.adjoint (ψ : WithLp 2 (TauCeti.Complexification X)) = 0 →
        (ψ : WithLp 2 (TauCeti.Complexification X)) = 0) := by
  have hS_bound : ∀ d₀ ∈ Set.Icc dMinus dPlus,
      ∃ S : TauCeti.Semigroups.StronglyContinuousSemigroup X,
        S.generator = frozenClosedLoop A₀ Aᵣ B C K₁ d₀ ∧
        ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (-ω * t) := by
    intro d₀ hd₀
    have hd₀_pos : 0 < d₀ := lt_of_lt_of_le hdMinus hd₀.1
    obtain ⟨S, hS, -⟩ := exists_frozenClosedLoop_semigroup hA₀ Aᵣ B C K₁ hd₀_pos
    refine ⟨S, hS, fun t ht ↦ ?_⟩
    have hfam := isRegularEvolutionFamily_of_generator_eq
      ((frozenClosedLoop_def A₀ Aᵣ B C K₁ d₀).symm.trans hS.symm).symm
    simpa only [sub_zero] using hstab (fun _ ↦ d₀) (fun t s ↦ S.realOperator (t - s))
      (isAdmissibleTrajectory_const hd₀) hfam 0 t le_rfl ht
  refine ⟨fun d₀ hd₀ lam hlam v hv_eig hv_ker ↦ ?_, fun d₀ hd₀ lam hlam ψ hψ_eig hψ_ker ↦ ?_⟩
  · obtain ⟨S, hS, hbound⟩ := hS_bound d₀ hd₀
    exact frozen_semigroup_output_hautus K₁ hS hω hbound hlam v hv_eig hv_ker
  · obtain ⟨S, hS, hbound⟩ := hS_bound d₀ hd₀
    exact frozen_semigroup_input_hautus hA₀.dense_domain K₁ hS hω hbound hlam ψ hψ_eig hψ_ker

end FrozenHautus

end Papers.arxiv_2609_03136

end
