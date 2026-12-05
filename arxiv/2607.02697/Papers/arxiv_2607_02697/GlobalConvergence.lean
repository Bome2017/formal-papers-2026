module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ernesto G. Birgin, Alberto De Marchi,
and Patrick Mehlitz, "Elastically safeguarded augmented Lagrangian methods",
arXiv:2607.02697 (submitted 2026-07-02, updated 2026-07-07), https://arxiv.org/abs/2607.02697.
Original paper copyright (c) 2026 Ernesto G. Birgin, Alberto De Marchi, and Patrick Mehlitz,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_02697.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Global Convergence of the Elastically Safeguarded Augmented Lagrangian Method

Section 3.1 and Section 3.2 global convergence results for Algorithm 2 of Birgin, De Marchi,
and Mehlitz (`arXiv:2607.02697`, submitted `2026-07-02`, updated `2026-07-07`):

1. **Feasibility measure properties**: `NLP.feasMeas_nonneg`, `NLP.feasMeas_eq_zero_iff`,
   `NLP.gradient_feasMeas_eq_zero_of_isFeasible`, `coordMax_continuous`,
   `inf_principal_neBot_of_infinite`.
2. **Preliminary feasibility and multiplier vanishing** (Lemmas 3.1 and 3.2):
   `ElasticALM.IsElasticALM.isFeasible_of_clusterPt`,
   `ElasticALM.IsElasticALM.eventually_mu_eq_zero_of_lt_zero`.
3. **Approximate global minimization approach** (Theorem 3.3, Lemma 3.4, and Theorem 3.5):
   `ElasticALM.IsElasticALM.isMinOn_feasMeas_of_isApproxGlobalMin`,
   `NLP.augLag_le_of_isFeasible`, `ElasticALM.IsElasticALM.isMinOn_of_isApproxGlobalMin`.
4. **Approximate stationarity approach** (Theorems 3.6 and 3.8):
   `ElasticALM.IsElasticALM.gradient_feasMeas_eq_zero_of_isApproxStationary`,
   `ElasticALM.IsElasticALM.isAKKT_of_isApproxStationary_of_isFeasible`.

## Main declarations

- `Papers.arxiv_2607_02697.coordMax_continuous`,
  `Papers.arxiv_2607_02697.inf_principal_neBot_of_infinite`,
  `Papers.arxiv_2607_02697.NLP.feasMeas_nonneg`,
  `Papers.arxiv_2607_02697.NLP.feasMeas_eq_zero_iff`,
  `Papers.arxiv_2607_02697.NLP.gradient_feasMeas_eq_zero_of_isFeasible`,
  `Papers.arxiv_2607_02697.NLP.augLag_le_of_isFeasible`,
  `Papers.arxiv_2607_02697.ElasticALM.IsElasticALM.isFeasible_of_clusterPt`,
  `Papers.arxiv_2607_02697.ElasticALM.IsElasticALM.eventually_mu_eq_zero_of_lt_zero`,
  `Papers.arxiv_2607_02697.ElasticALM.IsElasticALM.isMinOn_feasMeas_of_isApproxGlobalMin`,
  `Papers.arxiv_2607_02697.ElasticALM.IsElasticALM.isMinOn_of_isApproxGlobalMin`,
  `Papers.arxiv_2607_02697.ElasticALM.IsElasticALM.gradient_feasMeas_eq_zero_of_isApproxStationary`,
  `Papers.arxiv_2607_02697.ElasticALM.IsElasticALM.isAKKT_of_isApproxStationary_of_isFeasible`.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2607_02697

/-! ### 1. Continuity, Filter, and Feasibility-Measure Helpers -/

section Helpers

/-- Continuity of `u ↦ coordMax 0 u` on `EuclideanSpace ℝ (Fin d)`. -/
theorem coordMax_continuous {d : ℕ} :
    Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ coordMax 0 u) := by
  refine continuous_iff_continuousAt.2 fun u ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun {v} hv ↦ ?_⟩
  have hle : dist (coordMax 0 v) (coordMax 0 u) ≤ dist v u := by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_coordMax_zero_sub_le v u
  exact hle.trans_lt hv

/-- If `K ⊆ ℕ` is infinite, then `atTop ⊓ 𝓟 K` is `NeBot`. -/
theorem inf_principal_neBot_of_infinite {K : Set ℕ} (hK : K.Infinite) :
    (atTop ⊓ 𝓟 K).NeBot := by
  refine Filter.neBot_iff.2 fun hbot ↦ ?_
  have hmem : (∅ : Set ℕ) ∈ atTop ⊓ 𝓟 K := hbot ▸ Filter.mem_bot
  rw [mem_inf_principal] at hmem
  change ∀ᶠ k in atTop, k ∈ K → k ∈ (∅ : Set ℕ) at hmem
  obtain ⟨N, hN⟩ := eventually_atTop.1 hmem
  obtain ⟨k, hkK, hkN⟩ := hK.exists_gt N
  exact hN k hkN.le hkK

private lemma bddAbove_of_tendsto_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    ∃ E : ℝ, ∀ k, u k ≤ E := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (Iio_mem_nhds one_pos))
  let S : ℝ := ∑ k ∈ Finset.range N, max (u k) 0
  refine ⟨max S 1, fun k ↦ ?_⟩
  by_cases hk : k < N
  · have hkS : k ∈ Finset.range N := Finset.mem_range.2 hk
    have hle := Finset.single_le_sum (fun j _ ↦ le_max_right (u j) 0) hkS
    exact (le_max_left (u k) 0).trans (hle.trans (le_max_left S 1))
  · exact (hN k (not_lt.1 hk)).le.trans (le_max_right S 1)

private lemma continuous_adjoint_fderiv {n d : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun x ↦ (fderiv ℝ φ x).adjoint) :=
  ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous).comp (hφ.continuous_fderiv one_ne_zero)

private lemma continuous_gradient_of_contDiff {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (gradient φ) :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous).comp
    (hφ.continuous_fderiv one_ne_zero)

private lemma liminf_eq_zero_of_nonneg_of_tendsto_inf {u : ℕ → ℝ} (h0 : ∀ k, 0 ≤ u k)
    {K : Set ℕ} (hK : K.Infinite) (hlim : Tendsto u (atTop ⊓ 𝓟 K) (𝓝 0)) :
    Filter.liminf u atTop = 0 := by
  have hfreq : ∀ ε > 0, ∃ᶠ k in atTop, u k ≤ ε := fun ε hε ↦ by
    rw [Filter.frequently_atTop]
    intro N
    have hev : ∀ᶠ k in atTop ⊓ 𝓟 K, u k ≤ ε := hlim.eventually (Iic_mem_nhds hε)
    rw [Filter.eventually_inf_principal, Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    obtain ⟨k, hkK, hkmax⟩ := hK.exists_gt (max N M)
    exact ⟨k, (le_max_left N M).trans hkmax.le, hM k ((le_max_right N M).trans hkmax.le) hkK⟩
  have hcob : IsCoboundedUnder (· ≥ ·) atTop u := by
    refine ⟨1, fun a ha ↦ ?_⟩
    rw [Filter.eventually_map] at ha
    obtain ⟨k, hka, hk1⟩ := (ha.and_frequently (hfreq 1 one_pos)).exists
    exact hka.trans hk1
  have hbd : IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨0, Filter.eventually_map.2 (Eventually.of_forall h0)⟩
  refine le_antisymm ?_ (le_liminf_of_le hcob (Eventually.of_forall h0))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  exact liminf_le_of_frequently_le (hfreq ε hε) hbd

end Helpers

namespace NLP
section FeasibilityMeasure
variable {n m l : ℕ}

/-- Nonnegativity of `P.feasMeas x`. -/
theorem feasMeas_nonneg (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ P.feasMeas x := by
  rw [NLP.feasMeas_apply]
  positivity

/-- `P.feasMeas x = 0` iff `x` is primal feasible for `P`. -/
theorem feasMeas_eq_zero_iff (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n)) :
    P.feasMeas x = 0 ↔ P.IsFeasible x := by
  rw [NLP.feasMeas_apply, NLP.isFeasible_iff]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖coordMax 0 (P.g x)‖ ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 2 : ℝ) * ‖P.h x‖ ^ 2 := by positivity
  constructor
  · intro heq
    have hg0 : (1 / 2 : ℝ) * ‖coordMax 0 (P.g x)‖ ^ 2 = 0 := by linarith
    have hh0 : (1 / 2 : ℝ) * ‖P.h x‖ ^ 2 = 0 := by linarith
    have hg_norm : ‖coordMax 0 (P.g x)‖ = 0 := by
      have : ‖coordMax 0 (P.g x)‖ ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.1 this
    have hh_norm : ‖P.h x‖ = 0 := by
      have : ‖P.h x‖ ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.1 this
    have hg_vec : coordMax 0 (P.g x) = 0 := norm_eq_zero.1 hg_norm
    refine ⟨fun i ↦ ?_, norm_eq_zero.1 hh_norm⟩
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hg_vec
    simp only [coordMax_apply, PiLp.zero_apply] at hi
    exact (max_eq_left_iff.1 hi)
  · rintro ⟨hg, hh⟩
    have hg_vec : coordMax 0 (P.g x) = 0 := by
      ext i
      simp [max_eq_left (hg i)]
    simp [hg_vec, hh]

/-- At any feasible differentiable point `x`, `gradient P.feasMeas x = 0`. -/
theorem gradient_feasMeas_eq_zero_of_isFeasible (P : NLP n m l)
    {x : EuclideanSpace ℝ (Fin n)} (hx : P.IsFeasible x)
    (hg : DifferentiableAt ℝ P.g x) (hh : DifferentiableAt ℝ P.h x) :
    gradient P.feasMeas x = 0 := by
  rw [P.gradient_feasMeas hg hh]
  have hg_vec : coordMax 0 (P.g x) = 0 := by
    ext i
    simp [max_eq_left (hx.1 i)]
  rw [hg_vec, hx.2, map_zero, map_zero, add_zero]

end FeasibilityMeasure
end NLP

/-! ### 2. Preliminary Feasibility and Vanishing Multipliers -/

namespace ElasticALM
namespace IsElasticALM
section Preliminary
variable {n m l : ℕ} {alg : ElasticALM n m l}

private lemma isFeasible_of_tendsto_of_bounded_below (h : alg.IsElasticALM)
    (hg : Continuous alg.prob.g) (hh : Continuous alg.prob.h) {K : Set ℕ} (hK : K.Infinite)
    {xBar : EuclideanSpace ℝ (Fin n)} (hx : Tendsto alg.x (atTop ⊓ 𝓟 K) (𝓝 xBar))
    (hbdd : ∃ c > 0, ∀ k, c ≤ alg.upsilon k) : alg.prob.IsFeasible xBar := by
  have : (atTop ⊓ 𝓟 K).NeBot := inf_principal_neBot_of_infinite hK
  have hres : Tendsto alg.residual (atTop ⊓ 𝓟 K) (𝓝 0) :=
    (h.residual_tendsto_zero_of_bounded_below hbdd).1.mono_left inf_le_left
  have hh_norm : Tendsto (fun k ↦ ‖alg.prob.h (alg.x k)‖) (atTop ⊓ 𝓟 K) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hres
      (fun _ ↦ norm_nonneg _) (fun k ↦ le_max_right _ _)
  have hh_lim : Tendsto (fun k ↦ alg.prob.h (alg.x k)) (atTop ⊓ 𝓟 K) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hh_norm
  have hh_eq : alg.prob.h xBar = 0 :=
    tendsto_nhds_unique (hh.continuousAt.tendsto.comp hx) hh_lim
  refine ⟨fun i ↦ ?_, hh_eq⟩
  have hgi_lim : Tendsto (fun k ↦ alg.prob.g (alg.x k) i) (atTop ⊓ 𝓟 K) (𝓝 (alg.prob.g xBar i)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp
      (hg.continuousAt.tendsto.comp hx))
  have hres_le : ∀ k, alg.prob.g (alg.x k) i ≤ alg.residual k := fun k ↦ by
    have h1 : alg.prob.g (alg.x k) i ≤
        coordMax (alg.prob.g (alg.x k)) (-(alg.upsilon k • alg.muHat k)) i := le_max_left _ _
    have h2 : coordMax (alg.prob.g (alg.x k)) (-(alg.upsilon k • alg.muHat k)) i ≤
        ‖coordMax (alg.prob.g (alg.x k)) (-(alg.upsilon k • alg.muHat k))‖ := by
      have hpa := PiLp.norm_apply_le
        (coordMax (alg.prob.g (alg.x k)) (-(alg.upsilon k • alg.muHat k))) i
      rw [Real.norm_eq_abs] at hpa
      exact (le_abs_self _).trans hpa
    calc alg.prob.g (alg.x k) i ≤
          ‖coordMax (alg.prob.g (alg.x k)) (-(alg.upsilon k • alg.muHat k))‖ := h1.trans h2
      _ ≤ alg.residual k := by
          rw [alg.residual_eq_max_norm_coordMax k]
          exact le_max_left _ _
  exact le_of_tendsto_of_tendsto' hgi_lim hres hres_le

/-- If `alg.IsElasticALM` holds with continuous `f, g, h` and either `{υ_k}` remains bounded
away from zero or `{L^a_{υ_k}(x^k, μ̂^k, λ̂^k)}` is bounded above, then every accumulation point of
`{x^k}` is feasible for `alg.prob`. -/
theorem isFeasible_of_clusterPt (h : alg.IsElasticALM)
    (hf : Continuous alg.prob.f) (hg : Continuous alg.prob.g) (hh : Continuous alg.prob.h)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : MapClusterPt xBar atTop alg.x)
    (hcond : (∃ c > 0, ∀ k, c ≤ alg.upsilon k) ∨
      ∃ c : ℝ, ∀ k, alg.prob.augLag (alg.upsilon k) (alg.x k) (alg.muHat k)
        (alg.lamHat k) ≤ c) :
    alg.prob.IsFeasible xBar := by
  have hxBar' : MapClusterPt xBar (atTop ⊓ 𝓟 Set.univ) alg.x := by simpa using hxBar
  obtain ⟨K, -, hK_inf, hx⟩ := (mapClusterPt_iff_exists_infinite_tendsto Set.infinite_univ).1 hxBar'
  rcases hcond with hbdd | ⟨c, hc⟩
  · exact isFeasible_of_tendsto_of_bounded_below h hg hh hK_inf hx hbdd
  · rcases h.upsilon_bounded_below_or_tendsto_zero with hbdd | hu
    · exact isFeasible_of_tendsto_of_bounded_below h hg hh hK_inf hx hbdd
    · have : (atTop ⊓ 𝓟 K).NeBot := inf_principal_neBot_of_infinite hK_inf
      have hpert_le : ∀ k, alg.prob.pertFeasMeas (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
          (alg.x k) ≤ alg.upsilon k * (c - alg.prob.f (alg.x k)) := fun k ↦ by
        have hmul := mul_le_mul_of_nonneg_left (hc k) (h.upsilon_pos k).le
        have hu_ne := (h.upsilon_pos k).ne'
        have h_eq : alg.upsilon k * alg.prob.augLag (alg.upsilon k) (alg.x k) (alg.muHat k)
            (alg.lamHat k) = alg.upsilon k * alg.prob.f (alg.x k) +
            alg.prob.pertFeasMeas (alg.upsilon k) (alg.muHat k) (alg.lamHat k) (alg.x k) := by
          simp only [NLP.augLag_apply, NLP.pertFeasMeas_apply]
          field_simp [hu_ne]
          ring
        linarith
      have hg_lim : Tendsto (fun k ↦ alg.prob.g (alg.x k) + alg.upsilon k • alg.muHat k)
          (atTop ⊓ 𝓟 K) (𝓝 (alg.prob.g xBar + 0)) :=
        (hg.continuousAt.tendsto.comp hx).add
          ((h.tendsto_upsilon_smul_muHat_zero hu).mono_left inf_le_left)
      have hh_lim : Tendsto (fun k ↦ alg.prob.h (alg.x k) + alg.upsilon k • alg.lamHat k)
          (atTop ⊓ 𝓟 K) (𝓝 (alg.prob.h xBar + 0)) :=
        (hh.continuousAt.tendsto.comp hx).add
          ((h.tendsto_upsilon_smul_lamHat_zero hu).mono_left inf_le_left)
      have hlhs : Tendsto (fun k ↦ alg.prob.pertFeasMeas (alg.upsilon k) (alg.muHat k)
          (alg.lamHat k) (alg.x k)) (atTop ⊓ 𝓟 K) (𝓝 (alg.prob.feasMeas xBar)) := by
        have hg_max := coordMax_continuous.continuousAt.tendsto.comp hg_lim
        have h1 : Tendsto (fun k ↦ (1 / 2 : ℝ) * ‖coordMax 0
            (alg.prob.g (alg.x k) + alg.upsilon k • alg.muHat k)‖ ^ 2)
            (atTop ⊓ 𝓟 K) (𝓝 ((1 / 2 : ℝ) * ‖coordMax 0 (alg.prob.g xBar)‖ ^ 2)) := by
          simpa [add_zero] using ((hg_max.norm).pow 2).const_mul (1 / 2 : ℝ)
        have h2 : Tendsto (fun k ↦ (1 / 2 : ℝ) * ‖alg.prob.h (alg.x k) +
            alg.upsilon k • alg.lamHat k‖ ^ 2)
            (atTop ⊓ 𝓟 K) (𝓝 ((1 / 2 : ℝ) * ‖alg.prob.h xBar‖ ^ 2)) := by
          simpa [add_zero] using ((hh_lim.norm).pow 2).const_mul (1 / 2 : ℝ)
        simpa [NLP.pertFeasMeas_apply, NLP.feasMeas_apply] using h1.add h2
      have hrhs : Tendsto (fun k ↦ alg.upsilon k * (c - alg.prob.f (alg.x k)))
          (atTop ⊓ 𝓟 K) (𝓝 0) := by
        have hf_lim : Tendsto (fun k ↦ c - alg.prob.f (alg.x k)) (atTop ⊓ 𝓟 K)
            (𝓝 (c - alg.prob.f xBar)) :=
          tendsto_const_nhds.sub (hf.continuousAt.tendsto.comp hx)
        simpa using (hu.mono_left inf_le_left).mul hf_lim
      have hfeas_le : alg.prob.feasMeas xBar ≤ 0 := le_of_tendsto_of_tendsto' hlhs hrhs hpert_le
      have hfeas_eq : alg.prob.feasMeas xBar = 0 :=
        le_antisymm hfeas_le (alg.prob.feasMeas_nonneg xBar)
      exact (alg.prob.feasMeas_eq_zero_iff xBar).1 hfeas_eq

/-- For an elastically safeguarded ALM sequence with continuous `g`, if `x^k →_K xBar` along
`K ⊆ ℕ` and `g_i(xBar) < 0`, then `μ^k_i = 0` eventually along `atTop ⊓ 𝓟 K`. -/
theorem eventually_mu_eq_zero_of_lt_zero (h : alg.IsElasticALM) (hg : Continuous alg.prob.g)
    {K : Set ℕ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto alg.x (atTop ⊓ 𝓟 K) (𝓝 xBar)) {i : Fin m} (hi : alg.prob.g xBar i < 0) :
    ∀ᶠ k in atTop ⊓ 𝓟 K, alg.mu k i = 0 := by
  have hgi : Tendsto (fun k ↦ alg.prob.g (alg.x k) i) (atTop ⊓ 𝓟 K) (𝓝 (alg.prob.g xBar i)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp
      (hg.continuousAt.tendsto.comp hx))
  rcases h.upsilon_bounded_below_or_tendsto_zero with hbdd | hu
  · rcases hbdd with ⟨c, hc, hle⟩
    have hres : Tendsto alg.residual (atTop ⊓ 𝓟 K) (𝓝 0) :=
      (h.residual_tendsto_zero_of_bounded_below ⟨c, hc, hle⟩).1.mono_left inf_le_left
    have hmax0 : Tendsto (fun k ↦ max (alg.prob.g (alg.x k) i) (-(alg.upsilon k * alg.muHat k i)))
        (atTop ⊓ 𝓟 K) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hres
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      have hpa := PiLp.norm_apply_le
        (coordMax (alg.prob.g (alg.x k)) (-(alg.upsilon k • alg.muHat k))) i
      have hcoord : ‖coordMax (alg.prob.g (alg.x k)) (-(alg.upsilon k • alg.muHat k))‖ ≤
          alg.residual k := by
        rw [alg.residual_eq_max_norm_coordMax k]
        exact le_max_left _ _
      simpa [coordMax_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] using hpa.trans hcoord
    have hhalf_neg : alg.prob.g xBar i / 2 < 0 := by linarith
    have hgi_ev : ∀ᶠ k in atTop ⊓ 𝓟 K, alg.prob.g (alg.x k) i < alg.prob.g xBar i / 2 :=
      hgi.eventually (Iio_mem_nhds (by linarith))
    have hmax_ev : ∀ᶠ k in atTop ⊓ 𝓟 K,
        alg.prob.g xBar i / 2 < max (alg.prob.g (alg.x k) i) (-(alg.upsilon k * alg.muHat k i)) :=
      hmax0.eventually (Ioi_mem_nhds hhalf_neg)
    have hum_ev : Tendsto (fun k ↦ alg.upsilon k * alg.muHat k i) (atTop ⊓ 𝓟 K) (𝓝 0) := by
      have heq : (fun k ↦ alg.upsilon k * alg.muHat k i) =ᶠ[atTop ⊓ 𝓟 K]
          fun k ↦ -(max (alg.prob.g (alg.x k) i) (-(alg.upsilon k * alg.muHat k i))) := by
        filter_upwards [hgi_ev, hmax_ev] with k hk1 hk2
        have hgt : alg.prob.g (alg.x k) i < -(alg.upsilon k * alg.muHat k i) := by
          rcases le_total (alg.prob.g (alg.x k) i) (-(alg.upsilon k * alg.muHat k i)) with
            hle' | hle'
          · linarith [max_eq_right hle']
          · rw [max_eq_left hle'] at hk2
            linarith
        rw [max_eq_right hgt.le, neg_neg]
      simpa using hmax0.neg.congr' heq.symm
    have hmuHat0 : Tendsto (fun k ↦ alg.muHat k i) (atTop ⊓ 𝓟 K) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdiv : Tendsto (fun k ↦ ‖alg.upsilon k * alg.muHat k i‖ / c) (atTop ⊓ 𝓟 K) (𝓝 0) := by
        simpa using (hum_ev.norm).div_const c
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, le_div_iff₀ hc]
      calc |alg.muHat k i| * c ≤ |alg.muHat k i| * alg.upsilon k :=
            mul_le_mul_of_nonneg_left (hle k) (abs_nonneg _)
        _ = |alg.upsilon k * alg.muHat k i| := by
            rw [mul_comm, abs_mul, abs_of_pos (h.upsilon_pos k)]
    have hq_pos : 0 < -alg.prob.g xBar i / (4 * alg.upsilon0) :=
      div_pos (neg_pos.2 hi) (mul_pos (by norm_num) h.1)
    have hmuHat_ev : ∀ᶠ k in atTop ⊓ 𝓟 K,
        alg.muHat k i < -alg.prob.g xBar i / (4 * alg.upsilon0) :=
      hmuHat0.eventually (Iio_mem_nhds hq_pos)
    filter_upwards [hgi_ev, hmuHat_ev] with k hk_g hk_m
    rw [alg.mu_eq_coordMax (h.upsilon_pos k), coordMax_apply, PiLp.zero_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    have hu_le : alg.upsilon k ≤ alg.upsilon0 := by
      simpa [h.2.2.2.2.2.2.2.2.1] using h.upsilon_antitone (Nat.zero_le k)
    have hdiv_le : (alg.upsilon k)⁻¹ * alg.prob.g (alg.x k) i ≤
        alg.prob.g xBar i / (2 * alg.upsilon0) := by
      have h1 : alg.prob.g (alg.x k) i ≤ alg.prob.g xBar i / 2 := hk_g.le
      have h2 : (alg.upsilon0)⁻¹ ≤ (alg.upsilon k)⁻¹ :=
        (inv_le_inv₀ h.1 (h.upsilon_pos k)).2 hu_le
      calc (alg.upsilon k)⁻¹ * alg.prob.g (alg.x k) i
          ≤ (alg.upsilon k)⁻¹ * (alg.prob.g xBar i / 2) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (h.upsilon_pos k).le)
        _ ≤ (alg.upsilon0)⁻¹ * (alg.prob.g xBar i / 2) :=
            mul_le_mul_of_nonpos_right h2 (by linarith)
        _ = alg.prob.g xBar i / (2 * alg.upsilon0) := by ring
    have hsum_neg : alg.muHat k i + (alg.upsilon k)⁻¹ * alg.prob.g (alg.x k) i ≤ 0 := by
      have htmp : -alg.prob.g xBar i / (4 * alg.upsilon0) +
          alg.prob.g xBar i / (2 * alg.upsilon0) = alg.prob.g xBar i / (4 * alg.upsilon0) := by
        ring
      have hneg : alg.prob.g xBar i / (4 * alg.upsilon0) < 0 :=
        div_neg_of_neg_of_pos hi (mul_pos (by norm_num) h.1)
      linarith
    exact max_eq_left hsum_neg
  · have hum_ev : Tendsto (fun k ↦ alg.upsilon k * alg.muHat k i) (atTop ⊓ 𝓟 K) (𝓝 0) := by
      have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp
        ((h.tendsto_upsilon_smul_muHat_zero hu).mono_left (inf_le_left : atTop ⊓ 𝓟 K ≤ atTop))
      simpa [Function.comp_def, PiLp.smul_apply, smul_eq_mul] using hcomp
    have hsum_lim : Tendsto (fun k ↦ alg.prob.g (alg.x k) i + alg.upsilon k * alg.muHat k i)
        (atTop ⊓ 𝓟 K) (𝓝 (alg.prob.g xBar i)) := by
      simpa using hgi.add hum_ev
    filter_upwards [hsum_lim.eventually (Iio_mem_nhds hi)] with k hk
    have hscaled : (alg.upsilon k • alg.mu k) i = 0 := by
      rw [alg.upsilon_smul_mu_eq (h.upsilon_pos k), coordMax_apply, PiLp.zero_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      exact max_eq_left hk.le
    rw [PiLp.smul_apply, smul_eq_mul] at hscaled
    exact (mul_eq_zero.1 hscaled).resolve_left (h.upsilon_pos k).ne'

end Preliminary

/-! ### 3. Approximate Global Minimization Approach -/

section ApproxGlobalMin
variable {n m l : ℕ} {alg : ElasticALM n m l}

private lemma tendsto_inv_upsilon_mul_norm_sq_zero {E : Type*} [NormedAddCommGroup E]
    (h : alg.IsElasticALM) {c : ℝ} (hc : 0 < c) (hle : ∀ k, c ≤ alg.upsilon k)
    (hres : Tendsto alg.residual atTop (𝓝 0)) {v : ℕ → E} (hv : ∀ k, ‖v k‖ ≤ alg.residual k) :
    Tendsto (fun k ↦ (1 / (2 * alg.upsilon k)) * ‖v k‖ ^ 2) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_pow two_ne_zero, mul_zero] using (hres.pow 2).const_mul (1 / (2 * c)))
    (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
  have hpos : 0 ≤ (1 / (2 * alg.upsilon k)) * ‖v k‖ ^ 2 := by
    have := (h.upsilon_pos k).le; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hpos]
  have hinv : 1 / (2 * alg.upsilon k) ≤ 1 / (2 * c) :=
    one_div_le_one_div_of_le (by linarith) (by linarith [hle k])
  have hnsq : ‖v k‖ ^ 2 ≤ alg.residual k ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hv k) 2
  exact mul_le_mul hinv hnsq (sq_nonneg _) (by positivity)

/-- For an elastically safeguarded ALM sequence with continuous `f, g, h`, upper-bounded
tolerances `{ε_k}`, and approximate global minimality of `{x^k}`, every accumulation point
`xBar` globally minimizes the feasibility measure `alg.prob.feasMeas`; if `alg.prob` is feasible,
then `liminf_{k → ∞} V_k = 0` and `xBar` is feasible. -/
theorem isMinOn_feasMeas_of_isApproxGlobalMin (h : alg.IsElasticALM)
    (hf : Continuous alg.prob.f) (hg : Continuous alg.prob.g) (hh : Continuous alg.prob.h)
    {eps : ℕ → ℝ} (hbdd : ∃ E : ℝ, ∀ k, eps k ≤ E)
    (hsub : ∀ k, alg.prob.IsApproxGlobalMin (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
      (eps k) (alg.x k))
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : MapClusterPt xBar atTop alg.x) :
    IsMinOn alg.prob.feasMeas Set.univ xBar ∧
      ((∃ y, alg.prob.IsFeasible y) →
        Filter.liminf alg.residual atTop = 0 ∧ alg.prob.IsFeasible xBar) := by
  have hxBar' : MapClusterPt xBar (atTop ⊓ 𝓟 Set.univ) alg.x := by simpa using hxBar
  obtain ⟨K, -, hK_inf, hx⟩ := (mapClusterPt_iff_exists_infinite_tendsto Set.infinite_univ).1 hxBar'
  have : (atTop ⊓ 𝓟 K).NeBot := inf_principal_neBot_of_infinite hK_inf
  have heps_nn : ∀ k, 0 ≤ eps k := fun k ↦ by
    have := hsub k (alg.x k)
    linarith
  rcases hbdd with ⟨E, hE⟩
  have hmin : IsMinOn alg.prob.feasMeas Set.univ xBar := by
    intro x _
    rcases h.upsilon_bounded_below_or_tendsto_zero with hbdd_u | hu
    · have hfeas_xBar := isFeasible_of_tendsto_of_bounded_below h hg hh hK_inf hx hbdd_u
      rw [(alg.prob.feasMeas_eq_zero_iff xBar).2 hfeas_xBar]
      exact alg.prob.feasMeas_nonneg x
    · have hstep : ∀ k, alg.prob.pertFeasMeas (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
          (alg.x k) + alg.upsilon k * alg.prob.f (alg.x k) ≤
          alg.prob.pertFeasMeas (alg.upsilon k) (alg.muHat k) (alg.lamHat k) x +
          alg.upsilon k * (alg.prob.f x + eps k) := fun k ↦ by
        have hmul := mul_le_mul_of_nonneg_left (hsub k x) (h.upsilon_pos k).le
        have hu_ne := (h.upsilon_pos k).ne'
        have heq_x : ∀ z, alg.upsilon k * alg.prob.augLag (alg.upsilon k) z (alg.muHat k)
            (alg.lamHat k) = alg.upsilon k * alg.prob.f z +
            alg.prob.pertFeasMeas (alg.upsilon k) (alg.muHat k) (alg.lamHat k) z := fun z ↦ by
          simp only [NLP.augLag_apply, NLP.pertFeasMeas_apply]
          field_simp [hu_ne]
          ring
        rw [mul_add, heq_x (alg.x k), heq_x x] at hmul
        linarith
      have hpert_tend : ∀ z : EuclideanSpace ℝ (Fin n),
          Tendsto (fun k ↦ alg.prob.g z + alg.upsilon k • alg.muHat k) atTop
            (𝓝 (alg.prob.g z)) ∧
          Tendsto (fun k ↦ alg.prob.h z + alg.upsilon k • alg.lamHat k) atTop
            (𝓝 (alg.prob.h z)) := fun z ↦
        ⟨by simpa using tendsto_const_nhds.add (h.tendsto_upsilon_smul_muHat_zero hu),
         by simpa using tendsto_const_nhds.add (h.tendsto_upsilon_smul_lamHat_zero hu)⟩
      have hlhs : Tendsto (fun k ↦ alg.prob.pertFeasMeas (alg.upsilon k) (alg.muHat k)
          (alg.lamHat k) (alg.x k) + alg.upsilon k * alg.prob.f (alg.x k))
          (atTop ⊓ 𝓟 K) (𝓝 (alg.prob.feasMeas xBar)) := by
        have hg_lim : Tendsto (fun k ↦ alg.prob.g (alg.x k) + alg.upsilon k • alg.muHat k)
            (atTop ⊓ 𝓟 K) (𝓝 (alg.prob.g xBar)) := by
          simpa using (hg.continuousAt.tendsto.comp hx).add
            ((h.tendsto_upsilon_smul_muHat_zero hu).mono_left inf_le_left)
        have hh_lim : Tendsto (fun k ↦ alg.prob.h (alg.x k) + alg.upsilon k • alg.lamHat k)
            (atTop ⊓ 𝓟 K) (𝓝 (alg.prob.h xBar)) := by
          simpa using (hh.continuousAt.tendsto.comp hx).add
            ((h.tendsto_upsilon_smul_lamHat_zero hu).mono_left inf_le_left)
        have hg_max := coordMax_continuous.continuousAt.tendsto.comp hg_lim
        have h1 : Tendsto (fun k ↦ (1 / 2 : ℝ) * ‖coordMax 0
            (alg.prob.g (alg.x k) + alg.upsilon k • alg.muHat k)‖ ^ 2)
            (atTop ⊓ 𝓟 K) (𝓝 ((1 / 2 : ℝ) * ‖coordMax 0 (alg.prob.g xBar)‖ ^ 2)) :=
          ((hg_max.norm).pow 2).const_mul (1 / 2 : ℝ)
        have h2 : Tendsto (fun k ↦ (1 / 2 : ℝ) * ‖alg.prob.h (alg.x k) +
            alg.upsilon k • alg.lamHat k‖ ^ 2)
            (atTop ⊓ 𝓟 K) (𝓝 ((1 / 2 : ℝ) * ‖alg.prob.h xBar‖ ^ 2)) :=
          ((hh_lim.norm).pow 2).const_mul (1 / 2 : ℝ)
        have hf0 : Tendsto (fun k ↦ alg.upsilon k * alg.prob.f (alg.x k))
            (atTop ⊓ 𝓟 K) (𝓝 0) := by
          simpa using (hu.mono_left inf_le_left).mul (hf.continuousAt.tendsto.comp hx)
        simpa [NLP.pertFeasMeas_apply, NLP.feasMeas_apply, add_zero] using (h1.add h2).add hf0
      have hrhs : Tendsto (fun k ↦ alg.prob.pertFeasMeas (alg.upsilon k) (alg.muHat k)
          (alg.lamHat k) x + alg.upsilon k * (alg.prob.f x + eps k))
          (atTop ⊓ 𝓟 K) (𝓝 (alg.prob.feasMeas x)) := by
        have h1 : Tendsto (fun k ↦ (1 / 2 : ℝ) * ‖coordMax 0
            (alg.prob.g x + alg.upsilon k • alg.muHat k)‖ ^ 2)
            atTop (𝓝 ((1 / 2 : ℝ) * ‖coordMax 0 (alg.prob.g x)‖ ^ 2)) :=
          (((coordMax_continuous.continuousAt.tendsto.comp (hpert_tend x).1).norm).pow 2).const_mul
            (1 / 2 : ℝ)
        have h2 : Tendsto (fun k ↦ (1 / 2 : ℝ) * ‖alg.prob.h x +
            alg.upsilon k • alg.lamHat k‖ ^ 2)
            atTop (𝓝 ((1 / 2 : ℝ) * ‖alg.prob.h x‖ ^ 2)) :=
          ((((hpert_tend x).2).norm).pow 2).const_mul (1 / 2 : ℝ)
        have hue : Tendsto (fun k ↦ alg.upsilon k * (alg.prob.f x + eps k)) atTop (𝓝 0) := by
          have hb : Tendsto (fun k ↦ alg.upsilon k * (|alg.prob.f x| + max E 0)) atTop (𝓝 0) := by
            simpa using hu.mul_const (|alg.prob.f x| + max E 0)
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
            (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (h.upsilon_pos k)]
          refine mul_le_mul_of_nonneg_left ?_ (h.upsilon_pos k).le
          calc |alg.prob.f x + eps k| ≤ |alg.prob.f x| + |eps k| := abs_add_le _ _
            _ = |alg.prob.f x| + eps k := by rw [abs_of_nonneg (heps_nn k)]
            _ ≤ |alg.prob.f x| + max E 0 := by linarith [hE k, le_max_left E 0]
        simpa [NLP.pertFeasMeas_apply, NLP.feasMeas_apply, add_zero] using
          ((h1.add h2).add hue).mono_left inf_le_left
      exact le_of_tendsto_of_tendsto' hlhs hrhs hstep
  refine ⟨hmin, ?_⟩
  rintro ⟨y, hy⟩
  have hfeas_xBar : alg.prob.IsFeasible xBar := by
    have hle0 : alg.prob.feasMeas xBar ≤ 0 := by
      calc alg.prob.feasMeas xBar ≤ alg.prob.feasMeas y := hmin (Set.mem_univ y)
        _ = 0 := (alg.prob.feasMeas_eq_zero_iff y).2 hy
    exact (alg.prob.feasMeas_eq_zero_iff xBar).1
      (le_antisymm hle0 (alg.prob.feasMeas_nonneg xBar))
  refine ⟨?_, hfeas_xBar⟩
  have hres0 : ∀ k, 0 ≤ alg.residual k := fun k ↦ le_max_of_le_right (norm_nonneg _)
  rcases h.upsilon_bounded_below_or_tendsto_zero with hbdd_u | hu
  · exact (h.residual_tendsto_zero_of_bounded_below hbdd_u).1.liminf_eq
  · have hresK : Tendsto alg.residual (atTop ⊓ 𝓟 K) (𝓝 0) := by
      have hcoord_sq : Tendsto (fun k ↦ ‖coordMax (alg.prob.g (alg.x k))
          (-(alg.upsilon k • alg.muHat k))‖ ^ 2) (atTop ⊓ 𝓟 K) (𝓝 0) := by
        have hsum : Tendsto (fun k ↦ ∑ i : Fin m, (max (alg.prob.g (alg.x k) i)
            (-(alg.upsilon k * alg.muHat k i))) ^ 2) (atTop ⊓ 𝓟 K) (𝓝 0) := by
          have hterm : ∀ i : Fin m, Tendsto (fun k ↦ (max (alg.prob.g (alg.x k) i)
              (-(alg.upsilon k * alg.muHat k i))) ^ 2) (atTop ⊓ 𝓟 K) (𝓝 0) := fun i ↦ by
            have hci : Tendsto (fun k ↦ alg.prob.g (alg.x k) i) (atTop ⊓ 𝓟 K)
                (𝓝 (alg.prob.g xBar i)) :=
              ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp
                (hg.continuousAt.tendsto.comp hx))
            have hmi : Tendsto (fun k ↦ -(alg.upsilon k * alg.muHat k i))
                (atTop ⊓ 𝓟 K) (𝓝 0) := by
              have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp
                ((h.tendsto_upsilon_smul_muHat_zero hu).neg.mono_left
                  (inf_le_left : atTop ⊓ 𝓟 K ≤ atTop)))
              simpa [Function.comp_def, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] using h1
            have hmax : Tendsto (fun k ↦ max (alg.prob.g (alg.x k) i)
                (-(alg.upsilon k * alg.muHat k i))) (atTop ⊓ 𝓟 K) (𝓝 0) := by
              simpa [max_eq_right (hfeas_xBar.1 i)] using hci.max hmi
            simpa using hmax.pow 2
          simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hterm i
        refine hsum.congr fun k ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [coordMax_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs,
          sq_abs]
      have hn1 : Tendsto (fun k ↦ ‖coordMax (alg.prob.g (alg.x k))
          (-(alg.upsilon k • alg.muHat k))‖) (atTop ⊓ 𝓟 K) (𝓝 0) := by
        simpa using hcoord_sq.sqrt
      have hn2 : Tendsto (fun k ↦ ‖alg.prob.h (alg.x k)‖) (atTop ⊓ 𝓟 K) (𝓝 0) := by
        simpa [hfeas_xBar.2] using (hh.continuousAt.tendsto.comp hx).norm
      have hmax_lim : Tendsto (fun k ↦ alg.residual k) (atTop ⊓ 𝓟 K) (𝓝 0) := by
        simpa [alg.residual_eq_max_norm_coordMax] using hn1.max hn2
      exact hmax_lim
    exact liminf_eq_zero_of_nonneg_of_tendsto_inf hres0 hK_inf hresK

end ApproxGlobalMin
end IsElasticALM
end ElasticALM

namespace NLP

/-- For any feasible point `x` of `P`, multipliers `(μ, λ)`, and penalty parameter `υ > 0`,
`L^a_υ(x, μ, λ) ≤ f(x) + (υ / 2)(‖μ‖² + ‖λ‖²)`. -/
theorem augLag_le_of_isFeasible {n m l : ℕ} (P : NLP n m l) {x : EuclideanSpace ℝ (Fin n)}
    (hx : P.IsFeasible x) (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l))
    {upsilon : ℝ} (hu : 0 < upsilon) :
    P.augLag upsilon x μ lam ≤ P.f x + (upsilon / 2) * (‖μ‖ ^ 2 + ‖lam‖ ^ 2) := by
  have hu_ne : upsilon ≠ 0 := hu.ne'
  have hg_le : ‖coordMax 0 (μ + upsilon⁻¹ • P.g x)‖ ^ 2 ≤ ‖μ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [coordMax_apply, PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    rcases le_total (μ i + upsilon⁻¹ * P.g x i) 0 with hle | hge
    · rw [max_eq_left hle, zero_pow two_ne_zero]
      exact sq_nonneg _
    · rw [max_eq_right hge]
      have hterm : upsilon⁻¹ * P.g x i ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hu.le) (hx.1 i)
      exact sq_le_sq' (by linarith) (by linarith)
  have hmul : (1 / (2 * upsilon)) * ‖coordMax 0 (P.g x + upsilon • μ)‖ ^ 2 ≤
      (upsilon / 2) * ‖μ‖ ^ 2 := by
    have hvec : coordMax 0 (P.g x + upsilon • μ) =
        upsilon • coordMax 0 (μ + upsilon⁻¹ • P.g x) := by
      ext i
      simp only [coordMax_apply, PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [mul_max_of_nonneg _ _ hu.le, mul_zero, mul_add, ← mul_assoc, mul_inv_cancel₀ hu_ne,
        one_mul, add_comm]
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hu, mul_pow]
    have hcalc : (1 / (2 * upsilon)) * (upsilon ^ 2 * ‖coordMax 0 (μ + upsilon⁻¹ • P.g x)‖ ^ 2) =
        (upsilon / 2) * ‖coordMax 0 (μ + upsilon⁻¹ • P.g x)‖ ^ 2 := by
      field_simp [hu_ne]
    rw [hcalc]
    exact mul_le_mul_of_nonneg_left hg_le (by linarith)
  have hh_eq : (1 / (2 * upsilon)) * ‖P.h x + upsilon • lam‖ ^ 2 = (upsilon / 2) * ‖lam‖ ^ 2 := by
    rw [hx.2, zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos hu, mul_pow]
    field_simp [hu_ne]
  rw [NLP.augLag_apply, hh_eq]
  linarith

end NLP

namespace ElasticALM
namespace IsElasticALM
section ApproxGlobalMinOpt
variable {n m l : ℕ} {alg : ElasticALM n m l}

/-- For an elastically safeguarded ALM sequence on a feasible problem with continuous `f, g, h`,
null tolerance sequence `ε_k → 0`, and approximate global minimality of `{x^k}`, every
accumulation point `xBar` is a feasible global minimizer of `alg.prob`. -/
theorem isMinOn_of_isApproxGlobalMin (h : alg.IsElasticALM)
    (hf : Continuous alg.prob.f) (hg : Continuous alg.prob.g) (hh : Continuous alg.prob.h)
    (hfeas : ∃ y, alg.prob.IsFeasible y) {eps : ℕ → ℝ} (heps : Tendsto eps atTop (𝓝 0))
    (hsub : ∀ k, alg.prob.IsApproxGlobalMin (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
      (eps k) (alg.x k))
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : MapClusterPt xBar atTop alg.x) :
    alg.prob.IsFeasible xBar ∧ IsMinOn alg.prob.f {y | alg.prob.IsFeasible y} xBar := by
  have hfeas_xBar : alg.prob.IsFeasible xBar :=
    (h.isMinOn_feasMeas_of_isApproxGlobalMin hf hg hh
      (bddAbove_of_tendsto_zero heps) hsub hxBar).2 hfeas |>.2
  refine ⟨hfeas_xBar, fun x (hx_feas : alg.prob.IsFeasible x) ↦ ?_⟩
  have hxBar' : MapClusterPt xBar (atTop ⊓ 𝓟 Set.univ) alg.x := by simpa using hxBar
  obtain ⟨K, -, hK_inf, hxK⟩ :=
    (mapClusterPt_iff_exists_infinite_tendsto Set.infinite_univ).1 hxBar'
  have : (atTop ⊓ 𝓟 K).NeBot := inf_principal_neBot_of_infinite hK_inf
  have hest : ∀ k, alg.prob.augLag (alg.upsilon k) (alg.x k) (alg.muHat k) (alg.lamHat k) -
      (alg.upsilon k / 2) * (‖alg.muHat k‖ ^ 2 + ‖alg.lamHat k‖ ^ 2) ≤
      alg.prob.f x + eps k := fun k ↦ by
    have h1 := hsub k x
    have h2 := alg.prob.augLag_le_of_isFeasible hx_feas (alg.muHat k) (alg.lamHat k)
      (h.upsilon_pos k)
    linarith
  rcases h.upsilon_bounded_below_or_tendsto_zero with hbdd_u | hu
  · obtain ⟨c, hc, hle⟩ := hbdd_u
    obtain ⟨hres, R, hR⟩ := h.residual_tendsto_zero_of_bounded_below ⟨c, hc, hle⟩
    have hrew : ∀ k, alg.prob.augLag (alg.upsilon k) (alg.x k) (alg.muHat k) (alg.lamHat k) -
        (alg.upsilon k / 2) * (‖alg.muHat k‖ ^ 2 + ‖alg.lamHat k‖ ^ 2) =
        alg.prob.f (alg.x k) +
          (1 / (2 * alg.upsilon k)) * ‖alg.prob.g (alg.x k) - alg.z k‖ ^ 2 +
          ⟪alg.muHat k, alg.prob.g (alg.x k) - alg.z k⟫_ℝ +
          (1 / (2 * alg.upsilon k)) * ‖alg.prob.h (alg.x k)‖ ^ 2 +
          ⟪alg.lamHat k, alg.prob.h (alg.x k)⟫_ℝ := fun k ↦ by
      have hu_pos := h.upsilon_pos k
      have hu_ne := hu_pos.ne'
      have hμ_sq : ‖coordMax 0 (alg.prob.g (alg.x k) + alg.upsilon k • alg.muHat k)‖ ^ 2 =
          ‖alg.prob.g (alg.x k) - alg.z k‖ ^ 2 +
          2 * alg.upsilon k * ⟪alg.muHat k, alg.prob.g (alg.x k) - alg.z k⟫_ℝ +
          (alg.upsilon k) ^ 2 * ‖alg.muHat k‖ ^ 2 := by
        have hvec := alg.upsilon_smul_mu_eq hu_pos
        rw [← hvec, ElasticALM.mu_def]
        have htmp : alg.upsilon k •
            (alg.muHat k + (alg.upsilon k)⁻¹ • (alg.prob.g (alg.x k) - alg.z k)) =
            alg.upsilon k • alg.muHat k + (alg.prob.g (alg.x k) - alg.z k) := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ hu_ne, one_smul]
        rw [htmp, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
          real_inner_smul_left]
        ring
      have hh_sq : ‖alg.prob.h (alg.x k) + alg.upsilon k • alg.lamHat k‖ ^ 2 =
          ‖alg.prob.h (alg.x k)‖ ^ 2 +
          2 * alg.upsilon k * ⟪alg.lamHat k, alg.prob.h (alg.x k)⟫_ℝ +
          (alg.upsilon k) ^ 2 * ‖alg.lamHat k‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
          real_inner_smul_right, real_inner_comm]
        ring
      rw [NLP.augLag_apply, hμ_sq, hh_sq]
      field_simp [hu_ne]
      ring
    have hg_z0 : Tendsto (fun k ↦ alg.prob.g (alg.x k) - alg.z k) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hres
        (fun _ ↦ norm_nonneg _) (fun k ↦ by rw [ElasticALM.residual_def]; exact le_max_left _ _)
    have hh0 : Tendsto (fun k ↦ alg.prob.h (alg.x k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hres
        (fun _ ↦ norm_nonneg _) (fun k ↦ by rw [ElasticALM.residual_def]; exact le_max_right _ _)
    have ht1 : Tendsto (fun k ↦ (1 / (2 * alg.upsilon k)) * ‖alg.prob.g (alg.x k) - alg.z k‖ ^ 2)
        atTop (𝓝 0) :=
      tendsto_inv_upsilon_mul_norm_sq_zero h hc hle hres
        (fun k ↦ by rw [ElasticALM.residual_def]; exact le_max_left _ _)
    have ht2 : Tendsto (fun k ↦ ⟪alg.muHat k, alg.prob.g (alg.x k) - alg.z k⟫_ℝ)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (hg_z0.norm).const_mul (R * setExtent alg.safeG))
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have hμb : ‖alg.muHat k‖ ≤ R * setExtent alg.safeG := (h.norm_muHat_le k).trans
        (mul_le_mul_of_nonneg_right (hR k) (setExtent_nonneg h.2.1 h.2.2.1))
      exact mul_le_mul_of_nonneg_right hμb (norm_nonneg _)
    have ht3 : Tendsto (fun k ↦ (1 / (2 * alg.upsilon k)) * ‖alg.prob.h (alg.x k)‖ ^ 2)
        atTop (𝓝 0) :=
      tendsto_inv_upsilon_mul_norm_sq_zero h hc hle hres
        (fun k ↦ by rw [ElasticALM.residual_def]; exact le_max_right _ _)
    have ht4 : Tendsto (fun k ↦ ⟪alg.lamHat k, alg.prob.h (alg.x k)⟫_ℝ) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (hh0.norm).const_mul (R * setExtent alg.safeH))
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have hLamB : ‖alg.lamHat k‖ ≤ R * setExtent alg.safeH := (h.norm_lamHat_le k).trans
        (mul_le_mul_of_nonneg_right (hR k) (setExtent_nonneg h.2.2.2.1 h.2.2.2.2.1))
      exact mul_le_mul_of_nonneg_right hLamB (norm_nonneg _)
    have hlhs : Tendsto (fun k ↦ alg.prob.augLag (alg.upsilon k) (alg.x k) (alg.muHat k)
        (alg.lamHat k) - (alg.upsilon k / 2) * (‖alg.muHat k‖ ^ 2 + ‖alg.lamHat k‖ ^ 2))
        (atTop ⊓ 𝓟 K) (𝓝 (alg.prob.f xBar)) := by
      have hfK := hf.continuousAt.tendsto.comp hxK
      have hsum : Tendsto (fun k ↦ alg.prob.f (alg.x k) +
          (1 / (2 * alg.upsilon k)) * ‖alg.prob.g (alg.x k) - alg.z k‖ ^ 2 +
          ⟪alg.muHat k, alg.prob.g (alg.x k) - alg.z k⟫_ℝ +
          (1 / (2 * alg.upsilon k)) * ‖alg.prob.h (alg.x k)‖ ^ 2 +
          ⟪alg.lamHat k, alg.prob.h (alg.x k)⟫_ℝ) (atTop ⊓ 𝓟 K) (𝓝 (alg.prob.f xBar)) := by
        simpa [add_zero] using
          (((hfK.add (ht1.mono_left inf_le_left)).add (ht2.mono_left inf_le_left)).add
            (ht3.mono_left inf_le_left)).add (ht4.mono_left inf_le_left)
      exact hsum.congr fun k ↦ (hrew k).symm
    have hrhs : Tendsto (fun k ↦ alg.prob.f x + eps k) (atTop ⊓ 𝓟 K) (𝓝 (alg.prob.f x)) := by
      simpa using tendsto_const_nhds.add (heps.mono_left inf_le_left)
    exact le_of_tendsto_of_tendsto' hlhs hrhs hest
  · have hdrop : ∀ k, alg.prob.f (alg.x k) -
        (1 / 2 : ℝ) * (alg.upsilon k * (‖alg.muHat k‖ ^ 2 + ‖alg.lamHat k‖ ^ 2)) ≤
        alg.prob.f x + eps k := fun k ↦ by
      have hu_pos := (h.upsilon_pos k).le
      have hpen1 : 0 ≤ (1 / (2 * alg.upsilon k)) *
          ‖coordMax 0 (alg.prob.g (alg.x k) + alg.upsilon k • alg.muHat k)‖ ^ 2 := by positivity
      have hpen2 : 0 ≤ (1 / (2 * alg.upsilon k)) *
          ‖alg.prob.h (alg.x k) + alg.upsilon k • alg.lamHat k‖ ^ 2 := by positivity
      have hle := hest k
      rw [NLP.augLag_apply] at hle
      linarith
    have hlhs : Tendsto (fun k ↦ alg.prob.f (alg.x k) -
        (1 / 2 : ℝ) * (alg.upsilon k * (‖alg.muHat k‖ ^ 2 + ‖alg.lamHat k‖ ^ 2)))
        (atTop ⊓ 𝓟 K) (𝓝 (alg.prob.f xBar)) := by
      have hfK := hf.continuousAt.tendsto.comp hxK
      have henh := ((h.tendsto_upsilon_mul_sq_zero hu).const_mul (1 / 2 : ℝ)).mono_left
        (inf_le_left : atTop ⊓ 𝓟 K ≤ atTop)
      simpa using hfK.sub henh
    have hrhs : Tendsto (fun k ↦ alg.prob.f x + eps k) (atTop ⊓ 𝓟 K) (𝓝 (alg.prob.f x)) := by
      simpa using tendsto_const_nhds.add (heps.mono_left inf_le_left)
    exact le_of_tendsto_of_tendsto' hlhs hrhs hdrop

end ApproxGlobalMinOpt

end IsElasticALM
end ElasticALM

namespace ElasticALM
namespace IsElasticALM
section ApproxStat
variable {n m l : ℕ} {alg : ElasticALM n m l}

/-- For an elastically safeguarded ALM sequence with `C^1` data, upper-bounded tolerances
`{ε_k}`, and approximate subproblem stationarity of `{x^k}`, every accumulation point `xBar`
is stationary for the feasibility problem (`∇ F(xBar) = 0`). -/
theorem gradient_feasMeas_eq_zero_of_isApproxStationary (h : alg.IsElasticALM)
    (hf : ContDiff ℝ 1 alg.prob.f) (hg : ContDiff ℝ 1 alg.prob.g) (hh : ContDiff ℝ 1 alg.prob.h)
    {eps : ℕ → ℝ} (hbdd : ∃ E : ℝ, ∀ k, eps k ≤ E)
    (hsub : ∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
      (eps k) (alg.x k))
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : MapClusterPt xBar atTop alg.x) :
    gradient alg.prob.feasMeas xBar = 0 := by
  have hxBar' : MapClusterPt xBar (atTop ⊓ 𝓟 Set.univ) alg.x := by simpa using hxBar
  obtain ⟨K, -, hK_inf, hx⟩ := (mapClusterPt_iff_exists_infinite_tendsto Set.infinite_univ).1 hxBar'
  have : (atTop ⊓ 𝓟 K).NeBot := inf_principal_neBot_of_infinite hK_inf
  have hf_diff : Differentiable ℝ alg.prob.f := hf.differentiable one_ne_zero
  have hg_diff : Differentiable ℝ alg.prob.g := hg.differentiable one_ne_zero
  have hh_diff : Differentiable ℝ alg.prob.h := hh.differentiable one_ne_zero
  rcases h.upsilon_bounded_below_or_tendsto_zero with hbdd_u | hu
  · have hfeas_xBar := isFeasible_of_tendsto_of_bounded_below h hg_diff.continuous
      hh_diff.continuous hK_inf hx hbdd_u
    exact alg.prob.gradient_feasMeas_eq_zero_of_isFeasible hfeas_xBar (hg_diff xBar) (hh_diff xBar)
  · rcases hbdd with ⟨E, hE⟩
    have hpert0 : Tendsto (fun k ↦ alg.upsilon k • gradient alg.prob.f (alg.x k) +
        gradient (alg.prob.pertFeasMeas (alg.upsilon k) (alg.muHat k) (alg.lamHat k))
          (alg.x k)) atTop (𝓝 0) := by
      have hue : Tendsto (fun k ↦ alg.upsilon k * max E 0) atTop (𝓝 0) := by
        simpa using hu.mul_const (max E 0)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hue
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      have hgr := alg.prob.gradient_augLag_eq_pertFeasMeas (alg.upsilon k) (alg.muHat k)
        (alg.lamHat k) (hf_diff (alg.x k)) (hg_diff (alg.x k)) (hh_diff (alg.x k))
      have hvec : alg.upsilon k • gradient alg.prob.f (alg.x k) +
          gradient (alg.prob.pertFeasMeas (alg.upsilon k) (alg.muHat k) (alg.lamHat k))
            (alg.x k) =
          alg.upsilon k • gradient (fun y ↦ alg.prob.augLag (alg.upsilon k) y
            (alg.muHat k) (alg.lamHat k)) (alg.x k) := by
        rw [hgr, smul_add, smul_smul, mul_inv_cancel₀ (h.upsilon_pos k).ne', one_smul]
      rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (h.upsilon_pos k)]
      exact mul_le_mul_of_nonneg_left ((hsub k).trans ((hE k).trans (le_max_left E 0)))
        (h.upsilon_pos k).le
    have hgrad_f : Tendsto (fun k ↦ alg.upsilon k • gradient alg.prob.f (alg.x k))
        (atTop ⊓ 𝓟 K) (𝓝 0) := by
      have hfK := (continuous_gradient_of_contDiff hf).continuousAt.tendsto.comp hx
      simpa using (hu.mono_left inf_le_left).smul hfK
    have hgrad_pert0 : Tendsto (fun k ↦ gradient (alg.prob.pertFeasMeas (alg.upsilon k)
        (alg.muHat k) (alg.lamHat k)) (alg.x k)) (atTop ⊓ 𝓟 K) (𝓝 0) := by
      have hsum := hpert0.mono_left (inf_le_left : atTop ⊓ 𝓟 K ≤ atTop)
      simpa using hsum.sub hgrad_f
    have hgrad_pert_lim : Tendsto (fun k ↦ gradient (alg.prob.pertFeasMeas (alg.upsilon k)
        (alg.muHat k) (alg.lamHat k)) (alg.x k)) (atTop ⊓ 𝓟 K)
        (𝓝 (gradient alg.prob.feasMeas xBar)) := by
      have hg_adj := (continuous_adjoint_fderiv hg).continuousAt.tendsto.comp hx
      have hh_adj := (continuous_adjoint_fderiv hh).continuousAt.tendsto.comp hx
      have hg_arg : Tendsto (fun k ↦ coordMax 0 (alg.prob.g (alg.x k) +
          alg.upsilon k • alg.muHat k)) (atTop ⊓ 𝓟 K) (𝓝 (coordMax 0 (alg.prob.g xBar))) := by
        have h1 : Tendsto (fun k ↦ alg.prob.g (alg.x k) + alg.upsilon k • alg.muHat k)
            (atTop ⊓ 𝓟 K) (𝓝 (alg.prob.g xBar)) := by
          simpa using (hg_diff.continuous.continuousAt.tendsto.comp hx).add
            ((h.tendsto_upsilon_smul_muHat_zero hu).mono_left inf_le_left)
        exact coordMax_continuous.continuousAt.tendsto.comp h1
      have hh_arg : Tendsto (fun k ↦ alg.prob.h (alg.x k) + alg.upsilon k • alg.lamHat k)
          (atTop ⊓ 𝓟 K) (𝓝 (alg.prob.h xBar)) := by
        simpa using (hh_diff.continuous.continuousAt.tendsto.comp hx).add
          ((h.tendsto_upsilon_smul_lamHat_zero hu).mono_left inf_le_left)
      have hlim := ((isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp
        (hg_adj.prodMk_nhds hg_arg)).add
        (isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp
        (hh_adj.prodMk_nhds hh_arg)))
      have hlim' : Tendsto (fun k ↦ (fderiv ℝ alg.prob.g (alg.x k)).adjoint
          (coordMax 0 (alg.prob.g (alg.x k) + alg.upsilon k • alg.muHat k)) +
          (fderiv ℝ alg.prob.h (alg.x k)).adjoint
          (alg.prob.h (alg.x k) + alg.upsilon k • alg.lamHat k))
          (atTop ⊓ 𝓟 K) (𝓝 (gradient alg.prob.feasMeas xBar)) := by
        simpa only [Function.comp_def, ← alg.prob.gradient_feasMeas (hg_diff xBar) (hh_diff xBar)]
          using hlim
      exact hlim'.congr fun k ↦ (alg.prob.gradient_pertFeasMeas (alg.upsilon k) (alg.muHat k)
        (alg.lamHat k) (hg_diff (alg.x k)) (hh_diff (alg.x k))).symm
    exact tendsto_nhds_unique hgrad_pert_lim hgrad_pert0

/-- For an elastically safeguarded ALM sequence with differentiable `f, g, h`, null tolerance
sequence `ε_k → 0`, and approximate subproblem stationarity of `{x^k}`, every feasible
accumulation point `xBar` is an AKKT point of `alg.prob`. -/
theorem isAKKT_of_isApproxStationary_of_isFeasible (h : alg.IsElasticALM)
    (hf : Differentiable ℝ alg.prob.f) (hg : Differentiable ℝ alg.prob.g)
    (hh : Differentiable ℝ alg.prob.h) {eps : ℕ → ℝ} (heps : Tendsto eps atTop (𝓝 0))
    (hsub : ∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
      (eps k) (alg.x k))
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : MapClusterPt xBar atTop alg.x)
    (hfeas : alg.prob.IsFeasible xBar) :
    alg.prob.IsAKKT xBar := by
  have hxBar' : MapClusterPt xBar (atTop ⊓ 𝓟 Set.univ) alg.x := by simpa using hxBar
  obtain ⟨K, -, hK_inf, hx⟩ := (mapClusterPt_iff_exists_infinite_tendsto Set.infinite_univ).1 hxBar'
  let φ := Nat.nth (· ∈ K)
  have hφ_mono : StrictMono φ := Nat.nth_strictMono hK_inf
  refine ⟨hfeas, fun m ↦ alg.x (φ m), fun m ↦ alg.mu (φ m), fun m ↦ alg.lam (φ m), ?_, ?_, ?_,
      fun i ↦ ?_⟩
  · intro m i
    exact alg.mu_nonneg (h.upsilon_pos (φ m)) i
  · exact (tendsto_atTop_principal_iff_nth hK_inf).2 hx
  · have hgrad0 : Tendsto (fun k ↦ gradient (fun y ↦ alg.prob.lagrangian y (alg.mu k) (alg.lam k))
        (alg.x k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds heps
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      rw [alg.gradient_lagrangian_eq_gradient_augLag (h.upsilon_pos k) (hf (alg.x k))
        (hg (alg.x k)) (hh (alg.x k))]
      exact hsub k
    exact hgrad0.comp hφ_mono.tendsto_atTop
  · have hgi_K : Tendsto (fun k ↦ alg.prob.g (alg.x k) i) (atTop ⊓ 𝓟 K) (𝓝 (alg.prob.g xBar i)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp
        (hg.continuous.continuousAt.tendsto.comp hx))
    have hgi_sub : Tendsto (fun m ↦ alg.prob.g (alg.x (φ m)) i) atTop (𝓝 (alg.prob.g xBar i)) :=
      (tendsto_atTop_principal_iff_nth hK_inf).2 hgi_K
    rcases (hfeas.1 i).eq_or_lt with hgi_eq | hgi_lt
    · rw [hgi_eq] at hgi_sub
      have hmax0 : Tendsto (fun m ↦ max (alg.prob.g (alg.x (φ m)) i) (0 : ℝ)) atTop (𝓝 0) := by
        simpa using hgi_sub.max (tendsto_const_nhds (x := (0 : ℝ)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hgi_sub hmax0 (fun m ↦ le_max_left _ _)
        (fun m ↦ ?_)
      exact max_le_max_left _ (neg_nonpos.2 (alg.mu_nonneg (h.upsilon_pos (φ m)) i))
    · have hmu_K := h.eventually_mu_eq_zero_of_lt_zero hg.continuous hx hgi_lt
      have hmu_sub : ∀ᶠ m in atTop, alg.mu (φ m) i = 0 := by
        have h1 : Tendsto φ atTop (atTop ⊓ 𝓟 K) :=
          tendsto_inf.2 ⟨hφ_mono.tendsto_atTop,
            tendsto_principal.2 (Eventually.of_forall fun m ↦ Nat.nth_mem_of_infinite hK_inf m)⟩
        exact h1.eventually hmu_K
      have hneg_sub : ∀ᶠ m in atTop, alg.prob.g (alg.x (φ m)) i < 0 :=
        hgi_sub.eventually (Iio_mem_nhds hgi_lt)
      have hev0 : ∀ᶠ m in atTop, max (alg.prob.g (alg.x (φ m)) i) (-alg.mu (φ m) i) = 0 := by
        filter_upwards [hmu_sub, hneg_sub] with m hm hg_lt
        rw [hm, neg_zero, max_eq_right hg_lt.le]
      exact tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm)

end ApproxStat
end IsElasticALM
end ElasticALM

end Papers.arxiv_2607_02697
