module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipei Chen, Wenye Li, Yule Sun, Ke Wei,
   "Fast Regularized Policy Mirror Descent with One-Step TD Updates", arXiv:2609.39837 (v1),
   https://arxiv.org/abs/2609.39837. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39837.ExactTDPMDBasic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Exact Diagonal TD–PMD: Resolvent Distributions, Density Ratios, and Weighted Potential

Formalization of the resolvent auxiliary distribution `\nu_{\mu,\xi}^*`, effective discount
`\gamma_{\mu,\xi}`, density-ratio infinity norm, weighted Lyapunov potential, contraction
factor, and iterated convergence constant from Section 3 and Appendix A of
Qipei Chen, Wenye Li, Yule Sun, and Ke Wei,
*Fast Regularized Policy Mirror Descent with One-Step TD Updates* (`arXiv:2609.39837v1`).

## Main declarations

- Resolvent & comparison: `resolventVisitationVec`, `resolventVisitation`,
  `resolventEffectiveDiscount`, `resolvent_transition_eq`, `resolvent_weight_comparison`,
  `resolventVisitation_stationary_eq`, `resolventEffectiveDiscount_stationary_eq`.
- Density ratio: `densityRatioInfNorm`, `densityRatioInfNorm_resolventVisitation_le`,
  `midpoint_mem_Ioo`, `resolventEffectiveDiscount_midpoint_le`,
  `densityRatioInfNorm_resolventVisitation_midpoint_le`.
- Potential & contraction: `diagCriticTerm`, `diagPotential`, `diagWeightVar`, `diagContraction`,
  `diagContraction_resolventEffectiveDiscount_le`, `diagContraction_midpoint_le`,
  `diagIteratedConst`, `diagIteratedConst_succ`, `diagIteratedConst_const_one`.

## Source correspondence

Corresponds to `exact-TD-PMD.tex` and `appendix.tex`:
, ,
, ,
, and .

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_39837

open Filter Finset Optimization ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Resolvent Auxiliary Distribution and Effective Discount -/

section ResolventDistribution
variable {S A : Type*} [Fintype S] [Fintype A]

/-- Resolvent auxiliary visitation vector
$\nu_{\mu,\xi}^* := (1 - \gamma/\xi) \sum_{t=0}^\infty (\gamma/\xi)^t \mu^\top (P_S^\pi)^t$. -/
def resolventVisitationVec (P : S → A → PMF S) (π : S → PMF A) (μ : PMF S)
    {γ ξ : ℝ} (hγ₀ : 0 ≤ γ) (hξ : ξ ∈ Set.Ioo γ 1) : S → ℝ :=
  discountedVisitation P (div_nonneg hγ₀ (hγ₀.trans hξ.1.le))
    ((div_lt_one (hγ₀.trans_lt hξ.1)).mpr hξ.1) μ π

lemma resolventVisitationVec_def (P : S → A → PMF S) (π : S → PMF A) (μ : PMF S)
    {γ ξ : ℝ} (hγ₀ : 0 ≤ γ) (hξ : ξ ∈ Set.Ioo γ 1) :
    resolventVisitationVec P π μ hγ₀ hξ =
      discountedVisitation P (div_nonneg hγ₀ (hγ₀.trans hξ.1.le))
        ((div_lt_one (hγ₀.trans_lt hξ.1)).mpr hξ.1) μ π := by unfold resolventVisitationVec; rfl

theorem resolventVisitationVec_eq_tsum [DecidableEq S] (P : S → A → PMF S) (π : S → PMF A)
    (μ : PMF S) {γ ξ : ℝ} (hγ₀ : 0 ≤ γ) (hξ : ξ ∈ Set.Ioo γ 1) (s : S) :
    resolventVisitationVec P π μ hγ₀ hξ s = (1 - γ / ξ) *
      ∑' t : ℕ, (γ / ξ) ^ t * (μ.toProbDist ᵥ* stateTransitionMatrix P π ^ t) s := by
  rw [resolventVisitationVec_def]; exact discountedVisitation_eq_tsum P _ _ μ π s

theorem isProbDist_resolventVisitationVec (P : S → A → PMF S) (π : S → PMF A) (μ : PMF S)
    {γ ξ : ℝ} (hγ₀ : 0 ≤ γ) (hξ : ξ ∈ Set.Ioo γ 1) :
    IsProbDist (resolventVisitationVec P π μ hγ₀ hξ) := by
  rw [resolventVisitationVec_def]; exact isProbDist_discountedVisitation P _ _ μ π

/-- Resolvent auxiliary distribution $\nu_{\mu,\xi}^* \in \Delta(\mathcal{S})$. -/
def resolventVisitation (P : S → A → PMF S) (π : S → PMF A) (μ : PMF S)
    {γ ξ : ℝ} (hγ₀ : 0 ≤ γ) (hξ : ξ ∈ Set.Ioo γ 1) : PMF S :=
  (isProbDist_resolventVisitationVec P π μ hγ₀ hξ).toPMF

lemma resolventVisitation_def (P : S → A → PMF S) (π : S → PMF A) (μ : PMF S)
    {γ ξ : ℝ} (hγ₀ : 0 ≤ γ) (hξ : ξ ∈ Set.Ioo γ 1) : resolventVisitation P π μ hγ₀ hξ =
      (isProbDist_resolventVisitationVec P π μ hγ₀ hξ).toPMF := by
  unfold resolventVisitation; rfl

@[simp, grind =] lemma toProbDist_resolventVisitation (P : S → A → PMF S) (π : S → PMF A)
    (μ : PMF S) {γ ξ : ℝ} (hγ₀ : 0 ≤ γ) (hξ : ξ ∈ Set.Ioo γ 1) :
    (resolventVisitation P π μ hγ₀ hξ).toProbDist = resolventVisitationVec P π μ hγ₀ hξ := by
  rw [resolventVisitation_def, IsProbDist.toProbDist_toPMF]

@[simp] lemma resolventVisitation_toReal_apply (P : S → A → PMF S) (π : S → PMF A)
    (μ : PMF S) {γ ξ : ℝ} (hγ₀ : 0 ≤ γ) (hξ : ξ ∈ Set.Ioo γ 1) (s : S) :
    (resolventVisitation P π μ hγ₀ hξ s).toReal = resolventVisitationVec P π μ hγ₀ hξ s := by
  rw [← PMF.toProbDist_apply, toProbDist_resolventVisitation]

theorem resolventVisitation_ge_one_sub_div_mul (P : S → A → PMF S) (π : S → PMF A) (μ : PMF S)
    {γ ξ : ℝ} (hγ₀ : 0 ≤ γ) (hξ : ξ ∈ Set.Ioo γ 1) (s : S) :
    (1 - γ / ξ) * (μ s).toReal ≤ (resolventVisitation P π μ hγ₀ hξ s).toReal := by
  rw [resolventVisitation_toReal_apply, resolventVisitationVec_def]
  exact discountedVisitation_ge_one_sub_mul P _ _ μ π s

theorem resolventVisitation_supp_subset (P : S → A → PMF S) (π : S → PMF A) (μ : PMF S)
    {γ ξ : ℝ} (hγ₀ : 0 ≤ γ) (hξ : ξ ∈ Set.Ioo γ 1) {s : S}
    (hs : (resolventVisitation P π μ hγ₀ hξ s).toReal = 0) : (μ s).toReal = 0 := by
  have h1 := resolventVisitation_ge_one_sub_div_mul P π μ hγ₀ hξ s; rw [hs] at h1
  have hpos : 0 < 1 - γ / ξ := sub_pos.mpr ((div_lt_one (hγ₀.trans_lt hξ.1)).mpr hξ.1)
  exact le_antisymm (nonpos_of_mul_nonpos_right h1 hpos) ENNReal.toReal_nonneg

/-- First identity of :
$\gamma (\nu_{\mu,\xi}^*)^\top P_{\mathcal{S}}^\pi =
\xi (\nu_{\mu,\xi}^*)^\top - (\xi - \gamma)\mu^\top$. -/
theorem resolvent_transition_eq (P : S → A → PMF S) (π : S → PMF A) (μ : PMF S)
    {γ ξ : ℝ} (hγ₀ : 0 ≤ γ) (hξ : ξ ∈ Set.Ioo γ 1) (s : S) :
    γ * ((resolventVisitation P π μ hγ₀ hξ).toProbDist ᵥ* stateTransitionMatrix P π) s =
      ξ * (resolventVisitation P π μ hγ₀ hξ s).toReal - (ξ - γ) * (μ s).toReal := by
  have hξ_pos : 0 < ξ := hγ₀.trans_lt hξ.1
  have hmul := congrArg (ξ * ·) (discountedVisitation_flow_eq P
    (div_nonneg hγ₀ hξ_pos.le) ((div_lt_one hξ_pos).mpr hξ.1) μ π s)
  simp_rw [show ∀ u, discountedVisitation P (div_nonneg hγ₀ hξ_pos.le)
      ((div_lt_one hξ_pos).mpr hξ.1) μ π u = (resolventVisitation P π μ hγ₀ hξ u).toReal by
    intro u; rw [resolventVisitation_toReal_apply, resolventVisitationVec_def]] at hmul
  have hrhs : ξ * ((1 - γ / ξ) * (μ s).toReal) = (ξ - γ) * (μ s).toReal := by
    field_simp [hξ_pos.ne']
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hξ_pos.ne', hrhs] at hmul
  rw [vecMul_stateTransitionMatrix]; simp only [PMF.toProbDist_apply]
  have hsum : ∑ u : S, (resolventVisitation P π μ hγ₀ hξ u).toReal * ∑ a : A,
        (π u a).toReal * (P u a s).toReal = ∑ u : S, ∑ a : A,
      (resolventVisitation P π μ hγ₀ hξ u).toReal * (π u a).toReal * (P u a s).toReal := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; linarith

/-- Stationary invariance: when $\mu$ is stationary for $P_{\mathcal{S}}^\pi$,
$\nu_{\mu,\xi}^* = \mu$. -/
theorem resolventVisitation_stationary_eq (P : S → A → PMF S) (π : S → PMF A) {ν : PMF S}
    (hν : IsStationaryMeasure (stateTransitionMatrix P π) ν.toProbDist)
    {γ ξ : ℝ} (hγ₀ : 0 ≤ γ) (hξ : ξ ∈ Set.Ioo γ 1) :
    resolventVisitation P π ν hγ₀ hξ = ν := by
  ext s; refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ s) (PMF.apply_ne_top _ s)).mp ?_
  rw [resolventVisitation_toReal_apply, resolventVisitationVec_def,
    discountedVisitation_stationary_eq P _ _ π hν, PMF.toProbDist_apply]

/-- Effective resolvent discount factor
$\gamma_{\mu,\xi} := \xi - (\xi - \gamma) \min_{s : \nu_{\mu,\xi}^*(s) > 0}
\frac{\mu(s)}{\nu_{\mu,\xi}^*(s)}$. -/
def resolventEffectiveDiscount (P : S → A → PMF S) (π : S → PMF A) (μ : PMF S)
    {γ ξ : ℝ} (hγ₀ : 0 ≤ γ) (hξ : ξ ∈ Set.Ioo γ 1) : ℝ := by
  classical
  let ν := resolventVisitation P π μ hγ₀ hξ
  let supp := Finset.univ.filter fun s : S ↦ 0 < (ν s).toReal
  have hne : supp.Nonempty := let ⟨s, hs⟩ := ν.isProbDist_toProbDist.exists_pos
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  exact ξ - (ξ - γ) * supp.inf' hne fun s ↦ (μ s).toReal / (ν s).toReal

private lemma resolventMinRatio_mem_Icc (P : S → A → PMF S) (π : S → PMF A) (μ : PMF S)
    {γ ξ : ℝ} (hγ₀ : 0 ≤ γ) (hξ : ξ ∈ Set.Ioo γ 1) :
    ∃ m : ℝ, 0 ≤ m ∧ m ≤ 1 ∧ resolventEffectiveDiscount P π μ hγ₀ hξ = ξ - (ξ - γ) * m ∧
      (∀ s : S, 0 < (resolventVisitation P π μ hγ₀ hξ s).toReal →
        m ≤ (μ s).toReal / (resolventVisitation P π μ hγ₀ hξ s).toReal) ∧
      ∃ s₀ : S, 0 < (resolventVisitation P π μ hγ₀ hξ s₀).toReal ∧
        m = (μ s₀).toReal / (resolventVisitation P π μ hγ₀ hξ s₀).toReal := by
  classical
  let ν := resolventVisitation P π μ hγ₀ hξ
  let supp := Finset.univ.filter fun s : S ↦ 0 < (ν s).toReal
  have hne : supp.Nonempty := let ⟨s, hs⟩ := ν.isProbDist_toProbDist.exists_pos
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  let m := supp.inf' hne fun s ↦ (μ s).toReal / (ν s).toReal
  obtain ⟨s₀, hs₀, hs₀_eq⟩ := Finset.exists_mem_eq_inf' hne fun s ↦ (μ s).toReal / (ν s).toReal
  have hs₀_pos : 0 < (ν s₀).toReal := (Finset.mem_filter.mp hs₀).2
  have hm_le s (hs : 0 < (ν s).toReal) : m ≤ (μ s).toReal / (ν s).toReal :=
    Finset.inf'_le (fun u ↦ (μ u).toReal / (ν u).toReal)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)
  have hnot s (hs : s ∉ supp) : (ν s).toReal = 0 := by
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hs
    exact le_antisymm hs ENNReal.toReal_nonneg
  have hsum_supp : ∑ s ∈ supp, (ν s).toReal = 1 :=
    PMF.sum_toReal_eq_one ν ▸ Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ hnot s hs
  have hsum_μ : ∑ s ∈ supp, (μ s).toReal = 1 := PMF.sum_toReal_eq_one μ ▸
    Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦
      resolventVisitation_supp_subset P π μ hγ₀ hξ (hnot s hs)
  have hm_le_one : m ≤ 1 := by
    have h1 : m * ∑ s ∈ supp, (ν s).toReal ≤
        ∑ s ∈ supp, (ν s).toReal * ((μ s).toReal / (ν s).toReal) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
      have hpos : 0 < (ν s).toReal := (Finset.mem_filter.mp hs).2
      rw [mul_comm m]; exact mul_le_mul_of_nonneg_left (hm_le s hpos) hpos.le
    rw [hsum_supp, mul_one, Finset.sum_congr rfl fun s hs ↦
      mul_div_cancel₀ _ (Finset.mem_filter.mp hs).2.ne', hsum_μ] at h1; exact h1
  exact ⟨m, by dsimp only [m]; rw [hs₀_eq]; exact div_nonneg ENNReal.toReal_nonneg hs₀_pos.le,
    hm_le_one, rfl, hm_le, s₀, hs₀_pos, hs₀_eq⟩

/-- Bounds $\gamma_{\mu,\xi} \in [\gamma, \xi]$. -/
theorem resolventEffectiveDiscount_mem_Icc (P : S → A → PMF S) (π : S → PMF A) (μ : PMF S)
    {γ ξ : ℝ} (hγ₀ : 0 ≤ γ) (hξ : ξ ∈ Set.Ioo γ 1) :
    resolventEffectiveDiscount P π μ hγ₀ hξ ∈ Set.Icc γ ξ := by
  obtain ⟨m, hm_nn, hm_le_one, hdef, _, _⟩ := resolventMinRatio_mem_Icc P π μ hγ₀ hξ
  rw [hdef]; have hsub : 0 < ξ - γ := sub_pos.mpr hξ.1; exact ⟨by nlinarith, by nlinarith⟩

/-- Second inequality of :
$(\xi - \gamma_{\mu,\xi}) \nu_{\mu,\xi}^*(s) \le (\xi - \gamma)\mu(s)$. -/
theorem resolvent_weight_comparison (P : S → A → PMF S) (π : S → PMF A) (μ : PMF S)
    {γ ξ : ℝ} (hγ₀ : 0 ≤ γ) (hξ : ξ ∈ Set.Ioo γ 1) (s : S) :
    (ξ - resolventEffectiveDiscount P π μ hγ₀ hξ) *
        (resolventVisitation P π μ hγ₀ hξ s).toReal ≤ (ξ - γ) * (μ s).toReal := by
  obtain ⟨m, _, _, hdef, hm_le, _⟩ := resolventMinRatio_mem_Icc P π μ hγ₀ hξ
  rw [hdef, show ξ - (ξ - (ξ - γ) * m) = (ξ - γ) * m by ring]
  by_cases hs : 0 < (resolventVisitation P π μ hγ₀ hξ s).toReal
  · have h := mul_le_mul_of_nonneg_right (hm_le s hs) hs.le; rw [div_mul_cancel₀ _ hs.ne'] at h
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (sub_pos.mpr hξ.1).le
  · rw [le_antisymm (not_lt.mp hs) ENNReal.toReal_nonneg, mul_zero]
    exact mul_nonneg (sub_pos.mpr hξ.1).le ENNReal.toReal_nonneg

/-- Stationary effective discount: when $\mu$ is stationary for $P_{\mathcal{S}}^\pi$,
$\gamma_{\mu,\xi} = \gamma$. -/
theorem resolventEffectiveDiscount_stationary_eq (P : S → A → PMF S) (π : S → PMF A) {ν : PMF S}
    (hν : IsStationaryMeasure (stateTransitionMatrix P π) ν.toProbDist)
    {γ ξ : ℝ} (hγ₀ : 0 ≤ γ) (hξ : ξ ∈ Set.Ioo γ 1) :
    resolventEffectiveDiscount P π ν hγ₀ hξ = γ := by
  obtain ⟨m, _, _, hdef, _, s₀, hs₀, hs₀_eq⟩ := resolventMinRatio_mem_Icc P π ν hγ₀ hξ
  have hstat := resolventVisitation_stationary_eq P π hν hγ₀ hξ
  have hpos : 0 < (ν s₀).toReal := by simpa [hstat] using hs₀
  rw [hdef, show m = 1 by rw [hs₀_eq, hstat, div_self hpos.ne']]; ring

end ResolventDistribution

/-! ### 2. Density-Ratio Infinity Norm -/

section DensityRatio
variable {X : Type*} [Fintype X]

/-- Density-ratio infinity norm $\|\zeta / \nu\|_\infty := \max_{x \in \mathrm{supp}(\nu)}
\zeta(x) / \nu(x)$. -/
def densityRatioInfNorm (ζ ν : PMF X) : ℝ := by
  classical
  let supp := Finset.univ.filter fun x : X ↦ 0 < (ν x).toReal
  have hne : supp.Nonempty := let ⟨x, hx⟩ := ν.isProbDist_toProbDist.exists_pos
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  exact supp.sup' hne fun x ↦ (ζ x).toReal / (ν x).toReal

private lemma densityRatioInfNorm_spec (ζ ν : PMF X) :
    0 ≤ densityRatioInfNorm ζ ν ∧
      (∀ x : X, 0 < (ν x).toReal → (ζ x).toReal / (ν x).toReal ≤ densityRatioInfNorm ζ ν) ∧
      ∃ x : X, 0 < (ν x).toReal ∧ densityRatioInfNorm ζ ν = (ζ x).toReal / (ν x).toReal := by
  classical
  let supp := Finset.univ.filter fun x : X ↦ 0 < (ν x).toReal
  have hne : supp.Nonempty := let ⟨x, hx⟩ := ν.isProbDist_toProbDist.exists_pos
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hne fun x ↦ (ζ x).toReal / (ν x).toReal
  have hx₀_pos : 0 < (ν x₀).toReal := (Finset.mem_filter.mp hx₀).2
  exact ⟨show 0 ≤ supp.sup' hne _ from hx₀_eq ▸ div_nonneg ENNReal.toReal_nonneg hx₀_pos.le,
    fun x hx ↦ Finset.le_sup' (fun u ↦ (ζ u).toReal / (ν u).toReal)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩), x₀, hx₀_pos, hx₀_eq⟩

theorem densityRatioInfNorm_nonneg (ζ ν : PMF X) : 0 ≤ densityRatioInfNorm ζ ν :=
  (densityRatioInfNorm_spec ζ ν).1

theorem toReal_le_densityRatioInfNorm_mul {ζ ν : PMF X}
    (hsupp : ∀ x : X, (ν x).toReal = 0 → (ζ x).toReal = 0) (x : X) :
    (ζ x).toReal ≤ densityRatioInfNorm ζ ν * (ν x).toReal := by
  by_cases hx : 0 < (ν x).toReal
  · exact (div_le_iff₀ hx).mp ((densityRatioInfNorm_spec ζ ν).2.1 x hx)
  · have h0 : (ν x).toReal = 0 := le_antisymm (not_lt.mp hx) ENNReal.toReal_nonneg
    rw [h0, mul_zero, hsupp x h0]

theorem sum_toReal_mul_le_densityRatioInfNorm_mul_sum {ζ ν : PMF X}
    (hsupp : ∀ x : X, (ν x).toReal = 0 → (ζ x).toReal = 0) {f : X → ℝ} (hf : ∀ x : X, 0 ≤ f x) :
    ∑ x : X, (ζ x).toReal * f x ≤ densityRatioInfNorm ζ ν * ∑ x : X, (ν x).toReal * f x := by
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (toReal_le_densityRatioInfNorm_mul hsupp x) (hf x)

@[simp] theorem densityRatioInfNorm_self (ν : PMF X) : densityRatioInfNorm ν ν = 1 := by
  obtain ⟨_, _, x₀, hx₀, heq⟩ := densityRatioInfNorm_spec ν ν; rw [heq, div_self hx₀.ne']

theorem densityRatioInfNorm_le_of_le {ζ ν : PMF X} {C : ℝ}
    (hle : ∀ x : X, 0 < (ν x).toReal → (ζ x).toReal / (ν x).toReal ≤ C) :
    densityRatioInfNorm ζ ν ≤ C := by
  obtain ⟨_, _, x₀, hx₀, heq⟩ := densityRatioInfNorm_spec ζ ν; rw [heq]; exact hle x₀ hx₀

/-- Universal density-ratio bound :
$\|\mu / \nu_{\mu,\xi}^*\|_\infty \le \frac{\xi}{\xi - \gamma}$. -/
theorem densityRatioInfNorm_resolventVisitation_le {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (π : S → PMF A) (μ : PMF S) {γ ξ : ℝ} (hγ₀ : 0 ≤ γ)
    (hξ : ξ ∈ Set.Ioo γ 1) :
    densityRatioInfNorm μ (resolventVisitation P π μ hγ₀ hξ) ≤ ξ / (ξ - γ) := by
  have hξ_pos : 0 < ξ := hγ₀.trans_lt hξ.1; have hsub : 0 < ξ - γ := sub_pos.mpr hξ.1
  refine densityRatioInfNorm_le_of_le fun s hs ↦ (div_le_div_iff₀ hs hsub).mpr ?_
  have hge := resolventVisitation_ge_one_sub_div_mul P π μ hγ₀ hξ s
  rw [show 1 - γ / ξ = (ξ - γ) / ξ by field_simp [hξ_pos.ne']] at hge
  have h2 := mul_le_mul_of_nonneg_left hge hξ_pos.le
  have h3 : ξ * ((ξ - γ) / ξ * (μ s).toReal) = (ξ - γ) * (μ s).toReal := by field_simp [hξ_pos.ne']
  linarith [mul_comm ξ (resolventVisitation P π μ hγ₀ hξ s).toReal]

lemma midpoint_mem_Ioo {γ : ℝ} (hγ₁ : γ < 1) : (1 + γ) / 2 ∈ Set.Ioo γ 1 :=
  ⟨by linarith, by linarith⟩

theorem resolventEffectiveDiscount_midpoint_le {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (π : S → PMF A) (μ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    resolventEffectiveDiscount P π μ hγ₀ (midpoint_mem_Ioo hγ₁) ≤ (1 + γ) / 2 :=
  (resolventEffectiveDiscount_mem_Icc P π μ hγ₀ (midpoint_mem_Ioo hγ₁)).2

theorem densityRatioInfNorm_resolventVisitation_midpoint_le {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (π : S → PMF A) (μ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    densityRatioInfNorm μ (resolventVisitation P π μ hγ₀ (midpoint_mem_Ioo hγ₁)) ≤
      (1 + γ) / (1 - γ) := by
  have h1 := densityRatioInfNorm_resolventVisitation_le P π μ hγ₀ (midpoint_mem_Ioo hγ₁)
  rw [show (1 + γ) / 2 - γ = (1 - γ) / 2 by ring] at h1
  linarith [show (1 + γ) / 2 / ((1 - γ) / 2) = (1 + γ) / (1 - γ) by
    field_simp [sub_ne_zero.mpr hγ₁.ne']]

end DensityRatio

/-! ### 3. Weighted Potential, Contraction Factor, and Iterated Constants -/

section PotentialDefs
variable {S A : Type*} [Fintype S] [Fintype A]

/-- Weighted critic error term
$\mathcal{B}_k := \sum_{s,a} \frac{\nu(s)\pi^*(a\mid s)}{w(s,a)}
(Q^*(s,a) - Q_k(s,a) + \delta_k)$. -/
def diagCriticTerm (w : S × A → ℝ) (ν : PMF S) (πStar : S → PMF A)
    (QStar Q : S × A → ℝ) (δ : ℝ) : ℝ :=
  ∑ s : S, ∑ a : A, (ν s).toReal * (πStar s a).toReal / w (s, a) * (QStar (s, a) - Q (s, a) + δ)

lemma diagCriticTerm_def (w : S × A → ℝ) (ν : PMF S) (πStar : S → PMF A)
    (QStar Q : S × A → ℝ) (δ : ℝ) : diagCriticTerm w ν πStar QStar Q δ = ∑ s : S, ∑ a : A,
      (ν s).toReal * (πStar s a).toReal / w (s, a) * (QStar (s, a) - Q (s, a) + δ) := by
  unfold diagCriticTerm; rfl

@[simp, grind =] lemma diagCriticTerm_apply (w : S × A → ℝ) (ν : PMF S) (πStar : S → PMF A)
    (QStar Q : S × A → ℝ) (δ : ℝ) : diagCriticTerm w ν πStar QStar Q δ = ∑ s : S, ∑ a : A,
      (ν s).toReal * (πStar s a).toReal / w (s, a) * (QStar (s, a) - Q (s, a) + δ) := by
  unfold diagCriticTerm; rfl

lemma diagCriticTerm_nonneg {w : S × A → ℝ} (hw : IsDiagWeight w) (ν : PMF S)
    (πStar : S → PMF A) {QStar Q : S × A → ℝ} {δ : ℝ} (hle : ∀ sa, Q sa - δ ≤ QStar sa) :
    0 ≤ diagCriticTerm w ν πStar QStar Q δ := by
  rw [diagCriticTerm_def]; exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦
    mul_nonneg (div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (hw.pos (s, a)).le) (by linarith [hle (s, a)])

lemma diagCriticTerm_const_one (ν : PMF S) (πStar : S → PMF A)
    (QStar Q : S × A → ℝ) (δ : ℝ) : diagCriticTerm (fun _ ↦ (1 : ℝ)) ν πStar QStar Q δ =
      ∑ s : S, ∑ a : A, (ν s).toReal * (πStar s a).toReal * (QStar (s, a) - Q (s, a) + δ) := by
  simp

/-- Weighted Lyapunov potential $\mathcal{L}_k$. -/
def diagPotential (h : (A → ℝ) → EReal) (τ η γEff : ℝ) (w : S × A → ℝ) (ν : PMF S)
    (πStar π : S → PMF A) (QStar Q : S × A → ℝ) (δ : ℝ) : ℝ :=
  diagCriticTerm w ν πStar QStar Q δ +
    max (γEff * (η⁻¹ + τ)) η⁻¹ * bregmanDistDiv h π πStar ν

lemma diagPotential_def (h : (A → ℝ) → EReal) (τ η γEff : ℝ) (w : S × A → ℝ) (ν : PMF S)
    (πStar π : S → PMF A) (QStar Q : S × A → ℝ) (δ : ℝ) :
    diagPotential h τ η γEff w ν πStar π QStar Q δ = diagCriticTerm w ν πStar QStar Q δ +
      max (γEff * (η⁻¹ + τ)) η⁻¹ * bregmanDistDiv h π πStar ν := by
  unfold diagPotential; rfl

@[simp, grind =] lemma diagPotential_apply (h : (A → ℝ) → EReal) (τ η γEff : ℝ)
    (w : S × A → ℝ) (ν : PMF S) (πStar π : S → PMF A) (QStar Q : S × A → ℝ) (δ : ℝ) :
    diagPotential h τ η γEff w ν πStar π QStar Q δ = diagCriticTerm w ν πStar QStar Q δ +
      max (γEff * (η⁻¹ + τ)) η⁻¹ * bregmanDistDiv h π πStar ν := by
  unfold diagPotential; rfl

lemma diagPotential_nonneg {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ η : ℝ} (γEff : ℝ)
    (hη : 0 < η) {w : S × A → ℝ} (hw : IsDiagWeight w) (ν : PMF S) (πStar : S → PMF A)
    {π : S → PMF A} (hπ : IsPolicyInteriorDom h π) {QStar Q : S × A → ℝ} {δ : ℝ}
    (hle : ∀ sa, Q sa - δ ≤ QStar sa) : 0 ≤ diagPotential h τ η γEff w ν πStar π QStar Q δ := by
  rw [diagPotential_def]; exact add_nonneg (diagCriticTerm_nonneg hw ν πStar hle) (mul_nonneg
    ((inv_pos.mpr hη).le.trans (le_max_right _ _)) (bregmanDistDiv_nonneg hh hπ πStar ν))

section WithNonempty
variable [Nonempty S] [Nonempty A]

/-- Coordinate-weight variation coefficient
$1 - \underline{w} \sum_{s,a} \frac{\nu(s)\pi^*(a\mid s)}{w(s,a)}$. -/
def diagWeightVar (w : S × A → ℝ) (ν : PMF S) (πStar : S → PMF A) : ℝ :=
  1 - diagWeightMin w * ∑ s : S, ∑ a : A, (ν s).toReal * (πStar s a).toReal / w (s, a)

lemma diagWeightVar_def (w : S × A → ℝ) (ν : PMF S) (πStar : S → PMF A) :
    diagWeightVar w ν πStar = 1 - diagWeightMin w *
      ∑ s : S, ∑ a : A, (ν s).toReal * (πStar s a).toReal / w (s, a) := by
  unfold diagWeightVar; rfl

theorem diagWeightVar_eq_sum (w : S × A → ℝ) (ν : PMF S) (πStar : S → PMF A) :
    diagWeightVar w ν πStar = ∑ s : S, ∑ a : A,
      (ν s).toReal * (πStar s a).toReal * (1 - diagWeightMin w / w (s, a)) := by
  have hprob : ∑ s : S, ∑ a : A, (ν s).toReal * (πStar s a).toReal = 1 := by
    simp only [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  rw [diagWeightVar_def]; conv_lhs => rw [← hprob, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by ring

lemma diagWeightVar_nonneg {w : S × A → ℝ} (hw : IsDiagWeight w) (ν : PMF S)
    (πStar : S → PMF A) : 0 ≤ diagWeightVar w ν πStar := by
  rw [diagWeightVar_eq_sum]
  exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (sub_nonneg.mpr ((div_le_one (hw.pos (s, a))).mpr (diagWeightMin_le w (s, a))))

@[simp] lemma diagWeightVar_const_one (ν : PMF S) (πStar : S → PMF A) :
    diagWeightVar (fun _ ↦ (1 : ℝ)) ν πStar = 0 := by simp [diagWeightVar_eq_sum]

/-- Contraction factor $\rho := 1 - \underline{w} \min\{1 - \gamma_{\mathrm{eff}},
\frac{\eta\tau}{1 + \eta\tau}\}$. -/
def diagContraction (w : S × A → ℝ) (γEff τ η : ℝ) : ℝ :=
  1 - diagWeightMin w * min (1 - γEff) (η * τ / (1 + η * τ))

lemma diagContraction_def (w : S × A → ℝ) (γEff τ η : ℝ) : diagContraction w γEff τ η =
    1 - diagWeightMin w * min (1 - γEff) (η * τ / (1 + η * τ)) := by unfold diagContraction; rfl

lemma diagContraction_eq_one_sub_mul_one_sub_max (w : S × A → ℝ) (γEff : ℝ)
    {τ η : ℝ} (hτ : 0 ≤ τ) (hη : 0 < η) :
    diagContraction w γEff τ η = 1 - diagWeightMin w * (1 - max γEff (1 + η * τ)⁻¹) := by
  have hden : 0 < 1 + η * τ := by positivity
  rw [diagContraction_def, ← show 1 - (1 + η * τ)⁻¹ = η * τ / (1 + η * τ) by
    field_simp [hden.ne']; ring]
  rcases le_total γEff (1 + η * τ)⁻¹ with h | h
  · rw [max_eq_right h, min_eq_right (sub_le_sub_left h 1)]
  · rw [max_eq_left h, min_eq_left (sub_le_sub_left h 1)]

lemma diagContraction_nonneg {w : S × A → ℝ} (hw : IsDiagWeight w) {γEff τ η : ℝ}
    (hτ : 0 ≤ τ) (hη : 0 < η) : 0 ≤ diagContraction w γEff τ η := by
  rw [diagContraction_eq_one_sub_mul_one_sub_max w γEff hτ hη]
  have hmax : 0 < max γEff (1 + η * τ)⁻¹ :=
    lt_of_lt_of_le (inv_pos.mpr (by positivity)) (le_max_right _ _)
  nlinarith [hw.diagWeightMin_pos, hw.diagWeightMin_le_one]

lemma diagContraction_le_one {w : S × A → ℝ} (hw : IsDiagWeight w) {γEff τ η : ℝ}
    (hγ : γEff ≤ 1) (hτ : 0 ≤ τ) (hη : 0 < η) : diagContraction w γEff τ η ≤ 1 := by
  rw [diagContraction_def]
  nlinarith [hw.diagWeightMin_pos,
    le_min (sub_nonneg.mpr hγ) (by positivity : 0 ≤ η * τ / (1 + η * τ))]

lemma diagContraction_lt_one {w : S × A → ℝ} (hw : IsDiagWeight w) {γEff τ η : ℝ}
    (hγ : γEff < 1) (hτ : 0 < τ) (hη : 0 < η) : diagContraction w γEff τ η < 1 := by
  rw [diagContraction_def]; have hden : 0 < 1 + η * τ := by positivity
  nlinarith [hw.diagWeightMin_pos, lt_min (sub_pos.mpr hγ) (div_pos (mul_pos hη hτ) hden)]

lemma inv_one_add_mul_le_diagContraction {w : S × A → ℝ} (hw : IsDiagWeight w)
    {γEff τ η : ℝ} (hγ : γEff ≤ 1) (hτ : 0 ≤ τ) (hη : 0 < η) :
    (1 + η * τ)⁻¹ ≤ diagContraction w γEff τ η := by
  rw [diagContraction_eq_one_sub_mul_one_sub_max w γEff hτ hη]
  have hmax : max γEff (1 + η * τ)⁻¹ ≤ 1 :=
    max_le hγ (inv_le_one_of_one_le₀ (by linarith [mul_nonneg hη.le hτ]))
  exact (le_max_right _ _).trans (by nlinarith [hw.diagWeightMin_le_one])

lemma one_sub_diagWeightMin_mul_le_diagContraction {w : S × A → ℝ} (hw : IsDiagWeight w)
    {γ γEff τ η : ℝ} (hγ : γ ≤ γEff) :
    1 - diagWeightMin w * (1 - γ) ≤ diagContraction w γEff τ η := by
  rw [diagContraction_def]
  nlinarith [hw.diagWeightMin_pos,
    (min_le_left (1 - γEff) (η * τ / (1 + η * τ))).trans (by linarith : 1 - γEff ≤ 1 - γ)]

@[simp] lemma diagContraction_const_one (γEff : ℝ) {τ η : ℝ} (hτ : 0 ≤ τ) (hη : 0 < η) :
    diagContraction (fun _ : S × A ↦ (1 : ℝ)) γEff τ η = max γEff (1 + η * τ)⁻¹ := by
  rw [diagContraction_eq_one_sub_mul_one_sub_max _ γEff hτ hη, diagWeightMin_const]; ring

lemma diagContraction_le_of_le {w : S × A → ℝ} (hw : IsDiagWeight w) {γEff ξ : ℝ}
    (hle : γEff ≤ ξ) (τ η : ℝ) : diagContraction w γEff τ η ≤
      1 - diagWeightMin w * min (1 - ξ) (η * τ / (1 + η * τ)) := by
  rw [diagContraction_def]
  nlinarith [hw.diagWeightMin_pos,
    min_le_min_right (η * τ / (1 + η * τ)) (by linarith : 1 - ξ ≤ 1 - γEff)]

theorem diagContraction_resolventEffectiveDiscount_le (P : S → A → PMF S) (π : S → PMF A)
    (μ : PMF S) {γ ξ : ℝ} (hγ₀ : 0 ≤ γ) (hξ : ξ ∈ Set.Ioo γ 1) {w : S × A → ℝ}
    (hw : IsDiagWeight w) (τ η : ℝ) :
    diagContraction w (resolventEffectiveDiscount P π μ hγ₀ hξ) τ η ≤
      1 - diagWeightMin w * min (1 - ξ) (η * τ / (1 + η * τ)) :=
  diagContraction_le_of_le hw (resolventEffectiveDiscount_mem_Icc P π μ hγ₀ hξ).2 τ η

theorem diagContraction_midpoint_le (P : S → A → PMF S) (π : S → PMF A) (μ : PMF S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {w : S × A → ℝ} (hw : IsDiagWeight w) (τ η : ℝ) :
    diagContraction w (resolventEffectiveDiscount P π μ hγ₀ (midpoint_mem_Ioo hγ₁)) τ η ≤
      1 - diagWeightMin w * min ((1 - γ) / 2) (η * τ / (1 + η * τ)) := by
  have h := diagContraction_resolventEffectiveDiscount_le P π μ hγ₀ (midpoint_mem_Ioo hγ₁) hw τ η
  rwa [show 1 - (1 + γ) / 2 = (1 - γ) / 2 by ring] at h

/-- Iterated convergence bound $\mathcal{C}_k$. -/
def diagIteratedConst (P : S → A → PMF S) (r : S → A → ℝ) (h : (A → ℝ) → EReal)
    (τ γ η γEff : ℝ) (w : S × A → ℝ) (ν : PMF S) (πStar : S → PMF A)
    (QStar : S × A → ℝ) (QSeq : ℕ → S × A → ℝ) (πSeq : ℕ → S → PMF A) (k : ℕ) : ℝ :=
  diagContraction w γEff τ η ^ k * diagPotential h τ η γEff w ν πStar (πSeq 0) QStar (QSeq 0)
      (bellmanViolation P r h τ γ w (QSeq 0) (πSeq 0)) +
    (1 - γ) * diagWeightVar w ν πStar * ∑ j ∈ Finset.range k,
      diagContraction w γEff τ η ^ (k - 1 - j) * bellmanViolation P r h τ γ w (QSeq j) (πSeq j)

lemma diagIteratedConst_def (P : S → A → PMF S) (r : S → A → ℝ) (h : (A → ℝ) → EReal)
    (τ γ η γEff : ℝ) (w : S × A → ℝ) (ν : PMF S) (πStar : S → PMF A)
    (QStar : S × A → ℝ) (QSeq : ℕ → S × A → ℝ) (πSeq : ℕ → S → PMF A) (k : ℕ) :
    diagIteratedConst P r h τ γ η γEff w ν πStar QStar QSeq πSeq k =
      diagContraction w γEff τ η ^ k * diagPotential h τ η γEff w ν πStar (πSeq 0) QStar (QSeq 0)
          (bellmanViolation P r h τ γ w (QSeq 0) (πSeq 0)) +
        (1 - γ) * diagWeightVar w ν πStar * ∑ j ∈ Finset.range k,
          diagContraction w γEff τ η ^ (k - 1 - j) *
            bellmanViolation P r h τ γ w (QSeq j) (πSeq j) := by
  unfold diagIteratedConst; rfl

@[simp] lemma diagIteratedConst_zero (P : S → A → PMF S) (r : S → A → ℝ) (h : (A → ℝ) → EReal)
    (τ γ η γEff : ℝ) (w : S × A → ℝ) (ν : PMF S) (πStar : S → PMF A) (QStar : S × A → ℝ)
    (QSeq : ℕ → S × A → ℝ) (πSeq : ℕ → S → PMF A) :
    diagIteratedConst P r h τ γ η γEff w ν πStar QStar QSeq πSeq 0 = diagPotential h τ η γEff w ν
      πStar (πSeq 0) QStar (QSeq 0) (bellmanViolation P r h τ γ w (QSeq 0) (πSeq 0)) := by
  simp [diagIteratedConst_def]

lemma diagIteratedConst_succ (P : S → A → PMF S) (r : S → A → ℝ) (h : (A → ℝ) → EReal)
    (τ γ η γEff : ℝ) (w : S × A → ℝ) (ν : PMF S) (πStar : S → PMF A) (QStar : S × A → ℝ)
    (QSeq : ℕ → S × A → ℝ) (πSeq : ℕ → S → PMF A) (k : ℕ) :
    diagIteratedConst P r h τ γ η γEff w ν πStar QStar QSeq πSeq (k + 1) =
      diagContraction w γEff τ η *
          diagIteratedConst P r h τ γ η γEff w ν πStar QStar QSeq πSeq k +
        (1 - γ) * diagWeightVar w ν πStar * bellmanViolation P r h τ γ w (QSeq k) (πSeq k) := by
  let ρ := diagContraction w γEff τ η
  rw [diagIteratedConst_def, diagIteratedConst_def, Finset.sum_range_succ]
  have hsum : ∑ j ∈ Finset.range k,
        ρ ^ (k + 1 - 1 - j) * bellmanViolation P r h τ γ w (QSeq j) (πSeq j) =
      ρ * ∑ j ∈ Finset.range k,
        ρ ^ (k - 1 - j) * bellmanViolation P r h τ γ w (QSeq j) (πSeq j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have := Finset.mem_range.mp hj; rw [show k + 1 - 1 - j = k - 1 - j + 1 by omega, pow_succ']
    ring
  rw [show k + 1 - 1 - k = 0 by omega, pow_zero, one_mul, hsum, pow_succ']; ring

lemma diagIteratedConst_const_one (P : S → A → PMF S) (r : S → A → ℝ) (h : (A → ℝ) → EReal)
    {τ : ℝ} (hτ : 0 ≤ τ) (γ : ℝ) {η : ℝ} (hη : 0 < η) (γEff : ℝ) (ν : PMF S)
    (πStar : S → PMF A) (QStar : S × A → ℝ) (QSeq : ℕ → S × A → ℝ) (πSeq : ℕ → S → PMF A)
    (k : ℕ) : diagIteratedConst P r h τ γ η γEff (fun _ ↦ (1 : ℝ)) ν πStar QStar QSeq πSeq k =
      max γEff (1 + η * τ)⁻¹ ^ k * diagPotential h τ η γEff (fun _ ↦ (1 : ℝ)) ν πStar (πSeq 0)
        QStar (QSeq 0) (bellmanViolation P r h τ γ (fun _ ↦ (1 : ℝ)) (QSeq 0) (πSeq 0)) := by
  rw [diagIteratedConst_def, diagWeightVar_const_one, diagContraction_const_one _ hτ hη]; ring

end WithNonempty

end PotentialDefs

end Papers.arxiv_2609_39837

end
end
