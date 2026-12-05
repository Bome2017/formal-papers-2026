module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Nicolas Loizou, "Dual-Anchor
   Acceleration Is Near-Optimal for Stochastic Monotone Root-Finding", arXiv:2609.36033,
   https://arxiv.org/abs/2609.36033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36033.OuterConvergence

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Probability.Independence.CondExp

/-!
# Outer Convergence Theorems for Stochastic Dual-OHM

This module proves the terminal replacement bound, centered variance bound, fixed-point covariance
cancellation, and the main outer convergence theorems (`thm_outer_fixed_point`, `thm_fixed_point`,
and `cor_outer_monotone`) for `sDualOHM` from Yoon and Loizou, *Dual-Anchor Acceleration Is
Near-Optimal for Stochastic Monotone Root-Finding* (`arXiv:2609.36033`).

## Main declarations

- `Papers.arxiv_2609_36033.replacement_terminal_bound`: terminal `L²` replacement difference
  bound at index `N - 1`.
- `Papers.arxiv_2609_36033.centered_variance_iterate_le`: `L²` integrability and moment-based
  upper bound on the centered variance of `T k ω (x k ω)`.
- `Papers.arxiv_2609_36033.fixed_point_covariance_bound`: covariance bound between
  `T_det (x (N - 1))` and `T k (x k) - meanMap P T k (x k)` via independent coupling.
- `Papers.arxiv_2609_36033.thm_outer_fixed_point`: outer residual convergence bound under
  `IsGenRandomOperatorCond`.
- `Papers.arxiv_2609_36033.thm_fixed_point`: outer residual convergence bound under
  `IsRandomOperatorCond` (`ρ ≡ 0` specialization).
- `Papers.arxiv_2609_36033.cor_outer_monotone`: outer operator-norm convergence bound for
  monotone Lipschitz operators via resolvent outer iteration.

## Source correspondence

- `eq:app-replacement-bound` (`sections/appendix.tex`): `replacement_terminal_bound`.
- `eq:app-centered-variance` (`sections/appendix.tex`): `centered_variance_iterate_le`.
- `eq:app-fixed-point-covariance` (`sections/appendix.tex`): `fixed_point_covariance_bound`.
- `thm:outer-fixed-point` (`sections/monotone.tex`, `sections/appendix.tex`):
  `thm_outer_fixed_point`.
- `thm:fixed-point` (`sections/cocoercive.tex`, `sections/appendix.tex`): `thm_fixed_point`.
- `cor:outer-monotone` (`sections/monotone.tex`, `sections/appendix.tex`): `cor_outer_monotone`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2609_36033

/-! ### Private `L²` Composition and Measurability Helpers -/

section Helpers

private lemma memLp_comp_lipschitz {α H : Type*} {mα : MeasurableSpace α}
    [NormedAddCommGroup H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {μ : Measure α} [IsFiniteMeasure μ] {T_det : H → H} {xstar : H} {f : α → H}
    (hLip : LipschitzWith 1 T_det) (hfix : T_det xstar = xstar)
    (hf_meas : Measurable f) (hf_lp : MemLp f 2 μ) :
    MemLp (fun a ↦ T_det (f a)) 2 μ := by
  have hsub_meas : Measurable (fun a ↦ T_det (f a) - xstar) :=
    (hLip.continuous.measurable.comp hf_meas).sub measurable_const
  have hsub_lp : MemLp (fun a ↦ f a - xstar) 2 μ := hf_lp.sub (memLp_const xstar)
  have hT_sub_lp : MemLp (fun a ↦ T_det (f a) - xstar) 2 μ := by
    refine hsub_lp.norm.mono' hsub_meas.aestronglyMeasurable (Eventually.of_forall fun a ↦ ?_)
    conv_lhs => rw [← hfix]
    rw [← dist_eq_norm, ← dist_eq_norm]
    simpa using hLip.dist_le_mul (f a) xstar
  have heq : (fun a ↦ T_det (f a)) = fun a ↦ (T_det (f a) - xstar) + xstar := by
    ext a; abel
  rw [heq]
  exact hT_sub_lp.add (memLp_const xstar)

private lemma measurable_swap_T {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
    {P : Measure Ω} {m : ℕ → MeasurableSpace Ω} {M : ℕ}
    {T : ℕ → Ω → H → H} {T_det : H → H} {xstar : H} {ρ σSq : ℕ → ℝ}
    (hcond : IsGenRandomOperatorCond P m M T T_det xstar ρ σSq)
    {k : ℕ} (hkM : k < M) :
    @Measurable (H × Ω) H ((inferInstance : MeasurableSpace H).prod (m k)) inferInstance
      (fun q : H × Ω ↦ T k q.2 q.1) := by
  let mH : MeasurableSpace H := inferInstance
  let : MeasurableSpace (H × Ω) := mH.prod (m k)
  let : MeasurableSpace Ω := m k
  exact (hcond.jointly_meas k hkM).comp (measurable_snd.prodMk measurable_fst)

private lemma memLp_sDualOHM_T {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} {M N : ℕ}
    {T : ℕ → Ω → H → H} {T_det : H → H} {x₀ xstar : H} {ρ σSq : ℕ → ℝ}
    (hN : 2 ≤ N) (hfix : T_det xstar = xstar)
    (hcond : IsGenRandomOperatorCond P m M T T_det xstar ρ σSq)
    {k : ℕ} (hkN : k < N) (hkM : k < M) :
    MemLp (fun ω ↦ T k ω (sDualOHM N T x₀ k ω)) 2 P := by
  let x := sDualOHM N T x₀
  have hk_meas : Measurable[⨆ i < k, m i] (x k) :=
    measurable_sDualOHM fun i hi ↦ hcond.jointly_meas i (lt_trans hi hkM)
  have hk_lp : MemLp (x k) 2 P := memLp_sDualOHM hN hfix hcond hkN hkM.le
  have hm_past_le : (⨆ i < k, m i) ≤ mΩ := iSup₂_le fun i hi ↦ hcond.hm_le i (lt_trans hi hkM)
  have hind_k := indep_prefix_of_iIndep hcond.hm_le hcond.indep hkM
  let mH : MeasurableSpace H := inferInstance
  let f : H × Ω → H := fun q ↦ T k q.2 q.1 - xstar
  have hf_meas : @Measurable (H × Ω) H (mH.prod (m k)) inferInstance f :=
    (measurable_swap_T hcond hkM).sub (@measurable_const H (H × Ω) _ (mH.prod (m k)) xstar)
  have hf_lp : ∀ u : H, MemLp (fun ω ↦ f (u, ω)) 2 P := fun u ↦
    (hcond.memLp_map k hkM u).sub (memLp_const xstar)
  have hbd : ∀ u : H, ∫ ω, ‖f (u, ω)‖ ^ 2 ∂P ≤ (1 + ρ k) * ‖u - xstar‖ ^ 2 + σSq k := fun u ↦ by
    have hb := hcond.bias_le k hkM u xstar
    rw [hfix, sub_self, norm_zero] at hb
    dsimp only [f]
    nlinarith
  have h_sub := (memLp_two_comp_of_indep hm_past_le (hcond.hm_le k hkM) hind_k hk_meas hk_lp
    hf_meas hf_lp (by linarith [hcond.rho_nonneg k hkM]) (hcond.sigmaSq_nonneg k hkM) hbd).1
  have heq : (fun ω ↦ T k ω (x k ω)) = fun ω ↦ f (x k ω, ω) + xstar := by
    ext ω; dsimp only [f]; abel
  change MemLp (fun ω ↦ T k ω (x k ω)) 2 P
  rw [heq]
  exact h_sub.add (memLp_const xstar)

private lemma memLp_and_bias_sDualOHM_T {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} {M N : ℕ}
    {T : ℕ → Ω → H → H} {T_det : H → H} {x₀ xstar : H} {ρ σSq : ℕ → ℝ}
    (hN : 2 ≤ N) (hLip : LipschitzWith 1 T_det) (hfix : T_det xstar = xstar)
    (hcond : IsGenRandomOperatorCond P m M T T_det xstar ρ σSq)
    {k : ℕ} (hkN : k < N) (hkM : k < M) :
    MemLp (fun ω ↦ T k ω (sDualOHM N T x₀ k ω) - T_det (sDualOHM N T x₀ k ω)) 2 P ∧
      ∫ ω, ‖T k ω (sDualOHM N T x₀ k ω) - T_det (sDualOHM N T x₀ k ω)‖ ^ 2 ∂P ≤
        2 * ρ k * (∫ ω, ‖sDualOHM N T x₀ k ω - xstar‖ ^ 2 ∂P) + σSq k := by
  let x := sDualOHM N T x₀
  have hk_meas : Measurable[⨆ i < k, m i] (x k) :=
    measurable_sDualOHM fun i hi ↦ hcond.jointly_meas i (lt_trans hi hkM)
  have hk_lp : MemLp (x k) 2 P := memLp_sDualOHM hN hfix hcond hkN hkM.le
  have hm_past_le : (⨆ i < k, m i) ≤ mΩ := iSup₂_le fun i hi ↦ hcond.hm_le i (lt_trans hi hkM)
  have hind_k := indep_prefix_of_iIndep hcond.hm_le hcond.indep hkM
  let mH : MeasurableSpace H := inferInstance
  let f : H × Ω → H := fun q ↦ T k q.2 q.1 - T_det q.1
  have hf_meas : @Measurable (H × Ω) H (mH.prod (m k)) inferInstance f :=
    (measurable_swap_T hcond hkM).sub
      (hLip.continuous.measurable.comp (@measurable_fst H Ω mH (m k)))
  have hf_lp : ∀ u : H, MemLp (fun ω ↦ f (u, ω)) 2 P := fun u ↦
    (hcond.memLp_map k hkM u).sub (memLp_const (T_det u))
  have hbd : ∀ u : H, ∫ ω, ‖f (u, ω)‖ ^ 2 ∂P ≤ 2 * ρ k * ‖u - xstar‖ ^ 2 + σSq k := fun u ↦ by
    have hb := hcond.bias_le k hkM u u
    rw [sub_self, norm_zero] at hb
    dsimp only [f]
    linarith
  exact memLp_two_comp_of_indep hm_past_le (hcond.hm_le k hkM) hind_k hk_meas hk_lp
    hf_meas hf_lp (by linarith [hcond.rho_nonneg k hkM]) (hcond.sigmaSq_nonneg k hkM) hbd

end Helpers

/-! ### Terminal Replacement, Centered Variance, and Covariance Bounds -/

section OuterBounds

/-- Terminal $L^2$ replacement difference bound at index `N - 1`. -/
theorem replacement_terminal_bound {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} {M N : ℕ}
    {T : ℕ → Ω → H → H} {T_det : H → H} {x₀ xstar : H} {ρ σSq : ℕ → ℝ} {D : ℝ}
    (hN : 2 ≤ N) (hfix : T_det xstar = xstar) (hD : ‖x₀ - xstar‖ ≤ D)
    (hcond : IsGenRandomOperatorCond P m M T T_det xstar ρ σSq)
    (hMN : N - 1 ≤ M) {k : ℕ} (hk : k + 1 < N) :
    let R : ℝ := ∑ s ∈ Finset.range (N - 1), ρ s
    let Msq : ℝ := Real.exp R * (D ^ 2 + ∑ s ∈ Finset.range (N - 1), σSq s)
    ∫ p : Ω × Ω,
        ‖sDualOHM N T x₀ (N - 1) p.1 - sDualOHM N (copyMap T k) x₀ (N - 1) p‖ ^ 2
          ∂(P.prod P) ≤
      (∫ ω, ‖T k ω (sDualOHM N T x₀ k ω) - meanMap P T k (sDualOHM N T x₀ k ω)‖ ^ 2 ∂P) +
        (3 / 2 : ℝ) * R * Msq := by
  intro R Msq
  have hrep := replacement_iterates_bound hN hfix hD hcond hMN hk (j := N - 1)
    (by omega) (by omega)
  have hN1 : 1 ≤ N := by omega
  have h_zero : (N : ℝ) - ((N - 1 : ℕ) : ℝ) - 1 = 0 := by
    rw [Nat.cast_sub hN1, Nat.cast_one]
    ring
  simp only [h_zero, mul_zero, add_zero, mul_one] at hrep
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun s hs ↦
    hcond.rho_nonneg s (lt_of_lt_of_le (Finset.mem_range.mp hs) hMN)
  have h_exp_ge : 1 ≤ Real.exp R := by
    simpa [Real.exp_zero] using Real.exp_le_exp.mpr hR_nn
  have h_sum_σ_nn : 0 ≤ ∑ s ∈ Finset.range (N - 1), σSq s := Finset.sum_nonneg fun s hs ↦
    hcond.sigmaSq_nonneg s (lt_of_lt_of_le (Finset.mem_range.mp hs) hMN)
  have hMsq_nn : 0 ≤ Msq := mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) h_sum_σ_nn)
  have h_ico_le :
      ∑ t ∈ Finset.Ico (k + 1) (N - 1), ρ t * (2 * Msq + σSq t) ≤
        3 * R * Msq := by
    have h_term : ∀ t ∈ Finset.Ico (k + 1) (N - 1),
        ρ t * (2 * Msq + σSq t) ≤ ρ t * (3 * Msq) := fun t ht ↦ by
      rw [Finset.mem_Ico] at ht
      have ht_range : t ∈ Finset.range (N - 1) := Finset.mem_range.mpr ht.2
      have htM : t < M := lt_of_lt_of_le ht.2 hMN
      have hσ_le_sum : σSq t ≤ ∑ s ∈ Finset.range (N - 1), σSq s :=
        Finset.single_le_sum (fun s hs ↦
          hcond.sigmaSq_nonneg s (lt_of_lt_of_le (Finset.mem_range.mp hs) hMN)) ht_range
      have hσ_le_Msq : σSq t ≤ Msq := by
        have h1 : σSq t ≤ D ^ 2 + ∑ s ∈ Finset.range (N - 1), σSq s :=
          hσ_le_sum.trans (le_add_of_nonneg_left (sq_nonneg _))
        have h2 : D ^ 2 + ∑ s ∈ Finset.range (N - 1), σSq s ≤ Msq := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h_exp_ge
            (add_nonneg (sq_nonneg _) h_sum_σ_nn)
        exact h1.trans h2
      exact mul_le_mul_of_nonneg_left (by linarith) (hcond.rho_nonneg t htM)
    have h_sum_mono := Finset.sum_le_sum h_term
    rw [← Finset.sum_mul] at h_sum_mono
    have h_sub : Finset.Ico (k + 1) (N - 1) ⊆ Finset.range (N - 1) := by
      intro t ht
      rw [Finset.mem_Ico] at ht
      exact Finset.mem_range.mpr ht.2
    have h_rho_le : ∑ t ∈ Finset.Ico (k + 1) (N - 1), ρ t ≤ R :=
      Finset.sum_le_sum_of_subset_of_nonneg h_sub fun s hs _ ↦
        hcond.rho_nonneg s (lt_of_lt_of_le (Finset.mem_range.mp hs) hMN)
    calc
      ∑ t ∈ Finset.Ico (k + 1) (N - 1), ρ t * (2 * Msq + σSq t)
          ≤ (∑ t ∈ Finset.Ico (k + 1) (N - 1), ρ t) * (3 * Msq) := h_sum_mono
      _ ≤ R * (3 * Msq) := mul_le_mul_of_nonneg_right h_rho_le (by linarith)
      _ = 3 * R * Msq := by ring
  have h_half : (1 / 2 : ℝ) * ∑ t ∈ Finset.Ico (k + 1) (N - 1), ρ t * (2 * Msq + σSq t) ≤
      (3 / 2 : ℝ) * R * Msq := by
    linarith
  exact hrep.trans (add_le_add_right h_half _)

/-- Centered variance integrability and moment bound for
`T k ω (x k ω) - meanMap P T k (x k ω)`. -/
theorem centered_variance_iterate_le {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} {M N : ℕ}
    {T : ℕ → Ω → H → H} {T_det : H → H} {x₀ xstar : H} {ρ σSq : ℕ → ℝ} {D : ℝ}
    (hN : 2 ≤ N) (hfix : T_det xstar = xstar) (hD : ‖x₀ - xstar‖ ≤ D)
    (hcond : IsGenRandomOperatorCond P m M T T_det xstar ρ σSq)
    (hMN : N - 1 ≤ M) {k : ℕ} (hk : k + 1 < N) :
    let R : ℝ := ∑ s ∈ Finset.range (N - 1), ρ s
    let Msq : ℝ := Real.exp R * (D ^ 2 + ∑ s ∈ Finset.range (N - 1), σSq s)
    MemLp (fun ω ↦ T k ω (sDualOHM N T x₀ k ω) - meanMap P T k (sDualOHM N T x₀ k ω)) 2 P ∧
      ∫ ω, ‖T k ω (sDualOHM N T x₀ k ω) - meanMap P T k (sDualOHM N T x₀ k ω)‖ ^ 2 ∂P ≤
        σSq k + 2 * ρ k * Msq := by
  intro R Msq
  let x := sDualOHM N T x₀
  let S := meanMap P T
  have hkN : k < N := lt_trans (Nat.lt_succ_self k) hk
  have hkNm1 : k ≤ N - 1 := by omega
  have hkM : k < M := lt_of_lt_of_le (by omega) hMN
  have hk_meas : Measurable[⨆ i < k, m i] (x k) :=
    measurable_sDualOHM fun i hi ↦ hcond.jointly_meas i (lt_trans hi hkM)
  have hk_lp : MemLp (x k) 2 P := memLp_sDualOHM hN hfix hcond hkN hkM.le
  have hS_meas : Measurable (S k) := (stronglyMeasurable_meanMap hcond hkM).measurable
  have hm_past_le : (⨆ i < k, m i) ≤ mΩ := iSup₂_le fun i hi ↦ hcond.hm_le i (lt_trans hi hkM)
  have hind_k := indep_prefix_of_iIndep hcond.hm_le hcond.indep hkM
  let mH : MeasurableSpace H := inferInstance
  let f_cen : H × Ω → H := fun q ↦ T k q.2 q.1 - S k q.1
  have hf_cen_meas : @Measurable (H × Ω) H (mH.prod (m k)) inferInstance f_cen :=
    (measurable_swap_T hcond hkM).sub (hS_meas.comp (@measurable_fst H Ω mH (m k)))
  have hf_cen_lp : ∀ u : H, MemLp (fun ω ↦ f_cen (u, ω)) 2 P := fun u ↦
    (hcond.memLp_map k hkM u).sub (memLp_const (S k u))
  have hcen_bd : ∀ u : H, ∫ ω, ‖f_cen (u, ω)‖ ^ 2 ∂P ≤ 2 * ρ k * ‖u - xstar‖ ^ 2 + σSq k :=
    fun u ↦ centered_variance_le hcond hkM u
  have hρ_nn : 0 ≤ ρ k := hcond.rho_nonneg k hkM
  obtain ⟨h_lp, h_int⟩ := memLp_two_comp_of_indep hm_past_le (hcond.hm_le k hkM) hind_k
    hk_meas hk_lp hf_cen_meas hf_cen_lp (by linarith) (hcond.sigmaSq_nonneg k hkM) hcen_bd
  have h_mom := iterate_moment_bound_exp hN hfix hD hcond hkN hkNm1 hMN
  refine ⟨h_lp, ?_⟩
  have h_mul : 2 * ρ k * ∫ ω, ‖x k ω - xstar‖ ^ 2 ∂P ≤ 2 * ρ k * Msq :=
    mul_le_mul_of_nonneg_left h_mom (by linarith)
  dsimp only [f_cen] at h_int
  linarith

/-- Covariance bound between `T_det (x (N - 1))` and the centered residual
`T k (x k) - meanMap P T k (x k)` for `k + 1 < N`. -/
theorem fixed_point_covariance_bound {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} {M N : ℕ}
    {T : ℕ → Ω → H → H} {T_det : H → H} {x₀ xstar : H} {ρ σSq : ℕ → ℝ} {D : ℝ}
    (hN : 2 ≤ N) (hLip : LipschitzWith 1 T_det) (hfix : T_det xstar = xstar)
    (hD : ‖x₀ - xstar‖ ≤ D)
    (hcond : IsGenRandomOperatorCond P m M T T_det xstar ρ σSq)
    (hMN : N - 1 ≤ M) {k : ℕ} (hk : k + 1 < N) :
    let R : ℝ := ∑ s ∈ Finset.range (N - 1), ρ s
    let Msq : ℝ := Real.exp R * (D ^ 2 + ∑ s ∈ Finset.range (N - 1), σSq s)
    let νSq : ℝ :=
      ∫ ω, ‖T k ω (sDualOHM N T x₀ k ω) - meanMap P T k (sDualOHM N T x₀ k ω)‖ ^ 2 ∂P
    |∫ ω, ⟪T_det (sDualOHM N T x₀ (N - 1) ω),
        T k ω (sDualOHM N T x₀ k ω) - meanMap P T k (sDualOHM N T x₀ k ω)⟫_ℝ ∂P| ≤
      νSq + (3 / 4 : ℝ) * R * Msq := by
  intro R Msq νSq
  let x := sDualOHM N T x₀
  let xk := sDualOHM N (copyMap T k) x₀
  let S := meanMap P T
  have hkN : k < N := lt_trans (Nat.lt_succ_self k) hk
  have hkM : k < M := lt_of_lt_of_le (by omega) hMN
  have hcond_k := isGenRandomOperatorCond_copyMap hcond k
  have h_cen_lp : MemLp (fun ω ↦ T k ω (x k ω) - S k (x k ω)) 2 P :=
    (centered_variance_iterate_le hN hfix hD hcond hMN hk).1
  have hx_Nm1_meas : Measurable (x (N - 1)) :=
    (measurable_sDualOHM fun i hi ↦
      hcond.jointly_meas i (lt_of_lt_of_le hi hMN)).mono
      (iSup₂_le fun i hi ↦ hcond.hm_le i (lt_of_lt_of_le hi hMN)) le_rfl
  have hx_Nm1_lp : MemLp (x (N - 1)) 2 P :=
    memLp_sDualOHM hN hfix hcond (by omega) hMN
  have hTx_lp : MemLp (fun ω ↦ T_det (x (N - 1) ω)) 2 P :=
    memLp_comp_lipschitz hLip hfix hx_Nm1_meas hx_Nm1_lp
  have h_xk_Nm1_meas : Measurable (xk (N - 1)) :=
    (measurable_sDualOHM fun i hi ↦
      hcond_k.jointly_meas i (lt_of_lt_of_le hi hMN)).mono
      (iSup₂_le fun i hi ↦ hcond_k.hm_le i (lt_of_lt_of_le hi hMN)) le_rfl
  have h_xk_Nm1_lp : MemLp (xk (N - 1)) 2 (P.prod P) :=
    memLp_sDualOHM hN hfix hcond_k (by omega) hMN
  have hTxk_lp : MemLp (fun p : Ω × Ω ↦ T_det (xk (N - 1) p)) 2 (P.prod P) :=
    memLp_comp_lipschitz hLip hfix h_xk_Nm1_meas h_xk_Nm1_lp
  have hTx1_lp : MemLp (fun p : Ω × Ω ↦ T_det (x (N - 1) p.1)) 2 (P.prod P) :=
    hTx_lp.comp_measurePreserving measurePreserving_fst
  have h_cen1_lp : MemLp (fun p : Ω × Ω ↦ T k p.1 (x k p.1) - S k (x k p.1)) 2 (P.prod P) :=
    h_cen_lp.comp_measurePreserving measurePreserving_fst
  have h_lift_eq :
      ∫ ω, ⟪T_det (x (N - 1) ω), T k ω (x k ω) - S k (x k ω)⟫_ℝ ∂P =
        ∫ p : Ω × Ω,
          ⟪T_det (x (N - 1) p.1), T k p.1 (x k p.1) - S k (x k p.1)⟫_ℝ ∂(P.prod P) := by
    have h_mp := (measurePreserving_fst (μ := P) (ν := P)).map_eq
    have h_ae : AEMeasurable (Prod.fst : Ω × Ω → Ω) (P.prod P) := measurable_fst.aemeasurable
    have h_sm : AEStronglyMeasurable
        (fun ω ↦ ⟪T_det (x (N - 1) ω), T k ω (x k ω) - S k (x k ω)⟫_ℝ)
        (Measure.map Prod.fst (P.prod P)) := by
      rw [h_mp]
      exact hTx_lp.aestronglyMeasurable.inner h_cen_lp.aestronglyMeasurable
    rw [← integral_map h_ae h_sm, h_mp]
  have h_zero :
      ∫ p : Ω × Ω,
        ⟪T_det (xk (N - 1) p), T k p.1 (x k p.1) - S k (x k p.1)⟫_ℝ ∂(P.prod P) = 0 := by
    let : MeasurableSpace Ω := mΩ
    let m_past : MeasurableSpace (Ω × Ω) :=
      (⨆ i ∈ {j : Fin M | j.1 ≠ k}, (m i.1).comap Prod.fst) ⊔ (m k).comap Prod.snd
    let m_k : MeasurableSpace (Ω × Ω) := (m k).comap Prod.fst
    let : MeasurableSpace (Ω × Ω) := mΩ.prod mΩ
    have hm_past_le : m_past ≤ mΩ.prod mΩ :=
      sup_le (iSup₂_le fun i _ ↦
        (MeasurableSpace.comap_mono (hcond.hm_le i.1 i.2)).trans
          (@measurable_fst Ω Ω mΩ mΩ).comap_le)
        ((MeasurableSpace.comap_mono (hcond.hm_le k hkM)).trans
          (@measurable_snd Ω Ω mΩ mΩ).comap_le)
    have hm_k_le : m_k ≤ mΩ.prod mΩ :=
      (MeasurableSpace.comap_mono (hcond.hm_le k hkM)).trans
        (@measurable_fst Ω Ω mΩ mΩ).comap_le
    have hind := indep_not_k_fst_k hcond.hm_le hcond.indep hkM
    have h_xk_meas : Measurable[m_past] (xk (N - 1)) := by
      have hm_le : ∀ i < N - 1, copySigma m k i ≤ m_past := fun i hi ↦ by
        have hiM : i < M := lt_of_lt_of_le hi hMN
        by_cases hik : i = k
        · subst hik; simp only [copySigma_self]; exact le_sup_right
        · simp only [copySigma_of_ne m hik]
          exact (le_iSup₂ (f := fun (j : Fin M) (_ : j ∈ {r : Fin M | r.1 ≠ k}) ↦
            (m j.1).comap Prod.fst) ⟨i, hiM⟩ hik).trans le_sup_left
      exact (measurable_sDualOHM fun i hi ↦
        hcond_k.jointly_meas i (lt_of_lt_of_le hi hMN)).mono (iSup₂_le hm_le) le_rfl
    have h_Txk_meas : Measurable[m_past] (fun p : Ω × Ω ↦ T_det (xk (N - 1) p)) :=
      hLip.continuous.measurable.comp h_xk_meas
    have h_x_k_meas : Measurable[m_past] (fun p : Ω × Ω ↦ x k p.1) := by
      have hm_le : ∀ i < k, (m i).comap Prod.fst ≤ m_past := fun i hi ↦ by
        have hiM : i < M := lt_trans hi hkM
        have hik : i ≠ k := hi.ne
        exact (le_iSup₂ (f := fun (j : Fin M) (_ : j ∈ {r : Fin M | r.1 ≠ k}) ↦
          (m j.1).comap Prod.fst) ⟨i, hiM⟩ hik).trans le_sup_left
      have h1 := measurable_sDualOHM (N := N) (T := T) (x₀ := x₀) (m := m) (k := k)
        fun i hi ↦ hcond.jointly_meas i (lt_trans hi hkM)
      have h_comap : @Measurable (Ω × Ω) Ω m_past (⨆ i < k, m i) Prod.fst := by
        refine @Measurable.mono (Ω × Ω) Ω (⨆ i < k, (m i).comap Prod.fst) m_past
          (⨆ i < k, m i) (⨆ i < k, m i) Prod.fst ?_ (iSup₂_le hm_le) le_rfl
        rw [show (⨆ i < k, (m i).comap Prod.fst) = (⨆ i < k, m i).comap Prod.fst by
          simp only [MeasurableSpace.comap_iSup]]
        exact comap_measurable Prod.fst
      exact h1.comp h_comap
    have hX_meas : Measurable[m_past] (fun p : Ω × Ω ↦ (T_det (xk (N - 1) p), x k p.1)) :=
      h_Txk_meas.prodMk h_x_k_meas
    let mH : MeasurableSpace H := inferInstance
    let mHH : MeasurableSpace (H × H) := mH.prod mH
    let f_in : (H × H) × (Ω × Ω) → ℝ := fun q ↦ ⟪q.1.1, T k q.2.1 q.1.2 - S k q.1.2⟫_ℝ
    have hS_meas : Measurable (S k) := (stronglyMeasurable_meanMap hcond hkM).measurable
    have hf_meas : @Measurable ((H × H) × (Ω × Ω)) ℝ (mHH.prod m_k) inferInstance f_in := by
      let : MeasurableSpace ((H × H) × (Ω × Ω)) := mHH.prod m_k
      let : MeasurableSpace (Ω × Ω) := m_k
      let : MeasurableSpace Ω := m k
      have h1_q : @Measurable ((H × H) × (Ω × Ω)) H (mHH.prod m_k) inferInstance
          (fun q ↦ q.1.1) :=
        measurable_fst.comp measurable_fst
      have hT_q : @Measurable ((H × H) × (Ω × Ω)) H (mHH.prod m_k) inferInstance
          (fun q ↦ T k q.2.1 q.1.2) :=
        (hcond.jointly_meas k hkM).comp
          (((comap_measurable Prod.fst).comp measurable_snd).prodMk
            (measurable_snd.comp measurable_fst))
      have hS_q : @Measurable ((H × H) × (Ω × Ω)) H (mHH.prod m_k) inferInstance
          (fun q ↦ S k q.1.2) :=
        hS_meas.comp (measurable_snd.comp measurable_fst)
      exact (continuous_inner (𝕜 := ℝ) (E := H)).measurable.comp (h1_q.prodMk (hT_q.sub hS_q))
    have h_int : Integrable (fun p : Ω × Ω ↦
        f_in ((T_det (xk (N - 1) p), x k p.1), p)) (P.prod P) :=
      integrable_inner_of_memLp hTxk_lp h_cen1_lp
    have h_comp := integral_comp_of_indep hm_past_le hm_k_le hind hX_meas
      hf_meas.stronglyMeasurable h_int
    change ∫ p : Ω × Ω, f_in ((T_det (xk (N - 1) p), x k p.1), p) ∂(P.prod P) = 0
    rw [h_comp.2]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun p ↦ ?_)
    have h_in_lp : MemLp (fun p' : Ω × Ω ↦ T k p'.1 (x k p.1) - S k (x k p.1)) 2 (P.prod P) :=
      ((hcond.memLp_map k hkM (x k p.1)).sub
        (memLp_const (S k (x k p.1)))).comp_measurePreserving measurePreserving_fst
    have h_in_int : Integrable (fun p' : Ω × Ω ↦ T k p'.1 (x k p.1) - S k (x k p.1)) (P.prod P) :=
      h_in_lp.integrable one_le_two
    have h_inner_eq :
        ∫ p' : Ω × Ω, ⟪T_det (xk (N - 1) p), T k p'.1 (x k p.1) - S k (x k p.1)⟫_ℝ ∂(P.prod P) =
          ⟪T_det (xk (N - 1) p),
            ∫ p' : Ω × Ω, (T k p'.1 (x k p.1) - S k (x k p.1)) ∂(P.prod P)⟫_ℝ :=
      integral_inner h_in_int _
    have h_mp := (measurePreserving_fst (μ := P) (ν := P)).map_eq
    have h_fst_eq :
        ∫ p' : Ω × Ω, (T k p'.1 (x k p.1) - S k (x k p.1)) ∂(P.prod P) =
          ∫ ω', (T k ω' (x k p.1) - S k (x k p.1)) ∂P := by
      have h_ae : AEMeasurable (Prod.fst : Ω × Ω → Ω) (P.prod P) := measurable_fst.aemeasurable
      have h_sm : AEStronglyMeasurable (fun ω' ↦ T k ω' (x k p.1) - S k (x k p.1))
          (Measure.map Prod.fst (P.prod P)) := by
        rw [h_mp]
        exact ((hcond.memLp_map k hkM (x k p.1)).sub
          (memLp_const (S k (x k p.1)))).aestronglyMeasurable
      rw [← integral_map h_ae h_sm, h_mp]
    have h_mean_zero : ∫ ω', (T k ω' (x k p.1) - S k (x k p.1)) ∂P = 0 := by
      rw [integral_sub ((hcond.memLp_map k hkM (x k p.1)).integrable one_le_two)
        (integrable_const _), ← meanMap_def, integral_const, probReal_univ, one_smul, sub_self]
    change (∫ p' : Ω × Ω,
      ⟪T_det (xk (N - 1) p), T k p'.1 (x k p.1) - S k (x k p.1)⟫_ℝ ∂(P.prod P)) = 0
    rw [h_inner_eq, h_fst_eq, h_mean_zero, inner_zero_right]
  have h_sub_eq :
      ∫ ω, ⟪T_det (x (N - 1) ω), T k ω (x k ω) - S k (x k ω)⟫_ℝ ∂P =
        ∫ p : Ω × Ω,
          ⟪T_det (x (N - 1) p.1) - T_det (xk (N - 1) p),
            T k p.1 (x k p.1) - S k (x k p.1)⟫_ℝ ∂(P.prod P) := by
    have hi1 := integrable_inner_of_memLp hTx1_lp h_cen1_lp
    have hi2 := integrable_inner_of_memLp hTxk_lp h_cen1_lp
    have hsub : (fun p : Ω × Ω ↦
        ⟪T_det (x (N - 1) p.1) - T_det (xk (N - 1) p), T k p.1 (x k p.1) - S k (x k p.1)⟫_ℝ) =
        fun p : Ω × Ω ↦
          ⟪T_det (x (N - 1) p.1), T k p.1 (x k p.1) - S k (x k p.1)⟫_ℝ -
            ⟪T_det (xk (N - 1) p), T k p.1 (x k p.1) - S k (x k p.1)⟫_ℝ := by
      ext p; exact inner_sub_left _ _ _
    rw [h_lift_eq, hsub, integral_sub hi1 hi2, h_zero, sub_zero]
  have h_cs := abs_integral_inner_le_sqrt (hTx1_lp.sub hTxk_lp) h_cen1_lp
  have h_diff_le :
      ∫ p : Ω × Ω, ‖T_det (x (N - 1) p.1) - T_det (xk (N - 1) p)‖ ^ 2 ∂(P.prod P) ≤
        νSq + (3 / 2 : ℝ) * R * Msq := by
    have h_pt : ∀ p : Ω × Ω,
        ‖T_det (x (N - 1) p.1) - T_det (xk (N - 1) p)‖ ^ 2 ≤
          ‖x (N - 1) p.1 - xk (N - 1) p‖ ^ 2 := fun p ↦ by
      have h1 : ‖T_det (x (N - 1) p.1) - T_det (xk (N - 1) p)‖ ≤
          ‖x (N - 1) p.1 - xk (N - 1) p‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]
        simpa using hLip.dist_le_mul (x (N - 1) p.1) (xk (N - 1) p)
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hi_lhs : Integrable (fun p : Ω × Ω ↦
        ‖T_det (x (N - 1) p.1) - T_det (xk (N - 1) p)‖ ^ 2) (P.prod P) :=
      (memLp_two_iff_integrable_sq_norm (hTx1_lp.sub hTxk_lp).aestronglyMeasurable).mp
        (hTx1_lp.sub hTxk_lp)
    have h_x_diff_lp := (hx_Nm1_lp.comp_measurePreserving measurePreserving_fst).sub h_xk_Nm1_lp
    have hi_rhs : Integrable (fun p : Ω × Ω ↦
        ‖x (N - 1) p.1 - xk (N - 1) p‖ ^ 2) (P.prod P) :=
      (memLp_two_iff_integrable_sq_norm h_x_diff_lp.aestronglyMeasurable).mp h_x_diff_lp
    exact (integral_mono hi_lhs hi_rhs h_pt).trans
      (replacement_terminal_bound hN hfix hD hcond hMN hk)
  have h_cen1_eq :
      ∫ p : Ω × Ω, ‖T k p.1 (x k p.1) - S k (x k p.1)‖ ^ 2 ∂(P.prod P) = νSq := by
    have h_mp := (measurePreserving_fst (μ := P) (ν := P)).map_eq
    have h_ae : AEMeasurable (Prod.fst : Ω × Ω → Ω) (P.prod P) := measurable_fst.aemeasurable
    have h_sm : AEStronglyMeasurable (fun ω ↦ ‖T k ω (x k ω) - S k (x k ω)‖ ^ 2)
        (Measure.map Prod.fst (P.prod P)) := by
      rw [h_mp]
      exact h_cen_lp.aestronglyMeasurable.norm.pow 2
    rw [← integral_map h_ae h_sm, h_mp]
  have hν_nn : 0 ≤ νSq := integral_nonneg fun _ ↦ sq_nonneg _
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun s hs ↦
    hcond.rho_nonneg s (lt_of_lt_of_le (Finset.mem_range.mp hs) hMN)
  have hσ_nn : 0 ≤ ∑ s ∈ Finset.range (N - 1), σSq s := Finset.sum_nonneg fun s hs ↦
    hcond.sigmaSq_nonneg s (lt_of_lt_of_le (Finset.mem_range.mp hs) hMN)
  have hMsq_nn : 0 ≤ Msq := mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) hσ_nn)
  have h_sqrt_mono :
      Real.sqrt ((∫ p : Ω × Ω, ‖T_det (x (N - 1) p.1) - T_det (xk (N - 1) p)‖ ^ 2 ∂(P.prod P)) *
          ∫ p : Ω × Ω, ‖T k p.1 (x k p.1) - S k (x k p.1)‖ ^ 2 ∂(P.prod P)) ≤
        Real.sqrt ((νSq + (3 / 2 : ℝ) * R * Msq) * νSq) := by
    rw [h_cen1_eq]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h_diff_le hν_nn)
  have h_amgm : Real.sqrt ((νSq + (3 / 2 : ℝ) * R * Msq) * νSq) ≤ νSq + (3 / 4 : ℝ) * R * Msq := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg ((3 / 4 : ℝ) * R * Msq)]
  rw [h_sub_eq]
  exact h_cs.trans (h_sqrt_mono.trans h_amgm)

end OuterBounds

/-! ### Main Outer Convergence Theorems (`thm:outer-fixed-point`, `thm:fixed-point`,
`cor:outer-monotone`) -/

section MainTheorems

/-- Outer convergence bound for `sDualOHM` under `IsGenRandomOperatorCond`. -/
theorem thm_outer_fixed_point {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} {M N : ℕ}
    {T : ℕ → Ω → H → H} {T_det : H → H} {x₀ xstar : H} {ρ σSq : ℕ → ℝ} {D : ℝ}
    (hN : 2 ≤ N) (hLip : LipschitzWith 1 T_det) (hfix : T_det xstar = xstar)
    (hD : ‖x₀ - xstar‖ ≤ D)
    (hcond : IsGenRandomOperatorCond P m M T T_det xstar ρ σSq) (hMN : N - 1 ≤ M) :
    let R : ℝ := ∑ k ∈ Finset.range (N - 1), ρ k
    ∫ ω, ‖sDualOHM N T x₀ (N - 1) ω - T_det (sDualOHM N T x₀ (N - 1) ω)‖ ^ 2 ∂P ≤
      4 * D ^ 2 / (N : ℝ) ^ 2 +
        6 * ∑ k ∈ Finset.range (N - 1), aCoeff N k * σSq k +
        15 * R * Real.exp R * (D ^ 2 + ∑ k ∈ Finset.range (N - 1), σSq k) := by
  intro R
  let x := sDualOHM N T x₀
  let S := meanMap P T
  let Msq : ℝ := Real.exp R * (D ^ 2 + ∑ k ∈ Finset.range (N - 1), σSq k)
  have hx_Nm1_meas : Measurable (x (N - 1)) :=
    (measurable_sDualOHM fun i hi ↦
      hcond.jointly_meas i (lt_of_lt_of_le hi hMN)).mono
      (iSup₂_le fun i hi ↦ hcond.hm_le i (lt_of_lt_of_le hi hMN)) le_rfl
  have hx_Nm1_lp : MemLp (x (N - 1)) 2 P := memLp_sDualOHM hN hfix hcond (by omega) hMN
  have hTx_lp : MemLp (fun ω ↦ T_det (x (N - 1) ω)) 2 P :=
    memLp_comp_lipschitz hLip hfix hx_Nm1_meas hx_Nm1_lp
  have h_lhs_lp : MemLp (fun ω ↦ x (N - 1) ω - T_det (x (N - 1) ω)) 2 P :=
    hx_Nm1_lp.sub hTx_lp
  have h_lhs_int : Integrable (fun ω ↦ ‖x (N - 1) ω - T_det (x (N - 1) ω)‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm h_lhs_lp.aestronglyMeasurable).mp h_lhs_lp
  have hQ_int : ∀ k ∈ Finset.range (N - 1),
      Integrable (fun ω ↦ quadQ N (fun j ↦ T j ω) T_det x₀ k) P := by
    intro k hk
    have hk_lt : k + 1 < N := by rw [Finset.mem_range] at hk; omega
    have hkN : k < N := lt_trans (Nat.lt_succ_self k) hk_lt
    have hkM : k < M := lt_of_lt_of_le (by omega) hMN
    have hxk_lp : MemLp (x k) 2 P := memLp_sDualOHM hN hfix hcond hkN hkM.le
    have hTk_lp : MemLp (fun ω ↦ T k ω (x k ω)) 2 P :=
      memLp_sDualOHM_T hN hfix hcond hkN hkM
    have h12 : Integrable (fun ω ↦
        ‖x k ω - x (N - 1) ω‖ ^ 2 - ‖T k ω (x k ω) - T_det (x (N - 1) ω)‖ ^ 2) P :=
      ((memLp_two_iff_integrable_sq_norm
        (hxk_lp.sub hx_Nm1_lp).aestronglyMeasurable).mp (hxk_lp.sub hx_Nm1_lp)).sub
        ((memLp_two_iff_integrable_sq_norm
          (hTk_lp.sub hTx_lp).aestronglyMeasurable).mp (hTk_lp.sub hTx_lp))
    have h12' : Integrable (fun ω ↦
        (1 / 2 : ℝ) * (‖x k ω - x (N - 1) ω‖ ^ 2 - ‖T k ω (x k ω) - T_det (x (N - 1) ω)‖ ^ 2)) P :=
      h12.const_mul (1 / 2 : ℝ)
    dsimp only [x] at h12'
    simpa only [quadQ_def, sDualOHM_def] using h12'
  have h_sum_Q_int : Integrable (fun ω ↦
      4 * ‖x₀ - xstar‖ ^ 2 / (N : ℝ) ^ 2 -
        4 * ∑ k ∈ Finset.range (N - 1), aCoeff N k * quadQ N (fun j ↦ T j ω) T_det x₀ k) P := by
    refine (integrable_const _).sub ((integrable_finsetSum _ fun k hk ↦
      (hQ_int k hk).const_mul (aCoeff N k)).const_mul 4)
  have h_pt : ∀ ω, ‖x (N - 1) ω - T_det (x (N - 1) ω)‖ ^ 2 ≤
      4 * ‖x₀ - xstar‖ ^ 2 / (N : ℝ) ^ 2 -
        4 * ∑ k ∈ Finset.range (N - 1), aCoeff N k * quadQ N (fun j ↦ T j ω) T_det x₀ k :=
    fun ω ↦ by
      dsimp only [x]
      simpa only [sDualOHM_def] using
        dualOHM_residual_comparison_pointwise hN hLip hfix (fun j ↦ T j ω) x₀
  have h_int_pt := integral_mono h_lhs_int h_sum_Q_int h_pt
  have h_rhs_eq :
      ∫ ω, (4 * ‖x₀ - xstar‖ ^ 2 / (N : ℝ) ^ 2 -
          4 * ∑ k ∈ Finset.range (N - 1),
            aCoeff N k * quadQ N (fun j ↦ T j ω) T_det x₀ k) ∂P =
        4 * ‖x₀ - xstar‖ ^ 2 / (N : ℝ) ^ 2 -
          4 * ∑ k ∈ Finset.range (N - 1),
            aCoeff N k * ∫ ω, quadQ N (fun j ↦ T j ω) T_det x₀ k ∂P := by
    have h_isum := integral_finsetSum (Finset.range (N - 1)) fun k hk ↦
      (hQ_int k hk).const_mul (aCoeff N k)
    rw [integral_sub (integrable_const _) ((integrable_finsetSum _ fun k hk ↦
        (hQ_int k hk).const_mul (aCoeff N k)).const_mul 4),
      integral_const, probReal_univ, one_smul, integral_const_mul, h_isum]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have hQ_lb : ∀ k ∈ Finset.range (N - 1),
      -(3 / 2 : ℝ) * σSq k - 3 * ρ k * Msq - (3 / 4 : ℝ) * R * Msq ≤
        ∫ ω, quadQ N (fun j ↦ T j ω) T_det x₀ k ∂P := by
    intro k hk
    have hk_lt : k + 1 < N := by rw [Finset.mem_range] at hk; omega
    have hkN : k < N := lt_trans (Nat.lt_succ_self k) hk_lt
    have hkNm1 : k ≤ N - 1 := by omega
    have hkM : k < M := lt_of_lt_of_le (by omega) hMN
    let νSq : ℝ := ∫ ω, ‖T k ω (x k ω) - S k (x k ω)‖ ^ 2 ∂P
    have ⟨h_cen_lp, h_cen_bd⟩ := centered_variance_iterate_le hN hfix hD hcond hMN hk_lt
    have hxk_meas : Measurable[⨆ i < k, m i] (x k) :=
      measurable_sDualOHM fun i hi ↦ hcond.jointly_meas i (lt_trans hi hkM)
    have hxk_lp : MemLp (x k) 2 P := memLp_sDualOHM hN hfix hcond hkN hkM.le
    have hTk_lp : MemLp (fun ω ↦ T k ω (x k ω)) 2 P :=
      memLp_sDualOHM_T hN hfix hcond hkN hkM
    have hSk_lp : MemLp (fun ω ↦ S k (x k ω)) 2 P := by
      have heq : (fun ω ↦ S k (x k ω)) =
          fun ω ↦ T k ω (x k ω) - (T k ω (x k ω) - S k (x k ω)) := by
        ext ω; abel
      rw [heq]
      exact hTk_lp.sub h_cen_lp
    have hm_past_le : (⨆ i < k, m i) ≤ mΩ := iSup₂_le fun i hi ↦ hcond.hm_le i (lt_trans hi hkM)
    have hind_k := indep_prefix_of_iIndep hcond.hm_le hcond.indep hkM
    have hS_meas : Measurable (S k) := (stronglyMeasurable_meanMap hcond hkM).measurable
    let mH : MeasurableSpace H := inferInstance
    let f_cen : H × Ω → H := fun q ↦ T k q.2 q.1 - S k q.1
    have hf_cen_meas : @Measurable (H × Ω) H (mH.prod (m k)) inferInstance f_cen :=
      (measurable_swap_T hcond hkM).sub (hS_meas.comp (@measurable_fst H Ω mH (m k)))
    let v_cond : Ω → ℝ := fun ω ↦ ∫ ω', ‖T k ω' (x k ω) - S k (x k ω)‖ ^ 2 ∂P
    have hv_cond_int : Integrable v_cond P ∧ ∫ ω, v_cond ω ∂P = νSq := by
      have h_sq_meas : @Measurable (H × Ω) ℝ (mH.prod (m k)) inferInstance
          (fun q ↦ ‖f_cen q‖ ^ 2) := (measurable_norm.comp hf_cen_meas).pow_const 2
      have h_sq_int : Integrable (fun ω ↦ ‖f_cen (x k ω, ω)‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm h_cen_lp.aestronglyMeasurable).mp h_cen_lp
      have h_comp := integral_comp_of_indep hm_past_le (hcond.hm_le k hkM) hind_k hxk_meas
        h_sq_meas.stronglyMeasurable h_sq_int
      exact ⟨h_comp.1, h_comp.2.symm⟩
    have h_ortho_int : Integrable (fun ω ↦ ⟪S k (x k ω), T k ω (x k ω) - S k (x k ω)⟫_ℝ) P :=
      integrable_inner_of_memLp hSk_lp h_cen_lp
    have h_ortho_zero :
        ∫ ω, ⟪S k (x k ω), T k ω (x k ω) - S k (x k ω)⟫_ℝ ∂P = 0 := by
      let f_in : H × Ω → ℝ := fun q ↦ ⟪S k q.1, f_cen q⟫_ℝ
      have hf_in_meas : @Measurable (H × Ω) ℝ (mH.prod (m k)) inferInstance f_in := by
        let : MeasurableSpace (H × Ω) := mH.prod (m k)
        have hS_fst : @Measurable (H × Ω) H (mH.prod (m k)) inferInstance (fun q ↦ S k q.1) :=
          hS_meas.comp measurable_fst
        exact (continuous_inner (𝕜 := ℝ) (E := H)).measurable.comp (hS_fst.prodMk hf_cen_meas)
      have h_comp := integral_comp_of_indep hm_past_le (hcond.hm_le k hkM) hind_k hxk_meas
        hf_in_meas.stronglyMeasurable h_ortho_int
      change ∫ ω, f_in (x k ω, ω) ∂P = 0
      rw [h_comp.2]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ ?_)
      have h_inner_int : Integrable (fun ω' ↦ T k ω' (x k ω) - S k (x k ω)) P :=
        ((hcond.memLp_map k hkM (x k ω)).sub (memLp_const (S k (x k ω)))).integrable one_le_two
      have h_inner_eq :
          ∫ ω', ⟪S k (x k ω), T k ω' (x k ω) - S k (x k ω)⟫_ℝ ∂P =
            ⟪S k (x k ω), ∫ ω', (T k ω' (x k ω) - S k (x k ω)) ∂P⟫_ℝ :=
        integral_inner h_inner_int _
      change (∫ ω', ⟪S k (x k ω), T k ω' (x k ω) - S k (x k ω)⟫_ℝ ∂P) = 0
      rw [h_inner_eq,
        integral_sub ((hcond.memLp_map k hkM (x k ω)).integrable one_le_two) (integrable_const _),
        ← meanMap_def, integral_const, probReal_univ, one_smul, sub_self, inner_zero_right]
    have h_cov := fixed_point_covariance_bound hN hLip hfix hD hcond hMN hk_lt
    have h_cov_lb : -(νSq + (3 / 4 : ℝ) * R * Msq) ≤
        ∫ ω, ⟪T_det (x (N - 1) ω), T k ω (x k ω) - S k (x k ω)⟫_ℝ ∂P :=
      (abs_le.mp h_cov).1
    have h_xk_mom : ∫ ω, ‖x k ω - xstar‖ ^ 2 ∂P ≤ Msq :=
      iterate_moment_bound_exp hN hfix hD hcond hkN hkNm1 hMN
    have h_xNm1_mom : ∫ ω, ‖x (N - 1) ω - xstar‖ ^ 2 ∂P ≤ Msq :=
      iterate_moment_bound_exp hN hfix hD hcond (by omega) le_rfl hMN
    have h_pt_Q : ∀ ω,
        (-(σSq k / 2) - (ρ k / 2) * (‖x k ω - xstar‖ ^ 2 + ‖x (N - 1) ω - xstar‖ ^ 2) +
            (1 / 2 : ℝ) * v_cond ω -
            (1 / 2 : ℝ) * ‖T k ω (x k ω) - S k (x k ω)‖ ^ 2 -
            ⟪S k (x k ω), T k ω (x k ω) - S k (x k ω)⟫_ℝ +
            ⟪T_det (x (N - 1) ω), T k ω (x k ω) - S k (x k ω)⟫_ℝ) ≤
          quadQ N (fun j ↦ T j ω) T_det x₀ k := fun ω ↦ by
      have h_id :
          quadQ N (fun j ↦ T j ω) T_det x₀ k =
            (1 / 2 : ℝ) * (‖x k ω - x (N - 1) ω‖ ^ 2 -
                ‖S k (x k ω) - T_det (x (N - 1) ω)‖ ^ 2) -
              (1 / 2 : ℝ) * ‖T k ω (x k ω) - S k (x k ω)‖ ^ 2 -
              ⟪S k (x k ω), T k ω (x k ω) - S k (x k ω)⟫_ℝ +
              ⟪T_det (x (N - 1) ω), T k ω (x k ω) - S k (x k ω)⟫_ℝ := by
        rw [quadQ_def, ← sDualOHM_def, ← sDualOHM_def]
        have h_diff : T k ω (x k ω) - T_det (x (N - 1) ω) =
            (S k (x k ω) - T_det (x (N - 1) ω)) + (T k ω (x k ω) - S k (x k ω)) := by abel
        rw [h_diff, norm_add_sq_real, inner_sub_left]
        ring
      have h_mm := meanMap_pointwise_le hcond hkM (x k ω) (x (N - 1) ω)
      change ‖S k (x k ω) - T_det (x (N - 1) ω)‖ ^ 2 ≤
        ‖x k ω - x (N - 1) ω‖ ^ 2 + ρ k * (‖x k ω - xstar‖ ^ 2 + ‖x (N - 1) ω - xstar‖ ^ 2) +
          σSq k - v_cond ω at h_mm
      linarith
    have h_xk_sq_int : Integrable (fun ω ↦ ‖x k ω - xstar‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm
        (hxk_lp.sub (memLp_const xstar)).aestronglyMeasurable).mp (hxk_lp.sub (memLp_const xstar))
    have h_xNm1_sq_int : Integrable (fun ω ↦ ‖x (N - 1) ω - xstar‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm
        (hx_Nm1_lp.sub (memLp_const xstar)).aestronglyMeasurable).mp
        (hx_Nm1_lp.sub (memLp_const xstar))
    have h_cen_sq_int : Integrable (fun ω ↦ ‖T k ω (x k ω) - S k (x k ω)‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm h_cen_lp.aestronglyMeasurable).mp h_cen_lp
    have h_cov_int : Integrable (fun ω ↦
        ⟪T_det (x (N - 1) ω), T k ω (x k ω) - S k (x k ω)⟫_ℝ) P :=
      integrable_inner_of_memLp hTx_lp h_cen_lp
    have h_lb_int : Integrable (fun ω ↦
        -(σSq k / 2) - (ρ k / 2) * (‖x k ω - xstar‖ ^ 2 + ‖x (N - 1) ω - xstar‖ ^ 2) +
          (1 / 2 : ℝ) * v_cond ω -
          (1 / 2 : ℝ) * ‖T k ω (x k ω) - S k (x k ω)‖ ^ 2 -
          ⟪S k (x k ω), T k ω (x k ω) - S k (x k ω)⟫_ℝ +
          ⟪T_det (x (N - 1) ω), T k ω (x k ω) - S k (x k ω)⟫_ℝ) P :=
      ((((((integrable_const _).sub ((h_xk_sq_int.add h_xNm1_sq_int).const_mul _)).add
        (hv_cond_int.1.const_mul _)).sub (h_cen_sq_int.const_mul _)).sub h_ortho_int).add
        h_cov_int)
    have h_int_lb := integral_mono h_lb_int (hQ_int k hk) h_pt_Q
    have h_lb_eval :
        ∫ ω, (-(σSq k / 2) - (ρ k / 2) * (‖x k ω - xstar‖ ^ 2 + ‖x (N - 1) ω - xstar‖ ^ 2) +
            (1 / 2 : ℝ) * v_cond ω -
            (1 / 2 : ℝ) * ‖T k ω (x k ω) - S k (x k ω)‖ ^ 2 -
            ⟪S k (x k ω), T k ω (x k ω) - S k (x k ω)⟫_ℝ +
            ⟪T_det (x (N - 1) ω), T k ω (x k ω) - S k (x k ω)⟫_ℝ) ∂P =
          -(σSq k / 2) -
            (ρ k / 2) * (∫ ω, ‖x k ω - xstar‖ ^ 2 ∂P + ∫ ω, ‖x (N - 1) ω - xstar‖ ^ 2 ∂P) +
            ∫ ω, ⟪T_det (x (N - 1) ω), T k ω (x k ω) - S k (x k ω)⟫_ℝ ∂P := by
      have ha5 := integral_add
        (((((integrable_const (-(σSq k / 2))).sub
          ((h_xk_sq_int.add h_xNm1_sq_int).const_mul (ρ k / 2))).add
          (hv_cond_int.1.const_mul (1 / 2 : ℝ))).sub
          (h_cen_sq_int.const_mul (1 / 2 : ℝ))).sub h_ortho_int)
        h_cov_int
      have ha4 := integral_sub
        ((((integrable_const (-(σSq k / 2))).sub
          ((h_xk_sq_int.add h_xNm1_sq_int).const_mul (ρ k / 2))).add
          (hv_cond_int.1.const_mul (1 / 2 : ℝ))).sub
          (h_cen_sq_int.const_mul (1 / 2 : ℝ)))
        h_ortho_int
      have ha3 := integral_sub
        (((integrable_const (-(σSq k / 2))).sub
          ((h_xk_sq_int.add h_xNm1_sq_int).const_mul (ρ k / 2))).add
          (hv_cond_int.1.const_mul (1 / 2 : ℝ)))
        (h_cen_sq_int.const_mul (1 / 2 : ℝ))
      have ha2 := integral_add
        ((integrable_const (-(σSq k / 2))).sub
          ((h_xk_sq_int.add h_xNm1_sq_int).const_mul (ρ k / 2)))
        (hv_cond_int.1.const_mul (1 / 2 : ℝ))
      have ha1 := integral_sub (integrable_const (-(σSq k / 2)))
        ((h_xk_sq_int.add h_xNm1_sq_int).const_mul (ρ k / 2))
      dsimp only [Pi.add_apply, Pi.sub_apply] at ha5 ha4 ha3 ha2 ha1
      have hc : ∫ _ : Ω, -(σSq k / 2) ∂P = -(σSq k / 2) := by
        rw [integral_const, probReal_univ, one_smul]
      have hm1 : ∫ ω, (ρ k / 2) * (‖x k ω - xstar‖ ^ 2 + ‖x (N - 1) ω - xstar‖ ^ 2) ∂P =
          (ρ k / 2) * (∫ ω, ‖x k ω - xstar‖ ^ 2 ∂P + ∫ ω, ‖x (N - 1) ω - xstar‖ ^ 2 ∂P) := by
        rw [integral_const_mul, integral_add h_xk_sq_int h_xNm1_sq_int]
      have hm2 : ∫ ω, (1 / 2 : ℝ) * v_cond ω ∂P = (1 / 2 : ℝ) * νSq := by
        rw [integral_const_mul, hv_cond_int.2]
      have hm3 : ∫ ω, (1 / 2 : ℝ) * ‖T k ω (x k ω) - S k (x k ω)‖ ^ 2 ∂P = (1 / 2 : ℝ) * νSq := by
        rw [integral_const_mul]
      rw [ha5, ha4, ha3, ha2, ha1, hc, hm1, hm2, hm3, h_ortho_zero]
      ring
    have hρ_nn : 0 ≤ ρ k := hcond.rho_nonneg k hkM
    nlinarith
  have h_sum_ub :
      -4 * ∑ k ∈ Finset.range (N - 1), aCoeff N k * ∫ ω, quadQ N (fun j ↦ T j ω) T_det x₀ k ∂P ≤
        6 * (∑ k ∈ Finset.range (N - 1), aCoeff N k * σSq k) +
          12 * Msq * (∑ k ∈ Finset.range (N - 1), aCoeff N k * ρ k) +
          3 * R * Msq * (∑ k ∈ Finset.range (N - 1), aCoeff N k) := by
    have h_term : ∀ k ∈ Finset.range (N - 1),
        aCoeff N k * (-4 * ∫ ω, quadQ N (fun j ↦ T j ω) T_det x₀ k ∂P) ≤
          6 * (aCoeff N k * σSq k) + 12 * Msq * (aCoeff N k * ρ k) +
            3 * R * Msq * aCoeff N k := fun k hk ↦ by
      have hk_lt : k + 1 < N := by rw [Finset.mem_range] at hk; omega
      have ha_nn : 0 ≤ aCoeff N k := (aCoeff_pos hk_lt).le
      have hq := hQ_lb k hk
      nlinarith [mul_le_mul_of_nonneg_left (show -4 * ∫ ω, quadQ N (fun j ↦ T j ω) T_det x₀ k ∂P ≤
        6 * σSq k + 12 * ρ k * Msq + 3 * R * Msq by linarith) ha_nn]
    have h_sum := Finset.sum_le_sum h_term
    have h_sum_neg :
        ∑ k ∈ Finset.range (N - 1),
            aCoeff N k * (-4 * ∫ ω, quadQ N (fun j ↦ T j ω) T_det x₀ k ∂P) =
          -4 * ∑ k ∈ Finset.range (N - 1),
            aCoeff N k * ∫ ω, quadQ N (fun j ↦ T j ω) T_det x₀ k ∂P := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h_rhs_split :
        ∑ k ∈ Finset.range (N - 1),
            (6 * (aCoeff N k * σSq k) + 12 * Msq * (aCoeff N k * ρ k) +
              3 * R * Msq * aCoeff N k) =
          6 * (∑ k ∈ Finset.range (N - 1), aCoeff N k * σSq k) +
            12 * Msq * (∑ k ∈ Finset.range (N - 1), aCoeff N k * ρ k) +
            3 * R * Msq * (∑ k ∈ Finset.range (N - 1), aCoeff N k) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum]
    linarith
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun s hs ↦
    hcond.rho_nonneg s (lt_of_lt_of_le (Finset.mem_range.mp hs) hMN)
  have hσ_nn : 0 ≤ ∑ s ∈ Finset.range (N - 1), σSq s := Finset.sum_nonneg fun s hs ↦
    hcond.sigmaSq_nonneg s (lt_of_lt_of_le (Finset.mem_range.mp hs) hMN)
  have hMsq_nn : 0 ≤ Msq := mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) hσ_nn)
  have h_a_rho : ∑ k ∈ Finset.range (N - 1), aCoeff N k * ρ k ≤ R := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lt : k + 1 < N := by rw [Finset.mem_range] at hk; omega
    have hkM : k < M := lt_of_lt_of_le (by omega) hMN
    exact mul_le_of_le_one_left (hcond.rho_nonneg k hkM) (aCoeff_le_one hk_lt)
  have h_sum_a : ∑ k ∈ Finset.range (N - 1), aCoeff N k ≤ 1 := by
    rw [sum_aCoeff hN]
    have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith
  have h_D_sq : 4 * ‖x₀ - xstar‖ ^ 2 / (N : ℝ) ^ 2 ≤ 4 * D ^ 2 / (N : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hD 2
    gcongr
  have h_tail :
      12 * Msq * (∑ k ∈ Finset.range (N - 1), aCoeff N k * ρ k) +
          3 * R * Msq * (∑ k ∈ Finset.range (N - 1), aCoeff N k) ≤
        15 * R * Msq := by
    nlinarith [mul_le_mul_of_nonneg_left h_a_rho (by linarith : 0 ≤ 12 * Msq),
      mul_le_mul_of_nonneg_left h_sum_a (by positivity : 0 ≤ 3 * R * Msq)]
  have h_Msq_eq : 15 * R * Msq =
      15 * R * Real.exp R * (D ^ 2 + ∑ k ∈ Finset.range (N - 1), σSq k) := by
    dsimp only [Msq]
    ring
  linarith [h_int_pt, h_rhs_eq, h_sum_ub, h_D_sq, h_tail, h_Msq_eq]

/-- Outer convergence bound for `sDualOHM` under `IsRandomOperatorCond`, obtained as the
`ρ ≡ 0` special case of `thm_outer_fixed_point`. -/
theorem thm_fixed_point {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} {M N : ℕ}
    {T : ℕ → Ω → H → H} {T_det : H → H} {x₀ xstar : H} {σSq : ℕ → ℝ} {D : ℝ}
    (hN : 2 ≤ N) (hLip : LipschitzWith 1 T_det) (hfix : T_det xstar = xstar)
    (hD : ‖x₀ - xstar‖ ≤ D)
    (hcond : IsRandomOperatorCond P m M T T_det σSq) (hMN : N - 1 ≤ M) :
    ∫ ω, ‖sDualOHM N T x₀ (N - 1) ω - T_det (sDualOHM N T x₀ (N - 1) ω)‖ ^ 2 ∂P ≤
      4 * D ^ 2 / (N : ℝ) ^ 2 +
        6 * ∑ k ∈ Finset.range (N - 1), aCoeff N k * σSq k := by
  have h := thm_outer_fixed_point hN hLip hfix hD
    (hcond.toIsGenRandomOperatorCond xstar) hMN
  simpa only [Finset.sum_const_zero, mul_zero, zero_mul, add_zero] using h

/-- Outer operator-norm convergence bound for monotone `L`-Lipschitz operators via resolvent
outer iteration `T_det = J_{α F}` and terminal evaluation `yN = T (N - 1) (x (N - 1))`. -/
theorem cor_outer_monotone {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} {M N : ℕ}
    {T : ℕ → Ω → H → H} {F : H → H} {x₀ xstar : H} {ρ σSq : ℕ → ℝ} {L α D : ℝ}
    (hN : 2 ≤ N) (hL : 0 < L) (hmono : IsMonotoneOperator F) (hFLip : LipschitzWith L.toNNReal F)
    (hFstar : F xstar = 0) (hα0 : 0 < α) (hαL : α ≤ 1 / L) (hD : ‖x₀ - xstar‖ ≤ D)
    (hcond : IsGenRandomOperatorCond P m M T
      (MonotoneOperator.resolvent (MonotoneOperator.ofFun F) α) xstar ρ σSq)
    (hMN : N ≤ M) :
    let yN := fun ω ↦ T (N - 1) ω (sDualOHM N T x₀ (N - 1) ω)
    let R : ℝ := ∑ k ∈ Finset.range N, ρ k
    ∫ ω, ‖F (yN ω)‖ ^ 2 ∂P ≤
      8 * D ^ 2 / (α ^ 2 * (N : ℝ) ^ 2) +
        (24 / α ^ 2) * ∑ k ∈ Finset.range N, σSq k / ((N : ℝ) - k) ^ 2 +
        (30 / α ^ 2) * R * Real.exp R * (D ^ 2 + ∑ k ∈ Finset.range N, σSq k) := by
  intro yN R
  let T_det := MonotoneOperator.resolvent (MonotoneOperator.ofFun F) α
  let x := sDualOHM N T x₀
  let R' : ℝ := ∑ k ∈ Finset.range (N - 1), ρ k
  let Msq' : ℝ := Real.exp R' * (D ^ 2 + ∑ k ∈ Finset.range (N - 1), σSq k)
  let Msq : ℝ := Real.exp R * (D ^ 2 + ∑ k ∈ Finset.range N, σSq k)
  have hFmax : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun F) :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hmono hFLip.continuous
  have hTLip : LipschitzWith 1 T_det :=
    (hFmax.isFirmlyNonexpansive_resolvent hα0).lipschitzWith_one
  have hTfix : T_det xstar = xstar :=
    (hFmax.isFixedPt_resolvent_iff hα0).mpr (by simpa [MonotoneOperator.zeroSet_ofFun] using hFstar)
  have hF_res : ∀ u : H, F (T_det u) = α⁻¹ • (u - T_det u) := fun u ↦ by
    obtain ⟨v, hv, heq⟩ := hFmax.resolvent_spec hα0 u
    rw [MonotoneOperator.mem_ofFun_iff] at hv
    rw [hv] at heq
    have hsub : α • F (T_det u) = u - T_det u := eq_sub_of_add_eq' heq
    rw [← hsub, inv_smul_smul₀ hα0.ne']
  have hF_res_sq : ∀ u : H, ‖F (T_det u)‖ ^ 2 = (1 / α ^ 2) * ‖u - T_det u‖ ^ 2 := fun u ↦ by
    rw [hF_res u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα0), mul_pow, inv_pow,
      one_div]
  have hx_Nm1_meas : Measurable (x (N - 1)) :=
    (measurable_sDualOHM fun i hi ↦
      hcond.jointly_meas i (lt_of_lt_of_le hi (by omega))).mono
      (iSup₂_le fun i hi ↦ hcond.hm_le i (lt_of_lt_of_le hi (by omega))) le_rfl
  have hx_Nm1_lp : MemLp (x (N - 1)) 2 P :=
    memLp_sDualOHM hN hTfix hcond (by omega) (by omega)
  have hTx_lp : MemLp (fun ω ↦ T_det (x (N - 1) ω)) 2 P :=
    memLp_comp_lipschitz hTLip hTfix hx_Nm1_meas hx_Nm1_lp
  have hNm1_M : N - 1 < M := by omega
  have hy_T_lp : MemLp (fun ω ↦ T (N - 1) ω (x (N - 1) ω)) 2 P :=
    memLp_sDualOHM_T hN hTfix hcond (by omega) hNm1_M
  have hy_meas : Measurable yN := by
    have hT_meas : Measurable (Function.uncurry (T (N - 1))) :=
      (hcond.jointly_meas (N - 1) hNm1_M).mono
        (MeasurableSpace.prod_mono (hcond.hm_le (N - 1) hNm1_M) le_rfl) le_rfl
    exact hT_meas.comp (measurable_id.prodMk hx_Nm1_meas)
  have hFy_lp : MemLp (fun ω ↦ F (yN ω)) 2 P := by
    have hF_meas : Measurable (fun ω ↦ F (yN ω)) := hFLip.continuous.measurable.comp hy_meas
    have hy_sub_lp : MemLp (fun ω ↦ L * ‖yN ω - xstar‖) 2 P :=
      (hy_T_lp.sub (memLp_const xstar)).norm.const_mul L
    refine hy_sub_lp.mono' hF_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hdist := hFLip.dist_le_mul (yN ω) xstar
    rw [hFstar, dist_zero_right, dist_eq_norm, Real.coe_toNNReal L hL.le] at hdist
    exact hdist
  have hFy_sq_int : Integrable (fun ω ↦ ‖F (yN ω)‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hFy_lp.aestronglyMeasurable).mp hFy_lp
  obtain ⟨h_err_lp, h_err_bd⟩ := memLp_and_bias_sDualOHM_T hN hTLip hTfix hcond (by omega) hNm1_M
  have h_res_lp : MemLp (fun ω ↦ x (N - 1) ω - T_det (x (N - 1) ω)) 2 P := hx_Nm1_lp.sub hTx_lp
  have h_res_sq_int : Integrable (fun ω ↦ ‖x (N - 1) ω - T_det (x (N - 1) ω)‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm h_res_lp.aestronglyMeasurable).mp h_res_lp
  have h_err_sq_int : Integrable (fun ω ↦ ‖yN ω - T_det (x (N - 1) ω)‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm h_err_lp.aestronglyMeasurable).mp h_err_lp
  have h_pt : ∀ ω, ‖F (yN ω)‖ ^ 2 ≤
      (2 / α ^ 2) * ‖x (N - 1) ω - T_det (x (N - 1) ω)‖ ^ 2 +
        (2 * L ^ 2) * ‖yN ω - T_det (x (N - 1) ω)‖ ^ 2 := fun ω ↦ by
    have hsplit : F (yN ω) = (F (yN ω) - F (T_det (x (N - 1) ω))) + F (T_det (x (N - 1) ω)) := by
      abel
    have hsq : ‖F (yN ω)‖ ^ 2 ≤
        2 * ‖F (yN ω) - F (T_det (x (N - 1) ω))‖ ^ 2 + 2 * ‖F (T_det (x (N - 1) ω))‖ ^ 2 := by
      have htri : ‖F (yN ω)‖ ≤
          ‖F (yN ω) - F (T_det (x (N - 1) ω))‖ + ‖F (T_det (x (N - 1) ω))‖ := by
        calc
          ‖F (yN ω)‖ = ‖(F (yN ω) - F (T_det (x (N - 1) ω))) + F (T_det (x (N - 1) ω))‖ := by
              rw [← hsplit]
          _ ≤ ‖F (yN ω) - F (T_det (x (N - 1) ω))‖ + ‖F (T_det (x (N - 1) ω))‖ := norm_add_le _ _
      have hsq_tri := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖F (yN ω) - F (T_det (x (N - 1) ω))‖ - ‖F (T_det (x (N - 1) ω))‖)]
    have hFlip_bd : ‖F (yN ω) - F (T_det (x (N - 1) ω))‖ ^ 2 ≤
        L ^ 2 * ‖yN ω - T_det (x (N - 1) ω)‖ ^ 2 := by
      have hdist := hFLip.dist_le_mul (yN ω) (T_det (x (N - 1) ω))
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL.le] at hdist
      calc
        ‖F (yN ω) - F (T_det (x (N - 1) ω))‖ ^ 2
            ≤ (L * ‖yN ω - T_det (x (N - 1) ω)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
        _ = L ^ 2 * ‖yN ω - T_det (x (N - 1) ω)‖ ^ 2 := by ring
    rw [hF_res_sq] at hsq
    have heq2 : 2 * ((1 / α ^ 2) * ‖x (N - 1) ω - T_det (x (N - 1) ω)‖ ^ 2) =
        (2 / α ^ 2) * ‖x (N - 1) ω - T_det (x (N - 1) ω)‖ ^ 2 := by ring
    nlinarith
  have h_int_mono := integral_mono hFy_sq_int
    ((h_res_sq_int.const_mul (2 / α ^ 2)).add (h_err_sq_int.const_mul (2 * L ^ 2))) h_pt
  dsimp only [Pi.add_apply] at h_int_mono
  rw [integral_add (h_res_sq_int.const_mul (2 / α ^ 2)) (h_err_sq_int.const_mul (2 * L ^ 2)),
    integral_const_mul, integral_const_mul] at h_int_mono
  have h_outer := thm_outer_fixed_point hN hTLip hTfix hD hcond (by omega : N - 1 ≤ M)
  have h_mom : ∫ ω, ‖x (N - 1) ω - xstar‖ ^ 2 ∂P ≤ Msq :=
    iterate_moment_bound_exp hN hTfix hD hcond (j := N - 1) (M' := N) (by omega) (by omega) hMN
  have h_err_le : ∫ ω, ‖yN ω - T_det (x (N - 1) ω)‖ ^ 2 ∂P ≤
      2 * ρ (N - 1) * Msq + σSq (N - 1) := by
    have hρ_last : 0 ≤ ρ (N - 1) := hcond.rho_nonneg (N - 1) hNm1_M
    exact h_err_bd.trans (add_le_add (mul_le_mul_of_nonneg_left h_mom
      (mul_nonneg zero_le_two hρ_last)) le_rfl)
  have h_sum_split_ρ : R = R' + ρ (N - 1) := by
    dsimp only [R, R']
    have hN_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    conv_lhs => rw [hN_eq, Finset.sum_range_succ]
  have h_sum_split_σ : ∑ k ∈ Finset.range N, σSq k =
      (∑ k ∈ Finset.range (N - 1), σSq k) + σSq (N - 1) := by
    have hN_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    conv_lhs => rw [hN_eq, Finset.sum_range_succ]
  have hR'_nn : 0 ≤ R' := Finset.sum_nonneg fun k hk ↦
    hcond.rho_nonneg k (lt_of_lt_of_le (Finset.mem_range.mp hk) (by omega))
  have hρ_last_nn : 0 ≤ ρ (N - 1) := hcond.rho_nonneg (N - 1) hNm1_M
  have hσ'_nn : 0 ≤ ∑ k ∈ Finset.range (N - 1), σSq k := Finset.sum_nonneg fun k hk ↦
    hcond.sigmaSq_nonneg k (lt_of_lt_of_le (Finset.mem_range.mp hk) (by omega))
  have hσ_last_nn : 0 ≤ σSq (N - 1) := hcond.sigmaSq_nonneg (N - 1) hNm1_M
  have hMsq_le : Msq' ≤ Msq := by
    dsimp only [Msq', Msq]
    have h_exp : Real.exp R' ≤ Real.exp R := Real.exp_le_exp.mpr (by linarith)
    have h_sum : D ^ 2 + ∑ k ∈ Finset.range (N - 1), σSq k ≤
        D ^ 2 + ∑ k ∈ Finset.range N, σSq k := by linarith
    exact mul_le_mul h_exp h_sum (add_nonneg (sq_nonneg _) hσ'_nn) (Real.exp_pos _).le
  have hMsq_nn : 0 ≤ Msq :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) (by linarith))
  have hL_sq : L ^ 2 ≤ 1 / α ^ 2 := by
    have hαL1 : α * L ≤ 1 := (le_div_iff₀ hL).mp hαL
    have hL_le : L ≤ 1 / α := (le_div_iff₀' hα0).mpr hαL1
    have h1 : L ^ 2 ≤ (1 / α) ^ 2 := pow_le_pow_left₀ hL.le hL_le 2
    simpa only [one_div, inv_pow] using h1
  have h_sum_σ_bound :
      (2 / α ^ 2) * (6 * ∑ k ∈ Finset.range (N - 1), aCoeff N k * σSq k) +
          (2 * L ^ 2) * σSq (N - 1) ≤
        (24 / α ^ 2) * ∑ k ∈ Finset.range N, σSq k / ((N : ℝ) - k) ^ 2 := by
    have hN_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    have h_split :
        ∑ k ∈ Finset.range N, σSq k / ((N : ℝ) - k) ^ 2 =
          (∑ k ∈ Finset.range (N - 1), σSq k / ((N : ℝ) - k) ^ 2) +
            σSq (N - 1) / ((N : ℝ) - ((N - 1 : ℕ) : ℝ)) ^ 2 := by
      conv_lhs => arg 1; rw [hN_eq]
      rw [Finset.sum_range_succ]
    have h_last_den : ((N : ℝ) - ((N - 1 : ℕ) : ℝ)) ^ 2 = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      ring
    rw [h_split, h_last_den, div_one, mul_add]
    have h_pref :
        (2 / α ^ 2) * (6 * ∑ k ∈ Finset.range (N - 1), aCoeff N k * σSq k) ≤
          (24 / α ^ 2) * ∑ k ∈ Finset.range (N - 1), σSq k / ((N : ℝ) - k) ^ 2 := by
      rw [show (2 / α ^ 2) * (6 * ∑ k ∈ Finset.range (N - 1), aCoeff N k * σSq k) =
        ∑ k ∈ Finset.range (N - 1), (12 / α ^ 2) * aCoeff N k * σSq k by
        rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_lt : k + 1 < N := by rw [Finset.mem_range] at hk; omega
      have hσk_nn : 0 ≤ σSq k :=
        hcond.sigmaSq_nonneg k (lt_of_lt_of_le (Finset.mem_range.mp hk) (by omega))
      have ha_bd := aCoeff_le_two_div_sq hk_lt
      have h1 : (12 / α ^ 2) * aCoeff N k ≤ (24 / α ^ 2) / ((N : ℝ) - k) ^ 2 := by
        calc
          (12 / α ^ 2) * aCoeff N k ≤ (12 / α ^ 2) * (2 / ((N : ℝ) - k) ^ 2) :=
            mul_le_mul_of_nonneg_left ha_bd (by positivity)
          _ = (24 / α ^ 2) / ((N : ℝ) - k) ^ 2 := by ring
      calc
        (12 / α ^ 2) * aCoeff N k * σSq k
            ≤ ((24 / α ^ 2) / ((N : ℝ) - k) ^ 2) * σSq k := mul_le_mul_of_nonneg_right h1 hσk_nn
        _ = (24 / α ^ 2) * (σSq k / ((N : ℝ) - k) ^ 2) := by ring
    have h_suf : (2 * L ^ 2) * σSq (N - 1) ≤ (24 / α ^ 2) * σSq (N - 1) := by
      have hL24 : 2 * L ^ 2 ≤ 24 / α ^ 2 := by
        calc
          2 * L ^ 2 ≤ 2 * (1 / α ^ 2) := mul_le_mul_of_nonneg_left hL_sq zero_le_two
          _ = 2 / α ^ 2 := by ring
          _ ≤ 24 / α ^ 2 := by gcongr; norm_num
      exact mul_le_mul_of_nonneg_right hL24 hσ_last_nn
    linarith
  have h_R_bound :
      (2 / α ^ 2) * (15 * R' * Msq') + (2 * L ^ 2) * (2 * ρ (N - 1) * Msq) ≤
        (30 / α ^ 2) * R * Msq := by
    have h1 : (2 / α ^ 2) * (15 * R' * Msq') ≤ (30 / α ^ 2) * R' * Msq := by
      calc
        (2 / α ^ 2) * (15 * R' * Msq') = (30 / α ^ 2) * (R' * Msq') := by ring
        _ ≤ (30 / α ^ 2) * (R' * Msq) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMsq_le hR'_nn) (by positivity)
        _ = (30 / α ^ 2) * R' * Msq := by ring
    have h2 : (2 * L ^ 2) * (2 * ρ (N - 1) * Msq) ≤ (30 / α ^ 2) * ρ (N - 1) * Msq := by
      have hL30 : 4 * L ^ 2 ≤ 30 / α ^ 2 := by
        calc
          4 * L ^ 2 ≤ 4 * (1 / α ^ 2) := mul_le_mul_of_nonneg_left hL_sq (by norm_num)
          _ = 4 / α ^ 2 := by ring
          _ ≤ 30 / α ^ 2 := by gcongr; norm_num
      calc
        (2 * L ^ 2) * (2 * ρ (N - 1) * Msq) = (4 * L ^ 2) * (ρ (N - 1) * Msq) := by ring
        _ ≤ (30 / α ^ 2) * (ρ (N - 1) * Msq) :=
          mul_le_mul_of_nonneg_right hL30 (mul_nonneg hρ_last_nn hMsq_nn)
        _ = (30 / α ^ 2) * ρ (N - 1) * Msq := by ring
    calc
      (2 / α ^ 2) * (15 * R' * Msq') + (2 * L ^ 2) * (2 * ρ (N - 1) * Msq)
          ≤ (30 / α ^ 2) * R' * Msq + (30 / α ^ 2) * ρ (N - 1) * Msq := add_le_add h1 h2
      _ = (30 / α ^ 2) * (R' + ρ (N - 1)) * Msq := by ring
      _ = (30 / α ^ 2) * R * Msq := by rw [← h_sum_split_ρ]
  have h_comb :
      (2 / α ^ 2) * ∫ ω, ‖x (N - 1) ω - T_det (x (N - 1) ω)‖ ^ 2 ∂P +
          (2 * L ^ 2) * ∫ ω, ‖yN ω - T_det (x (N - 1) ω)‖ ^ 2 ∂P ≤
        8 * D ^ 2 / (α ^ 2 * (N : ℝ) ^ 2) +
          (24 / α ^ 2) * ∑ k ∈ Finset.range N, σSq k / ((N : ℝ) - k) ^ 2 +
          (30 / α ^ 2) * R * Msq := by
    have h_t1 := mul_le_mul_of_nonneg_left h_outer (by positivity : (0 : ℝ) ≤ 2 / α ^ 2)
    have h_t2 := mul_le_mul_of_nonneg_left h_err_le (by positivity : (0 : ℝ) ≤ 2 * L ^ 2)
    have h_t1_rw :
        (2 / α ^ 2) * (4 * D ^ 2 / (N : ℝ) ^ 2 +
            6 * ∑ k ∈ Finset.range (N - 1), aCoeff N k * σSq k +
            15 * R' * Real.exp R' * (D ^ 2 + ∑ k ∈ Finset.range (N - 1), σSq k)) =
          8 * D ^ 2 / (α ^ 2 * (N : ℝ) ^ 2) +
            (2 / α ^ 2) * (6 * ∑ k ∈ Finset.range (N - 1), aCoeff N k * σSq k) +
            (2 / α ^ 2) * (15 * R' * Msq') := by
      dsimp only [Msq']
      ring
    have h_t2_rw :
        (2 * L ^ 2) * (2 * ρ (N - 1) * Msq + σSq (N - 1)) =
          (2 * L ^ 2) * (2 * ρ (N - 1) * Msq) + (2 * L ^ 2) * σSq (N - 1) := by
      ring
    linarith [h_t1, h_t2, h_t1_rw, h_t2_rw, h_sum_σ_bound, h_R_bound]
  have h_Msq_eq :
      (30 / α ^ 2) * R * Msq =
        (30 / α ^ 2) * R * Real.exp R * (D ^ 2 + ∑ k ∈ Finset.range N, σSq k) := by
    dsimp only [Msq]
    ring
  exact h_int_mono.trans (h_comb.trans_eq (by rw [h_Msq_eq]))

end MainTheorems

end Papers.arxiv_2609_36033
