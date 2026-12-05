module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Pabon, Johannes Köhler, Revant
   Kasichainula, Marco Pavone, "Full-Order Safety for Nonlinear Reduced-Order MPC",
   arXiv:2610.19250 (v1), https://arxiv.org/abs/2610.19250v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19250.CoREMPC

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Closed-Loop Value Decrease and Nominal-State Convergence

Formalizes the value-decrease and nominal-state convergence analysis following Theorem 5
(Section IV, line 430) of Luis Pabon, Johannes Köhler, Revant Kasichainula, and Marco Pavone,
*Full-Order Safety for Nonlinear Reduced-Order MPC* (`arXiv:2610.19250v1`):
`core_mpc_candidate_cost_decrease`, `core_mpc_value_sequence_sum_le`,
`core_mpc_stageCost_tendsto_zero`, `core_mpc_measured_state_dist_lt`,
`nominal_state_tendsto_zero_of_stageCost_tendsto_zero`, and `core_mpc_nominal_state_tendsto_zero`.

## Main declarations

* `Papers.arxiv_2610_19250.core_mpc_candidate_cost_decrease`,
  `Papers.arxiv_2610_19250.core_mpc_value_sequence_sum_le`,
  `Papers.arxiv_2610_19250.core_mpc_stageCost_tendsto_zero`,
  `Papers.arxiv_2610_19250.core_mpc_measured_state_dist_lt`,
  `Papers.arxiv_2610_19250.nominal_state_tendsto_zero_of_stageCost_tendsto_zero`,
  `Papers.arxiv_2610_19250.core_mpc_nominal_state_tendsto_zero`.

## Source correspondence

* `arxiv_source.tex` (`arXiv:2610.19250v1`), Section IV
  `\label{sec:core_mpc}` (line 430).

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2610_19250
open Matrix Set MeasureTheory
open scoped InnerProductSpace

/-! ### 5. Value-Decrease and Asymptotic Convergence Argument (`\label{sec:core_mpc}`, line 430) -/
section ValueDecrease
private lemma shiftAndAppend_first_ae {Z U : Type*} (ℓ : Z → U → ℝ) {T δ : ℝ} (hδT : δ ≤ T)
    (z zTerm : ℝ → Z) (u uTerm : ℝ → U) :
    (fun τ ↦ ℓ (shiftAndAppendState T δ z zTerm τ) (shiftAndAppendInput T δ u uTerm τ))
      =ᵐ[volume.restrict (uIoc 0 (T - δ))] fun τ ↦ ℓ (z (τ + δ)) (u (τ + δ)) := by
  rw [uIoc_of_le (sub_nonneg.mpr hδT), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  simp [shiftAndAppendState_of_le _ _ hτ.2.le, shiftAndAppendInput_of_lt _ _ hτ.2]

private lemma shiftAndAppend_second_eqOn {Z U : Type*} (ℓ : Z → U → ℝ) {T δ : ℝ} (hδ0 : 0 ≤ δ)
    {z zTerm : ℝ → Z} (u uTerm : ℝ → U) (hzTerm0 : zTerm 0 = z T) :
    EqOn (fun τ ↦ ℓ (shiftAndAppendState T δ z zTerm τ) (shiftAndAppendInput T δ u uTerm τ))
      (fun τ ↦ ℓ (zTerm (τ - (T - δ))) (uTerm (τ - (T - δ)))) (uIcc (T - δ) T) := by
  rw [uIcc_of_le (by linarith)]; intro τ hτ
  simp [shiftAndAppendState_of_ge hzTerm0 hτ.1, shiftAndAppendInput_of_ge _ _ hτ.1]

private lemma intervalIntegrable_shiftAndAppend {Z U : Type*} (ℓ : Z → U → ℝ) {T δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) {z zTerm : ℝ → Z} {u uTerm : ℝ → U} (hzTerm0 : zTerm 0 = z T)
    (hℓ_int : IntervalIntegrable (fun τ ↦ ℓ (z τ) (u τ)) volume 0 T)
    (hℓTerm_int : IntegrableOn (fun s ↦ ℓ (zTerm s) (uTerm s)) (Icc 0 δ)) :
    IntervalIntegrable
      (fun τ ↦ ℓ (shiftAndAppendState T δ z zTerm τ) (shiftAndAppendInput T δ u uTerm τ))
      volume 0 T := by
  have h0T : 0 ≤ T := hδ0.trans hδT
  have hint_δT : IntervalIntegrable (fun s ↦ ℓ (z s) (u s)) volume δ T :=
    hℓ_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le h0T]; exact ⟨hδ0, hδT⟩)
      (by rw [uIcc_of_le h0T]; exact ⟨h0T, le_rfl⟩))
  have hint_cand1 : IntervalIntegrable
      (fun τ ↦ ℓ (shiftAndAppendState T δ z zTerm τ) (shiftAndAppendInput T δ u uTerm τ))
      volume 0 (T - δ) := by
    have hcomp1 := hint_δT.comp_add_right δ
    rw [sub_self] at hcomp1
    exact hcomp1.congr_ae (shiftAndAppend_first_ae ℓ hδT z zTerm u uTerm).symm
  have hint_term : IntervalIntegrable (fun s ↦ ℓ (zTerm s) (uTerm s)) volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hδ0).mpr hℓTerm_int
  have hint_cand2 : IntervalIntegrable
      (fun τ ↦ ℓ (shiftAndAppendState T δ z zTerm τ) (shiftAndAppendInput T δ u uTerm τ))
      volume (T - δ) T := by
    have hcomp2 := hint_term.comp_sub_right (T - δ)
    rw [zero_add, add_sub_cancel] at hcomp2
    exact hcomp2.congr fun τ hτ ↦
      (shiftAndAppend_second_eqOn ℓ hδ0 u uTerm hzTerm0 (uIoc_subset_uIcc hτ)).symm
  exact hint_cand1.trans hint_cand2

/-- **Candidate cost-decrease inequality**: if $V_f$ satisfies
$DV_f(z) R(z, \kappa_f(\chi)) \le -\ell(z, \kappa_f(\chi))$ on $\mathcal{X}_f$, then
$J_T(z_{\mathrm{cand}}, u_{\mathrm{cand}}) \le J_T(z, u) - \int_0^\delta \ell(z(\tau), u(\tau))\,
\mathrm{d}\tau$. -/
theorem core_mpc_candidate_cost_decrease {Z U : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {R : Z → U → Z} {Xf : Set (Z × (Fin 2 → ℝ))} {κf : Z × (Fin 2 → ℝ) → U} {ℓ : Z → U → ℝ}
    {Vf : Z → ℝ} {T δ : ℝ} (hδ0 : 0 < δ) (hδT : δ ≤ T) {z zTerm : ℝ → Z} {ρTerm : ℝ → (Fin 2 → ℝ)}
    {u : ℝ → U} (hzTerm0 : zTerm 0 = z T)
    (hzTerm : IsROMTrajectory R (fun s ↦ κf (zTerm s, ρTerm s)) 0 δ zTerm)
    (hXfTerm : ∀ s ∈ Icc 0 δ, (zTerm s, ρTerm s) ∈ Xf)
    (hVf_diff : ∀ χ ∈ Xf, DifferentiableAt ℝ Vf χ.1)
    (hVf_lyap : ∀ χ ∈ Xf, fderiv ℝ Vf χ.1 (R χ.1 (κf χ)) ≤ -ℓ χ.1 (κf χ))
    (hℓ_int : IntervalIntegrable (fun τ ↦ ℓ (z τ) (u τ)) volume 0 T)
    (hℓTerm_int : IntegrableOn (fun s ↦ ℓ (zTerm s) (κf (zTerm s, ρTerm s))) (Icc 0 δ)) :
    coreMPCCost ℓ Vf T (shiftAndAppendState T δ z zTerm)
        (shiftAndAppendInput T δ u (fun s ↦ κf (zTerm s, ρTerm s))) ≤
      coreMPCCost ℓ Vf T z u - ∫ τ in (0 : ℝ)..δ, ℓ (z τ) (u τ) := by
  let uTerm : ℝ → U := fun s ↦ κf (zTerm s, ρTerm s)
  let zCand := shiftAndAppendState T δ z zTerm; let uCand := shiftAndAppendInput T δ u uTerm
  have h0T : 0 ≤ T := hδ0.le.trans hδT
  have h1_ae := shiftAndAppend_first_ae ℓ hδT z zTerm u uTerm
  have h1_eq : (∫ τ in (0 : ℝ)..(T - δ), ℓ (zCand τ) (uCand τ)) = ∫ s in δ..T, ℓ (z s) (u s) := by
    rw [intervalIntegral.integral_congr_ae_restrict h1_ae,
      intervalIntegral.integral_comp_add_right fun s ↦ ℓ (z s) (u s), zero_add, sub_add_cancel]
  have h2_congr := shiftAndAppend_second_eqOn ℓ hδ0.le u uTerm hzTerm0
  have h2_eq : (∫ τ in (T - δ)..T, ℓ (zCand τ) (uCand τ)) =
      ∫ s in (0 : ℝ)..δ, ℓ (zTerm s) (uTerm s) := by
    rw [intervalIntegral.integral_congr h2_congr,
      intervalIntegral.integral_comp_sub_right fun s ↦ ℓ (zTerm s) (uTerm s),
      sub_self, sub_sub_cancel]
  have hint_δT : IntervalIntegrable (fun s ↦ ℓ (z s) (u s)) volume δ T :=
    hℓ_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le h0T]; exact ⟨hδ0.le, hδT⟩)
      (by rw [uIcc_of_le h0T]; exact ⟨h0T, le_rfl⟩))
  have hint_0δ : IntervalIntegrable (fun s ↦ ℓ (z s) (u s)) volume 0 δ :=
    hℓ_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le h0T]; exact ⟨le_rfl, h0T⟩)
      (by rw [uIcc_of_le h0T]; exact ⟨hδ0.le, hδT⟩))
  have hint_cand1 : IntervalIntegrable (fun τ ↦ ℓ (zCand τ) (uCand τ)) volume 0 (T - δ) := by
    have hcomp1 := hint_δT.comp_add_right δ
    rw [sub_self] at hcomp1; exact hcomp1.congr_ae h1_ae.symm
  have hint_term : IntervalIntegrable (fun s ↦ ℓ (zTerm s) (uTerm s)) volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hδ0.le).mpr hℓTerm_int
  have hint_cand2 : IntervalIntegrable (fun τ ↦ ℓ (zCand τ) (uCand τ)) volume (T - δ) T := by
    have hcomp2 := hint_term.comp_sub_right (T - δ)
    rw [zero_add, add_sub_cancel] at hcomp2
    exact hcomp2.congr (fun τ hτ ↦ (h2_congr (uIoc_subset_uIcc hτ)).symm)
  have hsplit_cand := intervalIntegral.integral_add_adjacent_intervals hint_cand1 hint_cand2
  have hsplit_orig := intervalIntegral.integral_add_adjacent_intervals hint_0δ hint_δT
  have hVf_cont : ContinuousOn (fun s ↦ Vf (zTerm s)) (Icc 0 δ) := fun s hs ↦
    ContinuousAt.comp_continuousWithinAt (hVf_diff _ (hXfTerm s hs)).continuousAt
      (hzTerm.continuousOn s hs)
  have hVf_deriv : ∀ s ∈ Ico 0 δ, HasDerivWithinAt (fun t ↦ Vf (zTerm t))
      (fderiv ℝ Vf (zTerm s) (R (zTerm s) (uTerm s))) (Ioi s) s := fun s hs ↦
    ((hVf_diff _ (hXfTerm s (Ico_subset_Icc_self hs))).hasFDerivAt.comp_hasDerivWithinAt s
      (hzTerm.hasDerivWithinAt hs)).mono Ioi_subset_Ici_self
  have hftc := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico hδ0.le hVf_cont
    hVf_deriv hℓTerm_int.neg (fun s hs ↦ hVf_lyap _ (hXfTerm s (Ico_subset_Icc_self hs)))
  change Vf (zTerm δ) - Vf (zTerm 0) ≤ ∫ y in (0 : ℝ)..δ, -ℓ (zTerm y) (uTerm y) at hftc
  rw [intervalIntegral.integral_neg, hzTerm0] at hftc
  have hzCandT : shiftAndAppendState T δ z zTerm T = zTerm δ := by
    simp [shiftAndAppendState_of_gt _ _ (sub_lt_self T hδ0)]
  rw [coreMPCCost_def, coreMPCCost_def, ← hsplit_cand, h1_eq, h2_eq, hzCandT, ← hsplit_orig]
  linarith
/-- **Telescoping value-decrease sum and bounded measurement offset**: if
$V_{k+1} \le V_k - \ell_k$ and $V_k \ge 0$, then $\sum_{k=0}^{K-1} \ell_k \le V_0$, and along any
feasible sequence $(z_k, \rho_k, u_k)$, $\|z_{\mathrm{meas}, k} - z_k(0)\| < \bar{\rho}_0$. -/
theorem core_mpc_value_sequence_sum_le {X Z U J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Φ : Z → X} {R : Z → U → Z} {M : Z → U → Matrix (Fin 2) (Fin 2) ℝ} {b : Z → U → (Fin 2 → ℝ)}
    {ZSet : Set Z} {USet : Set U} {ρBar : Fin 2 → ℝ} {h : J → X → ℝ} {cPar cPerp : J → Z → ℝ}
    {Xf : Set (Z × (Fin 2 → ℝ))} {T : ℝ} (hT : 0 ≤ T) {V stageCost : ℕ → ℝ}
    (hV_nonneg : ∀ k, 0 ≤ V k) (hV_dec : ∀ k, V (k + 1) ≤ V k - stageCost k) (K : ℕ)
    {zMeas : ℕ → Z} {σ : ℕ → ℝ} {zPlan : ℕ → ℝ → Z} {ρPlan : ℕ → ℝ → (Fin 2 → ℝ)}
    {uPlan : ℕ → ℝ → U} (hFeas : ∀ k, IsFeasibleCoREPlan Φ R M b ZSet USet ρBar h cPar cPerp Xf T
      (zMeas k) (σ k) (zPlan k) (ρPlan k) (uPlan k)) :
    (∑ k ∈ Finset.range K, stageCost k ≤ V 0) ∧ ∀ k, ‖zMeas k - zPlan k 0‖ < ρBar 0 := by
  refine ⟨?_, fun k ↦ (hFeas k).2.2.1.1.trans_lt (((hFeas k).2.2.2.2.1 0 ⟨le_rfl, hT⟩).2.2 0).2⟩
  suffices htel : ∑ k ∈ Finset.range K, stageCost k + V K ≤ V 0 by linarith [hV_nonneg K]
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ]; linarith [hV_dec K]

/-- **Convergence of nonnegative stage costs to zero**: under $0 \le \ell_k$, $0 \le V_k$, and
$V_{k+1} \le V_k - \ell_k$, the stage costs $\ell_k \to 0$ as $k \to \infty$. -/
theorem core_mpc_stageCost_tendsto_zero {V stageCost : ℕ → ℝ}
    (hStage_nonneg : ∀ k, 0 ≤ stageCost k) (hV_nonneg : ∀ k, 0 ≤ V k)
    (hV_dec : ∀ k, V (k + 1) ≤ V k - stageCost k) :
    Filter.Tendsto stageCost Filter.atTop (nhds 0) := by
  have hsum : Summable stageCost := by
    refine summable_of_sum_range_le (c := V 0) hStage_nonneg fun K ↦ ?_
    suffices htel : ∑ k ∈ Finset.range K, stageCost k + V K ≤ V 0 by linarith [hV_nonneg K]
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ]; linarith [hV_dec K]
  exact hsum.tendsto_atTop_zero

/-- **Measurement-to-plan offset bound**: along any feasible CoRE-MPC sequence, the measured reduced
state $P x(t_k)$ stays strictly within $\bar{\rho}_0$ of $z_k^\star(0)$. -/
theorem core_mpc_measured_state_dist_lt {X Z U J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {P : X → Z} {Φ : Z → X} {R : Z → U → Z} {M : Z → U → Matrix (Fin 2) (Fin 2) ℝ}
    {b : Z → U → (Fin 2 → ℝ)} {ZSet : Set Z} {USet : Set U} {ρBar : Fin 2 → ℝ}
    {h : J → X → ℝ} {cPar cPerp : J → Z → ℝ} {Xf : Set (Z × (Fin 2 → ℝ))} {T δ : ℝ}
    (hT : 0 ≤ T) {x : ℝ → X} {σ : ℕ → ℝ} {zPlan : ℕ → ℝ → Z}
    {ρPlan : ℕ → ℝ → (Fin 2 → ℝ)} {uPlan : ℕ → ℝ → U}
    (hFeas : ∀ k : ℕ, IsFeasibleCoREPlan Φ R M b ZSet USet ρBar h cPar cPerp Xf T
      (P (x (k * δ))) (σ k) (zPlan k) (ρPlan k) (uPlan k)) (k : ℕ) :
    ‖P (x (k * δ)) - zPlan k 0‖ < ρBar 0 :=
  (hFeas k).2.2.1.1.trans_lt (((hFeas k).2.2.2.2.1 0 ⟨le_rfl, hT⟩).2.2 0).2

/-- **Convergence of initial nominal states from vanishing stage-cost integrals**: if $\mathcal{Z},
\mathcal{U}$ are compact, $R$ and $\ell$ are continuous on $\mathcal{Z} \times \mathcal{U}$,
$\ell \ge 0$ vanishes on $\mathcal{Z} \times \mathcal{U}$ only when $z = 0$ (positive definiteness),
and $\int_0^\delta \ell(z_k(\tau), u_k(\tau))\,\mathrm{d}\tau \to 0$, then $z_k(0) \to 0$ as
$k \to \infty$. -/
theorem nominal_state_tendsto_zero_of_stageCost_tendsto_zero {Z U : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [TopologicalSpace U]
    {R : Z → U → Z} {ℓ : Z → U → ℝ} {ZSet : Set Z} {USet : Set U} {T δ : ℝ}
    (hδ0 : 0 < δ) (hδT : δ ≤ T) (hZ_compact : IsCompact ZSet) (hU_compact : IsCompact USet)
    (hR_cont : ContinuousOn (Function.uncurry R) (ZSet ×ˢ USet))
    (hℓ_cont : ContinuousOn (Function.uncurry ℓ) (ZSet ×ˢ USet))
    (hℓ_nonneg : ∀ z ∈ ZSet, ∀ u ∈ USet, 0 ≤ ℓ z u)
    (hℓ_posDef : ∀ z ∈ ZSet, ∀ u ∈ USet, ℓ z u = 0 → z = 0)
    {zPlan : ℕ → ℝ → Z} {uPlan : ℕ → ℝ → U}
    (hz : ∀ k : ℕ, IsROMTrajectory R (uPlan k) 0 T (zPlan k))
    (hdom : ∀ k : ℕ, ∀ τ ∈ Icc 0 T, zPlan k τ ∈ ZSet ∧ uPlan k τ ∈ USet)
    (hℓ_int : ∀ k : ℕ, IntervalIntegrable (fun τ ↦ ℓ (zPlan k τ) (uPlan k τ)) volume 0 δ)
    (hStage : Filter.Tendsto (fun k ↦ ∫ τ in (0 : ℝ)..δ, ℓ (zPlan k τ) (uPlan k τ))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ zPlan k 0) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨CR, hCR⟩ := (hZ_compact.prod hU_compact).exists_bound_of_continuousOn hR_cont
  let MR : ℝ := max CR 0
  have hMR_nn : 0 ≤ MR := le_max_right CR 0
  have hMR : ∀ z ∈ ZSet, ∀ u ∈ USet, ‖R z u‖ ≤ MR :=
    fun z hz' u hu' ↦ (hCR (z, u) ⟨hz', hu'⟩).trans (le_max_left CR 0)
  have h0T : 0 ≤ T := hδ0.le.trans hδT
  let Zε : Set Z := ZSet ∩ {z : Z | ε / 2 ≤ ‖z‖}
  let Kε : Set (Z × U) := Zε ×ˢ USet
  have hZε_compact : IsCompact Zε :=
    hZ_compact.inter_right (isClosed_le continuous_const continuous_norm)
  have hKε_compact : IsCompact Kε := hZε_compact.prod hU_compact
  have hU_ne : USet.Nonempty := ⟨uPlan 0 0, (hdom 0 0 ⟨le_rfl, h0T⟩).2⟩
  by_cases hZε_ne : Zε.Nonempty
  · have hKε_ne : Kε.Nonempty := hZε_ne.prod hU_ne
    have hKε_sub : Kε ⊆ ZSet ×ˢ USet := Set.prod_mono Set.inter_subset_left Subset.rfl
    obtain ⟨pMin, hpMin_mem, hpMin_min⟩ :=
      hKε_compact.exists_isMinOn hKε_ne (hℓ_cont.mono hKε_sub)
    let m : ℝ := Function.uncurry ℓ pMin
    have hm_pos : 0 < m := by
      have hm_nn : 0 ≤ m := hℓ_nonneg pMin.1 hpMin_mem.1.1 pMin.2 hpMin_mem.2
      refine lt_of_le_of_ne hm_nn (fun hm0 ↦ ?_)
      have hz0 : pMin.1 = 0 := hℓ_posDef pMin.1 hpMin_mem.1.1 pMin.2 hpMin_mem.2 hm0.symm
      have hp_norm : ε / 2 ≤ ‖pMin.1‖ := hpMin_mem.1.2
      rw [hz0, norm_zero] at hp_norm; linarith
    let δ₁ : ℝ := min δ ((ε / 2) / (MR + 1))
    have hMR1_pos : 0 < MR + 1 := by linarith
    have hδ₁_pos : 0 < δ₁ := lt_min hδ0 (div_pos (half_pos hε) hMR1_pos)
    have hδ₁_le : δ₁ ≤ δ := min_le_left _ _
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hStage (δ₁ * m) (mul_pos hδ₁_pos hm_pos)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_zero_right]
    by_contra hge
    have hge' : ε ≤ ‖zPlan k 0‖ := not_lt.mp hge
    have hsub1 : Icc 0 δ₁ ⊆ Icc 0 T := Icc_subset_Icc le_rfl (hδ₁_le.trans hδT)
    have hseg := norm_image_sub_le_of_norm_deriv_right_le_segment
      ((hz k).continuousOn.mono hsub1)
      (fun s hs ↦ (hz k).hasDerivWithinAt (Ico_subset_Ico le_rfl (hδ₁_le.trans hδT) hs))
      (fun s hs ↦ hMR _ (hdom k s (hsub1 (Ico_subset_Icc_self hs))).1 _
        (hdom k s (hsub1 (Ico_subset_Icc_self hs))).2)
    have hlow : ∀ τ ∈ Icc 0 δ₁, m ≤ ℓ (zPlan k τ) (uPlan k τ) := by
      intro τ hτ
      have hdiff : ‖zPlan k τ - zPlan k 0‖ ≤ MR * (τ - 0) := hseg τ hτ
      have hMRδ₁ : MR * τ ≤ ε / 2 := by
        have h1 : MR * τ ≤ MR * δ₁ := mul_le_mul_of_nonneg_left hτ.2 hMR_nn
        have h2 : MR * δ₁ ≤ (MR + 1) * ((ε / 2) / (MR + 1)) := by
          have h3 : δ₁ ≤ (ε / 2) / (MR + 1) := min_le_right _ _
          nlinarith [div_nonneg (half_pos hε).le hMR1_pos.le]
        rw [mul_div_cancel₀ _ hMR1_pos.ne'] at h2
        linarith
      have htri : ‖zPlan k 0‖ ≤ ‖zPlan k τ‖ + ‖zPlan k τ - zPlan k 0‖ :=
        norm_le_insert (zPlan k τ) (zPlan k 0)
      have hz_norm : ε / 2 ≤ ‖zPlan k τ‖ := by linarith
      have hmem : (zPlan k τ, uPlan k τ) ∈ Kε :=
        ⟨⟨(hdom k τ (hsub1 hτ)).1, hz_norm⟩, (hdom k τ (hsub1 hτ)).2⟩
      exact isMinOn_iff.mp hpMin_min _ hmem
    have hint1 : IntervalIntegrable (fun τ ↦ ℓ (zPlan k τ) (uPlan k τ)) volume 0 δ₁ :=
      (hℓ_int k).mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hδ0.le]; exact ⟨le_rfl, hδ0.le⟩)
        (by rw [uIcc_of_le hδ0.le]; exact ⟨hδ₁_pos.le, hδ₁_le⟩))
    have hint2 : IntervalIntegrable (fun τ ↦ ℓ (zPlan k τ) (uPlan k τ)) volume δ₁ δ :=
      (hℓ_int k).mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hδ0.le]; exact ⟨hδ₁_pos.le, hδ₁_le⟩)
        (by rw [uIcc_of_le hδ0.le]; exact ⟨hδ0.le, le_rfl⟩))
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have hi1 : δ₁ * m ≤ ∫ τ in (0 : ℝ)..δ₁, ℓ (zPlan k τ) (uPlan k τ) := by
      have hmono := intervalIntegral.integral_mono_on hδ₁_pos.le intervalIntegrable_const hint1 hlow
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono
    have hi2 : 0 ≤ ∫ τ in δ₁..δ, ℓ (zPlan k τ) (uPlan k τ) :=
      intervalIntegral.integral_nonneg hδ₁_le fun τ hτ ↦
        hℓ_nonneg _ (hdom k τ ⟨hδ₁_pos.le.trans hτ.1, hτ.2.trans hδT⟩).1 _
          (hdom k τ ⟨hδ₁_pos.le.trans hτ.1, hτ.2.trans hδT⟩).2
    have hstage_lt : |∫ τ in (0 : ℝ)..δ, ℓ (zPlan k τ) (uPlan k τ)| < δ₁ * m := by
      simpa [Real.dist_eq] using hN k hk
    linarith [le_abs_self (∫ τ in (0 : ℝ)..δ, ℓ (zPlan k τ) (uPlan k τ))]
  · refine ⟨0, fun k _ ↦ ?_⟩
    rw [dist_zero_right]
    by_contra hge
    have hhalf : ε / 2 ≤ ‖zPlan k 0‖ := by linarith [not_lt.mp hge]
    exact hZε_ne ⟨zPlan k 0, (hdom k 0 ⟨le_rfl, h0T⟩).1, hhalf⟩

/-- **Full closed-loop value decrease, nominal-state convergence to the origin, and measurement
offset bound**: under the closed-loop CoRE-MPC hypotheses with compact $\mathcal{Z}, \mathcal{U}$,
continuous $M, R$ and positive-definite continuous stage cost $\ell$ on $\mathcal{Z} \times
\mathcal{U}$, nonnegative differentiable terminal cost $V_f$ satisfying $D V_f(z) R(z,
\kappa_f(\chi)) \le -\ell(z, \kappa_f(\chi))$ on $\mathcal{X}_f$, and optimal CoRE-MPC plans
$(z_k^\star, \rho_k^\star, u_k^\star)$ at each $t_k = k\delta$, the optimal value function
satisfies $V_T(P x(t_{k+1}), \sigma_{k+1}) \le V_T(P x(t_k), \sigma_k) - \int_0^\delta
\ell(z_k^\star(\tau), u_k^\star(\tau))\,\mathrm{d}\tau$, the planned nominal state converges
$z_k^\star(0) \to 0$ as $k \to \infty$, and $\|P x(t_k) - z_k^\star(0)\| < \bar{\rho}_0$ for
all $k \ge 0$. -/
theorem core_mpc_nominal_state_tendsto_zero {X Z U J : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [TopologicalSpace U] {P : X →L[ℝ] Z} {Φ : Z → X} {F : X → U → X} {R : Z → U → Z}
    (hPΦ : IsLeftInverseLifting P Φ) {ZSet : Set Z} {USet : Set U} {dBar T δ : ℝ}
    (hδ0 : 0 < δ) (hδT : δ ≤ T) (hZ_compact : IsCompact ZSet) (hU_compact : IsCompact USet)
    (hR_cont : ContinuousOn (Function.uncurry R) (ZSet ×ˢ USet)) {ρBar : Fin 2 → ℝ}
    {μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ} {h : J → X → ℝ} {cPar cPerp : J → Z → ℝ}
    {Xf : Set (Z × (Fin 2 → ℝ))} {κf : Z × (Fin 2 → ℝ) → U} {ℓ : Z → U → ℝ} {Vf : Z → ℝ}
    (hμPar_cont : ContinuousOn (Function.uncurry μPar) (ZSet ×ˢ USet))
    (hγParPerp_cont : ContinuousOn (Function.uncurry γParPerp) (ZSet ×ˢ USet))
    (hγPerpPar_cont : ContinuousOn (Function.uncurry γPerpPar) (ZSet ×ˢ USet))
    (hμPerp_cont : ContinuousOn (Function.uncurry μPerp) (ZSet ×ˢ USet))
    (hBounds : SatisfiesErrorBoundsOn P Φ F R ZSet USet dBar ρBar
      μPar γParPerp γPerpPar μPerp bPar bPerp)
    (hTight : SatisfiesTighteningConstants P Φ ZSet ρBar h cPar cPerp)
    (hTerm : SatisfiesTerminalIngredients Φ R (rateMatrix μPar γParPerp γPerpPar μPerp)
      (forcingVec bPar bPerp) ZSet USet ρBar h cPar cPerp Xf κf)
    (hℓ_cont : ContinuousOn (Function.uncurry ℓ) (ZSet ×ˢ USet))
    (hℓ_nonneg : ∀ z ∈ ZSet, ∀ u ∈ USet, 0 ≤ ℓ z u)
    (hℓ_posDef : ∀ z ∈ ZSet, ∀ u ∈ USet, ℓ z u = 0 → z = 0)
    (hVf_nonneg : ∀ χ ∈ Xf, 0 ≤ Vf χ.1) (hVf_diff : ∀ χ ∈ Xf, DifferentiableAt ℝ Vf χ.1)
    (hVf_lyap : ∀ χ ∈ Xf, fderiv ℝ Vf χ.1 (R χ.1 (κf χ)) ≤ -ℓ χ.1 (κf χ))
    {x : ℝ → X} {d : ℝ → X} {σ : ℕ → ℝ}
    {zPlan : ℕ → ℝ → Z} {ρPlan : ℕ → ℝ → (Fin 2 → ℝ)} {uPlan : ℕ → ℝ → U}
    (hInit_σ : ‖transverseError P Φ (x 0)‖ ≤ σ 0)
    (hOpt : ∀ k : ℕ, IsOptimalCoREPlan Φ R (rateMatrix μPar γParPerp γPerpPar μPerp)
      (forcingVec bPar bPerp) ZSet USet ρBar h cPar cPerp Xf ℓ Vf T
      (P (x (k * δ))) (σ k) (zPlan k) (ρPlan k) (uPlan k))
    (hAlg_σ : ∀ k : ℕ, σ (k + 1) = ρPlan k δ 1)
    (hx : ∀ t₁ ≥ 0, IsFOMTrajectory F (closedLoopInput δ uPlan) d dBar 0 t₁ x)
    (hΦ_diff : ∀ t ≥ 0, DifferentiableAt ℝ Φ (P (x t))) :
    (∀ k : ℕ, coreMPCValue Φ R (rateMatrix μPar γParPerp γPerpPar μPerp) (forcingVec bPar bPerp)
        ZSet USet ρBar h cPar cPerp Xf ℓ Vf T (P (x ((k + 1 : ℕ) * δ))) (σ (k + 1)) ≤
      coreMPCValue Φ R (rateMatrix μPar γParPerp γPerpPar μPerp) (forcingVec bPar bPerp)
        ZSet USet ρBar h cPar cPerp Xf ℓ Vf T (P (x (k * δ))) (σ k) -
        ∫ τ in (0 : ℝ)..δ, ℓ (zPlan k τ) (uPlan k τ)) ∧
    Filter.Tendsto (fun k ↦ zPlan k 0) Filter.atTop (nhds 0) ∧
    ∀ k : ℕ, ‖P (x (k * δ)) - zPlan k 0‖ < ρBar 0 := by
  have h0T : 0 ≤ T := hδ0.le.trans hδT
  obtain ⟨K, hK, hKbdd⟩ := exists_rateMatrix_bound_of_isCompact hZ_compact hU_compact
    hμPar_cont hγParPerp_cont hγPerpPar_cont hμPerp_cont
  have hFeas : ∀ k : ℕ, IsFeasibleCoREPlan Φ R (rateMatrix μPar γParPerp γPerpPar μPerp)
      (forcingVec bPar bPerp) ZSet USet ρBar h cPar cPerp Xf T
      (P (x (k * δ))) (σ k) (zPlan k) (ρPlan k) (uPlan k) := fun k ↦ (hOpt k).1
  have hcl := core_mpc_closed_loop_guarantees hPΦ hδ0 hδT hZ_compact hU_compact
    hμPar_cont hγParPerp_cont hγPerpPar_cont hμPerp_cont hBounds hTight hTerm hInit_σ
    ⟨_, _, _, by simpa using hFeas 0⟩ (fun k _ ↦ hFeas k) hAlg_σ hx hΦ_diff
  have htk_eq (k : ℕ) : (k : ℝ) * δ + δ = ((k + 1 : ℕ) : ℝ) * δ := by push_cast; ring
  have hx_step (k : ℕ) : IsFOMTrajectory F (fun t ↦ uPlan k (t - k * δ)) d dBar
      (k * δ) ((k + 1 : ℕ) * δ) x := by
    have hkx := hx (((k + 1 : ℕ) : ℝ) * δ) (by positivity)
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) * δ := by positivity
    refine ⟨hkx.continuousOn.mono (Icc_subset_Icc hk_nn le_rfl), fun t ht ↦ ?_,
      fun t ht ↦ hkx.norm_disturbance_le ⟨hk_nn.trans ht.1, ht.2⟩⟩
    have hderiv := hkx.hasDerivWithinAt ⟨hk_nn.trans ht.1, ht.2⟩
    rwa [closedLoopInput_apply_of_mem_Ico hδ0 uPlan ht] at hderiv
  have hV_dec : ∀ k : ℕ,
      coreMPCValue Φ R (rateMatrix μPar γParPerp γPerpPar μPerp) (forcingVec bPar bPerp)
        ZSet USet ρBar h cPar cPerp Xf ℓ Vf T (P (x ((k + 1 : ℕ) * δ))) (σ (k + 1)) ≤
      coreMPCValue Φ R (rateMatrix μPar γParPerp γPerpPar μPerp) (forcingVec bPar bPerp)
        ZSet USet ρBar h cPar cPerp Xf ℓ Vf T (P (x (k * δ))) (σ k) -
        ∫ τ in (0 : ℝ)..δ, ℓ (zPlan k τ) (uPlan k τ) := by
    intro k
    have hs := core_mpc_step_guarantee hPΦ hBounds hTight hδ0.le hδT (hFeas k) (hcl.1 k).2
      (by rw [htk_eq k]; exact hx_step k)
      (fun τ hτ ↦ hΦ_diff _ (by linarith [hτ.1, mul_nonneg (Nat.cast_nonneg k) hδ0.le]))
      ⟨K, hK, fun τ hτ ↦ hKbdd _
        ((hFeas k).2.2.2.2.1 τ (Icc_subset_Icc le_rfl hδT (Ico_subset_Icc_self hτ))).1 _
        ((hFeas k).2.2.2.2.1 τ (Icc_subset_Icc le_rfl hδT (Ico_subset_Icc_self hτ))).2.1⟩
    rw [htk_eq k] at hs
    obtain ⟨zTerm, ρTerm, hzTerm0, hzTerm, hρTerm, hXfTerm⟩ :=
      hTerm.exists_trajectory_on_Icc (hFeas k).2.2.2.2.2 hδ0.le
    have hCand := core_mpc_shift_and_append_feasible hδ0 hδT hTerm (hFeas k)
      hzTerm0 hzTerm hρTerm hXfTerm hs.2.1 (hAlg_σ k)
    have hχ_cont : ContinuousOn (fun s ↦ (zTerm s, ρTerm s)) (Icc 0 δ) :=
      hzTerm.continuousOn.prodMk (continuousOn_pi.mpr hρTerm.continuousOn)
    have hκ_cont : ContinuousOn (fun s ↦ κf (zTerm s, ρTerm s)) (Icc 0 δ) :=
      hTerm.2.2.1.1.comp hχ_cont hXfTerm
    have hℓTerm_cont : ContinuousOn (fun s ↦ ℓ (zTerm s) (κf (zTerm s, ρTerm s))) (Icc 0 δ) :=
      hℓ_cont.comp (hzTerm.continuousOn.prodMk hκ_cont) fun s hs ↦
        ⟨(hTerm.2.1 _ (hXfTerm s hs)).1, hTerm.2.2.1.2 _ (hXfTerm s hs)⟩
    have hCand_int := intervalIntegrable_shiftAndAppend ℓ hδ0.le hδT
      (Prod.ext_iff.mp hzTerm0).1 (hOpt k).2.1 hℓTerm_cont.integrableOn_Icc
    have hCand_dec := core_mpc_candidate_cost_decrease hδ0 hδT (Prod.ext_iff.mp hzTerm0).1
      hzTerm hXfTerm hVf_diff hVf_lyap (hOpt k).2.1 hℓTerm_cont.integrableOn_Icc
    rw [(hOpt (k + 1)).coreMPCValue_eq h0T hℓ_nonneg hVf_nonneg,
      (hOpt k).coreMPCValue_eq h0T hℓ_nonneg hVf_nonneg]
    exact ((hOpt (k + 1)).2.2 _ _ _ hCand hCand_int).trans hCand_dec
  have hStage_nn : ∀ k : ℕ, 0 ≤ ∫ τ in (0 : ℝ)..δ, ℓ (zPlan k τ) (uPlan k τ) := fun k ↦
    intervalIntegral.integral_nonneg hδ0.le fun τ hτ ↦
      hℓ_nonneg _ ((hFeas k).2.2.2.2.1 τ ⟨hτ.1, hτ.2.trans hδT⟩).1 _
        ((hFeas k).2.2.2.2.1 τ ⟨hτ.1, hτ.2.trans hδT⟩).2.1
  have hV_nn : ∀ k : ℕ, 0 ≤ coreMPCValue Φ R (rateMatrix μPar γParPerp γPerpPar μPerp)
      (forcingVec bPar bPerp) ZSet USet ρBar h cPar cPerp Xf ℓ Vf T
      (P (x (k * δ))) (σ k) := fun k ↦ coreMPCValue_nonneg h0T hℓ_nonneg hVf_nonneg _ _
  have hStage_zero := core_mpc_stageCost_tendsto_zero hStage_nn hV_nn hV_dec
  have hint_0δ : ∀ k : ℕ, IntervalIntegrable (fun τ ↦ ℓ (zPlan k τ) (uPlan k τ)) volume 0 δ :=
    fun k ↦ (hOpt k).2.1.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le h0T]; exact ⟨le_rfl, h0T⟩)
      (by rw [uIcc_of_le h0T]; exact ⟨hδ0.le, hδT⟩))
  exact ⟨hV_dec, nominal_state_tendsto_zero_of_stageCost_tendsto_zero hδ0 hδT hZ_compact hU_compact
    hR_cont hℓ_cont hℓ_nonneg hℓ_posDef (fun k ↦ (hFeas k).1)
    (fun k τ hτ ↦ ⟨((hFeas k).2.2.2.2.1 τ hτ).1, ((hFeas k).2.2.2.2.1 τ hτ).2.1⟩)
    hint_0δ hStage_zero, core_mpc_measured_state_dist_lt h0T hFeas⟩
end ValueDecrease

end Papers.arxiv_2610_19250
