module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqian Li, Enrique Zuazua, "Hamiltonian
   Interface Dynamics for Reduced-Order Optimization of Incompressible Mixing",
   arXiv:2605.04688, https://arxiv.org/abs/2605.04688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04688.StateStability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Existence of an Optimal Control (Theorem `prop:H3`(ii) and Combined Theorem `prop:H3`)

Direct method of the calculus of variations on $\mathcal{U}_{\mathrm{ad}}^{R_u}$:
weak sequential compactness of the $L^2$-ball via `TauCeti`, Arzelà--Ascoli uniform convergence
of the state sequence $(X_m, a_m)$ on $[0, T] \times [0, 1]$, weak-strong passage to the limit
in the Carathéodory state equations (`eq:state_X`--`eq:state_a`), uniqueness identification
$(\widetilde X, \widetilde a) = (X^*, a^*)$, weak lower semicontinuity of the Gram penalty,
and existence of a global minimizer $u^* \in \mathcal{U}_{\mathrm{ad}}^{R_u}$.

## Main declarations

* `Papers.arxiv_2605_04688.theorem_H3_part_ii`: Theorem `prop:H3`(ii) (existence of a
  minimizer $u^* \in \mathcal{U}_{\mathrm{ad}}^{R_u}$ of $\mathcal{J}_{\lambda, \varepsilon}$).
* `Papers.arxiv_2605_04688.theorem_H3`: Combined Theorem `prop:H3` (parts (i) and (ii)).

## Source correspondence

* `arXiv:2605.04688`, `main.tex`:
  - Section 3.1 (Theorem `\label{prop:H3}`, Proof of (ii), Steps 1--4):
    `theorem_H3_part_ii`, `theorem_H3`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_04688

section DirectMethod

/-- Finite-sum limit helper for sequences in a normed additive group. -/
private lemma tendsto_finset_sum_seq {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι)
    {f : ι → ℕ → E} {g : ι → E} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite-sum linearity of interval integrals. -/
private lemma intervalIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ τ in a..b, ∑ i ∈ s, f i τ = ∑ i ∈ s, ∫ τ in a..b, f i τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hsum_int : IntervalIntegrable (fun τ ↦ ∑ j ∈ s, f j τ) volume a b := by
      have hfun : (fun τ ↦ ∑ j ∈ s, f j τ) = ∑ j ∈ s, f j :=
        funext fun τ ↦ (Finset.sum_apply τ s f).symm
      rw [hfun]
      exact IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Weak sequential compactness of the closed $L^2$-ball $\mathcal{U}_{\mathrm{ad}}^{R_u}$
(Theorem `prop:H3`(ii), Step 2). -/
private lemma weak_seq_compact_admissibleControls {N : ℕ} {T R_u : ℝ}
    (u : ℕ → ControlSpace N T) (hu : ∀ m, u m ∈ admissibleControls N T R_u) :
    ∃ (u_star : ControlSpace N T) (φ : ℕ → ℕ),
      u_star ∈ admissibleControls N T R_u ∧ StrictMono φ ∧
      ∀ g : ControlSpace N T,
        Tendsto (fun r ↦ ⟪g, u (φ r)⟫_ℝ) atTop (𝓝 ⟪g, u_star⟫_ℝ) := by
  have hcomp := TauCeti.isCompact_toWeakSpace_closedBall
    (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
      (𝕜 := ℝ) (E := ControlSpace N T)) 0 R_u
  have hmem : ∀ m, toWeakSpace ℝ (ControlSpace N T) (u m) ∈
      toWeakSpace ℝ (ControlSpace N T) '' Metric.closedBall 0 R_u := fun m ↦
    mem_image_of_mem _ (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact mem_admissibleControls_iff.mp (hu m))
  obtain ⟨_, ⟨u_star, hu_star_ball, hw_eq⟩, φ, hφ_mono, hφ_lim⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcomp hmem
  rw [← hw_eq] at hφ_lim
  refine ⟨u_star, φ, ?_, hφ_mono, fun g ↦ ?_⟩
  · rw [mem_admissibleControls_iff]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hu_star_ball
  · let f : StrongDual ℝ (ControlSpace N T) := InnerProductSpace.toDual ℝ (ControlSpace N T) g
    have hf_lim : Tendsto (fun r ↦ f (u (φ r))) atTop (𝓝 (f u_star)) :=
      ((WeakBilin.eval_continuous (topDualPairing ℝ _).flip f).tendsto _).comp hφ_lim
    simpa only [f, InnerProductSpace.toDual_apply_apply] using hf_lim

/-- Coordinatewise weak convergence in $L^2(0, T)$ against a continuous scalar test function on
$[0, t]$. -/
private lemma tendsto_weak_scalar_integral {N : ℕ} {T : ℝ}
    {w : ℕ → ControlSpace N T} {u_star : ControlSpace N T}
    (hw : ∀ g : ControlSpace N T, Tendsto (fun r ↦ ⟪g, w r⟫_ℝ) atTop (𝓝 ⟪g, u_star⟫_ℝ))
    (k : Fin N) {t : ℝ} (ht : t ∈ Icc 0 T) {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 T)) :
    Tendsto (fun r ↦ ∫ τ in (0 : ℝ)..t, w r τ k * ψ τ) atTop
      (𝓝 (∫ τ in (0 : ℝ)..t, u_star τ k * ψ τ)) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  let φ_vec : ℝ → EuclideanSpace ℝ (Fin N) :=
    (Icc 0 t).indicator (fun τ ↦ ψ τ • EuclideanSpace.single k (1 : ℝ))
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hψ.norm
  have hM_nn : 0 ≤ max M 0 := le_max_right _ _
  have hφ_meas : AEStronglyMeasurable φ_vec μ := by
    refine ((hψ.aestronglyMeasurable measurableSet_Icc).smul
      aestronglyMeasurable_const).indicator measurableSet_Icc
  have hφ_memLp : MemLp φ_vec 2 μ := by
    refine MemLp.of_bound hφ_meas (max M 0) ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun τ hτ ↦ ?_
    by_cases hτt : τ ∈ Icc 0 t
    · simp only [φ_vec, indicator_of_mem hτt, norm_smul, PiLp.norm_single, norm_one, mul_one]
      exact (hM ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)
    · simp only [φ_vec, indicator_of_notMem hτt, norm_zero]
      exact hM_nn
  let g : ControlSpace N T := hφ_memLp.toLp φ_vec
  have hpair : ∀ v : ControlSpace N T, ⟪g, v⟫_ℝ = ∫ τ in (0 : ℝ)..t, v τ k * ψ τ := fun v ↦ by
    rw [L2.inner_def]
    have hcongr : ∫ τ, ⟪g τ, v τ⟫_ℝ ∂μ = ∫ τ, ⟪φ_vec τ, v τ⟫_ℝ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hφ_memLp.coeFn_toLp] with τ hτ
      rw [hτ]
    rw [hcongr]
    have hfun : (fun τ ↦ ⟪φ_vec τ, v τ⟫_ℝ) = (Icc 0 t).indicator (fun τ ↦ v τ k * ψ τ) := by
      ext τ
      by_cases hτt : τ ∈ Icc 0 t
      · simp [φ_vec, indicator_of_mem hτt, inner_smul_left, EuclideanSpace.inner_single_left,
          mul_comm]
      · simp [φ_vec, indicator_of_notMem hτt]
    rw [hfun, setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr (Icc_subset_Icc_right ht.2),
      intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
  simpa only [hpair] using hw g

/-- Integrability on `[0, t]` of `v τ k • G τ` when `G` is continuous on `[0, T]`. -/
private lemma intervalIntegrable_control_smul_cont {N : ℕ} {T : ℝ}
    (v : ControlSpace N T) (k : Fin N) {t : ℝ} (ht : t ∈ Icc 0 T)
    {G : ℝ → EuclideanSpace ℝ (Fin 2)} (hG : ContinuousOn G (Icc 0 T)) :
    IntervalIntegrable (fun τ ↦ v τ k • G τ) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  obtain ⟨MG, hMG⟩ := isCompact_Icc.bddAbove_image hG.norm
  have hcoord : AEStronglyMeasurable (fun τ ↦ v τ k) (volume.restrict (Icc 0 t)) :=
    ((EuclideanSpace.proj k).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable v)).mono_measure
        (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)
  have hG_meas : AEStronglyMeasurable G (volume.restrict (Icc 0 t)) :=
    (hG.mono (Icc_subset_Icc_right ht.2)).aestronglyMeasurable measurableSet_Icc
  refine Integrable.mono'
    (((integrableOn_norm_control v).mono_set (Icc_subset_Icc_right ht.2)).const_mul (max MG 0))
    (hcoord.smul hG_meas) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Eventually.of_forall fun τ hτ ↦ ?_
  have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul ((hMG ⟨τ, hτT, rfl⟩).trans (le_max_left _ _))
    (PiLp.norm_apply_le (v τ) k) (abs_nonneg _) (le_max_right _ _)

/-- Weak-strong passage to the limit: if $w_r \rightharpoonup u^*$ in $L^2(0, T; \mathbb{R}^N)$ with
uniform bound $\|w_r\| \le R_u$ and $F_r \to F$ uniformly on $[0, T]$ with continuous $F_r, F$,
then $\int_0^t w_{r, k}(\tau)\,F_r(\tau)\,d\tau \to \int_0^t u^*_k(\tau)\,F(\tau)\,d\tau$. -/
private lemma tendsto_weak_strong_integral {N : ℕ} {T R_u : ℝ} (hT : 0 ≤ T)
    {w : ℕ → ControlSpace N T} {u_star : ControlSpace N T}
    (hw_bdd : ∀ r, ‖w r‖ ≤ R_u)
    (hw_weak : ∀ g : ControlSpace N T, Tendsto (fun r ↦ ⟪g, w r⟫_ℝ) atTop (𝓝 ⟪g, u_star⟫_ℝ))
    (k : Fin N) {t : ℝ} (ht : t ∈ Icc 0 T)
    {F_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 2)} {F : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hF_seq_cont : ∀ r, ContinuousOn (F_seq r) (Icc 0 T))
    (hF_cont : ContinuousOn F (Icc 0 T))
    (hF_unif : TendstoUniformlyOn F_seq F atTop (Icc 0 T)) :
    Tendsto (fun r ↦ ∫ τ in (0 : ℝ)..t, w r τ k • F_seq r τ) atTop
      (𝓝 (∫ τ in (0 : ℝ)..t, u_star τ k • F τ)) := by
  have hR_nn : 0 ≤ R_u := (norm_nonneg (w 0)).trans (hw_bdd 0)
  have hweak_F : Tendsto (fun r ↦ ∫ τ in (0 : ℝ)..t, w r τ k • F τ) atTop
      (𝓝 (∫ τ in (0 : ℝ)..t, u_star τ k • F τ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hcoord_lim : ∀ i : Fin 2,
        Tendsto (fun r ↦ (∫ τ in (0 : ℝ)..t, w r τ k • F τ) i -
            (∫ τ in (0 : ℝ)..t, u_star τ k • F τ) i) atTop (𝓝 0) := fun i ↦ by
      have hproj : ∀ v : ControlSpace N T,
          (∫ τ in (0 : ℝ)..t, v τ k • F τ) i = ∫ τ in (0 : ℝ)..t, v τ k * (F τ i) := fun v ↦ by
        have h := (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm
          (intervalIntegrable_control_smul_cont v k ht hF_cont)
        exact h.symm
      simp_rw [hproj]
      exact tendsto_sub_nhds_zero_iff.mpr (tendsto_weak_scalar_integral hw_weak k ht
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hF_cont))
    have hsq_lim : Tendsto (fun r ↦ ∑ i : Fin 2,
        ‖(∫ τ in (0 : ℝ)..t, w r τ k • F τ) i -
          (∫ τ in (0 : ℝ)..t, u_star τ k • F τ) i‖ ^ 2) atTop (𝓝 0) := by
      have hsum := tendsto_finset_sum_seq (Finset.univ : Finset (Fin 2)) fun i _ ↦
        ((hcoord_lim i).norm.pow 2)
      simpa using hsum
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun r ↦ ?_
    rw [EuclideanSpace.norm_eq]
    rfl
  have hstrong_diff : Tendsto (fun r ↦
      (∫ τ in (0 : ℝ)..t, w r τ k • F_seq r τ) - ∫ τ in (0 : ℝ)..t, w r τ k • F τ)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let K := Real.sqrt T * R_u + 1
    have hK_pos : 0 < K := by
      have : 0 ≤ Real.sqrt T * R_u := mul_nonneg (Real.sqrt_nonneg T) hR_nn
      dsimp only [K]; linarith
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hF_unif (ε / K) (div_pos hε hK_pos))
    refine ⟨N₀, fun r hr ↦ ?_⟩
    rw [dist_zero_right, ← intervalIntegral.integral_sub
      (intervalIntegrable_control_smul_cont (w r) k ht (hF_seq_cont r))
      (intervalIntegrable_control_smul_cont (w r) k ht hF_cont)]
    have hbd_i : IntervalIntegrable (fun τ ↦ (ε / K) * ‖w r τ‖) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (((integrableOn_norm_control (w r)).mono_set (Icc_subset_Icc_right ht.2)).const_mul _)
    have hpt : ∀ τ ∈ Ioc 0 t, ‖w r τ k • F_seq r τ - w r τ k • F τ‖ ≤ (ε / K) * ‖w r τ‖ := by
      intro τ hτ
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_comm]
      have hF_lt : ‖F_seq r τ - F τ‖ ≤ ε / K := by
        have h1 := hN₀ r hr τ hτT
        rw [dist_comm, dist_eq_norm] at h1
        exact h1.le
      exact mul_le_mul hF_lt (PiLp.norm_apply_le (w r τ) k) (abs_nonneg _)
        (div_nonneg hε.le hK_pos.le)
    have hmono : ∫ τ in (0 : ℝ)..t, ‖w r τ‖ ≤ ∫ τ in (0 : ℝ)..T, ‖w r τ‖ :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (integrableOn_norm_control (w r)))
    calc ‖∫ τ in (0 : ℝ)..t, (w r τ k • F_seq r τ - w r τ k • F τ)‖
      _ ≤ ∫ τ in (0 : ℝ)..t, (ε / K) * ‖w r τ‖ :=
          intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall hpt) hbd_i
      _ = (ε / K) * ∫ τ in (0 : ℝ)..t, ‖w r τ‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ (ε / K) * (Real.sqrt T * R_u) :=
          mul_le_mul_of_nonneg_left (hmono.trans ((integral_norm_control_le hT (w r)).trans
            (mul_le_mul_of_nonneg_left (hw_bdd r) (Real.sqrt_nonneg T))))
            (div_nonneg hε.le hK_pos.le)
      _ < (ε / K) * K := mul_lt_mul_of_pos_left (by dsimp only [K]; linarith) (div_pos hε hK_pos)
      _ = ε := by field_simp [hK_pos.ne']
  have hsum := hstrong_diff.add hweak_F
  simpa only [sub_add_cancel, zero_add] using hsum

/-- Weak lower semicontinuity of the convex quadratic Gram penalty
(Theorem `prop:H3`(ii), Step 4). -/
private lemma controlPenalty_weak_lsc {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ℕ → ControlSpace N T} {u_star : ControlSpace N T}
    (hw_weak : ∀ g : ControlSpace N T, Tendsto (fun r ↦ ⟪g, w r⟫_ℝ) atTop (𝓝 ⟪g, u_star⟫_ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in atTop,
      controlPenalty Ω h lam T u_star - δ ≤ controlPenalty Ω h lam T (w r) := by
  have hlim : Tendsto (fun r ↦ lam * ⟪gramOp Ω h T u_star, w r⟫_ℝ) atTop
      (𝓝 (lam * ⟪gramOp Ω h T u_star, u_star⟫_ℝ)) :=
    (hw_weak (gramOp Ω h T u_star)).const_mul lam
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) δ hδ
  refine Filter.eventually_atTop.mpr ⟨N₀, fun r hr ↦ ?_⟩
  have hnn : 0 ≤ (lam / 2) * ⟪w r - u_star, gramOp Ω h T (w r - u_star)⟫_ℝ :=
    mul_nonneg (div_nonneg hlam zero_le_two) (inner_gramOp_nonneg hΩ hb hT (w r - u_star))
  have hexpand : (lam / 2) * ⟪w r - u_star, gramOp Ω h T (w r - u_star)⟫_ℝ =
      controlPenalty Ω h lam T (w r) + controlPenalty Ω h lam T u_star -
        lam * ⟪gramOp Ω h T u_star, w r⟫_ℝ := by
    have hc1 : ⟪w r, gramOp Ω h T u_star⟫_ℝ = ⟪gramOp Ω h T u_star, w r⟫_ℝ :=
      real_inner_comm _ _
    have hc2 : ⟪u_star, gramOp Ω h T (w r)⟫_ℝ = ⟪gramOp Ω h T u_star, w r⟫_ℝ :=
      inner_gramOp_comm Ω h hT u_star (w r)
    rw [controlPenalty_eq_inner_gramOp hΩ hb hT lam (w r),
      controlPenalty_eq_inner_gramOp hΩ hb hT lam u_star,
      map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hc1, hc2]
    ring
  have h2pen : lam * ⟪gramOp Ω h T u_star, u_star⟫_ℝ = 2 * controlPenalty Ω h lam T u_star := by
    rw [controlPenalty_eq_inner_gramOp hΩ hb hT lam u_star,
      real_inner_comm (gramOp Ω h T u_star) u_star]
    ring
  have hclose : |lam * ⟪gramOp Ω h T u_star, w r⟫_ℝ - 2 * controlPenalty Ω h lam T u_star| < δ := by
    rw [← h2pen, ← Real.dist_eq]
    exact hN₀ r hr
  have hlo := (abs_lt.mp hclose).1
  linarith

/-- **Theorem `prop:H3`(ii)** (Existence of a minimizer): the optimal control problem (`eq:ocp`)
admits at least one minimizer $u^* \in \mathcal{U}_{\mathrm{ad}}^{R_u}$. -/
theorem theorem_H3_part_ii {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T R_u lam ε : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (hR : 0 ≤ R_u) (hlam : 0 ≤ lam) (hε : 0 < ε) (hγ : IsW2InfCurve Ω γ₀) :
    ∃ u_star ∈ admissibleControls N T R_u,
      ∀ u ∈ admissibleControls N T R_u,
        costFunctional hΩ hb hT lam ε γ₀ u_star ≤ costFunctional hΩ hb hT lam ε γ₀ u := by
  let J := costFunctional hΩ hb hT lam ε γ₀
  let S : Set ℝ := J '' admissibleControls N T R_u
  have h0_mem : (0 : ControlSpace N T) ∈ admissibleControls N T R_u := by
    rw [mem_admissibleControls_iff, norm_zero]; exact hR
  have hS_ne : S.Nonempty := ⟨J 0, 0, h0_mem, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨-Real.sqrt (tangentBound Ω h γ₀ T R_u ^ 2 + ε ^ 2), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact costFunctional_ge_of_admissible hΩ hb hT hlam hε hγ hu
  let J_inf := sInf S
  have hex_seq : ∀ m : ℕ, ∃ u : ControlSpace N T,
      u ∈ admissibleControls N T R_u ∧ J u < J_inf + 1 / ((m : ℝ) + 1) := fun m ↦ by
    have hlt : J_inf < J_inf + 1 / ((m : ℝ) + 1) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨_, ⟨u, hu, rfl⟩, hult⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨u, hu, hult⟩
  choose u_seq hu_mem hu_lt using hex_seq
  have hJ_seq_lim : Tendsto (fun m ↦ J (u_seq m)) atTop (𝓝 J_inf) := by
    refine tendsto_sub_nhds_zero_iff.mp
      (squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat)
    refine Eventually.of_forall fun m ↦ ?_
    have hge : J_inf ≤ J (u_seq m) := csInf_le hS_bdd ⟨u_seq m, hu_mem m, rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith [hu_lt m]
  -- Step 2: weak sequential compactness of the minimizing sequence.
  obtain ⟨u_star, φ, hu_star_mem, hφ_mono, hφ_weak⟩ :=
    weak_seq_compact_admissibleControls u_seq hu_mem
  let v : ℕ → ControlSpace N T := fun r ↦ u_seq (φ r)
  have hv_mem : ∀ r, v r ∈ admissibleControls N T R_u := fun r ↦ hu_mem (φ r)
  have hv_norm : ∀ r, ‖v r‖ ≤ R_u := fun r ↦ mem_admissibleControls_iff.mp (hv_mem r)
  -- Step 3: Arzelà--Ascoli uniform convergence of `(X_r, a_r)` on `[0, T] × [0, 1]`.
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK_compact
  let Ma := tangentBound Ω h γ₀ T R_u
  let Map := tangentDerivBound Ω h γ₀ T R_u
  have hMa_nn : 0 ≤ Ma := by
    dsimp only [Ma]; rw [tangentBound_def]
    exact mul_nonneg hγ.exists_deriv_lipschitz.2.2.1 (Real.exp_nonneg _)
  have hMa_u_le : ∀ r, tangentBoundU Ω h γ₀ (v r) ≤ Ma := fun r ↦ by
    dsimp only [Ma]; rw [tangentBoundU_def, tangentBound_def]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hγ.exists_deriv_lipschitz.2.2.1
    have hcs : ∫ τ in (0 : ℝ)..T, ‖v r τ‖ ≤ Real.sqrt T * R_u :=
      (integral_norm_control_le hT (v r)).trans
        (mul_le_mul_of_nonneg_left (hv_norm r) (Real.sqrt_nonneg T))
    calc Real.sqrt N * basisConst Ω h 2 * ∫ τ in (0 : ℝ)..T, ‖v r τ‖
      _ ≤ Real.sqrt N * basisConst Ω h 2 * (Real.sqrt T * R_u) :=
          mul_le_mul_of_nonneg_left hcs (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
      _ = Real.sqrt N * basisConst Ω h 2 * Real.sqrt T * R_u := by ring
  have hMap_nn : 0 ≤ Map := by
    have h1 := norm_stateTan_sub_space_le_of_admissible hΩ hb hT h0_mem hγ
      ⟨le_rfl, hT⟩ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have habs : |(0 : ℝ) - 1| = 1 := by norm_num
    rw [habs, mul_one] at h1
    exact (norm_nonneg _).trans h1
  let Y (r : ℕ) : BoundedContinuousFunction ↥K
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun p : ↥K ↦ (statePos hΩ hb hT (v r) γ₀ p.1.1 p.1.2,
          stateTan hΩ hb hT (v r) γ₀ p.1.1 p.1.2),
        ((continuousOn_statePos hΩ hb hT (v r) hγ).prodMk
          (continuousOn_stateTan hΩ hb hT (v r) hγ)).comp_continuous
          continuous_subtype_val Subtype.prop⟩
  have hY_compact : IsCompact (closure (range Y)) := by
    refine BoundedContinuousFunction.arzela_ascoli
      (closure Ω ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) Ma)
      (hΩ.isBounded.isCompact_closure.prod (isCompact_closedBall 0 Ma)) (range Y) ?_ ?_
    · rintro _ p ⟨r, rfl⟩
      exact ⟨statePos_mem_closure hΩ hb hT (v r) hγ p.2.1 p.2.2, by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact norm_stateTan_le_of_admissible hΩ hb hT (hv_mem r) hγ p.2.1 p.2.2⟩
    · rw [Equicontinuous]
      intro p₀
      rw [Metric.equicontinuousAt_iff_pair]
      intro η hη
      let At := max (Real.sqrt N * basisConst Ω h 1 * R_u)
        (Real.sqrt N * basisConst Ω h 2 * Ma * R_u) + 1
      let As := max Ma Map + 1
      have hAt_pos : 0 < At := by
        have : 0 ≤ Real.sqrt N * basisConst Ω h 1 * R_u :=
          mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 1)) hR
        dsimp only [At]; linarith [le_max_left (Real.sqrt N * basisConst Ω h 1 * R_u)
          (Real.sqrt N * basisConst Ω h 2 * Ma * R_u)]
      have hAs_pos : 0 < As := by
        dsimp only [As]; linarith [le_max_left Ma Map]
      let δ := min ((η / (2 * At)) ^ 2 / 2) (η / (4 * As))
      have hδ_pos : 0 < δ := lt_min (div_pos (sq_pos_of_pos (div_pos hη (by positivity))) two_pos)
        (div_pos hη (by positivity))
      refine ⟨Metric.ball p₀ δ, Metric.ball_mem_nhds p₀ hδ_pos, ?_⟩
      rintro p₁ hp₁ p₂ hp₂ ⟨_, r, rfl⟩
      have hp12 : dist p₁.1 p₂.1 < 2 * δ := by
        have h1 : dist p₁.1 p₀.1 < δ := by simpa [Metric.mem_ball, Subtype.dist_eq] using hp₁
        have h2 : dist p₂.1 p₀.1 < δ := by simpa [Metric.mem_ball, Subtype.dist_eq] using hp₂
        calc dist p₁.1 p₂.1 ≤ dist p₁.1 p₀.1 + dist p₀.1 p₂.1 := dist_triangle _ _ _
          _ = dist p₁.1 p₀.1 + dist p₂.1 p₀.1 := by rw [dist_comm p₀.1 p₂.1]
          _ < δ + δ := add_lt_add h1 h2
          _ = 2 * δ := by ring
      have hdt : |p₁.1.1 - p₂.1.1| < (η / (2 * At)) ^ 2 := by
        have h1 : |p₁.1.1 - p₂.1.1| < 2 * δ := by
          simpa only [Real.dist_eq] using (le_max_left _ _).trans_lt hp12
        have h2 : 2 * δ ≤ (η / (2 * At)) ^ 2 := by
          have := min_le_left ((η / (2 * At)) ^ 2 / 2) (η / (4 * As))
          dsimp only [δ]; linarith
        exact h1.trans_le h2
      have hds : |p₁.1.2 - p₂.1.2| < η / (2 * As) := by
        have h1 : |p₁.1.2 - p₂.1.2| < 2 * δ := by
          simpa only [Real.dist_eq] using (le_max_right _ _).trans_lt hp12
        have h2 : 2 * δ ≤ η / (2 * As) :=
          calc 2 * δ ≤ 2 * (η / (4 * As)) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two
            _ = η / (2 * As) := by field_simp [hAs_pos.ne']; ring
        exact h1.trans_le h2
      have hsq_lt : Real.sqrt |p₁.1.1 - p₂.1.1| < η / (2 * At) := by
        rw [Real.sqrt_lt' (div_pos hη (by positivity))]; exact hdt
      have hX_lt : dist (statePos hΩ hb hT (v r) γ₀ p₁.1.1 p₁.1.2)
          (statePos hΩ hb hT (v r) γ₀ p₂.1.1 p₂.1.2) < η := by
        rw [dist_eq_norm]
        have ht_le : ‖statePos hΩ hb hT (v r) γ₀ p₁.1.1 p₁.1.2 -
            statePos hΩ hb hT (v r) γ₀ p₂.1.1 p₁.1.2‖ < η / 2 := by
          have h1 := norm_statePos_sub_time_le hΩ hb hT (v r) hγ p₁.2.1 p₂.2.1 p₁.2.2
          have h2 : Real.sqrt N * basisConst Ω h 1 * ‖v r‖ ≤ At := by
            have := mul_le_mul_of_nonneg_left (hv_norm r)
              (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) (basisConst_nonneg Ω h 1))
            dsimp only [At]
            linarith [le_max_left (Real.sqrt N * basisConst Ω h 1 * R_u)
              (Real.sqrt N * basisConst Ω h 2 * Ma * R_u)]
          calc ‖statePos hΩ hb hT (v r) γ₀ p₁.1.1 p₁.1.2 -
                  statePos hΩ hb hT (v r) γ₀ p₂.1.1 p₁.1.2‖
            _ ≤ At * Real.sqrt |p₁.1.1 - p₂.1.1| :=
                h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
            _ < At * (η / (2 * At)) := mul_lt_mul_of_pos_left hsq_lt hAt_pos
            _ = η / 2 := by field_simp [hAt_pos.ne']
        have hs_le : ‖statePos hΩ hb hT (v r) γ₀ p₂.1.1 p₁.1.2 -
            statePos hΩ hb hT (v r) γ₀ p₂.1.1 p₂.1.2‖ < η / 2 := by
          have h1 := norm_statePos_sub_space_le hΩ hb hT (v r) hγ p₂.2.1 p₁.2.2 p₂.2.2
          have h2 : tangentBoundU Ω h γ₀ (v r) ≤ As := by
            dsimp only [As]; linarith [hMa_u_le r, le_max_left Ma Map]
          calc ‖statePos hΩ hb hT (v r) γ₀ p₂.1.1 p₁.1.2 -
                  statePos hΩ hb hT (v r) γ₀ p₂.1.1 p₂.1.2‖
            _ ≤ As * |p₁.1.2 - p₂.1.2| :=
                h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
            _ < As * (η / (2 * As)) := mul_lt_mul_of_pos_left hds hAs_pos
            _ = η / 2 := by field_simp [hAs_pos.ne']
        calc ‖statePos hΩ hb hT (v r) γ₀ p₁.1.1 p₁.1.2 -
                statePos hΩ hb hT (v r) γ₀ p₂.1.1 p₂.1.2‖
          _ = ‖(statePos hΩ hb hT (v r) γ₀ p₁.1.1 p₁.1.2 -
                  statePos hΩ hb hT (v r) γ₀ p₂.1.1 p₁.1.2) +
                (statePos hΩ hb hT (v r) γ₀ p₂.1.1 p₁.1.2 -
                  statePos hΩ hb hT (v r) γ₀ p₂.1.1 p₂.1.2)‖ := by congr 1; abel
          _ ≤ ‖statePos hΩ hb hT (v r) γ₀ p₁.1.1 p₁.1.2 -
                  statePos hΩ hb hT (v r) γ₀ p₂.1.1 p₁.1.2‖ +
                ‖statePos hΩ hb hT (v r) γ₀ p₂.1.1 p₁.1.2 -
                  statePos hΩ hb hT (v r) γ₀ p₂.1.1 p₂.1.2‖ := norm_add_le _ _
          _ < η / 2 + η / 2 := add_lt_add ht_le hs_le
          _ = η := add_halves η
      have ha_lt : dist (stateTan hΩ hb hT (v r) γ₀ p₁.1.1 p₁.1.2)
          (stateTan hΩ hb hT (v r) γ₀ p₂.1.1 p₂.1.2) < η := by
        rw [dist_eq_norm]
        have ht_le : ‖stateTan hΩ hb hT (v r) γ₀ p₁.1.1 p₁.1.2 -
            stateTan hΩ hb hT (v r) γ₀ p₂.1.1 p₁.1.2‖ < η / 2 := by
          have h1 := norm_stateTan_sub_time_le hΩ hb hT (v r) hγ p₁.2.1 p₂.2.1 p₁.2.2
          have h2 : Real.sqrt N * basisConst Ω h 2 * tangentBoundU Ω h γ₀ (v r) * ‖v r‖ ≤ At := by
            have h3 : tangentBoundU Ω h γ₀ (v r) * ‖v r‖ ≤ Ma * R_u :=
              mul_le_mul (hMa_u_le r) (hv_norm r) (norm_nonneg _) hMa_nn
            have h4 := mul_le_mul_of_nonneg_left h3
              (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) (basisConst_nonneg Ω h 2))
            dsimp only [At]
            linarith [le_max_right (Real.sqrt N * basisConst Ω h 1 * R_u)
              (Real.sqrt N * basisConst Ω h 2 * Ma * R_u)]
          calc ‖stateTan hΩ hb hT (v r) γ₀ p₁.1.1 p₁.1.2 -
                  stateTan hΩ hb hT (v r) γ₀ p₂.1.1 p₁.1.2‖
            _ ≤ At * Real.sqrt |p₁.1.1 - p₂.1.1| :=
                h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
            _ < At * (η / (2 * At)) := mul_lt_mul_of_pos_left hsq_lt hAt_pos
            _ = η / 2 := by field_simp [hAt_pos.ne']
        have hs_le : ‖stateTan hΩ hb hT (v r) γ₀ p₂.1.1 p₁.1.2 -
            stateTan hΩ hb hT (v r) γ₀ p₂.1.1 p₂.1.2‖ < η / 2 := by
          have h1 := norm_stateTan_sub_space_le_of_admissible hΩ hb hT (hv_mem r) hγ
            p₂.2.1 p₁.2.2 p₂.2.2
          have h2 : Map ≤ As := by dsimp only [As]; linarith [le_max_right Ma Map]
          calc ‖stateTan hΩ hb hT (v r) γ₀ p₂.1.1 p₁.1.2 -
                  stateTan hΩ hb hT (v r) γ₀ p₂.1.1 p₂.1.2‖
            _ ≤ As * |p₁.1.2 - p₂.1.2| :=
                h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
            _ < As * (η / (2 * As)) := mul_lt_mul_of_pos_left hds hAs_pos
            _ = η / 2 := by field_simp [hAs_pos.ne']
        calc ‖stateTan hΩ hb hT (v r) γ₀ p₁.1.1 p₁.1.2 -
                stateTan hΩ hb hT (v r) γ₀ p₂.1.1 p₂.1.2‖
          _ = ‖(stateTan hΩ hb hT (v r) γ₀ p₁.1.1 p₁.1.2 -
                  stateTan hΩ hb hT (v r) γ₀ p₂.1.1 p₁.1.2) +
                (stateTan hΩ hb hT (v r) γ₀ p₂.1.1 p₁.1.2 -
                  stateTan hΩ hb hT (v r) γ₀ p₂.1.1 p₂.1.2)‖ := by congr 1; abel
          _ ≤ ‖stateTan hΩ hb hT (v r) γ₀ p₁.1.1 p₁.1.2 -
                  stateTan hΩ hb hT (v r) γ₀ p₂.1.1 p₁.1.2‖ +
                ‖stateTan hΩ hb hT (v r) γ₀ p₂.1.1 p₁.1.2 -
                  stateTan hΩ hb hT (v r) γ₀ p₂.1.1 p₂.1.2‖ := norm_add_le _ _
          _ < η / 2 + η / 2 := add_lt_add ht_le hs_le
          _ = η := add_halves η
      exact max_lt hX_lt ha_lt
  obtain ⟨Y_lim, _, ψ, hψ_mono, hψ_lim⟩ := hY_compact.isSeqCompact fun r ↦
    subset_closure (mem_range_self r)
  let w : ℕ → ControlSpace N T := fun n ↦ v (ψ n)
  have hw_norm : ∀ n, ‖w n‖ ≤ R_u := fun n ↦ hv_norm (ψ n)
  have hw_weak : ∀ g : ControlSpace N T,
      Tendsto (fun n ↦ ⟪g, w n⟫_ℝ) atTop (𝓝 ⟪g, u_star⟫_ℝ) := fun g ↦
    (hφ_weak g).comp hψ_mono.tendsto_atTop
  let X_lim : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun t s ↦
    if hp : (t, s) ∈ K then (Y_lim ⟨(t, s), hp⟩).1 else 0
  let a_lim : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun t s ↦
    if hp : (t, s) ∈ K then (Y_lim ⟨(t, s), hp⟩).2 else 0
  have hX_unif : ∀ s ∈ Icc (0 : ℝ) 1,
      TendstoUniformlyOn (fun n τ ↦ statePos hΩ hb hT (w n) γ₀ τ s)
        (fun τ ↦ X_lim τ s) atTop (Icc 0 T) := by
    intro s hs
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hψ_lim η hη
    refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn τ hτ ↦ ?_⟩
    have hp : (τ, s) ∈ K := ⟨hτ, hs⟩
    rw [dist_comm]
    calc dist (statePos hΩ hb hT (w n) γ₀ τ s) (X_lim τ s)
      _ = dist (Y (ψ n) ⟨(τ, s), hp⟩).1 (Y_lim ⟨(τ, s), hp⟩).1 := by
          simp [Y, X_lim, w, hp]
      _ ≤ dist (Y (ψ n) ⟨(τ, s), hp⟩) (Y_lim ⟨(τ, s), hp⟩) := le_max_left _ _
      _ ≤ dist (Y (ψ n)) Y_lim := BoundedContinuousFunction.dist_coe_le_dist _
      _ < η := hN₀ n hn
  have ha_unif : ∀ s ∈ Icc (0 : ℝ) 1,
      TendstoUniformlyOn (fun n τ ↦ stateTan hΩ hb hT (w n) γ₀ τ s)
        (fun τ ↦ a_lim τ s) atTop (Icc 0 T) := by
    intro s hs
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hψ_lim η hη
    refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn τ hτ ↦ ?_⟩
    have hp : (τ, s) ∈ K := ⟨hτ, hs⟩
    rw [dist_comm]
    calc dist (stateTan hΩ hb hT (w n) γ₀ τ s) (a_lim τ s)
      _ = dist (Y (ψ n) ⟨(τ, s), hp⟩).2 (Y_lim ⟨(τ, s), hp⟩).2 := by
          simp [Y, a_lim, w, hp]
      _ ≤ dist (Y (ψ n) ⟨(τ, s), hp⟩) (Y_lim ⟨(τ, s), hp⟩) := le_max_right _ _
      _ ≤ dist (Y (ψ n)) Y_lim := BoundedContinuousFunction.dist_coe_le_dist _
      _ < η := hN₀ n hn
  have hX_lim_cont : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousOn (fun τ ↦ X_lim τ s) (Icc 0 T) := fun s hs ↦
    (hX_unif s hs).continuousOn ((Eventually.of_forall fun n ↦
      continuousOn_statePos_time hΩ hb hT (w n) γ₀ s).frequently)
  have ha_lim_cont : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousOn (fun τ ↦ a_lim τ s) (Icc 0 T) := fun s hs ↦
    (ha_unif s hs).continuousOn ((Eventually.of_forall fun n ↦
      continuousOn_stateTan_time hΩ hb hT (w n) γ₀ s).frequently)
  have hX_lim_cl : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 1, X_lim t s ∈ closure Ω := fun t ht s hs ↦
    isClosed_closure.mem_of_tendsto ((hX_unif s hs).tendsto_at ht)
      (Eventually.of_forall fun n ↦ statePos_mem_closure hΩ hb hT (w n) hγ ht hs)
  -- Weak-strong passage to the limit in the state integral equations.
  have hb' := isStreamBasis_def Ω W h ▸ hb
  have hvk_cont : ∀ k : Fin N, ContinuousOn (streamVelocity (h k)) (closure Ω) := fun k ↦ by
    have hv_eq : streamVelocity (h k) = fun x ↦ symplecticJ (gradient (h k) x) :=
      funext fun x ↦ streamVelocity_def (h k) x
    rw [hv_eq]
    exact symplecticJ.continuous.comp_continuousOn
      (((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.continuous).comp_continuousOn
        (((hb'.2.2.1 k).continuousOn_fderiv_of_isOpen hb'.1 (by simp)).mono hb'.2.1))
  have hX_lim_eq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
      X_lim t s = γ₀ s + ∫ τ in (0 : ℝ)..t,
        ∑ k : Fin N, u_star τ k • streamVelocity (h k) (X_lim τ s) := by
    intro s hs t ht
    have hterm : ∀ k : Fin N,
        Tendsto (fun n ↦ ∫ τ in (0 : ℝ)..t,
          w n τ k • streamVelocity (h k) (statePos hΩ hb hT (w n) γ₀ τ s)) atTop
          (𝓝 (∫ τ in (0 : ℝ)..t, u_star τ k • streamVelocity (h k) (X_lim τ s))) := by
      intro k
      have hvk_unif : UniformContinuousOn (streamVelocity (h k)) (closure Ω) :=
        hΩ.isBounded.isCompact_closure.uniformContinuousOn_of_continuous (hvk_cont k)
      have hF_unif : TendstoUniformlyOn
          (fun n τ ↦ streamVelocity (h k) (statePos hΩ hb hT (w n) γ₀ τ s))
          (fun τ ↦ streamVelocity (h k) (X_lim τ s)) atTop (Icc 0 T) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro η hη
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hvk_unif η hη
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hX_unif s hs) δ hδ_pos] with n hn τ hτ
        exact hδ _ (hX_lim_cl τ hτ s hs) _ (statePos_mem_closure hΩ hb hT (w n) hγ hτ hs) (hn τ hτ)
      exact tendsto_weak_strong_integral hT hw_norm hw_weak k ht
        (fun n ↦ (hvk_cont k).comp (continuousOn_statePos_time hΩ hb hT (w n) γ₀ s)
          fun τ hτ ↦ statePos_mem_closure hΩ hb hT (w n) hγ hτ hs)
        ((hvk_cont k).comp (hX_lim_cont s hs) fun τ hτ ↦ hX_lim_cl τ hτ s hs)
        hF_unif
    have hsum_lim : Tendsto (fun n ↦ γ₀ s + ∑ k : Fin N, ∫ τ in (0 : ℝ)..t,
        w n τ k • streamVelocity (h k) (statePos hΩ hb hT (w n) γ₀ τ s)) atTop
        (𝓝 (γ₀ s + ∑ k : Fin N, ∫ τ in (0 : ℝ)..t,
          u_star τ k • streamVelocity (h k) (X_lim τ s))) :=
      tendsto_const_nhds.add (tendsto_finset_sum_seq Finset.univ fun k _ ↦ hterm k)
    have hvn_int : ∀ (v' : ControlSpace N T) (X' : ℝ → EuclideanSpace ℝ (Fin 2)),
        ContinuousOn X' (Icc 0 T) → (∀ τ ∈ Icc 0 T, X' τ ∈ closure Ω) →
        ∑ k : Fin N, ∫ τ in (0 : ℝ)..t, v' τ k • streamVelocity (h k) (X' τ) =
          ∫ τ in (0 : ℝ)..t, ∑ k : Fin N, v' τ k • streamVelocity (h k) (X' τ) :=
      fun v' X' hXc hXcl ↦
        (intervalIntegral_finset_sum fun k _ ↦
          intervalIntegrable_control_smul_cont v' k ht ((hvk_cont k).comp hXc hXcl)).symm
    have hlhs : Tendsto (fun n ↦ statePos hΩ hb hT (w n) γ₀ t s) atTop (𝓝 (X_lim t s)) :=
      (hX_unif s hs).tendsto_at ht
    have heq_n : ∀ n, statePos hΩ hb hT (w n) γ₀ t s =
        γ₀ s + ∑ k : Fin N, ∫ τ in (0 : ℝ)..t,
          w n τ k • streamVelocity (h k) (statePos hΩ hb hT (w n) γ₀ τ s) := fun n ↦ by
      rw [statePos_eq_add_intervalIntegral hΩ hb hT (w n) hγ ht hs,
        hvn_int (w n) (fun τ ↦ statePos hΩ hb hT (w n) γ₀ τ s)
          (continuousOn_statePos_time hΩ hb hT (w n) γ₀ s)
          (fun τ hτ ↦ statePos_mem_closure hΩ hb hT (w n) hγ hτ hs)]
    rw [← hvn_int u_star (fun τ ↦ X_lim τ s) (hX_lim_cont s hs)
      (fun τ hτ ↦ hX_lim_cl τ hτ s hs)]
    exact tendsto_nhds_unique hlhs (by simpa only [← heq_n] using hsum_lim)
  have ha_lim_eq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
      a_lim t s = curveDeriv γ₀ s + ∫ τ in (0 : ℝ)..t,
        velJacobian h (u_star τ) (X_lim τ s) (a_lim τ s) := by
    intro s hs t ht
    have ha_bdd : ∀ τ ∈ Icc 0 T, ‖a_lim τ s‖ ≤ Ma := fun τ hτ ↦ by
      rw [← dist_zero_right, ← Metric.mem_closedBall]
      exact Metric.isClosed_closedBall.mem_of_tendsto ((ha_unif s hs).tendsto_at hτ)
        (Eventually.of_forall fun n ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact norm_stateTan_le_of_admissible hΩ hb hT (hv_mem (ψ n)) hγ hτ hs)
    have hGk_cont : ∀ k : Fin N,
        ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          symplecticJ (fderiv ℝ (gradient (h k)) q.1 q.2))
          (closure Ω ×ˢ Metric.closedBall 0 Ma) := fun k ↦ by
      have hg_smooth : ContDiffOn ℝ 2 (gradient (h k)) W :=
        ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff.contDiffOn).comp
          (((hb'.2.2.1 k).fderiv_of_isOpen hb'.1 (m := 2) (by simp))) (mapsTo_univ _ _)
      have hfd_cont : ContinuousOn (fderiv ℝ (gradient (h k))) (closure Ω) :=
        (hg_smooth.continuousOn_fderiv_of_isOpen hb'.1 (by norm_num)).mono hb'.2.1
      have happ : ContinuousOn
          (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            fderiv ℝ (gradient (h k)) q.1 q.2)
          (closure Ω ×ˢ Metric.closedBall 0 Ma) :=
        isBoundedBilinearMap_apply.continuous.comp_continuousOn
          ((hfd_cont.comp continuousOn_fst
            fun q (hq : q ∈ closure Ω ×ˢ Metric.closedBall 0 Ma) ↦ hq.1).prodMk continuousOn_snd)
      exact symplecticJ.continuous.comp_continuousOn happ
    have hterm : ∀ k : Fin N,
        Tendsto (fun n ↦ ∫ τ in (0 : ℝ)..t,
          w n τ k • symplecticJ (fderiv ℝ (gradient (h k))
            (statePos hΩ hb hT (w n) γ₀ τ s) (stateTan hΩ hb hT (w n) γ₀ τ s))) atTop
          (𝓝 (∫ τ in (0 : ℝ)..t,
            u_star τ k • symplecticJ (fderiv ℝ (gradient (h k)) (X_lim τ s) (a_lim τ s)))) := by
      intro k
      let G : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun q ↦ symplecticJ (fderiv ℝ (gradient (h k)) q.1 q.2)
      have hG_unif : UniformContinuousOn G (closure Ω ×ˢ Metric.closedBall 0 Ma) :=
        (hΩ.isBounded.isCompact_closure.prod
          (isCompact_closedBall 0 Ma)).uniformContinuousOn_of_continuous (hGk_cont k)
      have hF_unif : TendstoUniformlyOn
          (fun n τ ↦ G (statePos hΩ hb hT (w n) γ₀ τ s, stateTan hΩ hb hT (w n) γ₀ τ s))
          (fun τ ↦ G (X_lim τ s, a_lim τ s)) atTop (Icc 0 T) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro η hη
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hG_unif η hη
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hX_unif s hs) δ hδ_pos,
          Metric.tendstoUniformlyOn_iff.mp (ha_unif s hs) δ hδ_pos] with n hnX hna τ hτ
        have hpair_lt : dist (X_lim τ s, a_lim τ s)
            (statePos hΩ hb hT (w n) γ₀ τ s, stateTan hΩ hb hT (w n) γ₀ τ s) < δ :=
          max_lt (hnX τ hτ) (hna τ hτ)
        exact hδ _ ⟨hX_lim_cl τ hτ s hs, by
            rw [Metric.mem_closedBall, dist_zero_right]; exact ha_bdd τ hτ⟩
          _ ⟨statePos_mem_closure hΩ hb hT (w n) hγ hτ hs, by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact norm_stateTan_le_of_admissible hΩ hb hT (hv_mem (ψ n)) hγ hτ hs⟩ hpair_lt
      exact tendsto_weak_strong_integral hT hw_norm hw_weak k ht
        (fun n ↦ (hGk_cont k).comp
          ((continuousOn_statePos_time hΩ hb hT (w n) γ₀ s).prodMk
            (continuousOn_stateTan_time hΩ hb hT (w n) γ₀ s))
          fun τ hτ ↦ ⟨statePos_mem_closure hΩ hb hT (w n) hγ hτ hs, by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact norm_stateTan_le_of_admissible hΩ hb hT (hv_mem (ψ n)) hγ hτ hs⟩)
        ((hGk_cont k).comp ((hX_lim_cont s hs).prodMk (ha_lim_cont s hs))
          fun τ hτ ↦ ⟨hX_lim_cl τ hτ s hs, by
            rw [Metric.mem_closedBall, dist_zero_right]; exact ha_bdd τ hτ⟩)
        hF_unif
    have hsum_lim : Tendsto (fun n ↦ curveDeriv γ₀ s + ∑ k : Fin N, ∫ τ in (0 : ℝ)..t,
        w n τ k • symplecticJ (fderiv ℝ (gradient (h k))
          (statePos hΩ hb hT (w n) γ₀ τ s) (stateTan hΩ hb hT (w n) γ₀ τ s))) atTop
        (𝓝 (curveDeriv γ₀ s + ∑ k : Fin N, ∫ τ in (0 : ℝ)..t,
          u_star τ k • symplecticJ (fderiv ℝ (gradient (h k)) (X_lim τ s) (a_lim τ s)))) :=
      tendsto_const_nhds.add (tendsto_finset_sum_seq Finset.univ fun k _ ↦ hterm k)
    have hvn_int : ∀ (v' : ControlSpace N T) (X' a' : ℝ → EuclideanSpace ℝ (Fin 2)),
        ContinuousOn X' (Icc 0 T) → ContinuousOn a' (Icc 0 T) →
        (∀ τ ∈ Icc 0 T, X' τ ∈ closure Ω) → (∀ τ ∈ Icc 0 T, ‖a' τ‖ ≤ Ma) →
        ∑ k : Fin N, ∫ τ in (0 : ℝ)..t,
            v' τ k • symplecticJ (fderiv ℝ (gradient (h k)) (X' τ) (a' τ)) =
          ∫ τ in (0 : ℝ)..t, velJacobian h (v' τ) (X' τ) (a' τ) := by
      intro v' X' a' hXc hac hXcl habdd
      have heq_f : (fun τ ↦ velJacobian h (v' τ) (X' τ) (a' τ)) =
          fun τ ↦ ∑ k : Fin N,
            v' τ k • symplecticJ (fderiv ℝ (gradient (h k)) (X' τ) (a' τ)) := by
        ext τ; rw [velJacobian_def]; simp [ContinuousLinearMap.comp_apply]
      rw [heq_f]
      refine (intervalIntegral_finset_sum fun k _ ↦
        intervalIntegrable_control_smul_cont v' k ht ((hGk_cont k).comp (hXc.prodMk hac)
          fun τ hτ ↦ ⟨hXcl τ hτ, by
            rw [Metric.mem_closedBall, dist_zero_right]; exact habdd τ hτ⟩)).symm
    have hlhs : Tendsto (fun n ↦ stateTan hΩ hb hT (w n) γ₀ t s) atTop (𝓝 (a_lim t s)) :=
      (ha_unif s hs).tendsto_at ht
    have heq_n : ∀ n, stateTan hΩ hb hT (w n) γ₀ t s =
        curveDeriv γ₀ s + ∑ k : Fin N, ∫ τ in (0 : ℝ)..t,
          w n τ k • symplecticJ (fderiv ℝ (gradient (h k))
            (statePos hΩ hb hT (w n) γ₀ τ s) (stateTan hΩ hb hT (w n) γ₀ τ s)) := fun n ↦ by
      rw [stateTan_eq_add_intervalIntegral hΩ hb hT (w n) hγ ht hs,
        hvn_int (w n) (fun τ ↦ statePos hΩ hb hT (w n) γ₀ τ s)
          (fun τ ↦ stateTan hΩ hb hT (w n) γ₀ τ s)
          (continuousOn_statePos_time hΩ hb hT (w n) γ₀ s)
          (continuousOn_stateTan_time hΩ hb hT (w n) γ₀ s)
          (fun τ hτ ↦ statePos_mem_closure hΩ hb hT (w n) hγ hτ hs)
          (fun τ hτ ↦ norm_stateTan_le_of_admissible hΩ hb hT (hv_mem (ψ n)) hγ hτ hs)]
    rw [← hvn_int u_star (fun τ ↦ X_lim τ s) (fun τ ↦ a_lim τ s)
      (hX_lim_cont s hs) (ha_lim_cont s hs) (fun τ hτ ↦ hX_lim_cl τ hτ s hs) ha_bdd]
    exact tendsto_nhds_unique hlhs (by simpa only [← heq_n] using hsum_lim)
  -- Identify `(X_lim, a_lim) = (X*, a*)` via uniqueness (`state_unique`).
  have ha_star_eq : ∀ s ∈ Icc (0 : ℝ) 1, a_lim T s = stateTan hΩ hb hT u_star γ₀ T s := fun s hs ↦
    (state_unique hΩ hb hT u_star hγ hs (hX_lim_cont s hs) (ha_lim_cont s hs)
      (fun r hr ↦ hX_lim_cl r hr s hs) (hX_lim_eq s hs) (ha_lim_eq s hs)).2 ⟨hT, le_rfl⟩
  -- Step 4: convergence of terminal length and weak lsc of Gram penalty.
  have hlen_lim : Tendsto (fun n ↦ regInterfaceLength hΩ hb hT ε (w n) γ₀ T) atTop
      (𝓝 (regInterfaceLength hΩ hb hT ε u_star γ₀ T)) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hψ_lim η hη
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hcont_w : ContinuousOn (fun s ↦ regNorm ε (stateTan hΩ hb hT (w n) γ₀ T s)) (Icc 0 1) :=
      (lipschitzWith_one_regNorm hε).continuous.comp_continuousOn
        ((continuousOn_stateTan hΩ hb hT (w n) hγ).comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs ↦ ⟨⟨hT, le_rfl⟩, hs⟩)
    have hcont_s : ContinuousOn (fun s ↦ regNorm ε (stateTan hΩ hb hT u_star γ₀ T s)) (Icc 0 1) :=
      (lipschitzWith_one_regNorm hε).continuous.comp_continuousOn
        ((continuousOn_stateTan hΩ hb hT u_star hγ).comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs ↦ ⟨⟨hT, le_rfl⟩, hs⟩)
    rw [Real.dist_eq, regInterfaceLength_def, regInterfaceLength_def,
      ← intervalIntegral.integral_sub (hcont_w.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (hcont_s.intervalIntegrable_of_Icc (μ := volume) zero_le_one), ← Real.norm_eq_abs]
    have hpt : ∀ s ∈ Ioc (0 : ℝ) 1,
        ‖regNorm ε (stateTan hΩ hb hT (w n) γ₀ T s) -
          regNorm ε (stateTan hΩ hb hT u_star γ₀ T s)‖ ≤ dist (Y (ψ n)) Y_lim := by
      intro s hs
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      have hp : (T, s) ∈ K := ⟨⟨hT, le_rfl⟩, hsI⟩
      have hlip : ‖regNorm ε (stateTan hΩ hb hT (w n) γ₀ T s) -
          regNorm ε (stateTan hΩ hb hT u_star γ₀ T s)‖ ≤
          ‖stateTan hΩ hb hT (w n) γ₀ T s - stateTan hΩ hb hT u_star γ₀ T s‖ := by
        simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
          (lipschitzWith_one_regNorm hε).dist_le_mul _ _
      calc ‖regNorm ε (stateTan hΩ hb hT (w n) γ₀ T s) -
              regNorm ε (stateTan hΩ hb hT u_star γ₀ T s)‖
        _ ≤ dist (stateTan hΩ hb hT (w n) γ₀ T s) (a_lim T s) := by
            rw [ha_star_eq s hsI, dist_eq_norm]; exact hlip
        _ = dist (Y (ψ n) ⟨(T, s), hp⟩).2 (Y_lim ⟨(T, s), hp⟩).2 := by
            simp [Y, a_lim, w, hp]
        _ ≤ dist (Y (ψ n) ⟨(T, s), hp⟩) (Y_lim ⟨(T, s), hp⟩) := le_max_right _ _
        _ ≤ dist (Y (ψ n)) Y_lim := BoundedContinuousFunction.dist_coe_le_dist _
    calc ‖∫ s in (0 : ℝ)..1, (regNorm ε (stateTan hΩ hb hT (w n) γ₀ T s) -
            regNorm ε (stateTan hΩ hb hT u_star γ₀ T s))‖
      _ ≤ ∫ _ in (0 : ℝ)..1, dist (Y (ψ n)) Y_lim :=
          intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall hpt)
            intervalIntegrable_const
      _ = dist (Y (ψ n)) Y_lim := by simp
      _ < η := hN₀ n hn
  have hJ_sub_lim : Tendsto (fun n ↦ J (w n)) atTop (𝓝 J_inf) :=
    (hJ_seq_lim.comp hφ_mono.tendsto_atTop).comp hψ_mono.tendsto_atTop
  have hJ_star_le : J u_star ≤ J_inf := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hev_pen := controlPenalty_weak_lsc hΩ hb hT hlam hw_weak (half_pos hδ)
    have hev_len : ∀ᶠ n in atTop,
        regInterfaceLength hΩ hb hT ε (w n) γ₀ T ≤
          regInterfaceLength hΩ hb hT ε u_star γ₀ T + δ / 2 := by
      filter_upwards [Filter.eventually_atTop.mpr
        ((Metric.tendsto_atTop.mp hlen_lim) (δ / 2) (half_pos hδ))] with n hn
      rw [Real.dist_eq] at hn
      linarith [(abs_lt.mp hn).2]
    have hev_J : ∀ᶠ n in atTop, J u_star - δ ≤ J (w n) := by
      filter_upwards [hev_pen, hev_len] with n hpen hlen
      dsimp only [J]
      rw [costFunctional_def, costFunctional_def]
      linarith
    exact (sub_le_iff_le_add.mp (ge_of_tendsto hJ_sub_lim hev_J))
  exact ⟨u_star, hu_star_mem, fun u hu ↦ hJ_star_le.trans (csInf_le hS_bdd ⟨u, hu, rfl⟩)⟩

/-- **Theorem `prop:H3`** (Well-posedness of the state system and existence of a minimizer):
combines Theorem `prop:H3`(i) and Theorem `prop:H3`(ii) in a single statement matching
Section 3.1 of the paper. -/
theorem theorem_H3 {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T R_u lam ε : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (hR : 0 ≤ R_u) (hlam : 0 ≤ lam) (hε : 0 < ε) (hγ : IsW2InfCurve Ω γ₀) :
    ((∀ (u : ControlSpace N T) (t : ℝ) (j m : ℕ), m ≤ j → j ≤ 3 → ∀ x ∈ closure Ω,
      ‖iteratedFDeriv ℝ m (streamFun h u t) x‖ ≤ Real.sqrt N * basisConst Ω h j * ‖u t‖) ∧
    (∀ (u : ControlSpace N T) {t : ℝ}, t ∈ Icc 0 T →
      ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ∈ closure Ω →
        hamiltonianFlow hΩ hb hT u t x ∈ closure Ω) ∧
    (∀ (u : ControlSpace N T),
      ContinuousOn (fun p : ℝ × ℝ ↦ statePos hΩ hb hT u γ₀ p.1 p.2) (Icc 0 T ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ stateTan hΩ hb hT u γ₀ p.1 p.2) (Icc 0 T ×ˢ Icc 0 1) ∧
      (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 1, statePos hΩ hb hT u γ₀ t s ∈ closure Ω) ∧
      (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 1,
        statePos hΩ hb hT u γ₀ t s =
          γ₀ s + ∫ τ in (0 : ℝ)..t,
            ∑ k : Fin N, u τ k • streamVelocity (h k) (statePos hΩ hb hT u γ₀ τ s)) ∧
      (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 1,
        stateTan hΩ hb hT u γ₀ t s =
          curveDeriv γ₀ s + ∫ τ in (0 : ℝ)..t,
            velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s) (stateTan hΩ hb hT u γ₀ τ s)) ∧
      (∀ (X' a' : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
        (∀ s ∈ Icc 0 1, ContinuousOn (fun t ↦ X' t s) (Icc 0 T)) →
        (∀ s ∈ Icc 0 1, ContinuousOn (fun t ↦ a' t s) (Icc 0 T)) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 1, X' t s ∈ closure Ω) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 1,
          X' t s = γ₀ s + ∫ τ in (0 : ℝ)..t, ∑ k : Fin N, u τ k • streamVelocity (h k) (X' τ s)) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 1,
          a' t s = curveDeriv γ₀ s + ∫ τ in (0 : ℝ)..t, velJacobian h (u τ) (X' τ s) (a' τ s)) →
        ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 1,
          X' t s = statePos hΩ hb hT u γ₀ t s ∧ a' t s = stateTan hΩ hb hT u γ₀ t s)) ∧
    (∀ (u : ControlSpace N T),
      ContinuousOn (fun t ↦ regInterfaceLength hΩ hb hT ε u γ₀ t) (Icc 0 T)) ∧
    Continuous (fun u : ControlSpace N T ↦ costFunctional hΩ hb hT lam ε γ₀ u)) ∧
    (∃ u_star ∈ admissibleControls N T R_u,
      ∀ u ∈ admissibleControls N T R_u,
        costFunctional hΩ hb hT lam ε γ₀ u_star ≤ costFunctional hΩ hb hT lam ε γ₀ u) :=
  ⟨theorem_H3_part_i hΩ hb hT lam hε hγ, theorem_H3_part_ii hΩ hb hT hR hlam hε hγ⟩

end DirectMethod

end Papers.arxiv_2605_04688
