module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damiano Greco, Tadahiro Oh, Philippe Sosoe,
   Yuzhao Wang, "Normal form approach to unconditional well-posedness of the periodic stochastic
   Korteweg-de Vries equation with an additive noise", arXiv:2610.29935,
   https://arxiv.org/abs/2610.29935. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29935.TruncatedNormalFormContinuity
public import Papers.arxiv_2610_29935.RegularizedSKdV

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Section 5.3 Unconditional Uniqueness and Lemma 5.6 (`LEM:id`) Duhamel Identification

This module connects the truncated stochastic normal-form equation of Section 5.2 back to the
mild Duhamel formulation of the periodic stochastic Korteweg–de Vries equation (`IsSKdVMildSolOn`):

1. **Unconditional uniqueness up to stopping times and on $[0, T]$** (Section 5.3,
`skdv_unconditional_unique_stopped` and
   `skdv_unconditional_unique_on_interval`), proved for arbitrary continuous adapted $L^2_0$
   mild solutions without auxiliary function-space or moment assumptions; and
2. **Lemma 5.6 (`\label{LEM:id}`, `lemma_id_truncated_sol`)**: for $R \ge \|u_0\|_{L^2} + 2$ and
   $K \ge K_*(R)$, if $\bm{u}$ solves `IsTruncStochNFSolOn`, then $u(t) = S(t)\bm{u}(t)$ almost
   surely solves `IsSKdVMildSolOn` on $[0, \tau_{R - 1}^u]$ and obeys the $(R, K)$-independent
   stopped $L^2$ energy bound $\mathbb{E}[\sup_{t \le \tau_{R - 1}^u} \|u(t)\|_{L^2}^2] \le
   \mathrm{skdvEnergyBound}\ u_0\ T\ \Phi$.

## Main declarations

* `Papers.arxiv_2610_29935.skdv_unconditional_unique_stopped`: unconditional uniqueness on
  $[0, \tau]$ for any bounded stopping time $\tau \le T$.
* `Papers.arxiv_2610_29935.skdv_unconditional_unique_on_interval`: unconditional uniqueness in
  $C([0, T]; L^2_0(\mathbb{T}))$ (Section 5.3).
* `Papers.arxiv_2610_29935.lemma_id_truncated_sol`: **Lemma 5.6**.

## Source correspondence

* Section 5.2 (Lemma 5.6 `\label{LEM:id}`, eqs. (5.22)–(5.30)) and Section 5.3
  (`\label{SUBSEC:5.3}`, eq. (5.34)) of `SKdVNF_arXiv.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace Interval

namespace Papers.arxiv_2610_29935

/-! ### Section 1: Hitting-Time Comparison, Modewise Bilinear Bounds, and Borel–Cantelli Helpers -/

section Helpers

/-- At any hitting time strictly before `T`, a continuous path has norm at least `R`
(eq. (5.32)). -/
theorem norm_ge_of_hitTime_lt_T {Ω : Type*} {T : ℝ≥0} {R : ℝ}
    {u : ℝ≥0 → Ω → RealHSpaceZero 0} {ω : Ω}
    (hcont : ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T))
    (hlt : hitTime T R u ω < T) :
    R ≤ ‖u (hitTime T R u ω) ω‖ := by
  have hmem := firstHitTime_mem_of_continuousOn (M := R) hcont
  rw [← hitTime_def] at hmem
  rcases hmem with ⟨_, hR⟩ | hT
  · exact hR
  · exact absurd hT hlt.ne

/-- If `‖u 0 ω‖ ≤ R` and `u · ω` is continuous on `Iic T`, then `‖u s ω‖ ≤ R` for all
`s ≤ hitTime T R u ω` (including when `hitTime T R u ω = 0`). -/
theorem norm_le_of_le_hitTime_of_init_le {Ω : Type*} {T : ℝ≥0} {R : ℝ}
    {u : ℝ≥0 → Ω → RealHSpaceZero 0} {ω : Ω}
    (hcont : ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T))
    (h0 : ‖u 0 ω‖ ≤ R) {s : ℝ≥0} (hs : s ≤ hitTime T R u ω) :
    ‖u s ω‖ ≤ R := by
  rcases eq_zero_or_pos (hitTime T R u ω) with hτ0 | hτpos
  · rw [le_zero_iff.1 (hs.trans_eq hτ0)]; exact h0
  · exact norm_le_of_le_hitTime_of_pos hcont hτpos hs

/-- Isometry invariance of `hitTime`: processes with equal pointwise norms on `Iic T` have
identical hitting times. -/
theorem hitTime_eq_of_norm_eq {Ω : Type*} {T : ℝ≥0} (R : ℝ)
    {u v : ℝ≥0 → Ω → RealHSpaceZero 0} {ω : Ω}
    (h : ∀ t ≤ T, ‖u t ω‖ = ‖v t ω‖) :
    hitTime T R u ω = hitTime T R v ω := by
  rw [hitTime_def, hitTime_def, ProbabilityTheory.firstHitTime, ProbabilityTheory.firstHitTime]
  congr 1; congr 1; ext t
  exact ⟨fun ⟨ht, hR⟩ ↦ ⟨ht, by rwa [← h t ht]⟩, fun ⟨ht, hR⟩ ↦ ⟨ht, by rwa [h t ht]⟩⟩

/-- **Consistency of nested hitting times (eq. (5.30))**:
if `R₁ < R₂` and `u₁ = u₂` on `[0, min (hitTime T R₁ u₁ ω) (hitTime T R₂ u₂ ω)]`, then
`hitTime T R₁ u₁ ω ≤ hitTime T R₂ u₂ ω`. -/
theorem hitTime_le_hitTime_of_eq_on_min {Ω : Type*} {T : ℝ≥0} {R₁ R₂ : ℝ} (hR : R₁ < R₂)
    {u₁ u₂ : ℝ≥0 → Ω → RealHSpaceZero 0} {ω : Ω}
    (_hc₁ : ContinuousOn (fun t : ℝ≥0 ↦ u₁ t ω) (Iic T))
    (hc₂ : ContinuousOn (fun t : ℝ≥0 ↦ u₂ t ω) (Iic T))
    (heq : ∀ t ≤ min (hitTime T R₁ u₁ ω) (hitTime T R₂ u₂ ω), u₁ t ω = u₂ t ω) :
    hitTime T R₁ u₁ ω ≤ hitTime T R₂ u₂ ω := by
  by_contra hlt
  have hσ_lt : hitTime T R₂ u₂ ω < hitTime T R₁ u₁ ω := lt_of_not_ge hlt
  have hσ_T : hitTime T R₂ u₂ ω < T := hσ_lt.trans_le (hitTime_le T R₁ u₁ ω)
  have hge := norm_ge_of_hitTime_lt_T hc₂ hσ_T
  have hlt_n := norm_lt_of_lt_hitTime hσ_lt
  have heq_σ := heq (hitTime T R₂ u₂ ω) (le_min hσ_lt.le le_rfl)
  rw [← heq_σ] at hge
  linarith

/-- **Perturbative hitting-time comparison (eq. (5.25))**:
if `R₁ + δ ≤ R₂` and `‖v t ω - u t ω‖ ≤ δ` for all `t ≤ hitTime T R₂ v ω`, then
`hitTime T R₁ u ω ≤ hitTime T R₂ v ω`. -/
theorem hitTime_le_hitTime_of_sub_le {Ω : Type*} {T : ℝ≥0} {R₁ R₂ δ : ℝ}
    (hδ : R₁ + δ ≤ R₂)
    {u v : ℝ≥0 → Ω → RealHSpaceZero 0} {ω : Ω}
    (_hu : ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T))
    (hv : ContinuousOn (fun t : ℝ≥0 ↦ v t ω) (Iic T))
    (hsub : ∀ t ≤ hitTime T R₂ v ω, ‖v t ω - u t ω‖ ≤ δ) :
    hitTime T R₁ u ω ≤ hitTime T R₂ v ω := by
  by_contra hlt
  have hσ_lt : hitTime T R₂ v ω < hitTime T R₁ u ω := lt_of_not_ge hlt
  have hσ_T : hitTime T R₂ v ω < T := hσ_lt.trans_le (hitTime_le T R₁ u ω)
  have hge := norm_ge_of_hitTime_lt_T hv hσ_T
  have hlt_n := norm_lt_of_lt_hitTime hσ_lt
  have hd := hsub (hitTime T R₂ v ω) le_rfl
  have htri : ‖v (hitTime T R₂ v ω) ω‖ ≤
      ‖u (hitTime T R₂ v ω) ω‖ + ‖v (hitTime T R₂ v ω) ω - u (hitTime T R₂ v ω) ω‖ := by
    simpa [sub_add_cancel] using
      norm_add_le (u (hitTime T R₂ v ω) ω) (v (hitTime T R₂ v ω) ω - u (hitTime T R₂ v ω) ω)
  linarith

/-- Single Fourier mode bound `‖v.coeff n‖ ≤ ‖v‖` on `RealHSpaceZero 0`. -/
theorem norm_coeff_realHSpaceZero_le (v : RealHSpaceZero 0) (n : ℤ) :
    ‖v.coeff n‖ ≤ ‖v‖ := by
  have hsum : Summable (fun m : ℤ ↦ ‖v.coeff m‖ ^ 2) :=
    (l2s_zero_le le_rfl (summable_coeff_realHSpaceZero v)).1
  have htsum : (∑' m : ℤ, ‖v.coeff m‖ ^ 2) = ‖v‖ ^ 2 := by
    rw [← l2sNorm_coeff_realHSpaceZero v, l2sNorm_sq]
    simp [TauCeti.CircleSobolev.weight_zero_left]
  have hle : ‖v.coeff n‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    (hsum.le_tsum n fun _ _ ↦ sq_nonneg _).trans_eq htsum
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hle

/-- Modewise identity `opN1Coeff (some M_g) = opN1Coeff none` whenever `n.natAbs ≤ M_g`. -/
theorem opN1Coeff_some_eq_none_of_natAbs_le {M_g : ℕ} {n : ℤ} (hn : n.natAbs ≤ M_g)
    (t : ℝ) (a b : ℤ → ℂ) :
    opN1Coeff (some M_g) t a b n = opN1Coeff none t a b n := by
  rw [opN1Coeff_def, opN1Coeff_def]
  have hm : inMode (some M_g) n := by rw [inMode_some]; exact hn
  simp [hm, inMode_none]

/-- Cauchy–Schwarz summability and norm bound for the oscillatory convolution
$\sum_{n_1} e^{i t \mu(n, n_1, n - n_1)} \widehat{u}(n_1)\widehat{w}(n - n_1)$ on
$L^2_0(\mathbb{T})$. -/
theorem summable_and_norm_tsum_oscPhase_mul_le (t : ℝ) (u w : RealHSpaceZero 0) (n : ℤ) :
    Summable (fun n₁ : ℤ ↦ oscPhase t (modulation n n₁ (n - n₁)) * u.coeff n₁ * w.coeff (n - n₁)) ∧
    ‖∑' n₁ : ℤ, oscPhase t (modulation n n₁ (n - n₁)) * u.coeff n₁ * w.coeff (n - n₁)‖ ≤
      ‖u‖ * ‖w‖ := by
  have hu_l2 : Summable (fun m : ℤ ↦ ‖u.coeff m‖ ^ 2) :=
    (l2s_zero_le le_rfl (summable_coeff_realHSpaceZero u)).1
  have hw_l2 : Summable (fun m : ℤ ↦ ‖w.coeff m‖ ^ 2) :=
    (l2s_zero_le le_rfl (summable_coeff_realHSpaceZero w)).1
  have hcs := cauchy_schwarz_tsum_sq (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    hu_l2 ((Equiv.subLeft n).summable_iff.2 hw_l2)
  have hpt (n₁ : ℤ) :
      ‖oscPhase t (modulation n n₁ (n - n₁)) * u.coeff n₁ * w.coeff (n - n₁)‖ =
        ‖u.coeff n₁‖ * ‖w.coeff (n - n₁)‖ := by
    simp [norm_oscPhase]
  have hsum : Summable (fun n₁ : ℤ ↦
      oscPhase t (modulation n n₁ (n - n₁)) * u.coeff n₁ * w.coeff (n - n₁)) :=
    Summable.of_norm_bounded hcs.1 fun n₁ ↦ (hpt n₁).le
  refine ⟨hsum, ?_⟩
  have htsum_u : (∑' m : ℤ, ‖u.coeff m‖ ^ 2) = ‖u‖ ^ 2 := by
    rw [← l2sNorm_coeff_realHSpaceZero u, l2sNorm_sq]
    simp [TauCeti.CircleSobolev.weight_zero_left]
  have htsum_w : (∑' i : ℤ, ‖w.coeff (n - i)‖ ^ 2) = ‖w‖ ^ 2 := by
    have h1 := (Equiv.subLeft n).tsum_eq (fun m ↦ ‖w.coeff m‖ ^ 2)
    simp only [Equiv.subLeft_apply] at h1
    rw [h1, ← l2sNorm_coeff_realHSpaceZero w, l2sNorm_sq]
    simp [TauCeti.CircleSobolev.weight_zero_left]
  have hsq : (∑' n₁ : ℤ, ‖u.coeff n₁‖ * ‖w.coeff (n - n₁)‖) ^ 2 ≤ (‖u‖ * ‖w‖) ^ 2 := by
    refine hcs.2.trans_eq ?_
    simp only [Equiv.subLeft_apply]
    rw [htsum_u, htsum_w, mul_pow]
  have hle_abs : (∑' n₁ : ℤ, ‖u.coeff n₁‖ * ‖w.coeff (n - n₁)‖) ≤ ‖u‖ * ‖w‖ :=
    (pow_le_pow_iff_left₀ (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg u) (norm_nonneg w)) two_ne_zero).1 hsq
  calc ‖∑' n₁ : ℤ, oscPhase t (modulation n n₁ (n - n₁)) * u.coeff n₁ * w.coeff (n - n₁)‖
      ≤ ∑' n₁ : ℤ, ‖oscPhase t (modulation n n₁ (n - n₁)) * u.coeff n₁ * w.coeff (n - n₁)‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ = ∑' n₁ : ℤ, ‖u.coeff n₁‖ * ‖w.coeff (n - n₁)‖ := tsum_congr hpt
    _ ≤ ‖u‖ * ‖w‖ := hle_abs

/-- Pointwise scalar Lipschitz bound for a single Fourier mode `n` of `opN1Coeff none` on
$L^2_0(\mathbb{T})$. -/
theorem norm_opN1Coeff_diag_sub_le (t : ℝ) (v₁ v₂ : RealHSpaceZero 0) (n : ℤ) :
    ‖opN1Coeff none t v₁.coeff v₁.coeff n - opN1Coeff none t v₂.coeff v₂.coeff n‖ ≤
      |(n : ℝ)| * (‖v₁‖ + ‖v₂‖) * ‖v₁ - v₂‖ := by
  let d : RealHSpaceZero 0 := v₁ - v₂
  obtain ⟨hs_11, _⟩ := summable_and_norm_tsum_oscPhase_mul_le t v₁ v₁ n
  obtain ⟨hs_22, _⟩ := summable_and_norm_tsum_oscPhase_mul_le t v₂ v₂ n
  obtain ⟨hs_1d, hbd_1d⟩ := summable_and_norm_tsum_oscPhase_mul_le t v₁ d n
  obtain ⟨hs_d2, hbd_d2⟩ := summable_and_norm_tsum_oscPhase_mul_le t d v₂ n
  have hsub_tsum :
      (∑' n₁ : ℤ, oscPhase t (modulation n n₁ (n - n₁)) * v₁.coeff n₁ * v₁.coeff (n - n₁)) -
        (∑' n₁ : ℤ, oscPhase t (modulation n n₁ (n - n₁)) * v₂.coeff n₁ * v₂.coeff (n - n₁)) =
      (∑' n₁ : ℤ, oscPhase t (modulation n n₁ (n - n₁)) * v₁.coeff n₁ * d.coeff (n - n₁)) +
        ∑' n₁ : ℤ, oscPhase t (modulation n n₁ (n - n₁)) * d.coeff n₁ * v₂.coeff (n - n₁) := by
    rw [← hs_11.tsum_sub hs_22, ← hs_1d.tsum_add hs_d2]
    refine tsum_congr fun n₁ ↦ ?_
    simp only [d, RealHSpaceZero.coeff_sub]
    ring
  have heq : opN1Coeff none t v₁.coeff v₁.coeff n - opN1Coeff none t v₂.coeff v₂.coeff n =
      (-Complex.I * (n : ℂ)) *
        ((∑' n₁ : ℤ, oscPhase t (modulation n n₁ (n - n₁)) * v₁.coeff n₁ * d.coeff (n - n₁)) +
          ∑' n₁ : ℤ, oscPhase t (modulation n n₁ (n - n₁)) * d.coeff n₁ * v₂.coeff (n - n₁)) := by
    rw [opN1Coeff_def, opN1Coeff_def]
    simp only [inMode_none, ↓reduceIte, ← mul_sub, hsub_tsum]
  rw [heq, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_intCast]
  calc |(n : ℝ)| * ‖(∑' n₁ : ℤ,
          oscPhase t (modulation n n₁ (n - n₁)) * v₁.coeff n₁ * d.coeff (n - n₁)) +
        ∑' n₁ : ℤ, oscPhase t (modulation n n₁ (n - n₁)) * d.coeff n₁ * v₂.coeff (n - n₁)‖
      ≤ |(n : ℝ)| * (‖v₁‖ * ‖d‖ + ‖d‖ * ‖v₂‖) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hbd_1d hbd_d2))
          (abs_nonneg _)
    _ = |(n : ℝ)| * (‖v₁‖ + ‖v₂‖) * ‖v₁ - v₂‖ := by dsimp only [d]; ring

/-- Any mild solution `IsSKdVMildSolOn` on `[0, τ]` (`τ ≤ T`) with continuous paths and `Ψ 0 ω = 0`
satisfies `u 0 ω = u₀`. -/
theorem skdv_mild_eval_zero {Ω : Type*} {M : Option ℕ} {T τ : ℝ≥0} (hτ : τ ≤ T)
    {u₀ : RealHSpaceZero 0} {Ψ u : ℝ≥0 → Ω → RealHSpaceZero 0} {ω : Ω}
    (hu : ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T))
    (hΨ0 : Ψ 0 ω = 0) (hsol : IsSKdVMildSolOn M τ u₀ Ψ u ω) :
    u 0 ω = u₀ := by
  have hm := (isSKdVMildSolOn_iff_interaction_coeff M hτ u₀ Ψ u ω hu).1 hsol
  refine ext_realHSpaceZero fun n ↦ ?_
  have hn := hm n 0 (zero_le : (0 : ℝ≥0) ≤ τ)
  have hi0 : (∫ r in Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ),
      opN1Coeff M (r.toNNReal : ℝ)
        (interactionRep u r.toNNReal ω).coeff
        (interactionRep u r.toNNReal ω).coeff n) = 0 :=
    MeasureTheory.setIntegral_measure_zero _
      (by rw [NNReal.coe_zero, Real.volume_Icc, sub_self, ENNReal.ofReal_zero])
  have hp0 : (interactionRep Ψ 0 ω).coeff n = 0 := by
    simp [interactionRep_apply, hΨ0]
  have hu0 : (interactionRep u 0 ω).coeff n = (u 0 ω).coeff n := by
    simp [interactionRep_apply]
  rw [hu0, hi0, hp0, add_zero, add_zero] at hn
  exact hn

theorem IsSKdVMildSolOn.congr_on {Ω : Type*} {M : Option ℕ} {τ : ℝ≥0}
    {u₀ : RealHSpaceZero 0} {Ψ u₁ u₂ : ℝ≥0 → Ω → RealHSpaceZero 0} {ω : Ω}
    (h : IsSKdVMildSolOn M τ u₀ Ψ u₁ ω) (heq : ∀ s ≤ τ, u₂ s ω = u₁ s ω) :
    IsSKdVMildSolOn M τ u₀ Ψ u₂ ω := by
  intro ε hε t ht
  rw [heq t ht, h ε hε t ht]
  congr 2
  refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
  rw [heq r.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans ht)]

/-- Borel–Cantelli almost-sure convergence to `0` from geometric mean-square decay
`∫ ω, S j ω ^ 2 ∂P ≤ C * (1 / 4) ^ j`. -/
theorem ae_tendsto_zero_of_integral_sq_le_geometric {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hS_nn : ∀ j ω, 0 ≤ S j ω)
    (hS_int : ∀ j, Integrable (fun ω ↦ S j ω ^ 2) P)
    (hS_bd : ∀ j, ∫ ω, S j ω ^ 2 ∂P ≤ C * (1 / 4 : ℝ) ^ j) :
    ∀ᵐ ω ∂P, Tendsto (fun j : ℕ ↦ S j ω) atTop (𝓝 0) := by
  let Eset : ℕ → Set Ω := fun j ↦ {ω | (3 / 4 : ℝ) ^ j ≤ S j ω}
  have hsum : ∑' j : ℕ, P (Eset j) ≠ ⊤ := by
    have hle (j : ℕ) : P (Eset j) ≤ ENNReal.ofReal (C * (4 / 9 : ℝ) ^ j) := by
      have hsub : Eset j ⊆ {ω | (9 / 16 : ℝ) ^ j ≤ S j ω ^ 2} := fun ω hω ↦ by
        have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ j) hω 2
        have hp : ((3 / 4 : ℝ) ^ j) ^ 2 = (9 / 16 : ℝ) ^ j := by
          rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
        rwa [hp] at hsq
      have hmark := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hS_int j) ((9 / 16 : ℝ) ^ j)
      have hpos : (0 : ℝ) < (9 / 16 : ℝ) ^ j := by positivity
      have hreal : P.real (Eset j) ≤ C * (4 / 9 : ℝ) ^ j := by
        refine (measureReal_mono hsub (measure_ne_top P _)).trans ?_
        refine ((le_div_iff₀' hpos).2 (hmark.trans (hS_bd j))).trans_eq ?_
        rw [mul_div_assoc, ← div_pow]; norm_num
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (Eset j))]
      exact ENNReal.ofReal_le_ofReal hreal
    have hsumR : Summable (fun j : ℕ ↦ C * (4 / 9 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
    have hne : ∑' j : ℕ, ENNReal.ofReal (C * (4 / 9 : ℝ) ^ j) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg hC (by positivity)) hsumR]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hne (tsum_le_tsum hle)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  exact squeeze_zero' (Eventually.of_forall fun j ↦ hS_nn j ω)
    (hω.mono fun j hj ↦ le_of_not_ge hj)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

theorem dirichletProjRealZero_idem_of_le {N M : ℕ} (hNM : N ≤ M) (u₀ : RealHSpaceZero 0) :
    dirichletProjRealZero 0 M (dirichletProjRealZero 0 N u₀) = dirichletProjRealZero 0 N u₀ := by
  refine ext_realHSpaceZero fun n ↦ ?_
  rw [coeff_dirichletProjRealZero, coeff_dirichletProjRealZero]
  by_cases hn : |n| ≤ (N : ℤ)
  · simp [hn, hn.trans (Int.ofNat_le.2 hNM)]
  · simp [hn]

theorem coeff_hsTruncZero_eq_zero_of_not_le {N M : ℕ} (hNM : N ≤ M)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0) (f : RealHSpace 0) (n : ℤ)
    (hn : ¬ |n| ≤ (M : ℤ)) :
    (hsTruncZero 0 N Φ f).coeff n = 0 := by
  have hnN : ¬ |n| ≤ (N : ℤ) := fun h ↦ hn (h.trans (Int.ofNat_le.2 hNM))
  have hidem : (dirichletProjRealZero 0 N).comp (hsTruncZero 0 N Φ) = hsTruncZero 0 N Φ := by
    refine clm_ext_realFourierBasis fun k ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, hsTruncZero_realFourierBasis]
    split_ifs
    · exact dirichletProjRealZero_idem_of_le le_rfl (Φ (realFourierBasis k))
    · simp
  rw [← hidem, ContinuousLinearMap.comp_apply, coeff_dirichletProjRealZero]
  simp [hnN]

theorem skdvEnergyBound_trunc_le (N : ℕ) (u₀ : RealHSpaceZero 0) (T : ℝ≥0)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt) :
    skdvEnergyBound (dirichletProjRealZero 0 N u₀) T (hsTruncZero 0 N Φ) ≤
      skdvEnergyBound u₀ T Φ := by
  unfold skdvEnergyBound
  have h1 : ‖dirichletProjRealZero 0 N u₀‖ ^ 2 ≤ ‖u₀‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_dirichletProjRealZero_le N u₀) 2
  have h2 : (hsTruncZero 0 N Φ).hilbertSchmidtNorm ^ 2 ≤ Φ.hilbertSchmidtNorm ^ 2 :=
    pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      (hilbertSchmidtNorm_hsTruncZero_le 0 N Φ hΦ) 2
  exact add_le_add (mul_le_mul_of_nonneg_left h1 zero_le_two)
    (mul_le_mul_of_nonneg_left h2 (by positivity))

end Helpers

/-! ### Section 2: Unconditional Uniqueness on `[0, τ]` and `[0, T]` (Section 5.3) -/

section UnconditionalUniqueness

/-- **Unconditional pathwise uniqueness up to a stopping time (`skdv_unconditional_unique_stopped`,
Section 5.3 `\label{SUBSEC:5.3}`)**:
for any bounded `ℱ`-stopping time $\tau \le T$ and any two adapted continuous processes $u_1, u_2$
on $[0, T]$ with values in $L^2_0(\mathbb{T})$ solving `IsSKdVMildSolOn none (τ ω)` with the same
initial data $u_0 \in L^2_0(\mathbb{T})$ and stochastic convolution $\Psi$, we have
$u_1(t) = u_2(t)$ for all $t \in [0, \tau(\omega)]$ almost surely (with no auxiliary moment or
Bourgain-space assumptions). -/
theorem skdv_unconditional_unique_stopped {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {T : ℝ≥0} {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T)
    (hτ_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t})
    (u₀ : RealHSpaceZero 0) {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨ : IsStochConvInterZero ℱ P β 0 Φ T Ψinter)
    {u₁ u₂ : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hu₁_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u₁ t))
    (hu₁_c : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u₁ t ω) (Iic T))
    (hu₂_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u₂ t))
    (hu₂_c : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u₂ t ω) (Iic T))
    (hsol₁ : ∀ᵐ ω ∂P, IsSKdVMildSolOn none (τ ω) u₀ (stochConvZeroOfInter 0 Ψinter) u₁ ω)
    (hsol₂ : ∀ᵐ ω ∂P, IsSKdVMildSolOn none (τ ω) u₀ (stochConvZeroOfInter 0 Ψinter) u₂ ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ τ ω, u₁ t ω = u₂ t ω := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hΨ0 : ∀ ω, stochConvZeroOfInter 0 Ψinter 0 ω = 0 := fun ω ↦ by
    rw [stochConvZeroOfInter_apply, (isStochConvInterZero_iff.1 hΨ).eval_zero ω, map_zero]
  -- Modify `u₁, u₂` on the `ℱ 0`-measurable null sets `{ω | 0 < ‖uᵢ 0 ω - u₀‖}`
  let A₁ : Set Ω := (fun ω ↦ ‖u₁ 0 ω - u₀‖) ⁻¹' Ioi (0 : ℝ)
  let A₂ : Set Ω := (fun ω ↦ ‖u₂ 0 ω - u₀‖) ⁻¹' Ioi (0 : ℝ)
  have hA₁_F0 : MeasurableSet[ℱ 0] A₁ :=
    isOpen_Ioi.measurableSet.preimage
      ((continuous_norm.comp (continuous_id.sub continuous_const)).comp_stronglyMeasurable
        (hu₁_a 0 (zero_le : (0 : ℝ≥0) ≤ T))).measurable
  have hA₂_F0 : MeasurableSet[ℱ 0] A₂ :=
    isOpen_Ioi.measurableSet.preimage
      ((continuous_norm.comp (continuous_id.sub continuous_const)).comp_stronglyMeasurable
        (hu₂_a 0 (zero_le : (0 : ℝ≥0) ≤ T))).measurable
  have hA₁_ae : ∀ᵐ ω ∂P, ω ∉ A₁ := by
    filter_upwards [hsol₁] with ω hω
    have h0 := skdv_mild_eval_zero (hτ_le ω) (hu₁_c ω) (hΨ0 ω) hω
    simp [A₁, h0]
  have hA₂_ae : ∀ᵐ ω ∂P, ω ∉ A₂ := by
    filter_upwards [hsol₂] with ω hω
    have h0 := skdv_mild_eval_zero (hτ_le ω) (hu₂_c ω) (hΨ0 ω) hω
    simp [A₂, h0]
  let u₁' : ℝ≥0 → Ω → RealHSpaceZero 0 := fun t ω ↦ if ω ∈ A₁ then u₀ else u₁ t ω
  let u₂' : ℝ≥0 → Ω → RealHSpaceZero 0 := fun t ω ↦ if ω ∈ A₂ then u₀ else u₂ t ω
  have hu₁'_0 : ∀ ω, u₁' 0 ω = u₀ := fun ω ↦ by
    by_cases h : ω ∈ A₁
    · simp [u₁', h]
    · simp only [u₁', h, ↓reduceIte]
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (not_lt.1 h))
  have hu₂'_0 : ∀ ω, u₂' 0 ω = u₀ := fun ω ↦ by
    by_cases h : ω ∈ A₂
    · simp [u₂', h]
    · simp only [u₂', h, ↓reduceIte]
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (not_lt.1 h))
  have hu₁'_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u₁' t) := fun t ht ↦ by
    have heq : u₁' t = A₁.piecewise (fun _ ↦ u₀) (u₁ t) :=
      funext fun ω ↦ by simp [u₁', Set.piecewise]
    rw [heq]
    exact stronglyMeasurable_const.piecewise
      (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t) _ hA₁_F0) (hu₁_a t ht)
  have hu₂'_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u₂' t) := fun t ht ↦ by
    have heq : u₂' t = A₂.piecewise (fun _ ↦ u₀) (u₂ t) :=
      funext fun ω ↦ by simp [u₂', Set.piecewise]
    rw [heq]
    exact stronglyMeasurable_const.piecewise
      (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t) _ hA₂_F0) (hu₂_a t ht)
  have hu₁'_c : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u₁' t ω) (Iic T) := fun ω ↦ by
    by_cases h : ω ∈ A₁
    · simpa [u₁', h] using (continuousOn_const : ContinuousOn (fun _ : ℝ≥0 ↦ u₀) (Iic T))
    · simpa [u₁', h] using hu₁_c ω
  have hu₂'_c : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u₂' t ω) (Iic T) := fun ω ↦ by
    by_cases h : ω ∈ A₂
    · simpa [u₂', h] using (continuousOn_const : ContinuousOn (fun _ : ℝ≥0 ↦ u₀) (Iic T))
    · simpa [u₂', h] using hu₂_c ω
  -- Localize along radii `Rk k = ‖u₀‖ + k + 1` and joint hitting times `σk k`
  let Rk : ℕ → ℝ := fun k ↦ ‖u₀‖ + (k : ℝ) + 1
  let σk : ℕ → Ω → ℝ≥0 := fun k ω ↦ min (τ ω) (pairHitTime T (Rk k) u₁' u₂' ω)
  have hk_eq : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ t ≤ σk k ω,
      interactionRep u₁' t ω = interactionRep u₂' t ω := by
    intro k
    have hRk_pos : 0 < Rk k := by dsimp only [Rk]; positivity [norm_nonneg u₀]
    have hu₀_le : ‖u₀‖ ≤ Rk k := by dsimp only [Rk]; linarith
    let Kk : ℝ := truncNFModThreshold (Rk k)
    have hKk1 : 1 ≤ Kk := one_le_truncNFModThreshold (Rk k)
    have hσ_le : ∀ ω, σk k ω ≤ T := fun ω ↦ (min_le_left _ _).trans (hτ_le ω)
    have hσ_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | σk k ω ≤ t} :=
      fun t ht ↦ measurableSet_min_stop_le ht hτ_stop
        (fun s hs ↦ measurableSet_pairHitTime_le hs (Rk k) hu₁'_a hu₁'_c hu₂'_a hu₂'_c)
    have hbd₁ : ∀ t ≤ T, ∀ ω, ‖u₁' (min t (σk k ω)) ω‖ ≤ Rk k := fun t _ ω ↦
      norm_le_of_le_hitTime_of_init_le (hu₁'_c ω) (by rw [hu₁'_0 ω]; exact hu₀_le)
        ((min_le_right t _).trans ((min_le_right _ _).trans
          (by rw [pairHitTime_def]; exact min_le_left _ _)))
    have hbd₂ : ∀ t ≤ T, ∀ ω, ‖u₂' (min t (σk k ω)) ω‖ ≤ Rk k := fun t _ ω ↦
      norm_le_of_le_hitTime_of_init_le (hu₂'_c ω) (by rw [hu₂'_0 ω]; exact hu₀_le)
        ((min_le_right t _).trans ((min_le_right _ _).trans
          (by rw [pairHitTime_def]; exact min_le_right _ _)))
    have hsol₁_k : ∀ᵐ ω ∂P,
        IsSKdVMildSolOn none (σk k ω) u₀ (stochConvZeroOfInter 0 Ψinter) u₁' ω := by
      filter_upwards [hsol₁, hA₁_ae] with ω hω hnA
      exact IsSKdVMildSolOn.congr_on
        (fun ε hε t ht ↦ hω ε hε t (ht.trans (min_le_left _ _)))
        fun s _ ↦ by simp [u₁', hnA]
    have hsol₂_k : ∀ᵐ ω ∂P,
        IsSKdVMildSolOn none (σk k ω) u₀ (stochConvZeroOfInter 0 Ψinter) u₂' ω := by
      filter_upwards [hsol₂, hA₂_ae] with ω hω hnA
      exact IsSKdVMildSolOn.congr_on
        (fun ε hε t ht ↦ hω ε hε t (ht.trans (min_le_left _ _)))
        fun s _ ↦ by simp [u₂', hnA]
    have hnf₁ := stopped_skdv_implies_stochNF hβ hKk1 none u₀ hΦ hΨ
      hu₁'_a hu₁'_c hσ_le hσ_stop hbd₁ hsol₁_k
    have hnf₂ := stopped_skdv_implies_stochNF hβ hKk1 none u₀ hΦ hΨ
      hu₂'_a hu₂'_c hσ_le hσ_stop hbd₂ hsol₂_k
    have htr₁ := hnf₁.toTruncStopped hRk_pos hu₀_le
      (Eventually.of_forall fun ω ↦ by simp [interactionRep_apply, hu₁'_0 ω])
      (fun ω s hs ↦ by
        rw [interactionRep_apply, norm_airyGroupRealZero]
        simpa [min_eq_left hs] using hbd₁ s (hs.trans (hσ_le ω)) ω)
    have htr₂ := hnf₂.toTruncStopped hRk_pos hu₀_le
      (Eventually.of_forall fun ω ↦ by simp [interactionRep_apply, hu₂'_0 ω])
      (fun ω s hs ↦ by
        rw [interactionRep_apply, norm_airyGroupRealZero]
        simpa [min_eq_left hs] using hbd₂ s (hs.trans (hσ_le ω)) ω)
    have hv₁_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (interactionRep u₁' t) := fun t ht ↦ by
      have heq : interactionRep u₁' t = airyGroupRealZero 0 (-(t : ℝ)) ∘ u₁' t :=
        funext fun ω ↦ interactionRep_apply u₁' t ω
      rw [heq]
      exact (airyGroupRealZero 0 (-(t : ℝ))).continuous.comp_stronglyMeasurable (hu₁'_a t ht)
    have hv₂_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (interactionRep u₂' t) := fun t ht ↦ by
      have heq : interactionRep u₂' t = airyGroupRealZero 0 (-(t : ℝ)) ∘ u₂' t :=
        funext fun ω ↦ interactionRep_apply u₂' t ω
      rw [heq]
      exact (airyGroupRealZero 0 (-(t : ℝ))).continuous.comp_stronglyMeasurable (hu₂'_a t ht)
    have hv₁_c : ∀ ω, ContinuousOn (fun t ↦ interactionRep u₁' t ω) (Iic T) := fun ω ↦
      ((continuous_airyGroupRealZero_uncurry 0).comp_continuousOn
        ((NNReal.continuous_coe.neg.continuousOn).prodMk (hu₁'_c ω))).congr
        fun t _ ↦ interactionRep_apply u₁' t ω
    have hv₂_c : ∀ ω, ContinuousOn (fun t ↦ interactionRep u₂' t ω) (Iic T) := fun ω ↦
      ((continuous_airyGroupRealZero_uncurry 0).comp_continuousOn
        ((NNReal.continuous_coe.neg.continuousOn).prodMk (hu₂'_c ω))).congr
        fun t _ ↦ interactionRep_apply u₂' t ω
    exact truncNF_unique_stopped hβ hRk_pos le_rfl none hσ_le hσ_stop u₀ hΦ Ψinter
      hv₁_a hv₁_c hv₂_a hv₂_c htr₁ htr₂
  filter_upwards [ae_all_iff.2 hk_eq, hA₁_ae, hA₂_ae] with ω hω hnA₁ hnA₂ t ht
  obtain ⟨k, hk⟩ := exists_nat_gt
    (max (runningSupNorm (fun s ↦ u₁' s ω) T) (runningSupNorm (fun s ↦ u₂' s ω) T))
  have hlt1 : runningSupNorm (fun s ↦ u₁' s ω) T < Rk k :=
    (le_max_left _ _).trans_lt (hk.trans_le (by dsimp only [Rk]; linarith [norm_nonneg u₀]))
  have hlt2 : runningSupNorm (fun s ↦ u₂' s ω) T < Rk k :=
    (le_max_right _ _).trans_lt (hk.trans_le (by dsimp only [Rk]; linarith [norm_nonneg u₀]))
  have hp_T : pairHitTime T (Rk k) u₁' u₂' ω = T := by
    rw [pairHitTime_def, hitTime_eq_T_of_sSup_lt (hu₁'_c ω) hlt1,
      hitTime_eq_T_of_sSup_lt (hu₂'_c ω) hlt2, min_self]
  have hσ_eq : σk k ω = τ ω := by dsimp only [σk]; rw [hp_T, min_eq_left (hτ_le ω)]
  have hinter := hω k t (hσ_eq.symm ▸ ht)
  have hu'_eq : u₁' t ω = u₂' t ω := by
    have h1 := congrArg (airyGroupRealZero 0 (t : ℝ)) hinter
    simpa [interactionRep_apply, ← airyGroupRealZero_add] using h1
  simpa [u₁', u₂', hnA₁, hnA₂] using hu'_eq

/-- **Unconditional uniqueness on $[0, T]$ (`skdv_unconditional_unique_on_interval`,
Section 5.3 `\label{SUBSEC:5.3}`)**:
any two solutions in $C([0, T]; L^2_0(\mathbb{T}))$ to `IsSKdVAdaptedSolOn` with the same data
$(u_0, \Phi)$ agree everywhere on $[0, T]$ almost surely. -/
theorem skdv_unconditional_unique_on_interval {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {T : ℝ≥0} (u₀ : RealHSpaceZero 0)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨ : IsStochConvInterZero ℱ P β 0 Φ T Ψinter)
    {u₁ u₂ : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hsol₁ : IsSKdVAdaptedSolOn ℱ P T u₀ (stochConvZeroOfInter 0 Ψinter) u₁)
    (hsol₂ : IsSKdVAdaptedSolOn ℱ P T u₀ (stochConvZeroOfInter 0 Ψinter) u₂) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, u₁ t ω = u₂ t ω :=
  skdv_unconditional_unique_stopped hβ (fun _ ↦ le_rfl)
    (fun _ ht ↦ measurableSet_det_stop_le T ht) u₀ hΦ hΨ
    hsol₁.1 hsol₁.2.1 hsol₂.1 hsol₂.2.1 hsol₁.2.2 hsol₂.2.2

end UnconditionalUniqueness

/-! ### Section 3: Lemma 5.6 (`LEM:id`) Identification and Uniform Stopped Energy Bound -/

section LemmaId

/-- Diagonal Galerkin approximation sequence `(N_seq, M_seq, ΨN, vj, uj)` used in the proof of
Lemma 5.6 (`lemma_id_truncated_sol`). -/
private theorem exists_approx_galerkin_seq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {K R : ℝ} {u₀ : RealHSpaceZero 0} (hR : ‖u₀‖ + 2 ≤ R) (hK : truncNFModThreshold R ≤ K)
    (T : ℝ≥0) {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨ : IsStochConvInterZero ℱ P β 0 Φ T Ψinter)
    {bm_u : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hbm_sup : HasContinuousSupMoment ℱ P T 2 bm_u)
    (hbm_sol : IsTruncStochNFSolOn ℱ P β K none R T u₀ Φ Ψinter bm_u) :
    ∃ (N_seq M_seq : ℕ → ℕ)
      (ΨN_j vj uj : ℕ → ℝ≥0 → Ω → RealHSpaceZero 0),
      (∀ j, j ≤ N_seq j) ∧
      (∀ j, N_seq j ≤ M_seq j) ∧
      (∀ j, IsStochConvInterZero ℱ P β 0 (hsTruncZero 0 (N_seq j) Φ) T (ΨN_j j)) ∧
      (∀ j, HasContinuousSupMoment ℱ P T 2 (vj j)) ∧
      (∀ j, HasContinuousSupMoment ℱ P T 2 (uj j)) ∧
      (∀ j, ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖uj j t ω‖) '' Iic T) ^ 2 ∂P ≤ skdvEnergyBound u₀ T Φ) ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun j ↦ sSup ((fun t : ℝ≥0 ↦ ‖vj j t ω - bm_u t ω‖) '' Iic T)) atTop (𝓝 0) ∧
        Tendsto (fun j ↦ sSup ((fun t : ℝ≥0 ↦ ‖stochConvZeroOfInter 0 (ΨN_j j) t ω -
          stochConvZeroOfInter 0 Ψinter t ω‖) '' Iic T)) atTop (𝓝 0) ∧
        (∀ j, IsSKdVMildSolOn (some (M_seq j)) T (dirichletProjRealZero 0 (N_seq j) u₀)
          (stochConvZeroOfInter 0 (ΨN_j j)) (uj j) ω) ∧
        (∀ j, ∀ t ≤ hitTime T R (uj j) ω, interactionRep (uj j) t ω = vj j t ω)) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hR_pos : 0 < R := by linarith [norm_nonneg u₀]
  have hK1 : 1 ≤ K := (one_le_truncNFModThreshold R).trans hK
  -- Step 1: Truncated data `(u₀N N, ΦN N)` and unprojected solutions `v_inf N`
  let u₀N : ℕ → RealHSpaceZero 0 := fun N ↦ dirichletProjRealZero 0 N u₀
  let ΦN : ℕ → RealHSpace 0 →L[ℝ] RealHSpaceZero 0 := fun N ↦ hsTruncZero 0 N Φ
  have hΦN : ∀ N, (ΦN N).IsHilbertSchmidt := fun N ↦ hsTruncZero_isHilbertSchmidt 0 N Φ
  have hex_ΨN : ∀ N, ∃ ΨN, IsStochConvInterZero ℱ P β 0 (ΦN N) T ΨN :=
    fun N ↦ exists_isStochConvInterZero hβ 0 (hΦN N) T
  choose ΨN hΨN using hex_ΨN
  have hex_vinf : ∀ N, ∃ v, HasContinuousSupMoment ℱ P T 2 v ∧
      IsTruncStochNFSolOn ℱ P β K none R T (u₀N N) (ΦN N) (ΨN N) v :=
    fun N ↦ exists_truncNF_sol hβ hR_pos hK none T (u₀N N) (hΦN N) (hΨN N)
  choose v_inf hv_inf_sup hv_inf_sol using hex_vinf
  have hu₀N_lim : Tendsto (fun N : ℕ ↦ ‖u₀N N - u₀‖) atTop (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := u₀)).sub (tendsto_dirichletProjRealZero u₀)).norm
    simpa [u₀N, norm_sub_rev] using h1
  have hΦN_lim : Tendsto (fun N : ℕ ↦ (ΦN N - Φ).hilbertSchmidtNorm) atTop (𝓝 0) := by
    refine (tendsto_hilbertSchmidtNorm_sub_hsTruncZero Φ hΦ).congr fun N ↦ ?_
    dsimp only [ΦN]
    have hneg : hsTruncZero 0 N Φ - Φ = (-1 : ℝ) • (Φ - hsTruncZero 0 N Φ) := by ext f; simp
    rw [hneg, ContinuousLinearMap.hilbertSchmidtNorm_smul]; simp
  have hv_data_lim := truncNF_tendsto_data hβ hR_pos hK none T hu₀N_lim hΦN hΦ hΦN_lim
    hΨN hΨ hv_inf_sup hbm_sup hv_inf_sol hbm_sol
  have hΨ_data_lim := tendsto_stochConvZero_hsTrunc hβ T hΦ hΨ hΨN
  -- Step 2: Diagonal selection `(N_j, M_j)` with `j ≤ N_j ≤ M_j` and geometric L^2 errors
  have hex_Nj : ∀ j : ℕ, ∃ N : ℕ, j ≤ N ∧
      (∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖v_inf N t ω - bm_u t ω‖) '' Iic T) ^ 2 ∂P ≤
        (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j) ∧
      (∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖stochConvZeroOfInter 0 (ΨN N) t ω -
        stochConvZeroOfInter 0 Ψinter t ω‖) '' Iic T) ^ 2 ∂P ≤ (1 / 4 : ℝ) ^ j) := by
    intro j
    have hev1 := hv_data_lim.eventually (Iic_mem_nhds (by positivity :
      (0 : ℝ) < (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j))
    have hev2 := hΨ_data_lim.eventually (Iic_mem_nhds (by positivity :
      (0 : ℝ) < (1 / 4 : ℝ) ^ j))
    obtain ⟨N, hN⟩ := ((eventually_ge_atTop j).and (hev1.and hev2)).exists
    exact ⟨N, hN.1, hN.2.1, hN.2.2⟩
  choose N_seq hN_ge hv_N_bd hΨ_N_bd using hex_Nj
  have hex_vgal : ∀ (j M_g : ℕ), ∃ vg, HasContinuousSupMoment ℱ P T 2 vg ∧
      IsTruncStochNFSolOn ℱ P β K (some M_g) R T (u₀N (N_seq j)) (ΦN (N_seq j))
        (ΨN (N_seq j)) vg :=
    fun j M_g ↦ exists_truncNF_sol hβ hR_pos hK (some M_g) T
      (u₀N (N_seq j)) (hΦN (N_seq j)) (hΨN (N_seq j))
  choose v_gal hv_gal_sup hv_gal_sol using hex_vgal
  have hex_Mj : ∀ j : ℕ, ∃ M_g : ℕ, N_seq j ≤ M_g ∧
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖v_gal j M_g t ω - v_inf (N_seq j) t ω‖) '' Iic T) ^ 2 ∂P ≤
        (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j := by
    intro j
    have hgal_lim := truncNF_tendsto_galerkin hβ hR_pos hK (N_seq j) T (u₀N (N_seq j)) Φ
      (hΨN (N_seq j)) (hv_gal_sup j) (hv_inf_sup (N_seq j)) (hv_gal_sol j)
      (hv_inf_sol (N_seq j))
    have hev := hgal_lim.eventually (Iic_mem_nhds (by positivity :
      (0 : ℝ) < (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j))
    exact ((eventually_ge_atTop (N_seq j)).and hev).exists
  choose M_seq hM_ge hv_M_bd using hex_Mj
  let vj : ℕ → ℝ≥0 → Ω → RealHSpaceZero 0 := fun j ↦ v_gal j (M_seq j)
  have hvj_sup : ∀ j, HasContinuousSupMoment ℱ P T 2 (vj j) := fun j ↦ hv_gal_sup j (M_seq j)
  have hvj_sol : ∀ j, IsTruncStochNFSolOn ℱ P β K (some (M_seq j)) R T
      (u₀N (N_seq j)) (ΦN (N_seq j)) (ΨN (N_seq j)) (vj j) := fun j ↦ hv_gal_sol j (M_seq j)
  let Sv : ℕ → Ω → ℝ := fun j ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖vj j t ω - bm_u t ω‖) '' Iic T)
  let SΨ : ℕ → Ω → ℝ := fun j ω ↦
    sSup ((fun t : ℝ≥0 ↦ ‖stochConvZeroOfInter 0 (ΨN (N_seq j)) t ω -
      stochConvZeroOfInter 0 Ψinter t ω‖) '' Iic T)
  have hSv_bd : ∀ j, ∫ ω, Sv j ω ^ 2 ∂P ≤ 1 * (1 / 4 : ℝ) ^ j := by
    intro j
    have hi0 := ((hvj_sup j).sub hbm_sup).memLp_sSup_norm.integrable_sq
    have hi1 := ((hvj_sup j).sub (hv_inf_sup (N_seq j))).memLp_sSup_norm.integrable_sq
    have hi2 := ((hv_inf_sup (N_seq j)).sub hbm_sup).memLp_sSup_norm.integrable_sq
    have hpt : ∀ ω, Sv j ω ^ 2 ≤
        2 * sSup ((fun t : ℝ≥0 ↦ ‖vj j t ω - v_inf (N_seq j) t ω‖) '' Iic T) ^ 2 +
          2 * sSup ((fun t : ℝ≥0 ↦ ‖v_inf (N_seq j) t ω - bm_u t ω‖) '' Iic T) ^ 2 := fun ω ↦ by
      have hsup : Sv j ω ≤
          sSup ((fun t : ℝ≥0 ↦ ‖vj j t ω - v_inf (N_seq j) t ω‖) '' Iic T) +
            sSup ((fun t : ℝ≥0 ↦ ‖v_inf (N_seq j) t ω - bm_u t ω‖) '' Iic T) := by
        refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        dsimp only
        have htri : ‖vj j t ω - bm_u t ω‖ ≤
            ‖vj j t ω - v_inf (N_seq j) t ω‖ + ‖v_inf (N_seq j) t ω - bm_u t ω‖ := by
          simpa [sub_add_sub_cancel] using
            norm_add_le (vj j t ω - v_inf (N_seq j) t ω) (v_inf (N_seq j) t ω - bm_u t ω)
        exact htri.trans (add_le_add
          (norm_le_sSup_image_Iic ht (((hvj_sup j).sub (hv_inf_sup (N_seq j))).continuousOn_path ω))
          (norm_le_sSup_image_Iic ht (((hv_inf_sup (N_seq j)).sub hbm_sup).continuousOn_path ω)))
      have hnn : 0 ≤ Sv j ω :=
        Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
      have hsq := pow_le_pow_left₀ hnn hsup 2
      nlinarith [sq_nonneg
        (sSup ((fun t : ℝ≥0 ↦ ‖vj j t ω - v_inf (N_seq j) t ω‖) '' Iic T) -
          sSup ((fun t : ℝ≥0 ↦ ‖v_inf (N_seq j) t ω - bm_u t ω‖) '' Iic T))]
    have hm := integral_mono hi0 ((hi1.const_mul 2).fun_add (hi2.const_mul 2)) hpt
    rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul,
      integral_const_mul] at hm
    linarith [hv_M_bd j, hv_N_bd j]
  have hSv_ae := ae_tendsto_zero_of_integral_sq_le_geometric zero_le_one
    (fun _ _ ↦ Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _)
    (fun j ↦ ((hvj_sup j).sub hbm_sup).memLp_sSup_norm.integrable_sq) hSv_bd
  have hSΨ_ae := ae_tendsto_zero_of_integral_sq_le_geometric zero_le_one
    (fun _ _ ↦ Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _)
    (fun j ↦ ((hasContinuousSupMoment_stochConvZeroOfInter (hΨN (N_seq j))).sub
      (hasContinuousSupMoment_stochConvZeroOfInter hΨ)).memLp_sSup_norm.integrable_sq)
    (fun j ↦ (hΨ_N_bd j).trans_eq (one_mul _).symm)
  -- Step 3: Galerkin SKdV solutions `uj j` and stopped identification with `vj j`
  have hex_ug : ∀ j : ℕ, ∃ ug : ℝ≥0 → Ω → RealHSpaceZero 0,
      HasContinuousSupMoment ℱ P T 2 ug ∧
      (∀ ω, ug 0 ω = u₀N (N_seq j)) ∧
      (∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖ug t ω‖) '' Iic T) ^ 2 ∂P ≤ skdvEnergyBound u₀ T Φ) ∧
      (∀ᵐ ω ∂P, IsSKdVMildSolOn (some (M_seq j)) T (u₀N (N_seq j))
        (stochConvZeroOfInter 0 (ΨN (N_seq j))) ug ω) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ hitTime T R ug ω, interactionRep ug t ω = vj j t ω) := by
    intro j
    obtain ⟨ug₀, hug_sup, _, hug_en, hug_sol⟩ := exists_galerkin_skdv_mild_sol hβ (M_seq j) T
      (u₀N (N_seq j)) (hΦN (N_seq j))
      (fun f n hn ↦ coeff_hsTruncZero_eq_zero_of_not_le (hM_ge j) Φ f n hn)
      (hΨN (N_seq j))
    rw [dirichletProjRealZero_idem_of_le (hM_ge j) u₀] at hug_sol
    let Aj : Set Ω := (fun ω ↦ ‖ug₀ 0 ω - u₀N (N_seq j)‖) ⁻¹' Ioi (0 : ℝ)
    have hAj_F0 : MeasurableSet[ℱ 0] Aj :=
      isOpen_Ioi.measurableSet.preimage
        ((continuous_norm.comp (continuous_id.sub continuous_const)).comp_stronglyMeasurable
          (hug_sup.stronglyAdapted (zero_le : (0 : ℝ≥0) ≤ T))).measurable
    have hAj_ae : ∀ᵐ ω ∂P, ω ∉ Aj := by
      filter_upwards [hug_sol] with ω hω
      have h0 := skdv_mild_eval_zero le_rfl (hug_sup.continuousOn_path ω)
        (by rw [stochConvZeroOfInter_apply,
          (isStochConvInterZero_iff.1 (hΨN (N_seq j))).eval_zero ω, map_zero]) hω
      dsimp only [Aj, u₀N]; simp [h0]
    let ug : ℝ≥0 → Ω → RealHSpaceZero 0 := fun t ω ↦ if ω ∈ Aj then u₀N (N_seq j) else ug₀ t ω
    have hug0 : ∀ ω, ug 0 ω = u₀N (N_seq j) := fun ω ↦ by
      by_cases h : ω ∈ Aj
      · simp [ug, h]
      · simp only [ug, h, ↓reduceIte]; exact sub_eq_zero.1 (norm_le_zero_iff.1 (not_lt.1 h))
    have hug_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (ug t) := fun t ht ↦ by
      have heq : ug t = Aj.piecewise (fun _ ↦ u₀N (N_seq j)) (ug₀ t) :=
        funext fun ω ↦ by simp [ug, Set.piecewise]
      rw [heq]
      exact stronglyMeasurable_const.piecewise
        (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t) _ hAj_F0) (hug_sup.stronglyAdapted ht)
    have hug_c : ∀ ω, ContinuousOn (fun t ↦ ug t ω) (Iic T) := fun ω ↦ by
      by_cases h : ω ∈ Aj
      · simpa [ug, h] using
          (continuousOn_const : ContinuousOn (fun _ : ℝ≥0 ↦ u₀N (N_seq j)) (Iic T))
      · simpa [ug, h] using hug_sup.continuousOn_path ω
    have hug_eq_ae : ∀ᵐ ω ∂P, ∀ t, ug t ω = ug₀ t ω :=
      hAj_ae.mono fun ω hnA t ↦ by simp [ug, hnA]
    have hsup_eq_ae : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖ug t ω‖) '' Iic T)) =ᵐ[P]
        fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖ug₀ t ω‖) '' Iic T) :=
      hug_eq_ae.mono fun ω hω ↦ by simp_rw [hω]
    have hug_sup' : HasContinuousSupMoment ℱ P T 2 ug :=
      ⟨hug_a, hug_c, hug_sup.memLp_sSup_norm.ae_eq hsup_eq_ae.symm⟩
    have hug_en' : ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖ug t ω‖) '' Iic T) ^ 2 ∂P ≤
        skdvEnergyBound u₀ T Φ := by
      have hsq_eq : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖ug t ω‖) '' Iic T) ^ 2) =ᵐ[P]
          fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖ug₀ t ω‖) '' Iic T) ^ 2 :=
        hsup_eq_ae.mono fun ω h ↦ by dsimp only at h ⊢; rw [h]
      rw [integral_congr_ae hsq_eq]
      exact hug_en.trans (skdvEnergyBound_trunc_le (N_seq j) u₀ T hΦ)
    have hug_sol' : ∀ᵐ ω ∂P, IsSKdVMildSolOn (some (M_seq j)) T (u₀N (N_seq j))
        (stochConvZeroOfInter 0 (ΨN (N_seq j))) ug ω := by
      filter_upwards [hug_sol, hug_eq_ae] with ω hω heq
      exact hω.congr_on fun s _ ↦ heq s
    let τj : Ω → ℝ≥0 := hitTime T R ug
    have hτj_le : ∀ ω, τj ω ≤ T := hitTime_le T R ug
    have hτj_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τj ω ≤ t} :=
      fun t ht ↦ measurableSet_hitTime_le ht R hug_a hug_c
    have hu0N_le : ‖u₀N (N_seq j)‖ ≤ R :=
      (norm_dirichletProjRealZero_le (N_seq j) u₀).trans (by linarith)
    have hug_bd : ∀ t ≤ T, ∀ ω, ‖ug (min t (τj ω)) ω‖ ≤ R := fun t _ ω ↦
      norm_le_of_le_hitTime_of_init_le (hug_c ω) (by rw [hug0 ω]; exact hu0N_le) (min_le_right t _)
    have hnf_j := stopped_skdv_implies_stochNF hβ hK1 (some (M_seq j)) (u₀N (N_seq j))
      (hΦN (N_seq j)) (hΨN (N_seq j)) hug_a hug_c hτj_le hτj_stop hug_bd
      (hug_sol'.mono fun ω hω ε hε t ht ↦ hω ε hε t (ht.trans (hτj_le ω)))
    have htr_j := hnf_j.toTruncStopped hR_pos hu0N_le
      (Eventually.of_forall fun ω ↦ by simp [interactionRep_apply, hug0 ω])
      (fun ω s hs ↦ by
        rw [interactionRep_apply, norm_airyGroupRealZero]
        simpa [min_eq_left hs] using hug_bd s (hs.trans (hτj_le ω)) ω)
    have hw_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (interactionRep ug t) := fun t ht ↦ by
      have heq : interactionRep ug t = airyGroupRealZero 0 (-(t : ℝ)) ∘ ug t :=
        funext fun ω ↦ interactionRep_apply ug t ω
      rw [heq]
      exact (airyGroupRealZero 0 (-(t : ℝ))).continuous.comp_stronglyMeasurable (hug_a t ht)
    have hw_c : ∀ ω, ContinuousOn (fun t ↦ interactionRep ug t ω) (Iic T) := fun ω ↦
      ((continuous_airyGroupRealZero_uncurry 0).comp_continuousOn
        ((NNReal.continuous_coe.neg.continuousOn).prodMk (hug_c ω))).congr
        fun t _ ↦ interactionRep_apply ug t ω
    have hid_j := truncNF_unique_stopped hβ hR_pos hK (some (M_seq j)) hτj_le hτj_stop
      (u₀N (N_seq j)) (hΦN (N_seq j)) (ΨN (N_seq j)) hw_a hw_c
      (fun t ht ↦ (hvj_sup j).stronglyAdapted ht) (hvj_sup j).continuousOn_path
      htr_j ((hvj_sol j).toStopped hβ hτj_le hτj_stop)
    exact ⟨ug, hug_sup', hug0, hug_en', hug_sol', hid_j⟩
  choose uj huj_sup _ huj_en huj_sol huj_id using hex_ug
  have hae_all : ∀ᵐ ω ∂P,
      Tendsto (fun j ↦ Sv j ω) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ SΨ j ω) atTop (𝓝 0) ∧
      (∀ j, IsSKdVMildSolOn (some (M_seq j)) T (u₀N (N_seq j))
        (stochConvZeroOfInter 0 (ΨN (N_seq j))) (uj j) ω) ∧
      (∀ j, ∀ t ≤ hitTime T R (uj j) ω, interactionRep (uj j) t ω = vj j t ω) := by
    filter_upwards [hSv_ae, hSΨ_ae, ae_all_iff.2 huj_sol, ae_all_iff.2 huj_id] with
      ω h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  exact ⟨N_seq, M_seq, fun j ↦ ΨN (N_seq j), vj, uj,
    hN_ge, hM_ge, fun j ↦ hΨN (N_seq j), hvj_sup, huj_sup, huj_en, hae_all⟩

/-- Fatou energy bound on `stoppedSupNorm u (hitTime T (R - 1) u) ^ 2` deduced from the diagonal
Galerkin approximation sequence `(vj, uj)`. -/
private theorem stopped_energy_le_of_approx {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {R : ℝ} {T : ℝ≥0} {u₀ : RealHSpaceZero 0} {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0}
    {bm_u u : ℝ≥0 → Ω → RealHSpaceZero 0}
    {vj uj : ℕ → ℝ≥0 → Ω → RealHSpaceZero 0}
    (hbm_sup : HasContinuousSupMoment ℱ P T 2 bm_u)
    (hu_sup : HasContinuousSupMoment ℱ P T 2 u)
    (hu_norm : ∀ t ω, ‖u t ω‖ = ‖bm_u t ω‖)
    (hvj_sup : ∀ j, HasContinuousSupMoment ℱ P T 2 (vj j))
    (huj_sup : ∀ j, HasContinuousSupMoment ℱ P T 2 (uj j))
    (huj_en : ∀ j, ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖uj j t ω‖) '' Iic T) ^ 2 ∂P ≤
      skdvEnergyBound u₀ T Φ)
    (hhit_le_of_good : ∀ {ω : Ω},
      (∀ j, ∀ t ≤ hitTime T R (uj j) ω, interactionRep (uj j) t ω = vj j t ω) →
      ∀ {j : ℕ}, sSup ((fun t : ℝ≥0 ↦ ‖vj j t ω - bm_u t ω‖) '' Iic T) ≤ 1 →
      hitTime T (R - 1) u ω ≤ hitTime T R (uj j) ω)
    (hae : ∀ᵐ ω ∂P,
      Tendsto (fun j ↦ sSup ((fun t : ℝ≥0 ↦ ‖vj j t ω - bm_u t ω‖) '' Iic T)) atTop (𝓝 0) ∧
      (∀ j, ∀ t ≤ hitTime T R (uj j) ω, interactionRep (uj j) t ω = vj j t ω)) :
    ∫ ω, stoppedSupNorm u (hitTime T (R - 1) u) ω ^ 2 ∂P ≤ skdvEnergyBound u₀ T Φ := by
  let Sv : ℕ → Ω → ℝ := fun j ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖vj j t ω - bm_u t ω‖) '' Iic T)
  let τ_u : Ω → ℝ≥0 := hitTime T (R - 1) u
  have hτu_le : ∀ ω, τ_u ω ≤ T := hitTime_le T (R - 1) u
  have hτu_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ_u ω ≤ t} :=
    fun t ht ↦ measurableSet_hitTime_le ht (R - 1)
      (fun s hs ↦ hu_sup.stronglyAdapted hs) hu_sup.continuousOn_path
  have hm_stop_u := measurable_stoppedSupNorm P
    (fun s hs ↦ hu_sup.stronglyAdapted hs) hu_sup.continuousOn_path hτu_le hτu_stop
  have hstop_u_int : Integrable (fun ω ↦ stoppedSupNorm u τ_u ω ^ 2) P := by
    refine hu_sup.memLp_sSup_norm.integrable_sq.mono'
      (hm_stop_u.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : stoppedSupNorm u τ_u ω ≤ sSup ((fun t : ℝ≥0 ↦ ‖u t ω‖) '' Iic T) := by
      unfold stoppedSupNorm
      refine csSup_le ⟨‖u 0 ω‖, 0, (zero_le : (0 : ℝ≥0) ≤ τ_u ω), rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      exact norm_le_sSup_image_Iic (hs.trans (hτu_le ω)) (hu_sup.continuousOn_path ω)
    exact pow_le_pow_left₀ (stoppedSupNorm_nonneg u τ_u ω) hle 2
  have hae_lim : ∀ᵐ ω ∂P, Tendsto
      (fun j : ℕ ↦ ENNReal.ofReal (stoppedSupNorm (uj j) τ_u ω ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (stoppedSupNorm u τ_u ω ^ 2))) := by
    filter_upwards [hae] with ω ⟨hSv_ω, hid_j⟩
    obtain ⟨J₀, hJ₀⟩ := (hSv_ω.eventually (Iic_mem_nhds one_pos)).exists_forall_of_atTop
    have hreal_lim : Tendsto (fun j : ℕ ↦ stoppedSupNorm (uj j) τ_u ω) atTop
        (𝓝 (stoppedSupNorm u τ_u ω)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨J₁, hJ₁⟩ := (Metric.tendsto_atTop.1 hSv_ω) ε hε
      refine ⟨max J₀ J₁, fun j hj ↦ ?_⟩
      have hhit_j : τ_u ω ≤ hitTime T R (uj j) ω :=
        hhit_le_of_good hid_j (hJ₀ j ((le_max_left _ _).trans hj))
      have hSv_lt : Sv j ω < ε := by
        have h := hJ₁ j ((le_max_right _ _).trans hj)
        have hnn : 0 ≤ Sv j ω :=
          Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
      have h1 : stoppedSupNorm (uj j) τ_u ω ≤ stoppedSupNorm u τ_u ω + Sv j ω := by
        change sSup ((fun t : ℝ≥0 ↦ ‖uj j t ω‖) '' Iic (τ_u ω)) ≤
          stoppedSupNorm u τ_u ω + Sv j ω
        refine csSup_le ⟨‖uj j 0 ω‖, 0, (zero_le : (0 : ℝ≥0) ≤ τ_u ω), rfl⟩ ?_
        rintro _ ⟨s, hs, rfl⟩
        dsimp only
        have hs_eq : ‖uj j s ω‖ = ‖vj j s ω‖ := by
          rw [← norm_airyGroupRealZero 0 (-(s : ℝ)) (uj j s ω),
            ← interactionRep_apply, hid_j j s (hs.trans hhit_j)]
        rw [hs_eq]
        have htri : ‖vj j s ω‖ ≤ ‖bm_u s ω‖ + ‖vj j s ω - bm_u s ω‖ := by
          simpa [add_sub_cancel] using norm_add_le (bm_u s ω) (vj j s ω - bm_u s ω)
        rw [← hu_norm s ω] at htri
        exact htri.trans (add_le_add (norm_le_stoppedSupNorm hu_sup.continuousOn_path hτu_le hs)
          (norm_le_sSup_image_Iic (hs.trans (hτu_le ω))
            (((hvj_sup j).sub hbm_sup).continuousOn_path ω)))
      have h2 : stoppedSupNorm u τ_u ω ≤ stoppedSupNorm (uj j) τ_u ω + Sv j ω := by
        change sSup ((fun t : ℝ≥0 ↦ ‖u t ω‖) '' Iic (τ_u ω)) ≤
          stoppedSupNorm (uj j) τ_u ω + Sv j ω
        refine csSup_le ⟨‖u 0 ω‖, 0, (zero_le : (0 : ℝ≥0) ≤ τ_u ω), rfl⟩ ?_
        rintro _ ⟨s, hs, rfl⟩
        dsimp only
        have hs_eq : ‖uj j s ω‖ = ‖vj j s ω‖ := by
          rw [← norm_airyGroupRealZero 0 (-(s : ℝ)) (uj j s ω),
            ← interactionRep_apply, hid_j j s (hs.trans hhit_j)]
        have htri : ‖u s ω‖ ≤ ‖uj j s ω‖ + ‖vj j s ω - bm_u s ω‖ := by
          rw [hu_norm s ω, hs_eq]
          simpa [sub_add_cancel, norm_sub_rev] using
            norm_add_le (vj j s ω) (bm_u s ω - vj j s ω)
        exact htri.trans (add_le_add
          (norm_le_stoppedSupNorm (huj_sup j).continuousOn_path hτu_le hs)
          (norm_le_sSup_image_Iic (hs.trans (hτu_le ω))
            (((hvj_sup j).sub hbm_sup).continuousOn_path ω)))
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hreal_lim.pow 2)
  have hmeas_j (j : ℕ) : AEMeasurable
      (fun ω ↦ ENNReal.ofReal (stoppedSupNorm (uj j) τ_u ω ^ 2)) P :=
    ((measurable_stoppedSupNorm P (fun t ht ↦ (huj_sup j).stronglyAdapted ht)
      (huj_sup j).continuousOn_path hτu_le hτu_stop).pow_const 2).ennreal_ofReal.aemeasurable
  have hlinf : ∫⁻ ω, ENNReal.ofReal (stoppedSupNorm u τ_u ω ^ 2) ∂P ≤
      ENNReal.ofReal (skdvEnergyBound u₀ T Φ) := by
    have heq_l : ∫⁻ ω, ENNReal.ofReal (stoppedSupNorm u τ_u ω ^ 2) ∂P =
        ∫⁻ ω, liminf (fun j ↦ ENNReal.ofReal (stoppedSupNorm (uj j) τ_u ω ^ 2)) atTop ∂P :=
      lintegral_congr_ae (hae_lim.mono fun _ hω ↦ hω.liminf_eq.symm)
    rw [heq_l]
    refine (lintegral_liminf_le' hmeas_j).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall fun j ↦ ?_).frequently)
    have hle_j : ∀ ω, ENNReal.ofReal (stoppedSupNorm (uj j) τ_u ω ^ 2) ≤
        ENNReal.ofReal (sSup ((fun t : ℝ≥0 ↦ ‖uj j t ω‖) '' Iic T) ^ 2) := fun ω ↦ by
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (stoppedSupNorm_nonneg _ _ ω) ?_ 2)
      unfold stoppedSupNorm
      refine csSup_le ⟨‖uj j 0 ω‖, 0, (zero_le : (0 : ℝ≥0) ≤ τ_u ω), rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      exact norm_le_sSup_image_Iic (hs.trans (hτu_le ω)) ((huj_sup j).continuousOn_path ω)
    refine (lintegral_mono hle_j).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (huj_sup j).memLp_sSup_norm.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (huj_en j)
  rw [← ofReal_integral_eq_lintegral_ofReal hstop_u_int
    (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hlinf
  exact (ENNReal.ofReal_le_ofReal_iff (skdvEnergyBound_nonneg u₀ T Φ)).1 hlinf

/-- Deterministic integral convergence $\int_0^t \mathcal{N}^{(1)}(r)(v_j, v_j)(n)\,dr \to
\int_0^t \mathcal{N}^{(1)}(r)(\bm{u}, \bm{u})(n)\,dr$ along paths where
$\sup_{s \le T} \|v_j(s) - \bm{u}(s)\|_{L^2} \to 0$. -/
private theorem tendsto_integral_opN1Coeff_of_sup {Ω : Type*}
    {T t : ℝ≥0} (ht_T : t ≤ T) (ω : Ω) (n : ℤ)
    {bm_u u : ℝ≥0 → Ω → RealHSpaceZero 0}
    {vj : ℕ → ℝ≥0 → Ω → RealHSpaceZero 0}
    (hu_inter : ∀ s, interactionRep u s ω = bm_u s ω)
    (hu_c : ∀ ω', ContinuousOn (fun s ↦ u s ω') (Iic T))
    (hbm_c : ContinuousOn (fun s ↦ bm_u s ω) (Iic T))
    (hvj_c : ∀ j ω', ContinuousOn (fun s ↦ vj j s ω') (Iic T))
    (hSv_ω : Tendsto (fun j ↦ sSup ((fun s : ℝ≥0 ↦ ‖vj j s ω - bm_u s ω‖) '' Iic T)) atTop (𝓝 0)) :
    Tendsto (fun j : ℕ ↦ ∫ r in Icc (0 : ℝ) t,
        opN1Coeff none (r.toNNReal : ℝ) (vj j r.toNNReal ω).coeff (vj j r.toNNReal ω).coeff n)
      atTop (𝓝 (∫ r in Icc (0 : ℝ) t,
        opN1Coeff none (r.toNNReal : ℝ) (interactionRep u r.toNNReal ω).coeff
          (interactionRep u r.toNNReal ω).coeff n)) := by
  let Sv : ℕ → ℝ := fun j ↦ sSup ((fun s : ℝ≥0 ↦ ‖vj j s ω - bm_u s ω‖) '' Iic T)
  obtain ⟨J₀, hJ₀⟩ := (hSv_ω.eventually (Iic_mem_nhds one_pos)).exists_forall_of_atTop
  let Sbm : ℝ := sSup ((fun s : ℝ≥0 ↦ ‖bm_u s ω‖) '' Iic T)
  have hSbm_nn : 0 ≤ Sbm :=
    Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrhs0 : Tendsto (fun j : ℕ ↦
      ((t : ℝ) * |(n : ℝ)| * (2 * Sbm + 1)) * Sv j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hSv_ω.const_mul ((t : ℝ) * |(n : ℝ)| * (2 * Sbm + 1))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.2 ⟨J₀, fun j hj ↦ ?_⟩) hrhs0
  let u_vj : ℝ≥0 → Ω → RealHSpaceZero 0 := fun s ω' ↦ airyGroupRealZero 0 (s : ℝ) (vj j s ω')
  have huvj_c : ∀ ω', ContinuousOn (fun s ↦ u_vj s ω') (Iic T) := fun ω' ↦
    ((continuous_airyGroupRealZero_uncurry 0).comp_continuousOn
      (NNReal.continuous_coe.continuousOn.prodMk (hvj_c j ω'))).congr fun _ _ ↦ rfl
  have hc1 : ContinuousOn (fun r : ℝ ↦
      opN1Coeff none (r.toNNReal : ℝ) (vj j r.toNNReal ω).coeff (vj j r.toNNReal ω).coeff n)
      (Icc (0 : ℝ) t) := by
    refine ((continuousOn_opN1Coeff_interaction none huvj_c ω n).mono
      (Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht_T))).congr fun r _hr ↦ ?_
    have h1 : interactionRep u_vj r.toNNReal ω = vj j r.toNNReal ω := by
      rw [interactionRep_apply]; dsimp only [u_vj]
      rw [← airyGroupRealZero_add, neg_add_cancel, airyGroupRealZero_zero]
    dsimp only; rw [h1]
  have hc2 : ContinuousOn (fun r : ℝ ↦
      opN1Coeff none (r.toNNReal : ℝ) (interactionRep u r.toNNReal ω).coeff
        (interactionRep u r.toNNReal ω).coeff n) (Icc (0 : ℝ) t) :=
    (continuousOn_opN1Coeff_interaction none hu_c ω n).mono
      (Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht_T))
  have hi1 : IntegrableOn (fun r : ℝ ↦
      opN1Coeff none (r.toNNReal : ℝ) (vj j r.toNNReal ω).coeff (vj j r.toNNReal ω).coeff n)
      (Icc (0 : ℝ) t) volume := hc1.integrableOn_Icc
  have hi2 : IntegrableOn (fun r : ℝ ↦
      opN1Coeff none (r.toNNReal : ℝ) (interactionRep u r.toNNReal ω).coeff
        (interactionRep u r.toNNReal ω).coeff n)
      (Icc (0 : ℝ) t) volume := hc2.integrableOn_Icc
  have hi_sub : IntegrableOn (fun r : ℝ ↦ ‖opN1Coeff none (r.toNNReal : ℝ)
        (vj j r.toNNReal ω).coeff (vj j r.toNNReal ω).coeff n -
      opN1Coeff none (r.toNNReal : ℝ) (interactionRep u r.toNNReal ω).coeff
        (interactionRep u r.toNNReal ω).coeff n‖)
      (Icc (0 : ℝ) t) volume := (hc1.sub hc2).integrableOn_Icc.norm
  rw [← integral_sub hi1 hi2]
  let C_int : ℝ := |(n : ℝ)| * (2 * Sbm + 1) * Sv j
  have hi_const : IntegrableOn (fun _ : ℝ ↦ C_int) (Icc (0 : ℝ) t) volume :=
    integrableOn_const (μ := volume) measure_Icc_lt_top.ne
  calc ‖∫ r in Icc (0 : ℝ) t, (opN1Coeff none (r.toNNReal : ℝ)
          (vj j r.toNNReal ω).coeff (vj j r.toNNReal ω).coeff n -
        opN1Coeff none (r.toNNReal : ℝ) (interactionRep u r.toNNReal ω).coeff
          (interactionRep u r.toNNReal ω).coeff n)‖
      ≤ ∫ r in Icc (0 : ℝ) t, ‖opN1Coeff none (r.toNNReal : ℝ)
          (vj j r.toNNReal ω).coeff (vj j r.toNNReal ω).coeff n -
        opN1Coeff none (r.toNNReal : ℝ) (interactionRep u r.toNNReal ω).coeff
          (interactionRep u r.toNNReal ω).coeff n‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Icc (0 : ℝ) t, C_int := by
        refine setIntegral_mono_on hi_sub hi_const measurableSet_Icc fun r hr ↦ ?_
        have hrT : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans ht_T
        rw [hu_inter r.toNNReal]
        have hlip := norm_opN1Coeff_diag_sub_le (r.toNNReal : ℝ)
          (vj j r.toNNReal ω) (bm_u r.toNNReal ω) n
        have hd_le : ‖vj j r.toNNReal ω - bm_u r.toNNReal ω‖ ≤ Sv j :=
          norm_le_sSup_image_Iic hrT ((hvj_c j ω).sub hbm_c)
        have hbm_r : ‖bm_u r.toNNReal ω‖ ≤ Sbm :=
          norm_le_sSup_image_Iic hrT hbm_c
        have hvj_r : ‖vj j r.toNNReal ω‖ ≤ Sbm + 1 := by
          have htri : ‖vj j r.toNNReal ω‖ ≤
              ‖bm_u r.toNNReal ω‖ + ‖vj j r.toNNReal ω - bm_u r.toNNReal ω‖ := by
            simpa only [add_sub_cancel] using
              norm_add_le (bm_u r.toNNReal ω) (vj j r.toNNReal ω - bm_u r.toNNReal ω)
          linarith [hJ₀ j hj]
        exact hlip.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) hd_le
          (norm_nonneg _) (mul_nonneg (abs_nonneg _) (by linarith [hSbm_nn])))
    _ = ((t : ℝ) * |(n : ℝ)| * (2 * Sbm + 1)) * Sv j := by
        rw [setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc_of_le (NNReal.coe_nonneg t), sub_zero]
        dsimp only [C_int]; ring

/-- **Lemma 5.6 (`LEM:id`, `lemma_id_truncated_sol`) + Uniform Stopped Energy**:
Given $R \ge \|u_0\|_{L^2} + 2$, $K \ge K_*(R)$, $T \ge 0$, $u_0 \in L^2_0(\mathbb{T})$, and
$\Phi \in \mathrm{HS}(L^2(\mathbb{T}); L^2_0(\mathbb{T}))$, let $\bm{u}$ be a solution to the
truncated stochastic normal-form equation `IsTruncStochNFSolOn` (`M = none`) with
`HasContinuousSupMoment ℱ P T 2 bm_u`, and set $u(t) = S(t)\bm{u}(t)$. Then:
1. `u` satisfies `HasContinuousSupMoment ℱ P T 2 u` with `interactionRep u = bm_u` and
   `hitTime T (R - 1) u = hitTime T (R - 1) bm_u`;
2. (**Lemma 5.6**) $u$ almost surely satisfies the mild SKdV equation `IsSKdVMildSolOn none` on
   $[0, \tau_{R - 1}^u]$; and
3. (**Uniform stopped $L^2$ energy bound**) $\mathbb{E}[\sup_{t \le \tau_{R - 1}^u} \|u(t)\|^2]
   \le \mathrm{skdvEnergyBound}\ u_0\ T\ \Phi$. -/
theorem lemma_id_truncated_sol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {K R : ℝ} {u₀ : RealHSpaceZero 0} (hR : ‖u₀‖ + 2 ≤ R) (hK : truncNFModThreshold R ≤ K)
    (T : ℝ≥0) {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨ : IsStochConvInterZero ℱ P β 0 Φ T Ψinter)
    {bm_u : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hbm_sup : HasContinuousSupMoment ℱ P T 2 bm_u)
    (hbm_sol : IsTruncStochNFSolOn ℱ P β K none R T u₀ Φ Ψinter bm_u) :
    let u : ℝ≥0 → Ω → RealHSpaceZero 0 := fun t ω ↦ airyGroupRealZero 0 (t : ℝ) (bm_u t ω)
    HasContinuousSupMoment ℱ P T 2 u ∧
    (∀ t ω, interactionRep u t ω = bm_u t ω) ∧
    (∀ ω, hitTime T (R - 1) u ω = hitTime T (R - 1) bm_u ω) ∧
    (∀ᵐ ω ∂P, IsSKdVMildSolOn none (hitTime T (R - 1) u ω) u₀
      (stochConvZeroOfInter 0 Ψinter) u ω) ∧
    (∫ ω, stoppedSupNorm u (hitTime T (R - 1) u) ω ^ 2 ∂P ≤ skdvEnergyBound u₀ T Φ) := by
  intro u
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hu_inter : ∀ t ω, interactionRep u t ω = bm_u t ω := fun t ω ↦ by
    rw [interactionRep_apply]; dsimp only [u]
    rw [← airyGroupRealZero_add, neg_add_cancel, airyGroupRealZero_zero]
  have hu_norm : ∀ t ω, ‖u t ω‖ = ‖bm_u t ω‖ := fun t ω ↦ norm_airyGroupRealZero 0 (t : ℝ) _
  have hu_hit : ∀ ω, hitTime T (R - 1) u ω = hitTime T (R - 1) bm_u ω := fun ω ↦
    hitTime_eq_of_norm_eq (R - 1) fun t _ ↦ hu_norm t ω
  have hu_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t) := fun t ht ↦
    (airyGroupRealZero 0 (t : ℝ)).continuous.comp_stronglyMeasurable (hbm_sup.stronglyAdapted ht)
  have hu_c : ∀ ω, ContinuousOn (fun t ↦ u t ω) (Iic T) := fun ω ↦
    ((continuous_airyGroupRealZero_uncurry 0).comp_continuousOn
      (NNReal.continuous_coe.continuousOn.prodMk (hbm_sup.continuousOn_path ω))).congr
      fun _ _ ↦ rfl
  have hu_sup : HasContinuousSupMoment ℱ P T 2 u := by
    refine ⟨hu_a, hu_c, ?_⟩
    have heq : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖u t ω‖) '' Iic T)) =
        fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖bm_u t ω‖) '' Iic T) := by
      funext ω; simp_rw [hu_norm]
    rw [heq]; exact hbm_sup.memLp_sSup_norm
  obtain ⟨N_seq, M_seq, ΨN_j, vj, uj, hN_ge, hM_ge, hΨN_j, hvj_sup, huj_sup, huj_en, hae_all⟩ :=
    exists_approx_galerkin_seq hβ hR hK T hΦ hΨ hbm_sup hbm_sol
  let u₀N : ℕ → RealHSpaceZero 0 := fun N ↦ dirichletProjRealZero 0 N u₀
  let Sv : ℕ → Ω → ℝ := fun j ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖vj j t ω - bm_u t ω‖) '' Iic T)
  have hhit_le_of_good : ∀ {ω : Ω},
      (∀ j, ∀ t ≤ hitTime T R (uj j) ω, interactionRep (uj j) t ω = vj j t ω) →
      ∀ {j : ℕ}, Sv j ω ≤ 1 → hitTime T (R - 1) u ω ≤ hitTime T R (uj j) ω := by
    intro ω hid j hSv1
    rw [hu_hit ω, hitTime_eq_of_norm_eq R (u := uj j) (v := interactionRep (uj j))
      (fun t _ ↦ by rw [interactionRep_apply, norm_airyGroupRealZero])]
    refine hitTime_le_hitTime_of_sub_le (δ := 1) (by linarith)
      (hbm_sup.continuousOn_path ω)
      (((continuous_airyGroupRealZero_uncurry 0).comp_continuousOn
        ((NNReal.continuous_coe.neg.continuousOn).prodMk
          ((huj_sup j).continuousOn_path ω))).congr fun t _ ↦ interactionRep_apply (uj j) t ω)
      fun t ht ↦ ?_
    have hit_eq : hitTime T R (interactionRep (uj j)) ω = hitTime T R (uj j) ω :=
      hitTime_eq_of_norm_eq R fun s _ ↦ by rw [interactionRep_apply, norm_airyGroupRealZero]
    rw [hid j t (hit_eq ▸ ht)]
    exact (norm_le_sSup_image_Iic (ht.trans (hitTime_le T R _ ω))
      (((hvj_sup j).sub hbm_sup).continuousOn_path ω)).trans hSv1
  have hu_mild_ae : ∀ᵐ ω ∂P, IsSKdVMildSolOn none (hitTime T (R - 1) u ω) u₀
      (stochConvZeroOfInter 0 Ψinter) u ω := by
    filter_upwards [hae_all] with ω ⟨hSv_ω, hSΨ_ω, hsol_j, hid_j⟩
    rw [isSKdVMildSolOn_iff_interaction_coeff none (hitTime_le T (R - 1) u ω) u₀
      (stochConvZeroOfInter 0 Ψinter) u ω (hu_c ω)]
    obtain ⟨J₀, hJ₀⟩ := (hSv_ω.eventually (Iic_mem_nhds one_pos)).exists_forall_of_atTop
    intro n t ht
    have ht_T : t ≤ T := ht.trans (hitTime_le T (R - 1) u ω)
    have heq_ev : ∀ j ≥ max J₀ n.natAbs,
        (vj j t ω).coeff n =
          u₀.coeff n +
            (∫ r in Icc (0 : ℝ) t,
              opN1Coeff none (r.toNNReal : ℝ) (vj j r.toNNReal ω).coeff
                (vj j r.toNNReal ω).coeff n) +
            (interactionRep (stochConvZeroOfInter 0 (ΨN_j j)) t ω).coeff n := by
      intro j hj
      have hjJ : J₀ ≤ j := (le_max_left _ _).trans hj
      have hjn : n.natAbs ≤ j := (le_max_right _ _).trans hj
      have hnN : n.natAbs ≤ N_seq j := hjn.trans (hN_ge j)
      have hnM : n.natAbs ≤ M_seq j := hnN.trans (hM_ge j)
      have hhit_j : hitTime T (R - 1) u ω ≤ hitTime T R (uj j) ω :=
        hhit_le_of_good hid_j (hJ₀ j hjJ)
      have hm_j := (isSKdVMildSolOn_iff_interaction_coeff (some (M_seq j)) le_rfl
        (u₀N (N_seq j)) (stochConvZeroOfInter 0 (ΨN_j j)) (uj j) ω
        ((huj_sup j).continuousOn_path ω)).1 (hsol_j j) n t ht_T
      rw [hid_j j t (ht.trans hhit_j)] at hm_j
      have hu₀_n : (u₀N (N_seq j)).coeff n = u₀.coeff n := by
        have habs : |n| ≤ (N_seq j : ℤ) := by
          rw [← Int.natCast_natAbs]; exact Int.ofNat_le.2 hnN
        dsimp only [u₀N]; simp only [coeff_dirichletProjRealZero, habs, ↓reduceIte]
      have hint_eq : (∫ r in Icc (0 : ℝ) t,
            opN1Coeff (some (M_seq j)) (r.toNNReal : ℝ)
              (interactionRep (uj j) r.toNNReal ω).coeff
              (interactionRep (uj j) r.toNNReal ω).coeff n) =
          ∫ r in Icc (0 : ℝ) t,
            opN1Coeff none (r.toNNReal : ℝ) (vj j r.toNNReal ω).coeff
              (vj j r.toNNReal ω).coeff n := by
        refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
        have hr_u : r.toNNReal ≤ hitTime T (R - 1) u ω :=
          (Real.toNNReal_le_iff_le_coe.2 hr.2).trans ht
        rw [opN1Coeff_some_eq_none_of_natAbs_le hnM, hid_j j r.toNNReal (hr_u.trans hhit_j)]
      rw [hu₀_n, hint_eq] at hm_j
      exact hm_j
    have hlhs_lim : Tendsto (fun j : ℕ ↦ (vj j t ω).coeff n) atTop
        (𝓝 ((interactionRep u t ω).coeff n)) := by
      rw [hu_inter t ω, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hSv_ω
      rw [← RealHSpaceZero.coeff_sub]
      exact (norm_coeff_realHSpaceZero_le _ n).trans
        (norm_le_sSup_image_Iic ht_T (((hvj_sup j).sub hbm_sup).continuousOn_path ω))
    have hpsi_lim : Tendsto (fun j : ℕ ↦
        (interactionRep (stochConvZeroOfInter 0 (ΨN_j j)) t ω).coeff n) atTop
        (𝓝 ((interactionRep (stochConvZeroOfInter 0 Ψinter) t ω).coeff n)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hSΨ_ω
      rw [← RealHSpaceZero.coeff_sub]
      refine (norm_coeff_realHSpaceZero_le _ n).trans ?_
      rw [interactionRep_apply, interactionRep_apply, ← map_sub, norm_airyGroupRealZero]
      exact norm_le_sSup_image_Iic ht_T
        (((hasContinuousSupMoment_stochConvZeroOfInter (hΨN_j j)).sub
          (hasContinuousSupMoment_stochConvZeroOfInter hΨ)).continuousOn_path ω)
    have hint_lim := tendsto_integral_opN1Coeff_of_sup ht_T ω n (fun s ↦ hu_inter s ω) hu_c
      (hbm_sup.continuousOn_path ω) (fun j ↦ (hvj_sup j).continuousOn_path) hSv_ω
    have hrhs_lim := ((tendsto_const_nhds (x := u₀.coeff n)).add hint_lim).add hpsi_lim
    exact tendsto_nhds_unique hlhs_lim
      (hrhs_lim.congr' (eventually_atTop.2 ⟨max J₀ n.natAbs, fun j hj ↦ (heq_ev j hj).symm⟩))
  have hen_le : ∫ ω, stoppedSupNorm u (hitTime T (R - 1) u) ω ^ 2 ∂P ≤ skdvEnergyBound u₀ T Φ :=
    stopped_energy_le_of_approx hbm_sup hu_sup hu_norm hvj_sup huj_sup huj_en hhit_le_of_good
      (hae_all.mono fun _ h ↦ ⟨h.1, h.2.2.2⟩)
  exact ⟨hu_sup, hu_inter, hu_hit, hu_mild_ae, hen_le⟩

end LemmaId

end Papers.arxiv_2610_29935
