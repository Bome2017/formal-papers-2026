/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Mohamad Fakhouri, "RanSOM:
   Second-Order Momentum with Randomized Scaling for Constrained and Unconstrained
   Optimization", arXiv:2602.06824 (v3), https://arxiv.org/abs/2602.06824v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06824.Smoothness
public import Papers.arxiv_2602_06824.SteinIdentities
public import Papers.arxiv_2602_06824.ErrorRecursion

import PaperLib.Probability.Martingale.HilbertVonBahr
import PaperLib.Probability.Martingale.VectorMoment
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Trajectory Martingale Properties, Hessian Moments, and Integrability for RanSOM-E

Wires `RanSomeTrajectory` (Algorithm 1) to conditional Stein identities, Hilbert-space martingale
bounds, and inductive `L^p` / `L^q` integrability under global Hessian smoothness
`HasGlobalHessianBound`:

- `hasAffineHeavyTailedNoise_of_batch` & `hasAffineHeavyTailedNoise_of_grad_bound`: derives
  `HasAffineHeavyTailedNoise` for a `B`-sample empirical average via
  `IsMartingaleDifference.condExp_norm_martingaleSum_rpow_le` and reduces affine noise under a
  uniform dual gradient bound to bounded-moment noise.
- `ransome_grad_noise_isMartingaleDifference` & `ransome_hess_corr_isMartingaleDifference`:
  martingale-difference properties of weighted gradient noise and centered Hessian correction
  residuals via post-step conditioning and `ransome_stein_condExp_eq_zero`.
- `ransome_hessian_error_moment_split_le` & `ransome_hessian_error_moment_le`: unconditional
  `q`-th moment bounds on `Ψ_{j+1}` separating mini-batch HVP variance from Stein discretization.
- `ransome_grad_diff_integrable`, `ransome_hBar_integrable`,
  `ransome_trajectory_grad_rpow_integrable`, `ransome_trajectory_integrable`, and
  `RanSomeOracleIntegrable.trajectory_integrable`: inductive integrability along
  `RanSomeTrajectory`.
- `ransome_trajectory_momentum_error_bound`: `L^1` trajectory momentum error bound avoiding Jensen
  commutation via `VectorMoment` and `affine_noise_peeling`.

Pointwise `(L_0, L_1)` trajectory analysis under `HasPointwiseL0L1HessianBound` lives in
`PointwiseDescent.lean`, `PointwiseHessianNoise.lean`, and `PointwiseErrorRecursion.lean`.

## Source correspondence

Supports Sections 4.1–4.3 and Appendix C of
`preprint.tex` and `appendix_body.tex` (`arXiv:2602.06824v3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_06824

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal RealInnerProductSpace Topology

section Helpers

/-- Continuity of `gradient f` for a `ContDiff ℝ 2` objective `f`. -/
theorem continuous_grad_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (gradient f) :=
  ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hf.fderiv_right (m :=
    1) (by decide))).continuous

private lemma continuous_hess_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fderiv ℝ (gradient f)) :=
  ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
    (hf.fderiv_right (m := 1) (by decide))).continuous_fderiv (by decide)

private lemma condExp_post_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {s : ℕ → Ω → ℝ} {j : ℕ} (hs : Measurable[ℱ (j + 1)] (s j))
    {X : Ω → E} (hpost : P[X | postStepFiltration ℱ s j] =ᵐ[P] 0) : P[X | ℱ j] =ᵐ[P] 0 :=
  (MeasureTheory.condExp_condExp_of_le (μ := P) (le_postStepFiltration ℱ s j)
    (postStepFiltration_le ℱ s j hs)).symm.trans ((MeasureTheory.condExp_congr_ae hpost).trans
      (ae_of_all _ fun ω ↦ congr_fun (MeasureTheory.condExp_zero (μ := P) (m := ℱ j)) ω))

private lemma integrable_of_norm_rpow {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] {f : Ω → E} {r : ℝ} (hr : 1 ≤ r)
    (hsm : StronglyMeasurable f) (hfr : Integrable (fun ω ↦ ‖f ω‖ ^ r) P) : Integrable f P := by
  refine ((integrable_const (1 : ℝ)).add hfr).mono' hsm.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply]
  by_cases h1 : ‖f ω‖ ≤ 1
  · linarith [Real.rpow_nonneg (norm_nonneg (f ω)) r]
  · push Not at h1
    have hle := Real.rpow_le_rpow_of_exponent_le h1.le hr
    rw [Real.rpow_one] at hle; linarith

/-- Continuity of `dualNorm N` under `HasNormCompatibility N κ`. -/
theorem continuous_dualNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Seminorm ℝ E} {κ : ℝ} (hN : HasNormCompatibility N κ) : Continuous (dualNorm N) := by
  have hκ0 : 0 < κ := zero_lt_one.trans_le hN.1
  refine Metric.continuous_iff.mpr fun g ε hε ↦ ⟨ε / κ, div_pos hε hκ0, fun y hy ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h12 := (sub_dualNorm_le (hN.bddAbove g) (hN.bddAbove (y - g))).trans (hN.dualNorm_le (y - g))
  have h21 : dualNorm N g - dualNorm N y ≤ κ * ‖y - g‖ := by
    rw [← norm_neg, neg_sub]
    exact (sub_dualNorm_le (hN.bddAbove y) (hN.bddAbove (g - y))).trans (hN.dualNorm_le (g - y))
  have hmul : κ * ‖y - g‖ < ε := by rwa [dist_eq_norm, lt_div_iff₀' hκ0] at hy
  exact ⟨by linarith, by linarith⟩

end Helpers

section BatchBridge

private lemma condExp_range_sum {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (m : MeasurableSpace Ω) (X : ℕ → Ω → E) (n : ℕ) (hX : ∀ i < n, Integrable (X i) P) :
    Integrable (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P ∧
      P[fun ω ↦ ∑ i ∈ Finset.range n, X i ω | m] =ᵐ[P]
        fun ω ↦ ∑ i ∈ Finset.range n, P[X i | m] ω := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact ⟨integrable_zero _ _ _,
      ae_of_all _ fun ω ↦ congr_fun (MeasureTheory.condExp_zero (μ := P) (m := m)) ω⟩
  | succ k ih =>
    obtain ⟨hint_k, hce_k⟩ := ih fun i hi ↦ hX i (Nat.lt_succ_of_lt hi)
    have hXk := hX k (Nat.lt_succ_self k)
    have heq : (fun ω ↦ ∑ i ∈ Finset.range (k + 1), X i ω) =
        (fun ω ↦ ∑ i ∈ Finset.range k, X i ω) + X k := by ext ω; simp [Finset.sum_range_succ]
    refine ⟨heq ▸ hint_k.add hXk, ?_⟩
    have hadd := MeasureTheory.condExp_add hint_k hXk m
    rw [heq]; filter_upwards [hadd, hce_k] with ω h1 h2
    simp only [Pi.add_apply] at h1 h2; rw [h1, h2, Finset.sum_range_succ]

private lemma batched_condExp_rpow_le {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m₀ : MeasurableSpace Ω} {𝒢 : Filtration ℕ mΩ} (hm₀ : m₀ ≤ 𝒢 0)
    {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) {B : ℕ} (hB : 1 ≤ B) {ζ : ℕ → Ω → E}
    (hζ_md : MeasureTheory.IsMartingaleDifference (fun i ω ↦ if i < B then ζ i ω else 0) 𝒢 P)
    (hζ_int : ∀ i < B, Integrable (fun ω ↦ ‖ζ i ω‖ ^ r) P)
    {V : Ω → ℝ} (hζ_mom : ∀ i < B, P[fun ω ↦ ‖ζ i ω‖ ^ r | m₀] ≤ᵐ[P] V) :
    P[fun ω ↦ (1 / (B : ℝ)) • ∑ i ∈ Finset.range B, ζ i ω | m₀] =ᵐ[P] 0 ∧
      P[fun ω ↦ ‖(1 / (B : ℝ)) • ∑ i ∈ Finset.range B, ζ i ω‖ ^ r | m₀] ≤ᵐ[P]
        fun ω ↦ (2 : ℝ) ^ (2 - r) / (B : ℝ) ^ (r - 1) * V ω := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  let X : ℕ → Ω → E := fun i ω ↦ if i < B then (1 / (B : ℝ)) • ζ i ω else 0
  have hX_md : MeasureTheory.IsMartingaleDifference X 𝒢 P := by
    rw [show X = fun i ω ↦ (1 / (B : ℝ)) • (if i < B then ζ i ω else 0) by
      ext i ω; dsimp [X]; split_ifs <;> simp]
    exact hζ_md.smul_deterministic (fun _ ↦ 1 / (B : ℝ))
  have hsum_eq : (fun ω ↦ (1 / (B : ℝ)) • ∑ i ∈ Finset.range B, ζ i ω) =
      fun ω ↦ ∑ i ∈ Finset.range B, X i ω := by
    ext ω; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [X, Finset.mem_range.1 hi]
  refine ⟨?_, ?_⟩
  · rw [hsum_eq]
    have hce_each : ∀ i ∈ Finset.range B, P[X i | m₀] =ᵐ[P] 0 := fun i _ ↦
      (MeasureTheory.condExp_condExp_of_le (μ := P)
        (hm₀.trans (𝒢.mono (Nat.zero_le i))) (𝒢.le i)).symm.trans
        ((MeasureTheory.condExp_congr_ae (hX_md.condExp_ae_eq_zero i)).trans
          (ae_of_all _ fun ω ↦ congr_fun (MeasureTheory.condExp_zero (μ := P) (m := m₀)) ω))
    filter_upwards [(condExp_range_sum m₀ X B fun i _ ↦ hX_md.integrable i).2,
      (ae_ball_iff (Finset.range B).countable_toSet).2 hce_each] with ω h1 h2
    simp only [Pi.zero_apply] at h2 ⊢; rw [h1]; exact Finset.sum_eq_zero h2
  · have hX_rpow : ∀ i < B, ∀ ω, ‖X i ω‖ ^ r = (1 / (B : ℝ)) ^ r * ‖ζ i ω‖ ^ r := fun i hi ω ↦ by
      simp only [X, hi, ↓reduceIte, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hBpos.le)]
      exact Real.mul_rpow (one_div_nonneg.2 hBpos.le) (norm_nonneg _)
    have hvbe := hX_md.condExp_norm_martingaleSum_rpow_le hr1.le hr2
      (fun i hi ↦ by simp_rw [hX_rpow i hi]; exact (hζ_int i hi).const_mul _) hm₀
    have heach : ∀ i ∈ Finset.range B,
        P[fun ω' ↦ ‖X i ω'‖ ^ r | m₀] ≤ᵐ[P] fun ω ↦ (1 / (B : ℝ)) ^ r * V ω := fun i hi ↦ by
      have hiB := Finset.mem_range.1 hi; simp_rw [hX_rpow i hiB]
      filter_upwards [MeasureTheory.condExp_smul ((1 / (B : ℝ)) ^ r)
        (fun ω' ↦ ‖ζ i ω'‖ ^ r) m₀, hζ_mom i hiB] with ω hsm hle
      have hsm' : P[fun ω' ↦ (1 / (B : ℝ)) ^ r * ‖ζ i ω'‖ ^ r | m₀] ω =
          (1 / (B : ℝ)) ^ r * P[fun ω' ↦ ‖ζ i ω'‖ ^ r | m₀] ω := hsm
      rw [hsm']; exact mul_le_mul_of_nonneg_left hle (by positivity)
    rw [show (fun ω ↦ ‖(1 / (B : ℝ)) • ∑ i ∈ Finset.range B, ζ i ω‖ ^ r) =
      fun ω ↦ ‖MeasureTheory.martingaleSum X B ω‖ ^ r from by
      ext ω; rw [congr_fun hsum_eq ω, MeasureTheory.martingaleSum_def]]
    filter_upwards [hvbe, (ae_ball_iff (Finset.range B).countable_toSet).2 heach] with ω hv hsum
    have h1 : ∑ i ∈ Finset.range B, P[fun ω' ↦ ‖X i ω'‖ ^ r | m₀] ω ≤
        (B : ℝ) * (1 / (B : ℝ)) ^ r * V ω := by
      simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc] using Finset.sum_le_sum hsum
    have hBr : (B : ℝ) * (1 / (B : ℝ)) ^ r = 1 / (B : ℝ) ^ (r - 1) := by
      rw [one_div, Real.inv_rpow hBpos.le, ← Real.rpow_neg hBpos.le,
        ← Real.rpow_one_add' hBpos.le (by linarith : 1 + -r ≠ 0),
        show (1 : ℝ) + -r = -(r - 1) by ring, Real.rpow_neg hBpos.le, one_div]
    exact hv.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
      (by rw [hBr, div_eq_mul_inv, div_eq_mul_inv]; ring))

/-- **Mini-Batch Bridge to `HasAffineHeavyTailedNoise` (Assumption 4.4 / Eq. 817)**:
derives `HasAffineHeavyTailedNoise` for `B`-sample averages `gBar (t+1)`, `hBar (t+1)`. -/
theorem hasAffineHeavyTailedNoise_of_batch {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → Filtration ℕ mΩ} {N : Seminorm ℝ E} {f : E → ℝ}
    {p q σg αg σh αh : ℝ} {B : ℕ} {s : ℕ → Ω → ℝ}
    {x d gBar hBar : ℕ → Ω → E} {gSample hSample : ℕ → ℕ → Ω → E}
    (hB : 1 ≤ B) (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hσg : 0 ≤ σg) (hαg : 0 ≤ αg) (hσh : 0 ≤ σh) (hαh : 0 ≤ αh)
    (h𝒢 : ∀ t, postStepFiltration ℱ s t ≤ 𝒢 t 0)
    (hgBar : ∀ t ω, gBar (t + 1) ω = (1 / (B : ℝ)) • ∑ i ∈ Finset.range B, gSample t i ω)
    (hhBar : ∀ t ω, hBar (t + 1) ω = (1 / (B : ℝ)) • ∑ i ∈ Finset.range B, hSample t i ω)
    (hg_md : ∀ t, MeasureTheory.IsMartingaleDifference
      (fun i ω ↦ if i < B then gSample t i ω - gradient f (x (t + 1) ω) else 0) (𝒢 t) P)
    (hh_md : ∀ t, MeasureTheory.IsMartingaleDifference
      (fun i ω ↦ if i < B then
        hSample t i ω - fderiv ℝ (gradient f) (x (t + 1) ω) (d t ω) else 0) (𝒢 t) P)
    (hg_int : ∀ t, ∀ i < B, Integrable (fun ω ↦ ‖gSample t i ω - gradient f (x (t + 1) ω)‖ ^ p) P)
    (hh_int : ∀ t, ∀ i < B,
      Integrable (fun ω ↦ ‖hSample t i ω - fderiv ℝ (gradient f) (x (t + 1) ω) (d t ω)‖ ^ q) P)
    (hg_mom : ∀ t, ∀ i < B, P[fun ω ↦ ‖gSample t i ω - gradient f (x (t + 1) ω)‖ ^ p |
        postStepFiltration ℱ s t] ≤ᵐ[P]
      fun ω ↦ σg ^ p + αg ^ p * dualNorm N (gradient f (x (t + 1) ω)) ^ p)
    (hh_mom : ∀ t, ∀ i < B,
      P[fun ω ↦ ‖hSample t i ω - fderiv ℝ (gradient f) (x (t + 1) ω) (d t ω)‖ ^ q |
          postStepFiltration ℱ s t] ≤ᵐ[P]
        fun ω ↦ (σh ^ q + αh ^ q * dualNorm N (gradient f (x (t + 1) ω)) ^ q) * N (d t ω) ^ q) :
    HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B s x d gBar hBar := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  have hmean_sub : ∀ (samp : ℕ → E) (c : E), (1 / (B : ℝ)) • ∑ i ∈ Finset.range B, (samp i - c) =
      (1 / (B : ℝ)) • ∑ i ∈ Finset.range B, samp i - c := fun samp c ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel hBpos.ne', one_smul]
  have hg := fun t ↦ batched_condExp_rpow_le (h𝒢 t) hp1 hp2 hB (hg_md t) (hg_int t) (hg_mom t)
  have hh := fun t ↦ batched_condExp_rpow_le (h𝒢 t) hq1 hq2 hB (hh_md t) (hh_int t) (hh_mom t)
  refine ⟨hB, hp1, hp2, hq1, hq2, hσg, hαg, hσh, hαh, ?_, ?_, ?_, ?_⟩
  · intro t; simpa only [hgBar t, hmean_sub] using (hg t).1
  · intro t; simpa only [hhBar t, hmean_sub] using (hh t).1
  · intro t; simpa only [hgBar t, hmean_sub] using (hg t).2
  · intro t; simpa only [hhBar t, hmean_sub] using
      (hh t).2.trans_eq (ae_of_all _ fun _ ↦ (mul_assoc _ _ _).symm)

/-- Under a uniform bound `‖∇f(z)‖_* ≤ G_max`, affine heavy-tailed noise reduces to
bounded-moment noise `(σg + αg * G_max, 0, σh + αh * G_max, 0)`. -/
theorem hasAffineHeavyTailedNoise_of_grad_bound {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : Seminorm ℝ E} {κ : ℝ} (hN : HasNormCompatibility N κ) {f : E → ℝ}
    {p q σg αg σh αh G_max : ℝ} {B : ℕ} {s : ℕ → Ω → ℝ} {x d gBar hBar : ℕ → Ω → E}
    (hG : 0 ≤ G_max) (hgrad : ∀ z : E, dualNorm N (gradient f z) ≤ G_max)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B s x d gBar hBar) :
    HasAffineHeavyTailedNoise P ℱ N f p q (σg + αg * G_max) 0 (σh + αh * G_max) 0 B
      s x d gBar hBar := by
  have hp0 := zero_lt_one.trans hnoise.p_gt_one; have hq0 := zero_lt_one.trans hnoise.q_gt_one
  refine ⟨hnoise.batch_pos, hnoise.p_gt_one, hnoise.p_le_two, hnoise.q_gt_one, hnoise.q_le_two,
    add_nonneg hnoise.σg_nonneg (mul_nonneg hnoise.αg_nonneg hG), le_rfl,
    add_nonneg hnoise.σh_nonneg (mul_nonneg hnoise.αh_nonneg hG), le_rfl,
    hnoise.grad_unbiased, hnoise.hess_unbiased, fun t ↦ ?_, fun t ↦ ?_⟩
  · filter_upwards [hnoise.grad_moment t] with ω hω
    have hm := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (dualNorm_nonneg (hN.bddAbove _))
      (hgrad (x (t + 1) ω)) hp0.le) (Real.rpow_nonneg hnoise.αg_nonneg p)).trans_eq
      (Real.mul_rpow hnoise.αg_nonneg hG).symm
    have h2 := (add_le_add (le_refl (σg ^ p)) hm).trans
      (rpow_add_rpow_le_add_rpow hnoise.σg_nonneg (mul_nonneg hnoise.αg_nonneg hG)
        hnoise.p_gt_one.le)
    refine hω.trans ?_; simp only [Real.zero_rpow hp0.ne', zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · filter_upwards [hnoise.hess_moment t] with ω hω
    have hm := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (dualNorm_nonneg (hN.bddAbove _))
      (hgrad (x (t + 1) ω)) hq0.le) (Real.rpow_nonneg hnoise.αh_nonneg q)).trans_eq
      (Real.mul_rpow hnoise.αh_nonneg hG).symm
    have h2 := (add_le_add (le_refl (σh ^ q)) hm).trans
      (rpow_add_rpow_le_add_rpow hnoise.σh_nonneg (mul_nonneg hnoise.αh_nonneg hG)
        hnoise.q_gt_one.le)
    refine hω.trans ?_; simp only [Real.zero_rpow hq0.ne', zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity))
      (Real.rpow_nonneg (apply_nonneg N _) q)

end BatchBridge

section RanSomeMartingaleAndHessian

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- **Martingale-difference property of weighted RanSOM-E gradient noise**:
`j ↦ if j < n then c j • (ḡ_{j+1} - ∇f(x_{j+1})) else 0` is an `ℱ`-martingale difference. -/
theorem ransome_grad_noise_isMartingaleDifference {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} {ρ : ℝ} {η : ℕ → ℝ} {β : ℝ}
    (traj : RanSomeTrajectory P ℱ N ρ η β) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {p q σg αg σh αh : ℝ} {B : ℕ}
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x traj.d traj.gBar traj.hBar)
    (hint : ∀ j, Integrable (fun ω ↦ traj.gBar (j + 1) ω - gradient f (traj.x (j + 1) ω)) P)
    (n : ℕ) (c : ℕ → ℝ) :
    MeasureTheory.IsMartingaleDifference (fun j ω ↦ if j < n then
      (c j) • (traj.gBar (j + 1) ω - gradient f (traj.x (j + 1) ω)) else 0) ℱ P := by
  have hbase : MeasureTheory.IsMartingaleDifference
      (fun j ω ↦ traj.gBar (j + 1) ω - gradient f (traj.x (j + 1) ω)) ℱ P := by
    rw [MeasureTheory.isMartingaleDifference_iff]
    exact ⟨fun j ↦ (traj.gBar_adapted j).sub
      ((continuous_grad_two hf).comp_stronglyMeasurable (traj.x_adapted (j + 1))),
      hint, fun j ↦ condExp_post_zero (traj.s_adapted j) (hnoise.grad_unbiased j)⟩
  have hsmul := hbase.smul_deterministic (fun j ↦ if j < n then c j else 0)
  rwa [← (by ext j ω; split_ifs <;> simp :
    (fun j ω ↦ (if j < n then c j else 0) •
      (traj.gBar (j + 1) ω - gradient f (traj.x (j + 1) ω))) =
    fun j ω ↦ if j < n then (c j) • (traj.gBar (j + 1) ω - gradient f (traj.x (j + 1) ω)) else 0)]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma stronglyMeasurable_fderiv_grad_apply {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {N : Seminorm ℝ E} {ρ β : ℝ} {η : ℕ → ℝ} (traj : RanSomeTrajectory P ℱ N ρ η β)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (j : ℕ) :
    StronglyMeasurable[ℱ (j + 1)]
      (fun ω ↦ fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω)) :=
  (((continuous_hess_two hf).comp continuous_fst).clm_apply continuous_snd).comp_stronglyMeasurable
    ((traj.x_adapted (j + 1)).prodMk ((traj.d_adapted j).mono (ℱ.mono (Nat.le_succ j))))

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma ransome_hess_exact_norm_le {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ ρ L₀ : ℝ} (hN : HasNormCompatibility N κ) {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f)
    {d : E} (hd : N d ≤ ρ) (x : E) : ‖fderiv ℝ (gradient f) x d‖ ≤ κ * ρ * L₀ := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.1
  calc ‖fderiv ℝ (gradient f) x d‖
      ≤ κ * dualNorm N (fderiv ℝ (gradient f) x d) := hN.norm_le_mul_dualNorm _
    _ ≤ κ * (geomOpNorm N (fderiv ℝ (gradient f) x) * N d) :=
        mul_le_mul_of_nonneg_left (dualNorm_apply_le_geomOpNorm hN_zero hN _ d) hκ0
    _ ≤ κ * (L₀ * ρ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hf.2.2 x) hd (apply_nonneg N d) hf.1) hκ0
    _ = κ * ρ * L₀ := by ring

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma ransome_stein_residual_norm_le {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0) {κ ρ η β L₀ : ℝ}
    (hN : HasNormCompatibility N κ) (hη : 0 < η) (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β)
    {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f) (j : ℕ) (ω : Ω) :
    ‖η • fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω) -
        (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))‖ ≤
      (η + |traj.s j ω|) * (κ * ρ * L₀) := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.1
  have h1 : ‖η • fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω)‖ ≤ η * (κ * ρ * L₀) := by
    rw [norm_smul, Real.norm_of_nonneg hη.le]
    exact mul_le_mul_of_nonneg_left
      (ransome_hess_exact_norm_le hN_zero hN hf (traj.lmo_spec j ω).1 _) hη.le
  have h2 : ‖gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω)‖ ≤
      |traj.s j ω| * (κ * ρ * L₀) := by
    have hgrad := hf.grad_sub_norm_le hN_zero hN (traj.x j ω) (traj.x (j + 1) ω)
    rw [show traj.x (j + 1) ω - traj.x j ω = traj.s j ω • traj.d j ω by
      rw [traj.x_step j ω, add_sub_cancel_left], map_smul_eq_mul, Real.norm_eq_abs] at hgrad
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (traj.lmo_spec j ω).1 (abs_nonneg (traj.s j ω)))
      (mul_nonneg hκ0 hf.1)
    nlinarith
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma ransome_hess_exact_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ ρ β L₀ : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (traj : RanSomeTrajectory P ℱ N ρ η β) {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f) (j : ℕ) :
    Integrable (fun ω ↦ fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω)) P :=
  Integrable.of_bound ((stronglyMeasurable_fderiv_grad_apply traj hf.2.1 j).mono
    (ℱ.le (j + 1))).aestronglyMeasurable (κ * ρ * L₀)
    (ae_of_all _ fun ω ↦ ransome_hess_exact_norm_le hN_zero hN hf (traj.lmo_spec j ω).1 _)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma ransome_stein_residual_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ ρ η β L₀ : ℝ} (hN : HasNormCompatibility N κ) (hη : 0 < η)
    (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β) {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f)
    (j : ℕ) :
    Integrable (fun ω ↦ η • fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω) -
      (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))) P := by
  have hs_int : Integrable (traj.s j) P :=
    (traj.step_law j).integrable_comp (f := fun x : ℝ ↦ x)
      (by simpa only [pow_one] using
        TauCeti.Probability.integrable_pow_expMeasure (one_div_pos.2 hη) 1)
  have hsm : StronglyMeasurable[ℱ (j + 1)] (fun ω ↦
      η • fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω) -
        (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))) :=
    ((stronglyMeasurable_fderiv_grad_apply traj hf.2.1 j).const_smul η).sub
      (((continuous_grad_two hf.2.1).comp_stronglyMeasurable (traj.x_adapted (j + 1))).sub
        ((continuous_grad_two hf.2.1).comp_stronglyMeasurable
          ((traj.x_adapted j).mono (ℱ.mono (Nat.le_succ j)))))
  exact (((integrable_const η).add hs_int.norm).mul_const (κ * ρ * L₀)).mono'
    (hsm.mono (ℱ.le (j + 1))).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ransome_stein_residual_norm_le hN_zero hN hη traj hf j ω)

/-- **Martingale-difference property of weighted RanSOM-E Hessian correction residual**:
`j ↦ if j < n then c j • (η h̄_{j+1} - (∇f(x_{j+1}) - ∇f(x_j))) else 0` is an `ℱ`-martingale
difference via `HasAffineHeavyTailedNoise.hess_unbiased` and `ransome_stein_condExp_eq_zero`. -/
theorem ransome_hess_corr_isMartingaleDifference {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ ρ η β L₀ : ℝ} (hN : HasNormCompatibility N κ) (hη : 0 < η)
    (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β) {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f)
    {p q σg αg σh αh : ℝ} {B : ℕ}
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x traj.d traj.gBar traj.hBar)
    (hhBar_int : ∀ j, Integrable (traj.hBar (j + 1)) P) (n : ℕ) (c : ℕ → ℝ) :
    MeasureTheory.IsMartingaleDifference (fun j ω ↦ if j < n then
      (c j) • (η • traj.hBar (j + 1) ω -
        (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))) else 0) ℱ P := by
  let T₁ : ℕ → Ω → E := fun j ω ↦
    η • (traj.hBar (j + 1) ω - fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω))
  let T₂ : ℕ → Ω → E := fun j ω ↦ η • fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω) -
    (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))
  have hT_eq : ∀ j, T₁ j + T₂ j = fun ω ↦ η • traj.hBar (j + 1) ω -
      (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω)) := fun j ↦ by
    ext ω; simp only [T₁, T₂, Pi.add_apply, smul_sub, sub_add_sub_cancel]
  have hT1_int : ∀ j, Integrable (T₁ j) P :=
    fun j ↦ ((hhBar_int j).sub (ransome_hess_exact_integrable hN_zero hN traj hf j)).smul η
  have hT2_int : ∀ j, Integrable (T₂ j) P :=
    fun j ↦ ransome_stein_residual_integrable hN_zero hN hη traj hf j
  have hbase : MeasureTheory.IsMartingaleDifference (fun j ω ↦ η • traj.hBar (j + 1) ω -
      (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))) ℱ P := by
    rw [MeasureTheory.isMartingaleDifference_iff]
    refine ⟨fun j ↦ ((traj.hBar_adapted j).const_smul η).sub
      (((continuous_grad_two hf.2.1).comp_stronglyMeasurable (traj.x_adapted (j + 1))).sub
        ((continuous_grad_two hf.2.1).comp_stronglyMeasurable
          ((traj.x_adapted j).mono (ℱ.mono (Nat.le_succ j))))),
      fun j ↦ hT_eq j ▸ (hT1_int j).add (hT2_int j), fun j ↦ ?_⟩
    have hT1_post : P[T₁ j | postStepFiltration ℱ traj.s j] =ᵐ[P] 0 := by
      filter_upwards [MeasureTheory.condExp_smul η
        (fun ω ↦ traj.hBar (j + 1) ω - fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω))
        (postStepFiltration ℱ traj.s j), hnoise.hess_unbiased j] with ω h1 h2
      have h1' : P[T₁ j | postStepFiltration ℱ traj.s j] ω =
          η • P[fun ω ↦ traj.hBar (j + 1) ω -
            fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω) |
            postStepFiltration ℱ traj.s j] ω := h1
      simp only [Pi.zero_apply] at h2 ⊢; rw [h1', h2, smul_zero]
    rw [← hT_eq j]
    filter_upwards [MeasureTheory.condExp_add (hT1_int j) (hT2_int j) (ℱ j),
      condExp_post_zero (traj.s_adapted j) hT1_post,
      ransome_stein_condExp_eq_zero traj hη hf.2.1 (hf.opNorm_le hN_zero hN) j
        (hT2_int j)] with ω hadd h1 h2
    simp only [Pi.add_apply, Pi.zero_apply] at hadd h1 h2 ⊢; rw [hadd, h1, h2, add_zero]
  have hsmul := hbase.smul_deterministic (fun j ↦ if j < n then c j else 0)
  rwa [← (by ext j ω; by_cases h : j < n <;> simp [h] :
    (fun j ω ↦ (if j < n then c j else 0) • (η • traj.hBar (j + 1) ω -
      (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω)))) =
    fun j ω ↦ if j < n then (c j) • (η • traj.hBar (j + 1) ω -
      (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))) else 0)]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma ransome_stein_residual_rpow_condExp_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ ρ η β L₀ q : ℝ} (hN : HasNormCompatibility N κ) (hρ : 0 ≤ ρ) (hη : 0 < η)
    (hq1 : 1 < q) (hq2 : q ≤ 2) (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β)
    {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f) (j : ℕ) :
    Integrable (fun ω ↦ ‖η • fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω) -
        (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))‖ ^ q) P ∧
      P[fun ω ↦ ‖η • fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω) -
          (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))‖ ^ q | ℱ j] ≤ᵐ[P]
        fun _ ↦ 5 * η ^ q * (κ * ρ * L₀) ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  let c : ℝ := κ * ρ * L₀
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (zero_le_one.trans hN.1) hρ) hf.1
  let φ : ℝ → ℝ := fun u ↦ |1 + u / η| ^ q
  have hφ_cont : Continuous φ :=
    (continuous_const.add (continuous_id.div_const η)).abs.rpow_const fun _ ↦ Or.inr hq0.le
  have hφ_exp : Integrable φ (ProbabilityTheory.expMeasure (1 / η)) := by
    have hr : 0 < 1 / η := one_div_pos.2 hη
    have h0 : Integrable (fun _ : ℝ ↦ (3 : ℝ)) (ProbabilityTheory.expMeasure (1 / η)) := by
      simpa using (TauCeti.Probability.integrable_pow_expMeasure hr 0).const_mul (3 : ℝ)
    refine (h0.add ((TauCeti.Probability.integrable_pow_expMeasure hr 2).const_mul
      (2 / η ^ 2))).mono' hφ_cont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
    have hle2 : |1 + u / η| ^ q ≤ 1 + |1 + u / η| ^ (2 : ℝ) := by
      by_cases h1 : |1 + u / η| ≤ 1
      · linarith [Real.rpow_le_one (abs_nonneg (1 + u / η)) h1 hq0.le,
          Real.rpow_nonneg (abs_nonneg (1 + u / η)) 2]
      · push Not at h1
        exact (Real.rpow_le_rpow_of_exponent_le h1.le hq2).trans (le_add_of_nonneg_left zero_le_one)
    have hsq : |1 + u / η| ^ (2 : ℝ) ≤ 2 + (2 / η ^ 2) * u ^ 2 := by
      rw [Real.rpow_two, sq_abs]
      have hnn : 0 ≤ (1 - u / η) ^ 2 := sq_nonneg _
      have hid : 2 * (1 + (u / η) ^ 2) = 2 + (2 / η ^ 2) * u ^ 2 := by field_simp [hη.ne']
      linarith
    simp only [Pi.add_apply]; linarith
  have hφ_int : Integrable (fun ω ↦ φ (traj.s j ω)) P := (traj.step_law j).integrable_comp hφ_exp
  have hs_pos : ∀ᵐ ω ∂P, 0 < traj.s j ω := by
    have hs_meas : Measurable (traj.s j) := (traj.s_adapted j).mono (ℱ.le (j + 1)) le_rfl
    rw [ae_iff, show {a | ¬0 < traj.s j a} = traj.s j ⁻¹' (Ioi (0 : ℝ))ᶜ from rfl,
      ← Measure.map_apply hs_meas measurableSet_Ioi.compl, (traj.step_law j).map_eq]
    exact ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure (1 / η))
  have hpt_ae : ∀ᵐ ω ∂P, ‖η • fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω) -
        (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))‖ ^ q ≤
      (η ^ q * c ^ q) * φ (traj.s j ω) := by
    filter_upwards [hs_pos] with ω hω
    have hrpow := Real.rpow_le_rpow (norm_nonneg _)
      (ransome_stein_residual_norm_le hN_zero hN hη traj hf j ω) hq0.le
    have heq : η + |traj.s j ω| = η * |1 + traj.s j ω / η| := by
      rw [abs_of_pos hω, abs_of_pos (by positivity : 0 < 1 + traj.s j ω / η)]; field_simp [hη.ne']
    rw [heq, mul_assoc, Real.mul_rpow hη.le (mul_nonneg (abs_nonneg _) hc),
      Real.mul_rpow (abs_nonneg _) hc] at hrpow
    exact hrpow.trans_eq (by dsimp [φ]; ring)
  have hsm : StronglyMeasurable (fun ω ↦
      ‖η • fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω) -
        (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))‖ ^ q) :=
    (Real.continuous_rpow_const hq0.le).comp_stronglyMeasurable
      ((((stronglyMeasurable_fderiv_grad_apply traj hf.2.1 j).const_smul η).sub
        (((continuous_grad_two hf.2.1).comp_stronglyMeasurable (traj.x_adapted (j + 1))).sub
          ((continuous_grad_two hf.2.1).comp_stronglyMeasurable
            ((traj.x_adapted j).mono (ℱ.mono (Nat.le_succ j)))))).mono (ℱ.le (j + 1))).norm
  have hint_lhs : Integrable (fun ω ↦
      ‖η • fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω) -
        (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))‖ ^ q) P := by
    refine (hφ_int.const_mul (η ^ q * c ^ q)).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hpt_ae] with ω hω
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
  refine ⟨hint_lhs, ?_⟩
  have hmono := MeasureTheory.condExp_mono hint_lhs (hφ_int.const_mul (η ^ q * c ^ q)) hpt_ae (m :=
    ℱ j)
  have hsmul := MeasureTheory.condExp_smul (μ := P) (η ^ q * c ^ q) (fun ω ↦ φ (traj.s j ω)) (ℱ j)
  have hce := MeasureTheory.condExp_indep_eq
    ((traj.s_adapted j).mono (ℱ.le (j + 1)) le_rfl).comap_le (ℱ.le j)
    (hφ_cont.measurable.comp (comap_measurable (traj.s j))).stronglyMeasurable (traj.step_indep j)
  have hfive := expMeasure_steinPlusStepMoment_le_five hη hq1 hq2
  rw [← (traj.step_law j).integral_comp hφ_cont.aestronglyMeasurable] at hfive
  filter_upwards [hmono, hsmul, hce] with ω h1 h2 h3
  have h2' : P[fun ω' ↦ (η ^ q * c ^ q) * φ (traj.s j ω') | ℱ j] ω =
      (η ^ q * c ^ q) * P[fun ω' ↦ φ (traj.s j ω') | ℱ j] ω := h2
  have h3' : P[fun ω' ↦ φ (traj.s j ω') | ℱ j] ω = ∫ x, φ (traj.s j x) ∂P := h3
  rw [h2', h3'] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_left hfive (by positivity : 0 ≤ η ^ q * c ^ q)).trans_eq
    (by dsimp [c]; ring))

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma ransome_psi_rpow_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ ρ η β L₀ q : ℝ} (hN : HasNormCompatibility N κ) (hρ : 0 ≤ ρ) (hη : 0 < η)
    (hq1 : 1 < q) (hq2 : q ≤ 2) (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β)
    {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f) (j : ℕ)
    (hh_int : Integrable (fun ω ↦
      ‖traj.hBar (j + 1) ω - fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω)‖ ^ q) P) :
    Integrable (fun ω ↦ ‖η • traj.hBar (j + 1) ω -
      (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))‖ ^ q) P := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  let T₁ : Ω → E := fun ω ↦
    η • (traj.hBar (j + 1) ω - fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω))
  let T₂ : Ω → E := fun ω ↦ η • fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω) -
    (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))
  have hT1_int : Integrable (fun ω ↦ ‖T₁ ω‖ ^ q) P := by
    rw [show (fun ω ↦ ‖T₁ ω‖ ^ q) = fun ω ↦ η ^ q * ‖traj.hBar (j + 1) ω -
        fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω)‖ ^ q by
      ext ω; rw [norm_smul, Real.norm_of_nonneg hη.le, Real.mul_rpow hη.le (norm_nonneg _)]]
    exact hh_int.const_mul _
  have hT2_res := ransome_stein_residual_rpow_condExp_le hN_zero hN hρ hη hq1 hq2 traj hf j
  have hPsi_sm : StronglyMeasurable (fun ω ↦ η • traj.hBar (j + 1) ω -
      (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))) :=
    (((traj.hBar_adapted j).const_smul η).sub
      (((continuous_grad_two hf.2.1).comp_stronglyMeasurable (traj.x_adapted (j + 1))).sub
        ((continuous_grad_two hf.2.1).comp_stronglyMeasurable
          ((traj.x_adapted j).mono (ℱ.mono (Nat.le_succ j)))))).mono (ℱ.le (j + 1))
  refine ((hT1_int.add hT2_res.1).const_mul ((2 : ℝ) ^ (q - 1))).mono'
    ((Real.continuous_rpow_const hq0.le).comp_stronglyMeasurable hPsi_sm.norm).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q),
    show η • traj.hBar (j + 1) ω - (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω)) =
      T₁ ω + T₂ ω by dsimp [T₁, T₂]; rw [smul_sub, sub_add_sub_cancel]]
  exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hq0.le).trans
    (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hq1.le)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- **Batch-resolved `q`-th moment bound on RanSOM-E Hessian correction error**:
unconditional `q`-th moment bound on `Ψ_{j+1}` matching
`momentum_error_bound_split_of_moment_le`. -/
theorem ransome_hessian_error_moment_split_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ ρ η β L₀ p q σg αg σh αh : ℝ} {B : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 ≤ ρ) (hη : 0 < η)
    (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β) {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x traj.d traj.gBar traj.hBar)
    (j : ℕ) (hh_int : Integrable (fun ω ↦
      ‖traj.hBar (j + 1) ω - fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω)‖ ^ q) P)
    (hg_q_int : αh = 0 ∨ Integrable (fun ω ↦ dualNorm N (gradient f (traj.x (j + 1) ω)) ^ q) P) :
    ∫ ω, ‖η • traj.hBar (j + 1) ω -
        (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))‖ ^ q ∂P ≤
      (2 : ℝ) ^ (2 - q) * (correctionConst q 1 5 ^ q * η ^ q *
        (effectiveHessSigmaSplit κ ρ σh L₀ q B ^ q +
          (ρ * αh / (B : ℝ) ^ ((q - 1) / q)) ^ q *
            ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ^ q ∂P)) := by
  have hq1 := hnoise.q_gt_one; have hq2 := hnoise.q_le_two; have hq0 : 0 < q :=
    zero_lt_one.trans hq1
  have hBpos : (0 : ℝ) < (B : ℝ) :=
    Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hnoise.batch_pos)
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.1
  let T₁ : Ω → E := fun ω ↦
    η • (traj.hBar (j + 1) ω - fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω))
  let T₂ : Ω → E := fun ω ↦ η • fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω) -
    (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))
  have hT1_fun : (fun ω ↦ ‖T₁ ω‖ ^ q) = fun ω ↦ η ^ q * ‖traj.hBar (j + 1) ω -
      fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω)‖ ^ q := by
    ext ω; rw [norm_smul, Real.norm_of_nonneg hη.le, Real.mul_rpow hη.le (norm_nonneg _)]
  have hPsi_fun : (fun ω ↦ ‖T₁ ω + T₂ ω‖ ^ q) = fun ω ↦ ‖η • traj.hBar (j + 1) ω -
      (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))‖ ^ q := by
    ext ω; dsimp [T₁, T₂]; rw [smul_sub, sub_add_sub_cancel]
  have hT1_int : Integrable (fun ω ↦ ‖T₁ ω‖ ^ q) P := hT1_fun ▸ hh_int.const_mul _
  have hT2_res := ransome_stein_residual_rpow_condExp_le hN_zero hN hρ hη hq1 hq2 traj hf j
  have hT2_mom : ∫ ω, ‖T₂ ω‖ ^ q ∂P ≤ 5 * η ^ q * (κ * ρ * L₀) ^ q := by
    rw [← integral_condExp (ℱ.le j)]
    exact (integral_mono_ae integrable_condExp (integrable_const _) hT2_res.2).trans_eq (by simp)
  have hPsi_int : Integrable (fun ω ↦ ‖T₁ ω + T₂ ω‖ ^ q) P :=
    hPsi_fun ▸ ransome_psi_rpow_integrable hN_zero hN hρ hη hq1 hq2 traj hf j hh_int
  have hcomb : ∫ ω, ‖T₁ ω + T₂ ω‖ ^ q ∂P ≤
      (2 : ℝ) ^ (q - 1) * (∫ ω, ‖T₁ ω‖ ^ q ∂P + ∫ ω, ‖T₂ ω‖ ^ q ∂P) := by
    have hm := integral_mono hPsi_int ((hT1_int.add hT2_res.1).const_mul ((2 : ℝ) ^ (q - 1)))
      fun ω ↦ (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hq0.le).trans
        (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hq1.le)
    simpa only [Pi.add_apply, integral_const_mul, integral_add hT1_int hT2_res.1] using hm
  let c0 : ℝ := (2 : ℝ) ^ (2 - q) / (B : ℝ) ^ (q - 1)
  have hc0_nn : 0 ≤ c0 := div_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hBpos.le _)
  have hhvp_uncond : ∫ ω, ‖traj.hBar (j + 1) ω -
        fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω)‖ ^ q ∂P ≤
      c0 * (σh ^ q + αh ^ q * ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ^ q ∂P) * ρ ^ q := by
    rw [← integral_condExp (postStepFiltration_le ℱ traj.s j (traj.s_adapted j))]
    have hae : P[fun ω ↦ ‖traj.hBar (j + 1) ω -
          fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω)‖ ^ q |
          postStepFiltration ℱ traj.s j] ≤ᵐ[P]
        fun ω ↦ c0 * (σh ^ q + αh ^ q * dualNorm N (gradient f (traj.x (j + 1) ω)) ^ q) *
          ρ ^ q := by
      filter_upwards [hnoise.hess_moment j] with ω hω
      have hNd := Real.rpow_le_rpow (apply_nonneg N _) (traj.lmo_spec j ω).1 hq0.le
      have hdn := dualNorm_nonneg (hN.bddAbove (gradient f (traj.x (j + 1) ω)))
      exact hω.trans (mul_le_mul_of_nonneg_left hNd (mul_nonneg hc0_nn
        (add_nonneg (Real.rpow_nonneg hnoise.σh_nonneg q)
          (mul_nonneg (Real.rpow_nonneg hnoise.αh_nonneg q) (Real.rpow_nonneg hdn q)))))
    rcases hg_q_int with hαh0 | hgq
    · have hae' : P[fun ω ↦ ‖traj.hBar (j + 1) ω -
          fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω)‖ ^ q |
          postStepFiltration ℱ traj.s j] ≤ᵐ[P] fun _ ↦ c0 * σh ^ q * ρ ^ q := by
        filter_upwards [hae] with ω hω; simpa [hαh0, Real.zero_rpow hq0.ne'] using hω
      simpa [hαh0, Real.zero_rpow hq0.ne'] using
        integral_mono_ae integrable_condExp (integrable_const _) hae'
    · have hV : Integrable (fun ω ↦
          c0 * (σh ^ q + αh ^ q * dualNorm N (gradient f (traj.x (j + 1) ω)) ^ q) * ρ ^ q) P :=
        (((integrable_const (σh ^ q)).add (hgq.const_mul _)).const_mul c0).mul_const (ρ ^ q)
      refine (integral_mono_ae integrable_condExp hV hae).trans_eq ?_
      rw [integral_mul_const, integral_const_mul, integral_add (integrable_const _)
        (hgq.const_mul _), integral_const, probReal_univ, one_smul, integral_const_mul]
  let Bq : ℝ := (B : ℝ) ^ ((q - 1) / q)
  have hBq_pos : 0 < Bq := Real.rpow_pos_of_pos hBpos _
  have hBq_pow : Bq ^ q = (B : ℝ) ^ (q - 1) := by
    dsimp [Bq]; rw [← Real.rpow_mul hBpos.le, div_mul_cancel₀ _ hq0.ne']
  have hGq_nn : 0 ≤ ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ^ q ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (dualNorm_nonneg (hN.bddAbove _)) q
  have hsig_nn : 0 ≤ effectiveHessSigmaSplit κ ρ σh L₀ q B := by
    rw [effectiveHessSigmaSplit_def]
    exact mul_nonneg hρ (add_nonneg (div_nonneg hnoise.σh_nonneg hBq_pos.le) (mul_nonneg hκ0 hf.1))
  have half_nn : 0 ≤ ρ * αh / Bq := div_nonneg (mul_nonneg hρ hnoise.αh_nonneg) hBq_pos.le
  have hbr_nn : 0 ≤ effectiveHessSigmaSplit κ ρ σh L₀ q B ^ q +
      (ρ * αh / Bq) ^ q * ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ^ q ∂P :=
    add_nonneg (Real.rpow_nonneg hsig_nn q) (mul_nonneg (Real.rpow_nonneg half_nn q) hGq_nn)
  have hT1_mom : ∫ ω, ‖T₁ ω‖ ^ q ∂P ≤ 5 * η ^ q * ((ρ * σh / Bq) ^ q +
      (ρ * αh / Bq) ^ q * ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ^ q ∂P) := by
    have h2q : (2 : ℝ) ^ (2 - q) ≤ 5 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 2 - q ≤ 1)).trans (by norm_num)
    have hrew1 : η ^ q * (c0 * (σh ^ q + αh ^ q *
          ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ^ q ∂P) * ρ ^ q) =
        (2 : ℝ) ^ (2 - q) * (η ^ q * ((ρ * σh / Bq) ^ q +
          (ρ * αh / Bq) ^ q * ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ^ q ∂P)) := by
      dsimp [c0]
      rw [Real.div_rpow (mul_nonneg hρ hnoise.σh_nonneg) hBq_pos.le,
        Real.div_rpow (mul_nonneg hρ hnoise.αh_nonneg) hBq_pos.le,
        Real.mul_rpow hρ hnoise.σh_nonneg, Real.mul_rpow hρ hnoise.αh_nonneg, hBq_pow]
      field_simp [hBpos.ne']
    have hm1 := (mul_le_mul_of_nonneg_left hhvp_uncond (Real.rpow_nonneg hη.le q)).trans_eq hrew1
    have hterm_nn : 0 ≤ η ^ q * ((ρ * σh / Bq) ^ q +
        (ρ * αh / Bq) ^ q * ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ^ q ∂P) :=
      mul_nonneg (Real.rpow_nonneg hη.le q)
        (add_nonneg (Real.rpow_nonneg (div_nonneg (mul_nonneg hρ hnoise.σh_nonneg) hBq_pos.le) q)
          (mul_nonneg (Real.rpow_nonneg half_nn q) hGq_nn))
    rw [hT1_fun, integral_const_mul]
    exact (hm1.trans (mul_le_mul_of_nonneg_right h2q hterm_nn)).trans_eq (by ring)
  have hsig_rpow : (ρ * σh / Bq) ^ q + (κ * ρ * L₀) ^ q ≤
      effectiveHessSigmaSplit κ ρ σh L₀ q B ^ q := by
    refine (rpow_add_rpow_le_add_rpow (div_nonneg (mul_nonneg hρ hnoise.σh_nonneg) hBq_pos.le)
      (mul_nonneg (mul_nonneg hκ0 hρ) hf.1) hq1.le).trans_eq ?_
    congr 1; dsimp [Bq]; rw [effectiveHessSigmaSplit_def]; ring
  have hconst : (2 : ℝ) ^ (q - 1) * 5 ≤ (2 : ℝ) ^ (2 - q) * correctionConst q 1 5 ^ q := by
    rw [correctionConst_def, max_eq_right (Real.rpow_le_rpow zero_le_one (by norm_num)
        (one_div_nonneg.2 hq0.le)),
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow zero_le_two (by positivity),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5),
      one_div_mul_cancel hq0.ne', Real.rpow_one, show (1 - 1 / q) * q = q - 1 by field_simp]
    have h4 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 - q) * (2 : ℝ) ^ q := by
      rw [← Real.rpow_add zero_lt_two, show (2 - q) + q = (2 : ℝ) by ring]; norm_num
    nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (2 : ℝ) ^ (q - 1) * 5)]
  rw [← hPsi_fun]
  have hstep1 : ∫ ω, ‖T₁ ω‖ ^ q ∂P + ∫ ω, ‖T₂ ω‖ ^ q ∂P ≤
      5 * (η ^ q * (effectiveHessSigmaSplit κ ρ σh L₀ q B ^ q +
        (ρ * αh / Bq) ^ q * ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ^ q ∂P)) := by
    linarith [hT1_mom, hT2_mom, mul_le_mul_of_nonneg_left (add_le_add_right hsig_rpow
      ((ρ * αh / Bq) ^ q * ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ^ q ∂P))
      (by positivity : 0 ≤ 5 * η ^ q)]
  calc ∫ ω, ‖T₁ ω + T₂ ω‖ ^ q ∂P
      ≤ (2 : ℝ) ^ (q - 1) * (∫ ω, ‖T₁ ω‖ ^ q ∂P + ∫ ω, ‖T₂ ω‖ ^ q ∂P) := hcomb
    _ ≤ (2 : ℝ) ^ (q - 1) * 5 * (η ^ q * (effectiveHessSigmaSplit κ ρ σh L₀ q B ^ q +
          (ρ * αh / Bq) ^ q * ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ^ q ∂P)) :=
        (mul_le_mul_of_nonneg_left hstep1 (by positivity)).trans_eq (by ring)
    _ ≤ (2 : ℝ) ^ (2 - q) * correctionConst q 1 5 ^ q * (η ^ q *
          (effectiveHessSigmaSplit κ ρ σh L₀ q B ^ q +
            (ρ * αh / Bq) ^ q * ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ^ q ∂P)) :=
        mul_le_mul_of_nonneg_right hconst (mul_nonneg (Real.rpow_nonneg hη.le q) hbr_nn)
    _ = _ := by dsimp [Bq]; ring

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- **Coarse `q`-th moment bound on RanSOM-E Hessian correction error**:
bounds `effectiveHessSigmaSplit` and `ρ * αh / B^((q-1)/q)` by `effectiveHessSigma` and
`effectiveHessAlpha κ ρ αh 0`. -/
theorem ransome_hessian_error_moment_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ ρ η β L₀ p q σg αg σh αh : ℝ} {B : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 ≤ ρ) (hη : 0 < η)
    (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β) {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x traj.d traj.gBar traj.hBar)
    (j : ℕ) (hh_int : Integrable (fun ω ↦
      ‖traj.hBar (j + 1) ω - fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω)‖ ^ q) P)
    (hg_q_int : αh = 0 ∨ Integrable (fun ω ↦ dualNorm N (gradient f (traj.x (j + 1) ω)) ^ q) P) :
    ∫ ω, ‖η • traj.hBar (j + 1) ω -
        (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))‖ ^ q ∂P ≤
      (2 : ℝ) ^ (2 - q) * (correctionConst q 1 5 ^ q * η ^ q *
        (effectiveHessSigma κ ρ σh L₀ ^ q +
          effectiveHessAlpha κ ρ αh 0 ^ q *
            ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ^ q ∂P)) := by
  have hq0 : 0 < q := zero_lt_one.trans hnoise.q_gt_one; have hκ0 : 0 ≤ κ := zero_le_one.trans hN.1
  have hBq : (1 : ℝ) ≤ (B : ℝ) ^ ((q - 1) / q) := Real.one_le_rpow
    (Nat.one_le_cast.2 hnoise.batch_pos) (div_nonneg (sub_nonneg.2 hnoise.q_gt_one.le) hq0.le)
  have hsig : effectiveHessSigmaSplit κ ρ σh L₀ q B ≤ effectiveHessSigma κ ρ σh L₀ := by
    rw [effectiveHessSigmaSplit_def, effectiveHessSigma_def]
    nlinarith [(div_le_self hnoise.σh_nonneg hBq).trans
      (le_mul_of_one_le_left hnoise.σh_nonneg hN.1)]
  have half : ρ * αh / (B : ℝ) ^ ((q - 1) / q) ≤ effectiveHessAlpha κ ρ αh 0 := by
    rw [effectiveHessAlpha_def, add_zero]
    exact (div_le_self (mul_nonneg hρ hnoise.αh_nonneg) hBq).trans
      (by nlinarith [hN.1, mul_nonneg hρ hnoise.αh_nonneg])
  have hsig_nn : 0 ≤ effectiveHessSigmaSplit κ ρ σh L₀ q B := by
    rw [effectiveHessSigmaSplit_def]; have := hnoise.σh_nonneg; have := hf.1; positivity
  have hCδ : 0 ≤ correctionConst q 1 5 := by rw [correctionConst_def]; positivity
  refine (ransome_hessian_error_moment_split_le hN_zero hN hρ hη traj hf hnoise j
    hh_int hg_q_int).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (Real.rpow_le_rpow hsig_nn hsig hq0.le)
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
          (div_nonneg (mul_nonneg hρ hnoise.αh_nonneg) (by positivity)) half hq0.le)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (dualNorm_nonneg (hN.bddAbove _)) q)))
      (mul_nonneg (Real.rpow_nonneg hCδ q) (Real.rpow_nonneg hη.le q)))
      (Real.rpow_nonneg zero_le_two _))

end RanSomeMartingaleAndHessian

section RanSomeIntegrability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Integrability of `ḡ_{j+1} - ∇f(x_{j+1})` from `p`-th moment integrability (`1 ≤ p`). -/
theorem ransome_grad_diff_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} {ρ β p : ℝ} {η : ℕ → ℝ} (hp1 : 1 ≤ p)
    (traj : RanSomeTrajectory P ℱ N ρ η β) {f : E → ℝ} (hf : ContDiff ℝ 2 f) {j : ℕ}
    (hg_int : Integrable (fun ω ↦ ‖traj.gBar (j + 1) ω - gradient f (traj.x (j + 1) ω)‖ ^ p) P) :
    Integrable (fun ω ↦ traj.gBar (j + 1) ω - gradient f (traj.x (j + 1) ω)) P :=
  integrable_of_norm_rpow hp1
    (((traj.gBar_adapted j).sub
      ((continuous_grad_two hf).comp_stronglyMeasurable (traj.x_adapted (j + 1)))).mono
      (ℱ.le (j + 1)))
    hg_int

/-- Integrability of `h̄_{j+1}` from `q`-th moment integrability (`1 ≤ q`) and global
Hessian bound. -/
theorem ransome_hBar_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ ρ β L₀ q : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ) (hq1 : 1 ≤ q)
    (traj : RanSomeTrajectory P ℱ N ρ η β) {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f) {j : ℕ}
    (hh_int : Integrable (fun ω ↦
      ‖traj.hBar (j + 1) ω - fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω)‖ ^ q) P) :
    Integrable (traj.hBar (j + 1)) P := by
  have hdiff : Integrable
      (fun ω ↦ traj.hBar (j + 1) ω - fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω)) P :=
    integrable_of_norm_rpow hq1
      (((traj.hBar_adapted j).sub (stronglyMeasurable_fderiv_grad_apply traj hf.2.1 j)).mono
        (ℱ.le (j + 1)))
      hh_int
  have hexact := ransome_hess_exact_integrable hN_zero hN traj hf j
  have hadd_eq :
      (fun ω ↦ traj.hBar (j + 1) ω - fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω)) +
        (fun ω ↦ fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω)) =
      traj.hBar (j + 1) := by
    ext ω; simp only [Pi.add_apply, sub_add_cancel]
  exact hadd_eq ▸ hdiff.add hexact

private lemma ransome_dualNorm_grad_step_le {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0) {κ ρ β L₀ : ℝ} {η : ℕ → ℝ}
    (hN : HasNormCompatibility N κ) (traj : RanSomeTrajectory P ℱ N ρ η β)
    {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f) (k : ℕ) (ω : Ω) :
    dualNorm N (gradient f (traj.x (k + 1) ω)) ≤
      dualNorm N (gradient f (traj.x k ω)) + κ ^ 2 * ρ * L₀ * |traj.s k ω| := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.1
  have h1 := sub_dualNorm_le (hN.bddAbove (gradient f (traj.x k ω)))
    (hN.bddAbove (gradient f (traj.x (k + 1) ω) - gradient f (traj.x k ω)))
  have h2 := hN.dualNorm_le (gradient f (traj.x (k + 1) ω) - gradient f (traj.x k ω))
  have h3 := hf.grad_sub_norm_le hN_zero hN (traj.x k ω) (traj.x (k + 1) ω)
  rw [show traj.x (k + 1) ω - traj.x k ω = traj.s k ω • traj.d k ω by
    rw [traj.x_step k ω, add_sub_cancel_left], map_smul_eq_mul, Real.norm_eq_abs] at h3
  have h4 : κ * ‖gradient f (traj.x (k + 1) ω) - gradient f (traj.x k ω)‖ ≤
      κ ^ 2 * ρ * L₀ * |traj.s k ω| :=
    ((mul_le_mul_of_nonneg_left h3 hκ0).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (traj.lmo_spec k ω).1 (abs_nonneg _))
        (mul_nonneg (sq_nonneg κ) hf.1)).trans_eq (by ring))
  linarith

/-- Inductive `L^r` (`1 ≤ r ≤ 2`) integrability of the dual gradient norm along a
`RanSomeTrajectory` under `HasGlobalHessianBound` and `r`-th moment integrability at `t = 0`. -/
theorem ransome_trajectory_grad_rpow_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ ρ η β L₀ r : ℝ} (hN : HasNormCompatibility N κ) (hρ : 0 ≤ ρ) (hη : 0 < η)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β)
    {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f)
    (hg0 : Integrable (fun ω ↦ dualNorm N (gradient f (traj.x 0 ω)) ^ r) P) :
    ∀ t : ℕ, Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω)) ^ r) P := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  intro t; induction t with
  | zero => exact hg0
  | succ k ih =>
    have hs2_int : Integrable (fun ω ↦ traj.s k ω ^ 2) P :=
      (traj.step_law k).integrable_comp (TauCeti.Probability.integrable_pow_expMeasure
        (one_div_pos.2 hη) 2)
    have hs_r_int : Integrable (fun ω ↦ |traj.s k ω| ^ r) P := by
      refine ((integrable_const (1 : ℝ)).add hs2_int).mono'
        ((Real.continuous_rpow_const hr0.le).comp_stronglyMeasurable
          ((traj.s_adapted k).mono (ℱ.le (k +
            1)) le_rfl).stronglyMeasurable.norm).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      simp only [Pi.add_apply, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
      by_cases h1 : |traj.s k ω| ≤ 1
      · linarith [Real.rpow_le_one (abs_nonneg (traj.s k ω)) h1 hr0.le, sq_nonneg (traj.s k ω)]
      · push Not at h1; have := Real.rpow_le_rpow_of_exponent_le h1.le hr2
        rw [Real.rpow_two, sq_abs] at this; linarith
    have hsm : StronglyMeasurable (fun ω ↦ dualNorm N (gradient f (traj.x (k + 1) ω)) ^ r) :=
      (Real.continuous_rpow_const hr0.le).comp_stronglyMeasurable
        (((continuous_dualNorm hN).comp (continuous_grad_two hf.2.1)).comp_stronglyMeasurable
          ((traj.x_adapted (k + 1)).mono (ℱ.le (k + 1))))
    let C : ℝ := κ ^ 2 * ρ * L₀
    have hC : 0 ≤ C := mul_nonneg (mul_nonneg (sq_nonneg κ) hρ) hf.1
    refine ((ih.add (hs_r_int.const_mul (C ^ r))).const_mul ((2 : ℝ) ^ (r - 1))).mono'
      hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hdn0 := dualNorm_nonneg (hN.bddAbove (gradient f (traj.x k ω)))
    have hdn1 := dualNorm_nonneg (hN.bddAbove (gradient f (traj.x (k + 1) ω)))
    simp only [Pi.add_apply, Real.norm_of_nonneg (Real.rpow_nonneg hdn1 r)]
    calc dualNorm N (gradient f (traj.x (k + 1) ω)) ^ r
        ≤ (dualNorm N (gradient f (traj.x k ω)) + C * |traj.s k ω|) ^ r :=
          Real.rpow_le_rpow hdn1 (ransome_dualNorm_grad_step_le hN_zero hN traj hf k ω) hr0.le
      _ ≤ (2 : ℝ) ^ (r - 1) *
            (dualNorm N (gradient f (traj.x k ω)) ^ r + (C * |traj.s k ω|) ^ r) :=
          add_rpow_le_two_rpow_mul hdn0 (mul_nonneg hC (abs_nonneg _)) hr1
      _ = (2 : ℝ) ^ (r - 1) *
            (dualNorm N (gradient f (traj.x k ω)) ^ r + C ^ r * |traj.s k ω| ^ r) := by
          rw [Real.mul_rpow hC (abs_nonneg _)]

/-- **Inductive Trajectory Integrability for RanSOM-E**:
from initial integrability of `f(x_0)`, `‖m_0‖`, and `‖∇f(x_0)‖_*` plus oracle `(p, q)`-moment
integrability, proves for all `t` that `f(x_t)`, `‖∇f(x_t)‖_*`, `⟪∇f(x_t), d_t⟫`, `‖m_t - ∇f(x_t)‖`,
and `‖Ψ_{t+1}‖^q` are `P`-integrable. -/
theorem ransome_trajectory_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ ρ η β L₀ p q : ℝ} (hN : HasNormCompatibility N κ) (hρ : 0 ≤ ρ) (hη : 0 < η)
    (hp1 : 1 < p) (hq1 : 1 < q) (hq2 : q ≤ 2)
    (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β) {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f)
    (hf0_int : Integrable (fun ω ↦ f (traj.x 0 ω)) P)
    (hm0_int : Integrable (fun ω ↦ ‖traj.m 0 ω‖) P)
    (hg0_int : Integrable (fun ω ↦ dualNorm N (gradient f (traj.x 0 ω))) P)
    (hg_int : ∀ t, Integrable (fun ω ↦
      ‖traj.gBar (t + 1) ω - gradient f (traj.x (t + 1) ω)‖ ^ p) P)
    (hh_int : ∀ t, Integrable (fun ω ↦
      ‖traj.hBar (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)‖ ^ q) P) :
    ∀ t : ℕ,
      Integrable (fun ω ↦ f (traj.x t ω)) P ∧
      Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω))) P ∧
      Integrable (fun ω ↦ inner ℝ (gradient f (traj.x t ω)) (traj.d t ω)) P ∧
      Integrable (fun ω ↦ ‖traj.m t ω - gradient f (traj.x t ω)‖) P ∧
      Integrable (fun ω ↦ ‖η • traj.hBar (t + 1) ω -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))‖ ^ q) P := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.1
  have hgrad_all : ∀ t, Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω))) P := fun t ↦ by
    simpa only [Real.rpow_one] using ransome_trajectory_grad_rpow_integrable hN_zero hN hρ hη le_rfl
      one_le_two traj hf (by simpa only [Real.rpow_one] using hg0_int) t
  have hinner_all : ∀ t, Integrable (fun ω ↦ inner ℝ (gradient f (traj.x t ω)) (traj.d t ω)) P :=
    fun t ↦ ((hgrad_all t).const_mul ρ).mono'
      ((((continuous_grad_two hf.2.1).comp continuous_fst).inner
        continuous_snd).comp_stronglyMeasurable
        (((traj.x_adapted t).prodMk (traj.d_adapted t)).mono (ℱ.le t))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact ((abs_inner_le_dualNorm_mul hN_zero (hN.bddAbove _)).trans
          (mul_le_mul_of_nonneg_left (traj.lmo_spec t ω).1
            (dualNorm_nonneg (hN.bddAbove _)))).trans_eq (mul_comm _ _))
  have hquad := hf.hasStepQuadraticBound hN_zero hN
  have hf_all : ∀ t, Integrable (fun ω ↦ f (traj.x t ω)) P := by
    intro t; induction t with
    | zero => exact hf0_int
    | succ k ih =>
      have hs_int : Integrable (traj.s k) P :=
        (traj.step_law k).integrable_comp (f := fun x : ℝ ↦ x)
          (by simpa only [pow_one] using
            TauCeti.Probability.integrable_pow_expMeasure (one_div_pos.2 hη) 1)
      have hs2_int : Integrable (fun ω ↦ traj.s k ω ^ 2) P := (traj.step_law k).integrable_comp
        (TauCeti.Probability.integrable_pow_expMeasure (one_div_pos.2 hη) 2)
      have hgn_meas : Measurable[ℱ k] (fun ω ↦ dualNorm N (gradient f (traj.x k ω))) :=
        (((continuous_dualNorm hN).comp (continuous_grad_two hf.2.1)).comp_stronglyMeasurable
          (traj.x_adapted k)).measurable
      have hprod_int := ((traj.step_indepFun_of_measurable hgn_meas).comp continuous_abs.measurable
        measurable_id).integrable_mul hs_int.norm (hgrad_all k)
      have hsm : StronglyMeasurable (fun ω ↦ f (traj.x (k + 1) ω) - f (traj.x k ω)) :=
        (hf.2.1.continuous.comp_stronglyMeasurable ((traj.x_adapted (k + 1)).mono
          (ℱ.le (k + 1)))).sub (hf.2.1.continuous.comp_stronglyMeasurable
          ((traj.x_adapted k).mono (ℱ.le k)))
      have hdiff_int : Integrable (fun ω ↦ f (traj.x (k + 1) ω) - f (traj.x k ω)) P := by
        refine ((hprod_int.const_mul ρ).add
          (hs2_int.const_mul (κ ^ 2 * ρ ^ 2 * L₀ + L₀ * ρ ^ 2 / 2))).mono'
          hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
        have h1 := hquad.2.2 (traj.x k ω) (traj.x (k + 1) ω)
        have h2 := hquad.2.2 (traj.x (k + 1) ω) (traj.x k ω)
        have hdx : traj.x (k + 1) ω - traj.x k ω = traj.s k ω • traj.d k ω := by
          rw [traj.x_step k ω, add_sub_cancel_left]
        have hdx' : traj.x k ω - traj.x (k + 1) ω = -(traj.s k ω • traj.d k ω) := by
          rw [← neg_sub, hdx]
        have hNd := (traj.lmo_spec k ω).1
        have hNd2 : N (traj.s k ω • traj.d k ω) ^ 2 ≤ ρ ^ 2 * traj.s k ω ^ 2 := by
          rw [map_smul_eq_mul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (apply_nonneg N _) hNd 2) (sq_nonneg _)
        have hin1 : |inner ℝ (gradient f (traj.x k ω)) (traj.s k ω • traj.d k ω)| ≤
            ρ * (|traj.s k ω| * dualNorm N (gradient f (traj.x k ω))) := by
          rw [inner_smul_right, abs_mul]
          exact (mul_le_mul_of_nonneg_left ((abs_inner_le_dualNorm_mul hN_zero
            (hN.bddAbove _)).trans (mul_le_mul_of_nonneg_left hNd
              (dualNorm_nonneg (hN.bddAbove _)))) (abs_nonneg _)).trans_eq (by ring)
        have hdn_step := ransome_dualNorm_grad_step_le hN_zero hN traj hf k ω
        have hin2 : |inner ℝ (gradient f (traj.x (k + 1) ω)) (-(traj.s k ω • traj.d k ω))| ≤
            ρ * (|traj.s k ω| * dualNorm N (gradient f (traj.x k ω))) +
              κ ^ 2 * ρ ^ 2 * L₀ * traj.s k ω ^ 2 := by
          rw [inner_neg_right, abs_neg, inner_smul_right, abs_mul]
          have := hf.1
          refine (mul_le_mul_of_nonneg_left ((abs_inner_le_dualNorm_mul hN_zero
            (hN.bddAbove _)).trans (mul_le_mul hdn_step hNd (apply_nonneg N _) (add_nonneg
            (dualNorm_nonneg (hN.bddAbove _)) (by positivity)))) (abs_nonneg _)).trans_eq ?_
          rw [← sq_abs (traj.s k ω)]; ring
        rw [hdx, zero_mul, add_zero] at h1; rw [hdx', map_neg_eq_map, zero_mul, add_zero] at h2
        have hqbd : L₀ / 2 * N (traj.s k ω • traj.d k ω) ^ 2 ≤
          (L₀ * ρ ^ 2 / 2) * traj.s k ω ^ 2 := by
          nlinarith [hf.1]
        have hk2 : 0 ≤ κ ^ 2 * ρ ^ 2 * L₀ * traj.s k ω ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg κ) (sq_nonneg ρ)) hf.1) (sq_nonneg _)
        have := abs_le.1 hin1; have := abs_le.1 hin2
        rw [Real.norm_eq_abs, abs_le]
        simp only [Pi.add_apply, Pi.mul_apply, Function.comp_def, id_eq]
        constructor <;> linarith
      have hadd_eq : (fun ω ↦ f (traj.x (k + 1) ω) - f (traj.x k ω)) + (fun ω ↦ f (traj.x k ω)) =
          fun ω ↦ f (traj.x (k + 1) ω) := by ext ω; simp only [Pi.add_apply, sub_add_cancel]
      exact hadd_eq ▸ hdiff_int.add ih
  have hpsi_all : ∀ t, Integrable (fun ω ↦ ‖η • traj.hBar (t + 1) ω -
      (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))‖ ^ q) P :=
    fun t ↦ ransome_psi_rpow_integrable hN_zero hN hρ hη hq1 hq2 traj hf t (hh_int t)
  have he_all : ∀ t, Integrable (fun ω ↦ ‖traj.m t ω - gradient f (traj.x t ω)‖) P := by
    intro t; induction t with
    | zero =>
      have hsm := (((traj.m_adapted 0).mono (ℱ.le 0)).sub
        ((continuous_grad_two hf.2.1).comp_stronglyMeasurable
          ((traj.x_adapted 0).mono (ℱ.le 0)))).norm
      refine (hm0_int.add ((hgrad_all 0).const_mul κ)).norm.mono' hsm.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      simp only [norm_norm, Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _)
        (mul_nonneg hκ0 (dualNorm_nonneg (hN.bddAbove _))))]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (hN.norm_le_mul_dualNorm _))
    | succ k ih =>
      have hξ_int := ransome_grad_diff_integrable hp1.le traj hf.2.1 (hg_int k)
      have hΨ_int : Integrable (fun ω ↦ η • traj.hBar (k + 1) ω -
          (gradient f (traj.x (k + 1) ω) - gradient f (traj.x k ω))) P :=
        integrable_of_norm_rpow hq1.le ((((traj.hBar_adapted k).const_smul η).sub
          (((continuous_grad_two hf.2.1).comp_stronglyMeasurable (traj.x_adapted (k + 1))).sub
            ((continuous_grad_two hf.2.1).comp_stronglyMeasurable
              ((traj.x_adapted k).mono (ℱ.mono (Nat.le_succ k)))))).mono (ℱ.le (k + 1)))
          (hpsi_all k)
      have hsm := (((traj.m_adapted (k + 1)).mono (ℱ.le (k + 1))).sub
        ((continuous_grad_two hf.2.1).comp_stronglyMeasurable
          ((traj.x_adapted (k + 1)).mono (ℱ.le (k + 1))))).norm
      refine (((ih.const_mul |1 - β|).add (hξ_int.norm.const_mul |β|)).add
          (hΨ_int.norm.const_mul |1 - β|)).mono' hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      have hrec := error_recursion_step β (traj.m k ω) (traj.m (k + 1) ω) (traj.gBar (k + 1) ω)
        (η • traj.hBar (k + 1) ω) (gradient f (traj.x k ω)) (gradient f (traj.x (k + 1) ω))
      rw [sub_eq_zero.2 (traj.m_step k ω), add_zero] at hrec
      rw [Real.norm_of_nonneg (norm_nonneg _), hrec]; simp only [Pi.add_apply]
      calc _ ≤ (‖(1 - β) • (traj.m k ω - gradient f (traj.x k ω))‖ +
              ‖β • (traj.gBar (k + 1) ω - gradient f (traj.x (k + 1) ω))‖) +
            ‖(1 - β) • (η • traj.hBar (k + 1) ω -
              (gradient f (traj.x (k + 1) ω) - gradient f (traj.x k ω)))‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = _ := by simp only [norm_smul, Real.norm_eq_abs]
  exact fun t ↦ ⟨hf_all t, hgrad_all t, hinner_all t, he_all t, hpsi_all t⟩

/-- Convenience wrapper deriving all trajectory integrability conclusions from
`RanSomeOracleIntegrable`. -/
theorem RanSomeOracleIntegrable.trajectory_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ ρ η β L₀ p q : ℝ} (hN : HasNormCompatibility N κ) (hρ : 0 ≤ ρ) (hη : 0 < η)
    (hp1 : 1 < p) (hq1 : 1 < q) (hq2 : q ≤ 2)
    {traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β} {f : E → ℝ}
    (hf : HasGlobalHessianBound N L₀ f)
    (hint : RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q) :
    ∀ t : ℕ,
      Integrable (fun ω ↦ f (traj.x t ω)) P ∧
      Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω))) P ∧
      Integrable (fun ω ↦ inner ℝ (gradient f (traj.x t ω)) (traj.d t ω)) P ∧
      Integrable (fun ω ↦ ‖traj.m t ω - gradient f (traj.x t ω)‖) P ∧
      Integrable (fun ω ↦ ‖η • traj.hBar (t + 1) ω -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))‖ ^ q) P :=
  ransome_trajectory_integrable hN_zero hN hρ hη hp1 hq1 hq2 traj hf
    hint.f0_int hint.m0_int hint.grad0_int hint.gBar_int hint.hBar_int

end RanSomeIntegrability

section RanSomeTrajectoryErrorBound

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private lemma two_sqrt_two_mul_rpow_le_six {r : ℝ} (hr1 : 1 ≤ r) :
    2 * Real.sqrt 2 * (2 : ℝ) ^ ((2 - r) / r) ≤ 6 := by
  have h2r : (2 : ℝ) ^ ((2 - r) / r) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two
      ((div_le_one (zero_lt_one.trans_le hr1)).2 (by linarith))
  have hsq : 4 * Real.sqrt 2 ≤ 6 := by
    by_contra h; push Not at h; nlinarith [Real.sq_sqrt zero_le_two]
  linarith [mul_le_mul_of_nonneg_left h2r (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)]

private lemma rpow_mul_five_le_correctionConst {q : ℝ} (hq1 : 1 ≤ q) :
    (2 : ℝ) ^ ((2 - q) / q) * (5 : ℝ) ^ (1 / q) ≤ correctionConst q 1 5 ∧
      1 ≤ correctionConst q 1 5 := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have h2_le : (2 : ℝ) ^ ((2 - q) / q) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two
      ((div_le_one hq0).2 (by linarith))
  have h2_ge := Real.one_le_rpow one_le_two (sub_nonneg.2 ((div_le_one hq0).2 hq1))
  have h5_ge := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 5) (one_div_nonneg.2 hq0.le)
  rw [correctionConst_def,
    max_eq_right (Real.rpow_le_rpow zero_le_one (by norm_num) (one_div_nonneg.2 hq0.le))]
  exact ⟨mul_le_mul_of_nonneg_right (by nlinarith) (by positivity), by nlinarith⟩

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma vectorMoment_affine_peeling_le {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ mΩ} {r σ α : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hσ : 0 ≤ σ) (hα : 0 ≤ α) {B T : ℕ} (hB : 1 ≤ B) {c : ℕ → ℝ} (hc : ∀ j < T, 0 ≤ c j)
    {ξ : ℕ → Ω → E} (hξ_sm : ∀ j < T, StronglyMeasurable[𝒢 (j + 1)] (ξ j))
    (hξ_int1 : ∀ j < T, Integrable (ξ j) P)
    (hξ_int_r : ∀ j < T, Integrable (fun ω ↦ ‖ξ j ω‖ ^ r) P)
    (hξ_ce : ∀ j < T, P[ξ j | 𝒢 j] =ᵐ[P] 0)
    {g : ℕ → Ω → ℝ} (hg_nn : ∀ j < T, ∀ ω, 0 ≤ g j ω) (hg_int : ∀ j < T, Integrable (g j) P)
    (hcond : ∀ j < T, P[(fun ω ↦ ‖ξ j ω‖ ^ r) | 𝒢 j] ≤ᵐ[P]
      fun ω ↦ (2 : ℝ) ^ (2 - r) / (B : ℝ) ^ (r - 1) * (σ ^ r + α ^ r * g j ω ^ r)) :
    ∫ ω, ‖∑ j ∈ Finset.range T, c j • ξ j ω‖ ∂P ≤
      6 / (B : ℝ) ^ ((r - 1) / r) * σ * (∑ j ∈ Finset.range T, c j ^ r) ^ (1 / r) +
        6 / (B : ℝ) ^ ((r - 1) / r) * α * ∑ j ∈ Finset.range T, c j * ∫ ω, g j ω ∂P := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  have hvm := MeasureTheory.integral_norm_sum_range_rpow_le_of_condExp_eq_zero (ℱ := 𝒢)
    (d := fun j ω ↦ c j • ξ j ω) (fun j hj ↦ (hξ_sm j hj).const_smul (c j))
    (fun j hj ↦ (hξ_int1 j hj).smul (c j)) (fun j hj ↦ by
      filter_upwards [MeasureTheory.condExp_smul (c j) (ξ j) (𝒢 j), hξ_ce j hj] with ω h1 h2
      have h1' : P[fun ω' ↦ c j • ξ j ω' | 𝒢 j] ω = c j • P[ξ j | 𝒢 j] ω := h1
      simp only [Pi.zero_apply] at h2 ⊢; rw [h1', h2, smul_zero]) hr1.le hr2
  simp_rw [show ∀ ω, (∑ j ∈ Finset.range T, ‖c j • ξ j ω‖ ^ r) ^ (1 / r) =
      (∑ j ∈ Finset.range T, c j ^ r * ‖ξ j ω‖ ^ r) ^ (1 / r) from fun ω ↦ by
    congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
      have hcj := hc j (Finset.mem_range.1 hj)
      rw [norm_smul, Real.norm_of_nonneg hcj, Real.mul_rpow hcj (norm_nonneg _)]] at hvm
  let fac : ℝ := (2 : ℝ) ^ ((2 - r) / r) / (B : ℝ) ^ ((r - 1) / r)
  have hfac_nn : 0 ≤ fac := by dsimp [fac]; positivity
  have hfac_pow : fac ^ r = (2 : ℝ) ^ (2 - r) / (B : ℝ) ^ (r - 1) := by
    dsimp [fac]; rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
      div_mul_cancel₀ _ hr0.ne', ← Real.rpow_mul hBpos.le, div_mul_cancel₀ _ hr0.ne']
  have hpeel := affine_noise_peeling hr1 (mul_nonneg hfac_nn hσ) (mul_nonneg hfac_nn hα) hc
    hξ_sm hξ_int_r hg_nn hg_int fun j hj ↦ (hcond j hj).trans_eq (ae_of_all _ fun ω ↦ by
      rw [Real.mul_rpow hfac_nn hσ, Real.mul_rpow hfac_nn hα, hfac_pow]; ring)
  have h6 := two_sqrt_two_mul_rpow_le_six hr1.le
  have hsum_c_nn : 0 ≤ (∑ j ∈ Finset.range T, c j ^ r) ^ (1 / r) := Real.rpow_nonneg
    (Finset.sum_nonneg fun j hj ↦ Real.rpow_nonneg (hc j (Finset.mem_range.1 hj)) r) _
  have hsum_g_nn : 0 ≤ ∑ j ∈ Finset.range T, c j * ∫ ω, g j ω ∂P := Finset.sum_nonneg fun j hj ↦
    mul_nonneg (hc j (Finset.mem_range.1 hj)) (integral_nonneg (hg_nn j (Finset.mem_range.1 hj)))
  have hterm1 : 2 * Real.sqrt 2 * (fac * σ * (∑ j ∈ Finset.range T, c j ^ r) ^ (1 / r)) ≤
      6 / (B : ℝ) ^ ((r - 1) / r) * σ * (∑ j ∈ Finset.range T, c j ^ r) ^ (1 / r) :=
    calc 2 * Real.sqrt 2 * (fac * σ * (∑ j ∈ Finset.range T, c j ^ r) ^ (1 / r))
        = (2 * Real.sqrt 2 * (2 : ℝ) ^ ((2 - r) / r)) *
            (σ * (∑ j ∈ Finset.range T, c j ^ r) ^ (1 / r) / (B : ℝ) ^ ((r - 1) / r)) := by
          dsimp [fac]; ring
      _ ≤ 6 * (σ * (∑ j ∈ Finset.range T, c j ^ r) ^ (1 / r) / (B : ℝ) ^ ((r - 1) / r)) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = _ := by ring
  have hterm2 : 2 * Real.sqrt 2 * (fac * α * ∑ j ∈ Finset.range T, c j * ∫ ω, g j ω ∂P) ≤
      6 / (B : ℝ) ^ ((r - 1) / r) * α * ∑ j ∈ Finset.range T, c j * ∫ ω, g j ω ∂P :=
    calc 2 * Real.sqrt 2 * (fac * α * ∑ j ∈ Finset.range T, c j * ∫ ω, g j ω ∂P)
        = (2 * Real.sqrt 2 * (2 : ℝ) ^ ((2 - r) / r)) *
            (α * (∑ j ∈ Finset.range T, c j * ∫ ω, g j ω ∂P) / (B : ℝ) ^ ((r - 1) / r)) := by
          dsimp [fac]; ring
      _ ≤ 6 * (α * (∑ j ∈ Finset.range T, c j * ∫ ω, g j ω ∂P) / (B : ℝ) ^ ((r - 1) / r)) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = _ := by ring
  linarith [hvm.trans (mul_le_mul_of_nonneg_left hpeel (by positivity)), hterm1, hterm2]

private lemma geom_rpow_sum_le {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hr1 : 1 ≤ r)
    {s : ℝ} (hs : 0 ≤ s) (t : ℕ) :
    ∑ j ∈ Finset.range (t + 1), (s * (1 - β) ^ (t - j)) ^ r ≤ s ^ r * (1 / β) := by
  have hgeom := (geom_sum_rpow_le_inv_beta hβ0 hβ1 hr1 (t + 1)).1
  simp only [Nat.add_sub_cancel] at hgeom
  calc ∑ j ∈ Finset.range (t + 1), (s * (1 - β) ^ (t - j)) ^ r
      = s ^ r * ∑ j ∈ Finset.range (t + 1), ((1 - β) ^ (t - j)) ^ r := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦
          Real.mul_rpow hs (pow_nonneg (sub_nonneg.2 hβ1) _)
    _ ≤ s ^ r * (1 / β) := mul_le_mul_of_nonneg_left hgeom (by positivity)

private lemma geom_succ_rpow_sum_le {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hr1 : 1 ≤ r)
    {s : ℝ} (hs : 0 ≤ s) (t : ℕ) :
    ∑ j ∈ Finset.range (t + 1), ((1 - β) ^ (t + 1 - j) * s) ^ r ≤
      ((1 - β) * s) ^ r * (1 / β) := by
  refine le_of_eq_of_le (Finset.sum_congr rfl fun j hj ↦ ?_)
    (geom_rpow_sum_le hβ0 hβ1 hr1 (mul_nonneg (sub_nonneg.2 hβ1) hs) t)
  have hj1 := Finset.mem_range.1 hj
  rw [show t + 1 - j = (t - j) + 1 by omega, pow_succ']; congr 1; ring

private lemma rpow_inv_beta_root_le {β r s : ℝ} (hβ0 : 0 < β) (hr0 : 0 < r) (hs : 0 ≤ s)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ s ^ r * (1 / β)) :
    x ^ (1 / r) ≤ s * β ^ (-(1 / r)) := by
  refine (Real.rpow_le_rpow hx0 hx (one_div_nonneg.2 hr0.le)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hs r) (one_div_nonneg.2 hβ0.le), ← Real.rpow_mul hs,
    mul_one_div_cancel hr0.ne', Real.rpow_one, one_div, Real.inv_rpow hβ0.le,
    ← Real.rpow_neg hβ0.le, one_div]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma ransome_grad_sum_norm_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} {κ ρ η β p q σg αg σh αh : ℝ} {B : ℕ}
    (hN : HasNormCompatibility N κ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hB : 1 ≤ B)
    (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x traj.d traj.gBar traj.hBar)
    (hg_int : ∀ j, Integrable (fun ω ↦ ‖traj.gBar (j + 1) ω - gradient f (traj.x (j + 1) ω)‖ ^ p) P)
    (hg_norm_int : ∀ j, Integrable (fun ω ↦ dualNorm N (gradient f (traj.x (j + 1) ω))) P)
    (t : ℕ) :
    ∫ ω, ‖∑ j ∈ Finset.range (t + 1), (β * (1 - β) ^ (t - j)) •
        (traj.gBar (j + 1) ω - gradient f (traj.x (j + 1) ω))‖ ∂P ≤
      6 * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σg +
        6 * β * αg / (B : ℝ) ^ ((p - 1) / p) *
          ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) *
            ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ∂P := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h1β0 : 0 ≤ 1 - β := sub_nonneg.2 hβ1
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  let c : ℕ → ℝ := fun j ↦ β * (1 - β) ^ (t - j)
  have hc_nn : ∀ j < t + 1, 0 ≤ c j := fun j _ ↦ mul_nonneg hβ0.le (pow_nonneg h1β0 _)
  have hvp := vectorMoment_affine_peeling_le (𝒢 := postStepFiltrationSeq ℱ traj.s traj.s_adapted)
    (ξ := fun j ω ↦ traj.gBar (j + 1) ω - gradient f (traj.x (j + 1) ω))
    hp1 hp2 hnoise.σg_nonneg hnoise.αg_nonneg hB hc_nn
    (fun j _ ↦ ((traj.gBar_adapted j).sub
      ((continuous_grad_two hf).comp_stronglyMeasurable (traj.x_adapted (j + 1)))).mono
      (le_postStepFiltration ℱ traj.s (j + 1)))
    (fun j _ ↦ ransome_grad_diff_integrable hp1.le traj hf (hg_int j))
    (fun j _ ↦ hg_int j) (fun j _ ↦ hnoise.grad_unbiased j)
    (fun j _ _ ↦ dualNorm_nonneg (hN.bddAbove _)) (fun j _ ↦ hg_norm_int j)
    (fun j _ ↦ hnoise.grad_moment j)
  have hsum_c : (∑ j ∈ Finset.range (t + 1), c j ^ p) ^ (1 / p) ≤ β ^ (1 - 1 / p) :=
    (rpow_inv_beta_root_le hβ0 hp0 hβ0.le
      (Finset.sum_nonneg fun j hj ↦ Real.rpow_nonneg (hc_nn j (Finset.mem_range.1 hj)) p)
      (geom_rpow_sum_le hβ0 hβ1 hp1.le hβ0.le t)).trans_eq
      (by rw [show (1 : ℝ) - 1 / p = 1 + -(1 / p) by ring, Real.rpow_add hβ0, Real.rpow_one])
  have h1 : 6 / (B : ℝ) ^ ((p - 1) / p) * σg * (∑ j ∈ Finset.range (t + 1), c j ^ p) ^ (1 / p) ≤
      6 * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σg :=
    (mul_le_mul_of_nonneg_left hsum_c (by have := hnoise.σg_nonneg; positivity)).trans_eq (by ring)
  have h2 : 6 / (B : ℝ) ^ ((p - 1) / p) * αg * ∑ j ∈ Finset.range (t + 1), c j *
        ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ∂P =
      6 * β * αg / (B : ℝ) ^ ((p - 1) / p) * ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) *
        ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ∂P := by
    dsimp [c]; rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith [hvp, h1, h2]

private lemma ransome_hess_corr_sum_norm_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ ρ η β M_H p q σg αg σh αh : ℝ} {B : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 ≤ ρ) (hη : 0 < η) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hq1 : 1 < q) (hq2 : q ≤ 2) (hB : 1 ≤ B)
    (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β)
    {f : E → ℝ} (hf_hess : HasGlobalHessianBound N M_H f)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x traj.d traj.gBar traj.hBar)
    (hh_int : ∀ j, Integrable (fun ω ↦
      ‖traj.hBar (j + 1) ω - fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω)‖ ^ q) P)
    (hg_norm_int : ∀ j, Integrable (fun ω ↦ dualNorm N (gradient f (traj.x (j + 1) ω))) P)
    (t : ℕ) :
    ∫ ω, ‖∑ j ∈ Finset.range (t + 1), ((1 - β) ^ (t + 1 - j)) •
        (η • traj.hBar (j + 1) ω -
          (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω)))‖ ∂P ≤
      6 * (1 - β) * η * β ^ (-(1 / q)) * correctionConst q 1 5 *
          effectiveHessSigmaSplit κ ρ σh M_H q B +
        6 * (1 - β) * η * correctionConst q 1 5 * (ρ * αh / (B : ℝ) ^ ((q - 1) / q)) *
          ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) *
            ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ∂P := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.1; have hMH : 0 ≤ M_H := hf_hess.1
  have h1β0 : 0 ≤ 1 - β := sub_nonneg.2 hβ1
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  let C_δ : ℝ := correctionConst q 1 5
  obtain ⟨hCδ_ge, hCδ_one⟩ := rpow_mul_five_le_correctionConst hq1.le
  let ξ_h : ℕ → Ω → E := fun j ω ↦
    traj.hBar (j + 1) ω - fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω)
  let T₂ : ℕ → Ω → E := fun j ω ↦
    η • fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω) -
      (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))
  let c : ℕ → ℝ := fun j ↦ (1 - β) ^ (t + 1 - j) * η
  let c₂ : ℕ → ℝ := fun j ↦ (1 - β) ^ (t + 1 - j)
  have hc_nn : ∀ j < t + 1, 0 ≤ c j := fun j _ ↦ mul_nonneg (pow_nonneg h1β0 _) hη.le
  have hc2_nn : ∀ j < t + 1, 0 ≤ c₂ j := fun j _ ↦ pow_nonneg h1β0 _
  have hξ_int1 : ∀ j, Integrable (ξ_h j) P := fun j ↦ integrable_of_norm_rpow hq1.le
    (((traj.hBar_adapted j).sub (stronglyMeasurable_fderiv_grad_apply traj hf_hess.2.1 j)).mono
      (ℱ.le (j + 1))) (hh_int j)
  have hT2_int1 : ∀ j, Integrable (T₂ j) P :=
    fun j ↦ ransome_stein_residual_integrable hN_zero hN hη traj hf_hess j
  have hsum_split : ∀ ω, ∑ j ∈ Finset.range (t + 1), ((1 - β) ^ (t + 1 - j)) •
        (η • traj.hBar (j + 1) ω - (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))) =
      (∑ j ∈ Finset.range (t + 1), c j • ξ_h j ω) +
        (∑ j ∈ Finset.range (t + 1), c₂ j • T₂ j ω) := fun ω ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [c, c₂, ξ_h, T₂]; module
  have hd1_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range (t + 1), c j • ξ_h j ω) P :=
    MeasureTheory.integrable_finsetSum (Finset.range (t + 1)) (f := fun j ω ↦ c j • ξ_h j ω)
      fun j _ ↦ (hξ_int1 j).smul (c j)
  have hd2_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range (t + 1), c₂ j • T₂ j ω) P :=
    MeasureTheory.integrable_finsetSum (Finset.range (t + 1)) (f := fun j ω ↦ c₂ j • T₂ j ω)
      fun j _ ↦ (hT2_int1 j).smul (c₂ j)
  have htri : ∫ ω, ‖∑ j ∈ Finset.range (t + 1), ((1 - β) ^ (t + 1 - j)) •
        (η • traj.hBar (j + 1) ω - (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω)))‖ ∂P ≤
      ∫ ω, ‖∑ j ∈ Finset.range (t + 1), c j • ξ_h j ω‖ ∂P +
        ∫ ω, ‖∑ j ∈ Finset.range (t + 1), c₂ j • T₂ j ω‖ ∂P := by
    simp_rw [hsum_split]; rw [← integral_add hd1_int.norm hd2_int.norm]
    exact integral_mono (hd1_int.add hd2_int).norm (hd1_int.norm.add hd2_int.norm)
      fun ω ↦ norm_add_le _ _
  have hsum_c2 : ∑ j ∈ Finset.range (t + 1), c₂ j ^ q ≤ (1 - β) ^ q * (1 / β) := by
    simpa [c₂] using geom_succ_rpow_sum_le hβ0 hβ1 hq1.le zero_le_one t
  have hbound1 : ∫ ω, ‖∑ j ∈ Finset.range (t + 1), c j • ξ_h j ω‖ ∂P ≤
      6 * (1 - β) * η * β ^ (-(1 / q)) * C_δ * (ρ * σh / (B : ℝ) ^ ((q - 1) / q)) +
        6 * (1 - β) * η * C_δ * (ρ * αh / (B : ℝ) ^ ((q - 1) / q)) *
          ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) *
            ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ∂P := by
    let 𝒢 : Filtration ℕ mΩ := postStepFiltrationSeq ℱ traj.s traj.s_adapted
    have hvp1 := vectorMoment_affine_peeling_le (𝒢 := 𝒢) (ξ := ξ_h) hq1 hq2
      (mul_nonneg hρ hnoise.σh_nonneg) (mul_nonneg hρ hnoise.αh_nonneg) hB hc_nn
      (fun j _ ↦ ((traj.hBar_adapted j).sub
        (stronglyMeasurable_fderiv_grad_apply traj hf_hess.2.1 j)).mono
        (le_postStepFiltration ℱ traj.s (j + 1)))
      (fun j _ ↦ hξ_int1 j) (fun j _ ↦ hh_int j) (fun j _ ↦ hnoise.hess_unbiased j)
      (fun j _ _ ↦ dualNorm_nonneg (hN.bddAbove _)) (fun j _ ↦ hg_norm_int j) fun j _ ↦ by
        simp only [𝒢, postStepFiltrationSeq_apply]
        filter_upwards [hnoise.hess_moment j] with ω hω
        have hNd := Real.rpow_le_rpow (apply_nonneg N _) (traj.lmo_spec j ω).1 hq0.le
        have hdn := dualNorm_nonneg (hN.bddAbove (gradient f (traj.x (j + 1) ω)))
        exact (hω.trans (mul_le_mul_of_nonneg_left hNd (mul_nonneg (by positivity)
          (add_nonneg (Real.rpow_nonneg hnoise.σh_nonneg q)
            (mul_nonneg (Real.rpow_nonneg hnoise.αh_nonneg q)
              (Real.rpow_nonneg hdn q)))))).trans_eq (by
          rw [Real.mul_rpow hρ hnoise.σh_nonneg, Real.mul_rpow hρ hnoise.αh_nonneg]; ring)
    have hsum_c : (∑ j ∈ Finset.range (t + 1), c j ^ q) ^ (1 / q) ≤
        (1 - β) * η * β ^ (-(1 / q)) :=
      (rpow_inv_beta_root_le hβ0 hq0 (mul_nonneg h1β0 hη.le)
        (Finset.sum_nonneg fun j hj ↦ Real.rpow_nonneg (hc_nn j (Finset.mem_range.1 hj)) q)
        (geom_succ_rpow_sum_le hβ0 hβ1 hq1.le hη.le t)).trans_eq (by ring)
    have h1 : 6 / (B : ℝ) ^ ((q - 1) / q) * (ρ * σh) *
          (∑ j ∈ Finset.range (t + 1), c j ^ q) ^ (1 / q) ≤
        6 * (1 - β) * η * β ^ (-(1 / q)) * C_δ * (ρ * σh / (B : ℝ) ^ ((q - 1) / q)) := by
      have := hnoise.σh_nonneg
      calc _ ≤ 6 / (B : ℝ) ^ ((q - 1) / q) * (ρ * σh) * ((1 - β) * η * β ^ (-(1 / q))) :=
            mul_le_mul_of_nonneg_left hsum_c (by positivity)
        _ = 1 * (6 * (1 - β) * η * β ^ (-(1 / q)) * (ρ * σh / (B : ℝ) ^ ((q - 1) / q))) := by ring
        _ ≤ C_δ * (6 * (1 - β) * η * β ^ (-(1 / q)) * (ρ * σh / (B : ℝ) ^ ((q - 1) / q))) :=
            mul_le_mul_of_nonneg_right hCδ_one (by positivity)
        _ = _ := by ring
    let S := ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) *
      ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ∂P
    have hsum_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (pow_nonneg h1β0 _) (integral_nonneg fun _ ↦ dualNorm_nonneg (hN.bddAbove _))
    have hrew : ∑ j ∈ Finset.range (t + 1), c j *
          ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ∂P = (1 - β) * η * S := by
      dsimp [S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 := Finset.mem_range.1 hj
      dsimp [c]; rw [show t + 1 - j = (t - j) + 1 by omega, pow_succ']; ring
    have h2 : 6 / (B : ℝ) ^ ((q - 1) / q) * (ρ * αh) *
          ∑ j ∈ Finset.range (t + 1), c j * ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ∂P ≤
        6 * (1 - β) * η * C_δ * (ρ * αh / (B : ℝ) ^ ((q - 1) / q)) * S := by
      have := hnoise.αh_nonneg; rw [hrew]
      exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hCδ_one (by positivity :
        0 ≤ 6 * (1 - β) * η * (ρ * αh / (B : ℝ) ^ ((q - 1) / q)) * S)).trans_eq (by ring))
    linarith [hvp1, h1, h2]
  have hbound2 : ∫ ω, ‖∑ j ∈ Finset.range (t + 1), c₂ j • T₂ j ω‖ ∂P ≤
      6 * (1 - β) * η * β ^ (-(1 / q)) * C_δ * (κ * ρ * M_H) := by
    let X2 : ℕ → Ω → E := fun j ω ↦ (if j < t + 1 then c₂ j else 0) • T₂ j ω
    have hT2_md : MeasureTheory.IsMartingaleDifference T₂ ℱ P := by
      rw [MeasureTheory.isMartingaleDifference_iff]
      exact ⟨fun j ↦ ((stronglyMeasurable_fderiv_grad_apply traj hf_hess.2.1 j).const_smul η).sub
        (((continuous_grad_two hf_hess.2.1).comp_stronglyMeasurable (traj.x_adapted (j + 1))).sub
          ((continuous_grad_two hf_hess.2.1).comp_stronglyMeasurable
            ((traj.x_adapted j).mono (ℱ.mono (Nat.le_succ j))))), hT2_int1, fun j ↦
        ransome_stein_condExp_eq_zero traj hη hf_hess.2.1
          (hf_hess.opNorm_le hN_zero hN) j (hT2_int1 j)⟩
    have hX2_md : MeasureTheory.IsMartingaleDifference X2 ℱ P :=
      hT2_md.smul_deterministic (fun j ↦ if j < t + 1 then c₂ j else 0)
    have hT2_rpow : ∀ j, Integrable (fun ω ↦ ‖T₂ j ω‖ ^ q) P ∧
        ∫ ω, ‖T₂ j ω‖ ^ q ∂P ≤ 5 * η ^ q * (κ * ρ * M_H) ^ q := fun j ↦ by
      have hres := ransome_stein_residual_rpow_condExp_le hN_zero hN hρ hη hq1 hq2 traj hf_hess j
      exact ⟨hres.1, by rw [← integral_condExp (ℱ.le j)]; exact
        (integral_mono_ae integrable_condExp (integrable_const _) hres.2).trans_eq (by simp)⟩
    have hX2_eq : ∀ j < t + 1, (fun ω ↦ ‖X2 j ω‖ ^ q) = fun ω ↦ c₂ j ^ q * ‖T₂ j ω‖ ^ q :=
      fun j hj ↦ funext fun ω ↦ by
        simp only [X2, hj, ↓reduceIte]; rw [norm_smul, Real.norm_of_nonneg (hc2_nn j hj),
          Real.mul_rpow (hc2_nn j hj) (norm_nonneg _)]
    have hvbe2 := integral_norm_martingaleSum_le hX2_md hq1 hq2
      fun j hj ↦ (hX2_eq j hj) ▸ (hT2_rpow j).1.const_mul _
    simp_rw [show ∀ ω, MeasureTheory.martingaleSum X2 (t + 1) ω =
      ∑ j ∈ Finset.range (t + 1), c₂ j • T₂ j ω from fun ω ↦ by
      rw [MeasureTheory.martingaleSum_def]; exact Finset.sum_congr rfl fun j hj ↦ by
        simp only [X2, Finset.mem_range.1 hj, ↓reduceIte]] at hvbe2
    have hkm : 0 ≤ (1 - β) * η * (κ * ρ * M_H) := by positivity
    have hsum_le : ∑ j ∈ Finset.range (t + 1), ∫ ω, ‖X2 j ω‖ ^ q ∂P ≤
        (5 * η ^ q * (κ * ρ * M_H) ^ q) * ((1 - β) ^ q * (1 / β)) := by
      calc ∑ j ∈ Finset.range (t + 1), ∫ ω, ‖X2 j ω‖ ^ q ∂P
          = ∑ j ∈ Finset.range (t + 1), c₂ j ^ q * ∫ ω, ‖T₂ j ω‖ ^ q ∂P :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [hX2_eq j (Finset.mem_range.1 hj), integral_const_mul]
        _ ≤ (5 * η ^ q * (κ * ρ * M_H) ^ q) * ∑ j ∈ Finset.range (t + 1), c₂ j ^ q := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj ↦ by
              rw [mul_comm (c₂ j ^ q)]; exact mul_le_mul_of_nonneg_right (hT2_rpow j).2
                (Real.rpow_nonneg (hc2_nn j (Finset.mem_range.1 hj)) q)
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_c2 (by positivity)
    have hsum_X2 : (2 : ℝ) ^ (2 - q) * ∑ j ∈ Finset.range (t + 1), ∫ ω, ‖X2 j ω‖ ^ q ∂P ≤
        ((2 : ℝ) ^ (2 - q) * 5) * (((1 - β) * η * (κ * ρ * M_H)) ^ q * (1 / β)) :=
      (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by
        rw [Real.mul_rpow (mul_nonneg h1β0 hη.le) (by positivity), Real.mul_rpow h1β0 hη.le]; ring)
    have hrpow2 := hvbe2.trans ((Real.rpow_le_rpow (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q))
      hsum_X2 (one_div_nonneg.2 hq0.le)).trans_eq (by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by norm_num), ← Real.rpow_mul zero_le_two,
        show (2 - q) * (1 / q) = (2 - q) / q by ring]))
    have hprod := mul_le_mul
      (hCδ_ge.trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 6)))
      (rpow_inv_beta_root_le hβ0 hq0 hkm (by positivity) le_rfl) (by positivity) (by positivity)
    exact (hrpow2.trans hprod).trans_eq (by ring)
  have hsig_eq : ρ * σh / (B : ℝ) ^ ((q - 1) / q) + κ * ρ * M_H =
      effectiveHessSigmaSplit κ ρ σh M_H q B := by rw [effectiveHessSigmaSplit_def]; ring
  linarith [htri.trans (add_le_add hbound1 hbound2),
    show 6 * (1 - β) * η * β ^ (-(1 / q)) * C_δ * (ρ * σh / (B : ℝ) ^ ((q - 1) / q)) +
        6 * (1 - β) * η * β ^ (-(1 / q)) * C_δ * (κ * ρ * M_H) =
      6 * (1 - β) * η * β ^ (-(1 / q)) * C_δ * effectiveHessSigmaSplit κ ρ σh M_H q B by
      rw [← hsig_eq]; ring]

/-- **Trajectory-Level Momentum Error Bound for RanSOM-E**:
unconditional `L^1` momentum error bound on `E[‖m_{t+1} - ∇f(x_{t+1})‖]` directly in terms of
`E[‖∇f(x_{j+1})‖_*]` (without Jensen commutation between `L^p`/`L^q` and `L^1`), proved via
`VectorMoment`, `affine_noise_peeling` on `postStepFiltrationSeq`,
and `integral_norm_martingaleSum_le`. -/
theorem ransome_trajectory_momentum_error_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ ρ η β M_H p q σg αg σh αh : ℝ} {B : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 ≤ ρ) (hη : 0 < η) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hq2 : q ≤ 2) (hB : 1 ≤ B)
    (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β)
    {f : E → ℝ} (hf_hess : HasGlobalHessianBound N M_H f)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x traj.d traj.gBar traj.hBar)
    (hint : RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q) (t : ℕ) :
    let C_δ := correctionConst q 1 5
    let sigmaEff := effectiveHessSigmaSplit κ ρ σh M_H q B
    let alphaEff := ρ * αh / (B : ℝ) ^ ((q - 1) / q)
    ∫ ω, ‖traj.m (t + 1) ω - gradient f (traj.x (t + 1) ω)‖ ∂P ≤
      (1 - β) ^ (t + 1) * ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P +
        6 * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σg +
        6 * β * αg / (B : ℝ) ^ ((p - 1) / p) *
          ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) *
            ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ∂P +
        6 * (1 - β) * η * β ^ (-(1 / q)) * C_δ * sigmaEff +
        6 * (1 - β) * η * C_δ * alphaEff *
          ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) *
            ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ∂P := by
  intro C_δ sigmaEff alphaEff
  have h1β0 : 0 ≤ 1 - β := sub_nonneg.2 hβ1
  have hint_all := hint.trajectory_integrable hN_zero hN hρ hη hp1 hq1 hq2 hf_hess
  let e : ℕ → Ω → E := fun k ω ↦ traj.m k ω - gradient f (traj.x k ω)
  let ξ : ℕ → Ω → E := fun k ω ↦ traj.gBar k ω - gradient f (traj.x k ω)
  let Ψ : ℕ → Ω → E := fun k ω ↦
    η • traj.hBar k ω - (gradient f (traj.x k ω) - gradient f (traj.x (k - 1) ω))
  have hunroll : ∀ ω, e (t + 1) ω = ((1 - β) ^ (t + 1)) • e 0 ω +
      (∑ j ∈ Finset.range (t + 1), (β * (1 - β) ^ (t - j)) • ξ (j + 1) ω) +
      (∑ j ∈ Finset.range (t + 1), ((1 - β) ^ (t + 1 - j)) • Ψ (j + 1) ω) := fun ω ↦ by
    simpa only [Nat.add_sub_cancel] using error_recursion_unroll (e := fun k ↦ e k ω)
      (ξ := fun k ↦ ξ k ω) (Ψ := fun k ↦ Ψ k ω) (fun k ↦ by
        have hr := error_recursion_step β (traj.m k ω) (traj.m (k + 1) ω) (traj.gBar (k + 1) ω)
          (η • traj.hBar (k + 1) ω) (gradient f (traj.x k ω)) (gradient f (traj.x (k + 1) ω))
        rw [sub_eq_zero.2 (traj.m_step k ω), add_zero] at hr
        simpa only [e, ξ, Ψ, Nat.add_sub_cancel] using hr) (t + 1)
  have hΨ_sm : ∀ j, StronglyMeasurable (fun ω ↦ Ψ (j + 1) ω) := fun j ↦
    ((((traj.hBar_adapted j).const_smul η).sub
      (((continuous_grad_two hf_hess.2.1).comp_stronglyMeasurable (traj.x_adapted (j + 1))).sub
        ((continuous_grad_two hf_hess.2.1).comp_stronglyMeasurable
          ((traj.x_adapted j).mono (ℱ.mono (Nat.le_succ j)))))).mono (ℱ.le (j + 1)))
  have hgrad_sum_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range (t + 1),
      (β * (1 - β) ^ (t - j)) • ξ (j + 1) ω) P :=
    MeasureTheory.integrable_finsetSum (Finset.range (t + 1))
      (f := fun j ω ↦ (β * (1 - β) ^ (t - j)) • ξ (j + 1) ω) fun j _ ↦
        (ransome_grad_diff_integrable hp1.le traj hf_hess.2.1 (hint.gBar_int j)).smul _
  have hcorr_sum_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range (t + 1),
      ((1 - β) ^ (t + 1 - j)) • Ψ (j + 1) ω) P :=
    MeasureTheory.integrable_finsetSum (Finset.range (t + 1))
      (f := fun j ω ↦ ((1 - β) ^ (t + 1 - j)) • Ψ (j + 1) ω) fun j _ ↦
        (integrable_of_norm_rpow hq1.le (hΨ_sm j)
          (by simpa only [Ψ, Nat.add_sub_cancel] using (hint_all j).2.2.2.2)).smul _
  have h12 : Integrable (fun ω ↦ (1 - β) ^ (t + 1) * ‖e 0 ω‖ +
      ‖∑ j ∈ Finset.range (t + 1), (β * (1 - β) ^ (t - j)) • ξ (j + 1) ω‖) P :=
    ((hint_all 0).2.2.2.1.const_mul _).add hgrad_sum_int.norm
  have htri : ∫ ω, ‖e (t + 1) ω‖ ∂P ≤ (1 - β) ^ (t + 1) * ∫ ω, ‖e 0 ω‖ ∂P +
      ∫ ω, ‖∑ j ∈ Finset.range (t + 1), (β * (1 - β) ^ (t - j)) • ξ (j + 1) ω‖ ∂P +
      ∫ ω, ‖∑ j ∈ Finset.range (t + 1), ((1 - β) ^ (t + 1 - j)) • Ψ (j + 1) ω‖ ∂P := by
    have hmono := integral_mono (hint_all (t + 1)).2.2.2.1 (h12.add hcorr_sum_int.norm) fun ω ↦ by
      change ‖e (t + 1) ω‖ ≤ _; rw [hunroll ω]
      calc ‖((1 - β) ^ (t + 1)) • e 0 ω +
              (∑ j ∈ Finset.range (t + 1), (β * (1 - β) ^ (t - j)) • ξ (j + 1) ω) +
              (∑ j ∈ Finset.range (t + 1), ((1 - β) ^ (t + 1 - j)) • Ψ (j + 1) ω)‖
          ≤ ‖((1 - β) ^ (t + 1)) • e 0 ω‖ +
              ‖∑ j ∈ Finset.range (t + 1), (β * (1 - β) ^ (t - j)) • ξ (j + 1) ω‖ +
              ‖∑ j ∈ Finset.range (t + 1), ((1 - β) ^ (t + 1 - j)) • Ψ (j + 1) ω‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = _ := by
            rw [norm_smul, Real.norm_of_nonneg (pow_nonneg h1β0 _)]; simp only [Pi.add_apply]
    simp only [Pi.add_apply] at hmono
    rwa [integral_add h12 hcorr_sum_int.norm, integral_add ((hint_all 0).2.2.2.1.const_mul _)
      hgrad_sum_int.norm, integral_const_mul] at hmono
  have hg_sum := ransome_grad_sum_norm_le hN hβ0 hβ1 hp1 hp2 hB traj hf_hess.2.1 hnoise
    hint.gBar_int (fun j ↦ (hint_all (j + 1)).2.1) t
  have hh_sum := ransome_hess_corr_sum_norm_le hN_zero hN hρ hη hβ0 hβ1 hq1 hq2 hB traj hf_hess
    hnoise hint.hBar_int (fun j ↦ (hint_all (j + 1)).2.1) t
  simp only [e, ξ, Ψ, Nat.add_sub_cancel] at htri hg_sum hh_sum
  dsimp only [C_δ, sigmaEff, alphaEff]; linarith [htri, hg_sum, hh_sum]

end RanSomeTrajectoryErrorBound

end Papers.arxiv_2602_06824
