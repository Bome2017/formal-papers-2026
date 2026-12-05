module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawit Kiros Redie, Reza Arablouei, Stefan
   Werner, "SA-PEF: Step-Ahead Partial Error Feedback for Efficient Federated Learning",
   arXiv:2601.20738 (v1), https://arxiv.org/abs/2601.20738. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20738.IteratesMeasurability

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Local-Model Drift Under SA-PEF

Formalization of the one-step local SGD drift recursion and unrolled client-averaged drift bounds
across $T$ inner steps under Step-Ahead Partial Error Feedback (SA-PEF) from `arXiv:2601.20738v1`.

## Main declarations

* `Papers.arxiv_2601_20738.local_drift_step_le`: one-step recursion for the client-averaged
  expected squared drift $\frac{1}{K}\sum_{k=1}^K \mathbb{E}\|w_{r+1/2, t}^{(k)} - w_r\|^2$.
* `Papers.arxiv_2601_20738.local_model_drift_le`,
  `Papers.arxiv_2601_20738.local_model_drift_const_le`: unrolled per-step local-model drift
  bound for every $t \le T$.
* `Papers.arxiv_2601_20738.sum_local_model_drift_le`,
  `Papers.arxiv_2601_20738.sum_local_model_drift_const_le`: summed local-model drift across all
  $T$ inner-loop steps.

## Source correspondence

From `iclr2026_conference.tex` (`arXiv:2601.20738v1`):
* `\label{lem:local-drift}` (Appendix A.2, lines 1064–1186): `local_drift_step_le`,
  `local_model_drift_le`, `local_model_drift_const_le`, `sum_local_model_drift_le`,
  `sum_local_model_drift_const_le`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for paper-wide errata notes).
-/

public section
noncomputable section
open Filter Finset MeasureTheory Metric Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2601_20738

section LocalModelDrift

private lemma norm_add_sq_le_two_mul_add_two_mul {E : Type*} [SeminormedAddCommGroup E]
    (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
    nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    ext ω; exact Finset.sum_insert ha

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ ω, (∑ i ∈ s, g i ω) ∂μ = ∑ i ∈ s, ∫ ω, g i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 : ∀ i ∈ s, Integrable (g i) μ := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 (integrable_finset_sum_real s h2), ih h2]

private lemma memLp_comp_hasLipschitzGrad_local {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hm : m ≤ mΩ) {μ : Measure Ω} [IsProbabilityMeasure μ] {L : ℝ} {f : E → ℝ} {gradF : E → E}
    (hf : TauCeti.HasLipschitzGrad L f gradF) {u : Ω → E}
    (hu_meas : StronglyMeasurable[m] u) (hu_L2 : MemLp u 2 μ) :
    MemLp (fun ω ↦ gradF (u ω)) 2 μ := by
  have hlip : LipschitzWith (Real.toNNReal L) gradF := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    rw [Real.coe_toNNReal L hf.nonneg]
    exact hf.lipschitz x y
  have hsub_meas : StronglyMeasurable[m] (fun ω ↦ gradF (u ω) - gradF 0) :=
    (hlip.continuous.comp_stronglyMeasurable hu_meas).sub stronglyMeasurable_const
  have hsub_L2 : MemLp (fun ω ↦ gradF (u ω) - gradF 0) 2 μ :=
    MemLp.of_le_mul hu_L2 (hsub_meas.mono hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by simpa [sub_zero] using hf.lipschitz (u ω) 0)
  have hconst_L2 : MemLp (fun _ : Ω ↦ gradF 0) 2 μ := memLp_const (gradF 0)
  convert hsub_L2.add hconst_L2 using 1
  ext ω; exact (sub_add_cancel (gradF (u ω)) (gradF 0)).symm

private lemma avg_fin_linear_le {K : ℕ} (hK : 0 < K) {a b₁ b₂ : Fin K → ℝ} {c₁ c₂ c₃ : ℝ}
    (h : ∀ k : Fin K, a k ≤ c₁ * b₁ k + c₂ * b₂ k + c₃) :
    (K : ℝ)⁻¹ * ∑ k : Fin K, a k ≤
      c₁ * ((K : ℝ)⁻¹ * ∑ k : Fin K, b₁ k) +
      c₂ * ((K : ℝ)⁻¹ * ∑ k : Fin K, b₂ k) + c₃ := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKinv : (K : ℝ)⁻¹ * (K : ℝ) = 1 := inv_mul_cancel₀ hKpos.ne'
  calc
    (K : ℝ)⁻¹ * ∑ k : Fin K, a k
      ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, (c₁ * b₁ k + c₂ * b₂ k + c₃) := by
        gcongr with k; exact h k
    _ = c₁ * ((K : ℝ)⁻¹ * ∑ k : Fin K, b₁ k) +
        c₂ * ((K : ℝ)⁻¹ * ∑ k : Fin K, b₂ k) +
        ((K : ℝ)⁻¹ * (K : ℝ)) * c₃ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
    _ = c₁ * ((K : ℝ)⁻¹ * ∑ k : Fin K, b₁ k) +
        c₂ * ((K : ℝ)⁻¹ * ∑ k : Fin K, b₂ k) + c₃ := by rw [hKinv, one_mul]

private lemma drift_rate_le_add_inv {T : ℕ} {L η_r : ℝ}
    (hT : 1 ≤ T) (hL : 0 ≤ L) (hη : 0 ≤ η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8) :
    1 + 1 / (2 * (T : ℝ)) + 2 * η_r ^ 2 * L ^ 2 ≤ 1 + 1 / (T : ℝ) := by
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hsq : (η_r * L * (T : ℝ)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    have h0 : 0 ≤ η_r * L * (T : ℝ) := by positivity
    nlinarith
  have hmul : 2 * η_r ^ 2 * L ^ 2 * (T : ℝ) ≤ 1 / 2 := by
    calc
      2 * η_r ^ 2 * L ^ 2 * (T : ℝ)
        ≤ 2 * η_r ^ 2 * L ^ 2 * (T : ℝ) ^ 2 := by
          have : (T : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (η_r * L)]
      _ = 2 * (η_r * L * (T : ℝ)) ^ 2 := by ring
      _ ≤ 1 / 2 := by linarith
  have hterm : 2 * η_r ^ 2 * L ^ 2 ≤ 1 / (2 * (T : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hhalf : 1 / (2 * (T : ℝ)) + 1 / (2 * (T : ℝ)) = 1 / (T : ℝ) := by ring
  linarith

private lemma drift_rate_pow_le_three {T t : ℕ} {L η_r : ℝ}
    (hT : 1 ≤ T) (ht : t ≤ T) (hL : 0 ≤ L) (hη : 0 ≤ η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8) :
    (1 + 1 / (2 * (T : ℝ)) + 2 * η_r ^ 2 * L ^ 2) ^ t ≤ 3 := by
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hTpos : (0 : ℝ) < (T : ℝ) := zero_lt_one.trans_le hT1
  set A : ℝ := 1 + 1 / (2 * (T : ℝ)) + 2 * η_r ^ 2 * L ^ 2
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hA_exp : A ≤ Real.exp (1 / (T : ℝ)) := by
    refine (drift_rate_le_add_inv hT hL hη hηLT).trans ?_
    rw [add_comm]
    exact Real.add_one_le_exp (1 / (T : ℝ))
  have hAt_exp : A ^ t ≤ Real.exp 1 := by
    calc
      A ^ t ≤ (Real.exp (1 / (T : ℝ))) ^ t := pow_le_pow_left₀ hA0 hA_exp t
      _ = Real.exp ((t : ℝ) * (1 / (T : ℝ))) := (Real.exp_nat_mul (1 / (T : ℝ)) t).symm
      _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        rw [mul_one_div]
        exact (div_le_one hTpos).mpr (Nat.cast_le.mpr ht)
  exact hAt_exp.trans (Real.exp_one_lt_d9.le.trans (by norm_num))

private lemma drift_geom_series_le_six_mul {T t : ℕ} {L η_r : ℝ}
    (hT : 1 ≤ T) (ht : t ≤ T) (hL : 0 ≤ L) (hη : 0 ≤ η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8) :
    ((1 + 1 / (2 * (T : ℝ)) + 2 * η_r ^ 2 * L ^ 2) ^ t - 1) /
      ((1 + 1 / (2 * (T : ℝ)) + 2 * η_r ^ 2 * L ^ 2) - 1) ≤ 6 * (T : ℝ) := by
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hTpos : (0 : ℝ) < (T : ℝ) := zero_lt_one.trans_le hT1
  set A : ℝ := 1 + 1 / (2 * (T : ℝ)) + 2 * η_r ^ 2 * L ^ 2
  have hA_sub : 1 / (2 * (T : ℝ)) ≤ A - 1 := by
    dsimp only [A]
    have : 0 ≤ 2 * η_r ^ 2 * L ^ 2 := by positivity
    linarith
  have hA_sub_pos : 0 < A - 1 := (by positivity : (0 : ℝ) < 1 / (2 * (T : ℝ))).trans_le hA_sub
  have hAt3 : A ^ t - 1 ≤ 3 := by
    have := drift_rate_pow_le_three hT ht hL hη hηLT
    linarith
  rw [div_le_iff₀ hA_sub_pos]
  have hmul : 6 * (T : ℝ) * (1 / (2 * (T : ℝ))) = 3 := by
    field_simp [hTpos.ne']; ring
  nlinarith

private lemma unroll_linear_recurrence {A B : ℝ} {D : ℕ → ℝ} (hA : 1 < A)
    {t : ℕ} (hstep : ∀ s < t, D (s + 1) ≤ A * D s + B) :
    D t ≤ A ^ t * D 0 + ((A ^ t - 1) / (A - 1)) * B := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA.le
  have hA_sub : A - 1 ≠ 0 := sub_ne_zero.mpr hA.ne'
  induction t with
  | zero => simp
  | succ s ih =>
    have ihs := ih fun u hu ↦ hstep u (Nat.lt_succ_of_lt hu)
    have hs := hstep s (Nat.lt_succ_self s)
    calc
      D (s + 1) ≤ A * D s + B := hs
      _ ≤ A * (A ^ s * D 0 + ((A ^ s - 1) / (A - 1)) * B) + B := by
        nlinarith [mul_le_mul_of_nonneg_left ihs hA0]
      _ = A ^ (s + 1) * D 0 + ((A ^ (s + 1) - 1) / (A - 1)) * B := by
        have hgeom : A * ((A ^ s - 1) / (A - 1)) + 1 = (A ^ (s + 1) - 1) / (A - 1) := by
          field_simp [hA_sub]; ring
        calc
          A * (A ^ s * D 0 + ((A ^ s - 1) / (A - 1)) * B) + B
            = A ^ (s + 1) * D 0 + (A * ((A ^ s - 1) / (A - 1)) + 1) * B := by ring
          _ = A ^ (s + 1) * D 0 + ((A ^ (s + 1) - 1) / (A - 1)) * B := by rw [hgeom]

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}

private lemma avg_integral_norm_gradF_sq_le {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hm : m ≤ mΩ) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L β ν : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hHet : IsGradientDissimilar gradF β ν)
    {w : Ω → E} (hw_meas : StronglyMeasurable[m] w) (hw_L2 : MemLp w 2 μ) :
    (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, ‖gradF k (w ω)‖ ^ 2 ∂μ ≤
      β ^ 2 * (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) + ν ^ 2 := by
  have hint_gk : ∀ k : Fin K, Integrable (fun ω ↦ ‖gradF k (w ω)‖ ^ 2) μ := fun k ↦
    (memLp_comp_hasLipschitzGrad_local hm (hf k) hw_meas hw_L2).integrable_norm_pow (by norm_num)
  have hint_glob : Integrable (fun ω ↦ ‖globalGrad gradF (w ω)‖ ^ 2) μ :=
    integrable_norm_globalGrad_sq hm hf hw_meas hw_L2
  rw [← integral_finset_sum_real Finset.univ fun k _ ↦ hint_gk k, ← integral_const_mul]
  calc
    ∫ ω, (K : ℝ)⁻¹ * (∑ k : Fin K, ‖gradF k (w ω)‖ ^ 2) ∂μ
      ≤ ∫ ω, (β ^ 2 * ‖globalGrad gradF (w ω)‖ ^ 2 + ν ^ 2) ∂μ :=
        integral_mono
          ((integrable_finset_sum_real Finset.univ fun k _ ↦ hint_gk k).const_mul (K : ℝ)⁻¹)
          ((hint_glob.const_mul (β ^ 2)).add (integrable_const (ν ^ 2)))
          fun ω ↦ (isGradientDissimilar_iff.mp hHet).2.2 (w ω)
    _ = β ^ 2 * (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) + ν ^ 2 := by
        rw [integral_add (f := fun ω ↦ β ^ 2 * ‖globalGrad gradF (w ω)‖ ^ 2)
            (g := fun _ ↦ ν ^ 2) (hint_glob.const_mul (β ^ 2)) (integrable_const (ν ^ 2)),
          integral_const_mul, integral_const, probReal_univ, one_smul]

private lemma norm_local_step_no_noise_sq_le {L η_r : ℝ} {T : ℕ}
    {f : E → ℝ} {gradF : E → E} (hf : TauCeti.HasLipschitzGrad L f gradF)
    (hT : 1 ≤ T) (hη : 0 ≤ η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8) (wt w : E) :
    ‖(wt - w) - η_r • gradF wt‖ ^ 2 ≤
      (1 + 1 / (2 * (T : ℝ)) + 2 * η_r ^ 2 * L ^ 2) * ‖wt - w‖ ^ 2 +
      (2 + 4 * (T : ℝ)) * η_r ^ 2 * ‖gradF w‖ ^ 2 := by
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hTpos : (0 : ℝ) < (T : ℝ) := zero_lt_one.trans_le hT1
  set u : E := wt - w
  set Δ : E := gradF wt - gradF w
  have hΔ : ‖Δ‖ ≤ L * ‖u‖ := hf.lipschitz wt w
  have hgrad_decomp : gradF wt = gradF w + Δ := (add_sub_cancel (gradF w) (gradF wt)).symm
  have hexp : ‖u - η_r • gradF wt‖ ^ 2 =
      ‖u‖ ^ 2 - 2 * η_r * ⟪u, gradF w⟫ - 2 * η_r * ⟪u, Δ⟫ + η_r ^ 2 * ‖gradF wt‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hη, mul_pow]
    nth_rw 1 [hgrad_decomp]
    rw [inner_add_right]
    ring
  have hinner_Δ : -2 * η_r * ⟪u, Δ⟫ ≤ (1 / (4 * (T : ℝ))) * ‖u‖ ^ 2 := by
    have hcs : -⟪u, Δ⟫ ≤ ‖u‖ * ‖Δ‖ := by
      calc
        -⟪u, Δ⟫ = ⟪-u, Δ⟫ := (inner_neg_left u Δ).symm
        _ ≤ ‖-u‖ * ‖Δ‖ := real_inner_le_norm (-u) Δ
        _ = ‖u‖ * ‖Δ‖ := by rw [norm_neg]
    have h1 : -2 * η_r * ⟪u, Δ⟫ ≤ 2 * η_r * L * ‖u‖ ^ 2 := by
      have hmul : ‖u‖ * ‖Δ‖ ≤ L * ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
      nlinarith
    have h2 : 2 * η_r * L ≤ 1 / (4 * (T : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖u‖))
  have hinner_w : -2 * η_r * ⟪u, gradF w⟫ ≤
      (1 / (4 * (T : ℝ))) * ‖u‖ ^ 2 + 4 * η_r ^ 2 * (T : ℝ) * ‖gradF w‖ ^ 2 := by
    have hcs : -⟪u, gradF w⟫ ≤ ‖u‖ * ‖gradF w‖ := by
      calc
        -⟪u, gradF w⟫ = ⟪-u, gradF w⟫ := (inner_neg_left u (gradF w)).symm
        _ ≤ ‖-u‖ * ‖gradF w‖ := real_inner_le_norm (-u) (gradF w)
        _ = ‖u‖ * ‖gradF w‖ := by rw [norm_neg]
    have hyoung : 2 * η_r * (‖u‖ * ‖gradF w‖) ≤
        (1 / (4 * (T : ℝ))) * ‖u‖ ^ 2 + 4 * η_r ^ 2 * (T : ℝ) * ‖gradF w‖ ^ 2 := by
      have hdiff : (1 / (4 * (T : ℝ))) * ‖u‖ ^ 2 + 4 * η_r ^ 2 * (T : ℝ) * ‖gradF w‖ ^ 2 -
          2 * η_r * (‖u‖ * ‖gradF w‖) =
          (1 / (4 * (T : ℝ))) * (‖u‖ - 4 * (T : ℝ) * η_r * ‖gradF w‖) ^ 2 := by
        field_simp [hTpos.ne']; ring
      have hnonneg : 0 ≤ (1 / (4 * (T : ℝ))) * (‖u‖ - 4 * (T : ℝ) * η_r * ‖gradF w‖) ^ 2 := by
        positivity
      linarith
    nlinarith
  have hgrad_sq : ‖gradF wt‖ ^ 2 ≤ 2 * ‖gradF w‖ ^ 2 + 2 * L ^ 2 * ‖u‖ ^ 2 := by
    have hΔ_sq : ‖Δ‖ ^ 2 ≤ L ^ 2 * ‖u‖ ^ 2 := by
      have hL0 : 0 ≤ L * ‖u‖ := mul_nonneg hf.nonneg (norm_nonneg u)
      nlinarith [norm_nonneg Δ]
    have hsum := norm_add_sq_le_two_mul_add_two_mul (gradF w) Δ
    rw [← hgrad_decomp] at hsum
    linarith
  have hη2_grad : η_r ^ 2 * ‖gradF wt‖ ^ 2 ≤
      2 * η_r ^ 2 * ‖gradF w‖ ^ 2 + 2 * η_r ^ 2 * L ^ 2 * ‖u‖ ^ 2 := by
    nlinarith [sq_nonneg η_r]
  have hrhs_expand :
      (1 + 1 / (2 * (T : ℝ)) + 2 * η_r ^ 2 * L ^ 2) * ‖u‖ ^ 2 +
        (2 + 4 * (T : ℝ)) * η_r ^ 2 * ‖gradF w‖ ^ 2 =
      ‖u‖ ^ 2 + (1 / (4 * (T : ℝ))) * ‖u‖ ^ 2 + (1 / (4 * (T : ℝ))) * ‖u‖ ^ 2 +
        2 * η_r ^ 2 * L ^ 2 * ‖u‖ ^ 2 + 2 * η_r ^ 2 * ‖gradF w‖ ^ 2 +
        4 * η_r ^ 2 * (T : ℝ) * ‖gradF w‖ ^ 2 := by ring
  linarith

/-- One-step recursion for the client-averaged local-model drift $\bar{D}_t := \frac{1}{K}
\sum_{k=1}^K \int \|w_{r+1/2, t}^{(k)}(\omega) - w(\omega)\|^2 \, d\mu(\omega)$ under SA-PEF. -/
theorem local_drift_step_le [CompleteSpace E] [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ β ν : ℝ} {T : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hK : 0 < K) (hT : 1 ≤ T)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    (hHet : IsGradientDissimilar gradF β ν)
    {w : Ω → E} {e : Fin K → Ω → E}
    (hw_meas : StronglyMeasurable[ℱ 0] w) (hw_L2 : MemLp w 2 μ)
    (he_meas : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r : ℝ) {η_r : ℝ} (hη : 0 ≤ η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8) (t : ℕ) :
    (K : ℝ)⁻¹ * ∑ k : Fin K,
        ∫ ω, ‖localIter gradF ξ w e α_r η_r k (t + 1) ω - w ω‖ ^ 2 ∂μ ≤
      (1 + 1 / (2 * (T : ℝ)) + 2 * η_r ^ 2 * L ^ 2) *
        ((K : ℝ)⁻¹ * ∑ k : Fin K,
          ∫ ω, ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2 ∂μ) +
      (2 + 4 * (T : ℝ)) * η_r ^ 2 *
        (β ^ 2 * (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) + ν ^ 2) +
      η_r ^ 2 * σ ^ 2 := by
  set A : ℝ := 1 + 1 / (2 * (T : ℝ)) + 2 * η_r ^ 2 * L ^ 2
  have hclient : ∀ k : Fin K,
      ∫ ω, ‖localIter gradF ξ w e α_r η_r k (t + 1) ω - w ω‖ ^ 2 ∂μ ≤
        A * (∫ ω, ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2 ∂μ) +
        (2 + 4 * (T : ℝ)) * η_r ^ 2 * (∫ ω, ‖gradF k (w ω)‖ ^ 2 ∂μ) +
        η_r ^ 2 * σ ^ 2 := fun k ↦ by
    let wt : Ω → E := localIter gradF ξ w e α_r η_r k t
    let u : Ω → E := fun ω ↦ wt ω - w ω
    let v : Ω → E := fun ω ↦ u ω - η_r • gradF k (wt ω)
    have hwt_meas := stronglyMeasurable_localIter hf hξ hw_meas he_meas α_r η_r k t
    have hwt_L2 := memLp_localIter hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r k t
    have hu_meas : StronglyMeasurable[ℱ t] u :=
      hwt_meas.sub (hw_meas.mono (ℱ.mono (Nat.zero_le t)))
    have hu_L2 : MemLp u 2 μ := hwt_L2.sub hw_L2
    have hgrad_meas := stronglyMeasurable_gradF_localIter hf hξ hw_meas he_meas α_r η_r k t
    have hgrad_L2 := memLp_gradF_localIter hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r k t
    have hv_meas : StronglyMeasurable[ℱ t] v := hu_meas.sub (hgrad_meas.const_smul η_r)
    have hv_L2 : MemLp v 2 μ := hu_L2.sub (hgrad_L2.const_smul η_r)
    have hint_v : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ := hv_L2.integrable_norm_pow (by norm_num)
    have hint_u : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ := hu_L2.integrable_norm_pow (by norm_num)
    have hint_gw : Integrable (fun ω ↦ ‖gradF k (w ω)‖ ^ 2) μ :=
      (memLp_comp_hasLipschitzGrad_local (ℱ.le 0) (hf k) hw_meas hw_L2).integrable_norm_pow
        (by norm_num)
    have hint_ξ : Integrable (fun ω ↦ ‖ξ k t ω‖ ^ 2) μ :=
      (hξ.memLp k t).integrable_norm_pow (by norm_num)
    have hint_inner : Integrable (fun ω ↦ ⟪v ω, ξ k t ω⟫) μ :=
      (hξ.isMartingaleDifference k).integrable_inner_left hv_L2 (hξ.memLp k t)
    have hcross : ∫ ω, ⟪v ω, ξ k t ω⟫ ∂μ = 0 :=
      (hξ.isMartingaleDifference k).integral_inner_left_eq_zero hv_meas hv_L2 (hξ.memLp k t)
    have hpt_next : ∀ ω : Ω,
        ‖localIter gradF ξ w e α_r η_r k (t + 1) ω - w ω‖ ^ 2 =
          (‖v ω‖ ^ 2 - 2 * η_r * ⟪v ω, ξ k t ω⟫) + η_r ^ 2 * ‖ξ k t ω‖ ^ 2 := fun ω ↦ by
      have hrew : localIter gradF ξ w e α_r η_r k (t + 1) ω - w ω =
          v ω - η_r • ξ k t ω := by
        dsimp only [v, u, wt]; rw [localIter_succ, smul_add]; abel
      rw [hrew, norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg hη, mul_pow]
      ring
    have hint_split :
        ∫ ω, ‖localIter gradF ξ w e α_r η_r k (t + 1) ω - w ω‖ ^ 2 ∂μ =
          ∫ ω, ‖v ω‖ ^ 2 ∂μ + η_r ^ 2 * ∫ ω, ‖ξ k t ω‖ ^ 2 ∂μ := by
      simp_rw [hpt_next]
      rw [integral_add (f := fun ω ↦ ‖v ω‖ ^ 2 - 2 * η_r * ⟪v ω, ξ k t ω⟫)
          (hint_v.sub (hint_inner.const_mul (2 * η_r))) (hint_ξ.const_mul (η_r ^ 2)),
        integral_sub (f := fun ω ↦ ‖v ω‖ ^ 2) (g := fun ω ↦ 2 * η_r * ⟪v ω, ξ k t ω⟫)
          hint_v (hint_inner.const_mul (2 * η_r)),
        integral_const_mul, integral_const_mul, hcross, mul_zero, sub_zero]
    have hv_le : ∫ ω, ‖v ω‖ ^ 2 ∂μ ≤
        A * (∫ ω, ‖u ω‖ ^ 2 ∂μ) + (2 + 4 * (T : ℝ)) * η_r ^ 2 * (∫ ω, ‖gradF k (w ω)‖ ^ 2 ∂μ) := by
      calc
        ∫ ω, ‖v ω‖ ^ 2 ∂μ
          ≤ ∫ ω, (A * ‖u ω‖ ^ 2 + (2 + 4 * (T : ℝ)) * η_r ^ 2 * ‖gradF k (w ω)‖ ^ 2) ∂μ :=
            integral_mono hint_v
              ((hint_u.const_mul A).add (hint_gw.const_mul ((2 + 4 * (T : ℝ)) * η_r ^ 2)))
              fun ω ↦ norm_local_step_no_noise_sq_le (hf k) hT hη hηLT (wt ω) (w ω)
        _ = A * (∫ ω, ‖u ω‖ ^ 2 ∂μ) +
              (2 + 4 * (T : ℝ)) * η_r ^ 2 * (∫ ω, ‖gradF k (w ω)‖ ^ 2 ∂μ) := by
            rw [integral_add (hint_u.const_mul A)
                (hint_gw.const_mul ((2 + 4 * (T : ℝ)) * η_r ^ 2)),
              integral_const_mul, integral_const_mul]
    have hξ_le := mul_le_mul_of_nonneg_left (hξ.integral_norm_sq_le k t) (sq_nonneg η_r)
    rw [hint_split]
    linarith
  have havg := avg_fin_linear_le hK hclient
  have hhet_int := avg_integral_norm_gradF_sq_le (ℱ.le 0) hf hHet hw_meas hw_L2
  have hcoeff : 0 ≤ (2 + 4 * (T : ℝ)) * η_r ^ 2 := by positivity
  nlinarith

/-- **Local-model drift bound under SA-PEF**: for $K > 0$, $T \ge 1$, $0 \le \eta_r \le
\frac{1}{8LT}$, and every local step $t \le T$, the client-averaged expected squared drift from the
round-start model $w$ satisfies
$\frac{1}{K}\sum_{k=1}^K \int \|w_{r+1/2, t}^{(k)} - w\|^2 \, d\mu \le 12 \eta_r^2 T \sigma^2 +
168 \eta_r^2 T^2 \nu^2 + 36 \eta_r^2 T^2 \beta^2 \int \|\nabla f(w)\|^2 \, d\mu + 3 \alpha_r^2
\int \bar{E}_r \, d\mu$. -/
theorem local_model_drift_le [CompleteSpace E] [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ β ν : ℝ} {T : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hK : 0 < K) (hT : 1 ≤ T)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    (hHet : IsGradientDissimilar gradF β ν)
    {w : Ω → E} {e : Fin K → Ω → E}
    (hw_meas : StronglyMeasurable[ℱ 0] w) (hw_L2 : MemLp w 2 μ)
    (he_meas : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r : ℝ) {η_r : ℝ} (hη : 0 ≤ η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8)
    {t : ℕ} (ht : t ≤ T) :
    (K : ℝ)⁻¹ * ∑ k : Fin K,
        ∫ ω, ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2 ∂μ ≤
      12 * η_r ^ 2 * (T : ℝ) * σ ^ 2 +
      168 * η_r ^ 2 * (T : ℝ) ^ 2 * ν ^ 2 +
      36 * η_r ^ 2 * (T : ℝ) ^ 2 * β ^ 2 * (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) +
      3 * α_r ^ 2 * (∫ ω, avgResidualEnergy e ω ∂μ) := by
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hL : 0 ≤ L := (hf ⟨0, hK⟩).nonneg
  let D : ℕ → ℝ := fun s ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
    ∫ ω, ‖localIter gradF ξ w e α_r η_r k s ω - w ω‖ ^ 2 ∂μ
  set A : ℝ := 1 + 1 / (2 * (T : ℝ)) + 2 * η_r ^ 2 * L ^ 2
  set G : ℝ := ∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ
  set B : ℝ := (2 + 4 * (T : ℝ)) * η_r ^ 2 * (β ^ 2 * G + ν ^ 2) + η_r ^ 2 * σ ^ 2
  have hG_nonneg : 0 ≤ G := integral_nonneg fun ω ↦ sq_nonneg _
  have hB_nonneg : 0 ≤ B := by dsimp only [B]; positivity
  have hA_gt_one : 1 < A := by
    dsimp only [A]
    have : (0 : ℝ) < 1 / (2 * (T : ℝ)) + 2 * η_r ^ 2 * L ^ 2 := by positivity
    linarith
  have hD0_eq : D 0 = α_r ^ 2 * (∫ ω, avgResidualEnergy e ω ∂μ) := by
    dsimp only [D]
    have hpt : ∀ k : Fin K, ∀ ω : Ω,
        ‖localIter gradF ξ w e α_r η_r k 0 ω - w ω‖ ^ 2 = α_r ^ 2 * ‖e k ω‖ ^ 2 := fun k ω ↦ by
      rw [localIter_zero, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hpt, integral_const_mul, ← Finset.mul_sum, integral_avgResidualEnergy_eq he_L2]
    ring
  have hD0_nonneg : 0 ≤ D 0 := by
    rw [hD0_eq]
    exact mul_nonneg (sq_nonneg α_r) (integral_nonneg fun ω ↦ avgResidualEnergy_nonneg e ω)
  have hunroll : D t ≤ A ^ t * D 0 + ((A ^ t - 1) / (A - 1)) * B :=
    unroll_linear_recurrence hA_gt_one fun s _ ↦ by
      simpa only [D, A, B, G, add_assoc] using
        local_drift_step_le hK hT hf hξ hHet hw_meas hw_L2 he_meas he_L2 α_r hη hηLT s
  have hAt3 : A ^ t ≤ 3 := drift_rate_pow_le_three hT ht hL hη hηLT
  have hgeom6T : (A ^ t - 1) / (A - 1) ≤ 6 * (T : ℝ) :=
    drift_geom_series_le_six_mul hT ht hL hη hηLT
  have hDt_le : D t ≤ 3 * D 0 + 6 * (T : ℝ) * B := by
    calc
      D t ≤ A ^ t * D 0 + ((A ^ t - 1) / (A - 1)) * B := hunroll
      _ ≤ 3 * D 0 + 6 * (T : ℝ) * B :=
        add_le_add (mul_le_mul_of_nonneg_right hAt3 hD0_nonneg)
          (mul_le_mul_of_nonneg_right hgeom6T hB_nonneg)
  have hB_loosen : 6 * (T : ℝ) * B ≤
      12 * η_r ^ 2 * (T : ℝ) * σ ^ 2 +
      168 * η_r ^ 2 * (T : ℝ) ^ 2 * ν ^ 2 +
      36 * η_r ^ 2 * (T : ℝ) ^ 2 * β ^ 2 * G := by
    dsimp only [B]
    have hT_le_sq : (T : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
    have hσ_term : 6 * (T : ℝ) * (η_r ^ 2 * σ ^ 2) ≤ 12 * η_r ^ 2 * (T : ℝ) * σ ^ 2 := by
      have : 0 ≤ η_r ^ 2 * (T : ℝ) * σ ^ 2 := by positivity
      linarith
    have hβ_term : 6 * (T : ℝ) * (2 + 4 * (T : ℝ)) * η_r ^ 2 * (β ^ 2 * G) ≤
        36 * η_r ^ 2 * (T : ℝ) ^ 2 * β ^ 2 * G := by
      have : 0 ≤ η_r ^ 2 * β ^ 2 * G := by positivity
      nlinarith
    have hν_term : 6 * (T : ℝ) * (2 + 4 * (T : ℝ)) * η_r ^ 2 * ν ^ 2 ≤
        168 * η_r ^ 2 * (T : ℝ) ^ 2 * ν ^ 2 := by
      have : 0 ≤ η_r ^ 2 * ν ^ 2 := by positivity
      nlinarith
    linarith
  rw [hD0_eq] at hDt_le
  linarith

/-- Specialization of `local_model_drift_le` to deterministic round-start model $w_r \in E$ and
deterministic client residuals $e_r : \mathrm{Fin}\,K \to E$ (corresponding to conditioning on the
round-$r$ initial filtration). -/
theorem local_model_drift_const_le [CompleteSpace E] [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ β ν : ℝ} {T : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hK : 0 < K) (hT : 1 ≤ T)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    (hHet : IsGradientDissimilar gradF β ν)
    (w_r : E) (e_r : Fin K → E)
    (α_r : ℝ) {η_r : ℝ} (hη : 0 ≤ η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8)
    {t : ℕ} (ht : t ≤ T) :
    (K : ℝ)⁻¹ * ∑ k : Fin K,
        ∫ ω, ‖localIter gradF ξ (fun _ ↦ w_r) (fun k _ ↦ e_r k) α_r η_r k t ω - w_r‖ ^ 2 ∂μ ≤
      12 * η_r ^ 2 * (T : ℝ) * σ ^ 2 +
      168 * η_r ^ 2 * (T : ℝ) ^ 2 * ν ^ 2 +
      36 * η_r ^ 2 * (T : ℝ) ^ 2 * β ^ 2 * ‖globalGrad gradF w_r‖ ^ 2 +
      3 * α_r ^ 2 * ((K : ℝ)⁻¹ * ∑ k : Fin K, ‖e_r k‖ ^ 2) := by
  have h := local_model_drift_le hK hT hf hξ hHet
    (w := fun _ ↦ w_r) (e := fun k _ ↦ e_r k)
    stronglyMeasurable_const (memLp_const w_r)
    (fun _ ↦ stronglyMeasurable_const) (fun k ↦ memLp_const (e_r k))
    α_r hη hηLT ht
  simpa [avgResidualEnergy_def, integral_const, probReal_univ] using h

/-- Summed local-model drift bound across an entire inner loop of $T$ local steps:
$\frac{1}{K}\sum_{k=1}^K \sum_{t=0}^{T-1} \int \|w_{r+1/2, t}^{(k)} - w\|^2 \, d\mu \le 12 \eta_r^2
T^2 \sigma^2 + 168 \eta_r^2 T^3 \nu^2 + 36 \eta_r^2 T^3 \beta^2 \int \|\nabla f(w)\|^2 \, d\mu +
3 T \alpha_r^2 \int \bar{E}_r \, d\mu$. -/
theorem sum_local_model_drift_le [CompleteSpace E] [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ β ν : ℝ} {T : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hK : 0 < K) (hT : 1 ≤ T)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    (hHet : IsGradientDissimilar gradF β ν)
    {w : Ω → E} {e : Fin K → Ω → E}
    (hw_meas : StronglyMeasurable[ℱ 0] w) (hw_L2 : MemLp w 2 μ)
    (he_meas : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r : ℝ) {η_r : ℝ} (hη : 0 ≤ η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8) :
    (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ t ∈ Finset.range T,
        ∫ ω, ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2 ∂μ ≤
      12 * η_r ^ 2 * (T : ℝ) ^ 2 * σ ^ 2 +
      168 * η_r ^ 2 * (T : ℝ) ^ 3 * ν ^ 2 +
      36 * η_r ^ 2 * (T : ℝ) ^ 3 * β ^ 2 * (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) +
      3 * (T : ℝ) * α_r ^ 2 * (∫ ω, avgResidualEnergy e ω ∂μ) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  calc
    ∑ t ∈ Finset.range T, (K : ℝ)⁻¹ * ∑ k : Fin K,
        ∫ ω, ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2 ∂μ
      ≤ ∑ _t ∈ Finset.range T,
          (12 * η_r ^ 2 * (T : ℝ) * σ ^ 2 +
            168 * η_r ^ 2 * (T : ℝ) ^ 2 * ν ^ 2 +
            36 * η_r ^ 2 * (T : ℝ) ^ 2 * β ^ 2 * (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) +
            3 * α_r ^ 2 * (∫ ω, avgResidualEnergy e ω ∂μ)) :=
        Finset.sum_le_sum fun t ht ↦
          local_model_drift_le hK hT hf hξ hHet hw_meas hw_L2 he_meas he_L2 α_r hη hηLT
            (Nat.le_of_lt (Finset.mem_range.mp ht))
    _ = 12 * η_r ^ 2 * (T : ℝ) ^ 2 * σ ^ 2 +
        168 * η_r ^ 2 * (T : ℝ) ^ 3 * ν ^ 2 +
        36 * η_r ^ 2 * (T : ℝ) ^ 3 * β ^ 2 * (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) +
        3 * (T : ℝ) * α_r ^ 2 * (∫ ω, avgResidualEnergy e ω ∂μ) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Deterministic round-start specialization of `sum_local_model_drift_le`. -/
theorem sum_local_model_drift_const_le [CompleteSpace E] [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ β ν : ℝ} {T : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hK : 0 < K) (hT : 1 ≤ T)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    (hHet : IsGradientDissimilar gradF β ν)
    (w_r : E) (e_r : Fin K → E)
    (α_r : ℝ) {η_r : ℝ} (hη : 0 ≤ η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8) :
    (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ t ∈ Finset.range T,
        ∫ ω, ‖localIter gradF ξ (fun _ ↦ w_r) (fun k _ ↦ e_r k) α_r η_r k t ω - w_r‖ ^ 2 ∂μ ≤
      12 * η_r ^ 2 * (T : ℝ) ^ 2 * σ ^ 2 +
      168 * η_r ^ 2 * (T : ℝ) ^ 3 * ν ^ 2 +
      36 * η_r ^ 2 * (T : ℝ) ^ 3 * β ^ 2 * ‖globalGrad gradF w_r‖ ^ 2 +
      3 * (T : ℝ) * α_r ^ 2 * ((K : ℝ)⁻¹ * ∑ k : Fin K, ‖e_r k‖ ^ 2) := by
  have h := sum_local_model_drift_le hK hT hf hξ hHet
    (w := fun _ ↦ w_r) (e := fun k _ ↦ e_r k)
    stronglyMeasurable_const (memLp_const w_r)
    (fun _ ↦ stronglyMeasurable_const) (fun k ↦ memLp_const (e_r k))
    α_r hη hηLT
  simpa [avgResidualEnergy_def, integral_const, probReal_univ] using h

end LocalModelDrift

end Papers.arxiv_2601_20738
end
