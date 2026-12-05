module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Hofgard, Asaf Cohen, Mathieu
   Laurière, "Operator Learning for Families of Finite-State Mean-Field Games",
   arXiv:2602.13169 (v1), https://arxiv.org/abs/2602.13169v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13169.ReLUGeneralization

import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Counterexamples for Weight-Budget Scaling and Unclamped Approximate ERMs

This module formalizes compiling counterexamples establishing the sharpness of the two-sided weight
scaling $K = \Theta(n^{(d + 1)/(2d + 6)})$ and post-training output clamping $\pi_B$ in
Proposition 4.4 (`prop:jiao-generalization-unregularized`) of `arXiv:2602.13169v1`.

## Main declarations

- `Papers.arxiv_2602_13169.uniformUnitCubeMeasure`,
  `Papers.arxiv_2602_13169.underscaled_K_excess_risk_lower_bound`,
  `Papers.arxiv_2602_13169.underscaled_K_generalization_counterexample`: uniform measure on
  $[0, 1]^d$ and proof that $K = 1 \le n^{(d + 1)/(2d + 6)}$ leaves squared $L^2$ error at least
  $1 / 32$ for $\Phi(x) = 2 x_0$, violating any $O(n^{-1/(d + 3)} \log n)$ decay.
- `Papers.arxiv_2602_13169.bernoulliCubeMeasure`,
  `Papers.arxiv_2602_13169.unclamped_erm_excess_risk_counterexample`: symmetric two-point
  Bernoulli measure on $[0, 1]^d$ and proof that without output clamping $\pi_B$, an
  $\varepsilon_{\mathrm{opt}}$-approximate ERM in $\mathcal{NN}(W, L, K)$ with
  $K = \Theta(n^{(d + 1)/(2d + 6)})$ can incur non-vanishing expected excess risk bounded away from
  zero for all $n \ge 2$.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2602_13169

open NeuralNetwork (relu relu_def relu_zero relu_nonneg relu_eq_self_of_nonneg
  relu_eq_zero_of_nonpos relu_mul_of_nonneg)

private theorem exists_nat_rpow_neg_mul_log_lt {d : ℕ} {C_tilde c₀ : ℝ}
    (hC : 0 < C_tilde) (hc₀ : 0 < c₀) :
    ∃ n : ℕ, 2 ≤ n ∧
      C_tilde * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) * Real.log (n : ℝ) < c₀ := by
  let p : ℝ := 2 * ((d : ℝ) + 3)
  have hp_pos : 0 < p := by dsimp [p]; positivity
  let N₀ : ℕ := max 2 (⌈(p * C_tilde / c₀) ^ p⌉₊ + 1)
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
  have hgt_pow : (p * C_tilde / c₀) ^ p < (N₀ : ℝ) := by
    have h1 : (p * C_tilde / c₀) ^ p < ((⌈(p * C_tilde / c₀) ^ p⌉₊ : ℝ) + 1) :=
      (Nat.le_ceil _).trans_lt (lt_add_one _)
    exact h1.trans_le (by exact_mod_cast le_max_right 2 (⌈(p * C_tilde / c₀) ^ p⌉₊ + 1))
  have hgt_rpow : p * C_tilde / c₀ < (N₀ : ℝ) ^ p⁻¹ := by
    have h1 := Real.rpow_lt_rpow (by positivity) hgt_pow (inv_pos.mpr hp_pos)
    rwa [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one] at h1
  have hlog_le : Real.log (N₀ : ℝ) ≤ p * (N₀ : ℝ) ^ p⁻¹ := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN₀_pos p⁻¹)
    rw [Real.log_rpow hN₀_pos p⁻¹] at h1
    have h2 : p⁻¹ * Real.log (N₀ : ℝ) ≤ (N₀ : ℝ) ^ p⁻¹ := by linarith
    exact (div_le_iff₀' hp_pos).mp (by rw [div_eq_inv_mul]; exact h2)
  refine ⟨N₀, le_max_left 2 _, ?_⟩
  calc C_tilde * (N₀ : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) * Real.log (N₀ : ℝ)
      ≤ C_tilde * (N₀ : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) * (p * (N₀ : ℝ) ^ p⁻¹) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = p * C_tilde * (N₀ : ℝ) ^ (-p⁻¹) := by
        rw [show C_tilde * (N₀ : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) * (p * (N₀ : ℝ) ^ p⁻¹) =
          p * C_tilde * ((N₀ : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) * (N₀ : ℝ) ^ p⁻¹) by ring,
          ← Real.rpow_add hN₀_pos]
        congr 2; dsimp only [p]; have hd3 : (d : ℝ) + 3 ≠ 0 := by positivity
        field_simp [hd3]; ring
    _ < c₀ := by
        rw [Real.rpow_neg hN₀_pos.le, ← div_eq_mul_inv]
        exact (div_lt_iff₀ (Real.rpow_pos_of_pos hN₀_pos p⁻¹)).mpr
          (((div_lt_iff₀ hc₀).mp hgt_rpow).trans_eq (mul_comm _ _))

/-- Uniform Lebesgue probability measure on the unit cube $[0, 1]^d$. -/
def uniformUnitCubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d ↦ Measure.restrict volume (Set.Icc (0 : ℝ) 1))

private instance isProbabilityMeasure_restrict_Icc_zero_one :
    IsProbabilityMeasure (Measure.restrict (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

instance isProbabilityMeasure_uniformUnitCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformUnitCubeMeasure d) := by
  change IsProbabilityMeasure (Measure.pi fun _ : Fin d ↦ Measure.restrict volume (Set.Icc 0 1))
  infer_instance

theorem uniformUnitCubeMeasure_compl_unitCube (d : ℕ) :
    uniformUnitCubeMeasure d (unitCube d)ᶜ = 0 := by
  rw [prob_compl_eq_zero_iff (measurableSet_unitCube d)]
  have heq : unitCube d = Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp [mem_unitCube_iff, Pi.le_def, forall_and]
  rw [heq, uniformUnitCubeMeasure, Measure.pi_pi]
  exact Finset.prod_eq_one fun _ _ ↦ by
    rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]; norm_num

private theorem measurePreserving_sub_one_restrict_Icc :
    MeasurePreserving (fun t : ℝ ↦ 1 - t)
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1))
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) := by
  have hf_meas : Measurable (fun t : ℝ ↦ 1 - t) := measurable_const.sub measurable_id
  refine ⟨hf_meas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hf_meas hs, Measure.restrict_apply (hf_meas hs), Measure.restrict_apply hs]
  have hset : (fun t : ℝ ↦ 1 - t) ⁻¹' s ∩ Set.Icc (0 : ℝ) 1 =
      (fun t : ℝ ↦ 1 - t) ⁻¹' (s ∩ Set.Icc (0 : ℝ) 1) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun ⟨ht, h0, h1⟩ ↦ ⟨ht, by linarith, by linarith⟩,
      fun ⟨ht, h0, h1⟩ ↦ ⟨ht, by linarith, by linarith⟩⟩
  rw [hset, ← Measure.map_apply hf_meas (hs.inter measurableSet_Icc),
    (Measure.measurePreserving_sub_left volume (1 : ℝ)).map_eq]

/-- Underscaled weight-budget lower bound: for $\Phi(x) = 2 x_0 \in \mathcal{C}^{0, 1}([0, 1]^d)$
under the uniform measure on $[0, 1]^d$, every network $\Psi \in \mathcal{NN}(W, L, 1)$ (regardless
of width $W$ and depth $L$) has squared $L^2$ error at least $1 / 32$. -/
theorem underscaled_K_excess_risk_lower_bound {d : ℕ} (hd : 1 ≤ d) (W L : ℕ)
    {Ψ : ReLUNetwork d 1 L} (hΨ : InNNClass Ψ W 1) :
    1 / 32 ≤ populationSqRisk (fun x ↦ Ψ.evalEuclidean (WithLp.toLp 2 x))
      (fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * x ⟨0, hd⟩)) (uniformUnitCubeMeasure d) := by
  let i₀ : Fin d := ⟨0, hd⟩; let ρ := uniformUnitCubeMeasure d
  let err (x : Fin d → ℝ) : ℝ := (Ψ.eval x 0 - 2 * x i₀) ^ 2
  have herr_int : Integrable err ρ := by
    refine Integrable.of_bound ((((continuous_apply 0).comp Ψ.continuous_eval).sub
      (continuous_const.mul (continuous_apply i₀))).pow 2).aestronglyMeasurable 9 ?_
    filter_upwards [ae_mem_unitCube (uniformUnitCubeMeasure_compl_unitCube d)] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), show (9 : ℝ) = 3 ^ 2 by norm_num, ← sq_abs]
    rw [inNNClass_def] at hΨ
    have h1 := (Ψ.abs_eval_le_weightNormProd_of_abs_le_one
      (fun r ↦ abs_le_one_of_mem_unitCube hx r) 0).trans hΨ.2
    have h2 : |2 * x i₀| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg zero_le_two]
      exact mul_le_of_le_one_right zero_le_two (abs_le_one_of_mem_unitCube hx i₀)
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
  have hτ_meas : Measurable (fun (x : Fin d → ℝ) j ↦ if j = i₀ then 1 - x j else x j) :=
    Measurable.of_eval fun j ↦ by
      by_cases hj : j = i₀
      · simp only [hj, ↓reduceIte]; exact measurable_const.sub (measurable_pi_apply i₀)
      · simp only [hj, ↓reduceIte]; exact measurable_pi_apply j
  let τEquiv : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
    { toFun := fun x j ↦ if j = i₀ then 1 - x j else x j
      invFun := fun x j ↦ if j = i₀ then 1 - x j else x j
      left_inv := fun x ↦ by ext j; by_cases hj : j = i₀ <;> simp [hj]
      right_inv := fun x ↦ by ext j; by_cases hj : j = i₀ <;> simp [hj]
      measurable_toFun := hτ_meas, measurable_invFun := hτ_meas }
  have hmp_τ : MeasurePreserving τEquiv ρ ρ := by
    have hfun : (τEquiv : (Fin d → ℝ) → (Fin d → ℝ)) =
        fun x j ↦ (if j = i₀ then fun t : ℝ ↦ 1 - t else id) (x j) := by
      ext x j; by_cases hj : j = i₀ <;> simp [τEquiv, hj]
    rw [hfun]; dsimp only [ρ, uniformUnitCubeMeasure]
    refine MeasureTheory.measurePreserving_pi _ _ fun j ↦ ?_
    by_cases hj : j = i₀
    · simp only [hj, ↓reduceIte]; exact measurePreserving_sub_one_restrict_Icc
    · simp only [hj, ↓reduceIte]; exact MeasurePreserving.id _
  let S₀ : Set (Fin d → ℝ) :=
    Set.univ.pi fun j ↦ if j = i₀ then Set.Icc (0 : ℝ) (1 / 4) else Set.Icc (0 : ℝ) 1
  let S₁ : Set (Fin d → ℝ) :=
    Set.univ.pi fun j ↦ if j = i₀ then Set.Icc (3 / 4 : ℝ) 1 else Set.Icc (0 : ℝ) 1
  have hmS₀ : MeasurableSet S₀ := MeasurableSet.univ_pi fun j ↦ by
    by_cases hj : j = i₀ <;> simp [hj, measurableSet_Icc]
  have hmS₁ : MeasurableSet S₁ := MeasurableSet.univ_pi fun j ↦ by
    by_cases hj : j = i₀ <;> simp [hj, measurableSet_Icc]
  have hdisj : Disjoint S₀ S₁ := Set.disjoint_left.mpr fun x hx₀ hx₁ ↦ by
    have h0 : x i₀ ∈ Set.Icc (0 : ℝ) (1 / 4) := by simpa [S₀] using hx₀ i₀ (Set.mem_univ i₀)
    have h1 : x i₀ ∈ Set.Icc (3 / 4 : ℝ) 1 := by simpa [S₁] using hx₁ i₀ (Set.mem_univ i₀)
    linarith [h0.2, h1.1]
  have hpre_τ : τEquiv ⁻¹' S₁ = S₀ := by
    ext x; simp only [S₀, S₁, Set.mem_preimage, Set.mem_univ_pi]; refine forall_congr' fun j ↦ ?_
    by_cases hj : j = i₀
    · have hτj : τEquiv x j = 1 - x j := by simp [τEquiv, hj]
      rw [ite_eq_left hj, ite_eq_left hj, hτj]; simp only [Set.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    · simp [τEquiv, hj]
  have hmeas_S₀ : ρ.real S₀ = 1 / 4 := by
    rw [measureReal_def, show ρ S₀ = ENNReal.ofReal (1 / 4) from ?_,
      ENNReal.toReal_ofReal (by norm_num)]
    dsimp only [ρ, uniformUnitCubeMeasure, S₀]; rw [Measure.pi_pi, Finset.prod_eq_single i₀]
    · simp only [↓reduceIte, Measure.restrict_apply measurableSet_Icc]
      have hinter : Set.Icc (0 : ℝ) (1 / 4) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (1 / 4) := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Icc]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1, by linarith [h.2]⟩⟩
      rw [hinter, Real.volume_Icc]; norm_num
    · intro j _ hj; simp only [hj, ↓reduceIte, Measure.restrict_apply measurableSet_Icc,
        Set.inter_self, Real.volume_Icc]; norm_num
    · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
  have hsum_pt : ∀ x ∈ S₀, 1 / 8 ≤ err x + err (τEquiv x) := fun x hx₀ ↦ by
    rw [inNNClass_def] at hΨ
    have hx_i₀ : x i₀ ∈ Set.Icc (0 : ℝ) (1 / 4) := by simpa [S₀] using hx₀ i₀ (Set.mem_univ i₀)
    have hfold : Finset.univ.fold max 0 (fun j ↦ |x j - τEquiv x j|) ≤ 1 - 2 * x i₀ :=
      (fold_max_zero_le_iff _ _).mpr ⟨by linarith [hx_i₀.2], fun j ↦ by
        by_cases hj : j = i₀
        · have hτj : τEquiv x j = 1 - x j := by simp [τEquiv, hj]
          rw [hτj, hj, show x i₀ - (1 - x i₀) = -(1 - 2 * x i₀) by ring, abs_neg,
            abs_of_nonneg (by linarith [hx_i₀.2])]
        · have hτj : τEquiv x j = x j := by simp [τEquiv, hj]
          rw [hτj, sub_self, abs_zero]; linarith [hx_i₀.2]⟩
    have hlip : |Ψ.eval x 0 - Ψ.eval (τEquiv x) 0| ≤ 1 - 2 * x i₀ :=
      (Ψ.abs_eval_sub_le x (τEquiv x) 0).trans
        ((mul_le_mul_of_nonneg_right hΨ.2 (fold_max_zero_nonneg _ _)).trans
          (by rw [one_mul]; exact hfold))
    have hτ_i₀ : τEquiv x i₀ = 1 - x i₀ := by simp [τEquiv]
    have habs := (abs_le.mp hlip).1
    dsimp only [err]; rw [hτ_i₀]
    nlinarith [hx_i₀.2,
      sq_nonneg ((Ψ.eval x 0 - 2 * x i₀) + (Ψ.eval (τEquiv x) 0 - 2 * (1 - x i₀)))]
  have hpop_eq : populationSqRisk (fun x ↦ Ψ.evalEuclidean (WithLp.toLp 2 x))
      (fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * x i₀)) ρ = ∫ x, err x ∂ρ := by
    rw [populationSqRisk_def]; refine integral_congr_ae (ae_of_all ρ fun x ↦ ?_)
    dsimp only; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    rfl
  have hint_τ : Integrable (fun x ↦ err (τEquiv x)) ρ :=
    (hmp_τ.integrable_comp_emb τEquiv.measurableEmbedding).mpr herr_int
  have hS₁_eq : (∫ x in S₁, err x ∂ρ) = ∫ x in S₀, err (τEquiv x) ∂ρ := by
    have hemb := hmp_τ.setIntegral_preimage_emb τEquiv.measurableEmbedding err S₁
    rw [hpre_τ] at hemb; exact hemb.symm
  rw [hpop_eq]
  calc (1 / 32 : ℝ) = ∫ _x in S₀, (1 / 8 : ℝ) ∂ρ := by
        rw [setIntegral_const, smul_eq_mul, hmeas_S₀]; norm_num
    _ ≤ ∫ x in S₀, (err x + err (τEquiv x)) ∂ρ := setIntegral_mono_on
        (integrableOn_const (hs := (measure_lt_top ρ S₀).ne))
        (herr_int.integrableOn.add hint_τ.integrableOn) hmS₀ hsum_pt
    _ = (∫ x in S₀, err x ∂ρ) + ∫ x in S₁, err x ∂ρ := by
        rw [integral_add herr_int.integrableOn hint_τ.integrableOn, hS₁_eq]
    _ = ∫ x in S₀ ∪ S₁, err x ∂ρ :=
        (setIntegral_union hdisj hmS₁ herr_int.integrableOn herr_int.integrableOn).symm
    _ ≤ ∫ x, err x ∂ρ := setIntegral_le_integral herr_int (ae_of_all ρ fun _ ↦ sq_nonneg _)

/-- Underscaled weight-budget generalization counterexample: taking $K = 1 \le n^{(d+1)/(2d+6)}$,
there exist $n \ge 2$, $\varepsilon_{\mathrm{opt}} > 0$, and a measurable approximate ERM over
$\mathcal{NN}(W, L, 1)$ on $[0, 1]^d$ whose clamped expected excess risk violates
$\widetilde{C} n^{-1/(d + 3)} \log n$. -/
theorem underscaled_K_generalization_counterexample {d : ℕ} (hd : 1 ≤ d) (W L : ℕ)
    {C_tilde : ℝ} (hC : 0 < C_tilde) :
    ∃ (n : ℕ) (ε_opt : ℝ) (Ψ_hat : (Fin n → (Fin d → ℝ)) → ReLUNetwork d 1 L),
      2 ≤ n ∧ 0 < ε_opt ∧ (1 : ℝ) ≤ (n : ℝ) ^ (((d : ℝ) + 1) / (2 * (d : ℝ) + 6)) ∧
      Measurable (fun p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦ (Ψ_hat p.1).eval p.2) ∧
      (∀ S : Fin n → (Fin d → ℝ), IsApproxERM W 1 ε_opt
          (fun i ↦ (S i, WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * S i ⟨0, hd⟩))) (Ψ_hat S)) ∧
      C_tilde * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) * Real.log (n : ℝ) <
        (∫ S, populationSqRisk
            (fun x ↦ clampEuclidean 2 ((Ψ_hat S).evalEuclidean (WithLp.toLp 2 x)))
            (fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * x ⟨0, hd⟩)) (uniformUnitCubeMeasure d)
            ∂Measure.pi (fun _ : Fin n ↦ uniformUnitCubeMeasure d)) - ε_opt := by
  obtain ⟨n, hn, hrate_lt⟩ := exists_nat_rpow_neg_mul_log_lt (d := d) hC
    (by norm_num : (0 : ℝ) < 1 / 64)
  let i₀ : Fin d := ⟨0, hd⟩
  let Φ_eucl (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin 1) :=
    WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * x i₀)
  have hΦ_meas : Measurable Φ_eucl := (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun _ ↦ measurable_const.mul (measurable_pi_apply i₀))
  obtain ⟨Ψ_hat, hΨ_meas, hΨ_erm⟩ := exists_measurable_approxERM (W := W) (L := L) (n := n)
    (K := 1) (ε_opt := 1 / 64) zero_le_one (by norm_num) hΦ_meas
  let ρ := uniformUnitCubeMeasure d
  have hint_pop := integrable_populationSqRisk_clamped (B := 2) zero_le_two hΦ_meas
    ((ae_mem_unitCube (uniformUnitCubeMeasure_compl_unitCube d)).mono fun x hx _ ↦ by
      change |2 * x i₀| ≤ 2; rw [abs_mul, abs_of_nonneg zero_le_two]
      exact mul_le_of_le_one_right zero_le_two (abs_le_one_of_mem_unitCube hx i₀))
    hΨ_meas.aestronglyMeasurable
  have hpt_ge : ∀ S : Fin n → (Fin d → ℝ), 1 / 32 ≤ populationSqRisk
      (fun x ↦ clampEuclidean 2 ((Ψ_hat S).evalEuclidean (WithLp.toLp 2 x))) Φ_eucl ρ := fun S ↦ by
    have hS_in := ((isApproxERM_def W 1 (1 / 64) _ (Ψ_hat S)).mp (hΨ_erm S)).1
    have heq_clamp : populationSqRisk
        (fun x ↦ clampEuclidean 2 ((Ψ_hat S).evalEuclidean (WithLp.toLp 2 x))) Φ_eucl ρ =
        populationSqRisk (fun x ↦ (Ψ_hat S).evalEuclidean (WithLp.toLp 2 x)) Φ_eucl ρ := by
      rw [populationSqRisk_def, populationSqRisk_def]
      refine integral_congr_ae ((ae_mem_unitCube (uniformUnitCubeMeasure_compl_unitCube d)).mono
        fun x hx ↦ ?_)
      rw [inNNClass_def] at hS_in
      have hb1 : |(Ψ_hat S).eval x 0| ≤ 2 :=
        ((Ψ_hat S).abs_eval_le_weightNormProd_of_abs_le_one
          (fun r ↦ abs_le_one_of_mem_unitCube hx r) 0).trans (hS_in.2.trans (by norm_num))
      have heq_x : clampEuclidean 2 ((Ψ_hat S).evalEuclidean (WithLp.toLp 2 x)) =
          (Ψ_hat S).evalEuclidean (WithLp.toLp 2 x) := by
        ext r; rw [Fin.eq_zero r, ofLp_clampEuclidean_apply, ReLUNetwork.ofLp_evalEuclidean,
          clampScalar_eq_self hb1]
      dsimp only; rw [heq_x]
    rw [heq_clamp]; exact underscaled_K_excess_risk_lower_bound hd W L hS_in
  have hint_ge : 1 / 32 ≤ ∫ S, populationSqRisk
      (fun x ↦ clampEuclidean 2 ((Ψ_hat S).evalEuclidean (WithLp.toLp 2 x))) Φ_eucl ρ
      ∂Measure.pi (fun _ : Fin n ↦ ρ) :=
    (by simp : (1 / 32 : ℝ) = ∫ _S, (1 / 32 : ℝ) ∂Measure.pi (fun _ : Fin n ↦ ρ)).trans_le
      (integral_mono (integrable_const _) hint_pop hpt_ge)
  exact ⟨n, 1 / 64, Ψ_hat, hn, by norm_num,
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity),
    hΨ_meas, hΨ_erm, by linarith⟩

/-- Symmetric two-point Bernoulli probability measure
$\frac{1}{2}\delta_0 + \frac{1}{2}\delta_{\mathbf{1}}$ supported on $[0, 1]^d$. -/
def bernoulliCubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ ↦ 1)

instance isProbabilityMeasure_bernoulliCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (bernoulliCubeMeasure d) :=
  ⟨by
    simp only [bernoulliCubeMeasure, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩

theorem bernoulliCubeMeasure_compl_unitCube (d : ℕ) :
    bernoulliCubeMeasure d (unitCube d)ᶜ = 0 := by
  have h0 : (0 : Fin d → ℝ) ∉ (unitCube d)ᶜ := not_not.mpr (zero_mem_unitCube d)
  have h1 : (fun _ : Fin d ↦ (1 : ℝ)) ∉ (unitCube d)ᶜ :=
    not_not.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩
  simp [bernoulliCubeMeasure, h0, h1]

private theorem populationSqRisk_zero_bernoulliCubeMeasure {d L : ℕ} (Ψ : ReLUNetwork d 1 L) :
    populationSqRisk (fun x ↦ Ψ.evalEuclidean (WithLp.toLp 2 x)) 0 (bernoulliCubeMeasure d) =
      ((Ψ.eval 0 0) ^ 2 + (Ψ.eval (fun _ ↦ 1) 0) ^ 2) / 2 := by
  rw [populationSqRisk_def]
  let g (x : Fin d → ℝ) : ℝ := ‖Ψ.evalEuclidean (WithLp.toLp 2 x) - 0‖ ^ 2
  have hg_cont : Continuous g := (continuous_norm.comp
    ((Ψ.continuous_evalEuclidean.comp (PiLp.continuous_toLp 2 _)).sub continuous_const)).pow 2
  change ∫ x, g x ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac 0 +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ ↦ 1)) = _
  have hi0 : Integrable g ((2⁻¹ : ℝ≥0∞) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hi1 : Integrable g ((2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ ↦ 1)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [integral_add_measure hi0 hi1, integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hg_cont.stronglyMeasurable, integral_dirac' _ _ hg_cont.stronglyMeasurable]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, g, sub_zero,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  change 2⁻¹ * (Ψ.eval 0 0) ^ 2 + 2⁻¹ * (Ψ.eval (fun _ ↦ 1) 0) ^ 2 = _; ring

private def indicatorNeuronNet (d L' : ℕ) (i₀ : Fin d) (negate : Bool) (amp : ℝ) :
    ReLUNetwork d 1 (L' + 1) where
  hiddenWidths := fun _ ↦ 1
  weights := Fin.cases
    (fun _ col ↦ if col.val = i₀.val then (if negate then -1 else 1) else 0) (fun _ _ _ ↦ 1)
  biases := Fin.cases (fun _ ↦ if negate then 1 else 0) (fun _ _ ↦ 0)
  outWeight := fun _ _ ↦ amp

private theorem indicatorNeuronNet_eval (d L' : ℕ) (i₀ : Fin d) (negate : Bool) (amp : ℝ)
    (x : Fin d → ℝ) :
    (indicatorNeuronNet d L' i₀ negate amp).eval x 0 =
      amp * relu (if negate then 1 - x i₀ else x i₀) := by
  let N := indicatorNeuronNet d L' i₀ negate amp
  have hhid : ∀ (k : ℕ) (hk : k < L' + 1),
      N.evalHidden (Fin.succ ⟨k, hk⟩) x ⟨0, Nat.zero_lt_one⟩ =
        relu (if negate then 1 - x i₀ else x i₀) := by
    intro k; induction k with
    | zero =>
      intro hk
      have h0 : N.evalHidden (Fin.succ ⟨0, hk⟩) x ⟨0, Nat.zero_lt_one⟩ =
          relu ((∑ col : Fin d,
            (if col.val = i₀.val then (if negate then (-1 : ℝ) else 1) else 0) * x col) +
            (if negate then 1 else 0)) := rfl
      rw [h0, Finset.sum_eq_single i₀
        (fun col _ hne ↦ by simp [Fin.ext_iff.not.mp hne])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      cases negate <;> simp [sub_eq_add_neg, add_comm]
    | succ k ih =>
      intro hk
      let s : Fin (L' + 1) := ⟨k + 1, hk⟩
      have hstep : N.evalHidden s.succ x ⟨0, Nat.zero_lt_one⟩ =
          relu ((∑ col : Fin 1, (1 : ℝ) *
            N.evalHidden s.castSucc x ⟨col.val, col.isLt⟩) + 0) := rfl
      have hs_eq : N.evalHidden s.castSucc x ⟨0, Nat.zero_lt_one⟩ =
          N.evalHidden (Fin.succ ⟨k, by omega⟩) x ⟨0, Nat.zero_lt_one⟩ := rfl
      have hsucc_eq : (Fin.succ ⟨k + 1, hk⟩ : Fin (L' + 2)) = s.succ := rfl
      change N.evalHidden s.succ x ⟨0, Nat.zero_lt_one⟩ = _
      rw [hstep, Fin.sum_univ_one, one_mul, add_zero]
      change relu (N.evalHidden s.castSucc x ⟨0, Nat.zero_lt_one⟩) = _
      rw [hs_eq, ih (by omega), relu_eq_self_of_nonneg (relu_nonneg _)]
  rw [ReLUNetwork.eval_apply]
  have hlast : Fin.last (L' + 1) = Fin.succ ⟨L', Nat.lt_succ_self L'⟩ := by
    ext; simp [Fin.last]
  have hev : (∑ col : Fin (layerDim d N.hiddenWidths (Fin.last (L' + 1))),
        N.outWeight 0 col * N.evalHidden (Fin.last (L' + 1)) x col) =
      amp * N.evalHidden (Fin.succ ⟨L', Nat.lt_succ_self L'⟩) x ⟨0, Nat.zero_lt_one⟩ := by
    let e : Fin 1 ≃ Fin (layerDim d N.hiddenWidths (Fin.last (L' + 1))) :=
      (Fin.castOrderIso rfl).toEquiv
    rw [← e.sum_comp, Fin.sum_univ_one]
    have hw : N.outWeight 0 (e 0) = amp := rfl
    rw [hw]; congr 1
  rw [hev]; exact congrArg (amp * ·) (hhid L' (Nat.lt_succ_self L'))

private theorem indicatorNeuronNet_inNNClass {d W L' : ℕ} (hW : 1 ≤ W) (i₀ : Fin d)
    (negate : Bool) {amp K : ℝ} (hamp0 : 0 ≤ amp) (hampK : amp ≤ K / 2) :
    InNNClass (indicatorNeuronNet d L' i₀ negate amp) W K := by
  rw [inNNClass_def]; refine ⟨?_, ?_⟩
  · rw [ReLUNetwork.width_def]; change Finset.univ.sup (fun _ : Fin (L' + 1) ↦ 1) ≤ W
    exact Finset.sup_le fun _ _ ↦ hW
  · have haug0 : (indicatorNeuronNet d L' i₀ negate amp).augRowNorm 0 ≤ 2 := by
      rw [ReLUNetwork.augRowNorm_def]
      refine (fold_max_zero_le_iff _ 2).mpr ⟨zero_le_two, fun _ ↦ ?_⟩
      change (∑ col : Fin d, |if col.val = i₀.val then (if negate then (-1 : ℝ) else 1) else 0|) +
          |if negate then (1 : ℝ) else 0| ≤ 2
      rw [Finset.sum_eq_single i₀
        (fun col _ hne ↦ by simp [Fin.ext_iff.not.mp hne])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]; cases negate <;> norm_num
    have haug_succ : ∀ s : Fin L',
        (indicatorNeuronNet d L' i₀ negate amp).augRowNorm s.succ ≤ 1 := fun s ↦ by
      rw [ReLUNetwork.augRowNorm_def]
      refine (fold_max_zero_le_iff _ 1).mpr ⟨zero_le_one, fun _ ↦ ?_⟩
      change (∑ _col : Fin 1, |(1 : ℝ)|) + |(0 : ℝ)| ≤ 1; simp
    have hout : (indicatorNeuronNet d L' i₀ negate amp).outRowNorm ≤ amp := by
      rw [ReLUNetwork.outRowNorm_def]; refine (fold_max_zero_le_iff _ amp).mpr ⟨hamp0, fun _ ↦ ?_⟩
      change ∑ _col : Fin 1, |amp| ≤ amp; simp [abs_of_nonneg hamp0]
    rw [ReLUNetwork.weightNormProd_def, Fin.prod_univ_succ,
      Finset.prod_eq_one fun s _ ↦ max_eq_right (haug_succ s), mul_one]
    exact (mul_le_mul hout (max_le haug0 (by norm_num))
      (le_trans zero_le_one (le_max_right _ 1)) hamp0).trans (by linarith)

private def boolSignSum (n : ℕ) (σ : Fin n → Bool) : ℝ := ∑ i : Fin n, if σ i then (1 : ℝ) else -1

private theorem avg_bool_const_one (m : ℕ) :
    (2 : ℝ)⁻¹ ^ m * (∑ _τ : Fin m → Bool, (1 : ℝ)) = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Fintype.card_fin, Finset.prod_const, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_pow]; norm_num

private theorem avg_bool_step {n : ℕ} (F : ℝ → ℝ) :
    (2 : ℝ)⁻¹ ^ (n + 1) * (∑ σ : Fin (n + 1) → Bool, F (boolSignSum (n + 1) σ)) =
      (2 : ℝ)⁻¹ ^ n *
        ∑ τ : Fin n → Bool, (F (boolSignSum n τ - 1) + F (boolSignSum n τ + 1)) / 2 := by
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) := Fin.consEquiv (fun _ ↦ Bool)
  have hsum : (∑ σ : Fin (n + 1) → Bool, F (boolSignSum (n + 1) σ)) =
      ∑ p : Bool × (Fin n → Bool), F ((if p.1 then (1 : ℝ) else -1) + boolSignSum n p.2) := by
    rw [← e.sum_comp]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [boolSignSum, Fin.sum_univ_succ, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  rw [hsum, Fintype.sum_prod_type, Fintype.sum_bool, pow_succ, mul_assoc]; congr 1
  simp only [boolSignSum, ite_true, Bool.false_eq_true, ite_false]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hadd : (2 : ℝ)⁻¹ * (F (1 + ∑ x : Fin n, if τ x then (1 : ℝ) else -1) +
      F (-1 + ∑ x : Fin n, if τ x then (1 : ℝ) else -1)) =
      (F ((∑ i : Fin n, if τ i then (1 : ℝ) else -1) - 1) +
        F ((∑ i : Fin n, if τ i then (1 : ℝ) else -1) + 1)) / 2 := by
    rw [add_comm (1 : ℝ), add_comm (-1 : ℝ), ← sub_eq_add_neg]; ring
  exact hadd

private theorem avg_boolSignSum_sq (n : ℕ) :
    (2 : ℝ)⁻¹ ^ n * (∑ σ : Fin n → Bool, (boolSignSum n σ) ^ 2) = (n : ℝ) := by
  induction n with
  | zero => simp [boolSignSum]
  | succ m ih =>
    rw [avg_bool_step (fun s ↦ s ^ 2)]
    simp_rw [show ∀ τ : Fin m → Bool,
      ((boolSignSum m τ - 1) ^ 2 + (boolSignSum m τ + 1) ^ 2) / 2 = (boolSignSum m τ) ^ 2 + 1
      from fun _ ↦ by ring, Finset.sum_add_distrib, mul_add, ih, avg_bool_const_one]
    push_cast; rfl

private theorem avg_boolSignSum_pow_four_le (n : ℕ) :
    (2 : ℝ)⁻¹ ^ n * (∑ σ : Fin n → Bool, (boolSignSum n σ) ^ 4) ≤ 3 * (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp [boolSignSum]
  | succ m ih =>
    rw [avg_bool_step (fun s ↦ s ^ 4)]
    simp_rw [show ∀ τ : Fin m → Bool,
      ((boolSignSum m τ - 1) ^ 4 + (boolSignSum m τ + 1) ^ 4) / 2 =
        (boolSignSum m τ) ^ 4 + 6 * (boolSignSum m τ) ^ 2 + 1 from fun _ ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    have hsq : (2 : ℝ)⁻¹ ^ m * (6 * ∑ x : Fin m → Bool, (boolSignSum m x) ^ 2) = 6 * (m : ℝ) := by
      rw [← mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ m) 6, mul_assoc, avg_boolSignSum_sq]
    rw [hsq, avg_bool_const_one]; push_cast; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))]

private theorem avg_abs_boolSignSum_ge {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (n : ℝ) / 5 ≤ (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool, |boolSignSum n σ| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set R : ℝ := Real.sqrt (6 * (n : ℝ))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hpoly : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ R * x + x ^ 4 / R ^ 2 := fun x hx ↦ by
    cases le_total x R with
    | inl hle =>
      have h1 : x ^ 2 ≤ R * x := by rw [sq]; exact mul_le_mul_of_nonneg_right hle hx
      have h2 : (0 : ℝ) ≤ x ^ 4 / R ^ 2 := div_nonneg (pow_nonneg hx 4) (sq_nonneg R)
      linarith
    | inr hge =>
      have h1 : x ^ 2 * R ^ 2 ≤ x ^ 4 := by
        nlinarith [pow_le_pow_left₀ hR_pos.le hge 2, sq_nonneg x]
      linarith [(le_div_iff₀ (sq_pos_of_pos hR_pos)).mpr h1, mul_nonneg hR_pos.le hx]
  have hsum_le : (∑ σ : Fin n → Bool, (boolSignSum n σ) ^ 2) ≤
      R * (∑ σ : Fin n → Bool, |boolSignSum n σ|) +
        (∑ σ : Fin n → Bool, (boolSignSum n σ) ^ 4) / R ^ 2 := by
    calc (∑ σ : Fin n → Bool, (boolSignSum n σ) ^ 2)
        = ∑ σ : Fin n → Bool, |boolSignSum n σ| ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm
      _ ≤ ∑ σ : Fin n → Bool, (R * |boolSignSum n σ| + |boolSignSum n σ| ^ 4 / R ^ 2) :=
          Finset.sum_le_sum fun σ _ ↦ hpoly _ (abs_nonneg _)
      _ = R * (∑ σ : Fin n → Bool, |boolSignSum n σ|) +
            (∑ σ : Fin n → Bool, (boolSignSum n σ) ^ 4) / R ^ 2 := by
          simp_rw [show ∀ a : ℝ, |a| ^ 4 = a ^ 4 from fun a ↦ by
            rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  set avgAbs : ℝ := (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool, |boolSignSum n σ|
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n)
  rw [avg_boolSignSum_sq, mul_add, ← mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ n) R, mul_assoc,
    ← mul_div_assoc] at hmul
  have hhalf : 3 * (n : ℝ) ^ 2 / R ^ 2 = (n : ℝ) / 2 := by
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6 * (n : ℝ))]; field_simp [hn_pos.ne']; ring
  have hdiv_le : ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, (boolSignSum n x) ^ 4) / R ^ 2 ≤
      3 * (n : ℝ) ^ 2 / R ^ 2 :=
    div_le_div_of_nonneg_right (avg_boolSignSum_pow_four_le n) (sq_nonneg R)
  have hR_avg : (n : ℝ) / 2 ≤ R * avgAbs := by
    have heq : avgAbs = (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool, |boolSignSum n σ| := rfl
    rw [heq]; linarith
  have hR_le : R ≤ (5 / 2 : ℝ) * Real.sqrt (n : ℝ) := by
    rw [show R = Real.sqrt 6 * Real.sqrt (n : ℝ) from Real.sqrt_mul (by norm_num) (n : ℝ)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have havg_nn : 0 ≤ avgAbs :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have h5 := hR_avg.trans (mul_le_mul_of_nonneg_right hR_le havg_nn)
  have hsq_n := (Real.mul_self_sqrt hn_pos.le).symm
  have hsqrt_pos := Real.sqrt_pos.mpr hn_pos
  nlinarith

/-- **Unclamped approximate-ERM counterexample**: without post-training clamping $\pi_B$, for any
dimension $d \ge 1$, depth $L \ge 1$, balanced scaling $K = c_1 n^{(d + 1)/(2d + 6)}$, width
multiplier $c_W > 0$, and constant $\widetilde{C} > 0$, there exist $n \ge 2$, width
$W \ge c_W K^{(2d + 1)/(2d + 2)}$, optimization tolerance $\varepsilon_{\mathrm{opt}} > 0$, and a
measurable approximate ERM $\widehat{\Psi}_n \in \mathcal{NN}(W, L, K)$ for $\Phi \equiv 0$ under
`bernoulliCubeMeasure d` whose expected excess risk exceeds $\widetilde{C} n^{-1/(d + 3)} \log n$.
-/
theorem unclamped_erm_excess_risk_counterexample {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    {c₁ c_W C_tilde : ℝ} (hc₁ : 0 < c₁) (hc_W : 0 < c_W) (hC : 0 < C_tilde) :
    ∃ (n W : ℕ) (ε_opt : ℝ) (Ψ_hat : (Fin n → (Fin d → ℝ)) → ReLUNetwork d 1 L),
      let K := c₁ * (n : ℝ) ^ (((d : ℝ) + 1) / (2 * (d : ℝ) + 6))
      2 ≤ n ∧ 0 < ε_opt ∧
      c_W * K ^ ((2 * (d : ℝ) + 1) / (2 * (d : ℝ) + 2)) ≤ (W : ℝ) ∧
      Measurable (fun p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦ (Ψ_hat p.1).eval p.2 0) ∧
      (∀ S : Fin n → (Fin d → ℝ), IsApproxERM W K ε_opt (fun i ↦ (S i, 0)) (Ψ_hat S)) ∧
      C_tilde * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) * Real.log (n : ℝ) <
        (∫ S, populationSqRisk (fun x ↦ (Ψ_hat S).evalEuclidean (WithLp.toLp 2 x)) 0
            (bernoulliCubeMeasure d)
            ∂Measure.pi (fun _ : Fin n ↦ bernoulliCubeMeasure d)) - ε_opt := by
  cases L with
  | zero => omega
  | succ L' =>
    let _ := hc_W
    obtain ⟨n, hn, hrate_lt⟩ := exists_nat_rpow_neg_mul_log_lt (d := d) hC
      (div_pos (sq_pos_of_pos hc₁) (by norm_num : (0 : ℝ) < 80))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    let K : ℝ := c₁ * (n : ℝ) ^ (((d : ℝ) + 1) / (2 * (d : ℝ) + 6))
    have hK_pos : 0 < K := by dsimp [K]; positivity
    let W : ℕ := max 1 ⌈c_W * K ^ ((2 * (d : ℝ) + 1) / (2 * (d : ℝ) + 2))⌉₊
    have hW1 : 1 ≤ W := le_max_left 1 _
    have hW_ge : c_W * K ^ ((2 * (d : ℝ) + 1) / (2 * (d : ℝ) + 2)) ≤ (W : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    let ε_opt : ℝ := K ^ 2 / 16
    have hε_pos : 0 < ε_opt := by dsimp [ε_opt]; positivity
    let i₀ : Fin d := ⟨0, hd⟩
    let twoPt (b : Bool) : Fin d → ℝ := if b then (fun _ ↦ 1) else 0
    let pt (σ : Fin n → Bool) : Fin n → (Fin d → ℝ) := fun i ↦ twoPt (σ i)
    have hpt_inj : Function.Injective pt := fun σ₁ σ₂ h ↦ by
      ext i; have hi := congrFun (congrFun h i) i₀
      dsimp only [pt, twoPt] at hi
      cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp_all
    let fracTrue (σ : Fin n → Bool) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, if σ i then (1 : ℝ) else 0
    let mFrac (σ : Fin n → Bool) : ℝ := min (fracTrue σ) (1 - fracTrue σ)
    let ampOf (σ : Fin n → Bool) : ℝ :=
      if mFrac σ = 0 then K / 2 else min (K / 2) (Real.sqrt (ε_opt / mFrac σ))
    let netOfBool (σ : Fin n → Bool) : ReLUNetwork d 1 (L' + 1) :=
      indicatorNeuronNet d L' i₀ (decide (1 - fracTrue σ < fracTrue σ)) (ampOf σ)
    have hfrac_bdd : ∀ σ : Fin n → Bool, 0 ≤ fracTrue σ ∧ fracTrue σ ≤ 1 := fun σ ↦ by
      refine ⟨mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun i _ ↦ ?_),
        (inv_mul_le_iff₀ hn_pos).mpr ?_⟩
      · cases σ i <;> norm_num
      · rw [mul_one]
        exact (Finset.sum_le_sum (g := fun _ : Fin n ↦ (1 : ℝ)) fun i _ ↦ by
          cases σ i <;> norm_num).trans_eq (by simp)
    have hm_bdd : ∀ σ : Fin n → Bool, 0 ≤ mFrac σ ∧ mFrac σ ≤ 1 / 2 := fun σ ↦
      ⟨le_min (hfrac_bdd σ).1 (by linarith [(hfrac_bdd σ).2]),
        by linarith [min_le_left (fracTrue σ) (1 - fracTrue σ),
          min_le_right (fracTrue σ) (1 - fracTrue σ)]⟩
    have hamp_bdd : ∀ σ : Fin n → Bool, 0 ≤ ampOf σ ∧ ampOf σ ≤ K / 2 := fun σ ↦ by
      dsimp only [ampOf]; split_ifs
      · exact ⟨by positivity, le_rfl⟩
      · exact ⟨le_min (by positivity) (Real.sqrt_nonneg _), min_le_left _ _⟩
    classical
    let Ψ_hat (S : Fin n → (Fin d → ℝ)) : ReLUNetwork d 1 (L' + 1) :=
      if h : ∃ σ : Fin n → Bool, S = pt σ then netOfBool (Classical.choose h)
      else zeroNetwork d 1 (L' + 1)
    have hΨ_pt : ∀ σ : Fin n → Bool, Ψ_hat (pt σ) = netOfBool σ := fun σ ↦ by
      have hex : ∃ τ : Fin n → Bool, pt σ = pt τ := ⟨σ, rfl⟩
      have hch := Classical.choose_spec hex
      dsimp only [Ψ_hat]; rw [dite_eq_left hex]; exact congrArg netOfBool (hpt_inj hch).symm
    have hΨ_meas : Measurable
        (fun p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦ (Ψ_hat p.1).eval p.2 0) := by
      have heq : (fun p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦ (Ψ_hat p.1).eval p.2 0) =
          fun p ↦ ∑ σ : Fin n → Bool, Set.indicator ({pt σ} ×ˢ Set.univ)
            (fun q : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦ (netOfBool σ).eval q.2 0) p := by
        ext ⟨S, x⟩
        by_cases hex : ∃ σ : Fin n → Bool, S = pt σ
        · obtain ⟨σ₀, rfl⟩ := hex; rw [hΨ_pt σ₀, Finset.sum_eq_single σ₀]
          · exact (Set.indicator_of_mem
              (Set.mem_prod.mpr ⟨Set.mem_singleton (pt σ₀), Set.mem_univ x⟩)
              (fun q : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦
                (netOfBool σ₀).eval q.2 0)).symm
          · intro σ _ hne; exact Set.indicator_of_notMem
              (fun h ↦ hne (hpt_inj (Set.mem_singleton_iff.mp (Set.mem_prod.mp h).1)).symm) _
          · intro h; exact absurd (Finset.mem_univ σ₀) h
        · dsimp only [Ψ_hat]; rw [dite_eq_right hex, zeroNetwork_eval, Pi.zero_apply]
          exact (Finset.sum_eq_zero fun σ _ ↦ Set.indicator_of_notMem
            (fun h ↦ hex ⟨σ, Set.mem_singleton_iff.mp (Set.mem_prod.mp h).1⟩) _).symm
      rw [heq]; refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
      exact (((continuous_apply 0).comp (netOfBool σ).continuous_eval).measurable.comp
        measurable_snd).indicator ((measurableSet_singleton (pt σ)).prod MeasurableSet.univ)
    have hΨ_erm : ∀ S : Fin n → (Fin d → ℝ),
        IsApproxERM W K ε_opt (fun i ↦ (S i, 0)) (Ψ_hat S) := fun S ↦ by
      rw [isApproxERM_def]
      by_cases hex : ∃ σ : Fin n → Bool, S = pt σ
      · obtain ⟨σ, rfl⟩ := hex; rw [hΨ_pt σ]
        refine ⟨indicatorNeuronNet_inNNClass hW1 i₀ _ (hamp_bdd σ).1 (hamp_bdd σ).2, fun Ψ _ ↦ ?_⟩
        have hemp_val : empiricalSqLoss (netOfBool σ) (fun i ↦ (pt σ i, 0)) =
            (ampOf σ) ^ 2 * mFrac σ := by
          rw [empiricalSqLoss_def]
          have hterm : ∀ i : Fin n,
              ‖(netOfBool σ).evalEuclidean (WithLp.toLp 2 (pt σ i)) - 0‖ ^ 2 =
                (ampOf σ) ^ 2 * (if decide (1 - fracTrue σ < fracTrue σ) then
                  (1 - if σ i then (1 : ℝ) else 0) else (if σ i then 1 else 0)) := fun i ↦ by
            rw [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
            change ((netOfBool σ).eval (pt σ i) 0) ^ 2 = _
            dsimp only [netOfBool, pt, twoPt]; rw [indicatorNeuronNet_eval]
            cases decide (1 - fracTrue σ < fracTrue σ) <;> cases σ i <;> simp [relu_def]
          simp_rw [hterm, ← Finset.mul_sum]
          by_cases hcmp : 1 - fracTrue σ < fracTrue σ
          · simp only [decide_eq_true hcmp, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            rw [show mFrac σ = 1 - fracTrue σ from min_eq_right hcmp.le]
            dsimp only [fracTrue]; field_simp [hn_pos.ne']
          · simp only [decide_eq_false hcmp, Bool.false_eq_true, ↓reduceIte]
            rw [show mFrac σ = fracTrue σ from min_eq_left (not_lt.mp hcmp)]
            dsimp only [fracTrue]; ring
        have hle_ε : (ampOf σ) ^ 2 * mFrac σ ≤ ε_opt := by
          rcases eq_or_lt_of_le (hm_bdd σ).1 with hm0 | hm_pos
          · rw [← hm0, mul_zero]; exact hε_pos.le
          · dsimp only [ampOf]; rw [ite_eq_right hm_pos.ne']
            have hsq : min (K / 2) (Real.sqrt (ε_opt / mFrac σ)) ^ 2 ≤ ε_opt / mFrac σ :=
              (pow_le_pow_left₀ (le_min (by positivity) (Real.sqrt_nonneg _))
                (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (div_nonneg hε_pos.le hm_pos.le))
            exact (mul_le_mul_of_nonneg_right hsq hm_pos.le).trans_eq
              (div_mul_cancel₀ ε_opt hm_pos.ne')
        linarith [hemp_val, hle_ε, empiricalSqLoss_nonneg Ψ (fun i ↦ (pt σ i, 0))]
      · dsimp only [Ψ_hat]; rw [dite_eq_right hex]
        refine ⟨zeroNetwork_inNNClass d 1 (L' + 1) W hK_pos.le, fun Ψ _ ↦ ?_⟩
        have hz0 : empiricalSqLoss (zeroNetwork d 1 (L' + 1)) (fun i ↦ (S i, 0)) = 0 := by
          simp [empiricalSqLoss_def]
        linarith [hz0, hε_pos, empiricalSqLoss_nonneg Ψ (fun i ↦ (S i, 0))]
    let ρ := bernoulliCubeMeasure d
    have hpop_pt : ∀ σ : Fin n → Bool,
        populationSqRisk (fun x ↦ (Ψ_hat (pt σ)).evalEuclidean (WithLp.toLp 2 x)) 0 ρ =
          (ampOf σ) ^ 2 / 2 := fun σ ↦ by
      rw [hΨ_pt σ, populationSqRisk_zero_bernoulliCubeMeasure]
      dsimp only [netOfBool]; rw [indicatorNeuronNet_eval, indicatorNeuronNet_eval]
      cases decide (1 - fracTrue σ < fracTrue σ) <;> simp [relu_def]
    let νBool : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
    have : IsProbabilityMeasure νBool := ⟨by
      simp only [νBool, add_apply, smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
      exact ENNReal.inv_two_add_inv_two⟩
    have hmp_twoPt : MeasurePreserving twoPt νBool ρ := by
      have hm_tp : Measurable twoPt := measurable_of_countable twoPt
      refine ⟨hm_tp, Measure.ext fun s hs ↦ ?_⟩
      dsimp only [νBool, ρ, bernoulliCubeMeasure]
      simp [Measure.map_apply hm_tp hs, Measure.dirac_apply' _ hs, twoPt, Set.indicator_apply]
    have hmp_pt : MeasurePreserving pt (Measure.pi fun _ : Fin n ↦ νBool)
        (Measure.pi fun _ : Fin n ↦ ρ) :=
      MeasureTheory.measurePreserving_pi _ _ fun _ ↦ hmp_twoPt
    let popFn (S : Fin n → (Fin d → ℝ)) : ℝ :=
      populationSqRisk (fun x ↦ (Ψ_hat S).evalEuclidean (WithLp.toLp 2 x)) 0 ρ
    have hpopFn_meas : Measurable popFn := by
      rw [show popFn = fun S ↦ (((Ψ_hat S).eval 0 0) ^ 2 + ((Ψ_hat S).eval (fun _ ↦ 1) 0) ^ 2) / 2
        from funext fun S ↦ populationSqRisk_zero_bernoulliCubeMeasure (Ψ_hat S)]
      exact (((continuous_pow 2).measurable.comp
        (hΨ_meas.comp (measurable_id.prodMk measurable_const))).add
        ((continuous_pow 2).measurable.comp
          (hΨ_meas.comp (measurable_id.prodMk measurable_const)))).div_const 2
    have hint_eq_sum : (∫ S, popFn S ∂Measure.pi (fun _ : Fin n ↦ ρ)) =
        (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool, (ampOf σ) ^ 2 / 2 := by
      conv_lhs => rw [← hmp_pt.map_eq]
      rw [integral_map hmp_pt.measurable.aemeasurable hpopFn_meas.aestronglyMeasurable,
        integral_fintype Integrable.of_finite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hsing : (Measure.pi fun _ : Fin n ↦ νBool).real {σ} = (2 : ℝ)⁻¹ ^ n := by
        rw [measureReal_def, show ({σ} : Set (Fin n → Bool)) =
          Set.univ.pi (fun i : Fin n ↦ {σ i}) by ext τ; simp [funext_iff], Measure.pi_pi]
        have h1 : ∀ i : Fin n, νBool {σ i} = 2⁻¹ := fun i ↦ by dsimp [νBool]; cases σ i <;> simp
        simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      simp only [smul_eq_mul, hsing, popFn, hpop_pt σ]
    have hpt_excess : ∀ σ : Fin n → Bool,
        ε_opt * (|boolSignSum n σ| / (n : ℝ)) ≤ (ampOf σ) ^ 2 / 2 - ε_opt := fun σ ↦ by
      have hgap_eq : 1 - 2 * mFrac σ = |boolSignSum n σ| / (n : ℝ) := by
        have hsum_rel : 2 * (∑ i : Fin n, if σ i then (1 : ℝ) else 0) - (n : ℝ) =
            boolSignSum n σ := by
          rw [show (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) by simp, Finset.mul_sum,
            ← Finset.sum_sub_distrib, boolSignSum]
          exact Finset.sum_congr rfl fun i _ ↦ by cases σ i <;> norm_num
        have h2f : 2 * fracTrue σ - 1 = boolSignSum n σ / (n : ℝ) := by
          dsimp only [fracTrue]; rw [← hsum_rel]; field_simp [hn_pos.ne']
        rw [← abs_of_pos hn_pos, ← abs_div, ← h2f]; dsimp only [mFrac]
        cases le_total (fracTrue σ) (1 - fracTrue σ) with
        | inl hle => rw [min_eq_left hle, abs_of_nonpos (by linarith)]; ring
        | inr hge => rw [min_eq_right hge, abs_of_nonneg (by linarith)]; ring
      rw [← hgap_eq]
      have hK_ε : (K / 2) ^ 2 = 4 * ε_opt := by dsimp [ε_opt]; ring
      rcases eq_or_lt_of_le (hm_bdd σ).1 with hm0 | hm_pos
      · dsimp only [ampOf]; rw [← hm0, ite_eq_left rfl, hK_ε]; linarith
      · dsimp only [ampOf]; rw [ite_eq_right hm_pos.ne']
        by_cases hm_qtr : mFrac σ < 1 / 4
        · have hle_sqrt : K / 2 ≤ Real.sqrt (ε_opt / mFrac σ) := by
            rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ K / 2)]
            exact Real.sqrt_le_sqrt (by
              rw [hK_ε]; refine (le_div_iff₀ hm_pos).mpr ?_
              have : 4 * ε_opt * mFrac σ < 4 * ε_opt * (1 / 4) :=
                mul_lt_mul_of_pos_left hm_qtr (by positivity)
              linarith)
          rw [min_eq_left hle_sqrt, hK_ε]; nlinarith
        · push Not at hm_qtr
          have hge_sqrt : Real.sqrt (ε_opt / mFrac σ) ≤ K / 2 := by
            rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ K / 2)]
            exact Real.sqrt_le_sqrt (by
              rw [hK_ε]; refine (div_le_iff₀ hm_pos).mpr ?_
              have : 4 * ε_opt * (1 / 4) ≤ 4 * ε_opt * mFrac σ :=
                mul_le_mul_of_nonneg_left hm_qtr (by positivity)
              linarith)
          rw [min_eq_right hge_sqrt, Real.sq_sqrt (div_nonneg hε_pos.le hm_pos.le)]
          have hdiv_ge : 1 - 2 * mFrac σ ≤ (1 - 2 * mFrac σ) / (2 * mFrac σ) :=
            (le_div_iff₀ (by positivity)).mpr
              (mul_le_of_le_one_right (by linarith [(hm_bdd σ).2]) (by linarith [(hm_bdd σ).2]))
          rw [show ε_opt / mFrac σ / 2 - ε_opt = ε_opt * ((1 - 2 * mFrac σ) / (2 * mFrac σ)) by
            field_simp [hm_pos.ne']]
          exact mul_le_mul_of_nonneg_left hdiv_ge hε_pos.le
    have hexcess_ge : c₁ ^ 2 / 80 ≤
        (∫ S, popFn S ∂Measure.pi (fun _ : Fin n ↦ ρ)) - ε_opt := by
      have h1 : ε_opt = (2 : ℝ)⁻¹ ^ n * ∑ _σ : Fin n → Bool, ε_opt := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        have hc := avg_bool_const_one n
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hc; rw [hc, one_mul]
      have h2 : (∫ S, popFn S ∂Measure.pi (fun _ : Fin n ↦ ρ)) - ε_opt =
          (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool, ((ampOf σ) ^ 2 / 2 - ε_opt) := by
        rw [hint_eq_sum]; conv_lhs => rw [h1]; rw [← mul_sub, ← Finset.sum_sub_distrib]
      have h3 : (ε_opt / (n : ℝ)) * (Real.sqrt (n : ℝ) / 5) ≤
          (∫ S, popFn S ∂Measure.pi (fun _ : Fin n ↦ ρ)) - ε_opt := by
        rw [h2]
        calc (ε_opt / (n : ℝ)) * (Real.sqrt (n : ℝ) / 5)
            ≤ (ε_opt / (n : ℝ)) * ((2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool, |boolSignSum n σ|) :=
              mul_le_mul_of_nonneg_left (avg_abs_boolSignSum_ge (by omega)) (by positivity)
          _ = (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool, ε_opt * (|boolSignSum n σ| / (n : ℝ)) := by
              rw [← mul_assoc, mul_comm (ε_opt / (n : ℝ)), mul_assoc, Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool, ((ampOf σ) ^ 2 / 2 - ε_opt) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hpt_excess σ) (by positivity)
      have hsqrt_eq : Real.sqrt (n : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow]
        conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn_pos]
        norm_num
      have hrew : (ε_opt / (n : ℝ)) * (Real.sqrt (n : ℝ) / 5) =
          (c₁ ^ 2 / 80) * (n : ℝ) ^ (((d : ℝ) - 1) / (2 * (d : ℝ) + 6)) := by
        dsimp only [ε_opt, K]
        rw [show ((c₁ * (n : ℝ) ^ (((d : ℝ) + 1) / (2 * (d : ℝ) + 6))) ^ 2 / 16 / (n : ℝ)) *
            (Real.sqrt (n : ℝ) / 5) = (c₁ ^ 2 / 80) *
            (((n : ℝ) ^ (((d : ℝ) + 1) / (2 * (d : ℝ) + 6))) ^ 2 *
              (Real.sqrt (n : ℝ) / (n : ℝ))) by ring,
          hsqrt_eq, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
        congr 2; push_cast
        have hd6 : 2 * (d : ℝ) + 6 ≠ 0 := by positivity
        field_simp [hd6]; ring
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have h1d : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hexp0 : (0 : ℝ) ≤ ((d : ℝ) - 1) / (2 * (d : ℝ) + 6) :=
        div_nonneg (sub_nonneg.mpr h1d) (by positivity)
      refine (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h1n hexp0)).trans ?_
      rw [← hrew]; exact h3
    exact ⟨n, W, ε_opt, Ψ_hat, hn, hε_pos, hW_ge, hΨ_meas, hΨ_erm, hrate_lt.trans_le hexcess_ge⟩

end Papers.arxiv_2602_13169
