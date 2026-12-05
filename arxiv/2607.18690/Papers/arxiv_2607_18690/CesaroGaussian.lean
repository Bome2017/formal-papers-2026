module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ionel Popescu and Tushar Vaidya,
"Rank-One Fluctuations in Averaging-Learning Dynamics", arXiv:2607.18690 (v1),
https://arxiv.org/abs/2607.18690. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Moments.Covariance

import TauCeti.Probability.Distributions.Gaussian.Support

/-!
# Cesàro Square Control, Scalar Projection CLT, and Rank-One Gaussian Support

This module develops the Cesàro asymptotics, scalar Lindeberg–Feller central limit theorem, and
rank-one multivariate Gaussian support theory underlying the fluctuation analysis of endogenous
averaging-learning dynamics in `arXiv:2607.18690v1`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2607_18690`.

* **Cesàro square control (scalar and vector)**:
  * `sup'_div_sqrt_eq_fold_max`, `tendsto_div_sqrt_zero_of_tendsto_cesaro_sq`,
    `tendsto_fold_max_div_sqrt_zero_of_tendsto_cesaro_sq`,
    `tendsto_succ_div_sqrt_zero_of_tendsto_cesaro_sq`,
    `tendsto_fold_max_succ_div_sqrt_zero_of_tendsto_cesaro_sq`.
  * `tendsto_cesaro_norm_l2_sq_of_tendsto_vecMulVec`,
    `bddAbove_cesaro_norm_l2_sq_of_tendsto_vecMulVec`,
    `bddAbove_cesaro_norm_pi_sq_of_tendsto_vecMulVec`,
    `tendsto_fold_max_norm_l2_div_sqrt_zero`,
    `tendsto_fold_max_norm_l2_succ_div_sqrt_zero`,
    `tendsto_norm_pi_succ_div_sqrt_zero`,
    `tendsto_norm_pi_sq_succ_div_zero`,
    `tendsto_fold_max_norm_pi_succ_div_sqrt_zero`,
    `posSemidef_of_tendsto_cesaro_vecMulVec`.
* **Shifted-Cesàro quadratic forms and nonnegativity**:
  * `trace_mul_posSemidef_nonneg`,
    `tendsto_cesaro_shifted_quadForm`,
    `tendsto_cesaro_shifted_pred_quadForm`.
* **Scalar weighted i.i.d. vector Lindeberg–Feller CLT**:
  * `asymptoticFluctuationVar`,
    `asymptoticFluctuationVar_def`,
    `asymptoticFluctuationVar_nonneg`,
    `asymptoticFluctuationVar_covMatrix_nonneg`,
    `isLindebergArray_scalarProjection`,
    `tendsto_charFun_scalarProjection`,
    `tendsto_probabilityMeasure_map_scalarProjection`,
    `tendstoInDistribution_scalarProjection`.
* **Rank-one multivariate Gaussian law and agreement-line support**:
  * `agreementLine`, `agreementLine_def`,
    `mem_agreementLine_iff`, `isClosed_agreementLine`,
    `map_smul_one_gaussianReal`,
    `multivariateGaussian_rankOne_compl_agreementLine_eq_zero`,
    `multivariateGaussian_rankOne_agreementLine_eq_one`,
    `support_multivariateGaussian_rankOne_subset`,
    `support_multivariateGaussian_rankOne_eq`.

## Source correspondence

* `version5.tex` (`arXiv:2607.18690v1`, Section 5):
  * Lemma 5.1: `sup'_div_sqrt_eq_fold_max`,
    `tendsto_div_sqrt_zero_of_tendsto_cesaro_sq`,
    `tendsto_fold_max_div_sqrt_zero_of_tendsto_cesaro_sq`,
    `tendsto_succ_div_sqrt_zero_of_tendsto_cesaro_sq`,
    `tendsto_fold_max_succ_div_sqrt_zero_of_tendsto_cesaro_sq`,
    `tendsto_cesaro_norm_l2_sq_of_tendsto_vecMulVec`,
    `bddAbove_cesaro_norm_l2_sq_of_tendsto_vecMulVec`,
    `bddAbove_cesaro_norm_pi_sq_of_tendsto_vecMulVec`,
    `tendsto_fold_max_norm_l2_div_sqrt_zero`,
    `tendsto_fold_max_norm_l2_succ_div_sqrt_zero`,
    `tendsto_norm_pi_succ_div_sqrt_zero`,
    `tendsto_norm_pi_sq_succ_div_zero`,
    `tendsto_fold_max_norm_pi_succ_div_sqrt_zero`,
    `posSemidef_of_tendsto_cesaro_vecMulVec`.
  * Theorem 5.2 (shifted-Cesàro variance limit, scalar projection Lindeberg–Feller CLT, and
    rank-one Gaussian line support): `trace_mul_posSemidef_nonneg`,
    `tendsto_cesaro_shifted_quadForm`, `tendsto_cesaro_shifted_pred_quadForm`,
    `asymptoticFluctuationVar`,
    `isLindebergArray_scalarProjection`,
    `tendsto_probabilityMeasure_map_scalarProjection`,
    `tendstoInDistribution_scalarProjection`,
    `agreementLine`, `map_smul_one_gaussianReal`,
    `multivariateGaussian_rankOne_compl_agreementLine_eq_zero`,
    `multivariateGaussian_rankOne_agreementLine_eq_one`,
    `support_multivariateGaussian_rankOne_subset`,
    `support_multivariateGaussian_rankOne_eq`.
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2607_18690

/-! ### Cesàro Square Control for Nonnegative Real Sequences -/

section RealCesaroControl

private lemma fold_max_zero_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ _ ih =>
    rw [Finset.fold_insert_idem]
    exact le_max_of_le_right ih

private lemma fold_max_zero_le {α : Type*} (s : Finset α) {f : α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x ∈ s, f x ≤ c) : s.fold max (0 : ℝ) f ≤ c := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hc
  | insert a t _ ih =>
    rw [Finset.fold_insert_idem]
    exact max_le (hf a (Finset.mem_insert_self a t))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma le_fold_max_zero {α : Type*} {s : Finset α} {f : α → ℝ} {x : α} (hx : x ∈ s) :
    f x ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp at hx
  | insert _ _ _ ih =>
    rw [Finset.fold_insert_idem]
    exact (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ le_max_left _ _)
      fun hxt ↦ (ih hxt).trans (le_max_right _ _)

private lemma icc_one_succ (t : ℕ) :
    Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
  ext s
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma tendsto_succ_div_self :
    Tendsto (fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ) / (t : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hadd : Tendsto (fun t : ℕ ↦ (1 : ℝ) + (t : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hinv
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  rw [add_div, div_self ht0, one_div]

private lemma tendsto_sqrt_succ_div_self :
    Tendsto (fun t : ℕ ↦ √(((t + 1 : ℕ) : ℝ) / (t : ℝ))) atTop (𝓝 1) := by
  rw [← Real.sqrt_one]
  exact (Real.continuous_sqrt.tendsto 1).comp tendsto_succ_div_self

private lemma tendsto_div_sqrt_of_tendsto_succ {g : ℕ → ℝ}
    (hg : Tendsto (fun t : ℕ ↦ g t / √(t : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun t : ℕ ↦ g (t + 1) / √(t : ℝ)) atTop (𝓝 0) := by
  have hprod : Tendsto
      (fun t : ℕ ↦ (g (t + 1) / √((t + 1 : ℕ) : ℝ)) * √(((t + 1 : ℕ) : ℝ) / (t : ℝ)))
      atTop (𝓝 (0 * 1)) :=
    (hg.comp (tendsto_add_atTop_nat 1)).mul tendsto_sqrt_succ_div_self
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.sqrt_div ht1_pos.le, div_mul_div_cancel₀ (Real.sqrt_pos.mpr ht1_pos).ne']

private lemma tendsto_succ_sq_div_zero_of_tendsto_cesaro_sq {a : ℕ → ℝ} {A : ℝ}
    (hlim : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t, a s ^ 2) atTop (𝓝 A)) :
    Tendsto (fun t : ℕ ↦ a (t + 1) ^ 2 / (t : ℝ)) atTop (𝓝 0) := by
  let S : ℕ → ℝ := fun t ↦ ∑ s ∈ Finset.Icc 1 t, a s ^ 2
  have hshift : Tendsto (fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ)⁻¹ * S (t + 1)) atTop (𝓝 A) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hcomb : Tendsto (fun t : ℕ ↦
      (((t + 1 : ℕ) : ℝ) / (t : ℝ)) * (((t + 1 : ℕ) : ℝ)⁻¹ * S (t + 1)) - (t : ℝ)⁻¹ * S t)
      atTop (𝓝 (1 * A - A)) :=
    (tendsto_succ_div_self.mul hshift).sub hlim
  rw [one_mul, sub_self] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht1 : ((t + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS : S (t + 1) = a (t + 1) ^ 2 + S t := by
    dsimp only [S]
    rw [icc_one_succ, Finset.sum_insert (by simp)]
  rw [hS]
  field_simp [ht0, ht1]
  ring

/-- For `1 ≤ t` and a sequence `a` nonnegative on `{s | 1 ≤ s}`, the nonempty supremum of
`s ↦ a s / √t` on `Finset.Icc 1 t` equals `((Finset.Icc 1 t).fold max 0 a) / √t`. -/
theorem sup'_div_sqrt_eq_fold_max {a : ℕ → ℝ} (ha : ∀ s ≥ 1, 0 ≤ a s) {t : ℕ} (ht : 1 ≤ t) :
    (Finset.Icc 1 t).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩ (fun s ↦ a s / √(t : ℝ)) =
      ((Finset.Icc 1 t).fold max 0 a) / √(t : ℝ) := by
  let hne : (Finset.Icc 1 t).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩
  have hsqrt_pos : 0 < √(t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le hne _ fun s hs ↦
      div_le_div_of_nonneg_right (le_fold_max_zero hs) hsqrt_pos.le
  · rw [div_le_iff₀ hsqrt_pos]
    have h1_mem : 1 ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨le_rfl, ht⟩
    have hc_nonneg : 0 ≤ (Finset.Icc 1 t).sup' hne (fun s ↦ a s / √(t : ℝ)) :=
      (div_nonneg (ha 1 le_rfl) hsqrt_pos.le).trans
        (Finset.le_sup' (fun s ↦ a s / √(t : ℝ)) h1_mem)
    refine fold_max_zero_le (Finset.Icc 1 t) (mul_nonneg hc_nonneg hsqrt_pos.le) fun s hs ↦ ?_
    exact (div_le_iff₀ hsqrt_pos).mp (Finset.le_sup' (fun u ↦ a u / √(t : ℝ)) hs)

/-- If `(a s)_{s ≥ 1}` is nonnegative and its Cesàro square averages `(1 / t) * ∑_{s=1}^t a s ^ 2`
converge to `A`, then `a t / √t → 0` as `t → ∞`. -/
theorem tendsto_div_sqrt_zero_of_tendsto_cesaro_sq {a : ℕ → ℝ} {A : ℝ}
    (ha : ∀ s ≥ 1, 0 ≤ a s)
    (hlim : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t, a s ^ 2) atTop (𝓝 A)) :
    Tendsto (fun t : ℕ ↦ a t / √(t : ℝ)) atTop (𝓝 0) := by
  have hsq1 : Tendsto (fun t : ℕ ↦ a (t + 1) ^ 2 / ((t + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_succ_sq_div_zero_of_tendsto_cesaro_sq hlim) (.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_le_div_of_nonneg_left (sq_nonneg _) ht_pos (by exact_mod_cast Nat.le_succ t)
  have hsq : Tendsto (fun t : ℕ ↦ a t ^ 2 / (t : ℝ)) atTop (𝓝 0) := by
    refine (hsq1.comp (tendsto_sub_atTop_nat 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    dsimp only [Function.comp_def]
    rw [Nat.sub_add_cancel ht]
  have hsqrt : Tendsto (fun t : ℕ ↦ √(a t ^ 2 / (t : ℝ))) atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp hsq
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (ha t ht)]

/-- If `(a s)_{s ≥ 1}` is nonnegative and its Cesàro square averages `(1 / t) * ∑_{s=1}^t a s ^ 2`
converge to `A`, then `((Finset.Icc 1 t).fold max 0 a) / √t → 0` as `t → ∞`. -/
theorem tendsto_fold_max_div_sqrt_zero_of_tendsto_cesaro_sq {a : ℕ → ℝ} {A : ℝ}
    (ha : ∀ s ≥ 1, 0 ≤ a s)
    (hlim : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t, a s ^ 2) atTop (𝓝 A)) :
    Tendsto (fun t : ℕ ↦ ((Finset.Icc 1 t).fold max 0 a) / √(t : ℝ)) atTop (𝓝 0) := by
  have hpt := tendsto_div_sqrt_zero_of_tendsto_cesaro_sq ha hlim
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hpt).2 (ε / 2) (half_pos hε))
  let M : ℝ := (Finset.Icc 1 N).fold max 0 a
  have hM_tendsto : Tendsto (fun t : ℕ ↦ M / √(t : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun t : ℕ ↦ (√(t : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
  filter_upwards [eventually_ge_atTop (max N 1),
    (tendsto_order.mp hM_tendsto).2 (ε / 2) (half_pos hε)] with t ht hMt
  have ht1 : 1 ≤ t := le_trans (le_max_right N 1) ht
  have hsqrt_pos : 0 < √(t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hnonneg : 0 ≤ ((Finset.Icc 1 t).fold max 0 a) / √(t : ℝ) :=
    div_nonneg (fold_max_zero_nonneg _ _) hsqrt_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hle : ((Finset.Icc 1 t).fold max 0 a) / √(t : ℝ) ≤ max (M / √(t : ℝ)) (ε / 2) := by
    rw [div_le_iff₀ hsqrt_pos]
    refine fold_max_zero_le (Finset.Icc 1 t) (by positivity) fun s hs ↦ ?_
    rcases le_or_gt s N with hsN | hsN
    · have hs_mem : s ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, hsN⟩
      have hMs : a s ≤ M := le_fold_max_zero hs_mem
      calc a s ≤ (M / √(t : ℝ)) * √(t : ℝ) := by
            rwa [div_mul_cancel₀ _ hsqrt_pos.ne']
        _ ≤ max (M / √(t : ℝ)) (ε / 2) * √(t : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hsqrt_pos.le
    · have hs_pos : 0 < √(s : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have has_lt : a s < ε / 2 * √(s : ℝ) := (div_lt_iff₀ hs_pos).mp (hN s hsN.le)
      have hsqrt_mono : √(s : ℝ) ≤ √(t : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (Finset.mem_Icc.mp hs).2)
      calc a s ≤ ε / 2 * √(s : ℝ) := has_lt.le
        _ ≤ ε / 2 * √(t : ℝ) := mul_le_mul_of_nonneg_left hsqrt_mono (half_pos hε).le
        _ ≤ max (M / √(t : ℝ)) (ε / 2) * √(t : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hsqrt_pos.le
  exact hle.trans_lt (max_lt (hMt.trans (half_lt_self hε)) (half_lt_self hε))

/-- Upper-index `t + 1` form of pointwise Cesàro square control: if `(a s)_{s ≥ 1}` is nonnegative
and `(1 / t) * ∑_{s=1}^t a s ^ 2 → A`, then `a (t + 1) / √t → 0` as `t → ∞`. -/
theorem tendsto_succ_div_sqrt_zero_of_tendsto_cesaro_sq {a : ℕ → ℝ} {A : ℝ}
    (ha : ∀ s ≥ 1, 0 ≤ a s)
    (hlim : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t, a s ^ 2) atTop (𝓝 A)) :
    Tendsto (fun t : ℕ ↦ a (t + 1) / √(t : ℝ)) atTop (𝓝 0) :=
  tendsto_div_sqrt_of_tendsto_succ (tendsto_div_sqrt_zero_of_tendsto_cesaro_sq ha hlim)

/-- Upper-index `t + 1` form of maximal Cesàro square control: if `(a s)_{s ≥ 1}` is nonnegative
and `(1 / t) * ∑_{s=1}^t a s ^ 2 → A`, then `((Finset.Icc 1 (t + 1)).fold max 0 a) / √t → 0` as
`t → ∞`. -/
theorem tendsto_fold_max_succ_div_sqrt_zero_of_tendsto_cesaro_sq {a : ℕ → ℝ} {A : ℝ}
    (ha : ∀ s ≥ 1, 0 ≤ a s)
    (hlim : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t, a s ^ 2) atTop (𝓝 A)) :
    Tendsto (fun t : ℕ ↦ ((Finset.Icc 1 (t + 1)).fold max 0 a) / √(t : ℝ)) atTop (𝓝 0) :=
  tendsto_div_sqrt_of_tendsto_succ
    (tendsto_fold_max_div_sqrt_zero_of_tendsto_cesaro_sq ha hlim)

end RealCesaroControl

/-! ### Vector Cesàro Square Control and Shifted-Cesàro Quadratic Forms -/

section FiniteCesaroPosSemidef

private lemma posSemidef_smul_real {ι : Type*} [Finite ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : (c • M).PosSemidef := by
  have := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simpa using congr_arg (c * ·) (congr_fun₂ hM.1 i j)
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (hM.2 x)

private lemma posSemidef_vecMulVec_self_real {ι : Type*} [Finite ι] (u : ι → ℝ) :
    (Matrix.vecMulVec u u).PosSemidef := by
  simpa using Matrix.posSemidef_vecMulVec_self_star u

/-- The limit `C_mat` of Cesàro outer-product averages `(1 / t) • ∑_{s=1}^t vecMulVec (ν s) (ν s)`
is positive semidefinite. -/
theorem posSemidef_of_tendsto_cesaro_vecMulVec {ι : Type*} [Finite ι] {ν : ℕ → ι → ℝ}
    {C_mat : Matrix ι ι ℝ}
    (hν : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (ν s) (ν s))
      atTop (𝓝 C_mat)) :
    C_mat.PosSemidef := by
  have := Fintype.ofFinite ι
  let A : ℕ → Matrix ι ι ℝ := fun t ↦
    (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (ν s) (ν s)
  have hA : ∀ t : ℕ, (A t).PosSemidef := fun t ↦ by
    refine posSemidef_smul_real ?_ (inv_nonneg.mpr (Nat.cast_nonneg t))
    rw [← Matrix.nonneg_iff_posSemidef]
    exact Finset.sum_nonneg fun s _ ↦ (posSemidef_vecMulVec_self_real (ν s)).nonneg
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    have hij : Tendsto (fun t ↦ A t j i) atTop (𝓝 (C_mat j i)) :=
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hν) j)) i
    have hji : Tendsto (fun t ↦ A t i j) atTop (𝓝 (C_mat i j)) :=
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hν) i)) j
    have heq : (fun t ↦ A t j i) = fun t ↦ A t i j := funext fun t ↦ by
      simpa using congr_fun₂ (hA t).1 i j
    rw [heq] at hij
    simpa using tendsto_nhds_unique hij hji
  · have hcont : Continuous fun M : Matrix ι ι ℝ ↦ star x ⬝ᵥ M *ᵥ x := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
      fun_prop
    have hlim : Tendsto (fun t ↦ star x ⬝ᵥ A t *ᵥ x) atTop (𝓝 (star x ⬝ᵥ C_mat *ᵥ x)) :=
      (hcont.tendsto C_mat).comp hν
    exact ge_of_tendsto' hlim fun t ↦ (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hA t)).2 x

private lemma tendsto_cesaro_shifted_pred_vecMulVec {ι : Type*} {ν : ℕ → ι → ℝ}
    {C_mat : Matrix ι ι ℝ}
    (hν : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (ν s) (ν s))
      atTop (𝓝 C_mat)) :
    Tendsto (fun t : ℕ ↦
      (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 (t - 1), Matrix.vecMulVec (ν (s + 1)) (ν (s + 1)))
      atTop (𝓝 C_mat) := by
  let V : ℕ → Matrix ι ι ℝ := fun s ↦ Matrix.vecMulVec (ν s) (ν s)
  have hinv : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hv1 : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • V 1) atTop (𝓝 0) := by
    simpa using hinv.smul_const (V 1)
  have hsub : Tendsto
      (fun t : ℕ ↦ ((t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, V s) - (t : ℝ)⁻¹ • V 1)
      atTop (𝓝 (C_mat - 0)) := hν.sub hv1
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hsum : ∑ u ∈ Finset.Icc 1 t, V u = V 1 + ∑ s ∈ Finset.Icc 1 (t - 1), V (s + 1) := by
    have hsplit : Finset.Icc 1 t = insert 1 (Finset.Icc 2 t) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    congr 1
    refine Finset.sum_nbij' (fun u ↦ u - 1) (fun s ↦ s + 1) ?_ ?_ ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
    · intro s hs; simp only [Finset.mem_Icc] at hs ⊢; omega
    · intro u hu; simp only [Finset.mem_Icc] at hu; omega
    · intro s _; omega
    · intro u hu
      simp only [Finset.mem_Icc] at hu
      rw [Nat.sub_add_cancel (by omega)]
  dsimp only [V] at hsum ⊢
  rw [hsum, smul_add, add_sub_cancel_left]

end FiniteCesaroPosSemidef

section CesaroVecMulVec

variable {ι : Type*} [Fintype ι]

private lemma norm_pi_le_norm_toLp (u : ι → ℝ) : ‖u‖ ≤ ‖WithLp.toLp 2 u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp 2 u))).mpr fun i ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg (u i)) (norm_nonneg (WithLp.toLp 2 u)),
    EuclideanSpace.real_norm_sq_eq]
  simpa [Real.norm_eq_abs, sq_abs] using
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i)

private lemma dotProduct_self_eq_norm_toLp_sq (u : ι → ℝ) :
    u ⬝ᵥ u = ‖WithLp.toLp 2 u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

private lemma dotProduct_mulVec_eq_trace_vecMulVec_mul (v : ι → ℝ) (M : Matrix ι ι ℝ) :
    v ⬝ᵥ (M *ᵥ v) = (Matrix.vecMulVec v v * M).trace := by
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- If the Cesàro averages `(1 / t) • ∑_{s=1}^t vecMulVec (ν s) (ν s)` converge to `C_mat`, then
the scalar Cesàro averages `(1 / t) * ∑_{s=1}^t ‖toLp 2 (ν s)‖ ^ 2` converge to `C_mat.trace`. -/
theorem tendsto_cesaro_norm_l2_sq_of_tendsto_vecMulVec {ν : ℕ → ι → ℝ} {C_mat : Matrix ι ι ℝ}
    (hν : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (ν s) (ν s))
      atTop (𝓝 C_mat)) :
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t, ‖WithLp.toLp 2 (ν s)‖ ^ 2)
      atTop (𝓝 C_mat.trace) := by
  have hcont : Continuous fun M : Matrix ι ι ℝ ↦ M.trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    fun_prop
  refine ((hcont.tendsto C_mat).comp hν).congr fun t ↦ ?_
  dsimp only [Function.comp_def]
  rw [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.trace_vecMulVec, dotProduct_self_eq_norm_toLp_sq]

/-- Under Cesàro convergence `(1 / t) • ∑_{s=1}^t vecMulVec (ν s) (ν s) → C_mat`, the Euclidean
Cesàro square averages `(1 / t) * ∑_{s=1}^t ‖toLp 2 (ν s)‖ ^ 2` for `t ≥ 1` are bounded above. -/
theorem bddAbove_cesaro_norm_l2_sq_of_tendsto_vecMulVec {ν : ℕ → ι → ℝ} {C_mat : Matrix ι ι ℝ}
    (hν : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (ν s) (ν s))
      atTop (𝓝 C_mat)) :
    BddAbove ((Set.Ici 1).image fun t : ℕ ↦
      (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t, ‖WithLp.toLp 2 (ν s)‖ ^ 2) :=
  (tendsto_cesaro_norm_l2_sq_of_tendsto_vecMulVec hν).bddAbove_range.mono
    (Set.image_subset_range _ _)

/-- Under Cesàro convergence `(1 / t) • ∑_{s=1}^t vecMulVec (ν s) (ν s) → C_mat`, the `ℓ^∞`
Cesàro square averages `(1 / t) * ∑_{s=1}^t ‖ν s‖ ^ 2` for `t ≥ 1` are bounded above. -/
theorem bddAbove_cesaro_norm_pi_sq_of_tendsto_vecMulVec {ν : ℕ → ι → ℝ} {C_mat : Matrix ι ι ℝ}
    (hν : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (ν s) (ν s))
      atTop (𝓝 C_mat)) :
    BddAbove ((Set.Ici 1).image fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t, ‖ν s‖ ^ 2) := by
  obtain ⟨B, hB⟩ := bddAbove_cesaro_norm_l2_sq_of_tendsto_vecMulVec hν
  refine ⟨B, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  refine le_trans ?_ (hB ⟨t, ht, rfl⟩)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (by positivity)
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_pi_le_norm_toLp (ν s)) 2

/-- Under Cesàro convergence `(1 / t) • ∑_{s=1}^t vecMulVec (ν s) (ν s) → C_mat`, the scaled
running Euclidean maximum `max_{1 ≤ s ≤ t} ‖toLp 2 (ν s)‖ / √t` converges to `0`. -/
theorem tendsto_fold_max_norm_l2_div_sqrt_zero {ν : ℕ → ι → ℝ} {C_mat : Matrix ι ι ℝ}
    (hν : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (ν s) (ν s))
      atTop (𝓝 C_mat)) :
    Tendsto (fun t : ℕ ↦ ((Finset.Icc 1 t).fold max 0 fun s ↦ ‖WithLp.toLp 2 (ν s)‖) / √(t : ℝ))
      atTop (𝓝 0) :=
  tendsto_fold_max_div_sqrt_zero_of_tendsto_cesaro_sq (fun _ _ ↦ norm_nonneg _)
    (tendsto_cesaro_norm_l2_sq_of_tendsto_vecMulVec hν)

/-- Upper-index `t + 1` form: under `(1 / t) • ∑_{s=1}^t vecMulVec (ν s) (ν s) → C_mat`, the
scaled running Euclidean maximum `max_{1 ≤ s ≤ t + 1} ‖toLp 2 (ν s)‖ / √t` converges to `0`. -/
theorem tendsto_fold_max_norm_l2_succ_div_sqrt_zero {ν : ℕ → ι → ℝ} {C_mat : Matrix ι ι ℝ}
    (hν : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (ν s) (ν s))
      atTop (𝓝 C_mat)) :
    Tendsto
      (fun t : ℕ ↦ ((Finset.Icc 1 (t + 1)).fold max 0 fun s ↦ ‖WithLp.toLp 2 (ν s)‖) / √(t : ℝ))
      atTop (𝓝 0) :=
  tendsto_fold_max_succ_div_sqrt_zero_of_tendsto_cesaro_sq (fun _ _ ↦ norm_nonneg _)
    (tendsto_cesaro_norm_l2_sq_of_tendsto_vecMulVec hν)

/-- Under `(1 / t) • ∑_{s=1}^t vecMulVec (ν s) (ν s) → C_mat`, `‖ν (t + 1)‖ / √t → 0`. -/
theorem tendsto_norm_pi_succ_div_sqrt_zero {ν : ℕ → ι → ℝ} {C_mat : Matrix ι ι ℝ}
    (hν : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (ν s) (ν s))
      atTop (𝓝 C_mat)) :
    Tendsto (fun t : ℕ ↦ ‖ν (t + 1)‖ / √(t : ℝ)) atTop (𝓝 0) := by
  have hl2 := tendsto_succ_div_sqrt_zero_of_tendsto_cesaro_sq
    (a := fun s ↦ ‖WithLp.toLp 2 (ν s)‖) (fun _ _ ↦ norm_nonneg _)
    (tendsto_cesaro_norm_l2_sq_of_tendsto_vecMulVec hν)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl2
    (fun _ ↦ by positivity) fun t ↦ ?_
  exact div_le_div_of_nonneg_right (norm_pi_le_norm_toLp (ν (t + 1))) (Real.sqrt_nonneg _)

/-- Under `(1 / t) • ∑_{s=1}^t vecMulVec (ν s) (ν s) → C_mat`, `‖ν (t + 1)‖ ^ 2 / t → 0`. -/
theorem tendsto_norm_pi_sq_succ_div_zero {ν : ℕ → ι → ℝ} {C_mat : Matrix ι ι ℝ}
    (hν : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (ν s) (ν s))
      atTop (𝓝 C_mat)) :
    Tendsto (fun t : ℕ ↦ ‖ν (t + 1)‖ ^ 2 / (t : ℝ)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun t : ℕ ↦ (‖ν (t + 1)‖ / √(t : ℝ)) ^ 2) atTop (𝓝 (0 ^ 2)) :=
    (tendsto_norm_pi_succ_div_sqrt_zero hν).pow 2
  rw [zero_pow two_ne_zero] at hsq
  refine hsq.congr fun t ↦ ?_
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg t)]

/-- Under `(1 / t) • ∑_{s=1}^t vecMulVec (ν s) (ν s) → C_mat`, the shifted `ℓ^∞` running maximum
`((Finset.Icc 1 t).fold max 0 fun s ↦ ‖ν (s + 1)‖) / √t` converges to `0`. -/
theorem tendsto_fold_max_norm_pi_succ_div_sqrt_zero {ν : ℕ → ι → ℝ} {C_mat : Matrix ι ι ℝ}
    (hν : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (ν s) (ν s))
      atTop (𝓝 C_mat)) :
    Tendsto (fun t : ℕ ↦ ((Finset.Icc 1 t).fold max 0 fun s ↦ ‖ν (s + 1)‖) / √(t : ℝ))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_fold_max_norm_l2_succ_div_sqrt_zero hν)
    (fun _ ↦ div_nonneg (fold_max_zero_nonneg _ _) (Real.sqrt_nonneg _)) fun t ↦ ?_
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  refine fold_max_zero_le (Finset.Icc 1 t) (fold_max_zero_nonneg _ _) fun s hs ↦ ?_
  have hs1 : s + 1 ∈ Finset.Icc 1 (t + 1) := by
    simp only [Finset.mem_Icc] at hs ⊢
    omega
  exact (norm_pi_le_norm_toLp (ν (s + 1))).trans
    (le_fold_max_zero (f := fun u ↦ ‖WithLp.toLp 2 (ν u)‖) hs1)

/-- For positive semidefinite `C_mat` and `S` and any matrix `E_infty`, the trace
`(C_mat * E_infty * S * E_inftyᵀ).trace` is nonnegative. -/
theorem trace_mul_posSemidef_nonneg {C_mat S : Matrix ι ι ℝ}
    (hC : C_mat.PosSemidef) (hS : S.PosSemidef) (E_infty : Matrix ι ι ℝ) :
    0 ≤ (C_mat * E_infty * S * E_inftyᵀ).trace := by
  classical
  generalize hQ_def : E_infty * S * E_inftyᵀ = Q
  have htr_eq : E_inftyᴴ = E_inftyᵀ := by ext; simp
  have hQ : Q.PosSemidef := by
    rw [← hQ_def, ← htr_eq]
    exact hS.mul_mul_conjTranspose_same E_infty
  let R : Matrix ι ι ℝ := CFC.sqrt C_mat
  have hR_herm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C_mat)).isHermitian
  have hR_sq : R * R = C_mat := CFC.sqrt_mul_sqrt_self C_mat hC.nonneg
  have hassoc : C_mat * E_infty * S * E_inftyᵀ = R * (R * Q) := by
    rw [← hR_sq, ← hQ_def]
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.trace_mul_comm R (R * Q)]
  have hRQR : (R * Q * R).PosSemidef := by
    simpa only [hR_herm.eq] using hQ.conjTranspose_mul_mul_same R
  exact hRQR.trace_nonneg

omit [Fintype ι] in
variable [Finite ι] in
private lemma tendsto_cesaro_shifted_vecMulVec {ν : ℕ → ι → ℝ} {C_mat : Matrix ι ι ℝ}
    (hν : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (ν s) (ν s))
      atTop (𝓝 C_mat)) :
    Tendsto (fun t : ℕ ↦
      (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (ν (s + 1)) (ν (s + 1)))
      atTop (𝓝 C_mat) := by
  have := Fintype.ofFinite ι
  let V : ℕ → Matrix ι ι ℝ := fun s ↦ Matrix.vecMulVec (ν s) (ν s)
  have hterm : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • V (t + 1)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    refine squeeze_zero_norm ?_ (tendsto_norm_pi_sq_succ_div_zero hν)
    intro t
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    simp only [V, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Real.norm_eq_abs,
      abs_mul, abs_inv, abs_of_nonneg ht_nn, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht_nn)
    rw [sq]
    exact mul_le_mul (norm_le_pi_norm (ν (t + 1)) i) (norm_le_pi_norm (ν (t + 1)) j)
      (abs_nonneg _) (norm_nonneg _)
  have hadd := (tendsto_cesaro_shifted_pred_vecMulVec hν).add hterm
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hsplit : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  dsimp only [V]
  rw [hsplit, Finset.sum_insert (by simp; omega), smul_add, add_comm]

private lemma abs_dotProduct_mulVec_le_of_entry_le (v : ι → ℝ) (D : Matrix ι ι ℝ) {η : ℝ}
    (hη : 0 ≤ η) (hD : ∀ i j, |D i j| ≤ η) :
    |v ⬝ᵥ (D *ᵥ v)| ≤ (Fintype.card ι : ℝ) ^ 2 * η * ‖v‖ ^ 2 := by
  calc |v ⬝ᵥ (D *ᵥ v)|
      = |∑ i, v i * ∑ j, D i j * v j| := rfl
    _ ≤ ∑ i, |v i * ∑ j, D i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ‖v‖ * ((Fintype.card ι : ℝ) * η * ‖v‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul (norm_le_pi_norm v i) ?_ (abs_nonneg _) (norm_nonneg v)
        calc |∑ j, D i j * v j|
            ≤ ∑ j, |D i j * v j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : ι, η * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (hD i j) (norm_le_pi_norm v j) (abs_nonneg _) hη
          _ = (Fintype.card ι : ℝ) * η * ‖v‖ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ = (Fintype.card ι : ℝ) ^ 2 * η * ‖v‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

private lemma tendsto_cesaro_abs_quadForm_diff_zero {ν : ℕ → ι → ℝ}
    {Q : ℕ → Matrix ι ι ℝ} {C_mat Q_infty : Matrix ι ι ℝ}
    (hQ : Tendsto Q atTop (𝓝 Q_infty))
    (hν : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (ν s) (ν s))
      atTop (𝓝 C_mat)) :
    Tendsto (fun t : ℕ ↦
      (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t, |ν (s + 1) ⬝ᵥ ((Q s - Q_infty) *ᵥ ν (s + 1))|)
      atTop (𝓝 0) := by
  have htrace_shift : Tendsto
      (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t, ‖WithLp.toLp 2 (ν (s + 1))‖ ^ 2)
      atTop (𝓝 C_mat.trace) := by
    have hcont : Continuous fun M : Matrix ι ι ℝ ↦ M.trace := by
      simp only [Matrix.trace, Matrix.diag_apply]; fun_prop
    refine ((hcont.tendsto C_mat).comp (tendsto_cesaro_shifted_vecMulVec hν)).congr fun t ↦ ?_
    dsimp only [Function.comp_def]
    rw [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.trace_vecMulVec, dotProduct_self_eq_norm_toLp_sq]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M_ν : ℝ := |C_mat.trace| + 1
  let K : ℝ := ((Fintype.card ι : ℝ) ^ 2 + 1) * M_ν
  have hK_pos : 0 < K := by positivity
  let η : ℝ := ε / (2 * K)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hQ_ev : ∀ᶠ s in atTop, ∀ i j : ι, |(Q s - Q_infty) i j| ≤ η := by
    have hall : ∀ u : Finset (ι × ι), ∀ᶠ s in atTop, ∀ p ∈ u, |(Q s - Q_infty) p.1 p.2| ≤ η := by
      intro u
      classical
      induction u using Finset.induction with
      | empty => simp
      | insert p u _ ih =>
        have hp : Tendsto (fun s ↦ Q s p.1 p.2) atTop (𝓝 (Q_infty p.1 p.2)) :=
          (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hQ) p.1)) p.2
        filter_upwards [(Metric.tendsto_nhds.mp hp) η hη_pos, ih] with s hps hus q hq
        rcases Finset.mem_insert.mp hq with rfl | hqu
        · simpa only [Real.dist_eq, Matrix.sub_apply] using hps.le
        · exact hus q hqu
    exact (hall Finset.univ).mono fun s hs i j ↦ hs (i, j) (Finset.mem_univ _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hQ_ev
  let f : ℕ → ℝ := fun s ↦ |ν (s + 1) ⬝ᵥ ((Q s - Q_infty) *ᵥ ν (s + 1))|
  let C_init : ℝ := ∑ s ∈ Finset.Icc 1 N, f s
  have hinit_tendsto : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * C_init) atTop (𝓝 0) := by
    have hinv : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using hinv.mul_const C_init
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_order.mp hinit_tendsto).2 (ε / 2) (half_pos hε),
    (tendsto_order.mp htrace_shift).2 M_ν (by dsimp [M_ν]; linarith [le_abs_self C_mat.trace])]
    with t _ hinit_lt hν_lt
  have hnonneg : 0 ≤ (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t, f s :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 t) (fun s ↦ s < N), mul_add]
  have h1 : (t : ℝ)⁻¹ * ∑ s ∈ (Finset.Icc 1 t).filter (fun s ↦ s < N), f s < ε / 2 := by
    refine lt_of_le_of_lt ?_ hinit_lt
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs ⊢
    omega
  have h2 : (t : ℝ)⁻¹ * ∑ s ∈ (Finset.Icc 1 t).filter (fun s ↦ ¬ s < N), f s ≤ ε / 2 := by
    have htail_le : ∑ s ∈ (Finset.Icc 1 t).filter (fun s ↦ ¬ s < N), f s ≤
        (Fintype.card ι : ℝ) ^ 2 * η * ∑ s ∈ Finset.Icc 1 t, ‖WithLp.toLp 2 (ν (s + 1))‖ ^ 2 := by
      calc ∑ s ∈ (Finset.Icc 1 t).filter (fun s ↦ ¬ s < N), f s
          ≤ ∑ s ∈ (Finset.Icc 1 t).filter (fun s ↦ ¬ s < N),
              (Fintype.card ι : ℝ) ^ 2 * η * ‖WithLp.toLp 2 (ν (s + 1))‖ ^ 2 := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            have hsN : N ≤ s := not_lt.mp (Finset.mem_filter.mp hs).2
            refine (abs_dotProduct_mulVec_le_of_entry_le (ν (s + 1)) (Q s - Q_infty) hη_pos.le
              (hN s hsN)).trans ?_
            gcongr
            exact norm_pi_le_norm_toLp (ν (s + 1))
        _ ≤ ∑ s ∈ Finset.Icc 1 t,
              (Fintype.card ι : ℝ) ^ 2 * η * ‖WithLp.toLp 2 (ν (s + 1))‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ by positivity
        _ = (Fintype.card ι : ℝ) ^ 2 * η *
              ∑ s ∈ Finset.Icc 1 t, ‖WithLp.toLp 2 (ν (s + 1))‖ ^ 2 := by
            rw [← Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_left htail_le (show 0 ≤ (t : ℝ)⁻¹ by positivity)
    calc (t : ℝ)⁻¹ * ∑ s ∈ (Finset.Icc 1 t).filter (fun s ↦ ¬ s < N), f s
        ≤ (Fintype.card ι : ℝ) ^ 2 * η *
            ((t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t, ‖WithLp.toLp 2 (ν (s + 1))‖ ^ 2) := by
          linarith [hmul, show (t : ℝ)⁻¹ * ((Fintype.card ι : ℝ) ^ 2 * η *
              ∑ s ∈ Finset.Icc 1 t, ‖WithLp.toLp 2 (ν (s + 1))‖ ^ 2) =
            (Fintype.card ι : ℝ) ^ 2 * η *
              ((t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t, ‖WithLp.toLp 2 (ν (s + 1))‖ ^ 2) by ring]
      _ ≤ ((Fintype.card ι : ℝ) ^ 2 + 1) * η * M_ν := by
          have hcard : (Fintype.card ι : ℝ) ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 + 1 := by linarith
          exact mul_le_mul (mul_le_mul_of_nonneg_right hcard hη_pos.le) hν_lt.le
            (by positivity) (by positivity)
      _ = ε / 2 := by
          have hrew : ((Fintype.card ι : ℝ) ^ 2 + 1) * η * M_ν = K * η := by dsimp [K]; ring
          rw [hrew]
          dsimp [η]
          field_simp [hK_pos.ne']
  linarith

private lemma tendsto_quadForm_matrix_seq {E : ℕ → Matrix ι ι ℝ} {E_infty S : Matrix ι ι ℝ}
    (hE : Tendsto E atTop (𝓝 E_infty)) :
    Tendsto (fun s ↦ E s * S * (E s)ᵀ) atTop (𝓝 (E_infty * S * E_inftyᵀ)) := by
  have hmul1 : Continuous fun M : Matrix ι ι ℝ ↦ M * S :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by simp only [Matrix.mul_apply]; fun_prop
  have htr : Continuous fun M : Matrix ι ι ℝ ↦ Mᵀ :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by simp only [Matrix.transpose_apply]; fun_prop
  have hmul2 : Continuous fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ p.1 * p.2 :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by simp only [Matrix.mul_apply]; fun_prop
  exact (hmul2.tendsto (E_infty * S, E_inftyᵀ)).comp
    (((hmul1.tendsto E_infty).comp hE).prodMk_nhds ((htr.tendsto E_infty).comp hE))

/-- **Shifted-Cesàro quadratic-form convergence**: if `E s → E_infty` and
`(1 / t) • ∑_{s=1}^t vecMulVec (ν s) (ν s) → C_mat`, then for every matrix `S`,
`(1 / t) * ∑_{s=1}^t ν (s + 1) ⬝ᵥ ((E s * S * (E s)ᵀ) *ᵥ ν (s + 1))` converges to
`(C_mat * E_infty * S * E_inftyᵀ).trace`. -/
theorem tendsto_cesaro_shifted_quadForm {ν : ℕ → ι → ℝ} {E : ℕ → Matrix ι ι ℝ}
    {C_mat E_infty S : Matrix ι ι ℝ} (hE : Tendsto E atTop (𝓝 E_infty))
    (hν : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (ν s) (ν s))
      atTop (𝓝 C_mat)) :
    Tendsto
      (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t, ν (s + 1) ⬝ᵥ ((E s * S * (E s)ᵀ) *ᵥ ν (s + 1)))
      atTop (𝓝 (C_mat * E_infty * S * E_inftyᵀ).trace) := by
  let Q : ℕ → Matrix ι ι ℝ := fun s ↦ E s * S * (E s)ᵀ
  let Q_infty : Matrix ι ι ℝ := E_infty * S * E_inftyᵀ
  have hconst : Tendsto
      (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t, ν (s + 1) ⬝ᵥ (Q_infty *ᵥ ν (s + 1)))
      atTop (𝓝 (C_mat * E_infty * S * E_inftyᵀ).trace) := by
    have hcont : Continuous fun M : Matrix ι ι ℝ ↦ (M * Q_infty).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; fun_prop
    have hlim := (hcont.tendsto C_mat).comp (tendsto_cesaro_shifted_vecMulVec hν)
    have htarget : (C_mat * Q_infty).trace = (C_mat * E_infty * S * E_inftyᵀ).trace := by
      dsimp only [Q_infty]; simp only [Matrix.mul_assoc]
    rw [htarget] at hlim
    refine hlim.congr fun t ↦ ?_
    dsimp only [Function.comp_def]
    simp_rw [dotProduct_mulVec_eq_trace_vecMulVec_mul]
    rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sum_mul, Matrix.trace_sum, smul_eq_mul]
  have hdiff : Tendsto
      (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t,
        (ν (s + 1) ⬝ᵥ (Q s *ᵥ ν (s + 1)) - ν (s + 1) ⬝ᵥ (Q_infty *ᵥ ν (s + 1))))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_
      (tendsto_cesaro_abs_quadForm_diff_zero (tendsto_quadForm_matrix_seq (S := S) hE) hν)
    intro t
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg ht_nn]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht_nn)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    rw [← dotProduct_sub, ← Matrix.sub_mulVec]
  simpa [Finset.sum_sub_distrib, mul_sub] using hdiff.add hconst

/-- **Truncated shifted-Cesàro quadratic-form convergence**: if `E s → E_infty` and
`(1 / t) • ∑_{s=1}^t vecMulVec (ν s) (ν s) → C_mat`, then for every matrix `S`,
`(1 / t) * ∑_{s=1}^{t - 1} ν (s + 1) ⬝ᵥ ((E s * S * (E s)ᵀ) *ᵥ ν (s + 1))` converges to
`(C_mat * E_infty * S * E_inftyᵀ).trace`. -/
theorem tendsto_cesaro_shifted_pred_quadForm {ν : ℕ → ι → ℝ} {E : ℕ → Matrix ι ι ℝ}
    {C_mat E_infty S : Matrix ι ι ℝ} (hE : Tendsto E atTop (𝓝 E_infty))
    (hν : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (ν s) (ν s))
      atTop (𝓝 C_mat)) :
    Tendsto (fun t : ℕ ↦
      (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 (t - 1), ν (s + 1) ⬝ᵥ ((E s * S * (E s)ᵀ) *ᵥ ν (s + 1)))
      atTop (𝓝 (C_mat * E_infty * S * E_inftyᵀ).trace) := by
  let Q : ℕ → Matrix ι ι ℝ := fun s ↦ E s * S * (E s)ᵀ
  let Q_infty : Matrix ι ι ℝ := E_infty * S * E_inftyᵀ
  have hconst : Tendsto
      (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 (t - 1), ν (s + 1) ⬝ᵥ (Q_infty *ᵥ ν (s + 1)))
      atTop (𝓝 (C_mat * E_infty * S * E_inftyᵀ).trace) := by
    have hcont : Continuous fun M : Matrix ι ι ℝ ↦ (M * Q_infty).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; fun_prop
    have hlim := (hcont.tendsto C_mat).comp (tendsto_cesaro_shifted_pred_vecMulVec hν)
    have htarget : (C_mat * Q_infty).trace = (C_mat * E_infty * S * E_inftyᵀ).trace := by
      dsimp only [Q_infty]; simp only [Matrix.mul_assoc]
    rw [htarget] at hlim
    refine hlim.congr fun t ↦ ?_
    dsimp only [Function.comp_def]
    simp_rw [dotProduct_mulVec_eq_trace_vecMulVec_mul]
    rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sum_mul, Matrix.trace_sum, smul_eq_mul]
  have hdiff : Tendsto
      (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 (t - 1),
        (ν (s + 1) ⬝ᵥ (Q s *ᵥ ν (s + 1)) - ν (s + 1) ⬝ᵥ (Q_infty *ᵥ ν (s + 1))))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_
      (tendsto_cesaro_abs_quadForm_diff_zero (tendsto_quadForm_matrix_seq (S := S) hE) hν)
    intro t
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg ht_nn]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht_nn)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun s _ ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (Nat.sub_le t 1)) fun _ _ _ ↦ abs_nonneg _)
    rw [← dotProduct_sub, ← Matrix.sub_mulVec]
  simpa [Finset.sum_sub_distrib, mul_sub] using hdiff.add hconst

end CesaroVecMulVec

/-! ### Scalar Weighted i.i.d. Vector Lindeberg–Feller CLT -/

open ProbabilityTheory

section ScalarProjectionCLT

/-- Asymptotic scalar fluctuation variance `(C_mat * E_infty * S * E_inftyᵀ).trace` associated with
the Cesàro outer-product limit `C_mat`, limiting learning matrix `E_infty`, and perturbation
covariance matrix `S`. -/
def asymptoticFluctuationVar {ι : Type*} [Fintype ι] (C_mat E_infty S : Matrix ι ι ℝ) : ℝ :=
  (C_mat * E_infty * S * E_inftyᵀ).trace

/-- Definitional unfolding of `asymptoticFluctuationVar`. -/
theorem asymptoticFluctuationVar_def {ι : Type*} [Fintype ι] (C_mat E_infty S : Matrix ι ι ℝ) :
    asymptoticFluctuationVar C_mat E_infty S = (C_mat * E_infty * S * E_inftyᵀ).trace := by rfl

/-- `asymptoticFluctuationVar C_mat E_infty S` is nonnegative whenever `C_mat` and `S` are positive
semidefinite. -/
theorem asymptoticFluctuationVar_nonneg {ι : Type*} [Fintype ι] {C_mat S : Matrix ι ι ℝ}
    (hC : C_mat.PosSemidef) (hS : S.PosSemidef) (E_infty : Matrix ι ι ℝ) :
    0 ≤ asymptoticFluctuationVar C_mat E_infty S := by
  rw [asymptoticFluctuationVar_def]
  exact trace_mul_posSemidef_nonneg hC hS E_infty

private lemma memLp_toLp_of_memLp {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]
    {Y : Ω → ι → ℝ} (hY : MemLp Y 2 P) :
    MemLp (fun ω ↦ WithLp.toLp 2 (Y ω)) 2 P :=
  ((EuclideanSpace.equiv ι ℝ).symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι).comp_memLp' hY

private lemma memLp_id_map_toLp {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]
    {Y : Ω → ι → ℝ} (hY : MemLp Y 2 P) :
    MemLp id 2 (P.map (fun ω ↦ WithLp.toLp 2 (Y ω))) := by
  have hL2 := memLp_toLp_of_memLp hY
  exact (memLp_map_measure_iff aestronglyMeasurable_id hL2.aemeasurable).mpr hL2

/-- When `γ 1 ∈ L²(P)` on a finite measure space and `(1 / t) • ∑_{s=1}^t vecMulVec (ν s) (ν s)`
converges to `C_mat`, the asymptotic fluctuation variance against the Euclidean covariance matrix of
`γ 1` is nonnegative. -/
theorem asymptoticFluctuationVar_covMatrix_nonneg {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [Fintype ι] {γ : ℕ → Ω → ι → ℝ} {ν : ℕ → ι → ℝ}
    {C_mat : Matrix ι ι ℝ} (hmem : MemLp (γ 1) 2 P)
    (hν : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (ν s) (ν s))
      atTop (𝓝 C_mat))
    (E_infty : Matrix ι ι ℝ) :
    0 ≤ asymptoticFluctuationVar C_mat E_infty
      (TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (γ 1 ω)))) :=
  asymptoticFluctuationVar_nonneg (posSemidef_of_tendsto_cesaro_vecMulVec hν)
    (TauCeti.posSemidef_covMatrix _ (memLp_id_map_toLp hmem)) E_infty

private lemma isLindebergArray_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℕ → ℕ → Ω → ℝ} {k : ℕ → ℕ} (hY : IsLindebergArray Y k (fun _ ↦ P))
    (hmeas : ∀ n, ∀ j < k n, AEStronglyMeasurable (X n j) P)
    (hle : ∀ n, ∀ j < k n, ∀ ω, |X n j ω| ≤ |Y n j ω|) :
    IsLindebergArray X k (fun _ ↦ P) := by
  rw [isLindebergArray_iff]
  have hX_mem : ∀ n, ∀ j < k n, MemLp (X n j) 2 P := fun n j hj ↦
    (hY.memLp n hj).norm.mono' (hmeas n j hj) (.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using hle n j hj ω)
  refine ⟨hX_mem, fun ε hε ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hY.tendsto_sum_setIntegral hε)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun n ↦
    Finset.sum_le_sum fun j hj ↦ ?_
  have hjk : j < k n := Finset.mem_range.mp hj
  have hsub : {ω | ε < |X n j ω|} ⊆ {ω | ε < |Y n j ω|} := fun ω (hω : ε < |X n j ω|) ↦
    lt_of_lt_of_le hω (hle n j hjk ω)
  calc ∫ ω in {ω | ε < |X n j ω|}, X n j ω ^ 2 ∂P
      ≤ ∫ ω in {ω | ε < |Y n j ω|}, X n j ω ^ 2 ∂P :=
        setIntegral_mono_set (hX_mem n j hjk).integrable_sq.integrableOn
          (.of_forall fun _ ↦ sq_nonneg _) (.of_forall hsub)
    _ ≤ ∫ ω in {ω | ε < |Y n j ω|}, Y n j ω ^ 2 ∂P := by
        refine integral_mono_ae (hX_mem n j hjk).integrable_sq.integrableOn
          (hY.memLp n hjk).integrable_sq.integrableOn (.of_forall fun ω ↦ ?_)
        dsimp only
        rw [← sq_abs (X n j ω), ← sq_abs (Y n j ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hle n j hjk ω) 2

private lemma sum_icc_one_eq_sum_range_succ {M : Type*} [AddCommMonoid M] (t : ℕ) (f : ℕ → M) :
    ∑ s ∈ Finset.Icc 1 t, f s = ∑ j ∈ Finset.range t, f (j + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [icc_one_succ, Finset.sum_insert (by simp), Finset.sum_range_succ, ih, add_comm]

/-- **Scalar projection Lindeberg condition**: for identically distributed `L²(P)` vector
perturbations `γ`, a convergent matrix sequence `E s → E_infty`, and Cesàro-convergent weights
`(1 / t) • ∑_{s=1}^t vecMulVec (ν s) (ν s) → C_mat`, the triangular array
`X t j ω = (√t)⁻¹ * (ν (j + 2) ⬝ᵥ (E (j + 1) *ᵥ (γ (j + 1) ω - ∫ γ 1)))` (`j < t`) satisfies
`ProbabilityTheory.IsLindebergArray`. -/
theorem isLindebergArray_scalarProjection {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [Fintype ι] {γ : ℕ → Ω → ι → ℝ} {ν : ℕ → ι → ℝ} {E : ℕ → Matrix ι ι ℝ}
    {C_mat E_infty : Matrix ι ι ℝ} (hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P)
    (hmem : MemLp (γ 1) 2 P) (hE : Tendsto E atTop (𝓝 E_infty))
    (hν : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (ν s) (ν s))
      atTop (𝓝 C_mat)) :
    IsLindebergArray
      (fun t j ω ↦
        (√(t : ℝ))⁻¹ * (ν (j + 1 + 1) ⬝ᵥ (E (j + 1) *ᵥ (γ (j + 1) ω - ∫ ω', γ 1 ω' ∂P))))
      id (fun _ ↦ P) := by
  classical
  let μ : ι → ℝ := ∫ ω', γ 1 ω' ∂P
  let aVec : ℕ → ℕ → EuclideanSpace ℝ ι := fun t j ↦
    WithLp.toLp 2 ((√(t : ℝ))⁻¹ • ((E (j + 1))ᵀ *ᵥ ν (j + 1 + 1)))
  let Z : ℕ → Ω → ℝ := fun j ω ↦ ‖WithLp.toLp 2 (γ (j + 1) ω - μ)‖
  have hZ0 : MemLp (Z 0) 2 P := (memLp_toLp_of_memLp (hmem.sub (memLp_const μ))).norm
  have hZ_ident : ∀ j, IdentDistrib (Z j) (Z 0) P P := fun j ↦ by
    have hg : Measurable fun x : ι → ℝ ↦ ‖WithLp.toLp 2 (x - μ)‖ :=
      (continuous_norm.comp
        (((EuclideanSpace.equiv ι ℝ).symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι).continuous.comp
          (continuous_id.sub continuous_const))).measurable
    exact (hident (j + 1) (by omega)).comp hg
  have hc_sq : Tendsto (fun t ↦ ∑ j ∈ Finset.range t, ‖aVec t j‖ ^ 2) atTop
      (𝓝 (C_mat * E_infty * (1 : Matrix ι ι ℝ) * E_inftyᵀ).trace) := by
    refine (tendsto_cesaro_shifted_quadForm (S := (1 : Matrix ι ι ℝ)) hE hν).congr fun t ↦ ?_
    rw [sum_icc_one_eq_sum_range_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [aVec]
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) t)]
    congr 1
    let u : ι → ℝ := (E (j + 1))ᵀ *ᵥ ν (j + 1 + 1)
    have hu_eq : ν (j + 1 + 1) ᵥ* E (j + 1) = u := by
      ext k
      simp [u, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [Matrix.mul_one, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hu_eq]
    simp [u, dotProduct, sq]
  have hE_bdd : ∃ C_E : ℝ, 0 ≤ C_E ∧ ∀ s i k, |E s i k| ≤ C_E := by
    have hpt : ∀ i k, ∃ b : ℝ, ∀ s, |E s i k| ≤ b := fun i k ↦ by
      have hik : Tendsto (fun s ↦ |E s i k|) atTop (𝓝 |E_infty i k|) :=
        (continuous_abs.tendsto _).comp ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hE) i)) k)
      obtain ⟨b, hb⟩ := hik.bddAbove_range
      exact ⟨b, fun s ↦ hb ⟨s, rfl⟩⟩
    choose B hB using fun p : ι × ι ↦ hpt p.1 p.2
    refine ⟨(Finset.univ : Finset (ι × ι)).fold max (0 : ℝ) B, fold_max_zero_nonneg _ _,
      fun s i k ↦ (hB (i, k) s).trans (le_fold_max_zero (x := (i, k)) (Finset.mem_univ _))⟩
  obtain ⟨C_E, hCE_nn, hCE⟩ := hE_bdd
  let K_E : ℝ := √(Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * C_E)
  have hKE_nn : 0 ≤ K_E := by positivity
  have ha_le : ∀ t j, ‖aVec t j‖ ≤ K_E * (‖ν (j + 1 + 1)‖ / √(t : ℝ)) := fun t j ↦ by
    dsimp only [aVec]
    have hnorm_smul :
        ‖WithLp.toLp 2 ((√(t : ℝ))⁻¹ • ((E (j + 1))ᵀ *ᵥ ν (j + 1 + 1)))‖ =
          (√(t : ℝ))⁻¹ * ‖WithLp.toLp 2 ((E (j + 1))ᵀ *ᵥ ν (j + 1 + 1))‖ := by
      have hsmul : WithLp.toLp 2 ((√(t : ℝ))⁻¹ • ((E (j + 1))ᵀ *ᵥ ν (j + 1 + 1))) =
          (√(t : ℝ))⁻¹ • WithLp.toLp 2 ((E (j + 1))ᵀ *ᵥ ν (j + 1 + 1)) := rfl
      rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    rw [hnorm_smul, div_eq_inv_mul, ← mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
    have hcoord : ∀ k : ι,
        |((E (j + 1))ᵀ *ᵥ ν (j + 1 + 1)) k| ≤
          (Fintype.card ι : ℝ) * C_E * ‖ν (j + 1 + 1)‖ := fun k ↦ by
      calc |∑ i, E (j + 1) i k * ν (j + 1 + 1) i|
          ≤ ∑ i, |E (j + 1) i k * ν (j + 1 + 1) i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : ι, C_E * ‖ν (j + 1 + 1)‖ := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (hCE (j + 1) i k) (norm_le_pi_norm (ν (j + 1 + 1)) i)
              (abs_nonneg _) hCE_nn
        _ = (Fintype.card ι : ℝ) * C_E * ‖ν (j + 1 + 1)‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    calc ∑ k, (((E (j + 1))ᵀ *ᵥ ν (j + 1 + 1)) k) ^ 2
        ≤ ∑ _k : ι, ((Fintype.card ι : ℝ) * C_E * ‖ν (j + 1 + 1)‖) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2
      _ = (K_E * ‖ν (j + 1 + 1)‖) ^ 2 := by
          have hsq_card : √(Fintype.card ι : ℝ) ^ 2 = (Fintype.card ι : ℝ) :=
            Real.sq_sqrt (Nat.cast_nonneg _)
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [K_E, mul_pow]
          rw [hsq_card]
          ring
  have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ j < t, |‖aVec t j‖| ≤ ε := fun ε hε ↦ by
    have hmax_zero : Tendsto
        (fun t : ℕ ↦ K_E * (((Finset.Icc 1 t).fold max 0 fun s ↦ ‖ν (s + 1)‖) / √(t : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_fold_max_norm_pi_succ_div_sqrt_zero hν).const_mul K_E
    filter_upwards [(tendsto_order.mp hmax_zero).2 ε hε] with t ht j hj
    rw [abs_of_nonneg (norm_nonneg _)]
    have hj_mem : j + 1 ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine (ha_le t j).trans (le_trans ?_ ht.le)
    refine mul_le_mul_of_nonneg_left ?_ hKE_nn
    exact div_le_div_of_nonneg_right
      (le_fold_max_zero (f := fun s ↦ ‖ν (s + 1)‖) hj_mem) (Real.sqrt_nonneg _)
  have hdom : IsLindebergArray (fun t j ω ↦ ‖aVec t j‖ * Z j ω) id (fun _ ↦ P) :=
    isLindebergArray_mul_of_identDistrib hZ0 hZ_ident hc_sq hc_max
  refine isLindebergArray_of_abs_le hdom (fun t j _ ↦ ?_) (fun t j _ ω ↦ ?_)
  · have hγj : MemLp (γ (j + 1)) 2 P := (hident (j + 1) (by omega)).memLp_iff.mpr hmem
    have hcont : Continuous fun x : ι → ℝ ↦
        (√(t : ℝ))⁻¹ * (ν (j + 1 + 1) ⬝ᵥ (E (j + 1) *ᵥ (x - μ))) := by
      simp only [dotProduct, Matrix.mulVec, Pi.sub_apply]
      fun_prop
    exact hcont.comp_aestronglyMeasurable hγj.aestronglyMeasurable
  · have hinner :
        (√(t : ℝ))⁻¹ * (ν (j + 1 + 1) ⬝ᵥ (E (j + 1) *ᵥ (γ (j + 1) ω - μ))) =
          ⟪aVec t j, WithLp.toLp 2 (γ (j + 1) ω - μ)⟫ := by
      dsimp only [aVec]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Pi.smul_apply, smul_eq_mul,
        dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hinner, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    exact abs_real_inner_le_norm (aVec t j) (WithLp.toLp 2 (γ (j + 1) ω - μ))

private lemma scalarProjection_row_mean_zero {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] {γ : ℕ → Ω → ι → ℝ} (ν : ℕ → ι → ℝ)
    (E : ℕ → Matrix ι ι ℝ) (hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P)
    (hmem : MemLp (γ 1) 2 P) (t j : ℕ) :
    ∫ ω, (√(t : ℝ))⁻¹ * (ν (j + 1 + 1) ⬝ᵥ (E (j + 1) *ᵥ (γ (j + 1) ω - ∫ ω', γ 1 ω' ∂P))) ∂P =
      0 := by
  let μ : ι → ℝ := ∫ ω', γ 1 ω' ∂P
  have hγ1_int : Integrable (γ 1) P := hmem.integrable one_le_two
  have hγs_int : Integrable (γ (j + 1)) P :=
    (hident (j + 1) (by omega)).integrable_iff.mpr hγ1_int
  have hcoord : ∀ k : ι, ∫ ω, (γ (j + 1) ω k - μ k) ∂P = 0 := fun k ↦ by
    have hks : Integrable (fun ω ↦ γ (j + 1) ω k) P := integrable_pi_iff.mp hγs_int k
    have hμk : μ k = ∫ ω, γ 1 ω k ∂P :=
      ((ContinuousLinearMap.proj (R := ℝ) k).integral_comp_comm hγ1_int).symm
    have hid_k : IdentDistrib (fun ω ↦ γ (j + 1) ω k) (fun ω ↦ γ 1 ω k) P P :=
      (hident (j + 1) (by omega)).comp (measurable_pi_apply k)
    rw [integral_sub hks (integrable_const _), hid_k.integral_eq, integral_const, probReal_univ,
      one_smul, hμk, sub_self]
  let w : ι → ℝ := (E (j + 1))ᵀ *ᵥ ν (j + 1 + 1)
  have hrew : (fun ω ↦
      (√(t : ℝ))⁻¹ * (ν (j + 1 + 1) ⬝ᵥ (E (j + 1) *ᵥ (γ (j + 1) ω - μ)))) =
      fun ω ↦ ∑ k : ι, ((√(t : ℝ))⁻¹ * w k) * (γ (j + 1) ω k - μ k) := by
    ext ω
    dsimp only [w]
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.sub_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hrew, integral_finsetSum (f := fun k ω ↦ ((√(t : ℝ))⁻¹ * w k) * (γ (j + 1) ω k - μ k))
    Finset.univ fun k _ ↦
      (((integrable_pi_iff.mp hγs_int k).sub (integrable_const _)).const_mul _)]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, hcoord k, mul_zero]

private lemma scalarProjection_row_var_tendsto {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] {γ : ℕ → Ω → ι → ℝ} {ν : ℕ → ι → ℝ}
    {E : ℕ → Matrix ι ι ℝ} {C_mat E_infty : Matrix ι ι ℝ}
    (hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P) (hmem : MemLp (γ 1) 2 P)
    (hE : Tendsto E atTop (𝓝 E_infty))
    (hν : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (ν s) (ν s))
      atTop (𝓝 C_mat)) :
    Tendsto (fun t : ℕ ↦ ∑ j ∈ Finset.range t, ∫ ω,
      ((√(t : ℝ))⁻¹ * (ν (j + 1 + 1) ⬝ᵥ (E (j + 1) *ᵥ (γ (j + 1) ω - ∫ ω', γ 1 ω' ∂P)))) ^ 2 ∂P)
      atTop (𝓝 (asymptoticFluctuationVar C_mat E_infty
        (TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (γ 1 ω)))))) := by
  classical
  let μ : ι → ℝ := ∫ ω', γ 1 ω' ∂P
  let Y1 : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 (γ 1 ω)
  let S_cov : Matrix ι ι ℝ := TauCeti.covMatrix (P.map Y1)
  have hY1_mem : MemLp Y1 2 P := memLp_toLp_of_memLp hmem
  have hY1_mean : ∫ ω', Y1 ω' ∂P = WithLp.toLp 2 μ :=
    ((EuclideanSpace.equiv ι ℝ).symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι).integral_comp_comm
      (hmem.integrable one_le_two)
  rw [asymptoticFluctuationVar_def]
  refine (tendsto_cesaro_shifted_quadForm (S := S_cov) hE hν).congr fun t ↦ ?_
  by_cases ht : t = 0
  · subst ht; simp
  · rw [sum_icc_one_eq_sum_range_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let u : ι → ℝ := (E (j + 1))ᵀ *ᵥ ν (j + 1 + 1)
    have hcont_sq : Continuous fun x : ι → ℝ ↦
        (ν (j + 1 + 1) ⬝ᵥ (E (j + 1) *ᵥ (x - μ))) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Pi.sub_apply]; fun_prop
    have hid_sq : IdentDistrib
        (fun ω ↦ (ν (j + 1 + 1) ⬝ᵥ (E (j + 1) *ᵥ (γ (j + 1) ω - μ))) ^ 2)
        (fun ω ↦ (ν (j + 1 + 1) ⬝ᵥ (E (j + 1) *ᵥ (γ 1 ω - μ))) ^ 2) P P :=
      (hident (j + 1) (by omega)).comp hcont_sq.measurable
    have hpull : (fun ω ↦
        ((√(t : ℝ))⁻¹ * (ν (j + 1 + 1) ⬝ᵥ (E (j + 1) *ᵥ (γ (j + 1) ω - μ)))) ^ 2) =
        fun ω ↦ (t : ℝ)⁻¹ * (ν (j + 1 + 1) ⬝ᵥ (E (j + 1) *ᵥ (γ (j + 1) ω - μ))) ^ 2 := by
      ext ω; rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) t)]
    rw [hpull, integral_const_mul, hid_sq.integral_eq]
    congr 1
    have hquad_pt : ∀ ω, (ν (j + 1 + 1) ⬝ᵥ (E (j + 1) *ᵥ (γ 1 ω - μ))) ^ 2 =
        ⟪(Matrix.vecMulVec u u).toEuclideanLin (Y1 ω - ∫ ω', Y1 ω' ∂P),
          Y1 ω - ∫ ω', Y1 ω' ∂P⟫ := fun ω ↦ by
      have hu_dot : ν (j + 1 + 1) ⬝ᵥ (E (j + 1) *ᵥ (γ 1 ω - μ)) =
          ∑ k, u k * (γ 1 ω k - μ k) := by
        dsimp only [u]
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.sub_apply,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hu_dot, hY1_mean, sq]
      simp only [Y1, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, PiLp.sub_apply, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
      ring
    simp_rw [hquad_pt]
    rw [TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix_map hY1_mem
      (Matrix.vecMulVec u u)]
    symm
    change (Matrix.vecMulVec u u * S_cov).trace =
      ν (j + 1 + 1) ⬝ᵥ ((E (j + 1) * S_cov * (E (j + 1))ᵀ) *ᵥ ν (j + 1 + 1))
    have hu_eq : ν (j + 1 + 1) ᵥ* E (j + 1) = u := by
      ext k
      simp [u, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [← dotProduct_mulVec_eq_trace_vecMulVec_mul u S_cov]
    conv_rhs =>
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, hu_eq]

private lemma scalarProjection_row_indep {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] {γ : ℕ → Ω → ι → ℝ} (ν : ℕ → ι → ℝ) (E : ℕ → Matrix ι ι ℝ)
    (hindep : iIndepFun (fun k : ℕ ↦ γ (k + 1)) P) (t : ℕ) :
    iIndepFun ((Finset.range t).restrict fun j ω ↦
      (√(t : ℝ))⁻¹ * (ν (j + 1 + 1) ⬝ᵥ (E (j + 1) *ᵥ (γ (j + 1) ω - ∫ ω', γ 1 ω' ∂P)))) P := by
  let μ : ι → ℝ := ∫ ω', γ 1 ω' ∂P
  refine (hindep.restrict (Finset.range t)).comp
    (fun j x ↦ (√(t : ℝ))⁻¹ * (ν (j.1 + 1 + 1) ⬝ᵥ (E (j.1 + 1) *ᵥ (x - μ))))
    fun j ↦ ?_
  have hcont : Continuous fun x : ι → ℝ ↦
      (√(t : ℝ))⁻¹ * (ν (j.1 + 1 + 1) ⬝ᵥ (E (j.1 + 1) *ᵥ (x - μ))) := by
    simp only [dotProduct, Matrix.mulVec, Pi.sub_apply]; fun_prop
  exact hcont.measurable

private lemma scalarProjection_sum_eq {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [Fintype ι] (γ : ℕ → Ω → ι → ℝ) (ν : ℕ → ι → ℝ) (E : ℕ → Matrix ι ι ℝ) (t : ℕ) (ω : Ω) :
    (√(t : ℝ))⁻¹ * ∑ s ∈ Finset.Icc 1 t, ν (s + 1) ⬝ᵥ (E s *ᵥ (γ s ω - ∫ ω', γ 1 ω' ∂P)) =
      ∑ j ∈ Finset.range t,
        (√(t : ℝ))⁻¹ * (ν (j + 1 + 1) ⬝ᵥ (E (j + 1) *ᵥ (γ (j + 1) ω - ∫ ω', γ 1 ω' ∂P))) := by
  rw [sum_icc_one_eq_sum_range_succ, Finset.mul_sum]

/-- **Scalar projection central limit theorem (`charFun` form)**: under independent, identically
distributed `L²(P)` perturbations `(γ t)_{t ≥ 1}`, `E s → E_infty`, and
`(1 / t) • ∑_{s=1}^t vecMulVec (ν s) (ν s) → C_mat`, the characteristic functions of the centered
scalar projection sums converge pointwise to the centered Gaussian characteristic function with
variance `asymptoticFluctuationVar C_mat E_infty Σ`. -/
theorem tendsto_charFun_scalarProjection {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] {γ : ℕ → Ω → ι → ℝ} {ν : ℕ → ι → ℝ}
    {E : ℕ → Matrix ι ι ℝ} {C_mat E_infty : Matrix ι ι ℝ}
    (hindep : iIndepFun (fun k : ℕ ↦ γ (k + 1)) P)
    (hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P) (hmem : MemLp (γ 1) 2 P)
    (hE : Tendsto E atTop (𝓝 E_infty))
    (hν : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (ν s) (ν s))
      atTop (𝓝 C_mat))
    (r : ℝ) :
    Tendsto (fun t : ℕ ↦ charFun (P.map (fun ω ↦
        (√(t : ℝ))⁻¹ * ∑ s ∈ Finset.Icc 1 t, ν (s + 1) ⬝ᵥ (E s *ᵥ (γ s ω - ∫ ω', γ 1 ω' ∂P)))) r)
      atTop (𝓝 (charFun (gaussianReal 0 (NNReal.mk (asymptoticFluctuationVar C_mat E_infty
        (TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (γ 1 ω)))))
        (asymptoticFluctuationVar_covMatrix_nonneg hmem hν E_infty))) r)) := by
  simp_rw [scalarProjection_sum_eq P γ ν E]
  exact (isLindebergArray_scalarProjection hident hmem hE hν).tendsto_charFun_sum
    (v := NNReal.mk (asymptoticFluctuationVar C_mat E_infty
      (TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (γ 1 ω)))))
      (asymptoticFluctuationVar_covMatrix_nonneg hmem hν E_infty))
    (scalarProjection_row_indep ν E hindep)
    (fun t j _ ↦ scalarProjection_row_mean_zero ν E hident hmem t j)
    (scalarProjection_row_var_tendsto hident hmem hE hν) r

/-- **Scalar projection central limit theorem (`ProbabilityMeasure` weak-convergence form)**: the
laws of `(√t)⁻¹ * ∑_{s=1}^t ν (s + 1) ⬝ᵥ (E s *ᵥ (γ s ω - ∫ γ 1))` converge weakly in
`ProbabilityMeasure ℝ` to `gaussianReal 0 (NNReal.mk (asymptoticFluctuationVar ...) hσ_nn)`. -/
theorem tendsto_probabilityMeasure_map_scalarProjection {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] {γ : ℕ → Ω → ι → ℝ} {ν : ℕ → ι → ℝ}
    {E : ℕ → Matrix ι ι ℝ} {C_mat E_infty : Matrix ι ι ℝ}
    (hindep : iIndepFun (fun k : ℕ ↦ γ (k + 1)) P)
    (hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P) (hmem : MemLp (γ 1) 2 P)
    (hE : Tendsto E atTop (𝓝 E_infty))
    (hν : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (ν s) (ν s))
      atTop (𝓝 C_mat)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun t : ℕ ↦ ⟨P.map (fun ω ↦
        (√(t : ℝ))⁻¹ * ∑ s ∈ Finset.Icc 1 t, ν (s + 1) ⬝ᵥ (E s *ᵥ (γ s ω - ∫ ω', γ 1 ω' ∂P))),
        inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal 0 (NNReal.mk (asymptoticFluctuationVar C_mat E_infty
        (TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (γ 1 ω)))))
        (asymptoticFluctuationVar_covMatrix_nonneg hmem hν E_infty)), inferInstance⟩) := by
  simp_rw [scalarProjection_sum_eq P γ ν E]
  exact (isLindebergArray_scalarProjection hident hmem hE hν).tendsto_probabilityMeasure_map_sum
    (scalarProjection_row_indep ν E hindep)
    (fun t j _ ↦ scalarProjection_row_mean_zero ν E hident hmem t j)
    (scalarProjection_row_var_tendsto hident hmem hE hν)

/-- **Scalar projection central limit theorem (`TendstoInDistribution` form)**: the centered scalar
projection sums `(√t)⁻¹ * ∑_{s=1}^t ν (s + 1) ⬝ᵥ (E s *ᵥ (γ s ω - ∫ γ 1))` converge in
distribution to any real random variable `Z` having law
`gaussianReal 0 (NNReal.mk (asymptoticFluctuationVar C_mat E_infty Σ) hσ_nn)`. -/
theorem tendstoInDistribution_scalarProjection {Ω Ω' ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [Fintype ι] {γ : ℕ → Ω → ι → ℝ} {Z : Ω' → ℝ} {ν : ℕ → ι → ℝ}
    {E : ℕ → Matrix ι ι ℝ} {C_mat E_infty : Matrix ι ι ℝ}
    {hσ_nn : 0 ≤ asymptoticFluctuationVar C_mat E_infty
      (TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (γ 1 ω))))}
    (hindep : iIndepFun (fun k : ℕ ↦ γ (k + 1)) P)
    (hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P) (hmem : MemLp (γ 1) 2 P)
    (hE : Tendsto E atTop (𝓝 E_infty))
    (hν : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (ν s) (ν s))
      atTop (𝓝 C_mat))
    (hZ : HasLaw Z (gaussianReal 0 (NNReal.mk (asymptoticFluctuationVar C_mat E_infty
      (TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (γ 1 ω))))) hσ_nn)) P') :
    TendstoInDistribution
      (fun (t : ℕ) ω ↦
        (√(t : ℝ))⁻¹ * ∑ s ∈ Finset.Icc 1 t, ν (s + 1) ⬝ᵥ (E s *ᵥ (γ s ω - ∫ ω', γ 1 ω' ∂P)))
      atTop Z (fun _ ↦ P) P' := by
  simp_rw [scalarProjection_sum_eq P γ ν E]
  exact (isLindebergArray_scalarProjection hident hmem hE hν).tendstoInDistribution_sum
    (v := NNReal.mk (asymptoticFluctuationVar C_mat E_infty
      (TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (γ 1 ω))))) hσ_nn)
    (scalarProjection_row_indep ν E hindep)
    (fun t j _ ↦ scalarProjection_row_mean_zero ν E hident hmem t j)
    (scalarProjection_row_var_tendsto hident hmem hE hν) hZ

end ScalarProjectionCLT

/-! ### Rank-One Multivariate Gaussian Law and Agreement-Line Support -/

section AgreementLine

/-- The one-dimensional agreement subspace `ℝ ∙ toLp 2 1` in `EuclideanSpace ℝ ι` spanned by the
all-ones vector. -/
def agreementLine (ι : Type*) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  Submodule.span ℝ {WithLp.toLp 2 (1 : ι → ℝ)}

/-- Definitional unfolding of `agreementLine`. -/
theorem agreementLine_def (ι : Type*) :
    agreementLine ι = Submodule.span ℝ {WithLp.toLp 2 (1 : ι → ℝ)} := by rfl

/-- Membership characterization for `agreementLine`: a Euclidean vector lies on
the agreement line if and only if it is a real scalar multiple of `toLp 2 1`. -/
@[simp, grind =]
theorem mem_agreementLine_iff {ι : Type*} {x : EuclideanSpace ℝ ι} :
    x ∈ agreementLine ι ↔ ∃ c : ℝ, x = c • WithLp.toLp 2 (1 : ι → ℝ) := by
  rw [agreementLine_def, Submodule.mem_span_singleton]
  exact exists_congr fun _ ↦ eq_comm

/-- The agreement line `agreementLine ι` is a closed subset of `EuclideanSpace ℝ ι`. -/
theorem isClosed_agreementLine (ι : Type*) [Finite ι] :
    IsClosed (agreementLine ι : Set (EuclideanSpace ℝ ι)) := by
  have := Fintype.ofFinite ι
  exact (agreementLine ι).isClosed_of_finiteDimensional

end AgreementLine

section RankOneMultivariateGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pushing forward `gaussianReal 0 (NNReal.mk σ_sq hσ)` along scalar multiplication by
`toLp 2 (1 : ι → ℝ)` yields the centered rank-one multivariate Gaussian
`multivariateGaussian 0 (σ_sq • vecMulVec 1 1)`. -/
theorem map_smul_one_gaussianReal {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) :
    (gaussianReal 0 (NNReal.mk σ_sq hσ)).map (fun r : ℝ ↦ r • WithLp.toLp 2 (1 : ι → ℝ)) =
      multivariateGaussian 0 (σ_sq • Matrix.vecMulVec (1 : ι → ℝ) 1) := by
  let v₁ : EuclideanSpace ℝ ι := WithLp.toLp 2 (1 : ι → ℝ)
  have hf_meas : Measurable (fun r : ℝ ↦ r • v₁) := (continuous_id.smul continuous_const).measurable
  have hS : (σ_sq • Matrix.vecMulVec (1 : ι → ℝ) 1).PosSemidef :=
    posSemidef_smul_real (posSemidef_vecMulVec_self_real 1) hσ
  apply Measure.ext_of_charFun
  ext x
  rw [charFun_apply, integral_map hf_meas.aemeasurable (by fun_prop),
    charFun_multivariateGaussian hS x]
  have hreal :
      (∫ r : ℝ, Complex.exp (⟪r • v₁, x⟫ * Complex.I) ∂gaussianReal 0 (NNReal.mk σ_sq hσ)) =
        charFun (gaussianReal 0 (NNReal.mk σ_sq hσ)) ⟪x, v₁⟫ := by
    rw [charFun_apply_real]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    dsimp only
    rw [real_inner_smul_left, real_inner_comm v₁ x, mul_comm r ⟪v₁, x⟫, Complex.ofReal_mul]
  rw [hreal, charFun_gaussianReal]
  congr 1
  have hquad : x.ofLp ⬝ᵥ (σ_sq • Matrix.vecMulVec (1 : ι → ℝ) 1) *ᵥ x.ofLp =
      σ_sq * ⟪x, v₁⟫ ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [v₁, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, Matrix.mulVec,
      Matrix.vecMulVec_apply, Pi.one_apply, one_mul, mul_one, sq]
    rw [← Finset.sum_mul]
  have hcoe : ((NNReal.mk σ_sq hσ : ℝ≥0) : ℝ) = σ_sq := rfl
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, zero_mul, hcoe, hquad,
    Complex.ofReal_mul, Complex.ofReal_pow]

/-- The rank-one multivariate Gaussian `multivariateGaussian 0 (σ_sq • vecMulVec 1 1)` assigns
measure zero to the complement of the agreement line `agreementLine ι`. -/
theorem multivariateGaussian_rankOne_compl_agreementLine_eq_zero {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) :
    multivariateGaussian 0 (σ_sq • Matrix.vecMulVec (1 : ι → ℝ) 1)
      ((agreementLine ι : Set (EuclideanSpace ℝ ι))ᶜ) = 0 := by
  rw [← map_smul_one_gaussianReal hσ,
    Measure.map_apply (by fun_prop) (isClosed_agreementLine ι).isOpen_compl.measurableSet]
  have hpre : (fun r : ℝ ↦ r • WithLp.toLp 2 (1 : ι → ℝ)) ⁻¹'
      (agreementLine ι : Set (EuclideanSpace ℝ ι))ᶜ = ∅ := by
    ext r
    simp only [Set.mem_preimage, Set.mem_compl_iff, SetLike.mem_coe, mem_agreementLine_iff,
      Set.mem_empty_iff_false, iff_false, Classical.not_not]
    exact ⟨r, rfl⟩
  rw [hpre, measure_empty]

/-- The rank-one multivariate Gaussian `multivariateGaussian 0 (σ_sq • vecMulVec 1 1)` assigns full
measure `1` to the agreement line `agreementLine ι`. -/
theorem multivariateGaussian_rankOne_agreementLine_eq_one {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) :
    multivariateGaussian 0 (σ_sq • Matrix.vecMulVec (1 : ι → ℝ) 1)
      (agreementLine ι : Set (EuclideanSpace ℝ ι)) = 1 :=
  (prob_compl_eq_zero_iff (isClosed_agreementLine ι).measurableSet).mp
    (multivariateGaussian_rankOne_compl_agreementLine_eq_zero hσ)

/-- For every `0 ≤ σ_sq`, the topological support of `multivariateGaussian 0 (σ_sq • vecMulVec 1 1)`
is contained in `agreementLine ι`. -/
theorem support_multivariateGaussian_rankOne_subset {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) :
    (multivariateGaussian 0 (σ_sq • Matrix.vecMulVec (1 : ι → ℝ) 1)).support ⊆
      (agreementLine ι : Set (EuclideanSpace ℝ ι)) :=
  Measure.support_subset_of_isClosed (isClosed_agreementLine ι)
    (mem_ae_iff.mpr (multivariateGaussian_rankOne_compl_agreementLine_eq_zero hσ))

private lemma support_map_of_isClosedEmbedding {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [HereditarilyLindelofSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] (μ : Measure X) {f : X → Y}
    (hf : Topology.IsClosedEmbedding f) :
    (μ.map f).support = f '' μ.support := by
  refine Set.Subset.antisymm ?_ ?_
  · refine Measure.support_subset_of_isClosed (hf.isClosedMap _ μ.isClosed_support) ?_
    rw [mem_ae_iff, Measure.map_apply hf.continuous.measurable
      (hf.isClosedMap _ μ.isClosed_support).isOpen_compl.measurableSet,
      Set.preimage_compl, hf.injective.preimage_image]
    exact Measure.measure_compl_support
  · rintro _ ⟨x, hx, rfl⟩
    rw [Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq] at hx ⊢
    intro u hfxu hu
    rw [Measure.map_apply hf.continuous.measurable hu.measurableSet]
    exact hx (f ⁻¹' u) hfxu (hu.preimage hf.continuous)

/-- On a nonempty finite index type `ι` with strictly positive variance parameter `0 < σ_sq`, the
topological support of `multivariateGaussian 0 (σ_sq • vecMulVec 1 1)` equals the agreement line
`agreementLine ι`. -/
theorem support_multivariateGaussian_rankOne_eq [Nonempty ι] {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    (multivariateGaussian 0 (σ_sq • Matrix.vecMulVec (1 : ι → ℝ) 1)).support =
      (agreementLine ι : Set (EuclideanSpace ℝ ι)) := by
  let v₁ : EuclideanSpace ℝ ι := WithLp.toLp 2 (1 : ι → ℝ)
  have hv₁_ne : v₁ ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    intro h0
    have hi : v₁ i₀ = 0 := congr_fun (congr_arg WithLp.ofLp h0) i₀
    exact one_ne_zero hi
  have hf_emb : Topology.IsClosedEmbedding (fun r : ℝ ↦ r • v₁) :=
    isClosedEmbedding_smul_left hv₁_ne
  rw [← map_smul_one_gaussianReal hσ.le, support_map_of_isClosedEmbedding _ hf_emb,
    TauCeti.Probability.support_gaussianReal]
  have hv_ne : NNReal.mk σ_sq hσ.le ≠ 0 := fun h0 ↦ hσ.ne' (congr_arg NNReal.toReal h0)
  rw [ite_eq_right hv_ne, Set.image_univ]
  ext x
  simp [v₁, mem_agreementLine_iff, eq_comm]

end RankOneMultivariateGaussian

end Papers.arxiv_2607_18690
