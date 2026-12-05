module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Ji, Guanghui Lan, "Stochastic
   Auto-conditioned Fast Gradient Methods with Optimal Rates", arXiv:2604.06525,
   https://arxiv.org/abs/2604.06525. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06525.TrajectoryBound
public import Papers.arxiv_2604_06525.ConditionalMoments
public import Papers.arxiv_2604_06525.PredictableConcentration

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# High-Probability Convergence Guarantees for Stochastic AC-FGM

Formalization of Sections 3.2 and 4.4 of `arXiv:2604.06525` under sub-Gaussian light-tail noise
(`\label{ass:subgaussian}`): Repaired Lemma 8 (`highProb_lemma_martingale_diff`,
`\label{eqn:martingale-diff}`, with the restored `β` factor in `hpMartingaleDiff`) and Repaired
Theorem 4 (`theorem_highProb_convergence`, `\label{eqn:high-main-2}`, constants `96` and `576`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_06525

/-! ### 1. Private anytime algebraic and measurability helpers -/

section PrivateHelpers

private theorem hp_zeta_mul_ge_one {β : ℝ} (hβ : β ≤ 1 / 8) {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ zetaSeq β (fun j ↦ (j : ℝ)⁻¹) k * (1 + (k : ℝ)⁻¹) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [zetaSeq_def, show m + 2 - 1 = m + 1 from rfl,
    show (1 + ((m + 2 : ℕ) : ℝ)⁻¹ * (1 - β)) / (1 + ((m + 1 : ℕ) : ℝ)⁻¹) *
        (1 + ((m + 2 : ℕ) : ℝ)⁻¹) = ((m + 1 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) + 1 - β) *
        (((m + 2 : ℕ) : ℝ) + 1) / (((m + 2 : ℕ) : ℝ) ^ 3) by
      field_simp [(by positivity : (0 : ℝ) < (m + 1 : ℕ)).ne',
        (by positivity : (0 : ℝ) < (m + 2 : ℕ)).ne',
        (by positivity : (0 : ℝ) < 1 + ((m + 1 : ℕ) : ℝ)⁻¹).ne']; push_cast; ring,
    one_le_div (by positivity)]
  push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg (m : ℝ)]

private theorem hp_stepsize_le_nine_eighths {β η₁ : ℝ} {barL : ℕ → ℝ}
    (hβ0 : 0 < β) (hβ : β ≤ 1 / 8) (hη₁ : 0 < η₁) {k : ℕ} (hk : 2 ≤ k) :
    stepsizeAnytime β η₁ barL k ≤ (9 / 8 : ℝ) * stepsizeAnytime β η₁ barL (k - 1) := by
  match k with
  | 2 =>
    rw [stepsizeAnytime_two, show (2 : ℕ) - 1 = 1 from rfl, stepsizeAnytime_one]
    exact (guardedMin_le_growth _ _ _).trans
      (mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by linarith)]; linarith) hη₁.le)
  | m + 3 =>
    rw [stepsizeAnytime_succ_succ_succ, show m + 3 - 1 = m + 2 from rfl]
    refine (guardedMin_le_growth _ _ _).trans (mul_le_mul_of_nonneg_right ?_
      (stepsizeAnytime_pos (barL := barL) (by linarith) hη₁ (m + 2)).le)
    rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith [sq_nonneg ((m : ℝ) - 1)]

private theorem hp_stepsize_sq_step {β η₁ : ℝ} {barL : ℕ → ℝ}
    (hβ0 : 0 < β) (hβ : β ≤ 1 / 8) (hη₁ : 0 < η₁) {k : ℕ} (hk : 2 ≤ k) :
    stepsizeAnytime β η₁ barL k ^ 2 ≤ (81 / 64 : ℝ) * stepsizeAnytime β η₁ barL (k - 1) ^ 2 := by
  nlinarith only [pow_le_pow_left₀ (stepsizeAnytime_pos (by linarith) hη₁ k).le
    (hp_stepsize_le_nine_eighths (barL := barL) hβ0 hβ hη₁ hk) 2]

private theorem hp_stepsize_le_pow_nine_eighths {β η₁ : ℝ} {barL : ℕ → ℝ}
    (hβ0 : 0 < β) (hβ : β ≤ 1 / 8) (hη₁ : 0 < η₁) :
    ∀ k, stepsizeAnytime β η₁ barL k ≤ (9 / 8 : ℝ) ^ (k - 1) * η₁
  | 0 => by simp [stepsizeAnytime] | 1 => by simp
  | m + 2 => by
    have ih := hp_stepsize_le_pow_nine_eighths (barL := barL) hβ0 hβ hη₁ (m + 1)
    have hs := hp_stepsize_le_nine_eighths (barL := barL) hβ0 hβ hη₁ (k := m + 2) (by omega)
    rw [show m + 2 - 1 = m + 1 from rfl] at hs ⊢; rw [show m + 1 - 1 = m from rfl] at ih
    exact hs.trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by rw [pow_succ']; ring))

private theorem hp_stepsizeAnytime_congr {β η₁ : ℝ} {barL₁ barL₂ : ℕ → ℝ} :
    ∀ {k : ℕ}, (∀ j ∈ Icc 1 (k - 1), barL₁ j = barL₂ j) →
      stepsizeAnytime β η₁ barL₁ k = stepsizeAnytime β η₁ barL₂ k
  | 0, _ => rfl | 1, _ => rfl | 2, h => by simp [stepsizeAnytime_two, h 1 (by simp)]
  | m + 3, h => by
    rw [stepsizeAnytime_succ_succ_succ, stepsizeAnytime_succ_succ_succ,
      h (m + 2) (mem_Icc.mpr ⟨by omega, by omega⟩), hp_stepsizeAnytime_congr fun j hj ↦
        h j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩)]

private theorem hp_three_halves_rpow_le {β : ℝ} (hβ : β ≤ 1 / 8) : (3 / 2 : ℝ) ^ β ≤ 106 / 100 :=
  (rpow_le_rpow_of_exponent_le (by norm_num) hβ).trans
    ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 8 ≠ 0)).mp
      (by rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num))

private theorem hp_rpow_le_div_gammaProd {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 8) {N : ℕ}
    (hN : 1 ≤ N) :
    (((N : ℝ) + 2) / 2) ^ β ≤ (106 / 100) / gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (N + 1) := by
  rw [le_div_iff₀ (gammaProd_pos (fun _ ↦ by linarith) (fun _ ↦ by positivity) (N + 1))]
  have h := rpow_mul_gammaProd_inv_nat_le hβ0 (by linarith) (k := N + 1) (by omega)
  rw [show (((N + 1 : ℕ) : ℝ) + 1) / 2 = ((N : ℝ) + 2) / 2 by push_cast; ring] at h
  exact h.trans (hp_three_halves_rpow_le hβ)

private theorem hp_inv_gammaProd_le_rpow {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℕ}
    (hk : 1 ≤ k) :
    1 / gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k ≤ (((k : ℝ) + 1) / 2) ^ β := by
  rw [div_le_iff₀ (gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) k)]
  have h1 : (((k : ℝ) + 1) / 2) ^ β * (2 / ((k : ℝ) + 1)) ^ β = 1 := by
    rw [← mul_rpow (by positivity) (by positivity), show ((k : ℝ) + 1) / 2 * (2 / ((k : ℝ) + 1))
      = 1 by field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)], one_rpow]
  exact h1.symm.le.trans (mul_le_mul_of_nonneg_left (gammaProd_inv_nat_lower hβ0 hβ1 hk)
    (by positivity))

private theorem hp_sum_succ_rpow_sub_one_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) (K : ℕ) :
    ∑ k ∈ Icc m (K + 1), ((k : ℝ) + 1) ^ (p - 1) ≤ ((K : ℝ) + 2) ^ p / p := by
  rw [show ∑ k ∈ Icc m (K + 1), ((k : ℝ) + 1) ^ (p - 1) =
      ∑ j ∈ Icc (m + 1) (K + 2), (j : ℝ) ^ (p - 1) from
    sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ by rw [mem_Icc] at hk ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, by rw [mem_Icc] at hj ⊢; omega, by rw [mem_Icc] at hj; omega⟩)
      (fun _ _ ↦ by push_cast; rfl)]
  have h := sum_Icc_rpow_sub_one_le hp0 hp1 (K + 2)
  rw [show ((K + 2 : ℕ) : ℝ) = (K : ℝ) + 2 by push_cast; rfl] at h
  exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by omega))
    fun _ _ _ ↦ by positivity).trans h

private theorem hp_batch_div_le {w η β c s D mR : ℝ} (hw : 0 < w) (hβ : 0 < β) (hc : 0 < c)
    (hD : 0 < D) (hm : 0 < mR) (hle : w * η ^ 2 / β ^ 2 * (c * s / D ^ 2) ≤ mR) :
    η ^ 2 * (s / mR) ≤ β ^ 2 * D ^ 2 / (c * w) := by
  rw [mul_div_assoc', div_le_div_iff₀ hm (by positivity)]
  have h := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ β ^ 2 * D ^ 2)
  rw [show w * η ^ 2 / β ^ 2 * (c * s / D ^ 2) * (β ^ 2 * D ^ 2) = η ^ 2 * s * (c * w) by
    field_simp [hβ.ne', hD.ne']] at h; linarith only [h]

private theorem hp_measureReal_compl_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : Set Ω) : 1 - μ.real Aᶜ ≤ μ.real A := by
  have h := measureReal_union_le (μ := μ) A Aᶜ
  rw [Set.union_compl_self, probReal_univ] at h; linarith only [h]

private theorem hp_integral_exp_le_of_condExp_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) {Z : Ω → ℝ}
    (hZ_subg : μ[fun ω ↦ Real.exp (Z ω) | 𝒢] ≤ᵐ[μ] fun _ ↦ Real.exp 1) :
    ∫ ω, Real.exp (Z ω) ∂μ ≤ Real.exp 1 := by
  rw [← integral_condExp h𝒢]
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono_ae integrable_condExp (integrable_const _) hZ_subg

private theorem hp_condExp_inner_eq_zero_of_bounded {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) {X W : Ω → E} {M : ℝ} (hM : 0 ≤ M)
    (hX_int : Integrable X μ) (hX_ce : μ[X | 𝒢] =ᵐ[μ] 0)
    (hW_meas : StronglyMeasurable[𝒢] W) (hW_bdd : ∀ ω, ‖W ω‖ ≤ M) :
    Integrable (fun ω ↦ ⟪X ω, W ω⟫) μ ∧ μ[fun ω ↦ ⟪X ω, W ω⟫ | 𝒢] =ᵐ[μ] 0 := by
  have hbd : ∀ {v : E} {ω : Ω}, ‖v‖ ≤ M → ‖⟪X ω, v⟫‖ ≤ M * ‖X ω‖ := fun hv ↦ by
    rw [Real.norm_eq_abs, mul_comm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have hint : Integrable (fun ω ↦ ⟪X ω, W ω⟫) μ := (hX_int.norm.const_mul M).mono'
    (continuous_inner.comp_aestronglyMeasurable
      (hX_int.aestronglyMeasurable.prodMk (hW_meas.mono h𝒢).aestronglyMeasurable))
    (ae_of_all μ fun ω ↦ hbd (hW_bdd ω))
  refine ⟨hint, (ae_eq_condExp_of_forall_setIntegral_eq h𝒢 hint
    (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_) aestronglyMeasurable_zero).symm⟩
  simp only [integral_zero]; symm; let φ : ℕ → SimpleFunc Ω E := hW_meas.approxBounded M
  have hL : ∀ v : E, (fun ω ↦ ⟪X ω, v⟫) = fun ω ↦ InnerProductSpace.toDual ℝ E v (X ω) :=
    fun v ↦ funext fun ω ↦ by simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have hφ_zero : ∀ n, ∫ ω, ⟪X ω, φ n ω⟫ ∂(μ.restrict s) = 0 := fun n ↦ by
    have hsplit : ∀ ω, ⟪X ω, φ n ω⟫ =
        ∑ v ∈ (φ n).range, ((φ n) ⁻¹' {v}).indicator (fun ω' ↦ ⟪X ω', v⟫) ω := fun ω ↦ by
      rw [sum_eq_single_of_mem (φ n ω) (SimpleFunc.mem_range_self _ _)]
      · simp [Set.indicator_of_mem]
      · intro v _ hne; simp [Set.indicator_of_notMem, hne.symm]
    have hhf : ∀ v, MeasurableSet[𝒢] ((φ n) ⁻¹' {v}) :=
      fun v ↦ @SimpleFunc.measurableSet_fiber _ _ 𝒢 (φ n) v
    let : MeasurableSpace Ω := mΩ; simp_rw [hsplit]; rw [integral_finsetSum]
    · refine sum_eq_zero fun v _ ↦ ?_
      rw [setIntegral_indicator (h𝒢 _ (hhf v)), hL v,
        (InnerProductSpace.toDual ℝ E v).integral_comp_comm hX_int.integrableOn,
        ← setIntegral_condExp h𝒢 hX_int (hs.inter (hhf v)),
        setIntegral_congr_ae (h𝒢 _ (hs.inter (hhf v))) (hX_ce.mono fun ω hω _ ↦ hω)]; simp
    · exact fun v _ ↦ (((InnerProductSpace.toDual ℝ E v).integrable_comp hX_int).congr
        (ae_of_all μ fun ω ↦ congrFun (hL v).symm ω)).indicator (h𝒢 _ (hhf v)) |>.integrableOn
  have htend := tendsto_integral_of_dominated_convergence (μ := μ.restrict s) (fun ω ↦ M * ‖X ω‖)
    (fun n ↦ (continuous_inner.comp_aestronglyMeasurable (hX_int.aestronglyMeasurable.prodMk
      (((φ n).stronglyMeasurable.mono h𝒢).aestronglyMeasurable))).restrict (s := s))
    ((hX_int.norm.const_mul M).integrableOn (s := s))
    (fun n ↦ ae_of_all (μ.restrict s) fun ω ↦ hbd (hW_meas.norm_approxBounded_le hM n ω))
    (ae_of_all (μ.restrict s) fun ω ↦
      tendsto_const_nhds.inner (hW_meas.tendsto_approxBounded_of_norm_le (hW_bdd ω)))
  exact tendsto_nhds_unique (htend.congr hφ_zero) tendsto_const_nhds

private theorem hp_stronglyMeasurable_vMax {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {v : ℕ → Ω → ℝ} :
    ∀ {k : ℕ}, (∀ i ≤ k, StronglyMeasurable[fFull ℱ i] (v i)) →
      StronglyMeasurable[fFull ℱ k] (fun ω ↦ vMax (fun i ↦ v i ω) k)
  | 0, hv => hv 0 le_rfl
  | m + 1, hv => (continuous_max (α := ℝ)).comp_stronglyMeasurable
      (((hp_stronglyMeasurable_vMax fun i hi ↦
        hv i (hi.trans (Nat.le_succ m))).mono (ℱ.mono (by omega))).prodMk (hv (m + 1) le_rfl))

private theorem hp_stronglyMeasurable_stepsizeAnytime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {β η₁ : ℝ} {barL : ℕ → Ω → ℝ} :
    ∀ {k : ℕ}, (∀ j ∈ Icc 1 (k - 1), StronglyMeasurable[fFull ℱ j] (barL j)) →
      StronglyMeasurable[fFull ℱ (k - 1)] (fun ω ↦ stepsizeAnytime β η₁ (fun j ↦ barL j ω) k)
  | 0, _ => by
      change StronglyMeasurable[fFull ℱ (0 - 1)] (fun _ : Ω ↦ η₁)
      exact stronglyMeasurable_const
  | m + 1, h => stronglyMeasurable_stepsizeAnytime (ℱ := ℱ) (N := m) h (m + 1)
      (mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩)

end PrivateHelpers

/-! ### 2. High-probability events and Repaired Lemma 8 (`\label{eqn:martingale-diff}`) -/

section Lemma8

variable {E Ω : Type*} [NormedAddCommGroup E]

/-- True martingale difference `ν_k` (repaired `(eqn:martingale-difference)` with `β` factor). -/
def hpMartingaleDiff [InnerProductSpace ℝ E] (gradF : E → E) (x z g : ℕ → Ω → E)
    (η a : ℕ → Ω → ℝ) (xStar : E) (β : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  β * η k ω * ⟪g k ω - gradF (x (k - 1) ω), xStar - z (k - 1) ω⟫ /
    (a (k - 1) ω * gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k * (1 + (k : ℝ)⁻¹))

/-- Adapted iterate-boundedness event `G_k` on `j ∈ Icc 2 k` (covering `z 1, …, z (k - 1)`). -/
def hpBoundedEvent (z : ℕ → Ω → E) (a : ℕ → Ω → ℝ) (xStar : E) (D0Sq a₀ β : ℝ) (k : ℕ) : Set Ω :=
  {ω | ∀ j ∈ Icc 2 k, ‖xStar - z (j - 1) ω‖ ^ 2 / a (j - 1) ω ≤ 4 * D0Sq / (a₀ * β ^ 2)}

/-- Truncated martingale difference `νTrunc_k = 1_{G_k} ν_k`. -/
def hpMartingaleDiffTrunc [InnerProductSpace ℝ E] (gradF : E → E) (x z g : ℕ → Ω → E)
    (η a : ℕ → Ω → ℝ) (xStar : E) (D0Sq a₀ β : ℝ) (k : ℕ) : Ω → ℝ :=
  (hpBoundedEvent z a xStar D0Sq a₀ β k).indicator (hpMartingaleDiff gradF x z g η a xStar β k)

/-- Predictable sub-Gaussian scale `sPred_k` for `νTrunc_k`. -/
def hpPredictableScale (z : ℕ → Ω → E) (η a σ : ℕ → Ω → ℝ) (m : ℕ → Ω → ℕ)
    (xStar : E) (D0Sq a₀ β : ℝ) (k : ℕ) : Ω → ℝ :=
  (hpBoundedEvent z a xStar D0Sq a₀ β k).indicator fun ω ↦
    β * η k ω * σ (k - 1) ω * ‖xStar - z (k - 1) ω‖ / (a (k - 1) ω * Real.sqrt (m k ω : ℝ) *
      gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k * (1 + (k : ℝ)⁻¹))

/-- Martingale concentration event `E_{1,K}` for the truncated martingale sum. -/
def hpEvent1 [InnerProductSpace ℝ E] (gradF : E → E) (x z g : ℕ → Ω → E) (η a : ℕ → Ω → ℝ)
    (xStar : E) (D0Sq tildeD a₀ β Λ : ℝ) (K : ℕ) : Set Ω :=
  {ω | ∑ k ∈ Icc 2 (K + 1), hpMartingaleDiffTrunc gradF x z g η a xStar D0Sq a₀ β k ω ≤
      Λ * Real.sqrt (2 * β * D0Sq * tildeD ^ 2 / (cLambda Λ * a₀ ^ 2)) * (((K : ℝ) + 2) / 2) ^ β}

/-- Weighted exponential tail event `E_{2,K}` for main-update gradient noise `Z₁`. -/
def hpEvent2 (Z₁ : ℕ → Ω → ℝ) (β Λ : ℝ) (K : ℕ) : Set Ω :=
  {ω | ∑ k ∈ Icc 1 (K + 1), ((k : ℝ) + 1) ^ (β - 1) * Z₁ k ω ≤ (1 + Λ) * (((K : ℝ) + 2) ^ β / β)}

/-- Weighted exponential tail event `E_{3,K}` for current-iterate stepsize-batch noise `Z₂`. -/
def hpEvent3 (Z₂ : ℕ → Ω → ℝ) (β Λ : ℝ) (K : ℕ) : Set Ω :=
  {ω | ∑ k ∈ Icc 2 (K + 1), ((k : ℝ) + 1) ^ (β - 1) * Z₂ (k - 1) ω ≤
      (1 + Λ) * (((K : ℝ) + 2) ^ β / β)}

/-- Weighted exponential tail event `E_{4,K}` for previous-iterate stepsize-batch noise `Z₃`. -/
def hpEvent4 (Z₃ : ℕ → Ω → ℝ) (β Λ : ℝ) (K : ℕ) : Set Ω :=
  {ω | ∑ k ∈ Icc 2 (K + 1), ((k : ℝ) + 1) ^ (β - 1) * Z₃ (k - 1) ω ≤
      (1 + Λ) * (((K : ℝ) + 2) ^ β / β)}

/-- Combined stochastic-error event `E_K = E_{1,K} ∩ E_{2,K} ∩ E_{3,K} ∩ E_{4,K}`. -/
def hpEventE [InnerProductSpace ℝ E] (gradF : E → E) (x z g : ℕ → Ω → E)
    (η a Z₁ Z₂ Z₃ : ℕ → Ω → ℝ) (xStar : E) (D0Sq tildeD a₀ β Λ : ℝ) (K : ℕ) : Set Ω :=
  hpEvent1 gradF x z g η a xStar D0Sq tildeD a₀ β Λ K ∩
    hpEvent2 Z₁ β Λ K ∩ hpEvent3 Z₂ β Λ K ∩ hpEvent4 Z₃ β Λ K

/-- Smoothness-fluctuation high-probability event `F_K = {∀ k ∈ Icc 1 K, Z₄ k ≤ 1 + Λ}`. -/
def hpSmoothEvent (Z₄ : ℕ → Ω → ℝ) (Λ : ℝ) (K : ℕ) : Set Ω :=
  {ω | ∀ k ∈ Icc 1 K, Z₄ k ω ≤ 1 + Λ}

/-- Simultaneous high-probability event `S_N = (⋂ K ∈ Icc 1 N, E_K) ∩ F_N` for Theorem 4. -/
def hpGoodEvent [InnerProductSpace ℝ E] (gradF : E → E) (x z g : ℕ → Ω → E)
    (η a Z₁ Z₂ Z₃ Z₄ : ℕ → Ω → ℝ) (xStar : E) (D0Sq tildeD a₀ β Λ : ℝ) (N : ℕ) : Set Ω :=
  (⋂ K ∈ Icc 1 N, hpEventE gradF x z g η a Z₁ Z₂ Z₃ xStar D0Sq tildeD a₀ β Λ K) ∩
    hpSmoothEvent Z₄ Λ N

private theorem hpBoundedEvent_measurableSet {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {z : ℕ → Ω → E} {a : ℕ → Ω → ℝ} {xStar : E} {D0Sq a₀ β : ℝ} {k : ℕ}
    (hz : ∀ i ∈ Icc 1 (k - 1), StronglyMeasurable[fFull ℱ i] (z i))
    (ha : ∀ i ∈ Icc 1 (k - 1), StronglyMeasurable[fFull ℱ i] (a i)) :
    MeasurableSet[fFull ℱ (k - 1)] (hpBoundedEvent z a xStar D0Sq a₀ β k) := by
  rw [show hpBoundedEvent z a xStar D0Sq a₀ β k = ⋂ j ∈ Icc 2 k,
    {ω | ‖xStar - z (j - 1) ω‖ ^ 2 / a (j - 1) ω ≤ 4 * D0Sq / (a₀ * β ^ 2)} by
      ext ω; simp [hpBoundedEvent]]
  refine measurableSet_biInter (Icc 2 k) fun j hj ↦ ?_
  have hj1 : j - 1 ∈ Icc 1 (k - 1) := by rw [mem_Icc] at hj ⊢; omega
  have hm : fFull ℱ (j - 1) ≤ fFull ℱ (k - 1) := ℱ.mono (Nat.mul_le_mul_left 3 (mem_Icc.mp hj1).2)
  exact measurableSet_le (((((stronglyMeasurable_const.sub (hz (j - 1) hj1)).norm).pow
    2).mono hm).div ((ha (j - 1) hj1).mono hm)).measurable measurable_const

private theorem hpEvent_orlicz_compl_le {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ} {β Λ : ℝ} {m K : ℕ}
    (hm : 1 ≤ m) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hΛ : 0 ≤ Λ)
    (hZ_int : ∀ k ∈ Icc m (K + 1), Integrable (fun ω ↦ Real.exp (Z k ω)) μ)
    (hZ_le : ∀ k ∈ Icc m (K + 1), ∫ ω, Real.exp (Z k ω) ∂μ ≤ Real.exp 1) :
    μ.real {ω | ∑ k ∈ Icc m (K + 1), ((k : ℝ) + 1) ^ (β - 1) * Z k ω ≤
        (1 + Λ) * (((K : ℝ) + 2) ^ β / β)}ᶜ ≤ Real.exp (-Λ) := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_sum_mul_gt_le_exp_neg
    (w := fun k ↦ ((k : ℝ) + 1) ^ (β - 1)) (fun _ _ ↦ by positivity) hZ_int hZ_le Λ)
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (hp_sum_succ_rpow_sub_one_le hβ0 hβ1 hm K) (by linarith)) hω

private theorem hpSmoothEvent_compl_le {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {Z₄ : ℕ → Ω → ℝ} {Λ : ℝ} {K : ℕ}
    (hZ₄_int : ∀ k ∈ Icc 1 K, Integrable (fun ω ↦ Real.exp (Z₄ k ω)) μ)
    (hZ₄_subg : ∀ k ∈ Icc 1 K,
      μ[fun ω ↦ Real.exp (Z₄ k ω) | fStep1 ℱ k] ≤ᵐ[μ] fun _ ↦ Real.exp 1) :
    μ.real (hpSmoothEvent Z₄ Λ K)ᶜ ≤ (K : ℝ) * Real.exp (-Λ) := by
  rw [show (hpSmoothEvent Z₄ Λ K)ᶜ = ⋃ k ∈ Icc 1 K, {ω | 1 + Λ < Z₄ k ω} by
    ext ω; simp [hpSmoothEvent, and_assoc]]
  exact (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun k hk ↦
    measureReal_gt_one_add_le_exp_neg (hZ₄_int k hk) (hp_integral_exp_le_of_condExp_le
      (fStep1_le ℱ k) (hZ₄_subg k hk)) Λ).trans_eq (by simp [Nat.card_Icc]))

/-- **Repaired Lemma 8 (`\label{eqn:martingale-diff}`)**: under Assumptions 1 and 4, the event
`E_K = E_{1,K} ∩ E_{2,K} ∩ E_{3,K} ∩ E_{4,K}` satisfies
`μ.real E_K ≥ 1 - exp (-Λ^2 / 3) - 3 * exp (-Λ)` and yields the martingale-sum bound on
`G_{K+1} ∩ E_{1,K}`, the `k = 1` noise bound on `E_{2,K}`, and the unrelaxed noise-sum bound on
`E_{2,K} ∩ E_{3,K} ∩ E_{4,K}`. -/
theorem highProb_lemma_martingale_diff [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {gradF : E → E} {x z g gBarPrev gBarCurr : ℕ → Ω → E}
    {barL v σ δ Z₁ Z₂ Z₃ : ℕ → Ω → ℝ} {m n : ℕ → Ω → ℕ}
    {xStar : E} {D0Sq tildeD v₀ β η₁ Λ : ℝ} {K : ℕ}
    (hβ0 : 0 < β) (hβ : β ≤ 1 / 8) (hη₁ : 0 < η₁) (hD0 : 0 ≤ D0Sq) (htildeD : 0 < tildeD)
    (hv₀ : 0 < v₀) (hΛ : 0 ≤ Λ) (hv_zero : ∀ ω, v 0 ω = v₀)
    (hσ_nn : ∀ k ∈ Icc 1 K, ∀ ω, 0 ≤ σ k ω) (hm_pos : ∀ k ∈ Icc 1 (K + 1), ∀ ω, 1 ≤ m k ω)
    (hm_ge : ∀ k ∈ Icc 1 (K + 1), ∀ ω, ((k : ℝ) + 2) *
      stepsizeAnytime β η₁ (fun j ↦ barL j ω) k ^ 2 / β ^ 2 *
        (cLambda Λ * σ (k - 1) ω ^ 2 / tildeD ^ 2) ≤ (m k ω : ℝ))
    (hn_pos : ∀ k ∈ Icc 1 K, ∀ ω, 1 ≤ n k ω)
    (hn_ge_σδ : ∀ k ∈ Icc 1 K, ∀ ω, ((k : ℝ) + 2) *
      stepsizeAnytime β η₁ (fun j ↦ barL j ω) k ^ 2 / β ^ 2 *
        (cLambda Λ * (σ (k - 1) ω ^ 2 + δ k ω ^ 2) / tildeD ^ 2) ≤ (n k ω : ℝ))
    (hz_meas : ∀ j ∈ Icc 1 K, StronglyMeasurable[fFull ℱ j] (z j))
    (hv_meas : ∀ j ∈ Icc 1 K, StronglyMeasurable[fFull ℱ j] (v j))
    (hbarL_meas : ∀ j ∈ Icc 1 K, StronglyMeasurable[fFull ℱ j] (barL j))
    (hσ_meas : ∀ j ∈ Icc 1 K, StronglyMeasurable[fFull ℱ j] (σ j))
    (hm_meas : ∀ k ∈ Icc 2 (K + 1), Measurable[fFull ℱ (k - 1)] (m k))
    (hg_diff_meas : ∀ k ∈ Icc 2 (K + 1),
      StronglyMeasurable[fFull ℱ k] (fun ω ↦ g k ω - gradF (x (k - 1) ω)))
    (hg_diff_int : ∀ k ∈ Icc 2 (K + 1), Integrable (fun ω ↦ g k ω - gradF (x (k - 1) ω)) μ)
    (hg_unbiased : ∀ k ∈ Icc 2 (K + 1),
      μ[fun ω ↦ g k ω - gradF (x (k - 1) ω) | fFull ℱ (k - 1)] =ᵐ[μ] 0)
    (hZ₁_nn : ∀ k ∈ Icc 1 (K + 1), ∀ ω, 0 ≤ Z₁ k ω)
    (hZ₁_int : ∀ k ∈ Icc 1 (K + 1), Integrable (fun ω ↦ Real.exp (Z₁ k ω)) μ)
    (hZ₁_subg : ∀ k ∈ Icc 1 (K + 1),
      μ[fun ω ↦ Real.exp (Z₁ k ω) | fFull ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ Real.exp 1)
    (hZ₁_dom : ∀ k ∈ Icc 1 (K + 1), ∀ ω,
      ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2 ≤ σ (k - 1) ω ^ 2 / (m k ω : ℝ) * Z₁ k ω)
    (hZ₂_nn : ∀ k ∈ Icc 1 K, ∀ ω, 0 ≤ Z₂ k ω)
    (hZ₂_int : ∀ k ∈ Icc 1 K, Integrable (fun ω ↦ Real.exp (Z₂ k ω)) μ)
    (hZ₂_subg : ∀ k ∈ Icc 1 K, μ[fun ω ↦ Real.exp (Z₂ k ω) | fStep1 ℱ k] ≤ᵐ[μ] fun _ ↦ Real.exp 1)
    (hZ₂_dom : ∀ k ∈ Icc 1 K, ∀ ω,
      ‖gBarCurr k ω - gradF (x k ω)‖ ^ 2 ≤ δ k ω ^ 2 / (n k ω : ℝ) * Z₂ k ω)
    (hZ₃_nn : ∀ k ∈ Icc 1 K, ∀ ω, 0 ≤ Z₃ k ω)
    (hZ₃_int : ∀ k ∈ Icc 1 K, Integrable (fun ω ↦ Real.exp (Z₃ k ω)) μ)
    (hZ₃_subg : ∀ k ∈ Icc 1 K, μ[fun ω ↦ Real.exp (Z₃ k ω) | fStep1 ℱ k] ≤ᵐ[μ] fun _ ↦ Real.exp 1)
    (hZ₃_dom : ∀ k ∈ Icc 1 K, ∀ ω,
      ‖gBarPrev k ω - gradF (x (k - 1) ω)‖ ^ 2 ≤ σ (k - 1) ω ^ 2 / (n k ω : ℝ) * Z₃ k ω) :
    let γ : ℕ → ℝ := fun j ↦ (j : ℝ)⁻¹; let Γ : ℕ → ℝ := gammaProd (fun _ ↦ β) γ
    let η : ℕ → Ω → ℝ := fun k ω ↦ stepsizeAnytime β η₁ (fun j ↦ barL j ω) k
    let a : ℕ → Ω → ℝ := fun k ω ↦ aSeq (ctildeLambda Λ) β (fun i ↦ v i ω) k
    let a₀ : ℝ := ctildeLambda Λ / β * v₀
    let E_K : Set Ω := hpEventE gradF x z g η a Z₁ Z₂ Z₃ xStar D0Sq tildeD a₀ β Λ K
    let Δ : ℕ → Ω → ℝ := fun k ω ↦ gradNoiseSq (g k ω - gradF (x (k - 1) ω))
      (g (k - 1) ω - gradF (x (k - 2) ω)) (gBarCurr (k - 1) ω - gradF (x (k - 1) ω))
      (gBarPrev (k - 1) ω - gradF (x (k - 2) ω))
    1 - Real.exp (-Λ ^ 2 / 3) - 3 * Real.exp (-Λ) ≤ μ.real E_K ∧
    μ.real E_Kᶜ ≤ Real.exp (-Λ ^ 2 / 3) + 3 * Real.exp (-Λ) ∧
    (∀ ω ∈ hpBoundedEvent z a xStar D0Sq a₀ β (K + 1) ∩
        hpEvent1 gradF x z g η a xStar D0Sq tildeD a₀ β Λ K,
      ∑ k ∈ Icc 2 (K + 1), hpMartingaleDiff gradF x z g η a xStar β k ω ≤
        Λ * Real.sqrt (2 * β * D0Sq * tildeD ^ 2 / (cLambda Λ * a₀ ^ 2)) *
          (((K : ℝ) + 2) / 2) ^ β) ∧
    (∀ ω ∈ hpEvent2 Z₁ β Λ K,
      η₁ ^ 2 * ‖g 1 ω - gradF (x 0 ω)‖ ^ 2 / a₀ ≤
        2 / 3 * β * (1 + Λ) * (((K : ℝ) + 2) / 2) ^ β * tildeD ^ 2 / (cLambda Λ * a₀)) ∧
    (∀ ω ∈ hpEvent2 Z₁ β Λ K ∩ hpEvent3 Z₂ β Λ K ∩ hpEvent4 Z₃ β Λ K,
      ∑ k ∈ Icc 2 (K + 1),
        16 * β * η k ω ^ 2 * Δ k ω / (a (k - 1) ω * zetaSeq β γ k * Γ k * (1 + γ k)) ≤
      307 / 4 * β ^ 2 * (1 + Λ) * (((K : ℝ) + 2) / 2) ^ β * tildeD ^ 2 / (cLambda Λ * a₀)) := by
  intro γ Γ η a a₀ E_K Δ; have hβ1 : β < 1 := by linarith
  have hcΛ : 0 < cLambda Λ := by rw [cLambda_def]; nlinarith
  have hct : 0 < ctildeLambda Λ := by rw [ctildeLambda_def]; linarith
  have ha₀ : 0 < a₀ := mul_pos (div_pos hct hβ0) hv₀
  have ha_ge : ∀ k ω, a₀ ≤ a k ω := fun k ω ↦ (show a₀ = a 0 ω by
    simp [a, aSeq_def, hv_zero ω, a₀]) ▸ monotone_aSeq (by positivity) _ (Nat.zero_le k)
  have ha_pos : ∀ k ω, 0 < a k ω := fun k ω ↦ lt_of_lt_of_le ha₀ (ha_ge k ω)
  have hGk : ∀ k, 0 < Γ k := fun k ↦ gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) k
  have h1γ : ∀ k, 0 < 1 + γ k := fun k ↦ by dsimp only [γ]; positivity
  have hsub2 : Icc 2 (K + 1) ⊆ Icc 1 (K + 1) := Icc_subset_Icc_left (by omega)
  set G := hpBoundedEvent z a xStar D0Sq a₀ β; set E2 := hpEvent2 Z₁ β Λ K
  set E1 := hpEvent1 gradF x z g η a xStar D0Sq tildeD a₀ β Λ K
  set E3 := hpEvent3 Z₂ β Λ K; set E4 := hpEvent4 Z₃ β Λ K
  have hG_bd : ∀ k ∈ Icc 2 (K + 1), ∀ ω ∈ G k,
      β ^ 2 * (‖xStar - z (k - 1) ω‖ ^ 2 / a (k - 1) ω) ≤ 4 * D0Sq / a₀ := fun k hk _ hG ↦
    (mul_le_mul_of_nonneg_left (hG k (mem_Icc.mpr ⟨(mem_Icc.mp hk).1, le_rfl⟩))
      (sq_nonneg β)).trans_eq (by field_simp [hβ0.ne', ha₀.ne'])
  have h1_batch : ∀ k ∈ Icc 2 (K + 1), ∀ ω, η k ω ^ 2 * (σ (k - 1) ω ^ 2 / (m k ω : ℝ)) ≤
      β ^ 2 * tildeD ^ 2 / (cLambda Λ * ((k : ℝ) + 1)) := fun k hk ω ↦
    (hp_batch_div_le (by positivity) hβ0 hcΛ htildeD (Nat.cast_pos.mpr (hm_pos k (hsub2 hk) ω))
      (hm_ge k (hsub2 hk) ω)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) hcΛ.le))
  have hEc : μ.real E_Kᶜ ≤ Real.exp (-Λ ^ 2 / 3) + 3 * Real.exp (-Λ) := by
    have ha_meas : ∀ j ∈ Icc 1 K, StronglyMeasurable[fFull ℱ j] (a j) := fun j hj ↦
      (hp_stronglyMeasurable_vMax fun i hi ↦ match i with
        | 0 => (funext hv_zero : v 0 = fun _ ↦ v₀) ▸ stronglyMeasurable_const
        | r + 1 => hv_meas (r + 1) (mem_Icc.mpr ⟨Nat.succ_pos r,
            hi.trans (mem_Icc.mp hj).2⟩)).const_mul (ctildeLambda Λ / β)
    have hE1_c : μ.real E1ᶜ ≤ Real.exp (-Λ ^ 2 / 3) := by
      set cK := 2 * β * D0Sq * tildeD ^ 2 / (cLambda Λ * a₀ ^ 2)
      set RK := (((K : ℝ) + 2) / 2) ^ β; set B := cK * RK ^ 2
      have hsqrtB : Real.sqrt B = Real.sqrt cK * RK := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      rw [show E1ᶜ = {ω | Λ * Real.sqrt B < ∑ k ∈ Icc 2 (K + 1),
            hpMartingaleDiffTrunc gradF x z g η a xStar D0Sq a₀ β k ω} by
        ext ω; simp only [Set.mem_compl_iff, E1, hpEvent1, Set.mem_ofPred_eq, not_le, hsqrtB]
        rw [← mul_assoc]]
      have hsubK : ∀ {k}, k ∈ Icc 2 (K + 1) → Icc 1 (k - 1) ⊆ Icc 1 K := fun hk ↦
        Icc_subset_Icc_right (by have := (mem_Icc.mp hk).2; omega)
      have hη_meas : ∀ k ∈ Icc 2 (K + 1), StronglyMeasurable[fFull ℱ (k - 1)] (η k) :=
        fun k hk ↦ hp_stronglyMeasurable_stepsizeAnytime fun j hj ↦ hbarL_meas j (hsubK hk hj)
      have hG_meas : ∀ k ∈ Icc 2 (K + 1), MeasurableSet[fFull ℱ (k - 1)] (G k) := fun k hk ↦
        hpBoundedEvent_measurableSet (fun i hi ↦ hz_meas i (hsubK hk hi))
          (fun i hi ↦ ha_meas i (hsubK hk hi))
      let w : ℕ → Ω → E := fun k ↦ (G k).indicator fun ω ↦
        (β * η k ω / (a (k - 1) ω * Γ k * (1 + γ k))) • (xStar - z (k - 1) ω)
      have hw_meas : ∀ k ∈ Icc 2 (K + 1), StronglyMeasurable[fFull ℱ (k - 1)] (w k) := fun k hk ↦ by
        have hk1 : k - 1 ∈ Icc 1 K := by rw [mem_Icc] at hk ⊢; omega
        exact ((((hη_meas k hk).const_mul β).div (((ha_meas (k - 1) hk1).mul
          stronglyMeasurable_const).mul stronglyMeasurable_const)).smul
          (stronglyMeasurable_const.sub (hz_meas (k - 1) hk1))).indicator (hG_meas k hk)
      have hw_eq : ∀ k, hpMartingaleDiffTrunc gradF x z g η a xStar D0Sq a₀ β k =
          fun ω ↦ ⟪g k ω - gradF (x (k - 1) ω), w k ω⟫ := fun k ↦ funext fun ω ↦ by
        dsimp only [hpMartingaleDiffTrunc, w]; by_cases hG : ω ∈ G k
        · rw [Set.indicator_of_mem hG, Set.indicator_of_mem hG, hpMartingaleDiff,
            real_inner_smul_right]; ring
        · rw [Set.indicator_of_notMem hG, Set.indicator_of_notMem hG, inner_zero_right]
      have hw_ce : ∀ k ∈ Icc 2 (K + 1),
          Integrable (fun ω ↦ ⟪g k ω - gradF (x (k - 1) ω), w k ω⟫) μ ∧
          μ[fun ω ↦ ⟪g k ω - gradF (x (k - 1) ω), w k ω⟫ | fFull ℱ (k - 1)] =ᵐ[μ] 0 :=
        fun k hk ↦ hp_condExp_inner_eq_zero_of_bounded (fFull_le ℱ (k - 1))
          (M := (9 / 8 : ℝ) ^ (k - 1) * η₁ * (2 * Real.sqrt D0Sq) / (a₀ * Γ k * (1 + γ k)))
          (by have := hGk k; have := h1γ k; positivity) (hg_diff_int k hk) (hg_unbiased k hk)
          (hw_meas k hk) fun ω ↦ by
            have hΓk := hGk k; have h1γk := h1γ k; dsimp only [w]; by_cases hG : ω ∈ G k
            · rw [Set.indicator_of_mem hG, norm_smul, Real.norm_eq_abs]
              have := stepsizeAnytime_pos (barL := fun j ↦ barL j ω) hβ1 hη₁ k
              have hak := ha_pos (k - 1) ω; rw [abs_of_pos (by positivity)]
              have hnorm : β * ‖xStar - z (k - 1) ω‖ / a (k - 1) ω ≤ 2 * Real.sqrt D0Sq / a₀ :=
                le_of_sq_le_sq (by
                  rw [div_pow, mul_pow, div_pow, mul_pow, sq_sqrt hD0,
                    show β ^ 2 * ‖xStar - z (k - 1) ω‖ ^ 2 / a (k - 1) ω ^ 2 = (β ^ 2 *
                      (‖xStar - z (k - 1) ω‖ ^ 2 / a (k - 1) ω)) * (1 / a (k - 1) ω) by
                      field_simp [hak.ne']]
                  exact (mul_le_mul (hG_bd k hk ω hG) (one_div_le_one_div_of_le ha₀
                    (ha_ge (k - 1) ω)) (by positivity) (by positivity)).trans_eq (by ring))
                  (by positivity)
              rw [show β * η k ω / (a (k - 1) ω * Γ k * (1 + γ k)) * ‖xStar - z (k - 1) ω‖ =
                η k ω * (β * ‖xStar - z (k - 1) ω‖ / a (k - 1) ω) / (Γ k * (1 + γ k)) by
                field_simp [hak.ne', hΓk.ne', h1γk.ne']]
              exact (div_le_div_of_nonneg_right (mul_le_mul (hp_stepsize_le_pow_nine_eighths hβ0 hβ
                hη₁ k) hnorm (by positivity) (by positivity)) (by positivity)).trans_eq
                (by field_simp [ha₀.ne', hΓk.ne', h1γk.ne'])
            · rw [Set.indicator_of_notMem hG, norm_zero]; positivity
      have hvar : ∀ ω, ∑ k ∈ Icc 2 (K + 1),
          hpPredictableScale z η a σ m xStar D0Sq a₀ β k ω ^ 2 ≤ B := fun ω ↦ by
        have hterm : ∀ k ∈ Icc 2 (K + 1), hpPredictableScale z η a σ m xStar D0Sq a₀ β k ω ^ 2 ≤
            (2 * β * cK / (2 : ℝ) ^ (2 * β)) * ((k : ℝ) + 1) ^ (2 * β - 1) := fun k hk ↦ by
          dsimp only [hpPredictableScale]; by_cases hG : ω ∈ G k
          · rw [Set.indicator_of_mem hG]
            have hak := ha_pos (k - 1) ω; have hΓk := hGk k; have h1γk := h1γ k
            have hmk : (0 : ℝ) < (m k ω : ℝ) := Nat.cast_pos.mpr (hm_pos k (hsub2 hk) ω)
            have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have hf4 : (1 / Γ k) ^ 2 * (1 / (1 + γ k) ^ 2) ≤
                ((k : ℝ) + 1) ^ (2 * β) / (2 : ℝ) ^ (2 * β) := by
              have h1γ2 : 1 / (1 + γ k) ^ 2 ≤ 1 := by
                rw [div_le_one (by positivity)]
                nlinarith only [(by dsimp only [γ]; positivity : (0 : ℝ) ≤ γ k)]
              refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (hp_inv_gammaProd_le_rpow hβ0 hβ1
                (by have := (mem_Icc.mp hk).1; omega)) 2) h1γ2 (by positivity)
                (by positivity)).trans_eq ?_
              rw [mul_one, ← rpow_natCast, ← rpow_mul (by positivity), Nat.cast_ofNat,
                mul_comm β 2, div_rpow (by positivity) (by norm_num)]
            rw [show (β * η k ω * σ (k - 1) ω * ‖xStar - z (k - 1) ω‖ /
                (a (k - 1) ω * Real.sqrt (m k ω : ℝ) * Γ k * (1 + γ k))) ^ 2 =
                (β ^ 2 * (‖xStar - z (k - 1) ω‖ ^ 2 / a (k - 1) ω)) * (1 / a (k - 1) ω) *
                  (η k ω ^ 2 * (σ (k - 1) ω ^ 2 / (m k ω : ℝ))) *
                  ((1 / Γ k) ^ 2 * (1 / (1 + γ k) ^ 2)) by
              simp only [div_pow, mul_pow, sq_sqrt hmk.le]
              field_simp [hak.ne', hmk.ne', hΓk.ne', h1γk.ne']]
            refine (mul_le_mul (mul_le_mul (mul_le_mul (hG_bd k hk ω hG)
              (one_div_le_one_div_of_le ha₀ (ha_ge (k - 1) ω)) (by positivity) (by positivity))
              (h1_batch k hk ω) (by positivity) (by positivity)) hf4 (by positivity)
              (by positivity)).trans_eq ?_
            dsimp only [cK]; rw [rpow_sub hk1_pos, rpow_one]
            field_simp [ha₀.ne', hcΛ.ne', hk1_pos.ne',
              (rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (2 * β)).ne']; ring
          · rw [Set.indicator_of_notMem hG, zero_pow (by norm_num : 2 ≠ 0)]; positivity
        refine ((sum_le_sum hterm).trans_eq (mul_sum _ _ _).symm).trans ((mul_le_mul_of_nonneg_left
          (hp_sum_succ_rpow_sub_one_le (by linarith) (by linarith) (by omega) K)
          (by positivity)).trans_eq ?_)
        dsimp only [B, RK]; rw [← rpow_natCast ((((K : ℝ) + 2) / 2) ^ β), ← rpow_mul
          (by positivity), Nat.cast_ofNat, mul_comm β 2, div_rpow (by positivity) (by norm_num)]
        field_simp [hβ0.ne', (rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (2 * β)).ne']
      refine subgaussian_martingale_concentration_predictable (ℱ := fFullFiltration ℱ)
        (by decide : 1 ≤ 2) (by positivity) ?_ ?_ ?_ (fun k hk ↦ hw_eq k ▸ (hw_ce k hk).1)
        (fun k hk ↦ hZ₁_nn k (hsub2 hk)) (fun k hk ↦ hZ₁_int k (hsub2 hk))
        (fun k hk ↦ hw_eq k ▸ (hw_ce k hk).2) (fun k hk ↦ hZ₁_subg k (hsub2 hk)) ?_
        (ae_of_all μ hvar) hΛ
      · intro k hk; have hk1 : k - 1 ∈ Icc 1 K := by rw [mem_Icc] at hk ⊢; omega
        exact (((((hη_meas k hk).const_mul β).mul (hσ_meas (k - 1) hk1)).mul
          (stronglyMeasurable_const.sub (hz_meas (k - 1) hk1)).norm).div
          ((((ha_meas (k - 1) hk1).mul (Real.continuous_sqrt.measurable.comp ((measurable_from_top
            : Measurable (Nat.cast : ℕ → ℝ)).comp (hm_meas k hk))).stronglyMeasurable).mul
            stronglyMeasurable_const).mul stronglyMeasurable_const)).indicator (hG_meas k hk)
      · intro k hk ω; have hk1 : k - 1 ∈ Icc 1 K := by rw [mem_Icc] at hk ⊢; omega
        dsimp only [hpPredictableScale]; by_cases hG : ω ∈ G k
        · rw [Set.indicator_of_mem hG]
          have := stepsizeAnytime_pos (barL := fun j ↦ barL j ω) hβ1 hη₁ k
          have := ha_pos (k - 1) ω; have := hGk k; have := hσ_nn (k - 1) hk1 ω; positivity
        · rw [Set.indicator_of_notMem hG]
      · intro k hk; rw [hw_eq k]
        exact continuous_inner.comp_stronglyMeasurable
          ((hg_diff_meas k hk).prodMk ((hw_meas k hk).mono (ℱ.mono (by omega))))
      · intro k hk; refine ae_of_all μ fun ω ↦ ?_
        dsimp only [hpMartingaleDiffTrunc, hpPredictableScale]; by_cases hG : ω ∈ G k
        · rw [Set.indicator_of_mem hG, Set.indicator_of_mem hG, hpMartingaleDiff]
          have hmk : (0 : ℝ) < (m k ω : ℝ) := Nat.cast_pos.mpr (hm_pos k (hsub2 hk) ω)
          have hak := ha_pos (k - 1) ω; have hΓk := hGk k; have h1γk := h1γ k
          have hcs : ⟪g k ω - gradF (x (k - 1) ω), xStar - z (k - 1) ω⟫ ^ 2 ≤
              σ (k - 1) ω ^ 2 / (m k ω : ℝ) * Z₁ k ω * ‖xStar - z (k - 1) ω‖ ^ 2 := by
            have h := pow_le_pow_left₀ (abs_nonneg _)
              (abs_real_inner_le_norm (g k ω - gradF (x (k - 1) ω)) (xStar - z (k - 1) ω)) 2
            rw [sq_abs, mul_pow] at h
            exact h.trans (mul_le_mul_of_nonneg_right (hZ₁_dom k (hsub2 hk) ω) (sq_nonneg _))
          refine (le_of_eq (by rw [div_pow, mul_pow]; ring)).trans ((mul_le_mul_of_nonneg_left hcs
            (by positivity : 0 ≤ (β * η k ω) ^ 2 / (a (k - 1) ω * Γ k * (1 + γ k)) ^ 2)).trans_eq
            (by dsimp only [Γ, γ] at hΓk h1γk ⊢; simp only [div_pow, mul_pow, sq_sqrt hmk.le]
                field_simp [hak.ne', hmk.ne', hΓk.ne', h1γk.ne']))
        · rw [Set.indicator_of_notMem hG, Set.indicator_of_notMem hG]; simp
    have hstep1 : ∀ {Z : ℕ → Ω → ℝ}, (∀ k ∈ Icc 1 K, Integrable (fun ω ↦ Real.exp (Z k ω)) μ) →
        (∀ k ∈ Icc 1 K, μ[fun ω ↦ Real.exp (Z k ω) | fStep1 ℱ k] ≤ᵐ[μ] fun _ ↦ Real.exp 1) →
        μ.real {ω | ∑ k ∈ Icc 2 (K + 1), ((k : ℝ) + 1) ^ (β - 1) * Z (k - 1) ω ≤
          (1 + Λ) * (((K : ℝ) + 2) ^ β / β)}ᶜ ≤ Real.exp (-Λ) := fun {Z} hI hS ↦
      hpEvent_orlicz_compl_le (Z := fun k ↦ Z (k - 1)) (by omega) hβ0 (by linarith) hΛ
        (fun k hk ↦ hI (k - 1) (by rw [mem_Icc] at hk ⊢; omega))
        (fun k hk ↦ hp_integral_exp_le_of_condExp_le (fStep1_le ℱ (k - 1))
          (hS (k - 1) (by rw [mem_Icc] at hk ⊢; omega)))
    rw [show E_Kᶜ = ((E1ᶜ ∪ E2ᶜ) ∪ E3ᶜ) ∪ E4ᶜ by
      dsimp only [E_K, hpEventE]; rw [Set.compl_inter, Set.compl_inter, Set.compl_inter]]
    have hE2_c : μ.real E2ᶜ ≤ Real.exp (-Λ) :=
      hpEvent_orlicz_compl_le (by omega) hβ0 (by linarith) hΛ hZ₁_int fun k hk ↦
        hp_integral_exp_le_of_condExp_le (fFull_le ℱ (k - 1)) (hZ₁_subg k hk)
    have hE3_c : μ.real E3ᶜ ≤ Real.exp (-Λ) := hstep1 hZ₂_int hZ₂_subg
    have hE4_c : μ.real E4ᶜ ≤ Real.exp (-Λ) := hstep1 hZ₃_int hZ₃_subg
    have hu1 := measureReal_union_le (μ := μ) ((E1ᶜ ∪ E2ᶜ) ∪ E3ᶜ) E4ᶜ
    have hu2 := measureReal_union_le (μ := μ) (E1ᶜ ∪ E2ᶜ) E3ᶜ
    have hu3 := measureReal_union_le (μ := μ) E1ᶜ E2ᶜ
    linarith
  refine ⟨by linarith only [hp_measureReal_compl_ge (μ := μ) E_K, hEc], hEc, ?_, ?_, ?_⟩
  · rintro ω ⟨hG, hE1⟩
    rw [sum_congr rfl fun k hk ↦ by
      have hGk' : ω ∈ G k := fun j hj ↦ hG j (Icc_subset_Icc_right (mem_Icc.mp hk).2 hj)
      exact (Set.indicator_of_mem hGk' _).symm]; exact hE1
  · intro ω hE2; have hm1 : 1 ∈ Icc 1 (K + 1) := mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hZ₁_le : Z₁ 1 ω ≤ 2 * (1 + Λ) * (((K : ℝ) + 2) / 2) ^ β / β := by
      have h1 := (single_le_sum (f := fun k : ℕ ↦ ((k : ℝ) + 1) ^ (β - 1) * Z₁ k ω)
        (fun k hk ↦ mul_nonneg (by positivity) (hZ₁_nn k hk ω)) hm1).trans hE2
      norm_num at h1; have h2p : (0 : ℝ) < (2 : ℝ) ^ (β - 1) := by positivity
      have h := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr h2p).le
      rw [inv_mul_cancel_left₀ h2p.ne'] at h; refine h.trans_eq ?_
      rw [rpow_sub (by norm_num : (0 : ℝ) < 2), rpow_one, inv_div,
        div_rpow (by positivity) (by norm_num)]
      field_simp [hβ0.ne', (rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) β).ne']
    have hησ := hp_batch_div_le (w := 3) (by norm_num) hβ0 hcΛ htildeD
      (Nat.cast_pos.mpr (hm_pos 1 hm1 ω))
      (by simpa [stepsizeAnytime_one, show (1 : ℝ) + 2 = 3 by norm_num] using hm_ge 1 hm1 ω)
    have hmul_dom : η 1 ω ^ 2 * ‖g 1 ω - gradF (x 0 ω)‖ ^ 2 ≤
        (η₁ ^ 2 * (σ 0 ω ^ 2 / (m 1 ω : ℝ))) * Z₁ 1 ω := by
      have hm1_dom := mul_le_mul_of_nonneg_left (hZ₁_dom 1 hm1 ω) (sq_nonneg η₁)
      simpa only [η, stepsizeAnytime_one, Nat.sub_self, mul_assoc] using hm1_dom
    refine (div_le_div_of_nonneg_right (hmul_dom.trans
      (mul_le_mul hησ hZ₁_le (hZ₁_nn 1 hm1 ω) (by positivity))) ha₀.le).trans_eq ?_
    field_simp [hβ0.ne', hcΛ.ne', ha₀.ne']
  · rintro ω ⟨⟨hE2, hE3⟩, hE4⟩; set S0 := (1 + Λ) * (((K : ℝ) + 2) ^ β / β)
    have hstep : ∀ k ∈ Icc 2 (K + 1),
        16 * β * η k ω ^ 2 * Δ k ω / (a (k - 1) ω * zetaSeq β γ k * Γ k * (1 + γ k)) ≤
        (16 * β ^ 3 * tildeD ^ 2 / ((2 : ℝ) ^ β * cLambda Λ * a₀)) *
          (((k : ℝ) + 1) ^ (β - 1) * Z₁ k ω + 81 / 64 * ((k : ℝ) + 1) ^ (β - 1) * Z₁ (k - 1) ω +
            81 / 64 * ((k : ℝ) + 1) ^ (β - 1) * Z₂ (k - 1) ω +
            81 / 64 * ((k : ℝ) + 1) ^ (β - 1) * Z₃ (k - 1) ω) := fun k hk ↦ by
      have hk2 : 2 ≤ k := (mem_Icc.mp hk).1; have hΓk := hGk k
      have hk1 : k - 1 ∈ Icc 1 K := by rw [mem_Icc] at hk ⊢; omega
      have hk1' : k - 1 ∈ Icc 1 (K + 1) := by rw [mem_Icc] at hk ⊢; omega
      have hΔ_nn : 0 ≤ Δ k ω := gradNoiseSq_nonneg _ _ _ _
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      set C0 := β ^ 2 * tildeD ^ 2 / (cLambda Λ * ((k : ℝ) + 1))
      have hpref : 16 * β * η k ω ^ 2 * Δ k ω / (a (k - 1) ω * zetaSeq β γ k * Γ k * (1 + γ k)) ≤
          (16 * β / ((2 : ℝ) ^ β * a₀)) * ((k : ℝ) + 1) ^ β * (η k ω ^ 2 * Δ k ω) := by
        have hden : a₀ * Γ k ≤ a (k - 1) ω * zetaSeq β γ k * Γ k * (1 + γ k) := by
          linarith only [mul_le_mul_of_nonneg_right (ha_ge (k - 1) ω) hΓk.le,
            mul_le_mul_of_nonneg_left (hp_zeta_mul_ge_one hβ hk2)
              (mul_nonneg (ha_pos (k - 1) ω).le hΓk.le),
            show (a (k - 1) ω * Γ k) * (zetaSeq β γ k * (1 + γ k)) =
              a (k - 1) ω * zetaSeq β γ k * Γ k * (1 + γ k) by ring]
        have hG_inv := hp_inv_gammaProd_le_rpow hβ0 hβ1 (by omega : 1 ≤ k)
        rw [div_rpow (by positivity) (by norm_num)] at hG_inv
        refine ((div_le_div_of_nonneg_left (mul_nonneg (by positivity) hΔ_nn) (by positivity)
          hden).trans_eq (by field_simp [ha₀.ne', hΓk.ne'] : 16 * β * η k ω ^ 2 * Δ k ω /
            (a₀ * Γ k) = (16 * β / a₀) * (1 / Γ k) * (η k ω ^ 2 * Δ k ω))).trans
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG_inv (by positivity))
            (mul_nonneg (sq_nonneg _) hΔ_nn)).trans_eq (by ring))
      have hk1_c : (((k - 1 : ℕ) : ℝ) + 2) = (k : ℝ) + 1 := by
        exact_mod_cast (show (k - 1) + 2 = k + 1 by omega)
      have h2 := hp_batch_div_le hk1_pos hβ0 hcΛ htildeD (Nat.cast_pos.mpr (hm_pos (k - 1) hk1' ω))
        (by simpa only [show k - 1 - 1 = k - 2 by omega, hk1_c] using hm_ge (k - 1) hk1' ω)
      have h34 := hp_batch_div_le hk1_pos hβ0 hcΛ htildeD (Nat.cast_pos.mpr (hn_pos (k - 1) hk1 ω))
        (by simpa only [show k - 1 - 1 = k - 2 by omega, hk1_c] using hn_ge_σδ (k - 1) hk1 ω)
      have hnk : (0 : ℝ) < (n (k - 1) ω : ℝ) := Nat.cast_pos.mpr (hn_pos (k - 1) hk1 ω)
      have hmul : ∀ {u s d Z : ℝ}, 0 ≤ u → 0 ≤ Z → u ≤ s / d * Z →
          η (k - 1) ω ^ 2 * (s / d) ≤ C0 → η k ω ^ 2 * u ≤ 81 / 64 * C0 * Z := fun hu hZ hdom hb ↦
        ((mul_le_mul (hp_stepsize_sq_step (barL := fun j ↦ barL j ω) hβ0 hβ hη₁ hk2) hdom hu
          (by positivity)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hb (by norm_num)) hZ)
      have hd1 : η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2 ≤ C0 * Z₁ k ω :=
        ((mul_le_mul_of_nonneg_left (hZ₁_dom k (hsub2 hk) ω) (sq_nonneg _)).trans_eq
          (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_right (h1_batch k hk ω)
            (hZ₁_nn k (hsub2 hk) ω))
      have hd2 := hmul (sq_nonneg _) (hZ₁_nn (k - 1) hk1' ω)
        (by simpa [show k - 1 - 1 = k - 2 by omega] using hZ₁_dom (k - 1) hk1' ω) h2
      have hd3 := hmul (sq_nonneg _) (hZ₂_nn (k - 1) hk1 ω) (hZ₂_dom (k - 1) hk1 ω)
        ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (le_add_of_nonneg_left (sq_nonneg _)) hnk.le) (sq_nonneg _)).trans h34)
      have hd4 := hmul (sq_nonneg _) (hZ₃_nn (k - 1) hk1 ω)
        (by simpa [show k - 1 - 1 = k - 2 by omega] using hZ₃_dom (k - 1) hk1 ω)
        ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (le_add_of_nonneg_right (sq_nonneg _)) hnk.le) (sq_nonneg _)).trans h34)
      have hΔ_le : η k ω ^ 2 * Δ k ω ≤ C0 * (Z₁ k ω + 81 / 64 * Z₁ (k - 1) ω +
          81 / 64 * Z₂ (k - 1) ω + 81 / 64 * Z₃ (k - 1) ω) := by
        dsimp only [Δ]; rw [gradNoiseSq_def]; linarith
      refine hpref.trans ((mul_le_mul_of_nonneg_left hΔ_le (by positivity)).trans_eq ?_)
      dsimp only [C0]; rw [rpow_sub hk1_pos, rpow_one]
      have h2ne : (2 : ℝ) ^ β ≠ 0 := (rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) β).ne'
      field_simp [hcΛ.ne', ha₀.ne', hk1_pos.ne', h2ne]
    have hsum1 : ∑ k ∈ Icc 2 (K + 1), ((k : ℝ) + 1) ^ (β - 1) * Z₁ k ω ≤ S0 :=
      (sum_le_sum_of_subset_of_nonneg hsub2 fun k hk _ ↦ mul_nonneg (by positivity)
        (hZ₁_nn k hk ω)).trans hE2
    have hsum2 : ∑ k ∈ Icc 2 (K + 1), ((k : ℝ) + 1) ^ (β - 1) * Z₁ (k - 1) ω ≤ S0 :=
      ((sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos (by positivity)
          (by exact_mod_cast (show (k - 1) + 1 ≤ k + 1 by have := (mem_Icc.mp hk).1; omega))
          (by linarith)) (hZ₁_nn (k - 1) (by rw [mem_Icc] at hk ⊢; omega) ω)).trans_eq
        (sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ by rw [mem_Icc] at hk ⊢; omega)
          (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [mem_Icc] at hk₁ hk₂; omega)
          (fun j hj ↦ ⟨j + 1, by rw [mem_Icc] at hj ⊢; omega, by omega⟩) (fun _ _ ↦ rfl))).trans
      ((sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.le_succ K))
        fun j hj _ ↦ mul_nonneg (by positivity) (hZ₁_nn j hj ω)).trans hE2)
    have hsum_all : ∑ k ∈ Icc 2 (K + 1), (((k : ℝ) + 1) ^ (β - 1) * Z₁ k ω +
          81 / 64 * ((k : ℝ) + 1) ^ (β - 1) * Z₁ (k - 1) ω +
          81 / 64 * ((k : ℝ) + 1) ^ (β - 1) * Z₂ (k - 1) ω +
          81 / 64 * ((k : ℝ) + 1) ^ (β - 1) * Z₃ (k - 1) ω) ≤ (1 + 3 * (81 / 64 : ℝ)) * S0 := by
      simp only [sum_add_distrib, mul_assoc, ← mul_sum]
      have h3le : ∑ k ∈ Icc 2 (K + 1), ((k : ℝ) + 1) ^ (β - 1) * Z₂ (k - 1) ω ≤ S0 := hE3
      have h4le : ∑ k ∈ Icc 2 (K + 1), ((k : ℝ) + 1) ^ (β - 1) * Z₃ (k - 1) ω ≤ S0 := hE4
      linarith
    refine ((sum_le_sum hstep).trans_eq (mul_sum _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left hsum_all (by positivity)).trans_eq ?_)
    dsimp only [S0]; rw [div_rpow (by positivity) (by norm_num)]
    field_simp [hβ0.ne', hcΛ.ne', ha₀.ne', (rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) β).ne']
    ring

end Lemma8

/-! ### 3. Repaired Theorem 4 (`\label{eqn:high-main-2}`) -/

section Theorem4

variable {E Ω : Type*} [NormedAddCommGroup E]

private theorem hp_det_step1_split [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Set E} {f : E → ℝ} (h : E → ℝ) {gradF : E → E} (hf_conv : ConvexOn ℝ X f)
    {x₀ xStar : E} (g₁ s₀ : E) {η₁ : ℝ} (hη₁ : 0 < η₁) (hx₀ : x₀ ∈ X) (hxStar : xStar ∈ X)
    (hgrad0 : HasGradientAt f (gradF x₀) x₀) :
    ‖g₁ + s₀‖ ^ 2 ≤ 2 * ‖gradF x₀ + s₀‖ ^ 2 + 2 * ‖g₁ - gradF x₀‖ ^ 2 ∧
    ⟪g₁, xStar - x₀⟫ + h xStar - h x₀ ≤ η₁ / 2 * ‖g₁ - gradF x₀‖ ^ 2 +
      1 / (2 * η₁) * ‖x₀ - xStar‖ ^ 2 - (compositeObj f h x₀ - compositeObj f h xStar) := by
  refine ⟨by have h := norm_add_sq_le_two_mul (gradF x₀ + s₀) (g₁ - gradF x₀); rwa [show
    (gradF x₀ + s₀) + (g₁ - gradF x₀) = g₁ + s₀ by abel] at h, ?_⟩
  have h1 : ⟪g₁, xStar - x₀⟫ = ⟪g₁ - gradF x₀, xStar - x₀⟫ + ⟪gradF x₀, xStar - x₀⟫ := by
    rw [← inner_add_left, sub_add_cancel]
  have hy := inner_le_weighted_sq (g₁ - gradF x₀) (xStar - x₀) (c := 1 / (2 * η₁)) (by positivity)
  rw [norm_sub_rev xStar x₀,
    show 1 / (4 * (1 / (2 * η₁))) = η₁ / 2 by field_simp [hη₁.ne']; ring] at hy
  rw [compositeObj_def, compositeObj_def]
  linarith [convexOn_add_inner_le hf_conv hx₀ hxStar hgrad0, h1, hy]

private theorem hp_det_init_z1_bound [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Set E} {f h : E → ℝ} {gradF : E → E} (hf_conv : ConvexOn ℝ X f)
    {x₀ z₁ g₁ s₀ xStar : E} {η₁ a₀ β D0Sq : ℝ} (hη₁ : 0 < η₁) (ha₀ : 0 < a₀) (hβ0 : 0 < β)
    (hβ : β ≤ 1 / 8) (hD0 : 0 ≤ D0Sq) (hx₀ : x₀ ∈ X) (hz₁ : z₁ ∈ X)
    (hxStar : IsMinimizerOn X (compositeObj f h) xStar)
    (hs₀ : s₀ ∈ TauCeti.subdifferential (innerₗ E) (hExt X h) x₀)
    (hgrad0 : HasGradientAt f (gradF x₀) x₀)
    (hopt₁ : h z₁ - h xStar ≤ ⟪g₁ + η₁⁻¹ • (z₁ - x₀) + ((1 : ℝ) / η₁) • (z₁ - x₀), xStar - z₁⟫)
    (hD0_grad : η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2 ≤ 2 / 9 * D0Sq)
    (hD0_dist : ‖x₀ - xStar‖ ^ 2 ≤ D0Sq / 30)
    (hnoise₁ : η₁ ^ 2 * ‖g₁ - gradF x₀‖ ^ 2 / a₀ ≤ 1 / 2000 * (D0Sq / a₀)) :
    ‖z₁ - xStar‖ ^ 2 / a₀ ≤ 4 * D0Sq / (β ^ 2 * a₀) := by
  have h8 := initial_prox_step_bound hη₁ zero_le_one zero_lt_one hx₀ hz₁ hs₀ hopt₁
  obtain ⟨hgs, hsp⟩ := hp_det_step1_split h hf_conv g₁ s₀ hη₁ hx₀ hxStar.1 hgrad0
  have hsp2 : 2 * η₁ * (⟪g₁, xStar - x₀⟫ + h xStar - h x₀) ≤
      η₁ ^ 2 * ‖g₁ - gradF x₀‖ ^ 2 + ‖x₀ - xStar‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hsp, sub_nonneg.mpr (hxStar.2 x₀ hx₀)] :
      ⟪g₁, xStar - x₀⟫ + h xStar - h x₀ ≤ η₁ / 2 * ‖g₁ - gradF x₀‖ ^ 2 +
        1 / (2 * η₁) * ‖x₀ - xStar‖ ^ 2) (by positivity)).trans_eq (by field_simp [hη₁.ne'])
  have htri : ‖z₁ - xStar‖ ^ 2 ≤ 2 * ‖z₁ - x₀‖ ^ 2 + 2 * ‖x₀ - xStar‖ ^ 2 := by
    simpa [sub_add_sub_cancel] using norm_add_sq_le_two_mul (z₁ - x₀) (x₀ - xStar)
  have hn1 : η₁ ^ 2 * ‖g₁ - gradF x₀‖ ^ 2 ≤ 1 / 2000 * D0Sq := by
    rwa [show 1 / 2000 * (D0Sq / a₀) = 1 / 2000 * D0Sq / a₀ by ring,
      div_le_div_iff_of_pos_right ha₀] at hnoise₁
  have h2D : ‖z₁ - xStar‖ ^ 2 ≤ 2 * D0Sq := by
    linarith only [h8, mul_le_mul_of_nonneg_left hgs (sq_nonneg η₁), hsp2, htri, hD0_grad,
      hD0_dist, hn1, hD0]
  rw [div_le_div_iff₀ ha₀ (by positivity)]
  have hβ2 : β ^ 2 ≤ 1 := by nlinarith only [hβ0, hβ]
  have hmul : ‖z₁ - xStar‖ ^ 2 * (β ^ 2 * a₀) ≤ (2 * D0Sq) * (1 * a₀) := by gcongr
  linarith only [hmul, mul_nonneg hD0 ha₀.le]

private theorem hp_det_zK_of_y [InnerProductSpace ℝ E] {yPrev yCurr zK xStar : E}
    {β aPrev aCurr M : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (haPrev : 0 < aPrev) (ha_le : aPrev ≤ aCurr)
    (hy : yCurr = (1 - β) • yPrev + β • zK) (hyCurr : ‖yCurr - xStar‖ ^ 2 / aCurr ≤ M)
    (hyPrev : ‖yPrev - xStar‖ ^ 2 / aPrev ≤ M) : ‖zK - xStar‖ ^ 2 / aCurr ≤ 4 * M / β ^ 2 := by
  have haCurr : 0 < aCurr := lt_of_lt_of_le haPrev ha_le
  have hyP := (div_le_div_of_nonneg_left (sq_nonneg _) haPrev ha_le).trans hyPrev
  have hnsq := norm_sub_sq_le_two_mul (yCurr - xStar) ((1 - β) • (yPrev - xStar))
  rw [← (show β • (zK - xStar) = (yCurr - xStar) - (1 - β) • (yPrev - xStar) by rw [hy]; module),
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hβ0,
    abs_of_pos (by linarith : 0 < 1 - β), mul_pow, mul_pow] at hnsq
  have hdiv := (div_le_div_of_nonneg_right hnsq (by positivity : 0 ≤ β ^ 2 * aCurr)).trans_eq
    (by field_simp [hβ0.ne', haCurr.ne'] :
      (2 * ‖yCurr - xStar‖ ^ 2 + 2 * ((1 - β) ^ 2 * ‖yPrev - xStar‖ ^ 2)) / (β ^ 2 * aCurr) =
      (2 * (‖yCurr - xStar‖ ^ 2 / aCurr) + 2 * (1 - β) ^ 2 * (‖yPrev - xStar‖ ^ 2 / aCurr)) / β ^ 2)
  rw [show β ^ 2 * ‖zK - xStar‖ ^ 2 / (β ^ 2 * aCurr) = ‖zK - xStar‖ ^ 2 / aCurr by
    field_simp [hβ0.ne', haCurr.ne']] at hdiv
  refine hdiv.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg β))
  nlinarith only [show (1 - β) ^ 2 ≤ 1 by nlinarith only [hβ0, hβ1], hyCurr, hyP,
    div_nonneg (sq_nonneg ‖yPrev - xStar‖) haCurr.le]

private theorem hp_det_xK_of_xz [InnerProductSpace ℝ E] {xPrev xK zK xStar : E}
    {τK aPrev aCurr M : ℝ} (hτK : 0 < τK) (haPrev : 0 < aPrev) (ha_le : aPrev ≤ aCurr)
    (hx : xK = (τK / (1 + τK)) • xPrev + (1 / (1 + τK)) • zK)
    (hxPrev : ‖xPrev - xStar‖ ^ 2 / aPrev ≤ M) (hzK : ‖zK - xStar‖ ^ 2 / aCurr ≤ M) :
    ‖xK - xStar‖ ^ 2 / aCurr ≤ M := by
  have haCurr : 0 < aCurr := lt_of_lt_of_le haPrev ha_le; set α := τK / (1 + τK)
  have h1α : 1 - α = 1 / (1 + τK) := by
    dsimp only [α]; field_simp [(by linarith : 1 + τK ≠ 0)]; ring
  have hsq : ‖xK - xStar‖ ^ 2 ≤ α * ‖xPrev - xStar‖ ^ 2 + (1 - α) * ‖zK - xStar‖ ^ 2 := by
    rw [show xK - xStar = α • (xPrev - xStar) + (1 - α) • (zK - xStar) by rw [hx, ← h1α]; module,
      norm_affine_comb_sq]
    have hnn : 0 ≤ α * (1 - α) * ‖(xPrev - xStar) - (zK - xStar)‖ ^ 2 := by rw [h1α]; positivity
    linarith only [hnn]
  have hdiv := div_le_div_of_nonneg_right hsq haCurr.le
  rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
  nlinarith only [hdiv, (div_le_div_of_nonneg_left (sq_nonneg _) haPrev ha_le).trans hxPrev, hzK,
    (by positivity : 0 ≤ α), (by rw [h1α]; positivity : 0 ≤ 1 - α)]

private theorem hp_det_T14 [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Set E} {f h : E → ℝ} {gradF : E → E} (hf_conv : ConvexOn ℝ X f)
    {x₀ g₁ s₀ xStar : E} {a : ℕ → ℝ} {β η₁ η₂ a₀ tildeD Λ : ℝ} {K : ℕ}
    (hK1 : 1 ≤ K) (hβ0 : 0 < β) (hβ : β ≤ 1 / 8) (hη₁ : 0 < η₁) (ha₀ : 0 < a₀) (hΛ : 0 ≤ Λ)
    (hx₀ : x₀ ∈ X) (hxStar : IsMinimizerOn X (compositeObj f h) xStar)
    (hgrad0 : HasGradientAt f (gradF x₀) x₀) (ha0_eq : a 0 = a₀) (ha_mono : Monotone a)
    (hη₂ : η₂ ≤ 2 * (1 - β) / (3 - β) * η₁)
    (hnoise₁ : η₁ ^ 2 * ‖g₁ - gradF x₀‖ ^ 2 / a₀ ≤
      2 / 3 * β * (1 + Λ) * (((K : ℝ) + 2) / 2) ^ β * tildeD ^ 2 / (cLambda Λ * a₀)) :
    let γ : ℕ → ℝ := fun j ↦ (j : ℝ)⁻¹; let Γ : ℕ → ℝ := gammaProd (fun _ ↦ β) γ
    let Ψ := compositeObj f h
    let D0Sq := D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖x₀ - xStar‖ ^ 2) tildeD
    β * η₂ * (((1 : ℕ) : ℝ) + 2 - β) / 2 * (Ψ x₀ - Ψ xStar) / (a 0 * (1 + γ 2) * Γ 2) +
      ‖xStar - x₀‖ ^ 2 / 2 * (2 / a 0 +
        ∑ k ∈ Icc 2 (K + 1), β * γ k / (a (k - 1) * Γ k * (1 + γ k))) +
      η₁ ^ 2 * ‖g₁ + s₀‖ ^ 2 / (a 0 * (1 + γ 1) ^ 3) +
      η₁ * (⟪g₁, xStar - x₀⟫ + h xStar - h x₀) / (a 0 * (1 + γ 1) ^ 2) ≤
      (1 / 18 + 1 / 8640) * (((K : ℝ) + 2) / 2) ^ β * (D0Sq / a₀) := by
  intro γ Γ Ψ D0Sq; have hβ1 : β < 1 := by linarith
  have hcΛ : 0 < cLambda Λ := by rw [cLambda_def]; nlinarith
  set RK := (((K : ℝ) + 2) / 2) ^ β; set G0 := η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2
  set X0 := ‖x₀ - xStar‖ ^ 2; set E0 := η₁ ^ 2 * ‖g₁ - gradF x₀‖ ^ 2; set Ψ0 := Ψ x₀ - Ψ xStar
  have hT1 : β * η₂ * (((1 : ℕ) : ℝ) + 2 - β) / 2 * Ψ0 / (a 0 * (1 + γ 2) * Γ 2) ≤
      η₁ * Ψ0 / (4 * a₀) := by
    rw [ha0_eq, mul_assoc a₀, show (1 + γ 2) * Γ 2 = (3 - β) / 2 by
        dsimp only [γ, Γ]; rw [gammaProd_succ_succ, gammaProd_one]; norm_num; ring,
      show β * η₂ * (((1 : ℕ) : ℝ) + 2 - β) / 2 * Ψ0 / (a₀ * ((3 - β) / 2)) = (β * η₂) * Ψ0 / a₀
        by push_cast; field_simp [ha₀.ne', (by linarith : 3 - β ≠ 0)]; ring]
    have hη2' : β * η₂ ≤ η₁ / 4 := by
      have hc : β * (2 * (1 - β) / (3 - β)) ≤ 1 / 4 := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith only [hβ0, hβ]
      nlinarith only [mul_le_mul_of_nonneg_left hη₂ hβ0.le, mul_le_mul_of_nonneg_right hc hη₁.le]
    have : 0 ≤ Ψ0 := sub_nonneg.mpr (hxStar.2 x₀ hx₀)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hη2' this) ha₀.le).trans_eq
      (by ring)
  have hT2 : ‖xStar - x₀‖ ^ 2 / 2 * (2 / a 0 + ∑ k ∈ Icc 2 (K + 1),
      β * γ k / (a (k - 1) * Γ k * (1 + γ k))) ≤ (1 + RK) / 2 * (X0 / a₀) := by
    rw [norm_sub_rev, ha0_eq]
    have hle1 : ∑ k ∈ Icc 2 (K + 1), β * γ k / (a (k - 1) * Γ k * (1 + γ k)) ≤
        ((Γ (K + 1))⁻¹ - 1) / a₀ := by
      rw [← one_div_mul_eq_div, ← sum_gammaProd_telescoping (fun _ ↦ hβ1) (fun _ ↦ by positivity) K,
        mul_sum]; refine sum_le_sum fun k _ ↦ ?_
      have hGk := gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity : ∀ j, 0 ≤ γ j) k
      have h1γk : 0 < 1 + γ k := by dsimp only [γ]; positivity
      have hγk : 0 ≤ γ k := by dsimp only [γ]; positivity
      have ha_k : a₀ ≤ a (k - 1) := ha0_eq ▸ ha_mono (Nat.zero_le _)
      rw [show 1 / a₀ * (β * γ k / (Γ k * (1 + γ k))) = β * γ k / (a₀ * Γ k * (1 + γ k)) by
        field_simp [ha₀.ne', hGk.ne', h1γk.ne']]; gcongr
    have hinv : (Γ (K + 1))⁻¹ ≤ RK := by
      simpa [one_div, add_assoc, one_add_one_eq_two] using
        hp_inv_gammaProd_le_rpow hβ0 hβ1 (k := K + 1) (by omega)
    have hfac : 2 / a₀ + ∑ k ∈ Icc 2 (K + 1), β * γ k / (a (k - 1) * Γ k * (1 + γ k)) ≤
        (1 + RK) / a₀ := by
      linarith only [hle1, div_le_div_of_nonneg_right (by linarith only [hinv] :
        (Γ (K + 1))⁻¹ - 1 ≤ RK - 1) ha₀.le, show 2 / a₀ + (RK - 1) / a₀ = (1 + RK) / a₀ by ring]
    exact (mul_le_mul_of_nonneg_left hfac (by positivity)).trans_eq (by ring)
  have hT34 : η₁ ^ 2 * ‖g₁ + s₀‖ ^ 2 / (a 0 * (1 + γ 1) ^ 3) +
      η₁ * (⟪g₁, xStar - x₀⟫ + h xStar - h x₀) / (a 0 * (1 + γ 1) ^ 2) ≤
      G0 / (4 * a₀) + X0 / (8 * a₀) - η₁ * Ψ0 / (4 * a₀) + 3 / 8 * (E0 / a₀) := by
    rw [ha0_eq]; dsimp only [γ]; norm_num
    obtain ⟨hgs, hsp⟩ := hp_det_step1_split h hf_conv g₁ s₀ hη₁ hx₀ hxStar.1 hgrad0
    have ha : η₁ ^ 2 * ‖g₁ + s₀‖ ^ 2 / (a₀ * 8) ≤ G0 / (4 * a₀) + E0 / (4 * a₀) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgs (sq_nonneg η₁))
        (by positivity : 0 ≤ a₀ * 8)).trans_eq (by dsimp only [G0, E0]; ring)
    have hb : η₁ * (⟪g₁, xStar - x₀⟫ + h xStar - h x₀) / (a₀ * 4) ≤
        E0 / (8 * a₀) + X0 / (8 * a₀) - η₁ * Ψ0 / (4 * a₀) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsp hη₁.le)
        (by positivity : 0 ≤ a₀ * 4)).trans_eq
        (by dsimp only [E0, X0, Ψ0]; field_simp [hη₁.ne', ha₀.ne']; ring)
    have he0 : E0 / (4 * a₀) + E0 / (8 * a₀) = 3 / 8 * (E0 / a₀) := by ring
    linarith
  have h1Λ : (1 + Λ) / cLambda Λ ≤ 1 / 9 := by
    rw [div_le_iff₀ hcΛ, cLambda_def]; nlinarith only [hΛ, sq_nonneg Λ]
  have hD0_t : tildeD ^ 2 ≤ D0Sq / 30 := by
    dsimp only [D0Sq]; rw [D0SqAnytime_def]
    nlinarith only [sq_nonneg (η₁ * ‖gradF x₀ + s₀‖), sq_nonneg ‖x₀ - xStar‖, sq_nonneg tildeD]
  have hnoiseK : 3 / 8 * (E0 / a₀) ≤ 1 / 8640 * RK * (D0Sq / a₀) := calc
    3 / 8 * (E0 / a₀) ≤ 3 / 8 * (2 / 3 * β * (1 + Λ) * RK * tildeD ^ 2 / (cLambda Λ * a₀)) := by
        gcongr
    _ = (1 / 4 * β) * ((1 + Λ) / cLambda Λ) * RK * (tildeD ^ 2 / a₀) := by
        field_simp [hcΛ.ne', ha₀.ne']; ring
    _ ≤ (1 / 4 * (1 / 8)) * (1 / 9) * RK * ((D0Sq / 30) / a₀) := by gcongr
    _ = 1 / 8640 * RK * (D0Sq / a₀) := by ring
  have hD0_comb : G0 / (4 * a₀) + (1 + RK) / 2 * (X0 / a₀) + X0 / (8 * a₀) ≤
      1 / 18 * RK * (D0Sq / a₀) := by
    have hRK : (1 : ℝ) ≤ RK := one_le_rpow (by linarith [show (1 : ℝ) ≤ K by exact_mod_cast hK1])
      hβ0.le
    have h2 : G0 / 4 + (5 / 8 + RK / 2) * X0 ≤ 1 / 18 * RK * D0Sq := by
      dsimp only [D0Sq, G0, X0]; rw [D0SqAnytime_def]
      nlinarith only [hRK, sq_nonneg (η₁ * ‖gradF x₀ + s₀‖), sq_nonneg ‖x₀ - xStar‖,
        sq_nonneg tildeD]
    linarith only [div_le_div_of_nonneg_right h2 ha₀.le, show (G0 / 4 + (5 / 8 + RK / 2) * X0) / a₀
      = G0 / (4 * a₀) + (1 + RK) / 2 * (X0 / a₀) + X0 / (8 * a₀) by ring,
      show 1 / 18 * RK * D0Sq / a₀ = 1 / 18 * RK * (D0Sq / a₀) by ring]
  linarith only [hT1, hT2, hT34, hnoiseK, hD0_comb]

private theorem hp_det_smooth_fluct_sum {x z : ℕ → E} {xStar : E}
    {Ltilde Lpop barL v Z₄ : ℕ → ℝ} {n : ℕ → ℕ} {v₀ β η₁ Λ D0Sq : ℝ} {K : ℕ}
    (hK1 : 1 ≤ K) (hβ0 : 0 < β) (hβ : β ≤ 1 / 8) (hη₁ : 0 < η₁) (hv₀ : 0 < v₀) (hΛ : 0 ≤ Λ)
    (hD0 : 0 ≤ D0Sq) (hv0 : v 0 = v₀) (hn_pos : ∀ j ∈ Icc 1 K, 1 ≤ n j)
    (hn_ge_v : ∀ j ∈ Icc 1 K, ctildeLambda Λ * ((j : ℝ) + 2) * stepsizeAnytime β η₁ barL j ^ 2 *
      vMax v (j - 1) / β ^ 4 ≤ (n j : ℝ))
    (hZ₄_nn : ∀ j ∈ Icc 1 K, 0 ≤ Z₄ j) (hZ₄_le : ∀ j ∈ Icc 1 K, Z₄ j ≤ 1 + Λ)
    (hZ₄_dom : ∀ j ∈ Icc 1 K, (Ltilde j - Lpop j) ^ 2 ≤ v j / (n j : ℝ) * Z₄ j)
    (hz_le : ∀ j ∈ Icc 1 K, ‖z j - xStar‖ ^ 2 / aSeq (ctildeLambda Λ) β v (j - 1) ≤
      4 * D0Sq / (β ^ 2 * (ctildeLambda Λ / β * v₀)))
    (hx_le : ∀ j ∈ Icc 0 (K - 1), ‖x j - xStar‖ ^ 2 / aSeq (ctildeLambda Λ) β v (j - 1) ≤
      4 * D0Sq / (β ^ 2 * (ctildeLambda Λ / β * v₀))) :
    let γ : ℕ → ℝ := fun j ↦ (j : ℝ)⁻¹; let τ : ℕ → ℝ := fun j ↦ ((j : ℝ) + 2 - β) / 2
    let Γ : ℕ → ℝ := gammaProd (fun _ ↦ β) γ; let η : ℕ → ℝ := stepsizeAnytime β η₁ barL
    let a : ℕ → ℝ := aSeq (ctildeLambda Λ) β v; let a₀ : ℝ := ctildeLambda Λ / β * v₀
    ∑ k ∈ Icc 2 (K + 1), 1 / (Γ k * (1 + γ k)) *
        (9 * (n (k - 1) : ℝ) * β ^ 2 * 4 * (Ltilde (k - 1) - Lpop (k - 1)) ^ 2 /
            (a (k - 1) * τ (k - 1) ^ 2) + η k ^ 2 * a (k - 2) / (36 * 4 * (n (k - 1) : ℝ))) *
        (‖z (k - 1) - xStar‖ ^ 2 / a (k - 2) + ‖xStar - x (k - 2)‖ ^ 2 / a (k - 3)) ≤
      (17 / 100 + 9 / 128) * (((K : ℝ) + 2) / 2) ^ β * (D0Sq / a₀) := by
  intro γ τ Γ η a a₀; have hβ1 : β < 1 := by linarith
  have hct : 0 < ctildeLambda Λ := by rw [ctildeLambda_def]; linarith
  have ha₀ : 0 < a₀ := mul_pos (div_pos hct hβ0) hv₀
  have ha_pos : ∀ k, 0 < a k := fun k ↦ aSeq_pos hct hβ0 (hv0.symm ▸ hv₀) k
  set R0 := D0Sq / a₀; set w2 := (2 : ℝ) ^ β
  have hsplit : ∀ k ∈ Icc 2 (K + 1), 1 / (Γ k * (1 + γ k)) *
        (9 * (n (k - 1) : ℝ) * β ^ 2 * 4 * (Ltilde (k - 1) - Lpop (k - 1)) ^ 2 /
            (a (k - 1) * τ (k - 1) ^ 2) + η k ^ 2 * a (k - 2) / (36 * 4 * (n (k - 1) : ℝ))) *
        (‖z (k - 1) - xStar‖ ^ 2 / a (k - 2) + ‖xStar - x (k - 2)‖ ^ 2 / a (k - 3)) ≤
      (1152 * β / (988 * w2) * R0) * (((k : ℝ) + 1) ^ β / (k : ℝ) ^ 2) +
      (9 / 128 * β / w2 * R0) * ((k : ℝ) + 1) ^ (β - 1) := fun k hk ↦ by
    have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
    have hk1K : k - 1 ∈ Icc 1 K := by rw [mem_Icc] at hk ⊢; omega
    have hGk : 0 < Γ k := gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) k
    have hG_inv : 1 / (Γ k * (1 + γ k)) ≤ ((k : ℝ) + 1) ^ β / w2 := by
      have h1γ : 1 ≤ 1 + γ k := by dsimp only [γ]; linarith [show (0 : ℝ) ≤ (k : ℝ)⁻¹ by positivity]
      exact ((div_le_div_of_nonneg_left zero_le_one hGk (le_mul_of_one_le_right hGk.le h1γ)).trans
        (hp_inv_gammaProd_le_rpow hβ0 hβ1 (by omega))).trans_eq
        (div_rpow (by positivity) (by norm_num) β)
    set nk : ℝ := (n (k - 1) : ℝ); set dL := (Ltilde (k - 1) - Lpop (k - 1)) ^ 2
    have hnk : 0 < nk := Nat.cast_pos.mpr (hn_pos (k - 1) hk1K)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpair : ‖z (k - 1) - xStar‖ ^ 2 / a (k - 2) + ‖xStar - x (k - 2)‖ ^ 2 / a (k - 3) ≤
        8 * R0 / β ^ 2 := by
      have hz1 := hz_le (k - 1) hk1K; rw [show k - 1 - 1 = k - 2 by omega] at hz1
      have hx1 := hx_le (k - 2) (by rw [mem_Icc] at hk ⊢; omega)
      rw [norm_sub_rev, show k - 2 - 1 = k - 3 by omega] at hx1
      dsimp only [a, R0, a₀]; exact (add_le_add hz1 hx1).trans_eq (by ring)
    have h7a : 9 * nk * β ^ 2 * 4 * dL / (a (k - 1) * τ (k - 1) ^ 2) ≤
        144 * β ^ 3 / (988 * (k : ℝ) ^ 2) := by
      have hvm : 0 < vMax v (k - 1) := lt_of_lt_of_le hv₀ (hv0 ▸ le_vMax (Nat.zero_le _))
      have hva : nk * dL / a (k - 1) ≤ β / 988 := by
        have hnv : nk * dL ≤ vMax v (k - 1) * (1 + Λ) := calc
          nk * dL ≤ nk * (v (k - 1) / nk * Z₄ (k - 1)) := by gcongr; exact hZ₄_dom (k - 1) hk1K
          _ = v (k - 1) * Z₄ (k - 1) := by field_simp [hnk.ne']
          _ ≤ vMax v (k - 1) * (1 + Λ) := by
            have := hZ₄_nn (k - 1) hk1K; have := hZ₄_le (k - 1) hk1K
            have := le_vMax (v := v) (le_refl (k - 1)); gcongr
        rw [div_le_div_iff₀ (ha_pos (k - 1)) (by norm_num), show a (k - 1) =
          988 * (1 + Λ) / β * vMax v (k - 1) by simp [a, aSeq_def, ctildeLambda_def]]
        linarith only [show vMax v (k - 1) * (1 + Λ) * 988 =
          β * (988 * (1 + Λ) / β * vMax v (k - 1)) by field_simp [hβ0.ne'],
          mul_le_mul_of_nonneg_right hnv (by norm_num : (0 : ℝ) ≤ 988)]
      have hτsq : (k : ℝ) ^ 2 / 4 ≤ τ (k - 1) ^ 2 := by
        have hτ : (k : ℝ) / 2 ≤ τ (k - 1) := by
          dsimp only [τ]; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; linarith only [hβ]
        linarith only [pow_le_pow_left₀ (by positivity) hτ 2]
      calc 9 * nk * β ^ 2 * 4 * dL / (a (k - 1) * τ (k - 1) ^ 2)
          = 36 * β ^ 2 * (nk * dL / a (k - 1)) / τ (k - 1) ^ 2 := by
            rw [mul_div_assoc', div_div]; ring
        _ ≤ 36 * β ^ 2 * (β / 988) / ((k : ℝ) ^ 2 / 4) := by gcongr
        _ = 144 * β ^ 3 / (988 * (k : ℝ) ^ 2) := by field_simp [hk_pos.ne']; ring
    have h7b : η k ^ 2 * a (k - 2) / (36 * 4 * nk) ≤ 9 / 1024 * β ^ 3 / ((k : ℝ) + 1) := by
      have hηa : η (k - 1) ^ 2 * a (k - 2) / nk ≤ β ^ 3 / ((k : ℝ) + 1) := by
        have hnv := hn_ge_v (k - 1) hk1K
        rw [show k - 1 - 1 = k - 2 by omega, show (((k - 1 : ℕ) : ℝ) + 2) = (k : ℝ) + 1 by
          exact_mod_cast (show (k - 1) + 2 = k + 1 by omega)] at hnv
        have hna : ((k : ℝ) + 1) * η (k - 1) ^ 2 * a (k - 2) / β ^ 3 ≤ nk :=
          (le_of_eq (by dsimp only [a, aSeq_def, η]; field_simp [hβ0.ne'])).trans hnv
        rw [div_le_div_iff₀ hnk hk1_pos]
        have h := mul_le_mul_of_nonneg_right hna (by positivity : 0 ≤ β ^ 3)
        rw [div_mul_cancel₀ _ (pow_ne_zero 3 hβ0.ne')] at h; linarith only [h]
      have hsq := hp_stepsize_sq_step (barL := barL) hβ0 hβ hη₁ hk2; have := ha_pos (k - 2)
      calc η k ^ 2 * a (k - 2) / (36 * 4 * nk)
          ≤ (81 / 64 * η (k - 1) ^ 2) * a (k - 2) / (36 * 4 * nk) := by gcongr
        _ = 9 / 1024 * (η (k - 1) ^ 2 * a (k - 2) / nk) := by ring
        _ ≤ 9 / 1024 * (β ^ 3 / ((k : ℝ) + 1)) := by gcongr
        _ = 9 / 1024 * β ^ 3 / ((k : ℝ) + 1) := by ring
    have := ha_pos (k - 1); have := ha_pos (k - 2); have := ha_pos (k - 3)
    refine (mul_le_mul (mul_le_mul hG_inv (add_le_add h7a h7b) (by positivity) (by positivity))
      hpair (by positivity) (by positivity)).trans_eq ?_
    rw [rpow_sub hk1_pos, rpow_one]
    field_simp [hβ0.ne', hk_pos.ne', hk1_pos.ne',
      (rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) β).ne']; ring
  have hsum := (sum_le_sum hsplit).trans_eq sum_add_distrib
  rw [← mul_sum, ← mul_sum] at hsum
  have hS1 : 1152 * β / (988 * w2) * R0 * ∑ k ∈ Icc 2 (K + 1), ((k : ℝ) + 1) ^ β / (k : ℝ) ^ 2 ≤
      17 / 100 * (((K : ℝ) + 2) / 2) ^ β * R0 := by
    have h34 : (3 / 2 : ℝ) ^ β / w2 ≤ 1 := by
      dsimp only [w2]; rw [← div_rpow (by norm_num) (by norm_num)]
      exact rpow_le_one (by norm_num) (by norm_num) hβ0.le
    have hβ7 : β / (1 - β) ≤ 1 / 7 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hsum1 := sum_Icc_succ_rpow_div_sq_le hβ0 hβ1 K
    have h1 := calc
      1152 * β / (988 * w2) * R0 * ∑ k ∈ Icc 2 (K + 1), ((k : ℝ) + 1) ^ β / (k : ℝ) ^ 2
        ≤ 1152 * β / (988 * w2) * R0 * ((3 / 2 : ℝ) ^ β / (1 - β)) := by gcongr
      _ = 1152 / 988 * ((3 / 2 : ℝ) ^ β / w2) * (β / (1 - β)) * R0 := by ring
      _ ≤ 1152 / 988 * 1 * (1 / 7) * R0 := by gcongr
    have hRK : (1 : ℝ) ≤ (((K : ℝ) + 2) / 2) ^ β :=
      one_le_rpow (by linarith [show (1 : ℝ) ≤ K by exact_mod_cast hK1]) hβ0.le
    nlinarith only [h1, hRK, div_nonneg hD0 ha₀.le]
  have hS2 : 9 / 128 * β / w2 * R0 * ∑ k ∈ Icc 2 (K + 1), ((k : ℝ) + 1) ^ (β - 1) ≤
      9 / 128 * (((K : ℝ) + 2) / 2) ^ β * R0 := by
    refine (mul_le_mul_of_nonneg_left (hp_sum_succ_rpow_sub_one_le hβ0 hβ1.le (by omega) K)
      (by positivity)).trans_eq ?_; dsimp only [w2]; rw [div_rpow (by positivity) (by norm_num)]
    field_simp [hβ0.ne', (rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) β).ne']
  linarith only [hsum, hS1, hS2]

private theorem hp_det_final_gap_bounds {barL : ℕ → ℝ} {β η₁ D0Sq a₀ aN1 vRatio gap : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hβ0 : 0 < β) (hβ : β ≤ 1 / 8) (hη₁ : 0 < η₁) (hD0 : 0 ≤ D0Sq)
    (ha₀ : 0 < a₀) (haN1 : 0 < aN1) (hgap : 0 ≤ gap) (hrat : aN1 / a₀ = vRatio)
    (hmaster : stepsizeAnytime β η₁ barL (N + 1) * β * (((N : ℝ) + 2 - β) / 2 + 1) * gap /
        (aN1 * (1 + ((N + 1 : ℕ) : ℝ)⁻¹) *
          gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (N + 1)) ≤
      1 / (2 * gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (N + 1)) * (D0Sq / a₀)) :
    gap ≤ 96 * (((N : ℝ) + 2) / 2) ^ β * hatLAnytimeSharp β η₁ barL N * D0Sq /
        (β * (N : ℝ) ^ 2) * max vRatio 1 ∧
    gap ≤ 576 * (((N : ℝ) + 2) / 2) ^ β * hatLAnytime β η₁ barL N * D0Sq /
        (β * (N : ℝ) ^ 2) * max vRatio 1 := by
  have hβ1 : β < 1 := by linarith
  set ΓN1 := gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (N + 1)
  set Ls := hatLAnytimeSharp β η₁ barL N; set Lp := hatLAnytime β η₁ barL N
  set RN := (((N : ℝ) + 2) / 2) ^ β; set d1 := 1 + ((N + 1 : ℕ) : ℝ)⁻¹
  have hGN1 : 0 < ΓN1 := gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) (N + 1)
  have h1γ : 0 < d1 := by dsimp only [d1]; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hLs : 0 < Ls := lt_of_lt_of_le (div_pos (by linarith) (by nlinarith)) (base_le_hatLSeq _ _ N)
  have hLp : 0 < Lp := lt_of_lt_of_le (div_pos one_pos (by nlinarith)) (base_le_hatLSeq _ _ N)
  have hη_lb := stepsizeAnytime_lower_bound_sharp (barL := barL) hβ0 hβ hη₁ (N := N + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hη_lb
  have hτ_prod : (N : ℝ) ^ 2 / 4 ≤
      ((((N + 1 : ℕ) : ℝ) + 2 - β) / 2) * (((N : ℝ) + 2 - β) / 2 + 1) := by
    push_cast; nlinarith only [hβ, show (1 : ℝ) ≤ N by exact_mod_cast hN]
  have hcoef : β * (N : ℝ) ^ 2 / (192 * Ls * aN1) ≤ stepsizeAnytime β η₁ barL (N + 1) * β *
      (((N : ℝ) + 2 - β) / 2 + 1) / (aN1 * d1 * ΓN1) := calc
    β * (N : ℝ) ^ 2 / (192 * Ls * aN1) = β * ((N : ℝ) ^ 2 / 4) / (48 * Ls * aN1) := by ring
    _ ≤ β * (((((N + 1 : ℕ) : ℝ) + 2 - β) / 2) * (((N : ℝ) + 2 - β) / 2 + 1)) /
          (48 * Ls * aN1) := by gcongr
    _ = (ΓN1 * d1 * ((((N + 1 : ℕ) : ℝ) + 2 - β) / 2) / (48 * Ls)) * β *
          (((N : ℝ) + 2 - β) / 2 + 1) / (aN1 * d1 * ΓN1) := by
        field_simp [hGN1.ne', h1γ.ne', hLs.ne', haN1.ne']
    _ ≤ stepsizeAnytime β η₁ barL (N + 1) * β * (((N : ℝ) + 2 - β) / 2 + 1) / (aN1 * d1 * ΓN1) := by
        have : 0 ≤ ((N : ℝ) + 2 - β) / 2 + 1 := by linarith
        gcongr
  have h2 : β * (N : ℝ) ^ 2 / (192 * Ls * aN1) * gap ≤ 1 / (2 * ΓN1) * (D0Sq / a₀) :=
    (mul_le_mul_of_nonneg_right hcoef hgap).trans
      (by simpa only [ΓN1, d1, mul_div_right_comm] using hmaster)
  have hG_inv : 1 / ΓN1 ≤ RN := by
    simpa [add_assoc, one_add_one_eq_two] using
      hp_inv_gammaProd_le_rpow hβ0 hβ1 (k := N + 1) (by omega)
  have hsharp : gap ≤ 96 * RN * Ls * D0Sq / (β * (N : ℝ) ^ 2) * max vRatio 1 := calc
    gap = 192 * Ls * aN1 / (β * (N : ℝ) ^ 2) * (β * (N : ℝ) ^ 2 / (192 * Ls * aN1) * gap) := by
        field_simp [hβ0.ne', hN_pos.ne', hLs.ne', haN1.ne']
    _ ≤ 192 * Ls * aN1 / (β * (N : ℝ) ^ 2) * (1 / (2 * ΓN1) * (D0Sq / a₀)) := by gcongr
    _ = 96 * (1 / ΓN1) * Ls * D0Sq / (β * (N : ℝ) ^ 2) * (aN1 / a₀) := by
        field_simp [hβ0.ne', hN_pos.ne', hGN1.ne', ha₀.ne']; ring
    _ ≤ 96 * RN * Ls * D0Sq / (β * (N : ℝ) ^ 2) * max vRatio 1 := by
        rw [hrat]; have : 0 ≤ vRatio := hrat ▸ div_nonneg haN1.le ha₀.le
        have := le_max_left vRatio 1; gcongr
  have hL_cmp : Ls ≤ 6 * Lp := hatLSeq_le ((show (3 - β) / (32 * (1 - β) * η₁) ≤
      6 * (1 / (64 * (1 - β) * η₁)) by
      rw [show (3 - β) / (32 * (1 - β) * η₁) = (2 * (3 - β)) / (64 * (1 - β) * η₁) by
        field_simp [show (1 - β) ≠ 0 by linarith, hη₁.ne']; ring]
      have : 0 < 64 * (1 - β) * η₁ := by nlinarith
      exact (div_le_div_of_nonneg_right (by linarith : 2 * (3 - β) ≤ 6) this.le).trans_eq
        (by ring)).trans
    (mul_le_mul_of_nonneg_left (base_le_hatLSeq _ _ N) (by norm_num))) fun j hj ↦ by
      have hle : barL j ≤ Lp := le_hatLSeq (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
      linarith only [hle, hLp]
  refine ⟨hsharp, hsharp.trans ?_⟩
  rw [show 576 * RN * Lp * D0Sq / (β * (N : ℝ) ^ 2) * max vRatio 1 =
    96 * RN * (6 * Lp) * D0Sq / (β * (N : ℝ) ^ 2) * max vRatio 1 by ring]; gcongr

/-- **Repaired Theorem 4 (`\label{eqn:high-main-2}`)**: high-probability convergence guarantees for
Stochastic AC-FGM in the anytime regime (`γ_k = 1 / k`, `τ_k = (k + 2 - β) / 2`, `0 < β ≤ 1 / 8`)
under Assumptions 1, 2, and 4 (sub-Gaussian light tails). On the simultaneous event
`S_N = (⋂ K ∈ Icc 1 N, E_K) ∩ F_N` (probability `≥ 1 - (N + 1) exp(-Λ^2 / 3) - 4(N + 1) exp(-Λ)`),
the trajectory iterate bound and repaired optimality-gap bounds (constants `96` and `576`) hold. -/
theorem theorem_highProb_convergence [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : Set E} {f h : E → ℝ} {gradF : E → E}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hf_conv : ConvexOn ℝ X f) (hh_conv : ConvexOn ℝ X h) (hh_lsc : LowerSemicontinuousOn h X)
    (hgradF : ∀ x ∈ X, HasGradientAt f (gradF x) x)
    {x₀ xStar s₀ : E} (hx0_mem : x₀ ∈ X) (hxStar : IsMinimizerOn X (compositeObj f h) xStar)
    (hs₀ : s₀ ∈ TauCeti.subdifferential (innerₗ E) (hExt X h) x₀)
    {x y z g gBarPrev gBarCurr : ℕ → Ω → E}
    {tRem Ltilde Lpop barL v σ δ Z₁ Z₂ Z₃ Z₄ : ℕ → Ω → ℝ} {m n : ℕ → Ω → ℕ}
    {tildeD v₀ β η₁ Λ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hβ0 : 0 < β) (hβ : β ≤ 1 / 8)
    (hη₁ : 0 < η₁) (htildeD : 0 < tildeD) (hv₀ : 0 < v₀) (hΛ : 0 ≤ Λ)
    (hx0 : ∀ ω, x 0 ω = x₀) (hy0 : ∀ ω, y 0 ω = x₀) (hy1 : ∀ ω, y 1 ω = x₀)
    (hz_rec : ∀ k ∈ Icc 1 (N + 1), ∀ ω, z k ω = anchoredProxStep X h (y (k - 1) ω) x₀ (g k ω)
      (stepsizeAnytime β η₁ (fun j ↦ barL j ω) k) (k : ℝ)⁻¹)
    (hx_rec : ∀ k ∈ Icc 1 N, ∀ ω,
      x k ω = ((((k : ℝ) + 2 - β) / 2) / (1 + ((k : ℝ) + 2 - β) / 2)) • x (k - 1) ω +
        (1 / (1 + ((k : ℝ) + 2 - β) / 2)) • z k ω)
    (hy_rec : ∀ k ∈ Icc 2 (N + 1), ∀ ω, y k ω = (1 - β) • y (k - 1) ω + β • z k ω)
    (ht_nn : ∀ k ∈ Icc 1 N, ∀ ω, 0 ≤ tRem k ω)
    (ht_zero : ∀ k ∈ Icc 1 N, ∀ ω, tRem k ω = 0 → gBarCurr k ω - gBarPrev k ω = 0)
    (hLtilde : ∀ k ∈ Icc 1 N, ∀ ω, Ltilde k ω * ‖x k ω - x (k - 1) ω‖ ^ 2 = 2 * tRem k ω)
    (hLpop : ∀ k ∈ Icc 1 N, ∀ ω, Lpop k ω * ‖x k ω - x (k - 1) ω‖ ^ 2 =
      2 * (f (x (k - 1) ω) - f (x k ω) - ⟪gradF (x k ω), x (k - 1) ω - x k ω⟫))
    (hbarL_eq : ∀ k ∈ Icc 1 N, ∀ ω,
      barL k ω = empLocalSmooth (gBarCurr k ω - gBarPrev k ω) (tRem k ω))
    (hv_zero : ∀ ω, v 0 ω = v₀) (hσ_nn : ∀ k ∈ Icc 1 N, ∀ ω, 0 ≤ σ k ω)
    (hm_pos : ∀ k ∈ Icc 1 (N + 1), ∀ ω, 1 ≤ m k ω)
    (hm_ge : ∀ k ∈ Icc 1 (N + 1), ∀ ω, ((k : ℝ) + 2) *
      stepsizeAnytime β η₁ (fun j ↦ barL j ω) k ^ 2 / β ^ 2 *
        (cLambda Λ * σ (k - 1) ω ^ 2 / tildeD ^ 2) ≤ (m k ω : ℝ))
    (hn_pos : ∀ k ∈ Icc 1 N, ∀ ω, 1 ≤ n k ω)
    (hn_ge_v : ∀ k ∈ Icc 1 N, ∀ ω, ctildeLambda Λ * ((k : ℝ) + 2) *
      stepsizeAnytime β η₁ (fun j ↦ barL j ω) k ^ 2 * vMax (fun i ↦ v i ω) (k - 1) / β ^ 4 ≤
        (n k ω : ℝ))
    (hn_ge_σδ : ∀ k ∈ Icc 1 N, ∀ ω, ((k : ℝ) + 2) *
      stepsizeAnytime β η₁ (fun j ↦ barL j ω) k ^ 2 / β ^ 2 *
        (cLambda Λ * (σ (k - 1) ω ^ 2 + δ k ω ^ 2) / tildeD ^ 2) ≤ (n k ω : ℝ))
    (hz_meas : ∀ j ∈ Icc 1 N, StronglyMeasurable[fFull ℱ j] (z j))
    (hv_meas : ∀ j ∈ Icc 1 N, StronglyMeasurable[fFull ℱ j] (v j))
    (hbarL_meas : ∀ j ∈ Icc 1 N, StronglyMeasurable[fFull ℱ j] (barL j))
    (hσ_meas : ∀ j ∈ Icc 1 N, StronglyMeasurable[fFull ℱ j] (σ j))
    (hm_meas : ∀ k ∈ Icc 2 (N + 1), Measurable[fFull ℱ (k - 1)] (m k))
    (hg_diff_meas : ∀ k ∈ Icc 2 (N + 1),
      StronglyMeasurable[fFull ℱ k] (fun ω ↦ g k ω - gradF (x (k - 1) ω)))
    (hg_diff_int : ∀ k ∈ Icc 2 (N + 1), Integrable (fun ω ↦ g k ω - gradF (x (k - 1) ω)) μ)
    (hg_unbiased : ∀ k ∈ Icc 2 (N + 1),
      μ[fun ω ↦ g k ω - gradF (x (k - 1) ω) | fFull ℱ (k - 1)] =ᵐ[μ] 0)
    (hZ₁_nn : ∀ k ∈ Icc 1 (N + 1), ∀ ω, 0 ≤ Z₁ k ω) (hZ₂_nn : ∀ k ∈ Icc 1 N, ∀ ω, 0 ≤ Z₂ k ω)
    (hZ₃_nn : ∀ k ∈ Icc 1 N, ∀ ω, 0 ≤ Z₃ k ω) (hZ₄_nn : ∀ k ∈ Icc 1 N, ∀ ω, 0 ≤ Z₄ k ω)
    (hZ₁_int : ∀ k ∈ Icc 1 (N + 1), Integrable (fun ω ↦ Real.exp (Z₁ k ω)) μ)
    (hZ₂_int : ∀ k ∈ Icc 1 N, Integrable (fun ω ↦ Real.exp (Z₂ k ω)) μ)
    (hZ₃_int : ∀ k ∈ Icc 1 N, Integrable (fun ω ↦ Real.exp (Z₃ k ω)) μ)
    (hZ₄_int : ∀ k ∈ Icc 1 N, Integrable (fun ω ↦ Real.exp (Z₄ k ω)) μ)
    (hZ₁_subg : ∀ k ∈ Icc 1 (N + 1),
      μ[fun ω ↦ Real.exp (Z₁ k ω) | fFull ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ Real.exp 1)
    (hZ₂_subg : ∀ k ∈ Icc 1 N, μ[fun ω ↦ Real.exp (Z₂ k ω) | fStep1 ℱ k] ≤ᵐ[μ] fun _ ↦ Real.exp 1)
    (hZ₃_subg : ∀ k ∈ Icc 1 N, μ[fun ω ↦ Real.exp (Z₃ k ω) | fStep1 ℱ k] ≤ᵐ[μ] fun _ ↦ Real.exp 1)
    (hZ₄_subg : ∀ k ∈ Icc 1 N, μ[fun ω ↦ Real.exp (Z₄ k ω) | fStep1 ℱ k] ≤ᵐ[μ] fun _ ↦ Real.exp 1)
    (hZ₁_dom : ∀ k ∈ Icc 1 (N + 1), ∀ ω,
      ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2 ≤ σ (k - 1) ω ^ 2 / (m k ω : ℝ) * Z₁ k ω)
    (hZ₂_dom : ∀ k ∈ Icc 1 N, ∀ ω,
      ‖gBarCurr k ω - gradF (x k ω)‖ ^ 2 ≤ δ k ω ^ 2 / (n k ω : ℝ) * Z₂ k ω)
    (hZ₃_dom : ∀ k ∈ Icc 1 N, ∀ ω,
      ‖gBarPrev k ω - gradF (x (k - 1) ω)‖ ^ 2 ≤ σ (k - 1) ω ^ 2 / (n k ω : ℝ) * Z₃ k ω)
    (hZ₄_dom : ∀ k ∈ Icc 1 N, ∀ ω, (Ltilde k ω - Lpop k ω) ^ 2 ≤ v k ω / (n k ω : ℝ) * Z₄ k ω) :
    let Ψ := compositeObj f h
    let D0Sq := D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖x₀ - xStar‖ ^ 2) tildeD
    let η : ℕ → Ω → ℝ := fun k ω ↦ stepsizeAnytime β η₁ (fun j ↦ barL j ω) k
    let a : ℕ → Ω → ℝ := fun k ω ↦ aSeq (ctildeLambda Λ) β (fun i ↦ v i ω) k
    let a₀ : ℝ := ctildeLambda Λ / β * v₀
    let S : Set Ω := hpGoodEvent gradF x z g η a Z₁ Z₂ Z₃ Z₄ xStar D0Sq tildeD a₀ β Λ N
    1 - ((N : ℝ) + 1) * Real.exp (-Λ ^ 2 / 3) - 4 * ((N : ℝ) + 1) * Real.exp (-Λ) ≤ μ.real S ∧
    ∀ ω ∈ S,
      ‖y (N + 1) ω - xStar‖ ^ 2 ≤ D0Sq * max (vMax (fun i ↦ v i ω) N / v₀) 1 ∧
      Ψ (x N ω) - Ψ xStar ≤
        96 * (((N : ℝ) + 2) / 2) ^ β * hatLAnytimeSharp β η₁ (fun j ↦ barL j ω) N * D0Sq /
          (β * (N : ℝ) ^ 2) * max (vMax (fun i ↦ v i ω) (N + 1) / v₀) 1 ∧
      Ψ (x N ω) - Ψ xStar ≤
        576 * (((N : ℝ) + 2) / 2) ^ β * hatLAnytime β η₁ (fun j ↦ barL j ω) N * D0Sq /
          (β * (N : ℝ) ^ 2) * max (vMax (fun i ↦ v i ω) (N + 1) / v₀) 1 := by
  intro Ψ D0Sq η a a₀ S; have hβ1 : β < 1 := by linarith
  have hz_mem : ∀ k ∈ Icc 1 (N + 1), ∀ ω, z k ω ∈ X := fun k hk ω ↦
    hz_rec k hk ω ▸ anchoredProxStep_mem hX_ne hX_closed hX_conv hh_conv hh_lsc
      (stepsizeAnytime_pos hβ1 hη₁ k) (by positivity)
  have hz_opt : ∀ k ∈ Icc 1 (N + 1), ∀ ω, ∀ w ∈ X, h (z k ω) - h w ≤
      ⟪g k ω + (stepsizeAnytime β η₁ (fun j ↦ barL j ω) k)⁻¹ • (z k ω - y (k - 1) ω) +
        ((k : ℝ)⁻¹ / stepsizeAnytime β η₁ (fun j ↦ barL j ω) k) • (z k ω - x₀), w - z k ω⟫ :=
    fun k hk ω w hw ↦ by
      rw [hz_rec k hk ω]
      exact anchoredProxStep_optimality hX_ne hX_closed hX_conv hh_conv hh_lsc
        (stepsizeAnytime_pos hβ1 hη₁ k) (by positivity) hw
  have hcΛ : 0 < cLambda Λ := by rw [cLambda_def]; nlinarith
  have hct : 0 < ctildeLambda Λ := by rw [ctildeLambda_def]; linarith
  have ha₀ : 0 < a₀ := mul_pos (div_pos hct hβ0) hv₀
  have hD0_def : D0Sq = 9 / 2 * (η₁ * ‖gradF x₀ + s₀‖) ^ 2 + 30 * ‖x₀ - xStar‖ ^ 2 +
      30 * tildeD ^ 2 := by dsimp only [D0Sq]; rw [D0SqAnytime_def]; ring
  have hD0_pos : 0 < D0Sq := by rw [hD0_def]; positivity
  have ha_zero : ∀ ω, a 0 ω = a₀ := fun ω ↦ by simp [a, aSeq_def, hv_zero ω, a₀]
  have ha_mono : ∀ ω, Monotone (fun k ↦ a k ω) := fun ω ↦ monotone_aSeq (by positivity) _
  have ha_pos : ∀ k ω, 0 < a k ω := fun k ω ↦ aSeq_pos hct hβ0 (hv_zero ω ▸ hv₀) k
  let γ : ℕ → ℝ := fun j ↦ (j : ℝ)⁻¹; let τ : ℕ → ℝ := fun j ↦ ((j : ℝ) + 2 - β) / 2
  let Γ : ℕ → ℝ := gammaProd (fun _ ↦ β) γ
  have hΓ_pos : ∀ k, 0 < Γ k := fun k ↦ gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) k
  set EK := fun K ↦ hpEventE gradF x z g η a Z₁ Z₂ Z₃ xStar D0Sq tildeD a₀ β Λ K
  have hL8 := fun K (hK : K ∈ Icc 1 N) ↦ by
    have hKN : K ≤ N := (mem_Icc.mp hK).2; have s1 := Icc_subset_Icc_right (a := 1) hKN
    have s1p := Icc_subset_Icc_right (a := 1) (show K + 1 ≤ N + 1 by omega)
    have s2 := Icc_subset_Icc_right (a := 2) (show K + 1 ≤ N + 1 by omega)
    exact highProb_lemma_martingale_diff (xStar := xStar) (δ := δ) (n := n) hβ0 hβ hη₁ hD0_pos.le
      htildeD hv₀ hΛ hv_zero (fun k hk ↦ hσ_nn k (s1 hk)) (fun k hk ↦ hm_pos k (s1p hk))
      (fun k hk ↦ hm_ge k (s1p hk)) (fun k hk ↦ hn_pos k (s1 hk)) (fun k hk ↦ hn_ge_σδ k (s1 hk))
      (fun j hj ↦ hz_meas j (s1 hj)) (fun j hj ↦ hv_meas j (s1 hj))
      (fun j hj ↦ hbarL_meas j (s1 hj)) (fun j hj ↦ hσ_meas j (s1 hj))
      (fun k hk ↦ hm_meas k (s2 hk)) (fun k hk ↦ hg_diff_meas k (s2 hk))
      (fun k hk ↦ hg_diff_int k (s2 hk)) (fun k hk ↦ hg_unbiased k (s2 hk))
      (fun k hk ↦ hZ₁_nn k (s1p hk)) (fun k hk ↦ hZ₁_int k (s1p hk))
      (fun k hk ↦ hZ₁_subg k (s1p hk)) (fun k hk ↦ hZ₁_dom k (s1p hk))
      (fun k hk ↦ hZ₂_nn k (s1 hk)) (fun k hk ↦ hZ₂_int k (s1 hk))
      (fun k hk ↦ hZ₂_subg k (s1 hk)) (fun k hk ↦ hZ₂_dom k (s1 hk))
      (fun k hk ↦ hZ₃_nn k (s1 hk)) (fun k hk ↦ hZ₃_int k (s1 hk))
      (fun k hk ↦ hZ₃_subg k (s1 hk)) (fun k hk ↦ hZ₃_dom k (s1 hk))
  refine ⟨?_, ?_⟩
  · have hSc : μ.real Sᶜ ≤ (N : ℝ) * Real.exp (-Λ ^ 2 / 3) + 4 * (N : ℝ) * Real.exp (-Λ) := by
      rw [show Sᶜ = (⋃ K ∈ Icc 1 N, (EK K)ᶜ) ∪ (hpSmoothEvent Z₄ Λ N)ᶜ by
        dsimp only [S, hpGoodEvent, EK]; rw [Set.compl_inter, Set.compl_iInter₂]]
      have hbi : μ.real (⋃ K ∈ Icc 1 N, (EK K)ᶜ) ≤
          (N : ℝ) * (Real.exp (-Λ ^ 2 / 3) + 3 * Real.exp (-Λ)) :=
        (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun K hK ↦
          (hL8 K hK).2.1).trans_eq (by simp [Nat.card_Icc]; ring))
      linarith only [measureReal_union_le (μ := μ) (⋃ K ∈ Icc 1 N, (EK K)ᶜ)
        (hpSmoothEvent Z₄ Λ N)ᶜ, hbi, hpSmoothEvent_compl_le (Λ := Λ) hZ₄_int hZ₄_subg]
    linarith only [hSc, hp_measureReal_compl_ge (μ := μ) S,
      (Real.exp_pos (-Λ ^ 2 / 3)).le, (Real.exp_pos (-Λ)).le]
  · intro ω hS; set R0 := D0Sq / a₀; set B0 := 4 * D0Sq / (β ^ 2 * a₀)
    have hE_all : ∀ K ∈ Icc 1 N, ω ∈ EK K := fun K hK ↦ (Set.mem_iInter₂.mp hS.1) K hK
    have hx_mem : ∀ j ≤ N, x j ω ∈ X := fun j hj ↦ by
      induction j with
      | zero => rw [hx0 ω]; exact hx0_mem
      | succ r ihr =>
        have hτr : 0 < τ (r + 1) := by
          dsimp only [τ]; push_cast; linarith [hβ, Nat.cast_nonneg (α := ℝ) r]
        have h1τr : 0 < 1 + τ (r + 1) := by linarith only [hτr]
        rw [hx_rec (r + 1) (mem_Icc.mpr ⟨Nat.succ_pos r, hj⟩) ω, Nat.add_sub_cancel]
        exact hX_conv (ihr (by omega)) (hz_mem (r + 1) (mem_Icc.mpr ⟨Nat.succ_pos r, by omega⟩) ω)
          (by positivity) (by positivity) (by rw [← add_div, add_comm, div_self h1τr.ne'])
    have hD0_grad : η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2 ≤ 2 / 9 * D0Sq := by
      nlinarith only [hD0_def, sq_nonneg ‖x₀ - xStar‖, sq_nonneg tildeD]
    have hD0_dist : ‖x₀ - xStar‖ ^ 2 ≤ D0Sq / 30 := by
      nlinarith only [hD0_def, sq_nonneg (η₁ * ‖gradF x₀ + s₀‖), sq_nonneg tildeD]
    have hD0_tilde : tildeD ^ 2 ≤ D0Sq / 30 := by
      nlinarith only [hD0_def, sq_nonneg (η₁ * ‖gradF x₀ + s₀‖), sq_nonneg ‖x₀ - xStar‖]
    have h1Λ_div : (1 + Λ) / cLambda Λ ≤ 1 / 9 := by
      rw [div_le_iff₀ hcΛ, cLambda_def]; nlinarith only [hΛ, sq_nonneg Λ]
    have hΛ2_div : Λ ^ 2 / cLambda Λ ≤ 1 / 729 := by
      rw [div_le_iff₀ hcΛ, cLambda_def]; nlinarith only [hΛ]
    have hx0_bd : ‖x 0 ω - xStar‖ ^ 2 / a 0 ω ≤ R0 := by
      rw [hx0 ω, ha_zero ω]; exact div_le_div_of_nonneg_right (by linarith only [hD0_dist, hD0_pos])
        ha₀.le
    have hy1_bd : ‖y 1 ω - xStar‖ ^ 2 / a 0 ω ≤ R0 := by rw [hy1 ω, ← hx0 ω]; exact hx0_bd
    have h4β2 : R0 ≤ B0 := by
      dsimp only [R0, B0]; rw [div_le_div_iff₀ ha₀ (by positivity)]
      nlinarith only [show β ^ 2 ≤ 1 by nlinarith only [hβ0, hβ], mul_pos hD0_pos ha₀]
    let barL' : ℕ → ℝ := fun j ↦ if j ∈ Icc 1 N then barL j ω else 0
    have hη_eq : ∀ k ≤ N + 1, stepsizeAnytime β η₁ barL' k = η k ω := fun k hk ↦
      hp_stepsizeAnytime_congr fun j hj ↦ by
        have hjN : j ∈ Icc 1 N :=
          mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd hjN hnot
    have hadm := stepsizeAnytime_admissible (barL := barL') hβ0 hβ hη₁ fun j ↦ by
      dsimp only [barL']; split_ifs with hj
      · rw [hbarL_eq j hj ω]; exact empLocalSmooth_nonneg (ht_nn j hj ω)
      · exact le_rfl
    have hind : ∀ K, K ∈ Icc 1 N →
        ‖z K ω - xStar‖ ^ 2 / a (K - 1) ω ≤ B0 ∧ ‖x K ω - xStar‖ ^ 2 / a (K - 1) ω ≤ B0 ∧
        ‖y (K + 1) ω - xStar‖ ^ 2 / a K ω ≤ R0 ∧
        η (K + 1) ω * β * (τ K + 1) * (Ψ (x K ω) - Ψ xStar) /
            (a (K + 1) ω * (1 + γ (K + 1)) * Γ (K + 1)) +
          ‖y (K + 1) ω - xStar‖ ^ 2 / (2 * a K ω * Γ (K + 1)) ≤ 1 / (2 * Γ (K + 1)) * R0 := by
      intro K; induction K using Nat.strong_induction_on with
      | _ K ih =>
        intro hK; have hK1 : 1 ≤ K := (mem_Icc.mp hK).1; have hKN : K ≤ N := (mem_Icc.mp hK).2
        set RK := (((K : ℝ) + 2) / 2) ^ β; have s1 := Icc_subset_Icc_right (a := 1) hKN
        have s1p := Icc_subset_Icc_right (a := 1) (show K + 1 ≤ N + 1 by omega)
        have s2 := Icc_subset_Icc_right (a := 2) (show K + 1 ≤ N + 1 by omega)
        have hzK : ‖z K ω - xStar‖ ^ 2 / a (K - 1) ω ≤ B0 := by
          by_cases hKe1 : K = 1
          · subst hKe1; have h1N : 1 ∈ Icc 1 N := mem_Icc.mpr ⟨le_rfl, hN⟩
            have hnoise1 : η₁ ^ 2 * ‖g 1 ω - gradF x₀‖ ^ 2 / a₀ ≤ 1 / 2000 * R0 := by
              have hk1 := (hL8 1 h1N).2.2.2.1 ω (hE_all 1 h1N).1.1.2
              have h32 := hp_three_halves_rpow_le hβ
              rw [hx0 ω, show (((1 : ℕ) : ℝ) + 2) / 2 = 3 / 2 by norm_num] at hk1
              have h1 := calc η₁ ^ 2 * ‖g 1 ω - gradF x₀‖ ^ 2 / a₀
                  ≤ 2 / 3 * β * ((1 + Λ) / cLambda Λ) * (3 / 2 : ℝ) ^ β * (tildeD ^ 2 / a₀) :=
                    hk1.trans_eq (by
                      dsimp only [a₀]; field_simp [hcΛ.ne', hct.ne', hβ0.ne', hv₀.ne'])
                _ ≤ 2 / 3 * (1 / 8) * (1 / 9) * (106 / 100) * ((D0Sq / 30) / a₀) := by gcongr
                _ = 53 / 162000 * R0 := by dsimp only [R0]; ring
              linarith only [h1, div_pos hD0_pos ha₀]
            rw [show (1 : ℕ) - 1 = 0 from rfl, ha_zero ω]
            exact hp_det_init_z1_bound hf_conv hη₁ ha₀ hβ0 hβ hD0_pos.le hx0_mem
              (hz_mem 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩) ω) hxStar hs₀ (hgradF x₀ hx0_mem)
              (by simpa [stepsizeAnytime_one, hy0 ω] using
                hz_opt 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩) ω xStar hxStar.1)
              hD0_grad hD0_dist hnoise1
          · have hyK : ‖y K ω - xStar‖ ^ 2 / a (K - 1) ω ≤ R0 := by
              simpa [show K - 1 + 1 = K by omega] using
                (ih (K - 1) (by omega) (mem_Icc.mpr ⟨by omega, by omega⟩)).2.2.1
            have hyKm1 : ‖y (K - 1) ω - xStar‖ ^ 2 / a (K - 2) ω ≤ R0 := by
              by_cases hK2e : K = 2
              · subst hK2e; exact hy1_bd
              · simpa [show K - 2 + 1 = K - 1 by omega] using
                  (ih (K - 2) (by omega) (mem_Icc.mpr ⟨by omega, by omega⟩)).2.2.1
            exact (hp_det_zK_of_y hβ0 hβ1 (ha_pos (K - 2) ω) (ha_mono ω (by omega))
              (hy_rec K (mem_Icc.mpr ⟨by omega, by omega⟩) ω) hyK hyKm1).trans_eq
              (by dsimp only [R0, B0]; ring)
        have hxK : ‖x K ω - xStar‖ ^ 2 / a (K - 1) ω ≤ B0 := by
          have hxKm1 : ‖x (K - 1) ω - xStar‖ ^ 2 / a (K - 2) ω ≤ B0 := by
            by_cases hKe1 : K = 1
            · subst hKe1; exact hx0_bd.trans h4β2
            · exact (ih (K - 1) (by omega) (mem_Icc.mpr ⟨by omega, by omega⟩)).2.1
          exact hp_det_xK_of_xz (by linarith only [hβ, show (1 : ℝ) ≤ K by exact_mod_cast hK1])
            (ha_pos (K - 2) ω) (ha_mono ω (by omega)) (hx_rec K hK ω) hxKm1 hzK
        have hz_le : ∀ j ∈ Icc 1 K, ‖z j ω - xStar‖ ^ 2 / a (j - 1) ω ≤ B0 := fun j hj ↦ by
          by_cases hje : j = K
          · subst hje; exact hzK
          · exact (ih j (by have := (mem_Icc.mp hj).2; omega)
              (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩)).1
        have hx_le : ∀ j ∈ Icc 0 (K - 1), ‖x j ω - xStar‖ ^ 2 / a (j - 1) ω ≤ B0 := fun j hj ↦ by
          by_cases hj0 : j = 0
          · subst hj0; exact hx0_bd.trans h4β2
          · exact (ih j (by have := (mem_Icc.mp hj).2; omega)
              (mem_Icc.mpr ⟨by omega, by have := (mem_Icc.mp hj).2; omega⟩)).2.1
        have hGK1 : ω ∈ hpBoundedEvent z a xStar D0Sq a₀ β (K + 1) := fun j hj ↦ by
          have hj1 : j - 1 ∈ Icc 1 K := by rw [mem_Icc] at hj ⊢; omega
          have hzj := hz_le (j - 1) hj1; rw [show j - 1 - 1 = j - 2 by omega] at hzj
          rw [norm_sub_rev, mul_comm a₀]
          exact (div_le_div_of_nonneg_left (sq_nonneg _) (ha_pos (j - 2) ω)
            (ha_mono ω (by omega))).trans hzj
        have hη' : ∀ {k}, k ≤ K + 1 → stepsizeAnytime β η₁ barL' k = η k ω :=
          fun hk ↦ hη_eq _ (by omega)
        have htraj := prop_main_trajectory_unrelaxed hX_conv hf_conv hh_conv hgradF
          (x := fun k ↦ x k ω) (y := fun k ↦ y k ω) (z := fun k ↦ z k ω) (g := fun k ↦ g k ω)
          (gBarPrev := fun k ↦ gBarPrev k ω) (gBarCurr := fun k ↦ gBarCurr k ω)
          (tRem := fun k ↦ tRem k ω) (Ltilde := fun k ↦ Ltilde k ω) (Lpop := fun k ↦ Lpop k ω)
          (η := fun k ↦ η k ω) (τ := τ) (γ := γ) (a := fun k ↦ a k ω) (n := fun k ↦ n k ω)
          (β := β) (lam := 4) hK1 hβ0 hβ1 (by norm_num) (fun _ ↦ by positivity)
          (fun k hk ↦ by dsimp only [τ]; linarith only [hβ, (show (1 : ℝ) ≤ k by
            exact_mod_cast (mem_Icc.mp hk).1)]) (fun k _ ↦ stepsizeAnytime_pos hβ1 hη₁ k)
          (ha_pos 0 ω) (ha_mono ω) (fun k hk ↦ hn_pos k (s1 hk) ω) (by rw [hx0 ω]; exact hx0_mem)
          (by rw [hy0 ω, hx0 ω]) (by rw [hy1 ω, hy0 ω]) (fun k hk ↦ hz_mem k (s1p hk) ω)
          (fun k hk ↦ hx_rec k (s1 hk) ω) (fun k hk ↦ hy_rec k (s2 hk) ω)
          (fun k hk w hw ↦ by simpa [hy0 ω] using hz_opt k (s1p hk) ω w hw)
          (fun k hk ↦ ht_nn k (s1 hk) ω) (fun k hk ↦ ht_zero k (s1 hk) ω)
          (fun k hk ↦ hLtilde k (s1 hk) ω) (fun k hk ↦ hLpop k (s1 hk) ω)
          (fun k hk ↦ by
            have hk1 : k - 1 ∈ Icc 1 N := by rw [mem_Icc] at hk ⊢; omega
            rw [← hbarL_eq (k - 1) hk1 ω, ← hη' (mem_Icc.mp hk).2]
            simpa only [barL', hk1, ↓reduceIte] using hadm.1 k (mem_Icc.mp hk).1)
          (fun k hk ↦ by
            rw [← hη' (by have := (mem_Icc.mp hk).2; omega),
              ← hη' (by have := (mem_Icc.mp hk).2; omega)]; exact hadm.2.1 k (mem_Icc.mp hk).1)
          (by rw [← hη' (by omega), show η 1 ω = η₁ from stepsizeAnytime_one _ _ _]
              exact hadm.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right
                (by rw [div_le_iff₀ (by linarith only [hβ])]; nlinarith only [hβ0, hβ]) hη₁.le))
          (fun k hk ↦ by
            rw [← hη' (mem_Icc.mp hk).2, ← hη' (by have := (mem_Icc.mp hk).2; omega)]
            exact hadm.2.2.1 k (by have := (mem_Icc.mp hk).1; omega))
          (fun k hk ↦ by
            rw [← hη' (mem_Icc.mp hk).2, ← hη' (by have := (mem_Icc.mp hk).2; omega)]
            exact hadm.2.2.2.1 k (mem_Icc.mp hk).1) hxStar (by rw [hx0 ω]; exact hs₀)
        have hT14 := hp_det_T14 hf_conv (a := fun k ↦ a k ω) (g₁ := g 1 ω) (s₀ := s₀)
          (η₂ := η 2 ω) (tildeD := tildeD) (Λ := Λ) hK1 hβ0 hβ hη₁ ha₀ hΛ hx0_mem hxStar
          (hgradF x₀ hx0_mem) (ha_zero ω) (ha_mono ω) (hη' (k := 2) (by omega) ▸ hadm.2.2.2.2.1)
          (by simpa only [hx0 ω] using (hL8 K hK).2.2.2.1 ω (hE_all K hK).1.1.2)
        have hT5 : ∑ k ∈ Icc 2 (K + 1),
            β * η k ω * ⟪g k ω - gradF (x (k - 1) ω), xStar - z (k - 1) ω⟫ /
              (a (k - 1) ω * Γ k * (1 + γ k)) ≤ 1 / 200 * RK * R0 := by
          refine ((hL8 K hK).2.2.1 ω ⟨hGK1, (hE_all K hK).1.1.1⟩).trans ?_
          have h1 := calc
              (Λ * Real.sqrt (2 * β * D0Sq * tildeD ^ 2 / (cLambda Λ * a₀ ^ 2))) ^ 2
              = (Λ ^ 2 / cLambda Λ) * (2 * β) * (D0Sq * tildeD ^ 2 / a₀ ^ 2) := by
                  rw [mul_pow, sq_sqrt (by positivity)]; field_simp [hcΛ.ne', ha₀.ne']
            _ ≤ (1 / 729) * (2 * (1 / 8)) * (D0Sq * (D0Sq / 30) / a₀ ^ 2) := by gcongr
            _ = 1 / 87480 * R0 ^ 2 := by dsimp only [R0]; ring
          have hsq : (Λ * Real.sqrt (2 * β * D0Sq * tildeD ^ 2 / (cLambda Λ * a₀ ^ 2))) ^ 2 ≤
              (1 / 200 * R0) ^ 2 := by nlinarith only [h1, sq_nonneg R0]
          exact (mul_le_mul_of_nonneg_right (le_of_sq_le_sq hsq (by positivity))
            (by positivity)).trans_eq (by ring)
        have hT6 : ∑ k ∈ Icc 2 (K + 1), 16 * β * η k ω ^ 2 * gradNoiseSq
            (g k ω - gradF (x (k - 1) ω)) (g (k - 1) ω - gradF (x (k - 2) ω))
            (gBarCurr (k - 1) ω - gradF (x (k - 1) ω)) (gBarPrev (k - 1) ω - gradF (x (k - 2) ω)) /
            (a (k - 1) ω * zetaSeq β γ k * Γ k * (1 + γ k)) ≤ 1 / 200 * RK * R0 := by
          refine (((hL8 K hK).2.2.2.2 ω ⟨⟨(hE_all K hK).1.1.2, (hE_all K hK).1.2⟩,
            (hE_all K hK).2⟩).trans_eq (by
              dsimp only [a₀, RK]; field_simp [hcΛ.ne', hct.ne', hβ0.ne', hv₀.ne'] :
              _ = 307 / 4 * β ^ 2 * ((1 + Λ) / cLambda Λ) * RK * (tildeD ^ 2 / a₀))).trans ?_
          have h1 := calc
              307 / 4 * β ^ 2 * ((1 + Λ) / cLambda Λ) * RK * (tildeD ^ 2 / a₀)
              ≤ 307 / 4 * (1 / 8) ^ 2 * (1 / 9) * RK * ((D0Sq / 30) / a₀) := by gcongr
            _ = 307 / 69120 * RK * R0 := by dsimp only [R0]; ring
          nlinarith only [h1, mul_pos (by positivity : 0 < RK) (div_pos hD0_pos ha₀)]
        have hT7 := hp_det_smooth_fluct_sum (x := fun j ↦ x j ω) (z := fun j ↦ z j ω)
          (xStar := xStar) (Ltilde := fun j ↦ Ltilde j ω) (Lpop := fun j ↦ Lpop j ω)
          (barL := fun j ↦ barL j ω) (v := fun j ↦ v j ω) (Z₄ := fun j ↦ Z₄ j ω)
          (n := fun j ↦ n j ω) hK1 hβ0 hβ hη₁ hv₀ hΛ hD0_pos.le (hv_zero ω)
          (fun j hj ↦ hn_pos j (s1 hj) ω) (fun j hj ↦ hn_ge_v j (s1 hj) ω)
          (fun j hj ↦ hZ₄_nn j (s1 hj) ω) (fun j hj ↦ hS.2 j (s1 hj))
          (fun j hj ↦ hZ₄_dom j (s1 hj) ω) hz_le hx_le
        have hsum_z_nn : 0 ≤ ∑ k ∈ Icc 3 (K + 1),
            β ^ 2 * (2 - β) * ‖z k ω - y (k - 1) ω‖ ^ 2 / (4 * a (k - 1) ω * Γ k * (1 + γ k)) :=
          sum_nonneg fun k _ ↦ by
            have := ha_pos (k - 1) ω; have := hΓ_pos k
            have : 0 < 1 + γ k := by dsimp only [γ]; positivity
            have : 0 ≤ 2 - β := by linarith only [hβ]
            positivity
        have hmaster : η (K + 1) ω * β * (τ K + 1) * (Ψ (x K ω) - Ψ xStar) /
              (a (K + 1) ω * (1 + γ (K + 1)) * Γ (K + 1)) +
            ‖y (K + 1) ω - xStar‖ ^ 2 / (2 * a K ω * Γ (K + 1)) ≤ 1 / (2 * Γ (K + 1)) * R0 := by
          have htot : (1 / 18 + 1 / 8640 + 1 / 200 + 1 / 200 + 17 / 100 + 9 / 128) * RK * R0 ≤
              1 / (2 * Γ (K + 1)) * R0 := by
            have hRK := hp_rpow_le_div_gammaProd hβ0 hβ hK1; have hΓ := hΓ_pos (K + 1)
            calc _ ≤ (1 / 18 + 1 / 8640 + 1 / 200 + 1 / 200 + 17 / 100 + 9 / 128) *
                  (106 / 100 / Γ (K + 1)) * R0 := by gcongr
              _ = ((1 / 18 + 1 / 8640 + 1 / 200 + 1 / 200 + 17 / 100 + 9 / 128) * (106 / 100) /
                    Γ (K + 1)) * R0 := by ring
              _ ≤ (1 / 2 / Γ (K + 1)) * R0 := by gcongr; norm_num
              _ = 1 / (2 * Γ (K + 1)) * R0 := by ring
          dsimp only at htraj hT14 hT7
          rw [hx0 ω, hy0 ω, show η 1 ω = η₁ from stepsizeAnytime_one _ _ _,
            show τ 1 = (((1 : ℕ) : ℝ) + 2 - β) / 2 from rfl, show β * η 2 ω *
              ((((1 : ℕ) : ℝ) + 2 - β) / 2) = β * η 2 ω * (((1 : ℕ) : ℝ) + 2 - β) / 2 by ring]
            at htraj
          linarith only [htraj, hT14, hT5, hT6, hT7, hsum_z_nn, htot]
        have hyK1 : ‖y (K + 1) ω - xStar‖ ^ 2 / a K ω ≤ R0 := by
          have htermΨ : 0 ≤ η (K + 1) ω * β * (τ K + 1) * (Ψ (x K ω) - Ψ xStar) /
              (a (K + 1) ω * (1 + γ (K + 1)) * Γ (K + 1)) := by
            have := sub_nonneg.mpr (hxStar.2 (x K ω) (hx_mem K hKN))
            have := stepsizeAnytime_pos (barL := fun j ↦ barL j ω) hβ1 hη₁ (K + 1)
            have : 0 < τ K + 1 := by dsimp only [τ]; linarith only [hβ, Nat.cast_nonneg (α := ℝ) K]
            have := ha_pos (K + 1) ω; have : 0 < 1 + γ (K + 1) := by dsimp only [γ]; positivity
            have := hΓ_pos (K + 1); positivity
          have hΓ := hΓ_pos (K + 1); have haK := ha_pos K ω
          have hle : ‖y (K + 1) ω - xStar‖ ^ 2 / (2 * a K ω * Γ (K + 1)) ≤
              1 / (2 * Γ (K + 1)) * R0 := by linarith only [hmaster, htermΨ]
          calc ‖y (K + 1) ω - xStar‖ ^ 2 / a K ω
              = 2 * Γ (K + 1) * (‖y (K + 1) ω - xStar‖ ^ 2 / (2 * a K ω * Γ (K + 1))) := by
                  field_simp [haK.ne', hΓ.ne']
            _ ≤ 2 * Γ (K + 1) * (1 / (2 * Γ (K + 1)) * R0) := by gcongr
            _ = R0 := by field_simp [hΓ.ne']
        exact ⟨hzK, hxK, hyK1, hmaster⟩
    have hN_res := hind N (mem_Icc.mpr ⟨hN, le_rfl⟩)
    have hrat_a : ∀ j, a j ω / a₀ = vMax (fun i ↦ v i ω) j / v₀ := fun j ↦ by
      dsimp only [a, aSeq_def, a₀]; field_simp [hct.ne', hβ0.ne', hv₀.ne']
    have hyN : ‖y (N + 1) ω - xStar‖ ^ 2 ≤ D0Sq * max (vMax (fun i ↦ v i ω) N / v₀) 1 := by
      have h1 := (div_le_iff₀ (ha_pos N ω)).mp hN_res.2.2.1
      rw [show R0 * a N ω = D0Sq * (a N ω / a₀) by dsimp only [R0]; ring, hrat_a N] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hD0_pos.le)
    have hgap_bds := hp_det_final_gap_bounds (barL := fun j ↦ barL j ω) hN hβ0 hβ hη₁ hD0_pos.le
      ha₀ (ha_pos (N + 1) ω) (sub_nonneg.mpr (hxStar.2 (x N ω) (hx_mem N le_rfl)))
      (hrat_a (N + 1)) (by
        have hy_nn : 0 ≤ ‖y (N + 1) ω - xStar‖ ^ 2 / (2 * a N ω * Γ (N + 1)) := by
          have := ha_pos N ω; have := hΓ_pos (N + 1); positivity
        linarith only [hN_res.2.2.2, hy_nn])
    exact ⟨hyN, hgap_bds.1, hgap_bds.2⟩

end Theorem4

end Papers.arxiv_2604_06525
