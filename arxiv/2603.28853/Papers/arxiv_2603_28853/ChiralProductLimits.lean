module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Papers.arxiv_2603_28853.ChiralProduct
public import Papers.arxiv_2603_28853.ClassicalMeasures
public import Papers.arxiv_2603_28853.CoherentStates
public import Papers.arxiv_2603_28853.Defs
public import Papers.arxiv_2603_28853.GFFLimits
public import Papers.arxiv_2603_28853.IsotropyTypes
public import Papers.arxiv_2603_28853.MatchingAndPhases

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Chiral Product Heavy Limits: Fixed-$L$ ($\Delta_\phi \to \infty$)

Formalizes the fixed-$L$ ($\Delta_\phi \to \infty$) heavy-limit results of Section 4.2
(`\label{chiralproduct}`, `main.tex:1460-1488`) of Poland and Rogelberg, `arXiv:2603.28853v1`,
under standard Lean axioms: the Purely Type 3 product classical measure `nuChiralFixedL`, weak
convergence of rescaled OPE measures and characteristic functions, and the vortex-phase rate
function $\max(0, x_0) + \max(0, x_1) = \lambda_0(\boldsymbol{x})$. Fixed-$\Delta_\phi$
($L \to \infty$) results and exact finite-$\Delta_\phi$ rate functions live in
`ChiralProductFixedDeltaPhi.lean`.
-/

public section

namespace Papers.arxiv_2603_28853

open BoundedContinuousFunction Complex Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Real InnerProductSpace ENNReal

/-! ### 1. Fixed-$L$ ($\Delta_\phi \to \infty$) limit: Purely Type 3 measure and vortex rate -/

private lemma sum_range_choose_sq_real' (L : ℕ) :
    ∑ k ∈ Finset.range (L + 1), (L.choose k : ℝ) ^ 2 = (Nat.centralBinom L : ℝ) := by
  exact_mod_cast (Nat.sum_range_choose_sq L).trans (Nat.centralBinom_eq_two_mul_choose L).symm

/-- Unbundled discrete product measure $\nu_{\mathcal{H}}^{(L)}$ (`main.tex:1481`). -/
noncomputable def nuChiralFixedLMeasure (L : ℕ) : Measure R2 :=
  Measure.sum fun p : Fin (L + 1) × Fin (L + 1) ↦
    ENNReal.ofReal (((Nat.centralBinom L : ℝ) ^ 2)⁻¹ *
      ((L.choose p.1 : ℝ) ^ 2 * (L.choose p.2 : ℝ) ^ 2)) •
      Measure.dirac (vec2 (√2 * (p.1 : ℝ) / L) (√2 * (p.2 : ℝ) / L))

private lemma nuChiralFixedLMeasure_apply (L : ℕ) {s : Set R2} (hs : MeasurableSet s) :
    nuChiralFixedLMeasure L s =
      ∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (L + 1),
        ENNReal.ofReal (((Nat.centralBinom L : ℝ) ^ 2)⁻¹ *
          ((L.choose k : ℝ) ^ 2 * (L.choose j : ℝ) ^ 2)) *
          s.indicator 1 (vec2 (√2 * (k : ℝ) / L) (√2 * (j : ℝ) / L)) := by
  rw [nuChiralFixedLMeasure, Measure.sum_apply _ hs, tsum_fintype, Fintype.sum_prod_type]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ∑ j : Fin (L + 1),
    ENNReal.ofReal (((Nat.centralBinom L : ℝ) ^ 2)⁻¹ *
      ((L.choose k : ℝ) ^ 2 * (L.choose j : ℝ) ^ 2)) *
      s.indicator 1 (vec2 (√2 * (k : ℝ) / L) (√2 * (j : ℝ) / L))) (L + 1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    ENNReal.ofReal (((Nat.centralBinom L : ℝ) ^ 2)⁻¹ *
      ((L.choose k : ℝ) ^ 2 * (L.choose j : ℝ) ^ 2)) *
      s.indicator 1 (vec2 (√2 * (k : ℝ) / L) (√2 * (j : ℝ) / L))) (L + 1)

private lemma isProbabilityMeasure_nuChiralFixedLMeasure (L : ℕ) :
    IsProbabilityMeasure (nuChiralFixedLMeasure L) := ⟨by
  rw [nuChiralFixedLMeasure_apply L MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  have hsum : ∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (L + 1),
      ((Nat.centralBinom L : ℝ) ^ 2)⁻¹ * ((L.choose k : ℝ) ^ 2 * (L.choose j : ℝ) ^ 2) = 1 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_range_choose_sq_real', ← sq]
    exact inv_mul_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero L)))
  have h1 : ∀ k ∈ Finset.range (L + 1),
      (∑ j ∈ Finset.range (L + 1), ENNReal.ofReal (((Nat.centralBinom L : ℝ) ^ 2)⁻¹ *
        ((L.choose k : ℝ) ^ 2 * (L.choose j : ℝ) ^ 2))) =
        ENNReal.ofReal (∑ j ∈ Finset.range (L + 1), ((Nat.centralBinom L : ℝ) ^ 2)⁻¹ *
          ((L.choose k : ℝ) ^ 2 * (L.choose j : ℝ) ^ 2)) :=
    fun k _ ↦ (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
  rw [Finset.sum_congr rfl h1, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ by positivity, hsum, ENNReal.ofReal_one]⟩

/-- Fixed-$L$ classical limit probability measure $\nu_{\mathcal{H}}^{(L)}$ on $\mathbb{R}^2$. -/
noncomputable def nuChiralFixedL (L : ℕ) : ProbabilityMeasure R2 :=
  ⟨nuChiralFixedLMeasure L, isProbabilityMeasure_nuChiralFixedLMeasure L⟩

theorem nuChiralFixedL_toMeasure (L : ℕ) :
    (nuChiralFixedL L : Measure R2) = nuChiralFixedLMeasure L := by rfl

private lemma chiralFixedL_pt_mem_classicalSquare {L : ℕ} (hL : 1 ≤ L) {k j : ℕ} (hk : k ≤ L)
    (hj : j ≤ L) :
    vec2 (√2 * (k : ℝ) / L) (√2 * (j : ℝ) / L) ∈ ClassicalSquare := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hle (m : ℕ) (hm : m ≤ L) : √2 * (m : ℝ) / L ≤ √2 :=
    (div_le_iff₀ hLpos).mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (Real.sqrt_nonneg 2))
  rw [mem_classicalSquare_iff, vec2_zero, vec2_one]
  exact ⟨⟨by positivity, hle k hk⟩, ⟨by positivity, hle j hj⟩⟩

theorem isClassicalMeasure_nuChiralFixedL (L : ℕ) (hL : 1 ≤ L) :
    IsClassicalMeasure (nuChiralFixedL L) := by
  classical
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [isClassicalMeasure_iff, nuChiralFixedL_toMeasure]; refine ⟨?_, ?_, ?_⟩
  · rw [nuChiralFixedLMeasure_apply L measurableSet_classicalSquare.compl]
    exact Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun j hj ↦ by
      rw [indicator_of_notMem (notMem_compl_iff.mpr (chiralFixedL_pt_mem_classicalSquare hL
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))), mul_zero]
  · ext s hs
    rw [Measure.map_apply measurable_reflR hs, nuChiralFixedLMeasure_apply L
      (hs.preimage measurable_reflR), nuChiralFixedLMeasure_apply L hs, Finset.sum_comm,
      ← Finset.sum_range_reflect _ (L + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_range_reflect _ (L + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkL := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hjL := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub (m : ℕ) (hm : m ≤ L) : √2 - √2 * ((L - m : ℕ) : ℝ) / L = √2 * (m : ℝ) / L := by
      rw [Nat.cast_sub hm, mul_sub, sub_div, mul_div_cancel_right₀ _ hLpos.ne']; ring
    rw [show L + 1 - 1 - j = L - j by omega, show L + 1 - 1 - k = L - k by omega,
      Nat.choose_symm hkL, Nat.choose_symm hjL, mul_comm ((L.choose k : ℝ) ^ 2)]
    congr 1
    simp only [Set.indicator_apply, Set.mem_preimage, Pi.one_apply, reflR_vec2, hsub k hkL,
      hsub j hjL]
  · ext s hs
    rw [Measure.map_apply measurable_chiralSwap hs, nuChiralFixedLMeasure_apply L
      (hs.preimage measurable_chiralSwap), nuChiralFixedLMeasure_apply L hs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm ((L.choose k : ℝ) ^ 2)]
    congr 1
    simp [Set.indicator_apply]

private lemma chiralFixedL_mem_support {L : ℕ} (k j : Fin (L + 1)) :
    vec2 (√2 * (k : ℝ) / L) (√2 * (j : ℝ) / L) ∈ (nuChiralFixedL L : Measure R2).support := by
  rw [Measure.support_eq_forall_isOpen]; intro U hmem hU
  rw [nuChiralFixedL_toMeasure, nuChiralFixedLMeasure, Measure.sum_apply _ hU.measurableSet]
  refine lt_of_lt_of_le ?_ (le_tsum _ (k, j))
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hU.measurableSet,
    indicator_of_mem hmem, Pi.one_apply, mul_one]
  exact ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr (sq_pos_of_pos (Nat.cast_pos.mpr
    (Nat.centralBinom_pos L)))) (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr
    (Nat.choose_pos (Nat.lt_succ_iff.mp k.2)))) (sq_pos_of_pos (Nat.cast_pos.mpr
    (Nat.choose_pos (Nat.lt_succ_iff.mp j.2))))))

/-- For every $L \ge 1$, $\nu_{\mathcal{H}}^{(L)}$ is Purely Type 3 (`main.tex:1483`). -/
theorem isPurelyClassicalMeasureOfType_nuChiralFixedL (L : ℕ) (hL : 1 ≤ L) :
    IsPurelyClassicalMeasureOfType (nuChiralFixedL L) .type3 := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hsupp_zero : vec2 0 0 ∈ (nuChiralFixedL L : Measure R2).support := by
    simpa using chiralFixedL_mem_support (⟨0, Nat.succ_pos L⟩ : Fin (L + 1)) ⟨0, Nat.succ_pos L⟩
  have hsupp_off : vec2 0 (√2) ∈ (nuChiralFixedL L : Measure R2).support := by
    simpa [mul_div_cancel_right₀ _ hLpos.ne'] using
      chiralFixedL_mem_support (⟨0, Nat.succ_pos L⟩ : Fin (L + 1)) ⟨L, Nat.lt_succ_self L⟩
  have hmeas_pos {p : R2} (hp : p ∈ (nuChiralFixedL L : Measure R2).support) {S : Set R2}
      (hS : IsClosed S) (hnot : p ∉ S) : (nuChiralFixedL L : Measure R2) Sᶜ ≠ 0 :=
    fun h0 ↦ hnot (Measure.support_subset_of_isClosed hS h0 hp)
  rw [isPurelyClassicalMeasureOfType_iff]
  refine ⟨isClassicalMeasureOfType_type3_iff.mpr (isClassicalMeasure_nuChiralFixedL L hL),
    fun s hs hst ↦ ?_⟩
  cases s
  · exact hmeas_pos hsupp_zero (isClosed_fixedSetKleinFour ⊤) (by
      rw [fixedSetKleinFour_top, mem_singleton_iff]
      intro h; have h0 := congrArg (fun p : R2 ↦ p 0) h
      simp only [vec2_zero] at h0; linarith [Real.sqrt_pos.mpr two_pos])
      (ClassicalMeasureType.subgroup_type0 ▸ (isClassicalMeasureOfType_iff.mp hst).2)
  · exact hmeas_pos hsupp_off (isClosed_fixedSetKleinFour ClassicalMeasureType.type1.subgroup) (by
      rw [ClassicalMeasureType.subgroup_type1, fixedSetKleinFour_zpowers_chiral, mem_ofPred_eq]
      rintro ⟨_, heq⟩; simp only [vec2_zero, vec2_one] at heq
      linarith [Real.sqrt_pos.mpr two_pos]) (isClassicalMeasureOfType_iff.mp hst).2
  · exact hmeas_pos hsupp_zero (isClosed_fixedSetKleinFour ClassicalMeasureType.type2.subgroup) (by
      rw [ClassicalMeasureType.subgroup_type2, fixedSetKleinFour_zpowers_refl, mem_ofPred_eq]
      rintro ⟨_, hsum⟩; simp only [vec2_zero, vec2_one, zero_add] at hsum
      linarith [Real.sqrt_pos.mpr two_pos]) (isClassicalMeasureOfType_iff.mp hst).2
  · exact lt_irrefl _ hs

theorem integral_nuChiralFixedL (L : ℕ) {f : R2 → ℝ} (hf : Continuous f) :
    (∫ η : R2, f η ∂(nuChiralFixedL L : Measure R2)) =
      ((Nat.centralBinom L : ℝ) ^ 2)⁻¹ *
        ∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (L + 1),
          ((L.choose k : ℝ) ^ 2 * (L.choose j : ℝ) ^ 2) *
            f (vec2 (√2 * (k : ℝ) / L) (√2 * (j : ℝ) / L)) := by
  rw [nuChiralFixedL_toMeasure, nuChiralFixedLMeasure, integral_sum_measure
    (MeasureTheory.integrable_sum_measure (fun _ ↦
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
        (hasSum_fintype _).summable),
    tsum_fintype, Fintype.sum_prod_type]
  simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity :
    0 ≤ ((Nat.centralBinom L : ℝ) ^ 2)⁻¹ * ((L.choose _ : ℝ) ^ 2 * (L.choose _ : ℝ) ^ 2)),
    integral_dirac' _ _ hf.stronglyMeasurable, smul_eq_mul]
  have h1 (k : Fin (L + 1)) :
      (∑ j : Fin (L + 1), ((Nat.centralBinom L : ℝ) ^ 2)⁻¹ *
          ((L.choose k : ℝ) ^ 2 * (L.choose j : ℝ) ^ 2) *
          f (vec2 (√2 * (k : ℝ) / L) (√2 * (j : ℝ) / L))) =
        ((Nat.centralBinom L : ℝ) ^ 2)⁻¹ *
          ∑ j : Fin (L + 1), ((L.choose k : ℝ) ^ 2 * (L.choose j : ℝ) ^ 2) *
            f (vec2 (√2 * (k : ℝ) / L) (√2 * (j : ℝ) / L)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [h1, ← Finset.mul_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ∑ j : Fin (L + 1),
    ((L.choose k : ℝ) ^ 2 * (L.choose j : ℝ) ^ 2) *
      f (vec2 (√2 * (k : ℝ) / L) (√2 * (j : ℝ) / L))) (L + 1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    ((L.choose k : ℝ) ^ 2 * (L.choose j : ℝ) ^ 2) *
      f (vec2 (√2 * (k : ℝ) / L) (√2 * (j : ℝ) / L))) (L + 1)

theorem charFunClassical_nuChiralFixedL (L : ℕ) (t : R2) :
    charFunClassical (nuChiralFixedL L) t =
      ((Nat.centralBinom L : ℂ) ^ 2)⁻¹ *
        ∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (L + 1),
          ((L.choose k : ℂ) ^ 2 * (L.choose j : ℂ) ^ 2) *
            exp (I * ((2 * π * (√2 * (k : ℝ) / L) * t 0 +
              2 * π * (√2 * (j : ℝ) / L) * t 1 : ℝ) : ℂ)) := by
  have hcont : Continuous (fun η : R2 ↦ exp (I * (2 * π * ⟪t, η⟫_ℝ))) := by fun_prop
  rw [charFunClassical_def, nuChiralFixedL_toMeasure, nuChiralFixedLMeasure, integral_sum_measure
    (MeasureTheory.integrable_sum_measure (fun _ ↦
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
      (hasSum_fintype _).summable),
    tsum_fintype, Fintype.sum_prod_type]
  simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity :
    0 ≤ ((Nat.centralBinom L : ℝ) ^ 2)⁻¹ * ((L.choose _ : ℝ) ^ 2 * (L.choose _ : ℝ) ^ 2)),
    integral_dirac' _ _ hcont.stronglyMeasurable, Algebra.smul_def, coe_algebraMap]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ∑ j : Fin (L + 1),
    ((((Nat.centralBinom L : ℝ) ^ 2)⁻¹ * ((L.choose k : ℝ) ^ 2 * (L.choose j : ℝ) ^ 2) : ℝ) : ℂ) *
      exp (I * (2 * π * ⟪t, vec2 (√2 * (k : ℝ) / L) (√2 * (j : ℝ) / L)⟫_ℝ))) (L + 1)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    ((((Nat.centralBinom L : ℝ) ^ 2)⁻¹ * ((L.choose k : ℝ) ^ 2 * (L.choose j : ℝ) ^ 2) : ℝ) : ℂ) *
      exp (I * (2 * π * ⟪t, vec2 (√2 * (k : ℝ) / L) (√2 * (j : ℝ) / L)⟫_ℝ))) (L + 1),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [r2_inner_eq, vec2_zero, vec2_one]
  push_cast; ring_nf

/-- Heavying sequence at fixed $L \ge 1$ for `chiralProductCrossingCorrelator` with
$\Delta_\phi = n + 1 \to \infty$. -/
@[expose] noncomputable def chiralFixedLHeavying (L : ℕ) (hL : 1 ≤ L) : HeavyingSequence where
  dim n := (L : ℝ) * ((n + 1 : ℕ) : ℝ)
  dim_mono _ _ h :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.succ_le_succ h)) (Nat.cast_nonneg L)
  dim_tendsto := (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
    (Nat.cast_pos.mpr hL)
  corr n := chiralProductCrossingCorrelator L hL (Δφ := ((n + 1 : ℕ) : ℝ)) (by positivity)

@[simp] theorem chiralFixedLHeavying_dim (L : ℕ) (hL : 1 ≤ L) (n : ℕ) :
    (chiralFixedLHeavying L hL).dim n = (L : ℝ) * ((n + 1 : ℕ) : ℝ) := by rfl

@[simp] theorem chiralFixedLHeavying_corr (L : ℕ) (hL : 1 ≤ L) (n : ℕ) :
    (chiralFixedLHeavying L hL).corr n =
      chiralProductCrossingCorrelator L hL (Δφ := ((n + 1 : ℕ) : ℝ)) (by positivity) := by rfl

private lemma norm_circle_mul_exp' {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) :
    ‖(r : ℂ) * exp (I * (φ : ℂ))‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, mul_comm I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma circle_one_add_re_pos' {s r : ℝ} (hs : |s| ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (φ : ℝ) : 0 < (1 + (s : ℂ) * ((r : ℂ) * exp (I * (φ : ℂ)))).re := by
  have hw : ‖(s : ℂ) * ((r : ℂ) * exp (I * (φ : ℂ)))‖ ≤ r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_circle_mul_exp' hr0]
    exact mul_le_of_le_one_left hr0 hs
  have := (neg_le_abs ((s : ℂ) * ((r : ℂ) * exp (I * (φ : ℂ)))).re).trans (abs_re_le_norm _)
  simp only [add_re, one_re]; linarith

private lemma circle_one_add_ne_zero' {s r : ℝ} (hs : |s| ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (φ : ℝ) : 1 + (s : ℂ) * ((r : ℂ) * exp (I * (φ : ℂ))) ≠ 0 := fun h0 ↦
  (circle_one_add_re_pos' hs hr0 hr1 φ).ne' (by rw [h0, zero_re])

private lemma norm_one_sub_circle_sq_le_half_pow {c : ℝ} (hc : 0 ≤ c) (φ : ℝ) :
    ‖((16 * rhoStar ^ 2 : ℝ) : ℂ) ^ (c : ℂ) *
      (1 - ((rhoStar ^ 2 : ℝ) : ℂ) * exp (I * ((2 * φ : ℝ) : ℂ))) ^ (-(2 * c : ℂ))‖ ≤
      (1 / 2 : ℝ) ^ c := by
  have hr2 : rhoStar ^ 2 ∈ Set.Ioo 0 1 :=
    ⟨sq_pos_of_pos rhoStar_pos, by nlinarith [rhoStar_pos, rhoStar_lt_one]⟩
  set z : ℂ := 1 - ((rhoStar ^ 2 : ℝ) : ℂ) * exp (I * ((2 * φ : ℝ) : ℂ))
  have hz_ne : z ≠ 0 := by
    simpa [z, sub_eq_add_neg] using circle_one_add_ne_zero' (s := -1) (by norm_num)
      hr2.1.le hr2.2 (2 * φ)
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have h1mr : 1 - rhoStar ^ 2 ≤ ‖z‖ := by
    have hns : ‖((rhoStar ^ 2 : ℝ) : ℂ) * exp (I * ((2 * φ : ℝ) : ℂ))‖ = rhoStar ^ 2 :=
      norm_circle_mul_exp' hr2.1.le (2 * φ)
    have htri := norm_sub_norm_le (1 : ℂ) (((rhoStar ^ 2 : ℝ) : ℂ) * exp (I * ((2 * φ : ℝ) : ℂ)))
    rwa [norm_one, hns] at htri
  have h32 : (1 - rhoStar ^ 2) ^ 2 = 32 * rhoStar ^ 2 := by
    rw [rhoStar_def]
    nlinarith [Real.sq_sqrt two_pos.le]
  have hrp : 0 < rhoStar := rhoStar_pos
  have hnorm_eq : ‖((16 * rhoStar ^ 2 : ℝ) : ℂ) ^ (c : ℂ) * z ^ (-(2 * c : ℂ))‖ =
      ((16 * rhoStar ^ 2) / ‖z‖ ^ 2) ^ c := by
    have h16_pos : (0 : ℝ) < 16 * rhoStar ^ 2 := by positivity
    have hcp1 : ((16 * rhoStar ^ 2 : ℝ) : ℂ) ^ (c : ℂ) = (((16 * rhoStar ^ 2) ^ c : ℝ) : ℂ) :=
      (Complex.ofReal_cpow h16_pos.le c).symm
    have hnorm1 : ‖((16 * rhoStar ^ 2 : ℝ) : ℂ) ^ (c : ℂ)‖ = (16 * rhoStar ^ 2) ^ c := by
      rw [hcp1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnorm2 : ‖z ^ (-(2 * c : ℂ))‖ = (‖z‖ ^ 2) ^ (-c) := by
      rw [cpow_def_of_ne_zero hz_ne, Complex.norm_exp,
        show -(2 * (c : ℂ)) = ((-2 * c : ℝ) : ℂ) by push_cast; ring,
        mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.log_re, ← Real.rpow_def_of_pos hz_norm_pos,
        ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hz_norm_pos.le]
      congr 1; push_cast; ring
    rw [norm_mul, hnorm1, hnorm2, Real.rpow_neg (sq_nonneg _), ← Real.inv_rpow (sq_nonneg _),
      ← Real.mul_rpow (by positivity) (inv_nonneg.mpr (sq_nonneg _)), ← div_eq_mul_inv]
  rw [hnorm_eq]
  refine Real.rpow_le_rpow (by positivity) ?_ hc
  have hr2ne : rhoStar ^ 2 ≠ 0 := hr2.1.ne'
  calc 16 * rhoStar ^ 2 / ‖z‖ ^ 2
      ≤ 16 * rhoStar ^ 2 / (1 - rhoStar ^ 2) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (by linarith [hr2.2]))
          (sq_le_sq' (by linarith [hr2.2, hz_norm_pos]) h1mr)
    _ = 1 / 2 := by rw [h32]; field_simp [hr2ne]; norm_num

private lemma norm_one_sub_circle_sq_le_one {c : ℝ} (hc : 0 ≤ c) (φ : ℝ) :
    ‖((16 * rhoStar ^ 2 : ℝ) : ℂ) ^ (c : ℂ) *
      (1 - ((rhoStar ^ 2 : ℝ) : ℂ) * exp (I * ((2 * φ : ℝ) : ℂ))) ^ (-(2 * c : ℂ))‖ ≤ 1 :=
  (norm_one_sub_circle_sq_le_half_pow hc φ).trans
    (Real.rpow_le_one (by norm_num) (by norm_num) hc)

private noncomputable def nuChiral1DMeasure (L : ℕ) : Measure ℝ :=
  Measure.sum fun k : Fin (L + 1) ↦
    ENNReal.ofReal ((Nat.centralBinom L : ℝ)⁻¹ * (L.choose k : ℝ) ^ 2) •
      Measure.dirac (√2 * (k : ℝ) / L)

private lemma nuChiral1DMeasure_apply (L : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    nuChiral1DMeasure L s =
      ∑ k ∈ Finset.range (L + 1), ENNReal.ofReal ((Nat.centralBinom L : ℝ)⁻¹ *
        (L.choose k : ℝ) ^ 2) * s.indicator 1 (√2 * (k : ℝ) / L) := by
  rw [nuChiral1DMeasure, Measure.sum_apply _ hs, tsum_fintype,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (ENNReal.ofReal ((Nat.centralBinom L : ℝ)⁻¹ *
      (L.choose k : ℝ) ^ 2) • Measure.dirac (√2 * (k : ℝ) / L)) s) (L + 1)]
  simp [Measure.dirac_apply' _ hs]

private lemma isProbabilityMeasure_nuChiral1DMeasure (L : ℕ) :
    IsProbabilityMeasure (nuChiral1DMeasure L) := ⟨by
  rw [nuChiral1DMeasure_apply L MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← Finset.mul_sum,
    sum_range_choose_sq_real', inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero L)),
    ENNReal.ofReal_one]⟩

private noncomputable def nuChiral1D (L : ℕ) : ProbabilityMeasure ℝ :=
  ⟨nuChiral1DMeasure L, isProbabilityMeasure_nuChiral1DMeasure L⟩

private lemma nuChiral1D_toMeasure (L : ℕ) :
    (nuChiral1D L : Measure ℝ) = nuChiral1DMeasure L := by rfl

private lemma integral_nuChiral1D (L : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ η : ℝ, f η ∂(nuChiral1D L : Measure ℝ)) =
      (Nat.centralBinom L : ℝ)⁻¹ * ∑ k ∈ Finset.range (L + 1), (L.choose k : ℝ) ^ 2 *
        f (√2 * (k : ℝ) / L) := by
  rw [nuChiral1D_toMeasure, nuChiral1DMeasure, integral_sum_measure
    (MeasureTheory.integrable_sum_measure (fun _ ↦
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
      (hasSum_fintype _).summable), tsum_fintype, Finset.mul_sum]
  simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity :
    0 ≤ (Nat.centralBinom L : ℝ)⁻¹ * (L.choose _ : ℝ) ^ 2),
    integral_dirac' _ _ hf.stronglyMeasurable, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  exact congrArg ((Nat.centralBinom L : ℝ)⁻¹ * ·) (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    (L.choose k : ℝ) ^ 2 * f (√2 * (k : ℝ) / L)) (L + 1))

private lemma nuChiral1D_support_subset (L : ℕ) :
    (nuChiral1D L : Measure ℝ) (Set.Icc 0 (√2))ᶜ = 0 := by
  rw [nuChiral1D_toMeasure, nuChiral1DMeasure_apply L measurableSet_Icc.compl]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkL := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hmem : √2 * (k : ℝ) / L ∈ Set.Icc 0 (√2) := by
    refine ⟨by positivity, ?_⟩
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp [Real.sqrt_nonneg]
    · exact (div_le_iff₀ (Nat.cast_pos.mpr hL)).mpr
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkL) (Real.sqrt_nonneg 2))
  rw [indicator_of_notMem (notMem_compl_iff.mpr hmem), mul_zero]

private lemma nuChiralFixedL_eq_map_prod (L : ℕ) :
    (nuChiralFixedL L : Measure R2) =
      ((nuChiral1D L : Measure ℝ).prod (nuChiral1D L : Measure ℝ)).map
        (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) := by
  have hm_vec : Measurable (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) :=
    (Continuous.vec2_mk continuous_fst continuous_snd).measurable
  ext s hs
  rw [nuChiralFixedL_toMeasure, nuChiralFixedLMeasure_apply L hs,
    Measure.map_apply hm_vec hs, Measure.prod_apply (hs.preimage hm_vec)]
  have hinner (a : ℝ) :
      (nuChiral1D L : Measure ℝ) (Prod.mk a ⁻¹' ((fun p : ℝ × ℝ ↦ vec2 p.1 p.2) ⁻¹' s)) =
      ∑ j ∈ Finset.range (L + 1), ENNReal.ofReal ((Nat.centralBinom L : ℝ)⁻¹ *
        (L.choose j : ℝ) ^ 2) * s.indicator 1 (vec2 a (√2 * (j : ℝ) / L)) := by
    rw [nuChiral1D_toMeasure,
      nuChiral1DMeasure_apply L ((hs.preimage hm_vec).preimage measurable_prodMk_left)]
    rfl
  simp_rw [hinner]
  rw [nuChiral1D_toMeasure, nuChiral1DMeasure, lintegral_sum_measure, tsum_fintype,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ∫⁻ a : ℝ, ∑ j ∈ Finset.range (L + 1),
      ENNReal.ofReal ((Nat.centralBinom L : ℝ)⁻¹ * (L.choose j : ℝ) ^ 2) *
        s.indicator 1 (vec2 a (√2 * (j : ℝ) / L))
      ∂(ENNReal.ofReal ((Nat.centralBinom L : ℝ)⁻¹ * (L.choose k : ℝ) ^ 2) •
        Measure.dirac (√2 * (k : ℝ) / L))) (L + 1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let F : ℝ → ℝ≥0∞ := fun a ↦ ∑ j ∈ Finset.range (L + 1),
    ENNReal.ofReal ((Nat.centralBinom L : ℝ)⁻¹ * (L.choose j : ℝ) ^ 2) *
      s.indicator 1 (vec2 a (√2 * (j : ℝ) / L))
  have hf_meas : Measurable F := Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
    ((measurable_const.indicator hs).comp
      ((Continuous.vec2_mk continuous_id continuous_const).measurable))
  rw [lintegral_smul_measure]
  have hdir : (∫⁻ a : ℝ, F a ∂Measure.dirac (√2 * (k : ℝ) / L)) = F (√2 * (k : ℝ) / L) :=
    lintegral_dirac' _ hf_meas
  change _ = ENNReal.ofReal ((Nat.centralBinom L : ℝ)⁻¹ * (L.choose k : ℝ) ^ 2) •
    ∫⁻ a : ℝ, F a ∂Measure.dirac (√2 * (k : ℝ) / L)
  rw [hdir, smul_eq_mul]
  dsimp only [F]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

private lemma tendsto_chiOfRho_rhoStar_mul_exp_rpow (c : ℝ) :
    Tendsto (fun n : ℕ ↦ chiOfRho (rhoStar * Real.exp (c / ((n + 1 : ℕ) : ℝ))) ^
        ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (Real.exp (√2 * c))) := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  let s : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)
  have hs : Tendsto s atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  let g : ℝ → ℝ := fun τ ↦ Real.log (chiOfRho (rhoStar * Real.exp τ))
  have hg_deriv : HasDerivAt g (√2) 0 := by
    have he : HasDerivAt (fun τ : ℝ ↦ rhoStar * Real.exp τ) rhoStar 0 := by
      simpa using (Real.hasDerivAt_exp 0).const_mul rhoStar
    have hchi : HasDerivAt (fun τ : ℝ ↦ chiOfRho (rhoStar * Real.exp τ))
        ((4 * (1 + rhoStar) / (1 - rhoStar) ^ 3) * rhoStar) 0 :=
      (hasDerivAt_chiOfRho rhoStar_lt_one.ne).comp_of_eq 0 he (by simp)
    have hlog := hchi.log (by simp [chiOfRho_rhoStar])
    have hval : 4 * (1 + rhoStar) / (1 - rhoStar) ^ 3 * rhoStar / chiOfRho rhoStar = √2 := by
      rw [chiOfRho_rhoStar, div_one]
      have h1mr : 1 - rhoStar ≠ 0 := sub_ne_zero.mpr rhoStar_lt_one.ne.symm
      have hratio : (1 + rhoStar) / (1 - rhoStar) = √2 := by
        have h := congrArg Inv.inv one_sub_div_one_add_rhoStar
        simpa [inv_div] using h
      have hchi1 : 4 * rhoStar / (1 - rhoStar) ^ 2 = 1 := by
        simpa [chiOfRho_apply] using chiOfRho_rhoStar
      calc 4 * (1 + rhoStar) / (1 - rhoStar) ^ 3 * rhoStar
          = (4 * rhoStar / (1 - rhoStar) ^ 2) * ((1 + rhoStar) / (1 - rhoStar)) := by
              field_simp [h1mr]
        _ = 1 * √2 := by rw [hchi1, hratio]
        _ = √2 := one_mul _
    simp only [Real.exp_zero, mul_one] at hlog
    rwa [hval] at hlog
  have hslope := hasDerivAt_iff_tendsto_slope.mp hg_deriv
  have hdiv : Tendsto (fun n : ℕ ↦ c / s n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ c * (s n)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hs).const_mul c
    exact h0.congr fun n ↦ (div_eq_mul_inv c (s n)).symm
  have htau : Tendsto (fun n : ℕ ↦ c / s n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hdiv, ?_⟩
    filter_upwards [hs.eventually_gt_atTop 0] with n hn
    exact div_ne_zero hc0 hn.ne'
  have hg_lim : Tendsto (fun n : ℕ ↦ s n * g (c / s n)) atTop (𝓝 (√2 * c)) := by
    have h1 : Tendsto (fun n : ℕ ↦ s n * g (c / s n)) atTop (𝓝 (c * √2)) :=
      ((hslope.comp htau).const_mul c).congr' (by
        filter_upwards [hs.eventually_gt_atTop 0] with n hn
        dsimp [Function.comp_apply, slope]
        have hg0 : g 0 = 0 := by simp [g, chiOfRho_rhoStar]
        rw [hg0, sub_zero, sub_zero, inv_div]
        field_simp [hc0, hn.ne'])
    simpa [mul_comm c (√2)] using h1
  have hexp_lim := Real.continuous_exp.continuousAt.tendsto.comp hg_lim
  have hmem : ∀ᶠ n : ℕ in atTop, rhoStar * Real.exp (c / s n) ∈ Set.Ioo 0 1 := by
    filter_upwards [hdiv.eventually (Ioo_mem_nhds (neg_lt_zero.mpr sStar_pos) sStar_pos)]
      with n hn
    refine ⟨mul_pos rhoStar_pos (Real.exp_pos _), ?_⟩
    calc rhoStar * Real.exp (c / s n) < rhoStar * Real.exp sStar :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hn.2) rhoStar_pos
      _ = 1 := by rw [exp_sStar, mul_inv_cancel₀ rhoStar_ne_zero]
  refine hexp_lim.congr' ?_
  filter_upwards [hmem] with n hn
  dsimp [Function.comp_apply, g]
  rw [mul_comm (s n), Real.rpow_def_of_pos (chiOfRho_pos hn)]

private lemma tendsto_chiralFactor_zOfRho_mul_div (L : ℕ) (hL : 1 ≤ L) (u : ℝ) :
    Tendsto (fun n : ℕ ↦ chiralFactor L ((n + 1 : ℕ) : ℝ)
        (zOfRho (rhoStar * Real.exp (u / ((L : ℝ) * ((n + 1 : ℕ) : ℝ))))))
      atTop (𝓝 (∑ k ∈ Finset.range (L + 1), (L.choose k : ℝ) ^ 2 *
        Real.exp (√2 * (k : ℝ) * u / L))) := by
  let s : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)
  let r : ℕ → ℝ := fun n ↦ rhoStar * Real.exp (u / ((L : ℝ) * s n))
  let z : ℕ → ℝ := fun n ↦ zOfRho (r n)
  have hs : Tendsto s atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have htau0 : Tendsto (fun n : ℕ ↦ u / ((L : ℝ) * s n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (u / L) * (s n)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hs).const_mul (u / L)
    exact h0.congr fun n ↦ by ring
  have hr_mem : ∀ᶠ n : ℕ in atTop, r n ∈ Set.Ioo 0 1 := by
    filter_upwards [htau0.eventually (Ioo_mem_nhds (neg_lt_zero.mpr sStar_pos) sStar_pos)]
      with n hn
    refine ⟨mul_pos rhoStar_pos (Real.exp_pos _), ?_⟩
    calc rhoStar * Real.exp (u / ((L : ℝ) * s n)) < rhoStar * Real.exp sStar :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hn.2) rhoStar_pos
      _ = 1 := by rw [exp_sStar, mul_inv_cancel₀ rhoStar_ne_zero]
  have hr_lim : Tendsto r atTop (𝓝 rhoStar) := by
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp htau0).const_mul rhoStar
  have hz_lim : Tendsto z atTop (𝓝 (1 / 2 : ℝ)) := by
    have hcont_at : ContinuousAt zOfRho rhoStar := by
      have h1 : ContinuousAt (fun y : ℝ ↦ 4 * y / (1 + y) ^ 2) rhoStar :=
        (continuousAt_const.mul continuousAt_id).div
          ((continuousAt_const.add continuousAt_id).pow 2)
          (pow_ne_zero 2 (by linarith [rhoStar_pos]))
      simpa only [← funext zOfRho_apply] using h1
    exact (hcont_at.tendsto.comp hr_lim).trans (by rw [zOfRho_rhoStar])
  have h1mz_lim : Tendsto (fun n ↦ 1 - z n) atTop (𝓝 (1 / 2 : ℝ)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hz_lim).trans_eq (by norm_num)
  have h1mz_le : ∀ᶠ n : ℕ in atTop, 1 - z n ≤ 3 / 4 :=
    h1mz_lim.eventually (ge_mem_nhds (by norm_num))
  simp_rw [chiralFactor_apply]
  refine tendsto_finsetSum _ fun k _ ↦ ?_
  have houter : Tendsto (fun n ↦ (L.choose k : ℝ) ^ 2 * (z n / (1 - z n)) ^ (s n * k))
      atTop (𝓝 ((L.choose k : ℝ) ^ 2 * Real.exp (√2 * (k : ℝ) * u / L))) := by
    have hpow : Tendsto (fun n ↦ (z n / (1 - z n)) ^ (s n * k))
        atTop (𝓝 (Real.exp (√2 * (u / L)) ^ k)) :=
      ((tendsto_chiOfRho_rhoStar_mul_exp_rpow (u / L)).pow k).congr' (by
        filter_upwards [hr_mem] with n hrn
        dsimp [z, r, s]
        rw [zOfRho_div_one_sub (by linarith [hrn.1]) (by linarith [hrn.2]),
          ← Real.rpow_natCast _ k,
          show u / ((L : ℝ) * ((n + 1 : ℕ) : ℝ)) = (u / L) / ((n + 1 : ℕ) : ℝ) by ring,
          ← Real.rpow_mul (chiOfRho_pos (by
            simpa [r, s, div_div] using hrn)).le])
    refine (hpow.const_mul ((L.choose k : ℝ) ^ 2)).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 2; ring
  have hinner : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) ^ 2 * (1 - z n) ^ (s n * j)) atTop (𝓝 1) := by
    simp_rw [fun n ↦ Finset.sum_range_succ'
      (fun j ↦ (k.choose j : ℝ) ^ 2 * (1 - z n) ^ (s n * j)) k,
      Nat.cast_zero, mul_zero, Real.rpow_zero, Nat.choose_zero_right, Nat.cast_one,
      one_pow, one_mul]
    have hrest : Tendsto (fun n ↦ ∑ j ∈ Finset.range k,
        (k.choose (j + 1) : ℝ) ^ 2 * (1 - z n) ^ (s n * ((j + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have hterm (j : ℕ) (_ : j ∈ Finset.range k) : Tendsto (fun n ↦
          (k.choose (j + 1) : ℝ) ^ 2 * (1 - z n) ^ (s n * ((j + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_add_atTop_nat 1)
        have hpow0 : Tendsto (fun n ↦ (1 - z n) ^ (s n * ((j + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
          refine squeeze_zero' ?_ ?_ h0
          · filter_upwards [hr_mem] with n hrn
            exact Real.rpow_nonneg (sub_pos.mpr (zOfRho_lt_one hrn)).le _
          · filter_upwards [hr_mem, h1mz_le] with n hrn hle
            have h1mz_pos : 0 < 1 - z n := sub_pos.mpr (zOfRho_lt_one hrn)
            have hexp_ge : ((n + 1 : ℕ) : ℝ) ≤ s n * ((j + 1 : ℕ) : ℝ) :=
              le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.succ_pos j)
            calc (1 - z n) ^ (s n * ((j + 1 : ℕ) : ℝ))
                ≤ (1 - z n) ^ ((n + 1 : ℕ) : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge h1mz_pos (hle.trans (by norm_num)) hexp_ge
              _ ≤ (3 / 4 : ℝ) ^ ((n + 1 : ℕ) : ℝ) :=
                  Real.rpow_le_rpow h1mz_pos.le hle (by positivity)
              _ = (3 / 4 : ℝ) ^ (n + 1) := Real.rpow_natCast _ _
        simpa only [mul_zero] using hpow0.const_mul ((k.choose (j + 1) : ℝ) ^ 2)
      exact (tendsto_finsetSum (Finset.range k) hterm).trans_eq (by simp)
    simpa only [zero_add] using hrest.add tendsto_const_nhds
  simpa only [mul_one] using houter.mul hinner

private lemma tendsto_chiralFactor_selfDual_fixedL (L : ℕ) (hL : 1 ≤ L) :
    Tendsto (fun n : ℕ ↦ chiralFactor L ((n + 1 : ℕ) : ℝ) (1 / 2))
      atTop (𝓝 (Nat.centralBinom L : ℝ)) := by
  have h0 := tendsto_chiralFactor_zOfRho_mul_div L hL 0
  simp only [zero_div, Real.exp_zero, mul_one, mul_zero, zOfRho_rhoStar] at h0
  simpa only [sum_range_choose_sq_real'] using h0

private lemma tendsto_chiral1DRescaledMeasure_mgf (L : ℕ) (hL : 1 ≤ L) (u : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ η : ℝ, Real.exp (u * η) ∂
        (chiral1DRescaledMeasure L (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)) : Measure ℝ))
      atTop (𝓝 (∫ η : ℝ, Real.exp (u * η) ∂(nuChiral1D L : Measure ℝ))) := by
  have hcb_pos : (Nat.centralBinom L : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero L)
  have hden := (tendsto_chiralFactor_selfDual_fixedL L hL).inv₀ hcb_pos
  have hnum := tendsto_chiralFactor_zOfRho_mul_div L hL u
  have hrhs : (Nat.centralBinom L : ℝ)⁻¹ * ∑ k ∈ Finset.range (L + 1),
      (L.choose k : ℝ) ^ 2 * Real.exp (√2 * (k : ℝ) * u / L) =
      ∫ η : ℝ, Real.exp (u * η) ∂(nuChiral1D L : Measure ℝ) := by
    rw [integral_nuChiral1D L (by fun_prop)]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 2; ring
  rw [← hrhs]
  have hs_ev : ∀ᶠ n : ℕ in atTop, |u| < (L : ℝ) * ((n + 1 : ℕ) : ℝ) * sStar := by
    have hat := ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
      (Nat.cast_pos.mpr hL)).atTop_mul_const sStar_pos
    exact hat.eventually_gt_atTop |u|
  refine (hden.mul hnum).congr' ?_
  filter_upwards [hs_ev] with n hn
  rw [mul_comm, ← div_eq_mul_inv,
    ← chiral1D_rescaled_mgf_eq L hL (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hn]

private lemma chiral1DRescaledMeasure_support_nonneg (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ}
    (hΔφ : 0 < Δφ) :
    (chiral1DRescaledMeasure L hΔφ.le : Measure ℝ) {η : ℝ | η < 0} = 0 := by
  have hm : MeasurableSet {η : ℝ | η < 0} := measurableSet_lt measurable_id measurable_const
  have hLΔ : 0 < (L : ℝ) * Δφ := mul_pos (Nat.cast_pos.mpr hL) hΔφ
  rw [chiral1DRescaledMeasure_toMeasure,
    Measure.map_apply (continuous_const_mul (((L : ℝ) * Δφ)⁻¹)).measurable hm]
  have hpre : (fun h : ℝ ↦ ((L : ℝ) * Δφ)⁻¹ * h) ⁻¹' {η : ℝ | η < 0} = {h : ℝ | h < 0} := by
    ext h; rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    constructor
    · intro hmem
      rcases mul_neg_iff.mp hmem with ⟨_, hlt⟩ | ⟨hneg, _⟩
      · exact hlt
      · exact absurd (inv_pos.mpr hLΔ) (not_lt.mpr hneg.le)
    · exact fun hlt ↦ mul_neg_of_pos_of_neg (inv_pos.mpr hLΔ) hlt
  rw [hpre, chiral1DMeasure_support_nonneg L hΔφ.le]

private lemma integrable_exp_chiral1DRescaledMeasure (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ}
    (hΔφ : 0 < Δφ) (h1 : 1 < (L : ℝ) * Δφ * sStar) :
    Integrable (fun η : ℝ ↦ Real.exp η) (chiral1DRescaledMeasure L hΔφ.le : Measure ℝ) := by
  have hLΔ : 0 < (L : ℝ) * Δφ := mul_pos (Nat.cast_pos.mpr hL) hΔφ
  set r : ℝ := rhoStar * Real.exp (1 / ((L : ℝ) * Δφ))
  have hr_lt : r < 1 := by
    have hlt : 1 / ((L : ℝ) * Δφ) < sStar := (div_lt_iff₀ hLΔ).mpr (by linarith)
    calc rhoStar * Real.exp (1 / ((L : ℝ) * Δφ)) < rhoStar * Real.exp sStar :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hlt) rhoStar_pos
      _ = 1 := by rw [exp_sStar, mul_inv_cancel₀ rhoStar_ne_zero]
  have hr : r ∈ Set.Ioo 0 1 := ⟨mul_pos rhoStar_pos (Real.exp_pos _), hr_lt⟩
  rw [chiral1DRescaledMeasure_toMeasure, integrable_map_measure
    (by fun_prop : Continuous fun η : ℝ ↦ Real.exp η).aestronglyMeasurable
    (by fun_prop : Continuous fun h : ℝ ↦ ((L : ℝ) * Δφ)⁻¹ * h).measurable.aemeasurable]
  have heq : (fun h : ℝ ↦ Real.exp (((L : ℝ) * Δφ)⁻¹ * h)) = fun h : ℝ ↦ (r / rhoStar) ^ h := by
    ext h; dsimp [r]; rw [mul_div_cancel_left₀ _ rhoStar_ne_zero,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf
  change Integrable (fun h : ℝ ↦ Real.exp (((L : ℝ) * Δφ)⁻¹ * h)) _
  rw [heq]; exact chiral1DMeasure_integrable_radial L hΔφ.le hr

private lemma tendsto_chiral1DRescaledMeasure (L : ℕ) (hL : 1 ≤ L) :
    Tendsto (fun n : ℕ ↦ chiral1DRescaledMeasure L (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 (nuChiral1D L)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := max ‖f‖ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_bd (η : ℝ) : |f η| ≤ M :=
    (Real.norm_eq_abs _ ▸ f.norm_coe_le_norm η).trans (le_max_left _ 1)
  set C₁ : ℝ := (∫ η : ℝ, Real.exp η ∂(nuChiral1D L : Measure ℝ)) + 1
  have hC₁_pos : 0 < C₁ := by
    have h0 : 0 ≤ ∫ η : ℝ, Real.exp η ∂(nuChiral1D L : Measure ℝ) :=
      integral_nonneg fun _ ↦ (Real.exp_pos _).le
    linarith
  have hmgf1_ev : ∀ᶠ n : ℕ in atTop,
      ∫ η : ℝ, Real.exp η ∂(chiral1DRescaledMeasure L
        (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)) : Measure ℝ) ≤ C₁ := by
    have ht : Tendsto (fun n : ℕ ↦ ∫ η : ℝ, Real.exp η ∂(chiral1DRescaledMeasure L
        (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)) : Measure ℝ))
        atTop (𝓝 (∫ η : ℝ, Real.exp (1 * η) ∂(nuChiral1D L : Measure ℝ))) :=
      (tendsto_chiral1DRescaledMeasure_mgf L hL 1).congr fun n ↦ by simp only [one_mul]
    have hlt : (∫ η : ℝ, Real.exp (1 * η) ∂(nuChiral1D L : Measure ℝ)) < C₁ := by
      simp only [one_mul]; exact lt_add_one _
    exact ht.eventually_le_const hlt
  have hint_exp_ev : ∀ᶠ n : ℕ in atTop,
      Integrable (fun η : ℝ ↦ Real.exp η) (chiral1DRescaledMeasure L
        (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)) : Measure ℝ) := by
    have hat := ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
      (Nat.cast_pos.mpr hL)).atTop_mul_const sStar_pos
    filter_upwards [hat.eventually_gt_atTop 1] with n hn
    exact integrable_exp_chiral1DRescaledMeasure L hL (by positivity) hn
  set R : ℝ := max (√2 + 1) (Real.log (6 * M * C₁ / ε) + 1)
  have hR_sqrt : √2 < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR_tail : 2 * M * C₁ * Real.exp (-R) < ε / 3 := by
    have hlog : Real.log (6 * M * C₁ / ε) < R :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hexp : 6 * M * C₁ / ε < Real.exp R :=
      (Real.log_lt_iff_lt_exp (by positivity)).mp hlog
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos R)]
    have hlt := (div_lt_iff₀ hε).mp hexp
    linarith
  let χ : ℝ → ℝ := fun y ↦ max 0 (min 1 (2 * y / Real.exp (-R) - 1))
  let g : ℝ → ℝ := fun y ↦ χ y * f (-Real.log (max y (Real.exp (-R) / 4)))
  have hχ_cont : Continuous χ := by fun_prop
  have hmax_pos (y : ℝ) : max y (Real.exp (-R) / 4) ≠ 0 :=
    (lt_of_lt_of_le (by positivity) (le_max_right y (Real.exp (-R) / 4))).ne'
  have hg_cont : Continuous g := hχ_cont.mul (f.continuous.comp (Continuous.neg
    (Continuous.log (continuous_id.max continuous_const) hmax_pos)))
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg_cont.continuousOn
    (ε / 12) (by positivity)
  have hχ_bd (y : ℝ) : χ y ∈ Set.Icc 0 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ_eq {y : ℝ} (hy : Real.exp (-R) ≤ y) : χ y = 1 := by
    have h1 : 1 ≤ 2 * y / Real.exp (-R) - 1 := by
      have : 1 ≤ y / Real.exp (-R) := (one_le_div (Real.exp_pos (-R))).mpr hy
      rw [mul_div_assoc]; linarith
    simp [χ, min_eq_left h1]
  have hg_eq {η : ℝ} (hη : η ≤ R) : g (Real.exp (-η)) = f η := by
    have hexp_ge : Real.exp (-R) ≤ Real.exp (-η) := Real.exp_le_exp.mpr (by linarith)
    have hmax_eq : max (Real.exp (-η)) (Real.exp (-R) / 4) = Real.exp (-η) :=
      max_eq_left (by linarith [Real.exp_pos (-R)])
    dsimp [g]
    rw [hχ_eq hexp_ge, one_mul, hmax_eq, Real.log_exp, neg_neg]
  have hg_bd (y : ℝ) : |g y| ≤ M := by
    dsimp [g]; rw [abs_mul, abs_of_nonneg (hχ_bd y).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_bd y).2).trans (hf_bd _)
  have hp_int (μ : ProbabilityMeasure ℝ) (hμ_nn : (μ : Measure ℝ) {η : ℝ | η < 0} = 0) :
      (∫ η : ℝ, p.eval (Real.exp (-η)) ∂(μ : Measure ℝ)) =
      ∑ k ∈ p.support, p.coeff k * ∫ η : ℝ, Real.exp (-(k : ℝ) * η) ∂(μ : Measure ℝ) := by
    have hint_k (k : ℕ) : Integrable (fun η : ℝ ↦ Real.exp (-(k : ℝ) * η)) (μ : Measure ℝ) := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
      filter_upwards [mem_ae_iff.mpr (by rwa [show {η : ℝ | 0 ≤ η}ᶜ = {η : ℝ | η < 0} by
        ext η; simp] : (μ : Measure ℝ) {η : ℝ | 0 ≤ η}ᶜ = 0)] with η hη
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) hη
    have heval : (fun η : ℝ ↦ p.eval (Real.exp (-η))) =
        fun η : ℝ ↦ ∑ k ∈ p.support, p.coeff k * Real.exp (-(k : ℝ) * η) := by
      ext η; rw [Polynomial.eval_eq_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only; rw [← Real.exp_nat_mul]; congr 2; ring
    rw [heval, MeasureTheory.integral_finsetSum _ fun k _ ↦ (hint_k k).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have hsupp_ν1 : (nuChiral1D L : Measure ℝ) {η : ℝ | η < 0} = 0 := by
    have hsub : {η : ℝ | η < 0} ⊆ (Set.Icc 0 (√2))ᶜ := fun η hη hcc ↦ not_le.mpr hη hcc.1
    exact measure_mono_null hsub (nuChiral1D_support_subset L)
  have hp_tend : Tendsto (fun n : ℕ ↦ ∫ η : ℝ, p.eval (Real.exp (-η)) ∂
      (chiral1DRescaledMeasure L (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)) : Measure ℝ))
      atTop (𝓝 (∫ η : ℝ, p.eval (Real.exp (-η)) ∂(nuChiral1D L : Measure ℝ))) := by
    have hsum := tendsto_finsetSum p.support fun k _ ↦
      (tendsto_chiral1DRescaledMeasure_mgf L hL (-(k : ℝ))).const_mul (p.coeff k)
    rw [← hp_int (nuChiral1D L) hsupp_ν1] at hsum
    exact hsum.congr fun n ↦ (hp_int _ (chiral1DRescaledMeasure_support_nonneg L hL
      (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)))).symm
  have happrox (μ : ProbabilityMeasure ℝ) (hμ_nn : (μ : Measure ℝ) {η : ℝ | η < 0} = 0) :
      |(∫ η : ℝ, f η ∂(μ : Measure ℝ)) - ∫ η : ℝ, p.eval (Real.exp (-η)) ∂(μ : Measure ℝ)| ≤
        ε / 12 + 2 * M * (μ : Measure ℝ).real {η : ℝ | R < η} := by
    set S : Set ℝ := {η : ℝ | R < η}
    have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_id
    have hf_int : Integrable f (μ : Measure ℝ) := f.integrable (μ := (μ : Measure ℝ))
    have hcompl : (μ : Measure ℝ) {η : ℝ | 0 ≤ η}ᶜ = 0 := by
      rwa [show {η : ℝ | 0 ≤ η}ᶜ = {η : ℝ | η < 0} by ext η; simp]
    have hp_int' : Integrable (fun η : ℝ ↦ p.eval (Real.exp (-η))) (μ : Measure ℝ) := by
      refine (integrable_const (M + ε / 12)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
        ?_
      filter_upwards [mem_ae_iff.mpr hcompl] with η hη
      have h1 := abs_le.mp (hp (Real.exp (-η))
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩).le
      have h2 := abs_le.mp (hg_bd (Real.exp (-η)))
      rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hint_S : Integrable (fun η : ℝ ↦ (2 * M) * S.indicator (1 : ℝ → ℝ) η) (μ : Measure ℝ) :=
      ((integrable_const (1 : ℝ) : Integrable (1 : ℝ → ℝ) _).indicator hS).const_mul (2 * M)
    have hint_ind : Integrable (fun η : ℝ ↦ ε / 12 + (2 * M) * S.indicator 1 η) (μ : Measure ℝ) :=
      (integrable_const _).add hint_S
    have hpt : ∀ᵐ η ∂(μ : Measure ℝ),
        |f η - p.eval (Real.exp (-η))| ≤ ε / 12 + (2 * M) * S.indicator 1 η := by
      filter_upwards [mem_ae_iff.mpr hcompl] with η hη
      have hpg := (hp (Real.exp (-η))
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩).le
      by_cases hSη : η ∈ S
      · rw [indicator_of_mem hSη, Pi.one_apply, mul_one]
        have hfg : |f η - g (Real.exp (-η))| ≤ 2 * M :=
          (abs_sub _ _).trans (by linarith [hf_bd η, hg_bd (Real.exp (-η))])
        linarith [abs_sub_le (f η) (g (Real.exp (-η))) (p.eval (Real.exp (-η))),
          abs_sub_comm (p.eval (Real.exp (-η))) (g (Real.exp (-η)))]
      · rw [indicator_of_notMem hSη, mul_zero, add_zero, ← hg_eq (not_lt.mp hSη), abs_sub_comm]
        exact hpg
    have habs : |(∫ η, f η ∂(μ : Measure ℝ)) - ∫ η, p.eval (Real.exp (-η)) ∂(μ : Measure ℝ)| ≤
        ∫ η, |f η - p.eval (Real.exp (-η))| ∂(μ : Measure ℝ) := by
      rw [← integral_sub hf_int hp_int']; exact abs_integral_le_integral_abs
    refine (habs.trans (integral_mono_ae (hf_int.sub hp_int').abs hint_ind hpt)).trans_eq ?_
    rw [integral_add (integrable_const _) hint_S,
      integral_const, integral_const_mul, integral_indicator_one hS]
    simp [Measure.real_def, mul_assoc]
  have hν_tail : (nuChiral1D L : Measure ℝ).real {η : ℝ | R < η} = 0 := by
    have hsub : {η : ℝ | R < η} ⊆ (Set.Icc 0 (√2))ᶜ :=
      fun η hη hcc ↦ not_le.mpr (hR_sqrt.trans hη) hcc.2
    simp [Measure.real_def, measure_mono_null hsub (nuChiral1D_support_subset L)]
  have hν_err : |(∫ η : ℝ, f η ∂(nuChiral1D L : Measure ℝ)) -
      ∫ η : ℝ, p.eval (Real.exp (-η)) ∂(nuChiral1D L : Measure ℝ)| ≤ ε / 12 := by
    simpa [hν_tail] using happrox (nuChiral1D L) hsupp_ν1
  have h1_ev := hp_tend.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3))
  obtain ⟨N, hN⟩ := (hmgf1_ev.and (h1_ev.and hint_exp_ev)).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hmgf_n, hp_n, hint_exp_n⟩ := hN n hn
  rw [Real.dist_eq] at hp_n
  set μn : ProbabilityMeasure ℝ :=
    chiral1DRescaledMeasure L (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ))
  have hmarkov : (μn : Measure ℝ).real {η : ℝ | R < η} ≤ C₁ * Real.exp (-R) := by
    set S : Set ℝ := {η : ℝ | R < η}
    have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_id
    have h1 : Real.exp R * (μn : Measure ℝ).real S ≤ ∫ η in S, Real.exp η ∂(μn : Measure ℝ) := by
      rw [← show (∫ _ in S, Real.exp R ∂(μn : Measure ℝ)) = Real.exp R * (μn : Measure ℝ).real S
        by simp [Measure.real_def, mul_comm]]
      exact setIntegral_mono_on (integrable_const _).integrableOn hint_exp_n.integrableOn hS
        fun η hη ↦ Real.exp_le_exp.mpr hη.out.le
    have h2 : ∫ η in S, Real.exp η ∂(μn : Measure ℝ) ≤ ∫ η, Real.exp η ∂(μn : Measure ℝ) :=
      setIntegral_le_integral hint_exp_n (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    have h3 : Real.exp R * (μn : Measure ℝ).real S ≤ C₁ := (h1.trans h2).trans hmgf_n
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos R)]; linarith
  have hμ_err : |(∫ η : ℝ, f η ∂(μn : Measure ℝ)) -
      ∫ η : ℝ, p.eval (Real.exp (-η)) ∂(μn : Measure ℝ)| ≤ ε / 12 + ε / 3 := by
    have ha := happrox μn (chiral1DRescaledMeasure_support_nonneg L hL (by positivity))
    have hb := mul_le_mul_of_nonneg_left hmarkov (by positivity : 0 ≤ 2 * M)
    linarith
  rw [Real.dist_eq]
  have h1 := abs_sub_le (∫ η, f η ∂(μn : Measure ℝ))
    (∫ η, p.eval (Real.exp (-η)) ∂(μn : Measure ℝ)) (∫ η, f η ∂(nuChiral1D L : Measure ℝ))
  have h2 := abs_sub_le (∫ η, p.eval (Real.exp (-η)) ∂(μn : Measure ℝ))
    (∫ η, p.eval (Real.exp (-η)) ∂(nuChiral1D L : Measure ℝ))
    (∫ η, f η ∂(nuChiral1D L : Measure ℝ))
  rw [abs_sub_comm (∫ η, p.eval (Real.exp (-η)) ∂(nuChiral1D L : Measure ℝ))] at h2
  linarith

private lemma charFun_map_vec2_prod (μ : ProbabilityMeasure ℝ) (u : R2) :
    MeasureTheory.charFun
        (((μ : Measure ℝ).prod (μ : Measure ℝ)).map (fun p : ℝ × ℝ ↦ vec2 p.1 p.2)) u =
      MeasureTheory.charFun (μ : Measure ℝ) (u 0) *
        MeasureTheory.charFun (μ : Measure ℝ) (u 1) := by
  have hm_vec : Measurable (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) :=
    (Continuous.vec2_mk continuous_fst continuous_snd).measurable
  have hcont : Continuous (fun η : R2 ↦ exp ((⟪η, u⟫_ℝ : ℂ) * I)) := by fun_prop
  rw [MeasureTheory.charFun_apply, MeasureTheory.charFun_apply, MeasureTheory.charFun_apply,
    integral_map hm_vec.aemeasurable hcont.aestronglyMeasurable]
  have heq : (fun p : ℝ × ℝ ↦ exp ((⟪vec2 p.1 p.2, u⟫_ℝ : ℂ) * I)) =
      fun p : ℝ × ℝ ↦ exp ((⟪p.1, u 0⟫_ℝ : ℂ) * I) * exp ((⟪p.2, u 1⟫_ℝ : ℂ) * I) := by
    ext ⟨a, b⟩
    rw [r2_inner_eq, vec2_zero, vec2_one, RCLike.inner_apply, RCLike.inner_apply,
      conj_trivial, conj_trivial, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [heq, MeasureTheory.integral_prod_mul (fun a : ℝ ↦ exp ((⟪a, u 0⟫_ℝ : ℂ) * I))
    (fun b : ℝ ↦ exp ((⟪b, u 1⟫_ℝ : ℂ) * I))]

/-- Weak convergence of the fixed-$L$ rescaled chiral product OPE measures to
$\nu_{\mathcal{H}}^{(L)}$ as $\Delta_\phi \to \infty$ (`main.tex:1481`). -/
theorem chiralFixedL_rescaledMeasure_tendsto (L : ℕ) (hL : 1 ≤ L) :
    Tendsto (fun n ↦ ((chiralFixedLHeavying L hL).corr n).rescaledMeasure)
      atTop (𝓝 (nuChiralFixedL L)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]; intro u
  have h1D := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp
    (tendsto_chiral1DRescaledMeasure L hL)
  have hprod := (h1D (u 0)).mul (h1D (u 1))
  refine (hprod.congr' (Eventually.of_forall fun n ↦ ?_)).trans_eq ?_
  · rw [chiralFixedLHeavying_corr]
    change MeasureTheory.charFun
        ((chiral1DRescaledMeasure L (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)) : Measure ℝ)) (u 0) *
      MeasureTheory.charFun
        ((chiral1DRescaledMeasure L (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)) : Measure ℝ)) (u 1) =
      MeasureTheory.charFun
        ((chiralProductCrossingCorrelator L hL (Δφ := ((n + 1 : ℕ) : ℝ))
          (by positivity)).rescaledMeasure : Measure R2) u
    rw [chiralProductCrossingCorrelator_rescaledMeasure_eq_map_prod, charFun_map_vec2_prod]
  · rw [nuChiralFixedL_eq_map_prod, charFun_map_vec2_prod]

/-- Pointwise characteristic-function convergence at fixed $L \ge 1$ as $\Delta_\phi \to \infty$. -/
theorem chiralFixedL_charFun_tendsto (L : ℕ) (hL : 1 ≤ L) (t : R2) :
    Tendsto (fun n ↦ ((chiralFixedLHeavying L hL).corr n).charFunRescaled t)
      atTop (𝓝 (charFunClassical (nuChiralFixedL L) t)) :=
  tendsto_charFunRescaled_of_tendsto_rescaledMeasure (chiralFixedL_rescaledMeasure_tendsto L hL) t

/-- Exact coherent-state rate function $\tilde{\lambda}_{\nu_{\mathcal{H}}^{(L)}}(\boldsymbol{x}) =
\max(0, x_0) + \max(0, x_1)$ for every $L \ge 1$ (`main.tex:1485`). -/
theorem chiralFixedL_coherentStateRateFn (L : ℕ) (hL : 1 ≤ L) (x : R2) :
    coherentStateRateFn (nuChiralFixedL L) x = max 0 (x 0) + max 0 (x 1) := by
  rw [(isClassicalMeasure_nuChiralFixedL L hL).coherentStateRateFn_eq_supportFunction,
    ProbabilityTheory.supportFunction_apply]
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have h00_supp : vec2 0 0 ∈ (nuChiralFixedL L : Measure R2).support := by
    simpa using chiralFixedL_mem_support (⟨0, Nat.succ_pos L⟩ : Fin (L + 1)) ⟨0, Nat.succ_pos L⟩
  have h10_supp : vec2 (√2) 0 ∈ (nuChiralFixedL L : Measure R2).support := by
    simpa [mul_div_cancel_right₀ _ hLpos.ne'] using
      chiralFixedL_mem_support (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) ⟨0, Nat.succ_pos L⟩
  have h01_supp : vec2 0 (√2) ∈ (nuChiralFixedL L : Measure R2).support := by
    simpa [mul_div_cancel_right₀ _ hLpos.ne'] using
      chiralFixedL_mem_support (⟨0, Nat.succ_pos L⟩ : Fin (L + 1)) ⟨L, Nat.lt_succ_self L⟩
  have h11_supp : vec2 (√2) (√2) ∈ (nuChiralFixedL L : Measure R2).support := by
    simpa [mul_div_cancel_right₀ _ hLpos.ne'] using
      chiralFixedL_mem_support (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) ⟨L, Nat.lt_succ_self L⟩
  have hsub : (nuChiralFixedL L : Measure R2).support ⊆ ClassicalSquare :=
    (isClassicalMeasure_nuChiralFixedL L hL).support_subset_classicalSquare
  have hle : ∀ b ∈ (fun η : R2 ↦ ⟪(√2)⁻¹ • x, η⟫_ℝ) '' (nuChiralFixedL L : Measure R2).support,
      b ≤ max 0 (x 0) + max 0 (x 1) := by
    rintro _ ⟨η, hη, rfl⟩
    have hsq := mem_classicalSquare_iff.mp (hsub hη)
    dsimp only; rw [inner_smul_left, r2_inner_eq, conj_trivial]
    have hu0 : η 0 / √2 ∈ Set.Icc 0 1 := ⟨div_nonneg hsq.1.1 (Real.sqrt_nonneg 2),
      (div_le_one (Real.sqrt_pos.mpr two_pos)).mpr hsq.1.2⟩
    have hu1 : η 1 / √2 ∈ Set.Icc 0 1 := ⟨div_nonneg hsq.2.1 (Real.sqrt_nonneg 2),
      (div_le_one (Real.sqrt_pos.mpr two_pos)).mpr hsq.2.2⟩
    have hterm (t u : ℝ) (hu : u ∈ Set.Icc 0 1) : u * t ≤ max 0 t := by
      rcases le_total 0 t with ht | ht
      · exact (mul_le_of_le_one_left ht hu.2).trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos hu.1 ht).trans (le_max_left _ _)
    rw [show (√2)⁻¹ * (x 0 * η 0 + x 1 * η 1) = (η 0 / √2) * x 0 + (η 1 / √2) * x 1 by ring]
    exact add_le_add (hterm (x 0) (η 0 / √2) hu0) (hterm (x 1) (η 1 / √2) hu1)
  have hbdd : BddAbove ((fun η : R2 ↦ ⟪(√2)⁻¹ • x, η⟫_ℝ) ''
      (nuChiralFixedL L : Measure R2).support) := ⟨max 0 (x 0) + max 0 (x 1), hle⟩
  have h2ne : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  refine le_antisymm (csSup_le ⟨_, vec2 0 0, h00_supp, rfl⟩ hle) ?_
  rcases le_total 0 (x 0) with hx0 | hx0 <;> rcases le_total 0 (x 1) with hx1 | hx1
  · rw [max_eq_right hx0, max_eq_right hx1]
    exact le_csSup hbdd ⟨vec2 (√2) (√2), h11_supp, by
      simp [inner_smul_left, r2_inner_eq]; field_simp [h2ne]⟩
  · rw [max_eq_right hx0, max_eq_left hx1, add_zero]
    exact le_csSup hbdd ⟨vec2 (√2) 0, h10_supp, by
      simp [inner_smul_left, r2_inner_eq]; field_simp [h2ne]⟩
  · rw [max_eq_left hx0, max_eq_right hx1, zero_add]
    exact le_csSup hbdd ⟨vec2 0 (√2), h01_supp, by
      simp [inner_smul_left, r2_inner_eq]; field_simp [h2ne]⟩
  · rw [max_eq_left hx0, max_eq_left hx1, add_zero]
    exact le_csSup hbdd ⟨vec2 0 0, h00_supp, by simp⟩

theorem chiralFixedL_coherentStateRateFn_eq_twistGapUpperRate (L : ℕ) (hL : 1 ≤ L) (x : R2) :
    coherentStateRateFn (nuChiralFixedL L) x = twistGapUpperRate 0 x := by
  rw [chiralFixedL_coherentStateRateFn L hL x, twistGapUpperRate_def]
  simp only [zero_div, sub_zero, one_mul, zero_mul, add_zero, zero_add]
  refine le_antisymm ?_ ?_
  · rcases le_total 0 (x 0) with h0 | h0 <;> rcases le_total 0 (x 1) with h1 | h1
    · rw [max_eq_right h0, max_eq_right h1]
      exact le_max_of_le_left (le_max_right _ _)
    · rw [max_eq_right h0, max_eq_left h1, add_zero]
      exact le_max_of_le_right (le_max_left _ _)
    · rw [max_eq_left h0, max_eq_right h1, zero_add]
      exact le_max_of_le_right (le_max_right _ _)
    · rw [max_eq_left h0, max_eq_left h1, add_zero]
      exact le_max_of_le_left (le_max_left _ _)
  · exact max_le
      (max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
        (add_le_add (le_max_right _ _) (le_max_right _ _)))
      (max_le (by linarith [le_max_right 0 (x 0), le_max_left 0 (x 1)])
        (by linarith [le_max_left 0 (x 0), le_max_right 0 (x 1)]))

end Papers.arxiv_2603_28853
