module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2610.04069/README.md.
-/

public import PaperLib.Probability.MarkovChain.DoeblinCLT
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Papers.arxiv_2610_04069.BirthDeath.ParameterEstimator
public import Papers.arxiv_2610_04069.ParametricKernel.VarianceDegeneracy

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Birth-and-Death Process: Parameter Estimator Moment Bounds

Formalizes the unconditional range, prefix `comap`-measurability, `L³` integrability, `L²`/`L⁴`
martingale difference moment bounds, Poisson-equation jump-count concentration bounds, and the
`O(r^{-3/2})` third-moment and `r⁻¹ Σ + o(r⁻¹)` covariance asymptotics for the birth-and-death
jump-proportion estimator `bdThetaHat` in `arXiv:2610.04069v1`:

* `bdThetaHat_nonneg`, `bdThetaHat_le_one`, `measurable_comap_bdThetaHat`, `memLp_bdThetaHat_sub`:
  unconditional `[0, 1]` bounds, finite-prefix measurability, and `MemLp 3` under `IsMarkovScheme`.
* `integral_mul_eq_zero_of_stronglyMeasurable_condExp_zero`,
  `integral_sum_sq_eq_sum_of_condExp_eq_zero`, `integral_sum_pow_four_le_of_condExp_eq_zero`:
  `L²` orthogonality and `L⁴` moment bound `≤ 11 B⁴ m²` for bounded martingale differences.
* `bdParamFiltration` and consecutive-pair chain moment bounds for the martingale score sum `M_r`
  and jump-count sum `N_r` (via the Doeblin Poisson solution of `bdPairKernel`).
* `bdThetaHat_L3_isBigO`, `tendsto_mul_integral_bdThetaHat_sub_sq`, `bdThetaHat_cov_sub_isLittleO`:
  final `O(r^{-3/2})` third-moment bound and `r⁻¹ Σ + o(r⁻¹)` covariance rate.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_04069

/-! ### 1. Unconditional Estimator Range, `comap`-Measurability, and `MemLp 3` -/

section EstimatorProperties

theorem bdThetaHat_nonneg (L : ℕ) {Ω : Type*} (X : ℕ → Ω → Fin (L + 1)) (r : ℕ) (ω : Ω) :
    0 ≤ bdThetaHat L X r ω := by
  rw [bdThetaHat_def]; positivity

theorem bdThetaHat_le_one (L : ℕ) {Ω : Type*} (X : ℕ → Ω → Fin (L + 1)) (r : ℕ) (ω : Ω) :
    bdThetaHat L X r ω ≤ 1 := by
  have hle : bdUpJumpCount L X r ω ≤ bdJumpCount L X r ω := by
    rw [bdUpJumpCount_def, bdJumpCount_def]
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.1, hi.2.2.1, fun h ↦ by have := congrArg Fin.val h; omega⟩
  rw [bdThetaHat_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr hle) (Nat.cast_nonneg _)

private def bdThetaHatFactor (L r : ℕ) (w : Fin r → Fin (L + 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  let Xw : ℕ → Unit → Fin (L + 1) := fun i _ ↦
    if hi : 1 ≤ i ∧ i ≤ r then w ⟨i - 1, by omega⟩ else 0
  EuclideanSpace.single (0 : Fin 1) (bdThetaHat L Xw r ())

private lemma bdThetaHat_eq_factor (L : ℕ) {Ω : Type*} (X : ℕ → Ω → Fin (L + 1)) (r : ℕ)
    (ω : Ω) :
    EuclideanSpace.single (0 : Fin 1) (bdThetaHat L X r ω) =
      bdThetaHatFactor L r (fun j : Fin r ↦ X (j.1 + 1) ω) := by
  dsimp only [bdThetaHatFactor]
  congr 1; simp only [bdThetaHat_def, bdUpJumpCount_def, bdJumpCount_def]
  congr 1 <;> exact congrArg Nat.cast (congrArg Finset.card (Finset.filter_congr fun i hi ↦ by
    have hi' := Finset.mem_Ico.mp hi
    simp [hi'.1, hi'.2.le, show 1 ≤ i + 1 ∧ i + 1 ≤ r by omega, Nat.sub_add_cancel hi'.1]))

theorem measurable_comap_bdThetaHat (L : ℕ) {Ω : Type*} (X : ℕ → Ω → Fin (L + 1)) (r : ℕ) :
    Measurable[MeasurableSpace.comap (fun ω (i : Fin r) ↦ X (i.1 + 1) ω) inferInstance]
      (fun ω ↦ EuclideanSpace.single (0 : Fin 1) (bdThetaHat L X r ω)) := by
  rw [show (fun ω ↦ EuclideanSpace.single (0 : Fin 1) (bdThetaHat L X r ω)) =
      bdThetaHatFactor L r ∘ fun ω (j : Fin r) ↦ X (j.1 + 1) ω from
    funext (bdThetaHat_eq_factor L X r)]
  exact (measurable_of_countable (bdThetaHatFactor L r)).comp (comap_measurable _)

private lemma norm_euclideanSpace_single_sub (a b : ℝ) :
    ‖EuclideanSpace.single (0 : Fin 1) a - EuclideanSpace.single (0 : Fin 1) b‖ = |a - b| := by
  have h0 (x : ℝ) : EuclideanSpace.single (0 : Fin 1) x 0 = x := by simp
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, PiLp.sub_apply, h0, h0, Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_sq_eq_abs (a - b)

theorem memLp_bdThetaHat_sub {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → Fin (L + 1)} {Q : Measure Ω}
    [IsMarkovKernel (bdKernel L θ ε)] (hX : IsMarkovScheme X (bdPi L θ) (bdKernel L θ ε) Q)
    (r : ℕ) :
    MemLp (fun ω ↦ EuclideanSpace.single (0 : Fin 1) (bdThetaHat L X r ω) -
      EuclideanSpace.single (0 : Fin 1) θ) 3 Q := by
  have := isProbabilityMeasure_bdPi hL hθ0 hθ1
  have := hX.isProbabilityMeasure
  have hpref : AEMeasurable (fun ω (j : Fin r) ↦ X (j.1 + 1) ω) Q :=
    aemeasurable_pi_iff.mpr fun j ↦ (hX.hasLaw_succ j.1).aemeasurable
  have hae : AEStronglyMeasurable (fun ω ↦ EuclideanSpace.single (0 : Fin 1) (bdThetaHat L X r ω) -
      EuclideanSpace.single (0 : Fin 1) θ) Q := by
    have hm : AEStronglyMeasurable
        (fun ω ↦ bdThetaHatFactor L r (fun j : Fin r ↦ X (j.1 + 1) ω) -
          EuclideanSpace.single (0 : Fin 1) θ) Q :=
      (((measurable_of_countable (bdThetaHatFactor L r)).sub measurable_const).comp_aemeasurable
        hpref).aestronglyMeasurable
    refine hm.congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [bdThetaHat_eq_factor]
  refine MemLp.of_bound hae 1 (.of_forall fun ω ↦ ?_)
  rw [norm_euclideanSpace_single_sub, abs_le]
  exact ⟨by linarith [bdThetaHat_nonneg L X r ω], by linarith [bdThetaHat_le_one L X r ω]⟩

end EstimatorProperties

/-! ### 2. General Bounded Martingale Difference `L²` and `L⁴` Moment Bounds -/

section MartingaleMoments

private lemma abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    |∫ x, a x * b x ∂μ| ≤ Real.sqrt (∫ x, a x ^ 2 ∂μ) * Real.sqrt (∫ x, b x ^ 2 ∂μ) := by
  have ha2 : Integrable (fun x ↦ a x ^ 2) μ :=
    (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mp ha
  have hb2 : Integrable (fun x ↦ b x ^ 2) μ :=
    (memLp_two_iff_integrable_sq hb.aestronglyMeasurable).mp hb
  have hab : Integrable (fun x ↦ a x * b x) μ := ha.integrable_mul hb
  set A := ∫ x, a x ^ 2 ∂μ
  set B := ∫ x, b x ^ 2 ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hA : A = 0
  · have hae : (fun x ↦ a x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) ha2).mp hA
    have hz : (fun x ↦ a x * b x) =ᵐ[μ] (fun _ ↦ (0 : ℝ)) :=
      hae.mono fun x hx ↦ by simp [sq_eq_zero_iff.mp hx]
    rw [integral_congr_ae hz, integral_zero, abs_zero, hA, Real.sqrt_zero, zero_mul]
  · by_cases hB : B = 0
    · have hae : (fun x ↦ b x ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hb2).mp hB
      have hz : (fun x ↦ a x * b x) =ᵐ[μ] (fun _ ↦ (0 : ℝ)) :=
        hae.mono fun x hx ↦ by simp [sq_eq_zero_iff.mp hx]
      rw [integral_congr_ae hz, integral_zero, abs_zero, hB, Real.sqrt_zero, mul_zero]
    · set sA := Real.sqrt A
      set sB := Real.sqrt B
      have hsA : 0 < sA := Real.sqrt_pos.mpr (lt_of_le_of_ne hA0 (Ne.symm hA))
      have hsB : 0 < sB := Real.sqrt_pos.mpr (lt_of_le_of_ne hB0 (Ne.symm hB))
      have hadd : Integrable (fun x ↦ sB ^ 2 * a x ^ 2 + sA ^ 2 * b x ^ 2) μ :=
        (ha2.const_mul (sB ^ 2)).add (hb2.const_mul (sA ^ 2))
      have hmono := integral_mono (hab.abs.const_mul (2 * (sA * sB))) hadd fun x ↦ by
        have hsq : 0 ≤ (sB * |a x| - sA * |b x|) ^ 2 := sq_nonneg _
        dsimp only
        rw [abs_mul]
        have h1 : sB ^ 2 * a x ^ 2 = (sB * |a x|) ^ 2 := by rw [mul_pow, sq_abs]
        have h2 : sA ^ 2 * b x ^ 2 = (sA * |b x|) ^ 2 := by rw [mul_pow, sq_abs]
        nlinarith
      rw [integral_const_mul, integral_add (ha2.const_mul _) (hb2.const_mul _),
        integral_const_mul, integral_const_mul, Real.sq_sqrt hB0, Real.sq_sqrt hA0] at hmono
      have hmul_le : 2 * (sA * sB) * ∫ x, |a x * b x| ∂μ ≤ 2 * (sA * sB) * (sA * sB) := by
        calc 2 * (sA * sB) * ∫ x, |a x * b x| ∂μ
            ≤ B * A + A * B := hmono
          _ = 2 * (sA * sB) * (sA * sB) := by
              rw [show 2 * (sA * sB) * (sA * sB) = 2 * (sA ^ 2 * sB ^ 2) by ring,
                Real.sq_sqrt hA0, Real.sq_sqrt hB0]; ring
      exact abs_integral_le_integral_abs.trans (le_of_mul_le_mul_left hmul_le (by positivity))

theorem integral_mul_eq_zero_of_stronglyMeasurable_condExp_zero
    {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'} [IsProbabilityMeasure Q']
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω'›} {d : ℕ → Ω' → ℝ}
    (hsm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k)) {B : ℝ} (hbdd : ∀ k ω, |d k ω| ≤ B)
    (hmart : ∀ k, Q'[d k | ℱ k] =ᵐ[Q'] 0) {k : ℕ} {u : Ω' → ℝ}
    (hu : StronglyMeasurable[ℱ k] u) {M : ℝ} (hu_bdd : ∀ ω, |u ω| ≤ M) :
    ∫ ω, u ω * d k ω ∂Q' = 0 := by
  have hd_int : Integrable (d k) Q' :=
    Integrable.of_bound ((hsm k).mono (ℱ.le (k + 1))).aestronglyMeasurable B
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hbdd k ω)
  have hpull := condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℝ) (ℱ.le k) hu hd_int M
    (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hu_bdd ω)
  simp only [ContinuousLinearMap.mul_apply'] at hpull
  rw [← integral_condExp (ℱ.le k)]
  have h0 : Q'[fun ω ↦ u ω * d k ω | ℱ k] =ᵐ[Q'] fun _ ↦ (0 : ℝ) :=
    hpull.trans ((hmart k).mono fun ω hω ↦ by simp [hω])
  rw [integral_congr_ae h0, integral_zero]

private lemma stronglyMeasurable_sum_range {Ω' : Type*} [MeasurableSpace Ω']
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω'›} {d : ℕ → Ω' → ℝ}
    (hsm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k)) (m : ℕ) :
    StronglyMeasurable[ℱ m] (fun ω ↦ ∑ k ∈ Finset.range m, d k ω) := by
  have heq : (fun ω ↦ ∑ k ∈ Finset.range m, d k ω) = ∑ k ∈ Finset.range m, d k := by
    ext ω; simp
  rw [heq]
  exact Finset.stronglyMeasurable_sum _ fun k hk ↦
    (hsm k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))

private lemma abs_sum_range_le {Ω' : Type*} {d : ℕ → Ω' → ℝ} {B : ℝ}
    (hbdd : ∀ k ω, |d k ω| ≤ B) (m : ℕ) (ω : Ω') :
    |∑ k ∈ Finset.range m, d k ω| ≤ (m : ℝ) * B := by
  calc |∑ k ∈ Finset.range m, d k ω|
      ≤ ∑ k ∈ Finset.range m, |d k ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range m, B := Finset.sum_le_sum fun k _ ↦ hbdd k ω
    _ = (m : ℝ) * B := by simp

private lemma integrable_of_stronglyMeasurable_bound {Ω' : Type*} [MeasurableSpace Ω']
    {Q' : Measure Ω'} [IsProbabilityMeasure Q'] {f : Ω' → ℝ} (hf : StronglyMeasurable f)
    (C : ℝ) (hf_bdd : ∀ ω, |f ω| ≤ C) : Integrable f Q' :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hf_bdd ω)

theorem integral_sum_sq_eq_sum_of_condExp_eq_zero
    {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'} [IsProbabilityMeasure Q']
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω'›} {d : ℕ → Ω' → ℝ}
    (hsm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k)) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ k ω, |d k ω| ≤ B) (hmart : ∀ k, Q'[d k | ℱ k] =ᵐ[Q'] 0) (m : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range m, d k ω) ^ 2 ∂Q' =
      ∑ k ∈ Finset.range m, ∫ ω, d k ω ^ 2 ∂Q' := by
  induction m with
  | zero => simp
  | succ k ih =>
    let T : Ω' → ℝ := fun ω ↦ ∑ j ∈ Finset.range k, d j ω
    have hT_sm : StronglyMeasurable[ℱ k] T := stronglyMeasurable_sum_range hsm k
    have hT_sm' : StronglyMeasurable T := hT_sm.mono (ℱ.le k)
    have hd_sm : StronglyMeasurable (d k) := (hsm k).mono (ℱ.le (k + 1))
    have hT_bdd (ω : Ω') : |T ω| ≤ (k : ℝ) * B := abs_sum_range_le hbdd k ω
    have hT2_int : Integrable (fun ω ↦ T ω ^ 2) Q' :=
      integrable_of_stronglyMeasurable_bound (hT_sm'.pow 2) (((k : ℝ) * B) ^ 2) fun ω ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hT_bdd ω) 2
    have hcross_int : Integrable (fun ω ↦ 2 * (T ω * d k ω)) Q' :=
      integrable_of_stronglyMeasurable_bound ((hT_sm'.mul hd_sm).const_mul 2)
        (2 * ((k : ℝ) * B * B)) fun ω ↦ by
          rw [abs_mul, abs_of_nonneg zero_le_two, abs_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hT_bdd ω) (hbdd k ω) (abs_nonneg _)
            (mul_nonneg (Nat.cast_nonneg k) hB)) zero_le_two
    have hd2_int : Integrable (fun ω ↦ d k ω ^ 2) Q' :=
      integrable_of_stronglyMeasurable_bound (hd_sm.pow 2) (B ^ 2) fun ω ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd k ω) 2
    have hcross0 : ∫ ω, T ω * d k ω ∂Q' = 0 :=
      integral_mul_eq_zero_of_stronglyMeasurable_condExp_zero hsm hbdd hmart hT_sm hT_bdd
    simp_rw [Finset.sum_range_succ]
    change ∫ ω, (T ω + d k ω) ^ 2 ∂Q' =
      (∑ j ∈ Finset.range k, ∫ ω, d j ω ^ 2 ∂Q') + ∫ ω, d k ω ^ 2 ∂Q'
    have hsplit : (fun ω ↦ (T ω + d k ω) ^ 2) =
        fun ω ↦ (T ω ^ 2 + 2 * (T ω * d k ω)) + d k ω ^ 2 := by
      ext ω; ring
    have hadd1 : Integrable (fun ω ↦ T ω ^ 2 + 2 * (T ω * d k ω)) Q' := hT2_int.add hcross_int
    rw [hsplit, integral_add hadd1 hd2_int, integral_add hT2_int hcross_int,
      integral_const_mul, hcross0, mul_zero, add_zero, ih]

theorem integral_sum_sq_le_of_condExp_eq_zero
    {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'} [IsProbabilityMeasure Q']
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω'›} {d : ℕ → Ω' → ℝ}
    (hsm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k)) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ k ω, |d k ω| ≤ B) (hmart : ∀ k, Q'[d k | ℱ k] =ᵐ[Q'] 0) (m : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range m, d k ω) ^ 2 ∂Q' ≤ B ^ 2 * (m : ℝ) := by
  rw [integral_sum_sq_eq_sum_of_condExp_eq_zero hsm hB hbdd hmart m]
  calc ∑ k ∈ Finset.range m, ∫ ω, d k ω ^ 2 ∂Q'
      ≤ ∑ _ ∈ Finset.range m, B ^ 2 := Finset.sum_le_sum fun k _ ↦ by
        have hd2_int : Integrable (fun ω ↦ d k ω ^ 2) Q' :=
          integrable_of_stronglyMeasurable_bound (((hsm k).mono (ℱ.le (k + 1))).pow 2)
            (B ^ 2) fun ω ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd k ω) 2
        exact (integral_mono hd2_int (integrable_const (B ^ 2)) fun ω ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd k ω) 2).trans_eq
          (by simp [probReal_univ])
    _ = B ^ 2 * (m : ℝ) := by simp [mul_comm]

theorem integral_sum_pow_four_le_of_condExp_eq_zero
    {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'} [IsProbabilityMeasure Q']
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω'›} {d : ℕ → Ω' → ℝ}
    (hsm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k)) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ k ω, |d k ω| ≤ B) (hmart : ∀ k, Q'[d k | ℱ k] =ᵐ[Q'] 0) (m : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range m, d k ω) ^ 4 ∂Q' ≤ 11 * B ^ 4 * (m : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    let T : Ω' → ℝ := fun ω ↦ ∑ j ∈ Finset.range k, d j ω
    have hT_sm : StronglyMeasurable[ℱ k] T := stronglyMeasurable_sum_range hsm k
    have hT_sm' : StronglyMeasurable T := hT_sm.mono (ℱ.le k)
    have hd_sm : StronglyMeasurable (d k) := (hsm k).mono (ℱ.le (k + 1))
    have hT_bdd (ω : Ω') : |T ω| ≤ (k : ℝ) * B := abs_sum_range_le hbdd k ω
    have hT_mem : MemLp T 2 Q' :=
      MemLp.of_bound hT_sm'.aestronglyMeasurable ((k : ℝ) * B)
        (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hT_bdd ω)
    have hd3_mem : MemLp (fun ω ↦ d k ω ^ 3) 2 Q' :=
      MemLp.of_bound (hd_sm.pow 3).aestronglyMeasurable (B ^ 3) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd k ω) 3)
    have hT4_int : Integrable (fun ω ↦ T ω ^ 4) Q' :=
      integrable_of_stronglyMeasurable_bound (hT_sm'.pow 4) (((k : ℝ) * B) ^ 4) fun ω ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hT_bdd ω) 4
    have hT3d_int : Integrable (fun ω ↦ 4 * (T ω ^ 3 * d k ω)) Q' :=
      integrable_of_stronglyMeasurable_bound (((hT_sm'.pow 3).mul hd_sm).const_mul 4)
        (4 * (((k : ℝ) * B) ^ 3 * B)) fun ω ↦ by
          rw [abs_mul, abs_of_nonneg (by norm_num), abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
            (hT_bdd ω) 3) (hbdd k ω) (abs_nonneg _) (by positivity)) (by norm_num)
    have hT2d2_int : Integrable (fun ω ↦ 6 * (T ω ^ 2 * d k ω ^ 2)) Q' :=
      integrable_of_stronglyMeasurable_bound (((hT_sm'.pow 2).mul (hd_sm.pow 2)).const_mul 6)
        (6 * (((k : ℝ) * B) ^ 2 * B ^ 2)) fun ω ↦ by
          rw [abs_mul, abs_of_nonneg (by norm_num), abs_mul, abs_pow, abs_pow]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
            (hT_bdd ω) 2) (pow_le_pow_left₀ (abs_nonneg _) (hbdd k ω) 2) (sq_nonneg _)
            (by positivity)) (by norm_num)
    have hTd3_int : Integrable (fun ω ↦ 4 * (T ω * d k ω ^ 3)) Q' :=
      integrable_of_stronglyMeasurable_bound ((hT_sm'.mul (hd_sm.pow 3)).const_mul 4)
        (4 * (((k : ℝ) * B) * B ^ 3)) fun ω ↦ by
          rw [abs_mul, abs_of_nonneg (by norm_num), abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hT_bdd ω)
            (pow_le_pow_left₀ (abs_nonneg _) (hbdd k ω) 3) (by positivity) (by positivity))
            (by norm_num)
    have hd4_int : Integrable (fun ω ↦ d k ω ^ 4) Q' :=
      integrable_of_stronglyMeasurable_bound (hd_sm.pow 4) (B ^ 4) fun ω ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd k ω) 4
    have hT3d_zero : ∫ ω, T ω ^ 3 * d k ω ∂Q' = 0 :=
      integral_mul_eq_zero_of_stronglyMeasurable_condExp_zero hsm hbdd hmart (hT_sm.pow 3)
        fun ω ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hT_bdd ω) 3
    have hT2_le : ∫ ω, T ω ^ 2 ∂Q' ≤ B ^ 2 * (k : ℝ) :=
      integral_sum_sq_le_of_condExp_eq_zero hsm hB hbdd hmart k
    have hT2d2_le : ∫ ω, T ω ^ 2 * d k ω ^ 2 ∂Q' ≤ B ^ 4 * (k : ℝ) := by
      have hT2_int : Integrable (fun ω ↦ T ω ^ 2) Q' :=
        (memLp_two_iff_integrable_sq hT_mem.aestronglyMeasurable).mp hT_mem
      have hT2d2_base : Integrable (fun ω ↦ T ω ^ 2 * d k ω ^ 2) Q' :=
        (hT2d2_int.div_const 6).congr (.of_forall fun ω ↦ by dsimp only; ring)
      have h1 := integral_mono hT2d2_base (hT2_int.const_mul (B ^ 2)) fun ω ↦ by
        dsimp only; rw [mul_comm (B ^ 2)]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd k ω) 2
      rw [integral_const_mul] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hT2_le (sq_nonneg B)).trans_eq (by ring))
    have hTd3_le : ∫ ω, T ω * d k ω ^ 3 ∂Q' ≤ B ^ 4 * (k : ℝ) := by
      have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt hT_mem hd3_mem)
      have hd6_le : ∫ ω, (d k ω ^ 3) ^ 2 ∂Q' ≤ (B ^ 3) ^ 2 := by
        have hd6_int := (memLp_two_iff_integrable_sq hd3_mem.aestronglyMeasurable).mp hd3_mem
        exact (integral_mono hd6_int (integrable_const ((B ^ 3) ^ 2)) fun ω ↦ by
          rw [← sq_abs (d k ω ^ 3), abs_pow]
          exact pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) 3)
            (pow_le_pow_left₀ (abs_nonneg _) (hbdd k ω) 3) 2).trans_eq (by simp [probReal_univ])
      have hsqrt_k : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg k, by
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
            nlinarith⟩
      have h1 : Real.sqrt (∫ ω, T ω ^ 2 ∂Q') ≤ B * (k : ℝ) := by
        calc Real.sqrt (∫ ω, T ω ^ 2 ∂Q')
            ≤ Real.sqrt (B ^ 2 * (k : ℝ)) := Real.sqrt_le_sqrt hT2_le
          _ = B * Real.sqrt (k : ℝ) := by
              rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]
          _ ≤ B * (k : ℝ) := mul_le_mul_of_nonneg_left hsqrt_k hB
      have h2 : Real.sqrt (∫ ω, (d k ω ^ 3) ^ 2 ∂Q') ≤ B ^ 3 :=
        (Real.sqrt_le_sqrt hd6_le).trans_eq (Real.sqrt_sq (pow_nonneg hB 3))
      exact hcs.trans
        ((mul_le_mul h1 h2 (Real.sqrt_nonneg _) (mul_nonneg hB (Nat.cast_nonneg k))).trans_eq
          (by ring))
    have hd4_le : ∫ ω, d k ω ^ 4 ∂Q' ≤ B ^ 4 :=
      (integral_mono hd4_int (integrable_const (B ^ 4)) fun ω ↦ by
        rw [show d k ω ^ 4 = |d k ω| ^ 4 from by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbdd k ω) 4).trans_eq (by simp [probReal_univ])
    have hexpand : (fun ω ↦ (T ω + d k ω) ^ 4) =
        fun ω ↦ ((T ω ^ 4 + 4 * (T ω ^ 3 * d k ω)) + 6 * (T ω ^ 2 * d k ω ^ 2) +
          4 * (T ω * d k ω ^ 3)) + d k ω ^ 4 := by
      ext ω; ring
    have hstep : (fun ω ↦ (∑ j ∈ Finset.range (k + 1), d j ω) ^ 4) =
        fun ω ↦ (T ω + d k ω) ^ 4 := by
      ext ω; simp [Finset.sum_range_succ, T]
    have ha12 : Integrable (fun ω ↦ T ω ^ 4 + 4 * (T ω ^ 3 * d k ω)) Q' := hT4_int.add hT3d_int
    have ha123 : Integrable (fun ω ↦ (T ω ^ 4 + 4 * (T ω ^ 3 * d k ω)) +
        6 * (T ω ^ 2 * d k ω ^ 2)) Q' := ha12.add hT2d2_int
    have ha1234 : Integrable (fun ω ↦ ((T ω ^ 4 + 4 * (T ω ^ 3 * d k ω)) +
        6 * (T ω ^ 2 * d k ω ^ 2)) + 4 * (T ω * d k ω ^ 3)) Q' := ha123.add hTd3_int
    rw [hstep, hexpand, integral_add ha1234 hd4_int, integral_add ha123 hTd3_int,
      integral_add ha12 hT2d2_int, integral_add hT4_int hT3d_int,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hT3d_zero, mul_zero, add_zero]
    have hcomb : ∫ ω, T ω ^ 4 ∂Q' + 6 * ∫ ω, T ω ^ 2 * d k ω ^ 2 ∂Q' +
        4 * ∫ ω, T ω * d k ω ^ 3 ∂Q' + ∫ ω, d k ω ^ 4 ∂Q' ≤
        B ^ 4 * (11 * (k : ℝ) ^ 2 + 10 * (k : ℝ) + 1) := by
      have ih' : ∫ ω, T ω ^ 4 ∂Q' ≤ 11 * B ^ 4 * (k : ℝ) ^ 2 := ih
      linarith
    refine hcomb.trans ((mul_le_mul_of_nonneg_left
      (by nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k] :
        11 * (k : ℝ) ^ 2 + 10 * (k : ℝ) + 1 ≤ 11 * ((k : ℝ) + 1) ^ 2)
      (pow_nonneg hB 4)).trans_eq ?_)
    push_cast; ring

end MartingaleMoments

/-! ### 3. Consecutive-Pair Chain Martingale and Poisson Moment Bounds -/

section PairChainMoments

/-- Filtration for consecutive-pair score differences: `⊥` at index `0` and `Filtration.piLE k`
at index `k + 1`. -/
def bdParamFiltration (L : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin (L + 1) × Fin (L + 1))) where
  seq k := match k with
    | 0 => ⊥
    | j + 1 => Filtration.piLE j
  mono' i j hij := by
    rcases i with _ | a
    · exact bot_le
    · rcases j with _ | b
      · omega
      · exact Filtration.piLE.mono (by omega)
  le' k := by
    rcases k with _ | j
    · exact bot_le
    · exact Filtration.piLE.le j

theorem bdParamFiltration_zero (L : ℕ) : bdParamFiltration L 0 = ⊥ := by rfl

theorem bdParamFiltration_succ (L k : ℕ) :
    bdParamFiltration L (k + 1) = Filtration.piLE k := by rfl

private lemma condExp_eval_succ_markovChainLaw {E : Type*} [MeasurableSpace E]
    {μ₀ : Measure E} [IsProbabilityMeasure μ₀] (κ : Kernel E E) [IsMarkovKernel κ]
    {ψ : E → ℝ} {B : ℝ} (hψ : Measurable ψ) (hψ_bdd : ∀ x, |ψ x| ≤ B) (j : ℕ) :
    (markovChainLaw μ₀ κ)[fun ω ↦ ψ (ω (j + 1)) | Filtration.piLE j] =ᵐ[markovChainLaw μ₀ κ]
      fun ω ↦ κ.integralOp ψ (ω j) := by
  have hint : Integrable (fun y : ℕ → E ↦ ψ (y 1))
      (markovChainLaw ((κ ^ j : Kernel E E) ∘ₘ μ₀) κ) :=
    Integrable.of_bound (hψ.comp (measurable_pi_apply 1)).aestronglyMeasurable B
      (.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hψ_bdd (y 1))
  have hce := Measure.condExp_shift_iterate_markovChainLaw μ₀ κ j hint
  rw [show (fun x : ℕ → E ↦ ψ (((shift E)^[j] x) 1)) = fun ω ↦ ψ (ω (j + 1)) by
    ext ω; rw [shift_iterate_apply, Nat.add_comm]] at hce
  refine hce.trans (.of_forall fun ω ↦ ?_); dsimp only
  have hmap := Measure.markovChainLaw_map_eval (Measure.dirac (ω j)) κ 1
  rw [pow_one, Measure.dirac_bind κ.measurable] at hmap
  rw [Kernel.integralOp_apply, ← hmap, integral_map (measurable_pi_apply 1).aemeasurable
    hψ.aestronglyMeasurable]

private def bdPairScoreSum (L : ℕ) (θ : ℝ) (r : ℕ)
    (y : ℕ → Fin (L + 1) × Fin (L + 1)) : ℝ :=
  ∑ m ∈ Finset.range (r - 1), bdParamScore L θ (y m)

private def bdPairJumpSum (L : ℕ) (r : ℕ)
    (y : ℕ → Fin (L + 1) × Fin (L + 1)) : ℝ :=
  ∑ m ∈ Finset.range (r - 1), bdJumpInd L (y m)

private def bdPairError (L : ℕ) (θ : ℝ) (r : ℕ)
    (y : ℕ → Fin (L + 1) × Fin (L + 1)) : ℝ :=
  (bdPairScoreSum L θ r y + θ * bdPairJumpSum L r y) / bdPairJumpSum L r y - θ

private lemma measurable_bdPairScoreSum (L : ℕ) (θ : ℝ) (r : ℕ) :
    Measurable (bdPairScoreSum L θ r) :=
  Finset.measurable_sum _ fun m _ ↦
    (measurable_of_countable (bdParamScore L θ)).comp (measurable_pi_apply m)

private lemma measurable_bdPairJumpSum (L : ℕ) (r : ℕ) :
    Measurable (bdPairJumpSum L r) :=
  Finset.measurable_sum _ fun m _ ↦
    (measurable_of_countable (bdJumpInd L)).comp (measurable_pi_apply m)

private lemma measurable_bdPairError (L : ℕ) (θ : ℝ) (r : ℕ) :
    Measurable (bdPairError L θ r) :=
  (((measurable_bdPairScoreSum L θ r).add (measurable_const.mul (measurable_bdPairJumpSum L r))).div
    (measurable_bdPairJumpSum L r)).sub measurable_const

private lemma bdThetaHat_sub_eq_bdPairError (L : ℕ) (θ : ℝ) {Ω : Type*}
    (X : ℕ → Ω → Fin (L + 1)) (r : ℕ) (ω : Ω) :
    bdThetaHat L X r ω - θ =
      bdPairError L θ r (fun m ↦ (X (m + 1) ω, X (m + 2) ω)) := by
  rw [bdThetaHat_def, bdPairError, bdPairScoreSum, bdPairJumpSum,
    ← bdJumpCount_cast_eq_sum X r ω, sum_bdParamScore_eq θ X r ω]
  ring

private lemma bdPairJumpSum_nonneg (L r : ℕ) (y : ℕ → Fin (L + 1) × Fin (L + 1)) :
    0 ≤ bdPairJumpSum L r y :=
  Finset.sum_nonneg fun m _ ↦ by rw [bdJumpInd_def]; split_ifs <;> norm_num

private lemma bdPairJumpSum_le (L r : ℕ) (y : ℕ → Fin (L + 1) × Fin (L + 1)) :
    bdPairJumpSum L r y ≤ (r : ℝ) := by
  calc bdPairJumpSum L r y
      ≤ ∑ _ ∈ Finset.range (r - 1), (1 : ℝ) :=
        Finset.sum_le_sum fun m _ ↦ (le_abs_self _).trans (abs_bdJumpInd_le L (y m))
    _ = ((r - 1 : ℕ) : ℝ) := by simp
    _ ≤ (r : ℝ) := Nat.cast_le.mpr (Nat.sub_le r 1)

private lemma abs_bdPairError_le_one (L : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (r : ℕ)
    (y : ℕ → Fin (L + 1) × Fin (L + 1)) : |bdPairError L θ r y| ≤ 1 := by
  have hterm (p : Fin (L + 1) × Fin (L + 1)) :
      0 ≤ bdParamScore L θ p + θ * bdJumpInd L p ∧
        bdParamScore L θ p + θ * bdJumpInd L p ≤ bdJumpInd L p := by
    rw [bdParamScore_def, bdJumpInd_def]
    by_cases h : p.1.val ≠ 0 ∧ p.1.val ≠ L
    · by_cases hup : p.2.val = p.1.val + 1
      · have hne : p.2 ≠ p.1 := fun heq ↦ by have := congrArg Fin.val heq; omega
        simp [h.1, h.2, hup, hne]
      · by_cases hne : p.2 ≠ p.1 <;> simp [h.1, h.2, hup, hne]
    · have h0 : (if p.1.val ≠ 0 ∧ p.1.val ≠ L then
          (if p.2.val = p.1.val + 1 then (1 : ℝ) else 0) - θ * (if p.2 ≠ p.1 then 1 else 0)
          else 0) = 0 := ite_eq_right h
      have hn : ¬(p.1.val ≠ 0 ∧ p.1.val ≠ L ∧ p.2 ≠ p.1) := fun h' ↦ h ⟨h'.1, h'.2.1⟩
      have h1 : (if p.1.val ≠ 0 ∧ p.1.val ≠ L ∧ p.2 ≠ p.1 then (1 : ℝ) else 0) = 0 :=
        ite_eq_right hn
      rw [h0, h1, mul_zero, add_zero]
      exact ⟨le_rfl, le_rfl⟩
  have hu0 : 0 ≤ bdPairScoreSum L θ r y + θ * bdPairJumpSum L r y := by
    rw [bdPairScoreSum, bdPairJumpSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun m _ ↦ (hterm (y m)).1
  have hun : bdPairScoreSum L θ r y + θ * bdPairJumpSum L r y ≤ bdPairJumpSum L r y := by
    rw [bdPairScoreSum, bdPairJumpSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m _ ↦ (hterm (y m)).2
  have hn0 : 0 ≤ bdPairJumpSum L r y := bdPairJumpSum_nonneg L r y
  have hdiv0 : 0 ≤ (bdPairScoreSum L θ r y + θ * bdPairJumpSum L r y) / bdPairJumpSum L r y :=
    div_nonneg hu0 hn0
  have hdiv1 : (bdPairScoreSum L θ r y + θ * bdPairJumpSum L r y) / bdPairJumpSum L r y ≤ 1 :=
    div_le_one_of_le₀ hun hn0
  dsimp only [bdPairError]; rw [abs_le]; constructor <;> linarith

private lemma bdPairError_eq_div_of_ne_zero (L : ℕ) (θ : ℝ) (r : ℕ)
    {y : ℕ → Fin (L + 1) × Fin (L + 1)} (hne : bdPairJumpSum L r y ≠ 0) :
    bdPairError L θ r y = bdPairScoreSum L θ r y / bdPairJumpSum L r y := by
  dsimp only [bdPairError]; field_simp; ring

private lemma bdParamScore_martingale_hyps {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1)
    [IsMarkovKernel (bdKernel L θ ε)] [IsMarkovKernel (bdPairKernel L θ ε)]
    [IsProbabilityMeasure (bdPi L θ)] :
    (∀ k, StronglyMeasurable[bdParamFiltration L (k + 1)]
      (fun y ↦ bdParamScore L θ (y k))) ∧
    (∀ (k : ℕ) (y : ℕ → Fin (L + 1) × Fin (L + 1)), |bdParamScore L θ (y k)| ≤ 2) ∧
    (∀ k, (markovChainLaw (bdPi L θ ⊗ₘ bdKernel L θ ε) (bdPairKernel L θ ε))[
      fun y : ℕ → Fin (L + 1) × Fin (L + 1) ↦ bdParamScore L θ (y k) | bdParamFiltration L k] =ᵐ[
        markovChainLaw (bdPi L θ ⊗ₘ bdKernel L θ ε) (bdPairKernel L θ ε)] 0) := by
  let μ_pair := bdPi L θ ⊗ₘ bdKernel L θ ε
  let Q_pair := markovChainLaw μ_pair (bdPairKernel L θ ε)
  refine ⟨fun k ↦ ?_, fun k y ↦ abs_bdParamScore_le L hθ0.le (by linarith) (y k), fun k ↦ ?_⟩
  · rw [bdParamFiltration_succ]
    exact (measurable_of_countable (bdParamScore L θ)).stronglyMeasurable.comp_measurable
      (Filtration.adapted_piLE k)
  · rcases k with _ | j
    · rw [bdParamFiltration_zero, condExp_bot]
      have hint : ∫ y, bdParamScore L θ (y 0) ∂Q_pair = 0 := by
        change ∫ y, bdParamScore L θ ((fun z : ℕ → Fin (L + 1) × Fin (L + 1) ↦ z 0) y) ∂Q_pair = 0
        rw [← integral_map (measurable_pi_apply 0).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable,
          markovChainLaw_map_eval_zero μ_pair (bdPairKernel L θ ε)]
        exact integral_bdParamScore_eq_zero hL hθ0.le hθ1 hε0.le hε1.le
      change (fun _ ↦ ∫ y, bdParamScore L θ (y 0) ∂Q_pair) =ᵐ[Q_pair] 0
      rw [hint]; rfl
    · rw [bdParamFiltration_succ]
      refine (condExp_eval_succ_markovChainLaw (bdPairKernel L θ ε)
        (measurable_of_countable (bdParamScore L θ))
        (abs_bdParamScore_le L hθ0.le (by linarith)) j).trans (.of_forall fun y ↦ ?_)
      exact integralOp_bdPairKernel_bdParamScore hθ0.le (by linarith) hε0.le hε1.le (y j)

private lemma integral_bdPairScoreSum_sq {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1)
    [IsMarkovKernel (bdKernel L θ ε)] [IsMarkovKernel (bdPairKernel L θ ε)]
    [IsProbabilityMeasure (bdPi L θ)] (r : ℕ) :
    ∫ y, bdPairScoreSum L θ r y ^ 2
        ∂markovChainLaw (bdPi L θ ⊗ₘ bdKernel L θ ε) (bdPairKernel L θ ε) =
      ((r - 1 : ℕ) : ℝ) *
        ((1 - ε) * θ * (1 - θ) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L})) := by
  let μ_pair := bdPi L θ ⊗ₘ bdKernel L θ ε
  let Q_pair := markovChainLaw μ_pair (bdPairKernel L θ ε)
  obtain ⟨hsm, hbdd, hmart⟩ := bdParamScore_martingale_hyps hL hθ0 hθ1 hε0 hε1
  have hinv := invariant_bdPairKernel hL hθ0.le hθ1 hε0.le hε1.le
  have hterm (m : ℕ) : ∫ y, bdParamScore L θ (y m) ^ 2 ∂Q_pair =
      (1 - ε) * θ * (1 - θ) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L}) := by
    have heval : Q_pair.map (fun y : ℕ → Fin (L + 1) × Fin (L + 1) ↦ y m) = μ_pair := by
      rw [Measure.markovChainLaw_map_eval, hinv.pow_comp m]
    have hmap := integral_map (μ := Q_pair) (φ := fun y : ℕ → Fin (L + 1) × Fin (L + 1) ↦ y m)
      (f := fun p : Fin (L + 1) × Fin (L + 1) ↦ bdParamScore L θ p ^ 2)
      (measurable_pi_apply m).aemeasurable
      ((measurable_of_countable (bdParamScore L θ)).pow_const 2).aestronglyMeasurable
    rw [heval] at hmap
    exact hmap.symm.trans (integral_bdParamScore_sq_eq hL hθ0.le hθ1 hε0.le hε1.le)
  dsimp only [bdPairScoreSum]
  rw [integral_sum_sq_eq_sum_of_condExp_eq_zero hsm (by norm_num) hbdd hmart (r - 1),
    Finset.sum_congr rfl (fun m _ ↦ hterm m), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]

private lemma integral_bdPairScoreSum_pow_four_le {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1)
    [IsMarkovKernel (bdKernel L θ ε)] [IsMarkovKernel (bdPairKernel L θ ε)]
    [IsProbabilityMeasure (bdPi L θ)] (r : ℕ) :
    ∫ y, bdPairScoreSum L θ r y ^ 4
        ∂markovChainLaw (bdPi L θ ⊗ₘ bdKernel L θ ε) (bdPairKernel L θ ε) ≤
      176 * (r : ℝ) ^ 2 := by
  obtain ⟨hsm, hbdd, hmart⟩ := bdParamScore_martingale_hyps hL hθ0 hθ1 hε0 hε1
  have h4 := integral_sum_pow_four_le_of_condExp_eq_zero hsm (by norm_num) hbdd hmart (r - 1)
  have hr1 : ((r - 1 : ℕ) : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le r 1)) 2
  calc ∫ y, bdPairScoreSum L θ r y ^ 4 ∂_
      ≤ 11 * (2 : ℝ) ^ 4 * ((r - 1 : ℕ) : ℝ) ^ 2 := h4
    _ ≤ 176 * (r : ℝ) ^ 2 := by nlinarith

private lemma integral_abs_bdPairScoreSum_pow_three_le {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1)
    [IsMarkovKernel (bdKernel L θ ε)] [IsMarkovKernel (bdPairKernel L θ ε)]
    [IsProbabilityMeasure (bdPi L θ)] :
    ∃ C₃ ≥ (0 : ℝ), ∀ r : ℕ,
      ∫ y, |bdPairScoreSum L θ r y| ^ 3
          ∂markovChainLaw (bdPi L θ ⊗ₘ bdKernel L θ ε) (bdPairKernel L θ ε) ≤
        C₃ * (r : ℝ) ^ (3 / 2 : ℝ) := by
  let Q_pair := markovChainLaw (bdPi L θ ⊗ₘ bdKernel L θ ε) (bdPairKernel L θ ε)
  obtain ⟨hsm, hbdd, hmart⟩ := bdParamScore_martingale_hyps hL hθ0 hθ1 hε0 hε1
  refine ⟨2 * Real.sqrt 176, by positivity, fun r ↦ ?_⟩
  have hM_mem2 : MemLp (fun y ↦ |bdPairScoreSum L θ r y|) 2 Q_pair :=
    MemLp.of_bound ((measurable_bdPairScoreSum L θ r).norm).aestronglyMeasurable (2 * (r : ℝ))
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sum_range_le hbdd (r - 1) y).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le r 1)) (by norm_num) |>.trans_eq
            (mul_comm _ _)))
  have hM2_mem2 : MemLp (fun y ↦ bdPairScoreSum L θ r y ^ 2) 2 Q_pair :=
    MemLp.of_bound ((measurable_bdPairScoreSum L θ r).pow_const 2).aestronglyMeasurable
      ((2 * (r : ℝ)) ^ 2) (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_range_le hbdd (r - 1) y).trans
          (by linarith [show ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) from
            Nat.cast_le.mpr (Nat.sub_le r 1)])) 2)
  have h2_le : ∫ y, |bdPairScoreSum L θ r y| ^ 2 ∂Q_pair ≤ 4 * (r : ℝ) := by
    simp_rw [sq_abs]
    have h2 := integral_sum_sq_le_of_condExp_eq_zero hsm (by norm_num) hbdd hmart (r - 1)
    have hr1 : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (Nat.sub_le r 1)
    exact h2.trans (by nlinarith [hr1])
  have h4_le : ∫ y, (bdPairScoreSum L θ r y ^ 2) ^ 2 ∂Q_pair ≤ 176 * (r : ℝ) ^ 2 := by
    simp_rw [show ∀ y, (bdPairScoreSum L θ r y ^ 2) ^ 2 = bdPairScoreSum L θ r y ^ 4 from
      fun _ ↦ by ring]
    exact integral_bdPairScoreSum_pow_four_le hL hθ0 hθ1 hε0 hε1 r
  have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt hM_mem2 hM2_mem2)
  have hcub : (fun y ↦ |bdPairScoreSum L θ r y| ^ 3) =
      fun y ↦ |bdPairScoreSum L θ r y| * bdPairScoreSum L θ r y ^ 2 := by
    ext y; rw [pow_succ, sq_abs]; ring
  have hpow32 : Real.sqrt (r : ℝ) * (r : ℝ) = (r : ℝ) ^ (3 / 2 : ℝ) := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · have hr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
      rw [Real.sqrt_eq_rpow]
      conv_lhs => rhs; rw [← Real.rpow_one (r : ℝ)]
      rw [← Real.rpow_add hr]
      norm_num
  rw [hcub]
  calc ∫ y, |bdPairScoreSum L θ r y| * bdPairScoreSum L θ r y ^ 2 ∂Q_pair
      ≤ Real.sqrt (∫ y, |bdPairScoreSum L θ r y| ^ 2 ∂Q_pair) *
          Real.sqrt (∫ y, (bdPairScoreSum L θ r y ^ 2) ^ 2 ∂Q_pair) := hcs
    _ ≤ Real.sqrt (4 * (r : ℝ)) * Real.sqrt (176 * (r : ℝ) ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt h2_le) (Real.sqrt_le_sqrt h4_le) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = (2 * Real.sqrt (r : ℝ)) * (Real.sqrt 176 * (r : ℝ)) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
          Real.sqrt_sq (Nat.cast_nonneg r)]
    _ = (2 * Real.sqrt 176) * (r : ℝ) ^ (3 / 2 : ℝ) := by rw [← hpow32]; ring

private lemma bdPairJumpSum_martingale_bounds {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1)
    [IsMarkovKernel (bdKernel L θ ε)] [IsMarkovKernel (bdPairKernel L θ ε)]
    [IsProbabilityMeasure (bdPi L θ)] :
    (∃ C_D ≥ (0 : ℝ), ∀ r ≥ 1,
      ∫ y, (bdPairJumpSum L r y -
          (r : ℝ) * ((1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L}))) ^ 2
        ∂markovChainLaw (bdPi L θ ⊗ₘ bdKernel L θ ε) (bdPairKernel L θ ε) ≤ C_D * (r : ℝ)) ∧
    (∃ C_N ≥ (0 : ℝ), ∀ r ≥ 1,
      ∫ y, (bdPairJumpSum L r y -
          ((r - 1 : ℕ) : ℝ) *
            ((1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L}))) ^ 4
        ∂markovChainLaw (bdPi L θ ⊗ₘ bdKernel L θ ε) (bdPairKernel L θ ε) ≤
        C_N * (r : ℝ) ^ 2) ∧
    (∃ C_A ≥ (0 : ℝ), ∀ᶠ r in atTop,
      (markovChainLaw (bdPi L θ ⊗ₘ bdKernel L θ ε) (bdPairKernel L θ ε)).real
        {y | bdPairJumpSum L r y ≤
          ((1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L}) / 4) * (r : ℝ)} ≤
        C_A * (r : ℝ) ^ (-2 : ℝ)) := by
  let μ_pair := bdPi L θ ⊗ₘ bdKernel L θ ε
  let Q_pair := markovChainLaw μ_pair (bdPairKernel L θ ε)
  set c : ℝ := (1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L})
  obtain ⟨n₁, hn₁, δ, hδ, ν, hν, hD⟩ :=
    exists_isDoeblinMinorized_bdPairKernel hL hθ0 hθ1 hε0 hε1
  have hinv := invariant_bdPairKernel hL hθ0.le hθ1 hε0.le hε1.le
  have hf_meas : Measurable (bdJumpInd L) := measurable_of_countable _
  let g := (bdPairKernel L θ ε).poissonSolution μ_pair (bdJumpInd L)
  let h := (bdPairKernel L θ ε).integralOp g
  have hg_meas : Measurable g :=
    Kernel.measurable_poissonSolution hD hn₁ hδ hinv hf_meas (abs_bdJumpInd_le L)
  obtain ⟨Bg, hBg0, hg_bdd⟩ :=
    Kernel.exists_abs_poissonSolution_le hD hn₁ hδ hinv hf_meas (abs_bdJumpInd_le L)
  have hh_meas : Measurable h := (bdPairKernel L θ ε).measurable_integralOp hg_meas
  have hh_bdd (p : Fin (L + 1) × Fin (L + 1)) : |h p| ≤ Bg :=
    (bdPairKernel L θ ε).abs_integralOp_le hBg0 hg_bdd p
  have hpois (p : Fin (L + 1) × Fin (L + 1)) : g p - h p = bdJumpInd L p - c := by
    have hp := Kernel.poissonSolution_sub_integralOp hD hn₁ hδ hinv hf_meas (abs_bdJumpInd_le L) p
    rwa [integral_bdJumpInd_eq hL hθ0.le hθ1 hε0.le hε1.le] at hp
  let dN : ℕ → (ℕ → Fin (L + 1) × Fin (L + 1)) → ℝ := fun k y ↦ g (y (k + 1)) - h (y k)
  have hdN_sm (k : ℕ) : StronglyMeasurable[Filtration.piLE (k + 1)] (dN k) :=
    (hg_meas.stronglyMeasurable.comp_measurable (Filtration.adapted_piLE (k + 1))).sub
      ((hh_meas.stronglyMeasurable.comp_measurable (Filtration.adapted_piLE k)).mono
        (Filtration.piLE.mono (Nat.le_succ k)))
  have hdN_bdd (k : ℕ) (y : ℕ → Fin (L + 1) × Fin (L + 1)) : |dN k y| ≤ 2 * Bg :=
    (abs_sub _ _).trans (by linarith [hg_bdd (y (k + 1)), hh_bdd (y k)])
  have hdN_mart (k : ℕ) : Q_pair[dN k | Filtration.piLE k] =ᵐ[Q_pair] 0 := by
    have h1 : Q_pair[fun ω ↦ g (ω (k + 1)) | Filtration.piLE k] =ᵐ[Q_pair]
        fun ω ↦ (bdPairKernel L θ ε).integralOp g (ω k) :=
      condExp_eval_succ_markovChainLaw (μ₀ := μ_pair) (bdPairKernel L θ ε) hg_meas hg_bdd k
    have hsm_h : StronglyMeasurable[Filtration.piLE k]
        (fun y : ℕ → Fin (L + 1) × Fin (L + 1) ↦ h (y k)) :=
      hh_meas.stronglyMeasurable.comp_measurable (Filtration.adapted_piLE k)
    have hint_g : Integrable (fun y : ℕ → Fin (L + 1) × Fin (L + 1) ↦ g (y (k + 1))) Q_pair :=
      Integrable.of_bound (hg_meas.comp (measurable_pi_apply _)).aestronglyMeasurable Bg
        (.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hg_bdd _)
    have hint_h : Integrable (fun y : ℕ → Fin (L + 1) × Fin (L + 1) ↦ h (y k)) Q_pair :=
      Integrable.of_bound (hh_meas.comp (measurable_pi_apply _)).aestronglyMeasurable Bg
        (.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hh_bdd _)
    have h2 : Q_pair[fun y ↦ h (y k) | Filtration.piLE k] =ᵐ[Q_pair] fun y ↦ h (y k) :=
      .of_forall fun y ↦ congrFun (condExp_of_stronglyMeasurable (Filtration.piLE.le k)
        hsm_h hint_h) y
    have hdN_eq : dN k = (fun y ↦ g (y (k + 1))) - (fun y ↦ h (y k)) := rfl
    filter_upwards [condExp_sub hint_g hint_h (Filtration.piLE k), h1, h2] with y hsub hg1 hh1
    change Q_pair[dN k | Filtration.piLE k] y = 0
    have hsub' : Q_pair[(fun y ↦ g (y (k + 1))) - (fun y ↦ h (y k)) | Filtration.piLE k] y =
        Q_pair[fun y ↦ g (y (k + 1)) | Filtration.piLE k] y -
          Q_pair[fun y ↦ h (y k) | Filtration.piLE k] y := hsub
    rw [hdN_eq, hsub', hg1, hh1]; exact sub_self _
  have htele (m : ℕ) (y : ℕ → Fin (L + 1) × Fin (L + 1)) :
      (∑ k ∈ Finset.range m, (bdJumpInd L (y k) - c)) =
        (∑ k ∈ Finset.range m, dN k y) + (g (y 0) - g (y m)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← hpois (y m)]
      dsimp only [dN]; ring
  have hN_eq (r : ℕ) (y : ℕ → Fin (L + 1) × Fin (L + 1)) :
      bdPairJumpSum L r y - ((r - 1 : ℕ) : ℝ) * c =
        (∑ k ∈ Finset.range (r - 1), dN k y) + (g (y 0) - g (y (r - 1))) := by
    rw [bdPairJumpSum, ← htele (r - 1) y, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  have hc_pos : 0 < c := mul_pos (sub_pos.mpr hε1) (one_sub_bdPi_boundary_pos hL hθ0 hθ1)
  let C_D : ℝ := 2 * (2 * Bg) ^ 2 + 2 * (2 * Bg + c) ^ 2
  let C_N : ℝ := 8 * (11 * (2 * Bg) ^ 4) + 8 * (2 * Bg) ^ 4
  have hCD : ∀ r ≥ 1, ∫ y, (bdPairJumpSum L r y - (r : ℝ) * c) ^ 2 ∂Q_pair ≤ C_D * (r : ℝ) := by
    intro r hr1
    let D : (ℕ → Fin (L + 1) × Fin (L + 1)) → ℝ := fun y ↦ ∑ k ∈ Finset.range (r - 1), dN k y
    let rem : (ℕ → Fin (L + 1) × Fin (L + 1)) → ℝ := fun y ↦ g (y 0) - g (y (r - 1)) - c
    have hdiff_eq (y : ℕ → Fin (L + 1) × Fin (L + 1)) :
        bdPairJumpSum L r y - (r : ℝ) * c = D y + rem y := by
      have hr_cast : (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : r = r - 1 + 1)
      rw [hr_cast, add_mul, one_mul, show bdPairJumpSum L r y - (((r - 1 : ℕ) : ℝ) * c + c) =
        (bdPairJumpSum L r y - ((r - 1 : ℕ) : ℝ) * c) - c by ring, hN_eq r y]
      dsimp only [D, rem]; ring
    have hD_meas : Measurable D := Finset.measurable_sum _ fun k _ ↦
      (hg_meas.comp (measurable_pi_apply _)).sub (hh_meas.comp (measurable_pi_apply _))
    have hrem_meas : Measurable rem :=
      ((hg_meas.comp (measurable_pi_apply 0)).sub (hg_meas.comp (measurable_pi_apply _))).sub
        measurable_const
    have hD_bdd (y : ℕ → Fin (L + 1) × Fin (L + 1)) : |D y| ≤ ((r - 1 : ℕ) : ℝ) * (2 * Bg) :=
      abs_sum_range_le hdN_bdd (r - 1) y
    have hrem_bdd (y : ℕ → Fin (L + 1) × Fin (L + 1)) : |rem y| ≤ 2 * Bg + c := by
      dsimp only [rem]
      calc |g (y 0) - g (y (r - 1)) - c|
          ≤ |g (y 0) - g (y (r - 1))| + |c| := abs_sub _ _
        _ ≤ (|g (y 0)| + |g (y (r - 1))|) + c := by
            rw [abs_of_pos hc_pos]; exact add_le_add (abs_sub _ _) le_rfl
        _ ≤ 2 * Bg + c := by linarith [hg_bdd (y 0), hg_bdd (y (r - 1))]
    have hD2_int : Integrable (fun y ↦ D y ^ 2) Q_pair :=
      Integrable.of_bound (hD_meas.pow_const 2).aestronglyMeasurable
        ((((r - 1 : ℕ) : ℝ) * (2 * Bg)) ^ 2) (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hD_bdd y) 2)
    have hrem2_int : Integrable (fun y ↦ rem y ^ 2) Q_pair :=
      Integrable.of_bound (hrem_meas.pow_const 2).aestronglyMeasurable ((2 * Bg + c) ^ 2)
        (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hrem_bdd y) 2)
    have hLHS_int : Integrable (fun y ↦ (D y + rem y) ^ 2) Q_pair :=
      Integrable.of_bound (((hD_meas.add hrem_meas).pow_const 2)).aestronglyMeasurable
        ((((r - 1 : ℕ) : ℝ) * (2 * Bg) + (2 * Bg + c)) ^ 2) (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans
            (add_le_add (hD_bdd y) (hrem_bdd y))) 2)
    have hD2_le : ∫ y, D y ^ 2 ∂Q_pair ≤ (2 * Bg) ^ 2 * (r : ℝ) := by
      have h1 := integral_sum_sq_le_of_condExp_eq_zero hdN_sm (by positivity) hdN_bdd hdN_mart
        (r - 1)
      exact h1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le r 1)) (sq_nonneg _))
    have hrem2_le : ∫ y, rem y ^ 2 ∂Q_pair ≤ (2 * Bg + c) ^ 2 :=
      (integral_mono hrem2_int (integrable_const ((2 * Bg + c) ^ 2)) fun y ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hrem_bdd y) 2).trans_eq
        (by simp [probReal_univ])
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    simp_rw [hdiff_eq]
    calc ∫ y, (D y + rem y) ^ 2 ∂Q_pair
        ≤ ∫ y, (2 * D y ^ 2 + 2 * rem y ^ 2) ∂Q_pair :=
          integral_mono hLHS_int ((hD2_int.const_mul 2).add (hrem2_int.const_mul 2)) fun y ↦ by
            nlinarith [sq_nonneg (D y - rem y)]
      _ = 2 * ∫ y, D y ^ 2 ∂Q_pair + 2 * ∫ y, rem y ^ 2 ∂Q_pair := by
          rw [integral_add (hD2_int.const_mul 2) (hrem2_int.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * ((2 * Bg) ^ 2 * (r : ℝ)) + 2 * (2 * Bg + c) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hD2_le zero_le_two)
            (mul_le_mul_of_nonneg_left hrem2_le zero_le_two)
      _ ≤ C_D * (r : ℝ) := by
          dsimp only [C_D]; nlinarith [sq_nonneg (2 * Bg + c)]
  have hCN : ∀ r ≥ 1,
      ∫ y, (bdPairJumpSum L r y - ((r - 1 : ℕ) : ℝ) * c) ^ 4 ∂Q_pair ≤ C_N * (r : ℝ) ^ 2 := by
    intro r hr1
    let D : (ℕ → Fin (L + 1) × Fin (L + 1)) → ℝ := fun y ↦ ∑ k ∈ Finset.range (r - 1), dN k y
    let rem : (ℕ → Fin (L + 1) × Fin (L + 1)) → ℝ := fun y ↦ g (y 0) - g (y (r - 1))
    have hD_meas : Measurable D := Finset.measurable_sum _ fun k _ ↦
      (hg_meas.comp (measurable_pi_apply _)).sub (hh_meas.comp (measurable_pi_apply _))
    have hrem_meas : Measurable rem :=
      (hg_meas.comp (measurable_pi_apply 0)).sub (hg_meas.comp (measurable_pi_apply _))
    have hD_bdd (y : ℕ → Fin (L + 1) × Fin (L + 1)) : |D y| ≤ ((r - 1 : ℕ) : ℝ) * (2 * Bg) :=
      abs_sum_range_le hdN_bdd (r - 1) y
    have hrem_bdd (y : ℕ → Fin (L + 1) × Fin (L + 1)) : |rem y| ≤ 2 * Bg :=
      (abs_sub _ _).trans (by linarith [hg_bdd (y 0), hg_bdd (y (r - 1))])
    have hD4_int : Integrable (fun y ↦ D y ^ 4) Q_pair :=
      Integrable.of_bound (hD_meas.pow_const 4).aestronglyMeasurable
        ((((r - 1 : ℕ) : ℝ) * (2 * Bg)) ^ 4) (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hD_bdd y) 4)
    have hrem4_int : Integrable (fun y ↦ rem y ^ 4) Q_pair :=
      Integrable.of_bound (hrem_meas.pow_const 4).aestronglyMeasurable ((2 * Bg) ^ 4)
        (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hrem_bdd y) 4)
    have hLHS_int : Integrable (fun y ↦ (D y + rem y) ^ 4) Q_pair :=
      Integrable.of_bound (((hD_meas.add hrem_meas).pow_const 4)).aestronglyMeasurable
        ((((r - 1 : ℕ) : ℝ) * (2 * Bg) + 2 * Bg) ^ 4) (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans
            (add_le_add (hD_bdd y) (hrem_bdd y))) 4)
    have hD4_le : ∫ y, D y ^ 4 ∂Q_pair ≤ 11 * (2 * Bg) ^ 4 * (r : ℝ) ^ 2 := by
      have h4 := integral_sum_pow_four_le_of_condExp_eq_zero hdN_sm (by positivity) hdN_bdd hdN_mart
        (r - 1)
      exact h4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (Nat.sub_le r 1)) 2) (by positivity))
    have hrem4_le : ∫ y, rem y ^ 4 ∂Q_pair ≤ (2 * Bg) ^ 4 :=
      (integral_mono hrem4_int (integrable_const ((2 * Bg) ^ 4)) fun y ↦ by
        rw [show rem y ^ 4 = |rem y| ^ 4 from by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
        exact pow_le_pow_left₀ (abs_nonneg _) (hrem_bdd y) 4).trans_eq (by simp [probReal_univ])
    have hr_sq : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
      have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      nlinarith
    simp_rw [hN_eq r]
    calc ∫ y, (D y + rem y) ^ 4 ∂Q_pair
        ≤ ∫ y, (8 * D y ^ 4 + 8 * rem y ^ 4) ∂Q_pair :=
          integral_mono hLHS_int ((hD4_int.const_mul 8).add (hrem4_int.const_mul 8)) fun y ↦ by
            have h1 : (D y + rem y) ^ 2 ≤ 2 * (D y ^ 2 + rem y ^ 2) := by
              nlinarith [sq_nonneg (D y - rem y)]
            have h2 : (D y ^ 2 + rem y ^ 2) ^ 2 ≤ 2 * (D y ^ 4 + rem y ^ 4) := by
              nlinarith [sq_nonneg (D y ^ 2 - rem y ^ 2)]
            calc (D y + rem y) ^ 4 = ((D y + rem y) ^ 2) ^ 2 := by ring
              _ ≤ (2 * (D y ^ 2 + rem y ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
              _ = 4 * (D y ^ 2 + rem y ^ 2) ^ 2 := by ring
              _ ≤ 4 * (2 * (D y ^ 4 + rem y ^ 4)) := by linarith
              _ = 8 * D y ^ 4 + 8 * rem y ^ 4 := by ring
      _ = 8 * ∫ y, D y ^ 4 ∂Q_pair + 8 * ∫ y, rem y ^ 4 ∂Q_pair := by
          rw [integral_add (hD4_int.const_mul 8) (hrem4_int.const_mul 8),
            integral_const_mul, integral_const_mul]
      _ ≤ 8 * (11 * (2 * Bg) ^ 4 * (r : ℝ) ^ 2) + 8 * (2 * Bg) ^ 4 :=
          add_le_add (mul_le_mul_of_nonneg_left hD4_le (by norm_num))
            (mul_le_mul_of_nonneg_left hrem4_le (by norm_num))
      _ ≤ C_N * (r : ℝ) ^ 2 := by
          dsimp only [C_N]; nlinarith [pow_nonneg (by positivity : 0 ≤ 2 * Bg) 4]
  refine ⟨⟨C_D, by positivity, hCD⟩, ⟨C_N, by positivity, hCN⟩,
    ⟨C_N / (c / 4) ^ 4, by positivity, ?_⟩⟩
  filter_upwards [eventually_ge_atTop 2] with r hr2
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hr_half : (r : ℝ) / 2 ≤ ((r - 1 : ℕ) : ℝ) := by
    have : r ≤ 2 * (r - 1) := by omega
    have : (r : ℝ) ≤ 2 * ((r - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hsub : {y | bdPairJumpSum L r y ≤ (c / 4) * (r : ℝ)} ⊆
      {y | (c / 4) ^ 4 * (r : ℝ) ^ 4 ≤
        (bdPairJumpSum L r y - ((r - 1 : ℕ) : ℝ) * c) ^ 4} := fun y hy ↦ by
    simp only [Set.mem_ofPred_eq] at hy ⊢
    have hdiff : (c / 4) * (r : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * c - bdPairJumpSum L r y := by
      have : (c / 2) * (r : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * c := by
        linarith [mul_le_mul_of_nonneg_right hr_half hc_pos.le]
      linarith
    have hpow := pow_le_pow_left₀ (mul_nonneg (by positivity) hr_pos.le) hdiff 4
    calc (c / 4) ^ 4 * (r : ℝ) ^ 4 = ((c / 4) * (r : ℝ)) ^ 4 := by ring
      _ ≤ (((r - 1 : ℕ) : ℝ) * c - bdPairJumpSum L r y) ^ 4 := hpow
      _ = (bdPairJumpSum L r y - ((r - 1 : ℕ) : ℝ) * c) ^ 4 := by ring
  have hint4 : Integrable (fun y ↦ (bdPairJumpSum L r y - ((r - 1 : ℕ) : ℝ) * c) ^ 4) Q_pair :=
    Integrable.of_bound
      (((measurable_bdPairJumpSum L r).sub measurable_const).pow_const 4).aestronglyMeasurable
      (((r : ℝ) + ((r - 1 : ℕ) : ℝ) * c) ^ 4) (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add
          (by rw [abs_of_nonneg (bdPairJumpSum_nonneg L r y)]; exact bdPairJumpSum_le L r y)
          (by rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hc_pos.le)]))) 4)
  have hmk := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun y ↦ by positivity) hint4 ((c / 4) ^ 4 * (r : ℝ) ^ 4)
  have hpos_t : 0 < (c / 4) ^ 4 * (r : ℝ) ^ 4 := by positivity
  have hle : Q_pair.real {y | (c / 4) ^ 4 * (r : ℝ) ^ 4 ≤
      (bdPairJumpSum L r y - ((r - 1 : ℕ) : ℝ) * c) ^ 4} ≤
      (C_N * (r : ℝ) ^ 2) / ((c / 4) ^ 4 * (r : ℝ) ^ 4) := by
    rw [le_div_iff₀' hpos_t]
    exact hmk.trans (hCN r hr1)
  have hrpow : (C_N * (r : ℝ) ^ 2) / ((c / 4) ^ 4 * (r : ℝ) ^ 4) =
      C_N / (c / 4) ^ 4 * (r : ℝ) ^ (-2 : ℝ) := by
    rw [show (r : ℝ) ^ (-2 : ℝ) = ((r : ℝ) ^ 2)⁻¹ by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le,
        Real.rpow_natCast]]
    field_simp [hr_pos.ne', (by positivity : (c / 4) ^ 4 ≠ 0)]
  exact (measureReal_mono hsub).trans (hle.trans_eq hrpow)

end PairChainMoments

/-! ### 4. Estimator Third-Moment and Covariance Rate Bounds -/

section FinalBounds

private lemma integral_bdThetaHat_sub_pow_three_eq {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → Fin (L + 1)} {Q : Measure Ω} [IsMarkovKernel (bdKernel L θ ε)]
    [IsMarkovKernel (bdPairKernel L θ ε)]
    (hX : IsMarkovScheme X (bdPi L θ) (bdKernel L θ ε) Q) (r : ℕ) :
    ∫ ω, ‖EuclideanSpace.single (0 : Fin 1) (bdThetaHat L X r ω) -
        EuclideanSpace.single (0 : Fin 1) θ‖ ^ 3 ∂Q =
      ∫ y, |bdPairError L θ r y| ^ 3
        ∂markovChainLaw (bdPi L θ ⊗ₘ bdKernel L θ ε) (bdPairKernel L θ ε) := by
  have hY := hasLaw_bdPair_of_isMarkovScheme hL hθ0 hθ1 hX
  have heq : (fun ω ↦ ‖EuclideanSpace.single (0 : Fin 1) (bdThetaHat L X r ω) -
      EuclideanSpace.single (0 : Fin 1) θ‖ ^ 3) =
      (fun y ↦ |bdPairError L θ r y| ^ 3) ∘ (fun ω m ↦ (X (m + 1) ω, X (m + 2) ω)) := by
    ext ω
    rw [norm_euclideanSpace_single_sub, Function.comp_apply, bdThetaHat_sub_eq_bdPairError]
  rw [heq]
  exact hY.integral_comp
    ((continuous_abs.measurable.comp
      (measurable_bdPairError L θ r)).pow_const 3).aestronglyMeasurable

private lemma integral_bdThetaHat_sub_sq_eq {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → Fin (L + 1)} {Q : Measure Ω} [IsMarkovKernel (bdKernel L θ ε)]
    [IsMarkovKernel (bdPairKernel L θ ε)]
    (hX : IsMarkovScheme X (bdPi L θ) (bdKernel L θ ε) Q) (r : ℕ) :
    ∫ ω, (bdThetaHat L X r ω - θ) ^ 2 ∂Q =
      ∫ y, bdPairError L θ r y ^ 2
        ∂markovChainLaw (bdPi L θ ⊗ₘ bdKernel L θ ε) (bdPairKernel L θ ε) := by
  have hY := hasLaw_bdPair_of_isMarkovScheme hL hθ0 hθ1 hX
  have heq : (fun ω ↦ (bdThetaHat L X r ω - θ) ^ 2) =
      (fun y ↦ bdPairError L θ r y ^ 2) ∘ (fun ω m ↦ (X (m + 1) ω, X (m + 2) ω)) := by
    ext ω; rw [Function.comp_apply, bdThetaHat_sub_eq_bdPairError]
  rw [heq]
  exact hY.integral_comp
    ((measurable_bdPairError L θ r).pow_const 2).aestronglyMeasurable

theorem bdThetaHat_L3_isBigO {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1) {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → Fin (L + 1)}
    {Q : Measure Ω} [IsMarkovKernel (bdKernel L θ ε)]
    (hX : IsMarkovScheme X (bdPi L θ) (bdKernel L θ ε) Q) :
    (fun r : ℕ ↦ ∫ ω, ‖EuclideanSpace.single (0 : Fin 1) (bdThetaHat L X r ω) -
        EuclideanSpace.single (0 : Fin 1) θ‖ ^ 3 ∂Q) =O[atTop]
      fun r : ℕ ↦ (r : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have := isMarkovKernel_bdKernel (L := L) hθ0.le (by linarith) hε0.le hε1.le
  have := isMarkovKernel_bdPairKernel (L := L) hθ0.le (by linarith) hε0.le hε1.le
  have := isProbabilityMeasure_bdPi hL hθ0.le hθ1
  let μ_pair := bdPi L θ ⊗ₘ bdKernel L θ ε
  let Q_pair := markovChainLaw μ_pair (bdPairKernel L θ ε)
  set c : ℝ := (1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L})
  have hc_pos : 0 < c := mul_pos (sub_pos.mpr hε1) (one_sub_bdPi_boundary_pos hL hθ0 hθ1)
  obtain ⟨C₃, hC₃0, hM3⟩ := integral_abs_bdPairScoreSum_pow_three_le hL hθ0 hθ1 hε0 hε1
  obtain ⟨_, _, ⟨C_A, hCA0, hA_ev⟩⟩ :=
    bdPairJumpSum_martingale_bounds hL hθ0 hθ1 hε0 hε1
  refine Asymptotics.isBigO_iff.mpr ⟨C_A + (c / 4) ^ (-3 : ℝ) * C₃, ?_⟩
  filter_upwards [hA_ev, eventually_ge_atTop 1] with r hAr hr1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  rw [integral_bdThetaHat_sub_pow_three_eq hL hθ0 hθ1 hX r, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3),
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
  let A : Set (ℕ → Fin (L + 1) × Fin (L + 1)) := {y | bdPairJumpSum L r y ≤ (c / 4) * (r : ℝ)}
  have hA : MeasurableSet A := measurableSet_le (measurable_bdPairJumpSum L r) measurable_const
  have hR3_int : Integrable (fun y ↦ |bdPairError L θ r y| ^ 3) Q_pair :=
    Integrable.of_bound (((measurable_bdPairError L θ r).norm).pow_const 3).aestronglyMeasurable 1
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_pow, abs_abs]
        exact pow_le_one₀ (abs_nonneg _) (abs_bdPairError_le_one L hθ0.le (by linarith) r y))
  have hA_int : ∫ y in A, |bdPairError L θ r y| ^ 3 ∂Q_pair ≤ C_A * (r : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hle1 : ∫ y in A, |bdPairError L θ r y| ^ 3 ∂Q_pair ≤ Q_pair.real A :=
      (setIntegral_mono_on hR3_int.integrableOn (integrable_const 1).integrableOn hA fun y _ ↦
        pow_le_one₀ (abs_nonneg _) (abs_bdPairError_le_one L hθ0.le (by linarith) r y)).trans_eq
        (by simp [smul_eq_mul])
    have hr_exp : (r : ℝ) ^ (-2 : ℝ) ≤ (r : ℝ) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hr_ge1 (by norm_num)
    exact hle1.trans (hAr.trans (mul_le_mul_of_nonneg_left hr_exp hCA0))
  have hAc_int : ∫ y in Aᶜ, |bdPairError L θ r y| ^ 3 ∂Q_pair ≤
      ((c / 4) ^ (-3 : ℝ) * C₃) * (r : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hM3_int : Integrable (fun y ↦ |bdPairScoreSum L θ r y| ^ 3) Q_pair :=
      Integrable.of_bound
        (((measurable_bdPairScoreSum L θ r).norm).pow_const 3).aestronglyMeasurable
        ((2 * (r : ℝ)) ^ 3) (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_pow, abs_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_range_le (fun _ _ ↦
            abs_bdParamScore_le L hθ0.le (by linarith) _) (r - 1) y).trans (by
            linarith [show ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) from
              Nat.cast_le.mpr (Nat.sub_le r 1)])) 3)
    have hpt (y : ℕ → Fin (L + 1) × Fin (L + 1)) (hy : y ∈ Aᶜ) :
        |bdPairError L θ r y| ^ 3 ≤
          ((c / 4) * (r : ℝ)) ^ (-3 : ℝ) * |bdPairScoreSum L θ r y| ^ 3 := by
      have hgt : (c / 4) * (r : ℝ) < bdPairJumpSum L r y := not_le.mp hy
      have hpos_N : 0 < bdPairJumpSum L r y := lt_trans (by positivity) hgt
      rw [bdPairError_eq_div_of_ne_zero L θ r hpos_N.ne', abs_div, abs_of_pos hpos_N, div_pow,
        div_eq_mul_inv, mul_comm,
        show ((c / 4) * (r : ℝ)) ^ (-3 : ℝ) = (((c / 4) * (r : ℝ)) ^ 3)⁻¹ by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
            Real.rpow_natCast]]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) hgt.le 3)) (pow_nonneg (abs_nonneg _) 3)
    have h1 := setIntegral_mono_on hR3_int.integrableOn
      ((hM3_int.const_mul (((c / 4) * (r : ℝ)) ^ (-3 : ℝ))).integrableOn) hA.compl hpt
    have h2 : ∫ y in Aᶜ, ((c / 4) * (r : ℝ)) ^ (-3 : ℝ) * |bdPairScoreSum L θ r y| ^ 3 ∂Q_pair ≤
        ((c / 4) * (r : ℝ)) ^ (-3 : ℝ) * ∫ y, |bdPairScoreSum L θ r y| ^ 3 ∂Q_pair := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hM3_int (.of_forall fun _ ↦
        pow_nonneg (abs_nonneg _) 3)) (Real.rpow_nonneg (by positivity) _)
    have hpow : ((c / 4) * (r : ℝ)) ^ (-3 : ℝ) * (C₃ * (r : ℝ) ^ (3 / 2 : ℝ)) =
        ((c / 4) ^ (-3 : ℝ) * C₃) * (r : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) hr_pos.le]
      calc (c / 4) ^ (-3 : ℝ) * (r : ℝ) ^ (-3 : ℝ) * (C₃ * (r : ℝ) ^ (3 / 2 : ℝ))
          = ((c / 4) ^ (-3 : ℝ) * C₃) * ((r : ℝ) ^ (-3 : ℝ) * (r : ℝ) ^ (3 / 2 : ℝ)) := by ring
        _ = ((c / 4) ^ (-3 : ℝ) * C₃) * (r : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_add hr_pos, show (-3 : ℝ) + 3 / 2 = -(3 / 2 : ℝ) by norm_num]
    exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left (hM3 r)
      (Real.rpow_nonneg (by positivity) _)).trans_eq hpow))
  rw [← integral_add_compl hA hR3_int]
  exact (add_le_add hA_int hAc_int).trans_eq (by ring)

theorem tendsto_mul_integral_bdThetaHat_sub_sq {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → Fin (L + 1)} {Q : Measure Ω} [IsMarkovKernel (bdKernel L θ ε)]
    (hX : IsMarkovScheme X (bdPi L θ) (bdKernel L θ ε) Q) :
    Tendsto (fun r : ℕ ↦ (r : ℝ) * ∫ ω, (bdThetaHat L X r ω - θ) ^ 2 ∂Q) atTop
      (𝓝 (θ * (1 - θ) /
        ((1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L})))) := by
  have := isMarkovKernel_bdKernel (L := L) hθ0.le (by linarith) hε0.le hε1.le
  have := isMarkovKernel_bdPairKernel (L := L) hθ0.le (by linarith) hε0.le hε1.le
  have := isProbabilityMeasure_bdPi hL hθ0.le hθ1
  let μ_pair := bdPi L θ ⊗ₘ bdKernel L θ ε
  let Q_pair := markovChainLaw μ_pair (bdPairKernel L θ ε)
  set c : ℝ := (1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L})
  set sSq : ℝ := θ * (1 - θ) / c
  have hc_pos : 0 < c := mul_pos (sub_pos.mpr hε1) (one_sub_bdPi_boundary_pos hL hθ0 hθ1)
  have hc_le1 : c ≤ 1 := by
    have hb1 : 1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L} ≤ 1 := by
      linarith [measureReal_nonneg (μ := bdPi L θ) (s := {0}),
        measureReal_nonneg (μ := bdPi L θ) (s := {Fin.last L})]
    calc c = (1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L}) := rfl
      _ ≤ (1 - ε) * 1 := mul_le_mul_of_nonneg_left hb1 (by linarith)
      _ ≤ 1 := by linarith
  obtain ⟨⟨C_D, hCD0, hD_sq⟩, _, ⟨C_A, hCA0, hA_ev⟩⟩ :=
    bdPairJumpSum_martingale_bounds hL hθ0 hθ1 hε0 hε1
  have hmain : Tendsto (fun r : ℕ ↦
      (r : ℝ) * ∫ y, bdPairScoreSum L θ r y ^ 2 / (c * (r : ℝ)) ^ 2 ∂Q_pair) atTop (𝓝 sSq) := by
    have hratio : Tendsto (fun r : ℕ ↦ ((r - 1 : ℕ) : ℝ) / (r : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun r : ℕ ↦ 1 - (r : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h1
      refine h1.congr' (eventually_ge_atTop 1 |>.mono fun r hr1 ↦ ?_)
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
      have hsub1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        have h : r - 1 + 1 = r := by omega
        have h' : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast h
        linarith
      dsimp only; rw [hsub1]; field_simp [hr_pos.ne']
    have hratio' : Tendsto (fun r : ℕ ↦ ((r - 1 : ℕ) : ℝ) / (r : ℝ) * sSq) atTop (𝓝 sSq) := by
      simpa only [one_mul] using hratio.mul_const sSq
    refine hratio'.congr' (eventually_ge_atTop 1 |>.mono fun r hr1 ↦ ?_)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    dsimp only
    symm
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_bdPairScoreSum_sq hL hθ0 hθ1 hε0 hε1 r]
    dsimp only [sSq, c]
    field_simp [hr_pos.ne', hc_pos.ne']
  have hrem0 : Tendsto (fun r : ℕ ↦ (r : ℝ) *
      (∫ y, bdPairError L θ r y ^ 2 ∂Q_pair -
        ∫ y, bdPairScoreSum L θ r y ^ 2 / (c * (r : ℝ)) ^ 2 ∂Q_pair)) atTop (𝓝 0) := by
    let C_bd : ℝ := (C_A + Real.sqrt C_A * Real.sqrt 176 / c ^ 2) +
      32 / c ^ 4 * Real.sqrt 176 * Real.sqrt C_D
    have hinv_sqrt : Tendsto (fun r : ℕ ↦ C_bd * (Real.sqrt (r : ℝ))⁻¹) atTop (𝓝 0) := by
      have hsr := tendsto_inv_atTop_zero.comp
        ((Real.tendsto_sqrt_atTop).comp tendsto_natCast_atTop_atTop)
      simpa only [Function.comp_apply, mul_zero] using hsr.const_mul C_bd
    refine squeeze_zero_norm' (a := fun r : ℕ ↦ C_bd * (Real.sqrt (r : ℝ))⁻¹) ?_ hinv_sqrt
    filter_upwards [hA_ev, eventually_ge_atTop 1] with r hAr hr1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hR2_int : Integrable (fun y ↦ bdPairError L θ r y ^ 2) Q_pair :=
      Integrable.of_bound ((measurable_bdPairError L θ r).pow_const 2).aestronglyMeasurable 1
        (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_one₀ (abs_nonneg _) (abs_bdPairError_le_one L hθ0.le (by linarith) r y))
    have hM2_mem2 : MemLp (fun y ↦ bdPairScoreSum L θ r y ^ 2) 2 Q_pair :=
      MemLp.of_bound ((measurable_bdPairScoreSum L θ r).pow_const 2).aestronglyMeasurable
        ((2 * (r : ℝ)) ^ 2) (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_range_le (fun _ _ ↦
            abs_bdParamScore_le L hθ0.le (by linarith) _) (r - 1) y).trans (by
            linarith [show ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) from
              Nat.cast_le.mpr (Nat.sub_le r 1)])) 2)
    have hM2_int : Integrable (fun y ↦ bdPairScoreSum L θ r y ^ 2 / (c * (r : ℝ)) ^ 2) Q_pair :=
      (hM2_mem2.integrable one_le_two).div_const _
    have hdiff_int : Integrable (fun y ↦ |bdPairError L θ r y ^ 2 -
        bdPairScoreSum L θ r y ^ 2 / (c * (r : ℝ)) ^ 2|) Q_pair :=
      (hR2_int.sub hM2_int).abs
    let A : Set (ℕ → Fin (L + 1) × Fin (L + 1)) := {y | bdPairJumpSum L r y ≤ (c / 4) * (r : ℝ)}
    have hA : MeasurableSet A := measurableSet_le (measurable_bdPairJumpSum L r) measurable_const
    have hM2_A : ∫ y in A, bdPairScoreSum L θ r y ^ 2 ∂Q_pair ≤
        Real.sqrt C_A * Real.sqrt 176 := by
      let indA : (ℕ → Fin (L + 1) × Fin (L + 1)) → ℝ := A.indicator 1
      have hind_mem : MemLp indA 2 Q_pair :=
        MemLp.of_bound (measurable_const.indicator hA).aestronglyMeasurable 1
          (.of_forall fun y ↦ by
            rw [Real.norm_eq_abs]; by_cases hy : y ∈ A <;> simp [indA, hy])
      have hcs := abs_integral_mul_le_sqrt_mul_sqrt hind_mem hM2_mem2
      have hind_sq : ∫ y, indA y ^ 2 ∂Q_pair = Q_pair.real A := by
        have : (fun y ↦ indA y ^ 2) = indA := funext fun y ↦ by
          by_cases hy : y ∈ A <;> simp [indA, hy]
        rw [this, integral_indicator_one hA]
      have hA_sq : ∫ y in A, bdPairScoreSum L θ r y ^ 2 ∂Q_pair =
          ∫ y, indA y * bdPairScoreSum L θ r y ^ 2 ∂Q_pair := by
        rw [← integral_indicator hA]; congr 1; ext y; by_cases hy : y ∈ A <;> simp [indA, hy]
      rw [hA_sq]
      calc ∫ y, indA y * bdPairScoreSum L θ r y ^ 2 ∂Q_pair
          ≤ |∫ y, indA y * bdPairScoreSum L θ r y ^ 2 ∂Q_pair| := le_abs_self _
        _ ≤ Real.sqrt (Q_pair.real A) *
              Real.sqrt (∫ y, (bdPairScoreSum L θ r y ^ 2) ^ 2 ∂Q_pair) := by
            rwa [hind_sq] at hcs
        _ ≤ Real.sqrt (C_A * (r : ℝ) ^ (-2 : ℝ)) * Real.sqrt (176 * (r : ℝ) ^ 2) := by
            refine mul_le_mul (Real.sqrt_le_sqrt hAr) (Real.sqrt_le_sqrt ?_)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            simp_rw [show ∀ y, (bdPairScoreSum L θ r y ^ 2) ^ 2 = bdPairScoreSum L θ r y ^ 4 from
              fun _ ↦ by ring]
            exact integral_bdPairScoreSum_pow_four_le hL hθ0 hθ1 hε0 hε1 r
        _ = Real.sqrt C_A * Real.sqrt 176 := by
            rw [Real.sqrt_mul hCA0, Real.sqrt_mul (by norm_num),
              show (r : ℝ) ^ (-2 : ℝ) = ((r : ℝ)⁻¹) ^ 2 by
                rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le,
                  Real.rpow_natCast, inv_pow],
              Real.sqrt_sq (inv_nonneg.mpr hr_pos.le), Real.sqrt_sq hr_pos.le]
            field_simp [hr_pos.ne']
    have hA_bound : ∫ y in A, |bdPairError L θ r y ^ 2 -
        bdPairScoreSum L θ r y ^ 2 / (c * (r : ℝ)) ^ 2| ∂Q_pair ≤
        (C_A + Real.sqrt C_A * Real.sqrt 176 / c ^ 2) * (r : ℝ) ^ (-2 : ℝ) := by
      have hdom_int : Integrable (fun y ↦ (1 : ℝ) + bdPairScoreSum L θ r y ^ 2 / (c * (r : ℝ)) ^ 2)
          Q_pair := (integrable_const 1).add hM2_int
      have h1 := setIntegral_mono_on hdiff_int.integrableOn hdom_int.integrableOn hA fun y _ ↦ by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_pow]
          exact pow_le_one₀ (abs_nonneg _) (abs_bdPairError_le_one L hθ0.le (by linarith) r y)
        · rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
      rw [integral_add (integrable_const 1).integrableOn hM2_int.integrableOn,
        setIntegral_const, smul_eq_mul, mul_one] at h1
      have h2 : ∫ y in A, bdPairScoreSum L θ r y ^ 2 / (c * (r : ℝ)) ^ 2 ∂Q_pair =
          (∫ y in A, bdPairScoreSum L θ r y ^ 2 ∂Q_pair) / (c * (r : ℝ)) ^ 2 := by
        simp_rw [div_eq_mul_inv]; exact integral_mul_const _ _
      rw [h2] at h1
      have h_div : (∫ y in A, bdPairScoreSum L θ r y ^ 2 ∂Q_pair) / (c * (r : ℝ)) ^ 2 ≤
          (Real.sqrt C_A * Real.sqrt 176 / c ^ 2) * (r : ℝ) ^ (-2 : ℝ) := by
        rw [show (r : ℝ) ^ (-2 : ℝ) = ((r : ℝ) ^ 2)⁻¹ by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le,
            Real.rpow_natCast]]
        calc (∫ y in A, bdPairScoreSum L θ r y ^ 2 ∂Q_pair) / (c * (r : ℝ)) ^ 2
            ≤ (Real.sqrt C_A * Real.sqrt 176) / (c * (r : ℝ)) ^ 2 :=
              div_le_div_of_nonneg_right hM2_A (sq_nonneg _)
          _ = (Real.sqrt C_A * Real.sqrt 176 / c ^ 2) * ((r : ℝ) ^ 2)⁻¹ := by
              field_simp [hc_pos.ne', hr_pos.ne']
      exact h1.trans ((add_le_add hAr h_div).trans_eq (by ring))
    have hAc_bound : ∫ y in Aᶜ, |bdPairError L θ r y ^ 2 -
        bdPairScoreSum L θ r y ^ 2 / (c * (r : ℝ)) ^ 2| ∂Q_pair ≤
        (32 / c ^ 4 * Real.sqrt 176 * Real.sqrt C_D) * (r : ℝ) ^ (-(3 / 2 : ℝ)) := by
      let Ndiff : (ℕ → Fin (L + 1) × Fin (L + 1)) → ℝ := fun y ↦ |bdPairJumpSum L r y - (r : ℝ) * c|
      have hNd_mem : MemLp Ndiff 2 Q_pair :=
        MemLp.of_bound
          ((measurable_bdPairJumpSum L r).sub measurable_const).norm.aestronglyMeasurable
          ((r : ℝ) + (r : ℝ) * c) (.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            exact (abs_sub _ _).trans (add_le_add
              (by rw [abs_of_nonneg (bdPairJumpSum_nonneg L r y)]; exact bdPairJumpSum_le L r y)
              (by rw [abs_of_nonneg (mul_nonneg hr_pos.le hc_pos.le)])))
      have hprod_int : Integrable (fun y ↦ bdPairScoreSum L θ r y ^ 2 * Ndiff y) Q_pair :=
        hM2_mem2.integrable_mul hNd_mem
      have hpt (y : ℕ → Fin (L + 1) × Fin (L + 1)) (hy : y ∈ Aᶜ) :
          |bdPairError L θ r y ^ 2 - bdPairScoreSum L θ r y ^ 2 / (c * (r : ℝ)) ^ 2| ≤
            (32 / (c ^ 4 * (r : ℝ) ^ 3)) * (bdPairScoreSum L θ r y ^ 2 * Ndiff y) := by
        have hgt : (c / 4) * (r : ℝ) < bdPairJumpSum L r y := not_le.mp hy
        have hN_pos : 0 < bdPairJumpSum L r y := lt_trans (by positivity) hgt
        rw [bdPairError_eq_div_of_ne_zero L θ r hN_pos.ne', div_pow]
        have halg : bdPairScoreSum L θ r y ^ 2 / bdPairJumpSum L r y ^ 2 -
            bdPairScoreSum L θ r y ^ 2 / (c * (r : ℝ)) ^ 2 =
            bdPairScoreSum L θ r y ^ 2 * (c * (r : ℝ) - bdPairJumpSum L r y) *
              (c * (r : ℝ) + bdPairJumpSum L r y) /
              (bdPairJumpSum L r y ^ 2 * (c * (r : ℝ)) ^ 2) := by
          field_simp [hN_pos.ne', hc_pos.ne', hr_pos.ne']; ring
        have hNd_eq : |bdPairJumpSum L r y - c * (r : ℝ)| = Ndiff y := by
          dsimp only [Ndiff]; rw [mul_comm]
        rw [halg, abs_div, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (mul_nonneg (sq_nonneg (bdPairJumpSum L r y)) (sq_nonneg (c * (r : ℝ)))),
          abs_sub_comm (c * (r : ℝ)) (bdPairJumpSum L r y), hNd_eq]
        have hsum_le : |c * (r : ℝ) + bdPairJumpSum L r y| ≤ 2 * (r : ℝ) := by
          rw [abs_of_nonneg (add_nonneg (mul_nonneg hc_pos.le hr_pos.le)
            (bdPairJumpSum_nonneg L r y))]
          nlinarith [bdPairJumpSum_le L r y]
        have hden_ge : (c / 4) ^ 2 * (r : ℝ) ^ 2 * (c * (r : ℝ)) ^ 2 ≤
            bdPairJumpSum L r y ^ 2 * (c * (r : ℝ)) ^ 2 := by
          rw [← mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hgt.le 2)
            (sq_nonneg _)
        have hnum_le : bdPairScoreSum L θ r y ^ 2 * Ndiff y * |c * (r : ℝ) + bdPairJumpSum L r y| ≤
            bdPairScoreSum L θ r y ^ 2 * Ndiff y * (2 * (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (sq_nonneg _) (abs_nonneg _))
        have hnn_rhs : 0 ≤ bdPairScoreSum L θ r y ^ 2 * Ndiff y * (2 * (r : ℝ)) := by
          dsimp only [Ndiff]; positivity
        have hdiv := div_le_div₀ hnn_rhs hnum_le (by positivity) hden_ge
        refine hdiv.trans_eq ?_
        field_simp [hc_pos.ne', hr_pos.ne']; ring
      have h1 := setIntegral_mono_on hdiff_int.integrableOn
        ((hprod_int.const_mul (32 / (c ^ 4 * (r : ℝ) ^ 3))).integrableOn) hA.compl hpt
      have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt hM2_mem2 hNd_mem)
      have hNd_sq : ∫ y, Ndiff y ^ 2 ∂Q_pair ≤ C_D * (r : ℝ) := by
        simp_rw [Ndiff, sq_abs]; exact hD_sq r hr1
      have hprod_le : ∫ y, bdPairScoreSum L θ r y ^ 2 * Ndiff y ∂Q_pair ≤
          Real.sqrt 176 * Real.sqrt C_D * (r : ℝ) ^ (3 / 2 : ℝ) := by
        have hpow32 : (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          nth_rw 1 [← Real.rpow_one (r : ℝ)]
          rw [← Real.rpow_add hr_pos]
          norm_num
        calc ∫ y, bdPairScoreSum L θ r y ^ 2 * Ndiff y ∂Q_pair
            ≤ Real.sqrt (∫ y, (bdPairScoreSum L θ r y ^ 2) ^ 2 ∂Q_pair) *
                Real.sqrt (∫ y, Ndiff y ^ 2 ∂Q_pair) := hcs
          _ ≤ Real.sqrt (176 * (r : ℝ) ^ 2) * Real.sqrt (C_D * (r : ℝ)) := by
              refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt hNd_sq)
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
              simp_rw [show ∀ y, (bdPairScoreSum L θ r y ^ 2) ^ 2 = bdPairScoreSum L θ r y ^ 4 from
                fun _ ↦ by ring]
              exact integral_bdPairScoreSum_pow_four_le hL hθ0 hθ1 hε0 hε1 r
          _ = (Real.sqrt 176 * (r : ℝ)) * (Real.sqrt C_D * Real.sqrt (r : ℝ)) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hr_pos.le, Real.sqrt_mul hCD0]
          _ = Real.sqrt 176 * Real.sqrt C_D * (r : ℝ) ^ (3 / 2 : ℝ) := by rw [← hpow32]; ring
      have h2 : ∫ y in Aᶜ, (32 / (c ^ 4 * (r : ℝ) ^ 3)) *
          (bdPairScoreSum L θ r y ^ 2 * Ndiff y) ∂Q_pair ≤
          (32 / (c ^ 4 * (r : ℝ) ^ 3)) *
            (Real.sqrt 176 * Real.sqrt C_D * (r : ℝ) ^ (3 / 2 : ℝ)) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral hprod_int
          (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _))).trans hprod_le)
          (by positivity)
      have hpow_fin : (32 / (c ^ 4 * (r : ℝ) ^ 3)) *
          (Real.sqrt 176 * Real.sqrt C_D * (r : ℝ) ^ (3 / 2 : ℝ)) =
          (32 / c ^ 4 * Real.sqrt 176 * Real.sqrt C_D) * (r : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [show 32 / (c ^ 4 * (r : ℝ) ^ 3) = (32 / c ^ 4) * (r : ℝ) ^ (-3 : ℝ) by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le,
            Real.rpow_natCast]; field_simp [hc_pos.ne', hr_pos.ne'],
          show (32 / c ^ 4) * (r : ℝ) ^ (-3 : ℝ) *
            (Real.sqrt 176 * Real.sqrt C_D * (r : ℝ) ^ (3 / 2 : ℝ)) =
            (32 / c ^ 4 * Real.sqrt 176 * Real.sqrt C_D) *
              ((r : ℝ) ^ (-3 : ℝ) * (r : ℝ) ^ (3 / 2 : ℝ)) by ring,
          ← Real.rpow_add hr_pos, show (-3 : ℝ) + 3 / 2 = -(3 / 2 : ℝ) by norm_num]
      exact h1.trans (h2.trans_eq hpow_fin)
    have hsplit : |∫ y, bdPairError L θ r y ^ 2 ∂Q_pair -
        ∫ y, bdPairScoreSum L θ r y ^ 2 / (c * (r : ℝ)) ^ 2 ∂Q_pair| ≤
        (C_A + Real.sqrt C_A * Real.sqrt 176 / c ^ 2) * (r : ℝ) ^ (-2 : ℝ) +
          (32 / c ^ 4 * Real.sqrt 176 * Real.sqrt C_D) * (r : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← integral_sub hR2_int hM2_int]
      exact abs_integral_le_integral_abs.trans
        (by rw [← integral_add_compl hA hdiff_int]; exact add_le_add hA_bound hAc_bound)
    have hr_mul : (r : ℝ) * (r : ℝ) ^ (-2 : ℝ) ≤ (Real.sqrt (r : ℝ))⁻¹ := by
      have h1 : (r : ℝ) ^ (-2 : ℝ) ≤ (r : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hr_ge1 (by norm_num)
      have h2 : (r : ℝ) * (r : ℝ) ^ (-(3 / 2 : ℝ)) = (Real.sqrt (r : ℝ))⁻¹ := by
        nth_rw 1 [← Real.rpow_one (r : ℝ)]
        rw [← Real.rpow_add hr_pos, show (1 : ℝ) + -(3 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
          Real.rpow_neg hr_pos.le, ← Real.sqrt_eq_rpow]
      exact (mul_le_mul_of_nonneg_left h1 hr_pos.le).trans_eq h2
    have hr_mul2 : (r : ℝ) * (r : ℝ) ^ (-(3 / 2 : ℝ)) = (Real.sqrt (r : ℝ))⁻¹ := by
      nth_rw 1 [← Real.rpow_one (r : ℝ)]
      rw [← Real.rpow_add hr_pos, show (1 : ℝ) + -(3 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg hr_pos.le, ← Real.sqrt_eq_rpow]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr_pos.le]
    calc (r : ℝ) * |∫ y, bdPairError L θ r y ^ 2 ∂Q_pair -
            ∫ y, bdPairScoreSum L θ r y ^ 2 / (c * (r : ℝ)) ^ 2 ∂Q_pair|
        ≤ (r : ℝ) * ((C_A + Real.sqrt C_A * Real.sqrt 176 / c ^ 2) * (r : ℝ) ^ (-2 : ℝ) +
            (32 / c ^ 4 * Real.sqrt 176 * Real.sqrt C_D) * (r : ℝ) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsplit hr_pos.le
      _ = (C_A + Real.sqrt C_A * Real.sqrt 176 / c ^ 2) * ((r : ℝ) * (r : ℝ) ^ (-2 : ℝ)) +
            (32 / c ^ 4 * Real.sqrt 176 * Real.sqrt C_D) *
              ((r : ℝ) * (r : ℝ) ^ (-(3 / 2 : ℝ))) := by
          ring
      _ ≤ (C_A + Real.sqrt C_A * Real.sqrt 176 / c ^ 2) * (Real.sqrt (r : ℝ))⁻¹ +
            (32 / c ^ 4 * Real.sqrt 176 * Real.sqrt C_D) * (Real.sqrt (r : ℝ))⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_left hr_mul (by positivity))
            (mul_le_mul_of_nonneg_left hr_mul2.le (by positivity))
      _ = C_bd * (Real.sqrt (r : ℝ))⁻¹ := by dsimp only [C_bd]; ring
  have htot := hrem0.add hmain
  rw [zero_add] at htot
  refine htot.congr fun r ↦ ?_
  rw [integral_bdThetaHat_sub_sq_eq hL hθ0 hθ1 hX r]; ring

theorem bdThetaHat_cov_sub_isLittleO {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → Fin (L + 1)} {Q : Measure Ω} [IsMarkovKernel (bdKernel L θ ε)]
    (hX : IsMarkovScheme X (bdPi L θ) (bdKernel L θ ε) Q) :
    ∀ i j : Fin 1,
      (fun r : ℕ ↦ paramErrCovMatrix
          (fun ω ↦ EuclideanSpace.single (0 : Fin 1) (bdThetaHat L X r ω) -
            EuclideanSpace.single (0 : Fin 1) θ) Q i j -
          (r : ℝ)⁻¹ * (Matrix.of (fun (_ _ : Fin 1) ↦ θ * (1 - θ) /
            ((1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L})))) i j)
        =o[atTop] fun r : ℕ ↦ (r : ℝ)⁻¹ := by
  intro i j
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain rfl : j = 0 := Subsingleton.elim j 0
  set sSq : ℝ := θ * (1 - θ) /
    ((1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L}))
  have hlim := (tendsto_mul_integral_bdThetaHat_sub_sq hL hθ0 hθ1 hε0 hε1 hX).sub_const sSq
  rw [sub_self] at hlim
  have heq (r : ℕ) : paramErrCovMatrix (fun ω ↦ EuclideanSpace.single (0 : Fin 1)
      (bdThetaHat L X r ω) - EuclideanSpace.single (0 : Fin 1) θ) Q 0 0 -
      (r : ℝ)⁻¹ * (Matrix.of fun (_ _ : Fin 1) ↦ sSq) 0 0 =
      (∫ ω, (bdThetaHat L X r ω - θ) ^ 2 ∂Q) - (r : ℝ)⁻¹ * sSq := by
    have h0 (x : ℝ) : EuclideanSpace.single (0 : Fin 1) x 0 = x := by simp
    rw [paramErrCovMatrix_def, Matrix.of_apply, Matrix.of_apply]
    simp_rw [PiLp.sub_apply, h0, ← sq]
  simp_rw [heq]
  refine (Asymptotics.isLittleO_iff_tendsto'
    (eventually_ge_atTop 1 |>.mono fun r hr1 h0 ↦ ?_)).mpr ?_
  · have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    exact absurd h0 (inv_ne_zero this.ne')
  · refine hlim.congr' (eventually_ge_atTop 1 |>.mono fun r hr1 ↦ ?_)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    field_simp [hr_pos.ne']

end FinalBounds

end Papers.arxiv_2610_04069

end
end
