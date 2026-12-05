module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Chapman, Akshat Mudgal, "Counting
   solutions to the quadratic determinant equation", arXiv:2605.15434,
   https://arxiv.org/abs/2605.15434. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15434.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Real Density Approximations and Hyperbola Strip Bounds

This module formalizes the hyperbola strip measure bound and the quantitative
$O(\eta (\log(2/\eta))^2)$ approximation rates and convergence theorems for the additive real
density $J(\lambda)$ and the difference real density $K(\lambda)$ in Chapman and Mudgal's paper
*Counting solutions to the quadratic determinant equation* (`arXiv:2605.15434v1`), under standard
Lean axioms.

## Main declarations

- `hyperbolaStripMeasure_le`: upper bound $I(\lambda; \eta) \ll \eta \log(2/\eta)$ on the
  hyperbola strip measure in $(0, 1]^2$.
- `abs_addRealDensityApprox_sub_le`, `tendsto_addRealDensityApprox`: quantitative
  $O(\eta (\log(2/\eta))^2)$ approximation bounds for
  $|J_\eta(\lambda) - \widetilde{J}_\eta(\lambda)|$ and
  $|\widetilde{J}_\eta(\lambda) - J(\lambda)|$, and right-hand limit
  $J_\eta(\lambda) \to J(\lambda)$.
- `abs_diffRealDensityApprox_sub_le`, `tendsto_diffRealDensityApprox`: quantitative
  $O(\eta (\log(2/\eta))^2)$ approximation bounds for
  $|K_\eta(\lambda) - \widetilde{K}_\eta(\lambda)|$ and
  $|\widetilde{K}_\eta(\lambda) - K(\lambda)|$, and right-hand limit
  $K_\eta(\lambda) \to K(\lambda)$.
- `addRealDensity_nonneg`, `addRealDensity_le_four`, `addRealDensity_eq_zero_of_le_zero`,
  `addRealDensity_eq_zero_of_two_le`: nonnegativity, uniform upper bound, and support bounds for
  $J(\lambda)$.
- `diffRealDensity_nonneg`, `diffRealDensity_le_four`, `diffRealDensity_neg`,
  `diffRealDensity_eq_zero_of_one_le_abs`: nonnegativity, uniform upper bound, even symmetry, and
  support bounds for $K(\lambda)$.

## Source correspondence

Corresponds to `QuadraticDeterminantPaper_arXiv.tex`
(`arXiv:2605.15434v1`):

- Section 5.2 (`\ref{lem5.2}`, `\ref{lem5.3}`): `hyperbolaStripMeasure_le`,
  `abs_addRealDensityApprox_sub_le`, `tendsto_addRealDensityApprox`, `addRealDensity_nonneg`,
  `addRealDensity_le_four`, `addRealDensity_eq_zero_of_le_zero`, `addRealDensity_eq_zero_of_two_le`.
- Section 5.3 (`\eqref{eqn5.5}`, `\ref{lem5.6}`): `abs_diffRealDensityApprox_sub_le`,
  `tendsto_diffRealDensityApprox`, `diffRealDensity_nonneg`, `diffRealDensity_le_four`,
  `diffRealDensity_neg`, `diffRealDensity_eq_zero_of_one_le_abs`.
-/

public section

namespace Papers.arxiv_2605_15434

open MeasureTheory Set Filter
open scoped Topology

/-! ### Section 5.2 & 5.3: Hyperbola Strip Bound and Density Approximation Rates -/

section RealDensityApproximation

private lemma integrableOn_inv_Ioo {eta : ℝ} (heta0 : 0 < eta) (heta1 : eta ≤ 1) :
    IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioo eta 1) := by
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le heta1).mp
    (intervalIntegral.intervalIntegrable_inv
      (fun x hx ↦ (heta0.trans_le (Set.uIcc_of_le heta1 ▸ hx).1).ne') continuousOn_id)

private lemma integral_inv_Ioo {eta : ℝ} (heta0 : 0 < eta) (heta1 : eta ≤ 1) :
    (∫ x in Set.Ioo eta 1, x⁻¹) = Real.log (1 / eta) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le heta1,
    integral_inv_of_pos heta0 zero_lt_one]

private lemma integrableOn_rpow_neg_half {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) (Set.Ioo 0 b) := by
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num))

private lemma integral_rpow_neg_half {b : ℝ} (hb : 0 ≤ b) :
    (∫ x in Set.Ioo 0 b, x ^ (-1 / 2 : ℝ)) = 2 * b ^ (1 / 2 : ℝ) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hb,
    integral_rpow (Or.inl (by norm_num))]
  norm_num; ring

private lemma measurableSet_strip (lo hi : ℝ) :
    MeasurableSet {p : ℝ × ℝ | lo < p.1 * p.2 ∧ p.1 * p.2 < hi} :=
  (measurableSet_lt measurable_const (measurable_fst.mul measurable_snd)).inter
    (measurableSet_lt (measurable_fst.mul measurable_snd) measurable_const)

private lemma measurableSet_quad_det_strip (a b lam eta : ℝ) :
    MeasurableSet {x : Fin 4 → ℝ | |a * x 0 * x 3 + b * x 1 * x 2 - lam| < eta} :=
  measurableSet_lt (continuous_abs.measurable.comp
    (((((measurable_const.mul (measurable_pi_apply 0)).mul (measurable_pi_apply 3)).add
      ((measurable_const.mul (measurable_pi_apply 1)).mul (measurable_pi_apply 2))).sub
      measurable_const))) measurable_const

private lemma volume_real_Ioo_zero {b : ℝ} (hb : 0 ≤ b) :
    volume.real (Set.Ioo (0 : ℝ) b) = b := by
  rw [MeasureTheory.measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hb]

private lemma setIntegral_Ioo_one_zero {b : ℝ} (hb : 0 ≤ b) :
    (∫ _ in Set.Ioo (0 : ℝ) b, (1 : ℝ)) = b := by
  rw [setIntegral_const, smul_eq_mul, mul_one, volume_real_Ioo_zero hb]

private lemma setIntegral_Ioo_two_nonneg {f : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hf : ∀ α ∈ Set.Ioo a b, ∀ β ∈ Set.Ioo c d, 0 ≤ f α β) :
    0 ≤ ∫ α in Set.Ioo a b, ∫ β in Set.Ioo c d, f α β :=
  setIntegral_nonneg measurableSet_Ioo fun _ hα ↦
    setIntegral_nonneg measurableSet_Ioo fun _ hβ ↦ hf _ hα _ hβ

private lemma integrableOn_of_meas_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {f : α → ℝ} {M : ℝ} (hS : μ S < ⊤) (hf : Measurable f)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ M) : IntegrableOn f S μ :=
  IntegrableOn.of_bound hS hf.aestronglyMeasurable M
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hb x).1]; exact (hb x).2)

private lemma eta_log_le_eta_log_sq {eta : ℝ} (heta0 : 0 < eta) (heta1 : eta ≤ 1) :
    eta * Real.log (1 / eta) ≤ (Real.log 2)⁻¹ * eta * (Real.log (2 / eta)) ^ 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ Real.log (2 / eta) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ heta0).mpr (by linarith))
  have hlog1_le : Real.log (1 / eta) ≤ Real.log (2 / eta) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) heta0.le)
  have hmul : Real.log (1 / eta) * Real.log 2 ≤ (Real.log (2 / eta)) ^ 2 := by
    rw [sq]; exact mul_le_mul hlog1_le hlog2_le hlog2_pos.le (hlog2_pos.le.trans hlog2_le)
  calc eta * Real.log (1 / eta)
      = (Real.log 2)⁻¹ * eta * (Real.log (1 / eta) * Real.log 2) := by field_simp [hlog2_pos.ne']
    _ ≤ (Real.log 2)⁻¹ * eta * (Real.log (2 / eta)) ^ 2 :=
        mul_le_mul_of_nonneg_left hmul (by positivity)

private lemma setIntegral_pi_fin_succ {n : ℕ} (S : Fin (n + 1) → Set ℝ)
    {g : (Fin (n + 1) → ℝ) → ℝ} (hg : IntegrableOn g (Set.pi Set.univ S)) :
    ∫ x in Set.pi Set.univ S, g x =
      ∫ x₀ in S 0, ∫ y in Set.pi Set.univ (fun i : Fin n ↦ S i.succ), g (Fin.cons x₀ y) := by
  let μ : Fin (n + 1) → Measure ℝ := fun i ↦ volume.restrict (S i)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
  have hcomp_int : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ g (e p))
      ((volume.restrict (S 0)).prod (Measure.pi fun i : Fin n ↦ volume.restrict (S i.succ))) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr
      (by rwa [IntegrableOn, MeasureTheory.volume_pi,
        Measure.restrict_pi_pi (fun _ ↦ volume) S] at hg)
  have he_eq : ∀ (x₀ : ℝ) (y : Fin n → ℝ), e (x₀, y) = Fin.cons x₀ y := fun x₀ y ↦ by
    ext i; refine Fin.cases ?_ ?_ i <;> simp [e]
  rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi (fun _ ↦ volume) S, ← hmp.integral_comp']
  dsimp only [μ]
  simp_rw [Fin.succAbove_zero]
  rw [integral_prod (fun p ↦ g (e p)) hcomp_int]
  simp_rw [he_eq, MeasureTheory.volume_pi,
    Measure.restrict_pi_pi (fun _ ↦ volume) (fun i : Fin n ↦ S i.succ)]

private lemma setIntegral_pi_four_box (S : Fin 4 → Set ℝ)
    {f : (Fin 4 → ℝ) → ℝ} (hf : IntegrableOn f (Set.pi Set.univ S)) :
    ∫ x in Set.pi Set.univ S, f x =
      ∫ x₀ in S 0, ∫ x₁ in S 1, ∫ x₂ in S 2, ∫ x₃ in S 3, f ![x₀, x₁, x₂, x₃] := by
  have step : ∀ (m : ℕ) (T : Fin (m + 1) → Set ℝ) (g : (Fin (m + 1) → ℝ) → ℝ),
      IntegrableOn g (Set.pi Set.univ T) →
      ∀ᵐ x₀ ∂(volume.restrict (T 0)),
        IntegrableOn (fun y : Fin m → ℝ ↦ g (Fin.cons x₀ y))
          (Set.pi Set.univ fun i : Fin m ↦ T i.succ) := fun m T g hg ↦ by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have hmp := (measurePreserving_piFinSuccAbove (fun i ↦ volume.restrict (T i)) 0).symm
    refine ((hmp.integrable_comp_emb e.measurableEmbedding).mpr
      (by rwa [IntegrableOn, MeasureTheory.volume_pi,
        Measure.restrict_pi_pi (fun _ ↦ volume) T] at hg)).prod_right_ae.mono
      fun x₀ hx₀ ↦ ?_
    rw [IntegrableOn, MeasureTheory.volume_pi,
      Measure.restrict_pi_pi (fun _ ↦ volume) (fun i : Fin m ↦ T i.succ)]
    exact hx₀.congr (ae_of_all _ fun y ↦ congr_arg g (by ext i; refine Fin.cases ?_ ?_ i <;> simp))
  rw [setIntegral_pi_fin_succ S hf]
  refine integral_congr_ae ((step 3 S f hf).mono fun x₀ hx₀ ↦ ?_)
  dsimp only; rw [setIntegral_pi_fin_succ _ hx₀]
  refine integral_congr_ae ((step 2 _ _ hx₀).mono fun x₁ hx₁ ↦ ?_)
  dsimp only; rw [setIntegral_pi_fin_succ _ hx₁]
  refine integral_congr_ae ((step 1 _ _ hx₁).mono fun x₂ hx₂ ↦ ?_)
  dsimp only; rw [setIntegral_pi_fin_succ _ hx₂]
  refine integral_congr_ae (ae_of_all _ fun x₃ ↦ ?_)
  dsimp only
  rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi (fun _ ↦ volume),
    Measure.pi_of_empty _ finZeroElim, integral_dirac]
  have hvec : Fin.cons x₀ (Fin.cons x₁ (Fin.cons x₂ (Fin.cons x₃ finZeroElim))) =
      ![x₀, x₁, x₂, x₃] := by ext i; fin_cases i <;> rfl
  rw [hvec]

private lemma integrableOn_indicator_box {P : (Fin 4 → ℝ) → Prop} [DecidablePred P]
    (hP : MeasurableSet {x : Fin 4 → ℝ | P x}) (S : Fin 4 → Set ℝ)
    (hS_fin : ∀ i, volume (S i) < ⊤) :
    IntegrableOn (fun x : Fin 4 → ℝ ↦ if P x then (1 : ℝ) else 0) (Set.pi Set.univ S) :=
  integrableOn_of_meas_bound (M := 1)
    (by rw [MeasureTheory.volume_pi, Measure.pi_pi]; exact ENNReal.prod_lt_top fun i _ ↦ hS_fin i)
    (Measurable.ite hP measurable_const measurable_const)
    (fun x ↦ by split_ifs <;> norm_num)

private lemma integrableOn_indicator_Ioo_two {P : ℝ × ℝ → Prop} [DecidablePred P]
    (hP : MeasurableSet {p : ℝ × ℝ | P p}) (S₁ S₂ : Set ℝ)
    (h1 : volume S₁ < ⊤) (h2 : volume S₂ < ⊤) :
    IntegrableOn (fun p : ℝ × ℝ ↦ if P p then (1 : ℝ) else 0) (S₁ ×ˢ S₂) :=
  integrableOn_of_meas_bound (M := 1)
    (by rw [Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_lt_top h1 h2)
    (Measurable.ite hP measurable_const measurable_const)
    (fun p ↦ by split_ifs <;> norm_num)

private lemma setIntegral_Ioo_split {f : ℝ → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hf : IntegrableOn f (Set.Ioo a b)) :
    (∫ x in Set.Ioo a b, f x) = (∫ x in Set.Ioo a c, f x) + (∫ x in Set.Ioo c b, f x) := by
  have hiv : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hac.trans hcb)).mpr
      (by rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc])
  simp_rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← intervalIntegral.integral_of_le (hac.trans hcb),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hiv.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hac, hcb⟩))))
      (hiv.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hac, hcb⟩)))),
    intervalIntegral.integral_of_le hac, intervalIntegral.integral_of_le hcb]

private lemma strip_slice_bound (lo hi x : ℝ) (hx : 0 < x) :
    (∫ y in Set.Ioc (0 : ℝ) 1, if lo < x * y ∧ x * y < hi then (1 : ℝ) else 0) ≤
      min 1 (max 0 ((hi - lo) / x)) := by
  have hP : MeasurableSet {y : ℝ | lo < x * y ∧ x * y < hi} :=
    (measurableSet_lt measurable_const (measurable_const.mul measurable_id)).inter
      (measurableSet_lt (measurable_const.mul measurable_id) measurable_const)
  have hint : IntegrableOn (fun y : ℝ ↦ if lo < x * y ∧ x * y < hi then (1 : ℝ) else 0)
      (Set.Ioc 0 1) :=
    integrableOn_of_meas_bound (M := 1) measure_Ioc_lt_top
      (Measurable.ite hP measurable_const measurable_const)
      (fun y ↦ by split_ifs <;> norm_num)
  refine le_min ?_ ?_
  · calc (∫ y in Set.Ioc (0 : ℝ) 1, if lo < x * y ∧ x * y < hi then (1 : ℝ) else 0)
        ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, (1 : ℝ) :=
          setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioc
            fun y _ ↦ by split_ifs <;> norm_num
      _ = 1 := by simp
  · have hmono : (∫ y in Set.Ioc (0 : ℝ) 1, if lo < x * y ∧ x * y < hi then (1 : ℝ) else 0) ≤
        ∫ y : ℝ, Set.indicator (Set.Ioo (lo / x) (hi / x)) (fun _ ↦ (1 : ℝ)) y := by
      rw [← integral_indicator measurableSet_Ioc]
      refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ by
        simp only [Set.indicator_apply]; split_ifs <;> norm_num)
        ((integrableOn_const (by simp [Real.volume_Ioo])).integrable_indicator measurableSet_Ioo)
        (ae_of_all _ fun y ↦ ?_)
      simp only [Set.indicator_apply, Set.mem_Ioc, Set.mem_Ioo]
      split_ifs with h1 h2 h3
      · norm_num
      · exact False.elim (h3 ⟨(div_lt_iff₀ hx).mpr (by linarith [h2.1]),
          (lt_div_iff₀ hx).mpr (by linarith [h2.2])⟩)
      · norm_num
      · norm_num
      · norm_num
      · norm_num
    exact hmono.trans_eq (by
      rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
        MeasureTheory.measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal', max_comm _ 0,
        ← sub_div])

private lemma hyperbolaStripMeasure_general (lo hi : ℝ) {eta : ℝ} (heta0 : 0 < eta)
    (heta1 : eta ≤ 1) (hdiff : hi - lo ≤ 4 * eta) :
    (∫ x in Set.Ioc (0 : ℝ) 1, ∫ y in Set.Ioc (0 : ℝ) 1,
      if lo < x * y ∧ x * y < hi then (1 : ℝ) else 0) ≤
      ((Real.log 2)⁻¹ + 4) * eta * Real.log (2 / eta) := by
  let g : ℝ → ℝ :=
    fun x ↦ ∫ y in Set.Ioc (0 : ℝ) 1, if lo < x * y ∧ x * y < hi then (1 : ℝ) else 0
  have hF_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ if lo < p.1 * p.2 ∧ p.1 * p.2 < hi then (1 : ℝ) else 0)
      (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1) :=
    integrableOn_indicator_Ioo_two (measurableSet_strip lo hi)
      _ _ measure_Ioc_lt_top measure_Ioc_lt_top
  have hg_int : IntegrableOn g (Set.Ioc 0 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hF_int
    exact hF_int.integral_prod_left
  have hg_iv : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hg_int
  have hsplit : (∫ x in Set.Ioc (0 : ℝ) 1, g x) =
      (∫ x in Set.Ioc (0 : ℝ) eta, g x) + (∫ x in Set.Ioc eta 1, g x) := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg_iv.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨heta0.le, heta1⟩))))
        (hg_iv.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨heta0.le, heta1⟩)))),
      intervalIntegral.integral_of_le heta0.le, intervalIntegral.integral_of_le heta1]
  have h1 : (∫ x in Set.Ioc (0 : ℝ) eta, g x) ≤ eta := by
    calc (∫ x in Set.Ioc (0 : ℝ) eta, g x)
        ≤ ∫ _ in Set.Ioc (0 : ℝ) eta, (1 : ℝ) :=
          setIntegral_mono_on (hg_int.mono_set (Set.Ioc_subset_Ioc_right heta1))
            (integrableOn_const (by simp)) measurableSet_Ioc
            fun x hx ↦ (strip_slice_bound lo hi x hx.1).trans (min_le_left _ _)
      _ = eta := by
          rw [setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def,
            Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal heta0.le]
  have h2 : (∫ x in Set.Ioc eta 1, g x) ≤ 4 * eta * Real.log (2 / eta) := by
    calc (∫ x in Set.Ioc eta 1, g x)
        ≤ ∫ x in Set.Ioc eta 1, (4 * eta) * x⁻¹ := by
          refine setIntegral_mono_on (hg_int.mono_set (Set.Ioc_subset_Ioc_left heta0.le))
            ((integrableOn_inv_Ioo heta0 heta1).congr_set_ae Ioo_ae_eq_Ioc.symm |>.const_mul
              (4 * eta)) measurableSet_Ioc fun x hx ↦ ?_
          have hx0 : 0 < x := heta0.trans hx.1
          refine (strip_slice_bound lo hi x hx0).trans ((min_le_right _ _).trans ?_)
          rw [max_le_iff]; refine ⟨by positivity, ?_⟩
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hdiff (by positivity)
      _ = 4 * eta * Real.log (1 / eta) := by
          rw [integral_const_mul, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
            integral_inv_Ioo heta0 heta1]
      _ ≤ 4 * eta * Real.log (2 / eta) := mul_le_mul_of_nonneg_left
          (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) heta0.le))
          (mul_nonneg (by positivity) heta0.le)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have heta_le : eta ≤ (Real.log 2)⁻¹ * eta * Real.log (2 / eta) := by
    calc eta = (Real.log 2)⁻¹ * eta * Real.log 2 := by field_simp [hlog2_pos.ne']
      _ ≤ (Real.log 2)⁻¹ * eta * Real.log (2 / eta) := mul_le_mul_of_nonneg_left
          (Real.log_le_log zero_lt_two ((le_div_iff₀ heta0).mpr (by linarith))) (by positivity)
  linarith

private lemma hyperbolaStripMeasure_Ioo (lo hi : ℝ) {eta : ℝ} (heta0 : 0 < eta)
    (heta1 : eta ≤ 1) (hdiff : hi - lo ≤ 4 * eta) :
    (∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1,
      if lo < x * y ∧ x * y < hi then (1 : ℝ) else 0) ≤
      ((Real.log 2)⁻¹ + 4) * eta * Real.log (2 / eta) := by
  simp_rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact hyperbolaStripMeasure_general lo hi heta0 heta1 hdiff

/-- Upper bound $I(\lambda; \eta) \ll \eta \log(2/\eta)$ on the measure of the hyperbola strip
$\{(x, y) \in (0, 1]^2 : \lambda - 2\eta < x y < \lambda + 2\eta\}$ for $\lambda \in [0, 2]$ and
$\eta \in (0, 1]$. -/
theorem hyperbolaStripMeasure_le :
    ∃ C : ℝ, 0 < C ∧ ∀ lam eta : ℝ, 0 ≤ lam → lam ≤ 2 → 0 < eta → eta ≤ 1 →
      (∫ x in Set.Ioc (0 : ℝ) 1, ∫ y in Set.Ioc (0 : ℝ) 1,
        if lam - 2 * eta < x * y ∧ x * y < lam + 2 * eta then (1 : ℝ) else 0) ≤
        C * eta * Real.log (2 / eta) :=
  ⟨(Real.log 2)⁻¹ + 4, by positivity, fun lam eta _ _ heta0 heta1 ↦
    hyperbolaStripMeasure_general (lam - 2 * eta) (lam + 2 * eta) heta0 heta1 (by linarith)⟩

private lemma addKernel_nonneg_and_le_min {lam α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 ≤ max 0 (min β lam - max 0 (lam - α)) ∧
      max 0 (min β lam - max 0 (lam - α)) ≤ min α β :=
  ⟨le_max_left _ _, max_le (le_min hα.le hβ.le)
    (le_min (by linarith [min_le_right β lam, le_max_right (0 : ℝ) (lam - α)])
      (by linarith [min_le_left β lam, le_max_left (0 : ℝ) (lam - α)]))⟩

private lemma diffKernel_nonneg_and_le_min {lam α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 ≤ max 0 (min α (β + lam) - max 0 lam) ∧
      max 0 (min α (β + lam) - max 0 lam) ≤ min α β :=
  ⟨le_max_left _ _, max_le (le_min hα.le hβ.le)
    (le_min (by linarith [min_le_left α (β + lam), le_max_left (0 : ℝ) lam])
      (by linarith [min_le_right α (β + lam), le_max_right (0 : ℝ) lam]))⟩

private lemma abs_max_zero_sub_le (u v : ℝ) : |max 0 u - max 0 v| ≤ |u - v| := by
  simp only [max_def, abs_le]
  split_ifs <;> constructor <;> linarith [le_abs_self (u - v), neg_abs_le (u - v)]

private lemma abs_min_left_sub_le (c u v : ℝ) : |min c u - min c v| ≤ |u - v| := by
  simp only [min_def, abs_le]
  split_ifs <;> constructor <;> linarith [le_abs_self (u - v), neg_abs_le (u - v)]

private lemma abs_addKernel_sub_le (z z' α β : ℝ) :
    |max 0 (min β z - max 0 (z - α)) - max 0 (min β z' - max 0 (z' - α))| ≤ 2 * |z - z'| := by
  refine (abs_max_zero_sub_le _ _).trans ?_
  rw [show (min β z - max 0 (z - α)) - (min β z' - max 0 (z' - α)) =
    (min β z - min β z') + -(max 0 (z - α) - max 0 (z' - α)) by ring]
  have h1 : |min β z - min β z'| ≤ |z - z'| := abs_min_left_sub_le β z z'
  have h2 : |max 0 (z - α) - max 0 (z' - α)| ≤ |z - z'| := by
    simpa [sub_sub_sub_cancel_right] using abs_max_zero_sub_le (z - α) (z' - α)
  have htri := abs_add_le (min β z - min β z') (-(max 0 (z - α) - max 0 (z' - α)))
  rw [abs_neg] at htri
  linarith

private lemma abs_diffKernel_sub_le (z z' α β : ℝ) :
    |max 0 (min α (β + z) - max 0 z) - max 0 (min α (β + z') - max 0 z')| ≤ 2 * |z - z'| := by
  refine (abs_max_zero_sub_le _ _).trans ?_
  rw [show (min α (β + z) - max 0 z) - (min α (β + z') - max 0 z') =
    (min α (β + z) - min α (β + z')) + -(max 0 z - max 0 z') by ring]
  have h1 : |min α (β + z) - min α (β + z')| ≤ |z - z'| := by
    simpa [add_sub_add_left_eq_sub] using abs_min_left_sub_le α (β + z) (β + z')
  have h2 : |max 0 z - max 0 z'| ≤ |z - z'| := abs_max_zero_sub_le z z'
  have htri := abs_add_le (min α (β + z) - min α (β + z')) (-(max 0 z - max 0 z'))
  rw [abs_neg] at htri
  linarith

private lemma min_div_mul_le_rpow {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    min α β / (α * β) ≤ α ^ (-1 / 2 : ℝ) * β ^ (-1 / 2 : ℝ) := by
  rw [← abs_of_nonneg (div_nonneg (le_min hα.le hβ.le) (mul_pos hα hβ).le),
    ← abs_of_nonneg (by positivity : (0 : ℝ) ≤ α ^ (-1 / 2 : ℝ) * β ^ (-1 / 2 : ℝ)), ← sq_le_sq]
  have hmin_sq : (min α β) ^ 2 ≤ α * β := by
    nlinarith [min_le_left α β, min_le_right α β, le_min hα.le hβ.le]
  have hsq1 : (min α β / (α * β)) ^ 2 ≤ (α * β)⁻¹ := by
    rw [div_pow]; exact (div_le_div_of_nonneg_right hmin_sq (by positivity)).trans_eq
      (by rw [sq]; field_simp [hα.ne', hβ.ne'])
  have hsq2 : (α ^ (-1 / 2 : ℝ) * β ^ (-1 / 2 : ℝ)) ^ 2 = (α * β)⁻¹ := by
    rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hα.le, ← Real.rpow_mul hβ.le]
    norm_num; rw [Real.rpow_neg_one, Real.rpow_neg_one]; field_simp [hα.ne', hβ.ne']
  exact hsq1.trans_eq hsq2.symm

private lemma integrableOn_kernel_div {G : ℝ → ℝ → ℝ}
    (hG_meas : Measurable (Function.uncurry G))
    (hG_bound : ∀ α β : ℝ, 0 < α → 0 < β → 0 ≤ G α β ∧ G α β ≤ min α β) :
    IntegrableOn (fun p : ℝ × ℝ ↦ G p.1 p.2 / (p.1 * p.2))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  have hprod : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 ^ (-1 / 2 : ℝ) * p.2 ^ (-1 / 2 : ℝ))
      (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integrableOn_rpow_neg_half zero_le_one).mul_prod (integrableOn_rpow_neg_half zero_le_one)
  refine hprod.mono' (hG_meas.div (measurable_fst.mul measurable_snd)).aestronglyMeasurable ?_
  rw [ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)]
  refine ae_of_all _ fun ⟨α, β⟩ ⟨hα, hβ⟩ ↦ ?_
  obtain ⟨h0, hmin⟩ := hG_bound α β hα.1 hβ.1
  rw [Real.norm_of_nonneg (div_nonneg h0 (mul_pos hα.1 hβ.1).le)]
  exact (div_le_div_of_nonneg_right hmin (mul_pos hα.1 hβ.1).le).trans
    (min_div_mul_le_rpow hα.1 hβ.1)

private lemma density_le_four {G : ℝ → ℝ → ℝ}
    (hG_meas : Measurable (Function.uncurry G))
    (hG_bound : ∀ α β : ℝ, 0 < α → 0 < β → 0 ≤ G α β ∧ G α β ≤ min α β) :
    0 ≤ (∫ α in Set.Ioo (0 : ℝ) 1, ∫ β in Set.Ioo (0 : ℝ) 1, G α β / (α * β)) ∧
      (∫ α in Set.Ioo (0 : ℝ) 1, ∫ β in Set.Ioo (0 : ℝ) 1, G α β / (α * β)) ≤ 4 := by
  refine ⟨setIntegral_Ioo_two_nonneg fun α hα β hβ ↦
    div_nonneg (hG_bound α β hα.1 hβ.1).1 (mul_pos hα.1 hβ.1).le, ?_⟩
  have hf_int : Integrable (fun p : ℝ × ℝ ↦ G p.1 p.2 / (p.1 * p.2))
      ((volume.restrict (Set.Ioo 0 1)).prod (volume.restrict (Set.Ioo 0 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact integrableOn_kernel_div hG_meas hG_bound
  rw [← integral_prod (fun p : ℝ × ℝ ↦ G p.1 p.2 / (p.1 * p.2)) hf_int,
    Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hle : (∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, G p.1 p.2 / (p.1 * p.2)) ≤
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, p.1 ^ (-1 / 2 : ℝ) * p.2 ^ (-1 / 2 : ℝ) :=
    setIntegral_mono_on (integrableOn_kernel_div hG_meas hG_bound)
      (by rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact (integrableOn_rpow_neg_half zero_le_one).mul_prod
            (integrableOn_rpow_neg_half zero_le_one))
      (measurableSet_Ioo.prod measurableSet_Ioo) fun ⟨α, β⟩ ⟨hα, hβ⟩ ↦
      (div_le_div_of_nonneg_right (hG_bound α β hα.1 hβ.1).2 (mul_pos hα.1 hβ.1).le).trans
        (min_div_mul_le_rpow hα.1 hβ.1)
  rw [Measure.volume_eq_prod,
    setIntegral_prod_mul (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) (fun y : ℝ ↦ y ^ (-1 / 2 : ℝ)),
    integral_rpow_neg_half zero_le_one, ← Measure.volume_eq_prod] at hle
  norm_num at hle; linarith

private lemma trunc_sub_density_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : ℝ → ℝ → ℝ),
      Measurable (Function.uncurry G) →
      (∀ α β : ℝ, 0 < α → 0 < β → 0 ≤ G α β ∧ G α β ≤ min α β) →
      ∀ eta : ℝ, 0 < eta → eta ≤ 1 →
        |(∫ α in Set.Ioo eta 1, ∫ β in Set.Ioo eta 1, G α β / (α * β)) -
          (∫ α in Set.Ioo (0 : ℝ) 1, ∫ β in Set.Ioo (0 : ℝ) 1, G α β / (α * β))| ≤
          C * eta * (Real.log (2 / eta)) ^ 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨4 / (Real.log 2) ^ 2 + 2 / Real.log 2, by positivity,
    fun G hG_meas hG_bound eta heta0 heta1 ↦ ?_⟩
  let f : ℝ → ℝ → ℝ := fun α β ↦ G α β / (α * β)
  have hf_int : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :=
    integrableOn_kernel_div hG_meas hG_bound
  have hf_int' : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2)
      ((volume.restrict (Set.Ioo 0 1)).prod (volume.restrict (Set.Ioo 0 1))) := by
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hf_int
  have hsplit_inner : ∀ S : Set ℝ, S ⊆ Set.Ioo 0 1 →
      (∫ α in S, ∫ β in Set.Ioo (0 : ℝ) 1, f α β) =
        (∫ α in S, ∫ β in Set.Ioo (0 : ℝ) eta, f α β) +
          (∫ α in S, ∫ β in Set.Ioo eta 1, f α β) := fun S hS ↦ by
    rw [integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hS hf_int'.prod_right_ae).mono
      fun _ hα ↦ setIntegral_Ioo_split heta0.le heta1 hα)]
    have hp1 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (S ×ˢ Set.Ioo 0 eta) :=
      hf_int.mono_set (Set.prod_mono hS (Set.Ioo_subset_Ioo_right heta1))
    have hp2 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (S ×ˢ Set.Ioo eta 1) :=
      hf_int.mono_set (Set.prod_mono hS (Set.Ioo_subset_Ioo_left heta0.le))
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hp1 hp2
    exact integral_add hp1.integral_prod_left hp2.integral_prod_left
  have hJ_eq : (∫ α in Set.Ioo (0 : ℝ) 1, ∫ β in Set.Ioo (0 : ℝ) 1, f α β) -
      (∫ α in Set.Ioo eta 1, ∫ β in Set.Ioo eta 1, f α β) =
      ((∫ α in Set.Ioo (0 : ℝ) eta, ∫ β in Set.Ioo (0 : ℝ) eta, f α β) +
        (∫ α in Set.Ioo (0 : ℝ) eta, ∫ β in Set.Ioo eta 1, f α β)) +
        (∫ α in Set.Ioo eta 1, ∫ β in Set.Ioo (0 : ℝ) eta, f α β) := by
    rw [setIntegral_Ioo_split heta0.le heta1 hf_int'.integral_prod_left,
      hsplit_inner (Set.Ioo eta 1) (Set.Ioo_subset_Ioo_left heta0.le),
      hsplit_inner (Set.Ioo 0 eta) (Set.Ioo_subset_Ioo_right heta1)]; ring
  have hb_strip : ∀ (a b c d : ℝ), Set.Ioo a b ⊆ Set.Ioo 0 1 → Set.Ioo c d ⊆ Set.Ioo 0 1 →
      ∀ (g₁ g₂ : ℝ → ℝ), IntegrableOn g₁ (Set.Ioo a b) → IntegrableOn g₂ (Set.Ioo c d) →
      (∀ α ∈ Set.Ioo a b, ∀ β ∈ Set.Ioo c d, f α β ≤ g₁ α * g₂ β) →
      (∫ α in Set.Ioo a b, ∫ β in Set.Ioo c d, f α β) ≤
        (∫ α in Set.Ioo a b, g₁ α) * (∫ β in Set.Ioo c d, g₂ β) := by
    intro a b c d hS₁ hS₂ g₁ g₂ hg₁ hg₂ hpt
    have hp : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Ioo a b ×ˢ Set.Ioo c d) :=
      hf_int.mono_set (Set.prod_mono hS₁ hS₂)
    have hp' : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2)
        ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo c d))) := by
      rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hp
    rw [← integral_prod (fun p : ℝ × ℝ ↦ f p.1 p.2) hp', Measure.prod_restrict,
      ← Measure.volume_eq_prod]
    have hle : (∫ p in Set.Ioo a b ×ˢ Set.Ioo c d, f p.1 p.2) ≤
        ∫ p in Set.Ioo a b ×ˢ Set.Ioo c d, g₁ p.1 * g₂ p.2 :=
      setIntegral_mono_on hp (by rw [IntegrableOn, Measure.volume_eq_prod,
        ← Measure.prod_restrict]; exact hg₁.mul_prod hg₂)
        (measurableSet_Ioo.prod measurableSet_Ioo) fun ⟨α, β⟩ ⟨hα, hβ⟩ ↦ hpt α hα β hβ
    rwa [Measure.volume_eq_prod, setIntegral_prod_mul] at hle
  have hvol_eta := setIntegral_Ioo_one_zero heta0.le
  have h_sq : (∫ α in Set.Ioo (0 : ℝ) eta, ∫ β in Set.Ioo (0 : ℝ) eta, f α β) ≤ 4 * eta := by
    have h := hb_strip 0 eta 0 eta (Set.Ioo_subset_Ioo_right heta1)
      (Set.Ioo_subset_Ioo_right heta1) (fun x ↦ x ^ (-1 / 2 : ℝ)) (fun x ↦ x ^ (-1 / 2 : ℝ))
      (integrableOn_rpow_neg_half heta0.le) (integrableOn_rpow_neg_half heta0.le) fun α hα β hβ ↦
      (div_le_div_of_nonneg_right (hG_bound α β hα.1 hβ.1).2 (mul_pos hα.1 hβ.1).le).trans
        (min_div_mul_le_rpow hα.1 hβ.1)
    rw [integral_rpow_neg_half heta0.le] at h
    calc (∫ α in Set.Ioo (0 : ℝ) eta, ∫ β in Set.Ioo (0 : ℝ) eta, f α β)
        ≤ 4 * (eta ^ (1 / 2 : ℝ) * eta ^ (1 / 2 : ℝ)) := by linarith
      _ = 4 * eta := by rw [← Real.rpow_add heta0]; norm_num
  have hb1 : (∫ α in Set.Ioo (0 : ℝ) eta, ∫ β in Set.Ioo eta 1, f α β) ≤
      eta * Real.log (1 / eta) := by
    have h := hb_strip 0 eta eta 1 (Set.Ioo_subset_Ioo_right heta1)
      (Set.Ioo_subset_Ioo_left heta0.le) (fun _ ↦ 1) (fun β ↦ β⁻¹)
      (integrableOn_const (by simp [Real.volume_Ioo])) (integrableOn_inv_Ioo heta0 heta1)
      fun α hα β hβ ↦
        (div_le_div_of_nonneg_right (le_trans (hG_bound α β hα.1 (heta0.trans hβ.1)).2
          (min_le_left α β)) (mul_pos hα.1 (heta0.trans hβ.1)).le).trans_eq
          (by field_simp [hα.1.ne', (heta0.trans hβ.1).ne'])
    rwa [hvol_eta, integral_inv_Ioo heta0 heta1] at h
  have hb2 : (∫ α in Set.Ioo eta 1, ∫ β in Set.Ioo (0 : ℝ) eta, f α β) ≤
      eta * Real.log (1 / eta) := by
    have h := hb_strip eta 1 0 eta (Set.Ioo_subset_Ioo_left heta0.le)
      (Set.Ioo_subset_Ioo_right heta1) (fun α ↦ α⁻¹) (fun _ ↦ 1)
      (integrableOn_inv_Ioo heta0 heta1) (integrableOn_const (by simp [Real.volume_Ioo]))
      fun α hα β hβ ↦
        (div_le_div_of_nonneg_right (le_trans (hG_bound α β (heta0.trans hα.1) hβ.1).2
          (min_le_right α β)) (mul_pos (heta0.trans hα.1) hβ.1).le).trans_eq
          (by field_simp [(heta0.trans hα.1).ne', hβ.1.ne'])
    rwa [integral_inv_Ioo heta0 heta1, hvol_eta, mul_comm] at h
  have hnonneg : 0 ≤ (∫ α in Set.Ioo (0 : ℝ) 1, ∫ β in Set.Ioo (0 : ℝ) 1, f α β) -
      (∫ α in Set.Ioo eta 1, ∫ β in Set.Ioo eta 1, f α β) := by
    rw [hJ_eq]; refine add_nonneg (add_nonneg
      (setIntegral_Ioo_two_nonneg fun α hα β hβ ↦
        div_nonneg (hG_bound α β hα.1 hβ.1).1 (mul_pos hα.1 hβ.1).le)
      (setIntegral_Ioo_two_nonneg fun α hα β hβ ↦
        div_nonneg (hG_bound α β hα.1 (heta0.trans hβ.1)).1 (mul_pos hα.1 (heta0.trans hβ.1)).le))
      (setIntegral_Ioo_two_nonneg fun α hα β hβ ↦
        div_nonneg (hG_bound α β (heta0.trans hα.1) hβ.1).1 (mul_pos (heta0.trans hα.1) hβ.1).le)
  rw [abs_sub_comm, abs_of_nonneg hnonneg, hJ_eq]
  have hlog2_le : Real.log 2 ≤ Real.log (2 / eta) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ heta0).mpr (by linarith))
  have h1_bound : 4 * eta ≤ (4 / (Real.log 2) ^ 2) * eta * (Real.log (2 / eta)) ^ 2 := by
    calc 4 * eta = (4 / (Real.log 2) ^ 2) * eta * (Real.log 2) ^ 2 := by field_simp [hlog2_pos.ne']
      _ ≤ (4 / (Real.log 2) ^ 2) * eta * (Real.log (2 / eta)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2_pos.le hlog2_le 2) (by positivity)
  have h2_bound := mul_le_mul_of_nonneg_left (eta_log_le_eta_log_sq heta0 heta1) zero_le_two
  rw [div_eq_mul_inv (2 : ℝ)]; linarith

private lemma scale_unit_square {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (F : ℝ → ℝ → ℝ) :
    (∫ x₂ in Set.Ioo (0 : ℝ) 1, ∫ x₃ in Set.Ioo (0 : ℝ) 1, F (a * x₃) (b * x₂)) =
      (a * b)⁻¹ * ∫ v in Set.Ioo (0 : ℝ) b, ∫ u in Set.Ioo (0 : ℝ) a, F u v := by
  have h1 : ∀ x₂ : ℝ, (∫ x₃ in Set.Ioo (0 : ℝ) 1, F (a * x₃) (b * x₂)) =
      a⁻¹ * ∫ u in Set.Ioo (0 : ℝ) a, F u (b * x₂) := fun x₂ ↦ by
    simp_rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le ha.le]
    have hs := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := fun u ↦ F u (b * x₂)) a
    rw [mul_zero, mul_one] at hs; rw [← hs, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  simp_rw [h1, integral_const_mul]
  have h2 : (∫ x₂ in Set.Ioo (0 : ℝ) 1, ∫ u in Set.Ioo (0 : ℝ) a, F u (b * x₂)) =
      b⁻¹ * ∫ v in Set.Ioo (0 : ℝ) b, ∫ u in Set.Ioo (0 : ℝ) a, F u v := by
    simp_rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le hb.le]
    have hs := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := fun v ↦ ∫ u in (0 : ℝ)..a, F u v) b
    simp_rw [mul_zero, mul_one, intervalIntegral.integral_of_le ha.le] at hs
    rw [← hs, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  rw [h2, ← mul_assoc, ← mul_inv]

private lemma inner_shift_swap {a b lam eta : ℝ} (F : ℝ → ℝ → ℝ) (lo hi : ℝ → ℝ)
    (hlo_m : Measurable lo) (hhi_m : Measurable hi)
    (hsub : ∀ z, Set.Ioo (lo z) (hi z) ⊆ Set.Ioo 0 b)
    (htrans : ∀ v ∈ Set.Ioo (0 : ℝ) b,
      (∫ u in Set.Ioo (0 : ℝ) a, F u v) =
        ∫ z in Set.Ioo (lam - eta) (lam + eta),
          if v ∈ Set.Ioo (lo z) (hi z) then (1 : ℝ) else 0) :
    (∫ v in Set.Ioo (0 : ℝ) b, ∫ u in Set.Ioo (0 : ℝ) a, F u v) =
      ∫ z in Set.Ioo (lam - eta) (lam + eta), max 0 (hi z - lo z) := by
  rw [setIntegral_congr_fun measurableSet_Ioo htrans]
  have hF_int : Integrable (fun p : ℝ × ℝ ↦
      if p.1 ∈ Set.Ioo (lo p.2) (hi p.2) then (1 : ℝ) else 0)
      ((volume.restrict (Set.Ioo 0 b)).prod
        (volume.restrict (Set.Ioo (lam - eta) (lam + eta)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact integrableOn_indicator_Ioo_two
      ((measurableSet_lt (hlo_m.comp measurable_snd) measurable_fst).inter
        (measurableSet_lt measurable_fst (hhi_m.comp measurable_snd)))
      _ _ measure_Ioo_lt_top measure_Ioo_lt_top
  rw [integral_integral_swap hF_int]
  refine setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
  have heq : (fun v : ℝ ↦ if v ∈ Set.Ioo (lo z) (hi z) then (1 : ℝ) else 0) =
      Set.indicator (Set.Ioo (lo z) (hi z)) (fun _ ↦ (1 : ℝ)) := by ext v; simp [Set.indicator]
  rw [heq, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_self_of_subset_right (hsub z),
    setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal', max_comm _ 0]

private lemma inner_add_approx_eq {a b lam eta : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x₂ in Set.Ioo (0 : ℝ) 1, ∫ x₃ in Set.Ioo (0 : ℝ) 1,
      if |a * x₃ + b * x₂ - lam| < eta then (1 : ℝ) else 0) =
      (a * b)⁻¹ * ∫ z in Set.Ioo (lam - eta) (lam + eta), max 0 (min b z - max 0 (z - a)) := by
  rw [scale_unit_square ha hb (fun u v ↦ if |u + v - lam| < eta then (1 : ℝ) else 0)]; congr 1
  refine inner_shift_swap _ (fun z ↦ max 0 (z - a)) (fun z ↦ min b z)
    (measurable_const.max (measurable_id.sub measurable_const)) (measurable_const.min measurable_id)
    (fun z v hv ↦ ⟨lt_of_le_of_lt (le_max_left 0 (z - a)) hv.1,
      lt_of_lt_of_le hv.2 (min_le_left b z)⟩) (fun v hv ↦ ?_)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha.le]
  have hc := intervalIntegral.integral_comp_add_right
    (f := fun z ↦ if |z - lam| < eta then (1 : ℝ) else 0) v (a := (0 : ℝ)) (b := a)
  rw [zero_add] at hc
  rw [hc, intervalIntegral.integral_of_le (by linarith),
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (a + v)] with z hzav
  have h2_iff : lam - eta < z ∧ z < lam + eta ↔ |z - lam| < eta :=
    ⟨fun h ↦ abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩,
      fun h ↦ ⟨by linarith [(abs_sub_lt_iff.mp h).2], by linarith [(abs_sub_lt_iff.mp h).1]⟩⟩
  simp only [Set.indicator_apply, Set.mem_Ioc, Set.mem_Ioo, h2_iff]
  by_cases h2 : |z - lam| < eta
  · simp only [h2, ↓reduceIte]
    split_ifs with h1 h3 h3'
    · rfl
    · exact False.elim (h3 ⟨max_lt hv.1 (by linarith [lt_of_le_of_ne h1.2 hzav]),
        lt_min hv.2 h1.1⟩)
    · exact False.elim (h1 ⟨(lt_min_iff.mp h3'.2).2, by linarith [(max_lt_iff.mp h3'.1).2]⟩)
    · rfl
  · simp only [h2, ↓reduceIte, ite_self]

private lemma inner_diff_approx_eq {a b lam eta : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x₂ in Set.Ioo (0 : ℝ) 1, ∫ x₃ in Set.Ioo (0 : ℝ) 1,
      if |a * x₃ - b * x₂ - lam| < eta then (1 : ℝ) else 0) =
      (a * b)⁻¹ * ∫ z in Set.Ioo (lam - eta) (lam + eta), max 0 (min a (b + z) - max 0 z) := by
  rw [scale_unit_square ha hb (fun u v ↦ if |u - v - lam| < eta then (1 : ℝ) else 0)]; congr 1
  have hswap_mm : ∀ z, max 0 (min a (b + z) - max 0 z) = max 0 (min b (a - z) - max 0 (-z)) := by
    intro z; simp only [max_def, min_def]; split_ifs <;> linarith
  simp_rw [hswap_mm]
  refine inner_shift_swap _ (fun z ↦ max 0 (-z)) (fun z ↦ min b (a - z))
    (measurable_const.max measurable_neg)
    (measurable_const.min (measurable_const.sub measurable_id))
    (fun z v hv ↦ ⟨lt_of_le_of_lt (le_max_left 0 (-z)) hv.1,
      lt_of_lt_of_le hv.2 (min_le_left b (a - z))⟩) (fun v hv ↦ ?_)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha.le]
  have hc := intervalIntegral.integral_comp_sub_right
    (f := fun z ↦ if |z - lam| < eta then (1 : ℝ) else 0) v (a := (0 : ℝ)) (b := a)
  rw [zero_sub] at hc
  rw [hc, intervalIntegral.integral_of_le (by linarith),
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (a - v)] with z hzav
  have h2_iff : lam - eta < z ∧ z < lam + eta ↔ |z - lam| < eta :=
    ⟨fun h ↦ abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩,
      fun h ↦ ⟨by linarith [(abs_sub_lt_iff.mp h).2], by linarith [(abs_sub_lt_iff.mp h).1]⟩⟩
  simp only [Set.indicator_apply, Set.mem_Ioc, Set.mem_Ioo, h2_iff]
  by_cases h2 : |z - lam| < eta
  · simp only [h2, ↓reduceIte]
    split_ifs with h1 h3 h3'
    · rfl
    · exact False.elim (h3 ⟨max_lt hv.1 (by linarith [h1.1]),
        lt_min hv.2 (by linarith [lt_of_le_of_ne h1.2 hzav])⟩)
    · exact False.elim (h1 ⟨by linarith [(max_lt_iff.mp h3'.1).2],
        by linarith [(lt_min_iff.mp h3'.2).2]⟩)
    · rfl
  · simp only [h2, ↓reduceIte, ite_self]

private lemma strip_split_bound {P : ℝ → ℝ → ℝ → ℝ → Prop}
    [∀ x₀ x₁ x₂ x₃, Decidable (P x₀ x₁ x₂ x₃)]
    (hP_meas : MeasurableSet {x : Fin 4 → ℝ | P (x 0) (x 1) (x 2) (x 3)})
    {eta : ℝ} (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (h1 : ∃ lo₁ hi₁ : ℝ, hi₁ - lo₁ ≤ 4 * eta ∧
      ∀ x₀ x₁ x₂ x₃ : ℝ, x₀ ∈ Set.Ioo 0 eta → x₁ ∈ Set.Ioo 0 1 →
        x₂ ∈ Set.Ioo 0 1 → x₃ ∈ Set.Ioo 0 1 → P x₀ x₁ x₂ x₃ →
        lo₁ < x₁ * x₂ ∧ x₁ * x₂ < hi₁)
    (h2 : ∃ lo₂ hi₂ : ℝ, hi₂ - lo₂ ≤ 4 * eta ∧
      ∀ x₀ x₁ x₂ x₃ : ℝ, x₀ ∈ Set.Ioo eta 1 → x₁ ∈ Set.Ioo 0 eta →
        x₂ ∈ Set.Ioo 0 1 → x₃ ∈ Set.Ioo 0 1 → P x₀ x₁ x₂ x₃ →
        lo₂ < x₀ * x₃ ∧ x₀ * x₃ < hi₂) :
    |(2 * eta)⁻¹ * (∫ x in Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Ioo (0 : ℝ) 1),
        if P (x 0) (x 1) (x 2) (x 3) then (1 : ℝ) else 0) -
      (2 * eta)⁻¹ * ∫ x₀ in Set.Ioo eta 1, ∫ x₁ in Set.Ioo eta 1,
        ∫ x₂ in Set.Ioo (0 : ℝ) 1, ∫ x₃ in Set.Ioo (0 : ℝ) 1,
          if P x₀ x₁ x₂ x₃ then (1 : ℝ) else 0| ≤
      ((Real.log 2)⁻¹ + 4) * eta * Real.log (2 / eta) := by
  let F : ℝ → ℝ → ℝ → ℝ → ℝ := fun x₀ x₁ x₂ x₃ ↦ if P x₀ x₁ x₂ x₃ then 1 else 0
  let g : ℝ → ℝ → ℝ :=
    fun x₀ x₁ ↦ ∫ x₂ in Set.Ioo (0 : ℝ) 1, ∫ x₃ in Set.Ioo (0 : ℝ) 1, F x₀ x₁ x₂ x₃
  let U : Fin 4 → Set ℝ := fun _ ↦ Set.Ioo 0 1
  have hbox := setIntegral_pi_four_box U
    (integrableOn_indicator_box hP_meas U fun _ ↦ measure_Ioo_lt_top)
  dsimp only [U] at hbox
  have hF_meas4 : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ F q.1.1 q.1.2 q.2.1 q.2.2) := by
    have hv : Measurable
        (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (![q.1.1, q.1.2, q.2.1, q.2.2] : Fin 4 → ℝ)) :=
      Measurable.of_eval fun i ↦ by fin_cases i <;> fun_prop
    exact Measurable.ite (hP_meas.preimage hv) measurable_const measurable_const
  have hF_int_row : ∀ x₀ x₁, Integrable (fun r : ℝ × ℝ ↦ F x₀ x₁ r.1 r.2)
      ((volume.restrict (Set.Ioo 0 1)).prod (volume.restrict (Set.Ioo 0 1))) := fun x₀ x₁ ↦ by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact IntegrableOn.of_bound
      (by rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top)
      (hF_meas4.comp ((measurable_const (a := (x₀, x₁))).prodMk measurable_id)).aestronglyMeasurable
      1 (ae_of_all _ fun r ↦ by dsimp only [F]; rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hg_meas : Measurable (Function.uncurry g) := by
    have hg_eq : Function.uncurry g = fun p : ℝ × ℝ ↦
        ∫ r in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, F p.1 p.2 r.1 r.2 := by
      ext ⟨x₀, x₁⟩; dsimp only [Function.uncurry, g]
      rw [← integral_prod _ (hF_int_row x₀ x₁), Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hg_eq]; exact hF_meas4.stronglyMeasurable.integral_prod_right.measurable
  have hg_nonneg : ∀ x₀ x₁, 0 ≤ g x₀ x₁ := fun _ _ ↦
    setIntegral_Ioo_two_nonneg fun _ _ _ _ ↦ by dsimp only [F]; split_ifs <;> norm_num
  have hg_le_one : ∀ x₀ x₁, g x₀ x₁ ≤ 1 := fun x₀ x₁ ↦ by
    have hnorm := norm_integral_le_of_norm_le_const
      (μ := (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)))
      (f := fun r : ℝ × ℝ ↦ F x₀ x₁ r.1 r.2) (C := 1)
      (ae_of_all _ fun _ ↦ by dsimp only [F]; rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
    rw [integral_prod _ (hF_int_row x₀ x₁)] at hnorm
    change ‖g x₀ x₁‖ ≤ _ at hnorm
    rw [Real.norm_of_nonneg (hg_nonneg x₀ x₁), MeasureTheory.measureReal_def,
      ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Real.volume_Ioo] at hnorm
    simpa using hnorm
  have hg_int_row : ∀ x₀ S, volume S < ⊤ → IntegrableOn (g x₀) S := fun x₀ S hS ↦
    IntegrableOn.of_bound hS
      (hg_meas.comp ((measurable_const (a := x₀)).prodMk measurable_id)).aestronglyMeasurable 1
      (ae_of_all _ fun x₁ ↦ by rw [Real.norm_of_nonneg (hg_nonneg x₀ x₁)]; exact hg_le_one x₀ x₁)
  have hg_int_on : IntegrableOn (fun p : ℝ × ℝ ↦ g p.1 p.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    IntegrableOn.of_bound
      (by rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top)
      hg_meas.aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (hg_nonneg p.1 p.2)]; exact hg_le_one p.1 p.2)
  have hg_int : Integrable (fun p : ℝ × ℝ ↦ g p.1 p.2)
      ((volume.restrict (Set.Ioo 0 1)).prod (volume.restrict (Set.Ioo 0 1))) := by
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hg_int_on
  have hslice_le : ∀ {x₀ x₁ : ℝ} {Q : ℝ → ℝ → ℝ},
      Measurable (Function.uncurry Q) →
      (∀ x₂ x₃, 0 ≤ Q x₂ x₃ ∧ Q x₂ x₃ ≤ 1) →
      (∀ x₂ ∈ Set.Ioo (0 : ℝ) 1, ∀ x₃ ∈ Set.Ioo (0 : ℝ) 1, F x₀ x₁ x₂ x₃ ≤ Q x₂ x₃) →
      g x₀ x₁ ≤ ∫ x₂ in Set.Ioo (0 : ℝ) 1, ∫ x₃ in Set.Ioo (0 : ℝ) 1, Q x₂ x₃ := by
    intro x₀ x₁ Q hQm hQb hQ
    have hQ_int : Integrable (fun r : ℝ × ℝ ↦ Q r.1 r.2)
        ((volume.restrict (Set.Ioo 0 1)).prod (volume.restrict (Set.Ioo 0 1))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact IntegrableOn.of_bound
        (by rw [Measure.volume_eq_prod, Measure.prod_prod]
            exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top)
        hQm.aestronglyMeasurable 1
        (ae_of_all _ fun r ↦ by rw [Real.norm_of_nonneg (hQb r.1 r.2).1]; exact (hQb r.1 r.2).2)
    refine setIntegral_mono_on (hF_int_row x₀ x₁).integral_prod_left
      hQ_int.integral_prod_left measurableSet_Ioo fun x₂ hx₂ ↦ ?_
    refine setIntegral_mono_on (IntegrableOn.of_bound measure_Ioo_lt_top
      (hF_meas4.comp ((measurable_const (a := (x₀, x₁))).prodMk
        ((measurable_const (a := x₂)).prodMk measurable_id))).aestronglyMeasurable 1
      (ae_of_all _ fun x₃ ↦ by dsimp only [F]; rw [Real.norm_eq_abs]; split_ifs <;> norm_num))
      (IntegrableOn.of_bound measure_Ioo_lt_top
        (hQm.comp ((measurable_const (a := x₂)).prodMk measurable_id)).aestronglyMeasurable 1
        (ae_of_all _ fun x₃ ↦ by rw [Real.norm_of_nonneg (hQb x₂ x₃).1]; exact (hQb x₂ x₃).2))
      measurableSet_Ioo fun x₃ hx₃ ↦ hQ x₂ hx₂ x₃ hx₃
  have hsplit : (∫ x₀ in Set.Ioo (0 : ℝ) 1, ∫ x₁ in Set.Ioo (0 : ℝ) 1, g x₀ x₁) -
      (∫ x₀ in Set.Ioo eta 1, ∫ x₁ in Set.Ioo eta 1, g x₀ x₁) =
      (∫ x₀ in Set.Ioo (0 : ℝ) eta, ∫ x₁ in Set.Ioo (0 : ℝ) 1, g x₀ x₁) +
        (∫ x₀ in Set.Ioo eta 1, ∫ x₁ in Set.Ioo (0 : ℝ) eta, g x₀ x₁) := by
    rw [setIntegral_Ioo_split heta0.le heta1 hg_int.integral_prod_left]
    simp_rw [setIntegral_Ioo_split heta0.le heta1 (hg_int_row _ _ measure_Ioo_lt_top)]
    have hp1 : IntegrableOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Ioo eta 1 ×ˢ Set.Ioo 0 eta) :=
      hg_int_on.mono_set (Set.prod_mono (Set.Ioo_subset_Ioo_left heta0.le)
        (Set.Ioo_subset_Ioo_right heta1))
    have hp2 : IntegrableOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Ioo eta 1 ×ˢ Set.Ioo eta 1) :=
      hg_int_on.mono_set (Set.prod_mono (Set.Ioo_subset_Ioo_left heta0.le)
        (Set.Ioo_subset_Ioo_left heta0.le))
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hp1 hp2
    rw [integral_add hp1.integral_prod_left hp2.integral_prod_left]; ring
  obtain ⟨lo₁, hi₁, hdiff₁, hs₁⟩ := h1; obtain ⟨lo₂, hi₂, hdiff₂, hs₂⟩ := h2
  let C_hyp : ℝ := (Real.log 2)⁻¹ + 4
  have hvol_one := volume_real_Ioo_zero zero_le_one
  have hvol_eta := volume_real_Ioo_zero heta0.le
  have hB₁_le : (∫ x₀ in Set.Ioo (0 : ℝ) eta, ∫ x₁ in Set.Ioo (0 : ℝ) 1, g x₀ x₁) ≤
      eta * (C_hyp * eta * Real.log (2 / eta)) := by
    have h12 : Integrable (fun p : ℝ × ℝ ↦ if lo₁ < p.1 * p.2 ∧ p.1 * p.2 < hi₁
        then (1 : ℝ) else 0)
        ((volume.restrict (Set.Ioo 0 1)).prod (volume.restrict (Set.Ioo 0 1))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact integrableOn_indicator_Ioo_two (measurableSet_strip lo₁ hi₁) _ _
        measure_Ioo_lt_top measure_Ioo_lt_top
    have hp_0eta : Integrable (fun p : ℝ × ℝ ↦ g p.1 p.2)
        ((volume.restrict (Set.Ioo 0 eta)).prod (volume.restrict (Set.Ioo 0 1))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hg_int_on.mono_set (Set.prod_mono (Set.Ioo_subset_Ioo_right heta1) Subset.rfl)
    calc (∫ x₀ in Set.Ioo (0 : ℝ) eta, ∫ x₁ in Set.Ioo (0 : ℝ) 1, g x₀ x₁)
        ≤ ∫ _ in Set.Ioo (0 : ℝ) eta, (C_hyp * eta * Real.log (2 / eta)) := by
          refine setIntegral_mono_on hp_0eta.integral_prod_left
            (integrableOn_const (by simp [Real.volume_Ioo])) measurableSet_Ioo fun x₀ hx₀ ↦ ?_
          refine (setIntegral_mono_on (hg_int_row x₀ _ measure_Ioo_lt_top)
            h12.integral_prod_left measurableSet_Ioo fun x₁ hx₁ ↦ ?_).trans
            (hyperbolaStripMeasure_Ioo lo₁ hi₁ heta0 heta1 hdiff₁)
          have hQm : Measurable (Function.uncurry
              (fun x₂ _ : ℝ ↦ if lo₁ < x₁ * x₂ ∧ x₁ * x₂ < hi₁ then (1 : ℝ) else 0)) :=
            Measurable.ite
              (((measurableSet_lt measurable_const (measurable_const.mul measurable_id)).inter
                (measurableSet_lt (measurable_const.mul measurable_id) measurable_const)).preimage
                measurable_fst) measurable_const measurable_const
          refine (hslice_le hQm (fun _ _ ↦ by split_ifs <;> norm_num)
            fun x₂ hx₂ x₃ hx₃ ↦ ?_).trans_eq
            (by simp_rw [setIntegral_const, smul_eq_mul, hvol_one, one_mul])
          dsimp only [F]; split_ifs with hp hq
          · exact le_rfl
          · exact False.elim (hq (hs₁ x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃ hp))
          · norm_num
          · exact le_rfl
      _ = eta * (C_hyp * eta * Real.log (2 / eta)) := by
          rw [setIntegral_const, smul_eq_mul, hvol_eta]
  have hB₂_le : (∫ x₀ in Set.Ioo eta 1, ∫ x₁ in Set.Ioo (0 : ℝ) eta, g x₀ x₁) ≤
      eta * (C_hyp * eta * Real.log (2 / eta)) := by
    have h03 : Integrable (fun p : ℝ × ℝ ↦ if lo₂ < p.1 * p.2 ∧ p.1 * p.2 < hi₂
        then (1 : ℝ) else 0)
        ((volume.restrict (Set.Ioo 0 1)).prod (volume.restrict (Set.Ioo 0 1))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact integrableOn_indicator_Ioo_two (measurableSet_strip lo₂ hi₂) _ _
        measure_Ioo_lt_top measure_Ioo_lt_top
    have hp_eta1 : Integrable (fun p : ℝ × ℝ ↦ g p.1 p.2)
        ((volume.restrict (Set.Ioo eta 1)).prod (volume.restrict (Set.Ioo 0 eta))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hg_int_on.mono_set (Set.prod_mono (Set.Ioo_subset_Ioo_left heta0.le)
        (Set.Ioo_subset_Ioo_right heta1))
    calc (∫ x₀ in Set.Ioo eta 1, ∫ x₁ in Set.Ioo (0 : ℝ) eta, g x₀ x₁)
        ≤ ∫ x₀ in Set.Ioo eta 1, eta * ∫ x₃ in Set.Ioo (0 : ℝ) 1,
            if lo₂ < x₀ * x₃ ∧ x₀ * x₃ < hi₂ then (1 : ℝ) else 0 := by
          refine setIntegral_mono_on hp_eta1.integral_prod_left
            ((IntegrableOn.mono_set h03.integral_prod_left
              (Set.Ioo_subset_Ioo_left heta0.le)).const_mul eta)
            measurableSet_Ioo fun x₀ hx₀ ↦ ?_
          calc (∫ x₁ in Set.Ioo (0 : ℝ) eta, g x₀ x₁)
              ≤ ∫ _ in Set.Ioo (0 : ℝ) eta, ∫ x₃ in Set.Ioo (0 : ℝ) 1,
                  if lo₂ < x₀ * x₃ ∧ x₀ * x₃ < hi₂ then (1 : ℝ) else 0 := by
                refine setIntegral_mono_on (hg_int_row x₀ _ measure_Ioo_lt_top)
                  (integrableOn_const (by simp [Real.volume_Ioo])) measurableSet_Ioo fun x₁ hx₁ ↦ ?_
                have hQm : Measurable (Function.uncurry
                    (fun _ x₃ : ℝ ↦ if lo₂ < x₀ * x₃ ∧ x₀ * x₃ < hi₂ then (1 : ℝ) else 0)) :=
                  Measurable.ite
                    (((measurableSet_lt measurable_const (measurable_const.mul measurable_id)).inter
                      (measurableSet_lt (measurable_const.mul measurable_id)
                        measurable_const)).preimage measurable_snd)
                    measurable_const measurable_const
                refine (hslice_le hQm (fun _ _ ↦ by split_ifs <;> norm_num)
                  fun x₂ hx₂ x₃ hx₃ ↦ ?_).trans_eq
                  (by rw [setIntegral_const, smul_eq_mul, hvol_one, one_mul])
                dsimp only [F]; split_ifs with hp hq
                · exact le_rfl
                · exact False.elim (hq (hs₂ x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃ hp))
                · norm_num
                · exact le_rfl
            _ = eta * ∫ x₃ in Set.Ioo (0 : ℝ) 1,
                  if lo₂ < x₀ * x₃ ∧ x₀ * x₃ < hi₂ then (1 : ℝ) else 0 := by
                rw [setIntegral_const, smul_eq_mul, hvol_eta]
      _ = eta * ∫ x₀ in Set.Ioo eta 1, ∫ x₃ in Set.Ioo (0 : ℝ) 1,
            if lo₂ < x₀ * x₃ ∧ x₀ * x₃ < hi₂ then (1 : ℝ) else 0 := integral_const_mul _ _
      _ ≤ eta * (C_hyp * eta * Real.log (2 / eta)) := mul_le_mul_of_nonneg_left
            ((setIntegral_mono_set h03.integral_prod_left
              (ae_of_all _ fun _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by
                split_ifs <;> norm_num)
              (Eventually.of_forall (Set.Ioo_subset_Ioo_left heta0.le))).trans
              (hyperbolaStripMeasure_Ioo lo₂ hi₂ heta0 heta1 hdiff₂)) heta0.le
  have hnonneg : 0 ≤ (∫ x₀ in Set.Ioo (0 : ℝ) 1, ∫ x₁ in Set.Ioo (0 : ℝ) 1, g x₀ x₁) -
      (∫ x₀ in Set.Ioo eta 1, ∫ x₁ in Set.Ioo eta 1, g x₀ x₁) := by
    rw [hsplit]; exact add_nonneg
      (setIntegral_Ioo_two_nonneg fun x₀ _ x₁ _ ↦ hg_nonneg x₀ x₁)
      (setIntegral_Ioo_two_nonneg fun x₀ _ x₁ _ ↦ hg_nonneg x₀ x₁)
  rw [hbox]
  change |(2 * eta)⁻¹ * (∫ x₀ in Set.Ioo (0 : ℝ) 1, ∫ x₁ in Set.Ioo (0 : ℝ) 1, g x₀ x₁) -
    (2 * eta)⁻¹ * (∫ x₀ in Set.Ioo eta 1, ∫ x₁ in Set.Ioo eta 1, g x₀ x₁)| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hnonneg]
  calc (2 * eta)⁻¹ * ((∫ x₀ in Set.Ioo (0 : ℝ) 1, ∫ x₁ in Set.Ioo (0 : ℝ) 1, g x₀ x₁) -
        (∫ x₀ in Set.Ioo eta 1, ∫ x₁ in Set.Ioo eta 1, g x₀ x₁))
      ≤ (2 * eta)⁻¹ * (2 * eta * (C_hyp * eta * Real.log (2 / eta))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = C_hyp * eta * Real.log (2 / eta) := by
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

private lemma rect_four_bound {P : ℝ → ℝ → ℝ → ℝ → Prop}
    [∀ x₀ x₁ x₂ x₃, Decidable (P x₀ x₁ x₂ x₃)]
    (hP_meas : MeasurableSet {x : Fin 4 → ℝ | P (x 0) (x 1) (x 2) (x 3)})
    {eta : ℝ} (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    {lo₁ hi₁ lo₂ hi₂ : ℝ} (hd₁ : hi₁ - lo₁ ≤ 4 * eta) (hd₂ : hi₂ - lo₂ ≤ 4 * eta)
    (hrect : ∀ x₀ x₁ x₂ x₃ : ℝ, x₀ ∈ Set.Ioo 0 1 → x₁ ∈ Set.Ioo 0 1 →
      x₂ ∈ Set.Ioo 0 1 → x₃ ∈ Set.Ioo 0 1 → P x₀ x₁ x₂ x₃ →
      (lo₁ < x₀ * x₃ ∧ x₀ * x₃ < hi₁) ∧ (lo₂ < x₁ * x₂ ∧ x₁ * x₂ < hi₂)) :
    (2 * eta)⁻¹ * (∫ x in Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Ioo (0 : ℝ) 1),
        if P (x 0) (x 1) (x 2) (x 3) then (1 : ℝ) else 0) ≤
      (((Real.log 2)⁻¹ + 4) ^ 2 / 2) * eta * (Real.log (2 / eta)) ^ 2 := by
  let S : Fin 4 → Set ℝ := fun _ ↦ Set.Ioo 0 1
  let Q : (Fin 4 → ℝ) → ℝ := fun x ↦ (if lo₁ < x 0 * x 3 ∧ x 0 * x 3 < hi₁ then 1 else 0) *
      (if lo₂ < x 1 * x 2 ∧ x 1 * x 2 < hi₂ then 1 else 0)
  have hp1 : MeasurableSet {x : Fin 4 → ℝ | lo₁ < x 0 * x 3 ∧ x 0 * x 3 < hi₁} :=
    (measurableSet_lt measurable_const ((measurable_pi_apply 0).mul (measurable_pi_apply 3))).inter
      (measurableSet_lt ((measurable_pi_apply 0).mul (measurable_pi_apply 3)) measurable_const)
  have hp2 : MeasurableSet {x : Fin 4 → ℝ | lo₂ < x 1 * x 2 ∧ x 1 * x 2 < hi₂} :=
    (measurableSet_lt measurable_const ((measurable_pi_apply 1).mul (measurable_pi_apply 2))).inter
      (measurableSet_lt ((measurable_pi_apply 1).mul (measurable_pi_apply 2)) measurable_const)
  have hQm : Measurable Q :=
    (Measurable.ite hp1 (measurable_const (a := (1 : ℝ))) (measurable_const (a := (0 : ℝ)))).mul
      (Measurable.ite hp2 (measurable_const (a := (1 : ℝ))) (measurable_const (a := (0 : ℝ))))
  have hQ_int : IntegrableOn Q (Set.pi Set.univ S) := IntegrableOn.of_bound
      (by rw [MeasureTheory.volume_pi, Measure.pi_pi]
          exact ENNReal.prod_lt_top fun _ _ ↦ measure_Ioo_lt_top)
      hQm.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
        dsimp only [Q]; rw [Real.norm_eq_abs, abs_mul]
        have b1 : |if lo₁ < x 0 * x 3 ∧ x 0 * x 3 < hi₁ then (1 : ℝ) else 0| ≤ 1 := by
          split_ifs <;> norm_num
        have b2 : |if lo₂ < x 1 * x 2 ∧ x 1 * x 2 < hi₂ then (1 : ℝ) else 0| ≤ 1 := by
          split_ifs <;> norm_num
        nlinarith [abs_nonneg (if lo₁ < x 0 * x 3 ∧ x 0 * x 3 < hi₁ then (1 : ℝ) else 0),
          abs_nonneg (if lo₂ < x 1 * x 2 ∧ x 1 * x 2 < hi₂ then (1 : ℝ) else 0)])
  have hmono : (∫ x in Set.pi Set.univ S,
      if P (x 0) (x 1) (x 2) (x 3) then (1 : ℝ) else 0) ≤ ∫ x in Set.pi Set.univ S, Q x := by
    refine setIntegral_mono_on (integrableOn_indicator_box hP_meas S fun _ ↦ measure_Ioo_lt_top)
      hQ_int (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun x hx ↦ ?_
    dsimp only [Q]; split_ifs with hp h1 h2
    · norm_num
    · exact False.elim (h2 (hrect (x 0) (x 1) (x 2) (x 3) (hx 0 (Set.mem_univ 0))
        (hx 1 (Set.mem_univ 1)) (hx 2 (Set.mem_univ 2)) (hx 3 (Set.mem_univ 3)) hp).2)
    · exact False.elim (h1 (hrect (x 0) (x 1) (x 2) (x 3) (hx 0 (Set.mem_univ 0))
        (hx 1 (Set.mem_univ 1)) (hx 2 (Set.mem_univ 2)) (hx 3 (Set.mem_univ 3)) hp).1)
    · exact False.elim (h1 (hrect (x 0) (x 1) (x 2) (x 3) (hx 0 (Set.mem_univ 0))
        (hx 1 (Set.mem_univ 1)) (hx 2 (Set.mem_univ 2)) (hx 3 (Set.mem_univ 3)) hp).1)
    · positivity
    · norm_num
    · norm_num
    · norm_num
  have hQ_eval : (∫ x in Set.pi Set.univ S, Q x) =
      ∫ x₀ in Set.Ioo (0 : ℝ) 1, ∫ x₁ in Set.Ioo (0 : ℝ) 1,
        ∫ x₂ in Set.Ioo (0 : ℝ) 1, ∫ x₃ in Set.Ioo (0 : ℝ) 1,
          (if lo₁ < x₀ * x₃ ∧ x₀ * x₃ < hi₁ then (1 : ℝ) else 0) *
            (if lo₂ < x₁ * x₂ ∧ x₁ * x₂ < hi₂ then (1 : ℝ) else 0) :=
    setIntegral_pi_four_box S hQ_int
  rw [hQ_eval] at hmono
  simp_rw [integral_mul_const, integral_const_mul, integral_mul_const] at hmono
  let C_hyp : ℝ := (Real.log 2)⁻¹ + 4
  have hs1 := hyperbolaStripMeasure_Ioo lo₁ hi₁ heta0 heta1 hd₁
  have hs2 := hyperbolaStripMeasure_Ioo lo₂ hi₂ heta0 heta1 hd₂
  have hprod_le : (∫ x in Set.pi Set.univ S, if P (x 0) (x 1) (x 2) (x 3) then (1 : ℝ) else 0) ≤
      (C_hyp * eta * Real.log (2 / eta)) ^ 2 := by
    rw [sq]; exact hmono.trans (mul_le_mul hs1 hs2
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by split_ifs <;> norm_num)
      ((setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by split_ifs <;> norm_num).trans hs1))
  calc (2 * eta)⁻¹ * (∫ x in Set.pi Set.univ S, if P (x 0) (x 1) (x 2) (x 3) then (1 : ℝ) else 0)
      ≤ (2 * eta)⁻¹ * (C_hyp * eta * Real.log (2 / eta)) ^ 2 :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = (C_hyp ^ 2 / 2) * eta * (Real.log (2 / eta)) ^ 2 := by field_simp [heta0.ne']

private lemma integral_Ioo_sq_lip_bound {A B : ℝ → ℝ → ℝ} {eta : ℝ}
    (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (hA_int_on : IntegrableOn (fun p : ℝ × ℝ ↦ A p.1 p.2 / (p.1 * p.2))
      (Set.Ioo eta 1 ×ˢ Set.Ioo eta 1))
    (hB_int_on : IntegrableOn (fun p : ℝ × ℝ ↦ B p.1 p.2 / (p.1 * p.2))
      (Set.Ioo eta 1 ×ˢ Set.Ioo eta 1))
    (hdiff : ∀ a ∈ Set.Ioo eta 1, ∀ b ∈ Set.Ioo eta 1, |A a b - B a b| ≤ 2 * eta) :
    |(∫ a in Set.Ioo eta 1, ∫ b in Set.Ioo eta 1, A a b / (a * b)) -
      (∫ a in Set.Ioo eta 1, ∫ b in Set.Ioo eta 1, B a b / (a * b))| ≤
      2 * eta * (Real.log (2 / eta)) ^ 2 := by
  have hA_int : Integrable (fun p : ℝ × ℝ ↦ A p.1 p.2 / (p.1 * p.2))
      ((volume.restrict (Set.Ioo eta 1)).prod (volume.restrict (Set.Ioo eta 1))) := by
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hA_int_on
  have hB_int : Integrable (fun p : ℝ × ℝ ↦ B p.1 p.2 / (p.1 * p.2))
      ((volume.restrict (Set.Ioo eta 1)).prod (volume.restrict (Set.Ioo eta 1))) := by
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hB_int_on
  have hmaj : IntegrableOn (fun p : ℝ × ℝ ↦ (2 * eta) * (p.1⁻¹ * p.2⁻¹))
      (Set.Ioo eta 1 ×ˢ Set.Ioo eta 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact ((integrableOn_inv_Ioo heta0 heta1).mul_prod
      (integrableOn_inv_Ioo heta0 heta1)).const_mul (2 * eta)
  rw [← integral_prod _ hA_int, ← integral_prod _ hB_int, ← integral_sub hA_int hB_int,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hpt : (∫ p in Set.Ioo eta 1 ×ˢ Set.Ioo eta 1,
      ‖A p.1 p.2 / (p.1 * p.2) - B p.1 p.2 / (p.1 * p.2)‖) ≤
      ∫ p in Set.Ioo eta 1 ×ˢ Set.Ioo eta 1, (2 * eta) * (p.1⁻¹ * p.2⁻¹) := by
    refine setIntegral_mono_on (hA_int_on.sub hB_int_on).norm hmaj
      (measurableSet_Ioo.prod measurableSet_Ioo) fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ ?_
    have ha_pos : 0 < a := heta0.trans ha.1; have hb_pos : 0 < b := heta0.trans hb.1
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
    exact (div_le_div_of_nonneg_right (hdiff a ha b hb) (mul_pos ha_pos hb_pos).le).trans_eq
      (by field_simp [ha_pos.ne', hb_pos.ne'])
  refine hpt.trans ?_
  rw [integral_const_mul, Measure.volume_eq_prod, setIntegral_prod_mul,
    integral_inv_Ioo heta0 heta1, ← sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Real.log_nonneg ((one_le_div heta0).mpr heta1))
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) heta0.le)) 2)
    (by positivity)

private lemma main_region_lipschitz_bound (K : ℝ → ℝ → ℝ → ℝ) (lam eta : ℝ)
    (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (hK_meas : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ K q.2 q.1.1 q.1.2))
    (hK_meas_lam : Measurable (Function.uncurry (K lam)))
    (hK_bound : ∀ z a b : ℝ, 0 < a → 0 < b → 0 ≤ K z a b ∧ K z a b ≤ min a b)
    (hK_lip : ∀ z z' a b : ℝ, |K z a b - K z' a b| ≤ 2 * |z - z'|) :
    |(∫ a in Set.Ioo eta 1, ∫ b in Set.Ioo eta 1,
        ((2 * eta)⁻¹ * ∫ z in Set.Ioo (lam - eta) (lam + eta), K z a b) / (a * b)) -
      (∫ a in Set.Ioo eta 1, ∫ b in Set.Ioo eta 1, K lam a b / (a * b))| ≤
      2 * eta * (Real.log (2 / eta)) ^ 2 := by
  have hK_int_on : IntegrableOn (fun p : ℝ × ℝ ↦ K lam p.1 p.2 / (p.1 * p.2))
      (Set.Ioo eta 1 ×ˢ Set.Ioo eta 1) :=
    (integrableOn_kernel_div hK_meas_lam (fun α β hα hβ ↦ hK_bound lam α β hα hβ)).mono_set
      (Set.prod_mono (Set.Ioo_subset_Ioo_left heta0.le) (Set.Ioo_subset_Ioo_left heta0.le))
  have hvol_z : MeasureTheory.volume.real (Set.Ioo (lam - eta) (lam + eta)) = 2 * eta := by
    rw [MeasureTheory.measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
  have hA_int_on : IntegrableOn (fun p : ℝ × ℝ ↦
      ((2 * eta)⁻¹ * ∫ z in Set.Ioo (lam - eta) (lam + eta), K z p.1 p.2) / (p.1 * p.2))
      (Set.Ioo eta 1 ×ˢ Set.Ioo eta 1) := by
    refine IntegrableOn.of_bound
      (by rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top)
      (((hK_meas.stronglyMeasurable.integral_prod_right.const_mul (2 * eta)⁻¹).div
        (measurable_fst.mul measurable_snd).stronglyMeasurable).aestronglyMeasurable)
      (1 / eta ^ 2)
      (ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo)
        fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ ?_)
    have ha_pos : 0 < a := heta0.trans ha.1; have hb_pos : 0 < b := heta0.trans hb.1
    have hnorm_le : |∫ z in Set.Ioo (lam - eta) (lam + eta), K z a b| ≤ 2 * eta := by
      have h := norm_integral_le_of_norm_le_const
        (μ := volume.restrict (Set.Ioo (lam - eta) (lam + eta)))
        (f := fun z ↦ K z a b) (C := 1) (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (hK_bound z a b ha_pos hb_pos).1]
          exact (hK_bound z a b ha_pos hb_pos).2.trans ((min_le_left a b).trans ha.2.le))
      rw [MeasureTheory.measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith), Real.norm_eq_abs, one_mul] at h
      rwa [show lam + eta - (lam - eta) = 2 * eta by ring] at h
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (by positivity),
      abs_of_pos (mul_pos ha_pos hb_pos), one_div, div_eq_mul_inv]
    calc ((2 * eta)⁻¹ * |∫ z in Set.Ioo (lam - eta) (lam + eta), K z a b|) * (a * b)⁻¹
        ≤ ((2 * eta)⁻¹ * (2 * eta)) * (eta * eta)⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnorm_le (by positivity))
            (inv_anti₀ (by positivity) (mul_le_mul ha.1.le hb.1.le heta0.le ha_pos.le))
            (by positivity) (by positivity)
      _ = (eta ^ 2)⁻¹ := by rw [inv_mul_cancel₀ (by positivity), one_mul, sq]
  refine integral_Ioo_sq_lip_bound heta0 heta1 hA_int_on hK_int_on fun a ha b hb ↦ ?_
  have ha_pos : 0 < a := heta0.trans ha.1; have hb_pos : 0 < b := heta0.trans hb.1
  have hint_z1 : IntegrableOn (fun z ↦ K z a b) (Set.Ioo (lam - eta) (lam + eta)) :=
    IntegrableOn.of_bound measure_Ioo_lt_top
      (hK_meas.comp ((measurable_const (a := (a, b))).prodMk measurable_id)).aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (hK_bound z a b ha_pos hb_pos).1]
        exact (hK_bound z a b ha_pos hb_pos).2.trans ((min_le_left a b).trans ha.2.le))
  have hconst_z : K lam a b =
      (2 * eta)⁻¹ * ∫ _ in Set.Ioo (lam - eta) (lam + eta), K lam a b := by
    rw [setIntegral_const, smul_eq_mul, hvol_z, ← mul_assoc, inv_mul_cancel₀ (by positivity),
      one_mul]
  conv_lhs => rhs; rw [hconst_z]
  rw [← mul_sub, ← integral_sub hint_z1 (integrableOn_const (by simp [Real.volume_Ioo])), abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * eta)⁻¹)]
  have hint_abs := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Set.Ioo (lam - eta) (lam + eta)))
    (f := fun z ↦ K z a b - K lam a b) (C := 2 * eta)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦ by
      rw [Real.norm_eq_abs]; exact (hK_lip z lam a b).trans (mul_le_mul_of_nonneg_left
        (abs_sub_lt_iff.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩).le zero_le_two))
  rw [MeasureTheory.measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith), Real.norm_eq_abs,
    show lam + eta - (lam - eta) = 2 * eta by ring] at hint_abs
  calc (2 * eta)⁻¹ * |∫ z in Set.Ioo (lam - eta) (lam + eta), (K z a b - K lam a b)|
      ≤ (2 * eta)⁻¹ * ((2 * eta) * (2 * eta)) := mul_le_mul_of_nonneg_left hint_abs (by positivity)
    _ = 2 * eta := by field_simp [heta0.ne']

private lemma tendsto_of_approx_bound {F : ℝ → ℝ} {L : ℝ}
    (hbound : ∃ C : ℝ, 0 < C ∧ ∀ eta : ℝ, 0 < eta → eta ≤ 1 →
      |F eta - L| ≤ C * eta * (Real.log (2 / eta)) ^ 2) :
    Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  obtain ⟨C, _, hC⟩ := hbound
  let g : ℝ → ℝ := fun eta ↦ C * eta * (Real.log (2 / eta)) ^ 2
  have hg0 : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsqrt : Filter.Tendsto (fun eta : ℝ ↦ Real.sqrt (eta / 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : ContinuousAt (fun eta : ℝ ↦ Real.sqrt (eta / 2)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hmul_log : Filter.Tendsto (fun eta : ℝ ↦
        8 * C * (Real.sqrt (eta / 2) * Real.log (Real.sqrt (eta / 2))) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 := Real.continuous_mul_log.continuousAt.tendsto.comp hsqrt
      have h2 : ContinuousAt (fun y : ℝ ↦ 8 * C * y ^ 2) (0 * Real.log 0) := by fun_prop
      simpa [Function.comp_def] using h2.tendsto.comp h1
    refine hmul_log.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with eta heta
    have heta_pos : 0 < eta := Set.mem_Ioi.mp heta
    have hsq : Real.sqrt (eta / 2) ^ 2 = eta / 2 := Real.sq_sqrt (by positivity)
    have hlog : Real.log (2 / eta) = -2 * Real.log (Real.sqrt (eta / 2)) := by
      rw [show (2 : ℝ) / eta = (Real.sqrt (eta / 2) ^ 2)⁻¹ by rw [hsq, inv_div],
        Real.log_inv, Real.log_pow]; ring
    dsimp only [g]; rw [hlog, mul_pow, mul_pow, hsq]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hg0.const_sub L)
    (by simpa using hg0.const_add L) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with eta heta
    linarith [(abs_sub_le_iff.mp (hC eta heta.1 heta.2.le)).2]
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with eta heta
    linarith [(abs_sub_le_iff.mp (hC eta heta.1 heta.2.le)).1]

private lemma general_density_approx_bound
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) [∀ lam eta x₀ x₁ x₂ x₃, Decidable (P lam eta x₀ x₁ x₂ x₃)]
    (K : ℝ → ℝ → ℝ → ℝ)
    (hP_meas : ∀ lam eta, MeasurableSet {x : Fin 4 → ℝ | P lam eta (x 0) (x 1) (x 2) (x 3)})
    (hK_meas : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ K q.2 q.1.1 q.1.2))
    (hK_meas_lam : ∀ lam, Measurable (Function.uncurry (K lam)))
    (hK_bound : ∀ z a b : ℝ, 0 < a → 0 < b → 0 ≤ K z a b ∧ K z a b ≤ min a b)
    (hK_lip : ∀ z z' a b : ℝ, |K z a b - K z' a b| ≤ 2 * |z - z'|)
    (hinner : ∀ lam eta a b : ℝ, 0 < eta → 0 < a → 0 < b →
      (∫ x₂ in Set.Ioo (0 : ℝ) 1, ∫ x₃ in Set.Ioo (0 : ℝ) 1,
        if P lam eta a b x₂ x₃ then (1 : ℝ) else 0) =
      (a * b)⁻¹ * ∫ z in Set.Ioo (lam - eta) (lam + eta), K z a b)
    (hcases : ∀ lam eta : ℝ, 0 < eta → eta ≤ 1 →
      ((∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → K lam a b = 0) ∧
        ((∀ x ∈ Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Ioo (0 : ℝ) 1),
            ¬ P lam eta (x 0) (x 1) (x 2) (x 3)) ∨
          ∃ lo₁ hi₁ lo₂ hi₂ : ℝ, hi₁ - lo₁ ≤ 4 * eta ∧ hi₂ - lo₂ ≤ 4 * eta ∧
            ∀ x₀ x₁ x₂ x₃ : ℝ, x₀ ∈ Set.Ioo 0 1 → x₁ ∈ Set.Ioo 0 1 →
              x₂ ∈ Set.Ioo 0 1 → x₃ ∈ Set.Ioo 0 1 → P lam eta x₀ x₁ x₂ x₃ →
              (lo₁ < x₀ * x₃ ∧ x₀ * x₃ < hi₁) ∧ (lo₂ < x₁ * x₂ ∧ x₁ * x₂ < hi₂))) ∨
      ((∃ lo₁ hi₁ : ℝ, hi₁ - lo₁ ≤ 4 * eta ∧
          ∀ x₀ x₁ x₂ x₃ : ℝ, x₀ ∈ Set.Ioo 0 eta → x₁ ∈ Set.Ioo 0 1 →
            x₂ ∈ Set.Ioo 0 1 → x₃ ∈ Set.Ioo 0 1 → P lam eta x₀ x₁ x₂ x₃ →
            lo₁ < x₁ * x₂ ∧ x₁ * x₂ < hi₁) ∧
       (∃ lo₂ hi₂ : ℝ, hi₂ - lo₂ ≤ 4 * eta ∧
          ∀ x₀ x₁ x₂ x₃ : ℝ, x₀ ∈ Set.Ioo eta 1 → x₁ ∈ Set.Ioo 0 eta →
            x₂ ∈ Set.Ioo 0 1 → x₃ ∈ Set.Ioo 0 1 → P lam eta x₀ x₁ x₂ x₃ →
            lo₂ < x₀ * x₃ ∧ x₀ * x₃ < hi₂))) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam eta : ℝ, 0 < eta → eta ≤ 1 →
      |(2 * eta)⁻¹ * (∫ x in Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Ioo (0 : ℝ) 1),
          if P lam eta (x 0) (x 1) (x 2) (x 3) then (1 : ℝ) else 0) -
        ∫ a in Set.Ioo eta 1, ∫ b in Set.Ioo eta 1, K lam a b / (a * b)| ≤
        C * eta * (Real.log (2 / eta)) ^ 2 ∧
      |(∫ a in Set.Ioo eta 1, ∫ b in Set.Ioo eta 1, K lam a b / (a * b)) -
        ∫ a in Set.Ioo (0 : ℝ) 1, ∫ b in Set.Ioo (0 : ℝ) 1, K lam a b / (a * b)| ≤
        C * eta * (Real.log (2 / eta)) ^ 2 := by
  let C_hyp : ℝ := (Real.log 2)⁻¹ + 4
  obtain ⟨C_tr, _, hC_tr⟩ := trunc_sub_density_le
  let C : ℝ := max (C_hyp ^ 2 / 2) (max (C_hyp / Real.log 2 + 2) C_tr)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C, by positivity, fun lam eta heta0 heta1 ↦ ⟨?_, ?_⟩⟩
  · have hC1 : C_hyp ^ 2 / 2 ≤ C := le_max_left _ _
    have hC2 : C_hyp / Real.log 2 + 2 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
    rcases hcases lam eta heta0 heta1 with ⟨hK0, hrect_or_zero⟩ | ⟨hs1, hs2⟩
    · have htr0 : (∫ a in Set.Ioo eta 1, ∫ b in Set.Ioo eta 1, K lam a b / (a * b)) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun a ha ↦
          setIntegral_eq_zero_of_forall_eq_zero fun b hb ↦ by
            rw [hK0 a b (heta0.trans ha.1) ha.2 (heta0.trans hb.1) hb.2, zero_div]
      rw [htr0, sub_zero, abs_mul, abs_of_nonneg (by positivity),
        abs_of_nonneg (setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
          fun _ _ ↦ by split_ifs <;> norm_num)]
      rcases hrect_or_zero with hzero | ⟨lo₁, hi₁, lo₂, hi₂, hd₁, hd₂, hrect⟩
      · have h0 : (∫ x in Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Ioo (0 : ℝ) 1),
            if P lam eta (x 0) (x 1) (x 2) (x 3) then (1 : ℝ) else 0) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun h ↦
            False.elim (hzero x hx h)
        rw [h0, mul_zero]; positivity
      · exact (rect_four_bound (P := P lam eta) (hP_meas lam eta) heta0 heta1 hd₁ hd₂ hrect).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 heta0.le) (sq_nonneg _))
    · have hstrip := strip_split_bound (P := P lam eta) (hP_meas lam eta) heta0 heta1 hs1 hs2
      have hlog2_le : Real.log 2 ≤ Real.log (2 / eta) :=
        Real.log_le_log zero_lt_two ((le_div_iff₀ heta0).mpr (by linarith))
      have hinner_eq : (2 * eta)⁻¹ * (∫ a in Set.Ioo eta 1, ∫ b in Set.Ioo eta 1,
          ∫ x₂ in Set.Ioo (0 : ℝ) 1, ∫ x₃ in Set.Ioo (0 : ℝ) 1,
            if P lam eta a b x₂ x₃ then (1 : ℝ) else 0) =
          ∫ a in Set.Ioo eta 1, ∫ b in Set.Ioo eta 1,
            ((2 * eta)⁻¹ * ∫ z in Set.Ioo (lam - eta) (lam + eta), K z a b) / (a * b) := by
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun a ha ↦ ?_
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun b hb ↦ ?_
        rw [hinner lam eta a b heta0 (heta0.trans ha.1) (heta0.trans hb.1)]; ring
      have hmain := main_region_lipschitz_bound K lam eta heta0 heta1 hK_meas (hK_meas_lam lam)
        hK_bound hK_lip
      have htri := abs_sub_le
        ((2 * eta)⁻¹ * (∫ x in Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Ioo (0 : ℝ) 1),
          if P lam eta (x 0) (x 1) (x 2) (x 3) then (1 : ℝ) else 0))
        ((2 * eta)⁻¹ * ∫ a in Set.Ioo eta 1, ∫ b in Set.Ioo eta 1,
          ∫ x₂ in Set.Ioo (0 : ℝ) 1, ∫ x₃ in Set.Ioo (0 : ℝ) 1,
            if P lam eta a b x₂ x₃ then (1 : ℝ) else 0)
        (∫ a in Set.Ioo eta 1, ∫ b in Set.Ioo eta 1, K lam a b / (a * b))
      rw [hinner_eq] at htri hstrip
      have hstrip_sq : C_hyp * eta * Real.log (2 / eta) ≤
          (C_hyp / Real.log 2) * eta * (Real.log (2 / eta)) ^ 2 := by
        calc C_hyp * eta * Real.log (2 / eta)
            = (C_hyp / Real.log 2) * eta * (Real.log (2 / eta) * Real.log 2) := by
              field_simp [hlog2_pos.ne']
          _ ≤ (C_hyp / Real.log 2) * eta * (Real.log (2 / eta)) ^ 2 := by
              rw [sq]; exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hlog2_le (hlog2_pos.le.trans hlog2_le)) (by positivity)
      have hbound : |(2 * eta)⁻¹ * (∫ x in Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Ioo (0 : ℝ) 1),
            if P lam eta (x 0) (x 1) (x 2) (x 3) then (1 : ℝ) else 0) -
          ∫ a in Set.Ioo eta 1, ∫ b in Set.Ioo eta 1, K lam a b / (a * b)| ≤
          (C_hyp / Real.log 2 + 2) * eta * (Real.log (2 / eta)) ^ 2 := by linarith
      exact hbound.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC2 heta0.le) (sq_nonneg _))
  · exact (hC_tr (K lam) (hK_meas_lam lam) (fun α β hα hβ ↦ hK_bound lam α β hα hβ)
      eta heta0 heta1).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) heta0.le)
        (sq_nonneg _))

private lemma Ioo_mul_lt_one {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    a * b < 1 := by nlinarith [ha.1, ha.2, hb.1, hb.2]

private lemma Ioo_mul_lt_of_left {a b eta : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) eta)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) : a * b < eta := by nlinarith [ha.1, ha.2, hb.1, hb.2]

/-- Quantitative approximation bound $|J_{\eta}(\lambda) - \widetilde{J}_{\eta}(\lambda)| \ll
\eta (\log(2/\eta))^2$ and $|\widetilde{J}_{\eta}(\lambda) - J(\lambda)| \ll
\eta (\log(2/\eta))^2$ uniformly in $\lambda \in \mathbb{R}$ for $\eta \in (0, 1]$. -/
theorem abs_addRealDensityApprox_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ lam eta : ℝ, 0 < eta → eta ≤ 1 →
      |addRealDensityApprox lam eta - addRealDensityTrunc lam eta| ≤
        C * eta * (Real.log (2 / eta)) ^ 2 ∧
      |addRealDensityTrunc lam eta - addRealDensity lam| ≤
        C * eta * (Real.log (2 / eta)) ^ 2 := by
  simp_rw [addRealDensityApprox_def, addRealDensityTrunc_def, addRealDensity_def,
    volume_real_Ioc_inter_sub_Ioc]
  refine general_density_approx_bound (fun lam eta x₀ x₁ x₂ x₃ ↦ |x₀ * x₃ + x₁ * x₂ - lam| < eta)
    (fun z a b ↦ max 0 (min b z - max 0 (z - a)))
    (fun lam eta ↦ by simpa [one_mul] using measurableSet_quad_det_strip 1 1 lam eta)
    (by fun_prop) (fun _ ↦ by fun_prop)
    (fun _ _ _ ha hb ↦ addKernel_nonneg_and_le_min ha hb) abs_addKernel_sub_le
    (fun _ _ _ _ _ ha hb ↦ inner_add_approx_eq ha hb) (fun lam eta heta0 heta1 ↦ ?_)
  by_cases hlt0 : lam < 0
  · refine Or.inl ⟨fun a b _ _ _ _ ↦ max_eq_left
        (by linarith [min_le_right b lam, le_max_left (0 : ℝ) (lam - a)]), ?_⟩
    by_cases hlam_le : lam ≤ -eta
    · exact Or.inl fun x hx h ↦ by
        have hpos := add_pos (mul_pos (hx 0 (Set.mem_univ 0)).1 (hx 3 (Set.mem_univ 3)).1)
          (mul_pos (hx 1 (Set.mem_univ 1)).1 (hx 2 (Set.mem_univ 2)).1)
        linarith [(abs_sub_lt_iff.mp h).1]
    · push Not at hlam_le
      exact Or.inr ⟨-2 * eta, 2 * eta, -2 * eta, 2 * eta, by linarith, by linarith,
        fun x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃ hp ↦ by
          have h03 := mul_pos hx₀.1 hx₃.1; have h12 := mul_pos hx₁.1 hx₂.1
          have hlt := (abs_sub_lt_iff.mp hp).1
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  · push Not at hlt0
    by_cases hgt2 : 2 < lam
    · refine Or.inl ⟨fun a b _ ha1 _ hb1 ↦ max_eq_left
          (by linarith [min_le_left b lam, le_max_right (0 : ℝ) (lam - a)]), ?_⟩
      by_cases hlam_ge : 2 + eta ≤ lam
      · exact Or.inl fun x hx h ↦ by
          have hlt : x 0 * x 3 + x 1 * x 2 < 2 := by
            linarith [Ioo_mul_lt_one (hx 0 (Set.mem_univ 0)) (hx 3 (Set.mem_univ 3)),
              Ioo_mul_lt_one (hx 1 (Set.mem_univ 1)) (hx 2 (Set.mem_univ 2))]
          linarith [(abs_sub_lt_iff.mp h).2]
      · push Not at hlam_ge
        exact Or.inr ⟨1 - 2 * eta, 1 + 2 * eta, 1 - 2 * eta, 1 + 2 * eta, by linarith, by linarith,
          fun x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃ hp ↦ by
            have h03 := Ioo_mul_lt_one hx₀ hx₃; have h12 := Ioo_mul_lt_one hx₁ hx₂
            have hgt := (abs_sub_lt_iff.mp hp).2
            exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
    · push Not at hgt2
      exact Or.inr
        ⟨⟨lam - 2 * eta, lam + 2 * eta, by linarith, fun x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃ hp ↦
          ⟨by linarith [(abs_sub_lt_iff.mp hp).2, Ioo_mul_lt_of_left hx₀ hx₃],
            by linarith [(abs_sub_lt_iff.mp hp).1, mul_pos hx₀.1 hx₃.1]⟩⟩,
         ⟨lam - 2 * eta, lam + 2 * eta, by linarith, fun x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃ hp ↦
          ⟨by linarith [(abs_sub_lt_iff.mp hp).2, Ioo_mul_lt_of_left hx₁ hx₂],
            by linarith [(abs_sub_lt_iff.mp hp).1, mul_pos hx₁.1 hx₂.1]⟩⟩⟩

/-- Convergence $J_{\eta}(\lambda) \to J(\lambda)$ as $\eta \to 0^+$. -/
theorem tendsto_addRealDensityApprox (lam : ℝ) :
    Filter.Tendsto (addRealDensityApprox lam) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (addRealDensity lam)) := by
  obtain ⟨C, _, hC⟩ := abs_addRealDensityApprox_sub_le
  refine tendsto_of_approx_bound ⟨2 * C, by positivity, fun eta heta0 heta1 ↦ ?_⟩
  have h := hC lam eta heta0 heta1
  calc |addRealDensityApprox lam eta - addRealDensity lam|
      ≤ |addRealDensityApprox lam eta - addRealDensityTrunc lam eta| +
          |addRealDensityTrunc lam eta - addRealDensity lam| := abs_sub_le _ _ _
    _ ≤ C * eta * (Real.log (2 / eta)) ^ 2 + C * eta * (Real.log (2 / eta)) ^ 2 :=
        add_le_add h.1 h.2
    _ = (2 * C) * eta * (Real.log (2 / eta)) ^ 2 := by ring

/-- Quantitative approximation bound $|K_{\eta}(\lambda) - \widetilde{K}_{\eta}(\lambda)| \ll
\eta (\log(2/\eta))^2$ and $|\widetilde{K}_{\eta}(\lambda) - K(\lambda)| \ll
\eta (\log(2/\eta))^2$ uniformly in $\lambda \in \mathbb{R}$ for $\eta \in (0, 1]$. -/
theorem abs_diffRealDensityApprox_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ lam eta : ℝ, 0 < eta → eta ≤ 1 →
      |diffRealDensityApprox lam eta - diffRealDensityTrunc lam eta| ≤
        C * eta * (Real.log (2 / eta)) ^ 2 ∧
      |diffRealDensityTrunc lam eta - diffRealDensity lam| ≤
        C * eta * (Real.log (2 / eta)) ^ 2 := by
  simp_rw [diffRealDensityApprox_def, diffRealDensityTrunc_def, diffRealDensity_def,
    volume_real_Icc_inter_Icc]
  refine general_density_approx_bound (fun lam eta x₀ x₁ x₂ x₃ ↦ |x₀ * x₃ - x₁ * x₂ - lam| < eta)
    (fun z a b ↦ max 0 (min a (b + z) - max 0 z))
    (fun lam eta ↦ by
      simpa [one_mul, neg_one_mul, sub_eq_add_neg] using
        measurableSet_quad_det_strip 1 (-1) lam eta)
    (by fun_prop) (fun _ ↦ by fun_prop)
    (fun _ _ _ ha hb ↦ diffKernel_nonneg_and_le_min ha hb) abs_diffKernel_sub_le
    (fun _ _ _ _ _ ha hb ↦ inner_diff_approx_eq ha hb) (fun lam eta heta0 heta1 ↦ ?_)
  by_cases hle_neg1 : lam ≤ -1
  · refine Or.inl ⟨fun a b _ _ _ hb1 ↦ max_eq_left
        (by linarith [min_le_right a (b + lam), le_max_left (0 : ℝ) lam]), ?_⟩
    by_cases hlam_le : lam ≤ -1 - eta
    · exact Or.inl fun x hx h ↦ by
        have h12 := Ioo_mul_lt_one (hx 1 (Set.mem_univ 1)) (hx 2 (Set.mem_univ 2))
        linarith [mul_pos (hx 0 (Set.mem_univ 0)).1 (hx 3 (Set.mem_univ 3)).1,
          (abs_sub_lt_iff.mp h).1]
    · push Not at hlam_le
      exact Or.inr ⟨-2 * eta, 2 * eta, 1 - 2 * eta, 1 + 2 * eta, by linarith, by linarith,
        fun x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃ hp ↦ by
          have h03 := mul_pos hx₀.1 hx₃.1; have h12 := Ioo_mul_lt_one hx₁ hx₂
          have hlt := (abs_sub_lt_iff.mp hp).1
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  · push Not at hle_neg1
    by_cases hge1 : 1 ≤ lam
    · refine Or.inl ⟨fun a b _ ha1 _ _ ↦ max_eq_left
          (by linarith [min_le_left a (b + lam), le_max_right (0 : ℝ) lam]), ?_⟩
      by_cases hlam_ge : 1 + eta ≤ lam
      · exact Or.inl fun x hx h ↦ by
          have h03 := Ioo_mul_lt_one (hx 0 (Set.mem_univ 0)) (hx 3 (Set.mem_univ 3))
          linarith [mul_pos (hx 1 (Set.mem_univ 1)).1 (hx 2 (Set.mem_univ 2)).1,
            (abs_sub_lt_iff.mp h).2]
      · push Not at hlam_ge
        exact Or.inr ⟨1 - 2 * eta, 1 + 2 * eta, -2 * eta, 2 * eta, by linarith, by linarith,
          fun x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃ hp ↦ by
            have h03 := Ioo_mul_lt_one hx₀ hx₃; have h12 := mul_pos hx₁.1 hx₂.1
            have hgt := (abs_sub_lt_iff.mp hp).2
            exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
    · push Not at hge1
      refine Or.inr ⟨?_, ?_⟩
      · by_cases hlam0 : lam ≤ 0
        · refine ⟨-lam - 2 * eta, -lam + 2 * eta, by linarith,
            fun x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃ hp ↦ ?_⟩
          have h03 := Ioo_mul_lt_of_left hx₀ hx₃
          exact ⟨by linarith [(abs_sub_lt_iff.mp hp).1, mul_pos hx₀.1 hx₃.1],
            by linarith [(abs_sub_lt_iff.mp hp).2]⟩
        · push Not at hlam0
          refine ⟨-2 * eta, 2 * eta, by linarith, fun x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃ hp ↦ ?_⟩
          have h03 := Ioo_mul_lt_of_left hx₀ hx₃
          exact ⟨by linarith [mul_pos hx₁.1 hx₂.1], by linarith [(abs_sub_lt_iff.mp hp).2]⟩
      · by_cases hlam0 : 0 ≤ lam
        · refine ⟨lam - 2 * eta, lam + 2 * eta, by linarith,
            fun x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃ hp ↦ ?_⟩
          have h12 := Ioo_mul_lt_of_left hx₁ hx₂
          exact ⟨by linarith [(abs_sub_lt_iff.mp hp).2, mul_pos hx₁.1 hx₂.1],
            by linarith [(abs_sub_lt_iff.mp hp).1]⟩
        · push Not at hlam0
          refine ⟨-2 * eta, 2 * eta, by linarith, fun x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃ hp ↦ ?_⟩
          have h12 := Ioo_mul_lt_of_left hx₁ hx₂
          exact ⟨by linarith [mul_pos (heta0.trans hx₀.1) hx₃.1],
            by linarith [(abs_sub_lt_iff.mp hp).1]⟩

/-- Convergence $K_{\eta}(\lambda) \to K(\lambda)$ as $\eta \to 0^+$. -/
theorem tendsto_diffRealDensityApprox (lam : ℝ) :
    Filter.Tendsto (diffRealDensityApprox lam) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (diffRealDensity lam)) := by
  obtain ⟨C, _, hC⟩ := abs_diffRealDensityApprox_sub_le
  refine tendsto_of_approx_bound ⟨2 * C, by positivity, fun eta heta0 heta1 ↦ ?_⟩
  have h := hC lam eta heta0 heta1
  calc |diffRealDensityApprox lam eta - diffRealDensity lam|
      ≤ |diffRealDensityApprox lam eta - diffRealDensityTrunc lam eta| +
          |diffRealDensityTrunc lam eta - diffRealDensity lam| := abs_sub_le _ _ _
    _ ≤ C * eta * (Real.log (2 / eta)) ^ 2 + C * eta * (Real.log (2 / eta)) ^ 2 :=
        add_le_add h.1 h.2
    _ = (2 * C) * eta * (Real.log (2 / eta)) ^ 2 := by ring

/-- Nonnegativity $0 \le J(\lambda)$. -/
theorem addRealDensity_nonneg (lam : ℝ) : 0 ≤ addRealDensity lam := by
  rw [addRealDensity_def]; simp_rw [volume_real_Ioc_inter_sub_Ioc]
  exact (density_le_four (by fun_prop) (fun _ _ ha hb ↦ addKernel_nonneg_and_le_min ha hb)).1

/-- Uniform upper bound $J(\lambda) \le 4$. -/
theorem addRealDensity_le_four (lam : ℝ) : addRealDensity lam ≤ 4 := by
  rw [addRealDensity_def]; simp_rw [volume_real_Ioc_inter_sub_Ioc]
  exact (density_le_four (by fun_prop) (fun _ _ ha hb ↦ addKernel_nonneg_and_le_min ha hb)).2

/-- Vanishing $J(\lambda) = 0$ for $\lambda \le 0$. -/
theorem addRealDensity_eq_zero_of_le_zero {lam : ℝ} (hlam : lam ≤ 0) :
    addRealDensity lam = 0 := by
  rw [addRealDensity_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun α _ ↦
    setIntegral_eq_zero_of_forall_eq_zero fun β _ ↦ ?_
  rw [volume_real_Ioc_inter_sub_Ioc,
    max_eq_left (by linarith [min_le_right β lam, le_max_left (0 : ℝ) (lam - α)]), zero_div]

/-- Vanishing $J(\lambda) = 0$ for $\lambda \ge 2$. -/
theorem addRealDensity_eq_zero_of_two_le {lam : ℝ} (hlam : 2 ≤ lam) :
    addRealDensity lam = 0 := by
  rw [addRealDensity_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun α hα ↦
    setIntegral_eq_zero_of_forall_eq_zero fun β hβ ↦ ?_
  rw [volume_real_Ioc_inter_sub_Ioc,
    max_eq_left (by linarith [min_le_left β lam, le_max_right (0 : ℝ) (lam - α), hα.2, hβ.2]),
    zero_div]

/-- Nonnegativity $0 \le K(\lambda)$. -/
theorem diffRealDensity_nonneg (lam : ℝ) : 0 ≤ diffRealDensity lam := by
  rw [diffRealDensity_def]; simp_rw [volume_real_Icc_inter_Icc]
  exact (density_le_four (by fun_prop) (fun _ _ ha hb ↦ diffKernel_nonneg_and_le_min ha hb)).1

/-- Uniform upper bound $K(\lambda) \le 4$. -/
theorem diffRealDensity_le_four (lam : ℝ) : diffRealDensity lam ≤ 4 := by
  rw [diffRealDensity_def]; simp_rw [volume_real_Icc_inter_Icc]
  exact (density_le_four (by fun_prop) (fun _ _ ha hb ↦ diffKernel_nonneg_and_le_min ha hb)).2

/-- Even symmetry $K(-\lambda) = K(\lambda)$. -/
theorem diffRealDensity_neg (lam : ℝ) : diffRealDensity (-lam) = diffRealDensity lam := by
  rw [diffRealDensity_def, diffRealDensity_def]; simp_rw [volume_real_Icc_inter_Icc]
  have hint : Integrable
      (fun p : ℝ × ℝ ↦ max 0 (min p.1 (p.2 + -lam) - max 0 (-lam)) / (p.1 * p.2))
      ((volume.restrict (Set.Ioo 0 1)).prod (volume.restrict (Set.Ioo 0 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact integrableOn_kernel_div (by fun_prop) (fun _ _ ha hb ↦ diffKernel_nonneg_and_le_min ha hb)
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioo fun β _ ↦
    setIntegral_congr_fun measurableSet_Ioo fun α _ ↦ ?_
  have hker : max 0 (min α (β + -lam) - max 0 (-lam)) = max 0 (min β (α + lam) - max 0 lam) := by
    simp only [max_def, min_def]; split_ifs <;> linarith
  rw [hker, mul_comm α β]

/-- Vanishing $K(\lambda) = 0$ for $|\lambda| \ge 1$. -/
theorem diffRealDensity_eq_zero_of_one_le_abs {lam : ℝ} (hlam : 1 ≤ |lam|) :
    diffRealDensity lam = 0 := by
  have hpos : ∀ z : ℝ, 1 ≤ z → diffRealDensity z = 0 := fun z hz ↦ by
    rw [diffRealDensity_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun α hα ↦
      setIntegral_eq_zero_of_forall_eq_zero fun β _ ↦ ?_
    rw [volume_real_Icc_inter_Icc,
      max_eq_left (by linarith [min_le_left α (β + z), le_max_right (0 : ℝ) z, hα.2]), zero_div]
  rcases le_abs.mp hlam with h1 | h2
  · exact hpos lam h1
  · rw [← diffRealDensity_neg]; exact hpos (-lam) h2

end RealDensityApproximation

end Papers.arxiv_2605_15434
