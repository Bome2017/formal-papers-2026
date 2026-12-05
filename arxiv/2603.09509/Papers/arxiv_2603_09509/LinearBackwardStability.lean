module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, A. Habbal, M. Jahid, L.
   Maniar, A. Ratnani, "Backward problem for a degenerate viscous Hamilton-Jacobi equation:
   stability and numerical identification", arXiv:2603.09509v1, https://arxiv.org/abs/2603.09509v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09509.CarlemanStability
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Linear Backward Conditional Stability for Degenerate Parabolic Equations

Formalizes the linear backward stability results in Section 2.2 of `arXiv:2603.09509`:
- linear interior Hölder stability (`15`, repaired with `G = 0`) and backward uniqueness,
- higher time-derivative inheritance for linear strong solutions,
- linear initial logarithmic stability (`thmstab`, repaired with `G = 0` and `0 < D < 1`),
together with the reusable Carleman-to-Hölder balancing lemma `holder_of_carlemanBulkLHS`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_09509

open MeasureTheory Set Filter TopologicalSpace intervalIntegral TauCeti.PDE
open scoped ENNReal Topology InnerProductSpace Distributions

/-! ### Carleman bulk lower bounds and time-slice integration -/

private theorem integrableOn_continuous_mul_norm_sq' {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (f : Lp E 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) :
    IntegrableOn (fun t ↦ ψ t * ‖f t‖ ^ 2) (Set.Ioo (0 : ℝ) T) := by
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.mpr hT.le⟩ : (Set.Icc (0 : ℝ) T).Nonempty) hψ.norm.continuousOn
  have hf : Integrable (fun t ↦ ‖f t‖ ^ 2) (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
    (Lp.memLp f).integrable_norm_pow two_ne_zero
  refine (hf.const_mul ‖ψ t₀‖).mono'
    ((hψ.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
      hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖f t‖), ← Real.norm_eq_abs (ψ t)]
  exact mul_le_mul_of_nonneg_right (ht₀ (Set.Ioo_subset_Icc_self ht)) (sq_nonneg _)

/-- Integrability of `carlemanWeight lam t ^ k * ‖f t‖ ^ 2 * exp (c * carlemanWeight lam t)`
on `(0, T)` for any `L^2(0, T; E)` field `f`. -/
theorem integrableOn_carlemanWeight_norm_sq {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    (hT : 0 < T) (lam c : ℝ) (k : ℕ) (f : Lp E 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) :
    IntegrableOn
      (fun t ↦ carlemanWeight lam t ^ k * ‖f t‖ ^ 2 * Real.exp (c * carlemanWeight lam t))
      (Set.Ioo (0 : ℝ) T) := by
  have hcont : Continuous
      (fun t ↦ carlemanWeight lam t ^ k * Real.exp (c * carlemanWeight lam t)) := by
    simp_rw [carlemanWeight_def]; fun_prop
  exact (integrableOn_continuous_mul_norm_sq' hT hcont f).congr_fun_ae
    (Eventually.of_forall fun t ↦ by ring)

/-- Integrability on `(0, T)` of the Carleman bulk integrand `carlemanBulkLHS`. -/
theorem integrableOn_carlemanBulk {a : ℝ → ℝ} {ha : IsDegenerateWeight a} {T : ℝ}
    (hT : 0 < T) (lam s : ℝ) (u : SpaceTimeH2H1 ha T) :
    IntegrableOn
      (fun t ↦ (‖u.timeDerivL2 t‖ ^ 2 + ‖u.aSecondDerivLp t‖ ^ 2 +
          s * lam * carlemanWeight lam t * ‖u.derivLp t‖ ^ 2 +
          s ^ 2 * lam ^ 2 * carlemanWeight lam t ^ 2 * ‖u.valueL2 t‖ ^ 2) *
          Real.exp (2 * s * carlemanWeight lam t))
      (Set.Ioo (0 : ℝ) T) := by
  have h1 := integrableOn_carlemanWeight_norm_sq hT lam (2 * s) 0 u.timeDerivL2
  have h2 := integrableOn_carlemanWeight_norm_sq hT lam (2 * s) 0 u.aSecondDerivLp
  have h3 := (integrableOn_carlemanWeight_norm_sq hT lam (2 * s) 1 u.derivLp).const_mul (s * lam)
  have h4 :=
    (integrableOn_carlemanWeight_norm_sq hT lam (2 * s) 2 u.valueL2).const_mul (s ^ 2 * lam ^ 2)
  simp only [pow_zero, one_mul, pow_one] at h1 h2 h3
  exact (((h1.add h2).add h3).add h4).congr_fun_ae
    (Eventually.of_forall fun t ↦ by simp only [Pi.add_apply]; ring)

private theorem exp_mul_integral_timeDeriv_le_carlemanBulkLHS {a : ℝ → ℝ}
    {ha : IsDegenerateWeight a} {T t₀ lam s : ℝ} (hT : 0 < T) (ht₀ : t₀ ∈ Set.Icc 0 T)
    (hlam : 0 ≤ lam) (hs : 0 ≤ s) (u : SpaceTimeH2H1 ha T) :
    Real.exp (2 * s * carlemanWeight lam t₀) *
        ∫ t in Set.Ioo t₀ T, ‖u.timeDerivL2 t‖ ^ 2 ≤
      carlemanBulkLHS T a lam s u := by
  have hsub : Set.Ioo t₀ T ⊆ Set.Ioo 0 T := Set.Ioo_subset_Ioo_left ht₀.1
  have hint_t : IntegrableOn (fun t ↦ ‖u.timeDerivL2 t‖ ^ 2) (Set.Ioo t₀ T) :=
    ((Lp.memLp u.timeDerivL2).integrable_norm_pow two_ne_zero).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have hint_b := integrableOn_carlemanBulk hT lam s u
  rw [← MeasureTheory.integral_const_mul]
  refine le_trans (setIntegral_mono_on (hint_t.const_mul _) (hint_b.mono_set hsub)
    measurableSet_Ioo fun t ht ↦ ?_) ?_
  · have hφ_pos : 0 ≤ carlemanWeight lam t := (carlemanWeight_pos _ _).le
    have hterm : ‖u.timeDerivL2 t‖ ^ 2 ≤ ‖u.timeDerivL2 t‖ ^ 2 + ‖u.aSecondDerivLp t‖ ^ 2 +
        s * lam * carlemanWeight lam t * ‖u.derivLp t‖ ^ 2 +
        s ^ 2 * lam ^ 2 * carlemanWeight lam t ^ 2 * ‖u.valueL2 t‖ ^ 2 := by
      have : 0 ≤ ‖u.aSecondDerivLp t‖ ^ 2 +
          s * lam * carlemanWeight lam t * ‖u.derivLp t‖ ^ 2 +
          s ^ 2 * lam ^ 2 * carlemanWeight lam t ^ 2 * ‖u.valueL2 t‖ ^ 2 := by positivity
      linarith
    have hexp := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (carlemanWeight_mono hlam ht.1.le) (by positivity : 0 ≤ 2 * s))
    calc Real.exp (2 * s * carlemanWeight lam t₀) * ‖u.timeDerivL2 t‖ ^ 2
        = ‖u.timeDerivL2 t‖ ^ 2 * Real.exp (2 * s * carlemanWeight lam t₀) := mul_comm _ _
      _ ≤ _ := mul_le_mul hterm hexp (Real.exp_pos _).le (by positivity)
  · rw [carlemanBulkLHS_def]
    exact setIntegral_mono_set hint_b (Eventually.of_forall fun t ↦ by
      have : 0 ≤ carlemanWeight lam t := (carlemanWeight_pos _ _).le; positivity)
      (Eventually.of_forall hsub)

private theorem exp_mul_integral_valueL2_le_carlemanBulkLHS {a : ℝ → ℝ}
    {ha : IsDegenerateWeight a} {T t₀ lam s : ℝ} (hT : 0 < T) (ht₀ : t₀ ∈ Set.Ioo 0 T)
    (hlam : 0 ≤ lam) (hs : 0 ≤ s) (u : SpaceTimeH2H1 ha T) :
    s ^ 2 * lam ^ 2 * Real.exp (2 * s * carlemanWeight lam t₀) *
        ∫ t in Set.Ioo t₀ T, ‖u.valueL2 t‖ ^ 2 ≤
      carlemanBulkLHS T a lam s u := by
  have hsub : Set.Ioo t₀ T ⊆ Set.Ioo 0 T := Set.Ioo_subset_Ioo_left ht₀.1.le
  have hint_v : IntegrableOn (fun t ↦ ‖u.valueL2 t‖ ^ 2) (Set.Ioo t₀ T) :=
    ((Lp.memLp u.valueL2).integrable_norm_pow two_ne_zero).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have hint_b := integrableOn_carlemanBulk hT lam s u
  rw [← MeasureTheory.integral_const_mul]
  refine le_trans (setIntegral_mono_on (hint_v.const_mul _) (hint_b.mono_set hsub)
    measurableSet_Ioo fun t ht ↦ ?_) ?_
  · have hφ_ge : 1 ≤ carlemanWeight lam t := one_le_carlemanWeight hlam (ht₀.1.le.trans ht.1.le)
    have hφ_sq : 1 ≤ carlemanWeight lam t ^ 2 := by nlinarith
    have hφ_pos : 0 ≤ carlemanWeight lam t := (carlemanWeight_pos _ _).le
    have hterm : s ^ 2 * lam ^ 2 * ‖u.valueL2 t‖ ^ 2 ≤
        ‖u.timeDerivL2 t‖ ^ 2 + ‖u.aSecondDerivLp t‖ ^ 2 +
          s * lam * carlemanWeight lam t * ‖u.derivLp t‖ ^ 2 +
          s ^ 2 * lam ^ 2 * carlemanWeight lam t ^ 2 * ‖u.valueL2 t‖ ^ 2 := by
      have h1 : s ^ 2 * lam ^ 2 * ‖u.valueL2 t‖ ^ 2 ≤
          s ^ 2 * lam ^ 2 * carlemanWeight lam t ^ 2 * ‖u.valueL2 t‖ ^ 2 := by
        calc s ^ 2 * lam ^ 2 * ‖u.valueL2 t‖ ^ 2
            = 1 * (s ^ 2 * lam ^ 2 * ‖u.valueL2 t‖ ^ 2) := (one_mul _).symm
          _ ≤ carlemanWeight lam t ^ 2 * (s ^ 2 * lam ^ 2 * ‖u.valueL2 t‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hφ_sq (by positivity)
          _ = _ := by ring
      have h2 : 0 ≤ ‖u.timeDerivL2 t‖ ^ 2 + ‖u.aSecondDerivLp t‖ ^ 2 +
          s * lam * carlemanWeight lam t * ‖u.derivLp t‖ ^ 2 := by positivity
      linarith
    have hexp := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (carlemanWeight_mono hlam ht.1.le) (by positivity : 0 ≤ 2 * s))
    calc (s ^ 2 * lam ^ 2 * Real.exp (2 * s * carlemanWeight lam t₀)) * ‖u.valueL2 t‖ ^ 2
        = (s ^ 2 * lam ^ 2 * ‖u.valueL2 t‖ ^ 2) * Real.exp (2 * s * carlemanWeight lam t₀) := by
          ring
      _ ≤ _ := mul_le_mul hterm hexp (Real.exp_pos _).le (by positivity)
  · rw [carlemanBulkLHS_def]
    exact setIntegral_mono_set hint_b (Eventually.of_forall fun t ↦ by
      have : 0 ≤ carlemanWeight lam t := (carlemanWeight_pos _ _).le; positivity)
      (Eventually.of_forall hsub)

private theorem norm_atL2_sq_le_atL2_T_add_integral_timeDeriv {a : ℝ → ℝ}
    {ha : IsDegenerateWeight a} {T t₀ : ℝ} (hT : 0 < T) (ht₀ : t₀ ∈ Set.Icc 0 T)
    (u : SpaceTimeH2H1 ha T) :
    ‖u.atL2 hT ⟨t₀, ht₀⟩‖ ^ 2 ≤
      2 * ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
        2 * T * ∫ r in Set.Ioo t₀ T, ‖u.timeDerivL2 r‖ ^ 2 := by
  have hftc := bochnerRep_sub_bochnerRep_eq_integral hT u.toW1L2
    ⟨t₀, ht₀⟩ ⟨T, right_mem_Icc.mpr hT.le⟩
  rw [← u.atL2_eq_bochnerRep hT ⟨T, right_mem_Icc.mpr hT.le⟩,
    ← u.atL2_eq_bochnerRep hT ⟨t₀, ht₀⟩, ← SpaceTimeH2H1.timeDerivL2_def] at hftc
  have heq : u.atL2 hT ⟨t₀, ht₀⟩ =
      u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩ - ∫ r in t₀..T, (u.timeDerivL2 : ℝ → _) r := by
    rw [← hftc]; abel
  have hsq : ‖u.atL2 hT ⟨t₀, ht₀⟩‖ ^ 2 ≤
      2 * ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
        2 * ‖∫ r in t₀..T, (u.timeDerivL2 : ℝ → L2InvWeight a) r‖ ^ 2 := by
    rw [heq]
    have htri : ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩ -
        ∫ r in t₀..T, (u.timeDerivL2 : ℝ → L2InvWeight a) r‖ ^ 2 ≤
        (‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ +
          ‖∫ r in t₀..T, (u.timeDerivL2 : ℝ → L2InvWeight a) r‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    nlinarith [sq_nonneg (‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ -
      ‖∫ r in t₀..T, (u.timeDerivL2 : ℝ → L2InvWeight a) r‖)]
  have hsub : Set.Ioo t₀ T ⊆ Set.Ioo 0 T := Set.Ioo_subset_Ioo_left ht₀.1
  have hmem : MemLp (u.timeDerivL2 : ℝ → L2InvWeight a) 2 (volume.restrict (Set.Ioo t₀ T)) :=
    (Lp.memLp u.timeDerivL2).mono_measure (Measure.restrict_mono hsub le_rfl)
  let g : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo t₀ T)) :=
    hmem.toLp (u.timeDerivL2 : ℝ → L2InvWeight a)
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo t₀ T)) := ⟨by simp⟩
  have hL1 := MeasureTheory.Lp.integral_norm_le_mul_norm g
  have hmeas : ((volume.restrict (Set.Ioo t₀ T)) Set.univ ^
      (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal = Real.sqrt (T - t₀) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo,
      show (1 - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr ht₀.2), ← Real.sqrt_eq_rpow]
  rw [hmeas] at hL1
  have hcon1 : ∫ r in Set.Ioo t₀ T, ‖u.timeDerivL2 r‖ = ∫ r in Set.Ioo t₀ T, ‖g r‖ :=
    MeasureTheory.integral_congr_ae
      (hmem.coeFn_toLp.mono fun r hr ↦ by dsimp only [g]; rw [hr])
  have hcon2 : ‖g‖ ^ 2 = ∫ r in Set.Ioo t₀ T, ‖u.timeDerivL2 r‖ ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq g]
    exact MeasureTheory.integral_congr_ae
      (hmem.coeFn_toLp.mono fun r hr ↦ by dsimp only [g]; rw [hr])
  have hint_norm : ‖∫ r in t₀..T, (u.timeDerivL2 : ℝ → L2InvWeight a) r‖ ≤
      Real.sqrt (T - t₀) * ‖g‖ := by
    rw [intervalIntegral.integral_of_le ht₀.2, integral_Ioc_eq_integral_Ioo]
    calc ‖∫ r in Set.Ioo t₀ T, (u.timeDerivL2 : ℝ → L2InvWeight a) r‖
        ≤ ∫ r in Set.Ioo t₀ T, ‖u.timeDerivL2 r‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ r in Set.Ioo t₀ T, ‖g r‖ := hcon1
      _ ≤ Real.sqrt (T - t₀) * ‖g‖ := hL1
  have hint_sq : ‖∫ r in t₀..T, (u.timeDerivL2 : ℝ → L2InvWeight a) r‖ ^ 2 ≤
      T * ∫ r in Set.Ioo t₀ T, ‖u.timeDerivL2 r‖ ^ 2 := by
    calc ‖∫ r in t₀..T, (u.timeDerivL2 : ℝ → L2InvWeight a) r‖ ^ 2
        ≤ (Real.sqrt (T - t₀) * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hint_norm 2
      _ = (T - t₀) * ∫ r in Set.Ioo t₀ T, ‖u.timeDerivL2 r‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht₀.2), hcon2]
      _ ≤ T * ∫ r in Set.Ioo t₀ T, ‖u.timeDerivL2 r‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (sub_le_self T ht₀.1)
            (MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
  linarith

/-! ### Reusable Carleman-to-Hölder balancing and linear interior stability -/

private theorem linear_le_inv_mul_exp {r s : ℝ} (hr : 0 < r) :
    s ≤ (1 / r) * Real.exp (s * r) := by
  have hrs : s * r ≤ Real.exp (s * r) := by linarith [Real.add_one_le_exp (s * r)]
  calc s = (1 / r) * (s * r) := by field_simp [hr.ne']
    _ ≤ (1 / r) * Real.exp (s * r) := mul_le_mul_of_nonneg_left hrs (by positivity)

private theorem sq_le_four_div_sq_mul_exp {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    s ^ 2 ≤ (4 / r ^ 2) * Real.exp (s * r) := by
  have h2 : s * r / 2 ≤ Real.exp (s * r / 2) := by linarith [Real.add_one_le_exp (s * r / 2)]
  have hsq : (s * r / 2) ^ 2 ≤ Real.exp (s * r / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  rw [← Real.exp_nat_mul, show (2 : ℕ) * (s * r / 2) = s * r by push_cast; ring] at hsq
  calc s ^ 2 = (4 / r ^ 2) * (s * r / 2) ^ 2 := by field_simp [hr.ne']; ring
    _ ≤ (4 / r ^ 2) * Real.exp (s * r) := mul_le_mul_of_nonneg_left hsq (by positivity)

private theorem holder_shift_bound {a : ℝ → ℝ} {ha : IsDegenerateWeight a}
    {T t₀ M lam s₁ C_bdry s : ℝ} (hT : 0 < T) (ht₀ : t₀ ∈ Set.Ioo 0 T) (hM : 0 < M)
    (hlam : 0 < lam) (hs₁ : 0 < s₁) (hC : 0 < C_bdry) (hs : 0 ≤ s)
    (u : SpaceTimeH2H1 ha T) (huM : ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ≤ M)
    (hcar : ∀ r : ℝ, s₁ ≤ r →
      carlemanBulkLHS T a lam r u ≤
        C_bdry * r *
          ((r * lam * carlemanWeight lam T *
                ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
              ‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2) *
              Real.exp (2 * r * carlemanWeight lam T) +
            (r * lam * ‖u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 +
              ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2) *
              Real.exp (2 * r))) :
    let φT := carlemanWeight lam T
    let α₀ := carlemanWeight lam t₀ - 1
    let KT : ℝ := 2 + 2 * T * C_bdry * (lam * φT * (4 / φT ^ 2) + 1 / φT)
    let K0 : ℝ := 2 * T * C_bdry * (lam * (4 / α₀ ^ 2) + 1 / α₀)
    ‖u.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩‖ ^ 2 ≤
      max KT K0 * Real.exp (3 * s₁ * φT) *
        (‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (3 * s * φT) +
          M ^ 2 * Real.exp (-s * α₀)) := by
  intro φT α₀ KT K0
  let φ0 := carlemanWeight lam t₀
  have hφT_gt1 : 1 < φT := by
    dsimp only [φT]; rw [carlemanWeight_apply, Real.one_lt_exp_iff]; exact mul_pos hlam hT
  have hφ0_gt1 : 1 < φ0 := by
    dsimp only [φ0]; rw [carlemanWeight_apply, Real.one_lt_exp_iff]; exact mul_pos hlam ht₀.1
  have hα₀ : 0 < α₀ := sub_pos.mpr hφ0_gt1
  have hφT_pos : 0 < φT := by linarith
  have hφ0_pos : 0 < φ0 := by linarith
  let C₇ : ℝ := max KT K0
  let C₈ : ℝ := C₇ * Real.exp (3 * s₁ * φT)
  let D₀ : ℝ := ‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖
  have huT_le : ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 ≤ D₀ ^ 2 := by
    have h := H1InvWeight.norm_toL2Inv_le (u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩)
    rw [← SpaceTimeH2H1.atL2_def] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hu0_le : ‖u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 ≤ M ^ 2 := by
    have h := (H1InvWeight.norm_toL2Inv_le (u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩)).trans huM
    rw [← SpaceTimeH2H1.atL2_def] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hu0H1_le : ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) huM 2
  let s' := s + s₁
  have hs' : s₁ ≤ s' := by linarith
  have hs'_pos : 0 ≤ s' := by linarith
  have hbulk := exp_mul_integral_timeDeriv_le_carlemanBulkLHS hT
    (Set.Ioo_subset_Icc_self ht₀) hlam.le hs'_pos u
  have hslice := norm_atL2_sq_le_atL2_T_add_integral_timeDeriv hT (Set.Ioo_subset_Icc_self ht₀) u
  have hint_le : ∫ t in Set.Ioo t₀ T, ‖u.timeDerivL2 t‖ ^ 2 ≤
      Real.exp (-(2 * s' * φ0)) * carlemanBulkLHS T a lam s' u := by
    rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hbulk
  have hbd_rhs : carlemanBulkLHS T a lam s' u ≤
      C_bdry * s' * (s' * lam * φT + 1) * D₀ ^ 2 * Real.exp (2 * s' * φT) +
      C_bdry * s' * (s' * lam + 1) * M ^ 2 * Real.exp (2 * s') := by
    have h1 : s' * lam * φT * ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 + D₀ ^ 2 ≤
        (s' * lam * φT + 1) * D₀ ^ 2 := by
      have hnn : 0 ≤ s' * lam * φT := by positivity
      calc s' * lam * φT * ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 + D₀ ^ 2
          ≤ s' * lam * φT * D₀ ^ 2 + D₀ ^ 2 := by gcongr
        _ = (s' * lam * φT + 1) * D₀ ^ 2 := by ring
    have h2 : s' * lam * ‖u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 +
          ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 ≤ (s' * lam + 1) * M ^ 2 := by
      have hnn : 0 ≤ s' * lam := by positivity
      calc s' * lam * ‖u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 +
            ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2
          ≤ s' * lam * M ^ 2 + M ^ 2 := add_le_add (mul_le_mul_of_nonneg_left hu0_le hnn) hu0H1_le
        _ = (s' * lam + 1) * M ^ 2 := by ring
    have hcb : 0 ≤ C_bdry * s' := by positivity
    calc carlemanBulkLHS T a lam s' u
        ≤ C_bdry * s' * (((s' * lam * φT + 1) * D₀ ^ 2) * Real.exp (2 * s' * φT) +
            ((s' * lam + 1) * M ^ 2) * Real.exp (2 * s')) :=
          (hcar s' hs').trans (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
              (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)) hcb)
      _ = _ := by ring
  have hs_T := linear_le_inv_mul_exp (s := s') hφT_pos
  have hs2_T := sq_le_four_div_sq_mul_exp hφT_pos hs'_pos
  have hs_0 := linear_le_inv_mul_exp (s := s') hα₀
  have hs2_0 := sq_le_four_div_sq_mul_exp hα₀ hs'_pos
  have hexp_neg_le : Real.exp (-(2 * s' * φ0)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hexp_0 : Real.exp (-(2 * s' * φ0)) * Real.exp (2 * s') = Real.exp (-(2 * s' * α₀)) := by
    rw [← Real.exp_add]; congr 1; dsimp only [α₀, φ0]; ring
  have htermT : 2 * T * (Real.exp (-(2 * s' * φ0)) *
        (C_bdry * s' * (s' * lam * φT + 1) * D₀ ^ 2 * Real.exp (2 * s' * φT))) ≤
      (2 * T * C_bdry * (lam * φT * (4 / φT ^ 2) + 1 / φT)) * D₀ ^ 2 *
        Real.exp (3 * s' * φT) := by
    have hpoly : C_bdry * s' * (s' * lam * φT + 1) ≤
        C_bdry * (lam * φT * (4 / φT ^ 2) + 1 / φT) * Real.exp (s' * φT) := by
      calc C_bdry * s' * (s' * lam * φT + 1)
          = C_bdry * (lam * φT * s' ^ 2 + s') := by ring
        _ ≤ C_bdry * (lam * φT * ((4 / φT ^ 2) * Real.exp (s' * φT)) +
              (1 / φT) * Real.exp (s' * φT)) := by gcongr
        _ = _ := by ring
    have hexp3 : Real.exp (s' * φT) * Real.exp (2 * s' * φT) = Real.exp (3 * s' * φT) := by
      rw [← Real.exp_add]; congr 1; ring
    calc 2 * T * (Real.exp (-(2 * s' * φ0)) *
          (C_bdry * s' * (s' * lam * φT + 1) * D₀ ^ 2 * Real.exp (2 * s' * φT)))
        = 2 * T * (C_bdry * s' * (s' * lam * φT + 1) * D₀ ^ 2 *
            (Real.exp (-(2 * s' * φ0)) * Real.exp (2 * s' * φT))) := by ring
      _ ≤ 2 * T * (C_bdry * (lam * φT * (4 / φT ^ 2) + 1 / φT) * Real.exp (s' * φT) *
            D₀ ^ 2 * (1 * Real.exp (2 * s' * φT))) := by gcongr
      _ = (2 * T * C_bdry * (lam * φT * (4 / φT ^ 2) + 1 / φT)) * D₀ ^ 2 *
            (Real.exp (s' * φT) * Real.exp (2 * s' * φT)) := by ring
      _ = _ := by rw [hexp3]
  have hterm0 : 2 * T * (Real.exp (-(2 * s' * φ0)) *
        (C_bdry * s' * (s' * lam + 1) * M ^ 2 * Real.exp (2 * s'))) ≤
      K0 * M ^ 2 * Real.exp (-(s' * α₀)) := by
    have hpoly : C_bdry * s' * (s' * lam + 1) ≤
        C_bdry * (lam * (4 / α₀ ^ 2) + 1 / α₀) * Real.exp (s' * α₀) := by
      calc C_bdry * s' * (s' * lam + 1)
          = C_bdry * (lam * s' ^ 2 + s') := by ring
        _ ≤ C_bdry * (lam * ((4 / α₀ ^ 2) * Real.exp (s' * α₀)) +
              (1 / α₀) * Real.exp (s' * α₀)) := by gcongr
        _ = _ := by ring
    have hexp1 : Real.exp (s' * α₀) * Real.exp (-(2 * s' * α₀)) = Real.exp (-(s' * α₀)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc 2 * T * (Real.exp (-(2 * s' * φ0)) *
          (C_bdry * s' * (s' * lam + 1) * M ^ 2 * Real.exp (2 * s')))
        = 2 * T * (C_bdry * s' * (s' * lam + 1) * M ^ 2 *
            (Real.exp (-(2 * s' * φ0)) * Real.exp (2 * s'))) := by ring
      _ ≤ 2 * T * (C_bdry * (lam * (4 / α₀ ^ 2) + 1 / α₀) * Real.exp (s' * α₀) *
            M ^ 2 * Real.exp (-(2 * s' * α₀))) := by rw [hexp_0]; gcongr
      _ = K0 * M ^ 2 * (Real.exp (s' * α₀) * Real.exp (-(2 * s' * α₀))) := by
            dsimp only [K0]; ring
      _ = _ := by rw [hexp1]
  have hexp_T2 : 2 * D₀ ^ 2 ≤ 2 * D₀ ^ 2 * Real.exp (3 * s' * φT) :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have hint_comb : 2 * T * ∫ t in Set.Ioo t₀ T, ‖u.timeDerivL2 t‖ ^ 2 ≤
      (2 * T * C_bdry * (lam * φT * (4 / φT ^ 2) + 1 / φT)) * D₀ ^ 2 *
        Real.exp (3 * s' * φT) + K0 * M ^ 2 * Real.exp (-(s' * α₀)) := by
    calc 2 * T * ∫ t in Set.Ioo t₀ T, ‖u.timeDerivL2 t‖ ^ 2
        ≤ 2 * T * (Real.exp (-(2 * s' * φ0)) *
            (C_bdry * s' * (s' * lam * φT + 1) * D₀ ^ 2 * Real.exp (2 * s' * φT) +
              C_bdry * s' * (s' * lam + 1) * M ^ 2 * Real.exp (2 * s'))) :=
          mul_le_mul_of_nonneg_left
            (hint_le.trans (mul_le_mul_of_nonneg_left hbd_rhs (Real.exp_pos _).le))
            (by positivity)
      _ = 2 * T * (Real.exp (-(2 * s' * φ0)) *
            (C_bdry * s' * (s' * lam * φT + 1) * D₀ ^ 2 * Real.exp (2 * s' * φT))) +
          2 * T * (Real.exp (-(2 * s' * φ0)) *
            (C_bdry * s' * (s' * lam + 1) * M ^ 2 * Real.exp (2 * s'))) := by ring
      _ ≤ _ := add_le_add htermT hterm0
  have hcomb : ‖u.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩‖ ^ 2 ≤
      C₇ * D₀ ^ 2 * Real.exp (3 * s' * φT) + C₇ * M ^ 2 * Real.exp (-(s' * α₀)) := by
    have hle_T : KT * D₀ ^ 2 * Real.exp (3 * s' * φT) ≤
        C₇ * D₀ ^ 2 * Real.exp (3 * s' * φT) := by gcongr; exact le_max_left _ _
    have hle_0 : K0 * M ^ 2 * Real.exp (-(s' * α₀)) ≤
        C₇ * M ^ 2 * Real.exp (-(s' * α₀)) := by gcongr; exact le_max_right _ _
    calc ‖u.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩‖ ^ 2
        ≤ 2 * ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
            2 * T * ∫ r in Set.Ioo t₀ T, ‖u.timeDerivL2 r‖ ^ 2 := hslice
      _ ≤ 2 * D₀ ^ 2 +
            ((2 * T * C_bdry * (lam * φT * (4 / φT ^ 2) + 1 / φT)) * D₀ ^ 2 *
              Real.exp (3 * s' * φT) + K0 * M ^ 2 * Real.exp (-(s' * α₀))) :=
          add_le_add (mul_le_mul_of_nonneg_left huT_le zero_le_two) hint_comb
      _ ≤ 2 * D₀ ^ 2 * Real.exp (3 * s' * φT) +
            ((2 * T * C_bdry * (lam * φT * (4 / φT ^ 2) + 1 / φT)) * D₀ ^ 2 *
              Real.exp (3 * s' * φT) + K0 * M ^ 2 * Real.exp (-(s' * α₀))) := by gcongr
      _ = KT * D₀ ^ 2 * Real.exp (3 * s' * φT) + K0 * M ^ 2 * Real.exp (-(s' * α₀)) := by
            dsimp only [KT]; ring
      _ ≤ C₇ * D₀ ^ 2 * Real.exp (3 * s' * φT) + C₇ * M ^ 2 * Real.exp (-(s' * α₀)) :=
            add_le_add hle_T hle_0
  have hshiftT : C₇ * D₀ ^ 2 * Real.exp (3 * s' * φT) =
      C₈ * (D₀ ^ 2 * Real.exp (3 * s * φT)) := by
    have hexp_s : Real.exp (3 * s' * φT) = Real.exp (3 * s₁ * φT) * Real.exp (3 * s * φT) := by
      rw [← Real.exp_add]; congr 1; dsimp only [s']; ring
    dsimp only [C₈]; rw [hexp_s]; ring
  have hshift0 : C₇ * M ^ 2 * Real.exp (-(s' * α₀)) ≤ C₈ * (M ^ 2 * Real.exp (-s * α₀)) := by
    have hexp_sub : Real.exp (-(s' * α₀)) = Real.exp (-(s₁ * α₀)) * Real.exp (-s * α₀) := by
      rw [← Real.exp_add]; congr 1; dsimp only [s']; ring
    have hle1 : Real.exp (-(s₁ * α₀)) ≤ Real.exp (3 * s₁ * φT) :=
      Real.exp_le_exp.mpr ((neg_nonpos.mpr (mul_nonneg hs₁.le hα₀.le)).trans (by positivity))
    rw [hexp_sub]
    calc C₇ * M ^ 2 * (Real.exp (-(s₁ * α₀)) * Real.exp (-s * α₀))
        ≤ C₇ * M ^ 2 * (Real.exp (3 * s₁ * φT) * Real.exp (-s * α₀)) := by gcongr
      _ = C₈ * (M ^ 2 * Real.exp (-s * α₀)) := by dsimp only [C₈]; ring
  calc ‖u.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩‖ ^ 2
      ≤ C₇ * D₀ ^ 2 * Real.exp (3 * s' * φT) + C₇ * M ^ 2 * Real.exp (-(s' * α₀)) := hcomb
    _ ≤ C₈ * (D₀ ^ 2 * Real.exp (3 * s * φT)) + C₈ * (M ^ 2 * Real.exp (-s * α₀)) :=
        add_le_add hshiftT.le hshift0
    _ = C₈ * (D₀ ^ 2 * Real.exp (3 * s * φT) + M ^ 2 * Real.exp (-s * α₀)) := by ring

/-- General Carleman-to-Hölder interior stability reduction: any Carleman bulk bound of the
standard boundary form implies interior `L^2_{1/a}` Hölder stability on `(0, T)`. -/
theorem holder_of_carlemanBulkLHS {a : ℝ → ℝ} {ha : IsDegenerateWeight a}
    {T t₀ M lam s₁ C_bdry : ℝ} (hT : 0 < T) (ht₀ : t₀ ∈ Set.Ioo 0 T) (hM : 0 < M)
    (hlam : 0 < lam) (hs₁ : 0 < s₁) (hC : 0 < C_bdry) :
    ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ u : SpaceTimeH2H1 ha T,
      ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ≤ M →
      (∀ s : ℝ, s₁ ≤ s →
        carlemanBulkLHS T a lam s u ≤
          C_bdry * s *
            ((s * lam * carlemanWeight lam T *
                  ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
                ‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2) *
                Real.exp (2 * s * carlemanWeight lam T) +
              (s * lam * ‖u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 +
                ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2) *
                Real.exp (2 * s))) →
      ‖u.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩‖ ≤
        C * (‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ θ +
          ‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖) := by
  let φT := carlemanWeight lam T
  let φ0 := carlemanWeight lam t₀
  let α₀ := φ0 - 1
  have hφT_gt1 : 1 < φT := by
    dsimp only [φT]; rw [carlemanWeight_apply, Real.one_lt_exp_iff]; exact mul_pos hlam hT
  have hφ0_gt1 : 1 < φ0 := by
    dsimp only [φ0]; rw [carlemanWeight_apply, Real.one_lt_exp_iff]; exact mul_pos hlam ht₀.1
  have hα₀ : 0 < α₀ := sub_pos.mpr hφ0_gt1
  have hφT_pos : 0 < φT := by linarith
  let KT : ℝ := 2 + 2 * T * C_bdry * (lam * φT * (4 / φT ^ 2) + 1 / φT)
  let K0 : ℝ := 2 * T * C_bdry * (lam * (4 / α₀ ^ 2) + 1 / α₀)
  let C₇ : ℝ := max KT K0
  have hC₇_pos : 0 < C₇ := lt_of_lt_of_le (by positivity : 0 < KT) (le_max_left _ _)
  let C₈ : ℝ := C₇ * Real.exp (3 * s₁ * φT)
  have hC₈_pos : 0 < C₈ := mul_pos hC₇_pos (Real.exp_pos _)
  let θ : ℝ := α₀ / (3 * φT + α₀)
  have hden : 0 < 3 * φT + α₀ := by linarith
  have hθ_pos : 0 < θ := div_pos hα₀ hden
  have hθ_lt1 : θ < 1 := (div_lt_one hden).mpr (by linarith)
  let C : ℝ := Real.sqrt (2 * C₈) * max 1 (M ^ (1 - θ))
  have hC_pos : 0 < C := mul_pos (Real.sqrt_pos.mpr (by positivity))
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨C, hC_pos, θ, ⟨hθ_pos, hθ_lt1⟩, fun u huM hcar ↦ ?_⟩
  let D₀ : ℝ := ‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖
  have hD₀_nn : 0 ≤ D₀ := norm_nonneg _
  have hshift : ∀ s : ℝ, 0 ≤ s →
      ‖u.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩‖ ^ 2 ≤
        C₈ * (D₀ ^ 2 * Real.exp (3 * s * φT) + M ^ 2 * Real.exp (-s * α₀)) :=
    fun s hs ↦ holder_shift_bound hT ht₀ hM hlam hs₁ hC hs u huM hcar
  have hrpow_nn : 0 ≤ D₀ ^ θ := Real.rpow_nonneg hD₀_nn _
  by_cases hM_le : M ≤ D₀
  · have h0 := hshift 0 le_rfl
    simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] at h0
    have hsq : ‖u.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩‖ ^ 2 ≤
        (Real.sqrt (2 * C₈) * D₀) ^ 2 := by
      have hM2 : M ^ 2 ≤ D₀ ^ 2 := pow_le_pow_left₀ hM.le hM_le 2
      calc ‖u.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩‖ ^ 2
          ≤ C₈ * (D₀ ^ 2 + M ^ 2) := h0
        _ ≤ C₈ * (D₀ ^ 2 + D₀ ^ 2) := by gcongr
        _ = (Real.sqrt (2 * C₈) * D₀) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    calc ‖u.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩‖
        ≤ Real.sqrt (2 * C₈) * D₀ := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
      _ ≤ Real.sqrt (2 * C₈) * (D₀ ^ θ + D₀) := by gcongr; linarith
      _ ≤ C * (D₀ ^ θ + D₀) := by
          gcongr; exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (le_max_left _ _)
  · push Not at hM_le
    rcases eq_or_lt_of_le hD₀_nn with hD0 | hD0_pos
    · have h0_le : ‖u.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩‖ ^ 2 ≤ 0 := by
        have htend : Tendsto (fun s : ℝ ↦ C₈ * (M ^ 2 * Real.exp (-s * α₀))) atTop (𝓝 0) := by
          have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-s * α₀)) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp (by
              have : (fun s : ℝ ↦ -s * α₀) = fun s : ℝ ↦ (-α₀) * s := by ext s; ring
              rw [this]
              exact Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hα₀) tendsto_id)
          simpa using (hexp.const_mul (M ^ 2)).const_mul C₈
        refine le_of_tendsto_of_tendsto tendsto_const_nhds htend
          (eventually_atTop.mpr ⟨0, fun s hs ↦ ?_⟩)
        have hs' := hshift s hs
        rw [← hD0] at hs'
        simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add]
          using hs'
      have hzero : ‖u.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩‖ = 0 := by
        nlinarith [norm_nonneg (u.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩),
          sq_nonneg ‖u.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩‖]
      rw [hzero]
      exact mul_nonneg hC_pos.le (add_nonneg hrpow_nn hD₀_nn)
    · have hlog_pos : 0 < Real.log (M / D₀) := Real.log_pos ((one_lt_div hD0_pos).mpr hM_le)
      let s : ℝ := (2 / (3 * φT + α₀)) * Real.log (M / D₀)
      have hs := hshift s (mul_pos (div_pos two_pos hden) hlog_pos).le
      have hdiv_pos : 0 < M / D₀ := div_pos hM hD0_pos
      have hexp1 : D₀ ^ 2 * Real.exp (3 * s * φT) = M ^ (2 - 2 * θ) * D₀ ^ (2 * θ) := by
        have hcoef : 3 * s * φT = (2 - 2 * θ) * Real.log (M / D₀) := by
          dsimp only [s, θ]; field_simp [hden.ne']; ring
        rw [hcoef, mul_comm (2 - 2 * θ), ← Real.rpow_def_of_pos hdiv_pos,
          Real.div_rpow hM.le hD₀_nn, mul_div_assoc', mul_comm (D₀ ^ 2), mul_div_assoc,
          ← Real.rpow_natCast D₀ 2, ← Real.rpow_sub hD0_pos]
        exact congrArg (fun e ↦ M ^ (2 - 2 * θ) * D₀ ^ e) (by push_cast; ring)
      have hexp2 : M ^ 2 * Real.exp (-s * α₀) = M ^ (2 - 2 * θ) * D₀ ^ (2 * θ) := by
        have hcoef : -s * α₀ = -(2 * θ) * Real.log (M / D₀) := by
          dsimp only [s, θ]; field_simp [hden.ne']
        rw [hcoef, mul_comm (-(2 * θ)), ← Real.rpow_def_of_pos hdiv_pos,
          Real.rpow_neg hdiv_pos.le, Real.div_rpow hM.le hD₀_nn, inv_div,
          mul_div_assoc', mul_comm (M ^ 2), mul_div_assoc, ← Real.rpow_natCast M 2,
          ← Real.rpow_sub hM, mul_comm (D₀ ^ (2 * θ))]
        exact congrArg (fun e ↦ M ^ e * D₀ ^ (2 * θ)) (by push_cast; ring)
      rw [hexp1, hexp2] at hs
      have hsq : ‖u.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩‖ ^ 2 ≤
          (Real.sqrt (2 * C₈) * M ^ (1 - θ) * D₀ ^ θ) ^ 2 := by
        have hpow_m : (M ^ (1 - θ)) ^ 2 = M ^ (2 - 2 * θ) := by
          rw [← Real.rpow_natCast (M ^ (1 - θ)) 2, ← Real.rpow_mul hM.le]
          congr 1; push_cast; ring
        have hpow_d : (D₀ ^ θ) ^ 2 = D₀ ^ (2 * θ) := by
          rw [← Real.rpow_natCast (D₀ ^ θ) 2, ← Real.rpow_mul hD₀_nn]
          congr 1; push_cast; ring
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hpow_m, hpow_d]
        linarith
      calc ‖u.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩‖
          ≤ (Real.sqrt (2 * C₈) * M ^ (1 - θ)) * D₀ ^ θ :=
            le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
        _ ≤ C * D₀ ^ θ := by dsimp only [C]; gcongr; exact le_max_right _ _
        _ ≤ C * (D₀ ^ θ + D₀) := by gcongr; linarith

/-- Linear interior Hölder stability (`Identication_HJ.tex:375-383`, Theorem `15`,
repaired with $G = 0$). -/
theorem linear_interior_holder_stability {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T t₀ M₁ : ℝ} (hT : 0 < T) (ht₀ : t₀ ∈ Set.Ioo 0 T) (hM₁ : 0 < M₁) :
    ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ u : SpaceTimeH2H1 ha T,
      IsLinearBackwardSol T u 0 →
      ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ≤ M₁ →
      ‖u.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩‖ ≤
        C * (‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ θ +
          ‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖) := by
  obtain ⟨lam₀, hlam₀, hglobal⟩ := carlemanEstimate_global ha hT
  let lam := lam₀ + 1
  have hlam : 0 < lam := by linarith
  obtain ⟨s₀, hs₀, C_car, hC_car, hcar⟩ := hglobal lam (by linarith)
  obtain ⟨C, hC, θ, hθ, hhold⟩ := holder_of_carlemanBulkLHS
    (a := a) (ha := ha) (lam := lam) (s₁ := s₀) (C_bdry := C_car) hT ht₀ hM₁ hlam hs₀ hC_car
  refine ⟨C, hC, θ, hθ, fun u hsol huM ↦ hhold u huM fun s hs ↦ ?_⟩
  have h0 := hcar s hs u 0 hsol
  have hz : ∫ t in Set.Ioo (0 : ℝ) T, s * carlemanWeight lam t *
        ‖(0 : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) t‖ ^ 2 *
        Real.exp (2 * s * carlemanWeight lam t) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))]
      with t ht
    rw [ht, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul, Pi.zero_apply]
  rw [hz, mul_zero, zero_add] at h0
  exact h0

/-- Backward uniqueness for the homogeneous linear degenerate parabolic equation. -/
theorem linear_backward_uniqueness {a : ℝ → ℝ} (ha : IsDegenerateWeight a) {T : ℝ} (hT : 0 < T)
    (u : SpaceTimeH2H1 ha T) (hsol : IsLinearBackwardSol T u 0)
    (huT : u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩ = 0) : u = 0 := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  let M₁ : ℝ := ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ + 1
  have h_atL2 : ∀ t₀ (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) T),
      u.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩ = 0 := by
    intro t₀ ht₀
    obtain ⟨_, _, _, hθ, hhold⟩ :=
      linear_interior_holder_stability ha hT ht₀ (by positivity : 0 < M₁)
    have hbd := hhold u hsol (by linarith)
    rw [huT, norm_zero, Real.zero_rpow hθ.1.ne', add_zero, mul_zero] at hbd
    exact norm_eq_zero.mp (le_antisymm hbd (norm_nonneg _))
  have hval_ae : (u.valueL2 : ℝ → L2InvWeight a) =ᵐ[volume.restrict (Set.Ioo 0 T)] 0 := by
    rw [SpaceTimeH2H1.valueL2_def]
    filter_upwards [bochnerRep_ae_eq hT u.toW1L2, ae_restrict_mem measurableSet_Ioo]
      with t ht hmem
    rw [ht, projIcc_of_mem hT.le (Set.Ioo_subset_Icc_self hmem), ← u.atL2_eq_bochnerRep hT]
    exact h_atL2 t hmem
  have hval0 : u.valueL2 = 0 := Lp.ext (hval_ae.trans (Lp.coeFn_zero _ _ _).symm)
  have huW1_val0 : bochnerW1pValue u.uW1 = 0 := by
    apply Lp.ext
    have hcomp : (H1InvWeight.toL2InvL.compLpL 2 (volume.restrict (Set.Ioo 0 T))
          (bochnerW1pValue u.uW1) : ℝ → L2InvWeight a) =ᵐ[volume.restrict (Set.Ioo 0 T)] 0 := by
      have heq : H1InvWeight.toL2InvL.compLpL 2 (volume.restrict (Set.Ioo 0 T))
          (bochnerW1pValue u.uW1) = 0 := by
        rw [← bochnerW1pValue_mapL, ← SpaceTimeH2H1.toW1L2_def, ← SpaceTimeH2H1.valueL2_def, hval0]
      rw [heq]; exact Lp.coeFn_zero _ _ _
    filter_upwards [H1InvWeight.toL2InvL.coeFn_compLpL (bochnerW1pValue u.uW1), hcomp,
      Lp.coeFn_zero (H1InvWeight a) 2 (volume.restrict (Set.Ioo 0 T))] with t h1 h2 h3
    rw [h3, Pi.zero_apply]
    apply H1InvWeight.toL2Inv_injective ha
    rw [← H1InvWeight.toL2InvL_apply, ← h1, h2, Pi.zero_apply, H1InvWeight.toL2Inv_zero]
  have huW1_0 : u.uW1 = 0 := TauCeti.WeakDerivStep.ext (by
    simp only [← bochnerW1pValue_def, huW1_val0, bochnerW1pValue_zero])
  have huH2_0 : u.uH2 = 0 := by
    apply Lp.ext
    have hcompat : H2InvWeight.toH1InvL.compLpL 2 (volume.restrict (Set.Ioo 0 T)) u.uH2 = 0 := by
      rw [u.compat, huW1_0, bochnerW1pValue_zero]
    have hcomp : (H2InvWeight.toH1InvL.compLpL 2 (volume.restrict (Set.Ioo 0 T)) u.uH2 :
          ℝ → H1InvWeight a) =ᵐ[volume.restrict (Set.Ioo 0 T)] 0 := by
      rw [hcompat]; exact Lp.coeFn_zero _ _ _
    filter_upwards [H2InvWeight.toH1InvL.coeFn_compLpL u.uH2, hcomp,
      Lp.coeFn_zero (H2InvWeight a) 2 (volume.restrict (Set.Ioo 0 T))] with t h1 h2 h3
    rw [h3, Pi.zero_apply]
    apply H2InvWeight.toH1Inv_injective ha
    rw [← H2InvWeight.toH1InvL_apply, ← h1, h2, Pi.zero_apply, H2InvWeight.toH1Inv_zero]
  exact SpaceTimeH2H1.ext huH2_0 huW1_0

/-! ### Higher time-derivative inheritance and initial logarithmic stability -/

private theorem SpaceTimeH2H1.inner_aSecondDerivLp_ae {a : ℝ → ℝ} {ha : IsDegenerateWeight a}
    {T : ℝ} (u : SpaceTimeH2H1 ha T) (v : H1InvWeight a) :
    (fun t ↦ ⟪(u.aSecondDerivLp : ℝ → L2InvWeight a) t, v.toL2Inv⟫_ℝ)
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
        fun t ↦ -⟪(u.derivLp : ℝ → Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) t, v.deriv⟫_ℝ := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  have h1 : (u.aSecondDerivLp : ℝ → L2InvWeight a) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ (u.uH2 t).aSecondDeriv := by
    rw [SpaceTimeH2H1.aSecondDerivLp_def]
    filter_upwards [H2InvWeight.aSecondDerivL.coeFn_compLpL u.uH2] with t ht
    rw [ht, H2InvWeight.aSecondDerivL_apply]
  have h2 : (u.derivLp : ℝ → Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
      =ᵐ[volume.restrict (Set.Ioo 0 T)] fun t ↦ (u.uH2 t).deriv := by
    rw [SpaceTimeH2H1.derivLp_def, SpaceTimeH2H1.toW1Deriv_def, bochnerW1pValue_mapL, ← u.compat]
    filter_upwards [H1InvWeight.derivL.coeFn_compLpL
        (H2InvWeight.toH1InvL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) u.uH2),
      H2InvWeight.toH1InvL.coeFn_compLpL u.uH2] with t ha1 ha2
    rw [ha1, ha2, H2InvWeight.toH1InvL_apply, H1InvWeight.derivL_apply, ← H2InvWeight.deriv_eq]
  filter_upwards [h1, h2] with t ht1 ht2
  rw [ht1, ht2, H2InvWeight.inner_aSecondDeriv_eq_neg_inner_deriv ha]

private theorem integral_Ioo_mul_inner_eq_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E} {w : E}
    (hsupp : tsupport ψ ⊆ Set.Ioo (0 : ℝ) T) (hint : Integrable (fun t ↦ ψ t • f t) volume) :
    ∫ t in Set.Ioo (0 : ℝ) T, ψ t * ⟪f t, w⟫_ℝ = innerSL ℝ w (∫ t, ψ t • f t) := by
  calc ∫ t in Set.Ioo (0 : ℝ) T, ψ t * ⟪f t, w⟫_ℝ
      = ∫ t, innerSL ℝ w (ψ t • f t) := by
        rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
        congr 1; ext t
        by_cases ht : t ∈ Set.Ioo (0 : ℝ) T
        · simp [ht, innerSL_apply_apply, real_inner_comm w]
        · have h0 : ψ t = 0 := by by_contra hne; exact ht (hsupp (subset_tsupport _ hne))
          simp [ht, h0]
    _ = innerSL ℝ w (∫ t, ψ t • f t) :=
        ContinuousLinearMap.integral_comp_comm (innerSL ℝ w) hint

private theorem SpaceTimeH2H1.integral_testFun_inner_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : ℝ}
    (U : BochnerW1p T 2 E) (w : E) (φ : 𝓓((⟨Set.Ioo 0 T, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ∫ t in Set.Ioo 0 T, (φ : ℝ → ℝ) t * ⟪(bochnerW1pDeriv U : ℝ → E) t, w⟫_ℝ =
      -∫ t in Set.Ioo 0 T, lineDeriv ℝ (φ : ℝ → ℝ) t 1 * ⟪(bochnerW1pValue U : ℝ → E) t, w⟫_ℝ := by
  let ΩT : Opens ℝ := ⟨Set.Ioo 0 T, isOpen_Ioo⟩
  let φ' : 𝓓(ΩT, ℝ) :=
    _root_.TestFunction.lineDerivCLM (n := (⊤ : ℕ∞)) (k := (⊤ : ℕ∞)) ℝ (1 : ℝ) φ
  have hφ' : ∀ t, (φ' : ℝ → ℝ) t = lineDeriv ℝ (φ : ℝ → ℝ) t 1 := fun t ↦
    _root_.TestFunction.lineDerivCLM_apply_of_le (n := (⊤ : ℕ∞)) (k := (⊤ : ℕ∞)) le_top
      (𝕜 := ℝ) (v := (1 : ℝ)) (f := φ) (x := t)
  have hw_weak := (hasWeakLineDerivOn_bochnerW1p U).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hi_u : Integrable (fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 • (bochnerW1pValue U : ℝ → E) t)
      volume := by
    simpa only [hφ'] using
      (hasWeakLineDerivOn_bochnerW1p
        U).locallyIntegrableOn.integrable_smul_left_of_hasCompactSupport
        φ'.continuous φ'.hasCompactSupport φ'.tsupport_subset
  have hi_d : Integrable (fun t ↦ (φ : ℝ → ℝ) t • (bochnerW1pDeriv U : ℝ → E) t) volume :=
    (hasWeakLineDerivOn_bochnerW1p
      U).locallyIntegrableOn_deriv.integrable_smul_left_of_hasCompactSupport
      φ.continuous φ.hasCompactSupport φ.tsupport_subset
  have hsupp' : tsupport (fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1) ⊆ Set.Ioo (0 : ℝ) T := by
    have hfun : (fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1) = (φ' : ℝ → ℝ) := funext fun t ↦ (hφ' t).symm
    rw [hfun]; exact φ'.tsupport_subset
  rw [integral_Ioo_mul_inner_eq_innerSL φ.tsupport_subset hi_d,
    integral_Ioo_mul_inner_eq_innerSL hsupp' hi_u, hw_weak, map_neg, neg_neg]

/-- Higher time-derivative inheritance: if `u` solves `u_t - a u_{xx} = 0` and `u_t` belongs
to `SpaceTimeH2H1 ha T`, then `u_t` also solves `(u_t)_t - a (u_t)_{xx} = 0`. -/
theorem SpaceTimeH2H1.isLinearBackwardSol_of_hasTimeDeriv {a : ℝ → ℝ}
    {ha : IsDegenerateWeight a} {T : ℝ} (hT : 0 < T) {u ut : SpaceTimeH2H1 ha T}
    (hsol : IsLinearBackwardSol T u 0) (hderiv : u.HasTimeDeriv ut) :
    IsLinearBackwardSol T ut 0 := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  rw [isLinearBackwardSol_iff] at hsol ⊢
  have hu_sol : u.timeDerivL2 = u.aSecondDerivLp := sub_eq_zero.mp hsol
  have hut_val : ut.valueL2 = u.timeDerivL2 := hasTimeDeriv_toW1L2 hderiv
  have hut_deriv : ut.derivLp = u.timeDerivDeriv := by
    rw [SpaceTimeH2H1.derivLp_def, SpaceTimeH2H1.timeDerivDeriv_def]
    calc bochnerW1pValue ut.toW1Deriv
        = H1InvWeight.derivL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T))
            (bochnerW1pValue ut.uW1) := by
          rw [SpaceTimeH2H1.toW1Deriv_def, bochnerW1pValue_mapL]
      _ = H1InvWeight.derivL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T))
            (bochnerW1pDeriv u.uW1) := by
          rw [SpaceTimeH2H1.hasTimeDeriv_iff] at hderiv
          exact congrArg
            (H1InvWeight.derivL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) hderiv
      _ = bochnerW1pDeriv u.toW1Deriv := by
          rw [SpaceTimeH2H1.toW1Deriv_def, bochnerW1pDeriv_mapL]
  let F : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo 0 T)) :=
    ut.timeDerivL2 - ut.aSecondDerivLp
  let ΩT : Opens ℝ := ⟨Set.Ioo 0 T, isOpen_Ioo⟩
  have htest : ∀ (φ : 𝓓(ΩT, ℝ)) (v : H1InvWeight a),
      ∫ t in Set.Ioo 0 T, (φ : ℝ → ℝ) t * ⟪(F : ℝ → L2InvWeight a) t, v.toL2Inv⟫_ℝ = 0 := by
    intro φ v
    have h1 : ∫ t in Set.Ioo 0 T, (φ : ℝ → ℝ) t * ⟪(ut.timeDerivL2 : ℝ → _) t, v.toL2Inv⟫_ℝ =
        -∫ t in Set.Ioo 0 T, lineDeriv ℝ (φ : ℝ → ℝ) t 1 *
          ⟪(ut.valueL2 : ℝ → _) t, v.toL2Inv⟫_ℝ := by
      rw [SpaceTimeH2H1.timeDerivL2_def, SpaceTimeH2H1.valueL2_def]
      exact SpaceTimeH2H1.integral_testFun_inner_eq ut.toW1L2 v.toL2Inv φ
    have h1' : ∫ t in Set.Ioo 0 T, lineDeriv ℝ (φ : ℝ → ℝ) t 1 *
          ⟪(ut.valueL2 : ℝ → _) t, v.toL2Inv⟫_ℝ =
        -∫ t in Set.Ioo 0 T, lineDeriv ℝ (φ : ℝ → ℝ) t 1 *
          ⟪(u.derivLp : ℝ → _) t, v.deriv⟫_ℝ := by
      rw [hut_val, hu_sol, ← MeasureTheory.integral_neg]
      exact MeasureTheory.integral_congr_ae ((u.inner_aSecondDerivLp_ae v).mono fun t ht ↦ by
        dsimp only at ht ⊢; rw [ht]; ring)
    have h2 : ∫ t in Set.Ioo 0 T, (φ : ℝ → ℝ) t * ⟪(ut.aSecondDerivLp : ℝ → _) t, v.toL2Inv⟫_ℝ =
        -∫ t in Set.Ioo 0 T, (φ : ℝ → ℝ) t * ⟪(ut.derivLp : ℝ → _) t, v.deriv⟫_ℝ := by
      rw [← MeasureTheory.integral_neg]
      exact MeasureTheory.integral_congr_ae ((ut.inner_aSecondDerivLp_ae v).mono fun t ht ↦ by
        dsimp only at ht ⊢; rw [ht]; ring)
    have h2' : -∫ t in Set.Ioo 0 T, (φ : ℝ → ℝ) t * ⟪(ut.derivLp : ℝ → _) t, v.deriv⟫_ℝ =
        ∫ t in Set.Ioo 0 T, lineDeriv ℝ (φ : ℝ → ℝ) t 1 * ⟪(u.derivLp : ℝ → _) t, v.deriv⟫_ℝ := by
      rw [hut_deriv, SpaceTimeH2H1.timeDerivDeriv_def, SpaceTimeH2H1.derivLp_def]
      linarith [SpaceTimeH2H1.integral_testFun_inner_eq u.toW1Deriv v.deriv φ]
    have hsub_int : ∫ t in Set.Ioo 0 T, (φ : ℝ → ℝ) t * ⟪(F : ℝ → _) t, v.toL2Inv⟫_ℝ =
        (∫ t in Set.Ioo 0 T, (φ : ℝ → ℝ) t * ⟪(ut.timeDerivL2 : ℝ → _) t, v.toL2Inv⟫_ℝ) -
          ∫ t in Set.Ioo 0 T, (φ : ℝ → ℝ) t * ⟪(ut.aSecondDerivLp : ℝ → _) t, v.toL2Inv⟫_ℝ := by
      have hi1 : IntegrableOn
          (fun t ↦ (φ : ℝ → ℝ) t * ⟪(ut.timeDerivL2 : ℝ → _) t, v.toL2Inv⟫_ℝ) (Set.Ioo 0 T) := by
        have hloc := ((hasWeakLineDerivOn_bochnerW1p ut.toW1L2).locallyIntegrableOn_deriv)
          |>.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
          φ.tsupport_subset
        exact ((innerSL ℝ v.toL2Inv).integrable_comp hloc).integrableOn.congr_fun_ae
          (Eventually.of_forall fun t ↦ by
            simp [← SpaceTimeH2H1.timeDerivL2_def, innerSL_apply_apply, real_inner_comm v.toL2Inv])
      have hi2 : IntegrableOn
          (fun t ↦ (φ : ℝ → ℝ) t * ⟪(ut.aSecondDerivLp : ℝ → _) t, v.toL2Inv⟫_ℝ)
          (Set.Ioo 0 T) := by
        have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) := ⟨by simp⟩
        have hF : Integrable (fun t ↦ ⟪(ut.aSecondDerivLp : ℝ → _) t, v.toL2Inv⟫_ℝ)
            (volume.restrict (Set.Ioo 0 T)) :=
          ((innerSL ℝ v.toL2Inv).integrable_comp
            ((Lp.memLp ut.aSecondDerivLp).integrable (by norm_num))).congr
            (Eventually.of_forall fun t ↦ by
              dsimp only; rw [innerSL_apply_apply, real_inner_comm])
        obtain ⟨t₁, _, ht₁⟩ := isCompact_Icc.exists_isMaxOn
          (⟨0, left_mem_Icc.mpr hT.le⟩ : (Set.Icc (0 : ℝ) T).Nonempty)
          φ.continuous.norm.continuousOn
        refine (hF.norm.const_mul ‖(φ : ℝ → ℝ) t₁‖).mono'
          ((φ.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
            hF.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs ((φ : ℝ → ℝ) t),
          ← Real.norm_eq_abs ⟪_, _⟫_ℝ]
        exact mul_le_mul_of_nonneg_right (ht₁ (Set.Ioo_subset_Icc_self ht)) (norm_nonneg _)
      have hcon : ∫ t in Set.Ioo 0 T, (φ : ℝ → ℝ) t * ⟪(F : ℝ → _) t, v.toL2Inv⟫_ℝ =
          ∫ t in Set.Ioo 0 T, ((φ : ℝ → ℝ) t * ⟪(ut.timeDerivL2 : ℝ → _) t, v.toL2Inv⟫_ℝ -
            (φ : ℝ → ℝ) t * ⟪(ut.aSecondDerivLp : ℝ → _) t, v.toL2Inv⟫_ℝ) := by
        refine MeasureTheory.integral_congr_ae
          ((Lp.coeFn_sub ut.timeDerivL2 ut.aSecondDerivLp).mono fun t ht ↦ ?_)
        change (φ : ℝ → ℝ) t * ⟪(ut.timeDerivL2 - ut.aSecondDerivLp) t, v.toL2Inv⟫_ℝ = _
        rw [ht, Pi.sub_apply, inner_sub_left]; ring
      rw [hcon, MeasureTheory.integral_sub hi1 hi2]
    rw [hsub_int, h1, h1', h2, h2']; ring
  have hae_v : ∀ v : H1InvWeight a,
      ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ⟪(F : ℝ → L2InvWeight a) t, v.toL2Inv⟫_ℝ = 0 := by
    intro v
    rw [ae_restrict_iff' measurableSet_Ioo]
    have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) := ⟨by simp⟩
    have hloc : LocallyIntegrableOn (fun t ↦ ⟪(F : ℝ → L2InvWeight a) t, v.toL2Inv⟫_ℝ)
        (Set.Ioo 0 T) volume :=
      IntegrableOn.locallyIntegrableOn <|
        ((innerSL ℝ v.toL2Inv).integrable_comp ((Lp.memLp F).integrable (by norm_num))).congr
          (Eventually.of_forall fun t ↦ by
            dsimp only; rw [innerSL_apply_apply, real_inner_comm])
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgc hgs ↦ ?_
    calc ∫ t, g t • ⟪(F : ℝ → L2InvWeight a) t, v.toL2Inv⟫_ℝ
        = ∫ t in Set.Ioo 0 T, g t * ⟪(F : ℝ → L2InvWeight a) t, v.toL2Inv⟫_ℝ := by
          rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
          congr 1; ext t
          by_cases ht : t ∈ Set.Ioo (0 : ℝ) T
          · simp [ht, smul_eq_mul]
          · have hg0 : g t = 0 := by by_contra hne; exact ht (hgs (subset_tsupport g hne))
            simp [ht, hg0]
      _ = 0 := htest ⟨g, hg, hgc, hgs⟩ v
  have : SeparableSpace (H1InvWeight a) := H1InvWeight.separableSpace a
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (H1InvWeight a)
  apply Lp.ext
  filter_upwards [(ae_ball_iff hSc).mpr fun v _ ↦ hae_v v,
    Lp.coeFn_zero (L2InvWeight a) 2 (volume.restrict (Set.Ioo 0 T))] with t ht h0
  rw [h0, Pi.zero_apply]
  have hall1 : ∀ v : H1InvWeight a, ⟪F t, H1InvWeight.toL2InvL v⟫_ℝ = 0 :=
    congrFun (Continuous.ext_on hSd
      (continuous_const.inner H1InvWeight.toL2InvL.continuous) continuous_const
      fun s hs ↦ by rw [H1InvWeight.toL2InvL_apply]; exact ht s hs)
  have hall2 : ∀ w : L2InvWeight a, ⟪F t, w⟫_ℝ = 0 :=
    congrFun (Continuous.ext_on (H1InvWeight.denseRange_toL2Inv ha)
      (continuous_const.inner continuous_id) continuous_const
      (by rintro _ ⟨v, rfl⟩; exact hall1 v))
  have hsq := hall2 (F t)
  rw [real_inner_self_eq_norm_sq] at hsq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private theorem integral_exp_neg_carleman_le {T lam s : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    (hs : 0 < s) :
    ∫ t in Set.Ioo 0 T, Real.exp (-2 * s * (carlemanWeight lam t - 1)) ≤ 1 / (2 * s * lam) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (lam * t) * Real.exp (-2 * s * (carlemanWeight lam t - 1))
  let G : ℝ → ℝ := fun t ↦ -(1 / (2 * s * lam)) * Real.exp (-2 * s * (carlemanWeight lam t - 1))
  have hg_cont : Continuous g := by dsimp only [g]; simp_rw [carlemanWeight_def]; fun_prop
  have hderiv : ∀ t ∈ Set.uIcc 0 T, HasDerivAt G (g t) t := by
    intro t _
    have h1 : HasDerivAt (fun r : ℝ ↦ carlemanWeight lam r - 1)
        (lam * carlemanWeight lam t) t := by
      rw [carlemanWeight_def]
      simpa [mul_comm] using (((hasDerivAt_id t).const_mul lam).exp).sub_const 1
    refine (((h1.const_mul (-2 * s)).exp).const_mul (-(1 / (2 * s * lam)))).congr_deriv ?_
    dsimp only [g]; rw [carlemanWeight_apply]; field_simp [hs.ne', hlam.ne']
  have hle : ∫ t in Set.Ioo 0 T, Real.exp (-2 * s * (carlemanWeight lam t - 1)) ≤
      ∫ t in Set.Ioo 0 T, g t := by
    have hcont0 : Continuous (fun t ↦ Real.exp (-2 * s * (carlemanWeight lam t - 1))) := by
      simp_rw [carlemanWeight_def]; fun_prop
    refine setIntegral_mono_on
      (hcont0.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      (hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) measurableSet_Ioo
      fun t ht ↦ le_mul_of_one_le_left (Real.exp_pos _).le
        (Real.one_le_exp (mul_nonneg hlam.le ht.1.le))
  have heq_Ioo : ∫ t in Set.Ioo 0 T, g t = G T - G 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable 0 T)]
  have hG_bd : G T - G 0 ≤ 1 / (2 * s * lam) := by
    dsimp only [G]
    rw [carlemanWeight_apply lam 0, mul_zero, Real.exp_zero, sub_self, mul_zero,
      Real.exp_zero, mul_one]
    have : 0 ≤ (1 / (2 * s * lam)) * Real.exp (-2 * s * (carlemanWeight lam T - 1)) := by
      positivity
    linarith
  exact hle.trans (heq_Ioo ▸ hG_bd)

private theorem exp_neg_linear_add_rpow_le {C₂ α : ℝ} (hC₂ : 0 ≤ C₂)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C₄ > 0, ∀ ξ : ℝ, 0 < ξ → Real.exp (-2 * ξ + C₂ * ξ ^ α) ≤ C₄ * ξ ^ (-α) := by
  let R : ℝ := max 1 ((max C₂ 1) ^ (1 / (1 - α)))
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  let C₄ : ℝ := max 1 (R ^ α * Real.exp (C₂ * R ^ α))
  refine ⟨C₄, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ξ hξ ↦ ?_⟩
  have hξα_pos : 0 < ξ ^ α := Real.rpow_pos_of_pos hξ α
  have hprod : ξ ^ α * Real.exp (-2 * ξ + C₂ * ξ ^ α) ≤ C₄ := by
    rcases le_or_gt ξ R with hξR | hRξ
    · have h1 : ξ ^ α ≤ R ^ α := Real.rpow_le_rpow hξ.le hξR hα.1.le
      have h2 : -2 * ξ + C₂ * ξ ^ α ≤ C₂ * R ^ α := by
        have : -2 * ξ ≤ 0 := by linarith
        nlinarith
      calc ξ ^ α * Real.exp (-2 * ξ + C₂ * ξ ^ α)
          ≤ R ^ α * Real.exp (C₂ * R ^ α) :=
            mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le
              (Real.rpow_nonneg hR_pos.le _)
        _ ≤ C₄ := le_max_right _ _
    · have h1ξ : 1 ≤ ξ := hR1.trans hRξ.le
      have hC_le : C₂ ≤ ξ ^ (1 - α) := by
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _)
          ((le_max_right _ _).trans hRξ.le) h1α.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1α.ne', Real.rpow_one] at hpow
        exact (le_max_left C₂ 1).trans hpow
      have hC_mul : C₂ * ξ ^ α ≤ ξ := by
        calc C₂ * ξ ^ α ≤ ξ ^ (1 - α) * ξ ^ α := mul_le_mul_of_nonneg_right hC_le hξα_pos.le
          _ = ξ ^ ((1 - α) + α) := (Real.rpow_add hξ (1 - α) α).symm
          _ = ξ := by simp
      have hξα_le : ξ ^ α ≤ ξ := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1ξ hα.2.le
      have hξexp : ξ * Real.exp (-ξ) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        linarith [Real.add_one_le_exp ξ]
      calc ξ ^ α * Real.exp (-2 * ξ + C₂ * ξ ^ α)
          ≤ ξ * Real.exp (-ξ) :=
            mul_le_mul hξα_le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le hξ.le
        _ ≤ 1 := hξexp
        _ ≤ C₄ := le_max_left _ _
  calc Real.exp (-2 * ξ + C₂ * ξ ^ α)
      = (ξ ^ α * Real.exp (-2 * ξ + C₂ * ξ ^ α)) * (ξ ^ α)⁻¹ := by field_simp [hξα_pos.ne']
    _ ≤ C₄ * (ξ ^ α)⁻¹ := mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hξα_pos.le)
    _ = C₄ * ξ ^ (-α) := by rw [← Real.rpow_neg hξ.le]

private theorem ut_atL2_sq_bound {a : ℝ → ℝ} {ha : IsDegenerateWeight a}
    {T M₁ lam C_car s t₀ D : ℝ} (hT : 0 < T) (hlam_pos : 0 < lam) (hC_car : 0 < C_car)
    (hM₁ : 0 < M₁) (hs_ge1 : 1 ≤ s) (ht₀ : t₀ ∈ Set.Ioo 0 T)
    (ut utt : SpaceTimeH2H1 ha T) (hutt : ut.HasTimeDeriv utt)
    (huttM : ‖utt.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ≤ M₁)
    (hutt0L2 : ‖utt.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ≤ M₁)
    (hD_ut : ‖ut.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ≤ D)
    (hD_utt : ‖utt.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ≤ D)
    (hD_uttL2 : ‖utt.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ≤ D)
    (hcar_utt : carlemanBulkLHS T a lam s utt ≤
      C_car * s *
        ((s * lam * carlemanWeight lam T *
              ‖utt.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
            ‖utt.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2) *
            Real.exp (2 * s * carlemanWeight lam T) +
          (s * lam * ‖utt.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 +
            ‖utt.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2) *
            Real.exp (2 * s))) :
    let φT := carlemanWeight lam T
    let C₁ : ℝ := 2 + 2 * T * C_car * ((lam * φT + 1) / lam ^ 2 + (lam + 1) / lam ^ 2)
    ‖ut.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩‖ ^ 2 ≤
      C₁ * D ^ 2 * Real.exp (2 * s * φT) +
        C₁ * M₁ ^ 2 * Real.exp (-2 * s * (carlemanWeight lam t₀ - 1)) := by
  intro φT C₁
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
  have hφ_pos : 0 ≤ carlemanWeight lam t₀ := (carlemanWeight_pos _ _).le
  have hbulk := exp_mul_integral_valueL2_le_carlemanBulkLHS hT ht₀ hlam_pos.le hs_pos.le utt
  have hdiv_s2lam2 : 0 < s ^ 2 * lam ^ 2 * Real.exp (2 * s * carlemanWeight lam t₀) := by
    positivity
  have hint_utt : ∫ t in Set.Ioo t₀ T, ‖ut.timeDerivL2 t‖ ^ 2 ≤
      (s ^ 2 * lam ^ 2 * Real.exp (2 * s * carlemanWeight lam t₀))⁻¹ *
        carlemanBulkLHS T a lam s utt := by
    rw [← SpaceTimeH2H1.hasTimeDeriv_toW1L2 hutt, inv_mul_eq_div, le_div_iff₀ hdiv_s2lam2,
      mul_comm]
    exact hbulk
  have hT_sq : s * lam * φT * ‖utt.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
        ‖utt.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 ≤ (s * lam * φT + 1) * D ^ 2 := by
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hD_uttL2 2
    have hsq2 := pow_le_pow_left₀ (norm_nonneg _) hD_utt 2
    have hφT_nn : 0 ≤ φT := (carlemanWeight_pos _ _).le
    have hnn : 0 ≤ s * lam * φT := by positivity
    calc s * lam * φT * ‖utt.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
          ‖utt.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2
        ≤ s * lam * φT * D ^ 2 + D ^ 2 := add_le_add (mul_le_mul_of_nonneg_left hsq1 hnn) hsq2
      _ = (s * lam * φT + 1) * D ^ 2 := by ring
  have h0_sq : s * lam * ‖utt.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 +
        ‖utt.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 ≤ (s * lam + 1) * M₁ ^ 2 := by
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hutt0L2 2
    have hsq2 := pow_le_pow_left₀ (norm_nonneg _) huttM 2
    have hnn : 0 ≤ s * lam := by positivity
    calc s * lam * ‖utt.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 +
          ‖utt.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2
        ≤ s * lam * M₁ ^ 2 + M₁ ^ 2 := add_le_add (mul_le_mul_of_nonneg_left hsq1 hnn) hsq2
      _ = (s * lam + 1) * M₁ ^ 2 := by ring
  have hcar_bd : carlemanBulkLHS T a lam s utt ≤
      C_car * s * (s * lam * φT + 1) * D ^ 2 * Real.exp (2 * s * φT) +
        C_car * s * (s * lam + 1) * M₁ ^ 2 * Real.exp (2 * s) := by
    calc carlemanBulkLHS T a lam s utt
        ≤ C_car * s * ((s * lam * φT + 1) * D ^ 2 * Real.exp (2 * s * φT) +
            (s * lam + 1) * M₁ ^ 2 * Real.exp (2 * s)) :=
          hcar_utt.trans (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right hT_sq (Real.exp_pos _).le)
              (mul_le_mul_of_nonneg_right h0_sq (Real.exp_pos _).le)) (by positivity))
      _ = _ := by ring
  have hexp_neg_le : (Real.exp (2 * s * carlemanWeight lam t₀))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_exp (by positivity))
  have hcoef_T : (s ^ 2 * lam ^ 2)⁻¹ * (C_car * s * (s * lam * φT + 1)) ≤
      C_car * ((lam * φT + 1) / lam ^ 2) := by
    have hlin : s * lam * φT + 1 ≤ s * (lam * φT + 1) := by
      calc s * lam * φT + 1 ≤ s * lam * φT + s := by linarith [hs_ge1]
        _ = s * (lam * φT + 1) := by ring
    calc (s ^ 2 * lam ^ 2)⁻¹ * (C_car * s * (s * lam * φT + 1))
        ≤ (s ^ 2 * lam ^ 2)⁻¹ * (C_car * s * (s * (lam * φT + 1))) := by gcongr
      _ = C_car * ((lam * φT + 1) / lam ^ 2) := by field_simp [hs_pos.ne', hlam_pos.ne']
  have hcoef_0 : (s ^ 2 * lam ^ 2)⁻¹ * (C_car * s * (s * lam + 1)) ≤
      C_car * ((lam + 1) / lam ^ 2) := by
    have hlin : s * lam + 1 ≤ s * (lam + 1) := by
      calc s * lam + 1 ≤ s * lam + s := by linarith [hs_ge1]
        _ = s * (lam + 1) := by ring
    calc (s ^ 2 * lam ^ 2)⁻¹ * (C_car * s * (s * lam + 1))
        ≤ (s ^ 2 * lam ^ 2)⁻¹ * (C_car * s * (s * (lam + 1))) := by gcongr
      _ = C_car * ((lam + 1) / lam ^ 2) := by field_simp [hs_pos.ne', hlam_pos.ne']
  have hexp_split1 : (s ^ 2 * lam ^ 2 * Real.exp (2 * s * carlemanWeight lam t₀))⁻¹ *
        (C_car * s * (s * lam * φT + 1) * D ^ 2 * Real.exp (2 * s * φT)) ≤
      C_car * ((lam * φT + 1) / lam ^ 2) * D ^ 2 * Real.exp (2 * s * φT) := by
    have hφT_nn : 0 ≤ φT := (carlemanWeight_pos _ _).le
    calc (s ^ 2 * lam ^ 2 * Real.exp (2 * s * carlemanWeight lam t₀))⁻¹ *
          (C_car * s * (s * lam * φT + 1) * D ^ 2 * Real.exp (2 * s * φT))
        = ((s ^ 2 * lam ^ 2)⁻¹ * (C_car * s * (s * lam * φT + 1))) * D ^ 2 *
            ((Real.exp (2 * s * carlemanWeight lam t₀))⁻¹ * Real.exp (2 * s * φT)) := by
          rw [mul_inv]; ring
      _ ≤ C_car * ((lam * φT + 1) / lam ^ 2) * D ^ 2 * (1 * Real.exp (2 * s * φT)) := by
          gcongr
      _ = _ := by ring
  have hexp_split2 : (s ^ 2 * lam ^ 2 * Real.exp (2 * s * carlemanWeight lam t₀))⁻¹ *
        (C_car * s * (s * lam + 1) * M₁ ^ 2 * Real.exp (2 * s)) ≤
      C_car * ((lam + 1) / lam ^ 2) * M₁ ^ 2 *
        Real.exp (-2 * s * (carlemanWeight lam t₀ - 1)) := by
    have hexp0 : (Real.exp (2 * s * carlemanWeight lam t₀))⁻¹ * Real.exp (2 * s) =
        Real.exp (-2 * s * (carlemanWeight lam t₀ - 1)) := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    calc (s ^ 2 * lam ^ 2 * Real.exp (2 * s * carlemanWeight lam t₀))⁻¹ *
          (C_car * s * (s * lam + 1) * M₁ ^ 2 * Real.exp (2 * s))
        = ((s ^ 2 * lam ^ 2)⁻¹ * (C_car * s * (s * lam + 1))) * M₁ ^ 2 *
            ((Real.exp (2 * s * carlemanWeight lam t₀))⁻¹ * Real.exp (2 * s)) := by
          rw [mul_inv]; ring
      _ ≤ C_car * ((lam + 1) / lam ^ 2) * M₁ ^ 2 *
            Real.exp (-2 * s * (carlemanWeight lam t₀ - 1)) := by rw [hexp0]; gcongr
  have hslice := norm_atL2_sq_le_atL2_T_add_integral_timeDeriv hT (Set.Ioo_subset_Icc_self ht₀) ut
  have hutT_sq : 2 * ‖ut.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 ≤
      2 * D ^ 2 * Real.exp (2 * s * φT) := by
    have hD2 : ‖ut.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hD_ut 2
    have hφT_nn : 0 ≤ φT := (carlemanWeight_pos _ _).le
    have hexp1 : 1 ≤ Real.exp (2 * s * φT) := Real.one_le_exp (by positivity)
    calc 2 * ‖ut.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2
        ≤ 2 * D ^ 2 := by gcongr
      _ = 2 * D ^ 2 * 1 := (mul_one _).symm
      _ ≤ 2 * D ^ 2 * Real.exp (2 * s * φT) := by gcongr
  have h2T : 2 * T * ∫ t in Set.Ioo t₀ T, ‖ut.timeDerivL2 t‖ ^ 2 ≤
      (2 * T * C_car * ((lam * φT + 1) / lam ^ 2)) * D ^ 2 * Real.exp (2 * s * φT) +
        (2 * T * C_car * ((lam + 1) / lam ^ 2)) * M₁ ^ 2 *
          Real.exp (-2 * s * (carlemanWeight lam t₀ - 1)) := by
    calc 2 * T * ∫ t in Set.Ioo t₀ T, ‖ut.timeDerivL2 t‖ ^ 2
        ≤ 2 * T * ((s ^ 2 * lam ^ 2 * Real.exp (2 * s * carlemanWeight lam t₀))⁻¹ *
            (C_car * s * (s * lam * φT + 1) * D ^ 2 * Real.exp (2 * s * φT) +
              C_car * s * (s * lam + 1) * M₁ ^ 2 * Real.exp (2 * s))) :=
          mul_le_mul_of_nonneg_left
            (hint_utt.trans (mul_le_mul_of_nonneg_left hcar_bd (inv_nonneg.mpr hdiv_s2lam2.le)))
            (by positivity)
      _ = 2 * T * ((s ^ 2 * lam ^ 2 * Real.exp (2 * s * carlemanWeight lam t₀))⁻¹ *
              (C_car * s * (s * lam * φT + 1) * D ^ 2 * Real.exp (2 * s * φT))) +
          2 * T * ((s ^ 2 * lam ^ 2 * Real.exp (2 * s * carlemanWeight lam t₀))⁻¹ *
              (C_car * s * (s * lam + 1) * M₁ ^ 2 * Real.exp (2 * s))) := by ring
      _ ≤ 2 * T * (C_car * ((lam * φT + 1) / lam ^ 2) * D ^ 2 * Real.exp (2 * s * φT)) +
          2 * T * (C_car * ((lam + 1) / lam ^ 2) * M₁ ^ 2 *
            Real.exp (-2 * s * (carlemanWeight lam t₀ - 1))) :=
          add_le_add (mul_le_mul_of_nonneg_left hexp_split1 (by positivity))
            (mul_le_mul_of_nonneg_left hexp_split2 (by positivity))
      _ = _ := by ring
  have hC₁_eq : 2 * D ^ 2 * Real.exp (2 * s * φT) +
      (2 * T * C_car * ((lam * φT + 1) / lam ^ 2)) * D ^ 2 * Real.exp (2 * s * φT) ≤
      C₁ * D ^ 2 * Real.exp (2 * s * φT) := by
    have h1 : 2 + 2 * T * C_car * ((lam * φT + 1) / lam ^ 2) ≤ C₁ := by
      dsimp only [C₁]
      have : 0 ≤ 2 * T * C_car * ((lam + 1) / lam ^ 2) := by positivity
      linarith
    calc 2 * D ^ 2 * Real.exp (2 * s * φT) +
          (2 * T * C_car * ((lam * φT + 1) / lam ^ 2)) * D ^ 2 * Real.exp (2 * s * φT)
        = (2 + 2 * T * C_car * ((lam * φT + 1) / lam ^ 2)) * (D ^ 2 * Real.exp (2 * s * φT)) := by
          ring
      _ ≤ C₁ * (D ^ 2 * Real.exp (2 * s * φT)) := by gcongr
      _ = C₁ * D ^ 2 * Real.exp (2 * s * φT) := by ring
  have hM_term : (2 * T * C_car * ((lam + 1) / lam ^ 2)) * M₁ ^ 2 *
        Real.exp (-2 * s * (carlemanWeight lam t₀ - 1)) ≤
      C₁ * M₁ ^ 2 * Real.exp (-2 * s * (carlemanWeight lam t₀ - 1)) := by
    have hφT_nn : 0 ≤ φT := (carlemanWeight_pos _ _).le
    gcongr; dsimp only [C₁]
    linarith [(by positivity : 0 ≤ 2 * T * C_car * ((lam * φT + 1) / lam ^ 2))]
  calc ‖ut.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩‖ ^ 2
      ≤ 2 * ‖ut.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
          2 * T * ∫ t in Set.Ioo t₀ T, ‖ut.timeDerivL2 t‖ ^ 2 := hslice
    _ ≤ 2 * D ^ 2 * Real.exp (2 * s * φT) +
          ((2 * T * C_car * ((lam * φT + 1) / lam ^ 2)) * D ^ 2 * Real.exp (2 * s * φT) +
            (2 * T * C_car * ((lam + 1) / lam ^ 2)) * M₁ ^ 2 *
              Real.exp (-2 * s * (carlemanWeight lam t₀ - 1))) := add_le_add hutT_sq h2T
    _ = (2 * D ^ 2 * Real.exp (2 * s * φT) +
          (2 * T * C_car * ((lam * φT + 1) / lam ^ 2)) * D ^ 2 * Real.exp (2 * s * φT)) +
        (2 * T * C_car * ((lam + 1) / lam ^ 2)) * M₁ ^ 2 *
          Real.exp (-2 * s * (carlemanWeight lam t₀ - 1)) := by ring
    _ ≤ C₁ * D ^ 2 * Real.exp (2 * s * φT) +
          C₁ * M₁ ^ 2 * Real.exp (-2 * s * (carlemanWeight lam t₀ - 1)) :=
        add_le_add hC₁_eq hM_term

/-- Initial logarithmic stability for the homogeneous linear degenerate parabolic equation
(`Identication_HJ.tex:433-441`, Theorem `thmstab`, repaired with $G = 0$ and $0 < D < 1$). -/
theorem linear_initial_log_stability {a : ℝ → ℝ} (ha : IsDegenerateWeight a) {T M₁ α : ℝ}
    (hT : 0 < T) (hM₁ : 0 < M₁) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∀ u ut utt : SpaceTimeH2H1 ha T,
      u.HasTimeDeriv ut → ut.HasTimeDeriv utt → IsLinearBackwardSol T u 0 →
      ‖utt.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ≤ M₁ →
      let D := ‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ +
          ‖ut.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ +
          ‖utt.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖
      0 < D → D < 1 →
      ‖u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 ≤ C * (Real.log (1 / D)) ^ (-α) := by
  obtain ⟨lam₀, hlam₀, hglobal⟩ := carlemanEstimate_global ha hT
  let lam := lam₀ + 1
  have hlam_pos : 0 < lam := by linarith
  obtain ⟨s₀, hs₀, C_car, hC_car, hcar⟩ := hglobal lam (by linarith)
  let s₁ := max s₀ 1
  let φT := carlemanWeight lam T
  have hφT_pos : 0 < φT := carlemanWeight_pos _ _
  let C₁ : ℝ := 2 + 2 * T * C_car * ((lam * φT + 1) / lam ^ 2 + (lam + 1) / lam ^ 2)
  have hC₁_pos : 0 < C₁ := by positivity
  let C₂ : ℝ := 2 * φT
  let C₃ : ℝ := 2 + 2 * T * C₁ * max T (1 / (2 * lam))
  have hC₃_pos : 0 < C₃ := by positivity
  let C₃' : ℝ := C₃ * Real.exp (C₂ * s₁)
  have hC₃'_pos : 0 < C₃' := mul_pos hC₃_pos (Real.exp_pos _)
  obtain ⟨C₄, hC₄_pos, hlog_bd⟩ := exp_neg_linear_add_rpow_le (by positivity : 0 ≤ C₂) hα
  let C : ℝ := C₃' * C₄ + C₃' * M₁ ^ 2
  refine ⟨C, by positivity, fun u ut utt hut hutt hsol huttM hD_pos hD_lt1 ↦ ?_⟩
  let D := ‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ +
    ‖ut.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ + ‖utt.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖
  have hutt_sol : IsLinearBackwardSol T utt 0 :=
    SpaceTimeH2H1.isLinearBackwardSol_of_hasTimeDeriv hT
      (SpaceTimeH2H1.isLinearBackwardSol_of_hasTimeDeriv hT hsol hut) hutt
  have hD_u : ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ≤ D := by
    have h1 := H1InvWeight.norm_toL2Inv_le (u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩)
    rw [← SpaceTimeH2H1.atL2_def] at h1
    linarith [norm_nonneg (ut.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩),
      norm_nonneg (utt.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩)]
  have hD_ut : ‖ut.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ≤ D := by
    have h1 := H1InvWeight.norm_toL2Inv_le (ut.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩)
    rw [← SpaceTimeH2H1.atL2_def] at h1
    linarith [norm_nonneg (u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩),
      norm_nonneg (utt.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩)]
  have hD_utt : ‖utt.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ≤ D := by
    linarith [norm_nonneg (u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩),
      norm_nonneg (ut.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩)]
  have hD_uttL2 : ‖utt.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ≤ D := by
    have h1 := H1InvWeight.norm_toL2Inv_le (utt.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩)
    rw [← SpaceTimeH2H1.atL2_def] at h1; exact h1.trans hD_utt
  have hutt0L2 : ‖utt.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ≤ M₁ := by
    have h1 := H1InvWeight.norm_toL2Inv_le (utt.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩)
    rw [← SpaceTimeH2H1.atL2_def] at h1; exact h1.trans huttM
  have hut_t₀ : ∀ s : ℝ, s₁ ≤ s → ∀ t₀ (ht₀ : t₀ ∈ Set.Ioo 0 T),
      ‖ut.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩‖ ^ 2 ≤
        C₁ * D ^ 2 * Real.exp (2 * s * φT) +
          C₁ * M₁ ^ 2 * Real.exp (-2 * s * (carlemanWeight lam t₀ - 1)) := by
    intro s hs t₀ ht₀
    have hcar_utt := hcar s ((le_max_left s₀ 1).trans hs) utt 0 hutt_sol
    have hz : ∫ t in Set.Ioo (0 : ℝ) T, s * carlemanWeight lam t *
          ‖(0 : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) t‖ ^ 2 *
          Real.exp (2 * s * carlemanWeight lam t) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))]
        with t ht
      rw [ht, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul, Pi.zero_apply]
    rw [hz, mul_zero, zero_add] at hcar_utt
    exact ut_atL2_sq_bound hT hlam_pos hC_car hM₁ ((le_max_right s₀ 1).trans hs) ht₀ ut utt hutt
      huttM hutt0L2 hD_ut hD_utt hD_uttL2 hcar_utt
  have hu0_s : ∀ s : ℝ, 0 < s →
      ‖u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 ≤
        C₃' * D ^ 2 * Real.exp (C₂ * s) + (C₃' / s) * M₁ ^ 2 := by
    intro s hs
    let s' := s + s₁
    have hs'_pos : 0 < s' := by linarith [lt_of_lt_of_le zero_lt_one (le_max_right s₀ 1)]
    have hslice := norm_atL2_sq_le_atL2_T_add_integral_timeDeriv hT
      (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Set.Icc 0 T) u
    have huT_sq : 2 * ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 ≤
        2 * D ^ 2 * Real.exp (C₂ * s') := by
      have hD2 : ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 ≤ D ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hD_u 2
      have hexp1 : 1 ≤ Real.exp (C₂ * s') := Real.one_le_exp (by positivity)
      calc 2 * ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2
          ≤ 2 * D ^ 2 := by gcongr
        _ = 2 * D ^ 2 * 1 := (mul_one _).symm
        _ ≤ 2 * D ^ 2 * Real.exp (C₂ * s') := by gcongr
    have hae_ut : (fun t₀ ↦ ‖u.timeDerivL2 t₀‖ ^ 2) ≤ᵐ[volume.restrict (Set.Ioo 0 T)]
        fun t₀ ↦ C₁ * D ^ 2 * Real.exp (2 * s' * φT) +
          C₁ * M₁ ^ 2 * Real.exp (-2 * s' * (carlemanWeight lam t₀ - 1)) := by
      have hut_eq := SpaceTimeH2H1.hasTimeDeriv_toW1L2 hut
      filter_upwards [bochnerRep_ae_eq hT ut.toW1L2, ae_restrict_mem measurableSet_Ioo]
        with t₀ ht₀ hmem
      rw [← hut_eq, SpaceTimeH2H1.valueL2_def, ht₀,
        projIcc_of_mem hT.le (Set.Ioo_subset_Icc_self hmem), ← ut.atL2_eq_bochnerRep hT]
      exact hut_t₀ s' (by linarith) t₀ hmem
    have hint_c : IntegrableOn (fun _ : ℝ ↦ C₁ * D ^ 2 * Real.exp (2 * s' * φT))
        (Set.Ioo 0 T) := integrableOn_const (hs := by simp)
    have hint_e : IntegrableOn
        (fun t₀ ↦ C₁ * M₁ ^ 2 * Real.exp (-2 * s' * (carlemanWeight lam t₀ - 1)))
        (Set.Ioo 0 T) := by
      have hc : Continuous
          (fun t₀ ↦ C₁ * M₁ ^ 2 * Real.exp (-2 * s' * (carlemanWeight lam t₀ - 1))) := by
        simp_rw [carlemanWeight_def]; fun_prop
      exact hc.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hint_mono := MeasureTheory.integral_mono_ae
      ((Lp.memLp u.timeDerivL2).integrable_norm_pow two_ne_zero) (hint_c.add hint_e) hae_ut
    simp only [Pi.add_apply] at hint_mono
    rw [MeasureTheory.integral_add hint_c hint_e, setIntegral_const,
      Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_eq_mul,
      MeasureTheory.integral_const_mul] at hint_mono
    have hexp_int := integral_exp_neg_carleman_le hT hlam_pos hs'_pos
    have hbound1 : ‖u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 ≤
        C₃ * D ^ 2 * Real.exp (C₂ * s') + (C₃ / s') * M₁ ^ 2 := by
      have hlam_bd : 1 / (2 * lam) ≤ max T (1 / (2 * lam)) := le_max_right _ _
      have he1 : 2 * T * (T * (C₁ * D ^ 2 * Real.exp (2 * s' * φT))) ≤
          2 * T * C₁ * max T (1 / (2 * lam)) * D ^ 2 * Real.exp (C₂ * s') := by
        dsimp only [C₂]
        rw [show 2 * T * (T * (C₁ * D ^ 2 * Real.exp (2 * s' * φT))) =
            2 * T * C₁ * T * D ^ 2 * Real.exp (2 * φT * s') by ring]
        gcongr; exact le_max_left _ _
      have he2 : 2 * T * (C₁ * M₁ ^ 2 *
            ∫ t₀ in Set.Ioo 0 T, Real.exp (-2 * s' * (carlemanWeight lam t₀ - 1))) ≤
          (C₃ / s') * M₁ ^ 2 := by
        have hm1 : ∫ t₀ in Set.Ioo 0 T,
              Real.exp (-2 * s' * (carlemanWeight lam t₀ - 1)) ≤
            max T (1 / (2 * lam)) / s' := by
          refine hexp_int.trans ?_
          rw [show 1 / (2 * s' * lam) = (1 / (2 * lam)) / s' by
            field_simp [hs'_pos.ne', hlam_pos.ne']]
          exact div_le_div_of_nonneg_right hlam_bd hs'_pos.le
        have hC3_ge : 2 * T * C₁ * max T (1 / (2 * lam)) ≤ C₃ := by dsimp only [C₃]; linarith
        calc 2 * T * (C₁ * M₁ ^ 2 *
              ∫ t₀ in Set.Ioo 0 T, Real.exp (-2 * s' * (carlemanWeight lam t₀ - 1)))
            ≤ 2 * T * (C₁ * M₁ ^ 2 * (max T (1 / (2 * lam)) / s')) := by gcongr
          _ = (2 * T * C₁ * max T (1 / (2 * lam)) / s') * M₁ ^ 2 := by ring
          _ ≤ (C₃ / s') * M₁ ^ 2 := by gcongr
      have hC₃_eq : 2 * D ^ 2 * Real.exp (C₂ * s') +
          2 * T * C₁ * max T (1 / (2 * lam)) * D ^ 2 * Real.exp (C₂ * s') =
          C₃ * D ^ 2 * Real.exp (C₂ * s') := by dsimp only [C₃]; ring
      calc ‖u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2
          ≤ 2 * ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
              2 * T * ∫ r in Set.Ioo 0 T, ‖u.timeDerivL2 r‖ ^ 2 := hslice
        _ ≤ 2 * D ^ 2 * Real.exp (C₂ * s') +
              2 * T * (T * (C₁ * D ^ 2 * Real.exp (2 * s' * φT)) +
                C₁ * M₁ ^ 2 * ∫ t₀ in Set.Ioo 0 T,
                  Real.exp (-2 * s' * (carlemanWeight lam t₀ - 1))) :=
            add_le_add huT_sq (mul_le_mul_of_nonneg_left hint_mono (by positivity))
        _ = 2 * D ^ 2 * Real.exp (C₂ * s') +
              2 * T * (T * (C₁ * D ^ 2 * Real.exp (2 * s' * φT))) +
              2 * T * (C₁ * M₁ ^ 2 * ∫ t₀ in Set.Ioo 0 T,
                Real.exp (-2 * s' * (carlemanWeight lam t₀ - 1))) := by ring
        _ ≤ 2 * D ^ 2 * Real.exp (C₂ * s') +
              2 * T * C₁ * max T (1 / (2 * lam)) * D ^ 2 * Real.exp (C₂ * s') +
              (C₃ / s') * M₁ ^ 2 :=
            add_le_add (add_le_add_right he1 _) he2
        _ = C₃ * D ^ 2 * Real.exp (C₂ * s') + (C₃ / s') * M₁ ^ 2 := by rw [hC₃_eq]
    have hshift_e : C₃ * D ^ 2 * Real.exp (C₂ * s') = C₃' * D ^ 2 * Real.exp (C₂ * s) := by
      have : Real.exp (C₂ * s') = Real.exp (C₂ * s₁) * Real.exp (C₂ * s) := by
        rw [← Real.exp_add]; congr 1; dsimp only [s']; ring
      dsimp only [C₃']; rw [this]; ring
    have hshift_d : (C₃ / s') * M₁ ^ 2 ≤ (C₃' / s) * M₁ ^ 2 := by
      have hC3_le : C₃ ≤ C₃' := by
        dsimp only [C₃']
        exact le_mul_of_one_le_right hC₃_pos.le (Real.one_le_exp (by positivity))
      have hs_le : s ≤ s' := by dsimp only [s']; linarith [(by positivity : 0 ≤ s₁)]
      have hd := div_le_div₀ hC₃'_pos.le hC3_le hs hs_le
      gcongr
    calc ‖u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2
        ≤ C₃ * D ^ 2 * Real.exp (C₂ * s') + (C₃ / s') * M₁ ^ 2 := hbound1
      _ ≤ C₃' * D ^ 2 * Real.exp (C₂ * s) + (C₃' / s) * M₁ ^ 2 :=
          add_le_add hshift_e.le hshift_d
  let ξ : ℝ := Real.log (1 / D)
  have hξ_pos : 0 < ξ := Real.log_pos ((one_lt_div hD_pos).mpr hD_lt1)
  let s : ℝ := ξ ^ α
  have hbd := hu0_s s (Real.rpow_pos_of_pos hξ_pos α)
  have hD_sq : D ^ 2 = Real.exp (-2 * ξ) := by
    have hD_eq : D = Real.exp (-ξ) := by
      rw [Real.exp_neg]; dsimp only [ξ]
      rw [Real.exp_log (one_div_pos.mpr hD_pos), one_div, inv_inv]
    rw [hD_eq, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hexp_comb : D ^ 2 * Real.exp (C₂ * s) = Real.exp (-2 * ξ + C₂ * ξ ^ α) := by
    rw [hD_sq, ← Real.exp_add]
  have hs_inv : 1 / s = ξ ^ (-α) := by dsimp only [s]; rw [one_div, Real.rpow_neg hξ_pos.le]
  calc ‖u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2
      ≤ C₃' * D ^ 2 * Real.exp (C₂ * s) + (C₃' / s) * M₁ ^ 2 := hbd
    _ = C₃' * (D ^ 2 * Real.exp (C₂ * s)) + C₃' * M₁ ^ 2 * (1 / s) := by ring
    _ = C₃' * Real.exp (-2 * ξ + C₂ * ξ ^ α) + C₃' * M₁ ^ 2 * ξ ^ (-α) := by rw [hexp_comb, hs_inv]
    _ ≤ C₃' * (C₄ * ξ ^ (-α)) + C₃' * M₁ ^ 2 * ξ ^ (-α) := by gcongr; exact hlog_bd ξ hξ_pos
    _ = C * ξ ^ (-α) := by dsimp only [C]; ring

end Papers.arxiv_2603_09509
