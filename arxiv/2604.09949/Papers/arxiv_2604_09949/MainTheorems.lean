module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov, "Vorticity-Response
   Blowup in Axisymmetric Models", arXiv:2604.09949, https://arxiv.org/abs/2604.09949. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09949.Lagrangian
public import Papers.arxiv_2604_09949.SmoothConeSolutions

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Papers.arxiv_2604_09949.ViscousCone
import Papers.arxiv_2604_09949.ViscousMoments
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential

/-!
# Continuation Criterion and Main Finite-Time Blowup Theorem (`\nu \ge 0`)

Formalizes Appendix A (`prop:continue`) and Theorem 1 (`thm:main`) of Rishad Shahmurov,
*"Vorticity-Response Blowup in Axisymmetric Models"* (`arXiv:2604.09949`), under standard Lean
axioms: `isConeProfile_of_continuous_antitoneOn_Ioi`, `continuation_beyond_of_sup_bdd`
(`prop:continue`, `(eq:Astar)`, `(eq:massbound)--(eq:higher)`), `viscousLifespanSet`,
`viscousMaxLifespan`, `viscous_cone_blowup`, `main_vorticity_response_blowup` (`thm:main`,
`(eq:amplitude-blowup)--(eq:upperlife)`), and `viscous_cone_bump_witness`. Source discrepancies:
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_09949

open Filter MeasureTheory Set Topology
open scoped Interval ENNReal

section ContinuationCriterion

private lemma IsConeProfile.tendsto_atTop_zero_of_integrable {f : ℝ → ℝ}
    (hf : IsConeProfile f) (hc : Continuous f) (hi : Integrable f) : Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := ∫ y, f y)).div_atTop tendsto_id) (Eventually.of_forall hf.nonneg)
    (eventually_atTop.mpr ⟨1, fun x hx ↦ by
      dsimp only [id]; refine (le_div_iff₀ (by linarith)).mpr ?_
      calc f x * x = ∫ _ in (0 : ℝ)..x, f x := by simp [mul_comm]
        _ ≤ ∫ y in (0 : ℝ)..x, f y := intervalIntegral.integral_mono_on (by linarith)
            (Continuous.intervalIntegrable continuous_const 0 x) (hc.intervalIntegrable 0 x)
            fun _ hy ↦ hf.antitoneOn hy.1 (zero_le_one.trans hx) hy.2
        _ ≤ ∫ y, f y := by rw [intervalIntegral.integral_of_le (by linarith)]
                           exact setIntegral_le_integral hi (ae_of_all _ hf.nonneg)⟩)

/-- A continuous even nonnegative function that is nonincreasing on `(0, \infty)` satisfies
`IsConeProfile` (i.e., is also nonincreasing on `[0, \infty)`). -/
theorem isConeProfile_of_continuous_antitoneOn_Ioi {f : ℝ → ℝ} (hc : Continuous f)
    (heven : ∀ x, f (-x) = f x) (hnonneg : ∀ x, 0 ≤ f x) (hanti : AntitoneOn f (Ioi 0)) :
    IsConeProfile f := by
  refine (isConeProfile_iff f).mpr ⟨heven, hnonneg, fun x hx y hy hxy ↦ ?_⟩
  rcases hx.eq_or_lt with rfl | hx_pos
  · rcases hy.eq_or_lt with hy0 | hy_pos
    · rw [hy0]
    · have hseq : Tendsto (fun n : ℕ ↦ y / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hf_lim : Tendsto (fun n : ℕ ↦ f (y / ((n : ℝ) + 2))) atTop (𝓝 (f 0)) :=
        hc.continuousAt.tendsto.comp hseq
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds hf_lim fun n ↦
        hanti (div_pos hy_pos (by positivity)) hy_pos
          (div_le_self hy_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  · exact hanti hx_pos (hx_pos.trans_le hxy) hxy

private lemma mass_exp_bound_channel_of_Ioo {ν T₁ A B_V : ℝ} (hν : 0 ≤ ν) (hT₁ : 0 < T₁)
    (hA : 0 ≤ A) (hBV : 0 ≤ B_V) {aSelf aOther V : ℝ → ℝ → ℝ}
    (hcl : IsClassicalTwoChannelOn ν T₁ aSelf aOther V)
    (h_cd_x : ∀ t ∈ Ioo 0 T₁, ContDiff ℝ 2 (aSelf t))
    (h_nonneg : ∀ t ∈ Icc 0 T₁, ∀ x, 0 ≤ aSelf t x ∧ 0 ≤ aOther t x)
    (h_A_bdd : ∀ t ∈ Icc 0 T₁, ∀ x, |aSelf t x| + |aOther t x| ≤ A)
    (h_V_bdd : ∀ t ∈ Ioo 0 T₁, ∀ x, |V t x| ≤ B_V) :
    ∀ t ∈ Icc 0 T₁, ∫ x, aSelf t x ≤ (∫ x, aSelf 0 x) * Real.exp (3 * A * t) := by
  obtain ⟨B0, hB0⟩ := hcl.bdd_pos; obtain ⟨B1, hB1⟩ := hcl.bdd_x_pos
  obtain ⟨B2, hB2⟩ := hcl.bdd_xx_pos; obtain ⟨Mt, hMt⟩ := hcl.bdd_t_pos
  obtain ⟨_, hL_s⟩ := hcl.int_pos; obtain ⟨_, hL_o⟩ := hcl.int_neg
  have hPDE := (isTwoChannelModel_iff ..).mp hcl.sol
  have h_prod : ∀ {u v : ℝ → ℝ} {C : ℝ}, Integrable u volume → AEStronglyMeasurable v volume →
      (∀ x, |v x| ≤ C) → Integrable (fun x ↦ u x * v x) volume := fun {u v C} hu hvm hvb ↦
    (hu.abs.const_mul C).mono' (hu.aestronglyMeasurable.mul hvm) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hvb x) (abs_nonneg _))
  let w (η x : ℝ) : ℝ := (1 + η * x ^ 2)⁻¹
  have hw_pos {η : ℝ} (hη : 0 ≤ η) (x : ℝ) : 0 < w η x := inv_pos.mpr (by positivity)
  have hw_le1 {η : ℝ} (hη : 0 ≤ η) (x : ℝ) : w η x ≤ 1 :=
    inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
  have hw_c {η : ℝ} (hη : 0 ≤ η) : Continuous (w η) :=
    (continuous_const.add (continuous_const.mul (continuous_id.pow 2))).inv₀
      fun x ↦ (by positivity : (0 : ℝ) < 1 + η * x ^ 2).ne'
  have hw_d {η : ℝ} (hη : 0 ≤ η) (x : ℝ) : HasDerivAt (w η) (-(2 * η * x) * w η x ^ 2) x := by
    have hq : HasDerivAt (fun y : ℝ ↦ 1 + η * y ^ 2) (2 * η * x) x := by
      simpa using ((hasDerivAt_const x (1 : ℝ)).fun_add
        (((hasDerivAt_id x).pow 2).const_mul η)).congr_deriv (by simp; ring)
    exact (hq.inv (by positivity : (0 : ℝ) < 1 + η * x ^ 2).ne').congr_deriv
      (by dsimp only [w]; field_simp)
  have hw'_le {η : ℝ} (hη : 0 ≤ η) (x : ℝ) : |deriv (w η) x| ≤ Real.sqrt η * w η x := by
    rw [(hw_d hη x).deriv, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
      abs_of_nonneg hη, abs_pow, abs_of_pos (hw_pos hη x), sq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hw_pos hη x).le
    rw [show w η x = (1 + η * x ^ 2)⁻¹ from rfl, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h1 : (Real.sqrt η * |x|) ^ 2 = η * x ^ 2 := by rw [mul_pow, Real.sq_sqrt hη, sq_abs]
    have h2 : Real.sqrt η * (Real.sqrt η * |x|) = η * |x| := by
      rw [← mul_assoc, Real.mul_self_sqrt hη]
    have hsq : Real.sqrt η * (1 + η * x ^ 2) - 2 * η * |x| =
        Real.sqrt η * (1 - Real.sqrt η * |x|) ^ 2 := by rw [← h1, mul_assoc (2 : ℝ), ← h2]; ring
    nlinarith [mul_nonneg (Real.sqrt_nonneg η) (sq_nonneg (1 - Real.sqrt η * |x|))]
  have hw_d2 {η : ℝ} (hη : 0 ≤ η) (x : ℝ) :
      HasDerivAt (deriv (w η)) ((6 * η ^ 2 * x ^ 2 - 2 * η) * w η x ^ 3) x := by
    rw [show deriv (w η) = fun y ↦ -(2 * η * y) * w η y ^ 2 from
      funext fun y ↦ (hw_d hη y).deriv]
    have hlin : HasDerivAt (fun y : ℝ ↦ -(2 * η * y)) (-(2 * η)) x :=
      (((hasDerivAt_id x).const_mul (2 * η)).fun_neg).congr_deriv (by ring)
    have hsq : HasDerivAt (fun y ↦ w η y ^ 2) (2 * w η x * (-(2 * η * x) * w η x ^ 2)) x := by
      simpa only [sq] using ((hw_d hη x).fun_mul (hw_d hη x)).congr_deriv (by ring)
    exact (hlin.fun_mul hsq).congr_deriv (by dsimp only [w]; field_simp; ring)
  have hw''_le {η : ℝ} (hη : 0 ≤ η) (x : ℝ) : |deriv (deriv (w η)) x| ≤ 6 * η * w η x := by
    rw [(hw_d2 hη x).deriv, abs_mul, abs_pow, abs_of_pos (hw_pos hη x), pow_succ (w η x) 2,
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hw_pos hη x).le
    rw [show w η x ^ 2 = (1 + η * x ^ 2)⁻¹ ^ 2 from rfl, inv_pow, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity), abs_le]
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg (η * x ^ 2)]
  have hw_int {η : ℝ} (hη : 0 < η) : Integrable (w η) volume :=
    (integrable_inv_one_add_sq.comp_mul_left' (Real.sqrt_pos.mpr hη).ne').congr
      (ae_of_all _ fun x ↦ by simp only [w, mul_pow, Real.sq_sqrt hη.le])
  have hw_bound {η : ℝ} (hη : 0 < η) (t : ℝ) (ht : t ∈ Icc 0 T₁) : ∫ x, w η x * aSelf t x ≤
      (∫ x, w η x * aSelf 0 x) * Real.exp ((3 * A + 6 * ν * η + Real.sqrt η * B_V) * t) := by
    have hwc := hw_c hη.le; have hwi := hw_int hη
    let W (s : ℝ) : ℝ := ∫ x, w η x * aSelf s x
    have hW_cont : ContinuousOn W (Icc 0 T₁) := continuousOn_of_dominated
      (bound := fun x ↦ B0 * w η x) (fun s hs ↦ (hwc.mul (hcl.cont_pos.comp_continuous
        (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hs, mem_univ _⟩)).aestronglyMeasurable)
      (fun s hs ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos hη.le x), mul_comm B0]
        exact mul_le_mul_of_nonneg_left (hB0 s hs x) (hw_pos hη.le x).le) (hwi.const_mul B0)
      (ae_of_all _ fun x ↦ continuousOn_const.mul (hcl.cont_pos.comp
        (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ x⟩))
    have hW_diff : ∀ s ∈ Ioo 0 T₁, DifferentiableAt ℝ W s ∧
        deriv W s ≤ (3 * A + 6 * ν * η + Real.sqrt η * B_V) * W s := fun s hs ↦ by
      have hs_icc := Ioo_subset_Icc_self hs; have hcd2 := h_cd_x s hs
      have hsl := hcd2.continuous; have hV_c := (hcl.diff_x_vel s hs).continuous
      have hdx_c : Continuous (spaceDeriv aSelf s) :=
        (hcd2.continuous_deriv (by norm_num)).congr fun x ↦ (spaceDeriv_def _ _ _).symm
      have hdxx_c : Continuous (spaceDeriv2 aSelf s) := (hcd2.continuous_iteratedDeriv 2
        (by norm_num)).congr fun x ↦ by
          rw [iteratedDeriv_succ, iteratedDeriv_one, ← spaceDeriv2_def]
      have hdtm : AEStronglyMeasurable (timeDeriv aSelf s) volume := by
        rw [show timeDeriv aSelf s = fun x ↦ aSelf s x ^ 2 + ν * spaceDeriv2 aSelf s x -
            V s x * spaceDeriv aSelf s x from funext fun x ↦ by linarith [(hPDE.1 s hs x).1] ]
        exact (by fun_prop : Continuous fun x ↦ aSelf s x ^ 2 +
          ν * spaceDeriv2 aSelf s x - V s x * spaceDeriv aSelf s x).aestronglyMeasurable
      have hF' := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun τ x ↦ w η x * aSelf τ x) (F' := fun τ x ↦ w η x * timeDeriv aSelf τ x)
        (isOpen_Ioo.mem_nhds hs)
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun τ hτ ↦
          (hwc.mul (h_cd_x τ hτ).continuous).aestronglyMeasurable)
        ((hL_s s hs_icc).1.bdd_mul (c := 1) hwc.aestronglyMeasurable (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (hw_pos hη.le x)]; exact hw_le1 hη.le x))
        (hwc.aestronglyMeasurable.mul hdtm) (ae_of_all _ fun x τ hτ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos hη.le x), mul_comm Mt]
          exact mul_le_mul_of_nonneg_left (hMt τ hτ x) (hw_pos hη.le x).le) (hwi.const_mul Mt)
        (ae_of_all _ fun x τ hτ ↦ ((hcl.diff_t_pos τ hτ x).hasDerivAt.congr_deriv
          (timeDeriv_def _ _ _).symm).const_mul (w η x))).2
      refine ⟨hF'.differentiableAt, ?_⟩
      have hi_d {f : ℝ → ℝ} {K : ℝ} (hf : ∀ x, |deriv f x| ≤ K * w η x) :
          Integrable (deriv f) volume := (hwi.const_mul K).mono' (aestronglyMeasurable_deriv _ _)
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hf x)
      have hw'i := hi_d (hw'_le hη.le); have hw''i := hi_d (hw''_le hη.le)
      have hiw {v : ℝ → ℝ} {C : ℝ} (hvm : AEStronglyMeasurable v volume) (hvb : ∀ x, |v x| ≤ C) :
          Integrable (fun x ↦ w η x * v x) volume := h_prod hwi hvm hvb
      have ha_w := hiw hsl.aestronglyMeasurable (hB0 s hs_icc)
      have ha1 := hiw (by fun_prop : Continuous fun x ↦ aSelf s x ^ 2).aestronglyMeasurable
        fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB0 s hs_icc x) 2
      have ha2 := hiw hdxx_c.aestronglyMeasurable (hB2 s hs)
      have ha3 := hiw
        (by fun_prop : Continuous fun x ↦ V s x * spaceDeriv aSelf s x).aestronglyMeasurable
        fun x ↦ by rw [abs_mul]; exact mul_le_mul (h_V_bdd s hs x) (hB1 s hs x) (abs_nonneg _) hBV
      have hwa' := h_prod hw'i hdx_c.aestronglyMeasurable (hB1 s hs)
      have hwa'' := h_prod hw''i hsl.aestronglyMeasurable (hB0 s hs_icc)
      have hibp1 := integral_mul_deriv_eq_deriv_mul_of_integrable
        (fun x _ ↦ (hw_d hη.le x).differentiableAt.hasDerivAt) (fun x _ ↦ by
          rw [show spaceDeriv aSelf s = deriv (aSelf s) from funext (spaceDeriv_def aSelf s),
            spaceDeriv2_def]
          exact ((((hcd2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
            ).differentiable one_ne_zero) x).hasDerivAt)
        ha2 hwa' (hiw hdx_c.aestronglyMeasurable (hB1 s hs))
      have hibp2 := integral_mul_deriv_eq_deriv_mul_of_integrable
        (fun x _ ↦ (hw_d2 hη.le x).differentiableAt.hasDerivAt)
        (fun x _ ↦ by rw [spaceDeriv_def]; exact (hcd2.differentiable (by norm_num) x).hasDerivAt)
        hwa' hwa'' (h_prod hw'i hsl.aestronglyMeasurable (hB0 s hs_icc))
      have ha_diff : ∫ x, w η x * spaceDeriv2 aSelf s x ≤ 6 * η * W s := by
        have hpos : ∫ x, deriv (deriv (w η)) x * aSelf s x ≤ 6 * η * W s := by
          rw [← integral_const_mul]
          exact integral_mono hwa'' (ha_w.const_mul (6 * η)) fun x ↦
            (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hw''_le hη.le x))
              (h_nonneg s hs_icc x).1).trans_eq (mul_assoc _ _ _)
        change ∫ x, deriv (w η) x * spaceDeriv aSelf s x = _ at hibp2
        change ∫ x, w η x * spaceDeriv2 aSelf s x = _ at hibp1; linarith
      have hV_a_m : AEStronglyMeasurable (V s * aSelf s) volume :=
        (hV_c.mul hsl).aestronglyMeasurable
      have hV_a_bd (x : ℝ) : |(V s * aSelf s) x| ≤ B_V * B0 := by
        rw [Pi.mul_apply, abs_mul]
        exact mul_le_mul (h_V_bdd s hs x) (hB0 s hs_icc x) (abs_nonneg _) hBV
      have hwVa : Integrable ((fun x ↦ w η x * V s x) * aSelf s) volume :=
        (hiw hV_a_m hV_a_bd).congr (ae_of_all _ fun x ↦ by
          dsimp only [Pi.mul_apply]; exact (mul_assoc _ _ _).symm)
      have h12 : Integrable (fun x ↦
          (deriv (w η) x * V s x + w η x * (aSelf s x + aOther s x)) * aSelf s x) volume :=
        ((h_prod hw'i hV_a_m hV_a_bd).add (hiw
          ((hsl.aestronglyMeasurable.add (hL_o s hs_icc).1.aestronglyMeasurable).mul
            hsl.aestronglyMeasurable) fun x ↦ by
          rw [Pi.mul_apply, Pi.add_apply, abs_mul]
          exact mul_le_mul ((abs_add_le _ _).trans (h_A_bdd s hs_icc x)) (hB0 s hs_icc x)
            (abs_nonneg _) hA)).congr (ae_of_all _ fun _ ↦ by
          dsimp only [Pi.add_apply, Pi.mul_apply]; ring)
      have ha_trans : -(∫ x, w η x * (V s x * spaceDeriv aSelf s x)) =
          ∫ x, (deriv (w η) x * V s x + w η x * (aSelf s x + aOther s x)) * aSelf s x := by
        have hibp_v := integral_mul_deriv_eq_deriv_mul_of_integrable
          (u := fun x ↦ w η x * V s x)
          (u' := fun x ↦ deriv (w η) x * V s x + w η x * (aSelf s x + aOther s x))
          (v := aSelf s) (v' := spaceDeriv aSelf s) (fun x _ ↦ by
            have hv := (hPDE.1 s hs x).2.2; rw [spaceDeriv_def] at hv
            simpa only [hv] using (hw_d hη.le x).differentiableAt.hasDerivAt.fun_mul
              (hcl.diff_x_vel s hs x).hasDerivAt)
          (fun x _ ↦ by rw [spaceDeriv_def]; exact (hcd2.differentiable (by norm_num) x).hasDerivAt)
          (ha3.congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply]; ring)) h12 hwVa
        change ∫ x, (w η x * V s x) * spaceDeriv aSelf s x = _ at hibp_v
        rw [show (fun x ↦ w η x * (V s x * spaceDeriv aSelf s x)) =
          fun x ↦ (w η x * V s x) * spaceDeriv aSelf s x from funext fun _ ↦ by ring]; linarith
      have ha_comb : (∫ x, w η x * aSelf s x ^ 2) -
          (∫ x, w η x * (V s x * spaceDeriv aSelf s x)) ≤ (3 * A + Real.sqrt η * B_V) * W s := by
        rw [sub_eq_add_neg, ha_trans, ← integral_add ha1 h12, ← integral_const_mul]
        refine integral_mono (ha1.add h12) (ha_w.const_mul _) fun x ↦ ?_
        have h3 : (aSelf s x + (aSelf s x + aOther s x)) * w η x + deriv (w η) x * V s x ≤
            (3 * A + Real.sqrt η * B_V) * w η x := by
          have : aSelf s x ≤ A := (le_abs_self _).trans
            (by linarith [h_A_bdd s hs_icc x, abs_nonneg (aOther s x)])
          have : aSelf s x + aOther s x ≤ A :=
            (le_abs_self _).trans ((abs_add_le _ _).trans (h_A_bdd s hs_icc x))
          have : deriv (w η) x * V s x ≤ Real.sqrt η * w η x * B_V := (le_abs_self _).trans
            ((abs_mul _ _).le.trans (mul_le_mul (hw'_le hη.le x) (h_V_bdd s hs x)
              (abs_nonneg _) (by positivity)))
          nlinarith [hw_pos hη.le x]
        nlinarith [mul_le_mul_of_nonneg_right h3 (h_nonneg s hs_icc x).1]
      have ha12 : Integrable (fun x ↦ w η x * aSelf s x ^ 2 + ν * (w η x * spaceDeriv2 aSelf s x))
          volume := ha1.add (ha2.const_mul ν)
      have hderiv_eq : deriv W s = (∫ x, w η x * aSelf s x ^ 2) +
          ν * (∫ x, w η x * spaceDeriv2 aSelf s x) -
          ∫ x, w η x * (V s x * spaceDeriv aSelf s x) := by
        rw [hF'.deriv, show (fun x ↦ w η x * timeDeriv aSelf s x) = fun x ↦
          (w η x * aSelf s x ^ 2 + ν * (w η x * spaceDeriv2 aSelf s x)) -
          w η x * (V s x * spaceDeriv aSelf s x) from funext fun x ↦ by
            have hp := (hPDE.1 s hs x).1; linear_combination w η x * hp,
          integral_sub ha12 ha3, integral_add ha1 (ha2.const_mul ν), integral_const_mul]
      rw [hderiv_eq]; nlinarith [mul_le_mul_of_nonneg_left ha_diff hν]
    simpa only [show 3 * (A + (6 * ν * η + Real.sqrt η * B_V) / 3) =
        3 * A + 6 * ν * η + Real.sqrt η * B_V by ring] using
      mass_apriori_bound (A := A + (6 * ν * η + Real.sqrt η * B_V) / 3) hW_cont
        (fun s hs ↦ (hW_diff s hs).1) (fun s hs ↦ by
          have := (hW_diff s hs).2; linarith [show 3 * (A + (6 * ν * η + Real.sqrt η * B_V) / 3) *
            W s = (3 * A + 6 * ν * η + Real.sqrt η * B_V) * W s by ring]) t ht
  intro t ht
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend_w {f : ℝ → ℝ} (hfi : Integrable f volume) (hfn : ∀ x, 0 ≤ f x) :
      Tendsto (fun n : ℕ ↦ ∫ x, w ((n : ℝ) + 1)⁻¹ x * f x) atTop (𝓝 (∫ x, f x)) :=
    tendsto_integral_of_dominated_convergence _
      (fun _ ↦ (hw_c (by positivity)).aestronglyMeasurable.mul hfi.aestronglyMeasurable) hfi
      (fun _ ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos (by positivity) x),
          abs_of_nonneg (hfn x)]
        exact mul_le_of_le_one_left (hfn x) (hw_le1 (by positivity) x))
      (ae_of_all _ fun x ↦ by simpa only [w, zero_mul, add_zero, inv_one, one_mul] using
        (((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.mul_const (x ^ 2))).inv₀
          (by norm_num : (1 : ℝ) + 0 * x ^ 2 ≠ 0)).mul_const _)
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp
      ((3 * A + 6 * ν * ((n : ℝ) + 1)⁻¹ + Real.sqrt ((n : ℝ) + 1)⁻¹ * B_V) * t))
      atTop (𝓝 (Real.exp (3 * A * t))) := by
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero, add_zero, zero_mul] using
      Real.continuous_exp.continuousAt.tendsto.comp ((((tendsto_const_nhds (x := 3 * A)).add
        (hinv.const_mul (6 * ν))).add ((Real.continuous_sqrt.continuousAt.tendsto.comp
        hinv).mul_const B_V)).mul_const t)
  exact le_of_tendsto_of_tendsto' (htend_w (hL_s t ht).1 (fun x ↦ (h_nonneg t ht x).1))
    ((htend_w (hL_s 0 ⟨le_rfl, hT₁.le⟩).1 (fun x ↦ (h_nonneg 0 ⟨le_rfl, hT₁.le⟩ x).1)).mul hexp)
    fun n ↦ hw_bound (by positivity) t ht

/-- **Continuation criterion inside the viscous cone (`prop:continue`, `(eq:Astar)`)**:
if `\nu > 0`, `T > 0`, and a smooth classical two-channel solution `(a_+, a_-, V)` on `[0, T)`
remains inside the viscous cone with uniformly bounded amplitudes
`\sup_{0 \le t < T} (\|a_+(t)\|_\infty + \|a_-(t)\|_\infty) \le A < \infty`, then there exist
`T' > T` and a smooth classical two-channel solution `(a_+', a_-', V')` on `[0, T')` inside the
viscous cone extending `(a_+, a_-, V)` on `[0, T)`. -/
theorem continuation_beyond_of_sup_bdd {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    {aPos aNeg V : ℝ → ℝ → ℝ} (hs : IsSmoothViscousConeSolutionOn ν T aPos aNeg V)
    (hA : ∃ A : ℝ, ∀ t ∈ Ico 0 T, ∀ x : ℝ, |aPos t x| + |aNeg t x| ≤ A) :
    ∃ T' > T, ∃ aPos' aNeg' V' : ℝ → ℝ → ℝ,
      IsSmoothViscousConeSolutionOn ν T' aPos' aNeg' V' ∧
      ∀ t ∈ Ico 0 T, ∀ x : ℝ, aPos' t x = aPos t x ∧ aNeg' t x = aNeg t x ∧ V' t x = V t x := by
  obtain ⟨hs_sol, hs_cone⟩ := (isSmoothViscousConeSolutionOn_iff ..).mp hs
  obtain ⟨A_raw, hA_raw⟩ := hA
  set A : ℝ := max A_raw 0; have hA0 : 0 ≤ A := le_max_right _ _
  have hAbdd t (ht : t ∈ Ico 0 T) x : |aPos t x| + |aNeg t x| ≤ A :=
    (hA_raw t ht x).trans (le_max_left _ _)
  have hcone' := (isInViscousCone_iff ..).mp hs_cone
  have hPDE := (isTwoChannelModel_iff ..).mp hs_sol.sol
  have heq_abs {f : ℝ → ℝ} (hf : IsConeProfile f) : (fun x ↦ |f x|) = f :=
    funext fun x ↦ abs_of_nonneg (hf.nonneg x)
  have hmass t (ht : t ∈ Ico 0 T) : (∫ x, aPos t x) ≤ (∫ x, aPos 0 x) * Real.exp (3 * A * T) ∧
      (∫ x, aNeg t x) ≤ (∫ x, aNeg 0 x) * Real.exp (3 * A * T) := by
    have hT₁ : (t + T) / 2 ∈ Ioo 0 T := ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
    have hcl := hs_sol.isClassicalTwoChannelOn hT₁
    obtain ⟨L, hL⟩ := hcl.int_pos; obtain ⟨Ln, hLn⟩ := hcl.int_neg
    have hL0 : 0 ≤ L + Ln := add_nonneg ((integral_nonneg fun _ ↦ abs_nonneg _).trans
      (hL 0 ⟨le_rfl, hT₁.1.le⟩).2) ((integral_nonneg fun _ ↦ abs_nonneg _).trans
      (hLn 0 ⟨le_rfl, hT₁.1.le⟩).2)
    have hBV s (hs' : s ∈ Ioo 0 ((t + T) / 2)) x : |V s x| ≤ L + Ln := by
      have hsT : s ∈ Ioo 0 T := ⟨hs'.1, hs'.2.trans hT₁.2⟩
      have hsv := velocity_apriori_bound (hPDE.2 s hsT) (fun z ↦ by
          have hv := (hPDE.1 s hsT z).2.2; rw [spaceDeriv_def] at hv; rw [← hv]
          exact ((contDiffAt_space_of_cd isOpen_Ioo ((hs_sol.smooth_vel 1).mono
            (prod_mono_left Ioo_subset_Ico_self)) hsT z).differentiableAt one_ne_zero).hasDerivAt)
        (fun z ↦ (hcone'.1 s (Ioo_subset_Ico_self hsT)).1.nonneg z)
        (fun z ↦ (hcone'.1 s (Ioo_subset_Ico_self hsT)).2.nonneg z)
        (hL s (Ioo_subset_Icc_self hs')).1 (hLn s (Ioo_subset_Icc_self hs')).1 x
      have hp_eq : ∫ y, aPos s y = ∫ y, |aPos s y| := by
        rw [heq_abs (hcone'.1 s (Ioo_subset_Ico_self hsT)).1]
      have hn_eq : ∫ y, aNeg s y = ∫ y, |aNeg s y| := by
        rw [heq_abs (hcone'.1 s (Ioo_subset_Ico_self hsT)).2]
      linarith [(hL s (Ioo_subset_Icc_self hs')).2, (hLn s (Ioo_subset_Icc_self hs')).2]
    have hsub : Icc 0 ((t + T) / 2) ⊆ Ico 0 T := Icc_subset_Ico_right hT₁.2
    have hexp := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2.le (by positivity : 0 ≤ 3 * A))
    have hmc {aP aN : ℝ → ℝ → ℝ} (hcl' : IsClassicalTwoChannelOn ν ((t + T) / 2) aP aN V)
        (hcd' : ∀ s ∈ Ioo 0 ((t + T) / 2), ContDiff ℝ 2 (aP s))
        (hnn' : ∀ s ∈ Icc 0 ((t + T) / 2), ∀ x, 0 ≤ aP s x ∧ 0 ≤ aN s x)
        (hbd' : ∀ s ∈ Icc 0 ((t + T) / 2), ∀ x, |aP s x| + |aN s x| ≤ A) :
        ∫ x, aP t x ≤ (∫ x, aP 0 x) * Real.exp (3 * A * T) :=
      (mass_exp_bound_channel_of_Ioo hν.le hT₁.1 hA0 hL0 hcl' hcd' hnn' hbd' hBV t
        ⟨ht.1, by linarith [ht.2]⟩).trans
        (mul_le_mul_of_nonneg_left hexp (integral_nonneg fun x ↦ (hnn' 0 ⟨le_rfl, hT₁.1.le⟩ x).1))
    exact ⟨hmc hcl (fun s hs' ↦ (slice_cd_of_Ico hs_sol.smooth_pos
        (hsub (Ioo_subset_Icc_self hs'))).of_le (by simp))
        (fun s hs' x ↦ ⟨(hcone'.1 s (hsub hs')).1.nonneg x, (hcone'.1 s (hsub hs')).2.nonneg x⟩)
        (fun s hs' x ↦ hAbdd s (hsub hs') x),
      hmc hcl.swap (fun s hs' ↦ (slice_cd_of_Ico hs_sol.smooth_neg
        (hsub (Ioo_subset_Icc_self hs'))).of_le (by simp))
        (fun s hs' x ↦ ⟨(hcone'.1 s (hsub hs')).2.nonneg x, (hcone'.1 s (hsub hs')).1.nonneg x⟩)
        (fun s hs' x ↦ by linarith [hAbdd s (hsub hs') x])⟩
  obtain ⟨C1, hC1⟩ := higher_deriv_apriori_bound hν.le hT hA0 hs_sol.sol (fun t ht x ↦
    (contDiffAt_space_of_cd isOpen_Ioo ((hs_sol.smooth_vel 1).mono
      (prod_mono_left Ioo_subset_Ico_self)) ht x).differentiableAt one_ne_zero)
    hs_sol.smooth_pos hs_sol.smooth_neg hs_sol.smooth_vel hAbdd ((isSmoothTwoChannelData_iff ..).mp
      (hs_sol.isSmoothTwoChannelData_at ⟨le_rfl, hT⟩)).2.2.2.2.2.2 hs_sol.bdd_derivs 1
  let Mp := (∫ x, aPos 0 x) * Real.exp (3 * A * T)
  let Mn := (∫ x, aNeg 0 x) * Real.exp (3 * A * T)
  let B₀ : ℝ := 1 + 2 * A + Mp + Mn + max C1 0
  have hMp0 : 0 ≤ Mp := mul_nonneg (integral_nonneg fun x ↦ (hcone'.1 0 ⟨le_rfl, hT⟩).1.nonneg x)
    (Real.exp_pos _).le
  have hMn0 : 0 ≤ Mn := mul_nonneg (integral_nonneg fun x ↦ (hcone'.1 0 ⟨le_rfl, hT⟩).2.nonneg x)
    (Real.exp_pos _).le
  have hB₀ : 0 < B₀ := by dsimp only [B₀]; linarith [le_max_right C1 0]
  obtain ⟨δ, _, hLoc⟩ := exists_local_isSmoothTwoChannelSolutionOn hν hB₀
  let t₀ : ℝ := max 0 (T - δ / 2)
  have ht₀ : t₀ ∈ Ico 0 T := ⟨le_max_left _ _, max_lt hT (by linarith)⟩
  have hT_lt : T < t₀ + δ := by linarith [le_max_right (0 : ℝ) (T - δ / 2)]
  have hsi := hs_sol.int_slices t₀ ht₀
  have hd_L1 {f : ℝ → ℝ} (hpr : IsConeProfile f) (hcd : ContDiff ℝ (⊤ : ℕ∞) f)
      (hfi : Integrable f) (hf0 : f 0 ≤ A) : ∫ x, |deriv f x| ≤ B₀ := by
    rw [hpr.integral_abs_deriv_eq_two_mul_zero (hcd.differentiable (by simp))
      ((hcd.of_le (m := 1) (by simp)).continuous_deriv le_rfl)
      (hpr.tendsto_atTop_zero_of_integrable hcd.continuous hfi)]
    dsimp only [B₀]; linarith [hf0, le_max_right C1 0]
  obtain ⟨aP₂, aN₂, V₂, h2_sol, h2_p0, h2_n0⟩ := hLoc (hs_sol.isSmoothTwoChannelData_at ht₀)
    (fun x ↦ ⟨by dsimp only [B₀]; linarith [hAbdd t₀ ht₀ x, abs_nonneg (aNeg t₀ x),
        le_max_right C1 0],
      by dsimp only [B₀]; linarith [hAbdd t₀ ht₀ x, abs_nonneg (aPos t₀ x), le_max_right C1 0]⟩)
    (by rw [heq_abs (hcone'.1 t₀ ht₀).1]; dsimp only [B₀, Mp]
        linarith [(hmass t₀ ht₀).1, le_max_right C1 0])
    (by rw [heq_abs (hcone'.1 t₀ ht₀).2]; dsimp only [B₀, Mn]
        linarith [(hmass t₀ ht₀).2, le_max_right C1 0])
    (fun x ↦ by
      have h1 := hC1 t₀ ht₀ x; simp only [iteratedDeriv_one] at h1
      exact ⟨by dsimp only [B₀]; linarith [h1.1, le_max_left C1 0],
        by dsimp only [B₀]; linarith [h1.2, le_max_left C1 0]⟩)
    (hd_L1 (hcone'.1 t₀ ht₀).1 (slice_cd_of_Ico hs_sol.smooth_pos ht₀) hsi.1
      ((le_abs_self _).trans (by linarith [hAbdd t₀ ht₀ 0, abs_nonneg (aNeg t₀ 0)])))
    (hd_L1 (hcone'.1 t₀ ht₀).2 (slice_cd_of_Ico hs_sol.smooth_neg ht₀) hsi.2.1
      ((le_abs_self _).trans (by linarith [hAbdd t₀ ht₀ 0, abs_nonneg (aPos t₀ 0)])))
  have hglue := isSmoothTwoChannelSolutionOn_glue hν.le ht₀ hT_lt hs_sol h2_sol
    (fun x ↦ congrFun h2_p0 x) (fun x ↦ congrFun h2_n0 x)
  exact ⟨t₀ + δ, hT_lt, _, _, _, (isSmoothViscousConeSolutionOn_iff ..).mpr
    ⟨hglue, hglue.isInViscousCone hν.le (hT.trans hT_lt)
      (by simpa [hT] using (hcone'.1 0 ⟨le_rfl, hT⟩).1)
      (by simpa [hT] using (hcone'.1 0 ⟨le_rfl, hT⟩).2)⟩, fun t ht x ↦ by simp [ht.2]⟩

end ContinuationCriterion

section MainBlowupTheorem

/-- Admissible lifespan times `T > 0` for which a smooth classical two-channel solution in the
viscous cone exists on `[0, T)` with initial data `(a_{+,0}, a_{-,0})`. -/
def viscousLifespanSet (ν : ℝ) (aPos₀ aNeg₀ : ℝ → ℝ) : Set ℝ :=
  {T : ℝ | 0 < T ∧ ∃ aPos aNeg V : ℝ → ℝ → ℝ,
    IsSmoothViscousConeSolutionOn ν T aPos aNeg V ∧ aPos 0 = aPos₀ ∧ aNeg 0 = aNeg₀}

/-- Membership characterization for `viscousLifespanSet`. -/
@[simp] theorem mem_viscousLifespanSet_iff (ν T : ℝ) (aPos₀ aNeg₀ : ℝ → ℝ) :
    T ∈ viscousLifespanSet ν aPos₀ aNeg₀ ↔ 0 < T ∧ ∃ aPos aNeg V : ℝ → ℝ → ℝ,
      IsSmoothViscousConeSolutionOn ν T aPos aNeg V ∧ aPos 0 = aPos₀ ∧ aNeg 0 = aNeg₀ := by rfl

/-- Maximal lifespan `T_*` of the smooth viscous two-channel solution starting at
`(a_{+,0}, a_{-,0})`. -/
def viscousMaxLifespan (ν : ℝ) (aPos₀ aNeg₀ : ℝ → ℝ) : ℝ :=
  sSup (viscousLifespanSet ν aPos₀ aNeg₀)

/-- Definitional formula for `viscousMaxLifespan`. -/
theorem viscousMaxLifespan_def (ν : ℝ) (aPos₀ aNeg₀ : ℝ → ℝ) :
    viscousMaxLifespan ν aPos₀ aNeg₀ = sSup (viscousLifespanSet ν aPos₀ aNeg₀) := by rfl

private lemma viscousLifespanSet_nonempty {ν : ℝ} (hν : 0 < ν) {aPos₀ aNeg₀ : ℝ → ℝ}
    (hData : IsSmoothTwoChannelData aPos₀ aNeg₀) (hp₀ : IsConeProfile aPos₀)
    (hn₀ : IsConeProfile aNeg₀) : (viscousLifespanSet ν aPos₀ aNeg₀).Nonempty := by
  have hd := (isSmoothTwoChannelData_iff aPos₀ aNeg₀).mp hData
  obtain ⟨C0, hC0⟩ := hd.2.2.2.2.2.2 0; obtain ⟨C1, hC1⟩ := hd.2.2.2.2.2.2 1
  have hnn (f : ℝ → ℝ) : 0 ≤ ∫ x, |f x| := integral_nonneg fun _ ↦ abs_nonneg _
  let B₀ := 1 + C0 + C1 + (∫ x, |aPos₀ x|) + (∫ x, |aNeg₀ x|) +
    (∫ x, |deriv aPos₀ x|) + (∫ x, |deriv aNeg₀ x|)
  have hle : C0 ≤ B₀ ∧ C1 ≤ B₀ ∧ (∫ x, |aPos₀ x|) ≤ B₀ ∧ (∫ x, |aNeg₀ x|) ≤ B₀ ∧
      (∫ x, |deriv aPos₀ x|) ≤ B₀ ∧ (∫ x, |deriv aNeg₀ x|) ≤ B₀ ∧ 0 < B₀ := by
    dsimp only [B₀]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [(abs_nonneg _).trans
      (hC0 0).1, (abs_nonneg _).trans (hC1 0).1, hnn aPos₀, hnn aNeg₀,
      hnn (deriv aPos₀), hnn (deriv aNeg₀)]
  obtain ⟨δ, hδ, hLoc⟩ := exists_local_isSmoothTwoChannelSolutionOn hν hle.2.2.2.2.2.2
  obtain ⟨aP, aN, V, hs, hp0, hn0⟩ := hLoc hData
    (fun x ↦ by simpa [iteratedDeriv_zero] using ⟨(hC0 x).1.trans hle.1, (hC0 x).2.trans hle.1⟩)
    hle.2.2.1 hle.2.2.2.1
    (fun x ↦ by
      rw [← congrFun (iteratedDeriv_one (f := aPos₀)) x,
        ← congrFun (iteratedDeriv_one (f := aNeg₀)) x]
      exact ⟨(hC1 x).1.trans hle.2.1, (hC1 x).2.trans hle.2.1⟩)
    hle.2.2.2.2.1 hle.2.2.2.2.2.1
  exact ⟨δ, hδ, aP, aN, V, (isSmoothViscousConeSolutionOn_iff ..).mpr
    ⟨hs, hs.isInViscousCone hν.le hδ (hp0.symm ▸ hp₀) (hn0.symm ▸ hn₀)⟩, hp0, hn0⟩

private lemma not_mem_viscousLifespanSet_of_fujita {ν T S : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (hTS : T ≤ S) {aPos₀ aNeg₀ : ℝ → ℝ} (hp₀ : IsConeProfile aPos₀) (hn₀ : IsConeProfile aNeg₀)
    (hcrit : (1 < T * ∫ x, aPos₀ x * fujitaKernel ν T x) ∨
      (1 < T * ∫ x, aNeg₀ x * fujitaKernel ν T x)) (hS : S ∈ viscousLifespanSet ν aPos₀ aNeg₀) :
    False := by
  obtain ⟨-, aPos, aNeg, V, hvc, hp0, hn0⟩ := hS
  have hsol := ((isSmoothViscousConeSolutionOn_iff ..).mp hvc).1
  have hTsol := hsol.restrict hTS
  have hsub {aP aN Vel : ℝ → ℝ → ℝ} (h : IsSmoothTwoChannelSolutionOn ν T aP aN Vel)
      (hsup : IsFujitaSupersolution ν (Ioo 0 T) aP)
      (hc : 1 < T * ∫ x, aP 0 x * fujitaKernel ν T x) : False :=
    fujita_supersolution_blowup_before hν hT (h.smooth_pos 0).continuousOn
      (fun t ht ↦ (partials_diff_of_Ico (h.smooth_pos 3) ht).1)
      (fun t ht ↦ (partials_diff_of_Ico (h.smooth_pos 3) ht).2.1)
      (fun t ht ↦ (partials_diff_of_Ico (h.smooth_pos 3) ht).2.2)
      (fun T₁ hT₁ ↦ let ⟨B, hB⟩ := h.bdd_derivs T₁ hT₁ 0
        ⟨B, fun t ht x ↦ by simpa [iteratedDeriv_zero] using (hB t ht x).1⟩)
      (fun _ b _ _ _ ↦ let ⟨M, hM⟩ := (h.isClassicalTwoChannelOn (T₁ := (b + T) / 2)
        ⟨by linarith, by linarith⟩).bdd_t_pos
        ⟨M, fun t ht x ↦ hM t ⟨by linarith [ht.1], by linarith [ht.2]⟩ x⟩)
      (fun t ht ↦
        let ⟨B, hB⟩ := h.bdd_derivs ((t + T) / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩ 1
        ⟨B, fun x ↦ by
          simpa [iteratedDeriv_one, spaceDeriv_def] using (hB t ⟨ht.1.le, by linarith [ht.2]⟩ x).1⟩)
      (fun t ht ↦
        let ⟨B, hB⟩ := h.bdd_derivs ((t + T) / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩ 2
        ⟨B, fun x ↦ by
          have h2 := (hB t ⟨ht.1.le, by linarith [ht.2]⟩ x).1
          rwa [iteratedDeriv_succ, iteratedDeriv_one, ← spaceDeriv2_def] at h2⟩) hsup hc
  have hcf := hTsol.cone_and_fujita hν.le hT (hp0.symm ▸ hp₀) (hn0.symm ▸ hn₀)
  exact hcrit.elim (fun hp ↦ hsub hTsol hcf.2.1 (hp0 ▸ hp))
    (fun hn ↦ hsub hTsol.swap hcf.2.2 (hn0 ▸ hn))

private lemma exists_lt_fujita_crit_of_pos {ν T M : ℝ} (hν : 0 < ν) (hT : 0 < T) {g₀ : ℝ → ℝ}
    (hg₀_cont : Continuous g₀) (hg₀_bdd : ∀ x, |g₀ x| ≤ M)
    (hcrit : 1 < T * ∫ x, g₀ x * fujitaKernel ν T x) :
    ∃ T' ∈ Ioo (T / 2) T, 1 < T' * ∫ x, g₀ x * fujitaKernel ν T' x := by
  have heq (s : ℝ) (hs : 0 < s) :
      ∫ x, g₀ x * fujitaKernel ν s x = TauCeti.heatCauchyPotential g₀ (ν * s) 0 := by
    rw [TauCeti.heatCauchyPotential_eq_convolution g₀ (mul_pos hν hs) 0, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, zero_sub]
    rw [← integral_neg_eq_self (fun t ↦ TauCeti.heatKernel (ν * s) t * g₀ (-t))]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      simp [fujitaKernel_def, TauCeti.heatKernel_apply, mul_comm])
  have hF : Continuous fun s ↦ s * TauCeti.heatCauchyPotential g₀ (ν * s) 0 := continuous_id.mul
    ((TauCeti.continuous_heatCauchyPotential hg₀_cont fun y ↦ by simpa using hg₀_bdd y).comp
      ((continuous_const.mul continuous_id).prodMk continuous_const))
  obtain ⟨T', hT', hgt⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (Ioo_mem_nhdsLT (half_lt_self hT))
      ((hF.continuousAt.eventually (Ioi_mem_nhds (a := (1 : ℝ))
        (by dsimp only; rwa [← heq T hT]))).filter_mono nhdsWithin_le_nhds))
  change 1 < T' * TauCeti.heatCauchyPotential g₀ (ν * T') 0 at hgt
  exact ⟨T', hT', by rwa [← heq T' (by linarith [hT'.1])] at hgt⟩

private lemma exists_maximal_viscous_solution {ν : ℝ} (hν : 0 < ν) {aPos₀ aNeg₀ : ℝ → ℝ}
    (hData : IsSmoothTwoChannelData aPos₀ aNeg₀) (hp₀_cone : IsConeProfile aPos₀)
    (hn₀_cone : IsConeProfile aNeg₀) (hbdd : BddAbove (viscousLifespanSet ν aPos₀ aNeg₀)) :
    let Tstar : ℝ := viscousMaxLifespan ν aPos₀ aNeg₀
    0 < Tstar ∧ ∃ aPos aNeg V : ℝ → ℝ → ℝ,
      IsSmoothViscousConeSolutionOn ν Tstar aPos aNeg V ∧ aPos 0 = aPos₀ ∧ aNeg 0 = aNeg₀ := by
  intro Tstar; have hne := viscousLifespanSet_nonempty hν hData hp₀_cone hn₀_cone
  have ⟨δ₀, hδ₀⟩ := hne; have hTstar_pos : 0 < Tstar := hδ₀.1.trans_le (le_csSup hbdd hδ₀)
  let pickT (t : ℝ) := if ht : t < Tstar then (exists_lt_of_lt_csSup hne ht).choose else δ₀
  have hpM (t : ℝ) : pickT t ∈ viscousLifespanSet ν aPos₀ aNeg₀ := by
    dsimp only [pickT]; split_ifs with ht
    exacts [(exists_lt_of_lt_csSup hne ht).choose_spec.1, hδ₀]
  let aPos := fun t x ↦ (hpM t).2.choose t x
  let aNeg := fun t x ↦ (hpM t).2.choose_spec.choose t x
  let V := fun t x ↦ (hpM t).2.choose_spec.choose_spec.choose t x
  have hloc {t : ℝ} (ht : t ∈ Ico 0 Tstar) : ∃ T₁ > t, ∃ aP₁ aN₁ V₁ : ℝ → ℝ → ℝ,
      IsSmoothTwoChannelSolutionOn ν T₁ aP₁ aN₁ V₁ ∧
      ∀ s ∈ Ico 0 T₁, aPos s = aP₁ s ∧ aNeg s = aN₁ s ∧ V s = V₁ s := by
    obtain ⟨T₁, mem₁, htT₁⟩ := exists_lt_of_lt_csSup hne ht.2
    obtain ⟨aP₁, aN₁, V₁, hvc₁, hp₁, hn₁⟩ := mem₁.2
    have h₁ := ((isSmoothViscousConeSolutionOn_iff ..).mp hvc₁).1
    refine ⟨T₁, htT₁, aP₁, aN₁, V₁, h₁, fun s hs ↦ ?_⟩
    have hsp := (hpM s).2.choose_spec.choose_spec.choose_spec
    have hsp₁ := ((isSmoothViscousConeSolutionOn_iff ..).mp hsp.1).1
    have hs' : s < Tstar := hs.2.trans_le (le_csSup hbdd mem₁)
    have heq x := eq_on_Ico_of_isSmoothTwoChannelSolutionOn hν.le hsp₁ h₁
      (fun y ↦ by rw [hsp.2.1, hp₁]) (fun y ↦ by rw [hsp.2.2, hn₁]) ⟨hs.1, by
        dsimp only [pickT]; split_ifs
        exact (exists_lt_of_lt_csSup hne hs').choose_spec.2⟩ hs x
    exact ⟨funext fun x ↦ (heq x).1, funext fun x ↦ (heq x).2.1, funext fun x ↦ (heq x).2.2⟩
  have hcd_all {g : ℝ → ℝ → ℝ} (hg : ∀ t ∈ Ico 0 Tstar, ∃ T₁ > t, ∃ g₁ : ℝ → ℝ → ℝ,
      (∀ m : ℕ, ContDiffOn ℝ m (Function.uncurry g₁) (Ico 0 T₁ ×ˢ univ)) ∧
      ∀ s ∈ Ico 0 T₁, ∀ x, g s x = g₁ s x) (m : ℕ) :
      ContDiffOn ℝ m (Function.uncurry g) (Ico 0 Tstar ×ˢ univ) := fun p hp ↦ by
    obtain ⟨T₁, hpT₁, g₁, hg₁, heq⟩ := hg p.1 hp.1
    have hmem : Ico 0 T₁ ×ˢ univ ∈ 𝓝[Ico 0 Tstar ×ˢ univ] p := mem_nhdsWithin.mpr ⟨_,
      isOpen_Iio.prod isOpen_univ, ⟨hpT₁, mem_univ _⟩,
      fun _ hq ↦ ⟨⟨hq.2.1.1, hq.1.1⟩, mem_univ _⟩⟩
    refine (((hg₁ m) p ⟨⟨hp.1.1, hpT₁⟩, mem_univ _⟩).mono_of_mem_nhdsWithin
      hmem).congr_of_eventuallyEq
      (by filter_upwards [nhdsWithin_le_nhds ((isOpen_Iio.prod isOpen_univ).mem_nhds
            ⟨hpT₁, mem_univ _⟩), self_mem_nhdsWithin] with q hq hqS
          exact heq q.1 ⟨hqS.1.1, hq.1⟩ q.2) (heq p.1 ⟨hp.1.1, hpT₁⟩ p.2)
  have hp_0 : aPos 0 = aPos₀ :=
    funext (congrFun (hpM 0).2.choose_spec.choose_spec.choose_spec.2.1)
  have hn_0 : aNeg 0 = aNeg₀ :=
    funext (congrFun (hpM 0).2.choose_spec.choose_spec.choose_spec.2.2)
  have hsol : IsSmoothTwoChannelSolutionOn ν Tstar aPos aNeg V :=
    { sol := (isTwoChannelModel_iff ..).mpr ⟨fun t ht x ↦ by
        obtain ⟨T₁, htT₁, _, _, _, h₁, heq⟩ := hloc (Ioo_subset_Ico_self ht)
        have hP := (isTwoChannelModel_iff ..).mp h₁.sol
        exact (twoChannel_eq_of_nhds (r := 0) (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds
          ⟨ht.1, htT₁⟩) fun s hs ↦ by simpa only [sub_zero] using heq s (Ioo_subset_Ico_self hs))
          (by simpa only [sub_zero] using hP.1 t ⟨ht.1, htT₁⟩)
          (by simpa only [sub_zero] using hP.2 t ⟨ht.1, htT₁⟩)).1 x, fun t ht ↦ by
        obtain ⟨T₁, htT₁, _, _, _, h₁, heq⟩ := hloc (Ioo_subset_Ico_self ht)
        rw [congrFun (heq t ⟨ht.1.le, htT₁⟩).2.2 0]
        exact ((isTwoChannelModel_iff ..).mp h₁.sol).2 t ⟨ht.1, htT₁⟩⟩
      smooth_pos := hcd_all fun t ht ↦ let ⟨T₁, hT, aP₁, _, _, h₁, heq⟩ := hloc ht
        ⟨T₁, hT, aP₁, h₁.smooth_pos, fun s hs x ↦ congrFun (heq s hs).1 x⟩
      smooth_neg := hcd_all fun t ht ↦ let ⟨T₁, hT, _, aN₁, _, h₁, heq⟩ := hloc ht
        ⟨T₁, hT, aN₁, h₁.smooth_neg, fun s hs x ↦ congrFun (heq s hs).2.1 x⟩
      smooth_vel := hcd_all fun t ht ↦ let ⟨T₁, hT, _, _, V₁, h₁, heq⟩ := hloc ht
        ⟨T₁, hT, V₁, h₁.smooth_vel, fun s hs x ↦ congrFun (heq s hs).2.2 x⟩
      int_slices := fun t ht ↦ by
        obtain ⟨T₁, htT₁, _, _, _, h₁, heq⟩ := hloc ht; obtain ⟨hp, hn, _⟩ := heq t ⟨ht.1, htT₁⟩
        rw [hp, hn, (spaceDeriv_slice_eq hp).2, (spaceDeriv_slice_eq hn).2]
        exact h₁.int_slices t ⟨ht.1, htT₁⟩
      int_bdd := fun U hU ↦ by
        obtain ⟨T₁, hUT₁, _, _, _, h₁, heq⟩ := hloc (Ioo_subset_Ico_self hU)
        obtain ⟨L, hL⟩ := h₁.int_bdd U ⟨hU.1, hUT₁⟩; refine ⟨L, fun t ht ↦ ?_⟩
        obtain ⟨hp, hn, _⟩ := heq t ⟨ht.1, ht.2.trans_lt hUT₁⟩
        rw [hp, hn, (spaceDeriv_slice_eq hp).2, (spaceDeriv_slice_eq hn).2]; exact hL t ht
      bdd_derivs := fun U hU k ↦ by
        obtain ⟨T₁, hUT₁, _, _, _, h₁, heq⟩ := hloc (Ioo_subset_Ico_self hU)
        obtain ⟨B, hB⟩ := h₁.bdd_derivs U ⟨hU.1, hUT₁⟩ k; refine ⟨B, fun t ht x ↦ ?_⟩
        obtain ⟨hp, hn, _⟩ := heq t ⟨ht.1, ht.2.trans_lt hUT₁⟩; rw [hp, hn]; exact hB t ht x }
  exact ⟨hTstar_pos, aPos, aNeg, V, (isSmoothViscousConeSolutionOn_iff ..).mpr
    ⟨hsol, hsol.isInViscousCone hν.le hTstar_pos (hp_0.symm ▸ hp₀_cone) (hn_0.symm ▸ hn₀_cone)⟩,
    hp_0, hn_0⟩

private lemma center_riccati_of_smooth {ν U : ℝ} (hν : 0 ≤ ν) {aP aN Vel : ℝ → ℝ → ℝ}
    (hvc : IsSmoothViscousConeSolutionOn ν U aP aN Vel) {t : ℝ} (ht : t ∈ Ico 0 U)
    (hp : t * aP 0 0 < 1) (hn : t * aN 0 0 < 1) :
    aP t 0 ≤ aP 0 0 / (1 - t * aP 0 0) ∧ aN t 0 ≤ aN 0 0 / (1 - t * aN 0 0) :=
  have hvc' := (isSmoothViscousConeSolutionOn_iff ..).mp hvc
  have hT₁ : (t + U) / 2 ∈ Ioo 0 U := ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
  have hsub : Icc 0 ((t + U) / 2) ⊆ Ico 0 U := Icc_subset_Ico_right hT₁.2
  have hc := (isInViscousCone_iff ..).mp hvc'.2
  have hric := center_riccati_upper_bound hν (hvc'.1.isClassicalTwoChannelOn hT₁)
    ((isInViscousCone_iff ..).mpr ⟨fun s hs ↦ hc.1 s (hsub hs), fun s hs ↦ hc.2.1 s (hsub hs),
      fun s hs ↦ hc.2.2 s (hsub hs)⟩)
    (fun s hs ↦ ((slice_cd_of_Ico hvc'.1.smooth_pos (hsub (Ioo_subset_Icc_self hs))).of_le
      (by simp)).contDiffAt)
    (fun s hs ↦ ((slice_cd_of_Ico hvc'.1.smooth_neg (hsub (Ioo_subset_Icc_self hs))).of_le
      (by simp)).contDiffAt)
  ⟨hric.2.2.1 t ⟨ht.1, by linarith [ht.2]⟩ hp, hric.2.2.2 t ⟨ht.1, by linarith [ht.2]⟩ hn⟩

private lemma not_sup_bdd_viscous {ν : ℝ} (hν : 0 < ν) {aPos₀ aNeg₀ : ℝ → ℝ}
    {aPos aNeg V : ℝ → ℝ → ℝ} (hbdd : BddAbove (viscousLifespanSet ν aPos₀ aNeg₀))
    (hvc : IsSmoothViscousConeSolutionOn ν (viscousMaxLifespan ν aPos₀ aNeg₀) aPos aNeg V)
    (hT_pos : 0 < viscousMaxLifespan ν aPos₀ aNeg₀) (hp0 : aPos 0 = aPos₀) (hn0 : aNeg 0 = aNeg₀)
    (hA : ∃ A : ℝ, ∀ t ∈ Ico 0 (viscousMaxLifespan ν aPos₀ aNeg₀), ∀ x,
      |aPos t x| + |aNeg t x| ≤ A) : False := by
  obtain ⟨T', hT', aP', aN', V', hvc', hext⟩ := continuation_beyond_of_sup_bdd hν hT_pos hvc hA
  exact (le_csSup hbdd ⟨hT_pos.trans hT', aP', aN', V', hvc',
    funext fun x ↦ (hext 0 ⟨le_rfl, hT_pos⟩ x).1.trans (congrFun hp0 x),
    funext fun x ↦ (hext 0 ⟨le_rfl, hT_pos⟩ x).2.1.trans (congrFun hn0 x)⟩).not_gt hT'

/-- **Main viscous blowup theorem (`thm:main`, `\nu > 0`)**:
for `\nu > 0`, `c > 0`, and nontrivial `a_{+,0}, a_{-,0} \in C_c^\infty(\mathbb{R})` in the cone,
the maximal lifespan `T_* = \mathrm{viscousMaxLifespan}(\nu, a_{+,0}, a_{-,0})` satisfies
`0 < A_0^{-1} \le T_* < T` for every `T > 0` meeting `(eq:upperlife)` (so `T_* < \infty`),
supports a maximal smooth viscous cone solution `(a_+, a_-, V)` on `[0, T_*)` whose recovered
`(u, \psi, \omega)` solves the 1D Hou--Li model with `\sigma = -c^2`, and satisfies
`\|a_+(t)\|_\infty + \|a_-(t)\|_\infty \to \infty` as `t \uparrow T_*` (`(eq:amplitude-blowup)`). -/
theorem viscous_cone_blowup {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) {aPos₀ aNeg₀ : ℝ → ℝ}
    (hp₀_smooth : ContDiff ℝ (⊤ : ℕ∞) aPos₀) (hn₀_smooth : ContDiff ℝ (⊤ : ℕ∞) aNeg₀)
    (hp₀_supp : HasCompactSupport aPos₀) (hn₀_supp : HasCompactSupport aNeg₀)
    (hp₀_cone : IsConeProfile aPos₀) (hn₀_cone : IsConeProfile aNeg₀)
    (hnz : (∃ x, aPos₀ x ≠ 0) ∨ (∃ x, aNeg₀ x ≠ 0)) :
    let A₀ : ℝ := max (sSup (range aPos₀)) (sSup (range aNeg₀))
    let Tstar : ℝ := viscousMaxLifespan ν aPos₀ aNeg₀
    0 < A₀ ∧ 0 < Tstar ∧ BddAbove (viscousLifespanSet ν aPos₀ aNeg₀) ∧ A₀⁻¹ ≤ Tstar ∧
      (∀ T : ℝ, 0 < T →
        ((1 < T * ∫ x, aPos₀ x * fujitaKernel ν T x) ∨
         (1 < T * ∫ x, aNeg₀ x * fujitaKernel ν T x)) → Tstar < T) ∧
      (∃ aPos aNeg V : ℝ → ℝ → ℝ,
        IsSmoothViscousConeSolutionOn ν Tstar aPos aNeg V ∧
        aPos 0 = aPos₀ ∧ aNeg 0 = aNeg₀ ∧
        IsHouLiModel (-(c ^ 2)) ν (Ioo 0 Tstar) (uOfChannels c aPos aNeg)
          (fun s y ↦ V s y / 2) (fun s y ↦ -spaceDeriv (qOfChannels aPos aNeg) s y) ∧
        Tendsto
          (fun t ↦ sSup (range (fun x ↦ |aPos t x|)) + sSup (range (fun x ↦ |aNeg t x|)))
          (𝓝[<] Tstar) atTop) := by
  intro A₀ Tstar
  have hData := isSmoothTwoChannelData_of_hasCompactSupport hp₀_smooth hn₀_smooth hp₀_supp hn₀_supp
  have hA₀_pos : 0 < A₀ := by
    dsimp only [A₀]; rw [hp₀_cone.sSup_eq_at_zero, hn₀_cone.sSup_eq_at_zero]
    rcases hnz with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ((abs_pos.mpr hx).trans_le (hp₀_cone.abs_le_zero x)).trans_le (le_max_left _ _)
    · exact ((abs_pos.mpr hx).trans_le (hn₀_cone.abs_le_zero x)).trans_le (le_max_right _ _)
  have hcrit0 : ∃ T₀ > 0, (1 < T₀ * ∫ x, aPos₀ x * fujitaKernel ν T₀ x) ∨
      (1 < T₀ * ∫ x, aNeg₀ x * fujitaKernel ν T₀ x) := by
    have hfb {g₀ : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g₀) (hs : HasCompactSupport g₀)
        (hc : IsConeProfile g₀) (hne : ∃ x, g₀ x ≠ 0) :=
      exists_fujita_blowup_time_of_continuous_nonzero hν hg.continuous
        (hg.continuous.integrable_of_hasCompactSupport hs) hc.nonneg hne
    rcases hnz with h | h
    · obtain ⟨T₀, h1, h2⟩ := hfb hp₀_smooth hp₀_supp hp₀_cone h; exact ⟨T₀, h1, .inl h2⟩
    · obtain ⟨T₀, h1, h2⟩ := hfb hn₀_smooth hn₀_supp hn₀_cone h; exact ⟨T₀, h1, .inr h2⟩
  have hbdd : BddAbove (viscousLifespanSet ν aPos₀ aNeg₀) := ⟨hcrit0.choose, fun S hS ↦ by
    by_contra! hgt; exact not_mem_viscousLifespanSet_of_fujita hν hcrit0.choose_spec.1 hgt.le
      hp₀_cone hn₀_cone hcrit0.choose_spec.2 hS⟩
  obtain ⟨hTstar_pos, aPos, aNeg, V, hvc, hp0, hn0⟩ :=
    exists_maximal_viscous_solution hν hData hp₀_cone hn₀_cone hbdd
  obtain ⟨hsol, hcone⟩ := (isSmoothViscousConeSolutionOn_iff ..).mp hvc
  have hcone' := (isInViscousCone_iff ..).mp hcone
  have hA₀_eq : A₀ = max (aPos 0 0) (aNeg 0 0) := by
    dsimp only [A₀]; rw [hp₀_cone.sSup_eq_at_zero, hn₀_cone.sSup_eq_at_zero, hp0, hn0]
  have hlow : A₀⁻¹ ≤ Tstar := by
    by_contra! hlt
    have hden : 0 < 1 - Tstar * A₀ := by
      linarith [(mul_lt_mul_of_pos_right hlt hA₀_pos).trans_eq (inv_mul_cancel₀ hA₀_pos.ne')]
    refine not_sup_bdd_viscous hν hbdd ((isSmoothViscousConeSolutionOn_iff ..).mpr ⟨hsol, hcone⟩)
      hTstar_pos hp0 hn0 ⟨2 * (A₀ / (1 - Tstar * A₀)), fun t ht x ↦ ?_⟩
    have hpA : aPos 0 0 ≤ A₀ := hA₀_eq ▸ le_max_left _ _
    have hnA : aNeg 0 0 ≤ A₀ := hA₀_eq ▸ le_max_right _ _
    obtain ⟨hap, han⟩ := center_riccati_of_smooth hν.le
      ((isSmoothViscousConeSolutionOn_iff ..).mpr ⟨hsol, hcone⟩) ht
      (by nlinarith [ht.2, (hcone'.1 0 ⟨le_rfl, hTstar_pos⟩).1.nonneg 0])
      (by nlinarith [ht.2, (hcone'.1 0 ⟨le_rfl, hTstar_pos⟩).2.nonneg 0])
    have := hap.trans (div_le_div₀ hA₀_pos.le hpA hden (by
      have hp0_nn := (hcone'.1 0 ⟨le_rfl, hTstar_pos⟩).1.nonneg 0; nlinarith [ht.1, ht.2, hpA]))
    have := han.trans (div_le_div₀ hA₀_pos.le hnA hden (by
      have hn0_nn := (hcone'.1 0 ⟨le_rfl, hTstar_pos⟩).2.nonneg 0; nlinarith [ht.1, ht.2, hnA]))
    linarith [(hcone'.1 t ht).1.abs_le_zero x, (hcone'.1 t ht).2.abs_le_zero x]
  have hup (T : ℝ) (hT : 0 < T) (hcrit : (1 < T * ∫ x, aPos₀ x * fujitaKernel ν T x) ∨
      (1 < T * ∫ x, aNeg₀ x * fujitaKernel ν T x)) : Tstar < T := by
    obtain ⟨T', hT', hcrit'⟩ : ∃ T' ∈ Ioo (T / 2) T, (1 < T' * ∫ x, aPos₀ x * fujitaKernel ν T' x) ∨
        (1 < T' * ∫ x, aNeg₀ x * fujitaKernel ν T' x) := by
      rcases hcrit with hp | hn
      · obtain ⟨T', h1, h2⟩ := exists_lt_fujita_crit_of_pos hν hT hp₀_smooth.continuous
          hp₀_cone.abs_le_zero hp; exact ⟨T', h1, .inl h2⟩
      · obtain ⟨T', h1, h2⟩ := exists_lt_fujita_crit_of_pos hν hT hn₀_smooth.continuous
          hn₀_cone.abs_le_zero hn; exact ⟨T', h1, .inr h2⟩
    exact (csSup_le (viscousLifespanSet_nonempty hν hData hp₀_cone hn₀_cone) fun S hS ↦ by
      by_contra! hgt; exact not_mem_viscousLifespanSet_of_fujita hν (by linarith [hT'.1]) hgt.le
        hp₀_cone hn₀_cone hcrit' hS).trans_lt hT'.2
  have hhl := isHouLiModel_of_isTwoChannelModel hc.ne' isOpen_Ioo
    ((hsol.smooth_pos 3).mono (prod_mono_left Ioo_subset_Ico_self))
    ((hsol.smooth_neg 3).mono (prod_mono_left Ioo_subset_Ico_self))
    ((hsol.smooth_vel 3).mono (prod_mono_left Ioo_subset_Ico_self)) hsol.sol
  have hblow : Tendsto (fun t ↦ sSup (range (fun x ↦ |aPos t x|)) +
      sSup (range (fun x ↦ |aNeg t x|))) (𝓝[<] Tstar) atTop := by
    rw [tendsto_atTop]; intro L; set M : ℝ := max L 1
    have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [Ioo_mem_nhdsLT (a := max 0 (Tstar - (2 * M)⁻¹)) (max_lt hTstar_pos
      (by linarith [inv_pos.mpr (by positivity : 0 < 2 * M)]))] with t ht
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht.1
    have hsSup {f : ℝ → ℝ} (hf : IsConeProfile f) : sSup (range fun x ↦ |f x|) = f 0 := by
      rw [show (fun x ↦ |f x|) = f from funext fun x ↦ abs_of_nonneg (hf.nonneg x)]
      exact hf.sSup_eq_at_zero
    rw [hsSup (hcone'.1 t ⟨ht0.le, ht.2⟩).1, hsSup (hcone'.1 t ⟨ht0.le, ht.2⟩).2]
    suffices hM : M ≤ aPos t 0 + aNeg t 0 from (le_max_left L 1).trans hM
    by_contra! hlt
    have hap_le : aPos t 0 ≤ M := by linarith [(hcone'.1 t ⟨ht0.le, ht.2⟩).2.nonneg 0]
    have han_le : aNeg t 0 ≤ M := by linarith [(hcone'.1 t ⟨ht0.le, ht.2⟩).1.nonneg 0]
    obtain ⟨B, hB⟩ := hsol.bdd_derivs t ⟨ht0, ht.2⟩ 0
    have hsh_vc : IsSmoothViscousConeSolutionOn ν (Tstar - t) (fun s x ↦ aPos (t + s) x)
        (fun s x ↦ aNeg (t + s) x) (fun s x ↦ V (t + s) x) :=
      (isSmoothViscousConeSolutionOn_iff ..).mpr
        ⟨isSmoothTwoChannelSolutionOn_shift ⟨ht0.le, ht.2⟩ hsol, (isInViscousCone_iff ..).mpr
          ⟨fun s hs ↦ hcone'.1 _ ⟨by linarith [ht0, hs.1], by linarith [hs.2]⟩,
           fun s hs ↦ hcone'.2.1 _ ⟨by linarith [ht0, hs.1], by linarith [hs.2]⟩,
           fun s hs ↦ hcone'.2.2 _ ⟨by linarith [ht0, hs.1], by linarith [hs.2]⟩⟩⟩
    refine not_sup_bdd_viscous hν hbdd ((isSmoothViscousConeSolutionOn_iff ..).mpr ⟨hsol, hcone⟩)
      hTstar_pos hp0 hn0 ⟨max (2 * B) (4 * M), fun τ hτ x ↦ ?_⟩
    by_cases hτt : τ ≤ t
    · have hBτ := hB τ ⟨hτ.1, hτt⟩ x; simp only [iteratedDeriv_zero] at hBτ
      exact (add_le_add hBτ.1 hBτ.2).trans (by linarith [le_max_left (2 * B) (4 * M)])
    · push Not at hτt; set s : ℝ := τ - t
      have hs_ico : s ∈ Ico 0 (Tstar - t) := ⟨sub_nonneg.mpr hτt.le, by linarith [hτ.2]⟩
      have hst_le : s ≤ (2 * M)⁻¹ := by
        linarith [lt_of_le_of_lt (le_max_right (0 : ℝ) (Tstar - (2 * M)⁻¹)) ht.1, hτ.2]
      have hmul_le : s * M ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_right hst_le hM0.le).trans_eq (by field_simp [hM0.ne'])
      have hbd_ch {u₀ u₁ : ℝ} (h0 : u₀ ≤ M) (h1 : u₁ ≤ u₀ / (1 - s * u₀)) : u₁ ≤ 2 * M :=
        (h1.trans (div_le_div₀ hM0.le h0 (by norm_num : (0 : ℝ) < 1 / 2)
          (by nlinarith [mul_le_mul_of_nonneg_left h0 hs_ico.1]))).trans_eq (by ring)
      obtain ⟨hp_ub, hn_ub⟩ := center_riccati_of_smooth hν.le hsh_vc hs_ico
        (by rw [add_zero]; nlinarith [mul_le_mul_of_nonneg_left hap_le hs_ico.1])
        (by rw [add_zero]; nlinarith [mul_le_mul_of_nonneg_left han_le hs_ico.1])
      rw [add_zero] at hp_ub hn_ub
      have := hbd_ch hap_le (by simpa [s, add_sub_cancel] using hp_ub)
      have := hbd_ch han_le (by simpa [s, add_sub_cancel] using hn_ub)
      linarith [(hcone'.1 τ hτ).1.abs_le_zero x, (hcone'.1 τ hτ).2.abs_le_zero x,
        le_max_right (2 * B) (4 * M)]
  exact ⟨hA₀_pos, hTstar_pos, hbdd, hlow, hup, aPos, aNeg, V,
    (isSmoothViscousConeSolutionOn_iff ..).mpr ⟨hsol, hcone⟩, hp0, hn0, hhl, hblow⟩

/-- **Main finite-time blowup theorem (`thm:main`, `\nu \ge 0`)**:
combines the exact Lagrangian blowup (`\nu = 0`, `T_* = A_0^{-1}`) and the viscous continuation +
Fujita blowup theorem (`\nu > 0`, `A_0^{-1} \le T_* < T` whenever `(eq:upperlife)` holds),
yielding a maximal `C^\infty` two-channel solution `(a_+, a_-, V)` on `[0, T_*)`, recovered
`(u, q, V)` and 1D Hou--Li `(u, \psi, \omega)` solutions with `\sigma = -c^2` matching
`(eq:recoverqu)` at `t = 0`, and combined `L^\infty` amplitude divergence
`\|a_+(t)\|_\infty + \|a_-(t)\|_\infty \to \infty` as `t \uparrow T_*`. -/
theorem main_vorticity_response_blowup {ν c : ℝ} (hν : 0 ≤ ν) (hc : 0 < c) {aPos₀ aNeg₀ : ℝ → ℝ}
    (hp₀_smooth : ContDiff ℝ (⊤ : ℕ∞) aPos₀) (hn₀_smooth : ContDiff ℝ (⊤ : ℕ∞) aNeg₀)
    (hp₀_supp : HasCompactSupport aPos₀) (hn₀_supp : HasCompactSupport aNeg₀)
    (hp₀_cone : IsConeProfile aPos₀) (hn₀_cone : IsConeProfile aNeg₀)
    (hnz : (∃ x, aPos₀ x ≠ 0) ∨ (∃ x, aNeg₀ x ≠ 0)) :
    let A₀ : ℝ := max (sSup (range aPos₀)) (sSup (range aNeg₀))
    ∃ Tstar > 0, ∃ aPos aNeg V : ℝ → ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry aPos) (Ico 0 Tstar ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry aNeg) (Ico 0 Tstar ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) (Ico 0 Tstar ×ˢ univ) ∧
      IsTwoChannelModel ν (Ioo 0 Tstar) aPos aNeg V ∧
      IsQVelocityModel (-(c ^ 2)) ν (Ioo 0 Tstar)
        (uOfChannels c aPos aNeg) (qOfChannels aPos aNeg) V ∧
      IsHouLiModel (-(c ^ 2)) ν (Ioo 0 Tstar) (uOfChannels c aPos aNeg) (fun s y ↦ V s y / 2)
        (fun s y ↦ -spaceDeriv (qOfChannels aPos aNeg) s y) ∧
      aPos 0 = aPos₀ ∧ aNeg 0 = aNeg₀ ∧
      qOfChannels aPos aNeg 0 = (fun x ↦ (aPos₀ x + aNeg₀ x) / 2) ∧
      uOfChannels c aPos aNeg 0 = (fun x ↦ (aPos₀ x - aNeg₀ x) / (2 * c)) ∧
      Tendsto
        (fun t ↦ sSup (range (fun x ↦ |aPos t x|)) + sSup (range (fun x ↦ |aNeg t x|)))
        (𝓝[<] Tstar) atTop ∧
      (ν = 0 → Tstar = A₀⁻¹ ∧
        ∀ S : Set ℝ, Icc 0 Tstar ⊆ S →
          ¬ ∃ (aP aN Vel X : ℝ → ℝ → ℝ),
            IsTwoChannelModel 0 S aP aN Vel ∧
            IsCharacteristicFlow Vel S X ∧
            aP 0 = aPos₀ ∧ aN 0 = aNeg₀ ∧
            ∀ ξ, ∀ s ∈ Icc 0 Tstar,
              DifferentiableAt ℝ (Function.uncurry aP) (s, X s ξ) ∧
              DifferentiableAt ℝ (Function.uncurry aN) (s, X s ξ)) ∧
      (0 < ν → Tstar = viscousMaxLifespan ν aPos₀ aNeg₀ ∧
        BddAbove (viscousLifespanSet ν aPos₀ aNeg₀) ∧
        (∀ S ∈ viscousLifespanSet ν aPos₀ aNeg₀, S ≤ Tstar) ∧
        IsSmoothViscousConeSolutionOn ν Tstar aPos aNeg V ∧
        A₀⁻¹ ≤ Tstar ∧
        ∀ T : ℝ, 0 < T →
          ((1 < T * ∫ x, aPos₀ x * fujitaKernel ν T x) ∨
           (1 < T * ∫ x, aNeg₀ x * fujitaKernel ν T x)) → Tstar < T) := by
  intro A₀; rcases hν.eq_or_lt with rfl | hν_pos
  · obtain ⟨⟨_, hTstar⟩, ⟨aPos, aNeg, V, X, hp_s, hn_s, hV_s, h2ch, _, hhl, ⟨hp0, hn0⟩,
        hblow⟩, hno⟩ := inviscid_cone_blowup hc hp₀_smooth hn₀_smooth hp₀_supp hn₀_supp
      hp₀_cone.nonneg hn₀_cone.nonneg hnz
    have h2ch' := (isTwoChannelModel_iff ..).mp h2ch
    have h2ch_ioo : IsTwoChannelModel 0 (Ioo 0 A₀⁻¹) aPos aNeg V :=
      (isTwoChannelModel_iff ..).mpr ⟨fun t ht ↦ h2ch'.1 t ht.2, fun t ht ↦ h2ch'.2 t ht.2⟩
    have hopen : IsOpen (Iio (A₀⁻¹) ×ˢ (univ : Set ℝ)) := isOpen_Iio.prod isOpen_univ
    have hqv := isQVelocityModel_of_isTwoChannelModel hc.ne' h2ch_ioo
      (fun t ht x ↦ by
        simpa [Function.comp_def] using
          (((hp_s.contDiffAt (hopen.mem_nhds (x := (t, x)) ⟨ht.2, mem_univ x⟩)).differentiableAt
            (by norm_num)).comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt))
      (fun t ht x ↦ by
        simpa [Function.comp_def] using
          (((hn_s.contDiffAt (hopen.mem_nhds (x := (t, x)) ⟨ht.2, mem_univ x⟩)).differentiableAt
            (by norm_num)).comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt))
      (fun t ht x ↦ ((hp_s.contDiffAt (hopen.mem_nhds (x := (t, x)) ⟨ht.2, mem_univ x⟩)).of_le
        (m := 2) (by norm_num)).comp x (contDiffAt_const.prodMk contDiffAt_id))
      (fun t ht x ↦ ((hn_s.contDiffAt (hopen.mem_nhds (x := (t, x)) ⟨ht.2, mem_univ x⟩)).of_le
        (m := 2) (by norm_num)).comp x (contDiffAt_const.prodMk contDiffAt_id))
    refine ⟨A₀⁻¹, hTstar, aPos, aNeg, V, hp_s.mono (prod_mono_left Ico_subset_Iio_self),
      hn_s.mono (prod_mono_left Ico_subset_Iio_self),
      hV_s.mono (prod_mono_left Ico_subset_Iio_self), h2ch_ioo, hqv,
      (isHouLiModel_iff ..).mpr fun t ht ↦ (isHouLiModel_iff ..).mp hhl t ht.2,
      hp0, hn0,
      funext fun x ↦ by simp [qOfChannels_apply, hp0, hn0],
      funext fun x ↦ by simp [uOfChannels_apply, hp0, hn0],
      hblow, fun _ ↦ ⟨rfl, hno⟩, fun h ↦ absurd h (lt_irrefl 0)⟩
  · obtain ⟨_, hTstar, hbdd, hlow, hup, aPos, aNeg, V, hvc, hp0, hn0, hhl, hblow⟩ :=
      viscous_cone_blowup hν_pos hc hp₀_smooth hn₀_smooth hp₀_supp hn₀_supp hp₀_cone hn₀_cone hnz
    have hvc' := (isSmoothViscousConeSolutionOn_iff ..).mp hvc
    have hqv := isQVelocityModel_of_isTwoChannelModel hc.ne' hvc'.1.sol
      (fun t ht ↦ (partials_diff_of_Ico (hvc'.1.smooth_pos 3) ht).1)
      (fun t ht ↦ (partials_diff_of_Ico (hvc'.1.smooth_neg 3) ht).1)
      (fun t ht x ↦ ((slice_cd_of_Ico hvc'.1.smooth_pos (Ioo_subset_Ico_self ht)).of_le
        (by simp)).contDiffAt)
      (fun t ht x ↦ ((slice_cd_of_Ico hvc'.1.smooth_neg (Ioo_subset_Ico_self ht)).of_le
        (by simp)).contDiffAt)
    refine ⟨viscousMaxLifespan ν aPos₀ aNeg₀, hTstar, aPos, aNeg, V,
      contDiffOn_infty.mpr hvc'.1.smooth_pos, contDiffOn_infty.mpr hvc'.1.smooth_neg,
      contDiffOn_infty.mpr hvc'.1.smooth_vel, hvc'.1.sol, hqv, hhl, hp0, hn0,
      funext fun x ↦ by simp [qOfChannels_apply, hp0, hn0],
      funext fun x ↦ by simp [uOfChannels_apply, hp0, hn0],
      hblow, fun h ↦ absurd h hν_pos.ne',
      fun _ ↦ ⟨rfl, hbdd, fun _ hS ↦ le_csSup hbdd hS, hvc, hlow, hup⟩⟩

end MainBlowupTheorem

section Witnesses

/-- Intended-domain witness confirming non-vacuity and non-degeneracy of the infinite-dimensional
viscous cone via `ContDiffBumpBase.ofInnerProductSpace ℝ`: yields genuinely distinct, nonzero,
smooth compactly supported cone profiles `a_{+,0} \ne a_{-,0}` satisfying all hypotheses of
`viscous_cone_blowup` and `main_vorticity_response_blowup`. -/
theorem viscous_cone_bump_witness :
    ∃ aPos₀ aNeg₀ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) aPos₀ ∧ ContDiff ℝ (⊤ : ℕ∞) aNeg₀ ∧
      HasCompactSupport aPos₀ ∧ HasCompactSupport aNeg₀ ∧
      IsConeProfile aPos₀ ∧ IsConeProfile aNeg₀ ∧
      (∃ x, aPos₀ x ≠ 0) ∧ (∃ x, aNeg₀ x ≠ 0) ∧ aPos₀ ≠ aNeg₀ := by
  let b := ContDiffBumpBase.ofInnerProductSpace ℝ
  have hprof {R : ℝ} (hR : 1 < R) : ContDiff ℝ (⊤ : ℕ∞) (b.toFun R) ∧
      HasCompactSupport (b.toFun R) ∧ IsConeProfile (b.toFun R) ∧ b.toFun R 0 = 1 :=
    ⟨contDiffOn_univ.mp (b.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun _ _ ↦ ⟨hR, mem_univ _⟩), .of_support_subset_isCompact (isCompact_closedBall 0 R)
        (b.support R hR ▸ Metric.ball_subset_closedBall),
      (isConeProfile_iff _).mpr ⟨b.symmetric R,
        fun x ↦ (b.mem_Icc R x).1, fun x hx y hy hxy ↦ Real.smoothTransition.monotone
          (div_le_div_of_nonneg_right (by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg hy]; linarith)
            (by linarith))⟩, b.eq_one R hR 0 (by simp)⟩
  obtain ⟨hcd2, hsp2, hcp2, h02⟩ := hprof (by norm_num : (1 : ℝ) < 2)
  obtain ⟨hcd3, hsp3, hcp3, h03⟩ := hprof (by norm_num : (1 : ℝ) < 3)
  refine ⟨b.toFun 2, fun x ↦ (1 / 2 : ℝ) * b.toFun 3 x, hcd2, contDiff_const.mul hcd3, hsp2,
    hsp3.comp_left (mul_zero _), hcp2,
    (isConeProfile_iff _).mpr ⟨fun x ↦ by simp [hcp3.even x],
      fun x ↦ mul_nonneg (by norm_num) (hcp3.nonneg x),
      fun x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (hcp3.antitoneOn hx hy hxy) (by norm_num)⟩,
    ⟨0, by simp [h02]⟩, ⟨0, by simp [h03]⟩,
    fun h ↦ by simpa [h02, h03] using congrFun h 0⟩

end Witnesses

end Papers.arxiv_2604_09949

end
