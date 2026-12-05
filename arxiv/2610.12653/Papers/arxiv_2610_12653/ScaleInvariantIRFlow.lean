module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Jury Radkovski, Suriyah
   Rajalingam Kannagi, "Tropical QFT and the sine-Gordon model", arXiv:2610.12653 (v1),
   https://arxiv.org/abs/2610.12653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarHamiltonian.SchaafPeriod
public import Papers.arxiv_2610_12653.ScaleInvariant2D
public import Papers.arxiv_2610_12653.ScaleInvariantPeriodic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Periodic `D = 2` Scale-Invariant Family and Section 3.10 IR Fixed-Point Bijection

Formalization of Sections 2.5 (non-periodic solutions on `(1 / 2, ∞)` and propagator dichotomy) and
3.10 (the IR fixed-point bijection `E(g) = T⁻¹(2 * π / g)` on `(0, √2)`) of Borinsky, Radkovski,
and Rajalingam Kannagi, "Tropical QFT and the sine-Gordon model" (`arXiv:2610.12653v1`), under
standard Lean axioms.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2610_12653

private lemma mvt_diff_eq {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hfc : ContinuousOn f (Icc a b))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) :
    ∃ ξ ∈ Ioo a b, f b - f a = (b - a) * g ξ := by
  obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope f g hab hfc hfd
  exact ⟨ξ, hξ, by rw [mul_comm]; exact (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hsl.symm⟩

private lemma hasDerivAt_if_le {f g f' g' : ℝ → ℝ} {c : ℝ} (hfc : f c = g c)
    (hfd : ∀ x ≤ c, HasDerivAt f (f' x) x) (hgd : ∀ x ≥ c, HasDerivAt g (g' x) x)
    (hdc : f' c = g' c) (x : ℝ) :
    HasDerivAt (fun u ↦ if u ≤ c then f u else g u) (if x ≤ c then f' x else g' x) x := by
  let h : ℝ → ℝ := fun u ↦ if u ≤ c then f u else g u
  change HasDerivAt h (if x ≤ c then f' x else g' x) x
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · simpa only [hlt.le, ↓reduceIte] using (hfd x hlt.le).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun u (hu : u < c) ↦ by simp [h, hu.le])
  · simp only [le_rfl, ↓reduceIte]
    have hl : HasDerivWithinAt h (f' x) (Iic x) x :=
      (hfd x le_rfl).hasDerivWithinAt.congr (fun u (hu : u ≤ x) ↦ by simp [h, hu]) (by simp [h])
    have hr : HasDerivWithinAt h (f' x) (Ici x) x := by
      rw [hdc]; refine (hgd x le_rfl).hasDerivWithinAt.congr (fun u (hu : x ≤ u) ↦ ?_)
        (by simp [h, hfc]); rcases eq_or_lt_of_le hu with rfl | hlt' <;> simp [h, *]
    exact hasDerivWithinAt_univ.mp (Iic_union_Ici (a := x) ▸ hl.union hr)
  · simpa only [hgt.not_ge, ↓reduceIte] using (hgd x hgt.le).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun u (hu : c < u) ↦ by simp [h, hu.not_ge])

private lemma avoid_half_lt {Γ : ℝ → ℝ} (hcont : Continuous Γ) (hne : ∀ φ, Γ φ ≠ 1 / 2)
    {φ₀ : ℝ} (h0 : Γ φ₀ < 1 / 2) (φ : ℝ) : Γ φ < 1 / 2 := by
  by_contra hge; push Not at hge
  have hgt : 1 / 2 < Γ φ := lt_of_le_of_ne hge (hne φ).symm
  rcases le_total φ₀ φ with h | h
  · obtain ⟨ξ, _, hξ⟩ := intermediate_value_Icc h hcont.continuousOn ⟨h0.le, hgt.le⟩
    exact hne ξ hξ
  · obtain ⟨ξ, _, hξ⟩ := intermediate_value_Icc' h hcont.continuousOn ⟨h0.le, hgt.le⟩
    exact hne ξ hξ

private lemma avoid_half_gt {Γ : ℝ → ℝ} (hcont : Continuous Γ) (hne : ∀ φ, Γ φ ≠ 1 / 2)
    {φ₀ : ℝ} (h0 : 1 / 2 < Γ φ₀) (φ : ℝ) : 1 / 2 < Γ φ := by
  have h := avoid_half_lt (continuous_const.sub hcont)
    (fun t he ↦ hne t (by dsimp at he; linarith)) (by linarith : 1 - Γ φ₀ < 1 / 2) φ
  dsimp at h; linarith

/-! ### Section 6: Non-periodic family on `(1 / 2, ∞)` and propagator dichotomy -/

private noncomputable def rightWellPotExt (c x : ℝ) : ℝ :=
  if x ≤ c then 2 * (scaleInvPotential c + scaleInvPotentialDeriv1 c * (x - c))
  else 2 * scaleInvPotential x

private noncomputable def rightWellForceExt (c x : ℝ) : ℝ :=
  if x ≤ c then -scaleInvPotentialDeriv1 c else -scaleInvPotentialDeriv1 x

private lemma rightWellPotExt_eq {c x : ℝ} (hx : c ≤ x) :
    rightWellPotExt c x = 2 * scaleInvPotential x := by
  rcases eq_or_lt_of_le hx with rfl | hgt <;> simp [rightWellPotExt, *]

private lemma rightWellForceExt_eq {c x : ℝ} (hx : c ≤ x) :
    rightWellForceExt c x = -scaleInvPotentialDeriv1 x := by
  rcases eq_or_lt_of_le hx with rfl | hgt <;> simp [rightWellForceExt, *]

private lemma rightWellExt_hasDerivAt {c : ℝ} (hc : 1 / 2 < c) (x : ℝ) :
    HasDerivAt (rightWellPotExt c) (-2 * rightWellForceExt c x) x :=
  (hasDerivAt_if_le (c := c)
    (f := fun u ↦ 2 * (scaleInvPotential c + scaleInvPotentialDeriv1 c * (u - c)))
    (g := fun u ↦ 2 * scaleInvPotential u) (f' := fun _ ↦ 2 * scaleInvPotentialDeriv1 c)
    (g' := fun u ↦ 2 * scaleInvPotentialDeriv1 u) (by ring)
    (fun u _ ↦ ((((hasDerivAt_id u).sub_const c).const_mul _).const_add _ |>.const_mul
      2).congr_deriv (by ring))
    (fun u hu ↦ (hasDerivAt_scaleInvPotential (by linarith)).const_mul 2) rfl x).congr_deriv
    (by rw [rightWellForceExt]; split_ifs <;> ring)

private lemma nonperiodic_quadrature_integrable {E b : ℝ} (hb : nonperiodicTurningPoint E < b) :
    IntervalIntegrable (fun u ↦ (Real.sqrt (2 * E - 2 * scaleInvPotential u))⁻¹)
      volume (nonperiodicTurningPoint E) b := by
  let γ := nonperiodicTurningPoint E; let c := (1 / 2 + γ) / 2
  have hγ_half := half_lt_nonperiodicTurningPoint E; have hc_lt : c < γ := by dsimp [c]; linarith
  have hU := rightWellExt_hasDerivAt (by dsimp [c]; linarith : 1 / 2 < c)
  have hint_neg := ODE.intervalIntegrable_inv_sqrt_right_turning
    (Q := fun x ↦ -rightWellForceExt c (-x)) (U := fun x ↦ rightWellPotExt c (-x))
    (E := 2 * E) (a := -b) (b := -γ) (by linarith) (fun x ↦ by
      have h := (hU (-x)).comp x (hasDerivAt_neg x)
      rwa [show -2 * rightWellForceExt c (-x) * -1 = -2 * (-rightWellForceExt c (-x)) by ring]
        at h)
    (fun x hx ↦ by
      have hgt : γ < -x := by linarith [hx.2]
      rw [rightWellPotExt_eq (hc_lt.le.trans hgt.le)]
      linarith [(scaleInvPotential_lt_iff_of_half_lt (hγ_half.trans hgt)).mpr hgt])
    (by rw [neg_neg, rightWellPotExt_eq hc_lt.le, scaleInvPotential_nonperiodicTurningPoint])
    (by rw [neg_neg, rightWellForceExt_eq hc_lt.le, neg_lt_zero, neg_pos]
        exact scaleInvPotentialDeriv1_neg_of_half_lt hγ_half)
  have hint_ext : IntervalIntegrable (fun u ↦ (Real.sqrt (2 * E - rightWellPotExt c u))⁻¹)
      volume γ b := by simpa [neg_neg] using (hint_neg.comp_sub_left 0).symm
  refine hint_ext.congr_ae ?_; filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
  rw [uIoc_of_le hb.le] at hu; rw [rightWellPotExt_eq (hc_lt.le.trans hu.1.le)]

private lemma rightWell_ext_integrable {E b : ℝ} (hb : nonperiodicTurningPoint E ≤ b) :
    let γ := nonperiodicTurningPoint E; let c := (1 / 2 + γ) / 2
    1 / 2 < γ ∧ c < γ ∧ (∀ x, HasDerivAt (rightWellPotExt c) (-2 * rightWellForceExt c x) x) ∧
      IntervalIntegrable (fun u ↦ (Real.sqrt (2 * E - rightWellPotExt c u))⁻¹) volume γ b := by
  intro γ c
  have hγ_half := half_lt_nonperiodicTurningPoint E; have hc_lt : c < γ := by dsimp [c]; linarith
  refine ⟨hγ_half, hc_lt, rightWellExt_hasDerivAt (by dsimp [c]; linarith), ?_⟩
  rcases eq_or_lt_of_le hb with rfl | hlt
  · exact IntervalIntegrable.refl
  · refine (nonperiodic_quadrature_integrable hlt).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le hlt.le] at hu; rw [rightWellPotExt_eq (hc_lt.le.trans hu.1.le)]

/-- Quadrature time on the right-hand branch `(γ(E), ∞)` diverges to `∞`. -/
theorem quadratureTime_nonperiodic_tendsto_atTop (E : ℝ) :
    Tendsto (ODE.quadratureTime (fun u ↦ 2 * scaleInvPotential u) (2 * E)
      (nonperiodicTurningPoint E)) atTop atTop := by
  let γ := nonperiodicTurningPoint E; let x₀ := max (γ + 1) 1
  have hγ_half := half_lt_nonperiodicTurningPoint E
  have hγ_lt : γ < x₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hx₀_ge : 1 ≤ x₀ := le_max_right _ _
  have hbase : Tendsto (fun x : ℝ ↦ Real.sqrt (x + |E| + 1) - Real.sqrt (x₀ + |E| + 1))
      atTop atTop := (Real.tendsto_sqrt_atTop.comp ((tendsto_id.atTop_add
    tendsto_const_nhds).atTop_add tendsto_const_nhds)).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ hbase
  filter_upwards [eventually_ge_atTop x₀] with x hx
  have hint1 := nonperiodic_quadrature_integrable hγ_lt
  have hint2 : IntervalIntegrable (fun u ↦ (Real.sqrt (2 * E - 2 * scaleInvPotential u))⁻¹)
      volume x₀ x := (nonperiodic_quadrature_integrable (hγ_lt.trans_le hx)).mono_set (by
    rw [uIcc_of_le (hγ_lt.le.trans hx), uIcc_of_le hx]; exact Icc_subset_Icc hγ_lt.le le_rfl)
  have hI1_nn : 0 ≤ ODE.quadratureTime (fun u ↦ 2 * scaleInvPotential u) (2 * E) γ x₀ :=
    intervalIntegral.integral_nonneg hγ_lt.le fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hadd := ODE.quadratureTime_add hint1 hint2
  have hcmp_int : IntervalIntegrable (fun u ↦ (2 * Real.sqrt (u + |E| + 1))⁻¹) volume x₀ x :=
    ContinuousOn.intervalIntegrable_of_Icc hx
      (continuousOn_inv₀.comp (continuous_const.mul ((continuous_id.add continuous_const).add
        continuous_const).sqrt).continuousOn fun u hu ↦ ne_of_gt (mul_pos two_pos
          (Real.sqrt_pos.mpr (by linarith [hu.1, hx₀_ge, abs_nonneg E]))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ by
    rw [uIcc_of_le hx] at hu
    exact ((Real.hasDerivAt_sqrt (by linarith [hu.1, hx₀_ge, abs_nonneg E] :
      0 < u + |E| + 1).ne').comp u (((hasDerivAt_id u).add_const |E|).add_const 1)).congr_deriv
      (by ring)) hcmp_int
  dsimp only [Function.comp_def, id_eq] at hftc
  have hle_I2 : Real.sqrt (x + |E| + 1) - Real.sqrt (x₀ + |E| + 1) ≤
      ODE.quadratureTime (fun u ↦ 2 * scaleInvPotential u) (2 * E) x₀ x := by
    rw [← hftc, ODE.quadratureTime_def]
    refine intervalIntegral.integral_mono_on hx hcmp_int hint2 fun u hu ↦ ?_
    have hV_lt := (scaleInvPotential_lt_iff_of_half_lt (hγ_half.trans (hγ_lt.trans_le hu.1))).mpr
      (hγ_lt.trans_le hu.1)
    have hlog_le := Real.log_le_sub_one_of_pos (by linarith [hx₀_ge.trans hu.1] : 0 < 2 * u - 1)
    have hdiff_le : 2 * E - 2 * scaleInvPotential u ≤ 4 * (u + |E| + 1) := by
      rw [scaleInvPotential_apply, abs_of_neg (by linarith [hx₀_ge.trans hu.1] : 1 - 2 * u < 0),
        show -(1 - 2 * u) = 2 * u - 1 by ring]; linarith [le_abs_self E, abs_nonneg E, hlog_le]
    refine inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) ?_
    rw [show 2 * Real.sqrt (u + |E| + 1) = Real.sqrt (4 * (u + |E| + 1)) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hdiff_le
  linarith

/-- Half-orbit quadrature inverse on `[0, ∞)` onto `[γ(E), ∞)`. -/
noncomputable def nonperiodicHalfSol (E t : ℝ) : ℝ :=
  sSup {x : ℝ | nonperiodicTurningPoint E ≤ x ∧
    ODE.quadratureTime (fun u ↦ 2 * scaleInvPotential u) (2 * E)
      (nonperiodicTurningPoint E) x ≤ t}

/-- Function-level unfolding equality for `nonperiodicHalfSol`. -/
theorem nonperiodicHalfSol_def (E : ℝ) : nonperiodicHalfSol E = fun t ↦
    sSup {x : ℝ | nonperiodicTurningPoint E ≤ x ∧
      ODE.quadratureTime (fun u ↦ 2 * scaleInvPotential u) (2 * E)
        (nonperiodicTurningPoint E) x ≤ t} := by
  unfold nonperiodicHalfSol; rfl

/-- Pointwise evaluation formula for `nonperiodicHalfSol`. -/
@[simp, grind =] theorem nonperiodicHalfSol_apply (E t : ℝ) : nonperiodicHalfSol E t =
    sSup {x : ℝ | nonperiodicTurningPoint E ≤ x ∧
      ODE.quadratureTime (fun u ↦ 2 * scaleInvPotential u) (2 * E)
        (nonperiodicTurningPoint E) x ≤ t} := by
  unfold nonperiodicHalfSol; rfl

/-- Global `ℤ / 2ℤ`-symmetric non-periodic solution `Γ(φ)` on `(1 / 2, ∞)` for any `E : ℝ`. -/
noncomputable def nonperiodicSol (E φ : ℝ) : ℝ := nonperiodicHalfSol E |φ|

/-- Function-level unfolding equality for `nonperiodicSol`. -/
theorem nonperiodicSol_def (E : ℝ) : nonperiodicSol E = fun φ ↦ nonperiodicHalfSol E |φ| := by
  unfold nonperiodicSol; rfl

/-- Pointwise evaluation formula for `nonperiodicSol`. -/
@[simp, grind =] theorem nonperiodicSol_apply (E φ : ℝ) :
    nonperiodicSol E φ = nonperiodicHalfSol E |φ| := by
  unfold nonperiodicSol; rfl

/-- Derivative `Γ'(φ)` of `nonperiodicSol E`. -/
noncomputable def nonperiodicSolDeriv (E φ : ℝ) : ℝ :=
  if 0 ≤ φ then Real.sqrt (2 * (E - scaleInvPotential (nonperiodicSol E φ)))
  else -Real.sqrt (2 * (E - scaleInvPotential (nonperiodicSol E φ)))

/-- Function-level unfolding equality for `nonperiodicSolDeriv`. -/
theorem nonperiodicSolDeriv_def (E : ℝ) : nonperiodicSolDeriv E = fun φ ↦
    if 0 ≤ φ then Real.sqrt (2 * (E - scaleInvPotential (nonperiodicSol E φ)))
    else -Real.sqrt (2 * (E - scaleInvPotential (nonperiodicSol E φ))) := by
  unfold nonperiodicSolDeriv; rfl

/-- Pointwise evaluation formula for `nonperiodicSolDeriv`. -/
@[simp, grind =] theorem nonperiodicSolDeriv_apply (E φ : ℝ) : nonperiodicSolDeriv E φ =
    if 0 ≤ φ then Real.sqrt (2 * (E - scaleInvPotential (nonperiodicSol E φ)))
    else -Real.sqrt (2 * (E - scaleInvPotential (nonperiodicSol E φ))) := by
  unfold nonperiodicSolDeriv; rfl

private lemma nonperiodic_ext_quadratureTime_eq {E a b : ℝ} (ha : nonperiodicTurningPoint E ≤ a)
    (hb : nonperiodicTurningPoint E ≤ b) :
    ODE.quadratureTime (rightWellPotExt ((1 / 2 + nonperiodicTurningPoint E) / 2)) (2 * E) a b =
      ODE.quadratureTime (fun u ↦ 2 * scaleInvPotential u) (2 * E) a b := by
  have hc_lt : (1 / 2 + nonperiodicTurningPoint E) / 2 < nonperiodicTurningPoint E := by
    linarith [half_lt_nonperiodicTurningPoint E]
  rw [ODE.quadratureTime_def, ODE.quadratureTime_def]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [rightWellPotExt_eq (by
    rcases le_total a b with h | h <;> [rw [uIcc_of_le h] at hu; rw [uIcc_of_ge h] at hu] <;>
      linarith [hu.1])]

private lemma strictMonoOn_nonperiodic_quadratureTime (E : ℝ) :
    StrictMonoOn (ODE.quadratureTime (fun u ↦ 2 * scaleInvPotential u) (2 * E)
      (nonperiodicTurningPoint E)) (Ici (nonperiodicTurningPoint E)) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  obtain ⟨hγ_half, hc_lt, hU, hint⟩ := rightWell_ext_integrable (E := E)
    (by linarith [mem_Ici.mp hx₂] : nonperiodicTurningPoint E ≤ x₂ + 1)
  have hsm := ODE.strictMonoOn_quadratureTime (by linarith [mem_Ici.mp hx₂])
    (continuous_iff_continuousAt.mpr fun u ↦ (hU u).continuousAt) hint fun u hu ↦ by
      rw [rightWellPotExt_eq (hc_lt.le.trans hu.1.le)]
      linarith [(scaleInvPotential_lt_iff_of_half_lt (hγ_half.trans hu.1)).mpr hu.1]
  rw [← nonperiodic_ext_quadratureTime_eq le_rfl hx₁,
    ← nonperiodic_ext_quadratureTime_eq le_rfl hx₂]
  exact hsm ⟨hx₁, by linarith⟩ ⟨hx₂, by linarith⟩ hlt

private lemma nonperiodicHalfSol_quadratureTime {E x : ℝ} (hx : nonperiodicTurningPoint E ≤ x) :
    nonperiodicHalfSol E (ODE.quadratureTime (fun u ↦ 2 * scaleInvPotential u) (2 * E)
      (nonperiodicTurningPoint E) x) = x :=
  IsGreatest.csSup_eq ⟨⟨hx, le_rfl⟩, fun _ hy ↦ by
    by_contra hlt; push Not at hlt
    exact not_le_of_gt (strictMonoOn_nonperiodic_quadratureTime E hx hy.1 hlt) hy.2⟩

private lemma exists_nonperiodic_quadratureTime_eq {E t : ℝ} (ht : 0 ≤ t) :
    ∃ x ≥ nonperiodicTurningPoint E, ODE.quadratureTime
      (fun u ↦ 2 * scaleInvPotential u) (2 * E) (nonperiodicTurningPoint E) x = t := by
  let γ := nonperiodicTurningPoint E
  rcases ((quadratureTime_nonperiodic_tendsto_atTop E).eventually_ge_atTop t |>.and
    (eventually_ge_atTop (γ + 1))).exists with ⟨b, htb, _⟩
  obtain ⟨_, _, _, hint⟩ := rightWell_ext_integrable (E := E) (by linarith : γ ≤ b)
  have hcont := (ODE.continuousOn_quadratureTime (by linarith : γ ≤ b) hint).congr fun x hx ↦
    (nonperiodic_ext_quadratureTime_eq le_rfl hx.1).symm
  have himg := intermediate_value_Icc (by linarith : γ ≤ b) hcont
  rw [ODE.quadratureTime_self] at himg
  obtain ⟨x, hx, hxt⟩ := himg ⟨ht, htb⟩; exact ⟨x, hx.1, hxt⟩

/-- Lower bound `γ(E) ≤ nonperiodicHalfSol E t` for `t ≥ 0`. -/
theorem nonperiodicHalfSol_ge {E t : ℝ} (ht : 0 ≤ t) :
    nonperiodicTurningPoint E ≤ nonperiodicHalfSol E t := by
  obtain ⟨x, hx, hxt⟩ := exists_nonperiodic_quadratureTime_eq (E := E) ht
  rw [← hxt, nonperiodicHalfSol_quadratureTime hx]; exact hx

/-- Left inverse relation for `nonperiodicHalfSol E` on `[0, ∞)`. -/
theorem quadratureTime_nonperiodicHalfSol {E t : ℝ} (ht : 0 ≤ t) :
    ODE.quadratureTime (fun u ↦ 2 * scaleInvPotential u) (2 * E) (nonperiodicTurningPoint E)
      (nonperiodicHalfSol E t) = t := by
  obtain ⟨x, hx, hxt⟩ := exists_nonperiodic_quadratureTime_eq (E := E) ht
  rw [← hxt, nonperiodicHalfSol_quadratureTime hx]

/-- Initial value `nonperiodicHalfSol E 0 = γ(E)`. -/
theorem nonperiodicHalfSol_zero (E : ℝ) : nonperiodicHalfSol E 0 = nonperiodicTurningPoint E := by
  have h := nonperiodicHalfSol_quadratureTime (le_refl (nonperiodicTurningPoint E))
  rwa [ODE.quadratureTime_self] at h

/-- `nonperiodicHalfSol E` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_nonperiodicHalfSol (E : ℝ) :
    StrictMonoOn (nonperiodicHalfSol E) (Ici 0) := fun _ ht₁ _ ht₂ hlt ↦
  ((strictMonoOn_nonperiodic_quadratureTime E).lt_iff_lt
    (nonperiodicHalfSol_ge ht₁) (nonperiodicHalfSol_ge ht₂)).mp
    (by rwa [quadratureTime_nonperiodicHalfSol ht₁, quadratureTime_nonperiodicHalfSol ht₂])

/-- Continuity of `nonperiodicHalfSol E` on `[0, ∞)`. -/
theorem continuousOn_nonperiodicHalfSol (E : ℝ) : ContinuousOn (nonperiodicHalfSol E) (Ici 0) :=
  ODE.strictMono_inv_continuousOn (strictMonoOn_nonperiodic_quadratureTime E)
    (fun _ ht ↦ nonperiodicHalfSol_ge ht) (fun _ ht ↦ quadratureTime_nonperiodicHalfSol ht)
    (convex_Ici _)

/-- Blow-up `nonperiodicHalfSol E t → ∞` as `t → ∞`. -/
theorem tendsto_nonperiodicHalfSol_atTop (E : ℝ) :
    Tendsto (nonperiodicHalfSol E) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M; let x := max (nonperiodicTurningPoint E) M
  have hx : nonperiodicTurningPoint E ≤ x := le_max_left _ _
  have hτ_nn : 0 ≤ ODE.quadratureTime (fun u ↦ 2 * scaleInvPotential u) (2 * E)
      (nonperiodicTurningPoint E) x := by
    simpa [ODE.quadratureTime_self] using (strictMonoOn_nonperiodic_quadratureTime E).monotoneOn
      le_rfl hx hx
  refine ⟨_, fun t ht ↦ (le_max_right _ M).trans ((nonperiodicHalfSol_quadratureTime
    hx).symm.trans_le ((strictMonoOn_nonperiodicHalfSol E).monotoneOn hτ_nn (hτ_nn.trans ht) ht))⟩

/-- `γ(E) ≤ nonperiodicSol E φ` for all `φ : ℝ`. -/
theorem nonperiodicTurningPoint_le_nonperiodicSol (E φ : ℝ) :
    nonperiodicTurningPoint E ≤ nonperiodicSol E φ := nonperiodicHalfSol_ge (abs_nonneg φ)

/-- Strict inequality `1 / 2 < nonperiodicSol E φ` for all `φ : ℝ`. -/
theorem half_lt_nonperiodicSol (E φ : ℝ) : 1 / 2 < nonperiodicSol E φ :=
  (half_lt_nonperiodicTurningPoint E).trans_le (nonperiodicTurningPoint_le_nonperiodicSol E φ)

/-- Initial value `nonperiodicSol E 0 = γ(E)`. -/
theorem nonperiodicSol_zero (E : ℝ) :
    nonperiodicSol E 0 = nonperiodicTurningPoint E := by
  rw [nonperiodicSol_apply, abs_zero, nonperiodicHalfSol_zero]

/-- Initial derivative `nonperiodicSolDeriv E 0 = 0`. -/
theorem nonperiodicSolDeriv_zero (E : ℝ) : nonperiodicSolDeriv E 0 = 0 := by
  rw [nonperiodicSolDeriv_apply, nonperiodicSol_zero, scaleInvPotential_nonperiodicTurningPoint]
  simp

/-- `ℤ / 2ℤ` even symmetry of `nonperiodicSol E`. -/
theorem nonperiodicSol_even (E φ : ℝ) : nonperiodicSol E (-φ) = nonperiodicSol E φ := by
  rw [nonperiodicSol_apply, nonperiodicSol_apply, abs_neg]

/-- `nonperiodicSol E` is strictly increasing on `[0, ∞)`. -/
theorem nonperiodicSol_strictMonoOn_Ici_zero (E : ℝ) :
    StrictMonoOn (nonperiodicSol E) (Ici 0) := fun φ₁ h₁ φ₂ h₂ hlt ↦ by
  simp only [nonperiodicSol_apply, abs_of_nonneg h₁, abs_of_nonneg h₂]
  exact strictMonoOn_nonperiodicHalfSol E h₁ h₂ hlt

/-- `nonperiodicSol E` is strictly decreasing on `(-∞, 0]`. -/
theorem nonperiodicSol_strictAntiOn_Iic_zero (E : ℝ) :
    StrictAntiOn (nonperiodicSol E) (Iic 0) := fun φ₁ h₁ φ₂ h₂ hlt ↦ by
  simp only [nonperiodicSol_apply, abs_of_nonpos h₁, abs_of_nonpos h₂]
  exact strictMonoOn_nonperiodicHalfSol E (neg_nonneg.mpr h₂) (neg_nonneg.mpr h₁) (by linarith)

/-- `nonperiodicSol E φ → ∞` as `φ → ∞`. -/
theorem tendsto_nonperiodicSol_atTop (E : ℝ) : Tendsto (nonperiodicSol E) atTop atTop :=
  (tendsto_nonperiodicHalfSol_atTop E).comp tendsto_abs_atTop_atTop

/-- `nonperiodicSol E φ → ∞` as `φ → -∞`. -/
theorem tendsto_nonperiodicSol_atBot (E : ℝ) : Tendsto (nonperiodicSol E) atBot atTop :=
  (tendsto_nonperiodicHalfSol_atTop E).comp tendsto_abs_atBot_atTop

/-- Energy conservation along `nonperiodicSol E`. -/
theorem nonperiodicSol_energy (E φ : ℝ) :
    (1 / 2 : ℝ) * (nonperiodicSolDeriv E φ) ^ 2 + scaleInvPotential (nonperiodicSol E φ) = E := by
  have hle := (scaleInvPotential_le_iff_of_half_lt (half_lt_nonperiodicSol E φ)).mpr
    (nonperiodicTurningPoint_le_nonperiodicSol E φ)
  have hsq := Real.sq_sqrt (by linarith : 0 ≤ 2 * (E - scaleInvPotential (nonperiodicSol E φ)))
  rw [nonperiodicSolDeriv_apply]
  split_ifs <;>
    linarith [neg_sq (Real.sqrt (2 * (E - scaleInvPotential (nonperiodicSol E φ)))), hsq]

private lemma hasDerivAt_at_zero_of_ne {f g : ℝ → ℝ} (hcont : Continuous f)
    (hderiv : ∀ x : ℝ, x ≠ 0 → HasDerivAt f (g x) x) (htend : Tendsto g (𝓝[≠] 0) (𝓝 (g 0))) :
    HasDerivAt f (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp ((Metric.tendsto_nhds.mp htend) ε hε))
  refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun x hx hne ↦ ?_⟩)
  have hne' : x ≠ 0 := mem_compl_singleton_iff.mp hne
  have hdist : |x| < δ := by simpa [Real.dist_eq] using hx
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · obtain ⟨ξ, hξ, _⟩ := mvt_diff_eq hlt hcont.continuousOn fun u hu ↦ hderiv u hu.2.ne
    rw [show slope f 0 x = g ξ by rw [slope_def_field]; field_simp [hne']; linarith]
    exact hclose (by rw [Real.dist_eq, sub_zero, abs_of_neg hξ.2]; rw [abs_of_neg hlt] at hdist
                     linarith [hξ.1]) hξ.2.ne
  · obtain ⟨ξ, hξ, _⟩ := mvt_diff_eq hgt hcont.continuousOn fun u hu ↦ hderiv u hu.1.ne'
    rw [show slope f 0 x = g ξ by rw [slope_def_field]; field_simp [hne']; linarith]
    exact hclose (by rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]; rw [abs_of_pos hgt] at hdist
                     linarith [hξ.2]) hξ.1.ne'

private lemma nonperiodicHalfSol_hasDerivAt_pos {E t : ℝ} (ht : 0 < t) :
    HasDerivAt (nonperiodicHalfSol E)
        (Real.sqrt (2 * (E - scaleInvPotential (nonperiodicHalfSol E t)))) t ∧
      HasDerivAt (fun s ↦ Real.sqrt (2 * (E - scaleInvPotential (nonperiodicHalfSol E s))))
        (-scaleInvPotentialDeriv1 (nonperiodicHalfSol E t)) t := by
  let γ := nonperiodicTurningPoint E
  have hψ_gt : γ < nonperiodicHalfSol E t := by
    change nonperiodicTurningPoint E < nonperiodicHalfSol E t
    rw [← nonperiodicHalfSol_zero E]; exact strictMonoOn_nonperiodicHalfSol E le_rfl ht.le ht
  obtain ⟨hγ_half, hc_lt, hU, hint⟩ := rightWell_ext_integrable (E := E)
    (by linarith : γ ≤ nonperiodicHalfSol E t + 1)
  have hτ_d := ODE.hasDerivAt_quadratureTime (by linarith : γ ≤ nonperiodicHalfSol E t + 1)
    (continuous_iff_continuousAt.mpr fun u ↦ (hU u).continuousAt) hint ⟨hψ_gt, by linarith⟩ (by
      rw [rightWellPotExt_eq (hc_lt.le.trans hψ_gt.le)]
      linarith [(scaleInvPotential_lt_iff_of_half_lt (hγ_half.trans hψ_gt)).mpr hψ_gt])
  have hleft : ∀ᶠ s in 𝓝 t, ODE.quadratureTime (rightWellPotExt ((1 / 2 + γ) / 2)) (2 * E) γ
      (nonperiodicHalfSol E s) = s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [nonperiodic_ext_quadratureTime_eq le_rfl (nonperiodicHalfSol_ge hs.le),
      quadratureTime_nonperiodicHalfSol hs.le]
  obtain ⟨hd1, hd2⟩ := ODE.hasDerivAt_inv_and_sqrt_of_local hU
    ((continuousOn_nonperiodicHalfSol E).continuousAt (Ici_mem_nhds ht))
    (by rw [rightWellPotExt_eq (hc_lt.le.trans hψ_gt.le)]
        linarith [(scaleInvPotential_lt_iff_of_half_lt (hγ_half.trans hψ_gt)).mpr hψ_gt])
    hτ_d hleft
  rw [rightWellPotExt_eq (hc_lt.le.trans hψ_gt.le)] at hd1
  rw [rightWellForceExt_eq (hc_lt.le.trans hψ_gt.le)] at hd2
  refine ⟨by simpa [mul_sub] using hd1, hd2.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioi_mem_nhds ht] with s hs
  rw [rightWellPotExt_eq (hc_lt.le.trans (nonperiodicHalfSol_ge hs.le))]; ring_nf

/-- `nonperiodicSol E` solves Newton's equation globally on `ℝ`. -/
theorem nonperiodicSol_hasDerivAt (E φ : ℝ) :
    HasDerivAt (nonperiodicSol E) (nonperiodicSolDeriv E φ) φ ∧
      HasDerivAt (nonperiodicSolDeriv E) (-scaleInvPotentialDeriv1 (nonperiodicSol E φ)) φ := by
  have hne : ∀ t : ℝ, t ≠ 0 → HasDerivAt (nonperiodicSol E) (nonperiodicSolDeriv E t) t ∧
      HasDerivAt (nonperiodicSolDeriv E) (-scaleInvPotentialDeriv1 (nonperiodicSol E t)) t := by
    intro t ht; rcases lt_or_gt_of_ne ht with hneg | hpos
    · obtain ⟨hd1, hd2⟩ := nonperiodicHalfSol_hasDerivAt_pos (E := E) (neg_pos.mpr hneg)
      have hc1 : HasDerivAt (nonperiodicSol E) (nonperiodicSolDeriv E t) t :=
        ((hd1.comp t (hasDerivAt_neg t)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Iio_mem_nhds hneg) fun u (hu : u < 0) ↦ by
            dsimp; rw [nonperiodicSol_apply, abs_of_neg hu])).congr_deriv
          (by rw [nonperiodicSolDeriv_apply, nonperiodicSol_apply, abs_of_neg hneg]
              split_ifs <;> [linarith; ring])
      have hc2 : HasDerivAt (nonperiodicSolDeriv E)
          (-scaleInvPotentialDeriv1 (nonperiodicSol E t)) t :=
        ((hd2.comp t (hasDerivAt_neg t)).neg.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Iio_mem_nhds hneg) fun u (hu : u < 0) ↦ by
            dsimp; rw [nonperiodicSolDeriv_apply, nonperiodicSol_apply, abs_of_neg hu]
            split_ifs <;> [linarith; rfl])).congr_deriv
          (by rw [nonperiodicSol_apply, abs_of_neg hneg]; ring)
      exact ⟨hc1, hc2⟩
    · obtain ⟨hd1, hd2⟩ := nonperiodicHalfSol_hasDerivAt_pos (E := E) hpos
      have hc1 : HasDerivAt (nonperiodicSol E) (nonperiodicSolDeriv E t) t :=
        (hd1.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hpos)
          fun u (hu : 0 < u) ↦ by rw [nonperiodicSol_apply, abs_of_pos hu])).congr_deriv
          (by rw [nonperiodicSolDeriv_apply, nonperiodicSol_apply, abs_of_pos hpos]
              split_ifs <;> [rfl; linarith])
      have hc2 : HasDerivAt (nonperiodicSolDeriv E)
          (-scaleInvPotentialDeriv1 (nonperiodicSol E t)) t :=
        (hd2.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hpos)
          fun u (hu : 0 < u) ↦ by
            rw [nonperiodicSolDeriv_apply, nonperiodicSol_apply, abs_of_pos hu]
            split_ifs <;> [rfl; linarith])).congr_deriv
          (by rw [nonperiodicSol_apply, abs_of_pos hpos])
      exact ⟨hc1, hc2⟩
  rcases eq_or_ne φ 0 with rfl | hne0
  · have hcont : Continuous (nonperiodicSol E) :=
      (continuousOn_nonperiodicHalfSol E).comp_continuous continuous_abs fun _ ↦ abs_nonneg _
    have hsq_tend : Tendsto (fun t ↦ Real.sqrt (2 * (E - scaleInvPotential (nonperiodicSol E t))))
        (𝓝 0) (𝓝 0) := by
      have hVcont := (((hasDerivAt_scaleInvPotential
        (half_lt_nonperiodicTurningPoint E).ne').continuousAt.const_sub E).const_mul 2).sqrt
      have hcomp := (ContinuousAt.tendsto hVcont).comp
        (by rw [← nonperiodicSol_zero E]; exact hcont.continuousAt.tendsto)
      rwa [scaleInvPotential_nonperiodicTurningPoint, sub_self, mul_zero, Real.sqrt_zero] at hcomp
    have hderiv_tend :
        Tendsto (nonperiodicSolDeriv E) (𝓝[≠] 0) (𝓝 (nonperiodicSolDeriv E 0)) := by
      rw [nonperiodicSolDeriv_zero]
      refine (tendsto_zero_iff_norm_tendsto_zero.mpr (hsq_tend.congr fun t ↦ ?_)).mono_left
        nhdsWithin_le_nhds
      rw [Real.norm_eq_abs, nonperiodicSolDeriv_apply]
      split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hderiv_cont : Continuous (nonperiodicSolDeriv E) := continuous_iff_continuousAt.mpr
      fun t ↦ by
        rcases eq_or_ne t 0 with rfl | ht
        · rw [ContinuousAt, ← nhdsWithin_univ, ← compl_union_self ({0} : Set ℝ), nhdsWithin_union,
            tendsto_sup, nhdsWithin_singleton]; exact ⟨hderiv_tend, tendsto_pure_nhds _ _⟩
        · exact (hne t ht).2.continuousAt
    have hQ_tend : Tendsto (fun t ↦ -scaleInvPotentialDeriv1 (nonperiodicSol E t)) (𝓝[≠] 0)
        (𝓝 (-scaleInvPotentialDeriv1 (nonperiodicSol E 0))) := by
      have hQd := (hasDerivAt_scaleInvPotentialDeriv1
        (half_lt_nonperiodicTurningPoint E).ne').neg.continuousAt
      rw [← nonperiodicSol_zero E] at hQd
      exact (hQd.tendsto.comp (hcont.continuousAt (x := 0)).tendsto).mono_left nhdsWithin_le_nhds
    exact ⟨hasDerivAt_at_zero_of_ne hcont (fun x hx ↦ (hne x hx).1) hderiv_tend,
      hasDerivAt_at_zero_of_ne hderiv_cont (fun x hx ↦ (hne x hx).2) hQ_tend⟩
  · exact hne φ hne0

/-- `nonperiodicSol E` solves `IsScaleInvEffectiveAction 2` globally on `ℝ`. -/
theorem isScaleInvEffectiveAction_nonperiodicSol (E : ℝ) :
    IsScaleInvEffectiveAction 2 (nonperiodicSol E) (nonperiodicSolDeriv E)
      (fun φ ↦ -scaleInvPotentialDeriv1 (nonperiodicSol E φ)) univ :=
  isScaleInvEffectiveAction_two_iff.mpr fun φ _ ↦
    ⟨(nonperiodicSol_hasDerivAt E φ).1, (nonperiodicSol_hasDerivAt E φ).2, rfl,
      (half_lt_nonperiodicSol E φ).ne'⟩

/-- Propagator negativity `(1 - Γ''(φ))⁻¹ < 0` on the non-periodic branch. -/
theorem nonperiodicSol_propagator_neg (E φ : ℝ) :
    (1 - (-scaleInvPotentialDeriv1 (nonperiodicSol E φ)))⁻¹ < 0 ∧
      1 - (-scaleInvPotentialDeriv1 (nonperiodicSol E φ)) < 0 := by
  obtain ⟨h1, h2, _⟩ := scaleInv_propagator_eq (Γ := nonperiodicSol E)
    (Γ'' := fun t ↦ -scaleInvPotentialDeriv1 (nonperiodicSol E t))
    (half_lt_nonperiodicSol E φ).ne' rfl
  rw [h2, h1]; exact ⟨by linarith [half_lt_nonperiodicSol E φ],
    inv_lt_zero.mpr (by linarith [half_lt_nonperiodicSol E φ])⟩

private lemma nonperiodicSol_unique_fwd {w w' : ℝ → ℝ} {E s φ : ℝ}
    (hw : ∀ t, HasDerivAt w (w' t) t ∧ HasDerivAt w' (-scaleInvPotentialDeriv1 (w t)) t ∧
      1 / 2 < w t) (hEw : ∀ t, (1 / 2 : ℝ) * (w' t) ^ 2 + scaleInvPotential (w t) = E)
    (hws : w s = nonperiodicTurningPoint E) (hw'p : ∀ t > s, 0 < w' t) (hφ : s < φ) :
    w φ = nonperiodicSol E (φ - s) := by
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun t ↦ (hw t).1.continuousAt
  have hw_sm : StrictMonoOn w (Ici s) := strictMonoOn_of_deriv_pos (convex_Ici s)
    hw_cont.continuousOn fun t ht ↦ by rw [interior_Ici] at ht; rw [(hw t).1.deriv]; exact hw'p t ht
  have hw_gt : ∀ u > s, nonperiodicTurningPoint E < w u := fun u hu ↦ hws ▸ hw_sm le_rfl hu.le hu
  let γ := nonperiodicTurningPoint E; let c := (1 / 2 + γ) / 2; let B := w φ + 1
  obtain ⟨hγ_half, hc_lt, hU, hint⟩ := rightWell_ext_integrable (E := E)
    (by linarith [hw_gt φ hφ] : γ ≤ B)
  have hUcont := continuous_iff_continuousAt.mpr fun u ↦ (hU u).continuousAt
  have hmem_Icc : ∀ u ∈ Icc s φ, w u ∈ Icc γ B := fun u hu ↦
    ⟨by change nonperiodicTurningPoint E ≤ w u; rw [← hws]; exact hw_sm.monotoneOn le_rfl hu.1 hu.1,
      by linarith [hw_sm.monotoneOn hu.1 hφ.le hu.2]⟩
  let g : ℝ → ℝ := fun u ↦ ODE.quadratureTime (rightWellPotExt c) (2 * E) γ (w u) - (u - s)
  have hg_d : ∀ u ∈ Ioo s φ, HasDerivAt g 0 u := fun u hu ↦ by
    have hτ_d := ODE.hasDerivAt_quadratureTime (by linarith [hw_gt φ hφ] : γ ≤ B) hUcont hint
      ⟨hw_gt u hu.1, by linarith [hw_sm.monotoneOn hu.1.le hφ.le hu.2.le]⟩
      (by rw [rightWellPotExt_eq (hc_lt.le.trans (hw_gt u hu.1).le)]
          linarith [(scaleInvPotential_lt_iff_of_half_lt (hγ_half.trans
            (hw_gt u hu.1))).mpr (hw_gt u hu.1)])
    have hsq : w' u = Real.sqrt (2 * E - rightWellPotExt c (w u)) := by
      rw [rightWellPotExt_eq (hc_lt.le.trans (hw_gt u hu.1).le),
        show 2 * E - 2 * scaleInvPotential (w u) = (w' u) ^ 2 by linarith [hEw u],
        Real.sqrt_sq (hw'p u hu.1).le]
    have hd := (hτ_d.comp u (hw u).1).sub ((hasDerivAt_id u).sub_const s)
    rwa [show (Real.sqrt (2 * E - rightWellPotExt c (w u)))⁻¹ * w' u - 1 = 0 by
      rw [hsq, inv_mul_cancel₀ (by rw [← hsq]; exact (hw'p u hu.1).ne')]; ring] at hd
  obtain ⟨_, _, hg_eq⟩ := mvt_diff_eq hφ
    (((ODE.continuousOn_quadratureTime (by linarith [hw_gt φ hφ] : γ ≤ B) hint).comp
      hw_cont.continuousOn hmem_Icc).sub (continuousOn_id.sub continuousOn_const)) hg_d
  have hgs0 : g s = 0 := by dsimp [g]; rw [hws, ODE.quadratureTime_self]; ring
  have hτ_eq : ODE.quadratureTime (fun u ↦ 2 * scaleInvPotential u) (2 * E) γ (w φ) = φ - s := by
    rw [← nonperiodic_ext_quadratureTime_eq le_rfl (hw_gt φ hφ).le]
    dsimp [g] at hg_eq hgs0; linarith
  rw [nonperiodicSol_apply, abs_of_pos (sub_pos.mpr hφ), ← hτ_eq,
    nonperiodicHalfSol_quadratureTime (hw_gt φ hφ).le]

/-- Shift uniqueness of non-periodic solutions on `(1 / 2, ∞)`. -/
theorem nonperiodicSol_unique_shift {Γ Γ' : ℝ → ℝ} {E φ₀ : ℝ}
    (hode : ∀ φ, HasDerivAt Γ (Γ' φ) φ ∧ HasDerivAt Γ' (-scaleInvPotentialDeriv1 (Γ φ)) φ ∧
      Γ φ ≠ 1 / 2)
    (hE₀ : (1 / 2 : ℝ) * (Γ' φ₀) ^ 2 + scaleInvPotential (Γ φ₀) = E) (hgt₀ : 1 / 2 < Γ φ₀) :
    (∀ φ, 1 / 2 < Γ φ) ∧ ∃ s : ℝ, ∀ φ, Γ φ = nonperiodicSol E (φ - s) := by
  have hΓ'_cont := continuous_iff_continuousAt.mpr fun φ ↦ (hode φ).2.1.continuousAt
  have hgt_all := avoid_half_gt (continuous_iff_continuousAt.mpr fun φ ↦ (hode φ).1.continuousAt)
    (fun φ ↦ (hode φ).2.2) hgt₀
  have hΓ''_gt1 : ∀ φ, 1 < -scaleInvPotentialDeriv1 (Γ φ) := fun φ ↦ by
    linarith [scaleInvPotentialDeriv1_lt_neg_one (hgt_all φ)]
  have hΓ'_mono : StrictMono Γ' := strictMono_of_deriv_pos fun φ ↦ by
    rw [(hode φ).2.1.deriv]; linarith [hΓ''_gt1 φ]
  have hex_s : ∃ s : ℝ, Γ' s = 0 := by
    have hdiff (x y : ℝ) (hxy : x < y) : y - x ≤ Γ' y - Γ' x := by
      obtain ⟨ξ, _, _⟩ := mvt_diff_eq hxy hΓ'_cont.continuousOn fun t _ ↦ (hode t).2.1
      nlinarith [hΓ''_gt1 ξ]
    have ha : Γ' (φ₀ - |Γ' φ₀| - 1) ≤ 0 := by
      linarith [hdiff (φ₀ - |Γ' φ₀| - 1) φ₀ (by linarith [abs_nonneg (Γ' φ₀)]),
        le_abs_self (Γ' φ₀)]
    have hb : 0 ≤ Γ' (φ₀ + |Γ' φ₀| + 1) := by
      linarith [hdiff φ₀ (φ₀ + |Γ' φ₀| + 1) (by linarith [abs_nonneg (Γ' φ₀)]),
        neg_abs_le (Γ' φ₀)]
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (by linarith [abs_nonneg (Γ' φ₀)] :
      φ₀ - |Γ' φ₀| - 1 ≤ φ₀ + |Γ' φ₀| + 1) hΓ'_cont.continuousOn ⟨ha, hb⟩; exact ⟨s, hs⟩
  obtain ⟨s, hs⟩ := hex_s
  have hE_all : ∀ φ, (1 / 2 : ℝ) * (Γ' φ) ^ 2 + scaleInvPotential (Γ φ) = E := fun φ ↦ by
    rw [scaleInvEnergy_const convex_univ (fun t _ ↦ hode t) (mem_univ φ₀) (mem_univ φ), hE₀]
  have hΓs : Γ s = nonperiodicTurningPoint E := (scaleInvPotential_eq_iff_of_half_lt
    (hgt_all s)).mp (by have := hE_all s; rw [hs] at this; linarith)
  refine ⟨hgt_all, s, fun φ ↦ ?_⟩
  rcases lt_trichotomy φ s with hlt | rfl | hgt
  · have hrev := nonperiodicSol_unique_fwd (w := fun u ↦ Γ (2 * s - u))
      (w' := fun u ↦ -Γ' (2 * s - u)) (fun u ↦ ⟨((hode (2 * s - u)).1.comp u
        ((hasDerivAt_const u (2 * s)).sub (hasDerivAt_id u))).congr_deriv (by ring),
        (((hode (2 * s - u)).2.1.comp u ((hasDerivAt_const u (2 * s)).sub
          (hasDerivAt_id u))).neg).congr_deriv (by ring), hgt_all _⟩)
      (fun u ↦ by simpa [neg_sq] using hE_all (2 * s - u))
      (by rw [show 2 * s - s = s by ring, hΓs])
      (fun u hu ↦ by rw [neg_pos, ← hs]; exact hΓ'_mono (by linarith)) (by linarith : s < 2 * s - φ)
    rwa [show 2 * s - (2 * s - φ) = φ by ring,
      show 2 * s - φ - s = -(φ - s) by ring, nonperiodicSol_even] at hrev
  · rw [nonperiodicSol_apply, sub_self, abs_zero, nonperiodicHalfSol_zero, hΓs]
  · exact nonperiodicSol_unique_fwd (fun t ↦ ⟨(hode t).1, (hode t).2.1, hgt_all t⟩) hE_all hΓs
      (fun t ht ↦ by rw [← hs]; exact hΓ'_mono ht) hgt

/-- Complete propagator dichotomy and classification of global `D = 2`
scale-invariant solutions. -/
theorem scaleInvEffectiveAction_dichotomy {Γ Γ' Γ'' : ℝ → ℝ}
    (h : IsScaleInvEffectiveAction 2 Γ Γ' Γ'' univ) :
    ((∀ φ, Γ φ < 1 / 2 ∧ 0 < (1 - Γ'' φ)⁻¹) ∧
      ∃ E ≥ 0, (E = 0 ∧ ∀ φ, Γ φ = 0) ∨
        (0 < E ∧ ∃ s : ℝ, ∀ φ, Γ φ = scaleInvPeriodicSol E (φ - s))) ∨
    ((∀ φ, 1 / 2 < Γ φ ∧ (1 - Γ'' φ)⁻¹ < 0) ∧
      ∃ E : ℝ, ∃ s : ℝ, ∀ φ, Γ φ = nonperiodicSol E (φ - s)) := by
  have h2 := isScaleInvEffectiveAction_two_iff.mp h
  have hode : ∀ φ, HasDerivAt Γ (Γ' φ) φ ∧ HasDerivAt Γ' (-scaleInvPotentialDeriv1 (Γ φ)) φ ∧
      Γ φ ≠ 1 / 2 := fun φ ↦ let ⟨h1, h2', heq, hne⟩ := h2 φ (mem_univ φ); ⟨h1, heq ▸ h2', hne⟩
  let E := (1 / 2 : ℝ) * (Γ' 0) ^ 2 + scaleInvPotential (Γ 0)
  rcases lt_or_gt_of_ne (hode 0).2.2 with hlt0 | hgt0
  · left
    have hlt_all := avoid_half_lt (continuous_iff_continuousAt.mpr fun φ ↦
      (hode φ).1.continuousAt) (fun φ ↦ (hode φ).2.2) hlt0
    have hE_nn : 0 ≤ E :=
      add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (scaleInvPotential_nonneg hlt0)
    refine ⟨fun φ ↦ let ⟨_, _, heq, hne⟩ := h2 φ (mem_univ φ)
      let ⟨_, hinv, _⟩ := scaleInv_propagator_eq hne heq
      ⟨hlt_all φ, by rw [hinv]; linarith [hlt_all φ]⟩, E, hE_nn, ?_⟩
    rcases eq_or_lt_of_le hE_nn with hE0 | hEpos
    · left; refine ⟨hE0.symm, fun φ ↦ ?_⟩
      have hcon := scaleInvEnergy_const convex_univ (fun t _ ↦ hode t) (mem_univ 0) (mem_univ φ)
      change _ = E at hcon; rw [← hE0] at hcon
      by_contra hne0; linarith [scaleInvPotential_pos (hlt_all φ) hne0, sq_nonneg (Γ' φ)]
    · right; exact ⟨hEpos, (scaleInvPeriodicSol_unique_shift hEpos hode rfl hlt0).2⟩
  · right
    obtain ⟨hgt_all, s, hs⟩ := nonperiodicSol_unique_shift hode rfl hgt0
    exact ⟨fun φ ↦ let ⟨_, _, heq, hne⟩ := h2 φ (mem_univ φ)
      let ⟨_, hinv, _⟩ := scaleInv_propagator_eq hne heq
      ⟨hgt_all φ, by rw [hinv]; linarith [hgt_all φ]⟩, E, s, hs⟩

/-! ### Section 7: Section 3.10 IR fixed-point bijection -/

/-- Equivalence `0 < g < √2 ↔ g ^ 2 < 2` for positive `g`. -/
theorem mem_Ioo_sqrt_two_iff {g : ℝ} (hg : 0 < g) : g < Real.sqrt 2 ↔ g ^ 2 < 2 :=
  ⟨fun h ↦ (pow_lt_pow_left₀ h hg.le (by norm_num : 2 ≠ 0)).trans_eq (Real.sq_sqrt two_pos.le),
   fun h ↦ (Real.sqrt_sq hg.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg g) h)⟩

private lemma scaleInvPeriod_gt_limit {E : ℝ} (hE : 0 < E) :
    Real.sqrt 2 * Real.pi < scaleInvPeriod E :=
  (le_of_tendsto tendsto_scaleInvPeriod_zero (by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hE)] with E' hE'
    exact (strictMonoOn_scaleInvPeriod hE'.1 (half_pos hE) hE'.2).le)).trans_lt
      (strictMonoOn_scaleInvPeriod (half_pos hE) hE (by linarith))

private lemma two_pi_div_mem_Ioi {g : ℝ} (hg : g ∈ Ioo 0 (Real.sqrt 2)) :
    2 * Real.pi / g ∈ Ioi (Real.sqrt 2 * Real.pi) := by
  rw [mem_Ioi, lt_div_iff₀ hg.1]
  calc Real.sqrt 2 * Real.pi * g < Real.sqrt 2 * Real.pi * Real.sqrt 2 :=
        mul_lt_mul_of_pos_left hg.2 (mul_pos (Real.sqrt_pos.mpr two_pos) Real.pi_pos)
    _ = 2 * Real.pi := by rw [mul_right_comm, Real.mul_self_sqrt two_pos.le]

private lemma two_pi_div_period_mem {E : ℝ} (hE : 0 < E) :
    2 * Real.pi / scaleInvPeriod E ∈ Ioo 0 (Real.sqrt 2) := by
  refine ⟨div_pos (mul_pos two_pos Real.pi_pos) (scaleInvPeriod_pos hE), ?_⟩
  rw [div_lt_iff₀ (scaleInvPeriod_pos hE)]
  calc 2 * Real.pi = Real.sqrt 2 * (Real.sqrt 2 * Real.pi) := by
        rw [← mul_assoc, Real.mul_self_sqrt two_pos.le]
    _ < Real.sqrt 2 * scaleInvPeriod E :=
        mul_lt_mul_of_pos_left (scaleInvPeriod_gt_limit hE) (Real.sqrt_pos.mpr two_pos)

/-- Bijectivity of `T : (0, ∞) → (√2 * π, ∞)`. -/
theorem bijOn_scaleInvPeriod : BijOn scaleInvPeriod (Ioi 0) (Ioi (Real.sqrt 2 * Real.pi)) := by
  refine ⟨fun _ hE ↦ scaleInvPeriod_gt_limit hE, strictMonoOn_scaleInvPeriod.injOn,
    fun P (hP : Real.sqrt 2 * Real.pi < P) ↦ ?_⟩
  obtain ⟨E₁, hT1, hE1⟩ := ((tendsto_scaleInvPeriod_zero.eventually (Iio_mem_nhds hP)).and
    (Ioo_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨E₂, hT2, hE2⟩ := ((tendsto_scaleInvPeriod_atTop.eventually_ge_atTop P).and
    (eventually_ge_atTop (E₁ + 1))).exists
  obtain ⟨E, hEIcc, hTE⟩ := intermediate_value_Icc (by linarith : E₁ ≤ E₂)
    (continuousOn_scaleInvPeriod.mono (fun x hx ↦ hE1.1.trans_le hx.1)) ⟨hT1.le, hT2⟩
  exact ⟨E, hE1.1.trans_le hEIcc.1, hTE⟩

/-- Existence and uniqueness of `E > 0` with `T(E) = 2 * π / g` for `g ∈ (0, √2)`. -/
theorem existsUnique_irFixedPointEnergy {g : ℝ} (hg : g ∈ Ioo 0 (Real.sqrt 2)) :
    ∃! E : ℝ, 0 < E ∧ scaleInvPeriod E = 2 * Real.pi / g := by
  obtain ⟨E, hE, hTE⟩ := bijOn_scaleInvPeriod.surjOn (two_pi_div_mem_Ioi hg)
  exact ⟨E, ⟨hE, hTE⟩, fun E' hE' ↦
    strictMonoOn_scaleInvPeriod.injOn hE'.1 hE (hE'.2.trans hTE.symm)⟩

/-- Inverse period map `E(g) = T⁻¹(2 * π / g)` indexing the IR fixed point for `g ∈ (0, √2)`. -/
noncomputable def irFixedPointEnergy (g : ℝ) : ℝ :=
  Function.invFunOn scaleInvPeriod (Ioi 0) (2 * Real.pi / g)

/-- Function-level unfolding equality for `irFixedPointEnergy`. -/
theorem irFixedPointEnergy_def : irFixedPointEnergy =
    fun g ↦ Function.invFunOn scaleInvPeriod (Ioi 0) (2 * Real.pi / g) := by
  unfold irFixedPointEnergy; rfl

/-- Pointwise evaluation formula for `irFixedPointEnergy`. -/
@[simp, grind =] theorem irFixedPointEnergy_apply (g : ℝ) :
    irFixedPointEnergy g = Function.invFunOn scaleInvPeriod (Ioi 0) (2 * Real.pi / g) := by
  unfold irFixedPointEnergy; rfl

/-- Positivity of `E(g)` for `g ∈ (0, √2)`. -/
theorem irFixedPointEnergy_pos {g : ℝ} (hg : g ∈ Ioo 0 (Real.sqrt 2)) :
    0 < irFixedPointEnergy g :=
  Function.invFunOn_mem (bijOn_scaleInvPeriod.surjOn (two_pi_div_mem_Ioi hg))

/-- `T(E(g)) = 2 * π / g` for `g ∈ (0, √2)`. -/
theorem scaleInvPeriod_irFixedPointEnergy {g : ℝ} (hg : g ∈ Ioo 0 (Real.sqrt 2)) :
    scaleInvPeriod (irFixedPointEnergy g) = 2 * Real.pi / g :=
  Function.invFunOn_eq (bijOn_scaleInvPeriod.surjOn (two_pi_div_mem_Ioi hg))

/-- Characterization `E(g) = E ↔ T(E) = 2 * π / g` for `g ∈ (0, √2)` and `E > 0`. -/
theorem irFixedPointEnergy_eq_iff {g E : ℝ} (hg : g ∈ Ioo 0 (Real.sqrt 2)) (hE : 0 < E) :
    irFixedPointEnergy g = E ↔ scaleInvPeriod E = 2 * Real.pi / g :=
  ⟨fun h ↦ h ▸ scaleInvPeriod_irFixedPointEnergy hg, fun h ↦ strictMonoOn_scaleInvPeriod.injOn
    (irFixedPointEnergy_pos hg) hE ((scaleInvPeriod_irFixedPointEnergy hg).trans h.symm)⟩

/-- Left inverse `E(2 * π / T(E)) = E` for `E > 0`. -/
theorem irFixedPointEnergy_scaleInvPeriod {E : ℝ} (hE : 0 < E) :
    irFixedPointEnergy (2 * Real.pi / scaleInvPeriod E) = E :=
  (irFixedPointEnergy_eq_iff (two_pi_div_period_mem hE) hE).mpr
    (by field_simp [(scaleInvPeriod_pos hE).ne'])

/-- Strict anti-monotonicity of `E(g)` on `(0, √2)`. -/
theorem strictAntiOn_irFixedPointEnergy :
    StrictAntiOn irFixedPointEnergy (Ioo 0 (Real.sqrt 2)) := by
  intro g₁ hg₁ g₂ hg₂ hlt; by_contra hle; push Not at hle
  have hmono := strictMonoOn_scaleInvPeriod.monotoneOn
    (irFixedPointEnergy_pos hg₁) (irFixedPointEnergy_pos hg₂) hle
  rw [scaleInvPeriod_irFixedPointEnergy hg₁, scaleInvPeriod_irFixedPointEnergy hg₂] at hmono
  linarith [div_lt_div_of_pos_left (mul_pos two_pos Real.pi_pos) hg₁.1 hlt]

/-- Bijectivity of `E : (0, √2) → (0, ∞)`. -/
theorem bijOn_irFixedPointEnergy : BijOn irFixedPointEnergy (Ioo 0 (Real.sqrt 2)) (Ioi 0) :=
  ⟨fun _ hg ↦ irFixedPointEnergy_pos hg, strictAntiOn_irFixedPointEnergy.injOn,
    fun E (hE : 0 < E) ↦ ⟨_, two_pi_div_period_mem hE, irFixedPointEnergy_scaleInvPeriod hE⟩⟩

/-- Continuity of `E(g)` on `(0, √2)`. -/
theorem continuousOn_irFixedPointEnergy : ContinuousOn irFixedPointEnergy (Ioo 0 (Real.sqrt 2)) :=
  (ODE.strictMono_inv_continuousOn strictMonoOn_scaleInvPeriod
    (fun _ hP ↦ Function.invFunOn_mem (bijOn_scaleInvPeriod.surjOn hP))
    (fun _ hP ↦ Function.invFunOn_eq (bijOn_scaleInvPeriod.surjOn hP)) (convex_Ioi 0)).comp
    (continuousOn_const.div continuousOn_id fun _ hg ↦ hg.1.ne') fun _ hg ↦ two_pi_div_mem_Ioi hg

/-- `E(g) → ∞` as `g → 0⁺`. -/
theorem tendsto_irFixedPointEnergy_zero : Tendsto irFixedPointEnergy (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]; intro M; let E := max 1 M; have hE : 0 < E := by positivity
  let g₀ := min (Real.sqrt 2 / 2) (2 * Real.pi / scaleInvPeriod E)
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by positivity)
    (div_pos (mul_pos two_pos Real.pi_pos) (scaleInvPeriod_pos hE)) : 0 < g₀)] with g hg
  have hg_mem : g ∈ Ioo 0 (Real.sqrt 2) := ⟨hg.1, hg.2.trans_le
    ((min_le_left _ _).trans (by linarith [Real.sqrt_pos.mpr two_pos]))⟩
  have hT : scaleInvPeriod E < 2 * Real.pi / g := by
    rw [lt_div_iff₀ hg.1, ← lt_div_iff₀' (scaleInvPeriod_pos hE)]
    exact hg.2.trans_le (min_le_right _ _)
  rw [← scaleInvPeriod_irFixedPointEnergy hg_mem] at hT
  have hltE : E < irFixedPointEnergy g := by
    by_contra hle; push Not at hle
    exact not_le_of_gt hT (strictMonoOn_scaleInvPeriod.monotoneOn
      (irFixedPointEnergy_pos hg_mem) hE hle)
  exact (le_max_right 1 M).trans hltE.le

/-- `E(g) → 0` as `g → (√2)⁻`. -/
theorem tendsto_irFixedPointEnergy_sqrt_two :
    Tendsto irFixedPointEnergy (𝓝[<] Real.sqrt 2) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hlow_lt : max (2 * Real.pi / scaleInvPeriod ε) (Real.sqrt 2 / 2) < Real.sqrt 2 :=
    max_lt (two_pi_div_period_mem hε).2 (by linarith [Real.sqrt_pos.mpr two_pos])
  filter_upwards [Ioo_mem_nhdsLT hlow_lt] with g hg
  have hg_pos : 0 < g :=
    (half_pos (Real.sqrt_pos.mpr two_pos)).trans_le ((le_max_right _ _).trans hg.1.le)
  have hg_mem : g ∈ Ioo 0 (Real.sqrt 2) := ⟨hg_pos, hg.2⟩
  have hT : 2 * Real.pi / g < scaleInvPeriod ε := by
    rw [div_lt_iff₀ hg_pos, ← div_lt_iff₀' (scaleInvPeriod_pos hε)]
    exact (le_max_left _ _).trans_lt hg.1
  rw [← scaleInvPeriod_irFixedPointEnergy hg_mem] at hT
  have hlt : irFixedPointEnergy g < ε := by
    by_contra hle; push Not at hle
    exact not_le_of_gt hT (strictMonoOn_scaleInvPeriod.monotoneOn hε
      (irFixedPointEnergy_pos hg_mem) hle)
  rwa [Real.dist_eq, sub_zero, abs_of_pos (irFixedPointEnergy_pos hg_mem)]

/-- For every `g ∈ (0, √2)`, `scaleInvSymmetricPeriodicSol (irFixedPointEnergy g)` is a global
`C²` even solution of the `D = 2` scale-invariant equation with positive propagator and least
period `2 * π / g`. -/
theorem irFixedPoint_periodic_solution {g : ℝ} (hg : g ∈ Ioo 0 (Real.sqrt 2)) :
    let E := irFixedPointEnergy g
    let Γ := scaleInvSymmetricPeriodicSol E; let Γ' := scaleInvSymmetricPeriodicSolDeriv E
    0 < E ∧
      IsScaleInvEffectiveAction 2 Γ Γ' (fun φ ↦ -scaleInvPotentialDeriv1 (Γ φ)) univ ∧
      (∀ φ, Γ (-φ) = Γ φ) ∧ (∀ φ, 0 < (1 - (-scaleInvPotentialDeriv1 (Γ φ)))⁻¹) ∧
      Function.Periodic Γ (2 * Real.pi / g) ∧
      ∀ P > 0, Function.Periodic Γ P → 2 * Real.pi / g ≤ P := by
  intro E Γ Γ'
  have hE := irFixedPointEnergy_pos hg; have hper := scaleInvPeriod_irFixedPointEnergy hg
  refine ⟨hE, isScaleInvEffectiveAction_scaleInvSymmetricPeriodicSol hE,
    scaleInvSymmetricPeriodicSol_even hE,
    fun φ ↦ (scaleInvSymmetricPeriodicSol_propagator_pos hE φ).1, fun φ ↦ ?_, fun P hP hPP ↦ ?_⟩
  · change scaleInvSymmetricPeriodicSol E (φ + 2 * Real.pi / g) = scaleInvSymmetricPeriodicSol E φ
    rw [scaleInvSymmetricPeriodicSol_apply, scaleInvSymmetricPeriodicSol_apply, ← hper,
      show φ + scaleInvPeriod E + scaleInvPeriod E / 2 =
        φ + scaleInvPeriod E / 2 + scaleInvPeriod E by ring]
    exact scaleInvPeriodicSol_periodic hE (φ + scaleInvPeriod E / 2)
  · rw [← hper]; exact (scaleInvSymmetricPeriodicSol_least_period hE hP hPP).1

end Papers.arxiv_2610_12653
