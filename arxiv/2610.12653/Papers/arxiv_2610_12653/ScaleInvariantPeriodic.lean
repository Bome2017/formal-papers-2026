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

import PaperLib.Analysis.PlanarHamiltonian.SeparablePeriod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic Solutions of `D = 2` Scale-Invariant Tropical QFT and Period Monotonicity

Formalization of the periodic well family, Schaaf period monotonicity `T'(E) > 0`, period limits
`T(0⁺) = √2 * π` and `T(∞) = ∞`, and small-energy cosine asymptotics from Section 2.5 of Borinsky,
Radkovski, and Rajalingam Kannagi, "Tropical QFT and the sine-Gordon model" (`arXiv:2610.12653v1`),
under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2610_12653

private lemma mvt_diff_eq {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hfc : ContinuousOn f (Icc a b))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) :
    ∃ ξ ∈ Ioo a b, f b - f a = (b - a) * g ξ := by
  obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope f g hab hfc hfd
  exact ⟨ξ, hξ, by rw [mul_comm]; exact (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hsl.symm⟩

private lemma mvt_abs_le {f f' : ℝ → ℝ} {M x : ℝ} (hf0 : f 0 = 0)
    (hf : ∀ s, HasDerivAt f (f' s) s) (hb : ∀ s, |f' s| ≤ M) : f x ≤ M * |x| := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun s ↦ (hf s).continuousAt
  rcases eq_or_ne x 0 with rfl | hne
  · simp [hf0]
  · have ⟨ξ, hfx⟩ : ∃ ξ, f x = x * f' ξ := by
      rcases lt_or_gt_of_ne hne with h | h
      · obtain ⟨ξ, _, hξ⟩ := mvt_diff_eq h hfc.continuousOn fun s _ ↦ hf s
        exact ⟨ξ, by linarith⟩
      · obtain ⟨ξ, _, hξ⟩ := mvt_diff_eq h hfc.continuousOn fun s _ ↦ hf s
        exact ⟨ξ, by linarith⟩
    calc f x ≤ |x * f' ξ| := hfx ▸ le_abs_self _
      _ = |x| * |f' ξ| := abs_mul _ _
      _ ≤ M * |x| := by nlinarith [hb ξ, abs_nonneg x]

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

private lemma continuous_if_le {f g : ℝ → ℝ} {c : ℝ} (hfc : f c = g c)
    (hf : ContinuousOn f (Iic c)) (hg : ContinuousOn g (Ici c)) :
    Continuous (fun u ↦ if u ≤ c then f u else g u) := by
  let h : ℝ → ℝ := fun u ↦ if u ≤ c then f u else g u
  have hl : ContinuousOn h (Iic c) := hf.congr fun u (hu : u ≤ c) ↦ by simp [h, hu]
  have hr : ContinuousOn h (Ici c) := hg.congr fun u (hu : c ≤ u) ↦ by
    rcases eq_or_lt_of_le hu with rfl | hlt <;> simp [h, *]
  exact continuousOn_univ.mp
    (Iic_union_Ici (a := c) ▸ hl.union_of_isClosed hr isClosed_Iic isClosed_Ici)

private lemma avoid_half_lt {Γ : ℝ → ℝ} (hcont : Continuous Γ) (hne : ∀ φ, Γ φ ≠ 1 / 2)
    {φ₀ : ℝ} (h0 : Γ φ₀ < 1 / 2) (φ : ℝ) : Γ φ < 1 / 2 := by
  by_contra hge; push Not at hge
  have hgt : 1 / 2 < Γ φ := lt_of_le_of_ne hge (hne φ).symm
  rcases le_total φ₀ φ with h | h
  · obtain ⟨ξ, _, hξ⟩ := intermediate_value_Icc h hcont.continuousOn ⟨h0.le, hgt.le⟩
    exact hne ξ hξ
  · obtain ⟨ξ, _, hξ⟩ := intermediate_value_Icc' h hcont.continuousOn ⟨h0.le, hgt.le⟩
    exact hne ξ hξ

/-! ### Section 4: Periodic orbit family, Schaaf monotonicity, and period limits -/

private noncomputable def leftWellPotExt (c x : ℝ) : ℝ :=
  if x ≤ c then 2 * scaleInvPotential x
  else 2 * (scaleInvPotential c + scaleInvPotentialDeriv1 c * (x - c))

private noncomputable def leftWellForceExt (c x : ℝ) : ℝ :=
  if x ≤ c then -scaleInvPotentialDeriv1 x else -scaleInvPotentialDeriv1 c

private lemma leftWellPotExt_eq {c x : ℝ} (hx : x ≤ c) :
    leftWellPotExt c x = 2 * scaleInvPotential x := by simp [leftWellPotExt, hx]

private lemma leftWellForceExt_eq {c x : ℝ} (hx : x ≤ c) :
    leftWellForceExt c x = -scaleInvPotentialDeriv1 x := by simp [leftWellForceExt, hx]

private lemma leftWellExt_hasDerivAt {c : ℝ} (hc : c < 1 / 2) (x : ℝ) :
    HasDerivAt (leftWellPotExt c) (-2 * leftWellForceExt c x) x :=
  (hasDerivAt_if_le (c := c) (f := fun u ↦ 2 * scaleInvPotential u)
    (g := fun u ↦ 2 * (scaleInvPotential c + scaleInvPotentialDeriv1 c * (u - c)))
    (f' := fun u ↦ 2 * scaleInvPotentialDeriv1 u) (g' := fun _ ↦ 2 * scaleInvPotentialDeriv1 c)
    (by ring) (fun u hu ↦ (hasDerivAt_scaleInvPotential (by linarith)).const_mul 2)
    (fun u _ ↦ ((((hasDerivAt_id u).sub_const c).const_mul _).const_add _ |>.const_mul
      2).congr_deriv (by ring)) rfl x).congr_deriv (by rw [leftWellForceExt]; split_ifs <;> ring)

private lemma leftWellForceExt_continuous {c : ℝ} (hc : c < 1 / 2) :
    Continuous (leftWellForceExt c) :=
  continuous_if_le rfl (fun x (hx : x ≤ c) ↦
    (hasDerivAt_scaleInvPotentialDeriv1 (by linarith)).neg.continuousAt.continuousWithinAt)
    continuousOn_const

/-- Global periodic solution `Γ(φ)` of Newton's equation on `(-∞, 1 / 2)` at energy `E > 0`. -/
noncomputable def scaleInvPeriodicSol (E φ : ℝ) : ℝ :=
  ODE.asymmPeriodicSol (fun x ↦ 2 * scaleInvPotential x) (2 * E)
    (turningPointNeg E) (turningPointPos E) φ

/-- Function-level unfolding equality for `scaleInvPeriodicSol`. -/
theorem scaleInvPeriodicSol_def (E : ℝ) : scaleInvPeriodicSol E =
    ODE.asymmPeriodicSol (fun x ↦ 2 * scaleInvPotential x) (2 * E)
      (turningPointNeg E) (turningPointPos E) := by
  unfold scaleInvPeriodicSol; rfl

/-- Pointwise evaluation formula for `scaleInvPeriodicSol`. -/
@[simp, grind =] theorem scaleInvPeriodicSol_apply (E φ : ℝ) : scaleInvPeriodicSol E φ =
    ODE.asymmPeriodicSol (fun x ↦ 2 * scaleInvPotential x) (2 * E)
      (turningPointNeg E) (turningPointPos E) φ := by
  unfold scaleInvPeriodicSol; rfl

/-- Velocity `Γ'(φ)` of `scaleInvPeriodicSol E`. -/
noncomputable def scaleInvPeriodicSolDeriv (E φ : ℝ) : ℝ :=
  ODE.asymmPeriodicSolDeriv (fun x ↦ 2 * scaleInvPotential x) (2 * E)
    (turningPointNeg E) (turningPointPos E) φ

/-- Function-level unfolding equality for `scaleInvPeriodicSolDeriv`. -/
theorem scaleInvPeriodicSolDeriv_def (E : ℝ) : scaleInvPeriodicSolDeriv E =
    ODE.asymmPeriodicSolDeriv (fun x ↦ 2 * scaleInvPotential x) (2 * E)
      (turningPointNeg E) (turningPointPos E) := by
  unfold scaleInvPeriodicSolDeriv; rfl

/-- Pointwise evaluation formula for `scaleInvPeriodicSolDeriv`. -/
@[simp, grind =] theorem scaleInvPeriodicSolDeriv_apply (E φ : ℝ) :
    scaleInvPeriodicSolDeriv E φ = ODE.asymmPeriodicSolDeriv (fun x ↦ 2 * scaleInvPotential x)
      (2 * E) (turningPointNeg E) (turningPointPos E) φ := by
  unfold scaleInvPeriodicSolDeriv; rfl

/-- Period `T(E)` of the periodic `D = 2` scale-invariant solution at energy `E > 0`. -/
noncomputable def scaleInvPeriod (E : ℝ) : ℝ :=
  ODE.hamiltonianPeriod scaleInvPotential E (turningPointNeg E) (turningPointPos E)

/-- Function-level unfolding equality for `scaleInvPeriod`. -/
theorem scaleInvPeriod_def : scaleInvPeriod = fun E ↦
    ODE.hamiltonianPeriod scaleInvPotential E (turningPointNeg E) (turningPointPos E) := by
  unfold scaleInvPeriod; rfl

/-- Pointwise evaluation formula for `scaleInvPeriod`. -/
@[simp, grind =] theorem scaleInvPeriod_apply (E : ℝ) : scaleInvPeriod E =
    ODE.hamiltonianPeriod scaleInvPotential E (turningPointNeg E) (turningPointPos E) := by
  unfold scaleInvPeriod; rfl

private lemma periodic_well {E : ℝ} (hE : 0 < E) :
    let y := turningPointNeg E; let z := turningPointPos E; let c := (z + 1 / 2) / 2
    y < z ∧ z < c ∧ (∀ x, HasDerivAt (leftWellPotExt c) (-2 * leftWellForceExt c x) x) ∧
      (∀ x ∈ Ioo y z, leftWellPotExt c x < 2 * E) ∧
      (leftWellPotExt c y = 2 * E ∧ leftWellPotExt c z = 2 * E) ∧
      (0 < leftWellForceExt c y ∧ leftWellForceExt c z < 0 ∧ Continuous (leftWellForceExt c)) ∧
      (IntervalIntegrable (fun u ↦ (Real.sqrt (2 * E - leftWellPotExt c u))⁻¹) volume y z ∧
        0 < ODE.quadratureTime (leftWellPotExt c) (2 * E) y z) ∧
      (ODE.quadratureTime (leftWellPotExt c) (2 * E) y z = scaleInvPeriod E / 2 ∧
        scaleInvPeriodicSol E = ODE.asymmPeriodicSol (leftWellPotExt c) (2 * E) y z ∧
        scaleInvPeriodicSolDeriv E = ODE.asymmPeriodicSolDeriv (leftWellPotExt c) (2 * E) y z) :=
  by
  intro y z c
  have hy0 := turningPointNeg_lt_zero hE; have hz0 := turningPointPos_pos hE
  have hzh := turningPointPos_lt_half hE; have hyz : y < z := hy0.trans hz0
  have hzc : z < c := by dsimp [c]; linarith
  have hch : c < 1 / 2 := by dsimp [c]; linarith
  have hU := leftWellExt_hasDerivAt hch
  have hUcont := continuous_iff_continuousAt.mpr fun u ↦ (hU u).continuousAt
  have hlt : ∀ x ∈ Ioo y z, leftWellPotExt c x < 2 * E := fun x hx ↦ by
    rw [leftWellPotExt_eq (hx.2.le.trans hzc.le)]; linarith [scaleInvPotential_lt_of_mem_Ioo hE hx]
  have hy : leftWellPotExt c y = 2 * E := by
    rw [leftWellPotExt_eq (hyz.le.trans hzc.le), scaleInvPotential_turningPointNeg hE.le]
  have hz : leftWellPotExt c z = 2 * E := by
    rw [leftWellPotExt_eq hzc.le, scaleInvPotential_turningPointPos hE.le]
  have hQy : 0 < leftWellForceExt c y := by
    rw [leftWellForceExt_eq (hyz.le.trans hzc.le), neg_pos]; exact scaleInvPotentialDeriv1_neg hy0
  have hQz : leftWellForceExt c z < 0 := by
    rw [leftWellForceExt_eq hzc.le, neg_lt_zero]; exact scaleInvPotentialDeriv1_pos hz0 hzh
  have hint := ODE.intervalIntegrable_inv_sqrt_two_turning hyz hU hlt hy hz hQy hQz
  have hqt : ∀ a b, a ∈ Icc y z → b ∈ Icc y z →
      ODE.quadratureTime (leftWellPotExt c) (2 * E) a b =
        ODE.quadratureTime (fun x ↦ 2 * scaleInvPotential x) (2 * E) a b := fun a b ha hb ↦ by
    rw [ODE.quadratureTime_def, ODE.quadratureTime_def]; exact intervalIntegral.integral_congr
      fun u hu ↦ by rw [leftWellPotExt_eq ((uIcc_subset_Icc ha hb hu).2.trans hzc.le)]
  have hqt_z := hqt y z ⟨le_rfl, hyz.le⟩ ⟨hyz.le, le_rfl⟩
  have hqt_half : ODE.quadratureTime (fun x ↦ 2 * scaleInvPotential x) (2 * E) y z =
      scaleInvPeriod E / 2 := by
    rw [scaleInvPeriod_apply, ODE.hamiltonianPeriod_eq_two_mul_quadratureTime]; ring
  have hinv : ∀ τ, ODE.quadratureInv (leftWellPotExt c) (2 * E) y z τ =
      ODE.quadratureInv (fun x ↦ 2 * scaleInvPotential x) (2 * E) y z τ := fun τ ↦ by
    rw [ODE.quadratureInv_def, ODE.quadratureInv_def]; congr 1; ext x
    exact ⟨fun ⟨hx, hl⟩ ↦ ⟨hx, by rwa [← hqt y x ⟨le_rfl, hyz.le⟩ hx]⟩,
      fun ⟨hx, hl⟩ ↦ ⟨hx, by rwa [hqt y x ⟨le_rfl, hyz.le⟩ hx]⟩⟩
  refine ⟨hyz, hzc, hU, hlt, ⟨hy, hz⟩, ⟨hQy, hQz, leftWellForceExt_continuous hch⟩,
    ⟨hint, ODE.quadratureTime_pos hyz hUcont hint hlt⟩, hqt_z.trans hqt_half, funext fun φ ↦ ?_,
    funext fun φ ↦ ?_⟩
  · rw [scaleInvPeriodicSol_apply, ODE.asymmPeriodicSol_def, ODE.asymmPeriodicSol_def, hqt_z, hinv]
  · rw [scaleInvPeriodicSolDeriv_apply, ODE.asymmPeriodicSolDeriv_def,
      ODE.asymmPeriodicSolDeriv_def]; simp only [hqt_z, hinv]
    set T := ODE.quadratureTime (fun x ↦ 2 * scaleInvPotential x) (2 * E) y z
    have hTp : 0 < T := by linarith [ODE.quadratureTime_pos hyz hUcont hint hlt]
    have harg : T - |φ - 2 * T * (⌊φ / (2 * T)⌋ : ℝ) - T| ∈ Icc 0 T := by
      rw [show φ - 2 * T * (⌊φ / (2 * T)⌋ : ℝ) = 2 * T * Int.fract (φ / (2 * T)) by
        rw [Int.fract, mul_sub, mul_div_cancel₀ _ (by linarith)]]
      have h1 := Int.fract_nonneg (φ / (2 * T)); have h2 := Int.fract_lt_one (φ / (2 * T))
      exact ⟨by linarith [(abs_le.mpr ⟨by nlinarith, by nlinarith⟩ :
        |2 * T * Int.fract (φ / (2 * T)) - T| ≤ T)],
        by linarith [abs_nonneg (2 * T * Int.fract (φ / (2 * T)) - T)]⟩
    have hmem := ODE.quadratureInv_mem_Icc hyz.le hUcont hint hlt (hqt_z.symm ▸ harg)
    rw [hinv, hqt_z] at hmem; rw [leftWellPotExt_eq (hmem.2.trans hzc.le)]

/-- The periodic orbit remains inside `[γ⁻(E), γ⁺(E)]`. -/
theorem scaleInvPeriodicSol_mem_Icc {E : ℝ} (hE : 0 < E) (φ : ℝ) :
    scaleInvPeriodicSol E φ ∈ Icc (turningPointNeg E) (turningPointPos E) := by
  obtain ⟨hyz, _, hU, hlt, _, _, ⟨hint, _⟩, _, hsol, _⟩ := periodic_well hE
  exact hsol ▸ ODE.asymmPeriodicSol_mem_Icc hyz
    (continuous_iff_continuousAt.mpr fun u ↦ (hU u).continuousAt) hint hlt φ

/-- The periodic orbit strictly avoids `1 / 2`: `Γ(φ) < 1 / 2`. -/
theorem scaleInvPeriodicSol_lt_half {E : ℝ} (hE : 0 < E) (φ : ℝ) :
    scaleInvPeriodicSol E φ < 1 / 2 :=
  (scaleInvPeriodicSol_mem_Icc hE φ).2.trans_lt (turningPointPos_lt_half hE)

/-- At `φ = 0`, `scaleInvPeriodicSol E 0 = γ⁻(E)`. -/
theorem scaleInvPeriodicSol_zero {E : ℝ} (hE : 0 < E) :
    scaleInvPeriodicSol E 0 = turningPointNeg E := by
  obtain ⟨hyz, _, hU, hlt, _, _, ⟨hint, _⟩, _, hsol, _⟩ := periodic_well hE
  exact hsol ▸ ODE.asymmPeriodicSol_zero hyz
    (continuous_iff_continuousAt.mpr fun u ↦ (hU u).continuousAt) hint hlt

/-- At `φ = T(E) / 2`, `scaleInvPeriodicSol E (T(E) / 2) = γ⁺(E)`. -/
theorem scaleInvPeriodicSol_half_period {E : ℝ} (hE : 0 < E) :
    scaleInvPeriodicSol E (scaleInvPeriod E / 2) = turningPointPos E := by
  obtain ⟨hyz, _, hU, hlt, _, _, ⟨hint, _⟩, hqt, hsol, _⟩ := periodic_well hE
  rw [hsol, ← hqt]; exact ODE.asymmPeriodicSol_half hyz
    (continuous_iff_continuousAt.mpr fun u ↦ (hU u).continuousAt) hint hlt

/-- `scaleInvPeriodicSol E` solves Newton's equation globally on `ℝ`. -/
theorem scaleInvPeriodicSol_hasDerivAt {E : ℝ} (hE : 0 < E) (φ : ℝ) :
    HasDerivAt (scaleInvPeriodicSol E) (scaleInvPeriodicSolDeriv E φ) φ ∧
      HasDerivAt (scaleInvPeriodicSolDeriv E)
        (-scaleInvPotentialDeriv1 (scaleInvPeriodicSol E φ)) φ := by
  obtain ⟨hyz, hzc, hU, hlt, ⟨hy, hz⟩, ⟨hQy, hQz, hQ⟩, _, _, hsol, hdsol⟩ := periodic_well hE
  have hmem := scaleInvPeriodicSol_mem_Icc hE φ; rw [hsol] at hmem; rw [hsol, hdsol]
  obtain ⟨hd1, hd2⟩ := ODE.asymmPeriodicSol_hasDerivAt hyz hU hlt hy hz hQy hQz hQ φ
  exact ⟨hd1, by rwa [leftWellForceExt_eq (hmem.2.trans hzc.le)] at hd2⟩

/-- `scaleInvPeriodicSol E` solves `IsScaleInvEffectiveAction 2` globally on `ℝ`. -/
theorem isScaleInvEffectiveAction_scaleInvPeriodicSol {E : ℝ} (hE : 0 < E) :
    IsScaleInvEffectiveAction 2 (scaleInvPeriodicSol E) (scaleInvPeriodicSolDeriv E)
      (fun φ ↦ -scaleInvPotentialDeriv1 (scaleInvPeriodicSol E φ)) univ :=
  isScaleInvEffectiveAction_two_iff.mpr fun φ _ ↦
    ⟨(scaleInvPeriodicSol_hasDerivAt hE φ).1, (scaleInvPeriodicSol_hasDerivAt hE φ).2, rfl,
      (scaleInvPeriodicSol_lt_half hE φ).ne⟩

/-- Propagator positivity `(1 - Γ''(φ))⁻¹ > 0` for the periodic family. -/
theorem scaleInvPeriodicSol_propagator_pos {E : ℝ} (hE : 0 < E) (φ : ℝ) :
    0 < (1 - (-scaleInvPotentialDeriv1 (scaleInvPeriodicSol E φ)))⁻¹ ∧
      0 < 1 - (-scaleInvPotentialDeriv1 (scaleInvPeriodicSol E φ)) := by
  obtain ⟨h1, h2, _⟩ := scaleInv_propagator_eq (Γ := scaleInvPeriodicSol E)
    (Γ'' := fun t ↦ -scaleInvPotentialDeriv1 (scaleInvPeriodicSol E t))
    (scaleInvPeriodicSol_lt_half hE φ).ne rfl
  rw [h2, h1]; exact ⟨by linarith [scaleInvPeriodicSol_lt_half hE φ],
    inv_pos.mpr (by linarith [scaleInvPeriodicSol_lt_half hE φ])⟩

/-- Energy identity along `scaleInvPeriodicSol E`. -/
theorem scaleInvPeriodicSol_energy {E : ℝ} (hE : 0 < E) (φ : ℝ) :
    (1 / 2 : ℝ) * (scaleInvPeriodicSolDeriv E φ) ^ 2 +
      scaleInvPotential (scaleInvPeriodicSol E φ) = E := by
  have hconst := scaleInvEnergy_const convex_univ (fun t _ ↦
    ⟨(scaleInvPeriodicSol_hasDerivAt hE t).1, (scaleInvPeriodicSol_hasDerivAt hE t).2,
      (scaleInvPeriodicSol_lt_half hE t).ne⟩) (mem_univ 0) (mem_univ φ)
  obtain ⟨hyz, _, hU, hlt, ⟨hy, hz⟩, _, ⟨hint, _⟩, _, _, hdsol⟩ := periodic_well hE
  have hd0 : scaleInvPeriodicSolDeriv E 0 = 0 := hdsol ▸ ODE.asymmPeriodicSolDeriv_zero hyz
    (continuous_iff_continuousAt.mpr fun u ↦ (hU u).continuousAt) hint hlt hy hz
  rw [hconst, scaleInvPeriodicSol_zero hE, hd0, scaleInvPotential_turningPointNeg hE.le]; ring

/-- Positivity of `T(E)` for `E > 0`. -/
theorem scaleInvPeriod_pos {E : ℝ} (hE : 0 < E) : 0 < scaleInvPeriod E := by
  obtain ⟨_, _, _, _, _, _, ⟨_, hT⟩, hqt, _, _⟩ := periodic_well hE; linarith

/-- Periodicity of `scaleInvPeriodicSol E` with period `T(E)`. -/
theorem scaleInvPeriodicSol_periodic {E : ℝ} (hE : 0 < E) :
    Function.Periodic (scaleInvPeriodicSol E) (scaleInvPeriod E) := by
  obtain ⟨_, _, _, _, _, _, ⟨_, hT⟩, hqt, hsol, _⟩ := periodic_well hE
  have hper := ODE.asymmPeriodicSol_periodic hT; rw [hqt, ← hsol] at hper
  simpa [show 2 * (scaleInvPeriod E / 2) = scaleInvPeriod E by ring] using hper

/-- Minimality of the fundamental period `T(E)`. -/
theorem scaleInvPeriodicSol_least_period {E P : ℝ} (hE : 0 < E) (hP : 0 < P)
    (hper : Function.Periodic (scaleInvPeriodicSol E) P) :
    scaleInvPeriod E ≤ P ∧ ∃ n : ℕ, 0 < n ∧ P = (n : ℝ) * scaleInvPeriod E := by
  obtain ⟨hyz, _, hU, hlt, _, _, ⟨hint, _⟩, hqt, hsol, _⟩ := periodic_well hE
  have hleast := ODE.asymmPeriodicSol_least_period hyz
    (continuous_iff_continuousAt.mpr fun u ↦ (hU u).continuousAt) hint hlt hP (hsol ▸ hper)
  rwa [hqt, show 2 * (scaleInvPeriod E / 2) = scaleInvPeriod E by ring] at hleast

/-- Quadrature integral formula `T(E) = √2 * ∫_{γ⁻}^{γ⁺} (E + x + (1/2) log|1 - 2x|)⁻¹/² dx`. -/
theorem scaleInvPeriod_eq_sqrt_two_mul_integral (E : ℝ) :
    scaleInvPeriod E = Real.sqrt 2 * ∫ x in (turningPointNeg E)..(turningPointPos E),
      (Real.sqrt (E + x + (1 / 2 : ℝ) * Real.log |1 - 2 * x|))⁻¹ := by
  rw [scaleInvPeriod_apply, ODE.hamiltonianPeriod_apply]
  have hcongr : ∫ x in (turningPointNeg E)..(turningPointPos E),
      (Real.sqrt (2 * (E - scaleInvPotential x)))⁻¹ =
      (Real.sqrt 2)⁻¹ * ∫ x in (turningPointNeg E)..(turningPointPos E),
        (Real.sqrt (E + x + (1 / 2 : ℝ) * Real.log |1 - 2 * x|))⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [scaleInvPotential_apply,
      show E - (-x - 1 / 2 * Real.log |1 - 2 * x|) = E + x + 1 / 2 * Real.log |1 - 2 * x| by ring,
      Real.sqrt_mul two_pos.le, mul_inv_rev, mul_comm]
  rw [hcongr, ← mul_assoc, show 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 by
    have hsq := Real.mul_self_sqrt two_pos.le
    field_simp [(Real.sqrt_pos.mpr two_pos).ne']; linarith]

/-- Shift uniqueness of periodic solutions on `(-∞, 1 / 2)` at energy `E > 0`. -/
theorem scaleInvPeriodicSol_unique_shift {Γ Γ' : ℝ → ℝ} {E φ₀ : ℝ} (hE : 0 < E)
    (hode : ∀ φ, HasDerivAt Γ (Γ' φ) φ ∧ HasDerivAt Γ' (-scaleInvPotentialDeriv1 (Γ φ)) φ ∧
      Γ φ ≠ 1 / 2)
    (hE₀ : (1 / 2 : ℝ) * (Γ' φ₀) ^ 2 + scaleInvPotential (Γ φ₀) = E) (hlt₀ : Γ φ₀ < 1 / 2) :
    (∀ φ, Γ φ ∈ Icc (turningPointNeg E) (turningPointPos E)) ∧
      ∃ s : ℝ, ∀ φ, Γ φ = scaleInvPeriodicSol E (φ - s) := by
  have hlt_all := avoid_half_lt (continuous_iff_continuousAt.mpr fun φ ↦ (hode φ).1.continuousAt)
    (fun φ ↦ (hode φ).2.2) hlt₀
  have hmem_all : ∀ φ, Γ φ ∈ Icc (turningPointNeg E) (turningPointPos E) := fun φ ↦
    (scaleInvPotential_le_iff_mem_Icc hE (hlt_all φ)).mp (by
      have hcon := scaleInvEnergy_const convex_univ (fun t _ ↦ hode t) (mem_univ φ₀) (mem_univ φ)
      nlinarith [hcon, hE₀, sq_nonneg (Γ' φ)])
  obtain ⟨hyz, hzc, hU, hlt, ⟨hy, hz⟩, ⟨hQy, hQz, _⟩, _, _, hsol, _⟩ := periodic_well hE
  obtain ⟨_, s, hs⟩ := ODE.asymmPeriodicSol_unique_shift hyz hU hlt hy hz hQy hQz
    (fun φ ↦ (hode φ).1) (fun φ ↦ by
      rw [leftWellForceExt_eq ((hmem_all φ).2.trans hzc.le)]; exact (hode φ).2.1) (t₀ := φ₀)
    (by rw [leftWellPotExt_eq ((hmem_all φ₀).2.trans hzc.le)]; linarith [hE₀]) (hmem_all φ₀)
  exact ⟨hmem_all, s, fun φ ↦ by rw [hs φ, hsol]⟩

/-- Exact formula and positivity of Schaaf's fourth-order quantity `32 / (1 - 2 * x) ^ 6 > 0`. -/
theorem schaafQuantity_scaleInvPotential {x : ℝ} (hx : x ≠ 1 / 2) :
    ODE.schaafQuantity scaleInvPotentialDeriv2 scaleInvPotentialDeriv3
      scaleInvPotentialDeriv4 x = 32 / (1 - 2 * x) ^ 6 ∧
      0 < ODE.schaafQuantity scaleInvPotentialDeriv2 scaleInvPotentialDeriv3
        scaleInvPotentialDeriv4 x := by
  have hne : 1 - 2 * x ≠ 0 := fun h ↦ hx (by linarith)
  have heq : ODE.schaafQuantity scaleInvPotentialDeriv2 scaleInvPotentialDeriv3
      scaleInvPotentialDeriv4 x = 32 / (1 - 2 * x) ^ 6 := by
    rw [ODE.schaafQuantity_apply, scaleInvPotentialDeriv2_apply,
      scaleInvPotentialDeriv3_apply, scaleInvPotentialDeriv4_apply]; field_simp [hne]; ring
  exact ⟨heq, heq ▸ div_pos (by norm_num) ((pow_pos (sq_pos_of_ne_zero hne) 3).trans_eq (by ring))⟩

/-- `IsHamiltonianWell` instance for `scaleInvPotential` on any bounded subwell `(v_lo, v_hi)`. -/
theorem isHamiltonianWell_scaleInvPotential {v_lo v_hi E_max : ℝ}
    (hlo : v_lo < 0) (hhi : 0 < v_hi) (hhi_half : v_hi < 1 / 2) (hE_max : 0 < E_max)
    (hcap_lo : E_max ≤ scaleInvPotential v_lo) (hcap_hi : E_max ≤ scaleInvPotential v_hi) :
    ODE.IsHamiltonianWell scaleInvPotential scaleInvPotentialDeriv1
      scaleInvPotentialDeriv2 scaleInvPotentialDeriv3 v_lo v_hi 0 E_max :=
  ODE.isHamiltonianWell_of_deriv2_pos hlo hhi hE_max scaleInvPotential_zero
    scaleInvPotentialDeriv1_zero
    (fun _ hv ↦ hasDerivAt_scaleInvPotential (hv.2.trans hhi_half).ne)
    (fun _ hv ↦ hasDerivAt_scaleInvPotentialDeriv1 (hv.2.trans hhi_half).ne)
    (fun _ hv ↦ hasDerivAt_scaleInvPotentialDeriv2 (hv.2.trans hhi_half).ne)
    (fun _ hv ↦ (hasDerivAt_scaleInvPotentialDeriv3
      (hv.2.trans hhi_half).ne).continuousAt.continuousWithinAt)
    (fun _ hv ↦ scaleInvPotentialDeriv2_pos (hv.2.trans hhi_half).ne)
    (fun _ hE ↦ intermediate_value_Ioo' hlo.le (continuousOn_scaleInvPotential_Iio.mono
        fun _ (hv : _ ∈ Icc v_lo 0) ↦ hv.2.trans_lt (by norm_num))
      (by rw [scaleInvPotential_zero]; exact ⟨hE.1, hE.2.trans_le hcap_lo⟩))
    (fun _ hE ↦ intermediate_value_Ioo hhi.le (continuousOn_scaleInvPotential_Iio.mono
        fun _ (hv : _ ∈ Icc 0 v_hi) ↦ hv.2.trans_lt hhi_half)
      (by rw [scaleInvPotential_zero]; exact ⟨hE.1, hE.2.trans_le hcap_hi⟩))

private lemma scaleInvWell {E_cap : ℝ} (hE : 0 < E_cap) :
    ODE.IsHamiltonianWell scaleInvPotential scaleInvPotentialDeriv1
      scaleInvPotentialDeriv2 scaleInvPotentialDeriv3
      (turningPointNeg E_cap) (turningPointPos E_cap) 0 E_cap :=
  isHamiltonianWell_scaleInvPotential (turningPointNeg_lt_zero hE) (turningPointPos_pos hE)
    (turningPointPos_lt_half hE) hE (scaleInvPotential_turningPointNeg hE.le).ge
    (scaleInvPotential_turningPointPos hE.le).ge

private lemma scaleInvPeriod_eq_chiconePeriod_cap {E_cap E : ℝ} (hE_cap : 0 < E_cap)
    (hE : E ∈ Ioo 0 E_cap) :
    ODE.hamiltonianPeriod scaleInvPotential E
      (ODE.chiconeInv scaleInvPotential (turningPointNeg E_cap) (turningPointPos E_cap) 0
        (-Real.sqrt E))
      (ODE.chiconeInv scaleInvPotential (turningPointNeg E_cap) (turningPointPos E_cap) 0
        (Real.sqrt E)) = scaleInvPeriod E := by
  have hw := scaleInvWell hE_cap; have hsq_lt := Real.sqrt_lt_sqrt hE.1.le hE.2
  have hsq_pos := Real.sqrt_pos.mpr hE.1
  have hy_eq : ODE.chiconeInv scaleInvPotential (turningPointNeg E_cap) (turningPointPos E_cap) 0
      (-Real.sqrt E) = turningPointNeg E :=
    ODE.chiconeInv_eq_of_coord_eq hw ⟨by linarith, by linarith⟩
      ⟨turningPointNeg_strictAntiOn hE.1.le hE_cap.le hE.2,
        (turningPointNeg_lt_zero hE.1).trans (turningPointPos_pos hE_cap)⟩ (by
      rw [ODE.chiconeCoord_apply]; split_ifs
      · rw [scaleInvPotential_turningPointNeg hE.1.le]
      · linarith [turningPointNeg_lt_zero hE.1])
  have hz_eq : ODE.chiconeInv scaleInvPotential (turningPointNeg E_cap) (turningPointPos E_cap) 0
      (Real.sqrt E) = turningPointPos E :=
    ODE.chiconeInv_eq_of_coord_eq hw ⟨by linarith, hsq_lt⟩
      ⟨(turningPointNeg_lt_zero hE_cap).trans (turningPointPos_pos hE.1),
        turningPointPos_strictMonoOn hE.1.le hE_cap.le hE.2⟩ (by
      rw [ODE.chiconeCoord_apply]; split_ifs
      · linarith [turningPointPos_pos hE.1]
      · rw [scaleInvPotential_turningPointPos hE.1.le])
  rw [hy_eq, hz_eq, scaleInvPeriod_apply]

/-- Differentiability and positive derivative `T'(E) > 0` via Schaaf's theorem for `E > 0`. -/
theorem hasDerivAt_scaleInvPeriod_pos {E : ℝ} (hE : 0 < E) :
    HasDerivAt scaleInvPeriod (ODE.chiconePeriodDeriv scaleInvPotential scaleInvPotentialDeriv1
        scaleInvPotentialDeriv2 scaleInvPotentialDeriv3
        (turningPointNeg (E + 1)) (turningPointPos (E + 1)) 0 E) E ∧
      0 < ODE.chiconePeriodDeriv scaleInvPotential scaleInvPotentialDeriv1
        scaleInvPotentialDeriv2 scaleInvPotentialDeriv3
        (turningPointNeg (E + 1)) (turningPointPos (E + 1)) 0 E := by
  have hE1 : 0 < E + 1 := by linarith
  obtain ⟨hd, hp⟩ := ODE.schaaf_hasDerivAt_pos (scaleInvWell hE1)
    (fun _ hv ↦ hasDerivAt_scaleInvPotentialDeriv3 (hv.2.trans (turningPointPos_lt_half hE1)).ne)
    (fun _ hv ↦ scaleInvPotentialDeriv2_pos (hv.2.trans (turningPointPos_lt_half hE1)).ne)
    (fun _ hv ↦ (schaafQuantity_scaleInvPotential
      (hv.2.trans (turningPointPos_lt_half hE1)).ne).2) ⟨hE, by linarith⟩
  refine ⟨hd.congr_of_eventuallyEq ?_, hp⟩
  filter_upwards [Ioo_mem_nhds hE (by linarith : E < E + 1)] with E' hE'
  exact (scaleInvPeriod_eq_chiconePeriod_cap hE1 hE').symm

/-- Strict monotonicity of the period `T(E)` on `(0, ∞)`. -/
theorem strictMonoOn_scaleInvPeriod : StrictMonoOn scaleInvPeriod (Ioi 0) := by
  intro E₁ hE₁ E₂ hE₂ hlt; have hEcap : 0 < E₂ + 1 := by linarith [mem_Ioi.mp hE₁]
  have hmono := ODE.schaaf_strictMonoOn (scaleInvWell hEcap)
    (fun _ hv ↦ hasDerivAt_scaleInvPotentialDeriv3
      (hv.2.trans (turningPointPos_lt_half hEcap)).ne)
    (fun _ hv ↦ scaleInvPotentialDeriv2_pos (hv.2.trans (turningPointPos_lt_half hEcap)).ne)
    (fun _ hv ↦ (schaafQuantity_scaleInvPotential
      (hv.2.trans (turningPointPos_lt_half hEcap)).ne).2)
  rw [← scaleInvPeriod_eq_chiconePeriod_cap hEcap ⟨hE₁, by linarith⟩,
    ← scaleInvPeriod_eq_chiconePeriod_cap hEcap ⟨hE₂, by linarith⟩]
  exact hmono ⟨hE₁, by linarith⟩ ⟨hE₂, by linarith⟩ hlt

/-- Continuity of `T(E)` on `(0, ∞)`. -/
theorem continuousOn_scaleInvPeriod : ContinuousOn scaleInvPeriod (Ioi 0) :=
  fun _ hE ↦ (hasDerivAt_scaleInvPeriod_pos hE).1.continuousAt.continuousWithinAt

/-- Minimal period limit `T(0⁺) = √2 * π`. -/
theorem tendsto_scaleInvPeriod_zero :
    Tendsto scaleInvPeriod (𝓝[>] 0) (𝓝 (Real.sqrt 2 * Real.pi)) := by
  have hlim := ODE.tendsto_hamiltonianPeriod_zero (scaleInvWell zero_lt_one)
  rw [scaleInvPotentialDeriv2_zero, show 2 * Real.pi / Real.sqrt 2 = Real.sqrt 2 * Real.pi by
    have hsq := Real.mul_self_sqrt two_pos.le
    field_simp [(Real.sqrt_pos.mpr two_pos).ne']; linarith] at hlim
  exact hlim.congr' (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with E hE
    exact scaleInvPeriod_eq_chiconePeriod_cap zero_lt_one hE)

/-- Unbounded growth `T(E) → ∞` as `E → ∞`. -/
theorem tendsto_scaleInvPeriod_atTop : Tendsto scaleInvPeriod atTop atTop := by
  refine tendsto_atTop_mono' _ ?_
    (Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const two_pos))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with E (hE : 0 < E)
  have hV_half : scaleInvPotential (-E / 2) < E := by
    rw [scaleInvPotential_apply, show 1 - 2 * (-E / 2) = 1 + E by ring,
      abs_of_pos (by linarith : 0 < 1 + E)]
    linarith [Real.log_pos (by linarith : 1 < 1 + E)]
  have hγ_lt : turningPointNeg E < -E / 2 := by
    by_contra hle; push Not at hle; linarith [scaleInvPotential_turningPointNeg hE.le,
      scaleInvPotential_strictAntiOn_Iic_zero.antitoneOn (mem_Iic.mpr (by linarith))
        (mem_Iic.mpr (turningPointNeg_lt_zero hE).le) hle]
  have hz_pos := turningPointPos_pos hE
  obtain ⟨hyz, hzc, _, _, _, _, ⟨hint_ext, _⟩, _, _, _⟩ := periodic_well hE
  let f : ℝ → ℝ := fun u ↦ (Real.sqrt (2 * (E - scaleInvPotential u)))⁻¹
  have hint_all : IntervalIntegrable f volume (turningPointNeg E) (turningPointPos E) :=
    hint_ext.congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      rw [uIoc_of_le hyz.le] at hu; rw [leftWellPotExt_eq (hu.2.trans hzc.le)]
      simp only [f]; ring_nf)
  have hsub (a b : ℝ) (ha : a ∈ Icc (turningPointNeg E) (turningPointPos E))
      (hb : b ∈ Icc (turningPointNeg E) (turningPointPos E)) : IntervalIntegrable f volume a b :=
    hint_all.mono_set (by rw [uIcc_of_le hyz.le]; exact uIcc_subset_Icc ha hb)
  have hint_mid := hsub (-E / 2) 0 ⟨hγ_lt.le, by linarith⟩ ⟨by linarith, hz_pos.le⟩
  have hI_mid : (E / 2) * (Real.sqrt (2 * E))⁻¹ ≤ ∫ u in (-E / 2)..(0 : ℝ), f u := by
    rw [show (E / 2) * (Real.sqrt (2 * E))⁻¹ = ∫ _ in (-E / 2)..(0 : ℝ), (Real.sqrt (2 * E))⁻¹ by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint_mid
      fun u hu ↦ ?_
    have hltV := scaleInvPotential_lt_of_mem_Ioo hE ⟨hγ_lt.trans_le hu.1, hu.2.trans_lt hz_pos⟩
    exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith))
      (Real.sqrt_le_sqrt (by linarith [scaleInvPotential_nonneg (hu.2.trans_lt (by norm_num))]))
  have hsplit : ∫ u in (turningPointNeg E)..(turningPointPos E), f u =
      (∫ u in (turningPointNeg E)..(-E / 2), f u) + (∫ u in (-E / 2)..(0 : ℝ), f u) +
        (∫ u in (0 : ℝ)..(turningPointPos E), f u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hsub _ _ ⟨le_rfl, hyz.le⟩ ⟨hγ_lt.le, by linarith⟩).trans hint_mid)
        (hsub 0 _ ⟨(turningPointNeg_lt_zero hE).le, hz_pos.le⟩ ⟨hyz.le, le_rfl⟩),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hsub _ _ ⟨le_rfl, hyz.le⟩ ⟨hγ_lt.le, by linarith⟩) hint_mid]
  have hlow : Real.sqrt (E / 2) = 2 * ((E / 2) * (Real.sqrt (2 * E))⁻¹) := by
    rw [Real.sqrt_mul two_pos.le E, Real.sqrt_div hE.le 2]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hE).ne']
    nlinarith [Real.sq_sqrt two_pos.le, Real.sq_sqrt hE.le]
  rw [scaleInvPeriod_apply, ODE.hamiltonianPeriod_apply]
  change Real.sqrt (E / 2) ≤ 2 * ∫ u in (turningPointNeg E)..(turningPointPos E), f u
  linarith [intervalIntegral.integral_nonneg (μ := volume) (f := f) hγ_lt.le
    fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _),
    intervalIntegral.integral_nonneg (μ := volume) (f := f) hz_pos.le
    fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)]

/-! ### Section 5: Even-centered periodic orbit and small-energy cosine asymptotics -/

/-- Even-symmetric centered periodic solution `Γ_E(φ) = scaleInvPeriodicSol E (φ + T(E) / 2)`. -/
noncomputable def scaleInvSymmetricPeriodicSol (E φ : ℝ) : ℝ :=
  scaleInvPeriodicSol E (φ + scaleInvPeriod E / 2)

/-- Function-level unfolding equality for `scaleInvSymmetricPeriodicSol`. -/
theorem scaleInvSymmetricPeriodicSol_def (E : ℝ) : scaleInvSymmetricPeriodicSol E =
    fun φ ↦ scaleInvPeriodicSol E (φ + scaleInvPeriod E / 2) := by
  unfold scaleInvSymmetricPeriodicSol; rfl

/-- Pointwise evaluation formula for `scaleInvSymmetricPeriodicSol`. -/
@[simp, grind =] theorem scaleInvSymmetricPeriodicSol_apply (E φ : ℝ) :
    scaleInvSymmetricPeriodicSol E φ = scaleInvPeriodicSol E (φ + scaleInvPeriod E / 2) := by
  unfold scaleInvSymmetricPeriodicSol; rfl

/-- Velocity `Γ_E'(φ)` of `scaleInvSymmetricPeriodicSol E`. -/
noncomputable def scaleInvSymmetricPeriodicSolDeriv (E φ : ℝ) : ℝ :=
  scaleInvPeriodicSolDeriv E (φ + scaleInvPeriod E / 2)

/-- Function-level unfolding equality for `scaleInvSymmetricPeriodicSolDeriv`. -/
theorem scaleInvSymmetricPeriodicSolDeriv_def (E : ℝ) : scaleInvSymmetricPeriodicSolDeriv E =
    fun φ ↦ scaleInvPeriodicSolDeriv E (φ + scaleInvPeriod E / 2) := by
  unfold scaleInvSymmetricPeriodicSolDeriv; rfl

/-- Pointwise evaluation formula for `scaleInvSymmetricPeriodicSolDeriv`. -/
@[simp, grind =] theorem scaleInvSymmetricPeriodicSolDeriv_apply (E φ : ℝ) :
    scaleInvSymmetricPeriodicSolDeriv E φ =
      scaleInvPeriodicSolDeriv E (φ + scaleInvPeriod E / 2) := by
  unfold scaleInvSymmetricPeriodicSolDeriv; rfl

/-- At `φ = 0`, `scaleInvSymmetricPeriodicSol E 0 = γ⁺(E)`. -/
theorem scaleInvSymmetricPeriodicSol_zero {E : ℝ} (hE : 0 < E) :
    scaleInvSymmetricPeriodicSol E 0 = turningPointPos E := by
  rw [scaleInvSymmetricPeriodicSol_apply, zero_add, scaleInvPeriodicSol_half_period hE]

/-- `scaleInvSymmetricPeriodicSol E` solves Newton's equation globally on `ℝ`. -/
theorem scaleInvSymmetricPeriodicSol_hasDerivAt {E : ℝ} (hE : 0 < E) (φ : ℝ) :
    HasDerivAt (scaleInvSymmetricPeriodicSol E) (scaleInvSymmetricPeriodicSolDeriv E φ) φ ∧
      HasDerivAt (scaleInvSymmetricPeriodicSolDeriv E)
        (-scaleInvPotentialDeriv1 (scaleInvSymmetricPeriodicSol E φ)) φ := by
  obtain ⟨hd1, hd2⟩ := scaleInvPeriodicSol_hasDerivAt hE (φ + scaleInvPeriod E / 2)
  exact ⟨(hd1.comp φ ((hasDerivAt_id φ).add_const (scaleInvPeriod E / 2))).congr_deriv (by simp),
    (hd2.comp φ ((hasDerivAt_id φ).add_const (scaleInvPeriod E / 2))).congr_deriv (by simp)⟩

/-- Velocity vanishes at the symmetry center `φ = 0`. -/
theorem scaleInvSymmetricPeriodicSolDeriv_zero {E : ℝ} (hE : 0 < E) :
    scaleInvSymmetricPeriodicSolDeriv E 0 = 0 := by
  have hen := scaleInvPeriodicSol_energy hE (scaleInvPeriod E / 2)
  rw [scaleInvPeriodicSol_half_period hE, scaleInvPotential_turningPointPos hE.le] at hen
  rw [scaleInvSymmetricPeriodicSolDeriv_apply, zero_add]; exact sq_eq_zero_iff.mp (by linarith)

/-- `ℤ / 2ℤ` parity symmetry `Γ_E(-φ) = Γ_E(φ)`. -/
theorem scaleInvSymmetricPeriodicSol_even {E : ℝ} (hE : 0 < E) (φ : ℝ) :
    scaleInvSymmetricPeriodicSol E (-φ) = scaleInvSymmetricPeriodicSol E φ := by
  obtain ⟨_, _, _, _, _, _, ⟨_, hT⟩, hqt, hsol, _⟩ := periodic_well hE
  rw [scaleInvSymmetricPeriodicSol_apply, scaleInvSymmetricPeriodicSol_apply, hsol,
    ← ODE.asymmPeriodicSol_neg hT, show -(-φ + scaleInvPeriod E / 2) =
      φ - scaleInvPeriod E / 2 by ring]
  have hper := ODE.asymmPeriodicSol_periodic hT (φ - scaleInvPeriod E / 2)
  rw [hqt, show φ - scaleInvPeriod E / 2 + 2 * (scaleInvPeriod E / 2) =
    φ + scaleInvPeriod E / 2 by ring] at hper
  exact hper.symm

/-- `scaleInvSymmetricPeriodicSol E` solves `IsScaleInvEffectiveAction 2` globally on `ℝ`. -/
theorem isScaleInvEffectiveAction_scaleInvSymmetricPeriodicSol {E : ℝ} (hE : 0 < E) :
    IsScaleInvEffectiveAction 2 (scaleInvSymmetricPeriodicSol E)
      (scaleInvSymmetricPeriodicSolDeriv E)
      (fun φ ↦ -scaleInvPotentialDeriv1 (scaleInvSymmetricPeriodicSol E φ)) univ :=
  isScaleInvEffectiveAction_two_iff.mpr fun φ _ ↦
    ⟨(scaleInvSymmetricPeriodicSol_hasDerivAt hE φ).1,
      (scaleInvSymmetricPeriodicSol_hasDerivAt hE φ).2, rfl, (scaleInvPeriodicSol_lt_half hE _).ne⟩

/-- Propagator positivity `(1 - Γ_E''(φ))⁻¹ > 0` for the even-symmetric periodic solution. -/
theorem scaleInvSymmetricPeriodicSol_propagator_pos {E : ℝ} (hE : 0 < E) (φ : ℝ) :
    0 < (1 - (-scaleInvPotentialDeriv1 (scaleInvSymmetricPeriodicSol E φ)))⁻¹ ∧
      0 < 1 - (-scaleInvPotentialDeriv1 (scaleInvSymmetricPeriodicSol E φ)) :=
  scaleInvPeriodicSol_propagator_pos hE (φ + scaleInvPeriod E / 2)

/-- Minimality of the fundamental period `T(E)` for `scaleInvSymmetricPeriodicSol E`. -/
theorem scaleInvSymmetricPeriodicSol_least_period {E P : ℝ} (hE : 0 < E) (hP : 0 < P)
    (hper : Function.Periodic (scaleInvSymmetricPeriodicSol E) P) :
    scaleInvPeriod E ≤ P ∧ ∃ n : ℕ, 0 < n ∧ P = (n : ℝ) * scaleInvPeriod E :=
  scaleInvPeriodicSol_least_period hE hP fun t ↦ by
    have h := hper (t - scaleInvPeriod E / 2)
    rw [scaleInvSymmetricPeriodicSol_apply, scaleInvSymmetricPeriodicSol_apply,
      show t - scaleInvPeriod E / 2 + P + scaleInvPeriod E / 2 = t + P by ring,
      sub_add_cancel] at h; exact h

private lemma small_energy_turning_bounds {E : ℝ} (hE₀ : 0 < E) (hE₁ : E ≤ 1 / 16) :
    turningPointPos E < 1 / 4 ∧ turningPointPos E ≤ Real.sqrt E ∧
      |turningPointPos E - Real.sqrt E| ≤ 8 * E ∧ -turningPointNeg E ≤ 2 * Real.sqrt E := by
  have hz_pos := turningPointPos_pos hE₀; have hz_half := turningPointPos_lt_half hE₀
  have hy_neg := turningPointNeg_lt_zero hE₀
  have hVq : 1 / 16 < scaleInvPotential (1 / 4) := by
    rw [scaleInvPotential_apply, show (1 - 2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num,
      abs_of_pos (by norm_num), Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
    linarith [Real.log_two_gt_d9]
  have hVm : 1 / 16 < scaleInvPotential (-1 / 2) := by
    rw [scaleInvPotential_apply, show 1 - 2 * (-1 / 2 : ℝ) = 2 by norm_num, abs_of_pos two_pos]
    linarith [Real.log_two_lt_d9]
  have hz_lt : turningPointPos E < 1 / 4 := by
    by_contra hle; push Not at hle; linarith [scaleInvPotential_turningPointPos hE₀.le,
      scaleInvPotential_strictMonoOn_Ico_zero.monotoneOn
        ⟨by norm_num, by norm_num⟩ ⟨hz_pos.le, hz_half⟩ hle]
  have hy_gt : -1 / 2 < turningPointNeg E := by
    by_contra hle; push Not at hle; linarith [scaleInvPotential_turningPointNeg hE₀.le,
      scaleInvPotential_strictAntiOn_Iic_zero.antitoneOn hy_neg.le (by norm_num) hle]
  have hfd : ∀ x ∈ Icc 0 (turningPointPos E),
      HasDerivAt (fun x ↦ scaleInvPotential x - x ^ 2) (4 * x ^ 2 / (1 - 2 * x)) x :=
    fun x hx ↦ ((hasDerivAt_scaleInvPotential (by linarith [hx.2, hz_lt])).sub
      (hasDerivAt_pow 2 x)).congr_deriv (by
        rw [scaleInvPotentialDeriv1_apply]
        field_simp [(by linarith [hx.2, hz_lt] : 1 - 2 * x ≠ 0)]; ring)
  obtain ⟨ξ, hξ, hdiff⟩ := mvt_diff_eq hz_pos
    (fun x hx ↦ (hfd x hx).continuousAt.continuousWithinAt)
    fun x hx ↦ hfd x (Ioo_subset_Icc_self hx)
  simp only [scaleInvPotential_turningPointPos hE₀.le, scaleInvPotential_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hdiff
  have h3 : 4 * ξ ^ 2 / (1 - 2 * ξ) ≤ 8 * (turningPointPos E) ^ 2 := by
    rw [div_le_iff₀ (by linarith [hξ.2, hz_lt])]; nlinarith [hξ.1, hξ.2, hz_lt]
  have hterm_nn : 0 ≤ turningPointPos E * (4 * ξ ^ 2 / (1 - 2 * ξ)) :=
    mul_nonneg hz_pos.le (div_nonneg (by positivity) (by linarith [hξ.2, hz_lt]))
  have hz_le_sqrt : turningPointPos E ≤ Real.sqrt E :=
    (Real.sqrt_sq hz_pos.le) ▸ Real.sqrt_le_sqrt (by nlinarith [hterm_nn])
  have hsqrt_diff : |turningPointPos E - Real.sqrt E| ≤ 8 * E := by
    rw [abs_of_nonpos (by linarith)]
    have hpow3 : (turningPointPos E) ^ 3 ≤ E * Real.sqrt E :=
      (pow_le_pow_left₀ hz_pos.le hz_le_sqrt 3).trans_eq (by
        rw [show (Real.sqrt E) ^ 3 = (Real.sqrt E) ^ 2 * Real.sqrt E by ring, Real.sq_sqrt hE₀.le])
    nlinarith [Real.sq_sqrt hE₀.le, Real.sqrt_pos.mpr hE₀, hdiff, h3, hpow3]
  have hkd : ∀ x ∈ Icc (-1 / 2 : ℝ) 0, HasDerivAt (fun x ↦ scaleInvPotential x -
      (1 / 4 : ℝ) * x ^ 2) (x * (3 + 2 * x) / (2 * (1 - 2 * x))) x := fun x hx ↦
    ((hasDerivAt_scaleInvPotential (by linarith [hx.2])).sub
      ((hasDerivAt_pow 2 x).const_mul (1 / 4 : ℝ))).congr_deriv (by
        rw [scaleInvPotentialDeriv1_apply]; field_simp [(by linarith [hx.2] : 1 - 2 * x ≠ 0)]; ring)
  have hk_anti := strictAntiOn_of_deriv_neg (convex_Icc (-1 / 2) 0)
    (fun x hx ↦ (hkd x hx).continuousAt.continuousWithinAt) fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hkd x (Ioo_subset_Icc_self hx)).deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hx.2 (by linarith [hx.1]))
        (by linarith [hx.2])
  have hk_gt := hk_anti ⟨hy_gt.le, hy_neg.le⟩ ⟨by norm_num, le_rfl⟩ hy_neg
  simp only [scaleInvPotential_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero, scaleInvPotential_turningPointNeg hE₀.le] at hk_gt
  exact ⟨hz_lt, hz_le_sqrt, hsqrt_diff, by nlinarith [Real.sq_sqrt hE₀.le, Real.sqrt_nonneg E]⟩

/-- Uniform `O(E)` cosine approximation `\eqref{eq:phase_transition_point}` for the centered
`ℤ / 2ℤ`-symmetric periodic solution (`φ₀ = 0`). -/
theorem scaleInvSymmetricPeriodicSol_small_energy {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∃ E₀ > 0, ∀ E ∈ Ioo 0 E₀, ∀ φ ∈ Icc (-R) R,
      |scaleInvSymmetricPeriodicSol E φ - Real.sqrt E * Real.cos (Real.sqrt 2 * φ)| ≤ C * E := by
  refine ⟨32 * R + 8, by linarith, 1 / 16, by norm_num, fun E hE φ hφ ↦ ?_⟩
  obtain ⟨hz_lt, hz_le_sqrt, hsqrt_diff, hy_bound⟩ := small_energy_turning_bounds hE.1 hE.2.le
  let Γ := scaleInvSymmetricPeriodicSol E; let Γ' := scaleInvSymmetricPeriodicSolDeriv E
  let z : ℝ → ℝ := fun t ↦ Γ t - turningPointPos E * Real.cos (Real.sqrt 2 * t)
  let z' : ℝ → ℝ := fun t ↦ Γ' t + Real.sqrt 2 * turningPointPos E * Real.sin (Real.sqrt 2 * t)
  let g : ℝ → ℝ := fun t ↦ -4 * (Γ t) ^ 2 / (1 - 2 * Γ t)
  have hz0 : z 0 = 0 := by dsimp [z, Γ]; rw [scaleInvSymmetricPeriodicSol_zero hE.1]; simp
  have hz'0 : z' 0 = 0 := by dsimp [z', Γ']; rw [scaleInvSymmetricPeriodicSolDeriv_zero hE.1]; simp
  have hz_d : ∀ t : ℝ, HasDerivAt z (z' t) t := fun t ↦ by
    have hc := ((Real.hasDerivAt_cos (Real.sqrt 2 * t)).comp t
      ((hasDerivAt_id t).const_mul (Real.sqrt 2))).const_mul (turningPointPos E)
    exact ((scaleInvSymmetricPeriodicSol_hasDerivAt hE.1 t).1.sub hc).congr_deriv
      (by dsimp [z']; ring)
  have hz'_d : ∀ t : ℝ, HasDerivAt z' (-2 * z t + g t) t := fun t ↦ by
    have hs := ((Real.hasDerivAt_sin (Real.sqrt 2 * t)).comp t
      ((hasDerivAt_id t).const_mul (Real.sqrt 2))).const_mul (Real.sqrt 2 * turningPointPos E)
    have hmem := scaleInvPeriodicSol_mem_Icc hE.1 (t + scaleInvPeriod E / 2)
    rw [← scaleInvSymmetricPeriodicSol_apply] at hmem
    have hne : 1 - 2 * Γ t ≠ 0 := by dsimp [Γ]; linarith [hmem.2.trans_lt hz_lt]
    refine ((scaleInvSymmetricPeriodicSol_hasDerivAt hE.1 t).2.add hs).congr_deriv ?_
    dsimp [z, g, Γ] at hne ⊢; rw [scaleInvPotentialDeriv1_apply]
    rw [show Real.sqrt 2 * turningPointPos E * (Real.cos (Real.sqrt 2 * t) * (Real.sqrt 2 * 1)) =
        (Real.sqrt 2 * Real.sqrt 2) * turningPointPos E * Real.cos (Real.sqrt 2 * t) by ring,
      Real.mul_self_sqrt two_pos.le]
    field_simp [hne]; ring
  have hg_bnd : ∀ t : ℝ, |g t| ≤ 32 * E := fun t ↦ by
    have hmem := scaleInvPeriodicSol_mem_Icc hE.1 (t + scaleInvPeriod E / 2)
    have hΓ_bnd : |Γ t| ≤ 2 * Real.sqrt E := by
      dsimp [Γ]; rw [scaleInvSymmetricPeriodicSol_apply]
      exact abs_le.mpr ⟨by linarith [hmem.1, hy_bound],
        by linarith [hmem.2, hz_le_sqrt, Real.sqrt_nonneg E]⟩
    have hsq : (Γ t) ^ 2 ≤ 4 * E := by
      have h1 := pow_le_pow_left₀ (abs_nonneg (Γ t)) hΓ_bnd 2
      rw [sq_abs] at h1; nlinarith [Real.sq_sqrt hE.1.le]
    have hΓt_lt : Γ t < 1 / 4 := by
      dsimp [Γ]; rw [scaleInvSymmetricPeriodicSol_apply]; exact hmem.2.trans_lt hz_lt
    dsimp [g]; rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num), abs_sq,
      abs_of_pos (by linarith)]; exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  have hS_bnd : ∀ δ > 0, Real.sqrt ((z' φ) ^ 2 + 2 * (z φ) ^ 2 + δ ^ 2) - δ ≤ 32 * E * |φ| :=
    fun δ hδ ↦ by
      let S : ℝ → ℝ := fun s ↦ Real.sqrt ((z' s) ^ 2 + 2 * (z s) ^ 2 + δ ^ 2)
      have hpos : ∀ s, 0 < (z' s) ^ 2 + 2 * (z s) ^ 2 + δ ^ 2 := fun s ↦ by positivity
      have hSd : ∀ s, HasDerivAt (fun t ↦ S t - δ) (z' s * g s / S s) s := fun s ↦ by
        have h1 := ((hz'_d s).fun_pow 2).add (((hz_d s).fun_pow 2).const_mul 2) |>.add
          (hasDerivAt_const s (δ ^ 2))
        refine (((Real.hasDerivAt_sqrt (hpos s).ne').comp s h1).sub_const δ).congr_deriv ?_
        have hS_ne := (Real.sqrt_pos.mpr (hpos s)).ne'; dsimp [S]; field_simp [hS_ne]; ring
      refine mvt_abs_le (by simp [S, hz0, hz'0, Real.sqrt_sq hδ.le]) hSd fun s ↦ ?_
      have hS_pos := Real.sqrt_pos.mpr (hpos s)
      have hzs : |z' s| ≤ S s := (Real.sqrt_sq (abs_nonneg _) ▸
        sq_abs (z' s) ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg (z s), sq_nonneg δ]))
      rw [abs_div, abs_mul, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
      exact (mul_le_mul hzs (hg_bnd s) (abs_nonneg _) hS_pos.le).trans_eq (mul_comm _ _)
  have hz_bnd : |z φ| ≤ 32 * R * E := by
    have hsqrt2 : 1 ≤ Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
    have h1 : Real.sqrt 2 * |z φ| ≤ 32 * E * |φ| := by
      by_contra hlt; push Not at hlt
      let δ := (Real.sqrt 2 * |z φ| - 32 * E * |φ|) / 2
      have hbad := hS_bnd δ (by dsimp [δ]; linarith)
      have hS_ge : Real.sqrt 2 * |z φ| ≤ Real.sqrt ((z' φ) ^ 2 + 2 * (z φ) ^ 2 + δ ^ 2) := by
        rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_mul two_pos.le, ← sq_abs (z φ)]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (z' φ), sq_nonneg δ])
      dsimp [δ] at hbad hS_ge; linarith
    have h2 : |z φ| ≤ Real.sqrt 2 * |z φ| := le_mul_of_one_le_left (abs_nonneg _) hsqrt2
    have hle_R : |φ| ≤ R := abs_le.mpr ⟨hφ.1, hφ.2⟩; nlinarith [hE.1]
  have hcos_bnd : |(turningPointPos E - Real.sqrt E) * Real.cos (Real.sqrt 2 * φ)| ≤ 8 * E := by
    rw [abs_mul]; exact (mul_le_mul hsqrt_diff (Real.abs_cos_le_one _) (abs_nonneg _)
      (by linarith [hE.1])).trans_eq (mul_one _)
  calc |Γ φ - Real.sqrt E * Real.cos (Real.sqrt 2 * φ)|
      = |z φ + (turningPointPos E - Real.sqrt E) * Real.cos (Real.sqrt 2 * φ)| := by
        congr 1; dsimp [z]; ring
    _ ≤ |z φ| + |(turningPointPos E - Real.sqrt E) * Real.cos (Real.sqrt 2 * φ)| := abs_add_le _ _
    _ ≤ (32 * R + 8) * E := by linarith

/-- Phase-shifted small-energy cosine approximation `\eqref{eq:phase_transition_point}`. -/
theorem scaleInvPeriodicSol_small_energy_shifted (φ₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∃ E₀ > 0, ∀ E ∈ Ioo 0 E₀, ∀ φ ∈ Icc (-R) R,
      |scaleInvSymmetricPeriodicSol E (φ + φ₀ / Real.sqrt 2) -
        Real.sqrt E * Real.cos (Real.sqrt 2 * φ + φ₀)| ≤ C * E := by
  let R' := R + |φ₀| / Real.sqrt 2 + 1
  obtain ⟨C, hC, E₀, hE₀, hbnd⟩ := scaleInvSymmetricPeriodicSol_small_energy
    (by linarith [hR, div_nonneg (abs_nonneg φ₀) (Real.sqrt_nonneg 2)] : 0 < R')
  refine ⟨C, hC, E₀, hE₀, fun E hE φ hφ ↦ ?_⟩
  have h1 := abs_le.mp (show |φ₀ / Real.sqrt 2| ≤ R' - R by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr two_pos)]; dsimp [R']; linarith)
  rw [show Real.sqrt 2 * φ + φ₀ = Real.sqrt 2 * (φ + φ₀ / Real.sqrt 2) by
    rw [mul_add, mul_div_cancel₀ _ (Real.sqrt_pos.mpr two_pos).ne']]
  exact hbnd E hE _ ⟨by linarith [hφ.1, h1.1], by linarith [hφ.2, h1.2]⟩

end Papers.arxiv_2610_12653
