module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, P. -C. Hang, "Equal-Phase
   Monotonicity for Weighted Jacobi-Radau Functions and Jacobi Lebesgue Constants",
   arXiv:2609.13030, https://arxiv.org/abs/2609.13030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_13030/README.md.
-/

public import Papers.arxiv_2609_13030.Radau

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Trigonometric.HalfAngle

/-!
# Prüfer Transformation, Phase Monotonicity, and Exact Phase Range
Formalizes Section 3 (`\ref{sec:phase}`) of K. Castillo and P.-C. Hang, *Equal-Phase Monotonicity
for Weighted Jacobi--Radau Functions and Jacobi Lebesgue Constants* (`arXiv:2609.13030`).
## Main declarations and source correspondence
All declarations live in `namespace Papers.arxiv_2609_13030` and correspond to Section 3
(`\ref{sec:phase}`) of `JacobiLebesgue.tex`:
* Prüfer amplitude and phase representation (`\eqref{eq:radius-definition}`, `\eqref{eq:prufer}`,
  `\eqref{eq:phase-amplitude}`): `radauRadius`, `radauRadius_def`, `radauRadius_zero`,
  `hasDerivAt_radauAngular_pi`, `radauRadius_pi`, `radauRadius_pos`,
  `continuousOn_radauRadius_Icc`, `hasDerivAt_radauRadius`, `deriv_radauRadius_div`,
  `pruferIntegrand`, `pruferIntegrand_def`, `pruferPhase`, `pruferPhase_def`, `pruferPhase_zero`,
  `pruferPhase_pi`, `hasDerivAt_pruferPhase`, `radauAngular_eq_radauRadius_mul_cos`,
  `deriv_radauAngular_eq_neg_mul_sin`, `deriv_pruferPhase_eq`.
* Strict monotonicity of the Prüfer phase (`\ref{lem:phase-monotonicity}`,
  `\eqref{eq:G-definition}`--`\eqref{eq:H-half-angle}`): `deriv_pruferPhase_pos`.
* Exact phase range, inverse phase, and terminal expansion (`\ref{lem:phase-range}`,
  `\eqref{eq:S-definition}`--`\eqref{eq:critical-phase}`; interior extrema and strict local
  maximality are formalized in `Papers.arxiv_2609_13030.RadauExtrema`):
  `pruferTerminalPhase`, `pruferTerminalPhase_def`, `pruferTerminalPhase_pos`,
  `tendsto_pruferPhase_nhdsLT_pi`, `continuousOn_pruferPhase_Icc`, `strictMonoOn_pruferPhase_Icc`,
  `mapsTo_pruferPhase_Icc`, `pruferPhaseInv`, `pruferPhaseInv_def`, `pruferPhaseInv_zero`,
  `pruferPhaseInv_terminal`, `pruferPhaseInv_pruferPhase`, `pruferPhase_pruferPhaseInv`,
  `strictMonoOn_pruferPhaseInv`, `continuousOn_pruferPhaseInv`, `hasDerivAt_pruferPhaseInv`,
  `isBigO_pruferPhase_pi_sub`.
## Formalization Notes
None.
-/
public section
noncomputable section
namespace Papers.arxiv_2609_13030
open Asymptotics Filter Finset MeasureTheory Polynomial Real Set
open scoped Nat Topology
section PruferAmplitudeAndPhase
private lemma tendsto_pi_sub_nhdsLT_pi :
    Tendsto (fun θ : ℝ ↦ Real.pi - θ) (𝓝[<] Real.pi) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (tendsto_const_nhds.sub tendsto_id :
          Tendsto (fun θ : ℝ ↦ Real.pi - θ) (𝓝 Real.pi) (𝓝 (Real.pi - Real.pi))).mono_left
          nhdsWithin_le_nhds,
     eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun _ h ↦ sub_pos.mpr h)⟩
private lemma tendsto_pi_sub_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ Real.pi - ε) (𝓝[>] 0) (𝓝[<] Real.pi) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (tendsto_const_nhds.sub tendsto_id :
          Tendsto (fun ε : ℝ ↦ Real.pi - ε) (𝓝 (0 : ℝ)) (𝓝 (Real.pi - 0))).mono_left
          nhdsWithin_le_nhds,
     eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun _ h ↦ sub_lt_self _ h)⟩
private lemma continuousOn_radauAngular_Ioo (β : ℝ) (m : ℕ) :
    ContinuousOn (radauAngular β m) (Set.Ioo (-Real.pi) Real.pi) :=
  (contDiffOn_radauAngular β m).continuousOn
private lemma continuousOn_deriv_radauAngular_Ioo (β : ℝ) (m : ℕ) :
    ContinuousOn (deriv (radauAngular β m)) (Set.Ioo (-Real.pi) Real.pi) :=
  ((contDiffOn_radauAngular β m).deriv_of_isOpen isOpen_Ioo (m := ⊤) (by simp)).continuousOn
private lemma hasDerivAt_radauAngular_at (β : ℝ) (m : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    HasDerivAt (radauAngular β m) (deriv (radauAngular β m) θ) θ :=
  ((contDiffOn_radauAngular β m _ hθ).contDiffAt (isOpen_Ioo.mem_nhds hθ)).differentiableAt
    (by simp) |>.hasDerivAt
private lemma hasDerivAt_deriv_radauAngular_at (β : ℝ) (m : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    HasDerivAt (deriv (radauAngular β m)) (iteratedDeriv 2 (radauAngular β m) θ) θ := by
  have hd := (contDiffOn_radauAngular β m).deriv_of_isOpen isOpen_Ioo (m := ⊤) (by simp)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hd _ hθ).contDiffAt (isOpen_Ioo.mem_nhds hθ)).differentiableAt (by simp) |>.hasDerivAt
private lemma continuousOn_deriv_jacobiRadau_cos (β : ℝ) (m : ℕ) :
    ContinuousOn (fun θ ↦ deriv (jacobiRadau β m) (Real.cos θ)) (Set.Ioo (-Real.pi) Real.pi) :=
  (((contDiffOn_jacobiRadau β m).deriv_of_isOpen isOpen_Ioi (m := ⊤)
    (by simp)).continuousOn).comp Real.continuous_cos.continuousOn fun _ hθ ↦
    Set.mem_Ioi.mpr (by linarith [TauCeti.one_add_cos_pos hθ.1 hθ.2])
/-- Prüfer amplitude `r_m(θ) = √(Y_m(θ)^2 + Y_m'(θ)^2 / ω_m^2)` of `Y_m`. -/
@[expose] def radauRadius (β : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  Real.sqrt (radauAngular β m θ ^ 2 + deriv (radauAngular β m) θ ^ 2 / radauFreq β m ^ 2)
/-- Definitional expansion of `radauRadius`. -/
theorem radauRadius_def (β : ℝ) (m : ℕ) (θ : ℝ) :
    radauRadius β m θ =
      Real.sqrt (radauAngular β m θ ^ 2 + deriv (radauAngular β m) θ ^ 2 / radauFreq β m ^ 2) :=
  rfl
/-- Left-endpoint value `radauRadius β m 0 = 1`. -/
@[simp]
theorem radauRadius_zero (β : ℝ) (m : ℕ) : radauRadius β m 0 = 1 := by
  simp [radauRadius_def]
/-- Right-endpoint derivative `HasDerivAt (radauAngular β m) 0 Real.pi` for `-1 / 2 < β`. -/
theorem hasDerivAt_radauAngular_pi {β : ℝ} (hβ : -1 / 2 < β) (m : ℕ) :
    HasDerivAt (radauAngular β m) 0 Real.pi := by
  have hβ1 : -1 < β := by linarith
  have hY_pi : radauAngular β m Real.pi = 0 := by
    rw [radauAngular_def, Real.cos_pi, jacobiRadau_neg_one hβ1 m]
  have hρ1 : 0 < radauRho β - 1 := by rw [radauRho_def]; linarith
  have hρ_pos : 0 < radauRho β := radauRho_pos hβ1
  have hY_big : (fun ε : ℝ ↦ radauAngular β m (Real.pi - ε)) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ ε ^ radauRho β) := by
    have hrem : (fun ε : ℝ ↦ radauAngular β m (Real.pi - ε) -
        radauRightConst β m * ε ^ radauRho β) =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ radauRho β) := by
      refine (isBigO_radauAngular_pi_sub β m).trans (isBigO_iff.mpr ⟨1, ?_⟩)
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        abs_of_pos (Real.rpow_pos_of_pos hε.1 _), abs_of_pos (Real.rpow_pos_of_pos hε.1 _)]
      exact Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2.le (by linarith)
    refine (hrem.add ((isBigO_refl (fun ε : ℝ ↦ ε ^ radauRho β) (𝓝[>] 0)).const_mul_left
      (radauRightConst β m))).congr' ?_ EventuallyEq.rfl
    filter_upwards with ε; ring
  have hslope_pos : Tendsto (fun ε : ℝ ↦ radauAngular β m (Real.pi - ε) / ε) (𝓝[>] 0) (𝓝 0) := by
    have hq : (fun ε : ℝ ↦ radauAngular β m (Real.pi - ε) / ε) =O[𝓝[>] 0]
        (fun ε : ℝ ↦ ε ^ (radauRho β - 1)) := by
      refine (hY_big.mul (isBigO_refl (fun ε : ℝ ↦ ε⁻¹) (𝓝[>] 0))).congr' ?_ ?_
      · filter_upwards with ε; rw [div_eq_mul_inv]
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
        rw [Real.rpow_sub hε_pos, Real.rpow_one, div_eq_mul_inv]
    have ht0 : Tendsto (fun ε : ℝ ↦ ε ^ (radauRho β - 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hρ1.ne'] using
        ((continuous_id.rpow_const fun _ ↦ Or.inr hρ1.le).tendsto 0).mono_left nhdsWithin_le_nhds
    exact hq.trans_tendsto ht0
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have heven : ∀ h : ℝ,
      radauAngular β m (Real.pi + h) = radauAngular β m (Real.pi - h) := fun h ↦ by
    simp only [radauAngular_def]
    rw [show Real.pi + h = h + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_sub]
  rw [show ({(0 : ℝ)}ᶜ : Set ℝ) = Set.Iio 0 ∪ Set.Ioi 0 by
      ext x; simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union,
        Set.mem_Iio, Set.mem_Ioi]; exact ne_iff_lt_or_gt,
    nhdsWithin_union, tendsto_sup]
  refine ⟨?_, ?_⟩
  · have hneg_tend : Tendsto (fun h : ℝ ↦ -h) (𝓝[<] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
         eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun _ h ↦ neg_pos.mpr h)⟩
    have hneg : Tendsto (fun h : ℝ ↦ -(radauAngular β m (Real.pi - (-h)) / (-h)))
        (𝓝[<] 0) (𝓝 (-0)) :=
      (hslope_pos.comp hneg_tend).neg
    rw [neg_zero] at hneg
    refine hneg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp only [smul_eq_mul, hY_pi, sub_zero, sub_neg_eq_add, div_eq_inv_mul,
      inv_neg, neg_mul, neg_neg]
  · refine hslope_pos.congr' ?_
    filter_upwards with h
    simp only [smul_eq_mul, hY_pi, sub_zero, heven h, div_eq_inv_mul]
/-- Right-endpoint value `radauRadius β m Real.pi = 0` for `-1 / 2 < β`. -/
@[simp]
theorem radauRadius_pi {β : ℝ} (hβ : -1 / 2 < β) (m : ℕ) : radauRadius β m Real.pi = 0 := by
  rw [radauRadius_def, radauAngular_def, Real.cos_pi, jacobiRadau_neg_one (by linarith) m,
    (hasDerivAt_radauAngular_pi hβ m).deriv]
  simp
private lemma radauAngular_sq_add_deriv_sq_pos {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m)
    {θ : ℝ} (hθ : θ ∈ Set.Ico 0 Real.pi) :
    0 < radauAngular β m θ ^ 2 + deriv (radauAngular β m) θ ^ 2 / radauFreq β m ^ 2 := by
  have hω : 0 < radauFreq β m ^ 2 := sq_pos_of_pos (radauFreq_pos hβ hm)
  refine lt_of_le_of_ne (add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hω.le)) fun heq ↦ ?_
  have hsum0 := heq.symm
  have hY0 : radauAngular β m θ = 0 := sq_eq_zero_iff.mp <| le_antisymm
    (by linarith [div_nonneg (sq_nonneg (deriv (radauAngular β m) θ)) hω.le]) (sq_nonneg _)
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · simp at hY0
  · have hθ' : θ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [hθ0, Real.pi_pos], hθ.2⟩
    have hY'0 : deriv (radauAngular β m) θ = 0 := by
      rw [hY0, zero_pow two_ne_zero, zero_add, div_eq_zero_iff] at hsum0
      exact sq_eq_zero_iff.mp (hsum0.resolve_right hω.ne')
    have hQ'0 : deriv (jacobiRadau β m) (Real.cos θ) = 0 := by
      rw [(hasDerivAt_radauAngular β m hθ').deriv, neg_mul, neg_eq_zero, mul_eq_zero] at hY'0
      exact hY'0.resolve_right (Real.sin_pos_of_pos_of_lt_pi hθ0 hθ.2).ne'
    have h1cos : 0 < 1 + Real.cos θ := TauCeti.one_add_cos_pos hθ'.1 hθ'.2
    have h2ne : (2 : ℝ) ^ (-β - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hrpow_ne : (1 + Real.cos θ) ^ (β + 1) ≠ 0 := (Real.rpow_pos_of_pos h1cos _).ne'
    have hP0 : (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).eval (Real.cos θ) = 0 := by
      rw [radauAngular_def, jacobiRadau_def] at hY0
      exact (mul_eq_zero.mp hY0).resolve_left (mul_ne_zero h2ne hrpow_ne)
    have hP'0 :
        (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).derivative.eval (Real.cos θ) = 0 := by
      have hdQ : HasDerivAt (jacobiRadau β m)
          (2 ^ (-β - 1) * ((β + 1) * (1 + Real.cos θ) ^ β *
              (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).eval (Real.cos θ) +
            (1 + Real.cos θ) ^ (β + 1) *
              (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).derivative.eval (Real.cos θ)))
          (Real.cos θ) := by
        rw [show jacobiRadau β m = fun t ↦ 2 ^ (-β - 1) * ((1 + t) ^ (β + 1) *
            (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).eval t) from
          funext fun t ↦ by rw [jacobiRadau_def, mul_assoc]]
        exact (((((hasDerivAt_id (Real.cos θ)).const_add 1).rpow_const
          (Or.inl h1cos.ne')).congr_deriv (by simp)).mul
          ((Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).hasDerivAt (Real.cos θ))).const_mul _
      rw [hdQ.deriv, hP0, mul_zero, zero_add] at hQ'0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hQ'0).resolve_left h2ne)).resolve_left hrpow_ne
    obtain ⟨u, v, huv⟩ := Polynomial.separable_jacobiPoly
      (by norm_num : (-1 : ℝ) < 0) (by linarith : -1 < β + 1) (m - 1)
    have heval := congrArg (Polynomial.eval (Real.cos θ)) huv
    simp only [eval_add, eval_mul, eval_one, hP0, hP'0, mul_zero, add_zero] at heval
    exact zero_ne_one heval
/-- Strict positivity `0 < radauRadius β m θ` for `-1 < β`, `1 ≤ m`, and `θ ∈ [0, π)`. -/
theorem radauRadius_pos {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 Real.pi) :
    0 < radauRadius β m θ :=
  Real.sqrt_pos.mpr (radauAngular_sq_add_deriv_sq_pos hβ hm hθ)
private lemma continuousOn_radauRadius_Ioo (β : ℝ) (m : ℕ) :
    ContinuousOn (radauRadius β m) (Set.Ioo (-Real.pi) Real.pi) :=
  (((continuousOn_radauAngular_Ioo β m).pow 2).add
    (((continuousOn_deriv_radauAngular_Ioo β m).pow 2).div_const _)).sqrt
private lemma tendsto_deriv_radauAngular_nhdsLT_pi {β : ℝ} (hβ : -1 / 2 < β) {m : ℕ}
    (hm : 1 ≤ m) :
    Tendsto (deriv (radauAngular β m)) (𝓝[<] Real.pi) (𝓝 0) := by
  have hρ1 : 0 < radauRho β - 1 := by rw [radauRho_def]; linarith
  have hρ2 : 0 < radauRho β + 1 := by rw [radauRho_def]; linarith
  have ht1 : Tendsto (fun ε : ℝ ↦ ε ^ (radauRho β + 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hρ2.ne'] using
      ((continuous_id.rpow_const fun _ ↦ Or.inr hρ2.le).tendsto 0).mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun ε : ℝ ↦ -radauRho β * radauRightConst β m * ε ^ (radauRho β - 1))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hρ1.ne'] using
      (((continuous_id.rpow_const fun _ ↦ Or.inr hρ1.le).tendsto 0).mono_left
        nhdsWithin_le_nhds).const_mul (-radauRho β * radauRightConst β m)
  have hsub : Tendsto (fun ε : ℝ ↦ deriv (radauAngular β m) (Real.pi - ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((isBigO_deriv_radauAngular_pi_sub β hm).trans_tendsto ht1).add ht2
  simpa only [Function.comp_def, sub_sub_cancel] using hsub.comp tendsto_pi_sub_nhdsLT_pi
/-- Continuity of `radauRadius β m` on `[0, π]` for `-1 / 2 < β` and `1 ≤ m`. -/
theorem continuousOn_radauRadius_Icc {β : ℝ} (hβ : -1 / 2 < β) {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (radauRadius β m) (Set.Icc 0 Real.pi) := by
  have hβ1 : -1 < β := by linarith
  intro θ hθ
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · have hY_tend : Tendsto (radauAngular β m) (𝓝[<] Real.pi) (𝓝 0) := by
      have hc := ((continuous_jacobiRadau hβ1 m).comp Real.continuous_cos).tendsto Real.pi
      dsimp only [Function.comp_def] at hc
      rw [Real.cos_pi, jacobiRadau_neg_one hβ1 m] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have hr_tend : Tendsto (radauRadius β m) (𝓝[<] Real.pi) (𝓝 (radauRadius β m Real.pi)) := by
      rw [radauRadius_pi hβ m]
      have hsq : Tendsto (fun x ↦ Real.sqrt
          (radauAngular β m x ^ 2 + deriv (radauAngular β m) x ^ 2 / radauFreq β m ^ 2))
          (𝓝[<] Real.pi) (𝓝 0) := by
        simpa using ((hY_tend.pow 2).add
          (((tendsto_deriv_radauAngular_nhdsLT_pi hβ hm).pow 2).div_const
            (radauFreq β m ^ 2))).sqrt
      exact hsq
    refine (tendsto_sup.mpr ⟨tendsto_pure_nhds _ _, hr_tend⟩).mono_left ?_
    rw [← nhdsWithin_singleton, ← nhdsWithin_union]
    exact nhdsWithin_mono _ fun _ hx ↦ hx.2.eq_or_lt.imp (by simp) id
  · exact ((continuousOn_radauRadius_Ioo β m).continuousAt
      (isOpen_Ioo.mem_nhds ⟨by linarith [hθ.1, Real.pi_pos], hlt⟩)).continuousWithinAt
/-- Derivative of `radauRadius β m` on `(0, π)`: `r_m'(θ) = -H_β(θ) Y_m'(θ)^2 / (ω_m^2 r_m(θ))`. -/
theorem hasDerivAt_radauRadius {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (radauRadius β m)
      (-radauDamping β θ * deriv (radauAngular β m) θ ^ 2 /
        (radauFreq β m ^ 2 * radauRadius β m θ)) θ := by
  have hθ' : θ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hω : radauFreq β m ≠ 0 := (radauFreq_pos hβ hm).ne'
  have hr_pos : 0 < radauRadius β m θ := radauRadius_pos hβ hm ⟨hθ.1.le, hθ.2⟩
  have hf : HasDerivAt
      (fun t ↦ radauAngular β m t ^ 2 + deriv (radauAngular β m) t ^ 2 / radauFreq β m ^ 2)
      (-2 * radauDamping β θ * deriv (radauAngular β m) θ ^ 2 / radauFreq β m ^ 2) θ := by
    have h1 : HasDerivAt (fun t ↦ radauAngular β m t ^ 2)
        (2 * radauAngular β m θ * deriv (radauAngular β m) θ) θ :=
      ((hasDerivAt_radauAngular_at β m hθ').fun_pow 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t ↦ deriv (radauAngular β m) t ^ 2 / radauFreq β m ^ 2)
        (2 * deriv (radauAngular β m) θ * iteratedDeriv 2 (radauAngular β m) θ /
          radauFreq β m ^ 2) θ :=
      (((hasDerivAt_deriv_radauAngular_at β m hθ').fun_pow 2).div_const _).congr_deriv (by ring)
    refine (h1.add h2).congr_deriv ?_
    have hY'' : iteratedDeriv 2 (radauAngular β m) θ =
        -radauDamping β θ * deriv (radauAngular β m) θ -
          radauFreq β m ^ 2 * radauAngular β m θ := by linarith [radauAngular_ode hβ hm hθ]
    rw [hY'']; field_simp [hω]; ring
  refine (hf.sqrt (radauAngular_sq_add_deriv_sq_pos hβ hm ⟨hθ.1.le, hθ.2⟩).ne').congr_deriv ?_
  change (-2 * radauDamping β θ * deriv (radauAngular β m) θ ^ 2 / radauFreq β m ^ 2) /
      (2 * radauRadius β m θ) = _
  field_simp [hω, hr_pos.ne']
/-- Smooth integrand defining the Prüfer phase on `(-π, π)`:
`ω_m + (β + 1 - β cos θ) ω_m Y_m(θ) (-Q_m'(cos θ)) / (ω_m^2 Y_m(θ)^2 + Y_m'(θ)^2)`. -/
@[expose] def pruferIntegrand (β : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  radauFreq β m +
    (β + 1 - β * Real.cos θ) * radauFreq β m * radauAngular β m θ *
        (-deriv (jacobiRadau β m) (Real.cos θ)) /
      (radauFreq β m ^ 2 * radauAngular β m θ ^ 2 + deriv (radauAngular β m) θ ^ 2)
/-- Definitional expansion of `pruferIntegrand`. -/
theorem pruferIntegrand_def (β : ℝ) (m : ℕ) (θ : ℝ) :
    pruferIntegrand β m θ =
      radauFreq β m +
        (β + 1 - β * Real.cos θ) * radauFreq β m * radauAngular β m θ *
            (-deriv (jacobiRadau β m) (Real.cos θ)) /
          (radauFreq β m ^ 2 * radauAngular β m θ ^ 2 + deriv (radauAngular β m) θ ^ 2) :=
  rfl
private lemma deriv_radauAngular_neg (β : ℝ) (m : ℕ) (θ : ℝ) :
    deriv (radauAngular β m) (-θ) = -deriv (radauAngular β m) θ := by
  by_cases hdiff : DifferentiableAt ℝ (radauAngular β m) (-θ)
  · have hcomp : HasDerivAt (radauAngular β m) (-deriv (radauAngular β m) (-θ)) θ := by
      have hc := hdiff.hasDerivAt.comp θ (hasDerivAt_neg θ)
      simpa [Function.comp_def, funext (radauAngular_even β m)] using hc
    linarith [hcomp.deriv]
  · have hndiff : ¬ DifferentiableAt ℝ (radauAngular β m) θ := fun hd ↦ hdiff <| by
      have hc := (by rwa [neg_neg] : DifferentiableAt ℝ (radauAngular β m) (- -θ)).comp (-θ)
        differentiableAt_id.neg
      rwa [show radauAngular β m ∘ Neg.neg = radauAngular β m from
        funext (radauAngular_even β m)] at hc
    rw [deriv_zero_of_not_differentiableAt hdiff, deriv_zero_of_not_differentiableAt hndiff,
      neg_zero]
private lemma pruferDenom_pos {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    0 < radauFreq β m ^ 2 * radauAngular β m θ ^ 2 + deriv (radauAngular β m) θ ^ 2 := by
  have hω_pos := radauFreq_pos hβ hm
  have hpos_nonneg : ∀ {t : ℝ}, t ∈ Set.Ico 0 Real.pi →
      0 < radauFreq β m ^ 2 * radauAngular β m t ^ 2 + deriv (radauAngular β m) t ^ 2 := by
    intro t ht
    have hmul := mul_pos (sq_pos_of_pos hω_pos) (radauAngular_sq_add_deriv_sq_pos hβ hm ht)
    have heq : radauFreq β m ^ 2 *
        (radauAngular β m t ^ 2 + deriv (radauAngular β m) t ^ 2 / radauFreq β m ^ 2) =
        radauFreq β m ^ 2 * radauAngular β m t ^ 2 + deriv (radauAngular β m) t ^ 2 := by
      field_simp [hω_pos.ne']
    linarith
  rcases le_or_gt 0 θ with hge | hlt
  · exact hpos_nonneg ⟨hge, hθ.2⟩
  · have h1 := hpos_nonneg (t := -θ) ⟨by linarith, by linarith [hθ.1]⟩
    rwa [radauAngular_even, deriv_radauAngular_neg, neg_sq] at h1
private lemma continuousOn_pruferIntegrand_Ioo {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (pruferIntegrand β m) (Set.Ioo (-Real.pi) Real.pi) :=
  continuousOn_const.add <|
    (((((continuous_const.sub (continuous_const.mul Real.continuous_cos)).continuousOn.mul
      continuousOn_const).mul (continuousOn_radauAngular_Ioo β m)).mul
      (continuousOn_deriv_jacobiRadau_cos β m).neg).div
    ((continuousOn_const.mul ((continuousOn_radauAngular_Ioo β m).pow 2)).add
      ((continuousOn_deriv_radauAngular_Ioo β m).pow 2))
    fun _ hθ ↦ (pruferDenom_pos hβ hm hθ).ne')
/-- Terminal Prüfer phase `S_m = (m - 1/2) π`. -/
@[expose] def pruferTerminalPhase (m : ℕ) : ℝ :=
  ((m : ℝ) - 1 / 2) * Real.pi
/-- Definitional expansion of `pruferTerminalPhase`. -/
theorem pruferTerminalPhase_def (m : ℕ) :
    pruferTerminalPhase m = ((m : ℝ) - 1 / 2) * Real.pi :=
  rfl
/-- Positivity `0 < pruferTerminalPhase m` for `1 ≤ m`. -/
theorem pruferTerminalPhase_pos {m : ℕ} (hm : 1 ≤ m) : 0 < pruferTerminalPhase m := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact mul_pos (by linarith) Real.pi_pos
/-- The Prüfer phase `ϕ_m(θ)` on `[0, π]`, defined on `(-π, π)` by integrating `pruferIntegrand`
from `0` to `θ` and equal to `pruferTerminalPhase m = (m - 1/2) π` at `θ = π`. -/
@[expose] def pruferPhase (β : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  if θ = Real.pi then pruferTerminalPhase m
  else ∫ t in (0 : ℝ)..θ, pruferIntegrand β m t
/-- Definitional expansion of `pruferPhase`. -/
theorem pruferPhase_def (β : ℝ) (m : ℕ) (θ : ℝ) :
    pruferPhase β m θ =
      if θ = Real.pi then pruferTerminalPhase m
      else ∫ t in (0 : ℝ)..θ, pruferIntegrand β m t :=
  rfl
/-- Left-endpoint value `pruferPhase β m 0 = 0`. -/
@[simp]
theorem pruferPhase_zero (β : ℝ) (m : ℕ) : pruferPhase β m 0 = 0 := by
  rw [pruferPhase_def, ite_eq_right_iff.mpr fun h ↦ absurd h Real.pi_ne_zero.symm,
    intervalIntegral.integral_same]
/-- Right-endpoint value `pruferPhase β m Real.pi = pruferTerminalPhase m`. -/
@[simp]
theorem pruferPhase_pi (β : ℝ) (m : ℕ) : pruferPhase β m Real.pi = pruferTerminalPhase m := by
  rw [pruferPhase_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
/-- Derivative of `pruferPhase β m` on `(-π, π)`:
`HasDerivAt (pruferPhase β m) (pruferIntegrand β m θ) θ`. -/
theorem hasDerivAt_pruferPhase {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    HasDerivAt (pruferPhase β m) (pruferIntegrand β m θ) θ := by
  have hint : IntervalIntegrable (pruferIntegrand β m) volume 0 θ :=
    ContinuousOn.intervalIntegrable <| (continuousOn_pruferIntegrand_Ioo hβ hm).mono fun t ht ↦ by
      rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
      · exact ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
  refine (intervalIntegral.integral_hasDerivAt_right hint
    ((continuousOn_pruferIntegrand_Ioo hβ hm).stronglyMeasurableAtFilter isOpen_Ioo θ hθ)
    (((continuousOn_pruferIntegrand_Ioo hβ hm) θ hθ).continuousAt
      (isOpen_Ioo.mem_nhds hθ))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
  rw [pruferPhase_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht.2.ne]
private lemma continuousOn_pruferPhase_Ioo {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (pruferPhase β m) (Set.Ioo (-Real.pi) Real.pi) := fun _ hθ ↦
  (hasDerivAt_pruferPhase hβ hm hθ).continuousAt.continuousWithinAt
private lemma prufer_orth_component_eq_zero {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 Real.pi) :
    radauAngular β m θ * Real.sin (pruferPhase β m θ) +
      deriv (radauAngular β m) θ / radauFreq β m * Real.cos (pruferPhase β m θ) = 0 := by
  let ω := radauFreq β m
  have hω : ω ≠ 0 := (radauFreq_pos hβ hm).ne'
  let C : ℝ → ℝ := fun t ↦ (β + 1 - β * Real.cos t) * (-deriv (jacobiRadau β m) (Real.cos t))
  let D : ℝ → ℝ := fun t ↦ ω ^ 2 * radauAngular β m t ^ 2 + deriv (radauAngular β m) t ^ 2
  let k : ℝ → ℝ := fun t ↦ -C t * deriv (radauAngular β m) t / D t
  let B : ℝ → ℝ := fun t ↦
    radauAngular β m t * Real.sin (pruferPhase β m t) +
      deriv (radauAngular β m) t / ω * Real.cos (pruferPhase β m t)
  let F : ℝ → ℝ := fun t ↦ B t * Real.exp (-∫ s in (0 : ℝ)..t, k s)
  have hk_cont : ContinuousOn k (Set.Ioo (-Real.pi) Real.pi) :=
    (((continuous_const.sub (continuous_const.mul Real.continuous_cos)).continuousOn.mul
        (continuousOn_deriv_jacobiRadau_cos β m).neg).neg.mul
        (continuousOn_deriv_radauAngular_Ioo β m)).div
      ((continuousOn_const.mul ((continuousOn_radauAngular_Ioo β m).pow 2)).add
        ((continuousOn_deriv_radauAngular_Ioo β m).pow 2))
      fun _ ht ↦ (pruferDenom_pos hβ hm ht).ne'
  have hF_deriv : ∀ t ∈ Set.Ioo 0 Real.pi, HasDerivAt F 0 t := by
    intro t ht
    have ht' : t ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hD_ne : D t ≠ 0 := (pruferDenom_pos hβ hm ht').ne'
    have hϕ := hasDerivAt_pruferPhase hβ hm ht'
    have hY'' : iteratedDeriv 2 (radauAngular β m) t = -C t - ω ^ 2 * radauAngular β m t := by
      dsimp only [C, ω]
      linarith [radauAngular_ode hβ hm ht, radauDamping_mul_deriv_radauAngular β m ht]
    have hB : HasDerivAt B (k t * B t) t := by
      refine (((hasDerivAt_radauAngular_at β m ht').mul hϕ.sin).add
        (((hasDerivAt_deriv_radauAngular_at β m ht').div_const ω).mul hϕ.cos)).congr_deriv ?_
      rw [hY'', show pruferIntegrand β m t = ω + C t * ω * radauAngular β m t / D t by
        rw [pruferIntegrand_def]; dsimp only [C, D, ω]; ring]
      dsimp only [k, B]
      have hD_def : ω ^ 2 * radauAngular β m t ^ 2 + deriv (radauAngular β m) t ^ 2 = D t := rfl
      field_simp [hω, hD_ne]; linear_combination -C t * Real.cos (pruferPhase β m t) * ω * hD_def
    have hint : IntervalIntegrable k volume 0 t := ContinuousOn.intervalIntegrable <|
      hk_cont.mono fun s hs ↦ by
        rw [Set.uIcc_of_le ht.1.le] at hs
        exact ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2, ht.2]⟩
    have hexp : HasDerivAt (fun x ↦ Real.exp (-∫ s in (0 : ℝ)..x, k s))
        (-k t * Real.exp (-∫ s in (0 : ℝ)..t, k s)) t :=
      (HasDerivAt.neg (intervalIntegral.integral_hasDerivAt_right hint
        (hk_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht')
        ((hk_cont t ht').continuousAt (isOpen_Ioo.mem_nhds ht')))).exp.congr_deriv (by
        rw [show ((-fun x ↦ ∫ s in (0 : ℝ)..x, k s) t) = -(∫ s in (0 : ℝ)..t, k s) from rfl]; ring)
    exact (hB.mul hexp).congr_deriv (by ring)
  have hsub : Set.Icc 0 θ ⊆ Set.Ioo (-Real.pi) Real.pi := fun _ ht ↦
    ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, hθ.2]⟩
  have hF_cont : ContinuousOn F (Set.Icc 0 θ) := by
    have hϕ_cont := (continuousOn_pruferPhase_Ioo hβ hm).mono hsub
    have hk_int_θ : IntervalIntegrable k volume 0 θ :=
      ContinuousOn.intervalIntegrable (hk_cont.mono fun s hs ↦ by
        rw [Set.uIcc_of_le hθ.1] at hs; exact hsub hs)
    exact ((((continuousOn_radauAngular_Ioo β m).mono hsub).mul
        (Real.continuous_sin.comp_continuousOn hϕ_cont)).add
      ((((continuousOn_deriv_radauAngular_Ioo β m).mono hsub).div_const ω).mul
        (Real.continuous_cos.comp_continuousOn hϕ_cont))).mul
      (Real.continuous_exp.comp_continuousOn
        ((intervalIntegral.continuousOn_primitive_interval' hk_int_θ Set.left_mem_uIcc).mono
          (by rw [Set.uIcc_of_le hθ.1])).neg)
  have hF_diff : DifferentiableOn ℝ F (interior (Set.Icc 0 θ)) := fun t ht ↦ by
    rw [interior_Icc] at ht
    exact (hF_deriv t ⟨ht.1, lt_trans ht.2 hθ.2⟩).differentiableAt.differentiableWithinAt
  have hconst : F θ = F 0 := le_antisymm
    (antitoneOn_of_deriv_nonpos (convex_Icc 0 θ) hF_cont hF_diff (fun t ht ↦ by
      rw [interior_Icc] at ht; exact (hF_deriv t ⟨ht.1, lt_trans ht.2 hθ.2⟩).deriv.le)
      (Set.left_mem_Icc.mpr hθ.1) (Set.right_mem_Icc.mpr hθ.1) hθ.1)
    (monotoneOn_of_deriv_nonneg (convex_Icc 0 θ) hF_cont hF_diff (fun t ht ↦ by
      rw [interior_Icc] at ht; exact (hF_deriv t ⟨ht.1, lt_trans ht.2 hθ.2⟩).deriv.ge)
      (Set.left_mem_Icc.mpr hθ.1) (Set.right_mem_Icc.mpr hθ.1) hθ.1)
  rw [show F 0 = 0 by simp [F, B]] at hconst
  exact (mul_eq_zero.mp hconst).resolve_right (Real.exp_ne_zero _)
/-- Prüfer amplitude representation `Y_m(θ) = r_m(θ) cos ϕ_m(θ)` on `[0, π)`. -/
theorem radauAngular_eq_radauRadius_mul_cos {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 Real.pi) :
    radauAngular β m θ = radauRadius β m θ * Real.cos (pruferPhase β m θ) := by
  let ω := radauFreq β m
  let A : ℝ → ℝ := fun t ↦
    radauAngular β m t * Real.cos (pruferPhase β m t) -
      deriv (radauAngular β m) t / ω * Real.sin (pruferPhase β m t)
  have hA_sq : ∀ {t : ℝ}, t ∈ Set.Ico 0 Real.pi → A t ^ 2 = radauRadius β m t ^ 2 := by
    intro t ht
    rw [radauRadius_def, Real.sq_sqrt (add_nonneg (sq_nonneg _)
      (div_nonneg (sq_nonneg _) (sq_nonneg _)))]
    have hB_sq : (radauAngular β m t * Real.sin (pruferPhase β m t) +
        deriv (radauAngular β m) t / ω * Real.cos (pruferPhase β m t)) ^ 2 = 0 := by
      rw [prufer_orth_component_eq_zero hβ hm ht]; norm_num
    dsimp only [A, ω] at hB_sq ⊢
    linear_combination -hB_sq +
      (radauAngular β m t ^ 2 + (deriv (radauAngular β m) t / radauFreq β m) ^ 2) *
        Real.sin_sq_add_cos_sq (pruferPhase β m t) -
      (by ring : (deriv (radauAngular β m) t / radauFreq β m) ^ 2 -
        deriv (radauAngular β m) t ^ 2 / radauFreq β m ^ 2 = 0)
  have hA_pos : 0 < A θ := by
    have hAne : ∀ t ∈ Set.Icc 0 θ, A t ≠ 0 := fun t ht hAt0 ↦ by
      have ht' : t ∈ Set.Ico 0 Real.pi := ⟨ht.1, lt_of_le_of_lt ht.2 hθ.2⟩
      have hsq := hA_sq ht'; rw [hAt0, zero_pow two_ne_zero] at hsq
      exact (radauRadius_pos hβ hm ht').ne' (sq_eq_zero_iff.mp hsq.symm)
    have hsub : Set.Icc 0 θ ⊆ Set.Ioo (-Real.pi) Real.pi := fun _ ht ↦
      ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, hθ.2]⟩
    have hϕ_cont := (continuousOn_pruferPhase_Ioo hβ hm).mono hsub
    have hA_cont : ContinuousOn A (Set.Icc 0 θ) :=
      (((continuousOn_radauAngular_Ioo β m).mono hsub).mul
          (Real.continuous_cos.comp_continuousOn hϕ_cont)).sub
        ((((continuousOn_deriv_radauAngular_Ioo β m).mono hsub).div_const ω).mul
          (Real.continuous_sin.comp_continuousOn hϕ_cont))
    by_contra hle; push Not at hle
    obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' hθ.1 hA_cont
      ⟨(lt_of_le_of_ne hle (hAne θ (Set.right_mem_Icc.mpr hθ.1))).le, by simp [A]⟩
    exact hAne c hc_mem hc0
  rw [← (by nlinarith [radauRadius_pos hβ hm hθ, hA_sq hθ] : A θ = radauRadius β m θ)]
  dsimp only [A]
  linear_combination Real.sin (pruferPhase β m θ) * prufer_orth_component_eq_zero hβ hm hθ -
    radauAngular β m θ * Real.sin_sq_add_cos_sq (pruferPhase β m θ)
/-- Prüfer velocity representation `Y_m'(θ) = -ω_m r_m(θ) sin ϕ_m(θ)` on `[0, π)`. -/
theorem deriv_radauAngular_eq_neg_mul_sin {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 Real.pi) :
    deriv (radauAngular β m) θ =
      -radauFreq β m * radauRadius β m θ * Real.sin (pruferPhase β m θ) := by
  have hω : radauFreq β m ≠ 0 := (radauFreq_pos hβ hm).ne'
  have hB0 := prufer_orth_component_eq_zero hβ hm hθ
  have hY := radauAngular_eq_radauRadius_mul_cos hβ hm hθ
  rcases eq_or_ne (Real.cos (pruferPhase β m θ)) 0 with hcos0 | hcos_ne
  · have hsc := Real.sin_sq_add_cos_sq (pruferPhase β m θ)
    rw [hcos0, zero_pow two_ne_zero, add_zero] at hsc
    rw [hcos0, mul_zero, add_zero, mul_eq_zero] at hB0
    have hsin_ne : Real.sin (pruferPhase β m θ) ≠ 0 := fun hs0 ↦ by rw [hs0] at hsc; norm_num at hsc
    have hY0 : radauAngular β m θ = 0 := hB0.resolve_right hsin_ne
    have hr_sq : radauRadius β m θ ^ 2 = deriv (radauAngular β m) θ ^ 2 / radauFreq β m ^ 2 := by
      rw [radauRadius_def, Real.sq_sqrt (add_nonneg (sq_nonneg _)
        (div_nonneg (sq_nonneg _) (sq_nonneg _))), hY0]; ring
    have hd_sq : deriv (radauAngular β m) θ ^ 2 =
        (-radauFreq β m * radauRadius β m θ * Real.sin (pruferPhase β m θ)) ^ 2 := by
      calc deriv (radauAngular β m) θ ^ 2
        _ = radauFreq β m ^ 2 * radauRadius β m θ ^ 2 * Real.sin (pruferPhase β m θ) ^ 2 := by
            rw [hr_sq, hsc]; field_simp [hω]
        _ = (-radauFreq β m * radauRadius β m θ * Real.sin (pruferPhase β m θ)) ^ 2 := by ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd_sq with heq | hneg
    · exact heq
    · exfalso
      have hθ0 : θ ≠ 0 := by rintro rfl; simp at hcos0
      have hθIoo : θ ∈ Set.Ioo 0 Real.pi := ⟨lt_of_le_of_ne hθ.1 hθ0.symm, hθ.2⟩
      have hθ' : θ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [hθIoo.1, Real.pi_pos], hθ.2⟩
      have hev : radauAngular β m =ᶠ[𝓝 θ]
          (radauRadius β m * fun t ↦ Real.cos (pruferPhase β m t)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hθIoo] with t ht
        exact radauAngular_eq_radauRadius_mul_cos hβ hm ⟨ht.1.le, ht.2⟩
      have hd_eq := (((hasDerivAt_radauRadius hβ hm hθIoo).mul
        (hasDerivAt_pruferPhase hβ hm hθ').cos).congr_of_eventuallyEq hev).unique
        (hasDerivAt_radauAngular_at β m hθ')
      rw [hcos0, mul_zero, zero_add,
        show pruferIntegrand β m θ = radauFreq β m by simp [pruferIntegrand_def, hY0],
        hneg] at hd_eq
      exact hsin_ne ((mul_eq_zero.mp (by linarith :
        radauRadius β m θ * radauFreq β m * Real.sin (pruferPhase β m θ) = 0)).resolve_left
        (mul_ne_zero (radauRadius_pos hβ hm hθ).ne' hω))
  · apply mul_right_cancel₀ hcos_ne
    have : deriv (radauAngular β m) θ / radauFreq β m * Real.cos (pruferPhase β m θ) =
        -(radauRadius β m θ * Real.cos (pruferPhase β m θ)) * Real.sin (pruferPhase β m θ) := by
      rw [← hY]; linarith
    field_simp [hω] at this ⊢; linarith
private lemma sin_mul_cos_pruferPhase {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 Real.pi) :
    Real.sin (pruferPhase β m θ) * Real.cos (pruferPhase β m θ) =
      -radauFreq β m * radauAngular β m θ * deriv (radauAngular β m) θ /
        (radauFreq β m ^ 2 * radauAngular β m θ ^ 2 + deriv (radauAngular β m) θ ^ 2) := by
  have hω : radauFreq β m ≠ 0 := (radauFreq_pos hβ hm).ne'
  have hr : radauRadius β m θ ≠ 0 := (radauRadius_pos hβ hm hθ).ne'
  rw [show radauFreq β m ^ 2 * radauAngular β m θ ^ 2 + deriv (radauAngular β m) θ ^ 2 =
      radauFreq β m ^ 2 * radauRadius β m θ ^ 2 by
    rw [radauRadius_def, Real.sq_sqrt (add_nonneg (sq_nonneg _)
      (div_nonneg (sq_nonneg _) (sq_nonneg _)))]; field_simp [hω],
    radauAngular_eq_radauRadius_mul_cos hβ hm hθ,
    deriv_radauAngular_eq_neg_mul_sin hβ hm hθ]
  field_simp [hω, hr]
/-- Prüfer phase ODE on `(0, π)`: `ϕ_m'(θ) = ω_m - H_β(θ) sin ϕ_m(θ) cos ϕ_m(θ)`. -/
theorem deriv_pruferPhase_eq {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    deriv (pruferPhase β m) θ =
      radauFreq β m - radauDamping β θ * Real.sin (pruferPhase β m θ) *
        Real.cos (pruferPhase β m θ) := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hden : radauFreq β m ^ 2 * radauAngular β m θ ^ 2 + deriv (radauAngular β m) θ ^ 2 ≠ 0 :=
    (pruferDenom_pos hβ hm ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).ne'
  rw [(hasDerivAt_pruferPhase hβ hm ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).deriv,
    pruferIntegrand_def, mul_assoc (radauDamping β θ),
    sin_mul_cos_pruferPhase hβ hm ⟨hθ.1.le, hθ.2⟩,
    (hasDerivAt_radauAngular β m ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).deriv, radauDamping_def]
  field_simp [hsin, hden]; ring
/-- Prüfer amplitude log-derivative on `(0, π)`: `r_m'(θ) / r_m(θ) = -H_β(θ) sin^2 ϕ_m(θ)`. -/
theorem deriv_radauRadius_div {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    deriv (radauRadius β m) θ / radauRadius β m θ =
      -radauDamping β θ * Real.sin (pruferPhase β m θ) ^ 2 := by
  have hω : radauFreq β m ≠ 0 := (radauFreq_pos hβ hm).ne'
  have hr : radauRadius β m θ ≠ 0 := (radauRadius_pos hβ hm ⟨hθ.1.le, hθ.2⟩).ne'
  rw [(hasDerivAt_radauRadius hβ hm hθ).deriv,
    deriv_radauAngular_eq_neg_mul_sin hβ hm ⟨hθ.1.le, hθ.2⟩]
  field_simp [hω, hr]
end PruferAmplitudeAndPhase
section PhaseMonotonicity
private def pruferRatio (β : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  pruferIntegrand β m θ / radauFreq β m
private lemma pruferRatio_zero {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    pruferRatio β m 0 = 1 / 2 := by
  simp only [pruferRatio, pruferIntegrand_def, Real.cos_zero, mul_one, radauAngular_zero,
    one_pow, deriv_radauAngular_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, deriv_jacobiRadau_one hβ hm]
  field_simp [(radauFreq_pos hβ hm).ne']; ring
private def radauAngularRatio (β : ℝ) (m : ℕ) (ε : ℝ) : ℝ :=
  radauAngular β m (Real.pi - ε) / ε ^ radauRho β
private def derivRadauAngularRatio (β : ℝ) (m : ℕ) (ε : ℝ) : ℝ :=
  deriv (radauAngular β m) (Real.pi - ε) / ε ^ (radauRho β - 1)
private lemma rpow_radauRho_eq_mul {ε : ℝ} (hε : 0 < ε) (β : ℝ) :
    ε ^ radauRho β = ε * ε ^ (radauRho β - 1) := by
  nth_rw 1 [show radauRho β = 1 + (radauRho β - 1) by ring]
  rw [Real.rpow_add hε, Real.rpow_one]
private lemma isBigO_rpow_inv {r : ℝ} :
    (fun ε : ℝ ↦ (ε ^ r)⁻¹) =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ (-r)) := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg (Set.mem_Ioi.mp hε).le, one_mul]
private lemma isBigO_radauAngular_div_rpow (β : ℝ) (m : ℕ) :
    (fun ε : ℝ ↦ radauAngularRatio β m ε - radauRightConst β m)
      =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ 2) := by
  refine ((isBigO_radauAngular_pi_sub β m).mul (isBigO_rpow_inv (r := radauRho β))).congr'
    ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    dsimp only [radauAngularRatio]
    rw [sub_mul, div_eq_mul_inv, mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hε) _).ne', mul_one]
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.rpow_natCast ε 2,
      ← Real.rpow_add (Set.mem_Ioi.mp hε),
      show radauRho β + ((2 : ℕ) : ℝ) + -radauRho β = ((2 : ℕ) : ℝ) by ring]
private lemma isBigO_deriv_radauAngular_div_rpow (β : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (fun ε : ℝ ↦ derivRadauAngularRatio β m ε - (-radauRho β * radauRightConst β m))
      =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ 2) := by
  refine ((isBigO_deriv_radauAngular_pi_sub β hm).mul
    (isBigO_rpow_inv (r := radauRho β - 1))).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    dsimp only [derivRadauAngularRatio]
    rw [sub_mul, div_eq_mul_inv, mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hε) _).ne', mul_one]
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_add (Set.mem_Ioi.mp hε),
      show radauRho β + 1 + -(radauRho β - 1) = ((2 : ℕ) : ℝ) by ring]
private lemma tendsto_radauAngularRatio (β : ℝ) (m : ℕ) :
    Tendsto (radauAngularRatio β m) (𝓝[>] 0) (𝓝 (radauRightConst β m)) := by
  simpa using ((isBigO_radauAngular_div_rpow β m).trans_tendsto
    (by simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)).add_const
    (radauRightConst β m)
private lemma tendsto_derivRadauAngularRatio (β : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (derivRadauAngularRatio β m) (𝓝[>] 0) (𝓝 (-radauRho β * radauRightConst β m)) := by
  simpa using ((isBigO_deriv_radauAngular_div_rpow β hm).trans_tendsto
    (by simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)).add_const
    (-radauRho β * radauRightConst β m)
private lemma tendsto_pruferRatio_nhdsLT_pi {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (pruferRatio β m) (𝓝[<] Real.pi) (𝓝 (1 / (2 * (β + 1)))) := by
  have hω : radauFreq β m ≠ 0 := (radauFreq_pos hβ hm).ne'
  have hρ : radauRho β ≠ 0 := (radauRho_pos hβ).ne'
  have hC : radauRightConst β m ≠ 0 := radauRightConst_ne_zero hβ m
  have hAY := tendsto_radauAngularRatio β m
  have hAdY := tendsto_derivRadauAngularRatio β hm
  have hsin_div : Tendsto (fun ε : ℝ ↦ ε / Real.sin ε) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun ε : ℝ ↦ Real.sin ε / ε) (𝓝[≠] 0) (𝓝 1) := by
      simpa [smul_eq_mul, div_eq_inv_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simpa [inv_div, inv_one] using
      (h0.mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))).inv₀ one_ne_zero
  have hH_tend :
      Tendsto (fun ε : ℝ ↦ radauDamping β (Real.pi - ε) * ε) (𝓝[>] 0) (𝓝 (2 * β + 1)) := by
    have hcos : Tendsto (fun ε : ℝ ↦ β + 1 + β * Real.cos ε) (𝓝[>] 0) (𝓝 (2 * β + 1)) := by
      have h0 := (tendsto_const_nhds (x := β + 1)).add
        ((tendsto_const_nhds (x := β)).mul (Real.continuous_cos.tendsto 0))
      rw [Real.cos_zero, show β + 1 + β * 1 = 2 * β + 1 by ring] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine (by simpa only [mul_one] using hcos.mul hsin_div :
      Tendsto (fun ε : ℝ ↦ (β + 1 + β * Real.cos ε) * (ε / Real.sin ε)) (𝓝[>] 0)
        (𝓝 (2 * β + 1))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε _
    rw [radauDamping_def, Real.cos_pi_sub, Real.sin_pi_sub]; ring
  have hden_lim : radauFreq β m ^ 2 * 0 ^ 2 * radauRightConst β m ^ 2 +
      (-radauRho β * radauRightConst β m) ^ 2 ≠ 0 := by
    rw [zero_pow two_ne_zero, mul_zero, zero_mul, zero_add]
    exact pow_ne_zero 2 (mul_ne_zero (neg_ne_zero.mpr hρ) hC)
  have hraw := (tendsto_const_nhds (x := (1 : ℝ))).sub ((hH_tend.div_const (radauFreq β m)).mul
    ((((tendsto_const_nhds (x := -radauFreq β m)).mul hAY).mul hAdY).div
      ((((tendsto_const_nhds (x := radauFreq β m ^ 2)).mul
          ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2)).mul
        (hAY.pow 2)).add (hAdY.pow 2)) hden_lim))
  rw [show 1 - (2 * β + 1) / radauFreq β m *
      (-radauFreq β m * radauRightConst β m * (-radauRho β * radauRightConst β m) /
        (radauFreq β m ^ 2 * 0 ^ 2 * radauRightConst β m ^ 2 +
          (-radauRho β * radauRightConst β m) ^ 2)) = 1 / (2 * (β + 1)) by
    rw [radauRho_def]; field_simp [hω, hC, show β + 1 ≠ 0 by linarith]; ring] at hraw
  have hG_sub :
      Tendsto (fun ε : ℝ ↦ pruferRatio β m (Real.pi - ε)) (𝓝[>] 0) (𝓝 (1 / (2 * (β + 1)))) := by
    refine hraw.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    have hp1 : ε ^ (radauRho β - 1) ≠ 0 := (Real.rpow_pos_of_pos hε.1 _).ne'
    have hpi_sub : Real.pi - ε ∈ Set.Ioo 0 Real.pi := ⟨sub_pos.mpr hε.2, by linarith [hε.1]⟩
    have hden_ne : radauFreq β m ^ 2 * radauAngular β m (Real.pi - ε) ^ 2 +
        deriv (radauAngular β m) (Real.pi - ε) ^ 2 ≠ 0 :=
      (pruferDenom_pos hβ hm ⟨by linarith [hpi_sub.1, Real.pi_pos], hpi_sub.2⟩).ne'
    have hd := deriv_pruferPhase_eq hβ hm hpi_sub
    rw [(hasDerivAt_pruferPhase hβ hm
      ⟨by linarith [hpi_sub.1, Real.pi_pos], hpi_sub.2⟩).deriv] at hd
    dsimp only [pruferRatio, radauAngularRatio, derivRadauAngularRatio, Pi.div_apply, id_eq]
    rw [hd, mul_assoc (radauDamping β (Real.pi - ε)),
      sin_mul_cos_pruferPhase hβ hm ⟨hpi_sub.1.le, hpi_sub.2⟩, rpow_radauRho_eq_mul hε.1 β]
    field_simp [hω, hε.1.ne', hp1, hden_ne]
  simpa only [Function.comp_def, sub_sub_cancel] using hG_sub.comp tendsto_pi_sub_nhdsLT_pi
private lemma hasDerivAt_radauDamping (β : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (radauDamping β) ((β - (β + 1) * Real.cos θ) / Real.sin θ ^ 2) θ := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  refine ((by simpa [mul_neg, sub_neg_eq_add] using
      ((Real.hasDerivAt_cos θ).const_mul β).const_sub (β + 1) :
    HasDerivAt (fun t : ℝ ↦ β + 1 - β * Real.cos t) (β * Real.sin θ) θ).div
      (Real.hasDerivAt_sin θ) hsin).congr_deriv ?_
  field_simp [hsin]; linear_combination β * Real.sin_sq_add_cos_sq θ
private lemma radauDamping_eq_half_angle (β : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    radauDamping β θ = (1 + (2 * β + 1) * Real.tan (θ / 2) ^ 2) / (2 * Real.tan (θ / 2)) := by
  have hcos_ne : Real.cos (θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩).ne'
  have hsin_ne : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2, Real.pi_pos])).ne'
  have hcos2 : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have hc := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at hc
    linear_combination hc + Real.sin_sq_add_cos_sq (θ / 2)
  rw [radauDamping_def, Real.tan_eq_sin_div_cos,
    show Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) by
      simpa [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2), hcos2]
  field_simp [hcos_ne, hsin_ne]; linear_combination -(β + 1) * Real.sin_sq_add_cos_sq (θ / 2)
private lemma pruferRatio_eq_one_sub {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 Real.pi) :
    pruferRatio β m t =
      1 - radauDamping β t / radauFreq β m *
        (Real.sin (pruferPhase β m t) * Real.cos (pruferPhase β m t)) := by
  have hdeq := deriv_pruferPhase_eq hβ hm ht
  rw [(hasDerivAt_pruferPhase hβ hm ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩).deriv] at hdeq
  dsimp only [pruferRatio]; rw [hdeq]; field_simp [(radauFreq_pos hβ hm).ne']
private lemma hasDerivAt_pruferRatio_of_eq_zero {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (hG0 : pruferRatio β m θ₀ = 0) :
    HasDerivAt (pruferRatio β m) (-deriv (radauDamping β) θ₀ / radauDamping β θ₀) θ₀ := by
  have hβ1 : -1 < β := by linarith
  have hω : radauFreq β m ≠ 0 := (radauFreq_pos hβ1 hm).ne'
  have hH_pos : 0 < radauDamping β θ₀ := radauDamping_pos (by linarith) hθ₀
  have hϕ := hasDerivAt_pruferPhase hβ1 hm ⟨by linarith [hθ₀.1, Real.pi_pos], hθ₀.2⟩
  have hH := hasDerivAt_radauDamping β hθ₀
  have hsc_d : HasDerivAt (fun t ↦ Real.sin (pruferPhase β m t) * Real.cos (pruferPhase β m t))
      ((Real.cos (pruferPhase β m θ₀) ^ 2 - Real.sin (pruferPhase β m θ₀) ^ 2) *
        pruferIntegrand β m θ₀) θ₀ :=
    (hϕ.sin.mul hϕ.cos).congr_deriv (by ring)
  have hd : HasDerivAt
      (fun t ↦ 1 - radauDamping β t / radauFreq β m *
        (Real.sin (pruferPhase β m t) * Real.cos (pruferPhase β m t)))
      (-(deriv (radauDamping β) θ₀ / radauFreq β m *
          (Real.sin (pruferPhase β m θ₀) * Real.cos (pruferPhase β m θ₀)) +
        radauDamping β θ₀ / radauFreq β m *
          ((Real.cos (pruferPhase β m θ₀) ^ 2 - Real.sin (pruferPhase β m θ₀) ^ 2) *
            pruferIntegrand β m θ₀))) θ₀ :=
    (((hH.div_const (radauFreq β m)).mul hsc_d).const_sub 1).congr_deriv (by rw [hH.deriv])
  have hev : pruferRatio β m =ᶠ[𝓝 θ₀]
      fun t ↦ 1 - radauDamping β t / radauFreq β m *
        (Real.sin (pruferPhase β m t) * Real.cos (pruferPhase β m t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ₀] with t ht using pruferRatio_eq_one_sub hβ1 hm ht
  have hI0 : pruferIntegrand β m θ₀ = 0 := (div_eq_zero_iff.mp hG0).resolve_right hω
  have hsc0 : Real.sin (pruferPhase β m θ₀) * Real.cos (pruferPhase β m θ₀) =
      radauFreq β m / radauDamping β θ₀ := by
    have hG_eq := pruferRatio_eq_one_sub hβ1 hm hθ₀
    rw [hG0] at hG_eq; field_simp [hω, hH_pos.ne'] at hG_eq ⊢; linarith
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hI0, hsc0, hH.deriv]; field_simp [hω, hH_pos.ne']; ring
private lemma deriv_le_zero_of_pos_left {f : ℝ → ℝ} {θ₀ c : ℝ} (hθ₀ : 0 < θ₀)
    (hf : HasDerivAt f c θ₀) (hf0 : f θ₀ = 0) (hpos : ∀ x ∈ Set.Ico 0 θ₀, 0 < f x) : c ≤ 0 := by
  refine le_of_tendsto_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono _ fun _ hx ↦ ne_of_lt (Set.mem_Iio.mp hx))) tendsto_const_nhds ?_
  filter_upwards [Ioo_mem_nhdsLT hθ₀] with x hx
  rw [slope_def_field, hf0, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hpos x ⟨hx.1.le, hx.2⟩).le (sub_nonpos.mpr hx.2.le)
private lemma zero_le_deriv_of_pos_right {f : ℝ → ℝ} {θ₀ θ₂ c : ℝ} (hlt : θ₀ < θ₂)
    (hf : HasDerivAt f c θ₀) (hf0 : f θ₀ = 0) (hpos : ∀ x ∈ Set.Ioc θ₀ θ₂, 0 < f x) : 0 ≤ c := by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ((hasDerivAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))) ?_
  filter_upwards [Ioo_mem_nhdsGT hlt] with x hx
  rw [slope_def_field, hf0, sub_zero]
  exact div_nonneg (hpos x ⟨hx.1, hx.2.le⟩).le (sub_nonneg.mpr hx.1.le)
/-- **Strict monotonicity of the Prüfer phase** (`\ref{lem:phase-monotonicity}`):
for `-1 / 3 ≤ β`, `1 ≤ m`, and `θ ∈ (0, π)`, `0 < ϕ_m'(θ)`. -/
theorem deriv_pruferPhase_pos {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < deriv (pruferPhase β m) θ := by
  have hβ1 : -1 < β := by linarith
  have hβ2 : -1 / 2 ≤ β := by linarith
  have hω_pos : 0 < radauFreq β m := radauFreq_pos hβ1 hm
  rw [(hasDerivAt_pruferPhase hβ1 hm ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).deriv]
  suffices hG : 0 < pruferRatio β m θ by
    dsimp only [pruferRatio] at hG; exact (div_pos_iff_of_pos_right hω_pos).mp hG
  set a : ℝ := 2 * β + 1
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  let tstar : ℝ := (Real.sqrt a)⁻¹
  let θstar : ℝ := 2 * Real.arctan tstar
  have hθstar_mem : θstar ∈ Set.Ioo 0 Real.pi :=
    ⟨by dsimp only [θstar, tstar]; positivity,
     by dsimp only [θstar]; linarith [Real.arctan_lt_pi_div_two tstar]⟩
  have htan_star : Real.tan (θstar / 2) = tstar := by
    dsimp only [θstar]; rw [mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]
  have ha_tstar : a * tstar ^ 2 = 1 := by
    dsimp only [tstar]; rw [inv_pow, Real.sq_sqrt ha_pos.le, mul_inv_cancel₀ ha_pos.ne']
  have hH_star : radauDamping β θstar = Real.sqrt a := by
    rw [radauDamping_eq_half_angle β hθstar_mem, htan_star]
    change (1 + a * tstar ^ 2) / (2 * tstar) = Real.sqrt a
    rw [ha_tstar]; dsimp only [tstar]; field_simp [(Real.sqrt_pos.mpr ha_pos).ne']; ring
  have hcos_star : Real.cos θstar = β / (β + 1) := by
    have hcos_ne : Real.cos (θstar / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθstar_mem.1, Real.pi_pos], by linarith [hθstar_mem.2]⟩).ne'
    have hsc := Real.sin_sq_add_cos_sq (θstar / 2)
    rw [show Real.sin (θstar / 2) = tstar * Real.cos (θstar / 2) by
      rw [← htan_star, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_ne]] at hsc
    have h1t : 1 + tstar ^ 2 ≠ 0 := by positivity
    have hcos_sq : Real.cos (θstar / 2) ^ 2 = (1 + tstar ^ 2)⁻¹ := by
      apply mul_right_cancel₀ h1t; rw [inv_mul_cancel₀ h1t]; linear_combination hsc
    rw [show Real.cos θstar = 2 * Real.cos (θstar / 2) ^ 2 - 1 by
      simpa [show 2 * (θstar / 2) = θstar by ring] using Real.cos_two_mul (θstar / 2), hcos_sq]
    field_simp [h1t, (by linarith : β + 1 ≠ 0)]; dsimp only [a] at ha_tstar
    linear_combination -ha_tstar
  have hG_star : 0 < pruferRatio β m θstar := by
    have hsc_le : Real.sin (pruferPhase β m θstar) * Real.cos (pruferPhase β m θstar) ≤ 1 / 2 := by
      have h2 := Real.sin_le_one (2 * pruferPhase β m θstar); rw [Real.sin_two_mul] at h2; linarith
    have h4ω : a < 4 * radauFreq β m ^ 2 := by
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
      rw [radauFreq_sq hβ1 m]
      have := mul_le_mul_of_nonneg_right hmR (by linarith : 0 ≤ (m : ℝ) + β)
      dsimp only [a]; linarith
    have hsqrt_lt : Real.sqrt a < 2 * radauFreq β m := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * radauFreq β m)]
      exact Real.sqrt_lt_sqrt ha_pos.le (by nlinarith)
    rw [pruferRatio_eq_one_sub hβ1 hm hθstar_mem, hH_star]
    have := mul_le_mul_of_nonneg_left hsc_le (div_nonneg (Real.sqrt_nonneg a) hω_pos.le)
    have : Real.sqrt a / (2 * radauFreq β m) < 1 := (div_lt_one (by positivity)).mpr hsqrt_lt
    linarith [show Real.sqrt a / radauFreq β m * (1 / 2) =
      Real.sqrt a / (2 * radauFreq β m) by ring]
  have hG_cont : ContinuousOn (pruferRatio β m) (Set.Ioo (-Real.pi) Real.pi) :=
    (continuousOn_pruferIntegrand_Ioo hβ1 hm).div_const _
  rcases lt_trichotomy θ θstar with hlt | rfl | hgt
  · by_contra hle; push Not at hle
    let Z : Set ℝ := Set.Icc 0 θ ∩ pruferRatio β m ⁻¹' {0}
    have hsub : Set.Icc 0 θ ⊆ Set.Ioo (-Real.pi) Real.pi := fun _ hx ↦
      ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, hθ.2]⟩
    have hZ_bdd : BddBelow Z := ⟨0, fun _ hx ↦ hx.1.1⟩
    obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' hθ.1.le (hG_cont.mono hsub)
      ⟨hle, by rw [pruferRatio_zero hβ1 hm]; norm_num⟩
    have hθ₀_mem : sInf Z ∈ Z :=
      ((hG_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csInf_mem
        ⟨c, hc_mem, hc0⟩ hZ_bdd
    set θ₀ := sInf Z
    have hθ₀_pos : 0 < θ₀ := lt_of_le_of_ne hθ₀_mem.1.1 fun h0 ↦ by
      have hG0 : pruferRatio β m θ₀ = 0 := hθ₀_mem.2
      rw [← h0, pruferRatio_zero hβ1 hm] at hG0; norm_num at hG0
    have hθ₀_Ioo : θ₀ ∈ Set.Ioo 0 Real.pi := ⟨hθ₀_pos, lt_of_le_of_lt hθ₀_mem.1.2 hθ.2⟩
    have hderiv_le := deriv_le_zero_of_pos_left hθ₀_pos
      (hasDerivAt_pruferRatio_of_eq_zero hβ hm hθ₀_Ioo hθ₀_mem.2) hθ₀_mem.2 fun x hx ↦ by
        by_contra hx_le; push Not at hx_le
        obtain ⟨d, hd_mem, hd0⟩ := intermediate_value_Icc' hx.1
          (hG_cont.mono fun _ hy ↦ ⟨by linarith [hy.1, Real.pi_pos],
            by linarith [hy.2, hx.2, hθ₀_Ioo.2]⟩) ⟨hx_le, by rw [pruferRatio_zero hβ1 hm]; norm_num⟩
        linarith [csInf_le hZ_bdd (⟨⟨hd_mem.1, le_trans hd_mem.2 (le_trans hx.2.le hθ₀_mem.1.2)⟩,
          hd0⟩ : d ∈ Z), hd_mem.2, hx.2]
    have hH'_neg : deriv (radauDamping β) θ₀ < 0 := by
      rw [(hasDerivAt_radauDamping β hθ₀_Ioo).deriv]
      refine div_neg_of_neg_of_pos ?_
        (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ₀_Ioo.1 hθ₀_Ioo.2))
      have hcos_gt := Real.strictAntiOn_cos ⟨hθ₀_Ioo.1.le, hθ₀_Ioo.2.le⟩
        ⟨hθstar_mem.1.le, hθstar_mem.2.le⟩ (lt_of_le_of_lt hθ₀_mem.1.2 hlt)
      rw [hcos_star] at hcos_gt
      have := (div_lt_iff₀ (by linarith : 0 < β + 1)).mp hcos_gt; linarith
    have := div_pos (neg_pos.mpr hH'_neg) (radauDamping_pos hβ2 hθ₀_Ioo); linarith
  · exact hG_star
  · by_contra hle; push Not at hle
    obtain ⟨θ₂, hGθ₂, hθ₂_mem⟩ := (((tendsto_pruferRatio_nhdsLT_pi hβ1 hm).eventually
      (Ioi_mem_nhds (div_pos zero_lt_one (by linarith)))).and (Ioo_mem_nhdsLT hθ.2)).exists
    let Z : Set ℝ := Set.Icc θ θ₂ ∩ pruferRatio β m ⁻¹' {0}
    have hsub : Set.Icc θ θ₂ ⊆ Set.Ioo (-Real.pi) Real.pi := fun _ hx ↦
      ⟨by linarith [hx.1, hθ.1, Real.pi_pos], by linarith [hx.2, hθ₂_mem.2]⟩
    have hZ_bdd : BddAbove Z := ⟨θ₂, fun _ hx ↦ hx.1.2⟩
    obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc hθ₂_mem.1.le (hG_cont.mono hsub)
      ⟨hle, hGθ₂.le⟩
    have hθ₀_mem : sSup Z ∈ Z :=
      ((hG_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csSup_mem
        ⟨c, hc_mem, hc0⟩ hZ_bdd
    set θ₀ := sSup Z
    have hθ₀_lt : θ₀ < θ₂ := lt_of_le_of_ne hθ₀_mem.1.2 fun h0 ↦ by
      have hG0 : pruferRatio β m θ₀ = 0 := hθ₀_mem.2; rw [h0] at hG0; linarith [hGθ₂]
    have hθ₀_Ioo : θ₀ ∈ Set.Ioo 0 Real.pi :=
      ⟨lt_of_lt_of_le hθ.1 hθ₀_mem.1.1, lt_trans hθ₀_lt hθ₂_mem.2⟩
    have hderiv_ge := zero_le_deriv_of_pos_right hθ₀_lt
      (hasDerivAt_pruferRatio_of_eq_zero hβ hm hθ₀_Ioo hθ₀_mem.2) hθ₀_mem.2 fun x hx ↦ by
        by_contra hx_le; push Not at hx_le
        obtain ⟨d, hd_mem, hd0⟩ := intermediate_value_Icc hx.2
          (hG_cont.mono fun _ hy ↦ ⟨by linarith [hy.1, hx.1, hθ₀_Ioo.1, Real.pi_pos],
            by linarith [hy.2, hθ₂_mem.2]⟩) ⟨hx_le, hGθ₂.le⟩
        linarith [le_csSup hZ_bdd
          (⟨⟨le_trans hθ₀_mem.1.1 (le_trans hx.1.le hd_mem.1), hd_mem.2⟩, hd0⟩ : d ∈ Z),
          hd_mem.1, hx.1]
    have hH'_pos : 0 < deriv (radauDamping β) θ₀ := by
      rw [(hasDerivAt_radauDamping β hθ₀_Ioo).deriv]
      refine div_pos ?_ (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ₀_Ioo.1 hθ₀_Ioo.2))
      have hcos_lt := Real.strictAntiOn_cos ⟨hθstar_mem.1.le, hθstar_mem.2.le⟩
        ⟨hθ₀_Ioo.1.le, hθ₀_Ioo.2.le⟩ (lt_of_lt_of_le hgt hθ₀_mem.1.1)
      rw [hcos_star] at hcos_lt
      have := (lt_div_iff₀ (by linarith : 0 < β + 1)).mp hcos_lt; linarith
    have := div_neg_of_neg_of_pos (neg_neg_of_pos hH'_pos) (radauDamping_pos hβ2 hθ₀_Ioo)
    linarith
end PhaseMonotonicity
section ExactPhaseRangeAndExtrema
private lemma strictMonoOn_pruferPhase_Ico {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (pruferPhase β m) (Set.Ico 0 Real.pi) :=
  strictMonoOn_of_deriv_pos (convex_Ico 0 Real.pi)
    (fun _ hθ ↦ (hasDerivAt_pruferPhase (by linarith) hm
      ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).continuousAt.continuousWithinAt)
    (fun _ hθ ↦ deriv_pruferPhase_pos hβ hm (by rwa [interior_Ico] at hθ))
private lemma card_interior_zeros_radauAngular {β : ℝ} (hβ : -1 < β) (m : ℕ) :
    ∃ Z : Finset ℝ, Z.card = m - 1 ∧ (∀ θ ∈ Z, θ ∈ Set.Ioo 0 Real.pi) ∧
      ∀ θ ∈ Set.Ioo 0 Real.pi, radauAngular β m θ = 0 ↔ θ ∈ Z := by
  let P := Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)
  let R := P.roots.toFinset
  have hR_Ioo : ∀ r ∈ R, r ∈ Set.Ioo (-1 : ℝ) 1 := fun _ hr ↦
    Polynomial.mem_Ioo_of_mem_roots_jacobiPoly (by norm_num : (-1 : ℝ) < 0) (by linarith)
      (Multiset.mem_toFinset.mp hr)
  refine ⟨R.image Real.arccos, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn fun x hx y hy hxy ↦
      Real.arccos_injOn (Set.Ioo_subset_Icc_self (hR_Ioo x hx))
        (Set.Ioo_subset_Icc_self (hR_Ioo y hy)) hxy]
    exact Polynomial.card_roots_toFinset_jacobiPoly
      (by norm_num : (-1 : ℝ) < 0) (by linarith) (m - 1)
  · intro θ hθ; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hθ
    exact ⟨Real.arccos_pos.mpr (hR_Ioo r hr).2, Real.arccos_lt_pi.mpr (hR_Ioo r hr).1⟩
  · intro θ hθ
    have hθ' : θ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hne : (2 : ℝ) ^ (-β - 1) * (1 + Real.cos θ) ^ (β + 1) ≠ 0 :=
      mul_ne_zero (Real.rpow_pos_of_pos two_pos _).ne'
        (Real.rpow_pos_of_pos (TauCeti.one_add_cos_pos hθ'.1 hθ'.2) _).ne'
    have hPne : P ≠ 0 :=
      Polynomial.jacobiPoly_ne_zero_of_gt_neg_one (by norm_num : (-1 : ℝ) < 0) (β + 1) (m - 1)
    refine ⟨fun hY0 ↦ Finset.mem_image.mpr ⟨Real.cos θ, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hPne).mpr <| by
        rw [radauAngular_def, jacobiRadau_def] at hY0; exact (mul_eq_zero.mp hY0).resolve_left hne),
      Real.arccos_cos hθ.1.le hθ.2.le⟩, fun hmem ↦ ?_⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hmem
    rw [radauAngular_def, jacobiRadau_def,
      Real.cos_arccos (hR_Ioo r hr).1.le (hR_Ioo r hr).2.le,
      (Polynomial.mem_roots hPne).mp (Multiset.mem_toFinset.mp hr), mul_zero]
/-- **Terminal limit of the Prüfer phase** (`\ref{lem:phase-range}`): `lim_{θ ↑ π} ϕ_m(θ) = S_m`. -/
theorem tendsto_pruferPhase_nhdsLT_pi {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (pruferPhase β m) (𝓝[<] Real.pi) (𝓝 (pruferTerminalPhase m)) := by
  have hβ1 : -1 < β := by linarith
  have hω : radauFreq β m ≠ 0 := (radauFreq_pos hβ1 hm).ne'
  have hρ : radauRho β ≠ 0 := (radauRho_pos hβ1).ne'
  have hC : radauRightConst β m ≠ 0 := radauRightConst_ne_zero hβ1 m
  have hmono := strictMonoOn_pruferPhase_Ico hβ hm
  obtain ⟨Z, hZ_card, hZ_sub, hZ_iff⟩ := card_interior_zeros_radauAngular hβ1 m
  have hϕ_cont : ContinuousOn (pruferPhase β m) (Set.Ico 0 Real.pi) := fun _ hθ ↦
    (hasDerivAt_pruferPhase hβ1 hm
      ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).continuousAt.continuousWithinAt
  have hub : ∀ θ ∈ Set.Ico 0 Real.pi, pruferPhase β m θ ≤ pruferTerminalPhase m := by
    intro θ hθ; by_contra hlt; push Not at hlt
    have hθ_pos : 0 < θ := lt_of_le_of_ne hθ.1 fun h0 ↦ by
      rw [← h0, pruferPhase_zero] at hlt; linarith [pruferTerminalPhase_pos hm]
    have hex : ∀ j ∈ Finset.range m, ∃ t ∈ Set.Ioo 0 θ,
        pruferPhase β m t = ((j : ℝ) + 1 / 2) * Real.pi := fun j hj ↦ by
      have hj_le : ((j : ℝ) + 1 / 2) * Real.pi ≤ pruferTerminalPhase m := by
        rw [pruferTerminalPhase_def]
        have : (j : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.mp hj
        nlinarith [Real.pi_pos]
      have hj_pos : 0 < ((j : ℝ) + 1 / 2) * Real.pi := by
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; nlinarith [Real.pi_pos]
      have hivt : ∃ t ∈ Set.Icc 0 θ, pruferPhase β m t = ((j : ℝ) + 1 / 2) * Real.pi :=
        intermediate_value_Icc hθ_pos.le
          (hϕ_cont.mono fun x hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 hθ.2⟩)
          ⟨by rw [pruferPhase_zero]; exact hj_pos.le, by linarith [hj_le, hlt]⟩
      obtain ⟨t, ht_mem, ht_eq⟩ := hivt
      exact ⟨t, ⟨lt_of_le_of_ne ht_mem.1 fun h0 ↦ by rw [← h0, pruferPhase_zero] at ht_eq; linarith,
        lt_of_le_of_ne ht_mem.2 fun h1 ↦ by rw [h1] at ht_eq; linarith⟩, ht_eq⟩
    choose f hf_mem hf_eq using hex
    have hsub : (Finset.range m).attach.image (fun j ↦ f j.1 j.2) ⊆ Z := fun x hx ↦ by
      obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp hx
      refine (hZ_iff _ ⟨(hf_mem j hj).1, lt_trans (hf_mem j hj).2 hθ.2⟩).mp ?_
      rw [radauAngular_eq_radauRadius_mul_cos hβ1 hm
          ⟨(hf_mem j hj).1.le, lt_trans (hf_mem j hj).2 hθ.2⟩, hf_eq j hj,
        show ((j : ℝ) + 1 / 2) * Real.pi = (2 * (j : ℝ) + 1) * Real.pi / 2 by ring,
        Real.cos_eq_zero_iff.mpr ⟨j, by push_cast; ring⟩, mul_zero]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (fun j₁ _ j₂ _ heq ↦ by
      have hval := congrArg (pruferPhase β m) heq
      rw [hf_eq j₁.1 j₁.2, hf_eq j₂.1 j₂.2] at hval
      exact Subtype.ext (Nat.cast_injective (by nlinarith [Real.pi_pos] : (j₁.1 : ℝ) = j₂.1))),
      Finset.card_attach, Finset.card_range, hZ_card] at hcard; omega
  set L := sSup ((pruferPhase β m) '' Set.Ioo 0 Real.pi)
  have hne_img : ((pruferPhase β m) '' Set.Ioo 0 Real.pi).Nonempty :=
    ⟨_, Real.pi / 2, ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩, rfl⟩
  have hbdd_img : BddAbove ((pruferPhase β m) '' Set.Ioo 0 Real.pi) :=
    ⟨pruferTerminalPhase m, by rintro _ ⟨θ, hθ, rfl⟩; exact hub θ ⟨hθ.1.le, hθ.2⟩⟩
  have hL_le : L ≤ pruferTerminalPhase m :=
    csSup_le hne_img (by rintro _ ⟨θ, hθ, rfl⟩; exact hub θ ⟨hθ.1.le, hθ.2⟩)
  have hL_tend : Tendsto (pruferPhase β m) (𝓝[<] Real.pi) (𝓝 L) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨_, ⟨θ₀, hθ₀, rfl⟩, ha_lt⟩ := exists_lt_of_lt_csSup hne_img ha
      filter_upwards [Ioo_mem_nhdsLT hθ₀.2] with θ hθ
      exact lt_trans ha_lt (hmono ⟨hθ₀.1.le, hθ₀.2⟩ ⟨by linarith [hθ₀.1, hθ.1], hθ.2⟩ hθ.1)
    · filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
      exact lt_of_le_of_lt (le_csSup hbdd_img ⟨θ, hθ, rfl⟩) hb
  have hL_gt : ((m : ℝ) - 3 / 2) * Real.pi < L := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · have h0_lt : 0 < pruferPhase β 1 (Real.pi / 2) := by
        rw [← pruferPhase_zero β 1]
        exact hmono ⟨le_rfl, Real.pi_pos⟩ ⟨(half_pos Real.pi_pos).le, half_lt_self Real.pi_pos⟩
          (half_pos Real.pi_pos)
      have := le_csSup hbdd_img ⟨Real.pi / 2, ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩, rfl⟩
      push_cast; nlinarith [Real.pi_pos]
    · by_contra hle; push Not at hle
      have hex_n : ∀ z ∈ Z, ∃ n ∈ Finset.range (m - 2),
          pruferPhase β m z = ((n : ℝ) + 1 / 2) * Real.pi := fun z hz ↦ by
        have hz_Ioo := hZ_sub z hz
        have hY0 : radauAngular β m z = 0 := (hZ_iff z hz_Ioo).mpr hz
        rw [radauAngular_eq_radauRadius_mul_cos hβ1 hm ⟨hz_Ioo.1.le, hz_Ioo.2⟩] at hY0
        obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp
          ((mul_eq_zero.mp hY0).resolve_left (radauRadius_pos hβ1 hm ⟨hz_Ioo.1.le, hz_Ioo.2⟩).ne')
        have hϕ_pos : 0 < pruferPhase β m z := by
          rw [← pruferPhase_zero β m]
          exact hmono ⟨le_rfl, Real.pi_pos⟩ ⟨hz_Ioo.1.le, hz_Ioo.2⟩ hz_Ioo.1
        have hϕ_lt_L : pruferPhase β m z < L := by
          have hmid : (z + Real.pi) / 2 ∈ Set.Ioo 0 Real.pi :=
            ⟨by linarith [hz_Ioo.1, Real.pi_pos], by linarith [hz_Ioo.2]⟩
          exact lt_of_lt_of_le (hmono ⟨hz_Ioo.1.le, hz_Ioo.2⟩ ⟨hmid.1.le, hmid.2⟩
            (by linarith [hz_Ioo.2])) (le_csSup hbdd_img ⟨_, hmid, rfl⟩)
        have hk_nonneg : 0 ≤ k := by
          by_contra hk_neg; push Not at hk_neg
          have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
          nlinarith [Real.pi_pos]
        have hϕ_val : pruferPhase β m z = ((k.toNat : ℝ) + 1 / 2) * Real.pi := by
          have hk_cast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hk_nonneg
          rw [hk, hk_cast]; ring
        refine ⟨k.toNat, Finset.mem_range.mpr ?_, hϕ_val⟩
        rw [hϕ_val] at hϕ_lt_L
        have := Nat.cast_lt.mp (by push_cast; nlinarith [Real.pi_pos] :
          ((k.toNat + 2 : ℕ) : ℝ) < (m : ℝ)); omega
      choose g hg_mem hg_eq using hex_n
      have hcard := Finset.card_le_card (show Z.attach.image (fun z ↦ g z.1 z.2) ⊆
        Finset.range (m - 2) from fun _ hn ↦ by
          obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_image.mp hn; exact hg_mem z hz)
      rw [Finset.card_image_of_injOn (fun z₁ _ z₂ _ heq ↦ by
        have hval := congrArg (fun n : ℕ ↦ ((n : ℝ) + 1 / 2) * Real.pi) heq
        rw [← hg_eq z₁.1 z₁.2, ← hg_eq z₂.1 z₂.2] at hval
        exact Subtype.ext (hmono.injOn ⟨(hZ_sub _ z₁.2).1.le, (hZ_sub _ z₁.2).2⟩
          ⟨(hZ_sub _ z₂.2).1.le, (hZ_sub _ z₂.2).2⟩ hval)),
        Finset.card_attach, hZ_card, Finset.card_range] at hcard; omega
  have hcosL : Real.cos L = 0 := by
    have hlim_ne : -radauRho β * radauRightConst β m ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hρ) hC
    have hev_AdY := (tendsto_derivRadauAngularRatio β hm).eventually (eventually_ne_nhds hlim_ne)
    have hcot_sub : Tendsto (fun ε : ℝ ↦
        Real.cos (pruferPhase β m (Real.pi - ε)) / Real.sin (pruferPhase β m (Real.pi - ε)))
        (𝓝[>] 0) (𝓝 0) := by
      have hlim0 : Tendsto (fun ε : ℝ ↦
          ε * (-radauFreq β m * radauAngularRatio β m ε / derivRadauAngularRatio β m ε))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).mul
          (((tendsto_const_nhds (x := -radauFreq β m)).mul (tendsto_radauAngularRatio β m)).div
            (tendsto_derivRadauAngularRatio β hm) hlim_ne)
      refine hlim0.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos, hev_AdY] with ε hε hAdY_ne
      have hp1 : ε ^ (radauRho β - 1) ≠ 0 := (Real.rpow_pos_of_pos hε.1 _).ne'
      have hpi_sub : Real.pi - ε ∈ Set.Ioo 0 Real.pi := ⟨sub_pos.mpr hε.2, by linarith [hε.1]⟩
      have hsin_ne : Real.sin (pruferPhase β m (Real.pi - ε)) ≠ 0 := fun hs0 ↦ hAdY_ne <| by
        dsimp only [derivRadauAngularRatio]
        rw [deriv_radauAngular_eq_neg_mul_sin hβ1 hm ⟨hpi_sub.1.le, hpi_sub.2⟩, hs0]; simp
      dsimp only [radauAngularRatio, derivRadauAngularRatio]
      rw [radauAngular_eq_radauRadius_mul_cos hβ1 hm ⟨hpi_sub.1.le, hpi_sub.2⟩,
        deriv_radauAngular_eq_neg_mul_sin hβ1 hm ⟨hpi_sub.1.le, hpi_sub.2⟩,
        rpow_radauRho_eq_mul hε.1]
      field_simp [hω, (radauRadius_pos hβ1 hm ⟨hpi_sub.1.le, hpi_sub.2⟩).ne', hsin_ne,
        hε.1.ne', hp1]
    have hcot_θ : Tendsto (fun θ : ℝ ↦
        Real.cos (pruferPhase β m θ) / Real.sin (pruferPhase β m θ)) (𝓝[<] Real.pi) (𝓝 0) := by
      simpa [Function.comp_def, sub_sub_cancel] using hcot_sub.comp tendsto_pi_sub_nhdsLT_pi
    have hprod := hcot_θ.mul ((Real.continuous_sin.tendsto L).comp hL_tend)
    rw [zero_mul] at hprod
    refine tendsto_nhds_unique ((Real.continuous_cos.tendsto L).comp hL_tend) (hprod.congr' ?_)
    filter_upwards [tendsto_pi_sub_nhdsLT_pi.eventually hev_AdY,
      Ioo_mem_nhdsLT Real.pi_pos] with θ hAdY_ne hθ
    exact div_mul_cancel₀ _ fun hs0 ↦ hAdY_ne <| by
      dsimp only [derivRadauAngularRatio]
      rw [sub_sub_cancel, deriv_radauAngular_eq_neg_mul_sin hβ1 hm ⟨hθ.1.le, hθ.2⟩, hs0]; simp
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcosL
  rw [pruferTerminalPhase_def] at hL_le ⊢
  have hk1 : (m : ℤ) - 2 < k := by exact_mod_cast (by nlinarith [Real.pi_pos] : (m : ℝ) - 2 < k)
  have hk2 : k ≤ (m : ℤ) - 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) ≤ m - 1)
  rwa [show L = pruferTerminalPhase m by
    rw [pruferTerminalPhase_def, hk, (by omega : k = (m : ℤ) - 1)]; push_cast; ring] at hL_tend
/-- Continuity of `pruferPhase β m` on `[0, π]` for `-1 / 3 ≤ β` and `1 ≤ m`. -/
theorem continuousOn_pruferPhase_Icc {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (pruferPhase β m) (Set.Icc 0 Real.pi) := by
  intro θ hθ
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · have ht := tendsto_pruferPhase_nhdsLT_pi hβ hm; rw [← pruferPhase_pi β m] at ht
    refine (tendsto_sup.mpr ⟨tendsto_pure_nhds _ _, ht⟩).mono_left ?_
    rw [← nhdsWithin_singleton, ← nhdsWithin_union]
    exact nhdsWithin_mono _ fun _ hx ↦ hx.2.eq_or_lt.imp (by simp) id
  · exact (hasDerivAt_pruferPhase (by linarith) hm
      ⟨by linarith [hθ.1, Real.pi_pos], hlt⟩).continuousAt.continuousWithinAt
/-- Strict monotonicity of `pruferPhase β m` on `[0, π]` for `-1 / 3 ≤ β` and `1 ≤ m`. -/
theorem strictMonoOn_pruferPhase_Icc {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (pruferPhase β m) (Set.Icc 0 Real.pi) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) (continuousOn_pruferPhase_Icc hβ hm)
    fun _ hθ ↦ deriv_pruferPhase_pos hβ hm (by rwa [interior_Icc] at hθ)
/-- Mapping property `pruferPhase β m : [0, π] → [0, S_m]` for `-1 / 3 ≤ β` and `1 ≤ m`. -/
theorem mapsTo_pruferPhase_Icc {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) :
    Set.MapsTo (pruferPhase β m) (Set.Icc 0 Real.pi) (Set.Icc 0 (pruferTerminalPhase m)) := by
  have hmono := strictMonoOn_pruferPhase_Icc hβ hm
  exact fun θ hθ ↦ ⟨by simpa using hmono.monotoneOn ⟨le_rfl, Real.pi_pos.le⟩ hθ hθ.1,
    by simpa using hmono.monotoneOn hθ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2⟩
/-- Inverse Prüfer phase `Θ_m(s) = ϕ_m⁻¹(s)` on `[0, S_m]`. -/
@[expose] def pruferPhaseInv (β : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  sSup {θ ∈ Set.Icc 0 Real.pi | pruferPhase β m θ ≤ s}
/-- Definitional expansion of `pruferPhaseInv`. -/
theorem pruferPhaseInv_def (β : ℝ) (m : ℕ) (s : ℝ) :
    pruferPhaseInv β m s = sSup {θ ∈ Set.Icc 0 Real.pi | pruferPhase β m θ ≤ s} :=
  rfl
/-- Right-inverse property `pruferPhase β m (pruferPhaseInv β m s) = s` and range membership
`pruferPhaseInv β m s ∈ [0, π]` for `s ∈ [0, S_m]`. -/
theorem pruferPhase_pruferPhaseInv {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (pruferTerminalPhase m)) :
    pruferPhaseInv β m s ∈ Set.Icc 0 Real.pi ∧ pruferPhase β m (pruferPhaseInv β m s) = s := by
  have hcont := continuousOn_pruferPhase_Icc hβ hm
  let E : Set ℝ := Set.Icc 0 Real.pi ∩ pruferPhase β m ⁻¹' Set.Iic s
  have hE_bdd : BddAbove E := ⟨Real.pi, fun _ hx ↦ hx.1.2⟩
  have hθ_mem : pruferPhaseInv β m s ∈ E :=
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem
      ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, by simp [hs.1]⟩ hE_bdd
  refine ⟨hθ_mem.1, le_antisymm hθ_mem.2 ?_⟩
  by_contra hlt; push Not at hlt
  have hlt_pi : pruferPhaseInv β m s < Real.pi := lt_of_le_of_ne hθ_mem.1.2 fun heq ↦ by
    rw [heq, pruferPhase_pi] at hlt; linarith [hs.2]
  have hnhds : 𝓝[>] (pruferPhaseInv β m s) ≤ 𝓝[Set.Icc 0 Real.pi] (pruferPhaseInv β m s) :=
    nhdsWithin_le_of_mem (by
      filter_upwards [Ioo_mem_nhdsGT hlt_pi] with x hx
      exact ⟨le_trans hθ_mem.1.1 hx.1.le, hx.2.le⟩)
  obtain ⟨θ', hϕθ', hθ'_mem⟩ :=
    (((hcont _ hθ_mem.1).eventually (Iio_mem_nhds hlt)).filter_mono hnhds
      |>.and (Ioo_mem_nhdsGT hlt_pi)).exists
  have hle_sup : θ' ≤ pruferPhaseInv β m s :=
    le_csSup hE_bdd ⟨⟨le_trans hθ_mem.1.1 hθ'_mem.1.le, hθ'_mem.2.le⟩, hϕθ'.le⟩
  linarith [hle_sup, hθ'_mem.1]
/-- Left-inverse property `pruferPhaseInv β m (pruferPhase β m θ) = θ` for `θ ∈ [0, π]`. -/
theorem pruferPhaseInv_pruferPhase {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) :
    pruferPhaseInv β m (pruferPhase β m θ) = θ :=
  (strictMonoOn_pruferPhase_Icc hβ hm).injOn
    (pruferPhase_pruferPhaseInv hβ hm (mapsTo_pruferPhase_Icc hβ hm hθ)).1 hθ
    (pruferPhase_pruferPhaseInv hβ hm (mapsTo_pruferPhase_Icc hβ hm hθ)).2
/-- Left-endpoint value `pruferPhaseInv β m 0 = 0` for `-1 / 3 ≤ β` and `1 ≤ m`. -/
theorem pruferPhaseInv_zero {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) :
    pruferPhaseInv β m 0 = 0 := by
  conv_lhs => rw [← pruferPhase_zero β m]
  exact pruferPhaseInv_pruferPhase hβ hm ⟨le_rfl, Real.pi_pos.le⟩
/-- Right-endpoint value `pruferPhaseInv β m (pruferTerminalPhase m) = Real.pi`. -/
theorem pruferPhaseInv_terminal {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) :
    pruferPhaseInv β m (pruferTerminalPhase m) = Real.pi := by
  rw [← pruferPhase_pi β m]; exact pruferPhaseInv_pruferPhase hβ hm ⟨Real.pi_pos.le, le_rfl⟩
/-- Strict monotonicity of `pruferPhaseInv β m` on `[0, S_m]` for `-1 / 3 ≤ β` and `1 ≤ m`. -/
theorem strictMonoOn_pruferPhaseInv {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (pruferPhaseInv β m) (Set.Icc 0 (pruferTerminalPhase m)) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  by_contra hle; push Not at hle
  have := (strictMonoOn_pruferPhase_Icc hβ hm).monotoneOn
    (pruferPhase_pruferPhaseInv hβ hm hs₂).1 (pruferPhase_pruferPhaseInv hβ hm hs₁).1 hle
  linarith [(pruferPhase_pruferPhaseInv hβ hm hs₁).2, (pruferPhase_pruferPhaseInv hβ hm hs₂).2]
/-- Continuity of `pruferPhaseInv β m` on `[0, S_m]` for `-1 / 3 ≤ β` and `1 ≤ m`. -/
theorem continuousOn_pruferPhaseInv {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (pruferPhaseInv β m) (Set.Icc 0 (pruferTerminalPhase m)) := by
  have hmono_ϕ := strictMonoOn_pruferPhase_Icc hβ hm
  have hmono_Θ := strictMonoOn_pruferPhaseInv hβ hm
  intro s₀ hs₀
  refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
  obtain ⟨hθ₀_mem, heq₀⟩ := pruferPhase_pruferPhaseInv hβ hm hs₀
  set θ₀ := pruferPhaseInv β m s₀
  let a : ℝ := max 0 (θ₀ - ε / 2)
  let b : ℝ := min Real.pi (θ₀ + ε / 2)
  have ha_mem : a ∈ Set.Icc 0 Real.pi :=
    ⟨le_max_left _ _, max_le Real.pi_pos.le (by linarith [hθ₀_mem.2])⟩
  have hb_mem : b ∈ Set.Icc 0 Real.pi :=
    ⟨le_min Real.pi_pos.le (by linarith [hθ₀_mem.1]), min_le_left _ _⟩
  let s₁ : ℝ := if θ₀ = 0 then -1 else pruferPhase β m a
  let s₂ : ℝ := if θ₀ = Real.pi then pruferTerminalPhase m + 1 else pruferPhase β m b
  have hs₁_lt : s₁ < s₀ := by
    dsimp only [s₁]; split_ifs with h0
    · linarith [hs₀.1]
    · rw [← heq₀]; exact hmono_ϕ ha_mem hθ₀_mem
        (max_lt (lt_of_le_of_ne hθ₀_mem.1 (Ne.symm h0)) (by linarith))
  have hs₂_gt : s₀ < s₂ := by
    dsimp only [s₂]; split_ifs with hpi
    · linarith [hs₀.2]
    · rw [← heq₀]; exact hmono_ϕ hθ₀_mem hb_mem
        (lt_min (lt_of_le_of_ne hθ₀_mem.2 hpi) (by linarith))
  refine ⟨min (s₀ - s₁) (s₂ - s₀), lt_min (sub_pos.mpr hs₁_lt) (sub_pos.mpr hs₂_gt),
    fun s hs hd ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hd ⊢
  have hs_gt : s₁ < s := by linarith [hd.1, min_le_left (s₀ - s₁) (s₂ - s₀)]
  have hs_lt : s < s₂ := by linarith [hd.2, min_le_right (s₀ - s₁) (s₂ - s₀)]
  have hlower : a ≤ pruferPhaseInv β m s := by
    dsimp only [s₁] at hs_gt; split_ifs at hs_gt with h0
    · dsimp only [a]; rw [h0]
      exact max_le (pruferPhase_pruferPhaseInv hβ hm hs).1.1
        (by linarith [(pruferPhase_pruferPhaseInv hβ hm hs).1.1])
    · rw [← pruferPhaseInv_pruferPhase hβ hm ha_mem]
      exact hmono_Θ.monotoneOn (mapsTo_pruferPhase_Icc hβ hm ha_mem) hs hs_gt.le
  have hupper : pruferPhaseInv β m s ≤ b := by
    dsimp only [s₂] at hs_lt; split_ifs at hs_lt with hpi
    · dsimp only [b]; rw [hpi]
      exact le_min (pruferPhase_pruferPhaseInv hβ hm hs).1.2
        (by linarith [(pruferPhase_pruferPhaseInv hβ hm hs).1.2])
    · rw [← pruferPhaseInv_pruferPhase hβ hm hb_mem]
      exact hmono_Θ.monotoneOn hs (mapsTo_pruferPhase_Icc hβ hm hb_mem) hs_lt.le
  exact ⟨by linarith [le_max_right (0 : ℝ) (θ₀ - ε / 2)],
    by linarith [min_le_right Real.pi (θ₀ + ε / 2)]⟩
/-- Derivative of `pruferPhaseInv β m` on `(0, S_m)` for `-1 / 3 ≤ β` and `1 ≤ m`:
`HasDerivAt (pruferPhaseInv β m) (deriv (pruferPhase β m) (pruferPhaseInv β m s))⁻¹ s`. -/
theorem hasDerivAt_pruferPhaseInv {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 (pruferTerminalPhase m)) :
    HasDerivAt (pruferPhaseInv β m)
      (deriv (pruferPhase β m) (pruferPhaseInv β m s))⁻¹ s := by
  have hβ1 : -1 < β := by linarith
  obtain ⟨hmem, heq⟩ := pruferPhase_pruferPhaseInv hβ hm (Set.Ioo_subset_Icc_self hs)
  have hθ_Ioo : pruferPhaseInv β m s ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_of_le_of_ne hmem.1 fun h0 ↦ by rw [← h0, pruferPhase_zero] at heq; linarith [hs.1],
     lt_of_le_of_ne hmem.2 fun hpi ↦ by rw [hpi, pruferPhase_pi] at heq; linarith [hs.2]⟩
  have hϕ_d : HasDerivAt (pruferPhase β m) (deriv (pruferPhase β m) (pruferPhaseInv β m s))
      (pruferPhaseInv β m s) := by
    have hd := hasDerivAt_pruferPhase hβ1 hm ⟨by linarith [hθ_Ioo.1, Real.pi_pos], hθ_Ioo.2⟩
    rwa [hd.deriv]
  exact HasDerivAt.of_local_left_inverse
    ((continuousOn_pruferPhaseInv hβ hm).continuousAt (Icc_mem_nhds hs.1 hs.2))
    hϕ_d (deriv_pruferPhase_pos hβ hm hθ_Ioo).ne'
    (by filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy
        exact (pruferPhase_pruferPhaseInv hβ hm (Set.Ioo_subset_Icc_self hy)).2)
private lemma cos_sin_pruferTerminalPhase_sub (m : ℕ) (δ : ℝ) :
    Real.cos (pruferTerminalPhase m - δ) = (-1 : ℝ) ^ m * (-Real.sin δ) ∧
      Real.sin (pruferTerminalPhase m - δ) = (-1 : ℝ) ^ m * (-Real.cos δ) := by
  rw [show pruferTerminalPhase m - δ = -(Real.pi / 2 + δ) + (m : ℝ) * Real.pi by
    rw [pruferTerminalPhase_def]; ring, Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi,
    Real.cos_neg, Real.sin_neg, Real.cos_add, Real.sin_add, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  exact ⟨by ring, by ring⟩
private lemma zero_le_sub_arctan_le_cube {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u - Real.arctan u ∧ u - Real.arctan u ≤ u ^ 3 / 3 := by
  have h0 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t - Real.arctan t) (1 - (1 + x ^ 2)⁻¹) x := fun x ↦
    (hasDerivAt_id x).sub ((Real.hasDerivAt_arctan x).congr_deriv (by simp [one_div]))
  refine ⟨?_, ?_⟩
  · have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (continuous_id.sub Real.continuous_arctan).continuousOn
      (differentiable_id.sub Real.differentiable_arctan).differentiableOn fun x _ ↦ by
        rw [(hasDerivAt_id x |>.sub (Real.hasDerivAt_arctan x)).deriv]
        have := inv_le_one_of_one_le₀ (by linarith [sq_nonneg x] : 1 ≤ 1 + x ^ 2)
        simp only [one_div] at this ⊢; linarith
    simpa using hmono (Set.mem_Ici.mpr le_rfl) hu hu
  · have hanti := antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
      ((continuous_id.sub Real.continuous_arctan).sub ((continuous_pow 3).div_const 3)).continuousOn
      ((differentiable_id.sub Real.differentiable_arctan).sub
        ((differentiable_id.pow 3).div_const 3)).differentiableOn fun x _ ↦ by
        have h1 : 0 < 1 + x ^ 2 := by positivity
        have hd : HasDerivAt (id - Real.arctan - fun t : ℝ ↦ t ^ 3 / 3)
            (1 - (1 + x ^ 2)⁻¹ - 3 * x ^ 2 / 3) x :=
          (h0 x).sub (by simpa using ((hasDerivAt_id x).pow 3).div_const 3)
        rw [hd.deriv, show 1 - (1 + x ^ 2)⁻¹ - 3 * x ^ 2 / 3 = -x ^ 4 / (1 + x ^ 2) by
          field_simp [h1.ne']; ring]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) h1.le
    have h1 := hanti (Set.mem_Ici.mpr le_rfl) hu hu
    change u - Real.arctan u - u ^ 3 / 3 ≤ (0 : ℝ) - Real.arctan 0 - 0 ^ 3 / 3 at h1
    norm_num at h1; linarith
/-- **Terminal asymptotic expansion**: `ϕ_m(π - ε) = S_m - (ω_m / ρ) ε + O(ε^3)` as `ε → 0⁺`. -/
theorem isBigO_pruferPhase_pi_sub {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) :
    (fun ε ↦ pruferPhase β m (Real.pi - ε) -
        (pruferTerminalPhase m - radauFreq β m / radauRho β * ε))
      =O[𝓝[>] 0] (fun ε ↦ ε ^ 3) := by
  have hβ1 : -1 < β := by linarith
  have hω : radauFreq β m ≠ 0 := (radauFreq_pos hβ1 hm).ne'
  have hρ : radauRho β ≠ 0 := (radauRho_pos hβ1).ne'
  have hAdY_tend := tendsto_derivRadauAngularRatio β hm
  have hlim_ne : -radauRho β * radauRightConst β m ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hρ) (radauRightConst_ne_zero hβ1 m)
  have hev_AdY := hAdY_tend.eventually (eventually_ne_nhds hlim_ne)
  have hinv_AdY : (fun ε : ℝ ↦ (derivRadauAngularRatio β m ε)⁻¹) =O[𝓝[>] 0]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    obtain ⟨M, hM_pos, hM⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      ((hAdY_tend.inv₀ hlim_ne).eventually (Metric.ball_mem_nhds _ zero_lt_one)))
    refine isBigO_iff.mpr ⟨|(-radauRho β * radauRightConst β m)⁻¹| + 1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hM_pos] with ε hε
    have h1 := abs_sub_abs_le_abs_sub
      (derivRadauAngularRatio β m ε)⁻¹ (-radauRho β * radauRightConst β m)⁻¹
    rw [← Real.dist_eq] at h1
    have := hM (by simpa [Real.dist_eq, abs_of_pos hε.1] using hε.2) hε.1
    rw [Real.norm_eq_abs, norm_one, mul_one]; linarith
  have hquot_big : (fun ε : ℝ ↦
      -radauFreq β m * radauAngularRatio β m ε / derivRadauAngularRatio β m ε -
        radauFreq β m / radauRho β) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
    refine (((((isBigO_radauAngular_div_rpow β m).const_mul_left (radauRho β)).add
      (isBigO_deriv_radauAngular_div_rpow β hm)).const_mul_left (-radauFreq β m)).mul
        hinv_AdY |>.const_mul_left (radauRho β)⁻¹).congr' ?_
      (Filter.Eventually.of_forall fun _ ↦ by ring)
    filter_upwards [hev_AdY] with ε hAdY_ne; field_simp [hρ, hAdY_ne]; ring
  have htan_big : (fun ε : ℝ ↦
      ε * (-radauFreq β m * radauAngularRatio β m ε / derivRadauAngularRatio β m ε) -
        radauFreq β m / radauRho β * ε) =O[𝓝[>] 0] (fun ε ↦ ε ^ 3) :=
    ((isBigO_refl (fun ε : ℝ ↦ ε) (𝓝[>] 0)).mul hquot_big).congr'
      (Filter.Eventually.of_forall fun _ ↦ by ring) (Filter.Eventually.of_forall fun _ ↦ by ring)
  let δ : ℝ → ℝ := fun ε ↦ pruferTerminalPhase m - pruferPhase β m (Real.pi - ε)
  have hδ_tend : Tendsto δ (𝓝[>] 0) (𝓝 0) := by
    simpa [δ] using (tendsto_const_nhds (x := pruferTerminalPhase m)).sub
      ((tendsto_pruferPhase_nhdsLT_pi hβ hm).comp tendsto_pi_sub_nhdsGT_zero)
  have hδ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < δ ε := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    have hlt := strictMonoOn_pruferPhase_Icc hβ hm
      ⟨by linarith [hε.2], by linarith [hε.1]⟩ ⟨Real.pi_pos.le, le_rfl⟩ (sub_lt_self _ hε.1)
    rw [pruferPhase_pi] at hlt; exact sub_pos.mpr hlt
  have hδ_lt : ∀ᶠ ε in 𝓝[>] 0, δ ε < Real.pi / 2 :=
    hδ_tend.eventually (Iio_mem_nhds (half_pos Real.pi_pos))
  have htan_eq : ∀ᶠ ε in 𝓝[>] 0, Real.tan (δ ε) =
      ε * (-radauFreq β m * radauAngularRatio β m ε / derivRadauAngularRatio β m ε) := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos, hδ_pos, hδ_lt, hev_AdY] with ε hε _ hδpi _
    have hp1 : ε ^ (radauRho β - 1) ≠ 0 := (Real.rpow_pos_of_pos hε.1 _).ne'
    have hpi_sub : Real.pi - ε ∈ Set.Ioo 0 Real.pi := ⟨sub_pos.mpr hε.2, by linarith [hε.1]⟩
    have hcs := cos_sin_pruferTerminalPhase_sub m (δ ε)
    dsimp only [radauAngularRatio, derivRadauAngularRatio]
    rw [Real.tan_eq_sin_div_cos,
      radauAngular_eq_radauRadius_mul_cos hβ1 hm ⟨hpi_sub.1.le, hpi_sub.2⟩,
      deriv_radauAngular_eq_neg_mul_sin hβ1 hm ⟨hpi_sub.1.le, hpi_sub.2⟩,
      show pruferPhase β m (Real.pi - ε) = pruferTerminalPhase m - δ ε by dsimp only [δ]; ring,
      hcs.1, hcs.2, rpow_radauRho_eq_mul hε.1]
    field_simp [hω, (radauRadius_pos hβ1 hm ⟨hpi_sub.1.le, hpi_sub.2⟩).ne',
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, hδpi⟩).ne',
      (pow_ne_zero m (by norm_num) : (-1 : ℝ) ^ m ≠ 0), hε.1.ne', hp1]
  have htan_big' : (fun ε : ℝ ↦ Real.tan (δ ε) - radauFreq β m / radauRho β * ε)
      =O[𝓝[>] 0] (fun ε ↦ ε ^ 3) :=
    htan_big.congr' (htan_eq.mono fun _ h ↦ by dsimp only; rw [h]) EventuallyEq.rfl
  have htan_O_id : (fun ε : ℝ ↦ Real.tan (δ ε)) =O[𝓝[>] 0] (fun ε ↦ ε) := by
    simpa using (htan_big'.trans (isBigO_iff.mpr ⟨1, by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_pos (pow_pos hε.1 3),
        abs_of_pos hε.1]; nlinarith [hε.1, hε.2, sq_nonneg ε]⟩)).add
      ((isBigO_refl (fun ε : ℝ ↦ ε) (𝓝[>] 0)).const_mul_left (radauFreq β m / radauRho β))
  have harctan_big : (fun ε : ℝ ↦ δ ε - Real.tan (δ ε)) =O[𝓝[>] 0] (fun ε ↦ ε ^ 3) := by
    obtain ⟨C, hC_tan⟩ := isBigO_iff.mp htan_O_id
    refine isBigO_iff.mpr ⟨max C 0 ^ 3 / 3, ?_⟩
    filter_upwards [hC_tan, hδ_pos, hδ_lt, self_mem_nhdsWithin] with ε hCε hδ0 hδpi hε
    have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
    have htan_nonneg : 0 ≤ Real.tan (δ ε) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two hδ0.le hδpi.le
    have hbound := zero_le_sub_arctan_le_cube htan_nonneg
    rw [Real.arctan_tan (by linarith [Real.pi_pos]) hδpi] at hbound
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg htan_nonneg, abs_of_pos hε_pos] at hCε
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hbound.1,
      abs_of_pos (pow_pos hε_pos 3)]
    have hcube := pow_le_pow_left₀ htan_nonneg
      (hCε.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hε_pos.le)) 3
    linarith [show (max C 0 * ε) ^ 3 / 3 = max C 0 ^ 3 / 3 * ε ^ 3 by ring]
  refine (harctan_big.add htan_big').neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards with ε; dsimp only [δ]; ring
end ExactPhaseRangeAndExtrema
end Papers.arxiv_2609_13030
