module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Yonghui Xia, Meirong Zhang, "A
   dynamical system framework yielding quantitative inverse spectral results for Sturm-Liouville
   operators", arXiv:2603.19824v2, https://arxiv.org/abs/2603.19824. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarHamiltonian.Classification
public import Papers.arxiv_2603_19824.CriticalSystem

import PaperLib.Analysis.PlanarHamiltonian.Quadrature
import PaperLib.Analysis.PlanarHamiltonian.SymmetricTimeMap

/-!
# Planar Dynamical System Classification of the Critical Equation

Formalization of Subsection 3.1 of `arXiv:2603.19824v2` (`260716_ISOP_v.tex`): the Hamiltonian first
integral Eq. (3.1), anti-periodicity and minimal period `2 / m` of critical eigenfunctions
(Lemma 3.1 and Eq. (3.2)), determination of the nonlinearity sign `ε ∈ {+1, -1}` across all spectral
regimes (Theorem 3.2 and Theorem 3.3), and the resulting optimal potential representation
`qHat = q₀ ± |u_m|^{2p^* - 2}` (Theorem 3.6 and Eq. (3.7)), proved under standard Lean axioms.

## Main declarations

- **First integral and turning-amplitude structure**:
  `Papers.arxiv_2603_19824.one_lt_criticalExponent`,
  `Papers.arxiv_2603_19824.planarCriticalPoint_critical_eq`,
  `Papers.arxiv_2603_19824.planarZeroIntercept_critical_eq`,
  `Papers.arxiv_2603_19824.firstIntegral_of_isAngularODESol`,
  `Papers.arxiv_2603_19824.firstIntegral_of_isDirichletHalfWaveOn`,
  `Papers.arxiv_2603_19824.exists_turningAmplitude_of_isDirichletHalfWaveOn`,
  `Papers.arxiv_2603_19824.turningAmplitude_lt_of_pos_one`,
  `Papers.arxiv_2603_19824.turningAmplitude_gt_of_lt`.
- **Anti-periodicity and minimal period `2 / m` (Lemma 3.1)**:
  `Papers.arxiv_2603_19824.exists_global_periodic_extension_of_isDirichletHalfWaveOn`,
  `Papers.arxiv_2603_19824.antiperiodic_and_isLeastPosPeriod_of_isAngularODESol`.
- **Sign classification and optimal potential formula (Theorems 3.2, 3.3, and 3.6)**:
  `Papers.arxiv_2603_19824.criticalSign`,
  `Papers.arxiv_2603_19824.criticalSign_eq_one_of_gt`,
  `Papers.arxiv_2603_19824.criticalSign_eq_neg_one_of_lt`,
  `Papers.arxiv_2603_19824.epsilon_eq_of_isDirichletHalfWaveOn_gt`,
  `Papers.arxiv_2603_19824.epsilon_eq_neg_one_of_isDirichletHalfWaveOn_le`,
  `Papers.arxiv_2603_19824.eq_criticalSign_of_isDirichletHalfWaveOn`,
  `Papers.arxiv_2603_19824.not_isDirichletHalfWaveOn_at_prior_eigenvalue`,
  `Papers.arxiv_2603_19824.optimalPotential_ae_eq_of_gt`,
  `Papers.arxiv_2603_19824.optimalPotential_ae_eq_of_lt`.

## Source correspondence

- Source file: `260716_ISOP_v.tex` (`arXiv:2603.19824v2`).
- Subsection 3.1, Eq. (3.1): `firstIntegral_of_isAngularODESol`,
  `firstIntegral_of_isDirichletHalfWaveOn`.
- Lemma 3.1 and Eq. (3.2): `exists_global_periodic_extension_of_isDirichletHalfWaveOn`,
  `antiperiodic_and_isLeastPosPeriod_of_isAngularODESol`.
- Theorem 3.2 and Eqs. (3.3)–(3.6): `exists_turningAmplitude_of_isDirichletHalfWaveOn`,
  `turningAmplitude_lt_of_pos_one`, `epsilon_eq_of_isDirichletHalfWaveOn_gt`.
- Theorem 3.3: `epsilon_eq_neg_one_of_isDirichletHalfWaveOn_le`.
- Theorem 3.6 and Eq. (3.7): `optimalPotential_ae_eq_of_gt`, `optimalPotential_ae_eq_of_lt`.
-/

public section

namespace Papers.arxiv_2603_19824

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### 1. Conjugate-Exponent Identities and the First Integral Eq. (3.1) -/

/-- For `1 < p`, the critical nonlinearity exponent `q = 2 p^* - 1` satisfies `1 < q`. -/
theorem one_lt_criticalExponent {p : ℝ} (hp : 1 < p) : 1 < 2 * p.conjExponent - 1 := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  linarith [hpq.symm.lt]

private lemma inv_two_mul_conjExponent_sub_two {p : ℝ} (hp : 1 < p) :
    1 / (2 * p.conjExponent - 2) = (p - 1) / 2 := by
  rw [Real.conjExponent]
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  field_simp [hp1]
  ring

private lemma two_mul_conjExponent_sub_two_mul {p : ℝ} (hp : 1 < p) :
    (2 * p.conjExponent - 2) * ((p - 1) / 2) = 1 := by
  rw [Real.conjExponent]
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  field_simp [hp1]
  ring

private lemma planarPotentialU_critical_eq {p : ℝ} (hp : 1 < p) (μ ε y : ℝ) :
    ODE.planarPotentialU μ ε (2 * p.conjExponent - 1) y =
      μ * y ^ 2 - ε / p.conjExponent * |y| ^ (2 * p.conjExponent) := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hpstar : p.conjExponent ≠ 0 := hpq.symm.pos.ne'
  rw [ODE.planarPotentialU_apply, show 2 * p.conjExponent - 1 + 1 = 2 * p.conjExponent by ring]
  congr 1
  field_simp [hpstar]

/-- Explicit formula `(lamStar - q₀)^((p - 1)/2)` for `ODE.planarCriticalPoint` at exponent
`2 p^* - 1` when `q₀ < lamStar`. -/
theorem planarCriticalPoint_critical_eq {p q₀ lamStar : ℝ} (hp : 1 < p) (hμ : q₀ < lamStar) :
    ODE.planarCriticalPoint (lamStar - q₀) (2 * p.conjExponent - 1) =
      (lamStar - q₀) ^ ((p - 1) / 2) := by
  rw [ODE.planarCriticalPoint_apply, abs_of_pos (sub_pos.mpr hμ),
    show (2 * p.conjExponent - 1) - 1 = 2 * p.conjExponent - 2 by ring,
    inv_two_mul_conjExponent_sub_two hp]

/-- Explicit formula `(p^* (q₀ - lamStar))^((p - 1)/2)` for `ODE.planarZeroIntercept` at exponent
`2 p^* - 1` when `lamStar < q₀`. -/
theorem planarZeroIntercept_critical_eq {p q₀ lamStar : ℝ} (hp : 1 < p) (hμ : lamStar < q₀) :
    ODE.planarZeroIntercept (lamStar - q₀) (2 * p.conjExponent - 1) =
      (p.conjExponent * (q₀ - lamStar)) ^ ((p - 1) / 2) := by
  rw [ODE.planarZeroIntercept_apply, abs_of_neg (sub_neg.mpr hμ),
    show 2 * p.conjExponent - 1 + 1 = 2 * p.conjExponent by ring,
    show (2 * p.conjExponent - 1) - 1 = 2 * p.conjExponent - 2 by ring,
    inv_two_mul_conjExponent_sub_two hp]
  congr 1
  ring

/-- First integral along a global critical solution: if `w` solves
`w'' + (lamStar - q₀) w = ε |w|^{2p^* - 2} w` on `ℝ` with `w 0 = 0`, then
`(w'(x))² - (ε / p^*) |w(x)|^{2p^*} + (lamStar - q₀) w(x)² = (w'(0))²` for all `x : ℝ`. -/
theorem firstIntegral_of_isAngularODESol {p q₀ lamStar ε : ℝ} (hp : 1 < p) {w : ℝ → ℝ}
    (hw : ODE.IsAngularODESol (lamStar - q₀) ε (2 * p.conjExponent - 1) w) (hw0 : w 0 = 0)
    (x : ℝ) :
    (deriv w x) ^ 2 - ε / p.conjExponent * |w x| ^ (2 * p.conjExponent) +
        (lamStar - q₀) * (w x) ^ 2 = (deriv w 0) ^ 2 := by
  have hq : 0 < 2 * p.conjExponent - 1 := zero_lt_one.trans (one_lt_criticalExponent hp)
  have hE := ODE.planarEnergyE_eq_const_of_isPlanarSystemSol hq hw.isPlanarSystemSol x 0
  rw [ODE.planarEnergyE_apply, ODE.planarEnergyE_apply, hw0,
    ODE.planarPotentialU_zero (by linarith), add_zero, planarPotentialU_critical_eq hp] at hE
  linarith

/-! ### 2. Turning Amplitude, Anti-Periodicity, and Minimal Period `2 / m` (Lemma 3.1) -/

/-- Turning-amplitude and quarter-period characterization: every classical mode-`m` Dirichlet
half-wave `u` on `[0, 1]` for `u'' + (lamStar - q₀) u = ε |u|^{2p^* - 2} u` admits a positive
turning amplitude `a_m > 0` satisfying the energy relation, the time-map identity `T(a_m) = 2 / m`,
the global bound `|u(x)| ≤ a_m` on `[0, 1]`, and `|u(1 / (2m))| = a_m` (with `u(1 / (2m)) = a_m`
whenever `u'(0) > 0`). -/
theorem exists_turningAmplitude_of_isDirichletHalfWaveOn {p q₀ lamStar ε : ℝ} (hp : 1 < p)
    (hε : ε = 1 ∨ ε = -1) {m : ℕ} {u : ℝ → ℝ}
    (hu : ODE.IsDirichletHalfWaveOn (lamStar - q₀) ε (2 * p.conjExponent - 1) 0 1 m u) :
    ∃ a_m : ℝ,
      0 < a_m ∧
      ODE.IsSignChangingTurningPoint (lamStar - q₀) ε (2 * p.conjExponent - 1) a_m
        |derivWithin u (Icc 0 1) 0| ∧
      ODE.planarForceQ (lamStar - q₀) ε (2 * p.conjExponent - 1) a_m < 0 ∧
      ODE.signChangingTimeMap (lamStar - q₀) ε (2 * p.conjExponent - 1) a_m = 2 / (m : ℝ) ∧
      (lamStar - q₀) * a_m ^ 2 - ε / p.conjExponent * a_m ^ (2 * p.conjExponent) =
        (derivWithin u (Icc 0 1) 0) ^ 2 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |u x| ≤ a_m) ∧
      |u (1 / (2 * (m : ℝ)))| = a_m ∧
      (0 < derivWithin u (Icc 0 1) 0 → u (1 / (2 * (m : ℝ))) = a_m) := by
  have hq : 1 < 2 * p.conjExponent - 1 := one_lt_criticalExponent hp
  have hq0 : 0 < 2 * p.conjExponent - 1 := zero_lt_one.trans hq
  obtain ⟨_, hm, X, s, hs, hturn, hQX, hlen, heq⟩ :=
    (ODE.isDirichletHalfWaveOn_iff_exists_turningPoint hε hq).mp hu
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have htime : ODE.signChangingTimeMap (lamStar - q₀) ε (2 * p.conjExponent - 1) X =
      2 / (m : ℝ) := by
    field_simp [hm_pos.ne'] at hlen ⊢
    linarith
  set U := ODE.planarPotentialU (lamStar - q₀) ε (2 * p.conjExponent - 1)
  set w : ℝ → ℝ := ODE.symmPeriodicSol U (U X) X
  have hX : 0 < X := hturn.1
  have hlt : ∀ y ∈ Ico 0 X, U y < U X := fun y hy ↦ by
    have hy' := hturn.2.2 y hy
    rwa [← hturn.2.1] at hy'
  have hUc : Continuous U :=
    ODE.continuous_planarPotentialU_of_neg_one_lt (lamStar - q₀) ε (by linarith)
  have hint : IntervalIntegrable (fun y ↦ (Real.sqrt (U X - U y))⁻¹) volume 0 X :=
    ODE.intervalIntegrable_inv_sqrt_right_turning hX
      (ODE.hasDerivAt_planarPotentialU (lamStar - q₀) ε hq0) hlt rfl hQX
  have hdw0 : derivWithin (fun x ↦ w (x - 0)) (Icc 0 1) 0 = s :=
    ODE.derivWithin_symmPeriodicSol_left zero_lt_one hq0 hs.le hturn hQX
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hw_sol := (ODE.isAngularODESol_symmPeriodicSol hq0 hX hlt hQX).shift (-0)
  have hdw_has : HasDerivWithinAt (fun x ↦ w (x - 0)) s (Icc 0 1) 0 := by
    rw [← hdw0]
    exact ((hw_sol.contDiff_two hq0).contDiffOn.differentiableOn (by decide) 0
      h0).hasDerivWithinAt
  have hs_abs : |derivWithin u (Icc 0 1) 0| = s := by
    rcases heq with hpos | hneg
    · have hd : derivWithin u (Icc 0 1) 0 = s :=
        (hdw_has.congr hpos (hpos h0)).derivWithin (uniqueDiffOn_Icc zero_lt_one 0 h0)
      rw [hd, abs_of_pos hs]
    · have hd : derivWithin u (Icc 0 1) 0 = -s :=
        (hdw_has.neg.congr (fun x hx ↦ hneg hx) (hneg h0)).derivWithin
          (uniqueDiffOn_Icc zero_lt_one 0 h0)
      rw [hd, abs_neg, abs_of_pos hs]
  have hturn' : ODE.IsSignChangingTurningPoint (lamStar - q₀) ε (2 * p.conjExponent - 1) X
      |derivWithin u (Icc 0 1) 0| := by
    rwa [hs_abs]
  have hEn_amp : (lamStar - q₀) * X ^ 2 - ε / p.conjExponent * X ^ (2 * p.conjExponent) =
      (derivWithin u (Icc 0 1) 0) ^ 2 := by
    have hUX := hturn.2.1
    rw [planarPotentialU_critical_eq hp, abs_of_pos hX, ← hs_abs, sq_abs] at hUX
    exact hUX
  have htau : ODE.quadratureTime U (U X) 0 X = 1 / (2 * (m : ℝ)) := by
    have h4 := ODE.four_mul_quadratureTime_eq_signChangingTimeMap (lamStar - q₀) ε
      (2 * p.conjExponent - 1) X
    change 4 * ODE.quadratureTime U (U X) 0 X =
      ODE.signChangingTimeMap (lamStar - q₀) ε (2 * p.conjExponent - 1) X at h4
    rw [htime] at h4
    field_simp [hm_pos.ne'] at h4 ⊢
    linarith
  have hq_mem : 1 / (2 * (m : ℝ)) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    linarith
  have hw_quarter : w (1 / (2 * (m : ℝ))) = X := by
    dsimp only [w]
    rw [← htau]
    exact ODE.symmPeriodicSol_quarter hX hUc (ODE.planarPotentialU_neg _ _ _) hlt hint
  have habs_le : ∀ x ∈ Icc (0 : ℝ) 1, |u x| ≤ X := fun x hx ↦ by
    have hUeven : ∀ y : ℝ, U (-y) = U y :=
      ODE.planarPotentialU_neg (lamStar - q₀) ε (2 * p.conjExponent - 1)
    have hmem : w x ∈ Icc (-X) X := by
      dsimp only [w]
      rw [ODE.symmPeriodicSol_def]
      exact ODE.asymmPeriodicSol_mem_Icc (lt_of_lt_of_le (neg_neg_of_pos hX) hX.le) hUc
        (ODE.intervalIntegrable_inv_sqrt_two_turning (by linarith)
          (ODE.hasDerivAt_planarPotentialU _ _ hq0)
          (fun z hz ↦ by
            rcases lt_or_ge z 0 with hz0 | hz0
            · rw [← hUeven z]; exact hlt (-z) ⟨by linarith, by linarith [hz.1]⟩
            · exact hlt z ⟨hz0, hz.2⟩)
          (hUeven X) rfl
          (by rw [ODE.planarForceQ_neg]; linarith) hQX)
        (fun z hz ↦ by
          rcases lt_or_ge z 0 with hz0 | hz0
          · rw [← hUeven z]; exact hlt (-z) ⟨by linarith, by linarith [hz.1]⟩
          · exact hlt z ⟨hz0, hz.2⟩) _
    rcases heq with hpos | hneg
    · have hux : u x = w x := by simpa [w, U] using hpos hx
      rw [hux]
      exact abs_le.mpr hmem
    · have hux : u x = -w x := by simpa [w, U] using hneg hx
      rw [hux, abs_neg]
      exact abs_le.mpr hmem
  have habs_q : |u (1 / (2 * (m : ℝ)))| = X := by
    rcases heq with hpos | hneg
    · have hux : u (1 / (2 * (m : ℝ))) = w (1 / (2 * (m : ℝ))) := by
        simpa [w, U] using hpos hq_mem
      rw [hux, hw_quarter, abs_of_pos hX]
    · have hux : u (1 / (2 * (m : ℝ))) = -w (1 / (2 * (m : ℝ))) := by
        simpa [w, U] using hneg hq_mem
      rw [hux, abs_neg, hw_quarter, abs_of_pos hX]
  have hpos_q : 0 < derivWithin u (Icc 0 1) 0 → u (1 / (2 * (m : ℝ))) = X := fun hdu_pos ↦ by
    rcases heq with hpos | hneg
    · have hux : u (1 / (2 * (m : ℝ))) = w (1 / (2 * (m : ℝ))) := by
        simpa [w, U] using hpos hq_mem
      rw [hux, hw_quarter]
    · exfalso
      have hd_neg : derivWithin u (Icc 0 1) 0 = -s :=
        (hdw_has.neg.congr (fun x hx ↦ hneg hx) (hneg h0)).derivWithin
          (uniqueDiffOn_Icc zero_lt_one 0 h0)
      linarith
  exact ⟨X, hX, hturn', hQX, htime, hEn_amp, habs_le, habs_q, hpos_q⟩

/-- Global periodic extension of a critical half-wave: every mode-`m` Dirichlet half-wave `u` on
`[0, 1]` extends to a global classical solution `uExt` of
`w'' + (lamStar - q₀) w = ε |w|^{2p^* - 2} w` on `ℝ` agreeing with `u` on `[0, 1]`, satisfying the
anti-periodicity identity `uExt (x + 1 / m) = -uExt x` for all `x ∈ ℝ` and having minimal positive
period `2 / m`. -/
theorem exists_global_periodic_extension_of_isDirichletHalfWaveOn {p q₀ lamStar ε : ℝ}
    (hp : 1 < p) (hε : ε = 1 ∨ ε = -1) {m : ℕ} {u : ℝ → ℝ}
    (hu : ODE.IsDirichletHalfWaveOn (lamStar - q₀) ε (2 * p.conjExponent - 1) 0 1 m u) :
    ∃ uExt : ℝ → ℝ,
      EqOn u uExt (Icc 0 1) ∧
      ODE.IsAngularODESol (lamStar - q₀) ε (2 * p.conjExponent - 1) uExt ∧
      (∀ x : ℝ, uExt (x + 1 / (m : ℝ)) = -uExt x) ∧
      ODE.IsLeastPosPeriod (2 / (m : ℝ)) uExt := by
  have hq : 1 < 2 * p.conjExponent - 1 := one_lt_criticalExponent hp
  have hq0 : 0 < 2 * p.conjExponent - 1 := zero_lt_one.trans hq
  obtain ⟨_, hm, X, s, _, hturn, hQX, hlen, heq⟩ :=
    (ODE.isDirichletHalfWaveOn_iff_exists_turningPoint hε hq).mp hu
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have htime : ODE.signChangingTimeMap (lamStar - q₀) ε (2 * p.conjExponent - 1) X =
      2 / (m : ℝ) := by
    field_simp [hm_pos.ne'] at hlen ⊢
    linarith
  set U := ODE.planarPotentialU (lamStar - q₀) ε (2 * p.conjExponent - 1)
  set w : ℝ → ℝ := ODE.symmPeriodicSol U (U X) X
  have hX : 0 < X := hturn.1
  have hlt : ∀ y ∈ Ico 0 X, U y < U X := fun y hy ↦ by
    have hy' := hturn.2.2 y hy
    rwa [← hturn.2.1] at hy'
  have hUc : Continuous U :=
    ODE.continuous_planarPotentialU_of_neg_one_lt (lamStar - q₀) ε (by linarith)
  have hint : IntervalIntegrable (fun y ↦ (Real.sqrt (U X - U y))⁻¹) volume 0 X :=
    ODE.intervalIntegrable_inv_sqrt_right_turning hX
      (ODE.hasDerivAt_planarPotentialU (lamStar - q₀) ε hq0) hlt rfl hQX
  have hw_sol : ODE.IsAngularODESol (lamStar - q₀) ε (2 * p.conjExponent - 1) w :=
    ODE.isAngularODESol_symmPeriodicSol hq0 hX hlt hQX
  have hw_per : ODE.IsLeastPosPeriod (2 / (m : ℝ)) w := by
    rw [← htime]
    exact ODE.isLeastPosPeriod_symmPeriodicSol hq0 hX hlt hQX
  have hhalf : 2 * ODE.quadratureTime U (U X) 0 X = 1 / (m : ℝ) := by
    have h4 := ODE.four_mul_quadratureTime_eq_signChangingTimeMap (lamStar - q₀) ε
      (2 * p.conjExponent - 1) X
    change 4 * ODE.quadratureTime U (U X) 0 X =
      ODE.signChangingTimeMap (lamStar - q₀) ε (2 * p.conjExponent - 1) X at h4
    rw [htime] at h4
    field_simp [hm_pos.ne'] at h4 ⊢
    linarith
  have hw_anti : ∀ x : ℝ, w (x + 1 / (m : ℝ)) = -w x := fun x ↦ by
    dsimp only [w]
    rw [← hhalf]
    exact ODE.symmPeriodicSol_add_half hX hUc (ODE.planarPotentialU_neg _ _ _) hlt hint x
  rcases heq with hpos | hneg
  · refine ⟨w, fun x hx ↦ ?_, hw_sol, hw_anti, hw_per⟩
    simpa [w, U] using hpos hx
  · refine ⟨fun x ↦ -w x, fun x hx ↦ ?_, hw_sol.neg,
      fun x ↦ by dsimp only; rw [hw_anti x, neg_neg], hw_per.neg⟩
    simpa [w, U] using hneg hx

/-- Anti-periodicity and minimal period for global critical solutions: any classical global
solution `w : ℝ → ℝ` of the critical ODE whose restriction to `[0, 1]` is a mode-`m` Dirichlet
half-wave satisfies `w (x + 1 / m) = -w x` for all `x ∈ ℝ` and has minimal period `2 / m`. -/
theorem antiperiodic_and_isLeastPosPeriod_of_isAngularODESol {p q₀ lamStar ε : ℝ} (hp : 1 < p)
    (hε : ε = 1 ∨ ε = -1) {m : ℕ} {w : ℝ → ℝ}
    (hw : ODE.IsAngularODESol (lamStar - q₀) ε (2 * p.conjExponent - 1) w)
    (hu : ODE.IsDirichletHalfWaveOn (lamStar - q₀) ε (2 * p.conjExponent - 1) 0 1 m w) :
    (∀ x : ℝ, w (x + 1 / (m : ℝ)) = -w x) ∧ ODE.IsLeastPosPeriod (2 / (m : ℝ)) w := by
  have hq : 1 < 2 * p.conjExponent - 1 := one_lt_criticalExponent hp
  obtain ⟨uExt, heq, huExt_sol, hanti, hper⟩ :=
    exists_global_periodic_extension_of_isDirichletHalfWaveOn hp hε hu
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 (1 / 2 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hev : w =ᶠ[𝓝 (1 / 2 : ℝ)] uExt := Filter.eventually_of_mem hnhds fun y hy ↦ heq hy
  have hEq : w = uExt := funext fun t ↦
    ODE.IsAngularODESol.eq_of_eq_at hq hw huExt_sol (heq hhalf) hev.deriv_eq t
  subst hEq
  exact ⟨hanti, hper⟩

/-- First integral on `[0, 1]` for any classical Dirichlet half-wave `u` of the critical ODE:
`(u'(x))² - (ε / p^*) |u(x)|^{2p^*} + (lamStar - q₀) u(x)² = (u'(0))²` for all `x ∈ [0, 1]`. -/
theorem firstIntegral_of_isDirichletHalfWaveOn {p q₀ lamStar ε : ℝ} (hp : 1 < p)
    (hε : ε = 1 ∨ ε = -1) {m : ℕ} {u : ℝ → ℝ}
    (hu : ODE.IsDirichletHalfWaveOn (lamStar - q₀) ε (2 * p.conjExponent - 1) 0 1 m u)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (derivWithin u (Icc 0 1) x) ^ 2 - ε / p.conjExponent * |u x| ^ (2 * p.conjExponent) +
        (lamStar - q₀) * (u x) ^ 2 = (derivWithin u (Icc 0 1) 0) ^ 2 := by
  obtain ⟨uExt, heq, huExt_sol, -, -⟩ :=
    exists_global_periodic_extension_of_isDirichletHalfWaveOn hp hε hu
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hdu_eq : ∀ y ∈ Icc (0 : ℝ) 1, derivWithin u (Icc 0 1) y = deriv uExt y := fun y hy ↦ by
    have hd : HasDerivWithinAt uExt (deriv uExt y) (Icc 0 1) y :=
      (huExt_sol.hasDerivAt y).hasDerivWithinAt
    exact (hd.congr heq (heq hy)).derivWithin (uniqueDiffOn_Icc zero_lt_one y hy)
  have huExt0 : uExt 0 = 0 := (heq h0).symm.trans hu.2.2.2.2.1
  rw [hdu_eq x hx, hdu_eq 0 h0, heq hx]
  exact firstIntegral_of_isAngularODESol hp huExt_sol huExt0 x

/-! ### 3. Amplitude Bounds and Determination of `ε` (Theorems 3.2, 3.3, and 3.6) -/

/-- Focusing amplitude bound: when `ε = 1` and `q₀ < lamStar`, any turning amplitude `a_m > 0`
with `planarForceQ (lamStar - q₀) 1 (2p^* - 1) a_m < 0` satisfies
`a_m < (lamStar - q₀)^((p - 1) / 2)`. -/
theorem turningAmplitude_lt_of_pos_one {p q₀ lamStar a_m : ℝ} (hp : 1 < p)
    (ha : 0 < a_m)
    (hQ : ODE.planarForceQ (lamStar - q₀) 1 (2 * p.conjExponent - 1) a_m < 0) :
    a_m < (lamStar - q₀) ^ ((p - 1) / 2) := by
  rw [ODE.planarForceQ_apply, ODE.signedPow_apply, abs_of_pos ha,
    show (2 * p.conjExponent - 1) - 1 = 2 * p.conjExponent - 2 by ring] at hQ
  have hpow_lt : a_m ^ (2 * p.conjExponent - 2) < lamStar - q₀ := by
    have hneg : a_m * (a_m ^ (2 * p.conjExponent - 2) - (lamStar - q₀)) < 0 := by linarith
    have hsub := neg_of_mul_neg_right hneg ha.le
    linarith
  have hinv_pos : 0 < (p - 1) / 2 := by linarith
  have hrpow := Real.rpow_lt_rpow (Real.rpow_nonneg ha.le _) hpow_lt hinv_pos
  rwa [← Real.rpow_mul ha.le, two_mul_conjExponent_sub_two_mul hp, Real.rpow_one] at hrpow

/-- Defocusing sub-threshold amplitude bound: when `lamStar < q₀` and `ε = -1`, any sign-changing
turning amplitude `a_m` with `s > 0` satisfies `(p^* (q₀ - lamStar))^((p - 1) / 2) < a_m`. -/
theorem turningAmplitude_gt_of_lt {p q₀ lamStar a_m s : ℝ} (hp : 1 < p) (hμ : lamStar < q₀)
    (hs : 0 < s)
    (hturn : ODE.IsSignChangingTurningPoint (lamStar - q₀) (-1) (2 * p.conjExponent - 1) a_m s) :
    (p.conjExponent * (q₀ - lamStar)) ^ ((p - 1) / 2) < a_m := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hpstar : 0 < p.conjExponent := hpq.symm.pos
  have ha : 0 < a_m := hturn.1
  have hUX : 0 < ODE.planarPotentialU (lamStar - q₀) (-1) (2 * p.conjExponent - 1) a_m := by
    rw [hturn.2.1]; exact sq_pos_of_pos hs
  rw [planarPotentialU_critical_eq hp, abs_of_pos ha] at hUX
  have hsplit : a_m ^ (2 * p.conjExponent) = a_m ^ 2 * a_m ^ (2 * p.conjExponent - 2) := by
    calc a_m ^ (2 * p.conjExponent)
        = a_m ^ ((2 : ℝ) + (2 * p.conjExponent - 2)) := by ring_nf
      _ = a_m ^ (2 : ℝ) * a_m ^ (2 * p.conjExponent - 2) := Real.rpow_add ha 2 _
      _ = a_m ^ 2 * a_m ^ (2 * p.conjExponent - 2) := by norm_cast
  rw [hsplit] at hUX
  have hfac : (lamStar - q₀) * a_m ^ 2 - -1 / p.conjExponent *
      (a_m ^ 2 * a_m ^ (2 * p.conjExponent - 2)) =
      a_m ^ 2 / p.conjExponent *
        (a_m ^ (2 * p.conjExponent - 2) - p.conjExponent * (q₀ - lamStar)) := by
    field_simp [hpstar.ne']; ring
  rw [hfac] at hUX
  have hpow_gt : p.conjExponent * (q₀ - lamStar) < a_m ^ (2 * p.conjExponent - 2) := by
    have hpos_fac : 0 < a_m ^ 2 / p.conjExponent := by positivity
    have hpos_sub := (mul_pos_iff_of_pos_left hpos_fac).mp hUX
    linarith
  have hinv_pos : 0 < (p - 1) / 2 := by linarith
  have hbase_nonneg : 0 ≤ p.conjExponent * (q₀ - lamStar) :=
    mul_nonneg hpstar.le (sub_nonneg.mpr hμ.le)
  have hrpow := Real.rpow_lt_rpow hbase_nonneg hpow_gt hinv_pos
  rwa [← Real.rpow_mul ha.le, two_mul_conjExponent_sub_two_mul hp, Real.rpow_one] at hrpow

/-- Sign determination for `q₀ < lamStar`: when `q₀ < lamStar` and `lamStar ≠ q₀ + m² π²`, any
mode-`m` Dirichlet half-wave of the critical ODE with `ε ∈ {1, -1}` satisfies `ε = 1` if
`q₀ + m² π² < lamStar`, and `ε = -1` if `lamStar < q₀ + m² π²`. -/
theorem epsilon_eq_of_isDirichletHalfWaveOn_gt {p q₀ lamStar ε : ℝ} (hp : 1 < p)
    (hgt : q₀ < lamStar) {m : ℕ} (hne : lamStar ≠ q₀ + ((m : ℝ) * Real.pi) ^ 2)
    (hε : ε = 1 ∨ ε = -1) {u : ℝ → ℝ}
    (hu : ODE.IsDirichletHalfWaveOn (lamStar - q₀) ε (2 * p.conjExponent - 1) 0 1 m u) :
    ε = if q₀ + ((m : ℝ) * Real.pi) ^ 2 < lamStar then 1 else -1 := by
  have hq : 1 < 2 * p.conjExponent - 1 := one_lt_criticalExponent hp
  have hμ : 0 < lamStar - q₀ := sub_pos.mpr hgt
  have hm : 1 ≤ m := hu.2.1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt (lamStar - q₀) := Real.sqrt_pos.mpr hμ
  obtain ⟨a_m, ha_pos, -, hQ, htime, -, -, -, -⟩ :=
    exists_turningAmplitude_of_isDirichletHalfWaveOn hp hε hu
  rcases lt_trichotomy lamStar (q₀ + ((m : ℝ) * Real.pi) ^ 2) with hlt_p | heq_p | hgt_p
  · split_ifs with hcond
    · linarith
    · rcases hε with rfl | rfl
      · exfalso
        have ha_lt : a_m < ODE.planarCriticalPoint (lamStar - q₀) (2 * p.conjExponent - 1) := by
          rw [planarCriticalPoint_critical_eq hp hgt]
          exact turningAmplitude_lt_of_pos_one hp ha_pos hQ
        have himg : 2 / (m : ℝ) ∈ Ioi (2 * Real.pi / Real.sqrt (lamStar - q₀)) := by
          rw [← ODE.image_signChangingTimeMap_pos_one_of_one_lt hμ hq]
          exact ⟨a_m, ⟨ha_pos, ha_lt⟩, htime⟩
        have hmul : (m : ℝ) * Real.pi < Real.sqrt (lamStar - q₀) := by
          have h1 := (div_lt_div_iff₀ hsqrt_pos hm_pos).mp himg
          linarith
        nlinarith [Real.sq_sqrt hμ.le, mul_pos hm_pos Real.pi_pos]
      · rfl
  · exact absurd heq_p hne
  · split_ifs with hcond
    · rcases hε with rfl | rfl
      · rfl
      · exfalso
        have himg : 2 / (m : ℝ) ∈ Ioo 0 (2 * Real.pi / Real.sqrt (lamStar - q₀)) := by
          rw [← ODE.image_signChangingTimeMap_neg_one_of_one_lt_pos hμ hq]
          exact ⟨a_m, ha_pos, htime⟩
        have hmul : Real.sqrt (lamStar - q₀) < (m : ℝ) * Real.pi := by
          have h1 := (div_lt_div_iff₀ hm_pos hsqrt_pos).mp himg.2
          linarith
        nlinarith [Real.sq_sqrt hμ.le, hsqrt_pos]
    · linarith

/-- Sign determination for `lamStar ≤ q₀`: any mode-`m` Dirichlet half-wave of the critical ODE
with `ε ∈ {1, -1}` satisfies `ε = -1`. -/
theorem epsilon_eq_neg_one_of_isDirichletHalfWaveOn_le {p q₀ lamStar ε : ℝ} (hp : 1 < p)
    (hle : lamStar ≤ q₀) (hε : ε = 1 ∨ ε = -1) {m : ℕ} {u : ℝ → ℝ}
    (hu : ODE.IsDirichletHalfWaveOn (lamStar - q₀) ε (2 * p.conjExponent - 1) 0 1 m u) :
    ε = -1 := by
  rcases hε with rfl | rfl
  · exfalso
    have hμ := ODE.mu_pos_of_isDirichletHalfWaveOn_pos_one (one_lt_criticalExponent hp) hu
    linarith
  · rfl

/-- Canonical nonlinearity sign `ε ∈ {+1, -1}` across all off-prior spectral regimes:
`+1` when `q₀ + m² π² < lamStar` and `-1` when `lamStar < q₀ + m² π²`. -/
noncomputable def criticalSign (m : ℕ) (q₀ lamStar : ℝ) : ℝ :=
  if q₀ + ((m : ℝ) * Real.pi) ^ 2 < lamStar then 1 else -1

theorem criticalSign_def (m : ℕ) (q₀ lamStar : ℝ) :
    criticalSign m q₀ lamStar =
      if q₀ + ((m : ℝ) * Real.pi) ^ 2 < lamStar then 1 else -1 := by rfl

@[simp]
theorem criticalSign_eq_one_of_gt {m : ℕ} {q₀ lamStar : ℝ}
    (h : q₀ + ((m : ℝ) * Real.pi) ^ 2 < lamStar) : criticalSign m q₀ lamStar = 1 := by
  simp [criticalSign_def, h]

@[simp]
theorem criticalSign_eq_neg_one_of_lt {m : ℕ} {q₀ lamStar : ℝ}
    (h : lamStar < q₀ + ((m : ℝ) * Real.pi) ^ 2) : criticalSign m q₀ lamStar = -1 := by
  rw [criticalSign_def]
  split_ifs with h'
  · linarith
  · rfl

/-- At the unperturbed constant-prior eigenvalue `lamStar = q₀ + m² π²`, no nontrivial mode-`m`
Dirichlet half-wave with `ε ∈ {1, -1}` exists. -/
theorem not_isDirichletHalfWaveOn_at_prior_eigenvalue {p q₀ ε : ℝ} (hp : 1 < p)
    (hε : ε = 1 ∨ ε = -1) {m : ℕ} {u : ℝ → ℝ} :
    ¬ ODE.IsDirichletHalfWaveOn (((m : ℝ) * Real.pi) ^ 2) ε (2 * p.conjExponent - 1) 0 1 m u := by
  intro hu
  have hq : 1 < 2 * p.conjExponent - 1 := one_lt_criticalExponent hp
  have hm : 1 ≤ m := hu.2.1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hμ_pos : 0 < ((m : ℝ) * Real.pi) ^ 2 := sq_pos_of_pos (mul_pos hm_pos Real.pi_pos)
  have hu' : ODE.IsDirichletHalfWaveOn ((q₀ + ((m : ℝ) * Real.pi) ^ 2) - q₀) ε
      (2 * p.conjExponent - 1) 0 1 m u := by
    simpa using hu
  obtain ⟨a_m, ha_pos, -, hQ, htime, -, -, -, -⟩ :=
    exists_turningAmplitude_of_isDirichletHalfWaveOn hp hε hu'
  have hsqrt : Real.sqrt ((q₀ + ((m : ℝ) * Real.pi) ^ 2) - q₀) = (m : ℝ) * Real.pi := by
    rw [add_sub_cancel_left, Real.sqrt_sq (mul_pos hm_pos Real.pi_pos).le]
  have hbase : 2 * Real.pi / Real.sqrt ((q₀ + ((m : ℝ) * Real.pi) ^ 2) - q₀) = 2 / (m : ℝ) := by
    rw [hsqrt]; field_simp [Real.pi_ne_zero, hm_pos.ne']
  rcases hε with rfl | rfl
  · have ha_lt : a_m < ODE.planarCriticalPoint ((q₀ + ((m : ℝ) * Real.pi) ^ 2) - q₀)
        (2 * p.conjExponent - 1) := by
      rw [planarCriticalPoint_critical_eq hp (by linarith)]
      exact turningAmplitude_lt_of_pos_one hp ha_pos hQ
    have himg : 2 / (m : ℝ) ∈
        Ioi (2 * Real.pi / Real.sqrt ((q₀ + ((m : ℝ) * Real.pi) ^ 2) - q₀)) := by
      rw [← ODE.image_signChangingTimeMap_pos_one_of_one_lt (by simpa using hμ_pos) hq]
      exact ⟨a_m, ⟨ha_pos, ha_lt⟩, htime⟩
    rw [hbase, mem_Ioi] at himg
    exact lt_irrefl _ himg
  · have himg : 2 / (m : ℝ) ∈
        Ioo 0 (2 * Real.pi / Real.sqrt ((q₀ + ((m : ℝ) * Real.pi) ^ 2) - q₀)) := by
      rw [← ODE.image_signChangingTimeMap_neg_one_of_one_lt_pos (by simpa using hμ_pos) hq]
      exact ⟨a_m, ha_pos, htime⟩
    rw [hbase] at himg
    exact lt_irrefl _ himg.2

/-- Unified sign classification across all `q₀, lamStar ∈ ℝ`: any mode-`m` Dirichlet half-wave
forces `lamStar ≠ q₀ + m² π²` and `ε = criticalSign m q₀ lamStar`. -/
theorem eq_criticalSign_of_isDirichletHalfWaveOn {p q₀ lamStar ε : ℝ} (hp : 1 < p)
    (hε : ε = 1 ∨ ε = -1) {m : ℕ} {u : ℝ → ℝ}
    (hu : ODE.IsDirichletHalfWaveOn (lamStar - q₀) ε (2 * p.conjExponent - 1) 0 1 m u) :
    lamStar ≠ q₀ + ((m : ℝ) * Real.pi) ^ 2 ∧ ε = criticalSign m q₀ lamStar := by
  have hne : lamStar ≠ q₀ + ((m : ℝ) * Real.pi) ^ 2 := by
    rintro rfl
    rw [add_sub_cancel_left] at hu
    exact not_isDirichletHalfWaveOn_at_prior_eigenvalue (q₀ := q₀) hp hε hu
  refine ⟨hne, ?_⟩
  rcases lt_or_ge q₀ lamStar with hgt | hle
  · rw [criticalSign_def]
    exact epsilon_eq_of_isDirichletHalfWaveOn_gt hp hgt hne hε hu
  · have hm : 1 ≤ m := hu.2.1
    have hlt_prior : lamStar < q₀ + ((m : ℝ) * Real.pi) ^ 2 := by
      have hpos : 0 < ((m : ℝ) * Real.pi) ^ 2 :=
        sq_pos_of_pos (mul_pos (Nat.cast_pos.mpr hm) Real.pi_pos)
      linarith
    rw [criticalSign_eq_neg_one_of_lt hlt_prior]
    exact epsilon_eq_neg_one_of_isDirichletHalfWaveOn_le hp hle hε hu

/-- Optimal potential representation in the focusing branch `lamStar > q₀ + m² π²`: for any
constant prior `q₀` and `1 < p < ∞`, every optimal potential `qHat` solving Problem `(IOSP)`
satisfies `qHat(x) = q₀ + |u_m(x)|^{2p^* - 2}` almost everywhere on `[0, 1]` for a mode-`m`
Dirichlet half-wave `u_m` with `ε = +1` and `u_m'(0) > 0`. -/
theorem optimalPotential_ae_eq_of_gt {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) {q₀ lamStar : ℝ}
    (hgt : q₀ + ((m : ℝ) * Real.pi) ^ 2 < lamStar) {qHat : Lp ℝ (ENNReal.ofReal p) μ01}
    (hsol : IsIOSPSolution (ENNReal.ofReal p) m lamStar
      (constPotential (ENNReal.ofReal p) q₀) qHat) :
    ∃ u : ℝ → ℝ,
      0 < derivWithin u (Icc 0 1) 0 ∧
      ODE.IsDirichletHalfWaveOn (lamStar - q₀) 1 (2 * p.conjExponent - 1) 0 1 m u ∧
      ((qHat : ℝ → ℝ) =ᵐ[μ01] fun x ↦ q₀ + |u x| ^ (2 * p.conjExponent - 2)) := by
  obtain ⟨ε, u, hε, hdu0, hu, hae⟩ :=
    exists_critical_halfWave_of_isIOSPSolution_const hp hm hgt.ne' hsol
  have hε_eq : ε = 1 :=
    (eq_criticalSign_of_isDirichletHalfWaveOn hp hε hu).2.trans (criticalSign_eq_one_of_gt hgt)
  subst hε_eq
  refine ⟨u, hdu0, hu, ?_⟩
  filter_upwards [hae] with x hx
  linarith

/-- Optimal potential representation in the defocusing branch `lamStar < q₀ + m² π²`: for any
constant prior `q₀` and `1 < p < ∞`, every optimal potential `qHat` solving Problem `(IOSP)`
satisfies `qHat(x) = q₀ - |u_m(x)|^{2p^* - 2}` almost everywhere on `[0, 1]` for a mode-`m`
Dirichlet half-wave `u_m` with `ε = -1` and `u_m'(0) > 0`. -/
theorem optimalPotential_ae_eq_of_lt {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) {q₀ lamStar : ℝ}
    (hlt : lamStar < q₀ + ((m : ℝ) * Real.pi) ^ 2) {qHat : Lp ℝ (ENNReal.ofReal p) μ01}
    (hsol : IsIOSPSolution (ENNReal.ofReal p) m lamStar
      (constPotential (ENNReal.ofReal p) q₀) qHat) :
    ∃ u : ℝ → ℝ,
      0 < derivWithin u (Icc 0 1) 0 ∧
      ODE.IsDirichletHalfWaveOn (lamStar - q₀) (-1) (2 * p.conjExponent - 1) 0 1 m u ∧
      ((qHat : ℝ → ℝ) =ᵐ[μ01] fun x ↦ q₀ - |u x| ^ (2 * p.conjExponent - 2)) := by
  obtain ⟨ε, u, hε, hdu0, hu, hae⟩ :=
    exists_critical_halfWave_of_isIOSPSolution_const hp hm hlt.ne hsol
  have hε_eq : ε = -1 :=
    (eq_criticalSign_of_isDirichletHalfWaveOn hp hε hu).2.trans (criticalSign_eq_neg_one_of_lt hlt)
  subst hε_eq
  refine ⟨u, hdu0, hu, ?_⟩
  filter_upwards [hae] with x hx
  linarith

end Papers.arxiv_2603_19824

end
