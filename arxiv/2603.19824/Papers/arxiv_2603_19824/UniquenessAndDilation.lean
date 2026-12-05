module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Yonghui Xia, Meirong Zhang, "A
   dynamical system framework yielding quantitative inverse spectral results for Sturm-Liouville
   operators", arXiv:2603.19824, https://arxiv.org/abs/2603.19824. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19824.ErrorFormula

/-!
# Global Uniqueness of Optimal Potentials and the Mode-Dilation Relation

Formalization of Section 5 of `arXiv:2603.19824`: the five-regime quarter-period maximum formula
`\eqref{zuidazhi}` for critical Dirichlet half-waves, uniqueness up to sign of nontrivial solutions
of the critical boundary-value problem `\eqref{cri}`, global uniqueness of the optimal potential
`\hat q` solving Problem `(IOSP)` across all `q₀, lamStar ∈ ℝ`, `1 ≤ m`, and `1 < p ≤ ∞`
(Theorem 5.1), and the mode-dilation conjugacy `\mathcal{Z}_1 ∘ \mathcal{R}_m = \mathcal{R}_m ∘
\mathcal{Z}_m` relating higher-order and principal inverse spectral errors (Theorem 5.3), proved
under standard Lean axioms.

## Main declarations

- **Quarter-period maximum formula and uniqueness up to sign of critical half-waves**:
  `Papers.arxiv_2603_19824.turningAmplitudeFormula`,
  `Papers.arxiv_2603_19824.turningAmplitudeFormula_eq_at_priorValue`,
  `Papers.arxiv_2603_19824.halfWave_quarterPeriod_and_max_eq`,
  `Papers.arxiv_2603_19824.exists_isDirichletHalfWaveOn_criticalSign`,
  `Papers.arxiv_2603_19824.eqOn_or_eqOn_neg_of_isDirichletHalfWaveOn`.
- **Global uniqueness of Problem `(IOSP)` for constant priors (`1 < p ≤ ∞`)**:
  `Papers.arxiv_2603_19824.existsUnique_isIOSPSolution_const_ofReal`,
  `Papers.arxiv_2603_19824.isIOSPSolution_const_iff_of_isDirichletHalfWaveOn`,
  `Papers.arxiv_2603_19824.existsUnique_isIOSPSolution_const`.
- **Reduced error function `\mathcal{Z}_m`, dilation homeomorphism `\mathcal{R}_m`, and dilation**:
  `Papers.arxiv_2603_19824.errorFuncLp`,
  `Papers.arxiv_2603_19824.errorFormula_eq_errorFuncLp_sub`,
  `Papers.arxiv_2603_19824.errorFunc`,
  `Papers.arxiv_2603_19824.continuous_errorFunc`,
  `Papers.arxiv_2603_19824.dilationHomeomorph`,
  `Papers.arxiv_2603_19824.errorFuncLp_comp_dilationHomeomorph`,
  `Papers.arxiv_2603_19824.errorFunc_comp_dilationHomeomorph`,
  `Papers.arxiv_2603_19824.norm_sub_eq_errorFunc_of_isIOSPSolution`,
  `Papers.arxiv_2603_19824.norm_sub_eq_dilation_of_isIOSPSolution`.

## Source correspondence

- Source file: `isp2603014_final_arxiv.tex` (`arXiv:2603.19824`).
- Section 5, Theorem 5.1 and `\eqref{zuidazhi}` (lines 753–770):
  `turningAmplitudeFormula`, `turningAmplitudeFormula_eq_at_priorValue`,
  `halfWave_quarterPeriod_and_max_eq`, `exists_isDirichletHalfWaveOn_criticalSign`,
  `eqOn_or_eqOn_neg_of_isDirichletHalfWaveOn`, `existsUnique_isIOSPSolution_const_ofReal`,
  `isIOSPSolution_const_iff_of_isDirichletHalfWaveOn`, `existsUnique_isIOSPSolution_const`.
- Section 5, `\mathcal{Z}_m`, `\mathcal{R}_m`, and Theorem 5.3 (lines 784–807):
  `errorFuncLp`, `errorFormula_eq_errorFuncLp_sub`, `errorFunc`, `dilationHomeomorph`,
  `errorFuncLp_comp_dilationHomeomorph`, `errorFunc_comp_dilationHomeomorph`,
  `norm_sub_eq_errorFunc_of_isIOSPSolution`, `norm_sub_eq_dilation_of_isIOSPSolution`.

## Formalization Notes

- **Quarter-period evaluation point in `\eqref{zuidazhi}` (Section 5, line 761)**: the paper writes
  `u_m(T / 4) = u_m(m / 2)`, whereas `T = 2 / m` (Lemma 3.1) yields `T / 4 = 1 / (2 m)` (which
  coincides with `m / 2` only for `m = 1` and lies outside `[0, 1]` for `m ≥ 3`); formalized at the
  true quarter-period `1 / (2 * (m : ℝ))` in `halfWave_quarterPeriod_and_max_eq`. See
  `README.md#formalization-notes`.
- **Threshold branch `x = 0` of `\mathcal{Z}_m` (Section 5, line 789)**: inherits the same threshold
  transcription typo `(4 m² / p^*)^p I₀^(2p - 1) I₁` as `\eqref{result}` (line 740), whereas the
  exact `L^p` norm (and the unique value satisfying `\mathcal{Z}_1(\mathcal{R}_m(0)) =
  \mathcal{R}_m(\mathcal{Z}_m(0))` for `m ≥ 2`) is `4 m² p^* I₀^((2p - 1)/p) I₁^(1/p)`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_19824

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### 1. Quarter-Period Maximum Formula and Uniqueness Up to Sign of Critical Half-Waves -/

private lemma criticalSign_eq_one_or_neg_one (m : ℕ) (q₀ lamStar : ℝ) :
    criticalSign m q₀ lamStar = 1 ∨ criticalSign m q₀ lamStar = -1 := by
  rw [criticalSign_def]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma half_sub_one_mul_two_conj_sub_two_ud {p : ℝ} (hp : 1 < p) :
    ((p - 1) / 2) * (2 * p.conjExponent - 2) = 1 := by
  rw [Real.conjExponent]
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  field_simp [hp1]
  ring

private lemma neg_sub_one_mul_two_conj_ud {p : ℝ} (hp : 1 < p) :
    -(p - 1) * (2 * p.conjExponent) = -(2 * p) := by
  rw [Real.conjExponent]
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  field_simp [hp1]

private lemma one_lt_toReal_of_one_lt {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    1 < p.toReal := by
  rw [← ENNReal.toReal_one]
  exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp

/-- Five-regime turning-amplitude formula across all prior constants `q₀` and target eigenvalues
`lamStar`, taking the value `0` at the unperturbed prior eigenvalue `lamStar = q₀ + m² π²`. -/
noncomputable def turningAmplitudeFormula (p : ℝ) (m : ℕ) (q₀ lamStar : ℝ) : ℝ :=
  if q₀ + ((m : ℝ) * Real.pi) ^ 2 < lamStar then
    funcV2Inv p q₀ lamStar (Real.sqrt (lamStar - q₀) / (2 * (m : ℝ)))
  else if lamStar = q₀ + ((m : ℝ) * Real.pi) ^ 2 then
    0
  else if q₀ < lamStar then
    funcV1Inv p q₀ lamStar (Real.sqrt (lamStar - q₀) / (2 * (m : ℝ)))
  else if lamStar = q₀ then
    (2 * (m : ℝ) * Real.sqrt p.conjExponent * thresholdMomentI0 p) ^ (p - 1)
  else
    funcV3Inv p q₀ lamStar (Real.sqrt (q₀ - lamStar) / (2 * (m : ℝ)))

theorem turningAmplitudeFormula_def (p : ℝ) (m : ℕ) (q₀ lamStar : ℝ) :
    turningAmplitudeFormula p m q₀ lamStar =
      if q₀ + ((m : ℝ) * Real.pi) ^ 2 < lamStar then
        funcV2Inv p q₀ lamStar (Real.sqrt (lamStar - q₀) / (2 * (m : ℝ)))
      else if lamStar = q₀ + ((m : ℝ) * Real.pi) ^ 2 then
        0
      else if q₀ < lamStar then
        funcV1Inv p q₀ lamStar (Real.sqrt (lamStar - q₀) / (2 * (m : ℝ)))
      else if lamStar = q₀ then
        (2 * (m : ℝ) * Real.sqrt p.conjExponent * thresholdMomentI0 p) ^ (p - 1)
      else
        funcV3Inv p q₀ lamStar (Real.sqrt (q₀ - lamStar) / (2 * (m : ℝ))) := by rfl

/-- At the critical threshold `lamStar = q₀`, `turningAmplitudeFormula` equals the integral
expression `(2 m ∫₀¹ ((1 / p^*) (1 - t^{2p^*}))^{-1/2} dt)^{p - 1}`. -/
theorem turningAmplitudeFormula_eq_at_priorValue {p : ℝ} (hp : 1 < p) (m : ℕ) (q₀ : ℝ) :
    turningAmplitudeFormula p m q₀ q₀ =
      (2 * (m : ℝ) * ∫ t in (0 : ℝ)..1,
        1 / Real.sqrt (1 / p.conjExponent * (1 - t ^ (2 * p.conjExponent)))) ^ (p - 1) := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hpstar : 0 < p.conjExponent := hpq.symm.pos
  have hp1_ne : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [turningAmplitudeFormula_def]
    simp [Real.zero_rpow hp1_ne]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hpi_pos : 0 < ((m : ℝ) * Real.pi) ^ 2 := sq_pos_of_pos (mul_pos hm_pos Real.pi_pos)
    rw [turningAmplitudeFormula_def]
    split_ifs with h1 h2 h3 h4
    · linarith
    · linarith
    · linarith
    · congr 1
      have hint : (∫ t in (0 : ℝ)..1,
            1 / Real.sqrt (1 / p.conjExponent * (1 - t ^ (2 * p.conjExponent)))) =
          Real.sqrt p.conjExponent * thresholdMomentI0 p := by
        rw [thresholdMomentI0_def, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 / p.conjExponent),
          Real.sqrt_div zero_le_one, Real.sqrt_one]
        have hsq_ne : Real.sqrt p.conjExponent ≠ 0 := (Real.sqrt_pos.mpr hpstar).ne'
        field_simp [hsq_ne]
      rw [hint, mul_assoc]
    · exact absurd rfl h4

private lemma turningAmplitude_eq_turningAmplitudeFormula {p : ℝ} (hp : 1 < p) {m : ℕ}
    (hm : 1 ≤ m) {q₀ lamStar a_m s : ℝ} (hne : lamStar ≠ q₀ + ((m : ℝ) * Real.pi) ^ 2)
    (hs : 0 < s)
    (hturn : ODE.IsSignChangingTurningPoint (lamStar - q₀) (criticalSign m q₀ lamStar)
      (2 * p.conjExponent - 1) a_m s)
    (hQ : ODE.planarForceQ (lamStar - q₀) (criticalSign m q₀ lamStar)
      (2 * p.conjExponent - 1) a_m < 0)
    (htime : ODE.signChangingTimeMap (lamStar - q₀) (criticalSign m q₀ lamStar)
      (2 * p.conjExponent - 1) a_m = 2 / (m : ℝ)) :
    a_m = turningAmplitudeFormula p m q₀ lamStar := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpi_pos : 0 < ((m : ℝ) * Real.pi) ^ 2 := sq_pos_of_pos (mul_pos hm_pos Real.pi_pos)
  have ha : 0 < a_m := hturn.1
  rw [turningAmplitudeFormula_def]
  split_ifs with hgt_p hgt0 heq0
  · rw [criticalSign_eq_one_of_gt hgt_p] at hQ htime
    exact turningAmplitude_eq_funcV2Inv hp hm hgt_p ha hQ htime
  · have hlt_p : lamStar < q₀ + ((m : ℝ) * Real.pi) ^ 2 :=
      lt_of_le_of_ne (not_lt.mp hgt_p) hne
    rw [criticalSign_eq_neg_one_of_lt hlt_p] at htime
    exact turningAmplitude_eq_funcV1Inv hp hm hgt0 ha htime
  · have hlt_p : lamStar < q₀ + ((m : ℝ) * Real.pi) ^ 2 := by linarith
    rw [criticalSign_eq_neg_one_of_lt hlt_p, heq0, sub_self] at htime
    exact turningAmplitude_eq_at_priorValue hp hm ha htime
  · have hlt0 : lamStar < q₀ := lt_of_le_of_ne (not_lt.mp hgt0) heq0
    have hlt_p : lamStar < q₀ + ((m : ℝ) * Real.pi) ^ 2 := by linarith
    rw [criticalSign_eq_neg_one_of_lt hlt_p] at hturn htime
    exact turningAmplitude_eq_funcV3Inv hp hm hlt0 hs hturn htime

/-- Quarter-period evaluation, vanishing derivative, and uniform maximum bound for any mode-`m`
critical Dirichlet half-wave `u` off the unperturbed prior eigenvalue: `|u(1 / (2m))|` equals
`turningAmplitudeFormula p m q₀ lamStar`, `u'(1 / (2m)) = 0`, and `|u(x)| ≤
turningAmplitudeFormula p m q₀ lamStar` for all `x ∈ [0, 1]`. -/
theorem halfWave_quarterPeriod_and_max_eq {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    {q₀ lamStar : ℝ} (hne : lamStar ≠ q₀ + ((m : ℝ) * Real.pi) ^ 2) {u : ℝ → ℝ}
    (hu : ODE.IsDirichletHalfWaveOn (lamStar - q₀) (criticalSign m q₀ lamStar)
      (2 * p.conjExponent - 1) 0 1 m u) :
    |u (1 / (2 * (m : ℝ)))| = turningAmplitudeFormula p m q₀ lamStar ∧
      deriv u (1 / (2 * (m : ℝ))) = 0 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, |u x| ≤ turningAmplitudeFormula p m q₀ lamStar := by
  have hε := criticalSign_eq_one_or_neg_one m q₀ lamStar
  have hq : 1 < 2 * p.conjExponent - 1 := one_lt_criticalExponent hp
  obtain ⟨a_m, _, hturn, hQ, htime, hEn, habs_le, habs_q, -⟩ :=
    exists_turningAmplitude_of_isDirichletHalfWaveOn hp hε hu
  have hs_pos : 0 < |derivWithin u (Icc 0 1) 0| :=
    abs_pos.mpr (hu.derivWithin_left_ne_zero hq)
  have ha_eq : a_m = turningAmplitudeFormula p m q₀ lamStar :=
    turningAmplitude_eq_turningAmplitudeFormula hp hm hne hs_pos hturn hQ htime
  set x₀ : ℝ := 1 / (2 * (m : ℝ))
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hx₀_Ioo : x₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hfirst := firstIntegral_of_isDirichletHalfWaveOn hp hε hu (Ioo_subset_Icc_self hx₀_Ioo)
  have hux₀_sq : (u x₀) ^ 2 = a_m ^ 2 := by rw [← sq_abs, habs_q]
  rw [habs_q, hux₀_sq] at hfirst
  have hdw_sq : (derivWithin u (Icc 0 1) x₀) ^ 2 = 0 := by linarith
  have hdw_zero : derivWithin u (Icc 0 1) x₀ = 0 := sq_eq_zero_iff.mp hdw_sq
  have hd_zero : deriv u x₀ = 0 := by
    rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2)] at hdw_zero
  exact ⟨habs_q.trans ha_eq, hd_zero, fun x hx ↦ (habs_le x hx).trans_eq ha_eq⟩

/-- Existence of a classical mode-`m` critical Dirichlet half-wave on `[0, 1]` with positive
initial slope whenever `lamStar ≠ q₀ + m² π²` (`1 < p < ∞`, `1 ≤ m`). -/
theorem exists_isDirichletHalfWaveOn_criticalSign {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    {q₀ lamStar : ℝ} (hne : lamStar ≠ q₀ + ((m : ℝ) * Real.pi) ^ 2) :
    ∃ u : ℝ → ℝ,
      0 < derivWithin u (Icc 0 1) 0 ∧
      ODE.IsDirichletHalfWaveOn (lamStar - q₀) (criticalSign m q₀ lamStar)
        (2 * p.conjExponent - 1) 0 1 m u := by
  obtain ⟨qHat, hsol⟩ :=
    exists_isIOSPSolution_ofReal hp hm lamStar (constPotential (ENNReal.ofReal p) q₀)
  obtain ⟨ε, u, hε, hdu0, hu, -⟩ :=
    exists_critical_halfWave_of_isIOSPSolution_const hp hm hne hsol
  have hε_eq : ε = criticalSign m q₀ lamStar :=
    (eq_criticalSign_of_isDirichletHalfWaveOn hp hε hu).2
  subst hε_eq
  exact ⟨u, hdu0, hu⟩

/-- Uniqueness up to sign of nontrivial mode-`m` solutions of the critical Dirichlet boundary-value
problem on `[0, 1]` (`1 < p < ∞`, `1 ≤ m`, `lamStar ≠ q₀ + m² π²`): any two critical Dirichlet
half-waves `u₁, u₂` satisfy `u₁ = u₂` or `u₁ = -u₂` on `[0, 1]`. -/
theorem eqOn_or_eqOn_neg_of_isDirichletHalfWaveOn {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    {q₀ lamStar : ℝ} (hne : lamStar ≠ q₀ + ((m : ℝ) * Real.pi) ^ 2) {u₁ u₂ : ℝ → ℝ}
    (hu₁ : ODE.IsDirichletHalfWaveOn (lamStar - q₀) (criticalSign m q₀ lamStar)
      (2 * p.conjExponent - 1) 0 1 m u₁)
    (hu₂ : ODE.IsDirichletHalfWaveOn (lamStar - q₀) (criticalSign m q₀ lamStar)
      (2 * p.conjExponent - 1) 0 1 m u₂) :
    EqOn u₁ u₂ (Icc 0 1) ∨ EqOn u₁ (-u₂) (Icc 0 1) := by
  have hε := criticalSign_eq_one_or_neg_one m q₀ lamStar
  have hq : 1 < 2 * p.conjExponent - 1 := one_lt_criticalExponent hp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨_, _, X₁, s₁, hs₁, hturn₁, hQ₁, hlen₁, heq₁⟩ :=
    (ODE.isDirichletHalfWaveOn_iff_exists_turningPoint hε hq).mp hu₁
  obtain ⟨_, _, X₂, s₂, hs₂, hturn₂, hQ₂, hlen₂, heq₂⟩ :=
    (ODE.isDirichletHalfWaveOn_iff_exists_turningPoint hε hq).mp hu₂
  have htime₁ : ODE.signChangingTimeMap (lamStar - q₀) (criticalSign m q₀ lamStar)
      (2 * p.conjExponent - 1) X₁ = 2 / (m : ℝ) := by
    field_simp [hm_pos.ne'] at hlen₁ ⊢; linarith
  have htime₂ : ODE.signChangingTimeMap (lamStar - q₀) (criticalSign m q₀ lamStar)
      (2 * p.conjExponent - 1) X₂ = 2 / (m : ℝ) := by
    field_simp [hm_pos.ne'] at hlen₂ ⊢; linarith
  have hX₁ := turningAmplitude_eq_turningAmplitudeFormula hp hm hne hs₁ hturn₁ hQ₁ htime₁
  have hX₂ := turningAmplitude_eq_turningAmplitudeFormula hp hm hne hs₂ hturn₂ hQ₂ htime₂
  have hX_eq : X₂ = X₁ := hX₂.trans hX₁.symm
  subst hX_eq
  rcases heq₁ with h1 | h1 <;> rcases heq₂ with h2 | h2
  · exact Or.inl fun x hx ↦ (h1 hx).trans (h2 hx).symm
  · exact Or.inr fun x hx ↦ by
      rw [Pi.neg_apply, h1 hx, h2 hx, neg_neg]
  · exact Or.inr fun x hx ↦ by
      rw [Pi.neg_apply, h1 hx, h2 hx]
  · exact Or.inl fun x hx ↦ (h1 hx).trans (h2 hx).symm

private lemma abs_eq_of_eqOn_or_eqOn_neg {u₁ u₂ : ℝ → ℝ}
    (h : EqOn u₁ u₂ (Icc 0 1) ∨ EqOn u₁ (-u₂) (Icc 0 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |u₁ x| = |u₂ x| := by
  rcases h with heq | hneg
  · rw [heq hx]
  · rw [hneg hx, Pi.neg_apply, abs_neg]

/-! ### 2. Global Uniqueness of Problem `(IOSP)` for Constant Priors (`1 < p ≤ ∞`) -/

/-- Global existence and uniqueness of the optimal potential `qHat ∈ L^p([0, 1])` solving Problem
`(IOSP)` for any constant prior `q₀ ∈ ℝ`, target eigenvalue `lamStar ∈ ℝ`, mode `m ≥ 1`, and finite
exponent `1 < p < ∞`. -/
theorem existsUnique_isIOSPSolution_const_ofReal {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    (q₀ lamStar : ℝ) :
    ∃! qHat : Lp ℝ (ENNReal.ofReal p) μ01,
      IsIOSPSolution (ENNReal.ofReal p) m lamStar
        (constPotential (ENNReal.ofReal p) q₀) qHat := by
  obtain ⟨qHat, hsol⟩ :=
    exists_isIOSPSolution_ofReal hp hm lamStar (constPotential (ENNReal.ofReal p) q₀)
  refine ⟨qHat, hsol, fun q' hsol' ↦ ?_⟩
  rcases lt_trichotomy lamStar (q₀ + ((m : ℝ) * Real.pi) ^ 2) with hlt | heq | hgt
  · obtain ⟨u, -, hu, hae⟩ := optimalPotential_ae_eq_of_lt hp hm hlt hsol
    obtain ⟨u', -, hu', hae'⟩ := optimalPotential_ae_eq_of_lt hp hm hlt hsol'
    have hu_cs : ODE.IsDirichletHalfWaveOn (lamStar - q₀) (criticalSign m q₀ lamStar)
        (2 * p.conjExponent - 1) 0 1 m u := by rwa [criticalSign_eq_neg_one_of_lt hlt]
    have hu'_cs : ODE.IsDirichletHalfWaveOn (lamStar - q₀) (criticalSign m q₀ lamStar)
        (2 * p.conjExponent - 1) 0 1 m u' := by rwa [criticalSign_eq_neg_one_of_lt hlt]
    have hsign := eqOn_or_eqOn_neg_of_isDirichletHalfWaveOn hp hm hlt.ne hu'_cs hu_cs
    refine Lp.ext_iff.mpr ?_
    filter_upwards [hae', hae, ae_restrict_mem measurableSet_Icc] with x hx' hx hx_mem
    rw [hx', hx, abs_eq_of_eqOn_or_eqOn_neg hsign hx_mem]
  · have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
    have hq0_ev : ODE.slDirichletEigenvalue (constPotential (ENNReal.ofReal p) q₀) 0 1 m =
        lamStar := by
      rw [slDirichletEigenvalue_constPotential _ q₀ hm, heq]
    rw [(isIOSPSolution_iff_eq_of_eigenvalue_eq hp1 hq0_ev).mp hsol',
      (isIOSPSolution_iff_eq_of_eigenvalue_eq hp1 hq0_ev).mp hsol]
  · obtain ⟨u, -, hu, hae⟩ := optimalPotential_ae_eq_of_gt hp hm hgt hsol
    obtain ⟨u', -, hu', hae'⟩ := optimalPotential_ae_eq_of_gt hp hm hgt hsol'
    have hu_cs : ODE.IsDirichletHalfWaveOn (lamStar - q₀) (criticalSign m q₀ lamStar)
        (2 * p.conjExponent - 1) 0 1 m u := by rwa [criticalSign_eq_one_of_gt hgt]
    have hu'_cs : ODE.IsDirichletHalfWaveOn (lamStar - q₀) (criticalSign m q₀ lamStar)
        (2 * p.conjExponent - 1) 0 1 m u' := by rwa [criticalSign_eq_one_of_gt hgt]
    have hsign := eqOn_or_eqOn_neg_of_isDirichletHalfWaveOn hp hm hgt.ne' hu'_cs hu_cs
    refine Lp.ext_iff.mpr ?_
    filter_upwards [hae', hae, ae_restrict_mem measurableSet_Icc] with x hx' hx hx_mem
    rw [hx', hx, abs_eq_of_eqOn_or_eqOn_neg hsign hx_mem]

/-- Necessary and sufficient reconstruction characterization off the prior eigenvalue (`1 < p < ∞`,
`1 ≤ m`, `lamStar ≠ q₀ + m² π²`): given any critical Dirichlet half-wave `u`, a potential
`qHat ∈ L^p([0, 1])` solves Problem `(IOSP)` if and only if
`qHat(x) = q₀ + criticalSign m q₀ lamStar * |u(x)|^{2p^* - 2}` almost everywhere on `[0, 1]`. -/
theorem isIOSPSolution_const_iff_of_isDirichletHalfWaveOn {p : ℝ} (hp : 1 < p) {m : ℕ}
    (hm : 1 ≤ m) {q₀ lamStar : ℝ} (hne : lamStar ≠ q₀ + ((m : ℝ) * Real.pi) ^ 2) {u : ℝ → ℝ}
    (hu : ODE.IsDirichletHalfWaveOn (lamStar - q₀) (criticalSign m q₀ lamStar)
      (2 * p.conjExponent - 1) 0 1 m u)
    (qHat : Lp ℝ (ENNReal.ofReal p) μ01) :
    IsIOSPSolution (ENNReal.ofReal p) m lamStar
        (constPotential (ENNReal.ofReal p) q₀) qHat ↔
      (qHat : ℝ → ℝ) =ᵐ[μ01]
        fun x ↦ q₀ + criticalSign m q₀ lamStar * |u x| ^ (2 * p.conjExponent - 2) := by
  obtain ⟨qStar, hStar, huniq⟩ := existsUnique_isIOSPSolution_const_ofReal hp hm q₀ lamStar
  have hStar_ae : (qStar : ℝ → ℝ) =ᵐ[μ01]
      fun x ↦ q₀ + criticalSign m q₀ lamStar * |u x| ^ (2 * p.conjExponent - 2) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨uStar, -, huStar, hae⟩ := optimalPotential_ae_eq_of_lt hp hm hlt hStar
      have hcs : criticalSign m q₀ lamStar = -1 := criticalSign_eq_neg_one_of_lt hlt
      have huStar_cs : ODE.IsDirichletHalfWaveOn (lamStar - q₀) (criticalSign m q₀ lamStar)
          (2 * p.conjExponent - 1) 0 1 m uStar := by rwa [hcs]
      have hsign := eqOn_or_eqOn_neg_of_isDirichletHalfWaveOn hp hm hne huStar_cs hu
      filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with x hx hx_mem
      rw [hx, hcs, abs_eq_of_eqOn_or_eqOn_neg hsign hx_mem]
      ring
    · obtain ⟨uStar, -, huStar, hae⟩ := optimalPotential_ae_eq_of_gt hp hm hgt hStar
      have hcs : criticalSign m q₀ lamStar = 1 := criticalSign_eq_one_of_gt hgt
      have huStar_cs : ODE.IsDirichletHalfWaveOn (lamStar - q₀) (criticalSign m q₀ lamStar)
          (2 * p.conjExponent - 1) 0 1 m uStar := by rwa [hcs]
      have hsign := eqOn_or_eqOn_neg_of_isDirichletHalfWaveOn hp hm hne huStar_cs hu
      filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with x hx hx_mem
      rw [hx, hcs, one_mul, abs_eq_of_eqOn_or_eqOn_neg hsign hx_mem]
  refine ⟨fun hsol ↦ ?_, fun hae ↦ ?_⟩
  · rw [huniq qHat hsol]
    exact hStar_ae
  · have hEq : qHat = qStar := Lp.ext_iff.mpr (hae.trans hStar_ae.symm)
    rwa [hEq]

/-- Unified global existence and uniqueness of the optimal potential `qHat ∈ L^p([0, 1])` solving
Problem `(IOSP)` for all `1 < p ≤ ∞`, `1 ≤ m`, and `q₀, lamStar ∈ ℝ`. -/
theorem existsUnique_isIOSPSolution_const {p : ℝ≥0∞} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    (q₀ lamStar : ℝ) :
    ∃! qHat : Lp ℝ p μ01, IsIOSPSolution p m lamStar (constPotential p q₀) qHat := by
  by_cases hp_top : p = ∞
  · subst hp_top
    refine ⟨constPotential ∞ (lamStar - ((m : ℝ) * Real.pi) ^ 2),
      (isIOSPSolution_top_constPotential_iff q₀ lamStar hm _).mpr rfl,
      fun qHat hsol ↦ (isIOSPSolution_top_constPotential_iff q₀ lamStar hm qHat).mp hsol⟩
  · have hp_real : 1 < p.toReal := one_lt_toReal_of_one_lt hp hp_top
    rw [← ENNReal.ofReal_toReal hp_top]
    exact existsUnique_isIOSPSolution_const_ofReal hp_real hm q₀ lamStar

/-! ### 3. Reduced Error Function `\mathcal{Z}_m`, Dilation `\mathcal{R}_m`, and Mode Dilation -/

/-- Reduced `L^p` error function `\mathcal{Z}_m(x)` (`1 < p < ∞`) at zero prior potential,
incorporating the repaired threshold value at `x = 0`. -/
noncomputable def errorFuncLp (p : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  errorFormula p m 0 x

theorem errorFuncLp_def (p : ℝ) (m : ℕ) (x : ℝ) :
    errorFuncLp p m x = errorFormula p m 0 x := by rfl

/-- Translation invariance of `errorFormula`: for all `p, q₀, lamStar ∈ ℝ` and `m : ℕ`,
`errorFormula p m q₀ lamStar` depends only on the spectral shift `lamStar - q₀`. -/
theorem errorFormula_eq_errorFuncLp_sub (p : ℝ) (m : ℕ) (q₀ lamStar : ℝ) :
    errorFormula p m q₀ lamStar = errorFuncLp p m (lamStar - q₀) := by
  have hV1 : funcV1 p q₀ lamStar = funcV1 p 0 (lamStar - q₀) := by
    ext α; simp only [funcV1_apply, sub_zero]
  have hU1 : funcU1 p q₀ lamStar = funcU1 p 0 (lamStar - q₀) := by
    ext α; simp only [funcU1_apply, sub_zero]
  have hV2 : funcV2 p q₀ lamStar = funcV2 p 0 (lamStar - q₀) := by
    ext α; simp only [funcV2_apply, sub_zero]
  have hU2 : funcU2 p q₀ lamStar = funcU2 p 0 (lamStar - q₀) := by
    ext α; simp only [funcU2_apply, sub_zero]
  have hV3 : funcV3 p q₀ lamStar = funcV3 p 0 (lamStar - q₀) := by
    ext α; simp only [funcV3_apply, zero_sub, neg_sub]
  have hU3 : funcU3 p q₀ lamStar = funcU3 p 0 (lamStar - q₀) := by
    ext α; simp only [funcU3_apply, zero_sub, neg_sub]
  have hV1Inv : funcV1Inv p q₀ lamStar = funcV1Inv p 0 (lamStar - q₀) := by
    rw [funcV1Inv_def, funcV1Inv_def, hV1]
  have hV2Inv : funcV2Inv p q₀ lamStar = funcV2Inv p 0 (lamStar - q₀) := by
    rw [funcV2Inv_def, funcV2Inv_def, hV2, sub_zero]
  have hV3Inv : funcV3Inv p q₀ lamStar = funcV3Inv p 0 (lamStar - q₀) := by
    rw [funcV3Inv_def, funcV3Inv_def, hV3, zero_sub, neg_sub]
  have hc1 : (q₀ + ((m : ℝ) * Real.pi) ^ 2 < lamStar) ↔
      (((m : ℝ) * Real.pi) ^ 2 < lamStar - q₀) := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hc2 : (lamStar = q₀ + ((m : ℝ) * Real.pi) ^ 2) ↔
      (lamStar - q₀ = ((m : ℝ) * Real.pi) ^ 2) := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hc3 : (q₀ < lamStar) ↔ (0 < lamStar - q₀) := sub_pos.symm
  have hc4 : (lamStar = q₀) ↔ (lamStar - q₀ = 0) := sub_eq_zero.symm
  rw [errorFuncLp_def, errorFormula_def, errorFormula_def, hU1, hU2, hU3, hV1Inv, hV2Inv, hV3Inv]
  simp only [zero_add, sub_zero, zero_sub, neg_sub, hc1, hc2, hc3, hc4]

/-- Unified inverse spectral error function `\mathcal{Z}_m(x)` across all `1 < p ≤ ∞`, agreeing
with `|x - m² π²|` for `p = ∞` and `errorFormula p.toReal m 0 x` for finite `p`. -/
noncomputable def errorFunc (p : ℝ≥0∞) (m : ℕ) (x : ℝ) : ℝ :=
  if p = ∞ then |x - ((m : ℝ) * Real.pi) ^ 2| else errorFormula p.toReal m 0 x

theorem errorFunc_def (p : ℝ≥0∞) (m : ℕ) (x : ℝ) :
    errorFunc p m x =
      if p = ∞ then |x - ((m : ℝ) * Real.pi) ^ 2| else errorFormula p.toReal m 0 x := by rfl

@[simp]
theorem errorFunc_top (m : ℕ) (x : ℝ) :
    errorFunc ∞ m x = |x - ((m : ℝ) * Real.pi) ^ 2| := by
  simp [errorFunc_def]

@[simp]
theorem errorFunc_ofReal {p : ℝ} (hp : 0 ≤ p) (m : ℕ) (x : ℝ) :
    errorFunc (ENNReal.ofReal p) m x = errorFuncLp p m x := by
  rw [errorFunc_def, ite_eq_right_iff.mpr fun h ↦ absurd h ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp, errorFuncLp_def]

/-- Global continuity of `x ↦ errorFunc p m x` on `ℝ` for all `1 < p ≤ ∞` and `1 ≤ m`. -/
theorem continuous_errorFunc {p : ℝ≥0∞} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) :
    Continuous (errorFunc p m) := by
  by_cases hp_top : p = ∞
  · subst hp_top
    have hfun : errorFunc ∞ m = fun x ↦ |x - ((m : ℝ) * Real.pi) ^ 2| := funext (errorFunc_top m)
    rw [hfun]
    exact (continuous_id.sub continuous_const).abs
  · have hp_real : 1 < p.toReal := one_lt_toReal_of_one_lt hp hp_top
    have hfun : errorFunc p m = errorFormula p.toReal m 0 := by
      ext x
      rw [errorFunc_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp_top]
    rw [hfun]
    exact continuous_errorFormula hp_real hm 0

/-- Mode-dilation homeomorphism `\mathcal{R}_m : ℝ ≃ₜ ℝ` given by `x ↦ x / m²` (`1 ≤ m`) with
inverse `y ↦ m² y`. -/
noncomputable def dilationHomeomorph (m : ℕ) (hm : 1 ≤ m) : ℝ ≃ₜ ℝ where
  toFun x := x / (m : ℝ) ^ 2
  invFun y := (m : ℝ) ^ 2 * y
  left_inv x := mul_div_cancel₀ x (pow_ne_zero 2 (Nat.cast_pos.mpr hm).ne')
  right_inv y := mul_div_cancel_left₀ y (pow_ne_zero 2 (Nat.cast_pos.mpr hm).ne')
  continuous_toFun := continuous_id.div_const _
  continuous_invFun := continuous_const.mul continuous_id

@[simp]
theorem dilationHomeomorph_apply (m : ℕ) (hm : 1 ≤ m) (x : ℝ) :
    dilationHomeomorph m hm x = x / (m : ℝ) ^ 2 := by rfl

@[simp]
theorem dilationHomeomorph_symm_apply (m : ℕ) (hm : 1 ≤ m) (y : ℝ) :
    (dilationHomeomorph m hm).symm y = (m : ℝ) ^ 2 * y := by rfl

private lemma errorFuncLp_eq_unified_of_pos {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    {x : ℝ} (hx : 0 < x) :
    errorFuncLp p m x =
      (2 * (m : ℝ) * x ^ (p - 1 / 2) *
        |ODE.halfWaveMomentInv p (Real.sqrt x / (2 * (m : ℝ)))| ^ p *
          ODE.halfWavePowerMoment (2 * p.conjExponent) p
            (ODE.halfWaveMomentInv p (Real.sqrt x / (2 * (m : ℝ))))) ^ (1 / p) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set y : ℝ := Real.sqrt x / (2 * (m : ℝ))
  have hy_pos : 0 < y := div_pos (Real.sqrt_pos.mpr hx) (by positivity)
  rw [errorFuncLp_def, errorFormula_def]
  simp only [zero_add, sub_zero]
  split_ifs with hgt_p heq_p
  · have hy_gt : Real.pi / 2 < y := by
      have hmul : (m : ℝ) * Real.pi < Real.sqrt x := by
        by_contra! hle
        have hsq : x ≤ ((m : ℝ) * Real.pi) ^ 2 := by
          nlinarith [Real.sq_sqrt hx.le, Real.sqrt_pos.mpr hx]
        linarith
      dsimp [y]
      field_simp [hm_pos.ne']
      linarith
    have hσ_neg : ODE.halfWaveMomentInv p y < 0 :=
      (ODE.halfWaveMomentInv_neg_iff hp hy_pos).mpr hy_gt
    have hα_pos : 0 ≤ funcV2Inv p 0 x y := (funcV2Inv_mem_Ioo hp hx hy_gt).1.le
    rw [funcU2_eq_halfWavePowerMoment hp hx hα_pos, funcV2Inv_eq_halfWaveMomentInv hp hx hy_gt]
    simp only [sub_zero]
    have hpow : ((x * (-ODE.halfWaveMomentInv p y)) ^ ((p - 1) / 2)) ^
          (2 * p.conjExponent - 2) / x = -ODE.halfWaveMomentInv p y := by
      rw [← Real.rpow_mul (mul_pos hx (neg_pos.mpr hσ_neg)).le,
        half_sub_one_mul_two_conj_sub_two_ud hp, Real.rpow_one, mul_div_cancel_left₀ _ hx.ne']
    have hneg_pow : -((x * (-ODE.halfWaveMomentInv p y)) ^ ((p - 1) / 2)) ^
          (2 * p.conjExponent - 2) / x = ODE.halfWaveMomentInv p y := by
      rw [neg_div, hpow, neg_neg]
    rw [hpow, hneg_pow, abs_of_neg hσ_neg]
    congr 1
    ring
  · have hy_eq : y = Real.pi / 2 := by
      dsimp [y]
      rw [heq_p, Real.sqrt_sq (mul_pos hm_pos Real.pi_pos).le]
      field_simp [hm_pos.ne']
    rw [hy_eq, ODE.halfWaveMomentInv_pi_div_two hp, abs_zero,
      Real.zero_rpow (zero_lt_one.trans hp).ne', mul_zero, zero_mul,
      Real.zero_rpow (one_div_ne_zero (zero_lt_one.trans hp).ne')]
  · have hy_lt : y < Real.pi / 2 := by
      have hlt_p : x < ((m : ℝ) * Real.pi) ^ 2 := lt_of_le_of_ne (not_lt.mp hgt_p) heq_p
      have hmul : Real.sqrt x < (m : ℝ) * Real.pi := by
        by_contra! hge
        have hsq : ((m : ℝ) * Real.pi) ^ 2 ≤ x := by
          nlinarith [Real.sq_sqrt hx.le, mul_pos hm_pos Real.pi_pos]
        linarith
      dsimp [y]
      field_simp [hm_pos.ne']
      linarith
    have hy_mem : y ∈ Ioo 0 (Real.pi / 2) := ⟨hy_pos, hy_lt⟩
    have hσ_pos : 0 < ODE.halfWaveMomentInv p y :=
      (ODE.halfWaveMomentInv_pos_iff hp hy_pos).mpr hy_lt
    have hα_pos : 0 ≤ funcV1Inv p 0 x y := (funcV1Inv_mem_Ioi hp hx hy_mem).le
    rw [funcU1_eq_halfWavePowerMoment hp hx hα_pos, funcV1Inv_eq_halfWaveMomentInv hp hx hy_mem]
    simp only [sub_zero]
    have hpow : ((x * ODE.halfWaveMomentInv p y) ^ ((p - 1) / 2)) ^
          (2 * p.conjExponent - 2) / x = ODE.halfWaveMomentInv p y := by
      rw [← Real.rpow_mul (mul_pos hx hσ_pos).le, half_sub_one_mul_two_conj_sub_two_ud hp,
        Real.rpow_one, mul_div_cancel_left₀ _ hx.ne']
    rw [hpow, abs_of_pos hσ_pos]
    congr 1
    ring

private lemma rpow_dilation_scale {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) {w C : ℝ}
    (hw : 0 < w) (hC : 0 ≤ C) :
    (2 * (1 : ℝ) * (w / (m : ℝ) ^ 2) ^ (p - 1 / 2) * C) ^ (1 / p) =
      (2 * (m : ℝ) * w ^ (p - 1 / 2) * C) ^ (1 / p) / (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm2_pos : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
  have hp_ne : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hm_pow : ((m : ℝ) ^ 2) ^ (p - 1 / 2) = (m : ℝ) ^ (2 * p - 1) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hm_pos.le, show 2 * (p - 1 / 2) = 2 * p - 1 by ring]
  have hm_mul : (m : ℝ) * (m : ℝ) ^ (2 * p - 1) = (m : ℝ) ^ (2 * p) := by
    calc (m : ℝ) * (m : ℝ) ^ (2 * p - 1)
        = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (2 * p - 1) := by rw [Real.rpow_one]
      _ = (m : ℝ) ^ (1 + (2 * p - 1)) := (Real.rpow_add hm_pos 1 (2 * p - 1)).symm
      _ = (m : ℝ) ^ (2 * p) := by ring_nf
  have hinner : 2 * (1 : ℝ) * (w / (m : ℝ) ^ 2) ^ (p - 1 / 2) * C =
      (2 * (m : ℝ) * w ^ (p - 1 / 2) * C) / (m : ℝ) ^ (2 * p) := by
    rw [Real.div_rpow hw.le hm2_pos.le, hm_pow, ← hm_mul]
    have hm1_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hm2p_ne : (m : ℝ) ^ (2 * p - 1) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
    field_simp [hm1_ne, hm2p_ne]
  have hnum_nonneg : 0 ≤ 2 * (m : ℝ) * w ^ (p - 1 / 2) * C :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hw.le _)) hC
  have hden_rpow : ((m : ℝ) ^ (2 * p)) ^ (1 / p) = (m : ℝ) ^ 2 := by
    rw [← Real.rpow_mul hm_pos.le, show 2 * p * (1 / p) = (2 : ℝ) by field_simp [hp_ne],
      Real.rpow_two]
  rw [hinner, Real.div_rpow hnum_nonneg (Real.rpow_nonneg hm_pos.le _), hden_rpow]

private lemma funcV3_and_funcU3_dilation {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) {x α : ℝ}
    (hx : x < 0) (hα : 0 ≤ α) :
    funcV3 p 0 (x / (m : ℝ) ^ 2) ((m : ℝ) ^ (-(p - 1)) * α) = funcV3 p 0 x α ∧
      funcU3 p 0 (x / (m : ℝ) ^ 2) ((m : ℝ) ^ (-(p - 1)) * α) = funcU3 p 0 x α := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm2_pos : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
  have hx_pos : 0 < -x := neg_pos.mpr hx
  have hpstar_ne : p.conjExponent ≠ 0 := (Real.HolderConjugate.conjExponent hp).symm.pos.ne'
  set s : ℝ := (m : ℝ) ^ (-(p - 1))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hm_pos _
  have hs_pow : s ^ (2 * p.conjExponent - 2) = ((m : ℝ) ^ 2)⁻¹ := by
    dsimp [s]
    have hexp : -(p - 1) * (2 * p.conjExponent - 2) = -2 := by
      calc -(p - 1) * (2 * p.conjExponent - 2)
          = -2 * (((p - 1) / 2) * (2 * p.conjExponent - 2)) := by ring
        _ = -2 * 1 := by rw [half_sub_one_mul_two_conj_sub_two_ud hp]
        _ = -2 := by ring
    rw [← Real.rpow_mul hm_pos.le, hexp, Real.rpow_neg hm_pos.le, Real.rpow_two]
  have hcoeff : (s * α) ^ (2 * p.conjExponent - 2) / (p.conjExponent * (0 - x / (m : ℝ) ^ 2)) =
      α ^ (2 * p.conjExponent - 2) / (p.conjExponent * (0 - x)) := by
    rw [Real.mul_rpow hs_pos.le hα, hs_pow, zero_sub, zero_sub, ← neg_div]
    field_simp [hm2_pos.ne', hpstar_ne, hx_pos.ne']
  have hpref : (s * α) ^ (2 * p.conjExponent) * (0 - x / (m : ℝ) ^ 2) ^ (-p) =
      α ^ (2 * p.conjExponent) * (0 - x) ^ (-p) := by
    have hs_2p : s ^ (2 * p.conjExponent) = ((m : ℝ) ^ (2 * p))⁻¹ := by
      dsimp [s]
      rw [← Real.rpow_mul hm_pos.le, neg_sub_one_mul_two_conj_ud hp, Real.rpow_neg hm_pos.le]
    have hx_div : (0 - x / (m : ℝ) ^ 2) ^ (-p) = (-x) ^ (-p) * (m : ℝ) ^ (2 * p) := by
      rw [zero_sub, ← neg_div, Real.div_rpow hx_pos.le hm2_pos.le, div_eq_mul_inv,
        ← Real.rpow_two (m : ℝ), ← Real.rpow_mul hm_pos.le, show 2 * -p = -(2 * p) by ring,
        Real.rpow_neg hm_pos.le, inv_inv]
    have hm2p_ne : (m : ℝ) ^ (2 * p) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
    rw [Real.mul_rpow hs_pos.le hα, hs_2p, hx_div, zero_sub]
    field_simp [hm2p_ne]
  refine ⟨?_, ?_⟩
  · rw [funcV3_apply, funcV3_apply, hcoeff]
  · rw [funcU3_apply, funcU3_apply, hcoeff, hpref]

/-- Finite-exponent mode-dilation identity (`1 < p < ∞`, `1 ≤ m`): `\mathcal{Z}_1(\mathcal{R}_m(x))
= \mathcal{R}_m(\mathcal{Z}_m(x))` for every `x ∈ ℝ`. -/
theorem errorFuncLp_comp_dilationHomeomorph {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    (x : ℝ) :
    errorFuncLp p 1 (dilationHomeomorph m hm x) =
      dilationHomeomorph m hm (errorFuncLp p m x) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm2_pos : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
  have hpstar_pos : 0 < p.conjExponent := (Real.HolderConjugate.conjExponent hp).symm.pos
  rw [dilationHomeomorph_apply, dilationHomeomorph_apply]
  rcases lt_trichotomy 0 x with hx_pos | rfl | hx_neg
  · have hx_div : 0 < x / (m : ℝ) ^ 2 := div_pos hx_pos hm2_pos
    rw [errorFuncLp_eq_unified_of_pos hp le_rfl hx_div, errorFuncLp_eq_unified_of_pos hp hm hx_pos]
    simp only [Nat.cast_one]
    have hy_eq : Real.sqrt (x / (m : ℝ) ^ 2) / (2 * (1 : ℝ)) = Real.sqrt x / (2 * (m : ℝ)) := by
      rw [Real.sqrt_div hx_pos.le, Real.sqrt_sq hm_pos.le]
      field_simp [hm_pos.ne']
    rw [hy_eq]
    set y : ℝ := Real.sqrt x / (2 * (m : ℝ))
    have hy_pos : 0 < y := div_pos (Real.sqrt_pos.mpr hx_pos) (by positivity)
    have hσ_gt : -1 < ODE.halfWaveMomentInv p y := ODE.halfWaveMomentInv_mem_Ioi hp hy_pos
    have hM_pos : 0 < ODE.halfWavePowerMoment (2 * p.conjExponent) p
        (ODE.halfWaveMomentInv p y) :=
      ODE.halfWavePowerMoment_pos hp hσ_gt (by positivity)
    have hC_nonneg : 0 ≤ |ODE.halfWaveMomentInv p y| ^ p *
        ODE.halfWavePowerMoment (2 * p.conjExponent) p (ODE.halfWaveMomentInv p y) :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hM_pos.le
    simpa [mul_assoc] using rpow_dilation_scale hp hm hx_pos hC_nonneg
  · have hpi1 : 0 < ((1 : ℝ) * Real.pi) ^ 2 := sq_pos_of_pos (by positivity)
    have hpim : 0 < ((m : ℝ) * Real.pi) ^ 2 := sq_pos_of_pos (mul_pos hm_pos Real.pi_pos)
    rw [zero_div, errorFuncLp_def, errorFuncLp_def, errorFormula_def, errorFormula_def]
    simp only [Nat.cast_one, zero_add]
    have hc1 : ¬ ((1 : ℝ) * Real.pi) ^ 2 < 0 := not_lt_of_ge hpi1.le
    have hc2 : (0 : ℝ) ≠ ((1 : ℝ) * Real.pi) ^ 2 := hpi1.ne
    have hc3 : ¬ ((m : ℝ) * Real.pi) ^ 2 < 0 := not_lt_of_ge hpim.le
    have hc4 : (0 : ℝ) ≠ ((m : ℝ) * Real.pi) ^ 2 := hpim.ne
    simp only [hc1, hc2, hc3, hc4, lt_irrefl, ↓reduceIte]
    field_simp [hm2_pos.ne']
  · have hx_div_neg : x / (m : ℝ) ^ 2 < 0 := div_neg_of_neg_of_pos hx_neg hm2_pos
    have hpi1 : 0 < ((1 : ℝ) * Real.pi) ^ 2 := sq_pos_of_pos (by positivity)
    have hpim : 0 < ((m : ℝ) * Real.pi) ^ 2 := sq_pos_of_pos (mul_pos hm_pos Real.pi_pos)
    rw [errorFuncLp_def, errorFuncLp_def, errorFormula_def, errorFormula_def]
    simp only [Nat.cast_one, zero_add, zero_sub]
    have hc1 : ¬ ((1 : ℝ) * Real.pi) ^ 2 < x / (m : ℝ) ^ 2 :=
      not_lt_of_ge (hx_div_neg.le.trans hpi1.le)
    have hc2 : x / (m : ℝ) ^ 2 ≠ ((1 : ℝ) * Real.pi) ^ 2 := (hx_div_neg.trans hpi1).ne
    have hc3 : ¬ 0 < x / (m : ℝ) ^ 2 := not_lt_of_ge hx_div_neg.le
    have hc4 : x / (m : ℝ) ^ 2 ≠ 0 := hx_div_neg.ne
    have hc5 : ¬ ((m : ℝ) * Real.pi) ^ 2 < x := not_lt_of_ge (hx_neg.le.trans hpim.le)
    have hc6 : x ≠ ((m : ℝ) * Real.pi) ^ 2 := (hx_neg.trans hpim).ne
    have hc7 : ¬ 0 < x := not_lt_of_ge hx_neg.le
    have hc8 : x ≠ 0 := hx_neg.ne
    simp only [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, ↓reduceIte]
    have hy_eq : Real.sqrt (-(x / (m : ℝ) ^ 2)) / (2 * (1 : ℝ)) =
        Real.sqrt (-x) / (2 * (m : ℝ)) := by
      rw [← neg_div, Real.sqrt_div (neg_pos.mpr hx_neg).le, Real.sqrt_sq hm_pos.le]
      field_simp [hm_pos.ne']
    set y : ℝ := Real.sqrt (-x) / (2 * (m : ℝ))
    have hy_pos : 0 < y := div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hx_neg)) (by positivity)
    set α : ℝ := funcV3Inv p 0 x y
    have hα_gt : (p.conjExponent * (0 - x)) ^ ((p - 1) / 2) < α :=
      funcV3Inv_mem_Ioi hp hx_neg hy_pos
    have hα_pos : 0 < α := lt_of_le_of_lt
      (Real.rpow_nonneg (mul_nonneg hpstar_pos.le (sub_pos.mpr hx_neg).le) _) hα_gt
    have hVU := funcV3_and_funcU3_dilation hp hm hx_neg hα_pos.le
    have hsα_gt : (p.conjExponent * (0 - x / (m : ℝ) ^ 2)) ^ ((p - 1) / 2) <
        (m : ℝ) ^ (-(p - 1)) * α := by
      have hthr : (p.conjExponent * (0 - x / (m : ℝ) ^ 2)) ^ ((p - 1) / 2) =
          (m : ℝ) ^ (-(p - 1)) * (p.conjExponent * (0 - x)) ^ ((p - 1) / 2) := by
        rw [zero_sub, zero_sub, ← neg_div, ← mul_div_assoc,
          Real.div_rpow (mul_nonneg hpstar_pos.le (neg_pos.mpr hx_neg).le) hm2_pos.le,
          div_eq_mul_inv, ← Real.rpow_two (m : ℝ), ← Real.rpow_mul hm_pos.le,
          ← Real.rpow_neg hm_pos.le, show -(2 * ((p - 1) / 2)) = -(p - 1) by ring, mul_comm]
      rw [hthr]
      exact mul_lt_mul_of_pos_left hα_gt (Real.rpow_pos_of_pos hm_pos _)
    have hV3Inv_eq : funcV3Inv p 0 (x / (m : ℝ) ^ 2) y = (m : ℝ) ^ (-(p - 1)) * α := by
      have hval : funcV3 p 0 (x / (m : ℝ) ^ 2) ((m : ℝ) ^ (-(p - 1)) * α) = y :=
        hVU.1.trans (funcV3_funcV3Inv hp hx_neg hy_pos)
      rw [← hval, funcV3Inv_funcV3 hp hx_div_neg hsα_gt]
    have hU3_nonneg : 0 ≤ funcU3 p 0 x α := by
      rw [funcU3_apply]
      refine mul_nonneg (mul_nonneg (Real.rpow_nonneg hα_pos.le _)
        (Real.rpow_nonneg (sub_pos.mpr hx_neg).le _))
        (intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
          div_nonneg (Real.rpow_nonneg ht.1 _) (Real.sqrt_nonneg _))
    rw [hy_eq, hV3Inv_eq, hVU.2, ← neg_div]
    exact rpow_dilation_scale hp hm (neg_pos.mpr hx_neg) hU3_nonneg

/-- Unified mode-dilation identity (`1 < p ≤ ∞`, `1 ≤ m`): `\mathcal{Z}_1 ∘ \mathcal{R}_m(x) =
\mathcal{R}_m ∘ \mathcal{Z}_m(x)` for all `x ∈ ℝ`. -/
theorem errorFunc_comp_dilationHomeomorph {p : ℝ≥0∞} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    (x : ℝ) :
    errorFunc p 1 (dilationHomeomorph m hm x) =
      dilationHomeomorph m hm (errorFunc p m x) := by
  by_cases hp_top : p = ∞
  · subst hp_top
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hm2_pos : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
    simp only [errorFunc_top, dilationHomeomorph_apply, Nat.cast_one, one_mul]
    have hsub : x / (m : ℝ) ^ 2 - Real.pi ^ 2 =
        (x - ((m : ℝ) * Real.pi) ^ 2) / (m : ℝ) ^ 2 := by
      field_simp [hm2_pos.ne']
    rw [hsub, abs_div, abs_of_pos hm2_pos]
  · have hp_real : 1 < p.toReal := one_lt_toReal_of_one_lt hp hp_top
    rw [← ENNReal.ofReal_toReal hp_top,
      errorFunc_ofReal (zero_lt_one.trans hp_real).le,
      errorFunc_ofReal (zero_lt_one.trans hp_real).le]
    exact errorFuncLp_comp_dilationHomeomorph hp_real hm x

/-- Unified quantitative error identity (`1 < p ≤ ∞`, `1 ≤ m`): every optimal potential `qHat`
solving Problem `(IOSP)` for constant prior `q₀` satisfies
`‖qHat - constPotential p q₀‖ = errorFunc p m (lamStar - q₀)`. -/
theorem norm_sub_eq_errorFunc_of_isIOSPSolution {p : ℝ≥0∞} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    {q₀ lamStar : ℝ} {qHat : Lp ℝ p μ01}
    (hsol : IsIOSPSolution p m lamStar (constPotential p q₀) qHat) :
    ‖qHat - constPotential p q₀‖ = errorFunc p m (lamStar - q₀) := by
  by_cases hp_top : p = ∞
  · subst hp_top
    rw [errorFunc_top]
    exact norm_sub_of_isIOSPSolution_top hm hsol
  · have hp_real : 1 < p.toReal := one_lt_toReal_of_one_lt hp hp_top
    revert qHat hsol
    rw [← ENNReal.ofReal_toReal hp_top]
    intro qHat hsol
    rw [errorFunc_ofReal (zero_lt_one.trans hp_real).le, ← errorFormula_eq_errorFuncLp_sub]
    exact norm_sub_eq_errorFormula_of_isIOSPSolution hp_real hm hsol

/-- Mode-dilation error reconstruction for Problem `(IOSP)` (`1 < p ≤ ∞`, `1 ≤ m`): for any optimal
potential `qHat` with constant prior `q₀` and target `m`-th eigenvalue `lamStar`, the optimal `L^p`
deviation `‖qHat - q₀‖` equals both `\mathcal{Z}_m(lamStar - q₀)` and
`\mathcal{R}_m^{-1}(\mathcal{Z}_1(\mathcal{R}_m(lamStar - q₀)))`. -/
theorem norm_sub_eq_dilation_of_isIOSPSolution {p : ℝ≥0∞} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    {q₀ lamStar : ℝ} {qHat : Lp ℝ p μ01}
    (hsol : IsIOSPSolution p m lamStar (constPotential p q₀) qHat) :
    ‖qHat - constPotential p q₀‖ = errorFunc p m (lamStar - q₀) ∧
      ‖qHat - constPotential p q₀‖ =
        (dilationHomeomorph m hm).symm
          (errorFunc p 1 (dilationHomeomorph m hm (lamStar - q₀))) := by
  have herr := norm_sub_eq_errorFunc_of_isIOSPSolution hp hm hsol
  refine ⟨herr, ?_⟩
  rw [herr, errorFunc_comp_dilationHomeomorph hp hm, Homeomorph.symm_apply_apply]

end Papers.arxiv_2603_19824

end
