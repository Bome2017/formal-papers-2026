module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Nadin, David Nahmani, Nicolas
   Vauchelet, "Optimal Dirac controls for time-periodic bistable ODEs, application to population
   replacement", arXiv:2601.08630, https://arxiv.org/abs/2601.08630. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08630.DiracConvergence
public import Papers.arxiv_2601_08630.PeriodicSolutions

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Separated-Variables Uniqueness, Asymptotic Minimization, and Two-Release Suboptimality

Formalizes the separated-variables regime `f(t, p) = m(t) * f̃(p)` from Section 1.4, Section 1.5,
Section 2.3, and Section 3.3 of `arXiv:2601.08630` under standard Lean axioms:

* Verification of `(H1')`–`(H4)` and `(H6)` (`hasBistableODEHyps_separated`,
  `hasBistableMean_separated`).
* Explicit counterexample `exists_separated_C1_not_jointC2` refuting the remark at
  `main_results.tex:324` that `m ∈ C¹` implies joint `C²` regularity `(H1)`.
* Uniqueness and non-attractivity of `p^T ≡ θ̄` (`proposition_separation_var_unicite`) and
  consequent identification of `maximalPeriodicSol` and `minimalPeriodicSol` with `θ̄`.
* Equivalence of minimizing `K(t) * G(p^T_M(t))` with minimizing `K` (`isMinOn_separated_iff`).
* Strict monotone decay `p(t₁) < p(t₀)` for any single-impulse solution with total mass below
  `C_min` when `m > 0` (`lemma_decreasing_prop`), and failure of any two-release strategy with
  `C₀ + C₁ = C_min` (`proposition_2releases`).

## Main declarations

* `Papers.arxiv_2601_08630.hasBistableODEHyps_separated`, `hasBistableMean_separated`.
* `Papers.arxiv_2601_08630.proposition_separation_var_unicite`,
  `maximalPeriodicSol_separated`, `minimalPeriodicSol_separated`.
* `Papers.arxiv_2601_08630.exists_separated_C1_not_jointC2`.
* `Papers.arxiv_2601_08630.lemma_decreasing_prop`, `proposition_2releases`.

## Source correspondence

* `main_results.tex`: Hypotheses `(H8)`–`(H11)`
  (`hyp_periodicite_bis`–`hyp_bistable_bis`), Proposition `separation_var_unicite`, remark at
  `main_results.tex:324`, Section 1.5, and Proposition `2releases`.
* `proofs_wo_control.tex`: Proof of `separation_var_unicite`.
* `proofs_ocp.tex`: Proof of `decreasing_prop` and `2releases`.

## Formalization Notes

* `main_results.tex:324` asserts that separated `f(t, p) = m(t) * f̃(p)` with `m ∈ C¹` satisfies
  `(H1)` (`HasJointC2Regularity`); `exists_separated_C1_not_jointC2` refutes this while
  `hasBistableODEHyps_separated` proves the sharp spatial `C²` regularity `(H1')`.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

namespace Papers.arxiv_2601_08630

/-! ### Standing hypotheses for separated variables `f(t, p) = m(t) * f̃(p)` -/

private lemma partialP_separated {m ftilde : ℝ → ℝ}
    (hf_cd : ContDiffOn ℝ 2 ftilde (Icc (0 : ℝ) 1)) {t p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    partialP (fun t' p' ↦ m t' * ftilde p') t p = m t * derivWithin ftilde (Icc (0 : ℝ) 1) p := by
  have hdw : HasDerivWithinAt ftilde (derivWithin ftilde (Icc (0 : ℝ) 1) p) (Icc (0 : ℝ) 1) p :=
    ((hf_cd.differentiableOn (by norm_num)) p hp).hasDerivWithinAt
  rw [partialP_def]
  exact (hdw.const_mul (m t)).derivWithin (uniqueDiffOn_Icc_zero_one p hp)

private lemma partialPP_separated {m ftilde : ℝ → ℝ}
    (hf_cd : ContDiffOn ℝ 2 ftilde (Icc (0 : ℝ) 1)) {t p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    partialPP (fun t' p' ↦ m t' * ftilde p') t p =
      m t * derivWithin (derivWithin ftilde (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) p := by
  have hd_cd : ContDiffOn ℝ 1 (derivWithin ftilde (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hf_cd.derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
  have hdw : HasDerivWithinAt (derivWithin ftilde (Icc (0 : ℝ) 1))
      (derivWithin (derivWithin ftilde (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) p) (Icc (0 : ℝ) 1) p :=
    ((hd_cd.differentiableOn (by norm_num)) p hp).hasDerivWithinAt
  have hmul := (hdw.const_mul (m t)).congr
    (fun q hq ↦ partialP_separated (m := m) hf_cd (t := t) hq)
    (partialP_separated (m := m) hf_cd (t := t) hp)
  rw [partialPP_def]
  exact hmul.derivWithin (uniqueDiffOn_Icc_zero_one p hp)

/-- Separated-variables nonlinearity `f(t, p) = m(t) * f̃(p)` under `C¹` `T`-periodic `m` with
`∫₀ᵀ m > 0` and `C²` `f̃` satisfies `(H1')` + `(H2)`–`(H4)` (Remark at `main_results.tex:324`). -/
theorem hasBistableODEHyps_separated {m ftilde : ℝ → ℝ} {T : ℝ}
    (hm_cd : ContDiffOn ℝ 1 m (Ici (0 : ℝ)))
    (hT : 0 < T) (hm_per : ∀ t ∈ Ici (0 : ℝ), m (t + T) = m t)
    (hm_int : 0 < ∫ t in (0 : ℝ)..T, m t)
    (hf_cd : ContDiffOn ℝ 2 ftilde (Icc (0 : ℝ) 1))
    (hf0 : ftilde 0 = 0) (hf1 : ftilde 1 = 0)
    (hf_d0 : derivWithin ftilde (Icc (0 : ℝ) 1) 0 < 0)
    (hf_d1 : derivWithin ftilde (Icc (0 : ℝ) 1) 1 < 0) :
    HasBistableODEHyps (fun t p ↦ m t * ftilde p) T := by
  have hm_cont : ContinuousOn m (Ici (0 : ℝ)) := hm_cd.continuousOn
  have hf_cont : ContinuousOn ftilde (Icc (0 : ℝ) 1) := hf_cd.continuousOn
  have hd_cd : ContDiffOn ℝ 1 (derivWithin ftilde (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hf_cd.derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
  have hd_cont : ContinuousOn (derivWithin ftilde (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hd_cd.continuousOn
  have hdd_cd : ContDiffOn ℝ 0
      (derivWithin (derivWithin ftilde (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hd_cd.derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
  have hdd_cont : ContinuousOn
      (derivWithin (derivWithin ftilde (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hdd_cd.continuousOn
  let S : Set (ℝ × ℝ) := Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1
  have hm_fst : ContinuousOn (fun q : ℝ × ℝ ↦ m q.1) S :=
    hm_cont.comp continuous_fst.continuousOn (fun _ hq ↦ hq.1)
  have hcont_f : ContinuousOn (Function.uncurry (fun t p ↦ m t * ftilde p)) S :=
    hm_fst.mul (hf_cont.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2))
  have hslice : ∀ t ∈ Ici (0 : ℝ), ContDiffOn ℝ 2 (fun p ↦ m t * ftilde p) (Icc (0 : ℝ) 1) :=
    fun t _ ↦ contDiffOn_const.mul hf_cd
  have hcont_P : ContinuousOn
      (fun q : ℝ × ℝ ↦ partialP (fun t p ↦ m t * ftilde p) q.1 q.2) S :=
    (hm_fst.mul (hd_cont.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2))).congr
      fun q hq ↦ partialP_separated hf_cd hq.2
  have hcont_PP : ContinuousOn
      (fun q : ℝ × ℝ ↦ partialPP (fun t p ↦ m t * ftilde p) q.1 q.2) S :=
    (hm_fst.mul (hdd_cont.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2))).congr
      fun q hq ↦ partialPP_separated hf_cd hq.2
  have hint_0 : (1 / T) * (∫ t in (0 : ℝ)..T, partialP (fun t' p' ↦ m t' * ftilde p') t 0) < 0 := by
    have heq : (fun t ↦ partialP (fun t' p' ↦ m t' * ftilde p') t 0) =
        fun t ↦ derivWithin ftilde (Icc (0 : ℝ) 1) 0 * m t := funext fun t ↦ by
      rw [partialP_separated hf_cd (left_mem_Icc.mpr zero_le_one), mul_comm]
    rw [heq, intervalIntegral.integral_const_mul]
    exact mul_neg_of_pos_of_neg (one_div_pos.mpr hT) (mul_neg_of_neg_of_pos hf_d0 hm_int)
  have hint_1 : (1 / T) * (∫ t in (0 : ℝ)..T, partialP (fun t' p' ↦ m t' * ftilde p') t 1) < 0 := by
    have heq : (fun t ↦ partialP (fun t' p' ↦ m t' * ftilde p') t 1) =
        fun t ↦ derivWithin ftilde (Icc (0 : ℝ) 1) 1 * m t := funext fun t ↦ by
      rw [partialP_separated hf_cd (right_mem_Icc.mpr zero_le_one), mul_comm]
    rw [heq, intervalIntegral.integral_const_mul]
    exact mul_neg_of_pos_of_neg (one_div_pos.mpr hT) (mul_neg_of_neg_of_pos hf_d1 hm_int)
  exact hasBistableODEHyps_iff.mpr ⟨hasSpatialC2Regularity_iff.mpr
    ⟨hcont_f, hslice, hcont_P, hcont_PP⟩,
    isTimePeriodic_iff.mpr ⟨hT, fun t ht p _ ↦ by rw [hm_per t ht]⟩,
    hasZeroBoundary_iff.mpr fun t _ ↦ ⟨by simp [hf0], by simp [hf1]⟩,
    hasNegBoundaryMeanDeriv_iff.mpr ⟨hint_0, hint_1⟩⟩

/-- Mean nonlinearity of separated `m(t) * f̃(p)` inherits `HasBistableMean` when `∫₀ᵀ m > 0`
and `f̃` satisfies `HasBistableMean` (Remark at `main_results.tex:324`). -/
theorem hasBistableMean_separated {m ftilde : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hm_int : 0 < ∫ t in (0 : ℝ)..T, m t)
    (hf_cd : ContDiffOn ℝ 2 ftilde (Icc (0 : ℝ) 1)) (hf_mean : HasBistableMean ftilde) :
    HasBistableMean (meanNonlinearity (fun t p ↦ m t * ftilde p) T) := by
  obtain ⟨θ, hθ, hf0, hfθ, hf1, hneg, hpos, hdθ⟩ := hasBistableMean_iff.mp hf_mean
  set c : ℝ := (1 / T) * ∫ t in (0 : ℝ)..T, m t
  have hc_pos : 0 < c := mul_pos (one_div_pos.mpr hT) hm_int
  have hmean_eq : ∀ p : ℝ, meanNonlinearity (fun t p' ↦ m t * ftilde p') T p = c * ftilde p :=
    fun p ↦ by
      rw [meanNonlinearity_def, intervalIntegral.integral_mul_const]
      simp only [c, mul_assoc]
  have hfn : meanNonlinearity (fun t p' ↦ m t * ftilde p') T = fun p ↦ c * ftilde p :=
    funext hmean_eq
  have hdw : HasDerivWithinAt ftilde (derivWithin ftilde (Icc (0 : ℝ) 1) θ) (Icc (0 : ℝ) 1) θ :=
    ((hf_cd.differentiableOn (by norm_num)) θ (Ioo_subset_Icc_self hθ)).hasDerivWithinAt
  have hd_eq : derivWithin (meanNonlinearity (fun t p' ↦ m t * ftilde p') T) (Icc (0 : ℝ) 1) θ =
      c * derivWithin ftilde (Icc (0 : ℝ) 1) θ := by
    rw [hfn]
    exact (hdw.const_mul c).derivWithin (uniqueDiffOn_Icc_zero_one θ (Ioo_subset_Icc_self hθ))
  refine hasBistableMean_iff.mpr ⟨θ, hθ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmean_eq 0, hf0, mul_zero]
  · rw [hmean_eq θ, hfθ, mul_zero]
  · rw [hmean_eq 1, hf1, mul_zero]
  · intro p hp; rw [hmean_eq p]; exact mul_neg_of_pos_of_neg hc_pos (hneg p hp)
  · intro p hp; rw [hmean_eq p]; exact mul_pos hc_pos (hpos p hp)
  · rw [hd_eq]; exact mul_pos hc_pos hdθ

/-! ### `Proposition separation_var_unicite` -/

private lemma integral_inv_sub_eq_zero_of_separated {m ftilde q : ℝ → ℝ} {c d t₁ t₂ : ℝ}
    (hm_cont : ContinuousOn m (Ici (0 : ℝ)))
    (hf_cont : ContinuousOn ftilde (Icc (0 : ℝ) 1))
    (hcd_sub : Icc c d ⊆ Icc (0 : ℝ) 1) (hcd_ne : ∀ u ∈ Icc c d, ftilde u ≠ 0)
    (ht : t₁ ≤ t₂) (ht₁_nn : 0 ≤ t₁)
    (hq_deriv : ∀ t ∈ Ici t₁, HasDerivWithinAt q (m t * ftilde (q t)) (Ici t₁) t)
    (hq_in : ∀ t ∈ Icc t₁ t₂, q t ∈ Ioo c d) :
    ∫ u in (q t₁)..(q t₂), (ftilde u)⁻¹ = ∫ t in t₁..t₂, m t := by
  let F : ℝ → ℝ := fun p ↦ ∫ u in (q t₁)..p, (ftilde u)⁻¹
  have hqt₁_in : q t₁ ∈ Ioo c d := hq_in t₁ (left_mem_Icc.mpr ht)
  have hinv_cont : ContinuousOn (fun u ↦ (ftilde u)⁻¹) (Icc c d) :=
    (hf_cont.mono hcd_sub).inv₀ hcd_ne
  have hF_deriv : ∀ p ∈ Ioo c d, HasDerivAt F (ftilde p)⁻¹ p := fun p hp ↦ by
    have hsub_u : uIcc (q t₁) p ⊆ Icc c d :=
      uIcc_subset_Icc (Ioo_subset_Icc_self hqt₁_in) (Ioo_subset_Icc_self hp)
    have hint : IntervalIntegrable (fun u ↦ (ftilde u)⁻¹) volume (q t₁) p :=
      (hinv_cont.mono hsub_u).intervalIntegrable
    have hc_at : ContinuousAt (fun u ↦ (ftilde u)⁻¹) p :=
      (hinv_cont.continuousWithinAt (Ioo_subset_Icc_self hp)).continuousAt
        (Icc_mem_nhds hp.1 hp.2)
    have hmeas : StronglyMeasurableAtFilter (fun u ↦ (ftilde u)⁻¹) (𝓝 p) volume := by
      have h1 := hinv_cont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc p
      rwa [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hp.1 hp.2)] at h1
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hc_at
  have hcomp_cont : ContinuousOn (F ∘ q) (Icc t₁ t₂) := fun t ht ↦
    (hF_deriv (q t) (hq_in t ht)).continuousAt.comp_continuousWithinAt
      ((hq_deriv t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
  have hcomp_deriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt (F ∘ q) (m t) t := fun t ht ↦ by
    have hq_at : HasDerivAt q (m t * ftilde (q t)) t :=
      (hq_deriv t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
    have hcomp := (hF_deriv (q t) (hq_in t (Ioo_subset_Icc_self ht))).comp t hq_at
    have hne : ftilde (q t) ≠ 0 :=
      hcd_ne (q t) (Ioo_subset_Icc_self (hq_in t (Ioo_subset_Icc_self ht)))
    exact hcomp.congr_deriv (by rw [mul_left_comm, inv_mul_cancel₀ hne, mul_one])
  have hm_int : IntervalIntegrable m volume t₁ t₂ :=
    (hm_cont.mono fun s (hs : s ∈ Icc t₁ t₂) ↦ ht₁_nn.trans hs.1).intervalIntegrable_of_Icc ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcomp_cont hcomp_deriv hm_int
  have hFa : F (q t₁) = 0 := intervalIntegral.integral_same
  rw [Function.comp_apply, Function.comp_apply, hFa, sub_zero] at hftc
  exact hftc.symm

/-- **Proposition `separation_var_unicite`** (`main_results.tex:301`, `proofs_wo_control.tex:89`):
for `f(t, p) = m(t) * f̃(p)` under `(H8)`–`(H11)`, the constant function `θ̄` is the unique
`T`-periodic solution strictly in `(0, 1)`, and it is not attractive. -/
theorem proposition_separation_var_unicite {m ftilde : ℝ → ℝ} {T θbar : ℝ}
    (hm_cd : ContDiffOn ℝ 1 m (Ici (0 : ℝ)))
    (hT : 0 < T) (hm_per : ∀ t ∈ Ici (0 : ℝ), m (t + T) = m t)
    (hm_int : 0 < ∫ t in (0 : ℝ)..T, m t)
    (hf_cd : ContDiffOn ℝ 2 ftilde (Icc (0 : ℝ) 1))
    (hf0 : ftilde 0 = 0) (hf1 : ftilde 1 = 0)
    (hf_d0 : derivWithin ftilde (Icc (0 : ℝ) 1) 0 < 0)
    (hf_d1 : derivWithin ftilde (Icc (0 : ℝ) 1) 1 < 0)
    (hθ : θbar ∈ Ioo (0 : ℝ) 1) (hfθ : ftilde θbar = 0)
    (hf_neg : ∀ p ∈ Ioo (0 : ℝ) θbar, ftilde p < 0)
    (hf_pos : ∀ p ∈ Ioo θbar 1, 0 < ftilde p)
    (hf_dθ : 0 < derivWithin ftilde (Icc (0 : ℝ) 1) θbar) :
    IsPeriodicOdefSol (fun t p ↦ m t * ftilde p) T (fun _ ↦ θbar) ∧
    ¬ IsAttractivePeriodicSol (fun t p ↦ m t * ftilde p) T (fun _ ↦ θbar) ∧
    ∀ q : ℝ → ℝ, IsPeriodicOdefSol (fun t p ↦ m t * ftilde p) T q →
      (∀ t ∈ Ici (0 : ℝ), q t ∈ Ioo (0 : ℝ) 1) → ∀ t ∈ Ici (0 : ℝ), q t = θbar := by
  have hf := hasBistableODEHyps_separated hm_cd hT hm_per hm_int hf_cd hf0 hf1 hf_d0 hf_d1
  have hθ_per : IsPeriodicOdefSol (fun t p ↦ m t * ftilde p) T (fun _ ↦ θbar) :=
    isPeriodicOdefSol_iff.mpr
      ⟨isOdefSol_iff.mpr ⟨fun _ _ ↦ Ioo_subset_Icc_self hθ, fun t _ ↦ by
        rw [hfθ, mul_zero]; exact hasDerivWithinAt_const t (Ici (0 : ℝ)) θbar⟩,
      fun _ _ ↦ rfl⟩
  have hlam : principalEigenvalue (fun t p ↦ m t * ftilde p) T (fun _ ↦ θbar) < 0 := by
    have heq : (fun t ↦ partialP (fun t' p' ↦ m t' * ftilde p') t θbar) =
        fun t ↦ derivWithin ftilde (Icc (0 : ℝ) 1) θbar * m t := funext fun t ↦ by
      rw [partialP_separated hf_cd (Ioo_subset_Icc_self hθ), mul_comm]
    rw [principalEigenvalue_def, heq, intervalIntegral.integral_const_mul]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (one_div_pos.mpr hT)) (mul_pos hf_dθ hm_int)
  refine ⟨hθ_per, not_isAttractivePeriodicSol_of_principalEigenvalue_neg hf hθ_per hlam,
    fun q hq hq_Ioo ↦ ?_⟩
  have hq_sol := (isPeriodicOdefSol_iff.mp hq).1
  have hq_per := (isPeriodicOdefSol_iff.mp hq).2
  have hθ_sol := (isPeriodicOdefSol_iff.mp hθ_per).1
  rcases lt_trichotomy (q 0) θbar with hlt | heq | hgt
  · exfalso
    have hq_lt : ∀ t ∈ Ici (0 : ℝ), q t < θbar :=
      isOdefSol_lt_of_lt hf le_rfl hq_sol hθ_sol hlt
    have hq_cont : ContinuousOn q (Icc (0 : ℝ) T) :=
      fun t ht ↦ ((isOdefSol_iff.mp hq_sol).2 t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
    obtain ⟨t_min, ht_min, hmin⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hq_cont
    obtain ⟨t_max, ht_max, hmax⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hq_cont
    set c : ℝ := q t_min / 2
    set d : ℝ := (q t_max + θbar) / 2
    have hc_def : c = q t_min / 2 := rfl
    have hd_def : d = (q t_max + θbar) / 2 := rfl
    have hq_min_pos : 0 < q t_min := (hq_Ioo t_min ht_min.1).1
    have hq_max_lt : q t_max < θbar := hq_lt t_max ht_max.1
    have hcd_sub : Icc c d ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc (by linarith [hc_def, hq_min_pos]) (by linarith [hd_def, hq_max_lt, hθ.2])
    have hcd_ne : ∀ u ∈ Icc c d, ftilde u ≠ 0 := fun u hu ↦
      (hf_neg u ⟨by linarith [hu.1, hc_def, hq_min_pos],
        by linarith [hu.2, hd_def, hq_max_lt]⟩).ne
    have hq_in : ∀ t ∈ Icc (0 : ℝ) T, q t ∈ Ioo c d := fun t ht ↦ by
      have hmt : q t_min ≤ q t := hmin ht
      have hMt : q t ≤ q t_max := hmax ht
      exact ⟨by linarith [hmt, hc_def, hq_min_pos], by linarith [hMt, hd_def, hq_max_lt]⟩
    have hqT : q T = q 0 := by simpa only [zero_add] using hq_per 0 le_rfl
    have h0 := integral_inv_sub_eq_zero_of_separated hm_cd.continuousOn hf_cd.continuousOn
      hcd_sub hcd_ne hT.le le_rfl (isOdefSol_iff.mp hq_sol).2 hq_in
    rw [hqT, intervalIntegral.integral_same] at h0
    linarith
  · intro t ht
    exact isOdefSolFrom_eq_odefFlow hf le_rfl (isOdefSolFrom_iff.mpr ⟨hq_sol, heq⟩) t ht |>.trans
      (isOdefSolFrom_eq_odefFlow hf le_rfl (isOdefSolFrom_iff.mpr ⟨hθ_sol, rfl⟩) t ht).symm
  · exfalso
    have hq_gt : ∀ t ∈ Ici (0 : ℝ), θbar < q t :=
      isOdefSol_lt_of_lt hf le_rfl hθ_sol hq_sol hgt
    have hq_cont : ContinuousOn q (Icc (0 : ℝ) T) :=
      fun t ht ↦ ((isOdefSol_iff.mp hq_sol).2 t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
    obtain ⟨t_min, ht_min, hmin⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hq_cont
    obtain ⟨t_max, ht_max, hmax⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hq_cont
    set c : ℝ := (θbar + q t_min) / 2
    set d : ℝ := (q t_max + 1) / 2
    have hc_def : c = (θbar + q t_min) / 2 := rfl
    have hd_def : d = (q t_max + 1) / 2 := rfl
    have hq_min_gt : θbar < q t_min := hq_gt t_min ht_min.1
    have hq_max_lt : q t_max < 1 := (hq_Ioo t_max ht_max.1).2
    have hcd_sub : Icc c d ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc (by linarith [hc_def, hq_min_gt, hθ.1]) (by linarith [hd_def, hq_max_lt])
    have hcd_ne : ∀ u ∈ Icc c d, ftilde u ≠ 0 := fun u hu ↦
      (hf_pos u ⟨by linarith [hu.1, hc_def, hq_min_gt],
        by linarith [hu.2, hd_def, hq_max_lt]⟩).ne'
    have hq_in : ∀ t ∈ Icc (0 : ℝ) T, q t ∈ Ioo c d := fun t ht ↦ by
      have hmt : q t_min ≤ q t := hmin ht
      have hMt : q t ≤ q t_max := hmax ht
      exact ⟨by linarith [hmt, hc_def, hq_min_gt], by linarith [hMt, hd_def, hq_max_lt]⟩
    have hqT : q T = q 0 := by simpa only [zero_add] using hq_per 0 le_rfl
    have h0 := integral_inv_sub_eq_zero_of_separated hm_cd.continuousOn hf_cd.continuousOn
      hcd_sub hcd_ne hT.le le_rfl (isOdefSol_iff.mp hq_sol).2 hq_in
    rw [hqT, intervalIntegral.integral_same] at h0
    linarith

/-- In the separated-variables regime, `maximalPeriodicSol` equals `θ̄` on `ℝ₊`. -/
theorem maximalPeriodicSol_separated {m ftilde : ℝ → ℝ} {T θbar : ℝ}
    (hm_cd : ContDiffOn ℝ 1 m (Ici (0 : ℝ)))
    (hT : 0 < T) (hm_per : ∀ t ∈ Ici (0 : ℝ), m (t + T) = m t)
    (hm_int : 0 < ∫ t in (0 : ℝ)..T, m t)
    (hf_cd : ContDiffOn ℝ 2 ftilde (Icc (0 : ℝ) 1))
    (hf0 : ftilde 0 = 0) (hf1 : ftilde 1 = 0)
    (hf_d0 : derivWithin ftilde (Icc (0 : ℝ) 1) 0 < 0)
    (hf_d1 : derivWithin ftilde (Icc (0 : ℝ) 1) 1 < 0)
    (hθ : θbar ∈ Ioo (0 : ℝ) 1) (hfθ : ftilde θbar = 0)
    (hf_neg : ∀ p ∈ Ioo (0 : ℝ) θbar, ftilde p < 0)
    (hf_pos : ∀ p ∈ Ioo θbar 1, 0 < ftilde p)
    (hf_dθ : 0 < derivWithin ftilde (Icc (0 : ℝ) 1) θbar) :
    ∀ t ∈ Ici (0 : ℝ), maximalPeriodicSol (fun t p ↦ m t * ftilde p) T t = θbar := by
  have hf := hasBistableODEHyps_separated hm_cd hT hm_per hm_int hf_cd hf0 hf1 hf_d0 hf_d1
  obtain ⟨hM_per, hM_Ioo, _⟩ := maximalPeriodicSol_spec hf
  exact (proposition_separation_var_unicite hm_cd hT hm_per hm_int hf_cd hf0 hf1 hf_d0 hf_d1
    hθ hfθ hf_neg hf_pos hf_dθ).2.2 _ hM_per hM_Ioo

/-- In the separated-variables regime, `minimalPeriodicSol` equals `θ̄` on `ℝ₊`. -/
theorem minimalPeriodicSol_separated {m ftilde : ℝ → ℝ} {T θbar : ℝ}
    (hm_cd : ContDiffOn ℝ 1 m (Ici (0 : ℝ)))
    (hT : 0 < T) (hm_per : ∀ t ∈ Ici (0 : ℝ), m (t + T) = m t)
    (hm_int : 0 < ∫ t in (0 : ℝ)..T, m t)
    (hf_cd : ContDiffOn ℝ 2 ftilde (Icc (0 : ℝ) 1))
    (hf0 : ftilde 0 = 0) (hf1 : ftilde 1 = 0)
    (hf_d0 : derivWithin ftilde (Icc (0 : ℝ) 1) 0 < 0)
    (hf_d1 : derivWithin ftilde (Icc (0 : ℝ) 1) 1 < 0)
    (hθ : θbar ∈ Ioo (0 : ℝ) 1) (hfθ : ftilde θbar = 0)
    (hf_neg : ∀ p ∈ Ioo (0 : ℝ) θbar, ftilde p < 0)
    (hf_pos : ∀ p ∈ Ioo θbar 1, 0 < ftilde p)
    (hf_dθ : 0 < derivWithin ftilde (Icc (0 : ℝ) 1) θbar) :
    ∀ t ∈ Ici (0 : ℝ), minimalPeriodicSol (fun t p ↦ m t * ftilde p) T t = θbar := by
  have hf := hasBistableODEHyps_separated hm_cd hT hm_per hm_int hf_cd hf0 hf1 hf_d0 hf_d1
  obtain ⟨hm_per_sol, hm_Ioo, _⟩ := minimalPeriodicSol_spec hf
  exact (proposition_separation_var_unicite hm_cd hT hm_per hm_int hf_cd hf0 hf1 hf_d0 hf_d1
    hθ hfθ hf_neg hf_pos hf_dθ).2.2 _ hm_per_sol hm_Ioo

/-! ### Erratum counterexample for Remark at `main_results.tex:324` -/

private lemma hasDerivAt_mul_abs (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y * |y|) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun y : ℝ ↦ y * |y|) =ᶠ[𝓝 x] (fun y : ℝ ↦ (-1 : ℝ) * y ^ 2) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [abs_of_neg hy]; ring
    refine (((hasDerivAt_pow 2 x).const_mul (-1 : ℝ)).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hx]; ring
  · rw [abs_zero, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, mul_zero, sub_zero, smul_eq_mul]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with y hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, zero_mul, sub_zero, abs_mul, abs_abs]
    have hyc : |y| < c := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hy
    exact mul_le_mul_of_nonneg_right hyc.le (abs_nonneg _)
  · have hev : (fun y : ℝ ↦ y * |y|) =ᶠ[𝓝 x] (fun y : ℝ ↦ y ^ 2) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [abs_of_pos hy]; ring
    refine ((hasDerivAt_pow 2 x).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hx]; ring

private lemma hasDerivAt_sin_pi (t : ℝ) :
    HasDerivAt (fun x ↦ Real.sin (Real.pi * x)) (Real.pi * Real.cos (Real.pi * t)) t :=
  ((Real.hasDerivAt_sin (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)).congr_deriv
    (by ring)

/-- Refutation of the remark at `main_results.tex:324`: there exist `2`-periodic `C¹` `m` with
`∫₀² m > 0` and bistable cubic `f̃` satisfying `(H8)`–`(H11)` whose product `m(t) * f̃(p)` fails
joint `C²` regularity `(H1)`. -/
theorem exists_separated_C1_not_jointC2 :
    ∃ (m ftilde : ℝ → ℝ) (T θbar : ℝ),
      ContDiffOn ℝ 1 m (Ici (0 : ℝ)) ∧ 0 < T ∧
      (∀ t ∈ Ici (0 : ℝ), m (t + T) = m t) ∧ 0 < ∫ t in (0 : ℝ)..T, m t ∧
      ContDiffOn ℝ 2 ftilde (Icc (0 : ℝ) 1) ∧ ftilde 0 = 0 ∧ ftilde 1 = 0 ∧
      derivWithin ftilde (Icc (0 : ℝ) 1) 0 < 0 ∧
      derivWithin ftilde (Icc (0 : ℝ) 1) 1 < 0 ∧
      θbar ∈ Ioo (0 : ℝ) 1 ∧ ftilde θbar = 0 ∧
      (∀ p ∈ Ioo (0 : ℝ) θbar, ftilde p < 0) ∧
      (∀ p ∈ Ioo θbar 1, 0 < ftilde p) ∧
      0 < derivWithin ftilde (Icc (0 : ℝ) 1) θbar ∧
      ¬ HasJointC2Regularity (fun t p ↦ m t * ftilde p) := by
  let m : ℝ → ℝ := fun t ↦ 2 + Real.sin (Real.pi * t) * |Real.sin (Real.pi * t)|
  let ftilde : ℝ → ℝ := fun p ↦ p * (1 - p) * (p - 1 / 2)
  have hm_cd : ContDiff ℝ 1 m := by
    have hg : ContDiff ℝ 1 (fun y : ℝ ↦ y * |y|) := by
      have hd : Differentiable ℝ (fun y : ℝ ↦ y * |y|) :=
        fun y ↦ (hasDerivAt_mul_abs y).differentiableAt
      have hdv : deriv (fun y : ℝ ↦ y * |y|) = fun y ↦ 2 * |y| :=
        funext fun y ↦ (hasDerivAt_mul_abs y).deriv
      exact (contDiff_succ_iff_deriv (n := (0 : ℕ∞ω))).mpr ⟨hd, by simp, by
        rw [hdv, contDiff_zero]; exact continuous_const.mul continuous_abs⟩
    have hsin : ContDiff ℝ 1 (fun t : ℝ ↦ Real.sin (Real.pi * t)) :=
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).of_le le_top
    exact contDiff_const.add (hg.comp hsin)
  have hm_per : ∀ t ∈ Ici (0 : ℝ), m (t + 2) = m t := fun t _ ↦ by
    simp only [m]
    have hs : Real.sin (Real.pi * (t + 2)) = Real.sin (Real.pi * t) := by
      rw [show Real.pi * (t + 2) = Real.pi * t + 2 * Real.pi by ring, Real.sin_add_two_pi]
    rw [hs]
  have hm_ge1 : ∀ t : ℝ, 1 ≤ m t := fun t ↦ by
    dsimp only [m]
    have hs := Real.abs_sin_le_one (Real.pi * t)
    nlinarith [abs_nonneg (Real.sin (Real.pi * t)), abs_le.mp hs]
  have hm_int : 0 < ∫ t in (0 : ℝ)..2, m t := by
    have h1 : (∫ _ in (0 : ℝ)..2, (1 : ℝ)) ≤ ∫ t in (0 : ℝ)..2, m t :=
      intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (hm_cd.continuous.intervalIntegrable 0 2) (fun t _ ↦ hm_ge1 t)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
    linarith
  have hf_cd : ContDiff ℝ 2 ftilde :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).mul (contDiff_id.sub contDiff_const)
  have hf_d0 : derivWithin ftilde (Icc (0 : ℝ) 1) 0 < 0 := by
    have hd : HasDerivAt ftilde (-1 / 2) 0 := by
      have h := ((hasDerivAt_id 0).mul ((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0))).mul
        ((hasDerivAt_id 0).sub_const (1 / 2 : ℝ))
      convert h using 1
      · funext p; simp [ftilde]
      · norm_num
    rw [(hd.hasDerivWithinAt (s := Icc 0 1)).derivWithin
      (uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.mpr zero_le_one))]
    norm_num
  have hf_d1 : derivWithin ftilde (Icc (0 : ℝ) 1) 1 < 0 := by
    have hd : HasDerivAt ftilde (-1 / 2) 1 := by
      have h := ((hasDerivAt_id 1).mul ((hasDerivAt_const 1 (1 : ℝ)).sub (hasDerivAt_id 1))).mul
        ((hasDerivAt_id 1).sub_const (1 / 2 : ℝ))
      convert h using 1
      · funext p; simp [ftilde]
      · norm_num
    rw [(hd.hasDerivWithinAt (s := Icc 0 1)).derivWithin
      (uniqueDiffOn_Icc_zero_one 1 (right_mem_Icc.mpr zero_le_one))]
    norm_num
  have hf_dθ : 0 < derivWithin ftilde (Icc (0 : ℝ) 1) (1 / 2) := by
    have hd : HasDerivAt ftilde (1 / 4) (1 / 2) := by
      have h := ((hasDerivAt_id (1 / 2 : ℝ)).mul
        ((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 / 2 : ℝ)))).mul
        ((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ))
      convert h using 1
      · funext p; simp [ftilde]
      · norm_num
    rw [(hd.hasDerivWithinAt (s := Icc 0 1)).derivWithin
      (uniqueDiffOn_Icc_zero_one (1 / 2) ⟨by norm_num, by norm_num⟩)]
    norm_num
  refine ⟨m, ftilde, 2, 1 / 2, hm_cd.contDiffOn, by norm_num, hm_per, hm_int, hf_cd.contDiffOn,
    by simp [ftilde], by simp [ftilde], hf_d0, hf_d1, ⟨by norm_num, by norm_num⟩,
    by simp [ftilde], ?_, ?_, hf_dθ, ?_⟩
  · intro p hp
    exact mul_neg_of_pos_of_neg (mul_pos hp.1 (by linarith [hp.2])) (by linarith [hp.2])
  · intro p hp
    exact mul_pos (mul_pos (by linarith [hp.1]) (sub_pos.mpr hp.2)) (by linarith [hp.1])
  · intro hJoint
    have hmap : ContDiffOn ℝ 2 (fun t : ℝ ↦ (t, (3 / 4 : ℝ))) (Ici (0 : ℝ)) :=
      contDiffOn_id.prodMk contDiffOn_const
    have hslice : ContDiffOn ℝ 2 (fun t ↦ m t * ftilde (3 / 4)) (Ici (0 : ℝ)) :=
      ((hasJointC2Regularity_iff.mp hJoint).comp hmap
        fun t ht ↦ ⟨ht, ⟨by norm_num, by norm_num⟩⟩).congr fun _ _ ↦ rfl
    have hf34 : ftilde (3 / 4) = 3 / 64 := by dsimp only [ftilde]; norm_num
    have hm_cd2 : ContDiffOn ℝ 2 m (Ici (0 : ℝ)) := by
      have heq : m = fun t ↦ (m t * ftilde (3 / 4)) / (3 / 64) := funext fun t ↦ by
        rw [hf34]; ring
      rw [heq]; exact hslice.div_const _
    have hm_at : ContDiffAt ℝ 2 m 1 := hm_cd2.contDiffAt (Ici_mem_nhds zero_lt_one)
    obtain ⟨f', ⟨u, hu, hf'⟩, hf'_cd⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hm_at
    have hderiv_eq : deriv m =ᶠ[𝓝 1] fun t ↦ f' t 1 := by
      filter_upwards [hu] with t ht
      exact (hf' t ht).hasDerivAt.deriv
    have hderiv_diff : DifferentiableAt ℝ (deriv m) 1 :=
      ((hf'_cd.clm_apply contDiffAt_const).differentiableAt (by norm_num)).congr_of_eventuallyEq
        hderiv_eq
    have hderiv_m : ∀ t : ℝ, deriv m t =
        2 * Real.pi * |Real.sin (Real.pi * t)| * Real.cos (Real.pi * t) := fun t ↦ by
      have h := ((hasDerivAt_mul_abs (Real.sin (Real.pi * t))).comp t
        (hasDerivAt_sin_pi t)).const_add 2
      have hm_eq : m = fun x ↦ 2 + ((fun y : ℝ ↦ y * |y|) ∘ fun x ↦ Real.sin (Real.pi * x)) x :=
        rfl
      rw [hm_eq, h.deriv]; ring
    have hL : HasDerivWithinAt (deriv m) (2 * Real.pi ^ 2) (Icc (1 / 2 : ℝ) 1) 1 := by
      have hEq : EqOn (deriv m)
          (fun t ↦ 2 * Real.pi * Real.sin (Real.pi * t) * Real.cos (Real.pi * t))
          (Icc (1 / 2 : ℝ) 1) := fun t ht ↦ by
        rw [hderiv_m t, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (by nlinarith [Real.pi_pos, ht.1]) (by nlinarith [Real.pi_pos, ht.2]))]
      have hd1 : HasDerivWithinAt
          (fun t ↦ 2 * Real.pi * Real.sin (Real.pi * t) * Real.cos (Real.pi * t))
          (2 * Real.pi ^ 2) (Icc (1 / 2 : ℝ) 1) 1 := by
        have hsin := hasDerivAt_sin_pi 1
        have hcos : HasDerivAt (fun x ↦ Real.cos (Real.pi * x))
            (-Real.pi * Real.sin (Real.pi * 1)) 1 :=
          ((Real.hasDerivAt_cos (Real.pi * 1)).comp 1
            ((hasDerivAt_id 1).const_mul Real.pi)).congr_deriv (by ring)
        have hpr := ((hsin.const_mul (2 * Real.pi)).mul hcos).hasDerivWithinAt
          (s := Icc (1 / 2) 1)
        refine hpr.congr_deriv ?_
        simp only [mul_one, Real.cos_pi, Real.sin_pi]
        ring
      exact hd1.congr hEq (hEq ⟨by norm_num, le_rfl⟩)
    have hR : HasDerivWithinAt (deriv m) (-(2 * Real.pi ^ 2)) (Icc (1 : ℝ) (3 / 2)) 1 := by
      have hEq : EqOn (deriv m)
          (fun t ↦ -2 * Real.pi * Real.sin (Real.pi * t) * Real.cos (Real.pi * t))
          (Icc (1 : ℝ) (3 / 2)) := fun t ht ↦ by
        rw [hderiv_m t, abs_of_nonpos]
        · ring
        · have hsub : Real.sin (Real.pi * t) = -Real.sin (Real.pi * t - Real.pi) := by
            rw [← Real.sin_add_pi (Real.pi * t - Real.pi)]; ring_nf
          rw [hsub, neg_nonpos]
          exact Real.sin_nonneg_of_nonneg_of_le_pi
            (by nlinarith [Real.pi_pos, ht.1]) (by nlinarith [Real.pi_pos, ht.2])
      have hd1 : HasDerivWithinAt
          (fun t ↦ -2 * Real.pi * Real.sin (Real.pi * t) * Real.cos (Real.pi * t))
          (-(2 * Real.pi ^ 2)) (Icc (1 : ℝ) (3 / 2)) 1 := by
        have hsin := hasDerivAt_sin_pi 1
        have hcos : HasDerivAt (fun x ↦ Real.cos (Real.pi * x))
            (-Real.pi * Real.sin (Real.pi * 1)) 1 :=
          ((Real.hasDerivAt_cos (Real.pi * 1)).comp 1
            ((hasDerivAt_id 1).const_mul Real.pi)).congr_deriv (by ring)
        have hpr := ((hsin.const_mul (-2 * Real.pi)).mul hcos).hasDerivWithinAt
          (s := Icc 1 (3 / 2))
        refine hpr.congr_deriv ?_
        simp only [mul_one, Real.cos_pi, Real.sin_pi]
        ring
      exact hd1.congr hEq (hEq ⟨le_rfl, by norm_num⟩)
    have hd_L := (uniqueDiffOn_Icc (by norm_num : (1 / 2 : ℝ) < 1) 1
      ⟨by norm_num, le_rfl⟩).eq_deriv _ hderiv_diff.hasDerivAt.hasDerivWithinAt hL
    have hd_R := (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 3 / 2) 1
      ⟨le_rfl, by norm_num⟩).eq_deriv _ hderiv_diff.hasDerivAt.hasDerivWithinAt hR
    nlinarith [sq_pos_of_pos Real.pi_pos]

/-! ### Optimal control under separated variables (`Section 1.5` & `Proposition 2releases`) -/

private lemma isMinOn_K_le_of_nonneg {K : ℝ → ℝ} {T t₀_star t : ℝ}
    (hK : HasCarryingCapacityHyp K T) (hmin : IsMinOn K (Icc (0 : ℝ) T) t₀_star) (ht : 0 ≤ t) :
    K t₀_star ≤ K t := by
  obtain ⟨hT, _, hper, _⟩ := hasCarryingCapacityHyp_iff.mp hK
  have hper_nat : ∀ n : ℕ, ∀ s ∈ Ici (0 : ℝ), K (s + (n : ℝ) * T) = K s := fun n ↦ by
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
        intro s hs
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
          hper _ (add_nonneg hs (mul_nonneg n.cast_nonneg hT.le)), ih s hs]
  let k : ℕ := Nat.floor (t / T)
  have hr0 : 0 ≤ t - (k : ℝ) * T := by
    linarith [(le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))]
  have hrT : t - (k : ℝ) * T < T := by
    linarith [(div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))]
  have heq := hper_nat k (t - (k : ℝ) * T) hr0
  rw [sub_add_cancel] at heq
  rw [heq]
  exact hmin ⟨hr0, hrT.le⟩

/-- Under separated variables, minimizing `K(t) * G(p^T_M(t))` on `[0, T]` at `t₀ ∈ [0, T]` is
equivalent to minimizing `K(t)` on `[0, T]` at `t₀`. -/
theorem isMinOn_separated_iff {m ftilde g K : ℝ → ℝ} {T θbar t₀ : ℝ}
    (hm_cd : ContDiffOn ℝ 1 m (Ici (0 : ℝ)))
    (hT : 0 < T) (hm_per : ∀ t ∈ Ici (0 : ℝ), m (t + T) = m t)
    (hm_int : 0 < ∫ t in (0 : ℝ)..T, m t)
    (hf_cd : ContDiffOn ℝ 2 ftilde (Icc (0 : ℝ) 1))
    (hf0 : ftilde 0 = 0) (hf1 : ftilde 1 = 0)
    (hf_d0 : derivWithin ftilde (Icc (0 : ℝ) 1) 0 < 0)
    (hf_d1 : derivWithin ftilde (Icc (0 : ℝ) 1) 1 < 0)
    (hθ : θbar ∈ Ioo (0 : ℝ) 1) (hfθ : ftilde θbar = 0)
    (hf_neg : ∀ p ∈ Ioo (0 : ℝ) θbar, ftilde p < 0)
    (hf_pos : ∀ p ∈ Ioo θbar 1, 0 < ftilde p)
    (hf_dθ : 0 < derivWithin ftilde (Icc (0 : ℝ) 1) θbar)
    (hg : HasControlWeightHyp g) (ht₀ : t₀ ∈ Icc (0 : ℝ) T) :
    IsMinOn
      (fun t ↦ K t * controlAntideriv g (maximalPeriodicSol (fun s p ↦ m s * ftilde p) T t))
      (Icc (0 : ℝ) T) t₀ ↔ IsMinOn K (Icc (0 : ℝ) T) t₀ := by
  have hM := maximalPeriodicSol_separated hm_cd hT hm_per hm_int hf_cd hf0 hf1 hf_d0 hf_d1
    hθ hfθ hf_neg hf_pos hf_dθ
  have hG_pos : 0 < controlAntideriv g θbar := hg.controlAntideriv_pos hθ
  have heq : ∀ t ∈ Icc (0 : ℝ) T,
      K t * controlAntideriv g (maximalPeriodicSol (fun s p ↦ m s * ftilde p) T t) =
        K t * controlAntideriv g θbar := fun t ht ↦ by rw [hM t ht.1]
  refine ⟨fun hmin t ht ↦ ?_, fun hmin t ht ↦ ?_⟩
  · have h : K t₀ * controlAntideriv g (maximalPeriodicSol (fun s p ↦ m s * ftilde p) T t₀) ≤
        K t * controlAntideriv g (maximalPeriodicSol (fun s p ↦ m s * ftilde p) T t) := hmin ht
    rw [heq t₀ ht₀, heq t ht] at h
    exact le_of_mul_le_mul_right h hG_pos
  · have h : K t₀ ≤ K t := hmin ht
    change K t₀ * controlAntideriv g (maximalPeriodicSol (fun s p ↦ m s * ftilde p) T t₀) ≤
      K t * controlAntideriv g (maximalPeriodicSol (fun s p ↦ m s * ftilde p) T t)
    rw [heq t₀ ht₀, heq t ht]
    exact mul_le_mul_of_nonneg_right h hG_pos.le

/-- **Lemma `decreasing_prop`** (`proofs_ocp.tex:316`): in the separated-variables regime with
`m > 0` on `(0, +∞)`, any solution `p` of `\eqref{Cauchy_IVP_0}` for a single release `0 < C₀ <
G(θ̄) * K(t₀^*)` at time `t₀ > 0` strictly decreases below `p(t₀)` for all `t₁ > t₀`. -/
theorem lemma_decreasing_prop {m ftilde g K : ℝ → ℝ} {T θbar t₀_star C₀ t₀ t₁ : ℝ}
    {p : ℝ → ℝ}
    (hm_cd : ContDiffOn ℝ 1 m (Ici (0 : ℝ)))
    (hT : 0 < T) (hm_per : ∀ t ∈ Ici (0 : ℝ), m (t + T) = m t)
    (hm_int : 0 < ∫ t in (0 : ℝ)..T, m t)
    (hm_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < m t)
    (hf_cd : ContDiffOn ℝ 2 ftilde (Icc (0 : ℝ) 1))
    (hf0 : ftilde 0 = 0) (hf1 : ftilde 1 = 0)
    (hf_d0 : derivWithin ftilde (Icc (0 : ℝ) 1) 0 < 0)
    (hf_d1 : derivWithin ftilde (Icc (0 : ℝ) 1) 1 < 0)
    (hθ : θbar ∈ Ioo (0 : ℝ) 1) (hfθ : ftilde θbar = 0)
    (hf_neg : ∀ p ∈ Ioo (0 : ℝ) θbar, ftilde p < 0)
    (hf_pos : ∀ p ∈ Ioo θbar 1, 0 < ftilde p)
    (hf_dθ : 0 < derivWithin ftilde (Icc (0 : ℝ) 1) θbar)
    (hg : HasControlWeightHyp g) (hK : HasCarryingCapacityHyp K T)
    (ht₀_star : t₀_star ∈ Icc (0 : ℝ) T) (hmin_K : IsMinOn K (Icc (0 : ℝ) T) t₀_star)
    (hC₀_pos : 0 < C₀) (hC₀_lt : C₀ < controlAntideriv g θbar * K t₀_star)
    (ht₀ : 0 < t₀) (hp : IsAsymptoticJumpSol (fun t q ↦ m t * ftilde q) g K 0 C₀ t₀ p)
    (ht₁ : t₀ < t₁) :
    p t₁ < p t₀ := by
  let f : ℝ → ℝ → ℝ := fun t q ↦ m t * ftilde q
  have hf := hasBistableODEHyps_separated hm_cd hT hm_per hm_int hf_cd hf0 hf1 hf_d0 hf_d1
  have hK_star_pos : 0 < K t₀_star := (hasCarryingCapacityHyp_iff.mp hK).2.2.2 t₀_star ht₀_star
  have hK_t₀_pos : 0 < K t₀ := hK.pos_of_nonneg ht₀.le
  have hK_star_le : K t₀_star ≤ K t₀ := isMinOn_K_le_of_nonneg hK hmin_K ht₀.le
  have hdiv_lt : C₀ / K t₀ < controlAntideriv g θbar := by
    have h1 : C₀ / K t₀ ≤ C₀ / K t₀_star := div_le_div_of_nonneg_left hC₀_pos.le hK_star_pos
      hK_star_le
    have h2 : C₀ / K t₀_star < controlAntideriv g θbar := (div_lt_iff₀ hK_star_pos).mpr hC₀_lt
    exact h1.trans_lt h2
  have hdiv_pos : 0 < C₀ / K t₀ := div_pos hC₀_pos hK_t₀_pos
  have hp_eq := isAsymptoticJumpSol_eq_asymptoticJumpSol hf hg hp
  have hp_t₀ : p t₀ = controlAntiderivInv g (C₀ / K t₀) := by
    rw [hp_eq t₀ ht₀.le, asymptoticJumpSol_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl t₀),
      odefFlow_zero hf le_rfl t₀ ht₀.le, controlAntideriv_zero, zero_add]
    have hmem : controlAntiderivInv g (C₀ / K t₀) ∈ Ico (0 : ℝ) 1 :=
      hg.controlAntiderivInv_mem hdiv_pos.le
    exact (isOdefSolFrom_iff.mp (odefFlow_spec hf ht₀.le (Ico_subset_Icc_self hmem))).2
  have hpt₀_pos : 0 < p t₀ := by
    have hinv0 : controlAntiderivInv g 0 = 0 := by
      simpa only [controlAntideriv_zero] using
        hg.controlAntiderivInv_controlAntideriv ⟨le_rfl, zero_lt_one⟩
    rw [hp_t₀, ← hinv0]
    exact hg.strictMonoOn_controlAntiderivInv le_rfl hdiv_pos.le hdiv_pos
  have hpt₀_lt : p t₀ < θbar := by
    have hinvθ : controlAntiderivInv g (controlAntideriv g θbar) = θbar :=
      hg.controlAntiderivInv_controlAntideriv (Ioo_subset_Ico_self hθ)
    rw [hp_t₀, ← hinvθ]
    exact hg.strictMonoOn_controlAntiderivInv hdiv_pos.le (hg.controlAntideriv_pos hθ).le hdiv_lt
  obtain ⟨_, hmem_p, _, _, hcont_p, _, hderiv_p, _, hderiv_t₀, _⟩ :=
    isAsymptoticJumpSol_iff.mp hp
  have hp_sol_t₀ : IsOdefSol f t₀ p :=
    isOdefSol_iff.mpr ⟨fun t ht ↦ Ico_subset_Icc_self (hmem_p t (ht₀.le.trans ht)), fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | hgt
      · exact hderiv_t₀
      · exact (hderiv_p t hgt).hasDerivWithinAt⟩
  have h0_sol : IsOdefSol f t₀ (fun _ ↦ (0 : ℝ)) :=
    isOdefSol_iff.mpr ⟨fun _ _ ↦ left_mem_Icc.mpr zero_le_one, fun t _ ↦ by
      have h0 : f t 0 = 0 := by simp [f, hf0]
      rw [h0]
      exact hasDerivWithinAt_const t (Ici t₀) (0 : ℝ)⟩
  have hθ_sol : IsOdefSol f t₀ (fun _ ↦ θbar) :=
    isOdefSol_iff.mpr ⟨fun _ _ ↦ Ioo_subset_Icc_self hθ, fun t _ ↦ by
      have h0 : f t θbar = 0 := by simp [f, hfθ]
      rw [h0]
      exact hasDerivWithinAt_const t (Ici t₀) θbar⟩
  have hp_pos_all : ∀ t ∈ Ici t₀, 0 < p t := isOdefSol_lt_of_lt hf ht₀.le h0_sol hp_sol_t₀ hpt₀_pos
  have hp_lt_all : ∀ t ∈ Ici t₀, p t < θbar := isOdefSol_lt_of_lt hf ht₀.le hp_sol_t₀ hθ_sol hpt₀_lt
  have hne_pt₀ : ∀ t₂ > t₀, p t₂ ≠ p t₀ := fun t₂ ht₂ heq ↦ by
    have hsub_t₀ : Icc t₀ t₂ ⊆ Ici t₀ := Icc_subset_Ici_self
    obtain ⟨t_min, ht_min, hmin_p⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht₂.le)
      (hcont_p.mono hsub_t₀)
    obtain ⟨t_max, ht_max, hmax_p⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht₂.le)
      (hcont_p.mono hsub_t₀)
    set c : ℝ := p t_min / 2
    set d : ℝ := (p t_max + θbar) / 2
    have hc_def : c = p t_min / 2 := rfl
    have hd_def : d = (p t_max + θbar) / 2 := rfl
    have hmin_pos : 0 < p t_min := hp_pos_all t_min ht_min.1
    have hmax_lt : p t_max < θbar := hp_lt_all t_max ht_max.1
    have hcd_sub : Icc c d ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc (by linarith [hc_def, hmin_pos]) (by linarith [hd_def, hmax_lt, hθ.2])
    have hcd_ne : ∀ u ∈ Icc c d, ftilde u ≠ 0 := fun u hu ↦
      (hf_neg u ⟨by linarith [hu.1, hc_def, hmin_pos],
        by linarith [hu.2, hd_def, hmax_lt]⟩).ne
    have hp_in : ∀ t ∈ Icc t₀ t₂, p t ∈ Ioo c d := fun t ht ↦ by
      have hmt : p t_min ≤ p t := hmin_p ht
      have hMt : p t ≤ p t_max := hmax_p ht
      exact ⟨by linarith [hmt, hc_def, hmin_pos], by linarith [hMt, hd_def, hmax_lt]⟩
    have hint_eq := integral_inv_sub_eq_zero_of_separated hm_cd.continuousOn hf_cd.continuousOn
      hcd_sub hcd_ne ht₂.le ht₀.le (isOdefSol_iff.mp hp_sol_t₀).2 hp_in
    rw [heq, intervalIntegral.integral_same] at hint_eq
    have hm_cont : ContinuousOn m (Icc t₀ t₂) :=
      hm_cd.continuousOn.mono (fun _ hs ↦ ht₀.le.trans hs.1)
    obtain ⟨t_m, ht_m, hm_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht₂.le) hm_cont
    have hm_min_pos : 0 < m t_m := hm_pos t_m (ht₀.trans_le ht_m.1)
    have hint_m : (∫ _ in t₀..t₂, m t_m) ≤ ∫ t in t₀..t₂, m t :=
      intervalIntegral.integral_mono_on ht₂.le intervalIntegrable_const
        (hm_cont.intervalIntegrable_of_Icc ht₂.le) fun t ht ↦ hm_min ht
    rw [intervalIntegral.integral_const, smul_eq_mul, ← hint_eq] at hint_m
    nlinarith [sub_pos.mpr ht₂]
  have hp_tend0 : Tendsto p atTop (𝓝 0) := by
    have hmin_eq := minimalPeriodicSol_separated hm_cd hT hm_per hm_int hf_cd hf0 hf1 hf_d0 hf_d1
      hθ hfθ hf_neg hf_pos hf_dθ t₀ ht₀.le
    exact tendsto_zero_of_lt_minimalPeriodicSol hf ht₀.le hp_sol_t₀ (by rwa [hmin_eq])
  by_contra hle
  push Not at hle
  have hlt : p t₀ < p t₁ := lt_of_le_of_ne hle (hne_pt₀ t₁ ht₁).symm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp_tend0 (p t₀ / 2) (by linarith)
  set t₂ : ℝ := max (t₁ + 1) N
  have ht₁_lt_t₂ : t₁ < t₂ := lt_of_lt_of_le (lt_add_one t₁) (le_max_left _ _)
  have ht₂_lt : p t₂ < p t₀ := by
    have h := hN t₂ (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      ((hp_pos_all t₂ (ht₁.le.trans ht₁_lt_t₂.le)).le)] at h
    linarith
  have hiv := intermediate_value_Icc' ht₁_lt_t₂.le
    (hcont_p.mono fun _ hs ↦ ht₁.le.trans hs.1) ⟨ht₂_lt.le, hlt.le⟩
  obtain ⟨t₁', ht₁'_mem, ht₁'_eq⟩ := hiv
  exact hne_pt₀ t₁' (ht₁.trans_le ht₁'_mem.1) ht₁'_eq

/-- **Proposition `2releases`** (`main_results.tex:361`, `proofs_ocp.tex:314`): in the
separated-variables regime with `m > 0` on `(0, +∞)`, any two-release asymptotic solution `p` of
`\eqref{Cauchy_IVP_2lachers}` at `0 < t₀ < t₁` with positive masses `C₀ + C₁ = G(θ̄) * K(t₀^*)`
converges to `0` as `t → +∞`. -/
theorem proposition_2releases {m ftilde g K : ℝ → ℝ} {T θbar t₀_star C₀ C₁ t₀ t₁ : ℝ}
    {p : ℝ → ℝ}
    (hm_cd : ContDiffOn ℝ 1 m (Ici (0 : ℝ)))
    (hT : 0 < T) (hm_per : ∀ t ∈ Ici (0 : ℝ), m (t + T) = m t)
    (hm_int : 0 < ∫ t in (0 : ℝ)..T, m t)
    (hm_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < m t)
    (hf_cd : ContDiffOn ℝ 2 ftilde (Icc (0 : ℝ) 1))
    (hf0 : ftilde 0 = 0) (hf1 : ftilde 1 = 0)
    (hf_d0 : derivWithin ftilde (Icc (0 : ℝ) 1) 0 < 0)
    (hf_d1 : derivWithin ftilde (Icc (0 : ℝ) 1) 1 < 0)
    (hθ : θbar ∈ Ioo (0 : ℝ) 1) (hfθ : ftilde θbar = 0)
    (hf_neg : ∀ p ∈ Ioo (0 : ℝ) θbar, ftilde p < 0)
    (hf_pos : ∀ p ∈ Ioo θbar 1, 0 < ftilde p)
    (hf_dθ : 0 < derivWithin ftilde (Icc (0 : ℝ) 1) θbar)
    (hg : HasControlWeightHyp g) (hK : HasCarryingCapacityHyp K T)
    (ht₀_star : t₀_star ∈ Icc (0 : ℝ) T) (hmin_K : IsMinOn K (Icc (0 : ℝ) T) t₀_star)
    (ht₀ : 0 < t₀) (ht₀₁ : t₀ < t₁)
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hsum : C₀ + C₁ = controlAntideriv g θbar * K t₀_star)
    (hp : IsTwoJumpSol (fun t q ↦ m t * ftilde q) g K C₀ C₁ t₀ t₁ p) :
    Tendsto p atTop (𝓝 0) := by
  let f : ℝ → ℝ → ℝ := fun t q ↦ m t * ftilde q
  have hf := hasBistableODEHyps_separated hm_cd hT hm_per hm_int hf_cd hf0 hf1 hf_d0 hf_d1
  let q : ℝ → ℝ := asymptoticJumpSol f g K 0 C₀ t₀
  have hq_spec : IsAsymptoticJumpSol f g K 0 C₀ t₀ q :=
    asymptoticJumpSol_spec hf hg hK ⟨le_rfl, zero_lt_one⟩ hC₀.le ht₀
  have hC₀_lt : C₀ < controlAntideriv g θbar * K t₀_star := by linarith
  have hdec := lemma_decreasing_prop hm_cd hT hm_per hm_int hm_pos hf_cd hf0 hf1 hf_d0 hf_d1
    hθ hfθ hf_neg hf_pos hf_dθ hg hK ht₀_star hmin_K hC₀ hC₀_lt ht₀ hq_spec ht₀₁
  have hp_eq := isTwoJumpSol_eq_twoJumpSol hf hg hp
  have hqt₀ : q t₀ = controlAntiderivInv g (C₀ / K t₀) := by
    dsimp only [q]
    rw [asymptoticJumpSol_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl t₀),
      odefFlow_zero hf le_rfl t₀ ht₀.le, controlAntideriv_zero, zero_add]
    have hmem := hg.controlAntiderivInv_mem (div_nonneg hC₀.le (hK.pos_of_nonneg ht₀.le).le)
    exact (isOdefSolFrom_iff.mp (odefFlow_spec hf ht₀.le (Ico_subset_Icc_self hmem))).2
  have hqt₁ : q t₁ = odefFlow f t₀ (controlAntiderivInv g (C₀ / K t₀)) t₁ := by
    dsimp only [q]
    rw [asymptoticJumpSol_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge ht₀₁.le),
      odefFlow_zero hf le_rfl t₀ ht₀.le, controlAntideriv_zero, zero_add]
  obtain ⟨_, _, hmem_p, _, _, _, _, _, _, hderiv₂, _, _, hderiv_t₁, _,
    ⟨pM₁, hpM₁_mem, htend₁, hjump₁⟩⟩ := isTwoJumpSol_iff.mp hp
  have hq_cont : ContinuousAt
      (odefFlow f t₀ (controlAntiderivInv g (C₀ / K t₀))) t₁ := by
    have hmem := hg.controlAntiderivInv_mem (div_nonneg hC₀.le (hK.pos_of_nonneg ht₀.le).le)
    obtain ⟨hsol, _⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf ht₀.le (Ico_subset_Icc_self hmem))
    have hcont : ContinuousOn (odefFlow f t₀ (controlAntiderivInv g (C₀ / K t₀))) (Ici t₀) :=
      fun s hs ↦ ((isOdefSol_iff.mp hsol).2 s hs).continuousWithinAt
    exact hcont.continuousAt (Ici_mem_nhds ht₀₁)
  have hp_left : Tendsto p (𝓝[<] t₁) (𝓝 (q t₁)) := by
    rw [hqt₁]
    refine (hq_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht₀₁] with s hs
    rw [hp_eq s (ht₀.le.trans hs.1.le), twoJumpSol_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hs.1.le),
      ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]
  have hpM₁_eq : pM₁ = q t₁ := tendsto_nhds_unique htend₁ hp_left
  have hqt₁_mem : q t₁ ∈ Ico (0 : ℝ) 1 := (isAsymptoticJumpSol_iff.mp hq_spec).2.1 t₁
    (ht₀.le.trans ht₀₁.le)
  have hqt₀_mem : q t₀ ∈ Ico (0 : ℝ) 1 := (isAsymptoticJumpSol_iff.mp hq_spec).2.1 t₀ ht₀.le
  have hGq_lt : controlAntideriv g (q t₁) < controlAntideriv g (q t₀) :=
    hg.strictMonoOn_controlAntideriv hqt₁_mem hqt₀_mem hdec
  have hGqt₀ : controlAntideriv g (q t₀) = C₀ / K t₀ := by
    rw [hqt₀]
    exact hg.controlAntideriv_controlAntiderivInv
      (div_nonneg hC₀.le (hK.pos_of_nonneg ht₀.le).le)
  have ht₁_pos : 0 < t₁ := ht₀.trans ht₀₁
  have hK_star_pos : 0 < K t₀_star := (hasCarryingCapacityHyp_iff.mp hK).2.2.2 t₀_star ht₀_star
  have hK₀_le : K t₀_star ≤ K t₀ := isMinOn_K_le_of_nonneg hK hmin_K ht₀.le
  have hK₁_le : K t₀_star ≤ K t₁ := isMinOn_K_le_of_nonneg hK hmin_K ht₁_pos.le
  have hGp_lt : controlAntideriv g (p t₁) < controlAntideriv g θbar := by
    have h1 : controlAntideriv g (p t₁) = controlAntideriv g (q t₁) + C₁ / K t₁ := by
      rw [← hpM₁_eq]; linarith
    have h2 : C₀ / K t₀ + C₁ / K t₁ ≤ (C₀ + C₁) / K t₀_star := by
      have hc₀ := div_le_div_of_nonneg_left hC₀.le hK_star_pos hK₀_le
      have hc₁ := div_le_div_of_nonneg_left hC₁.le hK_star_pos hK₁_le
      linarith [add_div C₀ C₁ (K t₀_star)]
    have h3 : (C₀ + C₁) / K t₀_star = controlAntideriv g θbar := by
      rw [hsum, mul_div_cancel_right₀ _ hK_star_pos.ne']
    linarith
  have hpt₁_lt : p t₁ < θbar := by
    by_contra hle
    push Not at hle
    have hG_le := hg.strictMonoOn_controlAntideriv.monotoneOn
      (Ioo_subset_Ico_self hθ) (hmem_p t₁ ht₁_pos.le) hle
    linarith
  have hp_sol_t₁ : IsOdefSol f t₁ p :=
    isOdefSol_iff.mpr ⟨fun t ht ↦ Ico_subset_Icc_self (hmem_p t (ht₁_pos.le.trans ht)),
      fun t ht ↦ by
        rcases eq_or_lt_of_le ht with rfl | hgt
        · exact hderiv_t₁
        · exact (hderiv₂ t hgt).hasDerivWithinAt⟩
  have hmin_eq := minimalPeriodicSol_separated hm_cd hT hm_per hm_int hf_cd hf0 hf1 hf_d0 hf_d1
    hθ hfθ hf_neg hf_pos hf_dθ t₁ ht₁_pos.le
  exact tendsto_zero_of_lt_minimalPeriodicSol hf ht₁_pos.le hp_sol_t₁ (by rwa [hmin_eq])

end Papers.arxiv_2601_08630
