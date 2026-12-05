module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idir Arab, Milto Hadjikyriakou, Paulo
   Eduardo Oliveira, "Stochastic Ordering of Dependent Systems under Transformation Models and
   Archimedean Copulas", arXiv:2604.26026, https://arxiv.org/abs/2604.26026. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26026.CopulaExamples
public import Papers.arxiv_2604_26026.KOutOfN
public import Papers.arxiv_2604_26026.Omo
public import Papers.arxiv_2604_26026.ParallelAndSeries
public import Papers.arxiv_2604_26026.PhrPrhr

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder

/-!
# Verified Source-Errata Counterexamples and Intended-Domain Non-Vacuity Witnesses

Explicit counterexamples on genuine probability measures (`ProbabilityTheory.expMeasure 1`,
`phrLaw`, `omoLaw`) and valid Archimedean copula generators verifying each of the seven
mathematical discrepancies noted in `arXiv:2604.26026`, together with concrete intended-domain
joint non-vacuity witnesses for the main stochastic dominance theorems:

1. **Series box-constrained simplex corollary (`general.tex:226-243`)**:
   `erratum_series_boxSimplex_counterexample` (`n = 2`, `[a, b] = [1, 3]`, `c = 4`,
   `expLaplaceGen`, `omoTransform 1`, `expMeasure 1`).
2. **Strict sign equality in `heterogeneous-sign` (`general.tex:470-482`)**:
   `erratum_heterogeneous_sign_counterexample` (`n = 3`, `k = 1`, `d = 4`,
   `claytonMultivariateGen (-1/3)`, `phrTransform`, `expMeasure 1`).
3. **Series PHR majorization direction (`phr.tex:70-84`, `prop:seriesPHR`)**:
   `erratum_seriesPHR_clayton_counterexample`, `erratum_seriesPHR_frank_counterexample`,
   `erratum_seriesPHR_gumbel_counterexample`, and `erratum_seriesPHR_amh_counterexample`.
4. **Gaussian-damped generator example (`omo.tex:129-135`)**:
   `erratum_exp_neg_quad_not_completelyMonotone` and `erratum_exp_neg_quad_not_convex_of_gt_half`.
5. **Gumbel–AMH super-additivity example (`omo.tex:150-188`)**:
   `erratum_gumbel_amh_not_superadditive`.
6. **Series coordinatewise oMO super-additivity direction (`omo.tex:206-208`)**:
   `erratum_omo_series_coordwise_counterexample`.
7. **Table 2 printed entries (`applications.tex:20,30,33`)**:
   `erratum_table2_indep_deriv_ne`, `erratum_table2_frank_deriv_ne`, and
   `erratum_table2_frank_genRatioK_ne`.
8. **Intended-domain joint non-vacuity witnesses**:
   `nonvacuous_parallel_phr_clayton_witness`, `nonvacuous_series_omo_clayton_witness`, and
   `nonvacuous_kOutOfN_phr_witness`.
-/

public section

namespace Papers.arxiv_2604_26026

open Filter Majorization MeasureTheory ProbabilityTheory Set TauCeti
open scoped NNReal Topology

/-! ### Private Algebraic and Measure Helpers -/

private lemma majorizedBy_two {x y : Fin 2 → ℝ} (hx01 : x 0 ≤ x 1) (hy01 : y 0 ≤ y 1)
    (h0 : y 0 ≤ x 0) (hsum : x 0 + x 1 = y 0 + y 1) : TauCeti.MajorizedBy x y := by
  have mono : ∀ {v : Fin 2 → ℝ}, v 0 ≤ v 1 → Monotone v := fun h i j hij ↦ by
    match i, j with
    | 0, 0 | 1, 1 => exact le_rfl
    | 0, 1 => exact h
    | 1, 0 => exact absurd hij (by decide)
  rw [majorizedBy_def, weaklySupermajorizedBy_iff_forall_fin,
    incSort_eq_self_of_monotone (mono hx01), incSort_eq_self_of_monotone (mono hy01)]
  refine ⟨fun k ↦ ?_, by simpa [Fin.sum_univ_two] using hsum⟩
  match k with
  | 0 => simpa [show Finset.Iic (0 : Fin 2) = {0} by decide] using h0
  | 1 =>
    simpa [show Finset.Iic (1 : Fin 2) = Finset.univ by decide, Fin.sum_univ_two] using hsum.ge

private lemma majorizedBy_three {x y : Fin 3 → ℝ} (hx01 : x 0 ≤ x 1) (hx12 : x 1 ≤ x 2)
    (hy01 : y 0 ≤ y 1) (hy12 : y 1 ≤ y 2) (h0 : y 0 ≤ x 0) (h1 : y 0 + y 1 ≤ x 0 + x 1)
    (hsum : x 0 + x 1 + x 2 = y 0 + y 1 + y 2) : TauCeti.MajorizedBy x y := by
  have mono : ∀ {v : Fin 3 → ℝ}, v 0 ≤ v 1 → v 1 ≤ v 2 → Monotone v := fun h01 h12 i j hij ↦ by
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => exact le_rfl
    | 0, 1 => exact h01
    | 1, 2 => exact h12
    | 0, 2 => exact h01.trans h12
    | 1, 0 | 2, 0 | 2, 1 => exact absurd hij (by decide)
  rw [majorizedBy_def, weaklySupermajorizedBy_iff_forall_fin,
    incSort_eq_self_of_monotone (mono hx01 hx12), incSort_eq_self_of_monotone (mono hy01 hy12)]
  refine ⟨fun k ↦ ?_, by simpa [Fin.sum_univ_three] using hsum⟩
  match k with
  | 0 => simpa [show Finset.Iic (0 : Fin 3) = {0} by decide] using h0
  | 1 => simpa [show Finset.Iic (1 : Fin 3) = {0, 1} by decide] using h1
  | 2 =>
    simpa [show Finset.Iic (2 : Fin 3) = Finset.univ by decide, Fin.sum_univ_three] using hsum.ge

private lemma majorizedBy_22_13 : TauCeti.MajorizedBy (![2, 2] : Fin 2 → ℝ) ![1, 3] :=
  majorizedBy_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma majorizedBy_234_126 : TauCeti.MajorizedBy (![2, 3, 4] : Fin 3 → ℝ) ![1, 2, 6] :=
  majorizedBy_three (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma pos_22 : ∀ i : Fin 2, 0 < (![2, 2] : Fin 2 → ℝ) i := fun i ↦ by
  fin_cases i <;> norm_num

private lemma pos_13 : ∀ i : Fin 2, 0 < (![1, 3] : Fin 2 → ℝ) i := fun i ↦ by
  fin_cases i <;> norm_num

private lemma pos_126 : ∀ i : Fin 3, 0 < (![1, 2, 6] : Fin 3 → ℝ) i := fun i ↦ by
  fin_cases i <;> norm_num

private lemma pos_234 : ∀ i : Fin 3, 0 < (![2, 3, 4] : Fin 3 → ℝ) i := fun i ↦ by
  fin_cases i <;> norm_num

private lemma not_stochDom_of_survival_lt {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (x : ℝ)
    (h : 1 - ProbabilityTheory.cdf ν x < 1 - ProbabilityTheory.cdf μ x) :
    ¬ ProbabilityTheory.IsStochasticallyDominated μ ν := fun hdom ↦ by
  linarith [(isStochasticallyDominated_iff_survival_le μ ν).mp hdom x]

private lemma exp_neg_neg_log_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.exp (-(-Real.log a + -Real.log b)) = a * b := by
  rw [show -(-Real.log a + -Real.log b) = Real.log a + Real.log b by ring,
    Real.exp_add, Real.exp_log ha, Real.exp_log hb]

private lemma cdf_expMeasure_one_log_two :
    ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) (Real.log 2) = 1 / 2 := by
  have hlog : (0 : ℝ) ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  simp only [cdf_expMeasure_one, hlog, ↓reduceIte, Real.exp_neg, Real.exp_log two_pos]; norm_num

private lemma one_sub_cdf_expMeasure_one_log_two :
    1 - ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) (Real.log 2) = 1 / 2 := by
  rw [cdf_expMeasure_one_log_two]; norm_num

private lemma one_sub_cdf_phrLaw_exp_log_two {m : ℕ} {β : ℝ} (hβ : 0 < β) (hm : β = (m : ℝ)) :
    1 - ProbabilityTheory.cdf (phrLaw β hβ (ProbabilityTheory.expMeasure 1)) (Real.log 2) =
      (1 / 2 : ℝ) ^ m := by
  rw [one_sub_cdf_phrLaw, phrSurvival_apply, one_sub_cdf_expMeasure_one_log_two, hm,
    Real.rpow_natCast]

private lemma cdf_phrLaw_exp_log_two_lt {β : ℝ} (hβ : 0 < β) :
    ProbabilityTheory.cdf (phrLaw β hβ (ProbabilityTheory.expMeasure 1)) (Real.log 2) < 1 := by
  have h := one_sub_cdf_phrLaw β hβ (ProbabilityTheory.expMeasure 1) (Real.log 2)
  rw [phrSurvival_apply, one_sub_cdf_expMeasure_one_log_two] at h
  linarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num) β]

private lemma not_stochDom_seriesPHR_of_archimedean_lt {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator 2 ψ)
    (hlt : ψ (archimedeanInv ψ (1 / 2) + archimedeanInv ψ (1 / 8)) <
      ψ (archimedeanInv ψ (1 / 4) + archimedeanInv ψ (1 / 4))) :
    ¬ ProbabilityTheory.IsStochasticallyDominated
        (seriesSystemLaw ψ hψ
          (fun i ↦ phrLaw ((![2, 2] : Fin 2 → ℝ) i) (pos_22 i) (ProbabilityTheory.expMeasure 1)))
        (seriesSystemLaw ψ hψ
          (fun i ↦ phrLaw ((![1, 3] : Fin 2 → ℝ) i) (pos_13 i)
            (ProbabilityTheory.expMeasure 1))) := by
  refine not_stochDom_of_survival_lt (Real.log 2) ?_
  rw [survival_seriesSystemLaw_of_lt_one _ _ _ (fun i ↦ cdf_phrLaw_exp_log_two_lt (pos_13 i)),
    survival_seriesSystemLaw_of_lt_one _ _ _ (fun i ↦ cdf_phrLaw_exp_log_two_lt (pos_22 i)),
    Fin.sum_univ_two, Fin.sum_univ_two,
    one_sub_cdf_phrLaw_exp_log_two (pos_22 0) (m := 2) (by norm_num),
    one_sub_cdf_phrLaw_exp_log_two (pos_22 1) (m := 2) (by norm_num),
    one_sub_cdf_phrLaw_exp_log_two (pos_13 0) (m := 1) (by norm_num),
    one_sub_cdf_phrLaw_exp_log_two (pos_13 1) (m := 3) (by norm_num)]
  norm_num only
  exact hlt

private lemma one_sub_cdf_phrLaw_exp_one {β : ℝ} (hβ : 0 < β) :
    1 - ProbabilityTheory.cdf (phrLaw β hβ (ProbabilityTheory.expMeasure 1)) 1 = Real.exp (-β) := by
  rw [one_sub_cdf_phrLaw, phrSurvival_apply, one_sub_cdf_expMeasure_one]
  simp only [zero_le_one, ↓reduceIte, ← Real.exp_mul]; congr 1; ring

private lemma one_sub_cdf_omoLaw_one_exp_log_two {β : ℝ} (hβ : 0 < β) :
    1 - ProbabilityTheory.cdf (omoLaw 1 β zero_lt_one hβ (ProbabilityTheory.expMeasure 1))
      (Real.log 2) = 1 / (β + 1) := by
  rw [one_sub_cdf_omoLaw, omoSurvival_apply, cdf_expMeasure_one_log_two]
  have hden : β + 1 ≠ 0 := by linarith
  simp only [Real.rpow_one]; field_simp [hden]; ring

private lemma cdf_omoLaw_one_exp_log_two_lt {β : ℝ} (hβ : 0 < β) :
    ProbabilityTheory.cdf (omoLaw 1 β zero_lt_one hβ (ProbabilityTheory.expMeasure 1))
      (Real.log 2) < 1 := by
  linarith [one_sub_cdf_omoLaw_one_exp_log_two hβ,
    div_pos (one_pos (α := ℝ)) (show 0 < β + 1 by linarith)]

private lemma frank_one_aux :
    Real.exp (-1) * (Real.exp (-1) - 1) < 0 ∧ 0 < Real.exp (-1) * (Real.exp (-1) - 1) + 1 := by
  have he_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr he_lt), ?_⟩
  have hsq : Real.exp (-1) * (Real.exp (-1) - 1) + 1 = (Real.exp (-1) - 1 / 2) ^ 2 + 3 / 4 := by
    ring
  nlinarith [sq_nonneg (Real.exp (-1) - 1 / 2)]

/-! ### 1. Erratum 1: Series Box-Constrained Simplex Corollary (`general.tex:226-243`) -/

section Erratum1

/-- **Counterexample to the series box-constrained simplex corollary (`general.tex:226-243`)**:
taking `n = 2`, `[a, b] = [1, 3]`, `c = 4`, the independence generator `ψ = expLaplaceGen`, the
`oMO` transformation `T = omoTransform 1`, and baseline `μ₀ = expMeasure 1`, every hypothesis of
the corollary holds — in particular `α^* = (1, 3)`, `ᾱ = (2, 2)`, and `V̄^*` is strictly decreasing
on `(0, ∞)` for every `x > 0` — yet `X_{1:2}(α^*) ≤_{st} X_{1:2}(ᾱ)` fails at `x = log 2`
(`1/8 > 1/9`). -/
theorem erratum_series_boxSimplex_counterexample :
    ∃ (hStar : ∀ i : Fin 2, 0 < Majorization.boxSimplexExtreme 2 1 3 4 i)
      (hBar : ∀ i : Fin 2, 0 < Majorization.boxSimplexCenter 2 4 i),
      Majorization.boxSimplexExtreme 2 1 3 4 = ![1, 3] ∧
      Majorization.boxSimplexCenter 2 4 = ![2, 2] ∧
      (∀ x : ℝ, 0 < x →
        StrictAntiOn (seriesVStar expLaplaceGen (omoTransform 1)
          (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1)) x) (Ioi 0)) ∧
      (∀ x : ℝ, (∀ u ∈ Ioi (0 : ℝ),
          1 - omoTransform 1 u (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1)) x = 0) ∨
        (∀ u ∈ Ioi (0 : ℝ),
          1 - omoTransform 1 u (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1)) x = 1) ∨
        ((∀ u ∈ Ioi (0 : ℝ),
          1 - omoTransform 1 u (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1)) x ∈
            Ioo (0 : ℝ) 1) ∧
          (∀ u ∈ Ioi (0 : ℝ), DifferentiableAt ℝ
            (fun w ↦ omoTransform 1 w
              (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1)) x) u) ∧
          AntitoneOn (seriesVStar expLaplaceGen (omoTransform 1)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1)) x) (Ioi 0))) ∧
      ¬ ProbabilityTheory.IsStochasticallyDominated
          (seriesSystemLaw expLaplaceGen (isArchimedeanGenerator_expLaplaceGen le_rfl)
            (fun i ↦ omoLaw 1 (Majorization.boxSimplexExtreme 2 1 3 4 i) zero_lt_one (hStar i)
              (ProbabilityTheory.expMeasure 1)))
          (seriesSystemLaw expLaplaceGen (isArchimedeanGenerator_expLaplaceGen le_rfl)
            (fun i ↦ omoLaw 1 (Majorization.boxSimplexCenter 2 4 i) zero_lt_one (hBar i)
              (ProbabilityTheory.expMeasure 1))) := by
  have hq : Majorization.boxSimplexUpperCount 2 1 3 4 = 1 := by
    rw [Majorization.boxSimplexUpperCount_def]; norm_num
  have hmid : Majorization.boxSimplexMidVal 2 1 3 4 = 1 := by
    rw [Majorization.boxSimplexMidVal_def, hq]; norm_num
  have hStar_eq : Majorization.boxSimplexExtreme 2 1 3 4 = ![1, 3] := by
    ext i; fin_cases i
    · simp [Majorization.boxSimplexExtreme_apply, hq, hmid]
    · simp [Majorization.boxSimplexExtreme_apply, hq]
  have hBar_eq : Majorization.boxSimplexCenter 2 4 = ![2, 2] := by
    ext i; fin_cases i <;> simp [Majorization.boxSimplexCenter_apply] <;> norm_num
  have hStar_pos : ∀ i : Fin 2, 0 < Majorization.boxSimplexExtreme 2 1 3 4 i := by
    rw [hStar_eq]; exact pos_13
  have hBar_pos : ∀ i : Fin 2, 0 < Majorization.boxSimplexCenter 2 4 i := by
    rw [hBar_eq]; exact pos_22
  set F : ℝ → ℝ := fun t ↦ ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) t
  have hF_Ioo : ∀ x : ℝ, 0 < x → F x ∈ Ioo (0 : ℝ) 1 := fun x hx ↦ by
    rw [show F x = 1 - Real.exp (-x) by simp [F, cdf_expMeasure_one, hx.le]]
    exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)),
      sub_lt_self 1 (Real.exp_pos _)⟩
  have hVStar_formula : ∀ {x β : ℝ}, 0 < x → 0 < β →
      seriesVStar expLaplaceGen (omoTransform 1) F x β = F x / (β * F x + (1 - F x)) := by
    intro x β hx hβ
    have hF := hF_Ioo x hx
    have hS_pos : 0 < omoSurvival 1 β F x := (omoSurvival_mem_Ioo hβ hF).1
    have hev : (fun t ↦ 1 - omoTransform 1 t F x) =ᶠ[𝓝 β] fun t ↦ omoSurvival 1 t F x :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hβ) fun t ht ↦
        one_sub_omoTransform ht ⟨hF.1.le, hF.2.le⟩
    rw [seriesVStar_apply, table2_indep_genRatioK, one_sub_omoTransform hβ ⟨hF.1.le, hF.2.le⟩,
      hev.deriv_eq, (hasDerivAt_omoSurvival hβ hF).deriv, Real.rpow_one]
    have h1F_ne : 1 - F x ≠ 0 := (sub_pos.mpr hF.2).ne'
    have hden_ne : β * F x + (1 - F x) ≠ 0 := by nlinarith [hF.1, sub_pos.mpr hF.2]
    have hS_eq : omoSurvival 1 β F x = (1 - F x) / (β * F x + (1 - F x)) := by
      simp [omoSurvival_apply]
    rw [hS_eq] at hS_pos ⊢; field_simp [hS_pos.ne', h1F_ne, hden_ne]
  have hstrict : ∀ x : ℝ, 0 < x →
      StrictAntiOn (seriesVStar expLaplaceGen (omoTransform 1) F x) (Ioi 0) := by
    intro x hx β₁ hβ₁ β₂ hβ₂ hlt
    rw [hVStar_formula hx (mem_Ioi.mp hβ₁), hVStar_formula hx (mem_Ioi.mp hβ₂)]
    have hF := hF_Ioo x hx
    exact div_lt_div_of_pos_left hF.1 (by nlinarith [mem_Ioi.mp hβ₁, hF.1, hF.2])
      (by nlinarith [hF.1])
  refine ⟨hStar_pos, hBar_pos, hStar_eq, hBar_eq, hstrict, fun x ↦ ?_, ?_⟩
  · by_cases hx : 0 < x
    · have hF := hF_Ioo x hx
      refine Or.inr (Or.inr ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, (hstrict x hx).antitoneOn⟩)
      · rw [one_sub_omoTransform (mem_Ioi.mp hu) ⟨hF.1.le, hF.2.le⟩]
        exact omoSurvival_mem_Ioo (mem_Ioi.mp hu) hF
      · exact (hasDerivAt_omoTransform_div (mem_Ioi.mp hu) hF).differentiableAt
    · refine Or.inr (Or.inl fun u _ ↦ ?_)
      have hFx0 : F x = 0 := by
        rcases eq_or_lt_of_le (not_lt.mp hx) with rfl | hneg
        · simp [F, cdf_expMeasure_one]
        · simp [F, cdf_expMeasure_one, hneg.not_ge]
      rw [omoTransform_zero zero_lt_one hFx0, sub_zero]
  · refine not_stochDom_of_survival_lt (Real.log 2) ?_
    rw [survival_seriesSystemLaw_of_lt_one _ _ _
          (fun i ↦ cdf_omoLaw_one_exp_log_two_lt (hStar_pos i)),
      survival_seriesSystemLaw_of_lt_one _ _ _
          (fun i ↦ cdf_omoLaw_one_exp_log_two_lt (hBar_pos i)),
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp_rw [one_sub_cdf_omoLaw_one_exp_log_two, hStar_eq, hBar_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num only
    rw [archimedeanInv_expLaplaceGen (by norm_num), archimedeanInv_expLaplaceGen (by norm_num),
      archimedeanInv_expLaplaceGen (by norm_num), expLaplaceGen_apply, expLaplaceGen_apply,
      exp_neg_neg_log_add (by norm_num) (by norm_num),
      exp_neg_neg_log_add (by norm_num) (by norm_num)]
    norm_num

end Erratum1

/-! ### 2. Erratum 2: Strict Sign Equality in `heterogeneous-sign` (`general.tex:470-482`) -/

section Erratum2

/-- **Counterexample to strict sign equality in Corollary `heterogeneous-sign`
(`general.tex:470-482`)**: for `n = 3`, `k = 1`, `d = 4` (`k + 3 ≤ d`), the `4`-monotone
multivariate Clayton generator `ψ = claytonMultivariateGen (-1/3)`, PHR transformation
`T = phrTransform`, `F = cdf (expMeasure 1)`, `α = (1, 1, 1)`, and `x = -log (26/27) > 0`, every
hypothesis of the corollary holds and `∂T/∂α(1, F)(x) > 0`, yet `∂F_{2:3}/∂α_0(x) = 0` because
`t_i = ψ⁻¹(1/27) = 2` places every subset sum of size `≥ 2` in the flat tail `(3, ∞)` of `ψ`. -/
theorem erratum_heterogeneous_sign_counterexample :
    let F : ℝ → ℝ := fun t ↦ ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) t
    let x : ℝ := -Real.log (26 / 27)
    let ψ : ℝ → ℝ := claytonMultivariateGen (-1 / 3)
    let α : Fin 3 → ℝ := fun _ ↦ 1
    0 < x ∧ IsArchimedeanGenerator 3 ψ ∧ IsDMonotoneOn 4 (Ioi 0) ψ ∧
    (∀ i : Fin 3, phrTransform (α i) F x ∈ Ioo (0 : ℝ) 1) ∧
    0 < deriv (fun a ↦ phrTransform a F x) (α 0) ∧
    Majorization.coordDeriv (kOutOfNArchimedeanCdf 3 1 ψ phrTransform F x) 0 α = 0 ∧
    Real.sign (Majorization.coordDeriv (kOutOfNArchimedeanCdf 3 1 ψ phrTransform F x) 0 α) ≠
      Real.sign (deriv (fun a ↦ phrTransform a F x) (α 0)) := by
  intro F x ψ α
  have hx : 0 < x := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  have hγ_neg : (-1 / 3 : ℝ) < 0 := by norm_num
  have hγ_ge4 : -(1 / ((4 : ℕ) - 1 : ℝ)) ≤ -1 / 3 := by norm_num
  have hψ_d : IsDMonotoneOn 4 (Ioi 0) ψ :=
    isDMonotoneOn_claytonMultivariateGen_of_neg (d := 4) (by omega) hγ_neg hγ_ge4
  have hψ_gen3 : IsArchimedeanGenerator 3 ψ :=
    (isArchimedeanGenerator_claytonMultivariateGen_of_neg (d := 4) (by omega) hγ_neg
      hγ_ge4).mono_order (by omega) (by omega)
  have hFx : F x = 1 / 27 := by
    simp only [F, x, cdf_expMeasure_one, hx.le, ↓reduceIte, neg_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 26 / 27)]; norm_num
  have hF_Ioo : F x ∈ Ioo (0 : ℝ) 1 := by rw [hFx]; norm_num
  have hT_val : ∀ i : Fin 3, phrTransform (α i) F x = 1 / 27 := fun _ ↦ by
    simp only [α, phrTransform_apply, hFx, Real.rpow_one]; norm_num
  have hT_Ioo : ∀ i : Fin 3, phrTransform (α i) F x ∈ Ioo (0 : ℝ) 1 := fun i ↦ by
    rw [hT_val i]; norm_num
  have hderiv_pos : 0 < deriv (fun a ↦ phrTransform a F x) (α 0) := by
    rw [(hasDerivAt_phrTransform hF_Ioo (α 0)).deriv]; simp only [α, hFx, Real.rpow_one]
    nlinarith [Real.log_neg (by norm_num : (0 : ℝ) < 1 - 1 / 27) (by norm_num)]
  have hinv_eq : archimedeanInv ψ (1 / 27) = 2 := by
    rw [archimedeanInv_claytonMultivariateGen (by norm_num) (by norm_num) (by norm_num)]
    have hcbrt : ((1 / 27 : ℝ)) ^ (-(-1 / 3 : ℝ)) = 1 / 3 := by
      rw [show (1 / 27 : ℝ) = (1 / 3 : ℝ) ^ (3 : ℕ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hcbrt]; norm_num
  have hcoord : Majorization.coordDeriv (kOutOfNArchimedeanCdf 3 1 ψ phrTransform F x) 0 α = 0 := by
    rw [coordDeriv_kOutOfNArchimedeanCdf hψ_gen3 (by omega) hψ_d 0 hT_Ioo
      (hasDerivAt_phrTransform hF_Ioo (α 0)).differentiableAt]
    have hsum0 : ∑ j ∈ Finset.Icc (3 - 1) 3,
        (-1 : ℝ) ^ (j - (3 - 1)) * (Nat.choose (j - 1) (3 - 1 - 1)) *
          ∑ I ∈ ((Finset.univ : Finset (Fin 3)).powersetCard j).filter ((0 : Fin 3) ∈ ·),
            deriv ψ (∑ i ∈ I, archimedeanInv ψ (phrTransform (α i) F x)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      rw [Finset.sum_eq_zero fun I hI ↦ deriv_claytonMultivariateGen_eq_zero_of_gt hγ_neg ?_,
        mul_zero]
      have hcard : I.card = j := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
      simp_rw [hT_val, hinv_eq, Finset.sum_const, nsmul_eq_mul, hcard]; linarith
    rw [hsum0, mul_zero]
  refine ⟨hx, hψ_gen3, hψ_d, hT_Ioo, hderiv_pos, hcoord, ?_⟩
  rw [hcoord, Real.sign_zero, Real.sign_of_pos hderiv_pos]; norm_num

end Erratum2

/-! ### 3. Erratum 3: Series PHR Majorization Direction (`phr.tex:70-84`, `prop:seriesPHR`) -/

section Erratum3

/-- **Counterexample to `prop:seriesPHR` part 1 (`phr.tex:70-84`, Clayton `γ₁ = 1 > 0`)**:
with `α = (2, 2) ≺ (1, 3) = β`, `ψ₁ = ψ₂ = claytonGen 1`, and `μ₀ = expMeasure 1`, all
hypotheses of `prop:seriesPHR` hold, yet `X_{1:2}(α) ≤_{st} Y_{1:2}(β)` fails at `x = log 2`
(`1/9 < 1/7`). -/
theorem erratum_seriesPHR_clayton_counterexample :
    ∃ (hα : ∀ i : Fin 2, 0 < (![2, 2] : Fin 2 → ℝ) i)
      (hβ : ∀ i : Fin 2, 0 < (![1, 3] : Fin 2 → ℝ) i),
      TauCeti.MajorizedBy (![2, 2] : Fin 2 → ℝ) ![1, 3] ∧
      IsSuperadditiveOnIci (archimedeanInv (claytonGen 1) ∘ claytonGen 1) ∧
      IsDMonotoneOn 3 (Ioi 0) (claytonGen 1) ∧
      ¬ ProbabilityTheory.IsStochasticallyDominated
          (seriesSystemLaw (claytonGen 1) (isArchimedeanGenerator_claytonGen le_rfl one_pos)
            (fun i ↦ phrLaw ((![2, 2] : Fin 2 → ℝ) i) (hα i) (ProbabilityTheory.expMeasure 1)))
          (seriesSystemLaw (claytonGen 1) (isArchimedeanGenerator_claytonGen le_rfl one_pos)
            (fun i ↦ phrLaw ((![1, 3] : Fin 2 → ℝ) i) (hβ i)
              (ProbabilityTheory.expMeasure 1))) := by
  refine ⟨pos_22, pos_13, majorizedBy_22_13, clayton_clayton_superadditive one_pos le_rfl,
    (isArchimedeanGenerator_claytonGen (d := 3) (by omega) one_pos).isDMonotoneOn,
    not_stochDom_seriesPHR_of_archimedean_lt _ ?_⟩
  rw [archimedeanInv_claytonGen one_pos (by norm_num),
    archimedeanInv_claytonGen one_pos (by norm_num),
    archimedeanInv_claytonGen one_pos (by norm_num), claytonGen_apply, claytonGen_apply]
  norm_num

/-- **Counterexample to `prop:seriesPHR` part 2 (`phr.tex:70-84`, Frank `γ₁ = 8 log 2 > 0`)**:
with `α = (2, 2) ≺ (1, 3) = β`, `ψ₁ = ψ₂ = frankGen (8 * log 2)`, and `μ₀ = expMeasure 1`, all
hypotheses of `prop:seriesPHR` hold, yet `X_{1:2}(α) ≤_{st} Y_{1:2}(β)` fails at `x = log 2`
(where `-(1/γ) log (45/85) < -(1/γ) log (37/85)`). -/
theorem erratum_seriesPHR_frank_counterexample :
    ∃ (hγ : 0 < 8 * Real.log 2)
      (hα : ∀ i : Fin 2, 0 < (![2, 2] : Fin 2 → ℝ) i)
      (hβ : ∀ i : Fin 2, 0 < (![1, 3] : Fin 2 → ℝ) i),
      TauCeti.MajorizedBy (![2, 2] : Fin 2 → ℝ) ![1, 3] ∧
      IsSuperadditiveOnIci (archimedeanInv (frankGen (8 * Real.log 2)) ∘
        frankGen (8 * Real.log 2)) ∧
      IsDMonotoneOn 3 (Ioi 0) (frankGen (8 * Real.log 2)) ∧
      ¬ ProbabilityTheory.IsStochasticallyDominated
          (seriesSystemLaw (frankGen (8 * Real.log 2))
            (isArchimedeanGenerator_frankGen le_rfl hγ)
            (fun i ↦ phrLaw ((![2, 2] : Fin 2 → ℝ) i) (hα i) (ProbabilityTheory.expMeasure 1)))
          (seriesSystemLaw (frankGen (8 * Real.log 2))
            (isArchimedeanGenerator_frankGen le_rfl hγ)
            (fun i ↦ phrLaw ((![1, 3] : Fin 2 → ℝ) i) (hβ i)
              (ProbabilityTheory.expMeasure 1))) := by
  have hγ : 0 < 8 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos one_lt_two)
  have hgen : IsArchimedeanGenerator 2 (frankGen (8 * Real.log 2)) :=
    isArchimedeanGenerator_frankGen le_rfl hγ
  refine ⟨hγ, pos_22, pos_13, majorizedBy_22_13, frank_frank_superadditive_of_pos hγ le_rfl,
    (isArchimedeanGenerator_frankGen (d := 3) (by omega) hγ).isDMonotoneOn,
    not_stochDom_seriesPHR_of_archimedean_lt _ ?_⟩
  have hexp_mul : ∀ (m : ℕ), Real.exp (-((m : ℝ) * Real.log 2)) = (1 / 2 : ℝ) ^ m := fun m ↦ by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div, inv_pow]
  have he8 : Real.exp (-(8 * Real.log 2)) = 1 / 256 := by
    rw [show -(8 * Real.log 2) = -((8 : ℕ) * Real.log 2) by push_cast; ring, hexp_mul]; norm_num
  have he4 : Real.exp (-(8 * Real.log 2) * (1 / 2)) = 1 / 16 := by
    rw [show -(8 * Real.log 2) * (1 / 2) = -((4 : ℕ) * Real.log 2) by push_cast; ring, hexp_mul]
    norm_num
  have he2 : Real.exp (-(8 * Real.log 2) * (1 / 4)) = 1 / 4 := by
    rw [show -(8 * Real.log 2) * (1 / 4) = -((2 : ℕ) * Real.log 2) by push_cast; ring, hexp_mul]
    norm_num
  have he1 : Real.exp (-(8 * Real.log 2) * (1 / 8)) = 1 / 2 := by
    rw [show -(8 * Real.log 2) * (1 / 8) = -((1 : ℕ) * Real.log 2) by push_cast; ring, hexp_mul]
    norm_num
  rw [archimedeanInv_frankGen hγ.ne' hgen (by norm_num),
    archimedeanInv_frankGen hγ.ne' hgen (by norm_num),
    archimedeanInv_frankGen hγ.ne' hgen (by norm_num), he8, he4, he2, he1]
  norm_num only
  rw [frankGen_apply, frankGen_apply, he8,
    exp_neg_neg_log_add (by norm_num) (by norm_num),
    exp_neg_neg_log_add (by norm_num) (by norm_num)]
  norm_num only
  exact mul_lt_mul_of_neg_left (Real.log_lt_log (by norm_num) (by norm_num))
    (neg_lt_zero.mpr (one_div_pos.mpr hγ))

/-- **Counterexample to `prop:seriesPHR` part 3 (`phr.tex:70-84`, Gumbel `γ₁ = 2 ≥ 1`)**:
with `α = (2, 2) ≺ (1, 3) = β`, `ψ₁ = ψ₂ = gumbelGen 2`, and `μ₀ = expMeasure 1`, all
hypotheses of `prop:seriesPHR` hold, yet `X_{1:2}(α) ≤_{st} Y_{1:2}(β)` fails at `x = 1`
(`exp(-√10) < exp(-√8)`). -/
theorem erratum_seriesPHR_gumbel_counterexample :
    ∃ (hα : ∀ i : Fin 2, 0 < (![2, 2] : Fin 2 → ℝ) i)
      (hβ : ∀ i : Fin 2, 0 < (![1, 3] : Fin 2 → ℝ) i),
      TauCeti.MajorizedBy (![2, 2] : Fin 2 → ℝ) ![1, 3] ∧
      IsSuperadditiveOnIci (archimedeanInv (gumbelGen 2) ∘ gumbelGen 2) ∧
      IsDMonotoneOn 3 (Ioi 0) (gumbelGen 2) ∧
      ¬ ProbabilityTheory.IsStochasticallyDominated
          (seriesSystemLaw (gumbelGen 2)
            (isArchimedeanGenerator_gumbelGen le_rfl one_le_two)
            (fun i ↦ phrLaw ((![2, 2] : Fin 2 → ℝ) i) (hα i) (ProbabilityTheory.expMeasure 1)))
          (seriesSystemLaw (gumbelGen 2)
            (isArchimedeanGenerator_gumbelGen le_rfl one_le_two)
            (fun i ↦ phrLaw ((![1, 3] : Fin 2 → ℝ) i) (hβ i)
              (ProbabilityTheory.expMeasure 1))) := by
  refine ⟨pos_22, pos_13, majorizedBy_22_13, gumbel_gumbel_superadditive one_le_two le_rfl,
    (isArchimedeanGenerator_gumbelGen (d := 3) (by omega) one_le_two).isDMonotoneOn,
    not_stochDom_of_survival_lt 1 ?_⟩
  have hlt1 : ∀ {β : ℝ} (hβ : 0 < β),
      ProbabilityTheory.cdf (phrLaw β hβ (ProbabilityTheory.expMeasure 1)) 1 < 1 := fun {β} hβ ↦ by
    linarith [one_sub_cdf_phrLaw_exp_one hβ, Real.exp_pos (-β)]
  have hexp_mem : ∀ {c : ℝ}, 0 < c → Real.exp (-c) ∈ Ioc (0 : ℝ) 1 := fun hc ↦
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc.le)⟩
  rw [survival_seriesSystemLaw_of_lt_one _ _ _ (fun i ↦ hlt1 (pos_13 i)),
    survival_seriesSystemLaw_of_lt_one _ _ _ (fun i ↦ hlt1 (pos_22 i)),
    Fin.sum_univ_two, Fin.sum_univ_two,
    one_sub_cdf_phrLaw_exp_one (pos_22 0), one_sub_cdf_phrLaw_exp_one (pos_22 1),
    one_sub_cdf_phrLaw_exp_one (pos_13 0), one_sub_cdf_phrLaw_exp_one (pos_13 1)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [archimedeanInv_gumbelGen one_le_two (hexp_mem (by norm_num)),
    archimedeanInv_gumbelGen one_le_two (hexp_mem (by norm_num)),
    archimedeanInv_gumbelGen one_le_two (hexp_mem (by norm_num)),
    Real.log_exp, Real.log_exp, Real.log_exp, neg_neg, neg_neg, neg_neg,
    gumbelGen_apply, gumbelGen_apply,
    show (1 : ℝ) ^ (2 : ℝ) + (3 : ℝ) ^ (2 : ℝ) = 10 by norm_num,
    show (2 : ℝ) ^ (2 : ℝ) + (2 : ℝ) ^ (2 : ℝ) = 8 by norm_num]
  exact Real.exp_lt_exp.mpr
    (neg_lt_neg (Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)))

/-- **Counterexample to `prop:seriesPHR` part 4 (`phr.tex:70-84`, AMH `γ₁ = 1/2 ∈ (0, 1)`)**:
with `α = (2, 2) ≺ (1, 3) = β`, `ψ₁ = ψ₂ = amhGen (1/2)`, and `μ₀ = expMeasure 1`, all
hypotheses of `prop:seriesPHR` hold, yet `X_{1:2}(α) ≤_{st} Y_{1:2}(β)` fails at `x = log 2`
(`2/25 < 2/23`). -/
theorem erratum_seriesPHR_amh_counterexample :
    ∃ (hα : ∀ i : Fin 2, 0 < (![2, 2] : Fin 2 → ℝ) i)
      (hβ : ∀ i : Fin 2, 0 < (![1, 3] : Fin 2 → ℝ) i),
      TauCeti.MajorizedBy (![2, 2] : Fin 2 → ℝ) ![1, 3] ∧
      IsSuperadditiveOnIci (archimedeanInv (amhGen (1 / 2)) ∘ amhGen (1 / 2)) ∧
      IsDMonotoneOn 3 (Ioi 0) (amhGen (1 / 2)) ∧
      ¬ ProbabilityTheory.IsStochasticallyDominated
          (seriesSystemLaw (amhGen (1 / 2))
            (isArchimedeanGenerator_amhGen le_rfl (half_pos one_pos).le (half_lt_self one_pos))
            (fun i ↦ phrLaw ((![2, 2] : Fin 2 → ℝ) i) (hα i) (ProbabilityTheory.expMeasure 1)))
          (seriesSystemLaw (amhGen (1 / 2))
            (isArchimedeanGenerator_amhGen le_rfl (half_pos one_pos).le (half_lt_self one_pos))
            (fun i ↦ phrLaw ((![1, 3] : Fin 2 → ℝ) i) (hβ i)
              (ProbabilityTheory.expMeasure 1))) := by
  have hgen : IsArchimedeanGenerator 2 (amhGen (1 / 2)) :=
    isArchimedeanGenerator_amhGen le_rfl (half_pos one_pos).le (half_lt_self one_pos)
  refine ⟨pos_22, pos_13, majorizedBy_22_13,
    amh_amh_superadditive (by norm_num) le_rfl (by norm_num),
    (isArchimedeanGenerator_amhGen (d := 3) (by omega) (by norm_num) (by norm_num)).isDMonotoneOn,
    not_stochDom_seriesPHR_of_archimedean_lt _ ?_⟩
  rw [archimedeanInv_amhGen (by norm_num) hgen (by norm_num),
    archimedeanInv_amhGen (by norm_num) hgen (by norm_num),
    archimedeanInv_amhGen (by norm_num) hgen (by norm_num)]
  norm_num only
  rw [amhGen_apply, amhGen_apply, Real.exp_add, Real.exp_add,
    Real.exp_log (by norm_num), Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  norm_num

end Erratum3

/-! ### 4. Erratum 4: Gaussian-Damped Generator Example (`omo.tex:129-135`) -/

section Erratum4

/-- **Refutation of complete monotonicity for `ψ₁(t) = exp(-t - c t^2)` (`omo.tex:129-135`)**:
for every `c > 0`, `f(t) = exp(-t - c t^2)` fails to be completely monotone on `(0, ∞)` (continuous
at `0`), since any representing Bernstein probability measure `μ` on `ℝ≥0` satisfies
`0 ≤ ∫ (e^{-p} - f 1)^2 ∂μ = f 2 - (f 1)^2`, contradicting `exp(-2 - 4c) < exp(-2 - 2c)`. -/
theorem erratum_exp_neg_quad_not_completelyMonotone (c : ℝ) (hc : 0 < c) :
    ¬ TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun t ↦ Real.exp (-t - c * t ^ 2)) := by
  intro hf
  set f : ℝ → ℝ := fun t ↦ Real.exp (-t - c * t ^ 2)
  set μ : Measure ℝ≥0 := TauCeti.bernsteinMeasure f
  have : IsProbabilityMeasure μ := TauCeti.isProbabilityMeasure_bernsteinMeasure hf (by simp [f])
  have hint1 : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(p : ℝ))) μ :=
    Integrable.of_bound
      ((Real.continuous_exp.comp (continuous_neg.comp NNReal.continuous_coe)).aestronglyMeasurable)
      1 (ae_of_all μ fun p ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr p.coe_nonneg))
  have hint2 : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(2 * (p : ℝ)))) μ :=
    Integrable.of_bound
      ((Real.continuous_exp.comp
        (continuous_neg.comp (continuous_const.mul NNReal.continuous_coe))).aestronglyMeasurable)
      1 (ae_of_all μ fun p ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg zero_le_two p.coe_nonneg)))
  have h1 : ∫ p : ℝ≥0, Real.exp (-(p : ℝ)) ∂μ = f 1 := by
    have h := TauCeti.laplaceTransform_bernsteinMeasure hf zero_le_one
    rw [TauCeti.laplaceTransform_apply] at h; simpa only [one_mul] using h
  have h2 : ∫ p : ℝ≥0, Real.exp (-(2 * (p : ℝ))) ∂μ = f 2 := by
    have h := TauCeti.laplaceTransform_bernsteinMeasure hf zero_le_two
    rwa [TauCeti.laplaceTransform_apply] at h
  have hvar : 0 ≤ ∫ p : ℝ≥0, (Real.exp (-(p : ℝ)) - f 1) ^ 2 ∂μ :=
    MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand : (fun p : ℝ≥0 ↦ (Real.exp (-(p : ℝ)) - f 1) ^ 2) =
      fun p : ℝ≥0 ↦ Real.exp (-(2 * (p : ℝ))) - 2 * f 1 * Real.exp (-(p : ℝ)) + (f 1) ^ 2 := by
    ext p
    have hsq : Real.exp (-(p : ℝ)) ^ 2 = Real.exp (-(2 * (p : ℝ))) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    linarith [hsq]
  have hint_sub : Integrable
      (fun p : ℝ≥0 ↦ Real.exp (-(2 * (p : ℝ))) - 2 * f 1 * Real.exp (-(p : ℝ))) μ :=
    hint2.sub (hint1.const_mul (2 * f 1))
  rw [hexpand, integral_add hint_sub (integrable_const _),
    integral_sub hint2 (hint1.const_mul (2 * f 1)),
    integral_const_mul, integral_const, h2, h1, probReal_univ, smul_eq_mul, one_mul] at hvar
  have hlt : f 2 < (f 1) ^ 2 := by
    simp only [f]; rw [sq (Real.exp _), ← Real.exp_add]; exact Real.exp_lt_exp.mpr (by nlinarith)
  linarith

/-- **Failure of convexity (and `2`-monotonicity) for `ψ₁(t) = exp(-t - c t^2)` when `c > 1/2`
(`omo.tex:129-135`)**: since `ψ₁''(0) = 1 - 2c < 0`, `ψ₁'` strictly decreases near `0+`, so `ψ₁`
is not convex on `(0, ∞)` and cannot generate even a bivariate Archimedean copula. -/
theorem erratum_exp_neg_quad_not_convex_of_gt_half (c : ℝ) (hc : 1 / 2 < c) :
    ¬ ConvexOn ℝ (Ioi 0) (fun t ↦ Real.exp (-t - c * t ^ 2)) := by
  intro hconv
  set f : ℝ → ℝ := fun t ↦ Real.exp (-t - c * t ^ 2)
  set g : ℝ → ℝ := fun t ↦ -(1 + 2 * c * t) * Real.exp (-t - c * t ^ 2)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (g t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
    have h2 : HasDerivAt (fun s : ℝ ↦ c * s ^ 2) (c * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul c
    have hpoly : HasDerivAt (fun s : ℝ ↦ -s - c * s ^ 2) (-(1 + 2 * c * t)) t := by
      have hsub := h1.sub h2
      rwa [show -1 - c * (2 * t) = -(1 + 2 * c * t) by ring] at hsub
    simpa [f, g, mul_comm] using hpoly.exp
  have hg_deriv0 : HasDerivAt g (1 - 2 * c) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(1 + 2 * c * s)) (-2 * c) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + 2 * c * s) (2 * c) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * c)).const_add 1
      have hneg := h1.neg
      rwa [show -(2 * c) = -2 * c by ring] at hneg
    have hmul := hlin.mul (show HasDerivAt f (-1) 0 by simpa [g] using hf_deriv 0)
    rwa [show -2 * c * f 0 + -(1 + 2 * c * 0) * -1 = 1 - 2 * c by simp [f]; ring] at hmul
  have hev_lt : ∀ᶠ t : ℝ in 𝓝[>] 0, g t < g 0 := by
    have h1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, t⁻¹ • (g (0 + t) - g 0) < 0 :=
      (hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv0).eventually
        (gt_mem_nhds (by linarith : 1 - 2 * c < 0))
    have hsub : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun t ht ↦ (mem_Ioi.mp ht).ne'
    filter_upwards [nhdsWithin_mono 0 hsub h1, self_mem_nhdsWithin] with t ht hpos
    simp only [smul_eq_mul, zero_add] at ht
    have hmul := mul_neg_of_pos_of_neg hpos ht
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul; linarith
  obtain ⟨t₂, hgt₂, ht₂_pos⟩ := (hev_lt.and self_mem_nhdsWithin).exists
  have hev_t₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, g t₂ < g t ∧ t < t₂ :=
    ((hg_deriv0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds hgt₂)).and (nhdsWithin_le_nhds (Iio_mem_nhds ht₂_pos))
  obtain ⟨t₁, ⟨ht₁_gt, ht₁_lt⟩, ht₁_pos⟩ := (hev_t₁.and self_mem_nhdsWithin).exists
  have hmono : MonotoneOn (deriv f) (Ioi 0) :=
    hconv.monotoneOn_deriv (fun t _ ↦ (hf_deriv t).differentiableAt)
  have hle : g t₁ ≤ g t₂ := by
    simpa only [(hf_deriv t₁).deriv, (hf_deriv t₂).deriv] using
      hmono (mem_Ioi.mpr ht₁_pos) (mem_Ioi.mpr ht₂_pos) ht₁_lt.le
  linarith

end Erratum4

/-! ### 5. Erratum 5: Gumbel–AMH Super-Additivity Example (`omo.tex:150-188`) -/

section Erratum5

/-- **Refutation of the Gumbel–AMH super-additivity example (`omo.tex:150-188`)**:
for every `α > 1` and `γ₂ ∈ (0, 1)`, the composition `archimedeanInv (amhGen γ₂) ∘ gumbelGen α`
is not super-additive on `[0, ∞)`. -/
theorem erratum_gumbel_amh_not_superadditive (α γ₂ : ℝ) (hα : 1 < α)
    (hγ₂ : γ₂ ∈ Ioo (0 : ℝ) 1) :
    ¬ IsSuperadditiveOnIci (archimedeanInv (amhGen γ₂) ∘ gumbelGen α) := by
  rw [gumbel_amh_superadditive_iff hα.le hγ₂]; exact hα.ne'

end Erratum5

/-! ### 6. Erratum 6: Series Coordinatewise oMO Proposition (`omo.tex:206-208`) -/

section Erratum6

/-- **Counterexample to the inverted super-additivity hypothesis in the coordinatewise series oMO
proposition (`omo.tex:206-208`)**: taking `n = 2`, `θ = 1`, `α = β = (1, 1)` (so `α_i ≤ β_i`),
`μ₀ = expMeasure 1`, `ψ₁ = expLaplaceGen`, and `ψ₂ = claytonGen 1`, the printed condition
`φ₂ ∘ ψ₁` super-additive holds, yet `Y_{1:2}(β) ≤_{st} X_{1:2}(α)` fails at `x = log 2`
(`1/4 < 1/3`). -/
theorem erratum_omo_series_coordwise_counterexample :
    ∃ (hα : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i),
      IsSuperadditiveOnIci (archimedeanInv (claytonGen 1) ∘ expLaplaceGen) ∧
      ¬ ProbabilityTheory.IsStochasticallyDominated
          (seriesSystemLaw (claytonGen 1) (isArchimedeanGenerator_claytonGen le_rfl one_pos)
            (fun i ↦ omoLaw 1 ((![1, 1] : Fin 2 → ℝ) i) zero_lt_one (hα i)
              (ProbabilityTheory.expMeasure 1)))
          (seriesSystemLaw expLaplaceGen (isArchimedeanGenerator_expLaplaceGen le_rfl)
            (fun i ↦ omoLaw 1 ((![1, 1] : Fin 2 → ℝ) i) zero_lt_one (hα i)
              (ProbabilityTheory.expMeasure 1))) := by
  have hα : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  refine ⟨hα, indep_clayton_superadditive one_pos, not_stochDom_of_survival_lt (Real.log 2) ?_⟩
  rw [survival_seriesSystemLaw_of_lt_one _ _ _ (fun i ↦ cdf_omoLaw_one_exp_log_two_lt (hα i)),
    survival_seriesSystemLaw_of_lt_one _ _ _ (fun i ↦ cdf_omoLaw_one_exp_log_two_lt (hα i)),
    Fin.sum_univ_two, Fin.sum_univ_two,
    one_sub_cdf_omoLaw_one_exp_log_two (hα 0), one_sub_cdf_omoLaw_one_exp_log_two (hα 1)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num only
  rw [archimedeanInv_expLaplaceGen (by norm_num), archimedeanInv_claytonGen one_pos (by norm_num),
    expLaplaceGen_apply, claytonGen_apply, exp_neg_neg_log_add (by norm_num) (by norm_num)]
  norm_num

end Erratum6

/-! ### 7. Erratum 7: Table 2 Printed Entries (`applications.tex:20,30,33`) -/

section Erratum7

/-- **Table 2, Independence derivative (`applications.tex:20`)**: `deriv expLaplaceGen 0 = -1 ≠ 1`,
refuting the missing minus sign in the printed entry `ψ'(t) = e^{-t}`. -/
theorem erratum_table2_indep_deriv_ne : deriv expLaplaceGen 0 ≠ Real.exp (-0) := by
  rw [table2_indep_deriv 0]; norm_num

/-- **Table 2, Frank derivative (`applications.tex:30`)**: at `γ = 1, t = 1`, `deriv (frankGen 1) 1`
is strictly negative whereas the printed expression with an extra leading minus sign is strictly
positive. -/
theorem erratum_table2_frank_deriv_ne :
    deriv (frankGen 1) 1 ≠
      -(1 / 1) * (Real.exp (-1) * (Real.exp (-1) - 1)) /
        (Real.exp (-1) * (Real.exp (-1) - 1) + 1) := by
  rw [table2_frank_deriv one_pos]
  obtain ⟨hz_neg, hz1_pos⟩ := frank_one_aux
  set z : ℝ := Real.exp (-1) * (Real.exp (-1) - 1)
  exact ((div_neg_of_neg_of_pos (show (1 / 1) * z < 0 by linarith) hz1_pos).trans
    (div_pos (show 0 < -(1 / 1) * z by linarith) hz1_pos)).ne

/-- **Table 2, Frank ratio `K(t)` (`applications.tex:33`)**: at `γ = 1, t = 1`,
`genRatioK (frankGen 1) 1 > 0` whereas the printed inverted-and-negated formula is strictly
negative. -/
theorem erratum_table2_frank_genRatioK_ne :
    genRatioK (frankGen 1) 1 ≠
      -(Real.exp (-1) * (Real.exp (-1) - 1)) / (Real.exp (-1) * (Real.exp (-1) - 1) + 1) *
        Real.log (Real.exp (-1) * (Real.exp (-1) - 1) + 1) := by
  rw [table2_frank_genRatioK one_ne_zero one_pos]
  obtain ⟨hz_neg, hz1_pos⟩ := frank_one_aux
  set z : ℝ := Real.exp (-1) * (Real.exp (-1) - 1)
  have hlog_neg : Real.log (z + 1) < 0 := Real.log_neg hz1_pos (by linarith)
  exact ((mul_neg_of_pos_of_neg (div_pos (neg_pos.mpr hz_neg) hz1_pos) hlog_neg).trans
    (mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg hz1_pos hz_neg) hlog_neg)).ne'

end Erratum7

/-! ### 8. Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- **Intended-domain joint non-vacuity witness for parallel PHR majorization
(`phr_parallel_claytonGen_stochDom_of_majorizedBy`, `phr.tex:23-38`)**: for `n = 3`,
`μ₀ = expMeasure 1`, `γ₁ = 1 ≤ γ₂ = 2`, and `β = (2, 3, 4) ≺ (1, 2, 6) = α`, all hypotheses hold
jointly on genuine 3-component dependent PHR parallel systems and yield
`Y_{3:3}(β) ≤_{st} X_{3:3}(α)`. -/
theorem nonvacuous_parallel_phr_clayton_witness :
    ∃ (hα : ∀ i : Fin 3, 0 < (![1, 2, 6] : Fin 3 → ℝ) i)
      (hβ : ∀ i : Fin 3, 0 < (![2, 3, 4] : Fin 3 → ℝ) i),
      TauCeti.MajorizedBy (![2, 3, 4] : Fin 3 → ℝ) ![1, 2, 6] ∧
      IsSuperadditiveOnIci (archimedeanInv (claytonGen 2) ∘ claytonGen 1) ∧
      ProbabilityTheory.IsStochasticallyDominated
        (parallelSystemLaw (claytonGen 2)
          (isArchimedeanGenerator_claytonGen (Nat.le_succ 2) two_pos)
          (fun i ↦ phrLaw ((![2, 3, 4] : Fin 3 → ℝ) i) (hβ i) (ProbabilityTheory.expMeasure 1)))
        (parallelSystemLaw (claytonGen 1)
          (isArchimedeanGenerator_claytonGen (Nat.le_succ 2) one_pos)
          (fun i ↦ phrLaw ((![1, 2, 6] : Fin 3 → ℝ) i) (hα i)
            (ProbabilityTheory.expMeasure 1))) := by
  have hsup := clayton_clayton_superadditive one_pos one_le_two
  exact ⟨pos_126, pos_234, majorizedBy_234_126, hsup,
    phr_parallel_claytonGen_stochDom_of_majorizedBy
      (isArchimedeanGenerator_claytonGen (Nat.le_succ 2) one_pos) two_pos hsup
      (ProbabilityTheory.expMeasure 1) pos_126 pos_234 majorizedBy_234_126⟩

/-- **Intended-domain joint non-vacuity witness for series oMO majorization
(`omo_series_clayton_stochDom_of_majorizedBy`, `omo.tex:211-226`)**: for `n = 3`,
`μ₀ = expMeasure 1`, `θ = 2`, `γ₁ = 1/2 ≤ γ₂ = 1`, and `α = (2, 3, 4) ≺ (1, 2, 6) = β`, all
hypotheses hold jointly on genuine 3-component dependent oMO series systems and yield
`X_{1:3}(α) ≤_{st} Y_{1:3}(β)`. -/
theorem nonvacuous_series_omo_clayton_witness :
    ∃ (hα : ∀ i : Fin 3, 0 < (![2, 3, 4] : Fin 3 → ℝ) i)
      (hβ : ∀ i : Fin 3, 0 < (![1, 2, 6] : Fin 3 → ℝ) i),
      TauCeti.MajorizedBy (![2, 3, 4] : Fin 3 → ℝ) ![1, 2, 6] ∧
      IsSuperadditiveOnIci (archimedeanInv (claytonGen 1) ∘ claytonGen (1 / 2)) ∧
      ProbabilityTheory.IsStochasticallyDominated
        (seriesSystemLaw (claytonGen (1 / 2))
          (isArchimedeanGenerator_claytonGen (Nat.le_succ 2) (half_pos one_pos))
          (fun i ↦ omoLaw 2 ((![2, 3, 4] : Fin 3 → ℝ) i) two_pos (hα i)
            (ProbabilityTheory.expMeasure 1)))
        (seriesSystemLaw (claytonGen 1)
          (isArchimedeanGenerator_claytonGen (Nat.le_succ 2) one_pos)
          (fun i ↦ omoLaw 2 ((![1, 2, 6] : Fin 3 → ℝ) i) two_pos (hβ i)
            (ProbabilityTheory.expMeasure 1))) := by
  have hsup := clayton_clayton_superadditive (γ₂ := 1) (half_pos one_pos) (by norm_num)
  exact ⟨pos_234, pos_126, majorizedBy_234_126, hsup, omo_series_clayton_stochDom_of_majorizedBy
    (half_pos one_pos) (by norm_num)
    (isArchimedeanGenerator_claytonGen (Nat.le_succ 2) one_pos) hsup two_pos pos_234 pos_126
    majorizedBy_234_126⟩

/-- **Intended-domain joint non-vacuity witness for `(n - k)`-out-of-`n` PHR coordinatewise
comparison (`phr_kOutOfN_stochDom_of_le`, `phr.tex:111-113`)**: for `n = 3`, `k = 1`, `d = 4`,
`ψ = claytonGen 1`, `μ₀ = expMeasure 1`, `α = (1, 2, 3)`, and `β = (2, 3, 4)`, all hypotheses hold
jointly on genuine 2-out-of-3 dependent PHR systems and yield `X_{2:3}(β) ≤_{st} X_{2:3}(α)`. -/
theorem nonvacuous_kOutOfN_phr_witness :
    ∃ (hα : ∀ i : Fin 3, 0 < (![1, 2, 3] : Fin 3 → ℝ) i)
      (hβ : ∀ i : Fin 3, 0 < (![2, 3, 4] : Fin 3 → ℝ) i),
      (∀ i : Fin 3, (![1, 2, 3] : Fin 3 → ℝ) i ≤ (![2, 3, 4] : Fin 3 → ℝ) i) ∧
      IsDMonotoneOn 4 (Ioi 0) (claytonGen 1) ∧
      ProbabilityTheory.IsStochasticallyDominated
        (kOutOfNSystemLaw 1 le_rfl (Nat.le_succ 1) (claytonGen 1)
          (isArchimedeanGenerator_claytonGen (Nat.le_succ 2) one_pos)
          (fun i ↦ phrLaw ((![2, 3, 4] : Fin 3 → ℝ) i) (hβ i) (ProbabilityTheory.expMeasure 1)))
        (kOutOfNSystemLaw 1 le_rfl (Nat.le_succ 1) (claytonGen 1)
          (isArchimedeanGenerator_claytonGen (Nat.le_succ 2) one_pos)
          (fun i ↦ phrLaw ((![1, 2, 3] : Fin 3 → ℝ) i) (hα i)
            (ProbabilityTheory.expMeasure 1))) := by
  have hα : ∀ i : Fin 3, 0 < (![1, 2, 3] : Fin 3 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hle : ∀ i : Fin 3, (![1, 2, 3] : Fin 3 → ℝ) i ≤ (![2, 3, 4] : Fin 3 → ℝ) i :=
    fun i ↦ by fin_cases i <;> norm_num
  have hψ_d : IsDMonotoneOn 4 (Ioi 0) (claytonGen 1) :=
    (isArchimedeanGenerator_claytonGen (d := 4) (by omega) one_pos).isDMonotoneOn
  exact ⟨hα, pos_234, hle, hψ_d, phr_kOutOfN_stochDom_of_le le_rfl (Nat.le_succ 1)
    (isArchimedeanGenerator_claytonGen (Nat.le_succ 2) one_pos) (d := 4) le_rfl hψ_d
    (ProbabilityTheory.expMeasure 1) hα pos_234 hle⟩

/-- **Intended-domain joint non-vacuity witness for negative-parameter Clayton majorization
theorems (`phr_parallel_clayton_stochDom_of_majorizedBy`,
`phr_series_clayton_neg_stochDom_of_majorizedBy`, and
`omo_series_claytonMultivariate_stochDom_of_majorizedBy`)**: for `d = n = 3`, `γ = -1/2`
(`-1 / (3 - 1) = -1/2`), `ψ₁ = ψ₂ = claytonMultivariateGen (-1/2)`, `μ₀ = expMeasure 1`, `θ = 2`,
and `![2, 3, 4] ≺ ![1, 2, 6]`, all joint hypotheses (including positive-support super-additivity)
hold simultaneously on genuine 3-component non-strict negative-dependence Clayton systems. -/
theorem nonvacuous_negative_clayton_witness :
    ∃ (hα : ∀ i : Fin 3, 0 < (![1, 2, 6] : Fin 3 → ℝ) i)
      (hβ : ∀ i : Fin 3, 0 < (![2, 3, 4] : Fin 3 → ℝ) i)
      (hγ_ne : (-1 / 2 : ℝ) ≠ 0) (hγ_neg : (-1 / 2 : ℝ) < 0)
      (hγ_ge : -(1 / ((3 : ℕ) - 1 : ℝ)) ≤ (-1 / 2 : ℝ)),
      let ψ := claytonMultivariateGen (-1 / 2 : ℝ)
      let hψ := (isArchimedeanGenerator_claytonMultivariateGen (d := 3) (by omega) hγ_ne
        hγ_ge).mono_order (by omega) le_rfl
      let hψ_neg := (isArchimedeanGenerator_claytonMultivariateGen_of_neg (d := 3) (by omega)
        hγ_neg hγ_ge).mono_order (by omega) le_rfl
      (∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 < ψ (x + y) →
        archimedeanInv ψ (ψ x) + archimedeanInv ψ (ψ y) ≤ archimedeanInv ψ (ψ (x + y))) ∧
      ProbabilityTheory.IsStochasticallyDominated
        (parallelSystemLaw ψ hψ
          (fun i ↦ phrLaw ((![2, 3, 4] : Fin 3 → ℝ) i) (hβ i) (ProbabilityTheory.expMeasure 1)))
        (parallelSystemLaw ψ hψ
          (fun i ↦ phrLaw ((![1, 2, 6] : Fin 3 → ℝ) i) (hα i)
            (ProbabilityTheory.expMeasure 1))) ∧
      ProbabilityTheory.IsStochasticallyDominated
        (seriesSystemLaw ψ hψ_neg
          (fun i ↦ phrLaw ((![2, 3, 4] : Fin 3 → ℝ) i) (hβ i) (ProbabilityTheory.expMeasure 1)))
        (seriesSystemLaw ψ hψ
          (fun i ↦ phrLaw ((![1, 2, 6] : Fin 3 → ℝ) i) (hα i)
            (ProbabilityTheory.expMeasure 1))) ∧
      ProbabilityTheory.IsStochasticallyDominated
        (seriesSystemLaw ψ hψ
          (fun i ↦ omoLaw 2 ((![2, 3, 4] : Fin 3 → ℝ) i) two_pos (hβ i)
            (ProbabilityTheory.expMeasure 1)))
        (seriesSystemLaw ψ hψ
          (fun i ↦ omoLaw 2 ((![1, 2, 6] : Fin 3 → ℝ) i) two_pos (hα i)
            (ProbabilityTheory.expMeasure 1))) := by
  have hγ_ne : (-1 / 2 : ℝ) ≠ 0 := by norm_num
  have hγ_neg : (-1 / 2 : ℝ) < 0 := by norm_num
  have hγ_ge : -(1 / ((3 : ℕ) - 1 : ℝ)) ≤ (-1 / 2 : ℝ) := by norm_num
  have hψ : IsArchimedeanGenerator 3 (claytonMultivariateGen (-1 / 2 : ℝ)) :=
    (isArchimedeanGenerator_claytonMultivariateGen (d := 3) (by omega) hγ_ne hγ_ge).mono_order
      (by omega) le_rfl
  have hsup : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 < claytonMultivariateGen (-1 / 2 : ℝ) (x + y) →
      archimedeanInv (claytonMultivariateGen (-1 / 2 : ℝ))
        (claytonMultivariateGen (-1 / 2 : ℝ) x) +
      archimedeanInv (claytonMultivariateGen (-1 / 2 : ℝ))
        (claytonMultivariateGen (-1 / 2 : ℝ) y) ≤
      archimedeanInv (claytonMultivariateGen (-1 / 2 : ℝ))
        (claytonMultivariateGen (-1 / 2 : ℝ) (x + y)) := by
    intro x y hx hy hpos
    have hx_pos : 0 < claytonMultivariateGen (-1 / 2 : ℝ) x :=
      hpos.trans_le (hψ.antitoneOn_Ici hx (add_nonneg hx hy) (le_add_of_nonneg_right hy))
    have hy_pos : 0 < claytonMultivariateGen (-1 / 2 : ℝ) y :=
      hpos.trans_le (hψ.antitoneOn_Ici hy (add_nonneg hx hy) (le_add_of_nonneg_left hx))
    rw [archimedeanInv_apply_self hψ hx hx_pos, archimedeanInv_apply_self hψ hy hy_pos,
      archimedeanInv_apply_self hψ (add_nonneg hx hy) hpos]
  refine ⟨pos_126, pos_234, hγ_ne, hγ_neg, hγ_ge, hsup, ?_, ?_, ?_⟩
  · exact phr_parallel_clayton_stochDom_of_majorizedBy hψ le_rfl le_rfl hγ_ne hγ_ge hsup
      (ProbabilityTheory.expMeasure 1) pos_126 pos_234 majorizedBy_234_126
  · exact phr_series_clayton_neg_stochDom_of_majorizedBy hψ le_rfl le_rfl hγ_neg hγ_ge hsup
      (ProbabilityTheory.expMeasure 1) pos_234 pos_126 majorizedBy_234_126
  · exact omo_series_claytonMultivariate_stochDom_of_majorizedBy le_rfl le_rfl hγ_ne hγ_ge
      (by norm_num) hψ hsup two_pos pos_234 pos_126 majorizedBy_234_126

end NonVacuityWitnesses

end Papers.arxiv_2604_26026
