module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Hore, Rina Foygel Barber,
   "Distribution-free certificate of similarity between distributions with blurred total
   variation distance", arXiv:2602.05862 (v3), https://arxiv.org/abs/2602.05862. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05862.Statistics

import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Papers.arxiv_2602_05862.BennettAux
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Adaptive Concentration Inequalities for Blurred Total Variation

This module proves the coordinate-peeling Bernstein inequality on product spaces and the two core
concentration lemmas used in Theorem~\ref{thm:ucb_bandwidth_adaptive} of `arXiv:2602.05862v3`:
coordinatewise Bernstein concentration for the empirical blurred TV statistic and its split-sample
lower-bound counterpart (`lem_Bernstein_upper`, `lem_Bernstein_lower`), and empirical variance
proxy concentration via Hoeffding's permutation decomposition for order-2 U-statistics
(`lem_Sigma_concentration`).

## Main declarations

- `Papers.«arxiv-2602.05862».measureReal_sub_integral_ge_le_bernstein`
- `Papers.«arxiv-2602.05862».measureReal_integral_sub_ge_le_bernstein`
- `Papers.«arxiv-2602.05862».lem_Bernstein_upper`
- `Papers.«arxiv-2602.05862».lem_Bernstein_lower`
- `Papers.«arxiv-2602.05862».lem_Sigma_concentration`

## Source correspondence

- `main.tex` (`arXiv:2602.05862v3`):
  - `\label{lem:Bernstein}`: `lem_Bernstein_upper`, `lem_Bernstein_lower`.
  - `\label{lem:Sigma_concentration}`: `lem_Sigma_concentration`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_05862

/-! ### 1. Coordinate-Peeling Bernstein Inequality on Product Spaces -/

section CoordinatePeelingBernstein

private lemma sq_integral_le_integral_sq_prob {β : Type*} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] {f : β → ℝ} (hf : Integrable f ν)
    (hf2 : Integrable (fun y ↦ f y ^ 2) ν) :
    (∫ y, f y ∂ν) ^ 2 ≤ ∫ y, f y ^ 2 ∂ν := by
  set I : ℝ := ∫ y, f y ∂ν
  have hint1 : Integrable (fun y ↦ f y ^ 2 - 2 * I * f y) ν := hf2.sub (hf.const_mul (2 * I))
  have hnn : 0 ≤ ∫ y, ((f y ^ 2 - 2 * I * f y) + I ^ 2) ∂ν := by
    refine integral_nonneg fun y ↦ ?_
    rw [show f y ^ 2 - 2 * I * f y + I ^ 2 = (f y - I) ^ 2 by ring]
    exact sq_nonneg _
  have heval : ∫ y, ((f y ^ 2 - 2 * I * f y) + I ^ 2) ∂ν = (∫ y, f y ^ 2 ∂ν) - I ^ 2 := by
    rw [integral_add hint1 (integrable_const (I ^ 2)),
      integral_sub hf2 (hf.const_mul (2 * I)), integral_const_mul, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    change (∫ y, f y ^ 2 ∂ν) - 2 * I * I + I ^ 2 = (∫ y, f y ^ 2 ∂ν) - I ^ 2
    ring
  linarith

private lemma piFinSuccAbove_zero_symm_same {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (a : α 0) (w : ∀ j : Fin n, α (Fin.succAbove 0 j)) :
    (MeasurableEquiv.piFinSuccAbove α 0).symm (a, w) 0 = a := by
  change (Fin.insertNthEquiv α 0 (a, w)) 0 = a
  rw [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]

private lemma piFinSuccAbove_zero_symm_succAbove {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (a : α 0) (w : ∀ j : Fin n, α (Fin.succAbove 0 j))
    (k : Fin n) :
    (MeasurableEquiv.piFinSuccAbove α 0).symm (a, w) (Fin.succAbove 0 k) = w k := by
  change (Fin.insertNthEquiv α 0 (a, w)) (Fin.succAbove 0 k) = w k
  rw [Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]

private lemma piFinSuccAbove_zero_symm_update_head {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (a a' : α 0) (w : ∀ j : Fin n, α (Fin.succAbove 0 j)) :
    (MeasurableEquiv.piFinSuccAbove α 0).symm (a', w) =
      Function.update ((MeasurableEquiv.piFinSuccAbove α 0).symm (a, w)) 0 a' := by
  funext l
  rcases eq_or_ne l 0 with rfl | hl0
  · rw [piFinSuccAbove_zero_symm_same, Function.update_self]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl0
    rw [Function.update_of_ne (Fin.succAbove_ne 0 k), piFinSuccAbove_zero_symm_succAbove,
      piFinSuccAbove_zero_symm_succAbove]

private lemma piFinSuccAbove_zero_symm_update_tail {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (a : α 0) (w : ∀ j : Fin n, α (Fin.succAbove 0 j))
    (j : Fin n) (y : α (Fin.succAbove 0 j)) :
    (MeasurableEquiv.piFinSuccAbove α 0).symm (a, Function.update w j y) =
      Function.update ((MeasurableEquiv.piFinSuccAbove α 0).symm (a, w))
        (Fin.succAbove 0 j) y := by
  classical
  funext l
  rcases eq_or_ne l 0 with rfl | hl0
  · rw [piFinSuccAbove_zero_symm_same,
      Function.update_of_ne (Fin.succAbove_ne 0 j).symm, piFinSuccAbove_zero_symm_same]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl0
    rw [piFinSuccAbove_zero_symm_succAbove]
    by_cases hkj : k = j
    · subst hkj; simp only [Function.update_self]
    · have hne : Fin.succAbove (0 : Fin (n + 1)) k ≠ Fin.succAbove 0 j :=
        fun h ↦ hkj (Fin.succAbove_right_injective h)
      rw [Function.update_of_ne hkj, Function.update_of_ne hne,
        piFinSuccAbove_zero_symm_succAbove]

private lemma integrable_exp_mul_sub_of_bd {ι : Type*} [Finite ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] [Nonempty (∀ i, α i)]
    {ν : Measure (∀ i, α i)} [IsFiniteMeasure ν] {F : (∀ i, α i) → ℝ} (hf : AEMeasurable F ν)
    {b : ℝ} (hbd : HasBoundedDifferences F (fun _ ↦ b)) (I t : ℝ) :
    Integrable (fun x ↦ Real.exp (t * (F x - I))) ν := by
  have : Fintype ι := Fintype.ofFinite ι
  let x₀ : ∀ i, α i := Classical.arbitrary (∀ i, α i)
  set K : ℝ := (∑ _ : ι, b) + |F x₀| + |I|
  refine integrable_exp_mul_of_mem_Icc (a := -K) (b := K) (hf.sub_const I)
    (ae_of_all _ fun x ↦ abs_le.mp ((abs_sub (F x) I).trans ?_))
  linarith [hbd.abs_le_sum_add_abs x₀ x]

private lemma integral_exp_mul_centered_le_bernstein_fin_succ {n : ℕ}
    {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {F : (∀ i, α i) → ℝ} (hf : Measurable F) {b : ℝ} (hb : 0 < b)
    {c : ∀ i, α i → α i → ℝ} (hc_meas : ∀ i, Measurable (Function.uncurry (c i)))
    (hc_nn : ∀ i u v, 0 ≤ c i u v) (hc_le : ∀ i u v, c i u v ≤ b)
    (hdiff : ∀ i x y, |F (Function.update x i y) - F x| ≤ c i (x i) y)
    {t : ℝ} (ht : 0 ≤ t)
    (ih : ∀ {g : (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ}, Measurable g →
      (∀ j w y, |g (Function.update w j y) - g w| ≤ c (Fin.succAbove 0 j) (w j) y) →
      ∫ w, Real.exp (t * (g w - ∫ w', g w' ∂Measure.pi (fun j ↦ μ (Fin.succAbove 0 j))))
          ∂Measure.pi (fun j ↦ μ (Fin.succAbove 0 j))
        ≤ Real.exp (((∑ j : Fin n, ∫ p : α (Fin.succAbove 0 j) × α (Fin.succAbove 0 j),
            c (Fin.succAbove 0 j) p.1 p.2 ^ 2
              ∂((μ (Fin.succAbove 0 j)).prod (μ (Fin.succAbove 0 j)))) / b ^ 2) *
          bennettPhi (t * b))) :
    ∫ x, Real.exp (t * (F x - ∫ x', F x' ∂Measure.pi μ)) ∂Measure.pi μ
      ≤ Real.exp (((∑ i : Fin (n + 1), ∫ p : α i × α i, c i p.1 p.2 ^ 2
          ∂((μ i).prod (μ i))) / b ^ 2) * bennettPhi (t * b)) := by
  have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
  have : Nonempty (∀ i, α i) := ⟨fun i ↦ Classical.choice (hne i)⟩
  have : Nonempty (∀ j : Fin n, α (Fin.succAbove 0 j)) :=
    ⟨fun j ↦ Classical.choice (hne (Fin.succAbove 0 j))⟩
  set e := MeasurableEquiv.piFinSuccAbove α 0
  set μ' : ∀ j : Fin n, Measure (α (Fin.succAbove 0 j)) := fun j ↦ μ (Fin.succAbove 0 j)
  set π' := Measure.pi μ'
  set I : ℝ := ∫ x', F x' ∂Measure.pi μ with hI_def
  have hbd : HasBoundedDifferences F (fun _ ↦ b) :=
    hasBoundedDifferences_iff_update.2 fun i x y ↦ (hdiff i x y).trans (hc_le i (x i) y)
  let x₀ : ∀ i, α i := Classical.arbitrary (∀ i, α i)
  set M : ℝ := (∑ _ : Fin (n + 1), b) + |F x₀|
  have hf_prod_meas : Measurable (fun p : α 0 × (∀ j : Fin n, α (Fin.succAbove 0 j)) ↦
      F (e.symm p)) := hf.comp e.symm.measurable
  have hf_prod_int : Integrable (fun p ↦ F (e.symm p)) ((μ 0).prod π') :=
    TauCeti.integrable_pi_succ μ (hbd.integrable μ hf)
  have hsec_meas : ∀ w : ∀ j : Fin n, α (Fin.succAbove 0 j),
      Measurable (fun a : α 0 ↦ F (e.symm (a, w))) := fun w ↦
    hf_prod_meas.comp (measurable_id.prodMk measurable_const)
  have hsec_int : ∀ w : ∀ j : Fin n, α (Fin.succAbove 0 j),
      Integrable (fun a : α 0 ↦ F (e.symm (a, w))) (μ 0) := fun w ↦
    (integrable_const M).mono' (hsec_meas w).aestronglyMeasurable
      (ae_of_all _ fun a ↦ by
        simpa only [Real.norm_eq_abs] using hbd.abs_le_sum_add_abs x₀ (e.symm (a, w)))
  set g : (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ :=
    fun w ↦ ∫ a, F (e.symm (a, w)) ∂μ 0 with hg_def
  have hg_meas : Measurable g :=
    hf_prod_meas.stronglyMeasurable.integral_prod_left.measurable
  have hgf : I = ∫ w, g w ∂π' := by
    rw [hI_def, TauCeti.integral_pi_succ μ F, integral_prod_symm _ hf_prod_int]
  have hg_diff : ∀ j w y, |g (Function.update w j y) - g w| ≤ c (Fin.succAbove 0 j) (w j) y := by
    intro j w y
    have hpt : ∀ a : α 0,
        |F (e.symm (a, Function.update w j y)) - F (e.symm (a, w))| ≤
          c (Fin.succAbove 0 j) (w j) y := fun a ↦ by
      rw [piFinSuccAbove_zero_symm_update_tail]
      simpa only [e, piFinSuccAbove_zero_symm_succAbove] using
        hdiff (Fin.succAbove 0 j) (e.symm (a, w)) y
    rw [hg_def, ← integral_sub (hsec_int (Function.update w j y)) (hsec_int w)]
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const
        (ae_of_all (μ 0) fun a ↦ (Real.norm_eq_abs _).trans_le (hpt a))
  have hg_bd : HasBoundedDifferences g (fun _ ↦ b) :=
    hasBoundedDifferences_iff_update.2 fun j w y ↦
      (hg_diff j w y).trans (hc_le (Fin.succAbove 0 j) (w j) y)
  set v0 : ℝ := ∫ p : α 0 × α 0, c 0 p.1 p.2 ^ 2 ∂((μ 0).prod (μ 0))
  have hc0_sq_int : Integrable (fun p : α 0 × α 0 ↦ c 0 p.1 p.2 ^ 2) ((μ 0).prod (μ 0)) :=
    (integrable_const (b ^ 2)).mono' ((hc_meas 0).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hc_nn 0 p.1 p.2) (hc_le 0 p.1 p.2) 2)
  have hc0_sec_int : ∀ a : α 0, Integrable (fun a' ↦ c 0 a a' ^ 2) (μ 0) := fun a ↦
    (integrable_const (b ^ 2)).mono'
      (((hc_meas 0).comp (measurable_const.prodMk measurable_id)).pow_const
        2).aestronglyMeasurable
      (ae_of_all _ fun a' ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hc_nn 0 a a') (hc_le 0 a a') 2)
  have hslice_mgf : ∀ w,
      ∫ a, Real.exp (t * (F (e.symm (a, w)) - g w)) ∂μ 0 ≤
        Real.exp ((v0 / b ^ 2) * bennettPhi (t * b)) := fun w ↦ by
    let X : α 0 → ℝ := fun a ↦ F (e.symm (a, w)) - g w
    have hX_meas : Measurable X := (hsec_meas w).sub_const (g w)
    have hdiff_a : ∀ a a', |F (e.symm (a, w)) - F (e.symm (a', w))| ≤ c 0 a a' := fun a a' ↦ by
      rw [piFinSuccAbove_zero_symm_update_head a a' w, abs_sub_comm]
      simpa only [e, piFinSuccAbove_zero_symm_same] using hdiff 0 (e.symm (a, w)) a'
    have hX_eq : ∀ a, X a = ∫ a', (F (e.symm (a, w)) - F (e.symm (a', w))) ∂μ 0 := fun a ↦ by
      dsimp only [X]
      rw [integral_sub (integrable_const _) (hsec_int w), integral_const, probReal_univ,
        smul_eq_mul, one_mul, hg_def]
    have hX_bdd : ∀ a, |X a| ≤ b := fun a ↦ by
      rw [hX_eq a]
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (ae_of_all (μ 0) fun a' ↦
          (Real.norm_eq_abs _).trans_le ((hdiff_a a a').trans (hc_le 0 a a')))
    have hX_lp : MemLp X 2 (μ 0) :=
      MemLp.of_bound hX_meas.aestronglyMeasurable b (ae_of_all _ fun a ↦ by
        simpa only [Real.norm_eq_abs] using hX_bdd a)
    have hX_mean : (μ 0)[X] = 0 := by
      dsimp only [X]
      rw [integral_sub (hsec_int w) (integrable_const _), integral_const, probReal_univ,
        smul_eq_mul, one_mul, hg_def, sub_self]
    have hX_sq_le : ∀ a : α 0, X a ^ 2 ≤ ∫ a', c 0 a a' ^ 2 ∂μ 0 := fun a ↦ by
      let H : α 0 → ℝ := fun a' ↦ F (e.symm (a, w)) - F (e.symm (a', w))
      have hH2_int : Integrable (fun a' ↦ H a' ^ 2) (μ 0) :=
        (integrable_const (b ^ 2)).mono'
          ((measurable_const.sub (hsec_meas w)).pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun a' ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (H a')]
            exact pow_le_pow_left₀ (abs_nonneg _) ((hdiff_a a a').trans (hc_le 0 a a')) 2)
      calc X a ^ 2 = (∫ a', H a' ∂μ 0) ^ 2 := by rw [hX_eq a]
        _ ≤ ∫ a', H a' ^ 2 ∂μ 0 :=
            sq_integral_le_integral_sq_prob (μ 0) ((integrable_const _).sub (hsec_int w)) hH2_int
        _ ≤ ∫ a', c 0 a a' ^ 2 ∂μ 0 := by
            refine integral_mono hH2_int (hc0_sec_int a) fun a' ↦ ?_
            rw [← sq_abs (H a')]
            exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_a a a') 2
    have hvar_le : ∫ a, X a ^ 2 ∂μ 0 ≤ v0 := by
      have hinner_int : Integrable (fun a : α 0 ↦ ∫ a', c 0 a a' ^ 2 ∂μ 0) (μ 0) :=
        (integrable_const (b ^ 2)).mono'
          (((hc_meas 0).pow_const 2).stronglyMeasurable.integral_prod_right).aestronglyMeasurable
          (ae_of_all _ fun a ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
            calc ∫ a', c 0 a a' ^ 2 ∂μ 0 ≤ ∫ _a', b ^ 2 ∂μ 0 :=
                  integral_mono (hc0_sec_int a) (integrable_const (b ^ 2)) fun a' ↦
                    pow_le_pow_left₀ (hc_nn 0 a a') (hc_le 0 a a') 2
              _ = b ^ 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
      calc ∫ a, X a ^ 2 ∂μ 0 ≤ ∫ a, ∫ a', c 0 a a' ^ 2 ∂μ 0 ∂μ 0 :=
            integral_mono hX_lp.integrable_sq hinner_int hX_sq_le
        _ = v0 := (integral_prod _ hc0_sq_int).symm
    have hmgf := mgf_le_exp_bennettPhi_of_ae_le hX_lp hX_mean
      (ae_of_all _ fun a ↦ (le_abs_self _).trans (hX_bdd a)) hb ht
    rw [ProbabilityTheory.mgf] at hmgf
    refine hmgf.trans (Real.exp_le_exp.2 ?_)
    have hk_nn : 0 ≤ bennettPhi (t * b) / b ^ 2 := div_nonneg (bennettPhi_nonneg _) (sq_nonneg _)
    calc (bennettPhi (t * b) / b ^ 2) * ∫ a, X a ^ 2 ∂μ 0
        ≤ (bennettPhi (t * b) / b ^ 2) * v0 := mul_le_mul_of_nonneg_left hvar_le hk_nn
      _ = (v0 / b ^ 2) * bennettPhi (t * b) := by ring
  have hpoint : ∀ w, ∫ a, Real.exp (t * (F (e.symm (a, w)) - I)) ∂μ 0 ≤
      Real.exp ((v0 / b ^ 2) * bennettPhi (t * b)) * Real.exp (t * (g w - I)) := fun w ↦ by
    have hsplit : (fun a ↦ Real.exp (t * (F (e.symm (a, w)) - I))) =
        fun a ↦ Real.exp (t * (F (e.symm (a, w)) - g w)) * Real.exp (t * (g w - I)) := by
      funext a; rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hslice_mgf w) (Real.exp_nonneg _)
  have hexp_prod_int : Integrable (fun p ↦ Real.exp (t * (F (e.symm p) - I))) ((μ 0).prod π') :=
    TauCeti.integrable_pi_succ μ (integrable_exp_mul_sub_of_bd hf.aemeasurable hbd I t)
  have hR_int : Integrable (fun w ↦ Real.exp ((v0 / b ^ 2) * bennettPhi (t * b)) *
      Real.exp (t * (g w - I))) π' :=
    (integrable_exp_mul_sub_of_bd hg_meas.aemeasurable hg_bd I t).const_mul _
  have hexp_uncurry : StronglyMeasurable
      (Function.uncurry fun (a : α 0) (w : ∀ j : Fin n, α (Fin.succAbove 0 j)) ↦
        Real.exp (t * (F (e.symm (a, w)) - I))) :=
    ((hf_prod_meas.sub_const I).const_mul t).exp.stronglyMeasurable
  have hL_int : Integrable (fun w ↦ ∫ a, Real.exp (t * (F (e.symm (a, w)) - I)) ∂μ 0) π' := by
    refine hR_int.mono' hexp_uncurry.integral_prod_left.aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
    exact hpoint w
  rw [TauCeti.integral_pi_succ μ (fun x ↦ Real.exp (t * (F x - I))),
    integral_prod_symm _ hexp_prod_int]
  calc
    ∫ w, ∫ a, Real.exp (t * (F (e.symm (a, w)) - I)) ∂μ 0 ∂π'
      ≤ ∫ w, Real.exp ((v0 / b ^ 2) * bennettPhi (t * b)) * Real.exp (t * (g w - I)) ∂π' :=
        integral_mono hL_int hR_int hpoint
    _ = Real.exp ((v0 / b ^ 2) * bennettPhi (t * b)) * ∫ w, Real.exp (t * (g w - I)) ∂π' :=
        integral_const_mul _ _
    _ ≤ Real.exp ((v0 / b ^ 2) * bennettPhi (t * b)) *
          Real.exp (((∑ j : Fin n, ∫ p : α (Fin.succAbove 0 j) × α (Fin.succAbove 0 j),
            c (Fin.succAbove 0 j) p.1 p.2 ^ 2
              ∂((μ (Fin.succAbove 0 j)).prod (μ (Fin.succAbove 0 j)))) / b ^ 2) *
          bennettPhi (t * b)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        rw [hgf]
        exact ih hg_meas hg_diff
    _ = Real.exp (((∑ i : Fin (n + 1), ∫ p : α i × α i, c i p.1 p.2 ^ 2
          ∂((μ i).prod (μ i))) / b ^ 2) * bennettPhi (t * b)) := by
        rw [← Real.exp_add]
        congr 1
        rw [Fin.sum_univ_succAbove (fun i ↦ ∫ p : α i × α i, c i p.1 p.2 ^ 2
          ∂((μ i).prod (μ i))) 0]
        ring

private lemma integral_exp_mul_centered_le_bernstein_fin :
    ∀ {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
      (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
      {F : (∀ i, α i) → ℝ}, Measurable F → ∀ {b : ℝ}, 0 < b →
      ∀ {c : ∀ i, α i → α i → ℝ}, (∀ i, Measurable (Function.uncurry (c i))) →
      (∀ i u v, 0 ≤ c i u v) → (∀ i u v, c i u v ≤ b) →
      (∀ i x y, |F (Function.update x i y) - F x| ≤ c i (x i) y) →
      ∀ {t : ℝ}, 0 ≤ t →
      ∫ x, Real.exp (t * (F x - ∫ x', F x' ∂Measure.pi μ)) ∂Measure.pi μ
        ≤ Real.exp (((∑ i, ∫ p : α i × α i, c i p.1 p.2 ^ 2 ∂((μ i).prod (μ i))) / b ^ 2) *
          bennettPhi (t * b))
  | 0, α, _, μ, _, F, _, _, _, _, _, _, _, _, t, _ => by
      have hInt : ∀ x : ∀ i : Fin 0, α i, (∫ x', F x' ∂Measure.pi μ) = F x := fun x ↦ by
        rw [show (fun x' ↦ F x') = fun _ ↦ F x from funext fun y ↦ by rw [Subsingleton.elim y x]]
        simp
      rw [show (fun x : ∀ i : Fin 0, α i ↦ Real.exp (t * (F x - ∫ x', F x' ∂Measure.pi μ))) =
        fun _ ↦ 1 from funext fun x ↦ by rw [hInt x]; simp]
      simp
  | n + 1, α, _, μ, _, F, hf, b, hb, c, hc_meas, hc_nn, hc_le, hdiff, t, ht =>
      integral_exp_mul_centered_le_bernstein_fin_succ μ hf hb hc_meas hc_nn hc_le hdiff ht
        fun hg hg_diff ↦
          integral_exp_mul_centered_le_bernstein_fin (fun j ↦ μ (Fin.succAbove 0 j)) hg hb
            (fun j ↦ hc_meas (Fin.succAbove 0 j)) (fun j ↦ hc_nn (Fin.succAbove 0 j))
            (fun j ↦ hc_le (Fin.succAbove 0 j)) hg_diff ht

private lemma integral_exp_mul_centered_le_bernstein
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {F : (∀ i, α i) → ℝ} (hf : Measurable F) {b : ℝ} (hb : 0 < b)
    {c : ∀ i, α i → α i → ℝ} (hc_meas : ∀ i, Measurable (Function.uncurry (c i)))
    (hc_nn : ∀ i u v, 0 ≤ c i u v) (hc_le : ∀ i u v, c i u v ≤ b)
    (hdiff : ∀ i x y, |F (Function.update x i y) - F x| ≤ c i (x i) y)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, Real.exp (t * (F x - ∫ x', F x' ∂Measure.pi μ)) ∂Measure.pi μ
      ≤ Real.exp (((∑ i, ∫ p : α i × α i, c i p.1 p.2 ^ 2 ∂((μ i).prod (μ i))) / b ^ 2) *
        bennettPhi (t * b)) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let φ := MeasurableEquiv.piCongrLeft α e
  have mp : MeasurePreserving φ (Measure.pi fun k ↦ μ (e k)) (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ e
  have hupdate : ∀ (w : ∀ k, α (e k)) (k : Fin (Fintype.card ι)) (y : α (e k)),
      φ (Function.update w k y) = Function.update (φ w) (e k) y := by
    intro w k y; funext i; obtain ⟨j, rfl⟩ := e.surjective i
    simp only [φ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [Function.update_of_ne hjk, Function.update_of_ne (fun h ↦ hjk (e.injective h)),
        Equiv.piCongrLeft_apply_apply]
  have hdiff_fin : ∀ k (w : ∀ l, α (e l)) y,
      |F (φ (Function.update w k y)) - F (φ w)| ≤ c (e k) (w k) y := fun k w y ↦ by
    rw [hupdate w k y]
    simpa only [φ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply] using
      hdiff (e k) (φ w) y
  have key := integral_exp_mul_centered_le_bernstein_fin (fun k ↦ μ (e k))
    (hf.comp φ.measurable) hb (fun k ↦ hc_meas (e k)) (fun k ↦ hc_nn (e k))
    (fun k ↦ hc_le (e k)) hdiff_fin ht
  rw [(mp.integral_comp' (fun x ↦ Real.exp (t * (F x - ∫ x', F x' ∂Measure.pi μ)))).symm,
    (mp.integral_comp' F).symm]
  rwa [e.sum_comp (fun i ↦ ∫ p : α i × α i, c i p.1 p.2 ^ 2 ∂((μ i).prod (μ i)))] at key

/-- **Coordinate-peeling Bernstein upper-tail inequality on `Measure.pi`**: if varying coordinate
`i` from `x i` to `y` shifts `F x` by at most `c i (x i) y ≤ b`, then for any `ε ≥ 0`,
`(Measure.pi μ).real {x | ε ≤ F x - E[F]} ≤ exp (-ε^2 / (2 * (v + b * ε / 3)))`
with `v = ∑ i, E[c i (X_i, X'_i)^2]`. -/
theorem measureReal_sub_integral_ge_le_bernstein
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {F : (∀ i, α i) → ℝ} (hf : Measurable F) {b : ℝ} (hb : 0 < b)
    {c : ∀ i, α i → α i → ℝ} (hc_meas : ∀ i, Measurable (Function.uncurry (c i)))
    (hc_nn : ∀ i u v, 0 ≤ c i u v) (hc_le : ∀ i u v, c i u v ≤ b)
    (hdiff : ∀ i x y, |F (Function.update x i y) - F x| ≤ c i (x i) y)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi μ).real {x | ε ≤ F x - ∫ y, F y ∂(Measure.pi μ)} ≤
      Real.exp (-ε ^ 2 /
        (2 * ((∑ i, ∫ p : α i × α i, c i p.1 p.2 ^ 2 ∂((μ i).prod (μ i))) + b * ε / 3))) := by
  have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
  have : Nonempty (∀ i, α i) := ⟨fun i ↦ Classical.choice (hne i)⟩
  set π := Measure.pi μ
  set I : ℝ := ∫ y, F y ∂π
  set v : ℝ := ∑ i, ∫ p : α i × α i, c i p.1 p.2 ^ 2 ∂((μ i).prod (μ i))
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hbd : HasBoundedDifferences F (fun _ ↦ b) :=
    hasBoundedDifferences_iff_update.2 fun i x y ↦ (hdiff i x y).trans (hc_le i (x i) y)
  have hint : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * (F x - I))) π := fun t ↦
    integrable_exp_mul_sub_of_bd hf.aemeasurable hbd I t
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · rcases eq_or_lt_of_le hε with rfl | hε_pos
    · simp only [← hv0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        mul_zero, zero_div, add_zero, Real.exp_zero]
      exact measureReal_le_one
    · set t : ℝ := 3 / (2 * b)
      have ht : 0 ≤ t := by positivity
      have hmarkov := measure_ge_le_exp_mul_mgf (μ := π) (X := fun x ↦ F x - I) ε ht (hint t)
      have hmgf := integral_exp_mul_centered_le_bernstein μ hf hb hc_meas hc_nn hc_le hdiff ht
      change ∫ x, Real.exp (t * (F x - I)) ∂π ≤ Real.exp ((v / b ^ 2) * bennettPhi (t * b)) at hmgf
      rw [← hv0, zero_div, zero_mul, Real.exp_zero] at hmgf
      have hle : π.real {x | ε ≤ F x - I} ≤ Real.exp (-t * ε) := by
        calc π.real {x | ε ≤ F x - I}
            ≤ Real.exp (-t * ε) * mgf (fun x ↦ F x - I) π t := hmarkov
          _ ≤ Real.exp (-t * ε) * 1 := mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)
          _ = Real.exp (-t * ε) := mul_one _
      refine hle.trans_eq ?_
      congr 1; rw [← hv0, zero_add]; dsimp only [t]; field_simp [hb.ne', hε_pos.ne']
  · set u : ℝ := b * ε / v
    set t : ℝ := Real.log (1 + u) / b
    have hu : 0 ≤ u := by positivity
    have ht : 0 ≤ t := div_nonneg (Real.log_nonneg (by linarith)) hb.le
    have hmarkov := measure_ge_le_exp_mul_mgf (μ := π) (X := fun x ↦ F x - I) ε ht (hint t)
    have hmgf := integral_exp_mul_centered_le_bernstein μ hf hb hc_meas hc_nn hc_le hdiff ht
    have hben : π.real {x | ε ≤ F x - I} ≤ Real.exp (-(v / b ^ 2) * bennettRate u) := by
      calc π.real {x | ε ≤ F x - I}
          ≤ Real.exp (-t * ε) * mgf (fun x ↦ F x - I) π t := hmarkov
        _ ≤ Real.exp (-t * ε) * Real.exp ((v / b ^ 2) * bennettPhi (t * b)) :=
          mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)
        _ = Real.exp (-(v / b ^ 2) * bennettRate u) := by
          rw [← Real.exp_add]; congr 1
          have htb : t * b = Real.log (1 + u) := div_mul_cancel₀ _ hb.ne'
          have hte : t * ε = (v / b ^ 2) * (Real.log (1 + u) * u) := by
            dsimp only [t, u]; field_simp [hb.ne', hv_pos.ne']
          have hdual := mul_sub_bennettPhi_log_one_add (u := u) (by linarith)
          rw [htb, neg_mul, hte, ← hdual]; ring
    exact hben.trans (exp_neg_bennettRate_le_exp_neg_bernstein hb hv_pos hε)

/-- **Coordinate-peeling Bernstein lower-tail inequality on `Measure.pi`**: under the hypotheses of
`measureReal_sub_integral_ge_le_bernstein`,
`(Measure.pi μ).real {x | ε ≤ E[F] - F x} ≤ exp (-ε^2 / (2 * (v + b * ε / 3)))`. -/
theorem measureReal_integral_sub_ge_le_bernstein
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {F : (∀ i, α i) → ℝ} (hf : Measurable F) {b : ℝ} (hb : 0 < b)
    {c : ∀ i, α i → α i → ℝ} (hc_meas : ∀ i, Measurable (Function.uncurry (c i)))
    (hc_nn : ∀ i u v, 0 ≤ c i u v) (hc_le : ∀ i u v, c i u v ≤ b)
    (hdiff : ∀ i x y, |F (Function.update x i y) - F x| ≤ c i (x i) y)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi μ).real {x | ε ≤ (∫ y, F y ∂(Measure.pi μ)) - F x} ≤
      Real.exp (-ε ^ 2 /
        (2 * ((∑ i, ∫ p : α i × α i, c i p.1 p.2 ^ 2 ∂((μ i).prod (μ i))) + b * ε / 3))) := by
  have hdiff_neg : ∀ i x y, |(-F (Function.update x i y)) - (-F x)| ≤ c i (x i) y := fun i x y ↦ by
    rw [show (-F (Function.update x i y)) - (-F x) = -(F (Function.update x i y) - F x) by ring,
      abs_neg]
    exact hdiff i x y
  have hset : {x : ∀ i, α i | ε ≤ (∫ y, F y ∂(Measure.pi μ)) - F x} =
      {x : ∀ i, α i | ε ≤ (-F x) - ∫ y, (-F y) ∂(Measure.pi μ)} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, integral_neg]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact measureReal_sub_integral_ge_le_bernstein μ hf.neg hb hc_meas hc_nn hc_le hdiff_neg hε

end CoordinatePeelingBernstein

/-! ### 2. `lem:Bernstein`: Concentration of Empirical and Split-Sample Blurred TV -/

section LemmaBernstein

private lemma bernstein_r1Const_exp_le {v b α : ℝ} (hv : 0 ≤ v) (hb : 0 < b)
    (hα0 : 0 < α) (hα1 : α < 1) :
    Real.exp (-(√v * r1Const α + b * r1Const α ^ 2 / 3) ^ 2 /
        (2 * (v + b * (√v * r1Const α + b * r1Const α ^ 2 / 3) / 3))) ≤ α / 2 := by
  set r : ℝ := r1Const α
  set ε : ℝ := √v * r + b * r ^ 2 / 3
  have hr_pos : 0 < r := r1Const_pos hα0 hα1
  have hr_sq : r ^ 2 = 2 * Real.log (2 / α) := r1Const_sq hα0 (by linarith)
  have hden_pos : 0 < 2 * (v + b * ε / 3) := by
    have hε_pos : 0 < ε := by positivity
    positivity
  have hnum_ge : r ^ 2 / 2 * (2 * (v + b * ε / 3)) ≤ ε ^ 2 := by
    have hid : ε ^ 2 - r ^ 2 / 2 * (2 * (v + b * ε / 3)) =
        (√v ^ 2 - v) * r ^ 2 + (1 / 3 : ℝ) * √v * b * r ^ 3 := by dsimp only [ε]; ring
    rw [Real.sq_sqrt hv, sub_self, zero_mul, zero_add] at hid
    have hnn : 0 ≤ (1 / 3 : ℝ) * √v * b * r ^ 3 := by positivity
    linarith
  have hexp_le : -ε ^ 2 / (2 * (v + b * ε / 3)) ≤ -Real.log (2 / α) := by
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos,
      show Real.log (2 / α) = r ^ 2 / 2 by linarith [hr_sq]]
    exact hnum_ge
  calc Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3)))
      ≤ Real.exp (-Real.log (2 / α)) := Real.exp_le_exp.2 hexp_le
    _ = α / 2 := by rw [Real.exp_neg, Real.exp_log (div_pos two_pos hα0), inv_div]

private lemma sum_twoSample_shiftModulus_sq {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h K : ℝ) :
    (∑ k : Fin n ⊕ Fin m,
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (Sum.elim (fun _ : Fin n ↦ fun u v ↦ K * (n : ℝ)⁻¹ * shiftModulus ψ (h⁻¹ • (u - v)))
          (fun _ : Fin m ↦ fun u v ↦ K * (m : ℝ)⁻¹ * shiftModulus ψ (h⁻¹ • (u - v))) k
          p.1 p.2) ^ 2
        ∂((Sum.elim (fun _ ↦ P) (fun _ ↦ Q) k).prod
          (Sum.elim (fun _ ↦ P) (fun _ ↦ Q) k))) =
      K ^ 2 * popSigma P Q ψ h n m := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hn)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hm)
  have hmul_sq : ∀ (r : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))),
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (K * r * shiftModulus ψ (h⁻¹ • (p.1 - p.2))) ^ 2 ∂(R.prod R)) =
      K ^ 2 * r ^ 2 * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        shiftModulus ψ (h⁻¹ • (p.1 - p.2)) ^ 2 ∂(R.prod R) := fun r R ↦ by
    simp_rw [mul_pow, integral_const_mul]
  simp_rw [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hmul_sq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, popSigma_def]
  field_simp [hn0, hm0]

private lemma sumPi_update_inl {E : Type*} [MeasurableSpace E] {n m : ℕ}
    (z : Fin n ⊕ Fin m → E) (i : Fin n) (w : E) :
    MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m ↦ E) (Function.update z (.inl i) w) =
      (Function.update ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ E) z).1) i w,
        (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ E) z).2) := by
  ext k <;> simp only [MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi_apply,
    Function.update_apply]
  · by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  · simp

private lemma sumPi_update_inr {E : Type*} [MeasurableSpace E] {n m : ℕ}
    (z : Fin n ⊕ Fin m → E) (j : Fin m) (w : E) :
    MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m ↦ E) (Function.update z (.inr j) w) =
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ E) z).1,
        Function.update ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ E) z).2) j w) := by
  ext k <;> simp only [MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi_apply,
    Function.update_apply]
  · simp
  · by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]

private lemma abs_blurredTvDist_emp_update_left_sub {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (w : EuclideanSpace ℝ (Fin d)) :
    |blurredTvDist (empMeasure (Function.update x i w)) (empMeasure y) ψ h -
        blurredTvDist (empMeasure x) (empMeasure y) ψ h| ≤
      (n : ℝ)⁻¹ * shiftModulus ψ (h⁻¹ • (x i - w)) := by
  have := isProbabilityMeasure_empMeasure hn x
  have := isProbabilityMeasure_empMeasure hn (Function.update x i w)
  have := isProbabilityMeasure_empMeasure hm y
  have h1 := blurredTvDist_triangle (empMeasure (Function.update x i w))
    (empMeasure x) (empMeasure y) hψ h
  have h2 := blurredTvDist_triangle (empMeasure x)
    (empMeasure (Function.update x i w)) (empMeasure y) hψ h
  rw [blurredTvDist_comm (empMeasure x) (empMeasure (Function.update x i w))] at h2
  have hupd : blurredTvDist (empMeasure (Function.update x i w)) (empMeasure x) ψ h =
      (n : ℝ)⁻¹ * shiftModulus ψ (h⁻¹ • (x i - w)) := by
    rw [blurredTvDist_empMeasure_update hn x i w hψ hh,
      blurredTvDist_comm, blurredTvDist_dirac_dirac hψ hh]
  rw [abs_sub_le_iff, ← hupd]
  exact ⟨by linarith, by linarith⟩

private lemma abs_blurredTvDist_emp_update_right_sub {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (j : Fin m) (w : EuclideanSpace ℝ (Fin d)) :
    |blurredTvDist (empMeasure x) (empMeasure (Function.update y j w)) ψ h -
        blurredTvDist (empMeasure x) (empMeasure y) ψ h| ≤
      (m : ℝ)⁻¹ * shiftModulus ψ (h⁻¹ • (y j - w)) := by
  rw [blurredTvDist_comm (empMeasure x) (empMeasure (Function.update y j w)),
    blurredTvDist_comm (empMeasure x) (empMeasure y)]
  exact abs_blurredTvDist_emp_update_left_sub hm hn hψ hh y x j w

private lemma abs_blurredTvDist_splitEmp_update_sub {d k : ℕ} (hk : 2 ≤ k)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h)
    (x : Fin k → EuclideanSpace ℝ (Fin d)) (i : Fin k) (w : EuclideanSpace ℝ (Fin d)) :
    |blurredTvDist (splitEmpMeasure1 (Function.update x i w))
        (splitEmpMeasure2 (Function.update x i w)) ψ h -
      blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h| ≤
      3 * (k : ℝ)⁻¹ * shiftModulus ψ (h⁻¹ • (x i - w)) := by
  have hk1 : 1 ≤ k / 2 := Nat.div_pos hk two_pos
  have hk2 : 1 ≤ k - k / 2 := by omega
  have hinv_le : ∀ {r : ℕ}, 1 ≤ r → k ≤ 3 * r → (r : ℝ)⁻¹ ≤ 3 * (k : ℝ)⁻¹ := by
    intro r hr hkr
    have hrp : (0 : ℝ) < r := Nat.cast_pos.2 hr
    have hkp : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hle : (k : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hkr
    rw [inv_le_iff_one_le_mul₀ hrp]
    calc (1 : ℝ) = k * (k : ℝ)⁻¹ := (mul_inv_cancel₀ hkp.ne').symm
      _ ≤ (3 * (r : ℝ)) * (k : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hle (inv_nonneg.2 hkp.le)
      _ = 3 * (k : ℝ)⁻¹ * (r : ℝ) := by ring
  by_cases hi : i.1 < k / 2
  · rw [splitEmpMeasure1_update_of_lt x hi w, splitEmpMeasure2_update_of_lt x hi w,
      splitEmpMeasure1_def, splitEmpMeasure2_def]
    have h1 := abs_blurredTvDist_emp_update_left_sub hk1 hk2 hψ hh
      (fun j : Fin (k / 2) ↦ x ⟨j.1, lt_of_lt_of_le j.2 (Nat.div_le_self k 2)⟩)
      (fun j : Fin (k - k / 2) ↦
        x ⟨k / 2 + j.1, by have := j.2; have := Nat.div_le_self k 2; omega⟩) ⟨i.1, hi⟩ w
    exact h1.trans (mul_le_mul_of_nonneg_right (hinv_le hk1 (by omega)) (shiftModulus_nonneg _ _))
  · have hi' : k / 2 ≤ i.1 := Nat.le_of_not_lt hi
    rw [splitEmpMeasure1_update_of_le x hi' w, splitEmpMeasure2_update_of_le x hi' w,
      splitEmpMeasure1_def, splitEmpMeasure2_def]
    have h1 := abs_blurredTvDist_emp_update_right_sub hk1 hk2 hψ hh
      (fun j : Fin (k / 2) ↦ x ⟨j.1, lt_of_lt_of_le j.2 (Nat.div_le_self k 2)⟩)
      (fun j : Fin (k - k / 2) ↦
        x ⟨k / 2 + j.1, by have := j.2; have := Nat.div_le_self k 2; omega⟩)
      ⟨i.1 - k / 2, by have := i.2; omega⟩ w
    have hidx : (⟨k / 2 + (i.1 - k / 2), by have := i.2; omega⟩ : Fin k) = i :=
      Fin.ext (by simp only; omega)
    rw [hidx] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hinv_le hk2 (by omega)) (shiftModulus_nonneg _ _))

private lemma twoSample_bernstein_upper_tail {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h α K : ℝ} (hK : 0 < K)
    (hα0 : 0 < α) (hα1 : α < 1)
    {G : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hG_meas : Measurable G)
    (hG_left : ∀ x y i w, |G (Function.update x i w, y) - G (x, y)| ≤
      K * (n : ℝ)⁻¹ * shiftModulus ψ (h⁻¹ • (x i - w)))
    (hG_right : ∀ x y j w, |G (x, Function.update y j w) - G (x, y)| ≤
      K * (m : ℝ)⁻¹ * shiftModulus ψ (h⁻¹ • (y j - w))) :
    1 - α / 2 ≤ (twoSampleLaw n m P Q).real
      {p | G p ≤ (∫ q, G q ∂twoSampleLaw n m P Q) +
        (K * √(popSigma P Q ψ h n m) * r1Const α +
          K * r1Const α ^ 2 / (3 * (min n m : ℝ)))} := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Fin n ⊕ Fin m → Measure E := Sum.elim (fun _ ↦ P) (fun _ ↦ Q)
  have hμ_prob : ∀ k, IsProbabilityMeasure (μ k) := by
    rintro (_ | _) <;> [exact ‹IsProbabilityMeasure P›; exact ‹IsProbabilityMeasure Q›]
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m ↦ E)
  have hmp : MeasurePreserving e (Measure.pi μ) (twoSampleLaw n m P Q) := by
    rw [twoSampleLaw_def, iidLaw_def, iidLaw_def]
    exact measurePreserving_sumPiEquivProdPi μ
  let F : (Fin n ⊕ Fin m → E) → ℝ := fun z ↦ G (e z)
  have hf_pi : Measurable F := hG_meas.comp e.measurable
  have hI : ∫ q, G q ∂twoSampleLaw n m P Q = ∫ z, F z ∂Measure.pi μ :=
    (hmp.integral_comp' _).symm
  let c : ∀ k : Fin n ⊕ Fin m, E → E → ℝ := Sum.elim
    (fun _ : Fin n ↦ fun u v ↦ K * (n : ℝ)⁻¹ * shiftModulus ψ (h⁻¹ • (u - v)))
    (fun _ : Fin m ↦ fun u v ↦ K * (m : ℝ)⁻¹ * shiftModulus ψ (h⁻¹ • (u - v)))
  have hc_meas : ∀ k, Measurable (Function.uncurry (c k)) := by
    rintro (i | j) <;> refine measurable_const.mul ((measurable_shiftModulus hψ).comp ?_) <;>
      exact (continuous_const_smul h⁻¹).measurable.comp (measurable_fst.sub measurable_snd)
  have hc_nn : ∀ k u v, 0 ≤ c k u v := by
    rintro (i | j) u v <;> exact mul_nonneg (mul_nonneg hK.le (inv_nonneg.2 (Nat.cast_nonneg _)))
      (shiftModulus_nonneg _ _)
  have hmin_pos : (0 : ℝ) < min (n : ℝ) (m : ℝ) := lt_min (Nat.cast_pos.2 hn) (Nat.cast_pos.2 hm)
  set b : ℝ := K / min (n : ℝ) (m : ℝ)
  have hb : 0 < b := div_pos hK hmin_pos
  have hc_le : ∀ k u v, c k u v ≤ b := by
    rintro (i | j) u v
    · calc K * (n : ℝ)⁻¹ * shiftModulus ψ (h⁻¹ • (u - v))
          ≤ K * (n : ℝ)⁻¹ := mul_le_of_le_one_right
            (mul_nonneg hK.le (inv_nonneg.2 (Nat.cast_nonneg _))) (shiftModulus_le_one hψ _)
        _ ≤ K * (min (n : ℝ) (m : ℝ))⁻¹ := mul_le_mul_of_nonneg_left
            ((inv_le_inv₀ (Nat.cast_pos.2 hn) hmin_pos).2 (min_le_left _ _)) hK.le
        _ = b := by simp only [b, div_eq_mul_inv]
    · calc K * (m : ℝ)⁻¹ * shiftModulus ψ (h⁻¹ • (u - v))
          ≤ K * (m : ℝ)⁻¹ := mul_le_of_le_one_right
            (mul_nonneg hK.le (inv_nonneg.2 (Nat.cast_nonneg _))) (shiftModulus_le_one hψ _)
        _ ≤ K * (min (n : ℝ) (m : ℝ))⁻¹ := mul_le_mul_of_nonneg_left
            ((inv_le_inv₀ (Nat.cast_pos.2 hm) hmin_pos).2 (min_le_right _ _)) hK.le
        _ = b := by simp only [b, div_eq_mul_inv]
  have hdiff : ∀ k z w, |F (Function.update z k w) - F z| ≤ c k (z k) w := by
    rintro (i | j) z w
    · dsimp only [F, c]; rw [sumPi_update_inl, Sum.elim_inl]
      exact hG_left (e z).1 (e z).2 i w
    · dsimp only [F, c]; rw [sumPi_update_inr, Sum.elim_inr]
      exact hG_right (e z).1 (e z).2 j w
  set v : ℝ := K ^ 2 * popSigma P Q ψ h n m
  set ε : ℝ := √v * r1Const α + b * r1Const α ^ 2 / 3
  have hε_eq : ε = K * √(popSigma P Q ψ h n m) * r1Const α +
      K * r1Const α ^ 2 / (3 * min (n : ℝ) m) := by
    dsimp only [ε, v, b]
    rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK.le]
    ring
  have htail := measureReal_sub_integral_ge_le_bernstein μ hf_pi hb hc_meas hc_nn hc_le hdiff
    (ε := ε) (by positivity [r1Const_nonneg α])
  have hv_eq : (∑ k : Fin n ⊕ Fin m, ∫ p : E × E, c k p.1 p.2 ^ 2 ∂((μ k).prod (μ k))) = v := by
    simpa [c, μ, v] using sum_twoSample_shiftModulus_sq hn hm P Q ψ h K
  rw [hv_eq] at htail
  have htail_le := htail.trans
    (bernstein_r1Const_exp_le (mul_nonneg (sq_nonneg K) (popSigma_nonneg P Q ψ h n m)) hb hα0 hα1)
  let S : Set ((Fin n → E) × (Fin m → E)) :=
    {p | G p ≤ (∫ q, G q ∂twoSampleLaw n m P Q) +
      (K * √(popSigma P Q ψ h n m) * r1Const α + K * r1Const α ^ 2 / (3 * (min n m : ℝ)))}
  have hS_meas : MeasurableSet S := measurableSet_le hG_meas measurable_const
  have hcompl_sub : e ⁻¹' Sᶜ ⊆ {z | ε ≤ F z - ∫ y, F y ∂Measure.pi μ} := fun z hz ↦ by
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, S] at hz
    rw [Set.mem_ofPred_eq, ← hI, hε_eq]
    have hz' : ∫ q, G q ∂twoSampleLaw n m P Q +
        (K * √(popSigma P Q ψ h n m) * r1Const α + K * r1Const α ^ 2 / (3 * min (n : ℝ) m)) <
        F z := hz
    linarith
  have hcompl_le : (twoSampleLaw n m P Q).real Sᶜ ≤ α / 2 := by
    rw [← hmp.measureReal_preimage hS_meas.compl.nullMeasurableSet]
    exact (measureReal_mono hcompl_sub).trans htail_le
  rw [measureReal_compl hS_meas, probReal_univ] at hcompl_le
  linarith

/-- **Lemma (`lem:Bernstein`, upper UCB part)**: with probability at least `1 - α / 2` under
`twoSampleLaw n m P Q`, empirical blurred TV is at least its expectation minus the Bernstein
confidence radius. -/
theorem lem_Bernstein_upper {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) :
    1 - α / 2 ≤ (twoSampleLaw n m P Q).real
      {p | (∫ q, blurredTvDist (empMeasure q.1) (empMeasure q.2) ψ h ∂twoSampleLaw n m P Q) -
          (√(popSigma P Q ψ h n m) * r1Const α + r1Const α ^ 2 / (3 * (min n m : ℝ))) ≤
        blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h} := by
  let G : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun p ↦ -blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h
  have hmain := twoSample_bernstein_upper_tail hn hm P Q hψ zero_lt_one hα0 hα1 (G := G)
    (measurable_blurredTvDist_emp hn hm hψ hh).neg
    (fun x y i w ↦ by
      dsimp only [G]
      rw [show -blurredTvDist (empMeasure (Function.update x i w)) (empMeasure y) ψ h -
          (-blurredTvDist (empMeasure x) (empMeasure y) ψ h) =
        -(blurredTvDist (empMeasure (Function.update x i w)) (empMeasure y) ψ h -
          blurredTvDist (empMeasure x) (empMeasure y) ψ h) by ring, abs_neg, one_mul]
      exact abs_blurredTvDist_emp_update_left_sub hn hm hψ hh x y i w)
    (fun x y j w ↦ by
      dsimp only [G]
      rw [show -blurredTvDist (empMeasure x) (empMeasure (Function.update y j w)) ψ h -
          (-blurredTvDist (empMeasure x) (empMeasure y) ψ h) =
        -(blurredTvDist (empMeasure x) (empMeasure (Function.update y j w)) ψ h -
          blurredTvDist (empMeasure x) (empMeasure y) ψ h) by ring, abs_neg, one_mul]
      exact abs_blurredTvDist_emp_update_right_sub hn hm hψ hh x y j w)
  have hset : {p | G p ≤ (∫ q, G q ∂twoSampleLaw n m P Q) +
      (1 * √(popSigma P Q ψ h n m) * r1Const α + 1 * r1Const α ^ 2 / (3 * (min n m : ℝ)))} =
      {p | (∫ q, blurredTvDist (empMeasure q.1) (empMeasure q.2) ψ h ∂twoSampleLaw n m P Q) -
          (√(popSigma P Q ψ h n m) * r1Const α + r1Const α ^ 2 / (3 * (min n m : ℝ))) ≤
        blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h} := by
    ext p
    simp only [Set.mem_ofPred_eq, G, integral_neg, one_mul]
    have hiff : ∀ x y z : ℝ, -x ≤ -y + z ↔ y - z ≤ x := fun x y z ↦ by
      constructor <;> intro h <;> linarith
    exact hiff _ _ _
  rwa [hset] at hmain

/-- **Lemma (`lem:Bernstein`, lower LCB part)**: for `n ≥ 2` and `m ≥ 2`, with probability at least
`1 - α / 2` under `twoSampleLaw n m P Q`, the empirical difference minus split-sample penalties is
bounded above by its expectation plus the lower-bound Bernstein radius. -/
theorem lem_Bernstein_lower {d n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) :
    1 - α / 2 ≤ (twoSampleLaw n m P Q).real
      {p | blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h -
            blurredTvDist (splitEmpMeasure1 p.1) (splitEmpMeasure2 p.1) ψ h -
            blurredTvDist (splitEmpMeasure1 p.2) (splitEmpMeasure2 p.2) ψ h ≤
          (∫ q, (blurredTvDist (empMeasure q.1) (empMeasure q.2) ψ h -
              blurredTvDist (splitEmpMeasure1 q.1) (splitEmpMeasure2 q.1) ψ h -
              blurredTvDist (splitEmpMeasure1 q.2) (splitEmpMeasure2 q.2) ψ h)
            ∂twoSampleLaw n m P Q) +
            (6 * √(popSigma P Q ψ h n m) * r1Const α + 2 * r1Const α ^ 2 / (min n m : ℝ))} := by
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  let G : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ := fun p ↦
    blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h -
      blurredTvDist (splitEmpMeasure1 p.1) (splitEmpMeasure2 p.1) ψ h -
      blurredTvDist (splitEmpMeasure1 p.2) (splitEmpMeasure2 p.2) ψ h
  have hG_meas : Measurable G :=
    ((measurable_blurredTvDist_emp hn1 hm1 hψ hh).sub
      ((measurable_blurredTvDist_splitEmp hn hψ hh).comp measurable_fst)).sub
      ((measurable_blurredTvDist_splitEmp hm hψ hh).comp measurable_snd)
  have hmain := twoSample_bernstein_upper_tail hn1 hm1 P Q hψ (by norm_num : (0 : ℝ) < 6) hα0 hα1
    hG_meas
    (fun x y i w ↦ by
      have h1 := abs_blurredTvDist_emp_update_left_sub hn1 hm1 hψ hh x y i w
      have h2 := abs_blurredTvDist_splitEmp_update_sub hn hψ hh x i w
      have hsub : G (Function.update x i w, y) - G (x, y) =
          (blurredTvDist (empMeasure (Function.update x i w)) (empMeasure y) ψ h -
            blurredTvDist (empMeasure x) (empMeasure y) ψ h) -
          (blurredTvDist (splitEmpMeasure1 (Function.update x i w))
              (splitEmpMeasure2 (Function.update x i w)) ψ h -
            blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h) := by dsimp only [G]; ring
      set t : ℝ := (n : ℝ)⁻¹ * shiftModulus ψ (h⁻¹ • (x i - w))
      have ht : 0 ≤ t := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (shiftModulus_nonneg _ _)
      have h2' : |blurredTvDist (splitEmpMeasure1 (Function.update x i w))
            (splitEmpMeasure2 (Function.update x i w)) ψ h -
          blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h| ≤ 3 * t := by
        simpa only [t, mul_assoc] using h2
      rw [hsub, mul_assoc, ← show t = (n : ℝ)⁻¹ * shiftModulus ψ (h⁻¹ • (x i - w)) from rfl]
      calc |_ - _| ≤ _ := abs_sub _ _
        _ ≤ t + 3 * t := add_le_add h1 h2'
        _ ≤ 6 * t := by linarith)
    (fun x y j w ↦ by
      have h1 := abs_blurredTvDist_emp_update_right_sub hn1 hm1 hψ hh x y j w
      have h2 := abs_blurredTvDist_splitEmp_update_sub hm hψ hh y j w
      have hsub : G (x, Function.update y j w) - G (x, y) =
          (blurredTvDist (empMeasure x) (empMeasure (Function.update y j w)) ψ h -
            blurredTvDist (empMeasure x) (empMeasure y) ψ h) -
          (blurredTvDist (splitEmpMeasure1 (Function.update y j w))
              (splitEmpMeasure2 (Function.update y j w)) ψ h -
            blurredTvDist (splitEmpMeasure1 y) (splitEmpMeasure2 y) ψ h) := by dsimp only [G]; ring
      set t : ℝ := (m : ℝ)⁻¹ * shiftModulus ψ (h⁻¹ • (y j - w))
      have ht : 0 ≤ t := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (shiftModulus_nonneg _ _)
      have h2' : |blurredTvDist (splitEmpMeasure1 (Function.update y j w))
            (splitEmpMeasure2 (Function.update y j w)) ψ h -
          blurredTvDist (splitEmpMeasure1 y) (splitEmpMeasure2 y) ψ h| ≤ 3 * t := by
        simpa only [t, mul_assoc] using h2
      rw [hsub, mul_assoc, ← show t = (m : ℝ)⁻¹ * shiftModulus ψ (h⁻¹ • (y j - w)) from rfl]
      calc |_ - _| ≤ _ := abs_sub _ _
        _ ≤ t + 3 * t := add_le_add h1 h2'
        _ ≤ 6 * t := by linarith)
  simpa only [G, show ∀ a b : ℝ, 6 * a ^ 2 / (3 * b) = 2 * a ^ 2 / b from fun a b ↦ by ring]
    using hmain

end LemmaBernstein

/-! ### 3. `lem:Sigma_concentration`: Variance Proxy Concentration via U-Statistic Peeling -/

section LemmaSigmaConcentration

private lemma card_perm_pair_eq {n : ℕ} (a b : Fin n) (hab : a ≠ b) (u v : Fin n) (huv : u ≠ v) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ a = u ∧ σ b = v).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ a = a ∧ σ b = b).card := by
  let π₁ : Equiv.Perm (Fin n) := Equiv.swap a u
  have hπ₁a : π₁ a = u := Equiv.swap_apply_left a u
  have hπ₁b : π₁ b ≠ u := fun h ↦ hab (π₁.injective (hπ₁a.trans h.symm))
  let π : Equiv.Perm (Fin n) := Equiv.swap (π₁ b) v * π₁
  have hπa : π a = u := by
    dsimp only [π]
    rw [Equiv.Perm.coe_mul, Function.comp_apply, hπ₁a,
      Equiv.swap_apply_of_ne_of_ne hπ₁b.symm huv]
  have hπb : π b = v := by
    dsimp only [π]; rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
  refine Finset.card_bij (fun σ _ ↦ π⁻¹ * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact ⟨by simp [Equiv.Perm.coe_mul, hσ.1, ← hπa], by simp [Equiv.Perm.coe_mul, hσ.2, ← hπb]⟩
  · intro _ _ _ _ h; exact mul_left_cancel h
  · intro σ' hσ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ'
    refine ⟨π * σ', ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by simp [Equiv.Perm.coe_mul, hσ'.1, hπa], by simp [Equiv.Perm.coe_mul, hσ'.2, hπb]⟩

private lemma perm_avg_pair_eq {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) (hab : a ≠ b)
    (g : Fin n → Fin n → ℝ) (hg : ∀ i j, g i j = g j i) :
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), g (σ a) (σ b) =
      ((Nat.choose n 2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, g i j := by
  let off : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag
  let C : ℕ := (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ a = a ∧ σ b = b).card
  have hfib : ∀ p ∈ off, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ (σ a, σ b) = p).card =
      C := fun p hp ↦ by
    rw [Finset.mem_offDiag] at hp
    simpa [Prod.ext_iff] using card_perm_pair_eq a b hab p.1 p.2 hp.2.2
  have hmap : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), (σ a, σ b) ∈ off := fun σ _ ↦
    Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, fun h ↦ hab (σ.injective h)⟩
  have hsum : ∑ σ : Equiv.Perm (Fin n), g (σ a) (σ b) = (C : ℝ) * ∑ p ∈ off, g p.1 p.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) ↦ (σ a, σ b)) hmap]
    have hterm : ∀ p ∈ off,
        (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))) with (σ a, σ b) = p, g (σ a) (σ b)) =
          (C : ℝ) * g p.1 p.2 := fun p hp ↦ by
      have hcon :
          ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))) with (σ a, σ b) = p, g (σ a) (σ b) =
            ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))) with (σ a, σ b) = p,
              g p.1 p.2 :=
        Finset.sum_congr rfl fun σ hσ ↦
          congrArg (fun q : Fin n × Fin n ↦ g q.1 q.2) (Finset.mem_filter.1 hσ).2
      rw [hcon, Finset.sum_const, nsmul_eq_mul, hfib p hp]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hcard : Fintype.card (Equiv.Perm (Fin n)) = C * off.card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := fun σ : Equiv.Perm (Fin n) ↦ (σ a, σ b)) hmap
    change (Finset.univ : Finset (Equiv.Perm (Fin n))).card = _
    rw [h1, Finset.sum_congr rfl fun p hp ↦ hfib p hp, Finset.sum_const, smul_eq_mul, mul_comm]
  have hoff_card : off.card = 2 * Nat.choose n 2 := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right,
      show n * n - n = n * (n - 1) by rw [Nat.mul_sub_left_distrib, mul_one],
      Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have hC_pos : (0 : ℝ) < C := by
    have hp : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
    rw [hcard] at hp
    exact Nat.cast_pos.2 (Nat.pos_of_mul_pos_right hp)
  have hoff_sum : ∑ p ∈ off, g p.1 p.2 = 2 * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, g i j := by
    have hsplit : off =
        (Finset.univ.sigma fun i : Fin n ↦ Finset.Ioi i).image (fun p ↦ (p.1, p.2)) ∪
        (Finset.univ.sigma fun i : Fin n ↦ Finset.Ioi i).image (fun p ↦ (p.2, p.1)) := by
      ext ⟨x, y⟩
      simp only [off, Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, Finset.mem_sigma, Finset.mem_Ioi, Sigma.exists]
      constructor
      · intro hxy; rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact Or.inl ⟨x, y, hlt, rfl⟩
        · exact Or.inr ⟨y, x, hgt, rfl⟩
      · rintro (⟨_, _, hlt, heq⟩ | ⟨_, _, hlt, heq⟩) <;> cases heq <;> [exact hlt.ne; exact hlt.ne']
    have hdisj : Disjoint
        ((Finset.univ.sigma fun i : Fin n ↦ Finset.Ioi i).image (fun p ↦ (p.1, p.2)))
        ((Finset.univ.sigma fun i : Fin n ↦ Finset.Ioi i).image (fun p ↦ (p.2, p.1))) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and,
        Sigma.exists] at h1 h2
      rcases h1 with ⟨_, _, h1, h1eq⟩; rcases h2 with ⟨_, _, h2, h2eq⟩
      cases h1eq; cases h2eq; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image, Finset.sum_image, Finset.sum_sigma']
    · rw [show (∑ x ∈ Finset.univ.sigma fun i : Fin n ↦ Finset.Ioi i, g x.snd x.fst) =
          ∑ x ∈ Finset.univ.sigma fun i : Fin n ↦ Finset.Ioi i, g x.fst x.snd from
        Finset.sum_congr rfl fun x _ ↦ hg x.snd x.fst]
      ring
    · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ heq; cases heq; rfl
    · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ heq; cases heq; rfl
  have hc_pos : (0 : ℝ) < (Nat.choose n 2 : ℕ) := Nat.cast_pos.2 (Nat.choose_pos hn)
  rw [hsum, hoff_sum, hcard, hoff_card]
  push_cast
  field_simp [hC_pos.ne', hc_pos.ne']

private lemma pairUStat_eq_perm_avg {d n : ℕ} (hn : 4 ≤ n)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) (h : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    pairUStat ψ h x = (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin n), ((n / 2 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n / 2),
        shiftModulus ψ (h⁻¹ • (x (σ ⟨2 * j.1, by omega⟩) -
          x (σ ⟨2 * j.1 + 1, by omega⟩))) ^ 2 := by
  set k : ℕ := n / 2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hinner : ∀ j : Fin k,
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n),
          shiftModulus ψ (h⁻¹ • (x (σ ⟨2 * j.1, by omega⟩) -
            x (σ ⟨2 * j.1 + 1, by omega⟩))) ^ 2 = pairUStat ψ h x := fun j ↦ by
    have hab : (⟨2 * j.1, by omega⟩ : Fin n) ≠ ⟨2 * j.1 + 1, by omega⟩ := by simp [Fin.ext_iff]
    have hg_symm : ∀ a b : Fin n,
        shiftModulus ψ (h⁻¹ • (x a - x b)) ^ 2 = shiftModulus ψ (h⁻¹ • (x b - x a)) ^ 2 :=
      fun a b ↦ by rw [← shiftModulus_neg hψ (h⁻¹ • (x a - x b)), ← smul_neg, neg_sub]
    rw [perm_avg_pair_eq (by omega) _ _ hab (fun a b ↦ shiftModulus ψ (h⁻¹ • (x a - x b)) ^ 2)
      hg_symm, pairUStat_def]
  calc pairUStat ψ h x
      = (k : ℝ)⁻¹ * ∑ _j : Fin k, pairUStat ψ h x := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hk_pos.ne']
    _ = (k : ℝ)⁻¹ * ∑ j : Fin k, (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin n), shiftModulus ψ (h⁻¹ • (x (σ ⟨2 * j.1, by omega⟩) -
            x (σ ⟨2 * j.1 + 1, by omega⟩))) ^ 2 := by
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ (hinner j).symm
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin n), (k : ℝ)⁻¹ * ∑ j : Fin k,
            shiftModulus ψ (h⁻¹ • (x (σ ⟨2 * j.1, by omega⟩) -
              x (σ ⟨2 * j.1 + 1, by omega⟩))) ^ 2 := by
        simp_rw [← Finset.mul_sum]; rw [Finset.sum_comm, mul_left_comm]

private lemma measurePreserving_disjoint_pairs {E : Type*} [MeasurableSpace E]
    {n : ℕ} (R : Measure E) [IsProbabilityMeasure R] :
    MeasurePreserving
      (fun (z : Fin n → E) (j : Fin (n / 2)) ↦
        (z ⟨2 * j.1, by omega⟩, z ⟨2 * j.1 + 1, by omega⟩))
      (iidLaw n R) (Measure.pi fun _ : Fin (n / 2) ↦ R.prod R) := by
  set k : ℕ := n / 2
  let emb : ((j : Fin k) × Fin 2) ↪ Fin n :=
    ⟨fun ⟨j, t⟩ ↦ ⟨2 * j.1 + t.1, by omega⟩, by
      rintro ⟨j1, t1⟩ ⟨j2, t2⟩ h; simp only [Fin.ext_iff] at h
      have hj : j1 = j2 := Fin.ext (by omega); subst hj
      have ht : t1 = t2 := Fin.ext (by omega); subst ht; rfl⟩
  have h1 : MeasurePreserving (fun (z : Fin n → E) (p : (j : Fin k) × Fin 2) ↦ z (emb p))
      (iidLaw n R) (Measure.pi fun _ : (j : Fin k) × Fin 2 ↦ R) := by
    rw [iidLaw_def]
    exact TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ R) emb
  have h2 : MeasurePreserving (MeasurableEquiv.piCurry (fun _ _ ↦ E))
      (Measure.pi fun _ : (j : Fin k) × Fin 2 ↦ R)
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin 2 ↦ R) :=
    TauCeti.measurePreserving_piCurry (fun (_ : Fin k) (_ : Fin 2) ↦ R)
  have h3 : MeasurePreserving
      (fun (f : Fin k → Fin 2 → E) (j : Fin k) ↦ MeasurableEquiv.finTwoArrow (f j))
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin 2 ↦ R)
      (Measure.pi fun _ : Fin k ↦ R.prod R) :=
    MeasureTheory.measurePreserving_pi (fun _ : Fin k ↦ Measure.pi fun _ : Fin 2 ↦ R)
      (fun _ : Fin k ↦ R.prod R) (fun _ ↦ measurePreserving_finTwoArrow R)
  convert (h3.comp h2).comp h1 using 1
  funext z j
  rfl

private lemma uStat_quad_step {μ U r2 : ℝ} {n k : ℕ} (hn : 4 ≤ n) (hk : k = n / 2)
    (hμ : 0 ≤ μ) (hU : 0 ≤ U) (hr2 : 0 ≤ r2)
    (hle : μ - U ≤ √(2 * (μ / k)) * r2 + (2 / (3 * k)) * r2 ^ 2) :
    μ - U ≤ √(8 * U / n) * r2 + 10 / (n : ℝ) * r2 ^ 2 := by
  subst hk
  have hk_pos : (0 : ℝ) < (n / 2 : ℕ) := Nat.cast_pos.2 (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hk_inv : ((n / 2 : ℕ) : ℝ)⁻¹ ≤ (5 / 2 : ℝ) * (n : ℝ)⁻¹ := by
    have h2n : 2 * (n : ℝ) ≤ 5 * ((n / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * n ≤ 5 * (n / 2))
    rw [inv_le_iff_one_le_mul₀ hk_pos]
    calc (1 : ℝ) = (2 * (n : ℝ)) * (2 * (n : ℝ))⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
      _ ≤ (5 * ((n / 2 : ℕ) : ℝ)) * (2 * (n : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right h2n (by positivity)
      _ = (5 / 2 : ℝ) * (n : ℝ)⁻¹ * ((n / 2 : ℕ) : ℝ) := by ring
  set sx : ℝ := √μ
  set sy : ℝ := √U
  set s : ℝ := r2 / √n
  have hs_nn : 0 ≤ s := by positivity
  have hs_sq : s ^ 2 = r2 ^ 2 / n := by dsimp only [s]; rw [div_pow, Real.sq_sqrt hn_pos.le]
  have hterm1 : √(2 * (μ / (n / 2 : ℕ))) * r2 ≤ √5 * s * sx := by
    have h2v : 2 * (μ / (n / 2 : ℕ)) ≤ 5 * μ / n := by
      calc 2 * (μ / (n / 2 : ℕ)) = 2 * μ * ((n / 2 : ℕ) : ℝ)⁻¹ := by ring
        _ ≤ 2 * μ * ((5 / 2 : ℝ) * (n : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hk_inv (by positivity)
        _ = 5 * μ / n := by ring
    have h5 : √(5 * μ / n) * r2 = √5 * s * sx := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]; dsimp only [s, sx]; ring
    rw [← h5]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h2v) hr2
  have hterm2 : (2 / (3 * (n / 2 : ℕ))) * r2 ^ 2 ≤ (5 / 3 : ℝ) * s ^ 2 := by
    rw [hs_sq]
    calc (2 / (3 * (n / 2 : ℕ))) * r2 ^ 2 = (2 / 3 : ℝ) * ((n / 2 : ℕ) : ℝ)⁻¹ * r2 ^ 2 := by ring
      _ ≤ (2 / 3 : ℝ) * ((5 / 2 : ℝ) * (n : ℝ)⁻¹) * r2 ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_inv (by norm_num)) (sq_nonneg _)
      _ = (5 / 3 : ℝ) * (r2 ^ 2 / n) := by ring
  have hquad : sx ^ 2 - sy ^ 2 ≤ √5 * s * sx + (5 / 3 : ℝ) * s ^ 2 := by
    rw [Real.sq_sqrt hμ, Real.sq_sqrt hU]; linarith
  have h5sq : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq_comp : (sx - √5 / 2 * s) ^ 2 ≤ (sy + 2 * s) ^ 2 := by
    have hid1 : (sx - √5 / 2 * s) ^ 2 = sx ^ 2 - √5 * s * sx + 5 / 4 * s ^ 2 := by
      nlinarith [h5sq]
    have hid2 : (sy + 2 * s) ^ 2 = sy ^ 2 + 4 * sy * s + 4 * s ^ 2 := by ring
    have hsys : 0 ≤ 4 * sy * s := by positivity
    nlinarith [sq_nonneg s]
  have hx_le : sx ≤ sy + (√5 / 2 + 2) * s := by
    have hsub : sx - √5 / 2 * s ≤ sy + 2 * s := by
      nlinarith [sq_nonneg (sx - √5 / 2 * s), sq_nonneg (sy + 2 * s),
        show 0 ≤ sy + 2 * s by positivity]
    linarith
  have hback : sx ^ 2 - sy ^ 2 ≤ √5 * s * sy + (5 / 2 + 2 * √5 + 5 / 3) * s ^ 2 := by
    have := mul_le_mul_of_nonneg_left hx_le (show 0 ≤ √5 * s by positivity)
    nlinarith [h5sq]
  have hfinal1 : √5 * s * sy ≤ √(8 * U / n) * r2 := by
    have h8eq : √8 * s * sy = √(8 * U / n) * r2 := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]; dsimp only [s, sy]; ring
    rw [← h8eq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num)) hs_nn) (Real.sqrt_nonneg _)
  have hfinal2 : (5 / 2 + 2 * √5 + 5 / 3) * s ^ 2 ≤ 10 / (n : ℝ) * r2 ^ 2 := by
    rw [hs_sq]
    have h5le : √5 ≤ 5 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    calc (5 / 2 + 2 * √5 + 5 / 3) * (r2 ^ 2 / n) ≤ 10 * (r2 ^ 2 / n) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 10 / (n : ℝ) * r2 ^ 2 := by ring
  have hμU : μ - U = sx ^ 2 - sy ^ 2 := by rw [Real.sq_sqrt hμ, Real.sq_sqrt hU]
  linarith

private lemma pairUStat_concentration_oneSample {d n : ℕ} (hn : 4 ≤ n)
    (R : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure R]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    (iidLaw n R).real {x | (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        shiftModulus ψ (h⁻¹ • (q.1 - q.2)) ^ 2 ∂(R.prod R)) - pairUStat ψ h x >
      √(8 * pairUStat ψ h x / n) * r2Const α + 10 / (n : ℝ) * r2Const α ^ 2} ≤ α / 4 := by
  let E := EuclideanSpace ℝ (Fin d)
  let g2 : E × E → ℝ := fun q ↦ shiftModulus ψ (h⁻¹ • (q.1 - q.2)) ^ 2
  have hg2_meas : Measurable g2 :=
    ((measurable_shiftModulus hψ).comp ((continuous_const_smul h⁻¹).measurable.comp
      (measurable_fst.sub measurable_snd))).pow_const 2
  have hg2_bdd : ∀ q : E × E, 0 ≤ g2 q ∧ g2 q ≤ 1 := fun q ↦ by
    have h0 := shiftModulus_nonneg ψ (h⁻¹ • (q.1 - q.2))
    have h1 := shiftModulus_le_one hψ (h⁻¹ • (q.1 - q.2))
    exact ⟨sq_nonneg _, by nlinarith⟩
  set μg : ℝ := ∫ q : E × E, g2 q ∂(R.prod R)
  have hμg_nn : 0 ≤ μg := integral_nonneg fun q ↦ (hg2_bdd q).1
  rcases eq_or_lt_of_le hμg_nn with hμ0 | hμ_pos
  · have hempty : {x : Fin n → E | μg - pairUStat ψ h x >
        √(8 * pairUStat ψ h x / n) * r2Const α + 10 / (n : ℝ) * r2Const α ^ 2} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have := pairUStat_nonneg ψ h x
      have := r2Const_nonneg α
      linarith [show 0 ≤ √(8 * pairUStat ψ h x / n) * r2Const α + 10 / (n : ℝ) * r2Const α ^ 2 by
        positivity]
    rw [hempty, measureReal_empty]; positivity
  · set k : ℕ := n / 2
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    let Φ : (Fin n → E) → (Fin k → E × E) := fun z j ↦
      (z ⟨2 * j.1, by omega⟩, z ⟨2 * j.1 + 1, by omega⟩)
    let V : (Fin n → E) → ℝ := fun z ↦ (k : ℝ)⁻¹ * ∑ j : Fin k, g2 (Φ z j)
    have hΦ_meas : Measurable Φ := measurable_pi_iff.2 fun j ↦
      (measurable_pi_apply (⟨2 * j.1, by omega⟩ : Fin n)).prodMk
        (measurable_pi_apply (⟨2 * j.1 + 1, by omega⟩ : Fin n))
    have hV_meas : Measurable V :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
        hg2_meas.comp ((measurable_pi_apply j).comp hΦ_meas))
    have hV_bdd : ∀ z, 0 ≤ V z ∧ V z ≤ 1 := fun z ↦
      ⟨mul_nonneg (inv_nonneg.2 hk_pos.le) (Finset.sum_nonneg fun j _ ↦ (hg2_bdd _).1), by
        calc V z ≤ (k : ℝ)⁻¹ * ∑ _j : Fin k, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (hg2_bdd _).2)
                (inv_nonneg.2 hk_pos.le)
          _ = 1 := by simp [hk_pos.ne']⟩
    have hmp_pairs := measurePreserving_disjoint_pairs R (n := n)
    have hg_int : Integrable g2 (R.prod R) :=
      (integrable_const (1 : ℝ)).mono' hg2_meas.aestronglyMeasurable
        (ae_of_all _ fun q ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg2_bdd q).1]; exact (hg2_bdd q).2)
    have hμg_le : μg ≤ 1 := by
      simpa using integral_mono hg_int (integrable_const (1 : ℝ)) fun q ↦ (hg2_bdd q).2
    let Y : E × E → ℝ := fun q ↦ (k : ℝ)⁻¹ * (μg - g2 q)
    have hY_meas : Measurable Y := measurable_const.mul (measurable_const.sub hg2_meas)
    have hY_bdd : ∀ q, |Y q| ≤ (k : ℝ)⁻¹ := fun q ↦ by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hk_pos.le)]
      exact mul_le_of_le_one_right (inv_nonneg.2 hk_pos.le)
        (abs_le.2 ⟨by linarith [(hg2_bdd q).2], by linarith [(hg2_bdd q).1]⟩)
    have hY_lp : MemLp Y 2 (R.prod R) :=
      MemLp.of_bound hY_meas.aestronglyMeasurable (k : ℝ)⁻¹ (ae_of_all _ fun q ↦ by
        simpa only [Real.norm_eq_abs] using hY_bdd q)
    have hY_mean : (R.prod R)[Y] = 0 := by
      dsimp only [Y]
      rw [integral_const_mul, integral_sub (integrable_const μg) hg_int, integral_const,
        probReal_univ, smul_eq_mul, one_mul]
      simp [μg]
    have hY_sq : ∫ q, Y q ^ 2 ∂(R.prod R) ≤ (k : ℝ)⁻¹ ^ 2 * μg := by
      have hg2_int : Integrable (fun q : E × E ↦ g2 q ^ 2) (R.prod R) :=
        (integrable_const (1 : ℝ)).mono' (hg2_meas.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun q ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have := (hg2_bdd q).1; have := (hg2_bdd q).2; nlinarith)
      have hvar_g : ∫ q, (μg - g2 q) ^ 2 ∂(R.prod R) ≤ μg := by
        have hsub : (fun q : E × E ↦ (μg - g2 q) ^ 2) =
            fun q ↦ (μg ^ 2 - 2 * μg * g2 q) + g2 q ^ 2 := by ext q; ring
        have hsub_int : Integrable (fun q : E × E ↦ μg ^ 2 - 2 * μg * g2 q) (R.prod R) :=
          (integrable_const (μg ^ 2)).sub (hg_int.const_mul (2 * μg))
        have h1 : ∫ q, ((μg ^ 2 - 2 * μg * g2 q) + g2 q ^ 2) ∂(R.prod R) =
            μg ^ 2 - 2 * μg * μg + ∫ q, g2 q ^ 2 ∂(R.prod R) := by
          rw [integral_add hsub_int hg2_int,
            integral_sub (integrable_const (μg ^ 2)) (hg_int.const_mul (2 * μg)),
            integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
        have hg2_le : ∫ q, g2 q ^ 2 ∂(R.prod R) ≤ μg := integral_mono hg2_int hg_int fun q ↦ by
          have := (hg2_bdd q).1; have := (hg2_bdd q).2; nlinarith
        rw [hsub, h1]
        nlinarith [sq_nonneg μg]
      rw [show (fun q : E × E ↦ Y q ^ 2) = fun q ↦ (k : ℝ)⁻¹ ^ 2 * (μg - g2 q) ^ 2 from
        funext fun q ↦ by dsimp only [Y]; ring, integral_const_mul]
      exact mul_le_mul_of_nonneg_left hvar_g (sq_nonneg _)
    set r2 : ℝ := r2Const α
    have hr2_pos : 0 < r2 := r2Const_pos hα0 hα1
    have hr2_sq : r2 ^ 2 = Real.log (16 / α) := r2Const_sq hα0 (by linarith)
    set v : ℝ := μg / k
    set b : ℝ := (k : ℝ)⁻¹
    have hv_pos : 0 < v := div_pos hμ_pos hk_pos
    have hb_pos : 0 < b := inv_pos.2 hk_pos
    set ε : ℝ := √(2 * v) * r2 + (2 / 3 : ℝ) * b * r2 ^ 2
    have hε_pos : 0 < ε := by positivity
    set u : ℝ := b * ε / v
    set t : ℝ := Real.log (1 + u) / b
    have ht_nn : 0 ≤ t :=
      div_nonneg (Real.log_nonneg (by linarith [show 0 ≤ u by positivity])) hb_pos.le
    have hLHS_int : Integrable (fun x ↦ Real.exp (t * (μg - pairUStat ψ h x))) (iidLaw n R) :=
      integrable_exp_mul_of_mem_Icc (a := -1) (b := 1)
        ((measurable_const.sub (measurable_pairUStat hψ h)).aemeasurable)
        (ae_of_all _ fun x ↦ ⟨by linarith [hμg_nn, pairUStat_le_one hψ h x],
          by linarith [hμg_le, pairUStat_nonneg ψ h x]⟩)
    have hmgf_bound : mgf (fun x ↦ μg - pairUStat ψ h x) (iidLaw n R) t ≤
        Real.exp ((v / b ^ 2) * bennettPhi (t * b)) := by
      let M : ℕ := Fintype.card (Equiv.Perm (Fin n))
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 Fintype.card_pos
      have hpt_jensen : ∀ x : Fin n → E,
          Real.exp (t * (μg - pairUStat ψ h x)) ≤
            (M : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), Real.exp (t * (μg - V (x ∘ σ))) := fun x ↦ by
        have hpair_eq : pairUStat ψ h x = (M : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), V (x ∘ σ) :=
          pairUStat_eq_perm_avg hn hψ h x
        have havg : t * (μg - pairUStat ψ h x) =
            ∑ σ : Equiv.Perm (Fin n), (M : ℝ)⁻¹ • (t * (μg - V (x ∘ σ))) := by
          rw [hpair_eq]
          simp only [smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          have hMc : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = M := rfl
          rw [hMc]
          field_simp [hM_pos.ne']
        rw [havg]
        simpa [smul_eq_mul, ← Finset.mul_sum] using convexOn_exp.map_sum_le (t := Finset.univ)
          (w := fun _ : Equiv.Perm (Fin n) ↦ (M : ℝ)⁻¹) (p := fun σ ↦ t * (μg - V (x ∘ σ)))
          (fun _ _ ↦ inv_nonneg.2 hM_pos.le)
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              exact mul_inv_cancel₀ hM_pos.ne')
          (fun _ _ ↦ Set.mem_univ _)
      have hperm_mp : ∀ σ : Equiv.Perm (Fin n),
          MeasurePreserving (fun x : Fin n → E ↦ x ∘ σ) (iidLaw n R) (iidLaw n R) := fun σ ↦ by
        rw [iidLaw_def]; exact (measurePreserving_piCongrLeft (fun _ : Fin n ↦ R) σ).symm _
      have hexp_int : ∀ σ : Equiv.Perm (Fin n),
          Integrable (fun x ↦ Real.exp (t * (μg - V (x ∘ σ)))) (iidLaw n R) := fun σ ↦
        integrable_exp_mul_of_mem_Icc (a := -1) (b := 1)
          ((measurable_const.sub (hV_meas.comp
            (MeasurableEquiv.piCongrLeft (fun _ ↦ E) σ).symm.measurable)).aemeasurable)
          (ae_of_all _ fun x ↦
            ⟨by linarith [hμg_nn, (hV_bdd (x ∘ σ)).2], by linarith [hμg_le, (hV_bdd (x ∘ σ)).1]⟩)
      have hperm_int : ∀ σ : Equiv.Perm (Fin n),
          ∫ x, Real.exp (t * (μg - V (x ∘ σ))) ∂iidLaw n R =
            ∫ z, Real.exp (t * (μg - V z)) ∂iidLaw n R := fun σ ↦ by
        have hfm : AEStronglyMeasurable (fun z : Fin n → E ↦ Real.exp (t * (μg - V z)))
            (Measure.map (fun x : Fin n → E ↦ x ∘ σ) (iidLaw n R)) := by
          rw [(hperm_mp σ).map_eq]
          exact ((measurable_const.sub hV_meas).const_mul t).exp.aestronglyMeasurable
        rw [← integral_map (hperm_mp σ).aemeasurable hfm, (hperm_mp σ).map_eq]
      have h1 : mgf (fun x ↦ μg - pairUStat ψ h x) (iidLaw n R) t ≤
          ∫ z, Real.exp (t * (μg - V z)) ∂iidLaw n R := by
        calc mgf (fun x ↦ μg - pairUStat ψ h x) (iidLaw n R) t
            ≤ ∫ x, (M : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
                Real.exp (t * (μg - V (x ∘ σ))) ∂iidLaw n R :=
              integral_mono hLHS_int
                ((MeasureTheory.integrable_finsetSum _ fun σ _ ↦ hexp_int σ).const_mul _)
                hpt_jensen
          _ = (M : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
                ∫ x, Real.exp (t * (μg - V (x ∘ σ))) ∂iidLaw n R := by
              rw [integral_const_mul,
                MeasureTheory.integral_finsetSum _ fun σ _ ↦ hexp_int σ]
          _ = ∫ z, Real.exp (t * (μg - V z)) ∂iidLaw n R := by
              simp_rw [hperm_int, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              exact inv_mul_cancel_left₀ hM_pos.ne' _
      have hV_sub : ∀ z : Fin n → E,
          Real.exp (t * (μg - V z)) = ∏ j : Fin k, Real.exp (t * Y (Φ z j)) := fun z ↦ by
        rw [← Real.exp_sum]; congr 1
        have hsum_y : ∑ j : Fin k, t * Y (Φ z j) =
            t * ((k : ℝ)⁻¹ * ∑ j : Fin k, (μg - g2 (Φ z j))) := by
          dsimp only [Y]; rw [← Finset.mul_sum, ← Finset.mul_sum]
        rw [hsum_y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub]
        dsimp only [V]; field_simp [hk_pos.ne']
      have h2 : ∫ z, Real.exp (t * (μg - V z)) ∂iidLaw n R = (mgf Y (R.prod R) t) ^ k := by
        have hfm : AEStronglyMeasurable
            (fun w : Fin k → E × E ↦ ∏ j : Fin k, Real.exp (t * Y (w j)))
            (Measure.map Φ (iidLaw n R)) := by
          rw [hmp_pairs.map_eq]
          exact (Finset.measurable_prod Finset.univ fun j _ ↦
            ((measurable_const.mul hY_meas).exp).comp (measurable_pi_apply j)).aestronglyMeasurable
        simp_rw [hV_sub]
        rw [← integral_map hmp_pairs.aemeasurable hfm, hmp_pairs.map_eq,
          MeasureTheory.integral_fintype_prod_eq_pow (fun q : E × E ↦ Real.exp (t * Y q)),
          Fintype.card_fin]
        rfl
      have hY_mgf := mgf_le_exp_bennettPhi_of_ae_le hY_lp hY_mean
        (ae_of_all _ fun q ↦ (le_abs_self _).trans (hY_bdd q)) hb_pos ht_nn
      have hY_mgf2 : mgf Y (R.prod R) t ≤ Real.exp (μg * bennettPhi (t * b)) := by
        refine hY_mgf.trans (Real.exp_le_exp.2 ?_)
        have hk_nn : 0 ≤ bennettPhi (t * b) / b ^ 2 :=
          div_nonneg (bennettPhi_nonneg _) (sq_nonneg _)
        calc (bennettPhi (t * b) / b ^ 2) * ∫ q, Y q ^ 2 ∂(R.prod R)
            ≤ (bennettPhi (t * b) / b ^ 2) * (b ^ 2 * μg) := mul_le_mul_of_nonneg_left hY_sq hk_nn
          _ = μg * bennettPhi (t * b) := by field_simp [hb_pos.ne']
      calc mgf (fun x ↦ μg - pairUStat ψ h x) (iidLaw n R) t
          ≤ (mgf Y (R.prod R) t) ^ k := h1.trans_eq h2
        _ ≤ (Real.exp (μg * bennettPhi (t * b))) ^ k := pow_le_pow_left₀ mgf_nonneg hY_mgf2 k
        _ = Real.exp ((v / b ^ 2) * bennettPhi (t * b)) := by
            rw [← Real.exp_nat_mul]; congr 1; dsimp only [v, b]; field_simp [hk_pos.ne']
    have htail_ben : (iidLaw n R).real {x | ε ≤ μg - pairUStat ψ h x} ≤
        Real.exp (-(v / b ^ 2) * bennettRate u) := by
      calc (iidLaw n R).real {x | ε ≤ μg - pairUStat ψ h x}
          ≤ Real.exp (-t * ε) * mgf (fun x ↦ μg - pairUStat ψ h x) (iidLaw n R) t :=
            measure_ge_le_exp_mul_mgf ε ht_nn hLHS_int
        _ ≤ Real.exp (-t * ε) * Real.exp ((v / b ^ 2) * bennettPhi (t * b)) :=
            mul_le_mul_of_nonneg_left hmgf_bound (Real.exp_nonneg _)
        _ = Real.exp (-(v / b ^ 2) * bennettRate u) := by
            rw [← Real.exp_add]; congr 1
            have htb : t * b = Real.log (1 + u) := div_mul_cancel₀ _ hb_pos.ne'
            have hte : t * ε = (v / b ^ 2) * (Real.log (1 + u) * u) := by
              dsimp only [t, u]; field_simp [hb_pos.ne', hv_pos.ne']
            have hdual :=
              mul_sub_bennettPhi_log_one_add (u := u) (by linarith [show 0 ≤ u by positivity])
            rw [htb, neg_mul, hte, ← hdual]; ring
    have htail_bern : (iidLaw n R).real {x | ε ≤ μg - pairUStat ψ h x} ≤ α / 4 := by
      have h1 := htail_ben.trans
        (exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv_pos hε_pos.le)
      have hnum_ge : r2 ^ 2 * (2 * (v + b * ε / 3)) ≤ ε ^ 2 := by
        have hid : ε ^ 2 - r2 ^ 2 * (2 * (v + b * ε / 3)) =
            (√(2 * v) ^ 2 - 2 * v) * r2 ^ 2 + (2 / 3 : ℝ) * √(2 * v) * b * r2 ^ 3 := by
          dsimp only [ε]; ring
        rw [Real.sq_sqrt (by positivity), sub_self, zero_mul, zero_add] at hid
        have hnn : 0 ≤ (2 / 3 : ℝ) * √(2 * v) * b * r2 ^ 3 := by positivity
        linarith
      have hexp_le : -ε ^ 2 / (2 * (v + b * ε / 3)) ≤ -Real.log (16 / α) := by
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity), ← hr2_sq]
        exact hnum_ge
      calc (iidLaw n R).real {x | ε ≤ μg - pairUStat ψ h x}
          ≤ Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) := h1
        _ ≤ Real.exp (-Real.log (16 / α)) := Real.exp_le_exp.2 hexp_le
        _ = α / 16 := by rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hα0), inv_div]
        _ ≤ α / 4 := by linarith
    have hset_sub : {x : Fin n → E | μg - pairUStat ψ h x >
        √(8 * pairUStat ψ h x / n) * r2 + 10 / (n : ℝ) * r2 ^ 2} ⊆
        {x : Fin n → E | ε ≤ μg - pairUStat ψ h x} := fun x hx ↦ by
      rw [Set.mem_ofPred_eq] at hx ⊢
      by_contra hnot
      have hle_u : μg - pairUStat ψ h x ≤ √(2 * (μg / k)) * r2 + (2 / (3 * k)) * r2 ^ 2 := by
        have h1 := (lt_of_not_ge hnot).le
        dsimp only [ε, v, b] at h1
        linarith [show (2 / 3 : ℝ) * (k : ℝ)⁻¹ * r2 ^ 2 = 2 / (3 * k) * r2 ^ 2 by ring]
      have hcontrad := uStat_quad_step hn (rfl : k = n / 2) hμg_nn (pairUStat_nonneg ψ h x)
        hr2_pos.le hle_u
      linarith
    exact (measureReal_mono hset_sub).trans htail_bern

private lemma uStat_scaled_diff_le {μ U U' r2 n mmin : ℝ} (hn_pos : 0 < n)
    (hmin_n : n⁻¹ ≤ mmin⁻¹) (hr2 : 0 ≤ r2) (hU'_eq : U' = n⁻¹ * U)
    (hp : μ - U ≤ √(8 * U / n) * r2 + 10 / n * r2 ^ 2) :
    n⁻¹ * (μ - U) ≤ mmin⁻¹ * √(8 * U') * r2 + 10 * mmin⁻¹ ^ 2 * r2 ^ 2 := by
  have h8 : 8 * U / n = 8 * U' := by rw [hU'_eq]; ring
  calc n⁻¹ * (μ - U)
      ≤ n⁻¹ * (√(8 * U / n) * r2 + 10 / n * r2 ^ 2) :=
        mul_le_mul_of_nonneg_left hp (inv_nonneg.2 hn_pos.le)
    _ = n⁻¹ * √(8 * U') * r2 + 10 * n⁻¹ ^ 2 * r2 ^ 2 := by rw [h8]; ring
    _ ≤ mmin⁻¹ * √(8 * U') * r2 + 10 * mmin⁻¹ ^ 2 * r2 ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmin_n
          (Real.sqrt_nonneg _)) hr2)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (inv_nonneg.2 hn_pos.le) hmin_n 2) (by norm_num)) (sq_nonneg _))

/-- **Lemma (`lem:Sigma_concentration`)**: with probability at least `1 - α / 2` under
`twoSampleLaw n m P Q`,
`√(popSigma P Q ψ h n m) ≤ √(empSigma ψ h p.1 p.2) + 2 * √5 / (min n m) * r2Const α`. -/
theorem lem_Sigma_concentration {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h α : ℝ} (_hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) :
    1 - α / 2 ≤ (twoSampleLaw n m P Q).real
      {p | √(popSigma P Q ψ h n m) ≤
        √(empSigma ψ h p.1 p.2) + 2 * √5 / (min n m : ℝ) * r2Const α} := by
  have hmin_pos : (0 : ℝ) < min (n : ℝ) (m : ℝ) := lt_min (Nat.cast_pos.2 hn) (Nat.cast_pos.2 hm)
  by_cases hsmall : n < 4 ∨ m < 4
  · have hmin_le : min (n : ℝ) (m : ℝ) ≤ 3 := by
      rcases hsmall with hn4 | hm4
      · exact (min_le_left _ _).trans (by exact_mod_cast (by omega : n ≤ 3))
      · exact (min_le_right _ _).trans (by exact_mod_cast (by omega : m ≤ 3))
    have hpop_le : popSigma P Q ψ h n m ≤ 2 / min (n : ℝ) m := by
      have h1 := popSigma_le P Q hψ h n m
      have hn_le : (n : ℝ)⁻¹ ≤ (min (n : ℝ) m)⁻¹ :=
        (inv_le_inv₀ (Nat.cast_pos.2 hn) hmin_pos).2 (min_le_left _ _)
      have hm_le : (m : ℝ)⁻¹ ≤ (min (n : ℝ) m)⁻¹ :=
        (inv_le_inv₀ (Nat.cast_pos.2 hm) hmin_pos).2 (min_le_right _ _)
      linarith [show (2 : ℝ) * (min (n : ℝ) m)⁻¹ = 2 / min (n : ℝ) m by ring]
    have hr2_sq : 2 < r2Const α ^ 2 := by
      rw [r2Const_sq hα0 (by linarith)]
      have hexp2 : Real.exp 2 < 16 := by
        have h1 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
        calc Real.exp 2 = Real.exp (1 + 1) := by ring_nf
          _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
          _ < 4 * 4 := mul_lt_mul' h1.le h1 (Real.exp_pos _).le (by norm_num)
          _ = 16 := by norm_num
      have h16 : (16 : ℝ) < 16 / α := (lt_div_iff₀ hα0).2 (by nlinarith)
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ < Real.log 16 := Real.log_lt_log (Real.exp_pos 2) hexp2
        _ < Real.log (16 / α) := Real.log_lt_log (by norm_num) h16
    have hpop_sq : popSigma P Q ψ h n m ≤ (2 * √5 / min (n : ℝ) m * r2Const α) ^ 2 := by
      have h5sq : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      rw [show (2 * √5 / min (n : ℝ) m * r2Const α) ^ 2 =
          20 * r2Const α ^ 2 / min (n : ℝ) m ^ 2 by rw [mul_pow, div_pow, mul_pow, h5sq]; ring]
      calc popSigma P Q ψ h n m ≤ 2 / min (n : ℝ) m := hpop_le
        _ = 2 * min (n : ℝ) m / min (n : ℝ) m ^ 2 := by field_simp [hmin_pos.ne']
        _ ≤ 6 / min (n : ℝ) m ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
        _ ≤ 20 * r2Const α ^ 2 / min (n : ℝ) m ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have hsqrt_le : √(popSigma P Q ψ h n m) ≤ 2 * √5 / min (n : ℝ) m * r2Const α :=
      Real.sqrt_le_iff.2 ⟨by positivity [r2Const_nonneg α], hpop_sq⟩
    have huniv : {p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) |
        √(popSigma P Q ψ h n m) ≤
          √(empSigma ψ h p.1 p.2) + 2 * √5 / (min n m : ℝ) * r2Const α} = Set.univ := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      linarith [Real.sqrt_nonneg (empSigma ψ h p.1 p.2)]
    rw [huniv, probReal_univ]; linarith
  · push Not at hsmall
    rcases hsmall with ⟨hn4, hm4⟩
    let E := EuclideanSpace ℝ (Fin d)
    set μP : ℝ := ∫ q : E × E, shiftModulus ψ (h⁻¹ • (q.1 - q.2)) ^ 2 ∂(P.prod P)
    set μQ : ℝ := ∫ q : E × E, shiftModulus ψ (h⁻¹ • (q.1 - q.2)) ^ 2 ∂(Q.prod Q)
    set r2 : ℝ := r2Const α
    let AP : Set (Fin n → E) := {x | μP - pairUStat ψ h x >
      √(8 * pairUStat ψ h x / n) * r2 + 10 / (n : ℝ) * r2 ^ 2}
    let AQ : Set (Fin m → E) := {y | μQ - pairUStat ψ h y >
      √(8 * pairUStat ψ h y / m) * r2 + 10 / (m : ℝ) * r2 ^ 2}
    have hAP_le : (iidLaw n P).real AP ≤ α / 4 :=
      pairUStat_concentration_oneSample hn4 P hψ hα0 hα1
    have hAQ_le : (iidLaw m Q).real AQ ≤ α / 4 :=
      pairUStat_concentration_oneSample hm4 Q hψ hα0 hα1
    let S : Set ((Fin n → E) × (Fin m → E)) :=
      {p | √(popSigma P Q ψ h n m) ≤
        √(empSigma ψ h p.1 p.2) + 2 * √5 / (min n m : ℝ) * r2}
    have hS_meas : MeasurableSet S := measurableSet_le measurable_const
      (((measurable_empSigma hψ h).sqrt).add measurable_const)
    have hr2_nn : 0 ≤ r2 := r2Const_nonneg α
    have hS_compl_sub : Sᶜ ⊆ AP ×ˢ Set.univ ∪ Set.univ ×ˢ AQ := by
      intro p hp; by_contra hnot; rw [Set.mem_union, not_or] at hnot
      have hp1 : μP - pairUStat ψ h p.1 ≤
          √(8 * pairUStat ψ h p.1 / n) * r2 + 10 / (n : ℝ) * r2 ^ 2 := by
        by_contra hlt; exact hnot.1 ⟨not_le.1 hlt, Set.mem_univ _⟩
      have hp2 : μQ - pairUStat ψ h p.2 ≤
          √(8 * pairUStat ψ h p.2 / m) * r2 + 10 / (m : ℝ) * r2 ^ 2 := by
        by_contra hlt; exact hnot.2 ⟨Set.mem_univ _, not_le.1 hlt⟩
      have hmin_n : (n : ℝ)⁻¹ ≤ (min (n : ℝ) m)⁻¹ :=
        (inv_le_inv₀ (Nat.cast_pos.2 hn) hmin_pos).2 (min_le_left _ _)
      have hmin_m : (m : ℝ)⁻¹ ≤ (min (n : ℝ) m)⁻¹ :=
        (inv_le_inv₀ (Nat.cast_pos.2 hm) hmin_pos).2 (min_le_right _ _)
      set a : ℝ := (n : ℝ)⁻¹ * pairUStat ψ h p.1
      set b : ℝ := (m : ℝ)⁻¹ * pairUStat ψ h p.2
      have ha_nn : 0 ≤ a := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (pairUStat_nonneg _ _ _)
      have hb_nn : 0 ≤ b := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (pairUStat_nonneg _ _ _)
      have hpop_diff : popSigma P Q ψ h n m - empSigma ψ h p.1 p.2 =
          (n : ℝ)⁻¹ * (μP - pairUStat ψ h p.1) + (m : ℝ)⁻¹ * (μQ - pairUStat ψ h p.2) := by
        rw [popSigma_def, empSigma_def]; ring
      have h1 := uStat_scaled_diff_le (Nat.cast_pos.2 hn) hmin_n hr2_nn rfl hp1
      have h2 := uStat_scaled_diff_le (Nat.cast_pos.2 hm) hmin_m hr2_nn rfl hp2
      have hcs : √(8 * a) + √(8 * b) ≤ 4 * √(a + b) := by
        have hsq : (√(8 * a) + √(8 * b)) ^ 2 ≤ (4 * √(a + b)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hid : (√(8 * a) + √(8 * b)) ^ 2 ≤ 2 * (√(8 * a) ^ 2 + √(8 * b) ^ 2) := by
            nlinarith [sq_nonneg (√(8 * a) - √(8 * b))]
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hid
          linarith
        nlinarith [Real.sqrt_nonneg (8 * a), Real.sqrt_nonneg (8 * b), Real.sqrt_nonneg (a + b)]
      have hpop_le : popSigma P Q ψ h n m ≤ empSigma ψ h p.1 p.2 +
          4 / min (n : ℝ) m * √(empSigma ψ h p.1 p.2) * r2 + 20 / min (n : ℝ) m ^ 2 * r2 ^ 2 := by
        have hlin : (min (n : ℝ) m)⁻¹ * (√(8 * a) + √(8 * b)) * r2 ≤
            4 / min (n : ℝ) m * √(empSigma ψ h p.1 p.2) * r2 := by
          rw [empSigma_def ψ h p.1 p.2]
          calc (min (n : ℝ) m)⁻¹ * (√(8 * a) + √(8 * b)) * r2
              ≤ (min (n : ℝ) m)⁻¹ * (4 * √(a + b)) * r2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 hmin_pos.le)) hr2_nn
            _ = 4 / min (n : ℝ) m * √(a + b) * r2 := by ring
        linarith [show 10 * (min (n : ℝ) m)⁻¹ ^ 2 * r2 ^ 2 + 10 * (min (n : ℝ) m)⁻¹ ^ 2 * r2 ^ 2 =
          20 / min (n : ℝ) m ^ 2 * r2 ^ 2 by ring]
      have hsq_le : popSigma P Q ψ h n m ≤
          (√(empSigma ψ h p.1 p.2) + 2 * √5 / min (n : ℝ) m * r2) ^ 2 := by
        have h1_le_sqrt5 : (1 : ℝ) ≤ √5 := Real.one_le_sqrt.2 (by norm_num)
        have h4_le : 4 / min (n : ℝ) m * √(empSigma ψ h p.1 p.2) * r2 ≤
            4 * √5 / min (n : ℝ) m * √(empSigma ψ h p.1 p.2) * r2 := by
          have hnn : 0 ≤ √(empSigma ψ h p.1 p.2) * r2 / min (n : ℝ) m := by positivity
          calc 4 / min (n : ℝ) m * √(empSigma ψ h p.1 p.2) * r2
              = 4 * (√(empSigma ψ h p.1 p.2) * r2 / min (n : ℝ) m) := by ring
            _ ≤ 4 * √5 * (√(empSigma ψ h p.1 p.2) * r2 / min (n : ℝ) m) :=
                mul_le_mul_of_nonneg_right (by linarith) hnn
            _ = 4 * √5 / min (n : ℝ) m * √(empSigma ψ h p.1 p.2) * r2 := by ring
        have h5sq : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        have hsq_emp : √(empSigma ψ h p.1 p.2) ^ 2 = empSigma ψ h p.1 p.2 :=
          Real.sq_sqrt (empSigma_nonneg ψ h p.1 p.2)
        have hexp : (√(empSigma ψ h p.1 p.2) + 2 * √5 / min (n : ℝ) m * r2) ^ 2 =
            empSigma ψ h p.1 p.2 + 4 * √5 / min (n : ℝ) m * √(empSigma ψ h p.1 p.2) * r2 +
              20 / min (n : ℝ) m ^ 2 * r2 ^ 2 := by
          rw [add_pow_two, hsq_emp, show (2 * √5 / min (n : ℝ) m * r2) ^ 2 =
            20 / min (n : ℝ) m ^ 2 * r2 ^ 2 by rw [mul_pow, div_pow, mul_pow, h5sq]; ring]
          ring
        linarith
      exact hp
        (Real.sqrt_le_iff.2 ⟨by positivity [Real.sqrt_nonneg (empSigma ψ h p.1 p.2)], hsq_le⟩)
    have hprod_le : (twoSampleLaw n m P Q).real (AP ×ˢ Set.univ) +
        (twoSampleLaw n m P Q).real (Set.univ ×ˢ AQ) ≤ α / 2 := by
      rw [twoSampleLaw_def, measureReal_prod_prod, measureReal_prod_prod,
        probReal_univ, probReal_univ, mul_one, one_mul]
      linarith
    have hcompl_le : (twoSampleLaw n m P Q).real Sᶜ ≤ α / 2 :=
      (measureReal_mono hS_compl_sub).trans ((measureReal_union_le _ _).trans hprod_le)
    rw [measureReal_compl hS_meas, probReal_univ] at hcompl_le
    linarith

end LemmaSigmaConcentration

end Papers.arxiv_2602_05862
