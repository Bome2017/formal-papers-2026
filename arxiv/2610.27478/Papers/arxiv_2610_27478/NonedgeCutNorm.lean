module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuang Zhong, Masaki Kashima, Yaping Mao,
   "A Solution to the Kohayakawa–Prömel–Rödl Conjecture", arXiv:2610.27478,
   https://arxiv.org/abs/2610.27478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27478.CountingLemmas
public import Papers.arxiv_2610_27478.ProjectivePlaneHost

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonedge Cut-Norm Concentration for the Projective-Plane Random Host Graph

This module formalizes McDiarmid's bounded-differences inequality for general finite-valued
independent random variables and the nonedge cut-norm concentration bound for the projective-plane
random host graph `hostGraph H ω` under standard Lean axioms, following Chuang Zhong,
Masaki Kashima, and Yaping Mao, *"A Solution to the Kohayakawa–Prömel–Rödl Conjecture"*
(`arXiv:2610.27478`).

1. **McDiarmid's bounded-differences inequality for independent random variables**:
   transfers the product-space concentration theorems from
   `PaperLib.Probability.Concentration.BoundedDifferences` along the joint law of finitely many
   mutually independent random variables taking values in finite discrete spaces, proving both
   the exponential deviation bound `measureReal_abs_sub_integral_ge_le_of_iIndepFun` (with its
   strict-tail variant `measureReal_abs_sub_integral_gt_le_of_iIndepFun`) and the zero-oscillation
   degeneracy results (`eq_const_of_hasBoundedDifferences_eq_zero`,
   `measureReal_abs_sub_integral_ge_eq_zero_of_iIndepFun`).
2. **Nonedge rectangle sums and cut-norm concentration**:
   defines the rectangle nonedge count `rectNonedgeSum H S T ω`, computes its exact expectation
   `integral_rectNonedgeSum`, proves single-incidence bounded difference `2 * p` via
   `affectedPairs`, derives fixed-rectangle McDiarmid tails around the mean and around
   `hostSigma H * |S| * |T|`, takes a union bound over all `4 ^ N` pairs `(S, T)`, and deduces
   the high-probability cut-norm bound `‖Z_Γ - σ‖_□ ≤ ε` with failure probability at most
   `2 * exp (-2 * N)` whenever `2 ≤ ε * N` and `64 ≤ ε ^ 2 * p`.

## Main declarations

* `Papers.arxiv_2610_27478.eq_const_of_hasBoundedDifferences_eq_zero`,
  `Papers.arxiv_2610_27478.fun_eq_const_of_hasBoundedDifferences_eq_zero`,
  `Papers.arxiv_2610_27478.measureReal_abs_sub_integral_ge_le_of_iIndepFun`,
  `Papers.arxiv_2610_27478.measureReal_abs_sub_integral_gt_le_of_iIndepFun`,
  `Papers.arxiv_2610_27478.measureReal_abs_sub_integral_ge_eq_zero_of_iIndepFun`:
  McDiarmid's inequality and zero-constants degeneracy for independent finite-valued variables.
* `Papers.arxiv_2610_27478.rectNonedgeSum`,
  `Papers.arxiv_2610_27478.sum_nonedgeMatrix_sub_eq_rectNonedgeSum_sub`,
  `Papers.arxiv_2610_27478.integral_rectNonedgeSum`,
  `Papers.arxiv_2610_27478.hasBoundedDifferences_rectNonedgeSum`:
  rectangle nonedge sum, exact expectation, and single-incidence bounded differences.
* `Papers.arxiv_2610_27478.incidenceMeasure_real_abs_rectNonedgeSum_sub_integral_ge_le`,
  `Papers.arxiv_2610_27478.abs_integral_rectNonedgeSum_sub_le`,
  `Papers.arxiv_2610_27478.incidenceMeasure_real_abs_sum_sub_hostSigma_gt_le`,
  `Papers.arxiv_2610_27478.incidenceMeasure_cutNorm_nonedgeMatrix_gt_le_four_pow`,
  `Papers.arxiv_2610_27478.incidenceMeasure_cutNorm_nonedgeMatrix_gt_le`,
  `Papers.arxiv_2610_27478.one_sub_two_mul_exp_le_incidenceMeasure_cutNorm_le`:
  fixed-cut and global cut-norm concentration bounds for `Z_Γ - σ`.

## Source correspondence

Corresponds to `ver_final.tex` (`arXiv:2610.27478`), Section 4
(`\label{sec:host-properties}`, lines 845–1002):
* `\label{lem:bounded-differences}` (lines 853–865):
  `eq_const_of_hasBoundedDifferences_eq_zero`, `fun_eq_const_of_hasBoundedDifferences_eq_zero`,
  `measureReal_abs_sub_integral_ge_le_of_iIndepFun`,
  `measureReal_abs_sub_integral_gt_le_of_iIndepFun`,
  `measureReal_abs_sub_integral_ge_eq_zero_of_iIndepFun`.
* `\label{lem:nonedge-cut}` (lines 868–994):
  - `X_{S, T}` and Eq. `\label{eq:cut-mean}` (lines 882–898): `rectNonedgeSum`,
    `integral_rectNonedgeSum`.
  - Bounded difference `2p` (lines 900–913): `hasBoundedDifferences_rectNonedgeSum`.
  - Eq. `\label{eq:fixed-cut-tail}` and shifted fixed-cut tail (lines 914–952):
    `incidenceMeasure_real_abs_rectNonedgeSum_sub_integral_ge_le`,
    `abs_integral_rectNonedgeSum_sub_le`, `incidenceMeasure_real_abs_sum_sub_hostSigma_gt_le`.
  - Eq. `\label{eq:cut-union-bound}` and exponent simplification (lines 954–994):
    `incidenceMeasure_cutNorm_nonedgeMatrix_gt_le_four_pow`,
    `incidenceMeasure_cutNorm_nonedgeMatrix_gt_le`,
    `one_sub_two_mul_exp_le_incidenceMeasure_cutNorm_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_27478

open MeasureTheory

/-! ### 1. McDiarmid's Bounded-Differences Inequality for Independent Random Variables -/

section McDiarmid

private lemma map_pi_eq_pi_map {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : ℕ} {α : Fin M → Type*} [∀ i, MeasurableSpace (α i)]
    {X : ∀ i : Fin M, Ω → α i} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ) :
    μ.map (fun ω i ↦ X i ω) = Measure.pi (fun i ↦ μ.map (X i)) :=
  hX_indep.map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable

private lemma integral_comp_pi_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : ℕ} {α : Fin M → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, DiscreteMeasurableSpace (α i)] [∀ i, Finite (α i)]
    {X : ∀ i : Fin M, Ω → α i} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ) (f : (∀ i, α i) → ℝ) :
    ∫ ω', f (fun i ↦ X i ω') ∂μ = ∫ y, f y ∂Measure.pi (fun i ↦ μ.map (X i)) := by
  have hΦ : Measurable (fun ω i ↦ X i ω) := Measurable.of_eval hX_meas
  have hf : Measurable f := measurable_of_finite f
  rw [← map_pi_eq_pi_map hX_meas hX_indep,
    integral_map hΦ.aemeasurable hf.aestronglyMeasurable]

private lemma measureReal_abs_sub_integral_ge_eq_pi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : ℕ} {α : Fin M → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, DiscreteMeasurableSpace (α i)] [∀ i, Finite (α i)]
    {X : ∀ i : Fin M, Ω → α i} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ) (f : (∀ i, α i) → ℝ) (a : ℝ) :
    μ.real {ω | a ≤ |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ|} =
      (Measure.pi (fun i ↦ μ.map (X i))).real
        {y | a ≤ |f y - ∫ y', f y' ∂Measure.pi (fun i ↦ μ.map (X i))|} := by
  have hΦ : Measurable (fun ω i ↦ X i ω) := Measurable.of_eval hX_meas
  have hf : Measurable f := measurable_of_finite f
  set I : ℝ := ∫ y', f y' ∂Measure.pi (fun i ↦ μ.map (X i))
  have hI : (∫ ω', f (fun i ↦ X i ω') ∂μ) = I :=
    integral_comp_pi_eq hX_meas hX_indep f
  have hS : MeasurableSet {y : ∀ i, α i | a ≤ |f y - I|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hf.sub_const I))
  rw [hI, ← map_pi_eq_pi_map hX_meas hX_indep]
  simp only [Measure.real]
  rw [Measure.map_apply hΦ hS]
  rfl

/-- If every coordinate bounded-difference constant `c i` vanishes, then `f` is constant on the
entire product `∀ i, α i`. -/
theorem eq_const_of_hasBoundedDifferences_eq_zero {M : ℕ} {α : Fin M → Type*}
    {f : (∀ i, α i) → ℝ} {c : Fin M → ℝ}
    (hbd : ProbabilityTheory.HasBoundedDifferences f c) (hc : ∀ i, c i = 0)
    (x y : ∀ i, α i) : f x = f y := by
  have h := hbd.abs_sub_le_sum x y
  simp only [hc, Finset.sum_const_zero, abs_nonpos_iff, sub_eq_zero] at h
  exact h

/-- If every coordinate bounded-difference constant `c i` vanishes, then `ω ↦ f (fun i ↦ X i ω)`
is constant across `Ω`. -/
theorem fun_eq_const_of_hasBoundedDifferences_eq_zero {Ω : Type*} {M : ℕ} {α : Fin M → Type*}
    (X : ∀ i : Fin M, Ω → α i) {f : (∀ i, α i) → ℝ} {c : Fin M → ℝ}
    (hbd : ProbabilityTheory.HasBoundedDifferences f c) (hc : ∀ i, c i = 0)
    (ω₁ ω₂ : Ω) : f (fun i ↦ X i ω₁) = f (fun i ↦ X i ω₂) :=
  eq_const_of_hasBoundedDifferences_eq_zero hbd hc (fun i ↦ X i ω₁) (fun i ↦ X i ω₂)

/-- **McDiarmid's bounded-differences inequality** for mutually independent random variables
`X : ∀ i : Fin M, Ω → α i` taking values in finite discrete spaces: for every `a ≥ 0`,
`μ.real {ω | a ≤ |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ|} ≤
  2 * Real.exp (-2 * a ^ 2 / ∑ i : Fin M, c i ^ 2)`. -/
theorem measureReal_abs_sub_integral_ge_le_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} {α : Fin M → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, DiscreteMeasurableSpace (α i)] [∀ i, Finite (α i)]
    {X : ∀ i : Fin M, Ω → α i} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    {f : (∀ i, α i) → ℝ} {c : Fin M → ℝ}
    (hbd : ProbabilityTheory.HasBoundedDifferences f c) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | a ≤ |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ|} ≤
      2 * Real.exp (-2 * a ^ 2 / ∑ i : Fin M, c i ^ 2) := by
  rw [measureReal_abs_sub_integral_ge_eq_pi hX_meas hX_indep f a]
  exact hbd.measureReal_abs_sub_integral_ge_le (fun i ↦ μ.map (X i)) (measurable_of_finite f) ha

/-- Strict-tail version of McDiarmid's bounded-differences inequality for mutually independent
random variables taking values in finite discrete spaces. -/
theorem measureReal_abs_sub_integral_gt_le_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} {α : Fin M → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, DiscreteMeasurableSpace (α i)] [∀ i, Finite (α i)]
    {X : ∀ i : Fin M, Ω → α i} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    {f : (∀ i, α i) → ℝ} {c : Fin M → ℝ}
    (hbd : ProbabilityTheory.HasBoundedDifferences f c) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | a < |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ|} ≤
      2 * Real.exp (-2 * a ^ 2 / ∑ i : Fin M, c i ^ 2) := by
  have hsub : {ω : Ω | a < |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ|} ⊆
      {ω : Ω | a ≤ |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ|} := fun _ hlt ↦ by
    rw [Set.mem_ofPred_eq] at hlt ⊢
    exact le_of_lt hlt
  exact (measureReal_mono hsub).trans
    (measureReal_abs_sub_integral_ge_le_of_iIndepFun hX_meas hX_indep hbd ha)

/-- Zero-constants degenerate case of McDiarmid's inequality: if all coordinate constants `c i`
vanish, then for every `a > 0`, the tail event `{ω | a ≤ |F ω - 𝔼 F|}` has probability `0`. -/
theorem measureReal_abs_sub_integral_ge_eq_zero_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} {α : Fin M → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, DiscreteMeasurableSpace (α i)] [∀ i, Finite (α i)]
    {X : ∀ i : Fin M, Ω → α i} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    {f : (∀ i, α i) → ℝ} {c : Fin M → ℝ}
    (hbd : ProbabilityTheory.HasBoundedDifferences f c) (hc : ∀ i, c i = 0)
    {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a ≤ |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ|} = 0 := by
  rw [measureReal_abs_sub_integral_ge_eq_pi hX_meas hX_indep f a]
  exact hbd.measureReal_abs_sub_integral_ge_eq_zero (fun i ↦ μ.map (X i)) (by simp [hc]) ha

end McDiarmid

/-! ### 2. Nonedge Cut-Norm Concentration for the Random Host Graph -/

section NonedgeCutNorm

/-- The rectangle sum `X_{S, T}(ω) = ∑ x ∈ S, ∑ y ∈ T, nonedgeMatrix (hostGraph H ω) x y`
counting ordered off-diagonal nonedges of `hostGraph H ω` in `S × T`. -/
@[expose]
noncomputable def rectNonedgeSum {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] {t : ℕ} (H : SimpleGraph (Fin t))
    (S T : Finset P) (ω : IncidenceLabeling P L t) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ T, nonedgeMatrix (hostGraph H ω) x y

/-- Definitional unfolding of `rectNonedgeSum`. -/
lemma rectNonedgeSum_def {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    {t : ℕ} (H : SimpleGraph (Fin t)) (S T : Finset P) (ω : IncidenceLabeling P L t) :
    rectNonedgeSum H S T ω = ∑ x ∈ S, ∑ y ∈ T, nonedgeMatrix (hostGraph H ω) x y := rfl

/-- Decomposition of the centered rectangle sum `∑ x ∈ S, ∑ y ∈ T, (Z_Γ(x, y) - σ)` as
`rectNonedgeSum H S T ω - σ * |S| * |T|`. -/
theorem sum_nonedgeMatrix_sub_eq_rectNonedgeSum_sub
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] {t : ℕ}
    (H : SimpleGraph (Fin t)) (S T : Finset P) (ω : IncidenceLabeling P L t) (σ : ℝ) :
    (∑ x ∈ S, ∑ y ∈ T, (nonedgeMatrix (hostGraph H ω) x y - σ)) =
      rectNonedgeSum H S T ω - σ * (S.card : ℝ) * (T.card : ℝ) := by
  rw [rectNonedgeSum_def]
  have hinner : ∀ x : P, (∑ y ∈ T, (nonedgeMatrix (hostGraph H ω) x y - σ)) =
      (∑ y ∈ T, nonedgeMatrix (hostGraph H ω) x y) - (T.card : ℝ) * σ := fun x ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Exact expectation of `rectNonedgeSum H S T` under `incidenceMeasure P L t`:
`∫ ω, rectNonedgeSum H S T ω ∂(incidenceMeasure P L t) =
  hostSigma H * (|S| * |T| - |S ∩ T|)`. -/
theorem integral_rectNonedgeSum {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Finite P] [Finite L] {t : ℕ} [NeZero t]
    (H : SimpleGraph (Fin t)) (S T : Finset P) :
    ∫ ω, rectNonedgeSum H S T ω ∂(incidenceMeasure P L t) =
      hostSigma H * ((S.card : ℝ) * (T.card : ℝ) - (((S : Set P) ∩ (T : Set P)).ncard : ℝ)) := by
  classical
  have hswap : (∫ ω, rectNonedgeSum H S T ω ∂(incidenceMeasure P L t)) =
      ∑ x ∈ S, ∑ y ∈ T, ∫ ω, nonedgeMatrix (hostGraph H ω) x y ∂(incidenceMeasure P L t) := by
    simp_rw [rectNonedgeSum_def]
    rw [integral_finsetSum S fun _ _ ↦ integrable_of_incidenceLabeling _]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact integral_finsetSum T fun _ _ ↦ integrable_of_incidenceLabeling _
  have hentry : ∀ x y : P,
      (∫ ω, nonedgeMatrix (hostGraph H ω) x y ∂(incidenceMeasure P L t)) =
        if x ≠ y then hostSigma H else 0 := fun x y ↦ by
    have hfun : (fun ω : IncidenceLabeling P L t ↦ nonedgeMatrix (hostGraph H ω) x y) =
        fun ω ↦ (by classical exact if x ≠ y ∧ ¬ (hostGraph H ω).Adj x y then 1 else 0) := by
      funext ω
      rw [nonedgeMatrix_def]
    rw [hfun, integral_offDiag_not_adj_incidenceMeasure H x y]
  rw [hswap]
  simp_rw [hentry]
  have hdiff : ∀ x y : P, (if x ≠ y then hostSigma H else 0) =
      hostSigma H - (if x = y then hostSigma H else 0) := fun x y ↦ by
    by_cases hxy : x = y <;> simp [hxy]
  simp_rw [hdiff, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hdiag : (∑ x ∈ S, ∑ y ∈ T, if x = y then hostSigma H else 0) =
      (((S : Set P) ∩ (T : Set P)).ncard : ℝ) * hostSigma H := by
    have hinner : ∀ x : P, (∑ y ∈ T, if x = y then hostSigma H else 0) =
        if x ∈ T then hostSigma H else 0 := fun x ↦ by
      simp_rw [eq_comm (a := x)]
      exact Finset.sum_ite_eq' T x (fun _ ↦ hostSigma H)
    simp_rw [hinner, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    rw [← Set.ncard_coe_finset (S ∩ T), Finset.coe_inter]
  rw [hdiag]
  ring

/-- Changing a single incidence label changes `rectNonedgeSum H S T` by at most `2 * p`, where `p`
is the order of the projective plane. -/
theorem hasBoundedDifferences_rectNonedgeSum {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Finite P] [Finite L] {t : ℕ}
    (H : SimpleGraph (Fin t)) (S T : Finset P) :
    ProbabilityTheory.HasBoundedDifferences (rectNonedgeSum (L := L) H S T)
      (fun _ ↦ 2 * (Configuration.ProjectivePlane.order P L : ℝ)) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  rw [ProbabilityTheory.hasBoundedDifferences_iff]
  intro idx ω ω' hω
  let d : P × P → ℝ := fun xy ↦
    nonedgeMatrix (hostGraph H ω) xy.1 xy.2 - nonedgeMatrix (hostGraph H ω') xy.1 xy.2
  have hsub : rectNonedgeSum (L := L) H S T ω - rectNonedgeSum (L := L) H S T ω' =
      ∑ xy ∈ S ×ˢ T, d xy := by
    simp only [rectNonedgeSum_def, ← Finset.sum_sub_distrib]
    exact (Finset.sum_product' S T (fun x y ↦ d (x, y))).symm
  have hle_pt : ∀ xy ∈ S ×ˢ T,
      |d xy| ≤ if xy ∈ (affectedPairs idx).toFinset then (1 : ℝ) else 0 :=
    fun xy _ ↦ by
      split_ifs with hmem
      · have h1 := nonedgeMatrix_mem_Icc (hostGraph H ω) xy.1 xy.2
        have h2 := nonedgeMatrix_mem_Icc (hostGraph H ω') xy.1 xy.2
        rw [abs_sub_le_iff]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      · have hnot : xy ∉ affectedPairs idx := fun h ↦ hmem (Set.mem_toFinset.mpr h)
        have hadj := hostGraph_adj_iff_of_notMem_affectedPairs H hω (u := xy.1) (v := xy.2) hnot
        have hd0 : d xy = 0 := by
          dsimp only [d]
          rw [nonedgeMatrix_def, nonedgeMatrix_def]
          split_ifs with h1 h2 h2
          · exact sub_self 1
          · exact absurd ⟨h1.1, fun h ↦ h1.2 (hadj.mpr h)⟩ h2
          · exact absurd ⟨h2.1, fun h ↦ h2.2 (hadj.mp h)⟩ h1
          · exact sub_self 0
        rw [hd0, abs_zero]
  have hsum_le : ∑ xy ∈ S ×ˢ T, |d xy| ≤ ((affectedPairs idx).ncard : ℝ) := by
    calc
      ∑ xy ∈ S ×ˢ T, |d xy|
        ≤ ∑ xy ∈ S ×ˢ T, if xy ∈ (affectedPairs idx).toFinset then (1 : ℝ) else 0 :=
          Finset.sum_le_sum hle_pt
      _ = (((S ×ˢ T).filter (· ∈ (affectedPairs idx).toFinset)).card : ℝ) := by
          rw [Finset.sum_boole]
      _ ≤ ((affectedPairs idx).toFinset.card : ℝ) := by
          exact_mod_cast Finset.card_le_card fun xy hxy ↦ (Finset.mem_filter.mp hxy).2
      _ = ((affectedPairs idx).ncard : ℝ) := by
          rw [Set.ncard_eq_toFinset_card']
  rw [hsub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum_le.trans_eq ?_)
  rw [ncard_affectedPairs idx, Nat.cast_mul, Nat.cast_ofNat]

/-- Fixed-rectangle McDiarmid tail inequality for `rectNonedgeSum H S T` around its expectation.
-/
theorem incidenceMeasure_real_abs_rectNonedgeSum_sub_integral_ge_le
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] [Fintype P] [Finite L]
    {t : ℕ} [NeZero t] (H : SimpleGraph (Fin t)) (S T : Finset P) {a : ℝ} (ha : 0 ≤ a) :
    (incidenceMeasure P L t).real
      {ω | a ≤ |rectNonedgeSum H S T ω -
        ∫ ω', rectNonedgeSum H S T ω' ∂(incidenceMeasure P L t)|} ≤
      2 * Real.exp (-2 * a ^ 2 /
        (4 * (Configuration.ProjectivePlane.order P L : ℝ) ^ 2 *
          (Fintype.card P : ℝ) * ((Configuration.ProjectivePlane.order P L : ℝ) + 1))) := by
  refine (incidenceMeasure_real_abs_sub_integral_ge_le
    (hasBoundedDifferences_rectNonedgeSum (L := L) H S T) ha).trans_eq ?_
  rw [natCard_incidence, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  congr 3
  ring

/-- Difference between the exact expectation of `rectNonedgeSum H S T` and `hostSigma H * |S| * |T|`
is at most `|P|`. -/
theorem abs_integral_rectNonedgeSum_sub_le
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] [Fintype P] [Finite L]
    {t : ℕ} [NeZero t] (H : SimpleGraph (Fin t)) (S T : Finset P) :
    |∫ ω, rectNonedgeSum H S T ω ∂(incidenceMeasure P L t) -
        hostSigma H * (S.card : ℝ) * (T.card : ℝ)| ≤ (Fintype.card P : ℝ) := by
  rw [integral_rectNonedgeSum]
  have hdiff : hostSigma H * ((S.card : ℝ) * (T.card : ℝ) -
      (((S : Set P) ∩ (T : Set P)).ncard : ℝ)) -
      hostSigma H * (S.card : ℝ) * (T.card : ℝ) =
      -(hostSigma H * (((S : Set P) ∩ (T : Set P)).ncard : ℝ)) := by ring
  rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (hostSigma_nonneg H) (Nat.cast_nonneg _))]
  have hcard : (((S : Set P) ∩ (T : Set P)).ncard : ℝ) ≤ (Fintype.card P : ℝ) := by
    exact_mod_cast ((Set.ncard_le_ncard (Set.subset_univ _)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]))
  calc
    hostSigma H * (((S : Set P) ∩ (T : Set P)).ncard : ℝ)
      ≤ 1 * (Fintype.card P : ℝ) :=
        mul_le_mul (hostSigma_le_one H) hcard (Nat.cast_nonneg _) zero_le_one
    _ = (Fintype.card P : ℝ) := one_mul _

/-- Fixed-rectangle tail bound around `hostSigma H * |S| * |T|` whenever `2 ≤ ε * |P|`. -/
theorem incidenceMeasure_real_abs_sum_sub_hostSigma_gt_le
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] [Fintype P] [Finite L]
    {t : ℕ} [NeZero t] (H : SimpleGraph (Fin t)) (S T : Finset P) {ε : ℝ}
    (hεN : 2 ≤ ε * (Fintype.card P : ℝ)) :
    (incidenceMeasure P L t).real
      {ω | ε * (Fintype.card P : ℝ) ^ 2 <
        |∑ x ∈ S, ∑ y ∈ T, (nonedgeMatrix (hostGraph H ω) x y - hostSigma H)|} ≤
      2 * Real.exp (-ε ^ 2 * (Fintype.card P : ℝ) ^ 3 /
        (8 * (Configuration.ProjectivePlane.order P L : ℝ) ^ 2 *
          ((Configuration.ProjectivePlane.order P L : ℝ) + 1))) := by
  set N : ℝ := (Fintype.card P : ℝ)
  set p : ℝ := (Configuration.ProjectivePlane.order P L : ℝ)
  have hN_pos : 0 < N := by
    have hpts := Configuration.ProjectivePlane.card_points P L
    have hcard : 0 < Fintype.card P := by rw [hpts]; positivity
    dsimp [N]
    exact Nat.cast_pos.mpr hcard
  have hN_le : N ≤ ε * N ^ 2 / 2 := by
    have hmul : 2 * N ≤ ε * N * N := mul_le_mul_of_nonneg_right hεN hN_pos.le
    linarith [show ε * N * N = ε * N ^ 2 by ring]
  have ha_nonneg : 0 ≤ ε * N ^ 2 / 2 := hN_pos.le.trans hN_le
  have hshift : |∫ ω', rectNonedgeSum H S T ω' ∂(incidenceMeasure P L t) -
      hostSigma H * (S.card : ℝ) * (T.card : ℝ)| ≤ N :=
    abs_integral_rectNonedgeSum_sub_le H S T
  have hsub : {ω : IncidenceLabeling P L t | ε * N ^ 2 <
        |∑ x ∈ S, ∑ y ∈ T, (nonedgeMatrix (hostGraph H ω) x y - hostSigma H)|} ⊆
      {ω | ε * N ^ 2 / 2 ≤ |rectNonedgeSum H S T ω -
        ∫ ω', rectNonedgeSum H S T ω' ∂(incidenceMeasure P L t)|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, sum_nonedgeMatrix_sub_eq_rectNonedgeSum_sub] at hω
    rw [Set.mem_ofPred_eq]
    have htri : |rectNonedgeSum H S T ω - hostSigma H * (S.card : ℝ) * (T.card : ℝ)| ≤
        |rectNonedgeSum H S T ω - ∫ ω', rectNonedgeSum H S T ω' ∂(incidenceMeasure P L t)| +
          |∫ ω', rectNonedgeSum H S T ω' ∂(incidenceMeasure P L t) -
            hostSigma H * (S.card : ℝ) * (T.card : ℝ)| :=
      abs_sub_le _ _ _
    linarith
  have htail := (measureReal_mono hsub).trans
    (incidenceMeasure_real_abs_rectNonedgeSum_sub_integral_ge_le H S T ha_nonneg)
  refine htail.trans_eq ?_
  congr 2
  change -2 * (ε * N ^ 2 / 2) ^ 2 / (4 * p ^ 2 * N * (p + 1)) =
    -ε ^ 2 * N ^ 3 / (8 * p ^ 2 * (p + 1))
  field_simp [hN_pos.ne']
  ring

/-- Union bound over all `4 ^ |P|` vertex-subset pairs `(S, T)` for the probability that
`ε < cutNorm (fun x y ↦ nonedgeMatrix (hostGraph H ω) x y - hostSigma H)`. -/
theorem incidenceMeasure_cutNorm_nonedgeMatrix_gt_le_four_pow
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] [Fintype P] [Finite L]
    {t : ℕ} [NeZero t] (H : SimpleGraph (Fin t)) {ε : ℝ}
    (hεN : 2 ≤ ε * (Fintype.card P : ℝ)) :
    (incidenceMeasure P L t).real
      {ω | ε < cutNorm (fun x y ↦ nonedgeMatrix (hostGraph H ω) x y - hostSigma H)} ≤
      2 * (4 : ℝ) ^ Fintype.card P *
        Real.exp (-ε ^ 2 * (Fintype.card P : ℝ) ^ 3 /
          (8 * (Configuration.ProjectivePlane.order P L : ℝ) ^ 2 *
            ((Configuration.ProjectivePlane.order P L : ℝ) + 1))) := by
  classical
  have hcard_pos : 0 < Fintype.card P := by
    rw [Configuration.ProjectivePlane.card_points P L]; positivity
  have _ : Nonempty P := Fintype.card_pos_iff.mp hcard_pos
  have hevent : {ω : IncidenceLabeling P L t |
        ε < cutNorm (fun x y ↦ nonedgeMatrix (hostGraph H ω) x y - hostSigma H)} =
      ⋃ ST : Finset P × Finset P,
        {ω | ε * (Fintype.card P : ℝ) ^ 2 <
          |∑ x ∈ ST.1, ∑ y ∈ ST.2, (nonedgeMatrix (hostGraph H ω) x y - hostSigma H)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, cutNorm_gt_iff, Prod.exists]
  rw [hevent]
  have hunion : (incidenceMeasure P L t).real (⋃ ST : Finset P × Finset P,
        {ω | ε * (Fintype.card P : ℝ) ^ 2 <
          |∑ x ∈ ST.1, ∑ y ∈ ST.2, (nonedgeMatrix (hostGraph H ω) x y - hostSigma H)|}) ≤
      ∑ ST : Finset P × Finset P, (incidenceMeasure P L t).real
        {ω | ε * (Fintype.card P : ℝ) ^ 2 <
          |∑ x ∈ ST.1, ∑ y ∈ ST.2, (nonedgeMatrix (hostGraph H ω) x y - hostSigma H)|} :=
    measureReal_iUnion_fintype_le _
  refine hunion.trans ?_
  have hterm : ∑ ST : Finset P × Finset P, (incidenceMeasure P L t).real
        {ω | ε * (Fintype.card P : ℝ) ^ 2 <
          |∑ x ∈ ST.1, ∑ y ∈ ST.2, (nonedgeMatrix (hostGraph H ω) x y - hostSigma H)|} ≤
      ∑ _ST : Finset P × Finset P,
        2 * Real.exp (-ε ^ 2 * (Fintype.card P : ℝ) ^ 3 /
          (8 * (Configuration.ProjectivePlane.order P L : ℝ) ^ 2 *
            ((Configuration.ProjectivePlane.order P L : ℝ) + 1))) :=
    Finset.sum_le_sum fun ST _ ↦ incidenceMeasure_real_abs_sum_sub_hostSigma_gt_le H ST.1 ST.2 hεN
  refine hterm.trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_finset, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num]
  ring

/-- **Nonedge cut-norm concentration for the random host graph**: if `2 ≤ ε * |P|` and
`64 ≤ ε ^ 2 * p`, where `p` is the order of the projective plane, then
`(incidenceMeasure P L t).real {ω | ε < cutNorm (Z_{hostGraph H ω} - hostSigma H)} ≤
  2 * exp (-2 * |P|)`. -/
theorem incidenceMeasure_cutNorm_nonedgeMatrix_gt_le
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] [Fintype P] [Finite L]
    {t : ℕ} [NeZero t] (H : SimpleGraph (Fin t)) {ε : ℝ}
    (hεN : 2 ≤ ε * (Fintype.card P : ℝ))
    (hεp : 64 ≤ ε ^ 2 * (Configuration.ProjectivePlane.order P L : ℝ)) :
    (incidenceMeasure P L t).real
      {ω | ε < cutNorm (fun x y ↦ nonedgeMatrix (hostGraph H ω) x y - hostSigma H)} ≤
      2 * Real.exp (-2 * (Fintype.card P : ℝ)) := by
  refine (incidenceMeasure_cutNorm_nonedgeMatrix_gt_le_four_pow H hεN).trans ?_
  set N : ℕ := Fintype.card P
  set Nr : ℝ := (N : ℝ)
  set p : ℕ := Configuration.ProjectivePlane.order P L
  set pr : ℝ := (p : ℝ)
  have hp2 : 2 ≤ p := Configuration.ProjectivePlane.one_lt_order P L
  have hp_ge : (2 : ℝ) ≤ pr := by dsimp [pr]; exact_mod_cast hp2
  have hNr_eq : Nr = pr ^ 2 + pr + 1 := by
    dsimp [Nr, pr]
    exact_mod_cast Configuration.ProjectivePlane.card_points P L
  have hNr_pos : 0 < Nr := by rw [hNr_eq]; nlinarith
  have hpr_pos : 0 < pr := by linarith
  have hp_sq_le : pr ^ 2 ≤ Nr := by rw [hNr_eq]; linarith
  have hp4_le : pr ^ 4 ≤ Nr ^ 2 := by
    have : pr ^ 4 = (pr ^ 2) ^ 2 := by ring
    nlinarith
  have hgeom : Nr * pr / 16 ≤ Nr ^ 3 / (8 * pr ^ 2 * (pr + 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hmul : Nr * pr * (8 * pr ^ 2 * (pr + 1)) ≤ Nr * pr * (8 * pr ^ 2 * (2 * pr)) := by
      gcongr; linarith
    have hmul2 : Nr * pr * (8 * pr ^ 2 * (2 * pr)) = 16 * Nr * pr ^ 4 := by ring
    have hmul3 : 16 * Nr * pr ^ 4 ≤ Nr ^ 3 * 16 := by nlinarith
    exact hmul.trans (hmul2.le.trans hmul3)
  have hexp_bound : 4 * Nr ≤ ε ^ 2 * Nr ^ 3 / (8 * pr ^ 2 * (pr + 1)) := by
    have h1 : 4 * Nr ≤ ε ^ 2 * (Nr * pr / 16) := by nlinarith
    have h2 : ε ^ 2 * (Nr * pr / 16) ≤ ε ^ 2 * Nr ^ 3 / (8 * pr ^ 2 * (pr + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hgeom (sq_nonneg ε)
      linarith [show ε ^ 2 * (Nr ^ 3 / (8 * pr ^ 2 * (pr + 1))) =
        ε ^ 2 * Nr ^ 3 / (8 * pr ^ 2 * (pr + 1)) by ring]
    exact h1.trans h2
  have hexp_le : Real.exp (-ε ^ 2 * Nr ^ 3 / (8 * pr ^ 2 * (pr + 1))) ≤
      Real.exp (-4 * Nr) := by
    refine Real.exp_le_exp.mpr ?_
    linarith [show -ε ^ 2 * Nr ^ 3 / (8 * pr ^ 2 * (pr + 1)) =
      -(ε ^ 2 * Nr ^ 3 / (8 * pr ^ 2 * (pr + 1))) by ring]
  have h4_le : (4 : ℝ) ^ N ≤ Real.exp (2 * Nr) := by
    have h2_lt : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have h4_lt : (4 : ℝ) ≤ Real.exp 2 := by
      have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
      rwa [show (2 : ℝ) ^ 2 = 4 by norm_num, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hsq
    calc
      (4 : ℝ) ^ N ≤ (Real.exp 2) ^ N := pow_le_pow_left₀ (by norm_num) h4_lt N
      _ = Real.exp (2 * Nr) := by
          dsimp [Nr]; rw [← Real.exp_nat_mul, mul_comm]
  calc
    2 * (4 : ℝ) ^ N * Real.exp (-ε ^ 2 * Nr ^ 3 / (8 * pr ^ 2 * (pr + 1)))
      ≤ 2 * Real.exp (2 * Nr) * Real.exp (-4 * Nr) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h4_le (by norm_num)) hexp_le
          (Real.exp_nonneg _) (by positivity)
    _ = 2 * Real.exp (-2 * Nr) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- Explicit `1 ≤ t` variant of `incidenceMeasure_cutNorm_nonedgeMatrix_gt_le`. -/
theorem incidenceMeasure_cutNorm_nonedgeMatrix_gt_le_of_pos
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] [Fintype P] [Finite L]
    {t : ℕ} (ht : 1 ≤ t) (H : SimpleGraph (Fin t)) {ε : ℝ}
    (hεN : 2 ≤ ε * (Fintype.card P : ℝ))
    (hεp : 64 ≤ ε ^ 2 * (Configuration.ProjectivePlane.order P L : ℝ)) :
    (incidenceMeasure P L t).real
      {ω | ε < cutNorm (fun x y ↦ nonedgeMatrix (hostGraph H ω) x y - hostSigma H)} ≤
      2 * Real.exp (-2 * (Fintype.card P : ℝ)) := by
  let _ : NeZero t := ⟨by omega⟩
  exact incidenceMeasure_cutNorm_nonedgeMatrix_gt_le H hεN hεp

/-- Complementary high-probability lower bound: under `2 ≤ ε * |P|` and `64 ≤ ε ^ 2 * p`,
`cutNorm (fun x y ↦ nonedgeMatrix (hostGraph H ω) x y - hostSigma H) ≤ ε` holds with
probability at least `1 - 2 * exp (-2 * |P|)`. -/
theorem one_sub_two_mul_exp_le_incidenceMeasure_cutNorm_le
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] [Fintype P] [Finite L]
    {t : ℕ} [NeZero t] (H : SimpleGraph (Fin t)) {ε : ℝ}
    (hεN : 2 ≤ ε * (Fintype.card P : ℝ))
    (hεp : 64 ≤ ε ^ 2 * (Configuration.ProjectivePlane.order P L : ℝ)) :
    1 - 2 * Real.exp (-2 * (Fintype.card P : ℝ)) ≤
      (incidenceMeasure P L t).real
        {ω | cutNorm (fun x y ↦ nonedgeMatrix (hostGraph H ω) x y - hostSigma H) ≤ ε} := by
  have hcompl :
      {ω : IncidenceLabeling P L t |
        cutNorm (fun x y ↦ nonedgeMatrix (hostGraph H ω) x y - hostSigma H) ≤ ε} =
      {ω : IncidenceLabeling P L t |
        ε < cutNorm (fun x y ↦ nonedgeMatrix (hostGraph H ω) x y - hostSigma H)}ᶜ := by
    ext ω
    simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_of_incidenceLabeling _)]
  linarith [incidenceMeasure_cutNorm_nonedgeMatrix_gt_le H hεN hεp]

/-- Explicit `1 ≤ t` variant of `one_sub_two_mul_exp_le_incidenceMeasure_cutNorm_le`. -/
theorem one_sub_two_mul_exp_le_incidenceMeasure_cutNorm_le_of_pos
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] [Fintype P] [Finite L]
    {t : ℕ} (ht : 1 ≤ t) (H : SimpleGraph (Fin t)) {ε : ℝ}
    (hεN : 2 ≤ ε * (Fintype.card P : ℝ))
    (hεp : 64 ≤ ε ^ 2 * (Configuration.ProjectivePlane.order P L : ℝ)) :
    1 - 2 * Real.exp (-2 * (Fintype.card P : ℝ)) ≤
      (incidenceMeasure P L t).real
        {ω | cutNorm (fun x y ↦ nonedgeMatrix (hostGraph H ω) x y - hostSigma H) ≤ ε} := by
  let _ : NeZero t := ⟨by omega⟩
  exact one_sub_two_mul_exp_le_incidenceMeasure_cutNorm_le H hεN hεp

end NonedgeCutNorm

end Papers.arxiv_2610_27478
