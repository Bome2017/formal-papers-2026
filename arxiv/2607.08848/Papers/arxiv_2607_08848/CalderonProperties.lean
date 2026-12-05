module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Thomas F. Eibert,
   Francesco P. Andriulli, and Simon B. Adrian, "An Explicit Higher-Order Dual Basis for a
   Multiplicatively Calderón Preconditioned Electric Field Integral Equation",
   arXiv:2607.08848 (v1), https://arxiv.org/abs/2607.08848v1. Original paper copyright (c) 2026
   the authors, retained under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/);
   legal code and Section 5 disclaimer of warranties (work provided without warranties):
   https://creativecommons.org/licenses/by/4.0/legalcode. Modifications: mathematical
   statements, constructions, and proofs formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2607_08848.SurfaceEFIE
public import Papers.arxiv_2607_08848.PrimalBasis
public import Papers.arxiv_2607_08848.KnotRefinement

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Calderón Preconditioner Properties, Exact Annihilation, and Calderón Vanishing

Formalizes Section III.D (`\label{secProperties}`, Properties i–iii, loop–star–harmonic
annihilation Eqs. (35)–(38), and exact Calderón vanishing `\eqref{vanCond}`) of Hofmann,
Eibert, Andriulli, and Adrian (`arXiv:2607.08848v1`).

## Main declarations

* **Property (i) — Divergence conformity**: `continuousAt_basis_of_card_le`,
  `IsOpenUnitKnot.continuousAt_basis_of_mem_Ioo`, `refinedLinComb`,
  `deriv_refinedLinComb_eq_sum_refinedBasisDiv`, `continuousAt_refinedLinComb_u`,
  `continuousAt_refinedLinComb_v`, `continuousAt_piolaMap_conormalU_refinedLinComb`,
  `continuousAt_piolaMap_conormalV_refinedLinComb`.
* **Loop–star–harmonic annihilation (Eqs. (35)–(38))**: `combinedLoopHarmonicMatrix`,
  `primal_loop_scalarPotential_annihilation`, `primal_harmonic_scalarPotential_annihilation`,
  `primal_combinedLoopHarmonic_scalarPotential_annihilation`,
  `dual_loop_scalarPotential_annihilation`, `dual_harmonic_scalarPotential_annihilation`,
  `dual_combinedLoopHarmonic_scalarPotential_annihilation`, `primalLoopMatrixComplex`,
  `scalarPotentialMatrix_primalLoopMatrix_eq_zero`.
* **Calderón vanishing (`\eqref{vanCond}`) & non-vacuity**: `curl2D`,
  `paramGramEntry_curl2D_eq_zero`, `range_mul_eq_ker_transpose_of_orth`,
  `calderon_scalarPotential_vanishing`, `calderonPrecond_lowFreq_cancellation`,
  `quadratic_five_curvedParaboloid_calderon_witness`.

## Source correspondence & errata

* `main.tex`, Section III.D. Source discrepancies: None.
-/

@[expose] public section

open Finset Matrix MeasureTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2607_08848

/-! ### 1. Property (i): Continuity and Refined-Basis Divergence Conformity (Section III.D) -/

section PropertyOneDivConformity

private lemma continuousWithinAt_Iic_of_Iio {f : ℝ → ℝ} {a : ℝ}
    (h : ContinuousWithinAt f (Set.Iio a) a) : ContinuousWithinAt f (Set.Iic a) a := by
  rw [show Set.Iic a = insert a (Set.Iio a) by ext y; simp [le_iff_lt_or_eq, eq_comm]]
  exact continuousWithinAt_insert_self.mpr h

private lemma continuousWithinAt_Ici_of_Ioi {f : ℝ → ℝ} {a : ℝ}
    (h : ContinuousWithinAt f (Set.Ioi a) a) : ContinuousWithinAt f (Set.Ici a) a := by
  rw [show Set.Ici a = insert a (Set.Ioi a) by ext y; simp [le_iff_lt_or_eq]]
  exact continuousWithinAt_insert_self.mpr h

private lemma continuousWithinAt_Ici_linear {f : ℝ → ℝ} {x b c d : ℝ} (hxb : x < b)
    (heq : ∀ y ∈ Set.Ico x b, f y = c * y + d) : ContinuousWithinAt f (Set.Ici x) x := by
  refine (((continuous_const.mul continuous_id).add continuous_const).continuousWithinAt
    ).congr_of_eventuallyEq ?_ (heq x ⟨le_rfl, hxb⟩)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hxb)] with y hy1 hy2
  exact heq y ⟨hy1, hy2⟩

private lemma continuousWithinAt_Iio_linear {f : ℝ → ℝ} {a x c d : ℝ} (hax : a < x)
    (hval : f x = c * x + d) (heq : ∀ y ∈ Set.Ioo a x, f y = c * y + d) :
    ContinuousWithinAt f (Set.Iio x) x := by
  have hlim : Filter.Tendsto (fun y ↦ c * y + d) (nhdsWithin x (Set.Iio x)) (nhds (f x)) := by
    rw [hval]
    exact (((continuous_const.mul continuous_id).add continuous_const).continuousWithinAt).tendsto
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hax)] with y hy1 hy2
  exact (heq y ⟨hy2, hy1⟩).symm

private lemma continuousAt_basis_one_of_card_le {k : ℕ → ℝ} (hk : Monotone k) (i : ℕ) {x : ℝ}
    (hmult : ((Finset.Icc i (i + 2)).filter (fun r ↦ k r = x)).card ≤ 1) :
    ContinuousAt (BSpline.basis k 1 i) x := by
  have hne_pair : ∀ r₁ ∈ Finset.Icc i (i + 2), ∀ r₂ ∈ Finset.Icc i (i + 2),
      r₁ ≠ r₂ → k r₁ = x → k r₂ ≠ x := by
    intro r₁ hr₁ r₂ hr₂ hne h1 h2
    have hsub : ({r₁, r₂} : Finset ℕ) ⊆ (Finset.Icc i (i + 2)).filter (fun r ↦ k r = x) := by
      intro r hr; rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact Finset.mem_filter.mpr ⟨hr₁, h1⟩
      · rcases Finset.mem_singleton.mp hr' with rfl; exact Finset.mem_filter.mpr ⟨hr₂, h2⟩
    have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc; omega
  have hk01 : k i ≤ k (i + 1) := hk (by omega)
  have hk12 : k (i + 1) ≤ k (i + 1 + 1) := hk (by omega)
  by_cases h0 : k i = x
  · have h1 : x < k (i + 1) := lt_of_le_of_ne (h0 ▸ hk01)
      (hne_pair i (by simp) (i + 1) (by simp) (by omega) h0).symm
    have hlin : ∀ y ∈ Set.Ico x (k (i + 1)),
        BSpline.basis k 1 i y = (k (i + 1) - x)⁻¹ * y + -(k (i + 1) - x)⁻¹ * x := fun y hy ↦ by
      simp only [BSpline.basis_succ_apply, Nat.add_zero, show i + 1 + 1 = i + 2 by omega,
        BSpline.basis_zero_apply, h0]
      rw [ite_eq_right h1.ne', ite_eq_left ⟨hy.1, hy.2⟩]
      by_cases h12 : k (i + 2) = k (i + 1)
      · rw [ite_eq_left h12]; ring
      · rw [ite_eq_right h12, ite_eq_right (fun h ↦ not_lt_of_ge h.1 hy.2)]; ring
    have hleft : ContinuousWithinAt (BSpline.basis k 1 i) (Set.Iio x) x := by
      have h0x : BSpline.basis k 1 i x = 0 := by rw [hlin x ⟨le_rfl, h1⟩]; ring
      refine continuousWithinAt_const.congr_of_eventuallyEq ?_ h0x
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact BSpline.basis_eq_zero_of_lt hk (h0.symm ▸ hy)
    exact continuousAt_iff_continuous_left_right.mpr
      ⟨continuousWithinAt_Iic_of_Iio hleft, continuousWithinAt_Ici_linear h1 hlin⟩
  · by_cases h1 : k (i + 1) = x
    · have h0lt : k i < x := lt_of_le_of_ne (h1 ▸ hk01) h0
      have h2gt : x < k (i + 2) := lt_of_le_of_ne (h1 ▸ hk (by omega))
        (hne_pair (i + 1) (by simp) (i + 2) (by simp) (by omega) h1).symm
      have hL : ∀ y ∈ Set.Ioo (k i) x,
          BSpline.basis k 1 i y = (x - k i)⁻¹ * y + -(x - k i)⁻¹ * k i := fun y hy ↦ by
        simp only [BSpline.basis_succ_apply, Nat.add_zero, show i + 1 + 1 = i + 2 by omega,
          BSpline.basis_zero_apply, h1]
        rw [ite_eq_right h0lt.ne', ite_eq_left ⟨hy.1.le, hy.2⟩,
          ite_eq_right h2gt.ne', ite_eq_right (fun h ↦ not_lt_of_ge h.1 hy.2)]; ring
      have hR : ∀ y ∈ Set.Ico x (k (i + 2)),
          BSpline.basis k 1 i y = -(k (i + 2) - x)⁻¹ * y + (k (i + 2) - x)⁻¹ * k (i + 2) :=
        fun y hy ↦ by
          simp only [BSpline.basis_succ_apply, Nat.add_zero, show i + 1 + 1 = i + 2 by omega,
            BSpline.basis_zero_apply, h1]
          rw [ite_eq_right h0lt.ne', ite_eq_right (fun h ↦ not_lt_of_ge hy.1 h.2),
            ite_eq_right h2gt.ne', ite_eq_left ⟨hy.1, hy.2⟩]; ring
      have hval1 : BSpline.basis k 1 i x = 1 := by
        rw [hR x ⟨le_rfl, h2gt⟩]
        have hne : k (i + 2) - x ≠ 0 := sub_ne_zero.mpr h2gt.ne'
        field_simp [hne]; ring
      have hvalL : BSpline.basis k 1 i x = (x - k i)⁻¹ * x + -(x - k i)⁻¹ * k i := by
        rw [hval1]; have hne : x - k i ≠ 0 := sub_ne_zero.mpr h0lt.ne'
        field_simp [hne]; ring
      exact continuousAt_iff_continuous_left_right.mpr
        ⟨continuousWithinAt_Iic_of_Iio (continuousWithinAt_Iio_linear h0lt hvalL hL),
          continuousWithinAt_Ici_linear h2gt hR⟩
    · by_cases h2 : k (i + 2) = x
      · have h1lt : k (i + 1) < x := lt_of_le_of_ne (h2 ▸ hk (by omega)) h1
        have hlin : ∀ y ∈ Set.Ioo (k (i + 1)) x,
            BSpline.basis k 1 i y = -(x - k (i + 1))⁻¹ * y + (x - k (i + 1))⁻¹ * x := fun y hy ↦ by
          simp only [BSpline.basis_succ_apply, Nat.add_zero, show i + 1 + 1 = i + 2 by omega,
            BSpline.basis_zero_apply, h2]
          by_cases h01 : k (i + 1) = k i
          · rw [ite_eq_left h01, ite_eq_right h1lt.ne', ite_eq_left ⟨hy.1.le, hy.2⟩]; ring
          · rw [ite_eq_right h01, ite_eq_right (fun h ↦ not_lt_of_gt hy.1 h.2),
              ite_eq_right h1lt.ne', ite_eq_left ⟨hy.1.le, hy.2⟩]; ring
        have hzero : ∀ y ≥ x, BSpline.basis k 1 i y = 0 := fun y hy ↦
          BSpline.basis_eq_zero_of_le hk (h2.symm ▸ hy)
        refine continuousAt_iff_continuous_left_right.mpr
          ⟨continuousWithinAt_Iic_of_Iio (continuousWithinAt_Iio_linear h1lt
            (by rw [hzero x le_rfl]; ring) hlin),
            continuousWithinAt_const.congr_of_eventuallyEq ?_ (hzero x le_rfl)⟩
        filter_upwards [self_mem_nhdsWithin] with y hy; exact hzero y hy
      · have hloc (r : ℕ) (hr : r ∈ Finset.Icc i (i + 2)) :
            ∀ᶠ y in nhds x, (k r ≤ y ↔ k r ≤ x) ∧ (y < k r ↔ x < k r) := by
          have hne : k r ≠ x := by
            rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
            have : r = i ∨ r = i + 1 ∨ r = i + 2 := by omega
            rcases this with rfl | rfl | rfl <;> assumption
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · filter_upwards [Ioi_mem_nhds hlt] with y hy
            exact ⟨iff_of_true hy.le hlt.le, iff_of_false (not_lt_of_gt hy) (not_lt_of_gt hlt)⟩
          · filter_upwards [Iio_mem_nhds hgt] with y hy
            exact ⟨iff_of_false (not_le_of_gt hy) (not_le_of_gt hgt), iff_of_true hy hgt⟩
        have hind (r : ℕ) (hr : r ∈ Finset.Icc i (i + 1)) :
            ContinuousAt (fun y : ℝ ↦ if k r ≤ y ∧ y < k (r + 1) then (1 : ℝ) else 0) x := by
          refine (continuousAt_const
            (y := if k r ≤ x ∧ x < k (r + 1) then (1 : ℝ) else 0)).congr_of_eventuallyEq ?_
          filter_upwards [hloc r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, by
              have := (Finset.mem_Icc.mp hr).2; omega⟩),
            hloc (r + 1) (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, by
              have := (Finset.mem_Icc.mp hr).2; omega⟩)] with y hyr hyr1
          simp only [hyr, hyr1]
        have hlin1 : ContinuousAt (fun y : ℝ ↦ (y - k i) / (k (i + 1) - k i)) x :=
          ((continuous_id.sub continuous_const).div_const _).continuousAt
        have hlin2 : ContinuousAt (fun y : ℝ ↦ (k (i + 2) - y) / (k (i + 2) - k (i + 1))) x :=
          ((continuous_const.sub continuous_id).div_const _).continuousAt
        have heq_fn : BSpline.basis k 1 i = fun y ↦
            (y - k i) / (k (i + 1) - k i) *
              (if k i ≤ y ∧ y < k (i + 1) then (1 : ℝ) else 0) +
            (k (i + 2) - y) / (k (i + 2) - k (i + 1)) *
              (if k (i + 1) ≤ y ∧ y < k (i + 2) then (1 : ℝ) else 0) := by
          funext y
          simp only [BSpline.basis_succ_apply, Nat.add_zero, show i + 1 + 1 = i + 2 by omega,
            BSpline.basis_zero_apply]
          by_cases h01 : k (i + 1) = k i <;> by_cases h12 : k (i + 2) = k (i + 1) <;>
            simp only [h01, h12, ↓reduceIte, mul_ite, mul_one, mul_zero] <;> split_ifs <;> linarith
        rw [heq_fn]
        exact (hlin1.mul (hind i (by simp))).add (hlin2.mul (hind (i + 1) (by simp)))

private lemma continuousAt_mul_bounded_of_eq_zero {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContinuousAt f x) (hfx : f x = 0) (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1) :
    ContinuousAt (fun y ↦ f y * g y) x := by
  rw [ContinuousAt, hfx, zero_mul, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
    (tendsto_zero_iff_norm_tendsto_zero.mp (hfx ▸ hf.tendsto))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 y)]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg1 y)

private lemma mem_filter_of_monotone_card_eq {a b r : ℕ} (hab : a < b) {k : ℕ → ℝ}
    {x : ℝ} (hcard : ((Finset.Icc a b).filter (fun s ↦ k s = x)).card = b - a)
    (ha : k a ≠ x) (hr1 : a < r) (hr2 : r ≤ b) : k r = x := by
  by_contra hrx
  have hsub : (Finset.Icc a b).filter (fun s ↦ k s = x) ⊆ (Finset.Icc a b) \ {a, r} := by
    intro s hs; rcases Finset.mem_filter.mp hs with ⟨hsIcc, hsx⟩
    refine Finset.mem_sdiff.mpr ⟨hsIcc, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ ha (h ▸ hsx), fun h ↦ hrx (h ▸ hsx)⟩
  have hsub2 : ({a, r} : Finset ℕ) ⊆ Finset.Icc a b := by
    intro s hs; rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact Finset.mem_Icc.mpr ⟨le_rfl, hab.le⟩
    · rcases Finset.mem_singleton.mp hs' with rfl; exact Finset.mem_Icc.mpr ⟨hr1.le, hr2⟩
  have hle := Finset.card_le_card hsub
  rw [hcard, Finset.card_sdiff_of_subset hsub2, Finset.card_pair hr1.ne, Nat.card_Icc] at hle; omega

private lemma mem_filter_of_monotone_card_eq_right {a b r : ℕ} (hab : a < b) {k : ℕ → ℝ}
    {x : ℝ} (hcard : ((Finset.Icc a b).filter (fun s ↦ k s = x)).card = b - a)
    (hb : k b ≠ x) (hr1 : a ≤ r) (hr2 : r < b) : k r = x := by
  by_contra hrx
  have hsub : (Finset.Icc a b).filter (fun s ↦ k s = x) ⊆ (Finset.Icc a b) \ {r, b} := by
    intro s hs; rcases Finset.mem_filter.mp hs with ⟨hsIcc, hsx⟩
    refine Finset.mem_sdiff.mpr ⟨hsIcc, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hrx (h ▸ hsx), fun h ↦ hb (h ▸ hsx)⟩
  have hsub2 : ({r, b} : Finset ℕ) ⊆ Finset.Icc a b := by
    intro s hs; rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact Finset.mem_Icc.mpr ⟨hr1, hr2.le⟩
    · rcases Finset.mem_singleton.mp hs' with rfl; exact Finset.mem_Icc.mpr ⟨hab.le, le_rfl⟩
  have hle := Finset.card_le_card hsub
  rw [hcard, Finset.card_sdiff_of_subset hsub2, Finset.card_pair hr2.ne, Nat.card_Icc] at hle; omega

private lemma basis_left_pow {k : ℕ → ℝ} (hk : Monotone k) (m i : ℕ) {x : ℝ} (hki : k i < x)
    (heq : ∀ r ∈ Finset.Icc (i + 1) (i + m), k r = x) (hxle : x ≤ k (i + m + 1)) {y : ℝ}
    (hy : y ∈ Set.Ioo (k i) x) :
    BSpline.basis k m i y = ((y - k i) / (x - k i)) ^ m := by
  induction m generalizing i with
  | zero =>
    rw [BSpline.basis_zero_apply, pow_zero, ite_eq_left ⟨hy.1.le, lt_of_lt_of_le hy.2 hxle⟩]
  | succ m ih =>
    have hm1 : k (i + m + 1) = x := heq (i + m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hm0 : k (i + 1) = x := heq (i + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hz2 : (if k (i + m + 2) = k (i + 1) then 0
        else (k (i + m + 2) - y) / (k (i + m + 2) - k (i + 1)) *
          BSpline.basis k m (i + 1) y) = 0 := by
      by_cases htop : k (i + m + 2) = k (i + 1)
      · rw [ite_eq_left htop]
      · have hlt_y : y < k (i + 1) := by rw [hm0]; exact hy.2
        rw [ite_eq_right htop, BSpline.basis_eq_zero_of_lt hk hlt_y, mul_zero]
    rw [BSpline.basis_succ_apply, ite_eq_right (fun h ↦ by linarith), hz2, add_zero, hm1,
      ih i hki (fun r hr ↦ heq r (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hr).1, by have := (Finset.mem_Icc.mp hr).2; omega⟩)) hm1.ge hy,
      pow_succ']

private lemma basis_right_pow_Ioo {k : ℕ → ℝ} (hk : Monotone k) (m i : ℕ) {x : ℝ} (hki : k i ≤ x)
    (heq : ∀ r ∈ Finset.Icc (i + 1) (i + m), k r = x) (hkr : x < k (i + m + 1)) {y : ℝ}
    (hy : y ∈ Set.Ioo x (k (i + m + 1))) :
    BSpline.basis k m i y = ((k (i + m + 1) - y) / (k (i + m + 1) - x)) ^ m := by
  induction m generalizing i with
  | zero =>
    rw [BSpline.basis_zero_apply, pow_zero, ite_eq_left ⟨hki.trans hy.1.le, hy.2⟩]
  | succ m ih =>
    have hm1 : k (i + m + 1) = x := heq (i + m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have h1 : k (i + 1) = x := heq (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hkr' : x < k (i + m + 2) := by simpa [Nat.add_assoc] using hkr
    have hz : BSpline.basis k m i y = 0 :=
      BSpline.basis_eq_zero_of_le hk (by rw [hm1]; exact hy.1.le)
    rw [BSpline.basis_succ_apply, hz, mul_zero, ite_self, zero_add,
      ite_eq_right (fun h ↦ by linarith), h1,
      ih (i + 1) (by rw [h1]) (fun r hr ↦ heq r (Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hr).1; omega,
         by have := (Finset.mem_Icc.mp hr).2; omega⟩))
        (by simpa [Nat.add_assoc, Nat.add_left_comm] using hkr)
        (by simpa [Nat.add_assoc, Nat.add_left_comm] using hy),
      show i + 1 + m + 1 = i + m + 2 by omega,
      show i + (m + 1) + 1 = i + m + 2 by omega, pow_succ']

private lemma basis_eval_at_interior_mult_aux {k : ℕ → ℝ} (hk : Monotone k) (m i : ℕ) {x : ℝ}
    (hki : k i ≤ x) (heq : ∀ r ∈ Finset.Icc (i + 1) (i + m), k r = x)
    (hkr : x < k (i + m + 1)) : BSpline.basis k m i x = 1 := by
  induction m generalizing i with
  | zero =>
    rw [BSpline.basis_zero_apply, ite_eq_left ⟨hki, by simpa [Nat.add_assoc] using hkr⟩]
  | succ m ih =>
    have hm1 : k (i + m + 1) = x := heq (i + m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have h1 : k (i + 1) = x := heq (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hkr' : x < k (i + m + 2) := by simpa [Nat.add_assoc] using hkr
    have hz : BSpline.basis k m i x = 0 := BSpline.basis_eq_zero_of_le hk (by rw [hm1])
    have hne : k (i + m + 2) - x ≠ 0 := sub_ne_zero.mpr hkr'.ne'
    rw [BSpline.basis_succ_apply, hz, mul_zero, ite_self, zero_add,
      ite_eq_right (fun h ↦ by linarith), h1, div_self hne, one_mul]
    exact ih (i + 1) (by rw [h1])
      (fun r hr ↦ heq r (Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hr).1; omega,
         by have := (Finset.mem_Icc.mp hr).2; omega⟩))
      (by simpa [Nat.add_assoc, Nat.add_left_comm] using hkr)

private lemma basis_eval_at_interior_mult {k : ℕ → ℝ} (hk : Monotone k) (m i : ℕ) {x : ℝ}
    (hki : k i < x) (heq : ∀ r ∈ Finset.Icc (i + 1) (i + m), k r = x)
    (hkr : x < k (i + m + 1)) : BSpline.basis k m i x = 1 :=
  basis_eval_at_interior_mult_aux hk m i hki.le heq hkr

private lemma continuousAt_basis_of_interior_mult {k : ℕ → ℝ} (hk : Monotone k) (m i : ℕ) {x : ℝ}
    (hki : k i < x) (heq : ∀ r ∈ Finset.Icc (i + 1) (i + m), k r = x)
    (hkr : x < k (i + m + 1)) : ContinuousAt (BSpline.basis k m i) x := by
  have hx1 : BSpline.basis k m i x = 1 := basis_eval_at_interior_mult hk m i hki heq hkr
  have hL : ContinuousWithinAt (BSpline.basis k m i) (Set.Iio x) x := by
    have hcont : ContinuousAt (fun y : ℝ ↦ ((y - k i) / (x - k i)) ^ m) x :=
      (((continuous_id.sub continuous_const).div_const _).pow m).continuousAt
    have hval : ((x - k i) / (x - k i)) ^ m = BSpline.basis k m i x := by
      rw [div_self (sub_ne_zero.mpr hki.ne'), one_pow, hx1]
    have hcw : ContinuousWithinAt (fun y : ℝ ↦ ((y - k i) / (x - k i)) ^ m) (Set.Iio x) x :=
      hcont.continuousWithinAt
    rw [ContinuousWithinAt, hval] at hcw
    refine hcw.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hki)] with y hy1 hy2
    exact (basis_left_pow hk m i hki heq hkr.le ⟨hy2, hy1⟩).symm
  have hR : ContinuousWithinAt (BSpline.basis k m i) (Set.Ioi x) x := by
    have hcont : ContinuousAt (fun y : ℝ ↦ ((k (i + m + 1) - y) / (k (i + m + 1) - x)) ^ m) x :=
      (((continuous_const.sub continuous_id).div_const _).pow m).continuousAt
    have hval : ((k (i + m + 1) - x) / (k (i + m + 1) - x)) ^ m = BSpline.basis k m i x := by
      rw [div_self (sub_ne_zero.mpr hkr.ne'), one_pow, hx1]
    have hcw : ContinuousWithinAt (fun y : ℝ ↦ ((k (i + m + 1) - y) / (k (i + m + 1) - x)) ^ m)
        (Set.Ioi x) x := hcont.continuousWithinAt
    rw [ContinuousWithinAt, hval] at hcw
    refine hcw.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hkr)] with y hy1 hy2
    exact (basis_right_pow_Ioo hk m i hki.le heq hkr ⟨hy1, hy2⟩).symm
  exact continuousAt_iff_continuous_left_right.mpr
    ⟨continuousWithinAt_Iic_of_Iio hL, continuousWithinAt_Ici_of_Ioi hR⟩

/-- **Interior B-spline continuity**: for any monotone knot vector `k` and degree `1 ≤ p`,
`BSpline.basis k p i` is continuous at every `x : ℝ` of local knot multiplicity at most `p`. -/
theorem continuousAt_basis_of_card_le {k : ℕ → ℝ} (hk : Monotone k) {p : ℕ} (hp : 1 ≤ p)
    (i : ℕ) {x : ℝ} (hmult : ((Finset.Icc i (i + p + 1)).filter (fun r ↦ k r = x)).card ≤ p) :
    ContinuousAt (BSpline.basis k p i) x := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
  clear hp; induction q generalizing i with
  | zero => exact continuousAt_basis_one_of_card_le hk i hmult
  | succ q ih =>
    have hsub1 : ((Finset.Icc i (i + q + 2)).filter (fun r ↦ k r = x)).card ≤ q + 2 :=
      (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.Icc_subset_Icc_right (by omega)))).trans hmult
    have hsub2 : ((Finset.Icc (i + 1) (i + q + 3)).filter (fun r ↦ k r = x)).card ≤ q + 2 :=
      (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.Icc_subset_Icc_left (by omega)))).trans hmult
    by_cases hfull1 : ((Finset.Icc i (i + q + 2)).filter (fun r ↦ k r = x)).card = q + 2 ∧
        k i ≠ x
    · have heq : ∀ r ∈ Finset.Icc (i + 1) (i + (q + 2)), k r = x := fun r hr ↦
        mem_filter_of_monotone_card_eq (by omega : i < i + q + 2)
          (by rw [show i + q + 2 - i = q + 2 by omega]; exact hfull1.1) hfull1.2
          (Finset.mem_Icc.mp hr).1 (by have := (Finset.mem_Icc.mp hr).2; omega)
      have hki1 : k (i + 1) = x := heq (i + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have hkilt : k i < x := lt_of_le_of_ne (hki1 ▸ hk (by omega)) hfull1.2
      have hkr_ne : k (i + (q + 2) + 1) ≠ x := by
        intro hkr
        have hsub : Finset.Icc (i + 1) (i + q + 3) ⊆
            (Finset.Icc i (i + (q + 1 + 1) + 1)).filter (fun r ↦ k r = x) := by
          intro r hr; rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          rcases eq_or_lt_of_le hr2 with rfl | hlt
          · exact hkr
          · exact heq r (Finset.mem_Icc.mpr ⟨hr1, by omega⟩)
        have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
      have hkrgt : x < k (i + (q + 2) + 1) :=
        lt_of_le_of_ne (hki1 ▸ hk (by omega)) hkr_ne.symm
      exact continuousAt_basis_of_interior_mult hk (q + 2) i hkilt heq hkrgt
    · by_cases hfull2 :
          ((Finset.Icc (i + 1) (i + q + 3)).filter (fun r ↦ k r = x)).card = q + 2 ∧
          k (i + q + 3) ≠ x
      · have heq : ∀ r ∈ Finset.Icc (i + 1) (i + (q + 2)), k r = x := fun r hr ↦
          mem_filter_of_monotone_card_eq_right (by omega : i + 1 < i + q + 3)
            (by rw [show i + q + 3 - (i + 1) = q + 2 by omega]; exact hfull2.1) hfull2.2
            (Finset.mem_Icc.mp hr).1 (by have := (Finset.mem_Icc.mp hr).2; omega)
        have hki1 : k (i + 1) = x := heq (i + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        have hki_ne : k i ≠ x := by
          intro hki
          have hsub : Finset.Icc i (i + q + 2) ⊆
              (Finset.Icc i (i + (q + 1 + 1) + 1)).filter (fun r ↦ k r = x) := by
            intro r hr; rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
            rcases eq_or_lt_of_le hr1 with rfl | hgt
            · exact hki
            · exact heq r (Finset.mem_Icc.mpr ⟨hgt, by omega⟩)
          have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
        have hkilt : k i < x := lt_of_le_of_ne (hki1 ▸ hk (by omega)) hki_ne
        have hne : k (i + (q + 2) + 1) ≠ x := by
          rw [show i + (q + 2) + 1 = i + q + 3 by omega]; exact hfull2.2
        have hkrgt : x < k (i + (q + 2) + 1) :=
          lt_of_le_of_ne (hki1 ▸ hk (by omega)) hne.symm
        exact continuousAt_basis_of_interior_mult hk (q + 2) i hkilt heq hkrgt
      · have hfun : BSpline.basis k (q + 2) i = fun y ↦
            (if k (i + q + 2) = k i then 0
             else ((y - k i) / (k (i + q + 2) - k i)) * BSpline.basis k (q + 1) i y) +
            (if k (i + q + 3) = k (i + 1) then 0
             else ((k (i + q + 3) - y) / (k (i + q + 3) - k (i + 1))) *
               BSpline.basis k (q + 1) (i + 1) y) := by
          funext y; rw [BSpline.basis_succ_apply]; ring_nf
        rw [hfun]; refine ContinuousAt.add ?_ ?_
        · by_cases heq : k (i + q + 2) = k i
          · simp [heq, continuousAt_const]
          · simp only [heq, ↓reduceIte]
            have hlin : ContinuousAt (fun y : ℝ ↦ (y - k i) / (k (i + q + 2) - k i)) x :=
              ((continuous_id.sub continuous_const).div_const _).continuousAt
            rcases lt_or_eq_of_le hsub1 with hlt | hcard
            · exact hlin.mul (ih i (Nat.lt_succ_iff.mp hlt))
            · have hki : k i = x := by_contra fun hne ↦ hfull1 ⟨hcard, hne⟩
              exact continuousAt_mul_bounded_of_eq_zero hlin (by simp [hki])
                (BSpline.basis_nonneg hk (q + 1) i) (BSpline.basis_le_one hk (q + 1) i)
        · by_cases heq : k (i + q + 3) = k (i + 1)
          · simp [heq, continuousAt_const]
          · simp only [heq, ↓reduceIte]
            have hlin : ContinuousAt (fun y : ℝ ↦ (k (i + q + 3) - y) /
                (k (i + q + 3) - k (i + 1))) x :=
              ((continuous_const.sub continuous_id).div_const _).continuousAt
            rcases lt_or_eq_of_le hsub2 with hlt | hcard
            · have hle' : ((Finset.Icc (i + 1) (i + 1 + (q + 1) + 1)).filter
                  (fun r ↦ k r = x)).card ≤ q + 1 := by
                have hsub_le : ((Finset.Icc (i + 1) (i + 1 + (q + 1) + 1)).filter
                    (fun r ↦ k r = x)).card ≤
                    ((Finset.Icc (i + 1) (i + q + 3)).filter (fun r ↦ k r = x)).card :=
                  Finset.card_le_card
                    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (by omega)))
                omega
              exact hlin.mul (ih (i + 1) hle')
            · have hkq3 : k (i + q + 3) = x := by_contra fun hne ↦ hfull2 ⟨hcard, hne⟩
              exact continuousAt_mul_bounded_of_eq_zero hlin (by simp [hkq3])
                (BSpline.basis_nonneg hk (q + 1) (i + 1)) (BSpline.basis_le_one hk (q + 1) (i + 1))

/-- On `IsOpenUnitKnot k p N`, every active B-spline (`i < N`) is continuous at every interior
point `x ∈ Set.Ioo (0 : ℝ) 1` (including every interior knot). -/
theorem IsOpenUnitKnot.continuousAt_basis_of_mem_Ioo {k : ℕ → ℝ} {p N : ℕ}
    (hk : IsOpenUnitKnot k p N) {i : ℕ} (hi : i < N) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousAt (BSpline.basis k p i) x := by
  refine continuousAt_basis_of_card_le hk.monotone hk.one_le_deg i ?_
  have hsub : (Finset.Icc i (i + p + 1)).filter (fun r ↦ k r = x) ⊆
      (Finset.range (N + p + 1)).filter (fun r ↦ k r = x) :=
    Finset.filter_subset_filter _ fun r hr ↦
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hr).2; omega)
  exact (Finset.card_le_card hsub).trans (hk.card_internal_knot_le_deg hx)

/-- Arbitrary finite linear combination $\sum_r c_r \hat{\mathbf{g}}_r$ of refined parametric
basis functions (`\label{secProperties}`, Property i). -/
noncomputable def refinedLinComb (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {NbarU NbarV : ℕ}
    (c : RefinedDof NbarU NbarV → ℝ) (uv : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ∑ r : RefinedDof NbarU NbarV, c r • refinedBasis kbarU kbarV pu pv r uv
theorem refinedLinComb_def (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {NbarU NbarV : ℕ}
    (c : RefinedDof NbarU NbarV → ℝ) : refinedLinComb kbarU kbarV pu pv c =
    fun uv ↦ ∑ r : RefinedDof NbarU NbarV, c r • refinedBasis kbarU kbarV pu pv r uv := rfl
@[simp, grind =] theorem refinedLinComb_apply (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {NbarU NbarV : ℕ}
    (c : RefinedDof NbarU NbarV → ℝ) (uv : Fin 2 → ℝ) : refinedLinComb kbarU kbarV pu pv c uv =
    ∑ r : RefinedDof NbarU NbarV, c r • refinedBasis kbarU kbarV pu pv r uv := rfl

private lemma refinedLinComb_u_eq_sum (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {NbarU NbarV : ℕ}
    (c : RefinedDof NbarU NbarV → ℝ) (v : ℝ) :
    (fun u' ↦ refinedLinComb kbarU kbarV pu pv c ![u', v] 0) =
      ∑ r : RefinedDof NbarU NbarV, fun u' ↦ c r * refinedBasis kbarU kbarV pu pv r ![u', v] 0 := by
  funext u'; simp [refinedLinComb_apply, Finset.sum_apply]

private lemma refinedLinComb_v_eq_sum (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {NbarU NbarV : ℕ}
    (c : RefinedDof NbarU NbarV → ℝ) (u : ℝ) :
    (fun v' ↦ refinedLinComb kbarU kbarV pu pv c ![u, v'] 1) =
      ∑ r : RefinedDof NbarU NbarV, fun v' ↦ c r * refinedBasis kbarU kbarV pu pv r ![u, v'] 1 := by
  funext v'; simp [refinedLinComb_apply, Finset.sum_apply]

/-- Exact `$u$`-derivative of an arbitrary refined-basis linear combination away from `kbarU` knots.
-/
theorem hasDerivAt_refinedLinComb_u {kbarU : ℕ → ℝ} (hkU : Monotone kbarU) (kbarV : ℕ → ℝ)
    {pu : ℕ} (hpu : 1 ≤ pu) (pv : ℕ) {NbarU NbarV : ℕ} (c : RefinedDof NbarU NbarV → ℝ)
    {u : ℝ} (hu : ∀ m, u ≠ kbarU m) (v : ℝ) :
    HasDerivAt (fun u' ↦ refinedLinComb kbarU kbarV pu pv c ![u', v] 0)
      (∑ r : RefinedDof NbarU NbarV, c r * match r with
        | .uDir s t => refinedBasisDiv kbarU kbarV pu pv (.uDir s t) ![u, v]
        | .vDir _ _ => 0) u := by
  rw [refinedLinComb_u_eq_sum]; refine HasDerivAt.sum fun r _ ↦ ?_
  cases r with
  | uDir s t => simpa [refinedBasis_uDir, refinedBasisDiv_uDir, primalDivU_apply] using
      (hasDerivAt_primalBasisU hkU kbarV hpu pv s.val (t.val + 1) hu v).const_mul (c (.uDir s t))
  | vDir s t => simpa [refinedBasis_vDir, primalBasisV_zero] using hasDerivAt_const u (0 : ℝ)

/-- Exact `$v$`-derivative of an arbitrary refined-basis linear combination away from `kbarV` knots.
-/
theorem hasDerivAt_refinedLinComb_v (kbarU : ℕ → ℝ) {kbarV : ℕ → ℝ} (hkV : Monotone kbarV)
    (pu : ℕ) {pv : ℕ} (hpv : 1 ≤ pv) {NbarU NbarV : ℕ} (c : RefinedDof NbarU NbarV → ℝ)
    (u : ℝ) {v : ℝ} (hv : ∀ m, v ≠ kbarV m) :
    HasDerivAt (fun v' ↦ refinedLinComb kbarU kbarV pu pv c ![u, v'] 1)
      (∑ r : RefinedDof NbarU NbarV, c r * match r with
        | .uDir _ _ => 0
        | .vDir s t => refinedBasisDiv kbarU kbarV pu pv (.vDir s t) ![u, v]) v := by
  rw [refinedLinComb_v_eq_sum]; refine HasDerivAt.sum fun r _ ↦ ?_
  cases r with
  | uDir s t => simpa [refinedBasis_vDir, primalBasisU_one] using hasDerivAt_const v (0 : ℝ)
  | vDir s t => simpa [refinedBasis_vDir, refinedBasisDiv_vDir, primalDivV_apply] using
      (hasDerivAt_primalBasisV kbarU hkV pu hpv (s.val + 1) t.val u hv).const_mul (c (.vDir s t))

/-- **Property (i) — Exact pointwise parametric divergence** of an arbitrary refined-basis
linear combination away from knot lines. -/
theorem deriv_refinedLinComb_eq_sum_refinedBasisDiv {kbarU kbarV : ℕ → ℝ} (hkU : Monotone kbarU)
    (hkV : Monotone kbarV) {pu pv : ℕ} (hpu : 1 ≤ pu) (hpv : 1 ≤ pv) {NbarU NbarV : ℕ}
    (c : RefinedDof NbarU NbarV → ℝ) {u v : ℝ} (hu : ∀ m, u ≠ kbarU m) (hv : ∀ m, v ≠ kbarV m) :
    paramDiv (refinedLinComb kbarU kbarV pu pv c) ![u, v] =
      ∑ r : RefinedDof NbarU NbarV, c r * refinedBasisDiv kbarU kbarV pu pv r ![u, v] := by
  simp only [paramDiv_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [(hasDerivAt_refinedLinComb_u hkU kbarV hpu pv c hu v).deriv,
    (hasDerivAt_refinedLinComb_v kbarU hkV pu hpv c u hv).deriv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; cases r <;> simp

/-- **Property (i) — Parametric `$u$`-normal trace continuity across interior knot lines**
(`u ∈ (0, 1)`, including every interior knot `u = kbarU m`) for any refined linear combination. -/
theorem continuousAt_refinedLinComb_u {kbarU : ℕ → ℝ} (kbarV : ℕ → ℝ) {pu pv NbarU NbarV : ℕ}
    (hkU : IsOpenUnitKnot kbarU pu NbarU) (c : RefinedDof NbarU NbarV → ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (v : ℝ) :
    ContinuousAt (fun u' ↦ refinedLinComb kbarU kbarV pu pv c ![u', v] 0) u := by
  rw [refinedLinComb_u_eq_sum]
  have hsum : (∑ r : RefinedDof NbarU NbarV,
      fun u' ↦ c r * refinedBasis kbarU kbarV pu pv r ![u', v] 0) =
      fun u' ↦ ∑ r : RefinedDof NbarU NbarV,
        c r * refinedBasis kbarU kbarV pu pv r ![u', v] 0 := by ext u'; simp
  rw [hsum]
  refine Finset.induction_on Finset.univ (by simp [continuousAt_const]) fun r s hrs ihs ↦ ?_
  simp only [Finset.sum_insert hrs]
  refine (ContinuousAt.const_mul ?_ (c r)).add ihs
  cases r with
  | uDir s t =>
      simpa [refinedBasis_uDir, primalBasisU_zero] using
        ((hkU.continuousAt_basis_of_mem_Ioo s.isLt hu).mul_const
          (BSpline.currySchoenberg kbarV (pv - 1) (t.val + 1) v))
  | vDir s t => simp [refinedBasis_vDir, primalBasisV_zero, continuousAt_const]

/-- **Property (i) — Parametric `$v$`-normal trace continuity across interior knot lines**
(`v ∈ (0, 1)`, including every interior knot `v = kbarV m`) for any refined linear combination. -/
theorem continuousAt_refinedLinComb_v (kbarU : ℕ → ℝ) {kbarV : ℕ → ℝ} {pu pv NbarU NbarV : ℕ}
    (hkV : IsOpenUnitKnot kbarV pv NbarV) (c : RefinedDof NbarU NbarV → ℝ)
    (u : ℝ) {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousAt (fun v' ↦ refinedLinComb kbarU kbarV pu pv c ![u, v'] 1) v := by
  rw [refinedLinComb_v_eq_sum]
  have hsum : (∑ r : RefinedDof NbarU NbarV,
      fun v' ↦ c r * refinedBasis kbarU kbarV pu pv r ![u, v'] 1) =
      fun v' ↦ ∑ r : RefinedDof NbarU NbarV,
        c r * refinedBasis kbarU kbarV pu pv r ![u, v'] 1 := by ext v'; simp
  rw [hsum]
  refine Finset.induction_on Finset.univ (by simp [continuousAt_const]) fun r s hrs ihs ↦ ?_
  simp only [Finset.sum_insert hrs]
  refine (ContinuousAt.const_mul ?_ (c r)).add ihs
  cases r with
  | uDir s t => simp [primalBasisU_one, continuousAt_const]
  | vDir s t =>
      simpa [refinedBasis_vDir, primalBasisV_one] using
        ((hkV.continuousAt_basis_of_mem_Ioo t.isLt hv).const_mul
          (BSpline.currySchoenberg kbarU (pu - 1) (s.val + 1) u))

/-- **Property (i) — Physical Piola `$u$`-normal trace continuity across interior knot lines**
on any regular curvilinear patch `P`. -/
theorem continuousAt_piolaMap_conormalU_refinedLinComb (P : CurvilinearPatch)
    (hreg : ∀ uv ∈ unitParamSquare, P.normalVec uv ≠ 0)
    {kbarU : ℕ → ℝ} (kbarV : ℕ → ℝ) {pu pv NbarU NbarV : ℕ}
    (hkU : IsOpenUnitKnot kbarU pu NbarU) (c : RefinedDof NbarU NbarV → ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousAt (fun u' ↦ dotProduct (P.piolaMap (refinedLinComb kbarU kbarV pu pv c) ![u', v])
      (crossProduct (P.tangentV ![u', v]) (P.unitNormal ![u', v]))) u := by
  refine (continuousAt_refinedLinComb_u (pu := pu) (pv := pv) kbarV hkU c hu v).congr ?_
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with u' hu'
  exact (P.dotProduct_piolaMap_conormalU _ (hreg ![u', v] ⟨⟨hu'.1.le, hu'.2.le⟩, hv⟩)).symm

/-- **Property (i) — Physical Piola `$v$`-normal trace continuity across interior knot lines**
on any regular curvilinear patch `P`. -/
theorem continuousAt_piolaMap_conormalV_refinedLinComb (P : CurvilinearPatch)
    (hreg : ∀ uv ∈ unitParamSquare, P.normalVec uv ≠ 0)
    (kbarU : ℕ → ℝ) {kbarV : ℕ → ℝ} {pu pv NbarU NbarV : ℕ}
    (hkV : IsOpenUnitKnot kbarV pv NbarV) (c : RefinedDof NbarU NbarV → ℝ)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousAt (fun v' ↦ dotProduct (P.piolaMap (refinedLinComb kbarU kbarV pu pv c) ![u, v'])
      (crossProduct (P.unitNormal ![u, v']) (P.tangentU ![u, v']))) v := by
  refine (continuousAt_refinedLinComb_v (pu := pu) (pv := pv) kbarU hkV c u hv).congr ?_
  filter_upwards [Ioo_mem_nhds hv.1 hv.2] with v' hv'
  exact (P.dotProduct_piolaMap_conormalV _ (hreg ![u, v'] ⟨hu, ⟨hv'.1.le, hv'.2.le⟩⟩)).symm

end PropertyOneDivConformity

/-! ### 2. Loop–Star–Harmonic Scalar-Potential Annihilation (Section III.D, Eqs. (35)–(38)) -/

section LoopStarHarmonicAnnihilation

/-- Combined loop–harmonic mapping matrix $[\mathbf{L} \;\; \mathbf{H}]$ (or dual
$[\widetilde{\mathbf{L}} \;\; \widetilde{\mathbf{H}}]$) formed by horizontal concatenation. -/
def combinedLoopHarmonicMatrix {ι κL κH R : Type*}
    (L : Matrix ι κL R) (H : Matrix ι κH R) : Matrix ι (κL ⊕ κH) R :=
  Matrix.of fun i j ↦ Sum.elim (L i) (H i) j
theorem combinedLoopHarmonicMatrix_def {ι κL κH R : Type*}
    (L : Matrix ι κL R) (H : Matrix ι κH R) :
    combinedLoopHarmonicMatrix L H = Matrix.of fun i j ↦ Sum.elim (L i) (H i) j := rfl
@[simp, grind =] theorem combinedLoopHarmonicMatrix_apply_inl {ι κL κH R : Type*}
    (L : Matrix ι κL R) (H : Matrix ι κH R) (i : ι) (j : κL) :
    combinedLoopHarmonicMatrix L H i (.inl j) = L i j := rfl
@[simp, grind =] theorem combinedLoopHarmonicMatrix_apply_inr {ι κL κH R : Type*}
    (L : Matrix ι κL R) (H : Matrix ι κH R) (i : ι) (j : κH) :
    combinedLoopHarmonicMatrix L H i (.inr j) = H i j := rfl

/-- Left multiplication distributes over `combinedLoopHarmonicMatrix`. -/
theorem mul_combinedLoopHarmonicMatrix {ι₁ ι₂ κL κH R : Type*} [Fintype ι₂]
    [NonUnitalNonAssocSemiring R] (A : Matrix ι₁ ι₂ R) (L : Matrix ι₂ κL R) (H : Matrix ι₂ κH R) :
    A * combinedLoopHarmonicMatrix L H = combinedLoopHarmonicMatrix (A * L) (A * H) := by
  ext i j; rcases j with j | j <;> rfl

/-- Vanishing characterization of `combinedLoopHarmonicMatrix L H`. -/
theorem combinedLoopHarmonicMatrix_eq_zero_iff {ι κL κH R : Type*} [Zero R]
    (L : Matrix ι κL R) (H : Matrix ι κH R) :
    combinedLoopHarmonicMatrix L H = 0 ↔ L = 0 ∧ H = 0 := by
  refine ⟨fun h0 ↦ ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩, fun ⟨hL, hH⟩ ↦ ?_⟩
  · simpa using congrFun (congrFun h0 i) (.inl j)
  · simpa using congrFun (congrFun h0 i) (.inr j)
  · ext i j; rcases j with j | j <;> simp [hL, hH]

section Equations25to28
/-- Integrability of the 3D Helmholtz Green's kernel on `unitSquare2D ×ˢ unitSquare2D`. -/
abbrev GreenInt (k : ℂ) {nA : ℕ} (patches : Fin nA → CurvilinearPatch) : Prop :=
  ∀ a b : Fin nA, IntegrableOn (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
    helmholtzGreen3D k ((patches a).chart (ofPair pq.1)) ((patches b).chart (ofPair pq.2)))
    (unitSquare2D ×ˢ unitSquare2D)
/-- Almost-everywhere measurability of parametric divergences on `unitSquare2D`. -/
abbrev DivMeas {nA : ℕ} {ι : Type*}
    (f : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  ∀ (n : ι) (a : Fin nA), AEStronglyMeasurable (fun p : ℝ × ℝ ↦ paramDiv (f n a) (ofPair p))
    (volume.restrict unitSquare2D)
/-- Uniform boundedness of parametric divergences on `unitSquare2D`. -/
abbrev DivBdd {nA : ℕ} {ι : Type*}
    (f : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  ∀ (n : ι) (a : Fin nA), ∃ B : ℝ, ∀ p ∈ unitSquare2D, |paramDiv (f n a) (ofPair p)| ≤ B
/-- Solenoidality of every column of `M` with respect to basis `f`. -/
abbrev SolenoidalCols {nA : ℕ} {ι κ : Type*} [Fintype ι] (M : Matrix ι κ ℂ)
    (f : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  ∀ (j : κ) (b : Fin nA), ∀ q ∈ unitSquare2D,
    ∑ n : ι, M n j * (paramDiv (f n b) (ofPair q) : ℂ) = 0

private lemma solenoidalCols_combinedLoopHarmonic {nA : ℕ} {ι κL κH : Type*} [Fintype ι]
    {L : Matrix ι κL ℂ} {H : Matrix ι κH ℂ} {f : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hL : SolenoidalCols L f) (hH : SolenoidalCols H f) :
    SolenoidalCols (combinedLoopHarmonicMatrix L H) f := fun j b q hq ↦ by
  rcases j with j | j
  · simpa [combinedLoopHarmonicMatrix_apply_inl] using hL j b q hq
  · simpa [combinedLoopHarmonicMatrix_apply_inr] using hH j b q hq

variable (k ktilde : ℂ) {nA : ℕ} (patches : Fin nA → CurvilinearPatch) {ι : Type*} [Fintype ι]
variable (fhat ftildeHat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ))

/-- **Eq. (35) — Primal local-loop scalar-potential annihilation**:
$\mathbf{T}_{\Phi, k} \mathbf{\Lambda} = \mathbf{0}$ and
$\mathbf{\Lambda}^\mathrm{T} \mathbf{T}_{\Phi, k} = \mathbf{0}$. -/
theorem primal_loop_scalarPotential_annihilation (hK : GreenInt k patches)
    (hdiv_meas : DivMeas fhat) (hdiv_bdd : DivBdd fhat) {κL : Type*} {L : Matrix ι κL ℂ}
    (hL : SolenoidalCols L fhat) :
    scalarPotentialMatrix k patches fhat * L = 0 ∧
      Lᵀ * scalarPotentialMatrix k patches fhat = 0 :=
  scalarPotentialMatrix_mul_eq_zero_of_solenoidal k patches fhat hK hdiv_meas hdiv_bdd hL

/-- **Eq. (36) — Primal global-harmonic scalar-potential annihilation**:
$\mathbf{T}_{\Phi, k} \mathbf{H} = \mathbf{0}$ and
$\mathbf{H}^\mathrm{T} \mathbf{T}_{\Phi, k} = \mathbf{0}$. -/
theorem primal_harmonic_scalarPotential_annihilation (hK : GreenInt k patches)
    (hdiv_meas : DivMeas fhat) (hdiv_bdd : DivBdd fhat) {κH : Type*} {H : Matrix ι κH ℂ}
    (hH : SolenoidalCols H fhat) :
    scalarPotentialMatrix k patches fhat * H = 0 ∧
      Hᵀ * scalarPotentialMatrix k patches fhat = 0 :=
  scalarPotentialMatrix_mul_eq_zero_of_solenoidal k patches fhat hK hdiv_meas hdiv_bdd hH

/-- **Eqs. (35)–(36) combined — Primal loop–harmonic scalar-potential annihilation**:
$\mathbf{T}_{\Phi, k} [\mathbf{\Lambda}\;\mathbf{H}] = \mathbf{0}$ and
$[\mathbf{\Lambda}\;\mathbf{H}]^\mathrm{T} \mathbf{T}_{\Phi, k} = \mathbf{0}$. -/
theorem primal_combinedLoopHarmonic_scalarPotential_annihilation (hK : GreenInt k patches)
    (hdiv_meas : DivMeas fhat) (hdiv_bdd : DivBdd fhat)
    {κL κH : Type*} {L : Matrix ι κL ℂ} {H : Matrix ι κH ℂ}
    (hL : SolenoidalCols L fhat) (hH : SolenoidalCols H fhat) :
    scalarPotentialMatrix k patches fhat * combinedLoopHarmonicMatrix L H = 0 ∧
      (combinedLoopHarmonicMatrix L H)ᵀ * scalarPotentialMatrix k patches fhat = 0 :=
  scalarPotentialMatrix_mul_eq_zero_of_solenoidal k patches fhat hK hdiv_meas hdiv_bdd
    (solenoidalCols_combinedLoopHarmonic hL hH)

/-- **Eq. (37) — Dual loop scalar-potential annihilation**:
$\widetilde{\mathbf{T}}_{\Phi, \tilde k} \widetilde{\mathbf{\Lambda}} = \mathbf{0}$ and
$\widetilde{\mathbf{\Lambda}}^\mathrm{T} \widetilde{\mathbf{T}}_{\Phi, \tilde k} = \mathbf{0}$. -/
theorem dual_loop_scalarPotential_annihilation (hKtilde : GreenInt ktilde patches)
    (htilde_meas : DivMeas ftildeHat) (htilde_bdd : DivBdd ftildeHat)
    {κL : Type*} {Ltilde : Matrix ι κL ℂ} (hLtilde : SolenoidalCols Ltilde ftildeHat) :
    dualScalarPotentialMatrix ktilde patches ftildeHat * Ltilde = 0 ∧
      Ltildeᵀ * dualScalarPotentialMatrix ktilde patches ftildeHat = 0 :=
  scalarPotentialMatrix_mul_eq_zero_of_solenoidal ktilde patches ftildeHat
    hKtilde htilde_meas htilde_bdd hLtilde

/-- **Eq. (38) — Dual harmonic scalar-potential annihilation**:
$\widetilde{\mathbf{T}}_{\Phi, \tilde k} \widetilde{\mathbf{H}} = \mathbf{0}$ and
$\widetilde{\mathbf{H}}^\mathrm{T} \widetilde{\mathbf{T}}_{\Phi, \tilde k} = \mathbf{0}$. -/
theorem dual_harmonic_scalarPotential_annihilation (hKtilde : GreenInt ktilde patches)
    (htilde_meas : DivMeas ftildeHat) (htilde_bdd : DivBdd ftildeHat)
    {κH : Type*} {Htilde : Matrix ι κH ℂ} (hHtilde : SolenoidalCols Htilde ftildeHat) :
    dualScalarPotentialMatrix ktilde patches ftildeHat * Htilde = 0 ∧
      Htildeᵀ * dualScalarPotentialMatrix ktilde patches ftildeHat = 0 :=
  scalarPotentialMatrix_mul_eq_zero_of_solenoidal ktilde patches ftildeHat
    hKtilde htilde_meas htilde_bdd hHtilde

/-- **Eqs. (37)–(38) combined — Dual loop–harmonic scalar-potential annihilation**:
$\widetilde{\mathbf{T}}_{\Phi, \tilde k} [\widetilde{\mathbf{\Lambda}}\;\widetilde{\mathbf{H}}]
= \mathbf{0}$ and
$[\widetilde{\mathbf{\Lambda}}\;\widetilde{\mathbf{H}}]^\mathrm{T}
\widetilde{\mathbf{T}}_{\Phi, \tilde k} = \mathbf{0}$. -/
theorem dual_combinedLoopHarmonic_scalarPotential_annihilation
    (hKtilde : GreenInt ktilde patches) (htilde_meas : DivMeas ftildeHat)
    (htilde_bdd : DivBdd ftildeHat)
    {κL κH : Type*} {Ltilde : Matrix ι κL ℂ} {Htilde : Matrix ι κH ℂ}
    (hLtilde : SolenoidalCols Ltilde ftildeHat) (hHtilde : SolenoidalCols Htilde ftildeHat) :
    dualScalarPotentialMatrix ktilde patches ftildeHat *
        combinedLoopHarmonicMatrix Ltilde Htilde = 0 ∧
      (combinedLoopHarmonicMatrix Ltilde Htilde)ᵀ *
        dualScalarPotentialMatrix ktilde patches ftildeHat = 0 :=
  scalarPotentialMatrix_mul_eq_zero_of_solenoidal ktilde patches ftildeHat
    hKtilde htilde_meas htilde_bdd (solenoidalCols_combinedLoopHarmonic hLtilde hHtilde)

end Equations25to28

/-- Complex-valued primal local loop mapping matrix $\mathbf{\Lambda} \in \mathbb{C}^{N \times
N_{\mathrm{loop}}}$. -/
def primalLoopMatrixComplex (Nu Nv : ℕ) :
    Matrix (PrimalDof Nu Nv) (Fin (Nu - 2) × Fin (Nv - 2)) ℂ :=
  (primalLoopMatrix Nu Nv).map Complex.ofReal
theorem primalLoopMatrixComplex_def (Nu Nv : ℕ) :
    primalLoopMatrixComplex Nu Nv = (primalLoopMatrix Nu Nv).map Complex.ofReal := rfl
@[simp, grind =] theorem primalLoopMatrixComplex_apply (Nu Nv : ℕ) (d : PrimalDof Nu Nv)
    (ab : Fin (Nu - 2) × Fin (Nv - 2)) :
    primalLoopMatrixComplex Nu Nv d ab = (primalLoopMatrix Nu Nv d ab : ℂ) := rfl

/-- Full column rank (`Function.Injective mulVec`) of `primalLoopMatrixComplex Nu Nv`. -/
theorem primalLoopMatrixComplex_mulVec_injective (Nu Nv : ℕ) :
    Function.Injective (primalLoopMatrixComplex Nu Nv).mulVec := by
  intro x y hxy
  have hre : (primalLoopMatrix Nu Nv).mulVec (fun ab ↦ (x ab).re) =
      (primalLoopMatrix Nu Nv).mulVec (fun ab ↦ (y ab).re) := by
    ext d; simpa [Matrix.mulVec, dotProduct] using congrArg Complex.re (congr_fun hxy d)
  have him : (primalLoopMatrix Nu Nv).mulVec (fun ab ↦ (x ab).im) =
      (primalLoopMatrix Nu Nv).mulVec (fun ab ↦ (y ab).im) := by
    ext d; simpa [Matrix.mulVec, dotProduct] using congrArg Complex.im (congr_fun hxy d)
  ext ab; exact Complex.ext (congr_fun (primalLoopMatrix_mulVec_injective Nu Nv hre) ab)
    (congr_fun (primalLoopMatrix_mulVec_injective Nu Nv him) ab)

private lemma ae_notMem_knot_lines (ku kv : ℕ → ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂volume, (∀ m, p.1 ≠ ku m) ∧ (∀ m, p.2 ≠ kv m) := by
  have hu : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ∉ Set.range ku := by
    have h0 : (volume : Measure (ℝ × ℝ)) (Set.range ku ×ˢ Set.univ) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod,
        (Set.countable_range ku).measure_zero volume, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr h0] with p hp hmem; exact hp ⟨hmem, Set.mem_univ _⟩
  have hv : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ∉ Set.range kv := by
    have h0 : (volume : Measure (ℝ × ℝ)) (Set.univ ×ˢ Set.range kv) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod,
        (Set.countable_range kv).measure_zero volume, mul_zero]
    filter_upwards [compl_mem_ae_iff.mpr h0] with p hp hmem; exact hp ⟨Set.mem_univ _, hmem⟩
  filter_upwards [hu, hv] with p hpu hpv
  exact ⟨fun m h ↦ hpu ⟨m, h.symm⟩, fun m h ↦ hpv ⟨m, h.symm⟩⟩

private lemma scalarPotentialMatrix_primalBasis_eq_div (k : ℂ) (P : CurvilinearPatch)
    {ku kv : ℕ → ℝ} (hku : Monotone ku) (hkv : Monotone kv) {pu pv Nu Nv : ℕ}
    (hpu : 1 ≤ pu) (hpv : 1 ≤ pv) (m n : PrimalDof Nu Nv) :
    scalarPotentialMatrix k ![P] (fun d _ ↦ primalBasis ku kv pu pv d) m n =
      scalarPotentialChargeForm k ![P] (fun _ uv ↦ (primalBasisDiv ku kv pu pv m uv : ℂ))
        (fun _ uv ↦ (primalBasisDiv ku kv pu pv n uv : ℂ)) := by
  have hS : MeasurableSet unitSquare2D := measurableSet_Icc.prod measurableSet_Icc
  have hae (d : PrimalDof Nu Nv) : ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ unitSquare2D →
      (paramDiv (primalBasis ku kv pu pv d) (ofPair p) : ℂ) =
        (primalBasisDiv ku kv pu pv d (ofPair p) : ℂ) := by
    filter_upwards [ae_notMem_knot_lines ku kv] with p ⟨hu, hv⟩ _
    congr 1; rw [paramDiv_def]; exact deriv_primalBasis_eq_primalBasisDiv hku hkv hpu hpv d hu hv
  rw [scalarPotentialMatrix_apply, scalarPotentialChargeForm_def, scalarPotentialChargeForm_def]
  congr 1; simp only [Fin.sum_univ_one]; refine setIntegral_congr_ae hS ?_
  filter_upwards [hae m] with p hp hpS; refine setIntegral_congr_ae hS ?_
  filter_upwards [hae n] with q hq hqS; rw [hp hpS, hq hqS]

private lemma abs_currySchoenberg_le {k : ℕ → ℝ} (hk : Monotone k) (q i : ℕ) (x : ℝ) :
    |BSpline.currySchoenberg k q i x| ≤ |((q + 1 : ℕ) : ℝ) / (k (i + q + 1) - k i)| := by
  rw [BSpline.currySchoenberg_apply]; split_ifs with h
  · rw [abs_zero]; exact abs_nonneg _
  · rw [abs_mul, abs_of_nonneg (BSpline.basis_nonneg hk q i x)]
    exact mul_le_of_le_one_right (abs_nonneg _) (BSpline.basis_le_one hk q i x)

private lemma measurable_primalBasisDiv {ku kv : ℕ → ℝ} (pu pv : ℕ) {Nu Nv : ℕ}
    (d : PrimalDof Nu Nv) : Measurable fun p : ℝ × ℝ ↦ primalBasisDiv ku kv pu pv d (ofPair p) := by
  cases d with
  | uDir i j =>
    simp only [primalBasisDiv_uDir, primalDivU_apply, ofPair_zero, ofPair_one]
    exact ((BSpline.measurable_currySchoenberg ku (pu - 1) (i.val + 1)).comp measurable_fst |>.sub
      ((BSpline.measurable_currySchoenberg ku (pu - 1) (i.val + 2)).comp measurable_fst)).mul
      ((BSpline.measurable_currySchoenberg kv (pv - 1) (j.val + 1)).comp measurable_snd)
  | vDir i j =>
    simp only [primalBasisDiv_vDir, primalDivV_apply, ofPair_zero, ofPair_one]
    exact ((BSpline.measurable_currySchoenberg ku (pu - 1) (i.val + 1)).comp measurable_fst).mul
      (((BSpline.measurable_currySchoenberg kv (pv - 1) (j.val + 1)).comp measurable_snd).sub
        ((BSpline.measurable_currySchoenberg kv (pv - 1) (j.val + 2)).comp measurable_snd))

private lemma exists_bound_primalBasisDiv {ku kv : ℕ → ℝ} (hku : Monotone ku) (hkv : Monotone kv)
    (pu pv : ℕ) {Nu Nv : ℕ} (d : PrimalDof Nu Nv) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ uv : Fin 2 → ℝ, |primalBasisDiv ku kv pu pv d uv| ≤ B := by
  cases d with
  | uDir i j =>
    refine ⟨(|((pu - 1 + 1 : ℕ) : ℝ) / (ku (i.val + 1 + (pu - 1) + 1) - ku (i.val + 1))| +
      |((pu - 1 + 1 : ℕ) : ℝ) / (ku (i.val + 2 + (pu - 1) + 1) - ku (i.val + 2))|) *
      |((pv - 1 + 1 : ℕ) : ℝ) / (kv (j.val + 1 + (pv - 1) + 1) - kv (j.val + 1))|,
      by positivity, fun uv ↦ ?_⟩
    simp only [primalBasisDiv_uDir, primalDivU_apply, abs_mul,
      show i.val + 1 + 1 = i.val + 2 by omega]
    have hb1 := abs_currySchoenberg_le hku (pu - 1) (i.val + 1) (uv 0)
    have hb2 := abs_currySchoenberg_le hku (pu - 1) (i.val + 2) (uv 0)
    have hb3 := abs_currySchoenberg_le hkv (pv - 1) (j.val + 1) (uv 1)
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add hb1 hb2)) hb3
      (abs_nonneg _) (by positivity)
  | vDir i j =>
    refine ⟨|((pu - 1 + 1 : ℕ) : ℝ) / (ku (i.val + 1 + (pu - 1) + 1) - ku (i.val + 1))| *
      (|((pv - 1 + 1 : ℕ) : ℝ) / (kv (j.val + 1 + (pv - 1) + 1) - kv (j.val + 1))| +
      |((pv - 1 + 1 : ℕ) : ℝ) / (kv (j.val + 2 + (pv - 1) + 1) - kv (j.val + 2))|),
      by positivity, fun uv ↦ ?_⟩
    simp only [primalBasisDiv_vDir, primalDivV_apply, abs_mul,
      show j.val + 1 + 1 = j.val + 2 by omega]
    have hb1 := abs_currySchoenberg_le hku (pu - 1) (i.val + 1) (uv 0)
    have hb2 := abs_currySchoenberg_le hkv (pv - 1) (j.val + 1) (uv 1)
    have hb3 := abs_currySchoenberg_le hkv (pv - 1) (j.val + 2) (uv 1)
    exact mul_le_mul hb1 ((abs_sub _ _).trans (add_le_add hb2 hb3))
      (abs_nonneg _) (abs_nonneg _)

/-- **Direct single-patch instantiation of Eq. (35)** on `primalLoopMatrix Nu Nv` and
`primalBasis ku kv pu pv` for arbitrary monotone knot vectors (`1 ≤ pu`, `1 ≤ pv`). -/
theorem scalarPotentialMatrix_primalLoopMatrix_eq_zero (k : ℂ) (P : CurvilinearPatch)
    (hK : IntegrableOn (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
      helmholtzGreen3D k (P.chart (ofPair pq.1)) (P.chart (ofPair pq.2)))
      (unitSquare2D ×ˢ unitSquare2D))
    {ku kv : ℕ → ℝ} (hku : Monotone ku) (hkv : Monotone kv) {pu pv Nu Nv : ℕ}
    (hpu : 1 ≤ pu) (hpv : 1 ≤ pv) :
    let fhat : PrimalDof Nu Nv → Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun d _ ↦ primalBasis ku kv pu pv d
    let TP := scalarPotentialMatrix k ![P] fhat
    let L := primalLoopMatrixComplex Nu Nv
    TP * L = 0 ∧ Lᵀ * TP = 0 := by
  intro fhat TP L
  have hS : MeasurableSet unitSquare2D := measurableSet_Icc.prod measurableSet_Icc
  have hS2 : MeasurableSet (unitSquare2D ×ˢ unitSquare2D) := hS.prod hS
  let term (m n : PrimalDof Nu Nv) (pq : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
    helmholtzGreen3D k (P.chart (ofPair pq.1)) (P.chart (ofPair pq.2)) *
      ((primalBasisDiv ku kv pu pv m (ofPair pq.1) : ℂ) *
        (primalBasisDiv ku kv pu pv n (ofPair pq.2) : ℂ))
  have hint_prod (m n : PrimalDof Nu Nv) :
      IntegrableOn (term m n) (unitSquare2D ×ˢ unitSquare2D) := by
    obtain ⟨Bm, hBm0, hBm⟩ := exists_bound_primalBasisDiv hku hkv pu pv m
    obtain ⟨Bn, hBn0, hBn⟩ := exists_bound_primalBasisDiv hku hkv pu pv n
    have hmeas : AEStronglyMeasurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (primalBasisDiv ku kv pu pv m (ofPair pq.1) : ℂ) *
          (primalBasisDiv ku kv pu pv n (ofPair pq.2) : ℂ))
        (volume.restrict (unitSquare2D ×ˢ unitSquare2D)) :=
      ((Complex.continuous_ofReal.measurable.comp
          ((measurable_primalBasisDiv pu pv m).comp measurable_fst)).mul
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_primalBasisDiv pu pv n).comp measurable_snd))).aestronglyMeasurable
    refine (hK.norm.const_mul (Bm * Bn)).mono' (hK.aestronglyMeasurable.mul hmeas)
      ((ae_restrict_mem hS2).mono fun pq _ ↦ ?_)
    dsimp only [term]; rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hBm _) (hBn _) (abs_nonneg _) hBm0)
      (norm_nonneg _)
  have hsymm : TPᵀ = TP := by
    ext m n; dsimp only [TP, fhat]
    rw [Matrix.transpose_apply, scalarPotentialMatrix_primalBasis_eq_div k P hku hkv hpu hpv,
      scalarPotentialMatrix_primalBasis_eq_div k P hku hkv hpu hpv,
      scalarPotentialChargeForm_def, scalarPotentialChargeForm_def]
    congr 1; simp only [Fin.sum_univ_one]
    have hvol : (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict (unitSquare2D ×ˢ unitSquare2D) =
        (volume.restrict unitSquare2D).prod (volume.restrict unitSquare2D) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [integral_integral_swap (hvol ▸ hint_prod n m)]
    refine setIntegral_congr_fun hS fun q _ ↦ setIntegral_congr_fun hS fun p _ ↦ ?_
    rw [helmholtzGreen3D_symm]; ring
  have hright : TP * L = 0 := by
    ext m ab; dsimp only [TP, fhat, L]; rw [Matrix.mul_apply, Matrix.zero_apply]
    have hpull (n : PrimalDof Nu Nv) :
        scalarPotentialMatrix k ![P] fhat m n * primalLoopMatrixComplex Nu Nv n ab =
        -(∫ pq in unitSquare2D ×ˢ unitSquare2D,
          ((primalLoopMatrix Nu Nv : PrimalDof Nu Nv → _ → ℝ) n ab : ℂ) * term m n pq) := by
      dsimp only [fhat]
      rw [scalarPotentialMatrix_primalBasis_eq_div k P hku hkv hpu hpv m n,
        scalarPotentialChargeForm_def, Fin.sum_univ_one, Fin.sum_univ_one, Matrix.cons_val_zero,
        primalLoopMatrixComplex_apply]
      change -(∫ p in unitSquare2D, ∫ q in unitSquare2D, term m n (p, q)) *
          ((primalLoopMatrix Nu Nv : PrimalDof Nu Nv → _ → ℝ) n ab : ℂ) = _
      rw [← setIntegral_prod (term m n) (μ := volume) (ν := volume) (hint_prod m n),
        neg_mul, mul_comm, ← integral_const_mul]
      rfl
    rw [Finset.sum_congr rfl fun n _ ↦ hpull n]
    simp only [Finset.sum_neg_distrib, neg_eq_zero]
    rw [← integral_finsetSum Finset.univ fun n _ ↦ (hint_prod m n).const_mul _]
    refine (setIntegral_congr_fun hS2 (g := fun _ ↦ (0 : ℂ)) fun pq _ ↦ ?_).trans
      (integral_zero (G := ℂ) (μ := volume.restrict (unitSquare2D ×ˢ unitSquare2D)))
    have h0 : (∑ n : PrimalDof Nu Nv,
        ((primalLoopMatrix Nu Nv : PrimalDof Nu Nv → _ → ℝ) n ab : ℂ) *
          (primalBasisDiv ku kv pu pv n (ofPair pq.2) : ℂ)) = 0 := by
      exact_mod_cast sum_primalLoopMatrix_mul_primalBasisDiv_eq_zero ku kv pu pv ab (ofPair pq.2)
    have hsum : (∑ n : PrimalDof Nu Nv,
        ((primalLoopMatrix Nu Nv : PrimalDof Nu Nv → _ → ℝ) n ab : ℂ) * term m n pq) =
        helmholtzGreen3D k (P.chart (ofPair pq.1)) (P.chart (ofPair pq.2)) *
          (primalBasisDiv ku kv pu pv m (ofPair pq.1) : ℂ) *
          ∑ n : PrimalDof Nu Nv,
            ((primalLoopMatrix Nu Nv : PrimalDof Nu Nv → _ → ℝ) n ab : ℂ) *
              (primalBasisDiv ku kv pu pv n (ofPair pq.2) : ℂ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by dsimp [term]; ring
    rw [hsum, h0, mul_zero]
  have hleft : Lᵀ * TP = 0 := by
    rw [← transpose_eq_zero, transpose_mul, hsymm, transpose_transpose, hright]
  exact ⟨hright, hleft⟩

end LoopStarHarmonicAnnihilation

/-! ### 3. Stream-Function Orthogonality & Exact Calderón Vanishing (`\eqref{vanCond}`) -/

section CalderonVanishing

/-- Two-dimensional surface curl $\mathrm{curl}_{2\mathrm{D}} \psi(u, v) =
(\partial_v \psi(u, v), -\partial_u \psi(u, v))$ on $(u, v) \in \mathbb{R}^2$. -/
noncomputable def curl2D (ψ : (Fin 2 → ℝ) → ℝ) (uv : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![deriv (fun v ↦ ψ ![uv 0, v]) (uv 1), -deriv (fun u ↦ ψ ![u, uv 1]) (uv 0)]
theorem curl2D_def (ψ : (Fin 2 → ℝ) → ℝ) (uv : Fin 2 → ℝ) : curl2D ψ uv =
    ![deriv (fun v ↦ ψ ![uv 0, v]) (uv 1), -deriv (fun u ↦ ψ ![u, uv 1]) (uv 0)] := rfl
@[simp, grind =] theorem curl2D_zero (ψ : (Fin 2 → ℝ) → ℝ) (uv : Fin 2 → ℝ) :
    curl2D ψ uv 0 = deriv (fun v ↦ ψ ![uv 0, v]) (uv 1) := rfl
@[simp, grind =] theorem curl2D_one (ψ : (Fin 2 → ℝ) → ℝ) (uv : Fin 2 → ℝ) :
    curl2D ψ uv 1 = -deriv (fun u ↦ ψ ![u, uv 1]) (uv 0) := rfl

private lemma hasDerivAt_mk0 (u v : ℝ) :
    HasDerivAt (fun u' : ℝ ↦ (![u', v] : Fin 2 → ℝ)) (Pi.single 0 (1 : ℝ)) u := by
  have heq : (fun u' : ℝ ↦ (![u', v] : Fin 2 → ℝ)) =
      fun u' ↦ u' • (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) + ![0, v] := by
    funext u'; ext i; fin_cases i <;> simp
  rw [heq]; simpa using ((hasDerivAt_id u).smul_const (Pi.single 0 (1 : ℝ))).add_const
    (![0, v] : Fin 2 → ℝ)

private lemma hasDerivAt_mk1 (u v : ℝ) :
    HasDerivAt (fun v' : ℝ ↦ (![u, v'] : Fin 2 → ℝ)) (Pi.single 1 (1 : ℝ)) v := by
  have heq : (fun v' : ℝ ↦ (![u, v'] : Fin 2 → ℝ)) =
      fun v' ↦ v' • (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) + ![u, 0] := by
    funext v'; ext i; fin_cases i <;> simp
  rw [heq]; simpa using ((hasDerivAt_id v).smul_const (Pi.single 1 (1 : ℝ))).add_const
    (![u, 0] : Fin 2 → ℝ)

private lemma hasDerivAt_comp_mk0 {f : (Fin 2 → ℝ) → ℝ} {f' : (Fin 2 → ℝ) →L[ℝ] ℝ}
    {u v : ℝ} (hf : HasFDerivAt f f' ![u, v]) :
    HasDerivAt (fun u' ↦ f ![u', v]) (f' (Pi.single 0 1)) u :=
  hf.comp_hasDerivAt u (hasDerivAt_mk0 u v)

private lemma hasDerivAt_comp_mk1 {f : (Fin 2 → ℝ) → ℝ} {f' : (Fin 2 → ℝ) →L[ℝ] ℝ}
    {u v : ℝ} (hf : HasFDerivAt f f' ![u, v]) :
    HasDerivAt (fun v' ↦ f ![u, v']) (f' (Pi.single 1 1)) v :=
  hf.comp_hasDerivAt v (hasDerivAt_mk1 u v)

private lemma intervalIntegral_ibp_zero_ends {f f' g g' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' x) x)
    (hf'c : IntervalIntegrable f' volume 0 1) (hg'c : IntervalIntegrable g' volume 0 1)
    (h0 : f 0 = 0) (h1 : f 1 = 0) :
    (∫ x in (0 : ℝ)..1, f' x * g x) = -(∫ x in (0 : ℝ)..1, f x * g' x) := by
  have h01 : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx ↦ hf x (h01 ▸ hx)) (fun x hx ↦ hg x (h01 ▸ hx)) hf'c hg'c
  rw [h1, h0, zero_mul, zero_mul, sub_zero] at h; linarith

private lemma intervalIntegrable_integral_unit {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun u ↦ ∫ v in (0 : ℝ)..1, f (u, v)) volume 0 1 := by
  have hint : MeasureTheory.Integrable f
      ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1))) := by
    rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact hint.integral_prod_left

private lemma intervalIntegral_swap_unit {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (u, v)) =
      ∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, f (u, v) := by
  have hint : MeasureTheory.Integrable f
      ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1))) := by
    rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact MeasureTheory.integral_integral_swap hint

/-- **General `C²` stream-function Gram orthogonality**: for `ContDiff ℝ 2` stream functions
$\psi, \tilde{\psi}$ on $\mathbb{R}^2$ where $\psi$ vanishes along $\partial([0, 1]^2)$,
`paramGramEntry (curl2D ψ) (curl2D ψtilde) = 0`. -/
theorem paramGramEntry_curl2D_eq_zero {ψ ψtilde : (Fin 2 → ℝ) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hψtilde : ContDiff ℝ 2 ψtilde)
    (hbdry : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ψ ![0, t] = 0 ∧ ψ ![1, t] = 0 ∧ ψ ![t, 0] = 0 ∧ ψ ![t, 1] = 0) :
    paramGramEntry (curl2D ψ) (curl2D ψtilde) = 0 := by
  have h01 : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  let e0 : Fin 2 → ℝ := Pi.single 0 1; let e1 : Fin 2 → ℝ := Pi.single 1 1
  set g1 : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ := fderiv ℝ ψtilde
  set g2 : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ := fderiv ℝ g1
  have hψ_d (uv : Fin 2 → ℝ) : HasFDerivAt ψ (fderiv ℝ ψ uv) uv :=
    (hψ.differentiable (by decide)).differentiableAt.hasFDerivAt
  have hψt_d (uv : Fin 2 → ℝ) : HasFDerivAt ψtilde (g1 uv) uv :=
    (hψtilde.differentiable (by decide)).differentiableAt.hasFDerivAt
  have hg1_cd : ContDiff ℝ 1 g1 := (contDiff_succ_iff_fderiv.mp hψtilde).2.2
  have hg1_d (uv : Fin 2 → ℝ) : HasFDerivAt g1 (g2 uv) uv :=
    (hg1_cd.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have hsymm_g2 (u v : ℝ) : g2 ![u, v] e0 e1 = g2 ![u, v] e1 e0 :=
    (ContDiffAt.isSymmSndFDerivAt hψtilde.contDiffAt (n := 2) (by simp)).eq e0 e1
  have hcont_mk : Continuous (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
  have hcont_g2 (ea eb : Fin 2 → ℝ) : Continuous fun p : ℝ × ℝ ↦ g2 ![p.1, p.2] ea eb :=
    ((((hg1_cd.continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0)).comp hcont_mk).clm_apply
      continuous_const).clm_apply continuous_const)
  have hcont_mix : Continuous fun p : ℝ × ℝ ↦ ψ ![p.1, p.2] * (g2 ![p.1, p.2] e1 e0) :=
    (hψ.continuous.comp hcont_mk).mul (hcont_g2 e1 e0)
  clear_value g1 g2
  have hg1_e1_d (uv : Fin 2 → ℝ) :
      HasFDerivAt (fun p ↦ g1 p e1) ((ContinuousLinearMap.apply ℝ ℝ e1).comp (g2 uv)) uv :=
    (ContinuousLinearMap.apply ℝ ℝ e1).hasFDerivAt.comp uv (hg1_d uv)
  have hd_u_dv_ψt (u v : ℝ) : HasDerivAt (fun u' ↦ g1 ![u', v] e1) (g2 ![u, v] e0 e1) u :=
    hasDerivAt_comp_mk0 (hg1_e1_d ![u, v])
  have hg1_e0_d (uv : Fin 2 → ℝ) :
      HasFDerivAt (fun p ↦ g1 p e0) ((ContinuousLinearMap.apply ℝ ℝ e0).comp (g2 uv)) uv :=
    (ContinuousLinearMap.apply ℝ ℝ e0).hasFDerivAt.comp uv (hg1_d uv)
  have hd_v_du_ψt (u v : ℝ) : HasDerivAt (fun v' ↦ g1 ![u, v'] e0) (g2 ![u, v] e1 e0) v :=
    hasDerivAt_comp_mk1 (hg1_e0_d ![u, v])
  have hcont_d (ea eb : Fin 2 → ℝ) : Continuous fun p : ℝ × ℝ ↦
      fderiv ℝ ψ ![p.1, p.2] ea * g1 ![p.1, p.2] eb :=
    (((hψ.continuous_fderiv (by decide : (2 : WithTop ℕ∞) ≠ 0)).comp hcont_mk).clm_apply
      continuous_const).mul
      (((hg1_cd.continuous).comp hcont_mk).clm_apply continuous_const)
  have hint_v (ea eb : Fin 2 → ℝ) (u : ℝ) :
      IntervalIntegrable (fun v ↦ fderiv ℝ ψ ![u, v] ea * g1 ![u, v] eb) volume 0 1 :=
    ((hcont_d ea eb).comp
      ((continuous_const (y := u)).prodMk continuous_id)).intervalIntegrable 0 1
  have hint_df_u (v : ℝ) :
      IntervalIntegrable (fun u ↦ fderiv ℝ ψ ![u, v] (Pi.single 0 1)) volume 0 1 :=
    ((((hψ.continuous_fderiv (by decide : (2 : WithTop ℕ∞) ≠ 0)).comp hcont_mk).clm_apply
      continuous_const).comp
        (continuous_id.prodMk (continuous_const (y := v)))).intervalIntegrable 0 1
  have hint_df_v (u : ℝ) :
      IntervalIntegrable (fun v ↦ fderiv ℝ ψ ![u, v] (Pi.single 1 1)) volume 0 1 :=
    ((((hψ.continuous_fderiv (by decide : (2 : WithTop ℕ∞) ≠ 0)).comp hcont_mk).clm_apply
      continuous_const).comp
        ((continuous_const (y := u)).prodMk continuous_id)).intervalIntegrable 0 1
  have hg2_u (v : ℝ) : IntervalIntegrable (fun u ↦ g2 ![u, v] e0 e1) volume 0 1 :=
    ((hcont_g2 e0 e1).comp
      (continuous_id.prodMk (continuous_const (y := v)))).intervalIntegrable 0 1
  have hg2_v (u : ℝ) : IntervalIntegrable (fun v ↦ g2 ![u, v] e1 e0) volume 0 1 :=
    ((hcont_g2 e1 e0).comp
      ((continuous_const (y := u)).prodMk continuous_id)).intervalIntegrable 0 1
  have hibp_u (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
      (∫ u in (0 : ℝ)..1, fderiv ℝ ψ ![u, v] e0 * g1 ![u, v] e1) =
        -(∫ u in (0 : ℝ)..1, ψ ![u, v] * (g2 ![u, v] e1 e0)) := by
    rw [intervalIntegral_ibp_zero_ends (fun u _ ↦ hasDerivAt_comp_mk0 (hψ_d ![u, v]))
      (fun u _ ↦ hd_u_dv_ψt u v) (hint_df_u v) (hg2_u v) (hbdry v hv).1 (hbdry v hv).2.1]
    congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [hsymm_g2 u v]
  have hibp_v (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      (∫ v in (0 : ℝ)..1, fderiv ℝ ψ ![u, v] e1 * g1 ![u, v] e0) =
        -(∫ v in (0 : ℝ)..1, ψ ![u, v] * (g2 ![u, v] e1 e0)) := by
    exact intervalIntegral_ibp_zero_ends (fun v _ ↦ hasDerivAt_comp_mk1 (hψ_d ![u, v]))
      (fun v _ ↦ hd_v_du_ψt u v) (hint_df_v u) (hg2_v u) (hbdry u hu).2.2.1 (hbdry u hu).2.2.2
  rw [paramGramEntry_def]
  have hrew : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      paramSkewPair (curl2D ψ ![u, v]) (curl2D ψtilde ![u, v])) =
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, fderiv ℝ ψ ![u, v] e0 * g1 ![u, v] e1) -
        ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, fderiv ℝ ψ ![u, v] e1 * g1 ![u, v] e0 := by
    have hpt : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        paramSkewPair (curl2D ψ ![u, v]) (curl2D ψtilde ![u, v])) =
        ∫ u in (0 : ℝ)..1, ((∫ v in (0 : ℝ)..1, fderiv ℝ ψ ![u, v] e0 * g1 ![u, v] e1) -
          ∫ v in (0 : ℝ)..1, fderiv ℝ ψ ![u, v] e1 * g1 ![u, v] e0) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [← intervalIntegral.integral_sub (hint_v e0 e1 u) (hint_v e1 e0 u)]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      simp only [paramSkewPair_def, curl2D_zero, curl2D_one, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [(hasDerivAt_comp_mk0 (hψ_d ![u, v])).deriv, (hasDerivAt_comp_mk1 (hψ_d ![u, v])).deriv,
        (hasDerivAt_comp_mk0 (hψt_d ![u, v])).deriv, (hasDerivAt_comp_mk1 (hψt_d ![u, v])).deriv]
      ring
    rw [hpt, intervalIntegral.integral_sub
      (intervalIntegrable_integral_unit (hcont_d e0 e1))
      (intervalIntegrable_integral_unit (hcont_d e1 e0))]
  rw [hrew, intervalIntegral_swap_unit (hcont_d e0 e1)]
  have hterm1 : (∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
      fderiv ℝ ψ ![u, v] e0 * g1 ![u, v] e1) =
      -(∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, ψ ![u, v] * (g2 ![u, v] e1 e0)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun v hv ↦ hibp_u v (h01 ▸ hv)
  have hterm2 : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      fderiv ℝ ψ ![u, v] e1 * g1 ![u, v] e0) =
      -(∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ψ ![u, v] * (g2 ![u, v] e1 e0)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun u hu ↦ hibp_v u (h01 ▸ hu)
  rw [hterm1, hterm2, intervalIntegral_swap_unit hcont_mix, sub_self]

/-- **Rank–nullity subspace equality**: when `G` is invertible, `L` and `Ltilde` have full column
ranks `rL` and `N - rL`, and `Lᵀ * G * Ltilde = 0`, we have
`LinearMap.range (G * Ltilde).mulVecLin = LinearMap.ker Lᵀ.mulVecLin`. -/
theorem range_mul_eq_ker_transpose_of_orth {N rL : ℕ} (hrL : rL ≤ N) {G : Matrix (Fin N) (Fin N) ℂ}
    {L : Matrix (Fin N) (Fin rL) ℂ} {Ltilde : Matrix (Fin N) (Fin (N - rL)) ℂ} (hG : IsUnit G.det)
    (hL : Function.Injective L.mulVec) (hLtilde : Function.Injective Ltilde.mulVec)
    (horth : Lᵀ * G * Ltilde = 0) :
    LinearMap.range (G * Ltilde).mulVecLin = LinearMap.ker Lᵀ.mulVecLin := by
  have hG_inj : Function.Injective G.mulVecLin := fun x y hxy ↦ by
    simpa [mulVec_mulVec, Matrix.nonsing_inv_mul G hG] using congrArg (G⁻¹ *ᵥ ·) hxy
  have hGLt_inj : Function.Injective (G * Ltilde).mulVecLin := fun x y hxy ↦
    hLtilde (hG_inj (by simpa [Matrix.mulVec_mulVec] using hxy))
  have hfin_range : Module.finrank ℂ (LinearMap.range (G * Ltilde).mulVecLin) = N - rL := by
    rw [LinearMap.finrank_range_of_inj hGLt_inj, Module.finrank_fin_fun]
  have hL_rank : L.rank = rL := by
    dsimp [Matrix.rank]; rw [LinearMap.finrank_range_of_inj hL, Module.finrank_fin_fun]
  have hLT_rank : Module.finrank ℂ (LinearMap.range Lᵀ.mulVecLin) = rL := by
    change Lᵀ.rank = rL; rw [Matrix.rank_transpose, hL_rank]
  have hfin_ker : Module.finrank ℂ (LinearMap.ker Lᵀ.mulVecLin) = N - rL := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Lᵀ.mulVecLin
    rw [hLT_rank, Module.finrank_fin_fun] at hrn; omega
  refine Submodule.eq_of_le_of_finrank_eq ?_ (hfin_range.trans hfin_ker.symm)
  rintro _ ⟨z, rfl⟩; rw [LinearMap.mem_ker]; change Lᵀ *ᵥ ((G * Ltilde) *ᵥ z) = 0
  rw [mulVec_mulVec, ← Matrix.mul_assoc, horth, zero_mulVec]

/-- **Exact algebraic Calderón scalar-potential vanishing (`\eqref{vanCond}`)**:
under Properties (ii) and (iii) (`IsUnit G.det`, full-rank primal/dual loop-harmonic matrices
`L`, `Ltilde` of complementary dimensions `rL` and `N - rL`, `Lᵀ * G * Ltilde = 0`,
`Lᵀ * TP = 0`, and `TtildeP * Ltilde = 0`), we obtain $\widetilde{\mathbf{T}}_{\Phi, \tilde k}
\mathbf{G}^{-1} \mathbf{T}_{\Phi, k} = \mathbf{0}$ identically. -/
theorem calderon_scalarPotential_vanishing {N rL : ℕ} (hrL : rL ≤ N)
    {G TP TtildeP : Matrix (Fin N) (Fin N) ℂ}
    {L : Matrix (Fin N) (Fin rL) ℂ} {Ltilde : Matrix (Fin N) (Fin (N - rL)) ℂ} (hG : IsUnit G.det)
    (hL : Function.Injective L.mulVec) (hLtilde : Function.Injective Ltilde.mulVec)
    (horth : Lᵀ * G * Ltilde = 0) (hTP : Lᵀ * TP = 0) (hTtildeP : TtildeP * Ltilde = 0) :
    TtildeP * G⁻¹ * TP = 0 := by
  have hsub := range_mul_eq_ker_transpose_of_orth hrL hG hL hLtilde horth
  have hcol : ∀ j : Fin N, ∃ m : Fin (N - rL) → ℂ,
      (G * Ltilde) *ᵥ m = fun i : Fin N ↦ TP i j := fun j ↦ by
    have hker : (fun i : Fin N ↦ TP i j) ∈ LinearMap.ker Lᵀ.mulVecLin := by
      rw [LinearMap.mem_ker]; ext r
      have h0 := congrFun (congrFun hTP r) j
      simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.zero_apply] at h0 ⊢
      exact h0
    rw [← hsub] at hker; exact hker
  classical
  let M : Matrix (Fin (N - rL)) (Fin N) ℂ := Matrix.of fun s j ↦ Classical.choose (hcol j) s
  have hfact : TP = G * Ltilde * M := by
    ext i j; have hj := congrFun (Classical.choose_spec (hcol j)) i
    simpa [M, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hj.symm
  calc TtildeP * G⁻¹ * TP = TtildeP * G⁻¹ * (G * Ltilde * M) := by rw [hfact]
    _ = TtildeP * ((G⁻¹ * G) * Ltilde) * M := by simp only [Matrix.mul_assoc]
    _ = (TtildeP * Ltilde) * M := by
        rw [Matrix.nonsing_inv_mul G hG, Matrix.one_mul, Matrix.mul_assoc]
    _ = (0 : Matrix (Fin N) (Fin (N - rL)) ℂ) * M := by rw [hTtildeP]
    _ = 0 := Matrix.zero_mul M

/-- **Combined low-frequency hypersingular cancellation**: composing
`calderon_scalarPotential_vanishing` with `calderonPrecondMatrix_efieMatrix_of_vanishing` eliminates
the $O(k^{-1} \tilde k^{-1})$ scalar-potential product from the preconditioned EFIE matrix. -/
theorem calderonPrecond_lowFreq_cancellation {N rL : ℕ} (hrL : rL ≤ N) (k ktilde : ℂ)
    {G TA TP TtildeA TtildeP : Matrix (Fin N) (Fin N) ℂ}
    {L : Matrix (Fin N) (Fin rL) ℂ} {Ltilde : Matrix (Fin N) (Fin (N - rL)) ℂ} (hG : IsUnit G.det)
    (hL : Function.Injective L.mulVec) (hLtilde : Function.Injective Ltilde.mulVec)
    (horth : Lᵀ * G * Ltilde = 0) (hTP : Lᵀ * TP = 0) (hTtildeP : TtildeP * Ltilde = 0) :
    calderonPrecondMatrix G (efieMatrix ktilde TtildeA TtildeP) (efieMatrix k TA TP) =
      -(ktilde * k) • ((G⁻¹)ᵀ * TtildeA * G⁻¹ * TA) -
        (ktilde * k⁻¹) • ((G⁻¹)ᵀ * TtildeA * G⁻¹ * TP) -
        (ktilde⁻¹ * k) • ((G⁻¹)ᵀ * TtildeP * G⁻¹ * TA) :=
  calderonPrecondMatrix_efieMatrix_of_vanishing k ktilde G TA TP TtildeA TtildeP
    (calderon_scalarPotential_vanishing hrL hG hL hLtilde horth hTP hTtildeP)

private lemma eLoop_lowerTri_aux (a b : Fin 9) (hab : a < b)
    (h1 : a.val / 3 = b.val / 3) (h2 : a.val % 3 = b.val % 3 + 1) : False := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma eLoop_lowerTri_aux_eq (a b : Fin 9) (hab : a < b)
    (h1 : a.val / 3 = b.val / 3) (h2 : a.val % 3 = b.val % 3) : False := by
  fin_cases a <;> fin_cases b <;> simp_all

/-- **Concrete curved-patch Calderón non-vacuity witness** (`p_u = p_v = 2`, `N_u = N_v = 5`,
`N = 24`, `rL = 9`, `N - rL = 15`) on `curvedParaboloidPatch`: constructs a genuine quadratic
B-spline discretization (`24` primal DOFs, `9` local loops, `15` complementary dual loops) on
`curvedParaboloidPatch` satisfying all hypotheses of `calderon_scalarPotential_vanishing` and
`calderonPrecond_lowFreq_cancellation`, yielding $\widetilde{\mathbf{T}}_{\Phi, \tilde k}
\mathbf{G}^{-1} \mathbf{T}_{\Phi, k} = \mathbf{0}$ identically. -/
theorem quadratic_five_curvedParaboloid_calderon_witness (k ktilde : ℂ) :
    ∃ (G TA TP TtildeA TtildeP : Matrix (Fin 24) (Fin 24) ℂ)
      (L : Matrix (Fin 24) (Fin 9) ℂ) (Ltilde : Matrix (Fin 24) (Fin 15) ℂ),
      IsUnit G.det ∧ Function.Injective L.mulVec ∧ Function.Injective Ltilde.mulVec ∧
      Lᵀ * G * Ltilde = 0 ∧ Lᵀ * TP = 0 ∧ TtildeP * Ltilde = 0 ∧ TtildeP * G⁻¹ * TP = 0 ∧
      calderonPrecondMatrix G (efieMatrix ktilde TtildeA TtildeP) (efieMatrix k TA TP) =
        -(ktilde * k) • ((G⁻¹)ᵀ * TtildeA * G⁻¹ * TA) -
          (ktilde * k⁻¹) • ((G⁻¹)ᵀ * TtildeA * G⁻¹ * TP) -
          (ktilde⁻¹ * k) • ((G⁻¹)ᵀ * TtildeP * G⁻¹ * TA) := by
  let ku := uniformOpenKnot 2 5
  have hku : IsOpenUnitKnot ku 2 5 := isOpenUnitKnot_uniformOpenKnot (by decide) (by decide)
  let eDof : Fin 24 ≃ PrimalDof 5 5 := (Fintype.equivFinOfCardEq (card_primalDof 5 5)).symm
  let eLoop : Fin 9 ≃ Fin (5 - 2) × Fin (5 - 2) :=
    { toFun := fun m ↦ (⟨m.val / 3, by omega⟩, ⟨m.val % 3, by omega⟩)
      invFun := fun ab ↦ ⟨3 * ab.1.val + ab.2.val, by omega⟩
      left_inv := fun m ↦ by ext; dsimp only; omega
      right_inv := fun ab ↦ by
        have h1 := ab.1.isLt; have h2 := ab.2.isLt
        ext <;> dsimp only <;> omega }
  let fhat : Fin 24 → Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun i _ ↦ primalBasis ku ku 2 2 (eDof i)
  let TA := vectorPotentialMatrix k ![curvedParaboloidPatch] fhat
  let TP := scalarPotentialMatrix k ![curvedParaboloidPatch] fhat
  let L : Matrix (Fin 24) (Fin 9) ℂ :=
    Matrix.of fun i j ↦ primalLoopMatrixComplex 5 5 (eDof i) (eLoop j)
  have hL_inj : Function.Injective L.mulVec := by
    intro x y hxy
    have h1 : (primalLoopMatrixComplex 5 5).mulVec (fun ab ↦ x (eLoop.symm ab)) =
        (primalLoopMatrixComplex 5 5).mulVec (fun ab ↦ y (eLoop.symm ab)) := by
      ext d; have hd := congr_fun hxy (eDof.symm d)
      simp only [L, Matrix.mulVec, dotProduct, Matrix.of_apply, primalLoopMatrixComplex_apply,
        Equiv.apply_symm_apply] at hd ⊢
      rw [← Equiv.sum_comp eLoop (fun ab : Fin (5 - 2) × Fin (5 - 2) ↦
            (primalLoopMatrix 5 5 d ab : ℂ) * x (eLoop.symm ab)),
        ← Equiv.sum_comp eLoop (fun ab : Fin (5 - 2) × Fin (5 - 2) ↦
            (primalLoopMatrix 5 5 d ab : ℂ) * y (eLoop.symm ab))]
      simpa using hd
    ext j; simpa using congr_fun (primalLoopMatrixComplex_mulVec_injective 5 5 h1) (eLoop j)
  have hK := integrableOn_helmholtzGreen3D_self k
    isRegular_curvedParaboloidPatch.1.continuousOn isCoerciveChart_curvedParaboloidPatch
  have hTP_loop := scalarPotentialMatrix_primalLoopMatrix_eq_zero (pu := 2) (pv := 2)
    (Nu := 5) (Nv := 5) k curvedParaboloidPatch hK hku.monotone hku.monotone
    (by decide) (by decide)
  have hLTP : Lᵀ * TP = 0 := by
    ext j i
    have h0 := congrFun (congrFun hTP_loop.2 (eLoop j)) (eDof i)
    simp only [L, TP, fhat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      primalLoopMatrixComplex_apply, scalarPotentialMatrix_apply, Matrix.zero_apply] at h0 ⊢
    let f : PrimalDof 5 5 → ℂ := fun d ↦
      (primalLoopMatrix 5 5 d (eLoop j) : ℂ) *
        scalarPotentialChargeForm k ![curvedParaboloidPatch]
          (fun _ uv ↦ (paramDiv (primalBasis ku ku 2 2 d) uv : ℂ))
          (fun _ uv ↦ (paramDiv (primalBasis ku ku 2 2 (eDof i)) uv : ℂ))
    exact (Equiv.sum_comp eDof f).trans h0
  let dofToSplit : PrimalDof 5 5 ≃ Fin 9 ⊕ Fin 15 :=
    { toFun := fun d ↦ match d with
        | .uDir a j => if hj : j.val < 3 then .inl (eLoop.symm (a, ⟨j.val, hj⟩))
            else .inr ⟨a.val, by omega⟩
        | .vDir i j => .inr ⟨3 + 3 * i.val + j.val, by omega⟩
      invFun := fun s ↦ match s with
        | .inl q => .uDir (eLoop q).1 ⟨(eLoop q).2.val, by omega⟩
        | .inr r => if hr : r.val < 3 then .uDir ⟨r.val, hr⟩ ⟨3, by decide⟩
            else .vDir ⟨(r.val - 3) / 3, by omega⟩ ⟨(r.val - 3) % 3, by omega⟩
      left_inv := fun d ↦ by
        cases d with
        | uDir a j =>
          dsimp only; by_cases hj : j.val < 3
          · rw [dite_eq_left hj]; simp
          · have hj3 : j.val = 3 := by omega
            have ha : a.val < 3 := a.isLt
            rw [dite_eq_right (fun h ↦ absurd h hj)]; dsimp only; rw [dite_eq_left ha]
            congr 1; apply Fin.ext; exact hj3.symm
        | vDir i j =>
          have hi := i.isLt; have hj := j.isLt
          dsimp only; rw [dite_eq_right (fun h ↦ by omega)]
          congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
      right_inv := fun s ↦ by
        rcases s with q | r
        · simp
        · dsimp only; by_cases hr : r.val < 3
          · rw [dite_eq_left hr]; simp
          · rw [dite_eq_right (fun h ↦ absurd h hr)]; dsimp only; congr 1
            apply Fin.ext; dsimp only; omega }
  let eSplit : Fin 24 ≃ Fin 9 ⊕ Fin 15 := eDof.trans dofToSplit
  let embedLoop (a : Fin 9) : Fin 24 := eSplit.symm (.inl a)
  let embedStar (r : Fin 15) : Fin 24 := eSplit.symm (.inr r)
  have heq_dof (a : Fin 9) :
      eDof (embedLoop a) = .uDir (eLoop a).1 ⟨(eLoop a).2.val, by omega⟩ := by
    simp [embedLoop, eSplit, dofToSplit]
  let A : Matrix (Fin 9) (Fin 9) ℂ := Matrix.of fun a b ↦ L (embedLoop a) b
  have heLoop_fst (m : Fin 9) : (eLoop m).1.val = m.val / 3 := rfl
  have heLoop_snd (m : Fin 9) : (eLoop m).2.val = m.val % 3 := rfl
  have hA_tri : A.IsLowerTriangular := by
    intro a b hab
    simp only [A, L, Matrix.of_apply, primalLoopMatrixComplex_apply, heq_dof, primalLoopMatrix_uDir]
    split_ifs with h1 h2 h3
    · have h1v : (eLoop a).1.val = (eLoop b).1.val := congrArg Fin.val h1
      have h2v : (eLoop a).2.val = (eLoop b).2.val := h2
      rw [heLoop_fst, heLoop_fst] at h1v; rw [heLoop_snd, heLoop_snd] at h2v
      exact absurd (eLoop_lowerTri_aux_eq a b hab h1v h2v) False.elim
    · have h1v : (eLoop a).1.val = (eLoop b).1.val := congrArg Fin.val h1
      rw [heLoop_fst, heLoop_fst] at h1v; rw [heLoop_snd, heLoop_snd] at h3
      exact absurd (eLoop_lowerTri_aux a b hab h1v h3) False.elim
    · simp
    · simp
  have hAT_unit : IsUnit Aᵀ.det := by
    have hdet : Aᵀ.det = ∏ a, Aᵀ a a := Matrix.det_of_isUpperTriangular hA_tri.transpose
    rw [hdet, Finset.prod_eq_one fun a _ ↦ ?_]
    · exact isUnit_one
    · simp [A, L, heq_dof, primalLoopMatrix_uDir]
  let C : Matrix (Fin 15) (Fin 9) ℂ := Matrix.of fun r b ↦ L (embedStar r) b
  let Bblk : Matrix (Fin 9) (Fin 15) ℂ := -((Aᵀ)⁻¹ * Cᵀ)
  let G : Matrix (Fin 24) (Fin 24) ℂ := Matrix.of fun i j ↦ match eSplit i, eSplit j with
    | .inl a, .inl b => if a = b then 1 else 0 | .inl a, .inr r => Bblk a r
    | .inr _, .inl _ => 0 | .inr r, .inr s => if r = s then 1 else 0
  have hG_blocks : G.reindex eSplit eSplit =
      Matrix.fromBlocks (1 : Matrix (Fin 9) (Fin 9) ℂ) Bblk 0 (1 : Matrix (Fin 15) (Fin 15) ℂ) := by
    ext i j; rcases i with a | r <;> rcases j with b | s <;>
      simp [G, Matrix.fromBlocks, Matrix.one_apply]
  have hG_unit : IsUnit G.det := by
    rw [← Matrix.det_reindex_self eSplit G, hG_blocks, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, Matrix.det_one, mul_one]
    exact isUnit_one
  let Ltilde : Matrix (Fin 24) (Fin 15) ℂ := Matrix.of fun i s ↦
    match eSplit i with | .inl _ => 0 | .inr r => if r = s then 1 else 0
  have hLt_inj : Function.Injective Ltilde.mulVec := fun x y hxy ↦ by
    ext s; simpa [Ltilde, embedStar, Matrix.mulVec, dotProduct] using congr_fun hxy (embedStar s)
  have hmul_Lt {m : ℕ} (M : Matrix (Fin m) (Fin 24) ℂ) (i : Fin m) (s : Fin 15) :
      (M * Ltilde) i s = M i (embedStar s) := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp eSplit.symm, Fintype.sum_sum_type,
      Finset.sum_eq_zero fun a _ ↦ by simp [Ltilde], zero_add,
      Finset.sum_eq_single s (fun r _ hr ↦ by simp [Ltilde, hr])
        (fun h ↦ absurd (mem_univ s) h)]
    simp [Ltilde, embedStar]
  have horth : Lᵀ * G * Ltilde = 0 := by
    ext b s; rw [hmul_Lt, Matrix.mul_apply, ← Equiv.sum_comp eSplit.symm, Fintype.sum_sum_type]
    have hsum1 : ∑ a : Fin 9, Lᵀ b (embedLoop a) * G (embedLoop a) (embedStar s) =
        ∑ a : Fin 9, Aᵀ b a * Bblk a s :=
      Finset.sum_congr rfl fun a _ ↦ by simp [G, A, embedLoop, embedStar]
    have hsum2 : ∑ r : Fin 15, Lᵀ b (embedStar r) * G (embedStar r) (embedStar s) = Cᵀ b s := by
      rw [Finset.sum_eq_single s (fun r _ hr ↦ by simp [G, embedStar, hr])
        (fun h ↦ absurd (mem_univ s) h)]; simp [G, C, embedStar]
    rw [hsum1, hsum2, ← Matrix.mul_apply]
    have hmat : Aᵀ * Bblk + Cᵀ = 0 := by
      dsimp [Bblk]; rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Aᵀ hAT_unit,
        Matrix.one_mul, neg_add_cancel]
    exact congrFun (congrFun hmat b) s
  let ftildeHat : Fin 24 → Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun i _ ↦ match eSplit i with | .inl _ => primalBasis ku ku 2 2 (eDof i) | .inr _ => 0
  let TtildeA := vectorPotentialMatrix ktilde ![curvedParaboloidPatch] ftildeHat
  let TtildeP := dualScalarPotentialMatrix ktilde ![curvedParaboloidPatch] ftildeHat
  have hTtildeP : TtildeP * Ltilde = 0 := by
    ext i s; rw [hmul_Lt]
    simp [TtildeP, dualScalarPotentialMatrix_def, scalarPotentialMatrix_apply,
      scalarPotentialChargeForm_def, ftildeHat, embedStar, paramDiv_def]
  refine ⟨G, TA, TP, TtildeA, TtildeP, L, Ltilde, hG_unit, hL_inj, hLt_inj, horth, hLTP, hTtildeP,
    calderon_scalarPotential_vanishing (by decide) hG_unit hL_inj hLt_inj horth hLTP hTtildeP,
    calderonPrecond_lowFreq_cancellation (by decide) k ktilde hG_unit hL_inj hLt_inj horth hLTP
      hTtildeP⟩

end CalderonVanishing

end Papers.arxiv_2607_08848
